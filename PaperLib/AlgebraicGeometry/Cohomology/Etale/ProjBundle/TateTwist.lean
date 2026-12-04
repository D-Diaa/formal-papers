module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.FirstChernClass
public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.AlgebraicGeometry.Sites.Etale.Monoidal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Small Étale Tate Twists and Exactness

This module develops the small étale Tate-twist sheaves $\mu_n^{\otimes i}$ for all integers
$i \in \mathbb{Z}$ over any scheme $S$ with $n \in \Gamma(S, \mathcal{O}_S)^\times$:

1. **Module-sheaf upgrade and geometric stalks**: lifts `S.smallEtaleMu n` to a sheaf of
   $\mathbb{Z}/n\mathbb{Z}$-modules `smallEtaleMuMod S n`, proves section conservativity on
   geometric stalks (`eq_of_forall_toPresheafFiber_eq`), and identifies the geometric stalk
   $(\mu_n)_s \cong \mu_n(\Omega)$ (`etaleStalkMuIso`).
2. **Euler-totient trivialization and integer Tate twists**: proves the canonical isomorphism
   $(\mathbb{Z}/n\mathbb{Z})_S \cong \mu_n^{\otimes \varphi(n)}$ (`smallEtaleMuPowTotientIso`)
   via the universal cyclotomic étale cover $\mathrm{Spec}(\mathbb{Z}[1/n][X]/\Phi_n) \times S
   \to S$ and Euler's theorem on geometric stalks, constructs $\mu_n^{\otimes i}$ for all
   $i \in \mathbb{Z}$ (`smallEtaleTateTwistMod`, `smallEtaleTateTwist`) with additive law
   $\mu_n^{\otimes i} \otimes \mu_n^{\otimes j} \cong \mu_n^{\otimes (i + j)}$, and deduces that
   twisting $-\otimes \mu_n^{\otimes j}$ is an autoequivalence of the category of étale
   $\mathbb{Z}/n\mathbb{Z}$-module sheaves (`tensorRightTateTwistEquiv`), hence exact.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.ZModLift`, `PaperLib.smallEtaleMuMod`, `PaperLib.smallEtaleMuModForgetIso`,
  `PaperLib.eq_of_forall_toPresheafFiber_eq`, `PaperLib.etaleStalkMuIso`.
* `PaperLib.sheafTensorPower`, `PaperLib.smallEtaleMuPowTotientIso`,
  `PaperLib.etaleStalk_smallEtaleMuPowTotientIso_hom`, `PaperLib.smallEtaleTateTwistMod`,
  `PaperLib.smallEtaleTateTwist`, `PaperLib.smallEtaleTateTwistModAddIso`,
  `PaperLib.tensorLeftTateTwistEquiv`, `PaperLib.tensorRightTateTwistEquiv`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter V & Chapter VI.
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open scoped TensorProduct

universe u

namespace PaperLib

/-- `forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}` preserves small étale sheaves. -/
scoped instance instHasSheafComposeForgetMod (S : Scheme.{u}) (Λ : Type u) [Ring Λ] :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) :=
  Scheme.hasSheafCompose_smallEtaleTopology S (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})

/-! ### 1. Module-Sheaf Upgrade of $\mu_n$ and Geometric Stalks -/

section MuModuleAndStalks
/-- Universe-lifted coefficient ring $\mathbb{Z}/n\mathbb{Z}$ in `Type u`. -/
abbrev ZModLift (n : ℕ) : Type u := ULift.{u} (ZMod n)
/-- Canonical representation of an element of `ZModLift n` as a natural-number cast. -/
lemma zmodLift_eq_natCast {n : ℕ} [NeZero n] (c : ZModLift.{u} n) :
    c = ((c.down.val : ℕ) : ZModLift.{u} n) := by
  apply ULift.ext; exact (ZMod.natCast_zmod_val c.down).symm
/-- Canonical `ZModLift n`-module structure on `Additive (rootsOfUnity n R)`. -/
@[expose, instance_reducible]
def rootsOfUnityZModModule (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    Module (ZModLift.{u} n) (Additive (rootsOfUnity n R)) :=
  let _ : Module (ZMod n) (Additive (rootsOfUnity n R)) :=
    AddCommMonoid.zmodModule fun x ↦ by
      apply Additive.toMul.injective
      change x.toMul ^ n = 1
      exact Subtype.ext ((mem_rootsOfUnity n x.toMul.1).mp x.toMul.2)
  Module.compHom (Additive (rootsOfUnity n R)) (ULift.ringEquiv (R := ZMod n)).toRingHom
/-- Underlying presheaf of `ZModLift n`-modules for `smallEtaleMuMod S n`. -/
@[expose] def smallEtaleMuModPresheaf (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift.{u} n) where
  obj U := let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
    ModuleCat.of (ZModLift.{u} n) (Additive (rootsOfUnity n Γ(U.unop.left, ⊤)))
  map {U V} f :=
    let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
    let _ := rootsOfUnityZModModule Γ(V.unop.left, ⊤) n
    let φ : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) →+
        Additive (rootsOfUnity n Γ(V.unop.left, ⊤)) :=
      MonoidHom.toAdditive (restrictRootsOfUnity f.unop.left.appTop.hom n)
    ModuleCat.ofHom
      { toFun := φ, map_add' := φ.map_add'
        map_smul' := fun c x ↦ by
          change φ (c • x) = c • φ x
          conv_lhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul, map_nsmul]
          conv_rhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul] }
  map_id U :=
    let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      change (Scheme.Hom.appTop (𝟙 U.unop.left)) x.toMul.1.1 = x.toMul.1.1; simp
  map_comp {U V W} f g :=
    let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
    let _ := rootsOfUnityZModModule Γ(V.unop.left, ⊤) n
    let _ := rootsOfUnityZModModule Γ(W.unop.left, ⊤) n
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      change (g.unop.left ≫ f.unop.left).appTop x.toMul.1.1 =
        g.unop.left.appTop (f.unop.left.appTop x.toMul.1.1)
      rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
/-- Forgetting the `ZModLift n`-module structure on `smallEtaleMuModPresheaf S n` recovers
`(S.smallEtaleMu n).obj`. -/
@[expose] def smallEtaleMuModPresheafForgetIso (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    smallEtaleMuModPresheaf S n ⋙ forget₂ (ModuleCat.{u} (ZModLift.{u} n)) AddCommGrpCat.{u} ≅
      (S.smallEtaleMu n).obj :=
  NatIso.ofComponents
    (fun U ↦ (AddEquiv.refl (Additive (rootsOfUnity n Γ(U.unop.left, ⊤)))).toAddCommGrpIso)
    (fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl)
/-- The small étale sheaf $\mu_n$ upgraded to a sheaf of `ZModLift n`-modules. -/
@[expose] def smallEtaleMuMod (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)) where
  obj := smallEtaleMuModPresheaf S n
  property := by
    have hAb : Presheaf.IsSheaf S.smallEtaleTopology (smallEtaleMuModPresheaf S n ⋙
        forget₂ (ModuleCat.{u} (ZModLift.{u} n)) AddCommGrpCat.{u}) :=
      (Presheaf.isSheaf_of_iso_iff (smallEtaleMuModPresheafForgetIso S n)).mpr
        (S.smallEtaleMu n).property
    intro E U R hR x hx
    let Uf := forget₂ (ModuleCat.{u} (ZModLift.{u} n)) AddCommGrpCat.{u}
    have hcomp : Presieve.FamilyOfElements.Compatible
        (P := (smallEtaleMuModPresheaf S n ⋙ Uf) ⋙ coyoneda.obj (op (Uf.obj E)))
        (fun {V} (f : V ⟶ U) (hf : R f) ↦ Uf.map (x f hf)) := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ w ↦ by
      change Uf.map (x _ hf₁ ≫ (smallEtaleMuModPresheaf S n).map g₁.op) =
        Uf.map (x _ hf₂ ≫ (smallEtaleMuModPresheaf S n).map g₂.op)
      exact congrArg Uf.map (hx g₁ g₂ hf₁ hf₂ w)
    obtain ⟨t, ht, huniq⟩ := hAb (Uf.obj E) R hR (fun {V} f hf ↦ Uf.map (x f hf)) hcomp
    let _ := rootsOfUnityZModModule Γ(U.left, ⊤) n
    let tFun : E →+ (smallEtaleMuModPresheaf S n).obj (op U) := t.hom
    let tMod : E ⟶ (smallEtaleMuModPresheaf S n).obj (op U) :=
      ModuleCat.ofHom
        { toFun := tFun, map_add' := tFun.map_add'
          map_smul' := fun c e ↦ by
            change tFun (c • e) = c • tFun e
            conv_lhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul, map_nsmul]
            conv_rhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul] }
    exact ⟨tMod, fun {V} f hf ↦ ModuleCat.hom_ext <| LinearMap.ext fun e ↦
        ConcreteCategory.congr_hom (ht f hf) e,
      fun s hs ↦ ModuleCat.hom_ext <| LinearMap.ext fun e ↦
        ConcreteCategory.congr_hom (huniq (Uf.map s) fun {V} f hf ↦ congrArg Uf.map (hs f hf)) e⟩
/-- Forgetting the `ZModLift n`-module structure on `smallEtaleMuMod S n` recovers
`S.smallEtaleMu n`. -/
@[expose] def smallEtaleMuModForgetIso (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    (sheafCompose S.smallEtaleTopology
        (forget₂ (ModuleCat.{u} (ZModLift n)) AddCommGrpCat.{u})).obj (smallEtaleMuMod S n) ≅
      S.smallEtaleMu n :=
  ObjectProperty.isoMk _ (smallEtaleMuModPresheafForgetIso S n)
/-- Two sections of an étale sheaf of `Λ`-modules over `W : S.Etale` coincide if their germs
coincide at every geometric point of `W.left`. -/
theorem eq_of_forall_toPresheafFiber_eq {S : Scheme.{u}} {Λ : Type u} [Ring Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (W : S.Etale)
    (x y : F.obj.obj (op W))
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (q : Spec (.of Ω) ⟶ W.left),
      (Scheme.pointSmallEtale (q ≫ W.hom)).toPresheafFiber W (Over.homMk q rfl) F.obj x =
        (Scheme.pointSmallEtale (q ≫ W.hom)).toPresheafFiber W (Over.homMk q rfl) F.obj y) :
    x = y := by
  let R : Sieve W :=
    { arrows := fun _ f ↦ F.obj.map f.op x = F.obj.map f.op y
      downward_closed := fun {Y Z} {f} hf g ↦ by
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, hf] }
  have hR : R ∈ S.smallEtaleTopology W := by
    rw [Scheme.mem_smallEtaleTopology_iff]
    intro p
    let sW := GeometricPoint.ofPoint p
    let Φ := Scheme.pointSmallEtale (sW.hom ≫ W.hom)
    let q_fib : Φ.fiber.obj W := Over.homMk sW.hom rfl
    obtain ⟨V, f, v, hvf, hfx⟩ := (Φ.toPresheafFiber_eq_iff' W q_fib x y).mp (h sW.Ω sW.hom)
    obtain ⟨y₀⟩ : Nonempty (Spec (.of sW.Ω)) := inferInstance
    refine ⟨V, f, v.left y₀, hfx, ?_⟩
    have hv_eq : v.left ≫ f.left = sW.hom := congrArg CommaMorphism.left hvf
    change (v.left ≫ f.left) y₀ = p
    rw [hv_eq, GeometricPoint.ofPoint_hom_apply]
  have := Scheme.hasSheafCompose_smallEtaleTopology S (CategoryTheory.forget (ModuleCat.{u} Λ))
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).mp ((sheafCompose S.smallEtaleTopology
    (CategoryTheory.forget (ModuleCat.{u} Λ))).obj F).property).isSeparated R hR
  exact hsep.ext fun V f hf ↦ hf
private lemma separable_cyclotomic_of_isUnit {R : Type u} [CommRing R] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) : (Polynomial.cyclotomic n R).Separable := by
  have hsep : (Polynomial.X ^ n - 1 : Polynomial R).Separable := by
    rw [Polynomial.separable_iff_isUnit_mk_derivative]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    have hX : IsUnit (AdjoinRoot.root (Polynomial.X ^ n - 1 : Polynomial R)) :=
      (Units.mkOfMulEqOne _ (AdjoinRoot.root _ ^ (n - 1)) <| by
        rw [AdjoinRoot.mk_X, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))]
        have h0 : AdjoinRoot.mk (Polynomial.X ^ n - 1 : Polynomial R) (Polynomial.X ^ n - 1) = 0 :=
          AdjoinRoot.mk_self
        rwa [map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero] at h0).isUnit
    exact (hn.map (AdjoinRoot.of _)).mul (hX.pow (n - 1))
  exact hsep.of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one n R)
private abbrev invNatBaseRing (n : ℕ) : Type u :=
  Localization.Away (n : ULift.{u} ℤ)
private lemma isUnit_natCast_invNatBaseRing (n : ℕ) :
    IsUnit (n : invNatBaseRing.{u} n) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := invNatBaseRing.{u} n) (n : ULift.{u} ℤ)
  simpa only [map_natCast] using h
private def schemeToSpecInvNat (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    S ⟶ Spec (.of (invNatBaseRing.{u} n)) :=
  Scheme.toSpecΓ S ≫ Spec.map (CommRingCat.ofHom <|
    IsLocalization.Away.lift (x := (n : ULift.{u} ℤ)) (S := invNatBaseRing.{u} n)
      (g := (Int.castRingHom Γ(S, ⊤)).comp (ULift.ringEquiv (R := ℤ)).toRingHom)
      (by simpa only [RingHom.comp_apply, map_natCast] using hn))
private lemma spec_hom_ext_of_appTop {A B : CommRingCat.{u}} {f g : Spec A ⟶ Spec B}
    (h : ∀ x : B, (Scheme.ΓSpecIso A).hom (f.appTop ((Scheme.ΓSpecIso B).inv x)) =
      (Scheme.ΓSpecIso A).hom (g.appTop ((Scheme.ΓSpecIso B).inv x))) : f = g := by
  rw [← Spec.map_preimage f, ← Spec.map_preimage g]; congr 1; ext x
  have hf : (Scheme.ΓSpecIso A).hom (f.appTop ((Scheme.ΓSpecIso B).inv x)) =
      (Spec.preimage f) x := by
    have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (Spec.preimage f)) x
    rw [Spec.map_preimage] at hnat
    have h2 := congrArg (Scheme.ΓSpecIso A).hom hnat.symm
    simpa only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] using h2
  have hg : (Scheme.ΓSpecIso A).hom (g.appTop ((Scheme.ΓSpecIso B).inv x)) =
      (Spec.preimage g) x := by
    have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (Spec.preimage g)) x
    rw [Spec.map_preimage] at hnat
    have h2 := congrArg (Scheme.ΓSpecIso A).hom hnat.symm
    simpa only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] using h2
  exact hf.symm.trans ((h x).trans hg)
/-- Stalk of `smallEtaleMuMod S n` at any geometric point $s : \mathrm{Spec}(\Omega) \to S$ is
canonically $\mu_n(\Omega)$ whenever $n \in \Gamma(S, \top)^\times$. -/
def etaleStalkMuIso {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(S, ⊤))) :
    let _ := rootsOfUnityZModModule Ω n
    (etaleStalk (ZModLift n) s).obj (smallEtaleMuMod S n) ≅
      ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)) := by
  let _ := rootsOfUnityZModModule Ω n
  let φ_app (U : S.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) :
      (smallEtaleMuMod S n).obj.obj (op U) ⟶
        ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)) :=
    let _ := rootsOfUnityZModModule Γ(U.left, ⊤) n
    let rHom : Γ(U.left, ⊤) →+* Ω := (u.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom
    let f : Additive (rootsOfUnity n Γ(U.left, ⊤)) →+ Additive (rootsOfUnity n Ω) :=
      MonoidHom.toAdditive (restrictRootsOfUnity rHom n)
    ModuleCat.ofHom (X := (smallEtaleMuMod S n).obj.obj (op U))
      { toFun := f
        map_add' := f.map_add'
        map_smul' := fun c x ↦ by
          let x' : Additive (rootsOfUnity n Γ(U.left, ⊤)) := x
          change f (c • x') = c • f x'
          conv_lhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul, map_nsmul]
          conv_rhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul] }
  let desc : (etaleStalk (ZModLift n) s).obj (smallEtaleMuMod S n) ⟶
      ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)) :=
    (Scheme.pointSmallEtale s).presheafFiberDesc φ_app fun {U V} g u ↦
      ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        let x' : Additive (rootsOfUnity n Γ(V.left, ⊤)) := x
        apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        change ((Scheme.ΓSpecIso (.of Ω)).hom (u.left.appTop (g.left.appTop x'.toMul.1.1))) =
          (Scheme.ΓSpecIso (.of Ω)).hom ((u.left ≫ g.left).appTop x'.toMul.1.1)
        exact congrArg (Scheme.ΓSpecIso (.of Ω)).hom
          (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop u.left g.left) x'.toMul.1.1).symm
  have hbij : Function.Bijective desc := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨U, u, ζ, rfl⟩ :=
        (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective
          (P := (smallEtaleMuMod S n).obj) z
      let ζ' : Additive (rootsOfUnity n Γ(U.left, ⊤)) := ζ
      have hdesc : desc ((Scheme.pointSmallEtale s).toPresheafFiber U u
          (smallEtaleMuMod S n).obj ζ) = φ_app U u ζ :=
        ConcreteCategory.congr_hom
          ((Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc φ_app _ U u) ζ
      rw [hdesc] at hz
      have hval : (Scheme.ΓSpecIso (.of Ω)).hom (u.left.appTop ζ'.toMul.1.1) = 1 :=
        congrArg (fun a : Additive (rootsOfUnity n Ω) ↦ a.toMul.1.1) hz
      let g : Γ(U.left, ⊤) := ∑ k ∈ Finset.range n, (ζ'.toMul.1.1 : Γ(U.left, ⊤)) ^ k
      have hmul : (ζ'.toMul.1.1 - 1) * g = 0 := by
        dsimp only [g]; rw [mul_comm, geom_sum_mul]
        have hpow : (ζ'.toMul.1.1 : Γ(U.left, ⊤)) ^ n = 1 :=
          (mem_rootsOfUnity' n _).mp ζ'.toMul.2
        rw [hpow, sub_self]
      have hgu : IsUnit (u.left.appTop g) := by
        let rHom : Γ(U.left, ⊤) →+* Ω := (u.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom
        have hsum : (Scheme.ΓSpecIso (.of Ω)).hom (u.left.appTop g) = (n : Ω) := by
          change rHom (∑ k ∈ Finset.range n, (ζ'.toMul.1.1 : Γ(U.left, ⊤)) ^ k) = (n : Ω)
          rw [map_sum]
          have hval' : rHom ζ'.toMul.1.1 = 1 := hval
          simp only [map_pow, hval', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one]
        have hns : IsUnit (n : Ω) := by
          simpa only [map_natCast] using
            (isUnit_natCast_of_hom s hn).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
        have h1 : IsUnit ((Scheme.ΓSpecIso (.of Ω)).hom (u.left.appTop g)) := hsum.symm ▸ hns
        simpa using h1.map (Scheme.ΓSpecIso (.of Ω)).inv.hom
      let W : U.left.Opens := U.left.basicOpen g
      let uL : Spec (.of Ω) ⟶ U.left := u.left
      have hpre_top : uL ⁻¹ᵁ W = ⊤ := by
        dsimp only [W]; rw [Scheme.Hom.preimage_basicOpen]
        change (Spec (.of Ω)).basicOpen (u.left.appTop g) = ⊤
        exact (Spec (.of Ω)).basicOpen_of_isUnit hgu
      have hfac : Set.range uL ⊆ Set.range W.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨y, rfl⟩
        change y ∈ uL ⁻¹ᵁ W; rw [hpre_top]; trivial
      let v : Spec (.of Ω) ⟶ W.toScheme := IsOpenImmersion.lift W.ι uL hfac
      let W_et : S.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
      let fWU : W_et ⟶ U := (Scheme.Etale.forgetFullyFaithful S).preimage (Over.homMk W.ι rfl)
      let w : (Scheme.pointSmallEtale s).fiber.obj W_et :=
        Over.homMk v (by
          change v ≫ W.ι ≫ U.hom = s
          dsimp only [v]; rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w u)
      have hw_map : (Scheme.pointSmallEtale s).fiber.map fWU w = u :=
        Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι uL hfac)
      have hres_zero : (smallEtaleMuMod S n).obj.map fWU.op ζ = 0 := by
        change (Additive.ofMul (restrictRootsOfUnity W.ι.appTop.hom n ζ'.toMul) :
          Additive (rootsOfUnity n Γ(W.toScheme, ⊤))) = 0
        apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        have h1 : W.ι.appTop (ζ'.toMul.1.1 - 1) * W.ι.appTop g = 0 := by
          rw [← map_mul, hmul, map_zero]
        have hgW : IsUnit (W.ι.appTop g) := by
          have h1 : W.ι.appTop g = U.left.presheaf.map (eqToHom W.isOpenEmbedding_obj_top).op
              (U.left.presheaf.map (homOfLE (U.left.basicOpen_le g)).op g) := by
            rw [Scheme.Opens.ι_appTop, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
              ← op_comp]
            rfl
          rw [h1]
          exact (U.left.toRingedSpace.isUnit_res_basicOpen g).map
            (U.left.presheaf.map (eqToHom W.isOpenEmbedding_obj_top).op).hom
        have hsub : W.ι.appTop ζ'.toMul.1.1 - 1 = 0 := by
          have := hgW.mul_left_eq_zero.mp h1; simpa [map_sub, map_one] using this
        exact sub_eq_zero.mp hsub
      have hnat := ConcreteCategory.congr_hom
        ((Scheme.pointSmallEtale s).toPresheafFiber_w fWU w (smallEtaleMuMod S n).obj) ζ
      rw [hw_map] at hnat
      rw [← hnat, ConcreteCategory.comp_apply, hres_zero, map_zero]; rfl
    · intro α
      let R₀ := invNatBaseRing.{u} n
      let f₀ : Polynomial R₀ := Polynomial.X ^ n - Polynomial.C 1
      let B₀ := AdjoinRoot f₀
      have hpos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
      have het : Algebra.Etale R₀ B₀ := by
        have := Polynomial.isStandardEtale_adjoinRoot_X_pow_sub_C hpos
          (isUnit_natCast_invNatBaseRing.{u} n) (1 : R₀ˣ)
        infer_instance
      let p₀ : Spec (.of B₀) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀))
      have : Etale p₀ := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        (RingHom.etale_algebraMap.mpr het)
      let V : Scheme.{u} := pullback p₀ (schemeToSpecInvNat S n hn)
      let pV : V ⟶ S := pullback.snd p₀ (schemeToSpecInvNat S n hn)
      have : Etale pV := MorphismProperty.pullback_snd _ _ inferInstance
      let V_et : S.Etale := Scheme.Etale.mk pV
      let rS : R₀ →+* Ω :=
        ((s ≫ schemeToSpecInvNat S n hn).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom.comp
          (Scheme.ΓSpecIso (.of R₀)).inv.hom
      have hα_root : Polynomial.eval₂ rS α.toMul.1.1 f₀ = 0 := by
        dsimp only [f₀]
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_one,
          (mem_rootsOfUnity' n _).mp α.toMul.2, sub_self]
      let gB : B₀ →+* Ω := AdjoinRoot.lift rS α.toMul.1.1 hα_root
      let uV : Spec (.of Ω) ⟶ V := pullback.lift (Spec.map (CommRingCat.ofHom gB)) s <| by
        rw [← Spec.map_comp]
        refine spec_hom_ext_of_appTop fun x ↦ ?_
        have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (algebraMap R₀ B₀) ≫ CommRingCat.ofHom gB)) x
        have h1 : (Scheme.ΓSpecIso (.of Ω)).hom ((Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀) ≫
            CommRingCat.ofHom gB)).appTop ((Scheme.ΓSpecIso (.of R₀)).inv x)) =
            gB (algebraMap R₀ B₀ x) := by
          have h2 := congrArg (Scheme.ΓSpecIso (.of Ω)).hom hnat.symm
          simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h2
          exact h2
        rw [h1]; exact AdjoinRoot.lift_of _
      let u_fib : (Scheme.pointSmallEtale s).fiber.obj V_et :=
        Over.homMk uV (pullback.lift_snd _ _ _)
      let ζ₀ : B₀ˣ := Polynomial.adjoinRootPowSubUnit hpos (1 : R₀ˣ)
      have hζ₀_mem : ζ₀ ∈ rootsOfUnity n B₀ := by
        rw [mem_rootsOfUnity, Polynomial.adjoinRootPowSubUnit_pow hpos 1]; simp
      let ζV : (smallEtaleMuMod S n).obj.obj (op V_et) :=
        Additive.ofMul (restrictRootsOfUnity
          (((Scheme.ΓSpecIso (.of B₀)).inv ≫ (pullback.fst p₀ _).appTop).hom) n ⟨ζ₀, hζ₀_mem⟩)
      refine ⟨(Scheme.pointSmallEtale s).toPresheafFiber V_et u_fib (smallEtaleMuMod S n).obj ζV,
        ?_⟩
      have hcomp : desc ((Scheme.pointSmallEtale s).toPresheafFiber V_et u_fib
          (smallEtaleMuMod S n).obj ζV) = φ_app V_et u_fib ζV :=
        ConcreteCategory.congr_hom
          ((Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc φ_app _ V_et u_fib) ζV
      rw [hcomp]; apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      change (Scheme.ΓSpecIso (.of Ω)).hom (uV.appTop ((pullback.fst p₀ _).appTop
        ((Scheme.ΓSpecIso (.of B₀)).inv (AdjoinRoot.root f₀)))) = α.toMul.1.1
      rw [← ConcreteCategory.comp_apply (f := (pullback.fst p₀ (schemeToSpecInvNat S n hn)).appTop),
        ← Scheme.Hom.comp_appTop, pullback.lift_fst]
      have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom gB)) (AdjoinRoot.root f₀)
      have h2 := congrArg (Scheme.ΓSpecIso (.of Ω)).hom hnat.symm
      simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h2
      exact h2.trans (AdjoinRoot.lift_root hα_root)
  exact @asIso _ _ _ _ desc ((ConcreteCategory.isIso_iff_bijective _).mpr hbij)
@[simp]
lemma etaleStalkMuIso_hom_toPresheafFiber {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(S, ⊤)))
    (U : S.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U)
    (ζ : (smallEtaleMuMod S n).obj.obj (op U)) :
    let _ := rootsOfUnityZModModule Ω n
    let ζ' : Additive (rootsOfUnity n Γ(U.left, ⊤)) := ζ
    ((etaleStalkMuIso s n hn).hom
      ((Scheme.pointSmallEtale s).toPresheafFiber U u (smallEtaleMuMod S n).obj ζ)).toMul =
      restrictRootsOfUnity ((u.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom) n ζ'.toMul := by
  let _ := rootsOfUnityZModModule Ω n
  dsimp only [etaleStalkMuIso, asIso]
  exact congrArg Additive.toMul ((ConcreteCategory.comp_apply _ _ ζ).symm.trans
    (ConcreteCategory.congr_hom
      ((Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc
        (P := (smallEtaleMuMod S n).obj) _ _ U u) ζ))

end MuModuleAndStalks

/-! ### 2. Euler-Totient Trivialization $\mu_n^{\otimes \varphi(n)} \cong \mathbb{Z}/n\mathbb{Z}$
and Integer Tate Twists $\mu_n^{\otimes i}$ -/

section TateTwistConstruction
/-- Iterated monoidal tensor power $F^{\otimes k}$ of an étale sheaf of `Λ`-modules. -/
@[expose] def sheafTensorPower {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ℕ → Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  | 0 => 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
  | k + 1 => sheafTensorPower F k ⊗ F
/-- Additive law $F^{\otimes a} \otimes F^{\otimes b} \cong F^{\otimes (a + b)}$. -/
@[expose] def sheafTensorPowerAddIso {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (a : ℕ) :
    ∀ b : ℕ, sheafTensorPower F a ⊗ sheafTensorPower F b ≅ sheafTensorPower F (a + b)
  | 0 => ρ_ (sheafTensorPower F a)
  | b + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (sheafTensorPowerAddIso F a b) F
/-- Module-category tensor power $M^{\otimes k}$ for a `Λ`-module $M$. -/
@[expose] def moduleTensorPower {Λ : Type u} [CommRing Λ] (M : ModuleCat.{u} Λ) :
    ℕ → ModuleCat.{u} Λ
  | 0 => 𝟙_ (ModuleCat.{u} Λ)
  | k + 1 => moduleTensorPower M k ⊗ M
/-- Functoriality of `moduleTensorPower` on an isomorphism of modules. -/
@[expose] def moduleTensorPowerMapIso {Λ : Type u} [CommRing Λ] {M N : ModuleCat.{u} Λ}
    (e : M ≅ N) :
    ∀ k : ℕ, moduleTensorPower M k ≅ moduleTensorPower N k
  | 0 => Iso.refl _
  | k + 1 => tensorIso (moduleTensorPowerMapIso e k) e
/-- Stalk compatibility $(F^{\otimes k})_s \cong (F_s)^{\otimes k}$ at a geometric point $s$. -/
@[expose] def etaleStalkSheafTensorPowerIso {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ∀ k : ℕ, (etaleStalk Λ s).obj (sheafTensorPower F k) ≅
      moduleTensorPower ((etaleStalk Λ s).obj F) k
  | 0 => (Functor.Monoidal.εIso (etaleStalk Λ s)).symm
  | k + 1 => (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F k) F).symm ≪≫
      whiskerRightIso (etaleStalkSheafTensorPowerIso s F k) ((etaleStalk Λ s).obj F)
/-- Pure tensor $x^{\otimes k} \in M^{\otimes k}$ of an element $x \in M$. -/
@[expose] def moduleTensorPowerDiag {Λ : Type u} [CommRing Λ] {M : ModuleCat.{u} Λ}
    (x : M) : ∀ k : ℕ, moduleTensorPower M k
  | 0 => (1 : Λ)
  | k + 1 => moduleTensorPowerDiag x k ⊗ₜ[Λ] x
private lemma moduleTensorPowerDiag_smul {Λ : Type u} [CommRing Λ] {M : ModuleCat.{u} Λ}
    (c : Λ) (x : M) : ∀ k : ℕ, moduleTensorPowerDiag (c • x) k = c ^ k • moduleTensorPowerDiag x k
  | 0 => by
      dsimp only [moduleTensorPowerDiag]
      change (1 : Λ) = (c ^ 0 : Λ) * (1 : Λ)
      rw [pow_zero, mul_one]
  | k + 1 => by
      dsimp only [moduleTensorPowerDiag]
      rw [moduleTensorPowerDiag_smul c x k, pow_succ]
      exact TensorProduct.smul_tmul_smul (c ^ k) c (moduleTensorPowerDiag x k) x
private lemma moduleTensorPowerMapIso_diag {Λ : Type u} [CommRing Λ] {M N : ModuleCat.{u} Λ}
    (e : M ≅ N) (x : M) : ∀ k : ℕ,
      (moduleTensorPowerMapIso e k).hom (moduleTensorPowerDiag x k) =
        moduleTensorPowerDiag (e.hom x) k
  | 0 => rfl
  | k + 1 => by
      dsimp only [moduleTensorPowerMapIso, moduleTensorPowerDiag]
      change ((moduleTensorPowerMapIso e k).hom (moduleTensorPowerDiag x k)) ⊗ₜ[Λ] (e.hom x) = _
      rw [moduleTensorPowerMapIso_diag e x k]
private def presheafTensorPower {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) : ℕ → S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ
  | 0 => 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)
  | k + 1 => presheafTensorPower P k ⊗ P
private def presheafTensorPowerDiag {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {P : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ} {U : S.Etale} (x : P.obj (op U)) :
    ∀ k : ℕ, (presheafTensorPower P k).obj (op U)
  | 0 => (1 : Λ)
  | k + 1 => presheafTensorPowerDiag x k ⊗ₜ[Λ] x
private def sheafTensorPowerSectionMap {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ∀ k : ℕ, presheafTensorPower F.obj k ⟶ (sheafTensorPower F k).obj
  | 0 => toSheafify S.smallEtaleTopology _ ≫
      (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).inv.hom
  | k + 1 =>
      let prev := sheafTensorPowerSectionMap F k
      let eF : (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).obj F.obj ≅ F :=
        asIso ((sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app F)
      let eK : (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).obj
          (sheafTensorPower F k).obj ≅ sheafTensorPower F k :=
        asIso ((sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app _)
      (prev ▷ F.obj) ≫ toSheafify S.smallEtaleTopology _ ≫
        ((Functor.Monoidal.μIso (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
          (sheafTensorPower F k).obj F.obj).inv ≫ (eK.hom ⊗ₘ eF.hom)).hom
private lemma toPresheafFiber_sheafTensorPowerSectionMap {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    (U : S.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) (x : F.obj.obj (op U)) :
    ∀ k : ℕ,
      (etaleStalkSheafTensorPowerIso s F k).hom
        ((Scheme.pointSmallEtale s).toPresheafFiber U u (sheafTensorPower F k).obj
          ((sheafTensorPowerSectionMap F k).app (op U) (presheafTensorPowerDiag x k))) =
      moduleTensorPowerDiag ((Scheme.pointSmallEtale s).toPresheafFiber U u F.obj x) k
  | 0 => by
      let Φ := Scheme.pointSmallEtale s
      let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
      have hε : Φ.toPresheafFiber U u (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) =
          Functor.LaxMonoidal.ε Φ.presheafFiber := (Φ.toPresheafFiber_ε U u).symm
      have hnat : Φ.presheafFiber.map (sheafTensorPowerSectionMap F 0)
          (Φ.toPresheafFiber U u (presheafTensorPower F.obj 0) (1 : Λ)) =
          Φ.toPresheafFiber U u (sheafTensorPower F 0).obj
            ((sheafTensorPowerSectionMap F 0).app (op U) (1 : Λ)) :=
        ConcreteCategory.congr_hom
          (Φ.toPresheafFiber_naturality (sheafTensorPowerSectionMap F 0) U u) (1 : Λ)
      change (etaleStalkSheafTensorPowerIso s F 0).hom
        (Φ.toPresheafFiber U u (sheafTensorPower F 0).obj
          ((sheafTensorPowerSectionMap F 0).app (op U) (1 : Λ))) = _
      rw [← hnat]
      dsimp only [etaleStalkSheafTensorPowerIso, sheafTensorPowerSectionMap,
        presheafTensorPowerDiag, moduleTensorPowerDiag]
      have hmon : Functor.LaxMonoidal.ε Φ.presheafFiber ≫
          Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _)) ≫
          Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv ≫
          (Functor.Monoidal.εIso Φ.sheafFiber).inv = 𝟙 (𝟙_ (ModuleCat.{u} Λ)) := by
        have hinv : ((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app (𝟙_ _)).inv =
            Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _)) := rfl
        have h1 : Functor.LaxMonoidal.ε Φ.presheafFiber ≫
            Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _)) =
            Functor.LaxMonoidal.ε Φ.sheafFiber ≫ Φ.sheafFiber.map (Functor.LaxMonoidal.ε L) := by
          have h2 := ((Iso.eq_comp_inv
            ((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app (𝟙_ _))).mpr
              (NatTrans.IsMonoidal.unit
                (τ := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom))).symm
          exact (hinv ▸ h2).trans (Functor.LaxMonoidal.comp_ε L Φ.sheafFiber)
        have hCD : (Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv ≫
            (Functor.Monoidal.εIso Φ.sheafFiber).inv) ≫ (Functor.Monoidal.εIso Φ.sheafFiber).hom =
            Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply (cancel_mono (Functor.Monoidal.εIso Φ.sheafFiber).hom).mp
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hCD))).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv) h1).trans ?_)
        rw [Category.assoc, ← Φ.sheafFiber.map_comp,
          show Functor.LaxMonoidal.ε L ≫ (Functor.Monoidal.εIso L).inv = 𝟙 _ from
            (Functor.Monoidal.εIso L).hom_inv_id,
          Φ.sheafFiber.map_id, Category.comp_id, Category.id_comp]; rfl
      rw [← hε] at hmon
      have hmon' : Φ.toPresheafFiber U u (𝟙_ _) ≫
          Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _) ≫
            (Functor.Monoidal.εIso L).inv.hom) ≫
          (Functor.Monoidal.εIso Φ.sheafFiber).inv = 𝟙 _ := by
        rw [Φ.presheafFiber.map_comp]
        exact (congrArg (Φ.toPresheafFiber U u (𝟙_ _) ≫ ·)
          (Category.assoc (Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _)))
            (Φ.sheafFiber.map (Functor.Monoidal.εIso L).inv)
            (Functor.Monoidal.εIso Φ.sheafFiber).inv)).trans hmon
      exact ConcreteCategory.congr_hom hmon' (1 : Λ)
  | k + 1 => by
      let Φ := Scheme.pointSmallEtale s
      let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
      let P := presheafTensorPower F.obj k
      let G := sheafTensorPower F k
      have ih := toPresheafFiber_sheafTensorPowerSectionMap s F U u x k
      dsimp only [etaleStalkSheafTensorPowerIso, sheafTensorPowerSectionMap,
        presheafTensorPowerDiag, moduleTensorPowerDiag, Iso.trans_hom, whiskerRightIso_hom,
        ConcreteCategory.comp_apply]
      have hnat : Φ.presheafFiber.map (sheafTensorPowerSectionMap F (k + 1))
          (Φ.toPresheafFiber U u (P ⊗ F.obj) (presheafTensorPowerDiag x k ⊗ₜ[Λ] x)) =
          Φ.toPresheafFiber U u (sheafTensorPower F (k + 1)).obj
            ((sheafTensorPowerSectionMap F (k + 1)).app (op U)
              (presheafTensorPowerDiag x k ⊗ₜ[Λ] x)) :=
        ConcreteCategory.congr_hom
          (Φ.toPresheafFiber_naturality (sheafTensorPowerSectionMap F (k + 1)) U u)
          (presheafTensorPowerDiag x k ⊗ₜ[Λ] x)
      change ((etaleStalkSheafTensorPowerIso s F k).hom ▷ (etaleStalk Λ s).obj F)
        ((Functor.Monoidal.μIso (etaleStalk Λ s) G F).inv
          (Φ.toPresheafFiber U u (sheafTensorPower F (k + 1)).obj
            ((sheafTensorPowerSectionMap F (k + 1)).app (op U)
              (presheafTensorPowerDiag x k ⊗ₜ[Λ] x)))) = _
      rw [← hnat]
      have hμ := ConcreteCategory.congr_hom (Φ.tensorHom_comp_toPresheafFiber_μ U u P F.obj)
        (presheafTensorPowerDiag x k ⊗ₜ[Λ] x)
      let cG : L.obj G.obj ⟶ G := (sheafificationAdjunction S.smallEtaleTopology _).counit.app G
      let cF : L.obj F.obj ⟶ F := (sheafificationAdjunction S.smallEtaleTopology _).counit.app F
      let tail : L.obj (G.obj ⊗ F.obj) ⟶ G ⊗ F :=
        (Functor.Monoidal.μIso L G.obj F.obj).inv ≫ (cG ⊗ₘ cF)
      have hμ_step : (Φ.presheafFiber.map (sheafTensorPowerSectionMap F k) ⊗ₘ 𝟙 _) ≫
          Functor.LaxMonoidal.μ Φ.presheafFiber G.obj F.obj ≫
          Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (G.obj ⊗ F.obj)) ≫
          Φ.sheafFiber.map tail ≫ (Functor.Monoidal.μIso Φ.sheafFiber G F).inv =
          Φ.presheafFiber.map (sheafTensorPowerSectionMap F k) ⊗ₘ 𝟙 _ := by
        have hinv (Q : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) :
            ((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app Q).inv =
              Φ.presheafFiber.map (toSheafify S.smallEtaleTopology Q) := rfl
        have htri (H : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
            Φ.presheafFiber.map (toSheafify S.smallEtaleTopology H.obj) ≫
              Φ.sheafFiber.map ((sheafificationAdjunction S.smallEtaleTopology _).counit.app H) =
            𝟙 (Φ.sheafFiber.obj H) := by
          have ht : toSheafify S.smallEtaleTopology H.obj ≫
              ((sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app H).hom =
              𝟙 H.obj :=
            (sheafificationAdjunction S.smallEtaleTopology
              (ModuleCat.{u} Λ)).right_triangle_components H
          change Φ.presheafFiber.map (toSheafify S.smallEtaleTopology H.obj) ≫
            Φ.presheafFiber.map ((sheafificationAdjunction S.smallEtaleTopology _).counit.app H).hom
            = _
          rw [← Φ.presheafFiber.map_comp, ht, Φ.presheafFiber.map_id]; rfl
        have h1 : Functor.LaxMonoidal.μ Φ.presheafFiber G.obj F.obj ≫
            Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (G.obj ⊗ F.obj)) =
            (Φ.presheafFiber.map (toSheafify _ G.obj) ⊗ₘ Φ.presheafFiber.map (toSheafify _ F.obj)) ≫
              Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj G.obj) (L.obj F.obj) ≫
              Φ.sheafFiber.map (Functor.Monoidal.μIso L G.obj F.obj).hom := by
          have h2 := congrArg
            (((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app G.obj ⊗ₘ
              (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app F.obj) ≫ ·)
            ((Iso.eq_comp_inv
              ((Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app (G.obj ⊗ F.obj))).mpr
                (NatTrans.IsMonoidal.tensor
                  (τ := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom) G.obj F.obj))
          simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app,
            tensorHom_id, id_whiskerRight, Category.id_comp] at h2
          rw [hinv (G.obj ⊗ F.obj)] at h2
          exact h2.symm.trans (by rw [Functor.LaxMonoidal.comp_μ]; rfl)
        have htail : (Φ.sheafFiber.map tail ≫ (Functor.Monoidal.μIso Φ.sheafFiber G F).inv) ≫
            (Functor.Monoidal.μIso Φ.sheafFiber G F).hom = Φ.sheafFiber.map tail := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply (cancel_mono (Functor.Monoidal.μIso Φ.sheafFiber G F).hom).mp
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) htail))))).trans ?_)
        refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Φ.sheafFiber.map tail) h1).trans ?_))
        have hmid : (Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj G.obj) (L.obj F.obj) ≫
            Φ.sheafFiber.map (Functor.Monoidal.μIso L G.obj F.obj).hom) ≫
            Φ.sheafFiber.map tail =
            (Φ.sheafFiber.map cG ⊗ₘ Φ.sheafFiber.map cF) ≫
              Functor.LaxMonoidal.μ Φ.sheafFiber G F := by
          dsimp only [tail]
          rw [Category.assoc, ← Φ.sheafFiber.map_comp, Iso.hom_inv_id_assoc]
          exact (Functor.LaxMonoidal.μ_natural Φ.sheafFiber cG cF).symm
        have hcancel : (Φ.presheafFiber.map (toSheafify S.smallEtaleTopology G.obj) ⊗ₘ
            Φ.presheafFiber.map (toSheafify S.smallEtaleTopology F.obj)) ≫
            (Φ.sheafFiber.map cG ⊗ₘ Φ.sheafFiber.map cF) = 𝟙 _ :=
          (tensorHom_comp_tensorHom
            (Φ.presheafFiber.map (toSheafify S.smallEtaleTopology G.obj))
            (Φ.presheafFiber.map (toSheafify S.smallEtaleTopology F.obj))
            (Φ.sheafFiber.map cG) (Φ.sheafFiber.map cF)).trans (by
              rw [htri G, htri F]; exact id_tensorHom_id (Φ.sheafFiber.obj G) (Φ.sheafFiber.obj F))
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hmid).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Functor.LaxMonoidal.μ Φ.sheafFiber G F) hcancel).trans
            (Category.id_comp _))
      have hcomm : Functor.LaxMonoidal.μ Φ.presheafFiber P F.obj ≫
          Φ.presheafFiber.map (sheafTensorPowerSectionMap F k ▷ F.obj) =
          (Φ.presheafFiber.map (sheafTensorPowerSectionMap F k) ⊗ₘ 𝟙 _) ≫
            Functor.LaxMonoidal.μ Φ.presheafFiber G.obj F.obj := by
        rw [tensorHom_id]
        exact (Functor.LaxMonoidal.μ_natural_left Φ.presheafFiber
          (sheafTensorPowerSectionMap F k) F.obj).symm
      have hfull_mor : (Φ.toPresheafFiber U u P ⊗ₘ Φ.toPresheafFiber U u F.obj) ≫
          Functor.LaxMonoidal.μ Φ.presheafFiber P F.obj ≫
          Φ.presheafFiber.map (sheafTensorPowerSectionMap F (k + 1)) ≫
          (Functor.Monoidal.μIso Φ.sheafFiber G F).inv =
          (Φ.toPresheafFiber U u P ≫ Φ.presheafFiber.map (sheafTensorPowerSectionMap F k)) ⊗ₘ
            Φ.toPresheafFiber U u F.obj := by
        have hmap : Φ.presheafFiber.map (sheafTensorPowerSectionMap F (k + 1)) ≫
            (Functor.Monoidal.μIso Φ.sheafFiber G F).inv =
            Φ.presheafFiber.map (sheafTensorPowerSectionMap F k ▷ F.obj) ≫
            Φ.presheafFiber.map (toSheafify S.smallEtaleTopology (G.obj ⊗ F.obj)) ≫
            Φ.sheafFiber.map tail ≫ (Functor.Monoidal.μIso Φ.sheafFiber G F).inv := by
          change Φ.presheafFiber.map ((sheafTensorPowerSectionMap F k ▷ F.obj) ≫
            toSheafify S.smallEtaleTopology (G.obj ⊗ F.obj) ≫ tail.hom) ≫ _ = _
          rw [Φ.presheafFiber.map_comp, Φ.presheafFiber.map_comp]
          exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
        refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hmap)).trans ?_
        refine (congrArg ((Φ.toPresheafFiber U u P ⊗ₘ Φ.toPresheafFiber U u F.obj) ≫ ·)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcomm).trans
            ((Category.assoc _ _ _).trans hμ_step)))).trans ?_
        exact (tensorHom_comp_tensorHom (Φ.toPresheafFiber U u P) (Φ.toPresheafFiber U u F.obj)
          (Φ.presheafFiber.map (sheafTensorPowerSectionMap F k))
          (𝟙 (Φ.presheafFiber.obj F.obj))).trans (by rw [Category.comp_id])
      have hfull : (Functor.Monoidal.μIso (etaleStalk Λ s) G F).inv
          (Φ.presheafFiber.map (sheafTensorPowerSectionMap F (k + 1))
            (Φ.toPresheafFiber U u (P ⊗ F.obj) (presheafTensorPowerDiag x k ⊗ₜ[Λ] x))) =
          (Φ.presheafFiber.map (sheafTensorPowerSectionMap F k)
            (Φ.toPresheafFiber U u P (presheafTensorPowerDiag x k))) ⊗ₜ[Λ]
            (Φ.toPresheafFiber U u F.obj x) := by
        have h := ConcreteCategory.congr_hom hfull_mor (presheafTensorPowerDiag x k ⊗ₜ[Λ] x)
        simp only [ConcreteCategory.comp_apply] at h hμ
        rw [hμ] at h; exact h
      rw [hfull]
      have hnatk : Φ.presheafFiber.map (sheafTensorPowerSectionMap F k)
          (Φ.toPresheafFiber U u P (presheafTensorPowerDiag x k)) =
          Φ.toPresheafFiber U u G.obj
            ((sheafTensorPowerSectionMap F k).app (op U) (presheafTensorPowerDiag x k)) :=
        ConcreteCategory.congr_hom
          (Φ.toPresheafFiber_naturality (sheafTensorPowerSectionMap F k) U u)
          (presheafTensorPowerDiag x k)
      change (etaleStalkSheafTensorPowerIso s F k).hom _ ⊗ₜ[Λ] _ = _
      rw [hnatk, ih]; rfl
/-- Every separably closed field in which $n$ is invertible contains a primitive $n$-th root of
unity. -/
lemma exists_isPrimitiveRoot_of_isSepClosed {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) : ∃ ζ : Ω, IsPrimitiveRoot ζ n := by
  have hsep : (Polynomial.cyclotomic n Ω).Separable := separable_cyclotomic_of_isUnit n hn
  have hdeg : 0 < (Polynomial.cyclotomic n Ω).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]
    exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨ζ, hζ⟩ := IsSepClosed.exists_root (Polynomial.cyclotomic n Ω) (by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero n Ω)]
    exact_mod_cast hdeg.ne') hsep
  have : NeZero (n : Ω) := ⟨hn.ne_zero⟩
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩
private lemma rootsOfUnity_tensorPower_totient_eq {Ω : Type u} [Field Ω]
    (n : ℕ) [NeZero n] {ζ₁ ζ₂ : rootsOfUnity n Ω}
    (h₁ : IsPrimitiveRoot (ζ₁.1 : Ω) n) (h₂ : IsPrimitiveRoot (ζ₂.1 : Ω) n) :
    let _ := rootsOfUnityZModModule Ω n
    moduleTensorPowerDiag (Λ := ZModLift n)
      (M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)))
      (Additive.ofMul ζ₁) (Nat.totient n) =
    moduleTensorPowerDiag (Λ := ZModLift n)
      (M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)))
      (Additive.ofMul ζ₂) (Nat.totient n) := by
  let _ := rootsOfUnityZModModule Ω n
  obtain ⟨k, _, hcop, hk⟩ := (h₁.isPrimitiveRoot_iff).mp h₂
  have hζ2_raw : Additive.ofMul ζ₂ = (ULift.up (k : ZMod n) : ZModLift n) • Additive.ofMul ζ₁ := by
    apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    have hsmul : ((ULift.up (k : ZMod n) : ZModLift n) • Additive.ofMul ζ₁).toMul = ζ₁ ^ k := by
      have hc : (ULift.up (k : ZMod n) : ZModLift n) = (k : ZModLift n) := rfl
      rw [hc, Nat.cast_smul_eq_nsmul, toMul_nsmul]; rfl
    rw [hsmul]; simpa [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using hk.symm
  let m₁ : ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)) := Additive.ofMul ζ₁
  let m₂ : ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)) := Additive.ofMul ζ₂
  have hζ2 : m₂ = (ULift.up (k : ZMod n) : ZModLift n) • m₁ := hζ2_raw
  change moduleTensorPowerDiag m₁ (Nat.totient n) = moduleTensorPowerDiag m₂ (Nat.totient n)
  rw [hζ2, moduleTensorPowerDiag_smul]
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop
  have hpow : (ULift.up (k : ZMod n) : ZModLift n) ^ Nat.totient n = 1 := by
    apply ULift.ext
    change (k : ZMod n) ^ Nat.totient n = 1
    have hu : (u : ZMod n) = (k : ZMod n) := ZMod.coe_unitOfCoprime k hcop
    rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient u, Units.val_one]
  rw [hpow, one_smul]
private def rootsOfUnityFreeIsoOfPrimitiveRoot {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    {ζ : rootsOfUnity n Ω} (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    let _ := rootsOfUnityZModModule Ω n
    ModuleCat.of (ZModLift n) (ZModLift n) ≅
      ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)) := by
  let _ := rootsOfUnityZModModule Ω n
  let φ : ZModLift n →ₗ[ZModLift n] Additive (rootsOfUnity n Ω) :=
    LinearMap.toSpanSingleton (ZModLift n) _ (Additive.ofMul ζ)
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro c hc
      apply ULift.ext
      have hpow : (ζ.1 : Ω) ^ c.down.val = 1 := by
        have h1 : (c • Additive.ofMul ζ).toMul = 1 := congrArg Additive.toMul hc
        have h2 : (c • Additive.ofMul ζ).toMul = ζ ^ c.down.val := by
          conv_lhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul]
          rfl
        rw [h2] at h1
        have := congrArg (fun a : rootsOfUnity n Ω ↦ (a.1 : Ω)) h1
        simpa [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using this
      have hdvd : n ∣ c.down.val := hζ.dvd_of_pow_eq_one c.down.val hpow
      have hlt : c.down.val < n := ZMod.val_lt c.down
      have hz : c.down.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero c.down).mp hz
    · intro x
      have hx : (x.toMul.1 : Ω) ^ n = 1 := (mem_rootsOfUnity' n _).mp x.toMul.2
      obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hx
      refine ⟨ULift.up (k : ZMod n), ?_⟩
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      have h2 : ((ULift.up (k : ZMod n) : ZModLift n) • Additive.ofMul ζ).toMul = ζ ^ k := by
        have hc : (ULift.up (k : ZMod n) : ZModLift n) = (k : ZModLift n) := rfl
        rw [hc, Nat.cast_smul_eq_nsmul]; rfl
      change ((ULift.up (k : ZMod n) : ZModLift n) • Additive.ofMul ζ).toMul.1.1 = x.toMul.1.1
      rw [h2, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, hk]
  exact @asIso _ _ _ _ (ModuleCat.ofHom φ) ((ConcreteCategory.isIso_iff_bijective _).mpr hbij)
private def moduleTensorPowerUnitIso (Λ : Type u) [CommRing Λ] :
    ∀ k : ℕ, 𝟙_ (ModuleCat.{u} Λ) ≅ moduleTensorPower (𝟙_ (ModuleCat.{u} Λ)) k
  | 0 => Iso.refl _
  | k + 1 => (ρ_ (𝟙_ (ModuleCat.{u} Λ))).symm ≪≫
      whiskerRightIso (moduleTensorPowerUnitIso Λ k) (𝟙_ (ModuleCat.{u} Λ))
private lemma moduleTensorPowerUnitIso_hom_one (Λ : Type u) [CommRing Λ] :
    ∀ k : ℕ, (moduleTensorPowerUnitIso Λ k).hom (1 : Λ) =
      moduleTensorPowerDiag (Λ := Λ) (M := 𝟙_ (ModuleCat.{u} Λ)) (1 : Λ) k
  | 0 => rfl
  | k + 1 => by
      dsimp only [moduleTensorPowerUnitIso, moduleTensorPowerDiag, Iso.trans_hom,
        whiskerRightIso_hom, ConcreteCategory.comp_apply]
      change ((moduleTensorPowerUnitIso Λ k).hom (1 : Λ)) ⊗ₜ[Λ] (1 : Λ) = _
      rw [moduleTensorPowerUnitIso_hom_one Λ k]
private def smallEtaleMuPowTotientData (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) :
    { e : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n))) ≅
        sheafTensorPower (smallEtaleMuMod S n) (Nat.totient n) //
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
        (ζ : rootsOfUnity n Ω), IsPrimitiveRoot (ζ.1 : Ω) n →
        let _ := rootsOfUnityZModModule Ω n
        ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
          (etaleStalk (ZModLift n) s).map e.hom ≫
          (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) (Nat.totient n)).hom ≫
          (moduleTensorPowerMapIso (etaleStalkMuIso s n hn) (Nat.totient n)).hom)
            (1 : ZModLift n) =
        moduleTensorPowerDiag (Λ := ZModLift n)
          (M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)))
          (Additive.ofMul ζ) (Nat.totient n) } := by
  let Λ := ZModLift.{u} n
  let μ := smallEtaleMuMod S n
  let F := sheafTensorPower μ (Nat.totient n)
  let R₀ := invNatBaseRing.{u} n
  let Φ := Polynomial.cyclotomic n R₀
  let B₀ := AdjoinRoot Φ
  have hmon : Φ.Monic := Polynomial.cyclotomic.monic n R₀
  have hsep : Φ.Separable := separable_cyclotomic_of_isUnit n (isUnit_natCast_invNatBaseRing.{u} n)
  have het : Algebra.Etale R₀ B₀ := by
    have := hmon.isStandardEtale_adjoinRoot hsep; infer_instance
  have hff : Module.FaithfullyFlat R₀ B₀ := by
    cases subsingleton_or_nontrivial R₀
    · have : Module.Free R₀ B₀ := Module.Free.of_basis (AdjoinRoot.powerBasis' hmon).basis
      exact ⟨fun m hm ↦ False.elim (hm.ne_top (Subsingleton.elim m ⊤))⟩
    · exact hmon.faithfullyFlat_adjoinRoot (by
        rw [Polynomial.natDegree_cyclotomic]
        exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  let p₀ : Spec (.of B₀) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀))
  have : Etale p₀ := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr het)
  have : Surjective p₀ := ((flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr hff)).2
  let U : Scheme.{u} := pullback p₀ (schemeToSpecInvNat S n hn)
  let pU : U ⟶ S := pullback.snd p₀ (schemeToSpecInvNat S n hn)
  have : Etale pU := MorphismProperty.pullback_snd _ _ inferInstance
  have : Surjective pU := inferInstance
  let U_et : S.Etale := Scheme.Etale.mk pU
  let r₀ : B₀ := AdjoinRoot.root Φ
  have hr₀_pow : r₀ ^ n = 1 :=
    Polynomial.isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors_self n (NeZero.ne n))
      (by
        change Polynomial.eval r₀ (Polynomial.cyclotomic n B₀) = 0
        rw [show Polynomial.cyclotomic n B₀ = Φ.map (algebraMap R₀ B₀) from
          (Polynomial.map_cyclotomic n (algebraMap R₀ B₀)).symm, Polynomial.eval_map]
        exact AdjoinRoot.eval₂_root Φ)
  let u₀ : B₀ˣ := Units.mkOfMulEqOne r₀ (r₀ ^ (n - 1))
    (by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n)), hr₀_pow])
  have hu₀_mem : u₀ ∈ rootsOfUnity n B₀ := by rw [mem_rootsOfUnity']; exact hr₀_pow
  let ζU_raw : Additive (rootsOfUnity n Γ(U_et.left, ⊤)) := Additive.ofMul
    (restrictRootsOfUnity (((Scheme.ΓSpecIso (.of B₀)).inv ≫ (pullback.fst p₀ _).appTop).hom) n
      ⟨u₀, hu₀_mem⟩)
  let ζU : μ.obj.obj (op U_et) := ζU_raw
  let tU : F.obj.obj (op U_et) :=
    (sheafTensorPowerSectionMap μ (Nat.totient n)).app (op U_et)
      (presheafTensorPowerDiag ζU (Nat.totient n))
  have hgerm_gen (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
      (u : (Scheme.pointSmallEtale s).fiber.obj U_et) :
      let _ := rootsOfUnityZModModule Ω n
      let e := etaleStalkSheafTensorPowerIso s μ (Nat.totient n) ≪≫
        moduleTensorPowerMapIso (etaleStalkMuIso s n hn) (Nat.totient n)
      let α : rootsOfUnity n Ω :=
        restrictRootsOfUnity ((u.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom) n ζU_raw.toMul
      IsPrimitiveRoot (α.1 : Ω) n ∧
      e.hom ((Scheme.pointSmallEtale s).toPresheafFiber U_et u F.obj tU) =
        moduleTensorPowerDiag (Λ := Λ)
          (M := ModuleCat.of Λ (Additive (rootsOfUnity n Ω)))
          (Additive.ofMul α) (Nat.totient n) := by
    let _ := rootsOfUnityZModModule Ω n
    dsimp only
    let e := etaleStalkSheafTensorPowerIso s μ (Nat.totient n) ≪≫
      moduleTensorPowerMapIso (etaleStalkMuIso s n hn) (Nat.totient n)
    let α : rootsOfUnity n Ω :=
      restrictRootsOfUnity ((u.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom) n ζU_raw.toMul
    have hprim : IsPrimitiveRoot (α.1 : Ω) n := by
      have hns : IsUnit (n : Ω) := by
        simpa only [map_natCast] using
          (isUnit_natCast_of_hom s hn).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
      have : NeZero (n : Ω) := ⟨hns.ne_zero⟩
      rw [← Polynomial.isRoot_cyclotomic_iff]
      let ψ : B₀ →+* Ω :=
        ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (pullback.fst p₀ _).appTop ≫
          u.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom
      have h0 : Polynomial.eval₂ (ψ.comp (algebraMap R₀ B₀)) (ψ r₀) Φ = 0 := by
        rw [← Polynomial.hom_eval₂ Φ (algebraMap R₀ B₀) ψ r₀]
        change ψ (Polynomial.eval₂ (AdjoinRoot.of Φ) (AdjoinRoot.root Φ) Φ) = 0
        rw [AdjoinRoot.eval₂_root Φ, map_zero]
      change Polynomial.eval (ψ r₀) (Polynomial.cyclotomic n Ω) = 0
      rw [show Polynomial.cyclotomic n Ω = Φ.map (ψ.comp (algebraMap R₀ B₀)) from
        (Polynomial.map_cyclotomic n (ψ.comp (algebraMap R₀ B₀))).symm, Polynomial.eval_map]
      exact h0
    refine ⟨hprim, ?_⟩
    dsimp only [e, tU, Iso.trans_hom]
    change (moduleTensorPowerMapIso (etaleStalkMuIso s n hn) (Nat.totient n)).hom
      ((etaleStalkSheafTensorPowerIso s μ (Nat.totient n)).hom
        ((Scheme.pointSmallEtale s).toPresheafFiber U_et u F.obj
          ((sheafTensorPowerSectionMap μ (Nat.totient n)).app (op U_et)
            (presheafTensorPowerDiag ζU (Nat.totient n))))) = _
    rw [toPresheafFiber_sheafTensorPowerSectionMap s μ U_et u ζU (Nat.totient n)]
    have hα : (etaleStalkMuIso s n hn).hom
        ((Scheme.pointSmallEtale s).toPresheafFiber U_et u μ.obj ζU) = Additive.ofMul α :=
      Additive.toMul.injective (etaleStalkMuIso_hom_toPresheafFiber s n hn U_et u ζU)
    exact (moduleTensorPowerMapIso_diag (etaleStalkMuIso s n hn) _ (Nat.totient n)).trans
      (congrArg (fun z ↦ moduleTensorPowerDiag (Λ := Λ)
        (M := ModuleCat.of Λ (Additive (rootsOfUnity n Ω))) z (Nat.totient n)) hα)
  have hcov : Sieve.ofArrows (fun _ : Unit ↦ U_et)
      (fun _ ↦ (Scheme.Etale.mkIdTerminal S).from U_et) ∈
      S.smallEtaleTopology (Scheme.Etale.mk (𝟙 S)) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    have hp : ((Scheme.Etale.mkIdTerminal S).from U_et).left = pU :=
      (Category.comp_id _).symm.trans
        (Over.w ((Scheme.Etale.forget S).map ((Scheme.Etale.mkIdTerminal S).from U_et)))
    intro x; obtain ⟨y, hy⟩ := (inferInstance : Surjective pU).surj x
    exact Set.mem_iUnion.mpr ⟨(), y, by rw [hp]; exact hy⟩
  have hsh : Presieve.IsSheaf S.smallEtaleTopology
      (F.obj ⋙ CategoryTheory.forget (ModuleCat.{u} Λ)) :=
    have := Scheme.hasSheafCompose_smallEtaleTopology S (CategoryTheory.forget (ModuleCat.{u} Λ))
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose S.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u} Λ))).obj F).property
  have hexists_lift : ∀ {V : S.Etale} {f : V ⟶ Scheme.Etale.mk (𝟙 S)},
      (Sieve.ofArrows (fun _ : Unit ↦ U_et)
        (fun _ ↦ (Scheme.Etale.mkIdTerminal S).from U_et)) f →
      ∃ g : V ⟶ U_et, g ≫ (Scheme.Etale.mkIdTerminal S).from U_et = f := by
    rintro V f ⟨_, g, _, ⟨⟨⟩⟩, hgf⟩; exact ⟨g, hgf⟩
  let fam : Presieve.FamilyOfElements (F.obj ⋙ CategoryTheory.forget (ModuleCat.{u} Λ))
      (Sieve.ofArrows (fun _ : Unit ↦ U_et)
        (fun _ ↦ (Scheme.Etale.mkIdTerminal S).from U_et)).arrows :=
    fun V f hf ↦ F.obj.map (hexists_lift hf).choose.op tU
  have hfam_eq (V : S.Etale) (f : V ⟶ Scheme.Etale.mk (𝟙 S))
      (hf : (Sieve.ofArrows (fun _ : Unit ↦ U_et)
        (fun _ ↦ (Scheme.Etale.mkIdTerminal S).from U_et)) f)
      (g : V ⟶ U_et) : fam f hf = F.obj.map g.op tU := by
    refine eq_of_forall_toPresheafFiber_eq F V _ _ fun Ω _ _ q ↦ ?_
    let sV : Spec (.of Ω) ⟶ S := q ≫ V.hom
    let q_fib : (Scheme.pointSmallEtale sV).fiber.obj V := Over.homMk q rfl
    let u₁ := (Scheme.pointSmallEtale sV).fiber.map (hexists_lift hf).choose q_fib
    let u₂ := (Scheme.pointSmallEtale sV).fiber.map g q_fib
    have hp₁ := ConcreteCategory.congr_hom
      ((Scheme.pointSmallEtale sV).toPresheafFiber_w (hexists_lift hf).choose q_fib F.obj) tU
    have hp₂ := ConcreteCategory.congr_hom
      ((Scheme.pointSmallEtale sV).toPresheafFiber_w g q_fib F.obj) tU
    obtain ⟨h1, he1⟩ := hgerm_gen Ω sV u₁
    obtain ⟨h2, he2⟩ := hgerm_gen Ω sV u₂
    have heq := rootsOfUnity_tensorPower_totient_eq n h1 h2
    dsimp only [fam]; rw [ConcreteCategory.comp_apply] at hp₁ hp₂; rw [hp₁, hp₂]
    let _ := rootsOfUnityZModModule Ω n
    let e := etaleStalkSheafTensorPowerIso sV μ (Nat.totient n) ≪≫
      moduleTensorPowerMapIso (etaleStalkMuIso sV n hn) (Nat.totient n)
    exact ((ConcreteCategory.bijective_of_isIso e.hom).1 (he1.trans (heq.trans he2.symm)))
  have hcompat : Presieve.FamilyOfElements.Compatible fam := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ _
    have hmap {A : S.Etale} (a : W ⟶ A) (b : A ⟶ U_et) :
        F.obj.map a.op (F.obj.map b.op tU) = F.obj.map (a ≫ b).op tU := by
      rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply]
    change F.obj.map g₁.op (F.obj.map (hexists_lift hf₁).choose.op tU) =
      F.obj.map g₂.op (F.obj.map (hexists_lift hf₂).choose.op tU)
    rw [hmap, hmap]
    refine eq_of_forall_toPresheafFiber_eq F W _ _ fun Ω _ _ q ↦ ?_
    let sW : Spec (.of Ω) ⟶ S := q ≫ W.hom
    let q_fib : (Scheme.pointSmallEtale sW).fiber.obj W := Over.homMk q rfl
    let u₁ := (Scheme.pointSmallEtale sW).fiber.map (g₁ ≫ (hexists_lift hf₁).choose) q_fib
    let u₂ := (Scheme.pointSmallEtale sW).fiber.map (g₂ ≫ (hexists_lift hf₂).choose) q_fib
    have hp₁ := ConcreteCategory.congr_hom
      ((Scheme.pointSmallEtale sW).toPresheafFiber_w (g₁ ≫ (hexists_lift hf₁).choose) q_fib F.obj)
      tU
    have hp₂ := ConcreteCategory.congr_hom
      ((Scheme.pointSmallEtale sW).toPresheafFiber_w (g₂ ≫ (hexists_lift hf₂).choose) q_fib F.obj)
      tU
    obtain ⟨h1, he1⟩ := hgerm_gen Ω sW u₁
    obtain ⟨h2, he2⟩ := hgerm_gen Ω sW u₂
    have heq := rootsOfUnity_tensorPower_totient_eq n h1 h2
    rw [ConcreteCategory.comp_apply] at hp₁ hp₂; rw [hp₁, hp₂]
    let _ := rootsOfUnityZModModule Ω n
    let e := etaleStalkSheafTensorPowerIso sW μ (Nat.totient n) ≪≫
      moduleTensorPowerMapIso (etaleStalkMuIso sW n hn) (Nat.totient n)
    exact ((ConcreteCategory.bijective_of_isIso e.hom).1 (he1.trans (heq.trans he2.symm)))
  have hglue := hsh _ hcov fam hcompat
  let tS : F.obj.obj (op (Scheme.Etale.mk (𝟙 S))) := hglue.choose
  have htS : Presieve.FamilyOfElements.IsAmalgamation fam tS := hglue.choose_spec.1
  have htS_U : F.obj.map ((Scheme.Etale.mkIdTerminal S).from U_et).op tS = tU := by
    have hmem : (Sieve.ofArrows (fun _ : Unit ↦ U_et)
        (fun _ ↦ (Scheme.Etale.mkIdTerminal S).from U_et))
        ((Scheme.Etale.mkIdTerminal S).from U_et) :=
      ⟨U_et, 𝟙 U_et, _, Presieve.ofArrows.mk (), Category.id_comp _⟩
    exact (htS ((Scheme.Etale.mkIdTerminal S).from U_et) hmem).trans
      ((hfam_eq U_et _ hmem (𝟙 U_et)).trans (by simp))
  let cPre : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ F.obj :=
    { app V := ModuleCat.ofHom
        (LinearMap.toSpanSingleton Λ (F.obj.obj V)
          (F.obj.map ((Scheme.Etale.mkIdTerminal S).from V.unop).op tS))
      naturality {V W} g := ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
        let r' : Λ := r
        change r' • F.obj.map ((Scheme.Etale.mkIdTerminal S).from W.unop).op tS =
          F.obj.map g (r' • F.obj.map ((Scheme.Etale.mkIdTerminal S).from V.unop).op tS)
        rw [map_smul, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← Quiver.Hom.op_unop g,
          ← op_comp]
        have hterm : g.unop ≫ (Scheme.Etale.mkIdTerminal S).from V.unop =
            (Scheme.Etale.mkIdTerminal S).from W.unop :=
          (Scheme.Etale.mkIdTerminal S).hom_ext _ _
        rw [hterm] }
  let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let φ : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ F :=
    (Functor.Monoidal.εIso L).hom ≫
      ((sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv _ _).symm cPre
  have hstalk_val (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
      let _ := rootsOfUnityZModModule Ω n
      let eTarget := etaleStalkSheafTensorPowerIso s μ (Nat.totient n) ≪≫
        moduleTensorPowerMapIso (etaleStalkMuIso s n hn) (Nat.totient n)
      ∃ α : rootsOfUnity n Ω, IsPrimitiveRoot (α.1 : Ω) n ∧
        ((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
          (etaleStalk Λ s).map φ ≫ eTarget.hom) (1 : Λ) =
        moduleTensorPowerDiag (Λ := Λ)
          (M := ModuleCat.of Λ (Additive (rootsOfUnity n Ω)))
          (Additive.ofMul α) (Nat.totient n) := by
    let _ := rootsOfUnityZModModule Ω n
    have hns : IsUnit (n : Ω) := by
      simpa only [map_natCast] using
        (isUnit_natCast_of_hom s hn).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isSepClosed n hns
    let rS : R₀ →+* Ω :=
      ((s ≫ schemeToSpecInvNat S n hn).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom.comp
        (Scheme.ΓSpecIso (.of R₀)).inv.hom
    have hζ_root : Polynomial.eval₂ rS ζ Φ = 0 := by
      have : NeZero (n : Ω) := ⟨hns.ne_zero⟩
      have hr : Polynomial.eval ζ (Polynomial.cyclotomic n Ω) = 0 :=
        Polynomial.isRoot_cyclotomic_iff.mpr hζ
      rw [show Polynomial.cyclotomic n Ω = Φ.map rS from (Polynomial.map_cyclotomic n rS).symm,
        Polynomial.eval_map] at hr
      exact hr
    let gB : B₀ →+* Ω := AdjoinRoot.lift rS ζ hζ_root
    let uLift : Spec (.of Ω) ⟶ U := pullback.lift (Spec.map (CommRingCat.ofHom gB)) s <| by
      rw [← Spec.map_comp]; refine spec_hom_ext_of_appTop fun x ↦ ?_
      have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap R₀ B₀) ≫ CommRingCat.ofHom gB)) x
      have h1 : (Scheme.ΓSpecIso (.of Ω)).hom ((Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀) ≫
          CommRingCat.ofHom gB)).appTop ((Scheme.ΓSpecIso (.of R₀)).inv x)) =
          gB (algebraMap R₀ B₀ x) := by
        have h2 := congrArg (Scheme.ΓSpecIso (.of Ω)).hom hnat.symm
        simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h2
        exact h2
      rw [h1]; exact AdjoinRoot.lift_of _
    let u_fib : (Scheme.pointSmallEtale s).fiber.obj U_et :=
      Over.homMk uLift (pullback.lift_snd _ _ _)
    obtain ⟨hprim, hgerm⟩ := hgerm_gen Ω s u_fib
    let α : rootsOfUnity n Ω :=
      restrictRootsOfUnity ((u_fib.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom) n ζU_raw.toMul
    refine ⟨α, hprim, ?_⟩
    have h1 : ((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫ (etaleStalk Λ s).map φ) (1 : Λ) =
        (Scheme.pointSmallEtale s).toPresheafFiber U_et u_fib F.obj tU := by
      let Φs := Scheme.pointSmallEtale s
      have hcomp_cPre : (Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫ (etaleStalk Λ s).map φ =
          Functor.LaxMonoidal.ε Φs.presheafFiber ≫ Φs.presheafFiber.map cPre := by
        dsimp only [φ]; rw [Functor.map_comp, ← Category.assoc]
        have hunit := NatTrans.IsMonoidal.unit
          (τ := (Φs.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).hom)
        have hε' : (Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
            Φs.sheafFiber.map (Functor.Monoidal.εIso L).hom =
            Functor.LaxMonoidal.ε Φs.presheafFiber ≫
              Φs.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _)) := by
          have hinv : (Φs.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app (𝟙_ _) =
              Φs.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _)) := rfl
          have h2 := (Iso.eq_comp_inv
            ((Φs.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app (𝟙_ _))).mpr hunit
          exact (Functor.LaxMonoidal.comp_ε L Φs.sheafFiber).symm.trans (hinv ▸ h2)
        rw [hε']
        change (Functor.LaxMonoidal.ε Φs.presheafFiber ≫
          Φs.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _))) ≫
          Φs.presheafFiber.map (((sheafificationAdjunction S.smallEtaleTopology
            (ModuleCat.{u} Λ)).homEquiv _ F).symm cPre).hom = _
        rw [Category.assoc, ← Φs.presheafFiber.map_comp]
        have htri := (sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv_unit
          (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) F
          (((sheafificationAdjunction S.smallEtaleTopology _).homEquiv _ _).symm cPre)
        rw [Equiv.apply_symm_apply] at htri
        exact congrArg (Functor.LaxMonoidal.ε Φs.presheafFiber ≫ Φs.presheafFiber.map ·) htri.symm
      rw [hcomp_cPre, Φs.toPresheafFiber_ε U_et u_fib]
      have hnat : Φs.presheafFiber.map cPre
          (Φs.toPresheafFiber U_et u_fib (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) (1 : Λ)) =
          Φs.toPresheafFiber U_et u_fib F.obj (cPre.app (op U_et) (1 : Λ)) :=
        ConcreteCategory.congr_hom (Φs.toPresheafFiber_naturality cPre U_et u_fib) (1 : Λ)
      change Φs.presheafFiber.map cPre
        (Φs.toPresheafFiber U_et u_fib (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) (1 : Λ)) = _
      rw [hnat]
      change Φs.toPresheafFiber U_et u_fib F.obj ((1 : Λ) • F.obj.map _ tS) = _
      rw [one_smul, htS_U]
    simp only [ConcreteCategory.comp_apply] at h1 ⊢
    rw [h1, hgerm]
  have hφ_iso : IsIso φ := by
    refine isIso_of_forall_isIso_etaleStalk φ fun Ω _ _ s ↦ ?_
    let _ := rootsOfUnityZModModule Ω n
    obtain ⟨α, hprim, hval⟩ := hstalk_val Ω s
    let eTarget := etaleStalkSheafTensorPowerIso s μ (Nat.totient n) ≪≫
      moduleTensorPowerMapIso (etaleStalkMuIso s n hn) (Nat.totient n)
    let eFree := moduleTensorPowerUnitIso Λ (Nat.totient n) ≪≫
      moduleTensorPowerMapIso (rootsOfUnityFreeIsoOfPrimitiveRoot n hprim) (Nat.totient n)
    have hcomp : (Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
        (etaleStalk Λ s).map φ ≫ eTarget.hom = eFree.hom := by
      refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
      have hmap1 : (((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
          (etaleStalk Λ s).map φ ≫ eTarget.hom) (1 : Λ)) = eFree.hom (1 : Λ) := by
        have h1 : eFree.hom (1 : Λ) = moduleTensorPowerDiag (Λ := Λ)
            (M := ModuleCat.of Λ (Additive (rootsOfUnity n Ω)))
            (Additive.ofMul α) (Nat.totient n) := by
          change (moduleTensorPowerMapIso (rootsOfUnityFreeIsoOfPrimitiveRoot n hprim)
              (Nat.totient n)).hom
            ((moduleTensorPowerUnitIso Λ (Nat.totient n)).hom (1 : Λ)) = _
          rw [moduleTensorPowerUnitIso_hom_one]
          exact (moduleTensorPowerMapIso_diag (rootsOfUnityFreeIsoOfPrimitiveRoot n hprim) (1 : Λ)
            (Nat.totient n)).trans
            (congrArg (fun z ↦ moduleTensorPowerDiag (Λ := Λ)
              (M := ModuleCat.of Λ (Additive (rootsOfUnity n Ω))) z (Nat.totient n))
              (one_smul Λ (Additive.ofMul α)))
        exact hval.trans h1.symm
      have hr : r = (r : Λ) • (1 : Λ) := by change (r : Λ) = (r : Λ) * (1 : Λ); rw [mul_one]
      conv_lhs => rw [hr]
      conv_rhs => rw [hr]
      rw [map_smul, map_smul, hmap1]
    have hcomp_iso : IsIso ((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
        (etaleStalk Λ s).map φ ≫ eTarget.hom) := hcomp ▸ inferInstance
    have : IsIso ((etaleStalk Λ s).map φ ≫ eTarget.hom) :=
      IsIso.of_isIso_comp_left (Functor.Monoidal.εIso (etaleStalk Λ s)).hom _
    exact IsIso.of_isIso_comp_right _ eTarget.hom
  refine ⟨@asIso _ _ _ _ φ hφ_iso, fun Ω _ _ s ζ hζ ↦ ?_⟩
  obtain ⟨α, hprim, hval⟩ := hstalk_val Ω s
  simpa [Category.assoc] using hval.trans (rootsOfUnity_tensorPower_totient_eq n hprim hζ)
/-- **Canonical Euler-totient trivialization**
$(\mathbb{Z}/n\mathbb{Z})_S \cong \mu_n^{\otimes \varphi(n)}$ on $S_{\mathrm{ét}}$ whenever
$n \ge 1$ is invertible in $\Gamma(S, \mathcal{O}_S)$. -/
def smallEtaleMuPowTotientIso (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) :
    𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n))) ≅
      sheafTensorPower (smallEtaleMuMod S n) (Nat.totient n) :=
  (smallEtaleMuPowTotientData S n hn).1
/-- On every geometric stalk, `smallEtaleMuPowTotientIso` sends $1 \in \mathbb{Z}/n\mathbb{Z}$ to
$\zeta^{\otimes \varphi(n)}$ for any primitive $n$-th root of unity $\zeta$. -/
theorem etaleStalk_smallEtaleMuPowTotientIso_hom (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    let _ := rootsOfUnityZModModule Ω n
    ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
      (etaleStalk (ZModLift n) s).map (smallEtaleMuPowTotientIso S n hn).hom ≫
      (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) (Nat.totient n)).hom ≫
      (moduleTensorPowerMapIso (etaleStalkMuIso s n hn) (Nat.totient n)).hom)
        (1 : ZModLift n) =
    moduleTensorPowerDiag (Λ := ZModLift n)
      (M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω)))
      (Additive.ofMul ζ) (Nat.totient n) :=
  (smallEtaleMuPowTotientData S n hn).2 Ω s ζ hζ
/-- Canonical non-negative tensor-power exponent realizing the integer Tate twist
$\mu_n^{\otimes i}$ via $\mu_n^{\otimes \varphi(n)} \cong \mathbb{Z}/n\mathbb{Z}$. -/
@[expose] def tateTwistExponent (n : ℕ) : ℤ → ℕ
  | Int.ofNat k => k
  | Int.negSucc k => (Nat.totient n - 1) * (k + 1)
/-- Totient-cancellation multiplicity relating `tateTwistExponent n i + tateTwistExponent n j`
to `tateTwistExponent n (i + j)`. -/
@[expose] def tateTwistQuotient : ℤ → ℤ → ℕ
  | Int.ofNat _, Int.ofNat _ => 0
  | Int.negSucc _, Int.negSucc _ => 0
  | Int.ofNat a, Int.negSucc b => min a (b + 1)
  | Int.negSucc a, Int.ofNat b => min b (a + 1)
/-- Arithmetic identity `tateTwistExponent n i + tateTwistExponent n j =
tateTwistExponent n (i + j) + tateTwistQuotient i j * Nat.totient n`. -/
lemma tateTwistExponent_add (n : ℕ) [NeZero n] (i j : ℤ) :
    tateTwistExponent n i + tateTwistExponent n j =
      tateTwistExponent n (i + j) + tateTwistQuotient i j * Nat.totient n := by
  have hφ : 1 ≤ Nat.totient n := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  cases i with
  | ofNat a => cases j with
      | ofNat b =>
          change a + b = tateTwistExponent n (Int.ofNat (a + b)) + 0 * Nat.totient n
          simp [tateTwistExponent]
      | negSucc b =>
          dsimp only [tateTwistExponent, tateTwistQuotient]; by_cases h : b + 1 ≤ a
          · rw [show Int.ofNat a + Int.negSucc b = Int.ofNat (a - (b + 1)) by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega,
              min_eq_right h]; dsimp only [tateTwistExponent]; zify [hφ, h]; ring
          · rw [show Int.ofNat a + Int.negSucc b = Int.negSucc (b - a) by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega,
              min_eq_left (by omega)]; dsimp only [tateTwistExponent]
            zify [hφ, show a ≤ b by omega]; ring
  | negSucc a => cases j with
      | ofNat b =>
          dsimp only [tateTwistExponent, tateTwistQuotient]; by_cases h : a + 1 ≤ b
          · rw [show Int.negSucc a + Int.ofNat b = Int.ofNat (b - (a + 1)) by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega,
              min_eq_right h]; dsimp only [tateTwistExponent]; zify [hφ, h]; ring
          · rw [show Int.negSucc a + Int.ofNat b = Int.negSucc (a - b) by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega,
              min_eq_left (by omega)]; dsimp only [tateTwistExponent]
            zify [hφ, show b ≤ a by omega]; ring
      | negSucc b =>
          rw [show Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) by
            simp only [Int.negSucc_eq]; omega]
          dsimp only [tateTwistExponent, tateTwistQuotient]
          rw [zero_mul, add_zero, ← mul_add]; congr 1; omega
/-- Iterated Euler-totient cancellation
$\mu_n^{\otimes (m + q \varphi(n))} \cong \mu_n^{\otimes m}$. -/
@[expose] def sheafTensorPowerTotientCancel (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (m : ℕ) :
    ∀ q : ℕ, sheafTensorPower (smallEtaleMuMod S n) (m + q * Nat.totient n) ≅
      sheafTensorPower (smallEtaleMuMod S n) m
  | 0 => eqToIso (by simp)
  | q + 1 =>
      eqToIso (by congr 1; ring) ≪≫
        (sheafTensorPowerAddIso (smallEtaleMuMod S n) (m + q * Nat.totient n) (Nat.totient n)).symm
          ≪≫
        whiskerLeftIso _ (smallEtaleMuPowTotientIso S n hn).symm ≪≫
        ρ_ _ ≪≫
        sheafTensorPowerTotientCancel S n hn m q
/-- Integer Tate twist $\mu_n^{\otimes i}$ as a sheaf of `ZModLift n`-modules for every
$i \in \mathbb{Z}$. -/
@[expose] def smallEtaleTateTwistMod (S : Scheme.{u}) (n : ℕ) [NeZero n] (i : ℤ) :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n)) :=
  sheafTensorPower (smallEtaleMuMod S n) (tateTwistExponent n i)
/-- Integer Tate twist $\mu_n^{\otimes i}$ as a sheaf of abelian groups on $S_{\mathrm{ét}}$. -/
@[expose] def smallEtaleTateTwist (S : Scheme.{u}) (n : ℕ) [NeZero n] (i : ℤ) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  (sheafCompose S.smallEtaleTopology
    (forget₂ (ModuleCat.{u} (ZModLift n)) AddCommGrpCat.{u})).obj (smallEtaleTateTwistMod S n i)
/-- Canonical identification $\mu_n^{\otimes 0} \cong (\mathbb{Z}/n\mathbb{Z})_S$. -/
@[expose] def smallEtaleTateTwistModZeroIso (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    smallEtaleTateTwistMod S n 0 ≅ 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n))) :=
  Iso.refl _
/-- Canonical identification $\mu_n^{\otimes 1} \cong \mu_n$ in `Mod (ZModLift n)`. -/
@[expose] def smallEtaleTateTwistModOneIso (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    smallEtaleTateTwistMod S n 1 ≅ smallEtaleMuMod S n :=
  λ_ (smallEtaleMuMod S n)
/-- Canonical identification $\mu_n^{\otimes 1} \cong \mu_n$ as abelian étale sheaves. -/
@[expose] def smallEtaleTateTwistOneIso (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    smallEtaleTateTwist S n 1 ≅ S.smallEtaleMu n :=
  (sheafCompose S.smallEtaleTopology _).mapIso (smallEtaleTateTwistModOneIso S n) ≪≫
    smallEtaleMuModForgetIso S n
/-- Additive law $\mu_n^{\otimes i} \otimes \mu_n^{\otimes j} \cong \mu_n^{\otimes (i + j)}$
for all integers $i, j \in \mathbb{Z}$ whenever $n \in \Gamma(S, \top)^\times$. -/
@[expose] def smallEtaleTateTwistModAddIso (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i j : ℤ) :
    smallEtaleTateTwistMod S n i ⊗ smallEtaleTateTwistMod S n j ≅
      smallEtaleTateTwistMod S n (i + j) :=
  sheafTensorPowerAddIso (smallEtaleMuMod S n) (tateTwistExponent n i) (tateTwistExponent n j) ≪≫
    eqToIso (by congr 1; exact tateTwistExponent_add n i j) ≪≫
    sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (i + j)) (tateTwistQuotient i j)
/-- Twisting on the right by $\mu_n^{\otimes j}$ is an equivalence of abelian categories
(hence exact!) whenever $n \in \Gamma(S, \top)^\times$. -/
@[expose] def tensorRightTateTwistEquiv (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n)) ≌
      Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n)) :=
  CategoryTheory.Equivalence.mk
    (tensorRight (smallEtaleTateTwistMod S n j))
    (tensorRight (smallEtaleTateTwistMod S n (-j)))
    (NatIso.ofComponents (fun F ↦
      (ρ_ F).symm ≪≫
        whiskerLeftIso F ((smallEtaleTateTwistModAddIso S n hn j (-j) ≪≫
          eqToIso (by simp) ≪≫ smallEtaleTateTwistModZeroIso S n).symm) ≪≫
        (α_ F _ _).symm) (fun f ↦ by
          change f ≫ (ρ_ _).inv ≫ (_ ◁ _) ≫ (α_ _ _ _).inv =
            (ρ_ _).inv ≫ (_ ◁ _) ≫ (α_ _ _ _).inv ≫ ((f ▷ _) ▷ _)
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left]))
    (NatIso.ofComponents (fun F ↦
      α_ F _ _ ≪≫
        whiskerLeftIso F (smallEtaleTateTwistModAddIso S n hn (-j) j ≪≫
          eqToIso (by simp) ≪≫ smallEtaleTateTwistModZeroIso S n) ≪≫
        ρ_ F) (fun f ↦ by
          change ((f ▷ _) ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ _) ≫ (ρ_ _).hom =
            (α_ _ _ _).hom ≫ (_ ◁ _) ≫ (ρ_ _).hom ≫ f
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]))
/-- Twisting on the left by $\mu_n^{\otimes j}$ is an equivalence of abelian categories
(hence exact!) whenever $n \in \Gamma(S, \top)^\times$. -/
@[expose] def tensorLeftTateTwistEquiv (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n)) ≌
      Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift n)) :=
  CategoryTheory.Equivalence.mk
    (tensorLeft (smallEtaleTateTwistMod S n j))
    (tensorLeft (smallEtaleTateTwistMod S n (-j)))
    (NatIso.ofComponents (fun F ↦
      (λ_ F).symm ≪≫
        whiskerRightIso ((smallEtaleTateTwistModAddIso S n hn (-j) j ≪≫
          eqToIso (by simp) ≪≫ smallEtaleTateTwistModZeroIso S n).symm) F ≪≫
        α_ _ _ F) (fun f ↦ by
          change f ≫ (λ_ _).inv ≫ (_ ▷ _) ≫ (α_ _ _ _).hom =
            (λ_ _).inv ≫ (_ ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ (_ ◁ f))
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            associator_naturality_right]))
    (NatIso.ofComponents (fun F ↦
      (α_ _ _ F).symm ≪≫
        whiskerRightIso (smallEtaleTateTwistModAddIso S n hn j (-j) ≪≫
          eqToIso (by simp) ≪≫ smallEtaleTateTwistModZeroIso S n) F ≪≫
        λ_ F) (fun f ↦ by
          change (_ ◁ (_ ◁ f)) ≫ (α_ _ _ _).inv ≫ (_ ▷ _) ≫ (λ_ _).hom =
            (α_ _ _ _).inv ≫ (_ ▷ _) ≫ (λ_ _).hom ≫ f
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            leftUnitor_naturality]))
/-- Exactness of twisting on the right by $\mu_n^{\otimes j}$ (limits). -/
lemma preservesFiniteLimits_tensorRight_tateTwist (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) :
    PreservesFiniteLimits (tensorRight (smallEtaleTateTwistMod S n j)) :=
  let _ : (tensorRight (smallEtaleTateTwistMod S n j)).IsEquivalence :=
    (tensorRightTateTwistEquiv S n hn j).isEquivalence_functor
  inferInstance
/-- Exactness of twisting on the right by $\mu_n^{\otimes j}$ (colimits). -/
lemma preservesFiniteColimits_tensorRight_tateTwist (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) :
    PreservesFiniteColimits (tensorRight (smallEtaleTateTwistMod S n j)) :=
  let _ : (tensorRight (smallEtaleTateTwistMod S n j)).IsEquivalence :=
    (tensorRightTateTwistEquiv S n hn j).isEquivalence_functor
  inferInstance
/-- Exactness of twisting on the left by $\mu_n^{\otimes j}$ (limits). -/
lemma preservesFiniteLimits_tensorLeft_tateTwist (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) :
    PreservesFiniteLimits (tensorLeft (smallEtaleTateTwistMod S n j)) :=
  let _ : (tensorLeft (smallEtaleTateTwistMod S n j)).IsEquivalence :=
    (tensorLeftTateTwistEquiv S n hn j).isEquivalence_functor
  inferInstance
/-- Exactness of twisting on the left by $\mu_n^{\otimes j}$ (colimits). -/
lemma preservesFiniteColimits_tensorLeft_tateTwist (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (j : ℤ) :
    PreservesFiniteColimits (tensorLeft (smallEtaleTateTwistMod S n j)) :=
  let _ : (tensorLeft (smallEtaleTateTwistMod S n j)).IsEquivalence :=
    (tensorLeftTateTwistEquiv S n hn j).isEquivalence_functor
  inferInstance
/-- Base case of `sheafTensorPower`. -/
@[simp] lemma sheafTensorPower_zero {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    sheafTensorPower F 0 = 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) := rfl
/-- Recursive step of `sheafTensorPower`. -/
lemma sheafTensorPower_succ {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (k : ℕ) :
    sheafTensorPower F (k + 1) = sheafTensorPower F k ⊗ F := rfl
/-- Base case of `sheafTensorPowerAddIso`. -/
@[simp] lemma sheafTensorPowerAddIso_zero {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (a : ℕ) :
    sheafTensorPowerAddIso F a 0 = ρ_ (sheafTensorPower F a) := rfl
/-- Recursive step of `sheafTensorPowerAddIso`. -/
lemma sheafTensorPowerAddIso_succ {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (a b : ℕ) :
    sheafTensorPowerAddIso F a (b + 1) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (sheafTensorPowerAddIso F a b) F := rfl
/-- Base case of `moduleTensorPower`. -/
@[simp] lemma moduleTensorPower_zero {Λ : Type u} [CommRing Λ] (M : ModuleCat.{u} Λ) :
    moduleTensorPower M 0 = 𝟙_ (ModuleCat.{u} Λ) := rfl
/-- Recursive step of `moduleTensorPower`. -/
lemma moduleTensorPower_succ {Λ : Type u} [CommRing Λ] (M : ModuleCat.{u} Λ) (k : ℕ) :
    moduleTensorPower M (k + 1) = moduleTensorPower M k ⊗ M := rfl
/-- Base case of `moduleTensorPowerMapIso`. -/
@[simp] lemma moduleTensorPowerMapIso_zero {Λ : Type u} [CommRing Λ] {M N : ModuleCat.{u} Λ}
    (e : M ≅ N) : moduleTensorPowerMapIso e 0 = Iso.refl _ := rfl
/-- Recursive step of `moduleTensorPowerMapIso`. -/
lemma moduleTensorPowerMapIso_succ {Λ : Type u} [CommRing Λ] {M N : ModuleCat.{u} Λ}
    (e : M ≅ N) (k : ℕ) :
    moduleTensorPowerMapIso e (k + 1) = tensorIso (moduleTensorPowerMapIso e k) e := rfl
/-- Base case of `etaleStalkSheafTensorPowerIso`. -/
@[simp] lemma etaleStalkSheafTensorPowerIso_zero {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    etaleStalkSheafTensorPowerIso s F 0 = (Functor.Monoidal.εIso (etaleStalk Λ s)).symm := rfl
/-- Recursive step of `etaleStalkSheafTensorPowerIso`. -/
lemma etaleStalkSheafTensorPowerIso_succ {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (k : ℕ) :
    etaleStalkSheafTensorPowerIso s F (k + 1) =
      (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F k) F).symm ≪≫
        whiskerRightIso (etaleStalkSheafTensorPowerIso s F k) ((etaleStalk Λ s).obj F) := rfl
/-- Base case of `tateTwistExponent`. -/
@[simp] lemma tateTwistExponent_zero (n : ℕ) : tateTwistExponent n 0 = 0 := rfl
/-- Value of `tateTwistExponent` at $1$. -/
@[simp] lemma tateTwistExponent_one (n : ℕ) : tateTwistExponent n 1 = 1 := rfl
/-- Left zero value of `tateTwistQuotient`. -/
@[simp] lemma tateTwistQuotient_zero_left (j : ℤ) : tateTwistQuotient 0 j = 0 := by
  cases j <;> rfl
/-- Right zero value of `tateTwistQuotient`. -/
@[simp] lemma tateTwistQuotient_zero_right (i : ℤ) : tateTwistQuotient i 0 = 0 := by
  cases i <;> rfl
/-- Base case of `sheafTensorPowerTotientCancel`. -/
@[simp] lemma sheafTensorPowerTotientCancel_zero (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (m : ℕ) :
    sheafTensorPowerTotientCancel S n hn m 0 = eqToIso (by simp) := rfl
/-- Recursive step of `sheafTensorPowerTotientCancel`. -/
lemma sheafTensorPowerTotientCancel_succ (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (m q : ℕ) :
    sheafTensorPowerTotientCancel S n hn m (q + 1) =
      eqToIso (by congr 1; ring) ≪≫
        (sheafTensorPowerAddIso (smallEtaleMuMod S n) (m + q * Nat.totient n) (Nat.totient n)).symm
          ≪≫
        whiskerLeftIso _ (smallEtaleMuPowTotientIso S n hn).symm ≪≫
        ρ_ _ ≪≫
        sheafTensorPowerTotientCancel S n hn m q := rfl
/-- Formula for `smallEtaleTateTwistModAddIso` as tensor-power addition followed by totient
cancellation. -/
lemma smallEtaleTateTwistModAddIso_eq (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i j : ℤ) :
    smallEtaleTateTwistModAddIso S n hn i j =
      sheafTensorPowerAddIso (smallEtaleMuMod S n)
          (tateTwistExponent n i) (tateTwistExponent n j) ≪≫
        eqToIso (by congr 1; exact tateTwistExponent_add n i j) ≪≫
        sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (i + j))
          (tateTwistQuotient i j) := rfl
/-- Formula for `(smallEtaleTateTwistModOneIso S n).hom`. -/
@[simp] lemma smallEtaleTateTwistModOneIso_hom (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    (smallEtaleTateTwistModOneIso S n).hom = (λ_ (smallEtaleMuMod S n)).hom := rfl
/-- Formula for `smallEtaleTateTwistOneIso`. -/
lemma smallEtaleTateTwistOneIso_eq (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    smallEtaleTateTwistOneIso S n =
      (sheafCompose S.smallEtaleTopology _).mapIso (smallEtaleTateTwistModOneIso S n) ≪≫
        smallEtaleMuModForgetIso S n := rfl
/-- Component formula for `smallEtaleMuModForgetIso` on sections. -/
lemma smallEtaleMuModForgetIso_hom_app_apply (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (U : S.Etaleᵒᵖ) (x : (smallEtaleMuMod S n).obj.obj U) :
    ((smallEtaleMuModForgetIso S n).hom.hom.app U) x = x := rfl
/-- Base case of `moduleTensorPowerDiag`. -/
@[simp] lemma moduleTensorPowerDiag_zero {Λ : Type u} [CommRing Λ] {M : ModuleCat.{u} Λ} (x : M) :
    moduleTensorPowerDiag x 0 = (1 : Λ) := rfl
/-- Recursive step of `moduleTensorPowerDiag`. -/
lemma moduleTensorPowerDiag_succ {Λ : Type u} [CommRing Λ] {M : ModuleCat.{u} Λ} (x : M) (k : ℕ) :
    moduleTensorPowerDiag x (k + 1) = moduleTensorPowerDiag x k ⊗ₜ[Λ] x := rfl

end TateTwistConstruction

end PaperLib
