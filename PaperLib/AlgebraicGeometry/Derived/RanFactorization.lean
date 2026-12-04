module

public import PaperLib.AlgebraicGeometry.Derived.ChiralAlgebra

/-!
# Ran Stratum `D`-Modules and Beilinson–Drinfeld Unital Factorization `D`-Algebras

Building on `PaperLib.AlgebraicGeometry.Derived.ChiralAlgebra`, this module develops unital
factorization `D`-algebras on a smooth separated curve `X` over a characteristic-zero field `k`
(Beilinson–Drinfeld, *Chiral Algebras*, AMS Colloq. Publ. 51, 2004, §3.4.4 and §3.4.7):
1. **Affine stratum `D`-modules and Ran partition geometry**: `AffineLeftDModule`,
   `unitAffineLeftDModule`, `surjFiber`, `surjFiberMap`, `surjFiberIterIso`, `chartStratumRing`,
   `chartDisjointRing`, `chartPtDerivation`, and open-locus restriction homomorphisms.
2. **Unital factorization `D`-algebras (`FactorizationDAlgebra`) and morphisms**: horizontal
   units, refinement cocycles, singleton comparison, diagonal pullbacks, Ran factorization
   isomorphisms with Ran associativity and diagonal specialization, regular unit insertion ruling
   out zero units (`subsingleton_of_curveUnit_eq_zero`), and `FactorizationDAlgebra.Hom`.

## Main declarations
- `AlgebraicGeometry.FactorizationAlgebra.AffineLeftDModule`,
  `AlgebraicGeometry.FactorizationAlgebra.unitAffineLeftDModule`
- `AlgebraicGeometry.FactorizationAlgebra.FactorizationDAlgebra`,
  `AlgebraicGeometry.FactorizationAlgebra.FactorizationDAlgebra.Hom`,
  `AlgebraicGeometry.FactorizationAlgebra.FactorizationDAlgebra.curveModuleFunctor`,
  `AlgebraicGeometry.FactorizationAlgebra.FactorizationDAlgebra.subsingleton_of_curveUnit_eq_zero`
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open PaperLib.AlgebraicGeometry

namespace AlgebraicGeometry

namespace FactorizationAlgebra

/-! ### 1. Affine Left `D`-Modules and Ran Stratum Ring Homomorphisms -/

/-- Quasi-coherent left `D`-module on `Spec A` for a commutative `k`-algebra `A`. -/
structure AffineLeftDModule (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] where
  /-- Underlying `A`-module of sections. -/
  carrier : Type u
  /-- Additive group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `A`-module structure on `carrier`. -/
  [module : Module A carrier]
  /-- Base `k`-module structure on `carrier`. -/
  [moduleBase : Module k carrier]
  /-- Scalar tower `k → A → carrier`. -/
  [scalarTower : IsScalarTower k A carrier]
  /-- `A`-linear flat connection action of `k`-derivations of `A`. -/
  conn : Derivation k A A →ₗ[A] Module.End k carrier
  /-- Leibniz rule `∇_d(a • m) = d(a) • m + a • ∇_d(m)`. -/
  conn_leibniz : ∀ (d : Derivation k A A) (a : A) (m : carrier),
    conn d (a • m) = d a • m + a • conn d m
  /-- Flatness `∇_{[d1, d2]} = [∇_{d1}, ∇_{d2}]`. -/
  conn_lie : ∀ d1 d2 : Derivation k A A, conn ⁅d1, d2⁆ = ⁅conn d1, conn d2⁆

attribute [instance] AffineLeftDModule.addCommGroup AffineLeftDModule.module
  AffineLeftDModule.moduleBase AffineLeftDModule.scalarTower

/-- Canonical structure left `D`-module `A` on `Spec A`. -/
noncomputable abbrev unitAffineLeftDModule (k : Type u) [Field k] (A : Type u)
    [CommRing A] [Algebra k A] : AffineLeftDModule k A where
  carrier := A
  conn := { toFun := Derivation.toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  conn_leibniz d a b := by
    change d (a * b) = d a * b + a * d b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]
  conn_lie _ _ := by ext; rfl

/-- Nonempty fiber `I_j = p⁻¹({j})` of a morphism `p : I ⟶ J` in `FinSetSurj`. -/
def surjFiber {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) (j : J) :
    CategoryTheory.FinSetSurj.{0} :=
  have : Nonempty { i : I // p i = j } :=
    let ⟨i, hi⟩ := CategoryTheory.FinSetSurj.surjective p j; ⟨⟨i, hi⟩⟩
  CategoryTheory.FinSetSurj.of { i : I // p i = j }

/-- Induced surjection `I_k ⟶ J_k` between fibers of `p1 ≫ p2` and `p2` over `k0 : K`. -/
def surjFiberMap {I J K : CategoryTheory.FinSetSurj.{0}} (p1 : I ⟶ J) (p2 : J ⟶ K)
    (k0 : K) : surjFiber (p1 ≫ p2) k0 ⟶ surjFiber p2 k0 :=
  CategoryTheory.FinSetSurj.homMk (fun x ↦ ⟨p1 x.1, x.2⟩) fun y ↦
    let ⟨i, hi⟩ := CategoryTheory.FinSetSurj.surjective p1 y.1
    ⟨⟨i, show p2 (p1 i) = k0 by rw [hi]; exact y.2⟩, Subtype.ext hi⟩

/-- Canonical isomorphism `(I_k)_j ≅ I_j` identifying iterated fibers of `p1 ≫ p2`. -/
def surjFiberIterIso {I J K : CategoryTheory.FinSetSurj.{0}} (p1 : I ⟶ J) (p2 : J ⟶ K)
    (k0 : K) (j : surjFiber p2 k0) :
    surjFiber (surjFiberMap p1 p2 k0) j ≅ surjFiber p1 j.1 :=
  CategoryTheory.FinSetSurj.equivEquivIso
    { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, show p2 (p1 y.1) = k0 by rw [y.2]; exact j.2⟩, Subtype.ext y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Canonical isomorphism `I_* ≅ I` for the terminal surjection `toPt I : I ⟶ pt`. -/
def surjFiberToPtIso (I : CategoryTheory.FinSetSurj.{0}) (u : CategoryTheory.FinSetSurj.pt) :
    surjFiber (CategoryTheory.FinSetSurj.toPt I) u ≅ I :=
  CategoryTheory.FinSetSurj.equivEquivIso
    { toFun := Subtype.val, invFun := fun i ↦ ⟨i, Subsingleton.elim _ _⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Canonical two-point index object `pt ⊔ pt` in `FinSetSurj`. -/
abbrev twoPt : CategoryTheory.FinSetSurj.{0} :=
  CategoryTheory.FinSetSurj.coprod CategoryTheory.FinSetSurj.pt CategoryTheory.FinSetSurj.pt

/-- Binary partition `I ⊔ pt ⟶ pt ⊔ pt` separating `I` from an adjoined unit point. -/
def coprodUnitSplit (I : CategoryTheory.FinSetSurj.{0}) :
    CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt ⟶ twoPt :=
  CategoryTheory.FinSetSurj.coprodMap (CategoryTheory.FinSetSurj.toPt I)
    (𝟙 CategoryTheory.FinSetSurj.pt)

/-- Left fiber identification `(I ⊔ pt)_{inl *} ≅ I` of `coprodUnitSplit I`. -/
def coprodUnitInlIso (I : CategoryTheory.FinSetSurj.{0}) (u : CategoryTheory.FinSetSurj.pt) :
    surjFiber (coprodUnitSplit I) (Sum.inl u) ≅ I :=
  CategoryTheory.FinSetSurj.equivEquivIso
    { toFun := fun x ↦ match x with
        | ⟨Sum.inl i, _⟩ => i
        | ⟨Sum.inr _, hx⟩ => False.elim (Sum.inr_ne_inl hx)
      invFun := fun i ↦ ⟨Sum.inl i, congrArg Sum.inl (Subsingleton.elim _ u)⟩
      left_inv := fun x ↦ by
        rcases x with ⟨i | _, hx⟩
        · rfl
        · exact False.elim (Sum.inr_ne_inl hx)
      right_inv := fun _ ↦ rfl }

/-- Structure morphism `V_C ⟶ Spec k` of an étale coordinate chart `C`. -/
noncomputable abbrev chartCurveHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) : C.openSet.1.toScheme ⟶ Spec (.of k) := C.openSet.1.ι ≫ X.hom

/-- Coordinate ring `O(V_C^I)` of the `I`-fold power of an étale coordinate chart `C`. -/
noncomputable def chartStratumRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) : Type u :=
  Γ(relConfigSpace (chartCurveHom C) I, ⊤)
noncomputable instance instCommRingChartStratumRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) :
    CommRing (chartStratumRing C I) :=
  inferInstanceAs (CommRing Γ(relConfigSpace (chartCurveHom C) I, ⊤))
noncomputable instance instAlgebraChartStratumRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) :
    Algebra k (chartStratumRing C I) :=
  ((relConfigHom (chartCurveHom C) I).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra

/-- Coordinate ring `O(U_C^(p))` of the fiberwise-disjoint open subscheme `U_C^(p) ⊆ V_C^I`. -/
noncomputable def chartDisjointRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) : Type u :=
  Γ((ChiralAlgebra.disjointComplementOfHom (chartCurveHom C) p).toScheme, ⊤)
noncomputable instance instCommRingChartDisjointRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) :
    CommRing (chartDisjointRing C p) :=
  inferInstanceAs
    (CommRing Γ((ChiralAlgebra.disjointComplementOfHom (chartCurveHom C) p).toScheme, ⊤))

/-- Open restriction ring homomorphism `j^(p)* : O(V_C^I) →+* O(U_C^(p))`. -/
noncomputable def chartDisjointRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) :
    chartStratumRing C I →+* chartDisjointRing C p :=
  (ChiralAlgebra.disjointComplementOfHom (chartCurveHom C) p).ι.appTop.hom
noncomputable instance instAlgebraChartDisjointRing {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) :
    Algebra k (chartDisjointRing C p) :=
  ((chartDisjointRingHom C p).comp (algebraMap k (chartStratumRing C I))).toAlgebra

/-- Diagonal ring homomorphism `Δ^(p)* : O(V_C^I) →+* O(V_C^J)`. -/
noncomputable def chartDiagRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) :
    chartStratumRing C I →+* chartStratumRing C J :=
  (relConfigDiag (chartCurveHom C) p).appTop.hom
lemma chartRelConfigDiag_algebraMap {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (f : I → J) (c : k) :
    (relConfigDiag (chartCurveHom C) f).appTop.hom (algebraMap k (chartStratumRing C I) c) =
      algebraMap k (chartStratumRing C J) c := by
  have hhom : (Scheme.ΓSpecIso (.of k)).inv ≫
      ((relConfigHom (chartCurveHom C) I).appTop ≫
        (relConfigDiag (chartCurveHom C) f).appTop) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (relConfigHom (chartCurveHom C) J).appTop := by
    rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop, relConfigDiag_hom]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) c
@[simp] lemma chartDiagRingHom_id {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) :
    chartDiagRingHom C (𝟙 I) = RingHom.id (chartStratumRing C I) :=
  (congrArg (fun g ↦ g.appTop.hom) (relConfigDiag_id (chartCurveHom C) I)).trans
    (congrArg CommRingCat.Hom.hom AlgebraicGeometry.Scheme.Hom.id_appTop)
@[simp] lemma chartDiagRingHom_comp_apply {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J K : CategoryTheory.FinSetSurj.{0}}
    (p1 : I ⟶ J) (p2 : J ⟶ K) (m : chartStratumRing C I) :
    chartDiagRingHom C (p1 ≫ p2) m = chartDiagRingHom C p2 (chartDiagRingHom C p1 m) := by
  have hhom : (relConfigDiag (chartCurveHom C) (p1 ≫ p2)).appTop =
      (relConfigDiag (chartCurveHom C) p1).appTop ≫ (relConfigDiag (chartCurveHom C) p2).appTop :=
    (congrArg AlgebraicGeometry.Scheme.Hom.appTop
      (relConfigDiag_comp (chartCurveHom C) p1 p2).symm).trans
      (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) m
/-- Fiber-block projection scheme morphism `V_C^I ⟶ V_C^{I_j}`. -/
noncomputable abbrev chartFiberProjHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) (j : J) :
    relConfigSpace (chartCurveHom C) I ⟶ relConfigSpace (chartCurveHom C) (surjFiber p j) :=
  relConfigLift (chartCurveHom C) (relConfigHom (chartCurveHom C) I)
    (fun i : surjFiber p j ↦ relConfigProj (chartCurveHom C) I i.1)
    (fun i ↦ relConfigProj_comp (chartCurveHom C) I i.1)
/-- Fiber-block projection ring homomorphism `pr_j^* : O(V_C^{I_j}) →+* O(V_C^I)`. -/
noncomputable def chartFiberProjRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) (j : J) :
    chartStratumRing C (surjFiber p j) →+* chartStratumRing C I :=
  (chartFiberProjHom C p j).appTop.hom
/-- Singleton stratum comparison ring homomorphism `O(V_C^{pt}) →+* A_C`. -/
noncomputable def chartPtRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) : chartStratumRing C CategoryTheory.FinSetSurj.pt →+* C.Ring :=
  C.openSet.1.topIso.hom.hom.comp
    (relConfigLift (chartCurveHom C) (chartCurveHom C) (fun _ ↦ 𝟙 C.openSet.1.toScheme)
      (fun _ ↦ Category.id_comp _)).appTop.hom
/-- Inverse singleton stratum ring homomorphism `A_C →+* O(V_C^{pt})`. -/
noncomputable def chartPtRingInvHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) : C.Ring →+* chartStratumRing C CategoryTheory.FinSetSurj.pt :=
  (C.openSet.1.topIso.inv ≫
    (relConfigUniqueIso (chartCurveHom C) CategoryTheory.FinSetSurj.pt).hom.appTop).hom
@[simp] lemma chartPtRingHom_inv {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (a : C.Ring) :
    chartPtRingHom C (chartPtRingInvHom C a) = a := by
  let uIso := relConfigUniqueIso (chartCurveHom C) CategoryTheory.FinSetSurj.pt
  have hcomp : C.openSet.1.topIso.inv ≫ uIso.hom.appTop ≫ uIso.inv.appTop ≫
      C.openSet.1.topIso.hom = 𝟙 _ := by
    rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop_assoc, uIso.inv_hom_id,
      AlgebraicGeometry.Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) a
@[simp] lemma chartPtRingInvHom_hom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (r : chartStratumRing C CategoryTheory.FinSetSurj.pt) :
    chartPtRingInvHom C (chartPtRingHom C r) = r := by
  let uIso := relConfigUniqueIso (chartCurveHom C) CategoryTheory.FinSetSurj.pt
  have hcomp : uIso.inv.appTop ≫ C.openSet.1.topIso.hom ≫ C.openSet.1.topIso.inv ≫
      uIso.hom.appTop = 𝟙 _ := by
    rw [Iso.hom_inv_id_assoc, ← AlgebraicGeometry.Scheme.Hom.comp_appTop, uIso.hom_inv_id,
      AlgebraicGeometry.Scheme.Hom.id_appTop]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) r
lemma chartPtRingHom_algebraMap {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (c : k) :
    chartPtRingHom C (algebraMap k (chartStratumRing C CategoryTheory.FinSetSurj.pt) c) =
      algebraMap k C.Ring c := by
  let uIso := relConfigUniqueIso (chartCurveHom C) CategoryTheory.FinSetSurj.pt
  have h1 : (relConfigHom (chartCurveHom C) CategoryTheory.FinSetSurj.pt).appTop ≫
      uIso.inv.appTop = X.hom.appTop ≫ C.openSet.1.ι.appTop := by
    rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop,
      relConfigUniqueIso_inv_hom (chartCurveHom C) CategoryTheory.FinSetSurj.pt,
      AlgebraicGeometry.Scheme.Hom.comp_appTop]
  have h2 : C.openSet.1.ι.appTop ≫ C.openSet.1.topIso.hom =
      X.carrier.presheaf.map C.openSet.1.leTop.op :=
    (X.carrier.presheaf.map_comp _ _).symm.trans
      (congrArg X.carrier.presheaf.map (Subsingleton.elim _ _))
  have hhom : (Scheme.ΓSpecIso (.of k)).inv ≫
      (relConfigHom (chartCurveHom C) CategoryTheory.FinSetSurj.pt).appTop ≫
        uIso.inv.appTop ≫ C.openSet.1.topIso.hom =
      (X.carrier.baseRingToStructurePresheaf k).app (op C.openSet.1) := by
    rw [← Category.assoc ((relConfigHom _ _).appTop), h1, Category.assoc, h2,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE,
      Subsingleton.elim C.openSet.1.leTop (homOfLE le_top)]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) c
/-- Coordinate `k`-derivation on the singleton stratum ring `O(V_C^{pt})` transported from `∂_t`. -/
noncomputable def chartPtDerivation {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) :
    Derivation k (chartStratumRing C CategoryTheory.FinSetSurj.pt)
      (chartStratumRing C CategoryTheory.FinSetSurj.pt) where
  toFun r := chartPtRingInvHom C (C.derivation (chartPtRingHom C r))
  map_add' r1 r2 := by simp [map_add]
  map_smul' c r := by
    change chartPtRingInvHom C (C.derivation (chartPtRingHom C (algebraMap k _ c * r))) =
      algebraMap k _ c * chartPtRingInvHom C (C.derivation (chartPtRingHom C r))
    rw [map_mul, chartPtRingHom_algebraMap, ← Algebra.smul_def, C.derivation.map_smul,
      Algebra.smul_def, map_mul, ← chartPtRingHom_algebraMap C c, chartPtRingInvHom_hom]
  map_one_eq_zero' := by simp
  leibniz' r1 r2 := by
    change chartPtRingInvHom C (C.derivation (chartPtRingHom C (r1 * r2))) = _
    rw [map_mul, C.derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      chartPtRingInvHom_hom, chartPtRingInvHom_hom, smul_eq_mul, smul_eq_mul]; rfl
@[simp] lemma chartPtRingHom_derivation {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (r : chartStratumRing C CategoryTheory.FinSetSurj.pt) :
    chartPtRingHom C (chartPtDerivation C r) = C.derivation (chartPtRingHom C r) :=
  chartPtRingHom_inv C _
/-- Stratum refinement scheme morphism `V_{C₁}^I ⟶ V_{C₂}^I` along `C₁ ≤ C₂`. -/
noncomputable abbrev chartRefinementStratumHom {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    (I : CategoryTheory.FinSetSurj.{0}) :
    relConfigSpace (chartCurveHom C1) I ⟶ relConfigSpace (chartCurveHom C2) I :=
  relConfigLift (chartCurveHom C2) (relConfigHom (chartCurveHom C1) I)
    (fun i ↦ relConfigProj (chartCurveHom C1) I i ≫ X.carrier.homOfLE h.le)
    (fun i ↦ by
      have hhom : X.carrier.homOfLE h.le ≫ chartCurveHom C2 = chartCurveHom C1 := by
        rw [← Category.assoc, X.carrier.homOfLE_ι h.le]
      rw [Category.assoc, hhom, relConfigProj_comp])
/-- Stratum refinement ring homomorphism `O(V_{C₂}^I) →+* O(V_{C₁}^I)` along `C₁ ≤ C₂`. -/
noncomputable def chartRefinementStratumRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    (I : CategoryTheory.FinSetSurj.{0}) : chartStratumRing C2 I →+* chartStratumRing C1 I :=
  (chartRefinementStratumHom h I).appTop.hom
/-- First-factor projection ring homomorphism `pr_I^* : O(V_C^I) →+* O(V_C^{I ⊔ pt})`. -/
noncomputable def chartCoprodInlRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) :
    chartStratumRing C I →+*
      chartStratumRing C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt) :=
  (relConfigDiag (chartCurveHom C)
    (Sum.inl : I → CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt)).appTop.hom
/-- Second-factor projection ring homomorphism `pr_{pt}^* : A_C →+* O(V_C^{I ⊔ pt})`. -/
noncomputable def chartCoprodInrRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) :
    C.Ring →+*
      chartStratumRing C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt) :=
  ((relConfigDiag (chartCurveHom C)
    (Sum.inr : CategoryTheory.FinSetSurj.pt →
      CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt)).appTop.hom).comp
    (chartPtRingInvHom C)
@[simp] lemma chartCoprodInrRingHom_apply {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) (a : C.Ring) :
    chartCoprodInrRingHom C I a =
      (relConfigDiag (chartCurveHom C)
        (Sum.inr : CategoryTheory.FinSetSurj.pt →
          CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt)).appTop.hom
        (chartPtRingInvHom C a) := rfl
lemma chartCoprodInlRingHom_algebraMap {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) (c : k) :
    chartCoprodInlRingHom C I (algebraMap k (chartStratumRing C I) c) =
      algebraMap k
        (chartStratumRing C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt))
        c := by
  unfold chartCoprodInlRingHom
  exact chartRelConfigDiag_algebraMap (I := I)
    (J := CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt) C Sum.inl c
lemma chartCoprodInrRingHom_algebraMap {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}) (c : k) :
    chartCoprodInrRingHom C I (algebraMap k C.Ring c) =
      algebraMap k
        (chartStratumRing C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt))
        c := by
  rw [chartCoprodInrRingHom_apply, ← chartPtRingHom_algebraMap C c, chartPtRingInvHom_hom]
  exact chartRelConfigDiag_algebraMap (I := CategoryTheory.FinSetSurj.pt)
    (J := CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt) C Sum.inr c

/-- Open-immersion lift between fiberwise-disjoint configuration subschemes. -/
noncomputable def liftDisjointOfProj {k : Type u} [Field k] {Y1 Y2 : Scheme.{u}}
    (f1 : Y1 ⟶ Spec (.of k)) [IsSeparated f1] (f2 : Y2 ⟶ Spec (.of k)) [IsSeparated f2]
    {I1 I2 J1 J2 : CategoryTheory.FinSetSurj.{0}} (p1 : I1 ⟶ J1) (p2 : I2 ⟶ J2)
    (g : relConfigSpace f1 I1 ⟶ relConfigSpace f2 I2) (a : I2 → I1) (mY : Y1 ⟶ Y2) [Mono mY]
    (hproj : ∀ i : I2, g ≫ relConfigProj f2 I2 i = relConfigProj f1 I1 (a i) ≫ mY)
    (hne : ∀ x y : I2, p2 x ≠ p2 y → p1 (a x) ≠ p1 (a y)) :
    (ChiralAlgebra.disjointComplementOfHom f1 p1).toScheme ⟶
      (ChiralAlgebra.disjointComplementOfHom f2 p2).toScheme :=
  IsOpenImmersion.lift (ChiralAlgebra.disjointComplementOfHom f2 p2).ι
    ((ChiralAlgebra.disjointComplementOfHom f1 p1).ι ≫ g) <| by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    let _instF1 : Fintype I1 := Fintype.ofFinite I1
    let _instF2 : Fintype I2 := Fintype.ofFinite I2
    let _instDJ1 : DecidableEq J1 := Classical.decEq J1
    let _instDJ2 : DecidableEq J2 := Classical.decEq J2
    have hw : w.1 ∈ ((Finset.univ.inf fun ij : I1 × I1 ↦
        if p1 ij.1 = p1 ij.2 then ⊤ else
          ChiralAlgebra.pairDisjointOpenOfHom f1 ij.1 ij.2 : Opens _) : Set _) := w.2
    change g.base w.1 ∈ ((Finset.univ.inf fun ij : I2 × I2 ↦
      if p2 ij.1 = p2 ij.2 then ⊤ else
        ChiralAlgebra.pairDisjointOpenOfHom f2 ij.1 ij.2 : Opens _) : Set _)
    simp only [Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter, Finset.mem_univ,
      forall_true_left, Function.comp_apply] at hw ⊢
    intro xy; split_ifs with heq
    · trivial
    · have hw1 := hw (a xy.1, a xy.2)
      simp only [hne xy.1 xy.2 heq, ↓reduceIte] at hw1
      let q2 : SurjectionQuotient I2 :=
        SurjectionQuotient.ofSetoid (ChiralAlgebra.pairCollisionSetoid xy.1 xy.2)
      let q1 : SurjectionQuotient I1 :=
        SurjectionQuotient.ofSetoid (ChiralAlgebra.pairCollisionSetoid (a xy.1) (a xy.2))
      change w.1 ∈ (Set.range (relConfigDiag f1 q1.proj).base)ᶜ at hw1
      change g.base w.1 ∈ (Set.range (relConfigDiag f2 q2.proj).base)ᶜ
      intro hmem
      have hpre : w.1 ∈ g.base ⁻¹' Set.range (relConfigDiag f2 q2.proj).base := hmem
      rw [← Scheme.Pullback.range_fst] at hpre
      obtain ⟨pt, hpt⟩ := hpre
      let t := pullback.fst g (relConfigDiag f2 q2.proj)
      let s := pullback.snd g (relConfigDiag f2 q2.proj)
      have hpj : q2.proj xy.1 = q2.proj xy.2 := q2.proj_eq_iff.mpr
        (by rw [SurjectionQuotient.toSetoid_ofSetoid]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hside : ∀ z : I2, (t ≫ relConfigProj f1 I1 (a z)) ≫ mY =
          s ≫ relConfigProj f2 q2.Carrier (q2.proj z) := fun z ↦ by
        dsimp only [t, s]
        rw [Category.assoc, ← hproj z, ← Category.assoc, pullback.condition, Category.assoc,
          relConfigDiag_proj]
      have heq1 := (cancel_mono mY).mp ((hside xy.1).trans
        ((congrArg (fun k ↦ s ≫ relConfigProj f2 q2.Carrier k) hpj).trans (hside xy.2).symm))
      obtain ⟨u, hu⟩ := (exists_factor_relConfigDiag_iff f1 q1.surjective_proj t).mpr
        fun x1 x2 hx ↦ by
          have hrel : (ChiralAlgebra.pairCollisionSetoid (a xy.1) (a xy.2)).r x1 x2 := by
            have h0 := q1.proj_eq_iff.mp hx; rwa [SurjectionQuotient.toSetoid_ofSetoid] at h0
          rcases hrel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact heq1
          · exact heq1.symm
      exact hw1 ⟨u.base pt, by change (u ≫ relConfigDiag f1 q1.proj).base pt = w.1; rw [hu, hpt]⟩

lemma liftDisjointOfProj_comp_apply {k : Type u} [Field k] {Y1 Y2 : Scheme.{u}}
    (f1 : Y1 ⟶ Spec (.of k)) [IsSeparated f1] (f2 : Y2 ⟶ Spec (.of k)) [IsSeparated f2]
    {I1 I2 J1 J2 : CategoryTheory.FinSetSurj.{0}} (p1 : I1 ⟶ J1) (p2 : I2 ⟶ J2)
    (g : relConfigSpace f1 I1 ⟶ relConfigSpace f2 I2) (a : I2 → I1) (mY : Y1 ⟶ Y2) [Mono mY]
    (hproj : ∀ i : I2, g ≫ relConfigProj f2 I2 i = relConfigProj f1 I1 (a i) ≫ mY)
    (hne : ∀ x y : I2, p2 x ≠ p2 y → p1 (a x) ≠ p1 (a y))
    (r : Γ(relConfigSpace f2 I2, ⊤)) :
    (liftDisjointOfProj f1 f2 p1 p2 g a mY hproj hne).appTop.hom
        ((ChiralAlgebra.disjointComplementOfHom f2 p2).ι.appTop.hom r) =
      (ChiralAlgebra.disjointComplementOfHom f1 p1).ι.appTop.hom (g.appTop.hom r) := by
  have hfac : liftDisjointOfProj f1 f2 p1 p2 g a mY hproj hne ≫
      (ChiralAlgebra.disjointComplementOfHom f2 p2).ι =
      (ChiralAlgebra.disjointComplementOfHom f1 p1).ι ≫ g := by
    unfold liftDisjointOfProj; exact IsOpenImmersion.lift_fac _ _ _
  have hhom := (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _).symm.trans
    ((congrArg (·.appTop) hfac).trans (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) r

/-- Open coarsening ring homomorphism `O(U_C^(p1 ≫ p2)) →+* O(U_C^(p1))`. -/
noncomputable def chartDisjointCoarsenRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J K : CategoryTheory.FinSetSurj.{0}} (p1 : I ⟶ J) (p2 : J ⟶ K) :
    chartDisjointRing C (p1 ≫ p2) →+* chartDisjointRing C p1 :=
  (liftDisjointOfProj (chartCurveHom C) (chartCurveHom C) p1 (p1 ≫ p2) (𝟙 _) id (𝟙 _)
    (fun _ ↦ by simp) (fun _ _ hne hp ↦ hne (congrArg p2 hp))).appTop.hom

/-- Fiberwise open projection ring homomorphism `O(U_C^(p1|_k0)) →+* O(U_C^(p1))`. -/
noncomputable def chartDisjointFiberRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J K : CategoryTheory.FinSetSurj.{0}} (p1 : I ⟶ J) (p2 : J ⟶ K)
    (k0 : K) : chartDisjointRing C (surjFiberMap p1 p2 k0) →+* chartDisjointRing C p1 :=
  (liftDisjointOfProj (chartCurveHom C) (chartCurveHom C) p1 (surjFiberMap p1 p2 k0)
    (chartFiberProjHom C (p1 ≫ p2) k0) Subtype.val (𝟙 _)
    (fun i ↦ by rw [Category.comp_id]; exact relConfigLift_proj _ _ _ _ i)
    (fun _ _ hne hp ↦ hne (Subtype.ext hp))).appTop.hom

/-- Fiberwise diagonal open pullback ring homomorphism `O(U_C^(f ≫ p)) →+* O(U_C^(p))`. -/
noncomputable def chartDisjointDiagRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I I' J : CategoryTheory.FinSetSurj.{0}} (f : I ⟶ I') (p : I' ⟶ J) :
    chartDisjointRing C (f ≫ p) →+* chartDisjointRing C p :=
  (liftDisjointOfProj (chartCurveHom C) (chartCurveHom C) p (f ≫ p)
    (relConfigDiag (chartCurveHom C) f) f (𝟙 _)
    (fun i ↦ by rw [Category.comp_id, relConfigDiag_proj]) (fun _ _ hne ↦ hne)).appTop.hom

/-- Chart refinement open restriction ring homomorphism `O(U_{C₂}^(p)) →+* O(U_{C₁}^(p))`. -/
noncomputable def chartRefinementDisjointRingHom {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) :
    chartDisjointRing C2 p →+* chartDisjointRing C1 p :=
  (liftDisjointOfProj (chartCurveHom C1) (chartCurveHom C2) p p (chartRefinementStratumHom h I)
    id (X.carrier.homOfLE h.le) (fun i ↦ relConfigLift_proj _ _ _ _ i)
    (fun _ _ hne ↦ hne)).appTop.hom

lemma chartDisjointCoarsenRingHom_comp {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J K : CategoryTheory.FinSetSurj.{0}} (p1 : I ⟶ J) (p2 : J ⟶ K)
    (r : chartStratumRing C I) :
    chartDisjointCoarsenRingHom C p1 p2 (chartDisjointRingHom C (p1 ≫ p2) r) =
      chartDisjointRingHom C p1 r := by
  have h := liftDisjointOfProj_comp_apply (chartCurveHom C) (chartCurveHom C) p1 (p1 ≫ p2) (𝟙 _)
    id (𝟙 _) (fun _ ↦ by simp) (fun _ _ hne hp ↦ hne (congrArg p2 hp)) r
  have hid : (Scheme.Hom.appTop (𝟙 (relConfigSpace (chartCurveHom C) I))).hom r = r :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom AlgebraicGeometry.Scheme.Hom.id_appTop) r
  exact h.trans (congrArg (chartDisjointRingHom C p1) hid)
lemma chartDisjointFiberRingHom_comp {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J K : CategoryTheory.FinSetSurj.{0}} (p1 : I ⟶ J) (p2 : J ⟶ K)
    (k0 : K) (r : chartStratumRing C (surjFiber (p1 ≫ p2) k0)) :
    chartDisjointFiberRingHom C p1 p2 k0 (chartDisjointRingHom C (surjFiberMap p1 p2 k0) r) =
      chartDisjointRingHom C p1 (chartFiberProjRingHom C (p1 ≫ p2) k0 r) :=
  liftDisjointOfProj_comp_apply (chartCurveHom C) (chartCurveHom C) p1 (surjFiberMap p1 p2 k0)
    (chartFiberProjHom C (p1 ≫ p2) k0) Subtype.val (𝟙 _) _ _ r
lemma chartDisjointDiagRingHom_comp {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I I' J : CategoryTheory.FinSetSurj.{0}} (f : I ⟶ I') (p : I' ⟶ J)
    (r : chartStratumRing C I) :
    chartDisjointDiagRingHom C f p (chartDisjointRingHom C (f ≫ p) r) =
      chartDisjointRingHom C p (chartDiagRingHom C f r) :=
  liftDisjointOfProj_comp_apply (chartCurveHom C) (chartCurveHom C) p (f ≫ p)
    (relConfigDiag (chartCurveHom C) f) f (𝟙 _) _ _ r
lemma chartRefinementDisjointRingHom_comp {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) (r : chartStratumRing C2 I) :
    chartRefinementDisjointRingHom h p (chartDisjointRingHom C2 p r) =
      chartDisjointRingHom C1 p (chartRefinementStratumRingHom h I r) :=
  liftDisjointOfProj_comp_apply (chartCurveHom C1) (chartCurveHom C2) p p
    (chartRefinementStratumHom h I) id (X.carrier.homOfLE h.le) _ _ r
lemma chartRefinement_id_apply {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) (h : SmoothCurve.CoordChartRefinement C C)
    (I : CategoryTheory.FinSetSurj.{0}) (r : chartStratumRing C I) :
    chartRefinementStratumRingHom h I r = r := by
  have hid : chartRefinementStratumHom h I = 𝟙 _ :=
    relConfigSpace_hom_ext_of_nonempty fun i ↦ by
      rw [relConfigLift_proj, Scheme.homOfLE_rfl, Category.comp_id, Category.id_comp]
  have hhom := (congrArg AlgebraicGeometry.Scheme.Hom.appTop hid).trans
    AlgebraicGeometry.Scheme.Hom.id_appTop
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) r
lemma chartRefinement_comp_apply {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 C3 : X.EtaleCoordChart} (h12 : SmoothCurve.CoordChartRefinement C1 C2)
    (h23 : SmoothCurve.CoordChartRefinement C2 C3) (h13 : SmoothCurve.CoordChartRefinement C1 C3)
    (I : CategoryTheory.FinSetSurj.{0}) (r : chartStratumRing C3 I) :
    chartRefinementStratumRingHom h13 I r =
      chartRefinementStratumRingHom h12 I (chartRefinementStratumRingHom h23 I r) := by
  have hcomp : chartRefinementStratumHom h13 I =
      chartRefinementStratumHom h12 I ≫ chartRefinementStratumHom h23 I :=
    relConfigSpace_hom_ext_of_nonempty fun i ↦ by
      rw [Category.assoc, relConfigLift_proj, relConfigLift_proj, ← Category.assoc,
        relConfigLift_proj, Category.assoc, Scheme.homOfLE_homOfLE]
  have hhom := (congrArg AlgebraicGeometry.Scheme.Hom.appTop hcomp).trans
    (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) r
lemma chartRefinement_pt_apply {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    (r : chartStratumRing C2 CategoryTheory.FinSetSurj.pt) :
    h.resAlgHom (chartPtRingHom C2 r) =
      chartPtRingHom C1 (chartRefinementStratumRingHom h CategoryTheory.FinSetSurj.pt r) := by
  let u1 := relConfigUniqueIso (chartCurveHom C1) CategoryTheory.FinSetSurj.pt
  let u2 := relConfigUniqueIso (chartCurveHom C2) CategoryTheory.FinSetSurj.pt
  have hu : u1.inv ≫ chartRefinementStratumHom h CategoryTheory.FinSetSurj.pt =
      X.carrier.homOfLE h.le ≫ u2.inv :=
    relConfigSpace_hom_ext_of_nonempty fun i ↦ by
      rw [Category.assoc, relConfigLift_proj, ← Category.assoc,
        relConfigUniqueIso_inv_proj (chartCurveHom C1) CategoryTheory.FinSetSurj.pt i,
        Category.id_comp, Category.assoc,
        relConfigUniqueIso_inv_proj (chartCurveHom C2) CategoryTheory.FinSetSurj.pt i,
        Category.comp_id]
  have htop : (X.carrier.homOfLE h.le).appTop ≫ C1.openSet.1.topIso.hom =
      C2.openSet.1.topIso.hom ≫ X.carrier.presheaf.map (homOfLE h.le).op := by
    rw [Scheme.homOfLE_appTop]
    exact (X.carrier.presheaf.map_comp _ _).symm.trans
      ((congrArg X.carrier.presheaf.map (Subsingleton.elim _ _)).trans
        (X.carrier.presheaf.map_comp _ _))
  have hcomm : (chartRefinementStratumHom h CategoryTheory.FinSetSurj.pt).appTop ≫
      u1.inv.appTop ≫ C1.openSet.1.topIso.hom =
      u2.inv.appTop ≫ C2.openSet.1.topIso.hom ≫ X.carrier.presheaf.map (homOfLE h.le).op := by
    rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop_assoc, hu,
      AlgebraicGeometry.Scheme.Hom.comp_appTop_assoc, htop]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomm) r).symm
lemma chartRefinement_diag_apply {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) (r : chartStratumRing C2 I) :
    chartRefinementStratumRingHom h J (chartDiagRingHom C2 p r) =
      chartDiagRingHom C1 p (chartRefinementStratumRingHom h I r) := by
  have hcomm : chartRefinementStratumHom h J ≫ relConfigDiag (chartCurveHom C2) p =
      relConfigDiag (chartCurveHom C1) p ≫ chartRefinementStratumHom h I :=
    relConfigSpace_hom_ext_of_nonempty fun i ↦ by
      rw [Category.assoc, relConfigDiag_proj, relConfigLift_proj, Category.assoc,
        relConfigLift_proj, ← Category.assoc, relConfigDiag_proj]
  have hhom := (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _).symm.trans
    ((congrArg AlgebraicGeometry.Scheme.Hom.appTop hcomm).trans
      (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) r
lemma chartRefinement_fiberProj_apply {k : Type u} [Field k] {X : SmoothCurve k}
    {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) (j : J)
    (r : chartStratumRing C2 (surjFiber p j)) :
    chartRefinementStratumRingHom h I (chartFiberProjRingHom C2 p j r) =
      chartFiberProjRingHom C1 p j (chartRefinementStratumRingHom h (surjFiber p j) r) := by
  have hcomm : chartRefinementStratumHom h I ≫ chartFiberProjHom C2 p j =
      chartFiberProjHom C1 p j ≫ chartRefinementStratumHom h (surjFiber p j) :=
    relConfigSpace_hom_ext_of_nonempty fun i ↦ by
      rw [Category.assoc, relConfigLift_proj, relConfigLift_proj, Category.assoc,
        relConfigLift_proj, ← Category.assoc, relConfigLift_proj]
  have hhom := (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _).symm.trans
    ((congrArg AlgebraicGeometry.Scheme.Hom.appTop hcomm).trans
      (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) r
lemma chartDiag_fiberProj_apply {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I I' J : CategoryTheory.FinSetSurj.{0}} (f : I ⟶ I') (p : I' ⟶ J)
    (j : J) (r : chartStratumRing C (surjFiber (f ≫ p) j)) :
    chartDiagRingHom C f (chartFiberProjRingHom C (f ≫ p) j r) =
      chartFiberProjRingHom C p j (chartDiagRingHom C (surjFiberMap f p j) r) := by
  have hcomm : relConfigDiag (chartCurveHom C) f ≫ chartFiberProjHom C (f ≫ p) j =
      chartFiberProjHom C p j ≫ relConfigDiag (chartCurveHom C) (surjFiberMap f p j) :=
    relConfigSpace_hom_ext_of_nonempty fun i ↦ by
      rw [Category.assoc, relConfigLift_proj, relConfigDiag_proj, Category.assoc,
        relConfigDiag_proj, relConfigLift_proj]; rfl
  have hhom := (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _).symm.trans
    ((congrArg AlgebraicGeometry.Scheme.Hom.appTop hcomm).trans
      (AlgebraicGeometry.Scheme.Hom.comp_appTop _ _))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hhom) r

/-! ### 2. Diamond-Free Scalar Extension and External Box Product Functors -/

/-- Type synonym equipping `B` with its `A`-module structure along `f : A →+* B` alongside its
native `B`-module structure, avoiding `Algebra A A` diamonds when `A = B`. -/
def RingAsModule {A B : Type u} [CommRing A] [CommRing B] (_f : A →+* B) : Type u := B
instance instAddCommGroupRingAsModule {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    AddCommGroup (RingAsModule f) := inferInstanceAs (AddCommGroup B)
instance instModuleTargetRingAsModule {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Module B (RingAsModule f) := inferInstanceAs (Module B B)
instance instModuleSourceRingAsModule {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Module A (RingAsModule f) := Module.compHom B f
/-- Canonical element cast `B → RingAsModule f`. -/
def toRingAsModule {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (b : B) :
    RingAsModule f := b
/-- Canonical element cast `RingAsModule f → B`. -/
def ofRingAsModule {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (b : RingAsModule f) : B := b
instance instSMulCommClassRingAsModule {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    SMulCommClass A B (RingAsModule f) where
  smul_comm a b x := by
    change f a * (b * ofRingAsModule f x) = b * (f a * ofRingAsModule f x); ring
/-- Diamond-free scalar extension `B ⊗_{A, f} M` as a `B`-module along `f : A →+* B`. -/
noncomputable abbrev PullbackCarrier {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Type u) [AddCommGroup M] [Module A M] : Type u := RingAsModule f ⊗[A] M
/-- Pure tensor `b ⊗ₜ m` inside `PullbackCarrier f M`. -/
noncomputable def pullbackTmul {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M : Type u} [AddCommGroup M] [Module A M] (b : B) (m : M) : PullbackCarrier f M :=
  toRingAsModule f b ⊗ₜ[A] m
@[simp] lemma pullbackTmul_add {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M : Type u} [AddCommGroup M] [Module A M] (b : B) (x y : M) :
    pullbackTmul f b (x + y) = pullbackTmul f b x + pullbackTmul f b y := tmul_add _ x y
/-- Functorial `B`-linear map on `PullbackCarrier f` induced by `g : M →ₗ[A] N`. -/
noncomputable def pullbackMap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (g : M →ₗ[A] N) : PullbackCarrier f M →ₗ[B] PullbackCarrier f N where
  toFun := LinearMap.lTensor (RingAsModule f) g
  map_add' := map_add _
  map_smul' b z := by
    induction z using TensorProduct.inductionOn with
    | tmul b' m => rfl
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
@[simp] lemma pullbackMap_tmul {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (g : M →ₗ[A] N) (b : B) (m : M) :
    pullbackMap f g (pullbackTmul f b m) = pullbackTmul f b (g m) := rfl

@[simp] lemma pullbackMap_id {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M : Type u} [AddCommGroup M] [Module A M] :
    pullbackMap f (LinearMap.id : M →ₗ[A] M) = LinearMap.id :=
  LinearMap.ext fun z ↦ LinearMap.congr_fun (LinearMap.lTensor_id (RingAsModule f) M) z

lemma pullbackMap_comp {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M N P : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] (g2 : N →ₗ[A] P) (g1 : M →ₗ[A] N) :
    pullbackMap f (g2.comp g1) = (pullbackMap f g2).comp (pullbackMap f g1) :=
  LinearMap.ext fun z ↦ LinearMap.congr_fun (LinearMap.lTensor_comp (RingAsModule f) g2 g1) z

/-- Additive map between `PullbackCarrier`s induced by a commutative square of rings. -/
noncomputable def pullbackSquareMap {A1 A2 B1 B2 : Type u} [CommRing A1] [CommRing A2]
    [CommRing B1] [CommRing B2] {f1 : A1 →+* B1} {f2 : A2 →+* B2}
    {gA : A1 →+* A2} {gB : B1 →+* B2} (hg : ∀ a, gB (f1 a) = f2 (gA a))
    {M1 M2 : Type u} [AddCommGroup M1] [Module A1 M1] [AddCommGroup M2] [Module A2 M2]
    (phi : PullbackCarrier gA M1 →ₗ[A2] M2) : PullbackCarrier f1 M1 →+ PullbackCarrier f2 M2 :=
  TensorProduct.liftAddHom
    { toFun := fun b1 : RingAsModule f1 ↦
        { toFun := fun m1 : M1 ↦
            pullbackTmul f2 (gB (ofRingAsModule f1 b1)) (phi (pullbackTmul gA 1 m1))
          map_zero' := by unfold pullbackTmul; rw [tmul_zero, map_zero, tmul_zero]
          map_add' := fun x y ↦ by unfold pullbackTmul; rw [tmul_add, map_add, tmul_add] }
      map_zero' := AddMonoidHom.ext fun m1 ↦ by
        change toRingAsModule f2 (gB 0) ⊗ₜ[A2] phi (pullbackTmul gA 1 m1) = 0
        rw [map_zero, show toRingAsModule f2 0 = 0 from rfl, zero_tmul]
      map_add' := fun x y ↦ AddMonoidHom.ext fun m1 ↦ by
        change toRingAsModule f2 (gB (ofRingAsModule f1 x + ofRingAsModule f1 y)) ⊗ₜ[A2]
            phi (pullbackTmul gA 1 m1) =
          toRingAsModule f2 (gB (ofRingAsModule f1 x)) ⊗ₜ[A2] phi (pullbackTmul gA 1 m1) +
            toRingAsModule f2 (gB (ofRingAsModule f1 y)) ⊗ₜ[A2] phi (pullbackTmul gA 1 m1)
        rw [map_add]
        exact add_tmul (toRingAsModule f2 (gB (ofRingAsModule f1 x)))
          (toRingAsModule f2 (gB (ofRingAsModule f1 y))) _ }
    fun a1 b1 m1 ↦ by
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have h1 : pullbackTmul gA 1 (a1 • m1) = gA a1 • pullbackTmul gA 1 m1 := by
        change toRingAsModule gA 1 ⊗ₜ[A1] (a1 • m1) = toRingAsModule gA (gA a1 * 1) ⊗ₜ[A1] m1
        rw [← TensorProduct.smul_tmul]; rfl
      rw [h1, phi.map_smul]
      change toRingAsModule f2 (gB (f1 a1 * ofRingAsModule f1 b1)) ⊗ₜ[A2] _ =
        toRingAsModule f2 (gB (ofRingAsModule f1 b1)) ⊗ₜ[A2] (gA a1 • _)
      rw [← TensorProduct.smul_tmul]; congr 1
      change gB (f1 a1 * ofRingAsModule f1 b1) = f2 (gA a1) * gB (ofRingAsModule f1 b1)
      rw [map_mul, hg a1]

@[simp] lemma pullbackSquareMap_tmul {A1 A2 B1 B2 : Type u} [CommRing A1] [CommRing A2]
    [CommRing B1] [CommRing B2] {f1 : A1 →+* B1} {f2 : A2 →+* B2}
    {gA : A1 →+* A2} {gB : B1 →+* B2} (hg : ∀ a, gB (f1 a) = f2 (gA a))
    {M1 M2 : Type u} [AddCommGroup M1] [Module A1 M1] [AddCommGroup M2] [Module A2 M2]
    (phi : PullbackCarrier gA M1 →ₗ[A2] M2) (b1 : B1) (m1 : M1) :
    pullbackSquareMap hg phi (pullbackTmul f1 b1 m1) =
      pullbackTmul f2 (gB b1) (phi (pullbackTmul gA 1 m1)) := rfl

/-- Connection operator on `PullbackCarrier (chartDisjointRingHom C p)` for compatible
derivations. -/
noncomputable def chartDisjointConn {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (dI : Derivation k (chartStratumRing C I) (chartStratumRing C I))
    (dU : Derivation k (chartDisjointRing C p) (chartDisjointRing C p))
    (hd : ∀ r, chartDisjointRingHom C p (dI r) = dU (chartDisjointRingHom C p r))
    (M : AffineLeftDModule k (chartStratumRing C I)) :
    PullbackCarrier (chartDisjointRingHom C p) M.carrier →+
      PullbackCarrier (chartDisjointRingHom C p) M.carrier :=
  let f := chartDisjointRingHom C p
  TensorProduct.liftAddHom
    { toFun := fun b : RingAsModule f ↦
        { toFun := fun m : M.carrier ↦
            pullbackTmul f (dU (ofRingAsModule f b)) m +
              pullbackTmul f (ofRingAsModule f b) (M.conn dI m)
          map_zero' := by unfold pullbackTmul; rw [tmul_zero, map_zero, tmul_zero, add_zero]
          map_add' := fun x y ↦ by
            unfold pullbackTmul; rw [tmul_add, map_add, tmul_add, add_add_add_comm] }
      map_zero' := AddMonoidHom.ext fun m ↦ by
        let R := chartStratumRing C I
        change toRingAsModule f (dU 0) ⊗ₜ[R] m + (0 : RingAsModule f) ⊗ₜ[R] M.conn dI m = 0
        rw [map_zero, show toRingAsModule f 0 = 0 from rfl, zero_tmul, zero_tmul, add_zero]
      map_add' := fun x y ↦ AddMonoidHom.ext fun m ↦ by
        let R := chartStratumRing C I
        change toRingAsModule f (dU (ofRingAsModule f x + ofRingAsModule f y)) ⊗ₜ[R] m +
            (x + y) ⊗ₜ[R] M.conn dI m =
          (toRingAsModule f (dU (ofRingAsModule f x)) ⊗ₜ[R] m + x ⊗ₜ[R] M.conn dI m) +
            (toRingAsModule f (dU (ofRingAsModule f y)) ⊗ₜ[R] m + y ⊗ₜ[R] M.conn dI m)
        rw [map_add,
          show toRingAsModule f (dU (ofRingAsModule f x) + dU (ofRingAsModule f y)) =
            toRingAsModule f (dU (ofRingAsModule f x)) +
              toRingAsModule f (dU (ofRingAsModule f y)) from rfl,
          add_tmul, add_tmul, add_add_add_comm] }
    fun a b m ↦ by
      let R := chartStratumRing C I
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      unfold pullbackTmul
      rw [M.conn_leibniz dI a m, tmul_add, ← TensorProduct.smul_tmul,
        ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
      change toRingAsModule f (dU (f a * ofRingAsModule f b)) ⊗ₜ[R] m +
        toRingAsModule f (f a * ofRingAsModule f b) ⊗ₜ[R] M.conn dI m =
        toRingAsModule f (f a * dU (ofRingAsModule f b)) ⊗ₜ[R] m +
          (toRingAsModule f (f (dI a) * ofRingAsModule f b) ⊗ₜ[R] m +
            toRingAsModule f (f a * ofRingAsModule f b) ⊗ₜ[R] M.conn dI m)
      rw [hd a, dU.leibniz, smul_eq_mul, smul_eq_mul,
        show toRingAsModule f (f a * dU (ofRingAsModule f b) +
            ofRingAsModule f b * dU (f a)) =
          toRingAsModule f (f a * dU (ofRingAsModule f b)) +
            toRingAsModule f (ofRingAsModule f b * dU (f a)) from rfl,
        add_tmul, ← add_assoc]
      congr 2; congr 2; ring
@[simp] lemma chartDisjointConn_tmul {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (dI : Derivation k (chartStratumRing C I) (chartStratumRing C I))
    (dU : Derivation k (chartDisjointRing C p) (chartDisjointRing C p))
    (hd : ∀ r, chartDisjointRingHom C p (dI r) = dU (chartDisjointRingHom C p r))
    (M : AffineLeftDModule k (chartStratumRing C I)) (u : chartDisjointRing C p) (m : M.carrier) :
    chartDisjointConn C p dI dU hd M (pullbackTmul (chartDisjointRingHom C p) u m) =
      pullbackTmul (chartDisjointRingHom C p) (dU u) m +
        pullbackTmul (chartDisjointRingHom C p) u (M.conn dI m) := rfl
/-- External box product `⊠_{j ∈ J} M_j` over `O(V_C^I)` across fibers of `p`. -/
noncomputable abbrev chartExternalBox {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (M : ∀ j : J, AffineLeftDModule k (chartStratumRing C (surjFiber p j))) : Type u :=
  PiTensorProduct (chartStratumRing C I) fun j : J ↦
    PullbackCarrier (chartFiberProjRingHom C p j) (M j).carrier
/-- Functorial `O(V_C^I)`-linear map on `chartExternalBox` induced by fiberwise morphisms. -/
noncomputable def chartExternalBoxMap {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    {M1 M2 : ∀ j : J, AffineLeftDModule k (chartStratumRing C (surjFiber p j))}
    (g : ∀ j : J, (M1 j).carrier →ₗ[chartStratumRing C (surjFiber p j)] (M2 j).carrier) :
    chartExternalBox C p M1 →ₗ[chartStratumRing C I] chartExternalBox C p M2 :=
  PiTensorProduct.map fun j ↦ pullbackMap (chartFiberProjRingHom C p j) (g j)
@[simp] lemma chartExternalBoxMap_id {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (M : ∀ j : J, AffineLeftDModule k (chartStratumRing C (surjFiber p j))) :
    chartExternalBoxMap C p (fun j ↦ (LinearMap.id : (M j).carrier →ₗ[_] (M j).carrier)) =
      LinearMap.id := by simp [chartExternalBoxMap]
lemma chartExternalBoxMap_comp {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    {M1 M2 M3 : ∀ j : J, AffineLeftDModule k (chartStratumRing C (surjFiber p j))}
    (g2 : ∀ j, (M2 j).carrier →ₗ[chartStratumRing C (surjFiber p j)] (M3 j).carrier)
    (g1 : ∀ j, (M1 j).carrier →ₗ[chartStratumRing C (surjFiber p j)] (M2 j).carrier) :
    chartExternalBoxMap C p (fun j ↦ (g2 j).comp (g1 j)) =
      (chartExternalBoxMap C p g2).comp (chartExternalBoxMap C p g1) := by
  simp only [chartExternalBoxMap, pullbackMap_comp]; exact PiTensorProduct.map_comp _ _
@[simp] lemma chartExternalBoxMap_tprod {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    {M1 M2 : ∀ j : J, AffineLeftDModule k (chartStratumRing C (surjFiber p j))}
    (g : ∀ j, (M1 j).carrier →ₗ[chartStratumRing C (surjFiber p j)] (M2 j).carrier)
    (v : ∀ j : J, PullbackCarrier (chartFiberProjRingHom C p j) (M1 j).carrier) :
    chartExternalBoxMap C p g (PiTensorProduct.tprod (chartStratumRing C I) v) =
      PiTensorProduct.tprod (chartStratumRing C I)
        (fun j ↦ pullbackMap (chartFiberProjRingHom C p j) (g j) (v j)) :=
  PiTensorProduct.map_tprod _ v

/-- Diamond-free wrapper equipping a `B`-module `N` with its restricted `A`-module structure. -/
def ModAsSource {A B : Type u} [CommRing A] [CommRing B] (_f : A →+* B) (N : Type u) : Type u := N
instance instAddCommGroupModAsSource {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (N : Type u) [AddCommGroup N] : AddCommGroup (ModAsSource f N) :=
  inferInstanceAs (AddCommGroup N)
instance instModuleModAsSource {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (N : Type u) [AddCommGroup N] [Module B N] : Module A (ModAsSource f N) :=
  Module.compHom N f
/-- Wrap an element of `N` into `ModAsSource f N`. -/
def toModAsSource {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {N : Type u} (n : N) :
    ModAsSource f N := n
/-- Unwrap an element of `ModAsSource f N` to `N`. -/
def ofModAsSource {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {N : Type u}
    (n : ModAsSource f N) : N := n

/-- Scalar-extension map `B ⊗_A (⨂[A] j, M j) →+ ⨂[B] j, (B ⊗_A M j)` along `f : A →+* B`. -/
noncomputable def baseChangePiTensor {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {J : Type} {M : J → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)] :
    PullbackCarrier f (PiTensorProduct A M) →+
      PiTensorProduct B (fun j : J ↦ PullbackCarrier f (M j)) :=
  let _instDec : DecidableEq J := Classical.decEq J
  let T := PiTensorProduct B (fun j : J ↦ PullbackCarrier f (M j))
  let ml : MultilinearMap (RingHom.id A) M (ModAsSource f T) :=
    { toFun := fun v ↦ toModAsSource f (PiTensorProduct.tprod B (fun j ↦ pullbackTmul f 1 (v j)))
      map_update_add' := fun v j x y ↦ by
        change PiTensorProduct.tprod B
          (fun j' ↦ pullbackTmul f 1 (Function.update v j (x + y) j')) =
          PiTensorProduct.tprod B (fun j' ↦ pullbackTmul f 1 (Function.update v j x j')) +
            PiTensorProduct.tprod B (fun j' ↦ pullbackTmul f 1 (Function.update v j y j'))
        have hup : ∀ z, (fun j' ↦ pullbackTmul f 1 (Function.update v j z j')) =
            Function.update (fun j' ↦ pullbackTmul f 1 (v j')) j (pullbackTmul f 1 z) :=
          fun z ↦ funext fun j' ↦ Function.apply_update (fun _ m ↦ pullbackTmul f 1 m) v j z j'
        rw [hup (x + y), hup x, hup y, show pullbackTmul f 1 (x + y) =
          pullbackTmul f 1 x + pullbackTmul f 1 y from tmul_add _ x y,
          (PiTensorProduct.tprod B).map_update_add]
      map_update_smul' := fun v j a x ↦ by
        change PiTensorProduct.tprod B
          (fun j' ↦ pullbackTmul f 1 (Function.update v j (a • x) j')) =
          f a • PiTensorProduct.tprod B
            (fun j' ↦ pullbackTmul f 1 (Function.update v j x j'))
        have hup : (fun j' ↦ pullbackTmul f 1 (Function.update v j (a • x) j')) =
            Function.update (fun j' ↦ pullbackTmul f 1 (Function.update v j x j')) j
              (f a • pullbackTmul f 1 x) := by
          ext j'; by_cases hj : j' = j
          · subst hj; simp only [Function.update_self]
            change toRingAsModule f 1 ⊗ₜ[A] (a • x) = toRingAsModule f (f a * 1) ⊗ₜ[A] x
            rw [← TensorProduct.smul_tmul]; rfl
          · simp [hj]
        rw [hup, (PiTensorProduct.tprod B).map_update_smul]
        congr 1; refine congrArg _ ?_; ext j'; by_cases hj : j' = j
        · subst hj; simp
        · simp [hj] }
  let liftA : PiTensorProduct A M →ₗ[A] ModAsSource f T := PiTensorProduct.lift ml
  TensorProduct.liftAddHom
    { toFun := fun b : RingAsModule f ↦
        { toFun := fun z : PiTensorProduct A M ↦ ofRingAsModule f b • ofModAsSource f (liftA z)
          map_zero' := by rw [map_zero]; exact smul_zero (ofRingAsModule f b)
          map_add' := fun x y ↦ by rw [map_add]; exact smul_add _ _ _ }
      map_zero' := AddMonoidHom.ext fun z ↦ zero_smul B (ofModAsSource f (liftA z))
      map_add' := fun x y ↦ AddMonoidHom.ext fun z ↦ add_smul _ _ (ofModAsSource f (liftA z)) }
    fun a b z ↦ by
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hz : ofModAsSource f (liftA (a • z)) = f a • ofModAsSource f (liftA z) :=
        liftA.map_smul a z
      change (f a * ofRingAsModule f b) • ofModAsSource f (liftA z) =
        ofRingAsModule f b • ofModAsSource f (liftA (a • z))
      rw [hz, smul_smul, mul_comm, mul_smul]

@[simp] lemma baseChangePiTensor_tmul_tprod {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {J : Type} {M : J → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    (b : B) (v : ∀ j, M j) :
    baseChangePiTensor f (pullbackTmul f b (PiTensorProduct.tprod A v)) =
      b • PiTensorProduct.tprod B (fun j ↦ pullbackTmul f 1 (v j)) := by
  unfold baseChangePiTensor; dsimp only
  rw [show pullbackTmul f b (PiTensorProduct.tprod A v) =
    toRingAsModule f b ⊗ₜ[A] PiTensorProduct.tprod A v from rfl, TensorProduct.liftAddHom_tmul]
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [PiTensorProduct.lift.tprod]; rfl

/-- Canonical `R`-linear equivalence `(⨂[R] _ : J, R) ≃ₗ[R] R` for a finite index type `J`. -/
noncomputable def piTensorConstantEquiv (R : Type u) [CommRing R] (J : Type) [Fintype J] :
    PiTensorProduct R (fun _ : J ↦ R) ≃ₗ[R] R :=
  let toR : PiTensorProduct R (fun _ : J ↦ R) →ₗ[R] R :=
    PiTensorProduct.lift (MultilinearMap.mkPiRing R J (1 : R))
  let fromR : R →ₗ[R] PiTensorProduct R (fun _ : J ↦ R) :=
    LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
      (PiTensorProduct.tprod R (fun _ : J ↦ (1 : R)))
  { toLinearMap := toR
    invFun := fromR
    left_inv := fun z ↦ by
      have hid : fromR.comp toR = LinearMap.id :=
        PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
          change fromR (toR (PiTensorProduct.tprod R v)) = PiTensorProduct.tprod R v
          have hto : toR (PiTensorProduct.tprod R v) = ∏ i, v i := by
            dsimp only [toR]
            rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
          rw [hto]; dsimp only [fromR]
          rw [LinearMap.smulRight_apply, LinearMap.id_apply, ← MultilinearMap.mkPiRing_apply]
          exact DFunLike.congr_fun
            (MultilinearMap.mkPiRing_apply_one_eq_self
              (PiTensorProduct.tprod R (s := fun _ : J ↦ R))) v
      exact LinearMap.congr_fun hid z
    right_inv := fun r ↦ by simp [toR, fromR, MultilinearMap.mkPiRing_apply] }

/-- Canonical `B`-linear isomorphism `B ⊗_{A, f} A ≃ₗ[B] B` along `f : A →+* B`. -/
noncomputable def pullbackSelfEquiv {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    PullbackCarrier f A ≃ₗ[B] B :=
  let fwd : PullbackCarrier f A →ₗ[A] RingAsModule f :=
    (TensorProduct.rid A (RingAsModule f)).toLinearMap
  { toFun := fun z ↦ ofRingAsModule f (fwd z)
    map_add' := map_add fwd
    map_smul' := fun b z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul b' a => exact mul_left_comm (f a) b (ofRingAsModule f b')
      | add x y hx hy =>
        change ofRingAsModule f (fwd (b • (x + y))) = b * ofRingAsModule f (fwd (x + y))
        change ofRingAsModule f (fwd (b • x)) = b * ofRingAsModule f (fwd x) at hx
        change ofRingAsModule f (fwd (b • y)) = b * ofRingAsModule f (fwd y) at hy
        have h1 : ofRingAsModule f (fwd (b • (x + y))) =
            ofRingAsModule f (fwd (b • x)) + ofRingAsModule f (fwd (b • y)) := by
          rw [smul_add, map_add]; rfl
        have h2 : ofRingAsModule f (fwd (x + y)) =
            ofRingAsModule f (fwd x) + ofRingAsModule f (fwd y) := map_add fwd x y
        rw [h1, h2, hx, hy, mul_add]
    invFun := fun b ↦ pullbackTmul f b (1 : A)
    left_inv := (TensorProduct.rid A (RingAsModule f)).left_inv
    right_inv := (TensorProduct.rid A (RingAsModule f)).right_inv }

@[simp] lemma pullbackSelfEquiv_tmul {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (b : B) (a : A) : pullbackSelfEquiv f (pullbackTmul f b a) = b * f a :=
  mul_comm (f a) b

/-- Functorial `B`-linear equivalence on `PullbackCarrier f` induced by `e : M ≃ₗ[A] N`. -/
noncomputable def pullbackCongrRight {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) : PullbackCarrier f M ≃ₗ[B] PullbackCarrier f N :=
  LinearEquiv.ofLinearMap (pullbackMap f e.toLinearMap) (pullbackMap f e.symm.toLinearMap)
    (by rw [← pullbackMap_comp, e.comp_symm, pullbackMap_id])
    (by rw [← pullbackMap_comp, e.symm_comp, pullbackMap_id])

/-- Coarsening extension of a `U₀`-linear map along `c : U₀ →+* U₁` with `c ∘ j₀ = j₁`. -/
noncomputable def pullbackCoarsenApply {A U0 U1 : Type u} [CommRing A] [CommRing U0] [CommRing U1]
    {j0 : A →+* U0} {j1 : A →+* U1} {c : U0 →+* U1} (hc : ∀ a, c (j0 a) = j1 a)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : PullbackCarrier j0 M →ₗ[U0] PullbackCarrier j0 N) :
    PullbackCarrier j1 M →+ PullbackCarrier j1 N :=
  let step : PullbackCarrier j0 N →+ PullbackCarrier j1 N :=
    TensorProduct.liftAddHom
      { toFun := fun u0 : RingAsModule j0 ↦
          { toFun := fun n : N ↦ pullbackTmul j1 (c (ofRingAsModule j0 u0)) n
            map_zero' := tmul_zero _ _
            map_add' := fun x y ↦ tmul_add _ x y }
        map_zero' := AddMonoidHom.ext fun n ↦ by
          change toRingAsModule j1 (c 0) ⊗ₜ[A] n = 0
          rw [map_zero, show toRingAsModule j1 0 = 0 from rfl, zero_tmul]
        map_add' := fun x y ↦ AddMonoidHom.ext fun n ↦ by
          change toRingAsModule j1 (c (ofRingAsModule j0 x + ofRingAsModule j0 y)) ⊗ₜ[A] n =
            toRingAsModule j1 (c (ofRingAsModule j0 x)) ⊗ₜ[A] n +
              toRingAsModule j1 (c (ofRingAsModule j0 y)) ⊗ₜ[A] n
          rw [map_add]
          exact add_tmul (toRingAsModule j1 (c (ofRingAsModule j0 x)))
            (toRingAsModule j1 (c (ofRingAsModule j0 y))) n }
      fun a u0 n ↦ by
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        change toRingAsModule j1 (c (j0 a * ofRingAsModule j0 u0)) ⊗ₜ[A] n =
          toRingAsModule j1 (c (ofRingAsModule j0 u0)) ⊗ₜ[A] (a • n)
        rw [← TensorProduct.smul_tmul]; congr 1
        change c (j0 a * ofRingAsModule j0 u0) = j1 a * c (ofRingAsModule j0 u0)
        rw [map_mul, hc a]
  have hstep_smul : ∀ (u0 : U0) (z : PullbackCarrier j0 N),
      step (u0 • z) = c u0 • step z := fun u0 z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u0' n =>
      change pullbackTmul j1 (c (u0 * ofRingAsModule j0 u0')) n =
        c u0 • pullbackTmul j1 (c (ofRingAsModule j0 u0')) n
      rw [map_mul]; rfl
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  TensorProduct.liftAddHom
    { toFun := fun u1 : RingAsModule j1 ↦
        { toFun := fun m : M ↦ ofRingAsModule j1 u1 • step (e (pullbackTmul j0 1 m))
          map_zero' := by unfold pullbackTmul; rw [tmul_zero, map_zero, map_zero, smul_zero]
          map_add' := fun x y ↦ by unfold pullbackTmul; rw [tmul_add, map_add, map_add, smul_add] }
      map_zero' := AddMonoidHom.ext fun m ↦ zero_smul U1 _
      map_add' := fun x y ↦ AddMonoidHom.ext fun m ↦ add_smul _ _ _ }
    fun a u1 m ↦ by
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hm : pullbackTmul j0 1 (a • m) = j0 a • pullbackTmul j0 1 m := by
        change toRingAsModule j0 1 ⊗ₜ[A] (a • m) = toRingAsModule j0 (j0 a * 1) ⊗ₜ[A] m
        rw [← TensorProduct.smul_tmul]; rfl
      change (j1 a * ofRingAsModule j1 u1) • step (e (pullbackTmul j0 1 m)) =
        ofRingAsModule j1 u1 • step (e (pullbackTmul j0 1 (a • m)))
      rw [hm, e.map_smul, hstep_smul, hc a, smul_smul, mul_comm, mul_smul]

lemma pullbackCoarsenApply_tmul {A U0 U1 : Type u} [CommRing A] [CommRing U0] [CommRing U1]
    {j0 : A →+* U0} {j1 : A →+* U1} {c : U0 →+* U1} (hc : ∀ a, c (j0 a) = j1 a)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : PullbackCarrier j0 M →ₗ[U0] PullbackCarrier j0 N) (u1 : U1) (m : M)
    (u0 : U0) (n : N) (he : e (pullbackTmul j0 1 m) = pullbackTmul j0 u0 n) :
    pullbackCoarsenApply hc e (pullbackTmul j1 u1 m) = pullbackTmul j1 (u1 * c u0) n := by
  unfold pullbackCoarsenApply; dsimp only
  change u1 • (TensorProduct.liftAddHom _ _ (e (pullbackTmul j0 1 m)) : PullbackCarrier j1 N) = _
  rw [he]; rfl

/-! ### 3. Unital Factorization `D`-Algebras and Morphisms -/

/-- Canonical unit section `1 ∈ O_X(C)` of `unitLeftDModule X` over an étale chart `C`. -/
noncomputable abbrev unitSectionOne {k : Type u} [Field k] (X : SmoothCurve k)
    (C : X.EtaleCoordChart) : (ChiralAlgebra.unitLeftDModule X).sections C :=
  (1 : C.Ring)

/-- Leibniz connection sum on `chartExternalBox C p M` for fiberwise derivations `dF`. -/
noncomputable def chartExternalBoxLeibnizSum {k : Type u} [Field k] {X : SmoothCurve k}
    (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (M : ∀ j : J, AffineLeftDModule k (chartStratumRing C (surjFiber p j)))
    (dF : ∀ j : J,
      Derivation k (chartStratumRing C (surjFiber p j)) (chartStratumRing C (surjFiber p j)))
    (v : ∀ j : J, (M j).carrier) : chartExternalBox C p M :=
  let _instFin : Fintype J := Fintype.ofFinite J
  let _instDec : DecidableEq J := Classical.decEq J
  ∑ j : J, PiTensorProduct.tprod (chartStratumRing C I)
    (Function.update (fun j' ↦ pullbackTmul (chartFiberProjRingHom C p j') 1 (v j')) j
      (pullbackTmul (chartFiberProjRingHom C p j) 1 ((M j).conn (dF j) (v j))))

/-- Beilinson–Drinfeld unital factorization `D`-algebra `{B_{X^I}}` on a smooth separated curve `X`
(Beilinson–Drinfeld, *Chiral Algebras*, §3.4.4 and §3.4.7). -/
structure FactorizationDAlgebra {k : Type u} [Field k] [CharZero k] (X : SmoothCurve k) where
  /-- Underlying curve left `D_X`-module `B_X`. -/
  curveModule : ChiralAlgebra.LeftDModule X
  /-- Unit morphism `1_X : O_X ⟶ B_X` in `Mod_l(D_X)`. -/
  curveUnit : ChiralAlgebra.unitLeftDModule X ⟶ curveModule
  /-- Family of quasi-coherent left `D_{V_C^I}`-modules across étale charts and Ran strata. -/
  stratum : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}),
    AffineLeftDModule k (chartStratumRing C I)
  /-- Horizontal unit section `1_{C, I} ∈ B(V_C^I)` on each stratum. -/
  stratumUnit : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}), (stratum C I).carrier
  /-- Horizontality `∇_d(1_{C, I}) = 0` of `stratumUnit`. -/
  stratumUnit_conn : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0})
    (d : Derivation k (chartStratumRing C I) (chartStratumRing C I)),
    (stratum C I).conn d (stratumUnit C I) = 0
  /-- Quasi-coherent chart refinement comparison on `V_C^I`. -/
  stratumResEquiv : ∀ {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    (I : CategoryTheory.FinSetSurj.{0}),
    PullbackCarrier (chartRefinementStratumRingHom h I) (stratum C2 I).carrier
      ≃ₗ[chartStratumRing C1 I] (stratum C1 I).carrier
  /-- Horizontality of `stratumResEquiv` along coordinate chart refinements. -/
  stratumResEquiv_conn : ∀ {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    (I : CategoryTheory.FinSetSurj.{0})
    (d1 : Derivation k (chartStratumRing C1 I) (chartStratumRing C1 I))
    (d2 : Derivation k (chartStratumRing C2 I) (chartStratumRing C2 I)),
    (∀ r, chartRefinementStratumRingHom h I (d2 r) = d1 (chartRefinementStratumRingHom h I r)) →
    ∀ (b : chartStratumRing C1 I) (m : (stratum C2 I).carrier),
      stratumResEquiv h I (pullbackTmul (chartRefinementStratumRingHom h I) (d1 b) m +
        pullbackTmul (chartRefinementStratumRingHom h I) b ((stratum C2 I).conn d2 m)) =
        (stratum C1 I).conn d1
          (stratumResEquiv h I (pullbackTmul (chartRefinementStratumRingHom h I) b m))
  /-- Identity cocycle law for `stratumResEquiv`. -/
  stratumResEquiv_id : ∀ (C : X.EtaleCoordChart) (h : SmoothCurve.CoordChartRefinement C C)
    (I : CategoryTheory.FinSetSurj.{0}) (b : chartStratumRing C I) (m : (stratum C I).carrier),
    stratumResEquiv h I (pullbackTmul (chartRefinementStratumRingHom h I) b m) = b • m
  /-- Composition cocycle law for `stratumResEquiv`. -/
  stratumResEquiv_comp : ∀ {C1 C2 C3 : X.EtaleCoordChart}
    (h12 : SmoothCurve.CoordChartRefinement C1 C2) (h23 : SmoothCurve.CoordChartRefinement C2 C3)
    (h13 : SmoothCurve.CoordChartRefinement C1 C3) (I : CategoryTheory.FinSetSurj.{0})
    (b : chartStratumRing C1 I) (m : (stratum C3 I).carrier),
    stratumResEquiv h13 I (pullbackTmul (chartRefinementStratumRingHom h13 I) b m) =
      stratumResEquiv h12 I (pullbackTmul (chartRefinementStratumRingHom h12 I) b
        (stratumResEquiv h23 I (pullbackTmul (chartRefinementStratumRingHom h23 I) 1 m)))
  /-- Preservation of `stratumUnit` under `stratumResEquiv`. -/
  stratumResEquiv_stratumUnit : ∀ {C1 C2 : X.EtaleCoordChart}
    (h : SmoothCurve.CoordChartRefinement C1 C2) (I : CategoryTheory.FinSetSurj.{0}),
    stratumResEquiv h I (pullbackTmul (chartRefinementStratumRingHom h I) 1 (stratumUnit C2 I)) =
      stratumUnit C1 I
  /-- Identification of the singleton stratum `I = {*}` with `curveModule`. -/
  ptEquiv : ∀ C : X.EtaleCoordChart,
    PullbackCarrier (chartPtRingHom C) (stratum C CategoryTheory.FinSetSurj.pt).carrier
      ≃ₗ[C.Ring] curveModule.sections C
  /-- Horizontality of `ptEquiv` intertwining `chartPtDerivation` with `curveModule.coordAction`. -/
  ptEquiv_conn : ∀ (C : X.EtaleCoordChart) (a : C.Ring)
    (m : (stratum C CategoryTheory.FinSetSurj.pt).carrier),
    ptEquiv C (pullbackTmul (chartPtRingHom C) (C.derivation a) m +
      pullbackTmul (chartPtRingHom C) a
        ((stratum C CategoryTheory.FinSetSurj.pt).conn (chartPtDerivation C) m)) =
      curveModule.coordAction C (ptEquiv C (pullbackTmul (chartPtRingHom C) a m))
  /-- Compatibility of `ptEquiv` with chart refinements `curveModule.res` and `stratumResEquiv`. -/
  ptEquiv_res : ∀ {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    (m : (stratum C2 CategoryTheory.FinSetSurj.pt).carrier),
    curveModule.res h (ptEquiv C2 (pullbackTmul (chartPtRingHom C2) 1 m)) =
      ptEquiv C1 (pullbackTmul (chartPtRingHom C1) 1
        (stratumResEquiv h CategoryTheory.FinSetSurj.pt
          (pullbackTmul (chartRefinementStratumRingHom h CategoryTheory.FinSetSurj.pt) 1 m)))
  /-- Identification of `stratumUnit C pt` with `curveUnit.app C 1` under `ptEquiv`. -/
  ptEquiv_stratumUnit : ∀ C : X.EtaleCoordChart,
    ptEquiv C (pullbackTmul (chartPtRingHom C) 1 (stratumUnit C CategoryTheory.FinSetSurj.pt)) =
      curveUnit.app C (unitSectionOne X C)
  /-- Diagonal compatibility isomorphisms `ν^(p) : Δ^(p)* B_{X^I} ≃ B_{X^J}`. -/
  diagEquiv : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J),
    PullbackCarrier (chartDiagRingHom C p) (stratum C I).carrier
      ≃ₗ[chartStratumRing C J] (stratum C J).carrier
  /-- Horizontality of `diagEquiv` with respect to `Δ^(p)*`-compatible derivations. -/
  diagEquiv_conn : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (dI : Derivation k (chartStratumRing C I) (chartStratumRing C I))
    (dJ : Derivation k (chartStratumRing C J) (chartStratumRing C J)),
    (∀ a, chartDiagRingHom C p (dI a) = dJ (chartDiagRingHom C p a)) →
    ∀ (b : chartStratumRing C J) (m : (stratum C I).carrier),
      diagEquiv C p (pullbackTmul (chartDiagRingHom C p) (dJ b) m +
        pullbackTmul (chartDiagRingHom C p) b ((stratum C I).conn dI m)) =
        (stratum C J).conn dJ (diagEquiv C p (pullbackTmul (chartDiagRingHom C p) b m))
  /-- Identity coherence `ν^(id_I) (b ⊗ₜ m) = b • m`. -/
  diagEquiv_id : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0})
    (b : chartStratumRing C I) (m : (stratum C I).carrier),
    diagEquiv C (𝟙 I) (pullbackTmul (chartDiagRingHom C (𝟙 I)) b m) = b • m
  /-- Composition coherence `ν^(p1 ≫ p2) = ν^(p2) ∘ Δ^(p2)* ν^(p1)` on generators. -/
  diagEquiv_comp : ∀ (C : X.EtaleCoordChart) {I J K : CategoryTheory.FinSetSurj.{0}}
    (p1 : I ⟶ J) (p2 : J ⟶ K) (c : chartStratumRing C K) (m : (stratum C I).carrier),
    diagEquiv C (p1 ≫ p2) (pullbackTmul (chartDiagRingHom C (p1 ≫ p2)) c m) =
      diagEquiv C p2 (pullbackTmul (chartDiagRingHom C p2) c
        (diagEquiv C p1 (pullbackTmul (chartDiagRingHom C p1) 1 m)))
  /-- Compatibility of `diagEquiv` with chart refinements `stratumResEquiv`. -/
  diagEquiv_res : ∀ {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J) (m : (stratum C2 I).carrier),
    stratumResEquiv h J (pullbackTmul (chartRefinementStratumRingHom h J) 1
      (diagEquiv C2 p (pullbackTmul (chartDiagRingHom C2 p) 1 m))) =
      diagEquiv C1 p (pullbackTmul (chartDiagRingHom C1 p) 1
        (stratumResEquiv h I (pullbackTmul (chartRefinementStratumRingHom h I) 1 m)))
  /-- Compatibility of `diagEquiv` with `stratumUnit`. -/
  diagEquiv_stratumUnit : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}}
    (p : I ⟶ J),
    diagEquiv C p (pullbackTmul (chartDiagRingHom C p) 1 (stratumUnit C I)) = stratumUnit C J
  /-- Ran factorization isomorphisms `c^(p) : j^(p)* B_{X^I} ≃ j^(p)* (⊠_{j ∈ J} B_{X^{I_j}})`. -/
  ranFactorEquiv : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J),
    PullbackCarrier (chartDisjointRingHom C p) (stratum C I).carrier ≃ₗ[chartDisjointRing C p]
      PullbackCarrier (chartDisjointRingHom C p)
        (chartExternalBox C p (fun j ↦ stratum C (surjFiber p j)))
  /-- Horizontality of `ranFactorEquiv` with respect to the Leibniz connection on external boxes. -/
  ranFactorEquiv_conn : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (dI : Derivation k (chartStratumRing C I) (chartStratumRing C I))
    (dU : Derivation k (chartDisjointRing C p) (chartDisjointRing C p))
    (dF : ∀ j : J,
      Derivation k (chartStratumRing C (surjFiber p j)) (chartStratumRing C (surjFiber p j)))
    (hdU : ∀ r, chartDisjointRingHom C p (dI r) = dU (chartDisjointRingHom C p r)),
    (∀ j r, chartFiberProjRingHom C p j (dF j r) = dI (chartFiberProjRingHom C p j r)) →
    ∀ v : ∀ j : J, (stratum C (surjFiber p j)).carrier,
      chartDisjointConn C p dI dU hdU (stratum C I)
        ((ranFactorEquiv C p).symm (pullbackTmul (chartDisjointRingHom C p) 1
          (PiTensorProduct.tprod (chartStratumRing C I)
            (fun j ↦ pullbackTmul (chartFiberProjRingHom C p j) 1 (v j))))) =
        (ranFactorEquiv C p).symm (pullbackTmul (chartDisjointRingHom C p) 1
          (chartExternalBoxLeibnizSum C p (fun j ↦ stratum C (surjFiber p j)) dF v))
  /-- Normalization of `ranFactorEquiv` on the terminal surjection `toPt I : I ⟶ pt`. -/
  ranFactorEquiv_toPt : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0})
    (m : (stratum C I).carrier),
    ranFactorEquiv C (CategoryTheory.FinSetSurj.toPt I)
      (pullbackTmul (chartDisjointRingHom C (CategoryTheory.FinSetSurj.toPt I)) 1 m) =
      pullbackTmul (chartDisjointRingHom C (CategoryTheory.FinSetSurj.toPt I)) 1
        (PiTensorProduct.tprod (chartStratumRing C I) fun u ↦
          pullbackTmul (chartFiberProjRingHom C (CategoryTheory.FinSetSurj.toPt I) u) 1
            (diagEquiv C (surjFiberToPtIso I u).inv
              (pullbackTmul (chartDiagRingHom C (surjFiberToPtIso I u).inv) 1 m)))
  /-- Ran associativity of `ranFactorEquiv` under composition `I --p1--> J --p2--> K`
  (Beilinson–Drinfeld, *Chiral Algebras*, §3.4.4(a)). -/
  ranFactorEquiv_comp : ∀ (C : X.EtaleCoordChart) {I J K : CategoryTheory.FinSetSurj.{0}}
    (p1 : I ⟶ J) (p2 : J ⟶ K) (v : ∀ j : J, (stratum C (surjFiber p1 j)).carrier),
    baseChangePiTensor (chartDisjointRingHom C p1)
      (pullbackCoarsenApply (chartDisjointCoarsenRingHom_comp C p1 p2)
        (ranFactorEquiv C (p1 ≫ p2)).toLinearMap
        ((ranFactorEquiv C p1).symm (pullbackTmul (chartDisjointRingHom C p1) 1
          (PiTensorProduct.tprod (chartStratumRing C I)
            (fun j ↦ pullbackTmul (chartFiberProjRingHom C p1 j) 1 (v j)))))) =
      PiTensorProduct.tprod (chartDisjointRing C p1) fun k0 : K ↦
        pullbackSquareMap (chartDisjointFiberRingHom_comp C p1 p2 k0) LinearMap.id
          ((ranFactorEquiv C (surjFiberMap p1 p2 k0)).symm
            (pullbackTmul (chartDisjointRingHom C (surjFiberMap p1 p2 k0)) 1
              (PiTensorProduct.tprod (chartStratumRing C (surjFiber (p1 ≫ p2) k0))
                fun j' : surjFiber p2 k0 ↦
                  pullbackTmul (chartFiberProjRingHom C (surjFiberMap p1 p2 k0) j') 1
                    (diagEquiv C (surjFiberIterIso p1 p2 k0 j').inv
                      (pullbackTmul (chartDiagRingHom C (surjFiberIterIso p1 p2 k0 j').inv) 1
                        (v j'.1))))))
  /-- Diagonal specialization of `ranFactorEquiv` along fiberwise surjections `f : I ⟶ I'` over `J`
  (Beilinson–Drinfeld, *Chiral Algebras*, §3.4.4(b)). -/
  ranFactorEquiv_diag : ∀ (C : X.EtaleCoordChart) {I I' J : CategoryTheory.FinSetSurj.{0}}
    (f : I ⟶ I') (p : I' ⟶ J) (v : ∀ j : J, (stratum C (surjFiber (f ≫ p) j)).carrier),
    ranFactorEquiv C p
      (pullbackSquareMap (chartDisjointDiagRingHom_comp C f p) (diagEquiv C f).toLinearMap
        ((ranFactorEquiv C (f ≫ p)).symm (pullbackTmul (chartDisjointRingHom C (f ≫ p)) 1
          (PiTensorProduct.tprod (chartStratumRing C I)
            (fun j ↦ pullbackTmul (chartFiberProjRingHom C (f ≫ p) j) 1 (v j)))))) =
      pullbackTmul (chartDisjointRingHom C p) 1
        (PiTensorProduct.tprod (chartStratumRing C I') fun j : J ↦
          pullbackTmul (chartFiberProjRingHom C p j) 1
            (diagEquiv C (surjFiberMap f p j)
              (pullbackTmul (chartDiagRingHom C (surjFiberMap f p j)) 1 (v j))))
  /-- Coordinate-refinement compatibility of `ranFactorEquiv` along `C₁ ≤ C₂`. -/
  ranFactorEquiv_res : ∀ {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (v : ∀ j : J, (stratum C2 (surjFiber p j)).carrier),
    ranFactorEquiv C1 p
      (pullbackSquareMap (chartRefinementDisjointRingHom_comp h p)
        (stratumResEquiv h I).toLinearMap
        ((ranFactorEquiv C2 p).symm (pullbackTmul (chartDisjointRingHom C2 p) 1
          (PiTensorProduct.tprod (chartStratumRing C2 I)
            (fun j ↦ pullbackTmul (chartFiberProjRingHom C2 p j) 1 (v j)))))) =
      pullbackTmul (chartDisjointRingHom C1 p) 1
        (PiTensorProduct.tprod (chartStratumRing C1 I) fun j : J ↦
          pullbackTmul (chartFiberProjRingHom C1 p j) 1
            (stratumResEquiv h (surjFiber p j)
              (pullbackTmul (chartRefinementStratumRingHom h (surjFiber p j)) 1 (v j))))
  /-- Factorization compatibility of `stratumUnit` under `ranFactorEquiv`. -/
  ranFactorEquiv_stratumUnit : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}}
    (p : I ⟶ J),
    ranFactorEquiv C p (pullbackTmul (chartDisjointRingHom C p) 1 (stratumUnit C I)) =
      pullbackTmul (chartDisjointRingHom C p) 1
        (PiTensorProduct.tprod (chartStratumRing C I) fun j ↦
          pullbackTmul (chartFiberProjRingHom C p j) 1 (stratumUnit C (surjFiber p j)))
  /-- Regular unit-insertion map `B_{X^I} ⊠ im(1_X) → B_{X^{I ⊔ pt}}` extending across diagonals
  (Beilinson–Drinfeld, *Chiral Algebras*, §3.4.7). -/
  unitInsert : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}),
    LinearMap.range (curveUnit.app C) →ₗ[k]
      (stratum C I).carrier →ₗ[k]
        (stratum C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt)).carrier
  /-- Diagonal specialization `ν^(s)(unitInsert(1_X(1), m)) = m` along any retraction `s` of `inl`
  (ruling out degenerate `curveUnit = 0` on every nontrivial factorization `D`-algebra). -/
  unitInsert_diag : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0})
    (s : CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt ⟶ I),
    (∀ i : I, s (Sum.inl i) = i) → ∀ m : (stratum C I).carrier,
      diagEquiv C s (pullbackTmul (chartDiagRingHom C s) 1
        (unitInsert C I ⟨curveUnit.app C (unitSectionOne X C), unitSectionOne X C, rfl⟩ m)) = m
  /-- Factorization compatibility of `unitInsert(1_X(1), m)` over `U^(coprodUnitSplit I)`. -/
  unitInsert_ranFactor : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0})
    (m : (stratum C I).carrier),
    ranFactorEquiv C (coprodUnitSplit I)
      (pullbackTmul (chartDisjointRingHom C (coprodUnitSplit I)) 1
        (unitInsert C I ⟨curveUnit.app C (unitSectionOne X C), unitSectionOne X C, rfl⟩ m)) =
      pullbackTmul (chartDisjointRingHom C (coprodUnitSplit I)) 1
        (PiTensorProduct.tprod
          (chartStratumRing C (CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt))
          (Sum.rec
            (fun u ↦ pullbackTmul (chartFiberProjRingHom C (coprodUnitSplit I) (Sum.inl u)) 1
              (diagEquiv C (coprodUnitInlIso I u).inv
                (pullbackTmul (chartDiagRingHom C (coprodUnitInlIso I u).inv) 1 m)))
            (fun u ↦ pullbackTmul (chartFiberProjRingHom C (coprodUnitSplit I) (Sum.inr u)) 1
              (stratumUnit C (surjFiber (coprodUnitSplit I) (Sum.inr u))))))
  /-- Absence of nonzero sections supported strictly on off-fiber diagonals. -/
  torsionFree_disjoint : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}}
    (p : I ⟶ J), Function.Injective (chartDisjointRingHom C p) →
    Function.Injective (fun m : (stratum C I).carrier ↦
      pullbackTmul (chartDisjointRingHom C p) 1 m)

/-- Non-degeneracy of `curveUnit`: if `curveUnit` vanishes on an étale chart `C`, every stratum
`B(V_C^I)` and curve section space `B_X(C)` vanishes identically. -/
theorem FactorizationDAlgebra.subsingleton_of_curveUnit_eq_zero {k : Type u} [Field k]
    [CharZero k] {X : SmoothCurve k} (B : FactorizationDAlgebra X) (C : X.EtaleCoordChart)
    (h0 : B.curveUnit.app C (unitSectionOne X C) = 0) :
    (∀ (I : CategoryTheory.FinSetSurj.{0}) (m : (B.stratum C I).carrier), m = 0) ∧
      ∀ x : B.curveModule.sections C, x = 0 := by
  have hstr : ∀ (I : CategoryTheory.FinSetSurj.{0}) (m : (B.stratum C I).carrier), m = 0 := by
    intro I m
    obtain ⟨i0⟩ := I.2.1
    let s : CategoryTheory.FinSetSurj.coprod I CategoryTheory.FinSetSurj.pt ⟶ I :=
      CategoryTheory.FinSetSurj.homMk (Sum.elim id fun _ ↦ i0) fun i ↦ ⟨Sum.inl i, rfl⟩
    have hu0 : (⟨B.curveUnit.app C (unitSectionOne X C), unitSectionOne X C, rfl⟩ :
        LinearMap.range (B.curveUnit.app C)) = 0 := Subtype.ext h0
    have hm := B.unitInsert_diag C I s (fun _ ↦ rfl) m
    rw [hu0, map_zero, LinearMap.zero_apply,
      show pullbackTmul (chartDiagRingHom C s) 1 (0 : (B.stratum C _).carrier) = 0 from
        tmul_zero _ _, map_zero] at hm
    exact hm.symm
  refine ⟨hstr, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (B.ptEquiv C).surjective x
  have hz0 : z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul a m => rw [hstr _ m, tmul_zero]
    | add u v hu hv => rw [hu, hv, add_zero]
  rw [hz0, map_zero]

/-- Morphism of factorization `D`-algebras on `X` intertwining curve, refinement, diagonal,
singleton, unit, and Ran factorization structures. -/
@[ext] structure FactorizationDAlgebra.Hom {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} (B1 B2 : FactorizationDAlgebra X) where
  /-- Underlying morphism in `LeftDModule X`. -/
  curveHom : B1.curveModule ⟶ B2.curveModule
  /-- Compatible horizontal morphisms across strata. -/
  stratumHom : ∀ (C : X.EtaleCoordChart) (I : CategoryTheory.FinSetSurj.{0}),
    (B1.stratum C I).carrier →ₗ[chartStratumRing C I] (B2.stratum C I).carrier
  /-- Horizontality of `stratumHom`. -/
  comm_conn : ∀ C I d m,
    stratumHom C I ((B1.stratum C I).conn d m) = (B2.stratum C I).conn d (stratumHom C I m)
  /-- Compatibility with diagonal pullback isomorphisms. -/
  comm_diag : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (b : chartStratumRing C J) (m : (B1.stratum C I).carrier),
    stratumHom C J (B1.diagEquiv C p (pullbackTmul (chartDiagRingHom C p) b m)) =
      B2.diagEquiv C p (pullbackTmul (chartDiagRingHom C p) b (stratumHom C I m))
  /-- Preservation of the curve unit `1_X : O_X ⟶ B_X`. -/
  comm_unit : B1.curveUnit ≫ curveHom = B2.curveUnit
  /-- Preservation of stratum units `1_{C, I}`. -/
  comm_stratumUnit : ∀ C I, stratumHom C I (B1.stratumUnit C I) = B2.stratumUnit C I
  /-- Compatibility of `curveHom` and `stratumHom` across `ptEquiv`. -/
  comm_ptEquiv : ∀ (C : X.EtaleCoordChart) (a : C.Ring)
    (m : (B1.stratum C CategoryTheory.FinSetSurj.pt).carrier),
    curveHom.app C (B1.ptEquiv C (pullbackTmul (chartPtRingHom C) a m)) =
      B2.ptEquiv C (pullbackTmul (chartPtRingHom C) a
        (stratumHom C CategoryTheory.FinSetSurj.pt m))
  /-- Compatibility of `stratumHom` across chart refinement comparisons `stratumResEquiv`. -/
  comm_stratumRes : ∀ {C1 C2 : X.EtaleCoordChart} (h : SmoothCurve.CoordChartRefinement C1 C2)
    (I : CategoryTheory.FinSetSurj.{0}) (b : chartStratumRing C1 I)
    (m : (B1.stratum C2 I).carrier),
    stratumHom C1 I (B1.stratumResEquiv h I
      (pullbackTmul (chartRefinementStratumRingHom h I) b m)) =
      B2.stratumResEquiv h I
        (pullbackTmul (chartRefinementStratumRingHom h I) b (stratumHom C2 I m))
  /-- Compatibility of `stratumHom` across Ran factorization isomorphisms `ranFactorEquiv`. -/
  comm_ranFactor : ∀ (C : X.EtaleCoordChart) {I J : CategoryTheory.FinSetSurj.{0}} (p : I ⟶ J)
    (u : chartDisjointRing C p) (m : (B1.stratum C I).carrier),
    pullbackMap (chartDisjointRingHom C p)
      (chartExternalBoxMap C p (fun j ↦ stratumHom C (surjFiber p j)))
      (B1.ranFactorEquiv C p (pullbackTmul (chartDisjointRingHom C p) u m)) =
      B2.ranFactorEquiv C p
        (pullbackTmul (chartDisjointRingHom C p) u (stratumHom C I m))

noncomputable instance instCategoryFactorizationDAlgebra {k : Type u} [Field k] [CharZero k]
    (X : SmoothCurve k) : Category (FactorizationDAlgebra X) where
  Hom B1 B2 := FactorizationDAlgebra.Hom B1 B2
  id B :=
    { curveHom := 𝟙 B.curveModule, stratumHom := fun _ _ ↦ LinearMap.id
      comm_conn := fun _ _ _ _ ↦ rfl, comm_diag := fun _ {_ _} _ _ _ ↦ rfl
      comm_unit := Category.comp_id B.curveUnit, comm_stratumUnit := fun _ _ ↦ rfl
      comm_ptEquiv := fun _ _ _ ↦ rfl, comm_stratumRes := fun _ _ _ _ ↦ rfl
      comm_ranFactor := fun C {_ _} p u m ↦ by simp [chartExternalBoxMap_id] }
  comp f g :=
    { curveHom := f.curveHom ≫ g.curveHom
      stratumHom := fun C I ↦ (g.stratumHom C I).comp (f.stratumHom C I)
      comm_conn := fun C I d m ↦ by simp only [LinearMap.comp_apply, f.comm_conn, g.comm_conn]
      comm_diag := fun C {_ _} p b m ↦ by simp only [LinearMap.comp_apply, f.comm_diag, g.comm_diag]
      comm_unit := by rw [← Category.assoc, f.comm_unit, g.comm_unit]
      comm_stratumUnit := fun C I ↦ by
        simp only [LinearMap.comp_apply, f.comm_stratumUnit, g.comm_stratumUnit]
      comm_ptEquiv := fun C a m ↦ by
        simp only [ChiralAlgebra.LeftDModule.comp_app, LinearMap.comp_apply, f.comm_ptEquiv,
          g.comm_ptEquiv]
      comm_stratumRes := fun h I b m ↦ by
        simp only [LinearMap.comp_apply, f.comm_stratumRes, g.comm_stratumRes]
      comm_ranFactor := fun C {_ _} p u m ↦ by
        rw [chartExternalBoxMap_comp, pullbackMap_comp, LinearMap.comp_apply, f.comm_ranFactor,
          g.comm_ranFactor, LinearMap.comp_apply] }
@[ext] lemma FactorizationDAlgebra.hom_ext {k : Type u} [Field k] [CharZero k]
    {X : SmoothCurve k} {B1 B2 : FactorizationDAlgebra X} {f g : B1 ⟶ B2}
    (hc : FactorizationDAlgebra.Hom.curveHom (B1 := B1) (B2 := B2) f =
      FactorizationDAlgebra.Hom.curveHom (B1 := B1) (B2 := B2) g)
    (hs : FactorizationDAlgebra.Hom.stratumHom (B1 := B1) (B2 := B2) f =
      FactorizationDAlgebra.Hom.stratumHom (B1 := B1) (B2 := B2) g) : f = g :=
  FactorizationDAlgebra.Hom.ext hc hs
/-- Forgetful functor sending a factorization `D`-algebra `B` to its curve `D_X`-module `B_X`. -/
noncomputable def FactorizationDAlgebra.curveModuleFunctor {k : Type u} [Field k]
    [CharZero k] (X : SmoothCurve k) : FactorizationDAlgebra X ⥤ ChiralAlgebra.LeftDModule X where
  obj B := B.curveModule
  map {B1 B2} f := FactorizationDAlgebra.Hom.curveHom (B1 := B1) (B2 := B2) f
end FactorizationAlgebra
end AlgebraicGeometry
