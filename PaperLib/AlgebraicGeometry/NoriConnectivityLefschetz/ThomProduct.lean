/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.OpenDuality
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Rational Thom Classes, Relative Cross/Cap Products, and Product Thom Constant

Let `F` and `H` be finite-dimensional real normed vector spaces of real dimensions `r` and `d`.

This module constructs:
1. The rational Thom class `thomClass F ∈ H^r(F, {0}ᶜ; ℚ)` (normalized to pair to `1` with
   `euclidLocalClass F 0`) and its closed-ball pullbacks
   `thomClassBall F hε ∈ H^r(F, (closedBall 0 ε)ᶜ; ℚ)`.
2. The rational relative cross product `relProdCross` and relative half-cap product `relHalfCap`,
   together with Kronecker compatibility (`relHalfCap_comp_singularKronecker`) and relative
   cap–cup associativity (`relHalfCap_comp_singularCap`).
3. The universal product Thom constant `thomProdConst F H : ℚ` satisfying
   `thomClassProd F H = thomProdConst F H • thomClass (F × H)`, and its nonvanishing
   `thomProdConst_ne_zero`, proved via stereographic compactification into unit spheres and
   the absolute cross-product Kronecker formula.

## Main declarations

* `AlgebraicGeometry.thomClass`,
  `AlgebraicGeometry.singularKronecker_thomClass_euclidLocalClass`,
  `AlgebraicGeometry.thomClass_ne_zero`,
  `AlgebraicGeometry.singularCohomology_complSingleton_eq_smul_thomClass`:
  rational Thom class of a finite-dimensional real normed space and its uniqueness characterization.
* `AlgebraicGeometry.thomClassBall`, `AlgebraicGeometry.thomClassBall_def`,
  `AlgebraicGeometry.thomClassBall_pullback_le`,
  `AlgebraicGeometry.singularKronecker_thomClassBall_euclidFundClass`:
  closed-ball Thom classes, radius compatibility, and fundamental-class pairing.
* `AlgebraicGeometry.relProdCross`, `AlgebraicGeometry.relProdCross_apply`,
  `AlgebraicGeometry.relProdCross_naturality`, `AlgebraicGeometry.relHalfCap`,
  `AlgebraicGeometry.relHalfCap_naturality`,
  `AlgebraicGeometry.relHalfCap_comp_singularKronecker`,
  `AlgebraicGeometry.relHalfCap_comp_singularCap`:
  rational relative cross and half-cap products with naturality, Kronecker, and cap–cup laws.
* `AlgebraicGeometry.thomClassProd`, `AlgebraicGeometry.thomProdConst`,
  `AlgebraicGeometry.thomClassProd_eq_smul_thomClass`,
  `AlgebraicGeometry.singularKronecker_relProdCross_thomClass`,
  `AlgebraicGeometry.thomProdConst_ne_zero`:
  product Thom class, universal product Thom constant, and its nonvanishing.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology TopologicalSpace Topology Simplicial

namespace AlgebraicGeometry

/-! ### Auxiliary Helpers -/

section Helpers

private abbrev sChain (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex ratMod

private lemma ofSubsetMap_id_comp {Y : TopCat.{0}} {A B C : Set Y}
    (h₁ : Set.MapsTo (𝟙 Y) A B) (h₂ : Set.MapsTo (𝟙 Y) B C) :
    TopPair.ofSubsetMap (𝟙 Y) h₁ ≫ TopPair.ofSubsetMap (𝟙 Y) h₂ =
      TopPair.ofSubsetMap (𝟙 Y) (h₂.comp h₁) :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq h₁ h₂ (h₂.comp h₁) (Category.id_comp _)

private def pairIsoOfEq {Y : TopCat.{0}} {A B : Set Y} (h : A = B) :
    TopPair.ofSubset A ≅ TopPair.ofSubset B where
  hom := TopPair.ofSubsetMap (𝟙 Y) (mapsTo_id_of_subset h.subset)
  inv := TopPair.ofSubsetMap (𝟙 Y) (mapsTo_id_of_subset h.superset)
  hom_inv_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)
  inv_hom_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)

private lemma leftUnitor_eq_rightUnitor_ratMod :
    (λ_ ratMod).hom = (ρ_ ratMod).hom := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change a * b = b * a
    exact mul_comm a b
  | add x y hx hy => simp [map_add, hx, hy]

private lemma mono_singularCohomologyπ_of_contractible {X : TopCat.{0}} {A : Set X}
    [ContractibleSpace ↥A] (n : ℕ) :
    Mono ((TopPair.ofSubset A).singularCohomologyπ ratMod ℚ ratMod n) := by
  cases n with
  | zero => infer_instance
  | succ m =>
    obtain ⟨y, hy⟩ := (contractible_iff_id_nullhomotopic (↥A)).1 inferInstance
    let P := TopPair.ofSubset A
    let c : P.fst ⟶ P.snd := TopCat.ofHom (ContinuousMap.const X y)
    have hcomp : ContinuousMap.Homotopic (P.map ≫ c).hom (ContinuousMap.id ↥A) := by
      change ContinuousMap.Homotopic (ContinuousMap.const (↥A) y) (ContinuousMap.id (↥A))
      exact hy.symm
    have hsec : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) c m ≫
        TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) P.map m = 𝟙 _ := by
      rw [← TopCat.singularCohomologyMap_comp,
        TopCat.Homotopy.congr_singularCohomologyMap (g := 𝟙 P.snd) hcomp.some ratMod ℚ ratMod m,
        TopCat.singularCohomologyMap_id]
    have hδ : P.singularCohomologyδ ratMod ℚ ratMod m (m + 1) rfl = 0 := by
      have h0 := P.singularCohomologyMap_comp_singularCohomologyδ ratMod ℚ ratMod m (m + 1) rfl
      calc P.singularCohomologyδ ratMod ℚ ratMod m (m + 1) rfl
          = (TopCat.singularCohomologyMap c m ≫ TopCat.singularCohomologyMap P.map m) ≫
              P.singularCohomologyδ ratMod ℚ ratMod m (m + 1) rfl := by
            rw [hsec, Category.id_comp]
        _ = TopCat.singularCohomologyMap c m ≫ 0 := by rw [Category.assoc, h0]
        _ = 0 := comp_zero
    exact (P.singularCohomology_exact_relative ratMod ℚ ratMod m (m + 1) rfl).mono_g hδ

end Helpers

/-! ### Thom Class of a Finite-Dimensional Real Normed Space -/

section ThomClass

variable (F : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Auxiliary linear isomorphism `H^r(F, {0}ᶜ; ℚ) ≃ₗ[ℚ] ℚ` evaluated at `euclidLocalClass F 0`. -/
private lemma singularKronecker_complSingleton_ne_zero :
    ((TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularKronecker ℚ
      (Module.finrank ℝ F)
      ((TauCeti.singularCohomologyComplSingletonFinrankEquivSelf ratMod
        (OpenPartialHomeomorph.refl F) (by simp : (0 : F) ∈ (OpenPartialHomeomorph.refl F).source)
        ).symm (1 : ℚ))
      (euclidLocalClass F 0) : ℚ) ≠ (0 : ℚ) := by
  let P := TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))
  let r := Module.finrank ℝ F
  let h0src : (0 : F) ∈ (OpenPartialHomeomorph.refl F).source := by simp
  let eH := TauCeti.singularHomologyComplSingletonFinrankIso ratMod
    (OpenPartialHomeomorph.refl F) h0src
  let eC := TauCeti.singularCohomologyComplSingletonFinrankEquivSelf ratMod
    (OpenPartialHomeomorph.refl F) h0src
  intro h0
  have hall : ∀ α : P.singularCohomology ratMod ℚ ratMod r,
      P.singularKronecker ℚ r α (euclidLocalClass F 0) = (0 : ℚ) := by
    intro α
    have hα : α = (eC α : ℚ) • eC.symm (1 : ℚ) := by
      apply eC.injective
      rw [map_smul, eC.apply_symm_apply]
      exact (mul_one (eC α : ℚ)).symm
    rw [hα, map_smul]
    change (eC α : ℚ) * (P.singularKronecker ℚ r (eC.symm (1 : ℚ)) (euclidLocalClass F 0) : ℚ) = 0
    rw [show (P.singularKronecker ℚ r (eC.symm (1 : ℚ)) (euclidLocalClass F 0) : ℚ) = 0 from h0,
      mul_zero]
  obtain ⟨α, hα⟩ := (singularKronecker_bijective_rat P r).2 eH.hom
  have hzero : eH.hom (euclidLocalClass F 0) = 0 := by
    have h1 := ConcreteCategory.congr_hom hα (euclidLocalClass F 0)
    exact h1.symm.trans (hall α)
  have hloc0 : euclidLocalClass F 0 = 0 := by
    have h2 := congrArg eH.inv hzero
    rw [← ConcreteCategory.comp_apply, eH.hom_inv_id, ModuleCat.id_apply, map_zero] at h2
    exact h2
  exact euclidLocalClass_ne_zero F 0 hloc0

/-- The canonical rational Thom class `thomClass F ∈ H^r(F, {0}ᶜ; ℚ)` (`r = finrank ℝ F`),
uniquely normalized to pair to `1` with `euclidLocalClass F 0`. -/
def thomClass :
    (TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularCohomology
      ratMod ℚ ratMod (Module.finrank ℝ F) :=
  let u := (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf ratMod
    (OpenPartialHomeomorph.refl F) (by simp : (0 : F) ∈ (OpenPartialHomeomorph.refl F).source)
    ).symm (1 : ℚ)
  let c : ℚ := (TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularKronecker ℚ
    (Module.finrank ℝ F) u (euclidLocalClass F 0)
  c⁻¹ • u

/-- The Thom class pairs to `1` with the canonical local generator `euclidLocalClass F 0`. -/
@[simp]
lemma singularKronecker_thomClass_euclidLocalClass :
    (TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularKronecker ℚ
      (Module.finrank ℝ F) (thomClass F) (euclidLocalClass F 0) = (1 : ℚ) := by
  dsimp only [thomClass]
  rw [map_smul]
  let c : ℚ := (TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularKronecker ℚ
    (Module.finrank ℝ F)
    ((TauCeti.singularCohomologyComplSingletonFinrankEquivSelf ratMod
      (OpenPartialHomeomorph.refl F) (by simp : (0 : F) ∈ (OpenPartialHomeomorph.refl F).source)
      ).symm (1 : ℚ))
    (euclidLocalClass F 0)
  change c⁻¹ * c = (1 : ℚ)
  exact inv_mul_cancel₀ (singularKronecker_complSingleton_ne_zero F)

/-- The canonical rational Thom class `thomClass F` is nonzero. -/
lemma thomClass_ne_zero : thomClass F ≠ 0 := by
  intro h0
  have h1 := singularKronecker_thomClass_euclidLocalClass F
  rw [h0, map_zero] at h1
  exact (zero_ne_one (α := ℚ)) h1

/-- Every cohomology class in `H^r(F, {0}ᶜ; ℚ)` is a scalar multiple of `thomClass F`, with
coefficient given by its Kronecker pairing with `euclidLocalClass F 0`. -/
lemma singularCohomology_complSingleton_eq_smul_thomClass
    (α : (TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularCohomology
      ratMod ℚ ratMod (Module.finrank ℝ F)) :
    α = ((TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularKronecker ℚ
      (Module.finrank ℝ F) α (euclidLocalClass F 0) : ℚ) • thomClass F := by
  let e := TauCeti.singularCohomologyComplSingletonFinrankEquivSelf ratMod
    (OpenPartialHomeomorph.refl F) (by simp : (0 : F) ∈ (OpenPartialHomeomorph.refl F).source)
  let a : ℚ := e α
  let b : ℚ := e (thomClass F)
  have ht_ne : b ≠ 0 := fun h0 ↦
    thomClass_ne_zero F (e.injective (h0.trans (map_zero e).symm))
  let q : ℚ := a / b
  have hα : α = q • thomClass F := by
    apply e.injective
    rw [map_smul]
    change a = q * b
    exact (div_mul_cancel₀ a ht_ne).symm
  have hq : ((TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularKronecker ℚ
      (Module.finrank ℝ F) α (euclidLocalClass F 0) : ℚ) = q := by
    rw [hα, map_smul]
    change q * ((TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularKronecker ℚ
      (Module.finrank ℝ F) (thomClass F) (euclidLocalClass F 0) : ℚ) = q
    rw [singularKronecker_thomClass_euclidLocalClass, mul_one]
  rw [hq]
  exact hα

/-- The closed-ball Thom class `thomClassBall F hε ∈ H^r(F, (closedBall 0 ε)ᶜ; ℚ)`, obtained by
pulling back `thomClass F` along `(F, (closedBall 0 ε)ᶜ) ⟶ (F, {0}ᶜ)`. -/
def thomClassBall {ε : ℝ} (hε : 0 < ε) :
    (TopPair.ofSubset ((Metric.closedBall (0 : F) ε)ᶜ : Set (TopCat.of F))).singularCohomology
      ratMod ℚ ratMod (Module.finrank ℝ F) :=
  TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
      (mapsTo_id_of_subset (Set.compl_subset_compl.2
        (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self hε.le)))))
    (Module.finrank ℝ F) (thomClass F)

/-- Definitional characterization of `thomClassBall F hε` as the pullback of `thomClass F`. -/
lemma thomClassBall_def {ε : ℝ} (hε : 0 < ε) :
    thomClassBall F hε =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
          (mapsTo_id_of_subset (Set.compl_subset_compl.2
            (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self hε.le)))))
        (Module.finrank ℝ F) (thomClass F) := by
  rfl

/-- Pulling back `thomClassBall F hε₁` along `closedBall 0 ε₁ ⊆ closedBall 0 ε₂` yields
`thomClassBall F hε₂`. -/
lemma thomClassBall_pullback_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h : ε₁ ≤ ε₂) :
    TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
        (mapsTo_id_of_subset (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall h))))
      (Module.finrank ℝ F) (thomClassBall F hε₁) = thomClassBall F hε₂ := by
  rw [thomClassBall, ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    ofSubsetMap_id_comp]
  rfl

/-- The closed-ball Thom class pairs to `1` with the Euclidean fundamental class of the closed
ball. -/
lemma singularKronecker_thomClassBall_euclidFundClass {ε : ℝ} (hε : 0 < ε) :
    (TopPair.ofSubset ((Metric.closedBall (0 : F) ε)ᶜ : Set (TopCat.of F))).singularKronecker ℚ
      (Module.finrank ℝ F) (thomClassBall F hε)
      (euclidFundClass (isCompact_closedBall (0 : F) ε)) = (1 : ℚ) := by
  have h0K : (0 : F) ∈ Metric.closedBall (0 : F) ε := Metric.mem_closedBall_self hε.le
  let f := TopPair.ofSubsetMap (𝟙 (TopCat.of F))
    (mapsTo_id_of_subset (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h0K)))
  have hnat := ConcreteCategory.congr_hom
    (TopPair.singularKronecker_naturality (R := ratMod) (k := ℚ) (M := ratMod) f
      (Module.finrank ℝ F) (thomClass F)) (euclidFundClass (isCompact_closedBall (0 : F) ε))
  simp only [ConcreteCategory.comp_apply] at hnat
  have hres : TopPair.singularHomologyMap f ratMod (Module.finrank ℝ F)
      (euclidFundClass (isCompact_closedBall (0 : F) ε)) = euclidLocalClass F 0 := by
    have h1 := localHomologyRestriction_euclidFundClass (isCompact_closedBall (0 : F) ε) h0K
    rw [TauCeti.localHomologyRestriction_def] at h1
    exact h1
  rw [thomClassBall, hnat, hres, singularKronecker_thomClass_euclidLocalClass]

end ThomClass

/-! ### Relative Cross Product and Relative Half-Cap Product -/

section RelativeCrossAndHalfCap

/-- The rational relative cross product `H^p(X, A; ℚ) × H^q(Y, B; ℚ) ⟶ H^n(X × Y, A × Y ∪ X × B; ℚ)`
for open subsets `A ⊆ X` and `B ⊆ Y` (`p + q = n`), with coefficients in `ratMod = ℚ`. -/
def relProdCross (X Y : TopCat.{0}) {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset A).singularCohomology ratMod ℚ ratMod p →ₗ[ℚ]
      (TopPair.ofSubset B).singularCohomology ratMod ℚ ratMod q →ₗ[ℚ]
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularCohomology
          ratMod ℚ ratMod n :=
  (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom (fst X Y ⁻¹' A) (snd X Y ⁻¹' B)
    (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union hA)
    (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hB) p q n h).compl₁₂
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _)) p).hom
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _)) q).hom

/-- Evaluation formula for the rational relative cross product `relProdCross`. -/
@[simp]
lemma relProdCross_apply (X Y : TopCat.{0}) {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology ratMod ℚ ratMod p)
    (b : (TopPair.ofSubset B).singularCohomology ratMod ℚ ratMod q) :
    relProdCross X Y hA hB p q n h a b =
      TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
        (fst X Y ⁻¹' A) (snd X Y ⁻¹' B)
        (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union hA)
        (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hB) p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _))
          p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _))
          q b) := by
  rfl

/-- Naturality of `relProdCross` along maps of pairs `(X, A) ⟶ (X', A')` and `(Y, B) ⟶ (Y', B')`. -/
lemma relProdCross_naturality {X Y X' Y' : TopCat.{0}} {A : Set X} {B : Set Y}
    {A' : Set X'} {B' : Set Y'} (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A') (hB' : IsOpen B')
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B')
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A').singularCohomology ratMod ℚ ratMod p)
    (b : (TopPair.ofSubset B').singularCohomology ratMod ℚ ratMod q) :
    relProdCross X Y hA hB p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hf) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hg) q b) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (f ⊗ₘ g)
          ((TopCat.mapsTo_tensorHom_preimage_fst f g hf).union_union
            (TopCat.mapsTo_tensorHom_preimage_snd f g hg))) n
        (relProdCross X' Y' hA' hB' p q n h a b) := by
  rw [relProdCross_apply, relProdCross_apply,
    ← TopCat.singularRelativeCup_naturality, ← TopPair.singularCohomologyMap_comp_apply,
    ← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (tensorHom_fst f g),
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (tensorHom_snd f g)]
  exacts [TopCat.mapsTo_tensorHom_preimage_fst f g hf, TopCat.mapsTo_tensorHom_preimage_snd f g hg]

private def leftUnitorAction (B : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    ((tensorLeft ratMod).mapHomologicalComplex _).obj B ⟶ B where
  f n := (λ_ (B.X n)).hom
  comm' _ _ _ := (leftUnitor_naturality _).symm

private lemma leftUnitorAction_naturality {B B' : ChainComplex (ModuleCat.{0} ℚ) ℕ} (g : B ⟶ B') :
    leftUnitorAction B ≫ g = ((tensorLeft ratMod).mapHomologicalComplex _).map g ≫
      leftUnitorAction B' := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  exact (leftUnitor_naturality (g.f n)).symm

private lemma leftUnitorAction_eq_chainComplexPairing (X : TopCat.{0}) :
    leftUnitorAction (sChain X) = (TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  exact (SSet.chainComplexPairing_leftUnitor_hom_f (TopCat.toSSet.obj X) ratMod n).symm

private lemma isIso_homologyMap_smallPairToUnion {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    IsIso (SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n) := by
  have : QuasiIso (SSet.chainComplexMap
      (TopCat.smallSingularSubcomplexPairToUnion U V).left ratMod) := by
    rw [TopCat.smallSingularSubcomplexPairToUnion_left]
    exact TopCat.quasiIso_chainComplexMap_smallSingularSubcomplexToUnion ratMod U V
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
  have : IsIso (SSet.chainComplexMap
      (TopCat.smallSingularSubcomplexPairToUnion U V).right ratMod) := by
    rw [TopCat.chainComplexMap_smallSingularSubcomplexPairToUnion_right]
    exact IsIso.id _
  have : QuasiIso (SSet.chainComplexMap
      (TopCat.smallSingularSubcomplexPairToUnion U V).right ratMod) := quasiIso_of_isIso _
  exact SSetPair.isIso_homologyMap_of_quasiIso _ ratMod n

/-- **The relative half-cap product** `H^p(X, U; ℚ) →ₗ[ℚ] (H_n(X, U ∪ V; ℚ) ⟶ H_q(X, V; ℚ))`
for open subsets `U, V ⊆ X` (`p + q = n`), induced by `TopCat.relativeAlexanderWhitneyDiagonal`
and the small-chain isomorphism `(X; U + V) ≃ (X, U ∪ V)`. -/
def relHalfCap {X : TopCat.{0}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset U).singularCohomology ratMod ℚ ratMod p →ₗ[ℚ]
      ((TopPair.ofSubset (U ∪ V)).singularHomology ratMod n ⟶
        (TopPair.ofSubset V).singularHomology ratMod q) :=
  have := isIso_homologyMap_smallPairToUnion hU hV n
  let precomp : ((X.smallSingularSubcomplex ![U, V]).pair.homology ratMod n ⟶
      (TopPair.ofSubset V).singularHomology ratMod q) →ₗ[ℚ]
      ((TopPair.ofSubset (U ∪ V)).singularHomology ratMod n ⟶
        (TopPair.ofSubset V).singularHomology ratMod q) :=
    { toFun := fun f ↦
        inv (SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n) ≫ f
      map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun _ _ ↦ by simp }
  precomp.comp (TauCeti.ChainComplex.cap ℚ
    (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
    (leftUnitorAction ((TopPair.ofSubset V).singularChainComplex ratMod)) p q n h)

private lemma homologyMap_smallPairToUnion_comp_relHalfCap {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology ratMod ℚ ratMod p) :
    SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n ≫
        relHalfCap hU hV p q n h a =
      TauCeti.ChainComplex.cap ℚ
        (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
        (leftUnitorAction ((TopPair.ofSubset V).singularChainComplex ratMod)) p q n h a := by
  have := isIso_homologyMap_smallPairToUnion hU hV n
  change SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n ≫
    inv (SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n) ≫ _ = _
  rw [IsIso.hom_inv_id_assoc]

/-- Naturality of the relative half-cap product under maps `f : X ⟶ Y` carrying `U` into `U'` and
`V` into `V'`. -/
lemma relHalfCap_naturality {X Y : TopCat.{0}} {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hU' : IsOpen U') (hV' : IsOpen V')
    (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U').singularCohomology ratMod ℚ ratMod p) :
    relHalfCap hU hV p q n h (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hfU) p a) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap f hfV) ratMod q =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap f (hfU.union_union hfV)) ratMod n ≫
        relHalfCap hU' hV' p q n h a := by
  have := isIso_homologyMap_smallPairToUnion hU hV n
  refine (cancel_epi (SSetPair.homologyMap
    (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n)).1 ?_
  have hcomm : SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap f (hfU.union_union hfV)) ratMod n =
      SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairMap f hfU hfV) ratMod n ≫
        SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U' V') ratMod n := by
    rw [TopPair.singularHomologyMap, ← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
      TopCat.smallSingularSubcomplexPairToUnion_comp_ofSubsetMap]
  rw [← Category.assoc, homologyMap_smallPairToUnion_comp_relHalfCap,
    ← Category.assoc, hcomm, Category.assoc, homologyMap_smallPairToUnion_comp_relHalfCap]
  exact TauCeti.ChainComplex.cap_naturality _ _ _ _ _ _ _ _
    (TopCat.relativeAlexanderWhitneyDiagonal_naturality f hfU hfV (λ_ ratMod).inv)
    (leftUnitorAction_naturality _) p q n h a

/-- **Kronecker pairing of a relative half-cap product**: `⟨b, x ⌢_U a⟩ = ⟨a ⌣_{rel} b, x⟩`. -/
lemma relHalfCap_comp_singularKronecker {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology ratMod ℚ ratMod p)
    (b : (TopPair.ofSubset V).singularCohomology ratMod ℚ ratMod q) :
    relHalfCap hU hV p q n h a ≫ (TopPair.ofSubset V).singularKronecker ℚ q b =
      (TopPair.ofSubset (U ∪ V)).singularKronecker ℚ n
        (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom U V
          (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
          p q n h a b) := by
  have := isIso_homologyMap_smallPairToUnion hU hV n
  refine (cancel_epi (SSetPair.homologyMap
    (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n)).1 ?_
  rw [← Category.assoc, homologyMap_smallPairToUnion_comp_relHalfCap,
    TopPair.singularKronecker_def, TopPair.singularKronecker_def]
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  have h1 := TauCeti.ChainComplex.cap_comp_kronecker
    (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
    (leftUnitorAction ((TopPair.ofSubset V).singularChainComplex ratMod))
    (λ_ ratMod).hom p q n h φ ψ ψ (leftUnitor_naturality _).symm
  have h2 := TauCeti.ChainComplex.kronecker_naturality (k := ℚ) (Y := ratMod)
    (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod) n
    (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom U V
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) p q n h
      (((TopPair.ofSubset U).singularCochainComplex ratMod ℚ ratMod).homologyπ p φ)
      (((TopPair.ofSubset V).singularCochainComplex ratMod ℚ ratMod).homologyπ q ψ))
  have h3 := TopCat.homologyMap_cochainComplexMap_singularRelativeCup ℚ
    (λ_ ratMod).inv (λ_ ratMod).hom U V
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) p q n h
    (((TopPair.ofSubset U).singularCochainComplex ratMod ℚ ratMod).homologyπ p φ)
    (((TopPair.ofSubset V).singularCochainComplex ratMod ℚ ratMod).homologyπ q ψ)
  exact h1.trans ((congrArg _ h3.symm).trans h2)

private lemma smallPairLeftDiagonal_cond {X : TopCat.{0}} (U V : Set X) :
    SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod ≫
      X.alexanderWhitneyDiagonal (λ_ ratMod).inv ≫
        ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod ⊗ₘ 𝟙 (sChain X)) = 0 := by
  let π : (TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat ℚ)) ⟶
      (X.smallSingularSubcomplex ![U, V]).pair.chainComplex ratMod :=
    (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod
  have hsub : SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι (𝟙_ (ModuleCat ℚ)) ≫
      π = 0 :=
    (X.smallSingularSubcomplex ![U, V]).pair.chainComplex_condition ratMod
  change SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod ≫
      X.alexanderWhitneyDiagonal (λ_ ratMod).inv ≫ (π ⊗ₘ 𝟙 (sChain X)) = 0
  refine TopCat.chainComplexMap_smallSingularSubcomplex_ι_comp_eq_zero ![U, V] _
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have h0 : SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.subtypeVal (![U, V] 0)))) (𝟙_ (ModuleCat ℚ)) ≫ π = 0 := by
      have hfac := TopCat.toSmallSingularSubcomplex_ι ![U, V] (S := ![U, V] 0) (i := 0) (le_refl _)
      have hcomp : SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex ![U, V]
              (S := ![U, V] 0) (i := 0) (le_refl _) ≫
            (X.smallSingularSubcomplex ![U, V]).ι) (𝟙_ (ModuleCat ℚ)) =
          SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex ![U, V]
              (S := ![U, V] 0) (i := 0) (le_refl _)) (𝟙_ (ModuleCat ℚ)) ≫
            SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι (𝟙_ (ModuleCat ℚ)) :=
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (𝟙_ (ModuleCat ℚ))).map_comp _ _
      rw [← hfac, hcomp, Category.assoc, hsub, comp_zero]
    rw [TopCat.alexanderWhitneyDiagonal_naturality_assoc, tensorHom_comp_tensorHom, h0]
    exact (congrArg _ (HomologicalComplex.mapBifunctorMap_zero_left _ _ _ _ _)).trans comp_zero
  · have h1 : SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.subtypeVal (![U, V] 1)))) (𝟙_ (ModuleCat ℚ)) ≫ π = 0 := by
      have hfac := TopCat.toSmallSingularSubcomplex_ι ![U, V] (S := ![U, V] 1) (i := 1) (le_refl _)
      have hcomp : SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex ![U, V]
              (S := ![U, V] 1) (i := 1) (le_refl _) ≫
            (X.smallSingularSubcomplex ![U, V]).ι) (𝟙_ (ModuleCat ℚ)) =
          SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex ![U, V]
              (S := ![U, V] 1) (i := 1) (le_refl _)) (𝟙_ (ModuleCat ℚ)) ≫
            SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι (𝟙_ (ModuleCat ℚ)) :=
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (𝟙_ (ModuleCat ℚ))).map_comp _ _
      rw [← hfac, hcomp, Category.assoc, hsub, comp_zero]
    rw [TopCat.alexanderWhitneyDiagonal_naturality_assoc, tensorHom_comp_tensorHom, h1]
    exact (congrArg _ (HomologicalComplex.mapBifunctorMap_zero_left _ _ _ _ _)).trans comp_zero

/-- Auxiliary left diagonal `C(X; U + V) ⟶ C(X; U + V) ⊗ C(X)` descending `X`'s Alexander–Whitney
diagonal along the quotient map `C(X) ⟶ C(X; U + V)`. -/
private def smallPairLeftDiagonal {X : TopCat.{0}} (U V : Set X) :
    (X.smallSingularSubcomplex ![U, V]).pair.chainComplex ratMod ⟶
      (X.smallSingularSubcomplex ![U, V]).pair.chainComplex ratMod ⊗ sChain X :=
  (CokernelCofork.IsColimit.desc'
    ((X.smallSingularSubcomplex ![U, V]).pair.isColimitCokernelCoforkChainComplex ratMod)
    (X.alexanderWhitneyDiagonal (λ_ ratMod).inv ≫
      ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod ⊗ₘ 𝟙 (sChain X)))
    (smallPairLeftDiagonal_cond U V)).1

private lemma chainComplexπ_smallPairLeftDiagonal {X : TopCat.{0}} (U V : Set X) :
    (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod ≫ smallPairLeftDiagonal U V =
      X.alexanderWhitneyDiagonal (λ_ ratMod).inv ≫
        ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod ⊗ₘ 𝟙 (sChain X)) :=
  (CokernelCofork.IsColimit.desc'
    ((X.smallSingularSubcomplex ![U, V]).pair.isColimitCokernelCoforkChainComplex ratMod)
    (X.alexanderWhitneyDiagonal (λ_ ratMod).inv ≫
      ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod ⊗ₘ 𝟙 (sChain X)))
    (smallPairLeftDiagonal_cond U V)).2

private lemma smallPairLeftDiagonal_comp_toUnion {X : TopCat.{0}} (U V : Set X) :
    SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod ≫
        (TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal (λ_ ratMod).inv =
      smallPairLeftDiagonal U V ≫
        (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod ⊗ₘ
          𝟙 (sChain X)) := by
  refine (cancel_epi ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod)).1 ?_
  let π : (TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat ℚ)) ⟶
      (X.smallSingularSubcomplex ![U, V]).pair.chainComplex ratMod :=
    (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod
  have h1 := congrArg (· ≫ (TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal (λ_ ratMod).inv)
    (TopCat.chainComplexπ_smallSingularSubcomplexPairToUnion (R := ratMod) U V)
  have h2 := TopPair.singularChainComplexπ_alexanderWhitneyDiagonal (TopPair.ofSubset (U ∪ V))
    (λ_ ratMod).inv
  have h3 : (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod ≫
      smallPairLeftDiagonal U V ≫
        (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod ⊗ₘ
          𝟙 (sChain X)) =
      X.alexanderWhitneyDiagonal (λ_ ratMod).inv ≫
        ((TopPair.ofSubset (U ∪ V)).singularChainComplexπ ratMod ⊗ₘ 𝟙 (sChain X)) := by
    have hstep : ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod ≫
        smallPairLeftDiagonal U V) ≫
        (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod ⊗ₘ
          𝟙 (sChain X)) =
        (X.alexanderWhitneyDiagonal (λ_ ratMod).inv ≫ (π ⊗ₘ 𝟙 (sChain X))) ≫
          (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod ⊗ₘ
            𝟙 (sChain X)) :=
      congrArg (· ≫ _) (chainComplexπ_smallPairLeftDiagonal U V)
    have hπ_eq : π ≫ SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V)
          ratMod =
        (TopPair.ofSubset (U ∪ V)).singularChainComplexπ (𝟙_ (ModuleCat ℚ)) :=
      TopCat.chainComplexπ_smallSingularSubcomplexPairToUnion (R := ratMod) U V
    refine (Category.assoc _ _ _).symm.trans (hstep.trans ?_)
    rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, hπ_eq]
  exact (Category.assoc _ _ _).symm.trans (h1.trans (h2.trans h3.symm))

/-- **Relative cap–cup associativity**: for open subsets `U, V ⊆ X`, capping a relative homology
class in `H_n(X, U ∪ V)` successively with `a ∈ H^p(X, U)` (via `relHalfCap`) and `b ∈ H^q(X, V)`
(via `TopPair.singularCap`) agrees with capping once with `a ⌣_{rel} b ∈ H^{p+q}(X, U ∪ V)`. -/
lemma relHalfCap_comp_singularCap {X : TopCat.{0}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {p q r m n : ℕ} (hp : p + m = n) (hq : q + r = m)
    (a : (TopPair.ofSubset U).singularCohomology ratMod ℚ ratMod p)
    (b : (TopPair.ofSubset V).singularCohomology ratMod ℚ ratMod q) :
    relHalfCap hU hV p m n hp a ≫
        (TopPair.ofSubset V).singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom q r m hq b =
      (TopPair.ofSubset (U ∪ V)).singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom (p + q) r n
        (by omega)
        (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom U V
          (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
          p q (p + q) rfl a b) := by
  have := isIso_homologyMap_smallPairToUnion hU hV n
  refine (cancel_epi (SSetPair.homologyMap
    (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n)).1 ?_
  rw [← Category.assoc, homologyMap_smallPairToUnion_comp_relHalfCap]
  have hnat_s := TauCeti.ChainComplex.cap_naturality (k := ℚ)
    ((TopPair.ofSubset (U ∪ V)).alexanderWhitneyDiagonal (λ_ ratMod).inv)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom)
    (smallPairLeftDiagonal U V)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom)
    (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod)
    (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod)
    (𝟙 (sChain X)) (𝟙 (sChain X))
    (smallPairLeftDiagonal_comp_toUnion U V)
    (by
      have h : ((tensorLeft (𝟙_ (ModuleCat ℚ))).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (𝟙 (sChain X)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      exact (Category.comp_id _).trans ((congrArg (· ≫ _) h).trans (Category.id_comp _)).symm)
    (p + q) r n (by omega)
    (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom U V
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) p q (p + q) rfl a b)
  rw [HomologicalComplex.homologyMap_id, Category.comp_id] at hnat_s
  have hcup_eq := TopCat.homologyMap_cochainComplexMap_singularRelativeCup ℚ
    (λ_ ratMod).inv (λ_ ratMod).hom U V
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) p q (p + q) rfl a b
  have hRHS : SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V) ratMod n ≫
      (TopPair.ofSubset (U ∪ V)).singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom (p + q) r n
        (by omega)
        (TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom U V
          (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
          p q (p + q) rfl a b) =
      TauCeti.ChainComplex.cap ℚ (smallPairLeftDiagonal U V)
        ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) (p + q) r n (by omega)
        (TauCeti.ChainComplex.cup ℚ (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
          (λ_ ratMod).hom p q (p + q) rfl a b) := by
    rw [TopPair.singularCap_def]
    exact hnat_s.symm.trans (congrArg _ hcup_eq)
  refine Eq.trans ?_ hRHS.symm
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  let smallC := (X.smallSingularSubcomplex ![U, V]).pair.chainComplex ratMod
  have : Epi (smallC.homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).2 (HomologicalComplex.moduleCat_homologyπ_surjective _ n)
  refine (cancel_epi (smallC.homologyπ n)).1 ?_
  have h1 := TauCeti.ChainComplex.cap_homologyπ (k := ℚ)
    (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
    (leftUnitorAction ((TopPair.ofSubset V).singularChainComplex ratMod)) p m n hp φ
  have h2 := TopPair.singularCap_homologyπ (TopPair.ofSubset V) ℚ (λ_ ratMod).inv (λ_ ratMod).hom
    q r m hq ψ
  have h3 := TauCeti.ChainComplex.cap_homologyπ (k := ℚ) (smallPairLeftDiagonal U V)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) (p + q) r n (by omega)
    (TauCeti.ChainComplex.cupCycles ℚ (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
      (λ_ ratMod).hom p q (p + q) rfl φ ψ)
  rw [TauCeti.ChainComplex.cup_homologyπ]
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) h1).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) h2).trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) ?_).trans h3.symm
  apply (cancel_mono ((sChain X).iCycles r)).1
  have hci2 : (TauCeti.ChainComplex.capCycles ℚ ((TopPair.ofSubset V).alexanderWhitneyDiagonal
        (λ_ ratMod).inv)
        ((TopCat.toSSet.obj (TopPair.ofSubset V).fst).chainComplexPairing (λ_ ratMod).hom)
        q r m hq ψ) ≫ (sChain X).iCycles r =
      ((TopPair.ofSubset V).singularChainComplex ratMod).iCycles m ≫
        TauCeti.ChainComplex.capChain ℚ ((TopPair.ofSubset V).alexanderWhitneyDiagonal
          (λ_ ratMod).inv)
          ((TopCat.toSSet.obj (TopPair.ofSubset V).fst).chainComplexPairing (λ_ ratMod).hom)
          q r m hq
          (((TopPair.ofSubset V).singularCochainComplex ratMod ℚ ratMod).iCycles q ψ) :=
    TauCeti.ChainComplex.capCycles_i _ _ _ _ _ _ _
  have hci1 := TauCeti.ChainComplex.capCycles_i (k := ℚ)
    (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
    (leftUnitorAction ((TopPair.ofSubset V).singularChainComplex ratMod)) p m n hp φ
  have hci3 := TauCeti.ChainComplex.capCycles_i (k := ℚ) (smallPairLeftDiagonal U V)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) (p + q) r n (by omega)
    (TauCeti.ChainComplex.cupCycles ℚ (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
      (λ_ ratMod).hom p q (p + q) rfl φ ψ)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hci2).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hci1).trans
      ((Category.assoc _ _ _).trans ((congrArg (smallC.iCycles n ≫ ·) ?_).trans hci3.symm)))))
  refine (cancel_epi (((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod).f n)).1 ?_
  let φ' : ((TopPair.ofSubset U).singularChainComplex ratMod).X p ⟶ ratMod :=
    (((TopPair.ofSubset U).singularCochainComplex ratMod ℚ ratMod).iCycles p).hom φ
  let ψ' : ((TopPair.ofSubset V).singularChainComplex ratMod).X q ⟶ ratMod :=
    (((TopPair.ofSubset V).singularCochainComplex ratMod ℚ ratMod).iCycles q).hom ψ
  have hL1 := TauCeti.ChainComplex.capChain_naturality (k := ℚ)
    (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
    (leftUnitorAction ((TopPair.ofSubset V).singularChainComplex ratMod))
    (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
    (leftUnitorAction (sChain X))
    ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod)
    ((TopPair.ofSubset U).singularChainComplexπ ratMod)
    ((TopPair.ofSubset V).singularChainComplexπ ratMod)
    ((TopPair.ofSubset V).singularChainComplexπ ratMod)
    (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
    (leftUnitorAction_naturality _) p m n hp φ'
  have hL2 := TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal
    (TopPair.ofSubset V) ℚ (λ_ ratMod).inv (λ_ ratMod).hom q r m hq ψ'
  have hR1 := TauCeti.ChainComplex.capChain_naturality (k := ℚ)
    (smallPairLeftDiagonal U V)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom)
    (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom)
    ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod)
    ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod)
    (𝟙 (sChain X)) (𝟙 (sChain X))
    (chainComplexπ_smallPairLeftDiagonal U V)
    (by rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]) (p + q) r n
    (by omega)
    (TauCeti.ChainComplex.cupCochain ℚ
      (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
      (λ_ ratMod).hom p q (p + q) rfl φ' ψ')
  rw [HomologicalComplex.id_f, Category.comp_id] at hR1
  have hcup_nat := TauCeti.ChainComplex.cupCochain_naturality (k := ℚ)
    (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv) (λ_ ratMod).hom
    (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
    ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod)
    ((TopPair.ofSubset U).singularChainComplexπ ratMod)
    ((TopPair.ofSubset V).singularChainComplexπ ratMod)
    (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
    p q (p + q) rfl φ' ψ'
  have hassoc := TopCat.capChain_alexanderWhitneyDiagonal_assoc X ℚ hp hq
    (((TopPair.ofSubset U).singularChainComplexπ ratMod).f p ≫ φ')
    (((TopPair.ofSubset V).singularChainComplexπ ratMod).f q ≫ ψ')
  rw [← leftUnitor_eq_rightUnitor_ratMod] at hassoc
  have hstep1 : (((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod).f n ≫
      TauCeti.ChainComplex.capChain ℚ (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv)
        (leftUnitorAction ((TopPair.ofSubset V).singularChainComplex ratMod)) p m n hp φ') ≫
      TauCeti.ChainComplex.capChain ℚ ((TopPair.ofSubset V).alexanderWhitneyDiagonal
        (λ_ ratMod).inv)
        ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) q r m hq ψ' =
      TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
        (leftUnitorAction (sChain X)) p m n hp
        (((TopPair.ofSubset U).singularChainComplexπ ratMod).f p ≫ φ') ≫
      (((TopPair.ofSubset V).singularChainComplexπ ratMod).f m ≫
        TauCeti.ChainComplex.capChain ℚ ((TopPair.ofSubset V).alexanderWhitneyDiagonal
          (λ_ ratMod).inv)
          ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) q r m hq ψ') :=
    (congrArg (· ≫ _) hL1.symm).trans (Category.assoc _ _ _)
  have hstep2 : TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
        (leftUnitorAction (sChain X)) p m n hp
        (((TopPair.ofSubset U).singularChainComplexπ ratMod).f p ≫ φ') ≫
      (((TopPair.ofSubset V).singularChainComplexπ ratMod).f m ≫
        TauCeti.ChainComplex.capChain ℚ ((TopPair.ofSubset V).alexanderWhitneyDiagonal
          (λ_ ratMod).inv)
          ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) q r m hq ψ') =
      TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
        ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) (p + q) r n (by omega)
        (TauCeti.ChainComplex.cupCochain ℚ (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
          (λ_ ratMod).hom p q (p + q) rfl
          (((TopPair.ofSubset U).singularChainComplexπ ratMod).f p ≫ φ')
          (((TopPair.ofSubset V).singularChainComplexπ ratMod).f q ≫ ψ')) :=
    (congrArg (_ ≫ ·) hL2).trans
      ((congrArg (fun act ↦ TauCeti.ChainComplex.capChain ℚ
        (X.alexanderWhitneyDiagonal (λ_ ratMod).inv) act p m n hp
        (((TopPair.ofSubset U).singularChainComplexπ ratMod).f p ≫ φ') ≫ _)
        (leftUnitorAction_eq_chainComplexPairing X)).trans hassoc)
  have hstep3 : TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
        ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) (p + q) r n (by omega)
        (TauCeti.ChainComplex.cupCochain ℚ (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
          (λ_ ratMod).hom p q (p + q) rfl
          (((TopPair.ofSubset U).singularChainComplexπ ratMod).f p ≫ φ')
          (((TopPair.ofSubset V).singularChainComplexπ ratMod).f q ≫ ψ')) =
      ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ ratMod).f n ≫
        TauCeti.ChainComplex.capChain ℚ (smallPairLeftDiagonal U V)
          ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) (p + q) r n (by omega)
          (((X.smallSingularSubcomplex ![U, V]).pair.chainComplex ratMod |>.linearYonedaObj
            ℚ (𝟙_ (ModuleCat ℚ))).iCycles (p + q)
            (TauCeti.ChainComplex.cupCycles ℚ
              (TopCat.relativeAlexanderWhitneyDiagonal U V (λ_ ratMod).inv) (λ_ ratMod).hom
              p q (p + q) rfl φ ψ)) := by
    rw [TauCeti.ChainComplex.iCycles_cupCycles]
    exact (congrArg _ hcup_nat).trans hR1
  exact (Category.assoc _ _ _).symm.trans (hstep1.trans (hstep2.trans hstep3))

end RelativeCrossAndHalfCap

/-! ### Nonvanishing of the Product Thom Constant via Spherical Compactification -/

section ProductThomNonvanishing

variable (F H : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma compl_origin_prod_eq :
    (fst (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : F)}ᶜ : Set (TopCat.of F)) ∪
      snd (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : H)}ᶜ : Set (TopCat.of H))) =
      ({(0 : F × H)}ᶜ : Set (TopCat.of (F × H))) := by
  ext ⟨x, y⟩
  change x ≠ 0 ∨ y ≠ 0 ↔ (x, y) ≠ (0, 0)
  simp [Prod.ext_iff]
  tauto

/-- The product Thom class `thomClass F ×_{rel} thomClass H` viewed in
`H^{r+d}(F × H, {(0, 0)}ᶜ; ℚ)`. -/
def thomClassProd :
    (TopPair.ofSubset ({(0 : F × H)}ᶜ : Set (TopCat.of (F × H)))).singularCohomology
      ratMod ℚ ratMod (Module.finrank ℝ (F × H)) :=
  TopPair.singularCohomologyMap (pairIsoOfEq (compl_origin_prod_eq F H).symm).hom
    (Module.finrank ℝ (F × H))
    (relProdCross (TopCat.of F) (TopCat.of H) isOpen_compl_singleton isOpen_compl_singleton
      (Module.finrank ℝ F) (Module.finrank ℝ H) (Module.finrank ℝ (F × H))
      (Module.finrank_prod.symm) (thomClass F) (thomClass H))

/-- The universal rational scalar `thomProdConst F H` satisfying
`thomClassProd F H = thomProdConst F H • thomClass (F × H)`. -/
def thomProdConst : ℚ :=
  (TopPair.ofSubset ({(0 : F × H)}ᶜ : Set (TopCat.of (F × H)))).singularKronecker ℚ
    (Module.finrank ℝ (F × H)) (thomClassProd F H) (euclidLocalClass (F × H) 0)

/-- The Kronecker pairing of `thomClassProd F H` with `euclidLocalClass (F × H) 0` equals
`thomProdConst F H`. -/
@[simp]
lemma singularKronecker_thomClassProd_euclidLocalClass :
    (TopPair.ofSubset ({(0 : F × H)}ᶜ : Set (TopCat.of (F × H)))).singularKronecker ℚ
      (Module.finrank ℝ (F × H)) (thomClassProd F H) (euclidLocalClass (F × H) 0) =
      thomProdConst F H := by
  rfl

/-- The product Thom class `thomClassProd F H` equals `thomProdConst F H • thomClass (F × H)`. -/
lemma thomClassProd_eq_smul_thomClass :
    thomClassProd F H = thomProdConst F H • thomClass (F × H) :=
  singularCohomology_complSingleton_eq_smul_thomClass (F × H) (thomClassProd F H)

/-- Pairing `relProdCross (thomClass F) (thomClass H)` with the pushed-forward Euclidean local
orientation class `euclidLocalClass (F × H) 0` yields `thomProdConst F H`. -/
lemma singularKronecker_relProdCross_thomClass
    (hmaps : Set.MapsTo (TopCat.ofHom ⟨id, continuous_id⟩ :
        TopCat.of (F × H) ⟶ TopCat.of F ⊗ TopCat.of H)
      ({(0 : F × H)}ᶜ : Set (TopCat.of (F × H)))
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : F)}ᶜ : Set (TopCat.of F)) ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : H)}ᶜ : Set (TopCat.of H)))) :
    let U : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
      fst (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : F)}ᶜ : Set (TopCat.of F)) ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : H)}ᶜ : Set (TopCat.of H))
    (TopPair.ofSubset U).singularKronecker ℚ (Module.finrank ℝ (F × H))
        (relProdCross (TopCat.of F) (TopCat.of H) isOpen_compl_singleton isOpen_compl_singleton
          (Module.finrank ℝ F) (Module.finrank ℝ H) (Module.finrank ℝ (F × H))
          Module.finrank_prod.symm (thomClass F) (thomClass H))
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom ⟨id, continuous_id⟩) hmaps)
          ratMod (Module.finrank ℝ (F × H)) (euclidLocalClass (F × H) 0)) =
      thomProdConst F H := by
  intro U
  have hnat := ConcreteCategory.congr_hom
    (TopPair.singularKronecker_naturality (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofSubsetMap (TopCat.ofHom ⟨id, continuous_id⟩) hmaps) (Module.finrank ℝ (F × H))
      (relProdCross (TopCat.of F) (TopCat.of H) isOpen_compl_singleton isOpen_compl_singleton
        (Module.finrank ℝ F) (Module.finrank ℝ H) (Module.finrank ℝ (F × H))
        Module.finrank_prod.symm (thomClass F) (thomClass H)))
    (euclidLocalClass (F × H) 0)
  simp only [ConcreteCategory.comp_apply] at hnat
  have hpair : TopPair.ofSubsetMap (TopCat.ofHom ⟨id, continuous_id⟩) hmaps =
      (pairIsoOfEq (compl_origin_prod_eq F H).symm).hom := by
    ext : 2 <;> rfl
  refine hnat.symm.trans ?_
  rw [hpair]
  exact singularKronecker_thomClassProd_euclidLocalClass F H

/-- Stereographic sphere model for the one-point compactification of a finite-dimensional real
normed space `E`: the unit sphere in `EuclideanSpace ℝ (Fin (finrank ℝ E + 1))`, equipped with an
open embedding `E ↪ S` sending `0` to the south pole, whose punctured sphere `S \ {south}` is
contractible. -/
private lemma exists_sphere_compactification (E : Type 0) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (S : TopCat.{0}) (s₀ : S) (j : TopCat.of E ⟶ S),
      IsOpenEmbedding j ∧ j 0 = s₀ ∧ T2Space S ∧ ContractibleSpace ↥({s₀}ᶜ : Set S) := by
  let r := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin (r + 1))
  let v : V := EuclideanSpace.basisFun (Fin (r + 1)) ℝ (Fin.last r)
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin (r + 1)) ℝ).orthonormal.1 _
  have hv₀ : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hneg_v : ‖-v‖ = 1 := by rw [norm_neg]; exact hv
  have hfin : Fact (Module.finrank ℝ V = r + 1) := ⟨by simp [V]⟩
  have hEq : Module.finrank ℝ E = Module.finrank ℝ (ℝ ∙ v)ᗮ :=
    (Submodule.finrank_orthogonal_span_singleton hv₀).symm
  let e : E ≃L[ℝ] (ℝ ∙ v)ᗮ := ContinuousLinearEquiv.ofFinrankEq hEq
  let s₀ : Metric.sphere (0 : V) 1 := ⟨-v, by simp [hv]⟩
  let jFun : C(E, Metric.sphere (0 : V) 1) :=
    ⟨fun x ↦ (stereographic hv).symm (e x),
      (isOpenEmbedding_stereographic_symm hv).continuous.comp e.continuous⟩
  have hj_open : IsOpenEmbedding jFun :=
    (isOpenEmbedding_stereographic_symm hv).comp e.toHomeomorph.isOpenEmbedding
  have hj0 : jFun 0 = s₀ := by
    change (stereographic hv).symm (e 0) = s₀
    rw [map_zero]
    have hneg := stereographic_apply_neg (⟨v, by simp [hv]⟩ : Metric.sphere (0 : V) 1)
    have hmem : s₀ ∈ (stereographic hv).source := by
      rw [stereographic_source]
      intro hEq'
      have h1 : (-v : V) = v := congrArg Subtype.val hEq'
      have h2 : (2 : ℝ) • v = 0 :=
        (two_smul ℝ v).trans ((congrArg (v + ·) h1.symm).trans (add_neg_cancel v))
      exact hv₀ ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
    have hleft := (stereographic hv).left_inv hmem
    have hval : stereographic hv s₀ = 0 := hneg
    rw [hval] at hleft
    exact hleft
  have hcontr : ContractibleSpace ↥({s₀}ᶜ : Set (Metric.sphere (0 : V) 1)) := by
    let φ := stereographic hneg_v
    have hsrc : φ.source = {s₀}ᶜ := stereographic_source hneg_v
    have htgt : φ.target = Set.univ := stereographic_target hneg_v
    let eHomeo : ↥({s₀}ᶜ : Set (Metric.sphere (0 : V) 1)) ≃ₜ (ℝ ∙ (-v))ᗮ :=
      (Homeomorph.setCongr hsrc.symm).trans
        (φ.toHomeomorphSourceTarget.trans (Homeomorph.setCongr htgt |>.trans
          (Homeomorph.Set.univ _)))
    exact eHomeo.contractibleSpace_iff.2 inferInstance
  exact ⟨TopCat.of (Metric.sphere (0 : V) 1), s₀, TopCat.ofHom jFun, hj_open, hj0,
    inferInstance, hcontr⟩

/-- **The universal product Thom constant is nonzero**: `thomProdConst F H ≠ 0`. -/
theorem thomProdConst_ne_zero : thomProdConst F H ≠ 0 := by
  obtain ⟨S_F, sF, jF, hjF, hjF0, hT2F, hCF⟩ := exists_sphere_compactification F
  obtain ⟨S_H, sH, jH, hjH, hjH0, hT2H, hCH⟩ := exists_sphere_compactification H
  let r := Module.finrank ℝ F
  let d := Module.finrank ℝ H
  let n := Module.finrank ℝ (F × H)
  have hrn : r + d = n := Module.finrank_prod.symm
  have hmapsF : Set.MapsTo jF ({(0 : F)}ᶜ : Set (TopCat.of F)) ({sF}ᶜ : Set S_F) := fun x hx hEq ↦
    hx (hjF.injective (hEq.trans hjF0.symm))
  have hmapsH : Set.MapsTo jH ({(0 : H)}ᶜ : Set (TopCat.of H)) ({sH}ᶜ : Set S_H) := fun x hx hEq ↦
    hx (hjH.injective (hEq.trans hjH0.symm))
  let fF : TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F)) ⟶
      TopPair.ofSubset ({sF}ᶜ : Set S_F) :=
    TopPair.ofSubsetMap jF hmapsF
  let fH : TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H)) ⟶
      TopPair.ofSubset ({sH}ᶜ : Set S_H) :=
    TopPair.ofSubsetMap jH hmapsH
  have hIsoExc (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : TopCat.{0}) (s₀ : S) [T2Space S] (j : TopCat.of E ⟶ S)
      (hj : IsOpenEmbedding j) (hj0 : j 0 = s₀) (m : ℕ)
      (hmaps : Set.MapsTo j ({(0 : E)}ᶜ : Set (TopCat.of E)) ({s₀}ᶜ : Set S)) :
      IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap j hmaps) m) := by
    let K₀ : Compacts (TopCat.of E) := ⟨{(0 : E)}, isCompact_singleton⟩
    have hset : ((K₀.map j j.hom.continuous : Compacts S) : Set S)ᶜ = ({s₀}ᶜ : Set S) := by
      ext y; simp [K₀, hj0]
    let eS := pairIsoOfEq hset
    have hfac : TopPair.ofSubsetMap j hmaps =
        TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K₀) ≫ eS.hom :=
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
    rw [hfac, TopPair.singularCohomologyMap_comp]
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K₀)) m) :=
      TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map hj K₀ m
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) eS.hom m) :=
      ⟨TopPair.singularCohomologyMap eS.inv m,
        by rw [← TopPair.singularCohomologyMap_comp, eS.inv_hom_id,
          TopPair.singularCohomologyMap_id],
        by rw [← TopPair.singularCohomologyMap_comp, eS.hom_inv_id,
          TopPair.singularCohomologyMap_id]⟩
    infer_instance
  have : T2Space ↑(S_F ⊗ S_H) := inferInstanceAs (T2Space (S_F × S_H))
  have hmapsFH : Set.MapsTo (jF ⊗ₘ jH) ({(0 : F × H)}ᶜ : Set (TopCat.of (F × H)))
      ({(sF, sH)}ᶜ : Set (S_F ⊗ S_H)) := fun p hp hEq ↦
    hp ((hjF.prodMap hjH).injective (hEq.trans (Prod.ext hjF0 hjH0).symm))
  have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) fF r) :=
    hIsoExc F S_F sF jF hjF hjF0 r hmapsF
  have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) fH d) :=
    hIsoExc H S_H sH jH hjH hjH0 d hmapsH
  have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsFH) n) :=
    hIsoExc (F × H) (S_F ⊗ S_H) (sF, sH) (jF ⊗ₘ jH) (hjF.prodMap hjH) (Prod.ext hjF0 hjH0) n
      hmapsFH
  let uF := (asIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) fF r)).inv
    (thomClass F)
  let uH := (asIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) fH d)).inv
    (thomClass H)
  have huF : TopPair.singularCohomologyMap fF r uF = thomClass F :=
    (asIso (TopPair.singularCohomologyMap fF r)).inv_hom_id_apply (thomClass F)
  have huH : TopPair.singularCohomologyMap fH d uH = thomClass H :=
    (asIso (TopPair.singularCohomologyMap fH d)).inv_hom_id_apply (thomClass H)
  let ωF := (TopPair.ofSubset ({sF}ᶜ : Set S_F)).singularCohomologyπ ratMod ℚ ratMod r uF
  let ωH := (TopPair.ofSubset ({sH}ᶜ : Set S_H)).singularCohomologyπ ratMod ℚ ratMod d uH
  have hωF_ne : ωF ≠ 0 := by
    intro h0
    have : Mono ((TopPair.ofSubset ({sF}ᶜ : Set S_F)).singularCohomologyπ ratMod ℚ ratMod r) :=
      mono_singularCohomologyπ_of_contractible r
    have huF0 : uF = 0 :=
      (ModuleCat.mono_iff_injective _).1 inferInstance (h0.trans (map_zero _).symm)
    rw [huF0, map_zero] at huF
    exact thomClass_ne_zero F huF.symm
  have hωH_ne : ωH ≠ 0 := by
    intro h0
    have : Mono ((TopPair.ofSubset ({sH}ᶜ : Set S_H)).singularCohomologyπ ratMod ℚ ratMod d) :=
      mono_singularCohomologyπ_of_contractible d
    have huH0 : uH = 0 :=
      (ModuleCat.mono_iff_injective _).1 inferInstance (h0.trans (map_zero _).symm)
    rw [huH0, map_zero] at huH
    exact thomClass_ne_zero H huH.symm
  have hF_ex : ∃ x, S_F.singularKronecker ℚ r ωF x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : S_F.singularKronecker (R := ratMod) (M := ratMod) ℚ r ωF = 0 := by
      ext x; exact hall x
    have hbij := S_F.singularKronecker_bijective_of_projective_homology_lt (R := ratMod) ratMod r
      fun _ _ ↦ projective_moduleCat_rat _
    exact hωF_ne (hbij.1 (hzero.trans (map_zero _).symm))
  have hH_ex : ∃ y, S_H.singularKronecker ℚ d ωH y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : S_H.singularKronecker (R := ratMod) (M := ratMod) ℚ d ωH = 0 := by
      ext y; exact hall y
    have hbij := S_H.singularKronecker_bijective_of_projective_homology_lt (R := ratMod) ratMod d
      fun _ _ ↦ projective_moduleCat_rat _
    exact hωH_ne (hbij.1 (hzero.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := hF_ex
  obtain ⟨y, hy⟩ := hH_ex
  obtain ⟨z, hz⟩ :=
    TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul S_F S_H hrn ωF ωH x y
  have hcup_ne : (S_F ⊗ S_H).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r d n hrn
      (TopCat.singularCohomologyMap (fst S_F S_H) r ωF)
      (TopCat.singularCohomologyMap (snd S_F S_H) d ωH) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hz
    let a : ℚ := S_F.singularKronecker ℚ r ωF x
    let b : ℚ := S_H.singularKronecker ℚ d ωH y
    have hmul : a * b ≠ 0 := mul_ne_zero hx hy
    exact hmul hz.symm
  let uProd := relProdCross S_F S_H isOpen_compl_singleton isOpen_compl_singleton r d n hrn uF uH
  have huProd_ne : uProd ≠ 0 := by
    intro h0
    have hπ := TopCat.singularCohomologyπ_singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom
      (fst S_F S_H ⁻¹' ({sF}ᶜ : Set S_F)) (snd S_F S_H ⁻¹' ({sH}ᶜ : Set S_H))
      (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union isOpen_compl_singleton)
      (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union isOpen_compl_singleton) r d n hrn
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (fst S_F S_H) (Set.mapsTo_preimage _ _))
        r uF)
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd S_F S_H) (Set.mapsTo_preimage _ _))
        d uH)
    have hfst := ConcreteCategory.congr_hom
      (TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap (fst S_F S_H) (Set.mapsTo_preimage _ ({sF}ᶜ : Set S_F))) r) uF
    have hsnd := ConcreteCategory.congr_hom
      (TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap (snd S_F S_H) (Set.mapsTo_preimage _ ({sH}ᶜ : Set S_H))) d) uH
    rw [TopPair.ofSubsetMap_fst] at hfst hsnd
    simp only [ConcreteCategory.comp_apply] at hfst hsnd
    have hπ_lhs : (TopPair.ofSubset
        (fst S_F S_H ⁻¹' ({sF}ᶜ : Set S_F) ∪ snd S_F S_H ⁻¹' ({sH}ᶜ : Set S_H))).singularCohomologyπ
          ratMod ℚ ratMod n uProd = 0 := by
      rw [h0, map_zero]
    have hπ_rhs : (S_F ⊗ S_H).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r d n hrn
        (TopCat.singularCohomologyMap (fst S_F S_H) r ωF)
        (TopCat.singularCohomologyMap (snd S_F S_H) d ωH) =
        (S_F ⊗ S_H).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r d n hrn
          ((TopPair.ofSubset (fst S_F S_H ⁻¹' ({sF}ᶜ : Set S_F))).singularCohomologyπ
            ratMod ℚ ratMod r
            (TopPair.singularCohomologyMap
              (TopPair.ofSubsetMap (fst S_F S_H) (Set.mapsTo_preimage _ _)) r uF))
          ((TopPair.ofSubset (snd S_F S_H ⁻¹' ({sH}ᶜ : Set S_H))).singularCohomologyπ
            ratMod ℚ ratMod d
            (TopPair.singularCohomologyMap
              (TopPair.ofSubsetMap (snd S_F S_H) (Set.mapsTo_preimage _ _)) d uH)) :=
      congrArg₂ (fun α β ↦ (S_F ⊗ S_H).singularCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom r d n hrn α β)
        hfst hsnd
    exact hcup_ne (hπ_rhs.trans (hπ.symm.trans hπ_lhs))
  have hcomplS : (fst S_F S_H ⁻¹' ({sF}ᶜ : Set S_F) ∪ snd S_F S_H ⁻¹' ({sH}ᶜ : Set S_H)) =
      ({(sF, sH)}ᶜ : Set (S_F ⊗ S_H)) := by
    ext ⟨a, b⟩
    change a ≠ sF ∨ b ≠ sH ↔ (a, b) ≠ (sF, sH)
    simp [Prod.ext_iff]
    tauto
  have hnat := relProdCross_naturality (A := ({(0 : F)}ᶜ : Set (TopCat.of F)))
    (B := ({(0 : H)}ᶜ : Set (TopCat.of H))) (A' := ({sF}ᶜ : Set S_F)) (B' := ({sH}ᶜ : Set S_H))
    isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton
    jF jH hmapsF hmapsH r d n hrn uF uH
  rw [huF, huH] at hnat
  let eS := pairIsoOfEq (Y := S_F ⊗ S_H) hcomplS.symm
  let eFH := pairIsoOfEq (Y := TopCat.of F ⊗ TopCat.of H) (compl_origin_prod_eq F H).symm
  let hmapsUnion := (TopCat.mapsTo_tensorHom_preimage_fst jF jH hmapsF).union_union
    (TopCat.mapsTo_tensorHom_preimage_snd jF jH hmapsH)
  have hsq : TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsFH ≫ eS.hom =
      eFH.hom ≫ TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsUnion :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by rw [Category.comp_id, Category.id_comp])
  have hpull : thomClassProd F H =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsFH) n
        (TopPair.singularCohomologyMap eS.hom n uProd) := by
    have h1 : thomClassProd F H =
        TopPair.singularCohomologyMap eFH.hom n
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsUnion) n uProd) :=
      congrArg (TopPair.singularCohomologyMap eFH.hom n) hnat
    have h2 : TopPair.singularCohomologyMap eFH.hom n
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsUnion) n uProd) =
        TopPair.singularCohomologyMap
          (eFH.hom ≫ TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsUnion) n uProd :=
      (TopPair.singularCohomologyMap_comp_apply _ _ n uProd).symm
    have h3 : TopPair.singularCohomologyMap
        (eFH.hom ≫ TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsUnion) n uProd =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsFH ≫ eS.hom) n uProd :=
      congrArg (fun g ↦ TopPair.singularCohomologyMap g n uProd) hsq.symm
    have h4 : TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsFH ≫ eS.hom) n uProd =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (jF ⊗ₘ jH) hmapsFH) n
          (TopPair.singularCohomologyMap eS.hom n uProd) :=
      TopPair.singularCohomologyMap_comp_apply _ _ n uProd
    exact h1.trans (h2.trans (h3.trans h4))
  have hprod_ne : thomClassProd F H ≠ 0 := by
    intro h0
    rw [h0] at hpull
    have h1 : TopPair.singularCohomologyMap eS.hom n uProd = 0 :=
      (ConcreteCategory.bijective_of_isIso _).1 (hpull.symm.trans (map_zero _).symm)
    have h2 : uProd = 0 := by
      have hinv := congrArg (TopPair.singularCohomologyMap eS.inv n) h1
      have hcomp : TopPair.singularCohomologyMap eS.inv n
          (TopPair.singularCohomologyMap eS.hom n uProd) = uProd := by
        rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp, eS.inv_hom_id,
          TopPair.singularCohomologyMap_id, ModuleCat.id_apply]
      exact hcomp.symm.trans (hinv.trans (map_zero _))
    exact huProd_ne h2
  intro hc
  have h0 := thomClassProd_eq_smul_thomClass F H
  rw [hc, zero_smul] at h0
  exact hprod_ne h0

end ProductThomNonvanishing

end AlgebraicGeometry
