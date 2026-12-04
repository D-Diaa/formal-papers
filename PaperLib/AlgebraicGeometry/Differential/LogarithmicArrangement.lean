module

public import PaperLib.AlgebraicGeometry.Differential.Logarithmic
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.LineBundle.Class

import PaperLib.AlgebraicGeometry.Differential.BaseChange
import PaperLib.AlgebraicGeometry.Differential.Defs
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Divisibility
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Image
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed

/-!
# Simple Normal Crossings Arrangements and Sub-Arrangement Sheaf Inclusions

This module develops (under standard Lean axioms) smooth irreducible divisors, simple normal
crossings (SNC) divisor arrangements, simultaneous aligned algebraic normal crossings charts for
sub-arrangements, functorial sub-arrangement inclusions on logarithmic tangent and cotangent
sheaves, the empty-arrangement isomorphism `Ω¹_{X/K} ≅ Ω¹_X(log ∅)`, and affine-plane witnesses.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair

namespace AlgebraicGeometry

/-! ### 1. Smooth Irreducible Divisors and Simple Normal Crossings Arrangements -/

section SmoothIrreducibleDivisor

/-- A closed subscheme cut out by `D : X.IdealSheafData` on a `K`-scheme `X` is a **smooth
irreducible divisor** over `K` when `D ≠ ⊤`, `D` is an effective Cartier divisor, and `D.subscheme`
is smooth over `K` and integral. -/
def IsSmoothIrreducibleDivisor (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (D : X.IdealSheafData) : Prop :=
  D ≠ ⊤ ∧ D.IsEffectiveCartier ∧ Smooth (D.subscheme ↘ Spec (.of K)) ∧ IsIntegral D.subscheme

/-- Definitional unfolding of `IsSmoothIrreducibleDivisor`. -/
theorem isSmoothIrreducibleDivisor_def (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) :
    IsSmoothIrreducibleDivisor K D =
      (D ≠ ⊤ ∧ D.IsEffectiveCartier ∧ Smooth (D.subscheme ↘ Spec (.of K)) ∧
        IsIntegral D.subscheme) := by rfl

/-- Characterization of `IsSmoothIrreducibleDivisor`. -/
@[simp, grind =]
theorem isSmoothIrreducibleDivisor_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) :
    IsSmoothIrreducibleDivisor K D ↔
      (D ≠ ⊤ ∧ D.IsEffectiveCartier ∧ Smooth (D.subscheme ↘ Spec (.of K)) ∧
        IsIntegral D.subscheme) := by rfl

namespace IsSmoothIrreducibleDivisor

section Projections

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] {D : X.IdealSheafData}

theorem ne_top (hD : IsSmoothIrreducibleDivisor K D) : D ≠ ⊤ := hD.1

theorem isEffectiveCartier (hD : IsSmoothIrreducibleDivisor K D) : D.IsEffectiveCartier := hD.2.1

theorem smooth_subscheme (hD : IsSmoothIrreducibleDivisor K D) :
    Smooth (D.subscheme ↘ Spec (.of K)) := hD.2.2.1

theorem isIntegral_subscheme (hD : IsSmoothIrreducibleDivisor K D) : IsIntegral D.subscheme :=
  hD.2.2.2

end Projections

private noncomputable def subschemeComapIso {X Y : Scheme.{u}} (D : X.IdealSheafData)
    (e : Y ≅ X) : (D.comap e.hom).subscheme ≅ D.subscheme where
  hom := (D.comapIso e.hom).hom ≫ pullback.snd e.hom D.subschemeι
  inv := pullback.lift (D.subschemeι ≫ e.inv) (𝟙 D.subscheme)
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]) ≫
    (D.comapIso e.hom).inv
  hom_inv_id := by
    rw [← Category.assoc _ _ (D.comapIso e.hom).inv, Iso.comp_inv_eq,
      Category.id_comp (D.comapIso e.hom).hom, Category.assoc]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst,
        ← Category.assoc (pullback.snd e.hom D.subschemeι), ← pullback.condition,
        Category.assoc (pullback.fst e.hom D.subschemeι), Iso.hom_inv_id, Category.comp_id,
        Scheme.IdealSheafData.comapIso_hom_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id]
  inv_hom_id := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]

private lemma isOver_subschemeComapIso {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (D : X.IdealSheafData) (e : Y ≅ X) [e.hom.IsOver (Spec (.of K))] :
    (subschemeComapIso D e).hom.IsOver (Spec (.of K)) := by
  rw [Scheme.Hom.isOver_iff]
  calc (subschemeComapIso D e).hom ≫ D.subscheme ↘ Spec (.of K)
      = (D.comapIso e.hom).hom ≫ pullback.snd e.hom D.subschemeι ≫
          D.subschemeι ≫ X ↘ Spec (.of K) := by
        simp only [subschemeComapIso, Category.assoc]
        rw [Scheme.IdealSheafData.over_eq_subschemeι_comp D]
    _ = (D.comapIso e.hom).hom ≫ pullback.fst e.hom D.subschemeι ≫
          e.hom ≫ X ↘ Spec (.of K) := by
        rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc]
    _ = (D.comap e.hom).subschemeι ≫ Y ↘ Spec (.of K) := by
        rw [comp_over e.hom (Spec (.of K)), ← Category.assoc,
          Scheme.IdealSheafData.comapIso_hom_fst]
    _ = (D.comap e.hom).subscheme ↘ Spec (.of K) :=
        (Scheme.IdealSheafData.over_eq_subschemeι_comp (D.comap e.hom)).symm

/-- Being a smooth irreducible divisor over `K` is invariant under `K`-scheme isomorphism. -/
theorem comap_iff_of_isIso {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {D : X.IdealSheafData}
    (e : Y ≅ X) [e.hom.IsOver (Spec (.of K))] :
    IsSmoothIrreducibleDivisor K (D.comap e.hom) ↔ IsSmoothIrreducibleDivisor K D := by
  have hiso : IsIso (subschemeComapIso D e).hom := inferInstance
  have hsm : Smooth (subschemeComapIso D e).hom := inferInstance
  have hover := isOver_subschemeComapIso (K := K) D e
  have hsm_inv : Smooth (subschemeComapIso D e).inv := inferInstance
  have heinv : e.inv.IsOver (Spec (.of K)) := by
    rw [Scheme.Hom.isOver_iff, Iso.inv_comp_eq, comp_over e.hom (Spec (.of K))]
  constructor
  · intro ⟨htop, hec, hsub_sm, hsub_int⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      apply htop
      rw [h, Scheme.IdealSheafData.comap_top]
    · have : (D.comap e.hom).comap e.inv = D := by
        rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
      rw [← this]
      exact hec.comap e.inv
    · have : (subschemeComapIso D e).inv ≫ (D.comap e.hom).subscheme ↘ Spec (.of K) =
          D.subscheme ↘ Spec (.of K) := by
        rw [← comp_over (subschemeComapIso D e).hom (Spec (.of K)), Iso.inv_hom_id_assoc]
      rw [← this]
      exact smooth_comp _ _
    · exact AlgebraicGeometry.IsIntegral.of_isIso (subschemeComapIso D e).hom
  · intro ⟨htop, hec, hsub_sm, hsub_int⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      apply htop
      calc D = (D.comap e.hom).comap e.inv := by
            rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
        _ = ⊤ := by rw [h, Scheme.IdealSheafData.comap_top]
    · exact hec.comap e.hom
    · rw [← comp_over (subschemeComapIso D e).hom (Spec (.of K))]
      exact smooth_comp _ _
    · exact AlgebraicGeometry.IsIntegral.of_isIso (subschemeComapIso D e).inv

end IsSmoothIrreducibleDivisor

end SmoothIrreducibleDivisor

section ArrangementIdeal

/-- The ideal sheaf cutting out a finite divisor arrangement `𝒟 : Finset X.IdealSheafData`,
defined as the product `∏ D ∈ 𝒟, D`. -/
def arrangementIdeal {X : Scheme.{u}} (𝒟 : Finset X.IdealSheafData) : X.IdealSheafData :=
  ∏ D ∈ 𝒟, D

/-- Definitional unfolding of `arrangementIdeal`. -/
theorem arrangementIdeal_def {X : Scheme.{u}} (𝒟 : Finset X.IdealSheafData) :
    arrangementIdeal 𝒟 = ∏ D ∈ 𝒟, D := by rfl

@[simp, grind =]
theorem arrangementIdeal_empty (X : Scheme.{u}) :
    arrangementIdeal (∅ : Finset X.IdealSheafData) = ⊤ := by
  simp [arrangementIdeal_def, Scheme.IdealSheafData.one_eq_top]

@[simp]
theorem arrangementIdeal_singleton {X : Scheme.{u}} (D : X.IdealSheafData) :
    arrangementIdeal ({D} : Finset X.IdealSheafData) = D := by
  simp [arrangementIdeal_def]

theorem arrangementIdeal_insert {X : Scheme.{u}} [DecidableEq X.IdealSheafData]
    {D : X.IdealSheafData} {𝒟 : Finset X.IdealSheafData} (hD : D ∉ 𝒟) :
    arrangementIdeal (insert D 𝒟) = D * arrangementIdeal 𝒟 := by
  rw [arrangementIdeal_def, arrangementIdeal_def, Finset.prod_insert hD]

theorem arrangementIdeal_sdiff_mul {X : Scheme.{u}} [DecidableEq X.IdealSheafData]
    {𝒟' 𝒟 : Finset X.IdealSheafData} (h : 𝒟' ⊆ 𝒟) :
    arrangementIdeal (𝒟 \ 𝒟') * arrangementIdeal 𝒟' = arrangementIdeal 𝒟 := by
  rw [arrangementIdeal_def, arrangementIdeal_def, arrangementIdeal_def]
  exact Finset.prod_sdiff h

theorem arrangementIdeal_le_of_mem {X : Scheme.{u}} {D : X.IdealSheafData}
    {𝒟 : Finset X.IdealSheafData} (hD : D ∈ 𝒟) :
    arrangementIdeal 𝒟 ≤ D := by
  classical
  rw [← Finset.insert_erase hD, arrangementIdeal_insert (Finset.notMem_erase D 𝒟)]
  exact mul_le_of_le_one_right' le_top

theorem arrangementIdeal_le_of_subset {X : Scheme.{u}} {𝒟' 𝒟 : Finset X.IdealSheafData}
    (h : 𝒟' ⊆ 𝒟) :
    arrangementIdeal 𝒟 ≤ arrangementIdeal 𝒟' := by
  classical
  rw [← arrangementIdeal_sdiff_mul h]
  exact mul_le_of_le_one_left' le_top

theorem isEffectiveCartier_arrangementIdeal {X : Scheme.{u}} {𝒟 : Finset X.IdealSheafData}
    (h𝒟 : ∀ D ∈ 𝒟, D.IsEffectiveCartier) :
    (arrangementIdeal 𝒟).IsEffectiveCartier := by
  rw [arrangementIdeal_def]
  exact TauCeti.isEffectiveCartier_prod h𝒟

theorem support_arrangementIdeal {X : Scheme.{u}} (𝒟 : Finset X.IdealSheafData) :
    (arrangementIdeal 𝒟).support = 𝒟.sup Scheme.IdealSheafData.support := by
  classical
  rw [arrangementIdeal_def]
  induction 𝒟 using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.one_eq_top]
  | insert D s hDs ih =>
    rw [Finset.prod_insert hDs, Finset.sup_insert, Scheme.IdealSheafData.support_mul, ih]

theorem ideal_arrangementIdeal {X : Scheme.{u}} (𝒟 : Finset X.IdealSheafData)
    (U : X.affineOpens) :
    (arrangementIdeal 𝒟).ideal U = ∏ D ∈ 𝒟, D.ideal U := by
  classical
  rw [arrangementIdeal_def]
  induction 𝒟 using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.one_eq_top, Ideal.one_eq_top]
  | insert D s hDs ih =>
    rw [Finset.prod_insert hDs, Finset.prod_insert hDs, Scheme.IdealSheafData.ideal_mul,
      Pi.mul_apply, ih]

theorem comap_arrangementIdeal_of_isIso {X Y : Scheme.{u}} [DecidableEq Y.IdealSheafData]
    (e : Y ≅ X) (𝒟 : Finset X.IdealSheafData) :
    (arrangementIdeal 𝒟).comap e.hom = arrangementIdeal (𝒟.image (·.comap e.hom)) := by
  classical
  rw [arrangementIdeal_def, arrangementIdeal_def, Scheme.IdealSheafData.comap_prod,
    Finset.prod_image]
  intro D₁ _ D₂ _ h
  dsimp only at h
  calc D₁ = (D₁.comap e.hom).comap e.inv := by
        rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    _ = (D₂.comap e.hom).comap e.inv := by rw [h]
    _ = D₂ := by
        rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

end ArrangementIdeal

section SncArrangement

/-- A finite set `𝒟 : Finset X.IdealSheafData` of ideal sheaves on a `K`-scheme `X` is a
**simple normal crossings (SNC) arrangement** over `K` if each `D ∈ 𝒟` is a smooth irreducible
divisor over `K` and every `x : X` has an affine open neighborhood `U` with an `AlgebraicChart`
for `arrangementIdeal 𝒟` whose active coordinates cut out a subset of `𝒟` while all remaining
divisors in `𝒟` restrict to `⊤` on `U`. -/
def IsSncArrangement (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (𝒟 : Finset X.IdealSheafData) : Prop :=
  (∀ D ∈ 𝒟, IsSmoothIrreducibleDivisor K D) ∧
    ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1)
      (c : AlgebraicChart K
        (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.1 le_top).hom)
        ((arrangementIdeal 𝒟).ideal U))
      (idx : Fin c.r ↪ ↥𝒟),
      (∀ k : Fin c.r,
        (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}) ∧
      (∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤)

/-- Definitional unfolding of `IsSncArrangement`. -/
theorem isSncArrangement_def (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (𝒟 : Finset X.IdealSheafData) :
    IsSncArrangement K 𝒟 =
      ((∀ D ∈ 𝒟, IsSmoothIrreducibleDivisor K D) ∧
        ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1)
          (c : AlgebraicChart K
            (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.1 le_top).hom)
            ((arrangementIdeal 𝒟).ideal U))
          (idx : Fin c.r ↪ ↥𝒟),
          (∀ k : Fin c.r,
            (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}) ∧
          (∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤)) := by rfl

/-- Characterization of `IsSncArrangement`. -/
@[simp, grind =]
theorem isSncArrangement_iff (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (𝒟 : Finset X.IdealSheafData) :
    IsSncArrangement K 𝒟 ↔
      ((∀ D ∈ 𝒟, IsSmoothIrreducibleDivisor K D) ∧
        ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1)
          (c : AlgebraicChart K
            (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.1 le_top).hom)
            ((arrangementIdeal 𝒟).ideal U))
          (idx : Fin c.r ↪ ↥𝒟),
          (∀ k : Fin c.r,
            (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}) ∧
          (∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤)) := by rfl

private def algebraicChartCongr {K R : Type*} [Field K] [CommRing R] {σ₁ σ₂ : K →+* R}
    {I : Ideal R} (hσ : σ₁ = σ₂) (c : AlgebraicChart K σ₁ I) : AlgebraicChart K σ₂ I where
  n := c.n
  r := c.r
  le := c.le
  coord := c.coord
  coord_comp_C := hσ ▸ c.coord_comp_C
  etale := c.etale
  ideal_eq := c.ideal_eq

/-- Characterization of `IsSncArrangement` via `Scheme.baseRingToStructurePresheaf K`. -/
theorem isSncArrangement_iff_baseRingToStructurePresheaf (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (𝒟 : Finset X.IdealSheafData) :
    IsSncArrangement K 𝒟 ↔
      ((∀ D ∈ 𝒟, IsSmoothIrreducibleDivisor K D) ∧
        ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1)
          (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
            ((arrangementIdeal 𝒟).ideal U))
          (idx : Fin c.r ↪ ↥𝒟),
          (∀ k : Fin c.r,
            (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}) ∧
          (∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤)) := by
  rw [isSncArrangement_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x ↦ ?_⟩
    obtain ⟨U, hxU, c, idx, hcoord, hnot⟩ := h2 x
    have hσ : (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.1 le_top).hom) =
        ((X.baseRingToStructurePresheaf K).app (op U.1)).hom :=
      congrArg CommRingCat.Hom.hom (X.baseRingToStructurePresheaf_app_eq_appLE K U.1).symm
    exact ⟨U, hxU, algebraicChartCongr hσ c, idx, hcoord, hnot⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x ↦ ?_⟩
    obtain ⟨U, hxU, c, idx, hcoord, hnot⟩ := h2 x
    have hσ : ((X.baseRingToStructurePresheaf K).app (op U.1)).hom =
        (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.1 le_top).hom) :=
      congrArg CommRingCat.Hom.hom (X.baseRingToStructurePresheaf_app_eq_appLE K U.1)
    exact ⟨U, hxU, algebraicChartCongr hσ c, idx, hcoord, hnot⟩

namespace IsSncArrangement

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {𝒟 : Finset X.IdealSheafData}

theorem isSmoothIrreducibleDivisor (h𝒟 : IsSncArrangement K 𝒟) {D : X.IdealSheafData}
    (hD : D ∈ 𝒟) : IsSmoothIrreducibleDivisor K D :=
  h𝒟.1 D hD

theorem isNormalCrossings (h𝒟 : IsSncArrangement K 𝒟) :
    (arrangementIdeal 𝒟).IsNormalCrossings K := by
  rw [Scheme.IdealSheafData.isNormalCrossings_iff]
  intro x
  obtain ⟨U, hxU, c, _, _, _⟩ := h𝒟.2 x
  exact ⟨U, hxU, ⟨c⟩⟩

theorem isEffectiveCartier (h𝒟 : IsSncArrangement K 𝒟) :
    (arrangementIdeal 𝒟).IsEffectiveCartier :=
  h𝒟.isNormalCrossings.isEffectiveCartier

theorem smooth_over (h𝒟 : IsSncArrangement K 𝒟) : Smooth (X ↘ Spec (.of K)) :=
  h𝒟.isNormalCrossings.smooth_over

/-- Refine an SNC arrangement chart into any open neighborhood `W` of `x`. -/
theorem exists_chart_le (h𝒟 : IsSncArrangement K 𝒟) (W : X.Opens) {x : X} (hx : x ∈ W) :
    ∃ (U : X.affineOpens) (_ : U.1 ≤ W) (_ : x ∈ U.1)
      (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
        ((arrangementIdeal 𝒟).ideal U))
      (idx : Fin c.r ↪ ↥𝒟),
      (∀ k : Fin c.r,
        (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}) ∧
      (∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤) := by
  obtain ⟨U₀, hxU₀, c₀, idx, hcoord, hnot⟩ :=
    ((isSncArrangement_iff_baseRingToStructurePresheaf K 𝒟).mp h𝒟).2 x
  obtain ⟨r, hrW, hxr⟩ := U₀.2.exists_basicOpen_le ⟨x, hx⟩ hxU₀
  let U : X.affineOpens := X.affineBasicOpen r
  let res : Γ(X, U₀.1) →+* Γ(X, X.basicOpen r) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := U₀.2.isLocalization_basicOpen r
  have het : res.Etale :=
    (RingHom.etale_algebraMap (R := Γ(X, U₀)) (S := Γ(X, X.basicOpen r))).mpr
      (Algebra.Etale.of_isLocalizationAway r)
  have hσ : res.comp (((X.baseRingToStructurePresheaf K).app (op U₀.1)).hom) =
      ((X.baseRingToStructurePresheaf K).app (op U.1)).hom := by
    change ((X.baseRingToStructurePresheaf K).app (op U₀.1) ≫
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom = _
    rw [← (X.baseRingToStructurePresheaf K).naturality]; rfl
  let c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
      ((arrangementIdeal 𝒟).ideal U) :=
    algebraicChartCongr hσ (c₀.map res het ((arrangementIdeal 𝒟).map_ideal_basicOpen U₀ r))
  refine ⟨U, hrW, hxr, c, idx, fun k ↦ ?_, fun D hD hDn ↦ ?_⟩
  · have hmap := congrArg (Ideal.map res) (hcoord k)
    dsimp only [res] at hmap
    rw [(idx k).1.map_ideal_basicOpen U₀ r, Ideal.map_span, Set.image_singleton] at hmap
    exact hmap
  · exact (D.map_ideal_basicOpen U₀ r).symm.trans (by rw [hnot D hD hDn, Ideal.map_top]; rfl)

private noncomputable def permuteToFront {r : ℕ} (S : Finset (Fin r)) :
    { σ : Fin r ≃ Fin r // ∀ k : Fin r, σ k ∈ S ↔ (k : ℕ) < S.card } := by
  classical
  let r' := S.card
  let Sc := Finset.univ \ S
  have hcard : r' + Sc.card = r := by
    have hdisj : Disjoint S Sc := disjoint_sdiff_self_right
    have hun : S ∪ Sc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    simpa [r', Sc, hun] using (Finset.card_union_of_disjoint hdisj).symm
  let e1 : Fin r' ≃ S := S.equivFin.symm
  let e2 : Fin Sc.card ≃ Sc := Sc.equivFin.symm
  let eSum : Fin r' ⊕ Fin Sc.card ≃ Fin r := finSumFinEquiv.trans (finCongr hcard)
  let ePartition : S ⊕ Sc ≃ Fin r :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun k ↦ if hk : k ∈ S then Sum.inl ⟨k, hk⟩
        else Sum.inr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
      left_inv := by
        rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · simp [hk]
        · simp [(Finset.mem_sdiff.mp hk).2]
      right_inv := fun k ↦ by dsimp only; split_ifs <;> rfl }
  let σ : Fin r ≃ Fin r := eSum.symm.trans ((Equiv.sumCongr e1 e2).trans ePartition)
  refine ⟨σ, fun k ↦ ?_⟩
  constructor
  · intro hk
    by_contra hklt
    have hk_ge : r' ≤ k.1 := Nat.le_of_not_lt hklt
    let j : Fin Sc.card := ⟨k.1 - r', by omega⟩
    have hjk : eSum (Sum.inr j) = k := Fin.ext (by simp [eSum, finSumFinEquiv, j]; omega)
    have hσk : σ k = (e2 j).1 := by
      dsimp [σ]
      rw [← hjk, Equiv.symm_apply_apply]
      rfl
    have hmem : σ k ∈ Sc := hσk ▸ (e2 j).2
    exact (Finset.mem_sdiff.mp hmem).2 hk
  · intro hklt
    let i : Fin r' := ⟨k.1, hklt⟩
    have hik : eSum (Sum.inl i) = k := Fin.ext rfl
    have hσk : σ k = (e1 i).1 := by
      dsimp [σ]
      rw [← hik, Equiv.symm_apply_apply]
      rfl
    exact hσk ▸ (e1 i).2

private noncomputable def extendPerm {r n : ℕ} (hle : r ≤ n) (σ : Fin r ≃ Fin r) :
    { τ : Fin n ≃ Fin n //
      (∀ k : Fin r, τ (Fin.castLE hle k) = Fin.castLE hle (σ k)) ∧
      (∀ i : Fin n, r ≤ i.1 → τ i = i) } := by
  let τ : Fin n ≃ Fin n :=
    { toFun := fun i ↦ if hi : (i : ℕ) < r then Fin.castLE hle (σ ⟨i.1, hi⟩) else i
      invFun := fun i ↦ if hi : (i : ℕ) < r then Fin.castLE hle (σ.symm ⟨i.1, hi⟩) else i
      left_inv := fun i ↦ by
        dsimp only
        by_cases hi : (i : ℕ) < r
        · simp [hi]
        · simp [hi]
      right_inv := fun i ↦ by
        dsimp only
        by_cases hi : (i : ℕ) < r
        · simp [hi]
        · simp [hi] }
  refine ⟨τ, fun k ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only [τ]
    simp [k.2]
  · dsimp only [τ]
    simp [Nat.not_lt_of_le hi]

private lemma exists_alignedCharts_on {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    {U : X.affineOpens}
    (c₀ : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
      ((arrangementIdeal 𝒟).ideal U))
    (idx₀ : Fin c₀.r ↪ ↥𝒟)
    (hcoord₀ : ∀ k : Fin c₀.r,
      (idx₀ k).1.ideal U = Ideal.span {c₀.coord (MvPolynomial.X (Fin.castLE c₀.le k))})
    (hnot₀ : ∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx₀ k).1) → D.ideal U = ⊤) :
    ∃ (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
        ((arrangementIdeal 𝒟).ideal U))
      (c' : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
        ((arrangementIdeal 𝒟').ideal U))
      (idx : Fin c.r ↪ ↥𝒟) (idx' : Fin c'.r ↪ ↥𝒟')
      (hn : c'.n = c.n) (hr : c'.r ≤ c.r),
      (∀ i : Fin c'.n, c'.coord (MvPolynomial.X i) = c.coord (MvPolynomial.X (Fin.cast hn i))) ∧
      (∀ k : Fin c.r,
        (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}) ∧
      (∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤) ∧
      (∀ k' : Fin c'.r,
        (idx' k').1.ideal U = Ideal.span {c'.coord (MvPolynomial.X (Fin.castLE c'.le k'))}) ∧
      (∀ D ∈ 𝒟', D ∉ Set.range (fun k' ↦ (idx' k').1) → D.ideal U = ⊤) ∧
      (∀ k' : Fin c'.r, (idx' k').1 = (idx (Fin.castLE hr k')).1) ∧
      (∀ k : Fin c.r, (idx k).1 ∈ 𝒟' ↔ (k : ℕ) < c'.r) := by
  classical
  let S : Finset (Fin c₀.r) := Finset.univ.filter fun k ↦ (idx₀ k).1 ∈ 𝒟'
  obtain ⟨σ, hσ⟩ := permuteToFront S
  obtain ⟨τ, hτ_lt, _⟩ := extendPerm c₀.le σ
  let coord : MvPolynomial (Fin c₀.n) K →+* Γ(X, U) :=
    c₀.coord.comp (MvPolynomial.renameEquiv K τ).toRingHom
  have hcoord_C : coord.comp MvPolynomial.C =
      ((X.baseRingToStructurePresheaf K).app (op U.1)).hom := by
    rw [RingHom.comp_assoc]
    have hren : ((MvPolynomial.renameEquiv K τ).toRingHom).comp MvPolynomial.C =
        MvPolynomial.C := by
      ext a; simp
    rw [hren, c₀.coord_comp_C]
  have het_τ : ((MvPolynomial.renameEquiv K τ).toRingHom).Etale :=
    RingHom.Etale.of_bijective (MvPolynomial.renameEquiv K τ).bijective
  have het : coord.Etale := c₀.etale.comp het_τ
  have hid_𝒟 : (arrangementIdeal 𝒟).ideal U =
      Ideal.span {coord (∏ k : Fin c₀.r, MvPolynomial.X (Fin.castLE c₀.le k))} := by
    calc (arrangementIdeal 𝒟).ideal U
        = Ideal.span {c₀.coord (∏ k : Fin c₀.r, MvPolynomial.X (Fin.castLE c₀.le k))} :=
          c₀.ideal_eq
      _ = Ideal.span {∏ k : Fin c₀.r, c₀.coord (MvPolynomial.X (Fin.castLE c₀.le k))} := by
          rw [map_prod]
      _ = Ideal.span {∏ k : Fin c₀.r, coord (MvPolynomial.X (Fin.castLE c₀.le k))} := by
          refine congrArg (fun x : Γ(X, U) ↦ Ideal.span ({x} : Set Γ(X, U))) ?_
          refine (Equiv.prod_comp σ
            (fun k ↦ c₀.coord (MvPolynomial.X (Fin.castLE c₀.le k)))).symm.trans
            (Finset.prod_congr rfl fun k _ ↦ ?_)
          dsimp [coord]
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hτ_lt k]
      _ = Ideal.span {coord (∏ k : Fin c₀.r, MvPolynomial.X (Fin.castLE c₀.le k))} := by
          rw [map_prod]
  let c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
      ((arrangementIdeal 𝒟).ideal U) :=
    { n := c₀.n
      r := c₀.r
      le := c₀.le
      coord := coord
      coord_comp_C := hcoord_C
      etale := het
      ideal_eq := hid_𝒟 }
  let r' := S.card
  have hr' : r' ≤ c₀.r := (Finset.card_le_univ S).trans_eq (Fintype.card_fin c₀.r)
  let idx : Fin c.r ↪ ↥𝒟 := σ.toEmbedding.trans idx₀
  let idx' : Fin r' ↪ ↥𝒟' :=
    { toFun := fun k' ↦ ⟨(idx (Fin.castLE hr' k')).1,
        (Finset.mem_filter.mp ((hσ (Fin.castLE hr' k')).mpr k'.2)).2⟩
      inj' := fun k₁ k₂ hk ↦ by
        dsimp only at hk
        exact Fin.ext (congrArg Fin.val (Fin.castLE_injective hr'
          (idx.injective (Subtype.ext
            (congrArg (Subtype.val : ↥𝒟' → X.IdealSheafData) hk))))) }
  have hmem_idx_iff : ∀ k : Fin c.r, (idx k).1 ∈ 𝒟' ↔ (k : ℕ) < r' := fun k ↦ by
    simpa [idx, S] using hσ k
  have hcoord_idx : ∀ k : Fin c.r,
      (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))} := fun k ↦ by
    dsimp [c, coord, idx]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hτ_lt k]
    exact hcoord₀ (σ k)
  have hnot_idx : ∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤ := by
    intro D hD hDn
    apply hnot₀ D hD
    rintro ⟨k, rfl⟩
    exact hDn ⟨σ.symm k, by simp [idx]⟩
  have hcoord_idx' : ∀ k' : Fin r',
      (idx' k').1.ideal U =
        Ideal.span {coord (MvPolynomial.X (Fin.castLE (hr'.trans c₀.le) k'))} := fun k' ↦ by
    exact hcoord_idx (Fin.castLE hr' k')
  have hnot_idx' : ∀ D ∈ 𝒟', D ∉ Set.range (fun k' ↦ (idx' k').1) → D.ideal U = ⊤ := by
    intro D hD' hDn'
    apply hnot_idx D (hsub hD')
    rintro ⟨k, rfl⟩
    have hlt : (k : ℕ) < r' := (hmem_idx_iff k).mp hD'
    exact hDn' ⟨⟨k.1, hlt⟩, rfl⟩
  have hid_𝒟' : (arrangementIdeal 𝒟').ideal U =
      Ideal.span {coord (∏ k' : Fin r', MvPolynomial.X (Fin.castLE (hr'.trans c₀.le) k'))} := by
    rw [ideal_arrangementIdeal]
    let active : Finset X.IdealSheafData := Finset.univ.image (fun k' : Fin r' ↦ (idx' k').1)
    have hact_sub : active ⊆ 𝒟' := Finset.image_subset_iff.mpr fun k' _ ↦ (idx' k').2
    rw [← Finset.prod_sdiff hact_sub]
    have hrest : ∏ D ∈ 𝒟' \ active, D.ideal U = 1 := by
      refine Finset.prod_eq_one fun D hD ↦ ?_
      obtain ⟨hD', hDn⟩ := Finset.mem_sdiff.mp hD
      rw [Ideal.one_eq_top]
      apply hnot_idx' D hD'
      rintro ⟨k', rfl⟩
      exact hDn (Finset.mem_image_of_mem _ (Finset.mem_univ k'))
    rw [hrest, one_mul, Finset.prod_image]
    · simp_rw [hcoord_idx']
      have hprod_span : ∀ (t : Finset (Fin r')) (g : Fin r' → Γ(X, U)),
          ∏ x ∈ t, Ideal.span {g x} = Ideal.span {∏ x ∈ t, g x} := fun t g ↦ by
        induction t using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Finset.prod_empty, Ideal.span_singleton_one,
            Ideal.one_eq_top]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Ideal.span_singleton_mul_span_singleton]
      rw [hprod_span, map_prod]
    · intro k₁ _ k₂ _ hk
      exact idx'.injective (Subtype.ext hk)
  let c' : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
      ((arrangementIdeal 𝒟').ideal U) :=
    { n := c₀.n
      r := r'
      le := hr'.trans c₀.le
      coord := coord
      coord_comp_C := hcoord_C
      etale := het
      ideal_eq := hid_𝒟' }
  exact ⟨c, c', idx, idx', rfl, hr', fun _ ↦ rfl, hcoord_idx, hnot_idx, hcoord_idx', hnot_idx',
    fun _ ↦ rfl, hmem_idx_iff⟩

/-- Around every `x ∈ W`, a sub-arrangement `𝒟' ⊆ 𝒟` of an SNC arrangement admits simultaneous
aligned algebraic normal crossings charts `(c, c')` sharing the same étale coordinates, with the
first `c'.r` coordinates cutting out the active components of `𝒟'` and the next `c.r - c'.r`
coordinates cutting out the active components of `𝒟 \ 𝒟'`. -/
theorem exists_alignedCharts {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) (W : X.Opens) {x : X} (hx : x ∈ W) :
    ∃ (U : X.affineOpens) (_ : U.1 ≤ W) (_ : x ∈ U.1)
      (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
        ((arrangementIdeal 𝒟).ideal U))
      (c' : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom)
        ((arrangementIdeal 𝒟').ideal U))
      (idx : Fin c.r ↪ ↥𝒟) (idx' : Fin c'.r ↪ ↥𝒟')
      (hn : c'.n = c.n) (hr : c'.r ≤ c.r),
      (∀ i : Fin c'.n, c'.coord (MvPolynomial.X i) = c.coord (MvPolynomial.X (Fin.cast hn i))) ∧
      (∀ k : Fin c.r,
        (idx k).1.ideal U = Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le k))}) ∧
      (∀ D ∈ 𝒟, D ∉ Set.range (fun k ↦ (idx k).1) → D.ideal U = ⊤) ∧
      (∀ k' : Fin c'.r,
        (idx' k').1.ideal U = Ideal.span {c'.coord (MvPolynomial.X (Fin.castLE c'.le k'))}) ∧
      (∀ D ∈ 𝒟', D ∉ Set.range (fun k' ↦ (idx' k').1) → D.ideal U = ⊤) ∧
      (∀ k' : Fin c'.r, (idx' k').1 = (idx (Fin.castLE hr k')).1) ∧
      (∀ k : Fin c.r, (idx k).1 ∈ 𝒟' ↔ (k : ℕ) < c'.r) := by
  obtain ⟨U, hUW, hxU, c₀, idx₀, hcoord₀, hnot₀⟩ := h𝒟.exists_chart_le W hx
  obtain ⟨c, c', idx, idx', hn, hr, hc_eq, hcoord, hnot, hcoord', hnot', hidx', hmem⟩ :=
    exists_alignedCharts_on hsub c₀ idx₀ hcoord₀ hnot₀
  exact ⟨U, hUW, hxU, c, c', idx, idx', hn, hr, hc_eq, hcoord, hnot, hcoord', hnot', hidx', hmem⟩

/-- Every sub-arrangement of a simple normal crossings arrangement is again a simple normal
crossings arrangement. -/
theorem subset {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) : IsSncArrangement K 𝒟' := by
  rw [isSncArrangement_iff_baseRingToStructurePresheaf]
  refine ⟨fun D hD ↦ h𝒟.isSmoothIrreducibleDivisor (hsub hD), fun x ↦ ?_⟩
  obtain ⟨U, _, hxU, _, c', _, idx', _, _, _, _, _, hcoord', hnot', _, _⟩ :=
    exists_alignedCharts hsub h𝒟 ⊤ (Opens.mem_top x)
  exact ⟨U, hxU, c', idx', hcoord', hnot'⟩

end IsSncArrangement

section EmptyAndIso

/-- On any scheme `X` smooth over `Spec (.of K)`, the empty arrangement `∅` is an SNC
arrangement. -/
theorem isSncArrangement_empty (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] :
    IsSncArrangement K (∅ : Finset X.IdealSheafData) := by
  classical
  rw [isSncArrangement_iff]
  refine ⟨fun D hD ↦ absurd hD (Finset.notMem_empty D), fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hsm : (((Scheme.ΓSpecIso (.of K)).inv ≫
      (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom).Smooth := by
    rw [CommRingCat.hom_comp]
    exact RingHom.Smooth.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv).isStandardSmooth.smooth
      ((X ↘ Spec (.of K)).smooth_appLE (isAffineOpen_top _) hU le_top)
  obtain ⟨s, hs, hstd⟩ := hsm.locally_isStandardSmooth
  obtain ⟨r, hxr⟩ := Opens.mem_iSup.mp
    ((hU.iSup_basicOpen_eq_self_iff.mpr (by simpa using hs)).symm ▸ hxU :
      x ∈ (⨆ r : s, X.basicOpen r.1 : X.Opens))
  let U' : X.affineOpens := ⟨X.basicOpen r.1, hU.basicOpen r.1⟩
  have := hU.isLocalization_basicOpen r.1
  let e : Localization.Away r.1 ≃+* Γ(X, X.basicOpen r.1) :=
    (IsLocalization.algEquiv (.powers r.1) _ _).toRingEquiv
  have hstd' := RingHom.isStandardSmooth_respectsIso.left _ e (hstd r.1 r.2)
  have halg : e.toRingHom.comp (algebraMap Γ(X, U) (Localization.Away r.1)) =
      (X.presheaf.map (homOfLE (X.basicOpen_le r.1)).op).hom :=
    RingHom.ext fun a ↦ (IsLocalization.algEquiv (.powers r.1) _ _).commutes a
  have hcomp : e.toRingHom.comp ((algebraMap Γ(X, U) (Localization.Away r.1)).comp
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom)) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U'.1 le_top).hom := by
    rw [← RingHom.comp_assoc, halg, ← X.baseRingToStructurePresheaf_app_eq_appLE K,
      ← X.baseRingToStructurePresheaf_app_eq_appLE K, ← CommRingCat.hom_comp,
      ← (X.baseRingToStructurePresheaf K).naturality]; rfl
  rw [hcomp] at hstd'
  obtain ⟨m, φ, hφC, hφ⟩ := hstd'.exists_etale_mvPolynomial
  let c : AlgebraicChart K
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U'.1 le_top).hom)
      ((arrangementIdeal (∅ : Finset X.IdealSheafData)).ideal U') :=
    { n := m, r := 0, le := Nat.zero_le m, coord := φ, coord_comp_C := hφC, etale := hφ,
      ideal_eq := by simp [Scheme.IdealSheafData.ideal_top] }
  exact ⟨U', hxr, c, Function.Embedding.ofIsEmpty, fun k ↦ k.elim0, fun D hD ↦ by simp at hD⟩

theorem IsSncArrangement.comap_of_iso {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [DecidableEq Y.IdealSheafData]
    (e : Y ≅ X) [e.hom.IsOver (Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    (h𝒟 : IsSncArrangement K 𝒟) :
    IsSncArrangement K (𝒟.image (·.comap e.hom)) := by
  classical
  rw [isSncArrangement_iff]
  refine ⟨fun D' hD' ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hD'
    exact (IsSmoothIrreducibleDivisor.comap_iff_of_isIso (K := K) e).mpr
      (h𝒟.isSmoothIrreducibleDivisor hD)
  · obtain ⟨U, hxU, c, idx, hcoord, hnot⟩ := h𝒟.2 (e.hom y)
    let V : Y.affineOpens := ⟨e.hom ⁻¹ᵁ U.1, U.2.preimage e.hom⟩
    have hyV : y ∈ V.1 := hxU
    have hUV : U.1 ≤ e.inv ⁻¹ᵁ V.1 := by
      intro x hx
      change e.hom (e.inv x) ∈ U.1
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      exact hx
    have hid_appLE : ∀ {Z : Scheme.{u}} (W : Z.Opens) (f : Z ⟶ Z),
        f = 𝟙 Z → ∀ (p : W ≤ f ⁻¹ᵁ W), f.appLE W W p = 𝟙 Γ(Z, W) := by
      rintro Z W _ rfl p
      exact (congrArg₂ (· ≫ ·) (Scheme.Hom.id_app W)
        (Z.presheaf.map_id (op W))).trans (Category.id_comp _)
    have h1 : e.hom.appLE U.1 V.1 le_rfl ≫ e.inv.appLE V.1 U.1 hUV = 𝟙 Γ(X, U.1) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact hid_appLE U.1 (e.inv ≫ e.hom) e.inv_hom_id _
    have h2 : e.inv.appLE V.1 U.1 hUV ≫ e.hom.appLE U.1 V.1 le_rfl = 𝟙 Γ(Y, V.1) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact hid_appLE V.1 (e.hom ≫ e.inv) e.hom_inv_id _
    have het : ((e.hom.appLE U.1 V.1 le_rfl).hom).Etale :=
      RingHom.Etale.of_bijective (Function.bijective_iff_has_inverse.mpr
        ⟨(e.inv.appLE V.1 U.1 hUV).hom,
          fun a ↦ ConcreteCategory.congr_hom h1 a, fun b ↦ ConcreteCategory.congr_hom h2 b⟩)
    have hσ : ((e.hom.appLE U.1 V.1 le_rfl).hom).comp (((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appLE ⊤ U.1 le_top).hom) =
        (((Scheme.ΓSpecIso (.of K)).inv ≫ (Y ↘ Spec (.of K)).appLE ⊤ V.1 le_top).hom) := by
      rw [← X.baseRingToStructurePresheaf_app_eq_appLE K,
        ← Y.baseRingToStructurePresheaf_app_eq_appLE K]
      ext a
      have happ : e.hom.appLE U.1 V.1 le_rfl = e.hom.app U.1 ≫ Y.presheaf.map (homOfLE le_rfl).op :=
        rfl
      rw [RingHom.comp_apply, happ, CommRingCat.hom_comp, RingHom.comp_apply,
        Scheme.Modules.app_baseRingToStructurePresheaf K e.hom U.1 a]
      exact (ConcreteCategory.congr_hom
        ((Y.baseRingToStructurePresheaf K).naturality (homOfLE le_rfl).op) a).symm
    have hideal : ((arrangementIdeal 𝒟).ideal U).map (e.hom.appLE U.1 V.1 le_rfl).hom =
        (arrangementIdeal (𝒟.image (·.comap e.hom))).ideal V := by
      rw [← comap_arrangementIdeal_of_isIso e 𝒟,
        (arrangementIdeal 𝒟).ideal_comap_of_le e.hom U V le_rfl]
    let c' : AlgebraicChart K
        (((Scheme.ΓSpecIso (.of K)).inv ≫ (Y ↘ Spec (.of K)).appLE ⊤ V.1 le_top).hom)
        ((arrangementIdeal (𝒟.image (·.comap e.hom))).ideal V) :=
      algebraicChartCongr hσ (c.map (e.hom.appLE U.1 V.1 le_rfl).hom het hideal)
    let idx' : Fin c'.r ↪ ↥(𝒟.image (·.comap e.hom)) :=
      { toFun := fun k ↦ ⟨(idx k).1.comap e.hom, Finset.mem_image_of_mem _ (idx k).2⟩
        inj' := fun k₁ k₂ hk ↦ by
          have hk' : (idx k₁).1.comap e.hom = (idx k₂).1.comap e.hom := congrArg Subtype.val hk
          have hk'' : (idx k₁).1 = (idx k₂).1 := by
            calc (idx k₁).1 = ((idx k₁).1.comap e.hom).comap e.inv := by
                  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
                    Scheme.IdealSheafData.comap_id]
              _ = ((idx k₂).1.comap e.hom).comap e.inv := by rw [hk']
              _ = (idx k₂).1 := by
                  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
                    Scheme.IdealSheafData.comap_id]
          exact idx.injective (Subtype.ext hk'') }
    refine ⟨V, hyV, c', idx', fun k ↦ ?_, fun D' hD' hDn' ↦ ?_⟩
    · change ((idx k).1.comap e.hom).ideal V = _
      rw [(idx k).1.ideal_comap_of_le e.hom U V le_rfl, hcoord k, Ideal.map_span,
        Set.image_singleton]
      rfl
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hD'
      rw [D.ideal_comap_of_le e.hom U V le_rfl, hnot D hD (fun hmem ↦ by
        obtain ⟨k, hk⟩ := hmem
        exact hDn' ⟨k, congrArg (·.comap e.hom) hk⟩), Ideal.map_top]

end EmptyAndIso

end SncArrangement

/-! ### 2. Sub-Arrangement Inclusions on Logarithmic Tangent and Cotangent Sheaves -/

section SubArrangementInclusions

private lemma sectionsFunctor_μ_eq_forget {X : Scheme.{u}} (V : X.Opens) (M N : X.Modules) :
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M N =
      (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget X.ringCatSheaf) M N).app (op V) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  change Functor.LaxMonoidal.μ
      (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (op V)) M N =
    (Functor.LaxMonoidal.μ F M N).app (op V)
  erw [Functor.LaxMonoidal.comp_μ, TauCeti.PresheafOfModulesOfCommRing.evaluation_μ,
    Category.id_comp]
  rfl

private noncomputable def ihomPairApp {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) : Γ(X, V) :=
  ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app (𝟙_ X.Modules)).hom
    δ).hom m : Γ(X, V))

private lemma ihomPairApp_eq_ev {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M V δ m =
      ((ihom.ev M).app (𝟙_ X.Modules)).app V
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M
          ((ihom M).obj (𝟙_ X.Modules))).hom (m ⊗ₜ[Γ(X, V)] δ)) := by
  have h0 := ConcreteCategory.congr_hom
    (Functor.ihomComparison_ev (Scheme.Modules.sectionsFunctor V) M (𝟙_ X.Modules))
    (m ⊗ₜ[Γ(X, V)] δ)
  simp only [ModuleCat.hom_comp, ModuleCat.ihom_ev_app, ModuleCat.hom_ofHom] at h0
  exact h0

private lemma ihomPairApp_res {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens}
    (i : W ⟶ V) (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M W (((ihom M).obj (𝟙_ X.Modules)).presheaf.map i.op δ)
        (M.presheaf.map i.op m) =
      X.presheaf.map i.op (ihomPairApp M V δ m) := by
  let N : X.Modules := (ihom M).obj (𝟙_ X.Modules)
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  let φ : F.obj M ⊗ F.obj N ⟶ F.obj (𝟙_ X.Modules) :=
    Functor.LaxMonoidal.μ F M N ≫ F.map ((ihom.ev M).app (𝟙_ X.Modules))
  have hnat := PresheafOfModulesOfCommRing.naturality_apply φ i.op (m ⊗ₜ[Γ(X, V)] δ)
  have hL : ihomPairApp M V δ m = φ.app (op V) (m ⊗ₜ[Γ(X, V)] δ) := by
    rw [ihomPairApp_eq_ev, sectionsFunctor_μ_eq_forget]; rfl
  have hR : ihomPairApp M W (N.presheaf.map i.op δ) (M.presheaf.map i.op m) =
      φ.app (op W) (((PresheafOfModulesOfCommRing.Monoidal.tensorObj (F.obj M)
        (F.obj N)).map i.op) (m ⊗ₜ[Γ(X, V)] δ)) := by
    rw [ihomPairApp_eq_ev, sectionsFunctor_μ_eq_forget]
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]; rfl
  rw [hL, hR]; exact hnat

private lemma coordDeriv_eq_of_aligned {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {σ : K →+* R} {I I' : Ideal R} (c : AlgebraicChart K σ I) (c' : AlgebraicChart K σ I')
    (hσ : algebraMap K R = σ) (hn : c'.n = c.n)
    (hcoord : ∀ i : Fin c'.n,
      c'.coord (MvPolynomial.X i) = c.coord (MvPolynomial.X (Fin.cast hn i)))
    (j : Fin c.n) :
    coordDeriv c' hσ (Fin.cast hn.symm j) = coordDeriv c hσ j := by
  let : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq' (hσ.trans c.coord_comp_C.symm)
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  refine Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin c.n) K) fun p ↦ ?_
  change coordDeriv c' hσ (Fin.cast hn.symm j) (c.coord p) = coordDeriv c hσ j (c.coord p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : c.coord (MvPolynomial.C a) = algebraMap K R a := by rw [c.coord_C, hσ]
    rw [hc, Derivation.map_algebraMap, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp]
    congr 1
    let m' : Fin c'.n := Fin.cast hn.symm m
    have hm' : c.coord (MvPolynomial.X m) = c'.coord (MvPolynomial.X m') := by
      rw [hcoord m']; simp [m']
    conv_lhs => rw [hm', coordDeriv_coord_X]
    conv_rhs => rw [coordDeriv_coord_X]
    have heq : (m' = Fin.cast hn.symm j) ↔ (m = j) := by
      constructor
      · intro h; exact Fin.ext (by simpa [m'] using congrArg Fin.val h)
      · rintro rfl; rfl
    simp [heq]

/-- Every logarithmic derivation preserving an SNC arrangement `𝒟` also preserves any
sub-arrangement `𝒟' ⊆ 𝒟`. -/
theorem logTangentSubmodule_le_of_subset (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    ∀ U : X.Opensᵒᵖ,
      (logTangentSubmodule K X (arrangementIdeal 𝒟)).toSubmodule.obj U ≤
        (logTangentSubmodule K X (arrangementIdeal 𝒟')).toSubmodule.obj U := by
  classical
  have : Smooth (X ↘ Spec (.of K)) := h𝒟.smooth_over
  rintro ⟨U⟩ δ hδ
  have hδ' := (mem_logTangentSubmodule_iff K X (arrangementIdeal 𝒟) U δ).mp hδ
  refine (mem_logTangentSubmodule_iff K X (arrangementIdeal 𝒟') U δ).mpr fun V i f hf ↦ ?_
  refine (arrangementIdeal 𝒟').mem_sections_of_forall_exists fun x hxV ↦ ?_
  obtain ⟨W, hWV, hxW, c, c', _, _, hn, hr, hc_eq, _, _, _, _, _, _⟩ :=
    h𝒟.exists_alignedCharts hsub V hxV
  let k : W.1 ⟶ V := homOfLE hWV
  refine ⟨W.1, k, hxW, ?_⟩
  let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
  let δU : Γ(T, U) := δ
  let δW : Γ(T, W.1) := T.presheaf.map (k ≫ i).op δU
  have hres_s : T.presheaf.map k.op (T.presheaf.map i.op δU) = δW := by
    dsimp [δW]
    rw [← Functor.map_comp_apply, ← op_comp]
  have hd : (X.relativeDifferentials K).presheaf.map k.op ((X.universalDerivation K).d f) =
      (X.universalDerivation K).d (X.presheaf.map k.op f) :=
    ((X.universalDerivation K).d_map k.op f).symm
  have hev : X.presheaf.map k.op (ihomPairApp (X.relativeDifferentials K) V
      (T.presheaf.map i.op δU) ((X.universalDerivation K).d f)) =
      ihomPairApp (X.relativeDifferentials K) W.1 δW
        ((X.universalDerivation K).d (X.presheaf.map k.op f)) :=
    (ihomPairApp_res (X.relativeDifferentials K) k (T.presheaf.map i.op δU)
      ((X.universalDerivation K).d f)).symm.trans
      (congrArg₂ (ihomPairApp (X.relativeDifferentials K) W.1) hres_s hd)
  change X.presheaf.map k.op (ihomPairApp (X.relativeDifferentials K) V
    (T.presheaf.map i.op δU) ((X.universalDerivation K).d f)) ∈ (arrangementIdeal 𝒟').sections W.1
  rw [hev]
  let : Algebra K Γ(X, W) := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
  have hdW_mem : tangentSectionsEquiv K W δW ∈
      logDerivationSubmodule K ((arrangementIdeal 𝒟).ideal W) := by
    rw [mem_logDerivationSubmodule_iff]
    intro g hg
    rw [tangentSectionsEquiv_apply, ← (arrangementIdeal 𝒟).sections_eq_ideal W]
    rw [← (arrangementIdeal 𝒟).sections_eq_ideal W] at hg
    exact hδ' W.1 (k ≫ i) g hg
  let dW_elem : logDerivationSubmodule K ((arrangementIdeal 𝒟).ideal W) :=
    ⟨tangentSectionsEquiv K W δW, hdW_mem⟩
  have hbasis_le : ∀ j : Fin c.n,
      (logDerivElem c rfl j : Derivation K Γ(X, W) Γ(X, W)) ∈
        logDerivationSubmodule K ((arrangementIdeal 𝒟').ideal W) := fun j ↦ by
    let j' : Fin c'.n := Fin.cast hn.symm j
    have hcd : coordDeriv c rfl j = coordDeriv c' rfl j' :=
      (coordDeriv_eq_of_aligned c c' rfl hn hc_eq j).symm
    have hj_val : (j' : ℕ) = (j : ℕ) := rfl
    rw [coe_logDerivElem, hcd]
    by_cases hj' : (j : ℕ) < c'.r
    · have hj : (j : ℕ) < c.r := lt_of_lt_of_le hj' hr
      have hxc : c.coord (MvPolynomial.X j) = c'.coord (MvPolynomial.X j') := by
        rw [hc_eq j']; simp [j']
      simp only [hj, ↓reduceIte, hxc]
      have h_el := (logDerivElem c' rfl j').2
      simpa only [coe_logDerivElem, hj_val, hj', ↓reduceIte] using h_el
    · by_cases hj : (j : ℕ) < c.r
      · simp only [hj, ↓reduceIte]
        have h_el := (logDerivElem c' rfl j').2
        simp only [coe_logDerivElem, hj_val, hj', ↓reduceIte, one_smul] at h_el
        exact (logDerivationSubmodule K ((arrangementIdeal 𝒟').ideal W)).smul_mem
          (c.coord (MvPolynomial.X j)) h_el
      · simp only [hj, ↓reduceIte]
        have h_el := (logDerivElem c' rfl j').2
        simpa only [coe_logDerivElem, hj_val, hj', ↓reduceIte] using h_el
  have hdW_mem' : tangentSectionsEquiv K W δW ∈
      logDerivationSubmodule K ((arrangementIdeal 𝒟').ideal W) := by
    have hsum := (logDerivationBasis c rfl).sum_repr dW_elem
    have hcoe : tangentSectionsEquiv K W δW =
        ∑ j : Fin c.n, (logDerivationBasis c rfl).repr dW_elem j •
          (logDerivElem c rfl j : Derivation K Γ(X, W) Γ(X, W)) := by
      have h1 := congrArg Subtype.val hsum.symm
      rw [Submodule.coe_sum] at h1
      simpa only [logDerivationBasis_apply, SetLike.val_smul] using h1
    rw [hcoe]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hbasis_le j)
  have hfW : X.presheaf.map k.op f ∈ (arrangementIdeal 𝒟').ideal W := by
    rw [← (arrangementIdeal 𝒟').sections_eq_ideal W]
    exact (arrangementIdeal 𝒟').map_mem_sections k hf
  rw [(arrangementIdeal 𝒟').sections_eq_ideal W]
  have happ : tangentSectionsEquiv K W δW (X.presheaf.map k.op f) =
      ihomPairApp (X.relativeDifferentials K) W.1 δW
        ((X.universalDerivation K).d (X.presheaf.map k.op f)) :=
    tangentSectionsEquiv_apply K W δW (X.presheaf.map k.op f)
  exact happ ▸ (mem_logDerivationSubmodule_iff.mp hdW_mem') (X.presheaf.map k.op f) hfW

/-- The canonical sub-arrangement inclusion `𝒯_X(-log 𝒟) ⟶ 𝒯_X(-log 𝒟')` for `𝒟' ⊆ 𝒟` when
`𝒟` is an SNC arrangement over `K`. -/
noncomputable def logTangentSubInclusion (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    logTangentSheaf K X (arrangementIdeal 𝒟) ⟶ logTangentSheaf K X (arrangementIdeal 𝒟') :=
  (eqToIso (logTangentSheaf_def K X (arrangementIdeal 𝒟))).hom ≫
    SheafOfModules.Submodule.homOfLE
      ((SheafOfModules.Submodule.le_iff
        (M := ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules) :
          SheafOfModules X.ringCatSheaf))).mpr
        (logTangentSubmodule_le_of_subset K hsub h𝒟)) ≫
    (eqToIso (logTangentSheaf_def K X (arrangementIdeal 𝒟'))).inv

/-- Definitional unfolding of `logTangentSubInclusion`. -/
theorem logTangentSubInclusion_def (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    logTangentSubInclusion K hsub h𝒟 =
      (eqToIso (logTangentSheaf_def K X (arrangementIdeal 𝒟))).hom ≫
        SheafOfModules.Submodule.homOfLE
          ((SheafOfModules.Submodule.le_iff
            (M := ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules) :
              SheafOfModules X.ringCatSheaf))).mpr
            (logTangentSubmodule_le_of_subset K hsub h𝒟)) ≫
        (eqToIso (logTangentSheaf_def K X (arrangementIdeal 𝒟'))).inv := by rfl

/-- `logTangentSubInclusion` commutes with the canonical inclusions into `(Ω¹_{X/K})^∨`. -/
@[reassoc (attr := simp)]
theorem logTangentSubInclusion_comp_ι (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    logTangentSubInclusion K hsub h𝒟 ≫ logTangentι K X (arrangementIdeal 𝒟') =
      logTangentι K X (arrangementIdeal 𝒟) :=
  let hle := (SheafOfModules.Submodule.le_iff
    (M := ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules) :
      SheafOfModules X.ringCatSheaf))).mpr (logTangentSubmodule_le_of_subset K hsub h𝒟)
  let eD := eqToIso (logTangentSheaf_def K X (arrangementIdeal 𝒟))
  let eD' := eqToIso (logTangentSheaf_def K X (arrangementIdeal 𝒟'))
  let a := SheafOfModules.Hom.val eD.hom
  let b := SheafOfModules.Hom.val (SheafOfModules.Submodule.homOfLE hle)
  let c := SheafOfModules.Hom.val eD'.inv
  let d := SheafOfModules.Hom.val eD'.hom
  let k := SheafOfModules.Hom.val (logTangentSubmodule K X (arrangementIdeal 𝒟')).ι
  let k₀ := SheafOfModules.Hom.val (logTangentSubmodule K X (arrangementIdeal 𝒟)).ι
  have h1 : SheafOfModules.Hom.val (logTangentSubInclusion K hsub h𝒟) = a ≫ b ≫ c :=
    congrArg SheafOfModules.Hom.val (logTangentSubInclusion_def K hsub h𝒟)
  have h2 : SheafOfModules.Hom.val (logTangentι K X (arrangementIdeal 𝒟')) = d ≫ k :=
    congrArg SheafOfModules.Hom.val (logTangentι_def K X (arrangementIdeal 𝒟'))
  have h3 : SheafOfModules.Hom.val (logTangentι K X (arrangementIdeal 𝒟)) = a ≫ k₀ :=
    congrArg SheafOfModules.Hom.val (logTangentι_def K X (arrangementIdeal 𝒟))
  have hc : c ≫ d = 𝟙 _ := congrArg SheafOfModules.Hom.val eD'.inv_hom_id
  have hbk : b ≫ k = k₀ :=
    congrArg SheafOfModules.Hom.val (SheafOfModules.Submodule.homOfLE_ι hle)
  SheafOfModules.hom_ext <|
    ((congrArg₂ (· ≫ ·) h1 h2).trans
      ((Category.assoc a (b ≫ c) (d ≫ k)).trans
        (congrArg (a ≫ ·)
          ((Category.assoc b c (d ≫ k)).trans
            ((congrArg (b ≫ ·) ((Category.assoc c d k).symm.trans
              ((congrArg (· ≫ k) hc).trans (Category.id_comp k)))).trans hbk))))).trans h3.symm

instance instMono_logTangentSubInclusion (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    Mono (logTangentSubInclusion K hsub h𝒟) :=
  mono_of_mono_fac (logTangentSubInclusion_comp_ι K hsub h𝒟)

@[simp]
theorem logTangentSubInclusion_refl (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟) :
    logTangentSubInclusion K (Finset.Subset.refl 𝒟) h𝒟 = 𝟙 _ := by
  rw [← cancel_mono (logTangentι K X (arrangementIdeal 𝒟)),
    logTangentSubInclusion_comp_ι, Category.id_comp]

@[reassoc (attr := simp)]
theorem logTangentSubInclusion_trans (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟'' 𝒟' 𝒟 : Finset X.IdealSheafData}
    (h₁ : 𝒟'' ⊆ 𝒟') (h₂ : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟) :
    logTangentSubInclusion K h₂ h𝒟 ≫ logTangentSubInclusion K h₁ (h𝒟.subset h₂) =
      logTangentSubInclusion K (h₁.trans h₂) h𝒟 := by
  rw [← cancel_mono (logTangentι K X (arrangementIdeal 𝒟'')), Category.assoc,
    logTangentSubInclusion_comp_ι, logTangentSubInclusion_comp_ι, logTangentSubInclusion_comp_ι]

/-- Dualizing `logTangentSubInclusion` yields the canonical sub-arrangement inclusion
`Ω¹_X(log 𝒟') ⟶ Ω¹_X(log 𝒟)` for `𝒟' ⊆ 𝒟`. -/
noncomputable def logCotangentSubInclusion (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    logCotangentSheaf K X (arrangementIdeal 𝒟') ⟶ logCotangentSheaf K X (arrangementIdeal 𝒟) :=
  (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟'))).hom ≫
    (MonoidalClosed.pre (logTangentSubInclusion K hsub h𝒟)).app (𝟙_ X.Modules) ≫
    (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))).inv

/-- Definitional unfolding of `logCotangentSubInclusion`. -/
theorem logCotangentSubInclusion_def (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    logCotangentSubInclusion K hsub h𝒟 =
      (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟'))).hom ≫
        (MonoidalClosed.pre (logTangentSubInclusion K hsub h𝒟)).app (𝟙_ X.Modules) ≫
        (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))).inv := by rfl

@[simp]
theorem logCotangentSubInclusion_refl (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟) :
    logCotangentSubInclusion K (Finset.Subset.refl 𝒟) h𝒟 = 𝟙 _ := by
  rw [logCotangentSubInclusion_def, logTangentSubInclusion_refl, MonoidalClosed.pre_id,
    NatTrans.id_app, Category.id_comp, Iso.hom_inv_id]

@[reassoc (attr := simp)]
theorem logCotangentSubInclusion_trans (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟'' 𝒟' 𝒟 : Finset X.IdealSheafData}
    (h₁ : 𝒟'' ⊆ 𝒟') (h₂ : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟) :
    logCotangentSubInclusion K h₁ (h𝒟.subset h₂) ≫ logCotangentSubInclusion K h₂ h𝒟 =
      logCotangentSubInclusion K (h₁.trans h₂) h𝒟 := by
  rw [logCotangentSubInclusion_def, logCotangentSubInclusion_def, logCotangentSubInclusion_def,
    ← logTangentSubInclusion_trans K h₁ h₂ h𝒟, MonoidalClosed.pre_map]
  simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_assoc]

/-- Compatibility of `cotangentToLogCotangent` with `logCotangentSubInclusion`. -/
@[reassoc (attr := simp)]
theorem cotangentToLogCotangent_comp_subInclusion (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} (hsub : 𝒟' ⊆ 𝒟)
    (h𝒟 : IsSncArrangement K 𝒟) :
    cotangentToLogCotangent K X (arrangementIdeal 𝒟') ≫ logCotangentSubInclusion K hsub h𝒟 =
      cotangentToLogCotangent K X (arrangementIdeal 𝒟) := by
  rw [cotangentToLogCotangent_def, logCotangentSubInclusion_def, cotangentToLogCotangent_def]
  have hpre : (MonoidalClosed.pre (logTangentι K X (arrangementIdeal 𝒟'))).app (𝟙_ X.Modules) ≫
      (MonoidalClosed.pre (logTangentSubInclusion K hsub h𝒟)).app (𝟙_ X.Modules) =
      (MonoidalClosed.pre (logTangentι K X (arrangementIdeal 𝒟))).app (𝟙_ X.Modules) := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, logTangentSubInclusion_comp_ι]
  have heq' : (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟')).symm).hom =
      (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟'))).inv := rfl
  have heq : (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟)).symm).hom =
      (eqToIso (logCotangentSheaf_def K X (arrangementIdeal 𝒟))).inv := rfl
  rw [heq', heq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((MonoidalClosed.pre _).app _), hpre]

/-- For the trivial ideal `⊤`, `logTangentι K X ⊤` is an isomorphism of `𝒪_X`-modules. -/
theorem isIso_logTangentι_top (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    IsIso (logTangentι K X (⊤ : X.IdealSheafData)) := by
  let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
  let N := logTangentSubmodule K X (⊤ : X.IdealSheafData)
  have htop : ∀ (V : X.Opens) (y : Γ(X, V)), y ∈ (⊤ : X.IdealSheafData).sections V := fun V y ↦ by
    rw [Scheme.IdealSheafData.sections_top]
    exact Submodule.mem_top
  have hall : ∀ (U : X.Opensᵒᵖ) (s : Γ(T, U.unop)), s ∈ N.toSubmodule.obj U := fun U s ↦
    (mem_logTangentSubmodule_iff K X ⊤ U.unop s).mpr fun V _ _ _ ↦ htop V _
  let eTop : logTangentSheaf K X (⊤ : X.IdealSheafData) ≅ (N.toSheafOfModules : X.Modules) :=
    eqToIso (logTangentSheaf_def K X (⊤ : X.IdealSheafData))
  let liftMor : T ⟶ (N.toSheafOfModules : X.Modules) := N.lift (𝟙 _) hall
  let g : T ⟶ logTangentSheaf K X (⊤ : X.IdealSheafData) := liftMor ≫ eTop.inv
  have hgf : g ≫ logTangentι K X (⊤ : X.IdealSheafData) = 𝟙 T :=
    let a := SheafOfModules.Hom.val liftMor
    let c := SheafOfModules.Hom.val eTop.inv
    let d := SheafOfModules.Hom.val eTop.hom
    let k := SheafOfModules.Hom.val N.ι
    have hι : SheafOfModules.Hom.val (logTangentι K X (⊤ : X.IdealSheafData)) = d ≫ k :=
      congrArg SheafOfModules.Hom.val (logTangentι_def K X (⊤ : X.IdealSheafData))
    have hc : c ≫ d = 𝟙 _ := congrArg SheafOfModules.Hom.val eTop.inv_hom_id
    have hl : a ≫ k = 𝟙 _ := congrArg SheafOfModules.Hom.val (N.lift_ι (𝟙 _) hall)
    SheafOfModules.hom_ext <|
      (congrArg ((a ≫ c) ≫ ·) hι).trans <|
        (Category.assoc a c (d ≫ k)).trans <|
          (congrArg (a ≫ ·) ((Category.assoc c d k).symm.trans
            ((congrArg (· ≫ k) hc).trans (Category.id_comp k)))).trans hl
  have hfg : logTangentι K X (⊤ : X.IdealSheafData) ≫ g = 𝟙 _ := by
    rw [← cancel_mono (logTangentι K X (⊤ : X.IdealSheafData)), Category.assoc, hgf,
      Category.comp_id, Category.id_comp]
  exact ⟨⟨g, hfg, hgf⟩⟩

/-- On any smooth `K`-scheme `X`, `cotangentToLogCotangent` for the empty arrangement `∅` is an
isomorphism `Ω¹_{X/K} ≅ Ω¹_X(log ∅)`. -/
theorem isIso_cotangentToLogCotangent_empty (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] :
    IsIso (cotangentToLogCotangent K X (arrangementIdeal (∅ : Finset X.IdealSheafData))) := by
  rw [cotangentToLogCotangent_def]
  have hdd : IsIso (TauCeti.doubleDualMap (X.relativeDifferentials K)) :=
    isIso_doubleDualMap_relativeDifferentials K X
  have hι : IsIso (logTangentι K X (arrangementIdeal (∅ : Finset X.IdealSheafData))) := by
    rw [arrangementIdeal_empty]
    exact isIso_logTangentι_top K X
  let eι : logTangentSheaf K X (arrangementIdeal (∅ : Finset X.IdealSheafData)) ≅
      (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules) :=
    asIso (logTangentι K X (arrangementIdeal (∅ : Finset X.IdealSheafData)))
  have hpre : IsIso ((MonoidalClosed.pre
      (logTangentι K X (arrangementIdeal (∅ : Finset X.IdealSheafData)))).app (𝟙_ X.Modules)) :=
    ⟨⟨(MonoidalClosed.pre eι.inv).app (𝟙_ X.Modules),
      by
        change (MonoidalClosed.pre eι.hom).app _ ≫ _ = _
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, eι.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app],
      by
        change _ ≫ (MonoidalClosed.pre eι.hom).app _ = _
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, eι.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app]⟩⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hdd (@IsIso.comp_isIso _ _ _ _ _ _ _ hpre inferInstance)

end SubArrangementInclusions

/-! ### 3. Concrete Affine-Space Witnesses -/

section AffinePlaneWitnesses

private noncomputable instance instOverAffinePlaneRat :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).Over (Spec (.of ℚ)) where
  hom := Spec.map (CommRingCat.ofHom MvPolynomial.C)

private instance instSmoothAffinePlaneRat :
    Smooth ((Spec (.of (MvPolynomial (Fin 2) ℚ))) ↘ Spec (.of ℚ)) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 2) ℚ))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  infer_instance

/-- Unconditional witness: the empty arrangement on `𝔸²_ℚ = Spec ℚ[x₀, x₁]` is a simple normal
crossings arrangement over `ℚ`. -/
theorem isSncArrangement_empty_affineSpace :
    IsSncArrangement ℚ
      (∅ : Finset (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData) :=
  isSncArrangement_empty ℚ (Spec (.of (MvPolynomial (Fin 2) ℚ)))

/-- Unconditional witness: `cotangentToLogCotangent` on `𝔸²_ℚ` for the empty arrangement is an
isomorphism. -/
theorem isIso_cotangentToLogCotangent_empty_affineSpace :
    IsIso (cotangentToLogCotangent ℚ (Spec (.of (MvPolynomial (Fin 2) ℚ)))
      (arrangementIdeal (∅ : Finset (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData))) :=
  isIso_cotangentToLogCotangent_empty ℚ (Spec (.of (MvPolynomial (Fin 2) ℚ)))

end AffinePlaneWitnesses

end AlgebraicGeometry
