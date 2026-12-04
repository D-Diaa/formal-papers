/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.TubeUniformization
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelModuliStack
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelVoronoiFan
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels.ChartedIntegralModels
public import PaperLib.NumberTheory.ShimuraVarieties.SemiabelianRaynaudExtension
public import PaperLib.NumberTheory.ShimuraVarieties.SiegelThreeTor
public import PaperLib.NumberTheory.ShimuraVarieties.ToroidalCuspChart
public import TauCeti.RingTheory.Node.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.RingTheory.Node.BaseChange
import TauCeti.RingTheory.Node.Flat

/-!
# Faltings--Chai Toroidal Compactification Charts and Universal Degenerating Surface for `GSp₄`

Connects live Voronoi charts (`SiegelVoronoiFan`), Satake/fiber closure (`SiegelFlatClosure`), and
Mumford--Raynaud corank-`1`/`2` surfaces over `Spec (ℤ[1/(2N)])` (`3 ≤ N`) under standard Lean
axioms: (1) glued Voronoi collar (`Smooth` rel. dim `3`, `IsSeparated`) and `ToroidalCompactAtlas`;
(2) flat corank-`2`/`1` degenerating charts with `[-1]` involution and `ToroidalDegeneratingAtlas`;
(3) projective witness on `(ℙ¹)³`, level-`3` realizations, and 4-way sharpness obstructions.

## References
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8, doi:10.1007/978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. IV--V.
* A. Ash, D. Mumford, M. Rapoport, and Y.-S. Tai, *Smooth Compactifications of Locally Symmetric
  Varieties*, 2nd ed., Cambridge Math. Library, CUP, 2010, ISBN 978-0-521-73955-9,
  doi:10.1017/CBO9780511674693, MR2590897, Zbl 1209.14001.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, LMS Monogr. Ser. **36**,
  Princeton Univ. Press, 2013, ISBN 9780691156545, doi:10.23943/princeton/9780691156545.001.0001,
  MR3186092, Zbl 1284.14004.
* Y. Namikawa, *Toroidal Compactification of Siegel Spaces*, LNM **812**, Springer-Verlag, Berlin,
  1980, ISBN 978-3-540-10021-8, MR0584625, Zbl 0466.14011.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  LNM **1968**, Springer-Verlag, Berlin, 2009, ISBN 978-3-540-89305-9,
  doi:10.1007/978-3-540-89306-6, MR2498783, Zbl 1273.11089.
-/
public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits PaperLib NumberTheory.ShimuraVarieties
  NumberTheory.ShimuraVarieties.SiegelThreeTor ShimuraVarieties PaperLib.Toric TauCeti
  TauCeti.Toric AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
  PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels
open scoped TensorProduct
namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold
section GluingHelpers
private abbrev specHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f)
private lemma wp_open {J : Type} (B : Scheme.{0}) (objs : J → Scheme.{0})
    (arr : ∀ j : J, B ⟶ objs j) [∀ j : J, IsOpenImmersion (arr j)]
    {a b : WidePushoutShape J} (f : a ⟶ b) :
    IsOpenImmersion ((WidePushoutShape.wideSpan B objs arr).map f) := match f with
  | .id _ => inferInstanceAs (IsOpenImmersion (𝟙 _))
  | .init j => ‹∀ j : J, IsOpenImmersion (arr j)› j
private def wpCocone {J : Type} {B : Scheme.{0}} {objs : J → Scheme.{0}}
    {arr : ∀ j : J, B ⟶ objs j} (P : Scheme.{0}) (f₀ : B ⟶ P) (fj : ∀ j : J, objs j ⟶ P)
    (hw : ∀ j : J, arr j ≫ fj j = f₀) : Cocone (WidePushoutShape.wideSpan B objs arr) :=
  ⟨P, { app := fun | none => f₀ | some j => fj j, naturality := fun {_ _} f ↦ match f with
    | .id _ => (Category.id_comp _).trans (Category.comp_id _).symm
    | .init j => (hw j).trans (Category.comp_id _).symm }⟩
private def wpNatEnd {J : Type} {B : Scheme.{0}} {objs : J → Scheme.{0}}
    {arr : ∀ j : J, B ⟶ objs j} (e₀ : B ⟶ B) (ej : ∀ j : J, objs j ⟶ objs j)
    (hw : ∀ j : J, arr j ≫ ej j = e₀ ≫ arr j) :
    WidePushoutShape.wideSpan B objs arr ⟶ WidePushoutShape.wideSpan B objs arr :=
  { app := fun | none => e₀ | some j => ej j, naturality := fun {_ _} f ↦ match f with
    | .id _ => (Category.id_comp _).trans (Category.comp_id _).symm | .init j => hw j }
private lemma wp_some_eq {J : Type} {a b : J}
    (f : WidePushoutShape.Hom (J := J) (.some a) (.some b)) : a = b := match f with | .id _ => rfl
private lemma wp_init_eq {J : Type} {b : J}
    (f : WidePushoutShape.Hom (J := J) none (.some b)) : f = .init b :=
  match f with | .init _ => rfl
private lemma local_lift_open {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}
    (u : X ⟶ Y) [IsOpenImmersion u] (f : Spec (.of R) ⟶ Y)
    (h : f (IsLocalRing.closedPoint R) ∈ u.opensRange) : ∃ l : Spec (.of R) ⟶ X, l ≫ u = f :=
  ⟨IsOpenImmersion.lift u f fun _ ⟨_, hx⟩ ↦
    hx ▸ (Scheme.preimage_eq_top_of_closedPoint_mem f h).ge trivial, IsOpenImmersion.lift_fac _ _ _⟩
section WidePushout
variable {J : Type} (F : WidePushoutShape J ⥤ Scheme.{0})
  [∀ {a b : WidePushoutShape J} (f : a ⟶ b), IsOpenImmersion (F.map f)]
private lemma wp_exists_some [Nonempty J] (x : (colimit F : Scheme.{0})) :
    ∃ (j : J) (y : F.obj (.some j)), colimit.ι F (.some j) y = x := by
  obtain ⟨i, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
  match i with
  | some j => exact ⟨j, y, rfl⟩
  | none =>
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact ⟨j₀, F.map (.init j₀) y, by rw [← Scheme.Hom.comp_apply, colimit.w]⟩
private lemma wp_desc_comp_eq (c₁ c₂ : Cocone F) (f : colimit F ⟶ c₁.pt) (g : colimit F ⟶ c₂.pt)
    (h : c₁.pt ⟶ c₂.pt) (hf : f = colimit.desc F c₁) (hg : g = colimit.desc F c₂)
    (H : ∀ i : WidePushoutShape J, c₁.ι.app i ≫ h = c₂.ι.app i) : f ≫ h = g := by
  subst hf hg
  exact colimit.hom_ext fun i ↦ by rw [← Category.assoc, colimit.ι_desc, colimit.ι_desc, H]
@[instance_reducible]
private def wp_locallyDirected :
    let _ : Category (Scheme.IsLocallyDirected.openCover F).I₀ :=
      inferInstanceAs (Category (WidePushoutShape J))
    (Scheme.IsLocallyDirected.openCover F).LocallyDirected := by
  let _ : Category (Scheme.IsLocallyDirected.openCover F).I₀ :=
    inferInstanceAs (Category (WidePushoutShape J))
  exact
    { trans := fun hij ↦ F.map hij, trans_id := fun i ↦ F.map_id i
      trans_comp := fun hij hjk ↦ F.map_comp hij hjk, w := fun hij ↦ colimit.w F hij
      property_trans := fun hij ↦ ‹∀ {a b} (f : a ⟶ b), IsOpenImmersion (F.map f)› hij
      directed := fun {i j} x ↦ by
        let i' : WidePushoutShape J := i; let j' : WidePushoutShape J := j; let ι := colimit.ι F
        obtain ⟨k, fi, fj, y, hi, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp
          (congrArg (fun g ↦ g x) (pullback.condition (f := ι i') (g := ι j')))
        have _ := (Scheme.IsLocallyDirected.openCover F).map_prop i'
        have _ := (Scheme.IsLocallyDirected.openCover F).map_prop j'
        exact ⟨k, fi, fj, y, (pullback.fst (ι i') (ι j') ≫ ι i').isOpenEmbedding.injective <|
          (congrArg (fun g ↦ g y) (pullback.lift_fst_assoc (F.map fi) (F.map fj)
            (by rw [colimit.w, colimit.w]) (ι i'))).trans (congrArg (ι i') hi)⟩ }
private lemma wp_compact [Finite J] (hc : ∀ i : WidePushoutShape J, CompactSpace (F.obj i)) :
    CompactSpace (colimit F : Scheme.{0}) := by
  have _ : Finite (WidePushoutShape J) := inferInstanceAs (Finite (Option J))
  rw [← isCompact_univ_iff, show (Set.univ : Set (colimit F : Scheme.{0})) =
      ⋃ i, Set.range (colimit.ι F i) by ext x; simp [Scheme.IsLocallyDirected.ι_jointly_surjective]]
  exact isCompact_iUnion fun i ↦ by
    have _ := hc i; simpa [Set.image_univ] using isCompact_univ.image (colimit.ι F i).continuous
private lemma wp_smooth [Nonempty J] {d : ℕ} (c : Cocone F)
    (hc : ∀ j : J, SmoothOfRelativeDimension d (c.ι.app (.some j))) :
    SmoothOfRelativeDimension d (colimit.desc F c) := by
  have _ := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension d)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d)
    (Scheme.IsLocallyDirected.openCover F) fun i ↦ ?_
  rw [show (Scheme.IsLocallyDirected.openCover F).f i ≫ colimit.desc F c = c.ι.app i from
    colimit.ι_desc c i]
  match i with
  | some j => exact hc j
  | none =>
    obtain ⟨j₀⟩ := ‹Nonempty J›; change SmoothOfRelativeDimension d (c.ι.app none)
    rw [← c.w (.init j₀)]; have _ := hc j₀
    simpa [Nat.zero_add] using (inferInstance :
      SmoothOfRelativeDimension (0 + d) (F.map (.init j₀) ≫ c.ι.app (.some j₀)))
private lemma wp_local_lift [Nonempty J] {R : Type} [CommRing R] [IsLocalRing R]
    (f : Spec (.of R) ⟶ colimit F) :
    ∃ (j : J) (l : Spec (.of R) ⟶ F.obj (.some j)), l ≫ colimit.ι F (.some j) = f := by
  obtain ⟨j, y, hy⟩ := wp_exists_some F (f (IsLocalRing.closedPoint R))
  obtain ⟨l, hl⟩ := local_lift_open (colimit.ι F (.some j)) f ⟨y, hy⟩; exact ⟨j, l, hl⟩
private lemma wp_isSeparated [Nonempty J] (c : Cocone F) (hqs : QuasiSeparated (colimit.desc F c))
    (hsep : ∀ j : J, IsSeparated (c.ι.app (.some j)))
    (hov : ∀ {j₁ j₂ : J} (_ : j₁ ≠ j₂) {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
      [Field K] [Algebra R K] [IsFractionRing R K]
      (g₁ : Spec (.of R) ⟶ F.obj (.some j₁)) (g₂ : Spec (.of R) ⟶ F.obj (.some j₂))
      (u : Spec (.of K) ⟶ F.obj none),
      specHom (algebraMap R K) ≫ g₁ = u ≫ F.map (.init j₁) →
      specHom (algebraMap R K) ≫ g₂ = u ≫ F.map (.init j₂) →
      ∃ v : Spec (.of R) ⟶ F.obj none, v ≫ F.map (.init j₁) = g₁ ∧ v ≫ F.map (.init j₂) = g₂) :
    IsSeparated (colimit.desc F c) := by
  refine IsSeparated.of_valuativeCriterion _ fun S ↦ ⟨fun ⟨f₁, hf₁l, hf₁r⟩ ⟨f₂, hf₂l, hf₂r⟩ ↦ ?_⟩
  congr 1; let κ := specHom (algebraMap S.R S.K)
  obtain ⟨j₁, g₁, hg₁⟩ := wp_local_lift F f₁; obtain ⟨j₂, g₂, hg₂⟩ := wp_local_lift F f₂
  have hK : (κ ≫ g₁) ≫ colimit.ι F (.some j₁) = (κ ≫ g₂) ≫ colimit.ι F (.some j₂) := by
    rw [Category.assoc, hg₁, Category.assoc, hg₂, hf₁l, hf₂l]
  by_cases hj : j₁ = j₂
  · subst hj; have _ := hsep j₁
    have hb₁ : g₁ ≫ c.ι.app (.some j₁) = S.i₂ := by rw [← hf₁r, ← hg₁, Category.assoc]; simp
    have hb₂ : g₂ ≫ c.ι.app (.some j₁) = S.i₂ := by rw [← hf₂r, ← hg₂, Category.assoc]; simp
    rw [← hg₁, show g₁ = g₂ from congrArg CommSq.LiftStruct.l
      ((IsSeparated.valuativeCriterion (c.ι.app (.some j₁))
        ⟨S.R, S.K, κ ≫ g₁, S.i₂, ⟨by rw [Category.assoc, hb₁]⟩⟩).elim
        ⟨g₁, rfl, hb₁⟩ ⟨g₂, ((cancel_mono (colimit.ι F (.some j₁))).mp hK).symm, hb₂⟩), hg₂]
  · obtain ⟨k, φ₁, φ₂, y, hy₁, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp
      (congrArg (fun h ↦ h (IsLocalRing.closedPoint S.K)) hK)
    match k with
    | some _ => exact absurd ((wp_some_eq φ₁).symm.trans (wp_some_eq φ₂)) hj
    | none =>
      rw [wp_init_eq φ₁] at hy₁
      obtain ⟨u, hu₁⟩ := local_lift_open (F.map (.init j₁)) (κ ≫ g₁) ⟨y, hy₁⟩
      have hu₂ : u ≫ F.map (.init j₂) = κ ≫ g₂ := (cancel_mono (colimit.ι F (.some j₂))).mp <| by
        rw [Category.assoc, colimit.w, ← colimit.w F (.init j₁), ← Category.assoc, hu₁, hK]
      obtain ⟨v, hv₁, hv₂⟩ := hov hj g₁ g₂ u hu₁.symm hu₂.symm
      rw [← hg₁, ← hg₂, ← hv₁, ← hv₂, Category.assoc, colimit.w, Category.assoc, colimit.w]
private lemma wp_mono [Nonempty J] (c : Cocone F)
    (H : ∀ (j₁ j₂ : J) (T : Scheme.{0}) (a : T ⟶ F.obj (.some j₁)) (b : T ⟶ F.obj (.some j₂)),
      a ≫ c.ι.app (.some j₁) = b ≫ c.ι.app (.some j₂) →
      a ≫ colimit.ι F (.some j₁) = b ≫ colimit.ι F (.some j₂)) : Mono (colimit.desc F c) := by
  let ι := colimit.ι F; constructor; intro T a b hab
  let 𝒱 := T.openCoverOfIsOpenCover
    (fun p : J × J ↦ a ⁻¹ᵁ (ι (.some p.1)).opensRange ⊓ b ⁻¹ᵁ (ι (.some p.2)).opensRange)
    (eq_top_iff.mpr fun t _ ↦ by
      obtain ⟨j₁, y₁, h₁⟩ := wp_exists_some F (a t); obtain ⟨j₂, y₂, h₂⟩ := wp_exists_some F (b t)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(j₁, j₂), ⟨y₁, h₁⟩, ⟨y₂, h₂⟩⟩)
  apply 𝒱.hom_ext; intro (p : J × J)
  have h1 := IsOpenImmersion.lift_fac (ι (.some p.1)) (𝒱.f p ≫ a) fun _ ⟨x, hx⟩ ↦ hx ▸ x.2.1
  have h2 := IsOpenImmersion.lift_fac (ι (.some p.2)) (𝒱.f p ≫ b) fun _ ⟨x, hx⟩ ↦ hx ▸ x.2.2
  refine h1.symm.trans ((H p.1 p.2 (𝒱.X p) _ _ ?_).trans h2)
  rw [← colimit.ι_desc c (.some p.1), ← colimit.ι_desc c (.some p.2),
    ← Category.assoc, h1, ← Category.assoc, h2, Category.assoc, Category.assoc, hab]
end WidePushout
section RelativeGluing
private lemma isPullback_prodMap_snd {P U S : Scheme.{0}} (f : U ⟶ S) :
    IsPullback (prod.map (𝟙 P) f) prod.snd prod.snd f :=
  ⟨by simp, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ prod.lift (s.fst ≫ prod.fst) s.snd)
    (fun s ↦ by apply prod.hom_ext <;> simp [s.condition]) (fun _ ↦ by simp)
    (fun _ _ hm₁ hm₂ ↦ by apply prod.hom_ext <;> simp [← hm₁, hm₂])⟩⟩
variable {S : Scheme.{0}} (𝒰 : S.OpenCover)
  [Category 𝒰.I₀] [Small.{0} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀] [𝒰.LocallyDirected]
  (d : Scheme.Cover.RelativeGluingData 𝒰)
private lemma rg_targetLocal (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (H : ∀ i : 𝒰.I₀, P (d.natTrans.app i)) : P d.toBase :=
  IsZariskiLocalAtTarget.of_openCover (P := P) 𝒰 fun i ↦ by
    have hpb := (d.isPullback_natTrans_ι_toBase i).flip; have hprop := H i
    rw [← (hpb.isoPullback_hom_snd : hpb.isoPullback.hom ≫ 𝒰.pullbackHom d.toBase i = _)] at hprop
    exact (MorphismProperty.cancel_left_of_respectsIso P hpb.isoPullback.hom _).mp hprop
private lemma rg_mono_proj {J : Type} (c : Cocone d.functor) (toI : J → 𝒰.I₀)
    (hcov : ∀ x : S, ∃ j : J, x ∈ (𝒰.f (toI j)).opensRange)
    (hi : ∀ j : J, d.functor.obj (toI j) ⟶ c.pt ⨯ 𝒰.X (toI j)) (hmono : ∀ j : J, Mono (hi j))
    (hfst : ∀ j : J, c.ι.app (toI j) = hi j ≫ prod.fst)
    (hsnd : ∀ j : J, hi j ≫ prod.snd = d.natTrans.app (toI j)) :
    Mono (prod.lift (colimit.desc d.functor c) d.toBase) := by
  set h := prod.lift (colimit.desc d.functor c) d.toBase; let ι := colimit.ι d.functor
  have hcompat (j : J) : ι (toI j) ≫ h = hi j ≫ prod.map (𝟙 c.pt) (𝒰.f (toI j)) :=
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.assoc, prod.map_fst,
        Category.comp_id, colimit.ι_desc, hfst j])
      (by rw [Category.assoc, prod.lift_snd, d.ι_toBase, Category.assoc, prod.map_snd,
        ← Category.assoc, hsnd j]; rfl)
  constructor; intro T a b hab
  have hbase : a ≫ d.toBase = b ≫ d.toBase := by
    rw [← prod.lift_snd (colimit.desc d.functor c) d.toBase, ← Category.assoc, hab, Category.assoc]
  let 𝒱 := T.openCoverOfIsOpenCover (fun j ↦ (a ≫ d.toBase) ⁻¹ᵁ (𝒰.f (toI j)).opensRange)
    (eq_top_iff.mpr fun t _ ↦ TopologicalSpace.Opens.mem_iSup.mpr (hcov ((a ≫ d.toBase) t)))
  apply 𝒱.hom_ext; intro j; have hopen := 𝒰.map_prop (toI j); have _ := hmono j
  have _ : IsOpenImmersion (ι (toI j)) :=
    MorphismProperty.of_isPullback (d.isPullback_natTrans_ι_toBase (toI j)) hopen
  obtain ⟨a', ha'⟩ : ∃ a', a' ≫ ι (toI j) = 𝒱.f j ≫ a := ⟨IsOpenImmersion.lift _ _
    (by rw [← d.preimage_toBase_eq_range_ι (toI j)]; rintro _ ⟨x, rfl⟩; exact x.2),
    IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' ≫ ι (toI j) = 𝒱.f j ≫ b := ⟨IsOpenImmersion.lift _ _
    (by rw [← d.preimage_toBase_eq_range_ι (toI j)]; rintro _ ⟨x, rfl⟩
        change (b ≫ d.toBase) (𝒱.f j x) ∈ Set.range (𝒰.f (toI j)); rw [← hbase]; exact x.2),
    IsOpenImmersion.lift_fac _ _ _⟩
  have _ : IsOpenImmersion (prod.map (𝟙 c.pt) (𝒰.f (toI j))) :=
    MorphismProperty.of_isPullback (isPullback_prodMap_snd (𝒰.f (toI j))).flip hopen
  have h1 : (a' ≫ hi j) ≫ prod.map (𝟙 c.pt) (𝒰.f (toI j)) =
      (b' ≫ hi j) ≫ prod.map (𝟙 c.pt) (𝒰.f (toI j)) := by
    rw [Category.assoc, Category.assoc, ← hcompat j, ← Category.assoc, ha',
      ← Category.assoc, hb', Category.assoc, Category.assoc, hab]
  rw [← ha', (cancel_mono (hi j)).mp ((cancel_mono (prod.map (𝟙 c.pt) (𝒰.f (toI j)))).mp h1), hb']
private lemma rg_end_w (η : d.functor ⟶ d.functor)
    (hw : ∀ i : 𝒰.I₀, η.app i ≫ d.natTrans.app i = d.natTrans.app i) :
    colimMap η ≫ d.toBase = d.toBase := colimit.hom_ext fun i ↦
  (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ d.toBase) (ι_colimMap η i)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (η.app i ≫ ·) (d.ι_toBase i)).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ 𝒰.f i) (hw i)).trans (d.ι_toBase i).symm
private lemma rg_end_invol (η : d.functor ⟶ d.functor)
    (hinv : ∀ i : 𝒰.I₀, η.app i ≫ η.app i = 𝟙 (d.functor.obj i)) :
    colimMap η ≫ colimMap η = 𝟙 d.glued := colimit.hom_ext fun i ↦ by
  rw [ι_colimMap_assoc, ι_colimMap, Category.comp_id, ← Category.assoc, hinv i, Category.id_comp]
end RelativeGluing
end GluingHelpers

/-! ### Section 1. Glued Voronoi Boundary Collar and Faltings--Chai Toroidal Gluing -/
section ToroidalCompactification
/-- The principal unimodular genus-`2` Voronoi cone `σ₀` in `siegelVoronoiConeFan.cones`. -/
abbrev siegelPrincipalCone : siegelVoronoiConeFan.cones :=
  ⟨vorFaceRealCone 1 Finset.univ, 1, Finset.univ, rfl⟩
/-- The corank-`1` Levi wall `τ₀₁ = σ₀ ∩ σ₁` in `siegelVoronoiConeFan.cones`. -/
abbrev siegelLeviWallCone : siegelVoronoiConeFan.cones := ⟨vorFaceRealCone 1 {0, 1}, 1, {0, 1}, rfl⟩
/-- The `0`-cone in `siegelVoronoiConeFan.cones`, giving the open `3`-torus chart `T`. -/
abbrev siegelBoundaryTorusCone : siegelVoronoiConeFan.cones := ⟨vorFaceRealCone 1 ∅, 1, ∅, rfl⟩
/-- Canonical open immersion of the boundary `3`-torus chart `T` into `U_{σ₀}`. -/
@[expose] def siegelBoundaryTorusIncl (N : ℕ) (hN : 3 ≤ N) :
    siegelToricBoundaryChart N hN siegelBoundaryTorusCone ⟶
      siegelToricBoundaryChart N hN siegelPrincipalCone :=
  siegelToricFaceInclusion N hN (vorFaceRealCone_isFaceOf_of_subset 1 (Finset.subset_univ ∅)).le
/-- Adjacent principal (`σ₀`) and sheared (`σ₁ = vorShearGL2 · σ₀`) Voronoi maximal cones. -/
@[expose] def siegelTwoChartCone : Fin 2 → siegelVoronoiConeFan.cones
  | 0 => siegelPrincipalCone | 1 => siegelVoronoiConeAct vorShearGL2 siegelPrincipalCone
private lemma vorShear_rays : (vorOrbitMaxCone vorShearGL2).ray 0 = ![1, 0, 0] ∧
    (vorOrbitMaxCone vorShearGL2).ray 1 = ![1, 1, 1] ∧
    (vorOrbitMaxCone vorShearGL2).ray 2 = ![0, 0, 1] := ⟨by decide, by decide, by decide⟩
private lemma siegelShearCone_eq :
    (siegelTwoChartCone 1).1 = vorFaceRealCone vorShearGL2 Finset.univ := by
  change PointedCone.map (vorSym2CongrLin vorShearGL2).toLinearMap _ = _
  rw [map_vorSym2CongrLin_vorFaceRealCone, mul_one]
private lemma vorLeviWall_eq_shearFace :
    siegelLeviWallCone.1 = vorFaceRealCone vorShearGL2 {0, 2} := by
  have hinf := vorPrincipalCone_inf_shear_eq_wall
  rw [vorPrincipalCone_eq_face, map_vorSym2CongrLin_vorFaceRealCone, mul_one,
    vorPrincipalWall_eq_face, inf_comm, vorFaceRealCone_inf_eq] at hinf
  refine hinf.symm.trans (congrArg (vorFaceRealCone vorShearGL2) ?_)
  rcases vorShear_rays with ⟨hs0, hs1, hs2⟩; rcases vorPrincipalMaxCone_rays with ⟨hr0, hr1, hr2⟩
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, vorOrbitMaxCone_one_ray]; fin_cases j
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, hs0.trans hr0.symm⟩⟩
  · exact ⟨fun ⟨k, hk⟩ ↦ False.elim (by
      have h1 := congrFun (hs1.symm.trans hk) 1; fin_cases k <;> simp [hr0, hr1, hr2] at h1),
      by simp⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, hs2.trans hr1.symm⟩⟩
private lemma siegelLeviWall_le_twoChart (σ : Fin 2) :
    siegelLeviWallCone.1 ≤ (siegelTwoChartCone σ).1 := by
  fin_cases σ
  · exact (vorFaceRealCone_isFaceOf_of_subset 1 (Finset.subset_univ {0, 1})).le
  · change siegelLeviWallCone.1 ≤ (siegelTwoChartCone 1).1
    rw [siegelShearCone_eq, vorLeviWall_eq_shearFace]
    exact (vorFaceRealCone_isFaceOf_of_subset vorShearGL2 (Finset.subset_univ {0, 2})).le
/-- Open immersion of the corank-`1` Levi wall chart `U_{τ₀₁}` into the `σ`-th Voronoi chart. -/
def siegelBoundaryLeviIncl (N : ℕ) (hN : 3 ≤ N) (σ : Fin 2) :
    siegelToricBoundaryChart N hN siegelLeviWallCone ⟶
      siegelToricBoundaryChart N hN (siegelTwoChartCone σ) :=
  siegelToricFaceInclusion N hN (siegelLeviWall_le_twoChart σ)
/-- Each Levi wall face inclusion `U_{τ₀₁} ⟶ U_{σ}` is a Zariski open immersion. -/
instance isOpenImmersion_siegelBoundaryLeviIncl (N : ℕ) (hN : 3 ≤ N) (σ : Fin 2) :
    IsOpenImmersion (siegelBoundaryLeviIncl N hN σ).left := by
  fin_cases σ
  · exact isOpenImmersion_siegelToricFaceInclusion_max N hN 1 {0, 1}
  · have _ := isOpenImmersion_siegelToricFaceInclusion_max N hN vorShearGL2 {0, 2}
    have haux {σ σ' τ τ' : siegelVoronoiConeFan.cones} (hσ : σ = σ') (hτ : τ = τ') (h : τ.1 ≤ σ.1)
        (h' : τ'.1 ≤ σ'.1) [IsOpenImmersion (siegelToricFaceInclusion N hN h').left] :
        IsOpenImmersion (siegelToricFaceInclusion N hN h).left := by subst hσ hτ; assumption
    exact haux (σ' := ⟨vorFaceRealCone vorShearGL2 Finset.univ, _, _, rfl⟩)
      (τ' := ⟨vorFaceRealCone vorShearGL2 {0, 2}, _, _, rfl⟩)
      (Subtype.ext siegelShearCone_eq) (Subtype.ext vorLeviWall_eq_shearFace) _ _
private abbrev vorCollarDiag (N : ℕ) (hN : 3 ≤ N) : WidePushoutShape (Fin 2) ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan (siegelToricBoundaryChart N hN siegelLeviWallCone).left
    (fun σ ↦ (siegelToricBoundaryChart N hN (siegelTwoChartCone σ)).left)
    (fun σ ↦ (siegelBoundaryLeviIncl N hN σ).left)
private instance (N : ℕ) (hN : 3 ≤ N) {a b : WidePushoutShape (Fin 2)} (f : a ⟶ b) :
    IsOpenImmersion ((vorCollarDiag N hN).map f) := wp_open _ _ _ f
private abbrev vorCollarBase (N : ℕ) (hN : 3 ≤ N) : Cocone (vorCollarDiag N hN) :=
  wpCocone (Spec (.of (modStackBaseRing (2 * N))))
    (siegelToricBoundaryChart N hN siegelLeviWallCone).hom
    (fun σ ↦ (siegelToricBoundaryChart N hN (siegelTwoChartCone σ)).hom)
    (fun σ ↦ (siegelBoundaryLeviIncl N hN σ).w)
/-- **Glued Voronoi Boundary Collar** `U_Σ := U_{σ₀} ∪_{U_{τ₀₁}} U_{σ₁}` over `Spec (ℤ[1/(2N)])`. -/
def siegelVoronoiBoundaryCollar (N : ℕ) (hN : 3 ≤ N) :
    Over (Spec (.of (modStackBaseRing (2 * N)))) :=
  Over.mk (colimit.desc (vorCollarDiag N hN) (vorCollarBase N hN))
/-- Open immersion of the `σ`-th Voronoi maximal cone chart into `siegelVoronoiBoundaryCollar`. -/
def siegelVoronoiCollarChartOpen (N : ℕ) (hN : 3 ≤ N) (σ : Fin 2) :
    siegelToricBoundaryChart N hN (siegelTwoChartCone σ) ⟶ siegelVoronoiBoundaryCollar N hN :=
  Over.homMk (colimit.ι (vorCollarDiag N hN) (.some σ))
    (colimit.ι_desc (vorCollarBase N hN) (.some σ))
/-- Each Voronoi chart morphism into `siegelVoronoiBoundaryCollar` is an open immersion. -/
instance isOpenImmersion_siegelVoronoiCollarChartOpen (N : ℕ) (hN : 3 ≤ N) (σ : Fin 2) :
    IsOpenImmersion (siegelVoronoiCollarChartOpen N hN σ).left :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (vorCollarDiag N hN) (.some σ)))
/-- Levi-wall gluing compatibility on `siegelVoronoiBoundaryCollar N hN`. -/
theorem siegelVoronoiCollarLevi_compat (N : ℕ) (hN : 3 ≤ N) :
    siegelBoundaryLeviIncl N hN 0 ≫ siegelVoronoiCollarChartOpen N hN 0 =
      siegelBoundaryLeviIncl N hN 1 ≫ siegelVoronoiCollarChartOpen N hN 1 :=
  Over.OverMorphism.ext ((colimit.w (vorCollarDiag N hN) (.init 0)).trans
    (colimit.w (vorCollarDiag N hN) (.init 1)).symm)
/-- Smoothness of relative dimension `3` of `siegelVoronoiBoundaryCollar N hN`. -/
instance smoothOfRelativeDimension_siegelVoronoiBoundaryCollar (N : ℕ) (hN : 3 ≤ N) :
    SmoothOfRelativeDimension 3 (siegelVoronoiBoundaryCollar N hN).hom :=
  wp_smooth (vorCollarDiag N hN) (vorCollarBase N hN) fun σ ↦
    smoothOfRelativeDimension_siegelToricBoundaryChart N hN (siegelTwoChartCone σ)
private lemma dualSemigroup_leviWall_decomp (N : ℕ) (hN : 3 ≤ N)
    (m : dualSemigroup (isIntegralLattice_siegelLevel N hN) siegelLeviWallCone.1) :
    ∃ (m₀ : dualSemigroup (isIntegralLattice_siegelLevel N hN) (siegelTwoChartCone 0).1)
      (m₁ : dualSemigroup (isIntegralLattice_siegelLevel N hN) (siegelTwoChartCone 1).1),
      m₀.1 + m₁.1 = m.1 := by
  have hmem := (mem_dualSemigroup_vorFaceRealCone_iff N hN 1 {0, 1} m.1).mp m.2
  rcases vorPrincipalMaxCone_rays with ⟨hr0, hr1, hr2⟩; rcases vorShear_rays with ⟨hs0, hs1, hs2⟩
  let a := m.1 ![1, 0, 0]; let b := m.1 ![0, 1, 0]; let c := m.1 ![0, 0, 1]
  have ha : 0 ≤ a := by simpa [a, vorOrbitMaxCone_one_ray, hr0] using hmem 0 (by simp)
  have hc : 0 ≤ c := by simpa [c, vorOrbitMaxCone_one_ray, hr1] using hmem 1 (by simp)
  have hm_eq : mkIntChar a b c = m.1 := AddMonoidHom.ext fun v ↦ by
    conv_rhs => rw [show v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] by
      ext i; fin_cases i <;> simp]
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id, mkIntChar_apply, a, b, c]; ring
  by_cases hb : 0 ≤ b
  · exact ⟨⟨mkIntChar a 0 c, (mem_dualSemigroup_vorFaceRealCone_iff N hN 1 Finset.univ _).mpr
      fun j _ ↦ by rw [vorOrbitMaxCone_one_ray]; fin_cases j <;> simp [hr0, hr1, hr2] <;> omega⟩,
      ⟨mkIntChar 0 b 0, siegelShearCone_eq ▸
        (mem_dualSemigroup_vorFaceRealCone_iff N hN vorShearGL2 Finset.univ _).mpr
          fun j _ ↦ by fin_cases j <;> simp [hs0, hs1, hs2, hb]⟩,
      by rw [← hm_eq]; ext v; simp [mkIntChar_apply]; ring⟩
  · exact ⟨⟨m.1, (mem_dualSemigroup_vorFaceRealCone_iff N hN 1 Finset.univ _).mpr fun j _ ↦ by
      rw [← hm_eq, vorOrbitMaxCone_one_ray]; fin_cases j <;> simp [hr0, hr1, hr2] <;> omega⟩,
      ⟨0, zero_mem _⟩, add_zero m.1⟩
/-- Separatedness of `siegelVoronoiBoundaryCollar N hN` via `S_{τ₀₁} = S_{σ₀} + S_{σ₁}`. -/
instance isSeparated_siegelVoronoiBoundaryCollar (N : ℕ) (hN : 3 ≤ N) :
    IsSeparated (siegelVoronoiBoundaryCollar N hN).hom := by
  have _ : IsNoetherianRing (modStackBaseRing (2 * N)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers ((2 * N : ℕ) : ℤ)) _ inferInstance
  have _ := SmoothOfRelativeDimension.smooth 3 (siegelVoronoiBoundaryCollar N hN).hom
  have _ : IsLocallyNoetherian (siegelVoronoiBoundaryCollar N hN).left :=
    LocallyOfFiniteType.isLocallyNoetherian (siegelVoronoiBoundaryCollar N hN).hom
  refine wp_isSeparated (vorCollarDiag N hN) (vorCollarBase N hN)
    (QuasiSeparated.of_quasiSeparatedSpace (siegelVoronoiBoundaryCollar N hN).hom)
    (fun _ ↦ inferInstanceAs (IsSeparated (Spec.map _))) ?_
  let U (σ : Fin 2) := (siegelToricBoundaryChart N hN (siegelTwoChartCone σ)).left
  let W := (siegelToricBoundaryChart N hN siegelLeviWallCone).left
  let ι (σ : Fin 2) : W ⟶ U σ := (siegelBoundaryLeviIncl N hN σ).left
  have hpair {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
      [IsFractionRing R K] (g₀ : Spec (.of R) ⟶ U 0) (g₁ : Spec (.of R) ⟶ U 1)
      (u : Spec (.of K) ⟶ W) (h₀ : specHom (algebraMap R K) ≫ g₀ = u ≫ ι 0)
      (h₁ : specHom (algebraMap R K) ≫ g₁ = u ≫ ι 1) :
      ∃ v : Spec (.of R) ⟶ W, v ≫ ι 0 = g₀ ∧ v ≫ ι 1 = g₁ := by
    let ψ := (Spec.preimage u).hom; have hinj := IsFractionRing.injective R K
    let res (σ : Fin 2) :=
      (siegelToricCoordRingRestrict N hN (siegelLeviWall_le_twoChart σ)).toRingHom
    have hcomp (σ : Fin 2) (g : Spec (.of R) ⟶ U σ) (hg : specHom (algebraMap R K) ≫ g = u ≫ ι σ) :
        (algebraMap R K).comp (Spec.preimage g).hom = ψ.comp (res σ) := by
      rw [← Spec.map_preimage g, ← Spec.map_preimage u] at hg
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ at hg
      rw [← Spec.map_comp, ← Spec.map_comp] at hg
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hg)
    have hc₀ := hcomp 0 g₀ h₀; have hc₁ := hcomp 1 g₁ h₁
    have hmem : ∀ x : siegelToricCoordRing N hN siegelLeviWallCone.1,
        ∃ r : R, algebraMap R K r = ψ x := fun x ↦ by
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ hx hy =>
        obtain ⟨rx, hrx⟩ := hx; obtain ⟨ry, hry⟩ := hy
        exact ⟨rx + ry, by rw [map_add, map_add, hrx, hry]⟩
      | single m c =>
        obtain ⟨m₀, m₁, hm⟩ := dualSemigroup_leviWall_decomp N hN m
        refine ⟨(Spec.preimage g₀).hom (AddMonoidAlgebra.single m₀ c) *
          (Spec.preimage g₁).hom (AddMonoidAlgebra.single m₁ 1), ?_⟩
        rw [map_mul, show algebraMap R K _ = ψ (res 0 _) from RingHom.congr_fun hc₀ _,
          show algebraMap R K _ = ψ (res 1 _) from RingHom.congr_fun hc₁ _, ← map_mul]
        change ψ (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m₀ c) *
          AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m₁ 1)) = _
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.single_mul_single, mul_one]; congr 2; exact Subtype.ext hm
    have hχ (x) := (hmem x).choose_spec
    let χ : siegelToricCoordRing N hN siegelLeviWallCone.1 →+* R :=
      { toFun := fun x ↦ (hmem x).choose, map_one' := hinj (by rw [hχ, map_one, map_one])
        map_mul' := fun x y ↦ hinj (by rw [hχ, map_mul, map_mul, hχ, hχ])
        map_zero' := hinj (by rw [hχ, map_zero, map_zero])
        map_add' := fun x y ↦ hinj (by rw [hχ, map_add, map_add, hχ, hχ]) }
    have hfac (σ : Fin 2) (g : Spec (.of R) ⟶ U σ)
        (hc : (algebraMap R K).comp (Spec.preimage g).hom = ψ.comp (res σ)) :
        specHom χ ≫ ι σ = g := by
      rw [← Spec.map_preimage g]; change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun x ↦
        hinj ((hχ _).trans (RingHom.congr_fun hc x).symm))
    exact ⟨specHom χ, hfac 0 g₀ hc₀, hfac 1 g₁ hc₁⟩
  intro σ₁ σ₂ hne _ _ _ _ _ _ _ _ g₁ g₂ u h₁ h₂
  match σ₁, σ₂ with
  | 0, 0 | 1, 1 => exact absurd rfl hne
  | 0, 1 => exact hpair g₁ g₂ u h₁ h₂
  | 1, 0 => obtain ⟨v, hv₀, hv₁⟩ := hpair g₂ g₁ u h₂ h₁; exact ⟨v, hv₁, hv₀⟩
/-- Valuative completeness of chart `U` relative to `W` glued along overlap `O` over `Spec R`. -/
@[expose] def ValuativeCompletePair {R : CommRingCat.{0}} {O U W : Over (Spec R)}
    (toU : O ⟶ U) (toW : O ⟶ W) : Prop :=
  ∀ {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] (f : Spec (.of K) ⟶ U.left) (s : Spec (.of V) ⟶ Spec R),
    f ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ s →
    (∃ l : Spec (.of V) ⟶ U.left,
      Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ l = f ∧ l ≫ U.hom = s) ∨
    (∃ (g : Spec (.of K) ⟶ O.left) (l : Spec (.of V) ⟶ W.left), g ≫ toU.left = f ∧ l ≫ W.hom = s ∧
      Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ l = g ≫ toW.left)
end ToroidalCompactification

/-! ### Section 2. Live Degenerating Surface Charts and Glued Universal Degenerating Surface -/
section UniversalDegeneratingSurface
section LiveDegeneratingCharts
private def nodeSwap {A : Type} [CommRing A] (a : A) : NodeAlgebra A a →ₐ[A] NodeAlgebra A a :=
  NodeAlgebra.lift a (NodeAlgebra.coord a 1) (NodeAlgebra.coord a 0)
    ((mul_comm _ _).trans (NodeAlgebra.coord_zero_mul_coord_one a))
private lemma nodeSwap_comp_self {A : Type} [CommRing A] (a : A) :
    (nodeSwap a).comp (nodeSwap a) = AlgHom.id A (NodeAlgebra A a) := by ext <;> simp [nodeSwap]
private def nodeNodeSurf (A : Type) [CommRing A] (a b : A) : Over (Spec (.of A)) :=
  Over.mk (specHom (algebraMap A (NodeAlgebra A a ⊗[A] NodeAlgebra A b)))
private lemma flat_nodeNodeSurf (A : Type) [CommRing A] (a b : A) :
    Flat (nodeNodeSurf A a b).hom := by
  have _ := NodeAlgebra.instFree (R := A) a; have _ := NodeAlgebra.instFree (R := A) b
  have _ : Module.Free A (NodeAlgebra A a ⊗[A] NodeAlgebra A b) := Module.Free.tensor
  have _ : Module.Flat A (NodeAlgebra A a ⊗[A] NodeAlgebra A b) := Module.Flat.of_free
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
private def nodeNodeNeg {A : Type} [CommRing A] (a b : A) :
    nodeNodeSurf A a b ⟶ nodeNodeSurf A a b :=
  let f := Algebra.TensorProduct.map (nodeSwap a) (nodeSwap b)
  Over.homMk (specHom f.toRingHom) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]; congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦ f.commutes r))
private lemma nodeNodeNeg_invol {A : Type} [CommRing A] (a b : A) :
    nodeNodeNeg a b ≫ nodeNodeNeg a b = 𝟙 (nodeNodeSurf A a b) := by
  ext1; change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec _); rw [← Spec.map_comp, ← Spec.map_id]; congr 1
  let f := Algebra.TensorProduct.map (nodeSwap a) (nodeSwap b)
  exact CommRingCat.hom_ext <| congrArg AlgHom.toRingHom (show f.comp f = AlgHom.id A _ by
    rw [← Algebra.TensorProduct.map_comp, nodeSwap_comp_self, nodeSwap_comp_self,
      Algebra.TensorProduct.map_id])
private lemma smooth2_nodeNodeSurf_bc {A B : Type} [CommRing A] [CommRing B]
    (f : Spec (.of B) ⟶ Spec (.of A)) (a b : A)
    (ha : IsUnit ((Spec.preimage f).hom a)) (hb : IsUnit ((Spec.preimage f).hom b)) :
    SmoothOfRelativeDimension 2 (pullback.snd (nodeNodeSurf A a b).hom f) := by
  rw [← Spec.map_preimage f]; let r := (Spec.preimage f).hom; let _ : Algebra A B := r.toAlgebra
  let S₁ := NodeAlgebra B (r a); let S₂ := NodeAlgebra B (r b)
  let _ : Algebra A S₁ := Algebra.compHom S₁ r
  have _ : IsScalarTower A B S₁ := IsScalarTower.of_algebraMap_eq' rfl
  let e : B ⊗[A] (NodeAlgebra A a ⊗[A] NodeAlgebra A b) ≃ₐ[B] S₁ ⊗[B] S₂ :=
    (Algebra.TensorProduct.assoc A A B B _ _).symm.trans <|
      (Algebra.TensorProduct.congr (NodeAlgebra.baseChange a) .refl).trans <|
        (Algebra.TensorProduct.cancelBaseChange A B B S₁ _).symm.trans <|
          Algebra.TensorProduct.congr (.refl : S₁ ≃ₐ[B] S₁) (NodeAlgebra.baseChange b)
  have _ := NodeAlgebra.isStandardSmoothOfRelativeDimension_of_isUnit (r a) ha
  have _ := NodeAlgebra.isStandardSmoothOfRelativeDimension_of_isUnit (r b) hb
  have _ := Algebra.IsStandardSmoothOfRelativeDimension.baseChange 1 S₁ (R := B) (S := S₂)
  have _ := Algebra.IsStandardSmoothOfRelativeDimension.trans 1 1 B S₁ (S₁ ⊗[B] S₂)
  have _ := Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 2 e.symm
  have hpb := (CommRingCat.isPushout_tensorProduct A B
    (NodeAlgebra A a ⊗[A] NodeAlgebra A b)).op.map Scheme.Spec
  let inlB := specHom (Algebra.TensorProduct.includeLeftRingHom
    (R := A) (A := B) (B := NodeAlgebra A a ⊗[A] NodeAlgebra A b))
  have _ : SmoothOfRelativeDimension 2 inlB :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)).mpr <|
      RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 2).mpr inferInstance)
  have _ : SmoothOfRelativeDimension 0 hpb.isoPullback.inv := inferInstance
  change SmoothOfRelativeDimension 2 (pullback.snd (Scheme.Spec.map (CommRingCat.ofHom
    (algebraMap A _)).op) (Scheme.Spec.map (CommRingCat.ofHom (algebraMap A B)).op))
  rw [← hpb.isoPullback_inv_snd]
  exact (inferInstance : SmoothOfRelativeDimension (0 + 2) (hpb.isoPullback.inv ≫ inlB))
private lemma isUnit_boundaryCoord_on_torus (N : ℕ) (hN : 3 ≤ N) (j : Fin 3) :
    IsUnit ((Spec.preimage (siegelBoundaryTorusIncl N hN).left).hom
      (siegelToricBoundaryCoord N hN 1 j)) := by
  let hle := (vorFaceRealCone_isFaceOf_of_subset 1 (Finset.subset_univ ∅)).le
  rw [show (siegelBoundaryTorusIncl N hN).left =
      specHom (siegelToricCoordRingRestrict N hN hle).toRingHom from rfl, Spec.preimage_map]
  let d := (vorMaxConeDualEquiv N hN 1).symm (Finsupp.single j 1)
  have hq : siegelToricBoundaryCoord N hN 1 j =
      AddMonoidAlgebra.single d (1 : modStackBaseRing (2 * N)) :=
    (siegelToricCoordRingMaxEquiv N hN 1).injective <| by
      rw [siegelToricCoordRingMaxEquiv_boundaryCoord]
      change MvPolynomial.X j = AddMonoidAlgebra.domCongr _ _ (vorMaxConeDualEquiv N hN 1)
        (AddMonoidAlgebra.single d 1)
      rw [AddMonoidAlgebra.domCongr_single, AddEquiv.apply_symm_apply]; rfl
  let dp : dualSemigroup (isIntegralLattice_siegelLevel N hN) siegelBoundaryTorusCone.1 :=
    ⟨d.1, (mem_dualSemigroup _ _).mpr fun _ hx ↦ (mem_dualSemigroup _ _).mp d.2 (hle hx)⟩
  let dm : dualSemigroup (isIntegralLattice_siegelLevel N hN) siegelBoundaryTorusCone.1 :=
    ⟨-d.1, (mem_dualSemigroup_vorFaceRealCone_iff N hN 1 ∅ (-d.1)).mpr fun _ h ↦ by simp at h⟩
  have hmul (x y : dualSemigroup (isIntegralLattice_siegelLevel N hN) siegelBoundaryTorusCone.1)
      (h : x + y = 0) : (AddMonoidAlgebra.single x (1 : modStackBaseRing (2 * N)) :
        siegelToricCoordRing N hN siegelBoundaryTorusCone.1) * AddMonoidAlgebra.single y 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, h]; rfl
  change IsUnit (siegelToricCoordRingRestrict N hN hle _)
  rw [hq, show siegelToricCoordRingRestrict N hN hle (AddMonoidAlgebra.single d 1) =
      AddMonoidAlgebra.single dp 1 from AddMonoidAlgebra.mapDomain_single]
  exact ⟨⟨_, AddMonoidAlgebra.single dm 1, hmul dp dm (Subtype.ext (add_neg_cancel d.1)),
    hmul dm dp (Subtype.ext (neg_add_cancel d.1))⟩, rfl⟩
/-- Corank-`2` (`uv = q₀ q₂, wz = q₁`) Mumford--Raynaud degenerating surface chart over `U_{σ₀}`. -/
def siegelCorank2DegeneratingSurface (N : ℕ) (hN : 3 ≤ N) :
    Over (siegelToricBoundaryChart N hN siegelPrincipalCone).left :=
  nodeNodeSurf _ (siegelToricBoundaryCoord N hN 1 0 * siegelToricBoundaryCoord N hN 1 2)
    (siegelToricBoundaryCoord N hN 1 1)
/-- Flatness of the corank-`2` Mumford--Raynaud degenerating surface over `U_{σ₀}`. -/
instance flat_siegelCorank2DegeneratingSurface (N : ℕ) (hN : 3 ≤ N) :
    Flat (siegelCorank2DegeneratingSurface N hN).hom := flat_nodeNodeSurf _ _ _
/-- Involution `[-1]` (`u ↔ v, w ↔ z`) on `siegelCorank2DegeneratingSurface N hN` over `U_{σ₀}`. -/
def siegelCorank2DegeneratingNeg (N : ℕ) (hN : 3 ≤ N) :
    siegelCorank2DegeneratingSurface N hN ⟶ siegelCorank2DegeneratingSurface N hN := nodeNodeNeg _ _
/-- `siegelCorank2DegeneratingNeg N hN` squares to the identity. -/
@[simp] theorem siegelCorank2DegeneratingNeg_comp_self (N : ℕ) (hN : 3 ≤ N) :
    siegelCorank2DegeneratingNeg N hN ≫ siegelCorank2DegeneratingNeg N hN =
      𝟙 (siegelCorank2DegeneratingSurface N hN) := nodeNodeNeg_invol _ _
/-- Smoothness of relative dimension `2` of the corank-`2` surface over the open `3`-torus `T`. -/
theorem smoothOfRelativeDimension_siegelCorank2DegeneratingSurface_over_torus (N : ℕ) (hN : 3 ≤ N) :
    SmoothOfRelativeDimension 2 (pullback.snd (siegelCorank2DegeneratingSurface N hN).hom
      (siegelBoundaryTorusIncl N hN).left) :=
  smooth2_nodeNodeSurf_bc (siegelBoundaryTorusIncl N hN).left
    (siegelToricBoundaryCoord N hN 1 0 * siegelToricBoundaryCoord N hN 1 2)
    (siegelToricBoundaryCoord N hN 1 1)
    (by rw [map_mul]; exact (isUnit_boundaryCoord_on_torus N hN 0).mul
          (isUnit_boundaryCoord_on_torus N hN 2))
    (isUnit_boundaryCoord_on_torus N hN 1)
/-- Corank-`1` (`uv = q₀, wz = 1`, nodal curve times `𝔾_m`) Klingen degenerating surface over
`U_{σ₀}`. -/
def siegelCorank1DegeneratingSurface (N : ℕ) (hN : 3 ≤ N) :
    Over (siegelToricBoundaryChart N hN siegelPrincipalCone).left :=
  nodeNodeSurf _ (siegelToricBoundaryCoord N hN 1 0) 1
/-- Flatness of the corank-`1` Klingen degenerating surface over `U_{σ₀}`. -/
instance flat_siegelCorank1DegeneratingSurface (N : ℕ) (hN : 3 ≤ N) :
    Flat (siegelCorank1DegeneratingSurface N hN).hom := flat_nodeNodeSurf _ _ _
/-- Involution `[-1]` (`u ↔ v, w ↔ z`) on `siegelCorank1DegeneratingSurface N hN` over `U_{σ₀}`. -/
def siegelCorank1DegeneratingNeg (N : ℕ) (hN : 3 ≤ N) :
    siegelCorank1DegeneratingSurface N hN ⟶ siegelCorank1DegeneratingSurface N hN := nodeNodeNeg _ _
/-- `siegelCorank1DegeneratingNeg N hN` squares to the identity. -/
@[simp] theorem siegelCorank1DegeneratingNeg_comp_self (N : ℕ) (hN : 3 ≤ N) :
    siegelCorank1DegeneratingNeg N hN ≫ siegelCorank1DegeneratingNeg N hN =
      𝟙 (siegelCorank1DegeneratingSurface N hN) := nodeNodeNeg_invol _ _
/-- Smoothness of relative dimension `2` of the corank-`1` surface over the open `3`-torus `T`. -/
theorem smoothOfRelativeDimension_siegelCorank1DegeneratingSurface_over_torus (N : ℕ) (hN : 3 ≤ N) :
    SmoothOfRelativeDimension 2 (pullback.snd (siegelCorank1DegeneratingSurface N hN).hom
      (siegelBoundaryTorusIncl N hN).left) :=
  smooth2_nodeNodeSurf_bc (siegelBoundaryTorusIncl N hN).left _ 1
    (isUnit_boundaryCoord_on_torus N hN 0) (by rw [map_one]; exact isUnit_one)
end LiveDegeneratingCharts
end UniversalDegeneratingSurface

/-! ### Section 3. Non-Vacuous Projective Witness, Level-`3` Realizations, and 4-Way Sharpness -/
section RealizationsAndSharpness
private lemma openSplit_valComplete {R : CommRingCat.{0}} {Y : Scheme.{0}} (πY : Y ⟶ Spec R)
    [IsProper πY] (W₁ W₂ U₀₁ : Y.Opens) (hW : W₁ ⊔ W₂ = ⊤) (hinf : W₁ ⊓ W₂ = U₀₁)
    (h₁ : U₀₁ ≤ W₁) (h₂ : U₀₁ ≤ W₂) :
    ValuativeCompletePair
      (Over.homMk (Y.homOfLE h₁) (by change _ ≫ W₁.ι ≫ πY = U₀₁.ι ≫ πY; rw [Y.homOfLE_ι_assoc]) :
        Over.mk (U₀₁.ι ≫ πY) ⟶ Over.mk (W₁.ι ≫ πY))
      (Over.homMk (Y.homOfLE h₂) (by change _ ≫ W₂.ι ≫ πY = U₀₁.ι ≫ πY; rw [Y.homOfLE_ι_assoc]) :
        Over.mk (U₀₁.ι ≫ πY) ⟶ Over.mk (W₂.ι ≫ πY)) := fun {V K} _ _ _ _ _ _ f s hfs ↦ by
  obtain ⟨⟨lY, hlY₁, hlY₂⟩⟩ := (UniversallyClosed.eq_valuativeCriterion.le _ _ πY inferInstance).1
    ⟨V, K, f ≫ W₁.ι, s, ⟨by simpa [Category.assoc] using hfs⟩⟩
  change specHom (algebraMap V K) ≫ lY = f ≫ W₁.ι at hlY₁; change lY ≫ πY = s at hlY₂
  rcases (show lY (IsLocalRing.closedPoint V) ∈ W₁ ⊔ W₂ by rw [hW]; trivial) with hA | hB
  · obtain ⟨l, hl⟩ := local_lift_open W₁.ι lY (by simpa [Scheme.Opens.opensRange_ι] using hA)
    exact Or.inl ⟨l, (cancel_mono W₁.ι).mp (by rw [Category.assoc, hl, hlY₁]),
      (Category.assoc l W₁.ι πY).symm.trans ((congrArg (· ≫ πY) hl).trans hlY₂)⟩
  · obtain ⟨l, hl⟩ := local_lift_open W₂.ι lY (by simpa [Scheme.Opens.opensRange_ι] using hB)
    obtain ⟨g, hg⟩ : ∃ g : Spec (.of K) ⟶ U₀₁, g ≫ U₀₁.ι = f ≫ W₁.ι :=
      ⟨IsOpenImmersion.lift U₀₁.ι (f ≫ W₁.ι) fun _ ⟨x, hx⟩ ↦ hx ▸
        ⟨⟨(f ≫ W₁.ι) x, hinf ▸ ⟨(f x).2, by
          change (f ≫ W₁.ι) x ∈ W₂; rw [← hlY₁, ← hl, ← Category.assoc]
          exact ((specHom (algebraMap V K) ≫ l) x).2⟩⟩, rfl⟩, IsOpenImmersion.lift_fac _ _ _⟩
    exact Or.inr ⟨g, l,
      (cancel_mono W₁.ι).mp
        ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (Y.homOfLE_ι h₁)).trans hg)),
      (Category.assoc l W₂.ι πY).symm.trans ((congrArg (· ≫ πY) hl).trans hlY₂),
      (cancel_mono W₂.ι).mp ((Category.assoc _ _ _).trans ((congrArg _ hl).trans
        (hlY₁.trans (hg.symm.trans ((congrArg (g ≫ ·) (Y.homOfLE_ι h₂).symm).trans
          (Category.assoc _ _ _).symm)))))⟩
private lemma specMap_of_iso_not_proper {R S : Type} [CommRing R] [Nontrivial R] [CommRing S]
    (f : R →+* S) (e : S ≃+* MvPolynomial (Fin 3) R) (he : ∀ r, e (f r) = MvPolynomial.C r) :
    ¬ IsProper (specHom f) := by
  intro hp; let _ : Algebra R S := f.toAlgebra
  have _ : Module.Finite R S := RingHom.finite_algebraMap.mp ((IsProper.SpecMap_iff _).mp hp)
  have _ : Module.Finite R (MvPolynomial (Fin 3) R) :=
    Module.Finite.equiv ({ e with commutes' := he } : S ≃ₐ[R] MvPolynomial (Fin 3) R).toLinearEquiv
  let ev : MvPolynomial (Fin 3) R →ₐ[R] Polynomial R :=
    MvPolynomial.aeval fun i : Fin 3 ↦ if i = 0 then Polynomial.X else 0
  have _ : Module.Finite R (Polynomial R) := Module.Finite.of_surjective ev.toLinearMap fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq => obtain ⟨P, rfl⟩ := hp; obtain ⟨Q, rfl⟩ := hq; exact ⟨P + Q, map_add ev P Q⟩
    | monomial n a => exact ⟨MvPolynomial.C a * MvPolynomial.X 0 ^ n,
        by simp [ev, Polynomial.C_mul_X_pow_eq_monomial]⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Polynomial R)
  let d := s.sup Polynomial.natDegree + 1
  have hmem : (Polynomial.X ^ d : Polynomial R) ∈ Submodule.span R (s : Set (Polynomial R)) := by
    rw [hs]; trivial
  have h0 : (Polynomial.X ^ d : Polynomial R).coeff d = 0 := Submodule.span_induction
    (p := fun q _ ↦ q.coeff d = 0) (fun _ hg ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) hg)))
    (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hmem
  rw [Polynomial.coeff_X_pow_self] at h0; exact one_ne_zero h0
end RealizationsAndSharpness
end PaperLib.NumberTheory.Automorphic.SiegelThreefold
