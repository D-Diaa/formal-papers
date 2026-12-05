module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.AmplePositivity
public import PaperLib.AlgebraicGeometry.Picard.Ample

import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectionReduction
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProperCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Helpers for Snapper Intersections and the Nakai–Moishezon Step

Provides algebraic geometry helper results for Snapper intersection numbers, ampleness dévissage,
and the inductive step of the Nakai–Moishezon ampleness criterion on projective integral
`k`-varieties.

## Main results

- `AlgebraicGeometry.exists_isAmple_of_isProjectiveOver`: every projective `k`-scheme carries an
  ample invertible sheaf.
- `AlgebraicGeometry.isNefOver_of_isAmple`: every ample invertible sheaf on a proper `k`-scheme is
  nef over `k`.
- `AlgebraicGeometry.isAmple_of_integral_dim_zero`: every invertible sheaf on a `0`-dimensional
  integral proper `k`-variety is ample.
- `AlgebraicGeometry.serre_vanishing_of_forall_integral` and
  `AlgebraicGeometry.isAmple_of_forall_integral`: Serre vanishing and ampleness dévissage from
  positive-dimensional integral closed subschemes.
- `AlgebraicGeometry.snapperIntersection_tensor_npow_sum`: multilinear expansion of
  `snapperIntersection` under tensoring with powers.
- `AlgebraicGeometry.locallyQuasiFinite_of_pos_on_subvarieties`: positivity of top
  self-intersections on positive-dimensional subvarieties implies local quasi-finiteness.
- `AlgebraicGeometry.nakai_moishezon_step`: inductive Nakai–Moishezon ampleness step on a
  projective integral `k`-variety of dimension `d₀ + 1`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Filter
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass
  (FiniteCohomology finiteCohomology_mk cohomologyFinrank cohomologyFinrank_mk)
open scoped Topology

namespace AlgebraicGeometry

section SnapperNakaiHelpers

private lemma subsingleton_cohomology_of_isZero {X : Scheme.{u}} {M : X.Modules} (h : IsZero M)
    (q : ℕ) : Subsingleton (Scheme.Modules.Cohomology M q) :=
  AddCommGrpCat.subsingleton_of_isZero ((Scheme.Modules.cohomologyFunctor X q).map_isZero h)

private lemma isZero_of_forall_stalk_subsingleton {X : Scheme.{u}} (F : X.Modules)
    (h : ∀ x : X, Subsingleton (F.presheaf.stalk x)) : IsZero F := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U s
  change s = 0
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U s 0 fun x hx ↦ ?_
  have _ := h x
  exact Subsingleton.elim _ _

/-- Every projective scheme over a field `k` carries an ample invertible sheaf. -/
theorem exists_isAmple_of_isProjectiveOver (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] :
    ∃ H : InvertibleSheaf X, H.IsAmple := by
  obtain ⟨n, i, _, hi_over⟩ :=
    ProperFiniteness.exists_closedImmersion_projSpace_of_isProjectiveOver (R := k) (X := X)
  let _ : Scheme.Over (ProperFiniteness.projSpace k n) (Spec (.of k)) := inferInstance
  let O1 : InvertibleSheaf (ProperFiniteness.projSpace k n) :=
    ⟨Proj.twistingSheaf (ProperFiniteness.symGraded k n) (1 : ℤ), inferInstance⟩
  have hO1_amp : O1.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff]
    exact TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k (Fin (n + 2) → k) Nat.one_pos
  have hmk : (LineBundleClass.pullback i (LineBundleClass.mk O1)).IsAmple :=
    (InvertibleSheaf.isAmple_iff.mp hO1_amp).pullback_of_isClosedImmersion i
  rw [LineBundleClass.pullback_mk, ← InvertibleSheaf.isAmple_iff] at hmk
  exact ⟨(InvertibleSheaf.pullback i).obj O1, hmk⟩

/-- Every ample invertible sheaf on a proper `k`-scheme is nef over `k`. -/
theorem isNefOver_of_isAmple (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {H : InvertibleSheaf X} (hH : H.IsAmple) : IsNefOver k H := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨r, hr, hvr⟩ := hH.exists_forall_ge_npow_isVeryAmple k
  have hgg : (H.npow r).IsGloballyGenerated := (hvr r le_rfl).isGloballyGenerated
  exact (isNefOver_of_isGloballyGenerated k hgg).of_npow hr

/-- On an integral proper `k`-variety of dimension `0`, every invertible sheaf is ample. -/
theorem isAmple_of_integral_dim_zero (k : Type u) [Field k] {W : Scheme.{u}}
    [W.Over (Spec (.of k))] [IsIntegral W] [IsProper (W ↘ Spec (.of k))]
    (hdim : W.varietyDim k = 0) (L : InvertibleSheaf W) : L.IsAmple := by
  have _ : IsNoetherian W := isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : NoetherianSpace W := inferInstance
  have hkrull : topologicalKrullDim W ≤ (0 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]; rfl
  let W_top : IrreducibleCloseds W :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ W, isClosed_univ⟩
  have hSub : Subsingleton W := by
    refine ⟨fun a b ↦ ?_⟩
    by_contra hab
    rcases ne_or_eq a (genericPoint W) with ha | rfl
    · have ha_ne : closure ({a} : Set W) ≠ Set.univ := fun heq ↦ ha (by
        have hspec : IsGenericPoint a (Set.univ : Set W) := by
          rw [isGenericPoint_def]; exact heq
        exact hspec.eq (genericPoint_spec W))
      have hC1 : (⟨closure {a}, isIrreducible_singleton.closure, isClosed_closure⟩ :
          IrreducibleCloseds W) < W_top := lt_of_le_of_ne (fun _ _ ↦ trivial) fun heq ↦
        ha_ne (congrArg (fun C : IrreducibleCloseds W ↦ (C : Set W)) heq)
      have : (0 : WithBot ℕ∞) < topologicalKrullDim W := Order.krullDim_pos_iff.mpr
        ⟨⟨closure {a}, isIrreducible_singleton.closure, isClosed_closure⟩, W_top, hC1⟩
      exact not_lt_of_ge hkrull this
    · have hb_ne : closure ({b} : Set W) ≠ Set.univ := fun heq ↦ hab (by
        have hspec : IsGenericPoint b (Set.univ : Set W) := by
          rw [isGenericPoint_def]; exact heq
        exact (hspec.eq (genericPoint_spec W)).symm)
      have hC1 : (⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩ :
          IrreducibleCloseds W) < W_top := lt_of_le_of_ne (fun _ _ ↦ trivial) fun heq ↦
        hb_ne (congrArg (fun C : IrreducibleCloseds W ↦ (C : Set W)) heq)
      have : (0 : WithBot ℕ∞) < topologicalKrullDim W := Order.krullDim_pos_iff.mpr
        ⟨⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩, W_top, hC1⟩
      exact not_lt_of_ge hkrull this
  let w₀ : W := genericPoint W
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w₀) isOpen_univ
  have hUtop : U = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim z w₀ ▸ hwU
  have _ : IsAffine (⊤ : W.Opens).toScheme := hUtop ▸ hU
  have _ : IsAffine W := IsAffine.of_isIso W.topIso.inv
  obtain ⟨V, t, hwV⟩ := Scheme.Modules.exists_mem_trivialization L.obj w₀
  have hV_top : V = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim z w₀ ▸ hwV
  subst hV_top
  have _ : IsIso (⊤ : W.Opens).ι := inferInstanceAs (IsIso W.topIso.hom)
  have htrivV : LineBundleClass.pullback (⊤ : W.Opens).ι (LineBundleClass.mk L) = 1 := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (⊤ : W.Opens).ι).app L.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t).symm⟩
  have hmk : LineBundleClass.mk L = 1 := by
    have hinv := congrArg (LineBundleClass.pullback (inv (⊤ : W.Opens).ι)) htrivV
    rw [LineBundleClass.pullback_comp, IsIso.inv_hom_id, LineBundleClass.pullback_id,
      LineBundleClass.pullback_one] at hinv
    exact hinv
  rw [InvertibleSheaf.isAmple_iff, hmk]
  exact LineBundleClass.isAmple_one

private lemma topologicalKrullDim_subscheme_le_of_isEffectiveCartier {X : Scheme.{u}}
    [IsLocallyNoetherian X] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    {d : ℕ} (hdim : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) := by
  by_cases hne : Nonempty I.subscheme
  · have hadd := hI.topologicalKrullDim_subscheme_add_one_le.trans hdim
    cases hK : topologicalKrullDim I.subscheme using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe m =>
      cases m using ENat.recTopCoe with
      | top =>
        rw [hK] at hadd
        have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
        rw [htop] at hadd
        exact absurd (top_le_iff.mp (WithBot.coe_le_coe.mp hadd)) (ENat.natCast_ne_top (d + 1))
      | coe k =>
        rw [hK, ← WithBot.coe_one, ← WithBot.coe_add, Nat.cast_add, Nat.cast_one] at hadd
        have hle : k + 1 ≤ d + 1 := by exact_mod_cast hadd
        exact_mod_cast (show k ≤ d by omega)
  · have hbot : topologicalKrullDim I.subscheme = ⊥ :=
      Order.krullDim_eq_bot_iff.mpr ⟨fun C ↦ hne ⟨C.isIrreducible.nonempty.some⟩⟩
    rw [hbot]
    exact bot_le

private lemma pushforward_twist_subsingleton (k : Type u) [Field k] {Y Z_red : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Scheme.Over Z_red (Spec (.of k))] (iZ : Z_red ⟶ Y)
    [IsClosedImmersion iZ] [iZ.IsOver (Spec (.of k))]
    (L : InvertibleSheaf Y) (m q : ℕ) (M : Z_red.Modules)
    (hsub : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward iZ).obj M ⊗ (L.npow m).obj) q)) :
    Subsingleton (Scheme.Modules.Cohomology
      ((((InvertibleSheaf.pullback iZ).obj L).npow m).obj ⊗ M) q) := by
  let Lm := L.npow m
  let L'm := ((InvertibleSheaf.pullback iZ).obj L).npow m
  let E : FiniteLocallyFreeSheaf Y := (InvertibleSheaf.toFiniteLocallyFree Y).obj Lm
  have hobj : ((FiniteLocallyFreeSheaf.pullback iZ).obj E).obj ≅ L'm.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iZ E) ≪≫
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z_red).ι.mapIso
        (pullbackPowIso iZ L m)
  let eM : (Scheme.Modules.pushforward iZ).obj M ⊗ Lm.obj ≅
      (Scheme.Modules.pushforward iZ).obj (L'm.obj ⊗ M) :=
    β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iZ E).app M ≪≫
      (Scheme.Modules.pushforward iZ).mapIso (whiskerRightIso hobj M)
  have eiso : Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward iZ).obj M ⊗ Lm.obj) q ≃ₗ[k]
      Scheme.Modules.Cohomology (L'm.obj ⊗ M) q :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eM q).trans
      (iZ.cohomologyPushforwardBaseLinearEquiv k _ q)
  exact eiso.surjective.subsingleton

private lemma pushforward_pullback_twist_subsingleton (k : Type u) [Field k] {Y Z_red : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Scheme.Over Z_red (Spec (.of k))] (iZ : Z_red ⟶ Y)
    [IsClosedImmersion iZ] [iZ.IsOver (Spec (.of k))]
    (L : InvertibleSheaf Y) (m q : ℕ) (M : Z_red.Modules)
    (hsub : Subsingleton (Scheme.Modules.Cohomology
      (M ⊗ (((InvertibleSheaf.pullback iZ).obj L).npow m).obj) q)) :
    Subsingleton (Scheme.Modules.Cohomology
      ((L.npow m).obj ⊗ (Scheme.Modules.pushforward iZ).obj M) q) := by
  let Lm := L.npow m
  let L'm := ((InvertibleSheaf.pullback iZ).obj L).npow m
  let E : FiniteLocallyFreeSheaf Y := (InvertibleSheaf.toFiniteLocallyFree Y).obj Lm
  have hobj : ((FiniteLocallyFreeSheaf.pullback iZ).obj E).obj ≅ L'm.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iZ E) ≪≫
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z_red).ι.mapIso
        (pullbackPowIso iZ L m)
  let e3 : Lm.obj ⊗ (Scheme.Modules.pushforward iZ).obj M ≅
      (Scheme.Modules.pushforward iZ).obj (M ⊗ L'm.obj) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso iZ E).app M ≪≫
      (Scheme.Modules.pushforward iZ).mapIso (whiskerRightIso hobj M ≪≫ β_ _ _)
  have eiso :
      Scheme.Modules.Cohomology (Lm.obj ⊗ (Scheme.Modules.pushforward iZ).obj M) q ≃ₗ[k]
        Scheme.Modules.Cohomology (M ⊗ L'm.obj) q :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e3 q).trans
      (iZ.cohomologyPushforwardBaseLinearEquiv k _ q)
  exact eiso.symm.surjective.subsingleton

/-- Serre vanishing dévissage: on a projective `k`-scheme `Y` of `topologicalKrullDim Y ≤ n`,
if `L|_W` is ample on every integral closed subscheme `W ↪ Y` with `1 ≤ W.varietyDim k`, then
`L` satisfies Serre vanishing for every coherent `𝒪_Y`-module `F`. -/
theorem serre_vanishing_of_forall_integral (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] {n : ℕ}
    (hn : topologicalKrullDim Y ≤ (n : WithBot ℕ∞)) (L : InvertibleSheaf Y)
    (hW_amp : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      (ι : W ⟶ Y) [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))],
      W.varietyDim k ≤ n → 1 ≤ W.varietyDim k →
      ((InvertibleSheaf.pullback ι).obj L).IsAmple) :
    ∀ (F : Y.Modules) [F.IsCoherent], ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ,
      0 < q → Subsingleton (Scheme.Modules.Cohomology (F ⊗ (L.npow m).obj) q) := by
  have _ : IsProper (Y ↘ Spec (.of k)) := inferInstance
  have _ : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have _ : NoetherianSpace Y := inferInstance
  suffices hsupp : ∀ (Z : Closeds Y) (F : Y.Modules) [F.IsCoherent], IsSupportedOn F Z →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
        Subsingleton (Scheme.Modules.Cohomology (F ⊗ (L.npow m).obj) q) by
    intro F _
    exact hsupp ⊤ F (isSupportedOn_top F)
  intro Z
  refine WellFoundedLT.induction
    (motive := fun Z : Closeds Y ↦ ∀ (F : Y.Modules) [F.IsCoherent], IsSupportedOn F Z →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
        Subsingleton (Scheme.Modules.Cohomology (F ⊗ (L.npow m).obj) q))
    Z (fun Z ih F _ hF ↦ ?_)
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  let Z_red := (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
  let _ : Z_red.Over (Spec (.of k)) := ⟨iZ ≫ (Y ↘ Spec (.of k))⟩
  have _ : iZ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsLocallyNoetherian Z_red := LocallyOfFiniteType.isLocallyNoetherian iZ
  have _ : IsProper (Z_red ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (iZ ≫ (Y ↘ Spec (.of k))))
  have _ : IsNoetherian Z_red := isNoetherian_of_finiteType (Z_red ↘ Spec (.of k))
  have _ : NoetherianSpace Z_red := inferInstance
  have hiZ_mem (z : Z_red) : iZ z ∈ (Z : Set Y) := by
    rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  suffices hred : ∀ (G : Z_red.Modules) [G.IsCoherent],
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
        Subsingleton (Scheme.Modules.Cohomology
          (G ⊗ (((InvertibleSheaf.pullback iZ).obj L).npow m).obj) q) by
    obtain ⟨N, hN⟩ := exists_iterUnitKer_isZero_of_isSupportedOn F Z hF
    have hback : ∀ d : ℕ, d ≤ N →
        ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
          Subsingleton (Scheme.Modules.Cohomology
            (iterUnitKer iZ F (N - d) ⊗ (L.npow m).obj) q) := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨0, fun m _ q _ ↦ ?_⟩
        rw [Nat.sub_zero]
        have hz : IsZero (iterUnitKer iZ F N ⊗ (L.npow m).obj) :=
          (tensorRight (L.npow m).obj).map_isZero hN
        exact subsingleton_cohomology_of_isZero hz q
      | succ d ihd =>
        intro hd
        have hstep : N - (d + 1) + 1 = N - d := by omega
        have _ : (iterUnitKer iZ F (N - (d + 1))).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (d + 1))
        have _ : ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1)))).IsCoherent :=
          Scheme.Modules.instIsCoherentPullbackObj iZ _
        obtain ⟨m₁, hm₁⟩ := ihd (by omega)
        obtain ⟨m₂, hm₂⟩ :=
          hred ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))
        refine ⟨max m₁ m₂, fun m hm q hq ↦ ?_⟩
        let Lm := L.npow m
        let E_flf : FiniteLocallyFreeSheaf Y := (InvertibleSheaf.toFiniteLocallyFree Y).obj Lm
        have _ : Lm.obj.IsLocallyFree := E_flf.property.1
        have _ : Lm.obj.IsFinitePresentation := E_flf.property.2
        have hSL := Scheme.Modules.shortExact_map_tensorLeft Lm.obj
          (shortExact_iterUnitKer iZ F (N - (d + 1)))
        have h1 : Subsingleton (Scheme.Modules.Cohomology
            (Lm.obj ⊗ kernel ((Scheme.Modules.pullbackPushforwardAdjunction iZ).unit.app
              (iterUnitKer iZ F (N - (d + 1))))) q) := by
          have hsub := hm₁ m ((le_max_left _ _).trans hm) q hq
          rw [← hstep] at hsub
          let e1 : Lm.obj ⊗ kernel ((Scheme.Modules.pullbackPushforwardAdjunction iZ).unit.app
                (iterUnitKer iZ F (N - (d + 1)))) ≅
              iterUnitKer iZ F (N - (d + 1) + 1) ⊗ Lm.obj := β_ _ _
          exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e1 q).symm.surjective.subsingleton
        have h3 := pushforward_pullback_twist_subsingleton k iZ L m q
          ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))
          (hm₂ m ((le_max_right _ _).trans hm) q hq)
        have h2 := Scheme.Modules.subsingleton_cohomology_X₂ hSL q h1 h3
        have _ : Subsingleton (Scheme.Modules.Cohomology
            (Lm.obj ⊗ iterUnitKer iZ F (N - (d + 1))) q) := h2
        let e2 : iterUnitKer iZ F (N - (d + 1)) ⊗ Lm.obj ≅
            Lm.obj ⊗ iterUnitKer iZ F (N - (d + 1)) := β_ _ _
        exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e2 q).symm.surjective.subsingleton
    obtain ⟨m₀, hm₀⟩ := hback N le_rfl
    rw [Nat.sub_self, iterUnitKer_zero] at hm₀
    exact ⟨m₀, hm₀⟩
  intro G _
  by_cases hZne : (Z : Set Y).Nonempty
  · by_cases hZirr : IsIrreducible (Z : Set Y)
    · have _ : IsIntegral Z_red :=
        Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZirr
      have hdim_le : topologicalKrullDim Z_red ≤ (n : WithBot ℕ∞) :=
        iZ.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hn
      have hdim_le_n : Z_red.varietyDim k ≤ n := by
        have h1 : (Z_red.varietyDim k : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
          rw [← Scheme.topologicalKrullDim_eq_varietyDim k]; exact hdim_le
        exact_mod_cast h1
      have hL_amp : ((InvertibleSheaf.pullback iZ).obj L).IsAmple := by
        rcases Nat.eq_zero_or_pos (Z_red.varietyDim k) with h0 | hpos
        · exact isAmple_of_integral_dim_zero k h0 _
        · exact hW_amp Z_red iZ hdim_le_n hpos
      exact serre_vanishing_projective k hL_amp G
    · have hnotpre : ¬ IsPreirreducible (Z : Set Y) := fun hp ↦ hZirr ⟨hZne, hp⟩
      unfold IsPreirreducible at hnotpre
      push Not at hnotpre
      obtain ⟨u, v, hu, hv, hZu, hZv, huv⟩ := hnotpre
      let Z₁ : Closeds Y := ⟨(Z : Set Y) \ u, Z.isClosed.sdiff hu⟩
      let Z₂ : Closeds Y := ⟨(Z : Set Y) \ v, Z.isClosed.sdiff hv⟩
      have hZ₁_lt : Z₁ < Z := lt_of_le_of_ne Set.sdiff_subset fun heq ↦ by
        obtain ⟨x, hxZ, hxu⟩ := hZu
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₁ : Set Y))).2 hxu
      have hZ₂_lt : Z₂ < Z := lt_of_le_of_ne Set.sdiff_subset fun heq ↦ by
        obtain ⟨x, hxZ, hxv⟩ := hZv
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₂ : Set Y))).2 hxv
      let W₁ : Closeds Z_red :=
        ⟨iZ ⁻¹' (Z₁ : Set Y), Z₁.isClosed.preimage iZ.continuous⟩
      let W₂ : Closeds Z_red :=
        ⟨iZ ⁻¹' (Z₂ : Set Y), Z₂.isClosed.preimage iZ.continuous⟩
      have hW_union : W₁ ⊔ W₂ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        have hzZ : iZ z ∈ (Z : Set Y) := hiZ_mem z
        by_cases hzu : iZ z ∈ u
        · right; refine ⟨hzZ, fun hzv ↦ ?_⟩
          exact Set.notMem_empty (iZ z) (huv ▸ ⟨hzZ, hzu, hzv⟩)
        · left; exact ⟨hzZ, hzu⟩
      let i₁ := (Scheme.IdealSheafData.vanishingIdeal W₁).subschemeι
      let η₁ := (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app G
      have _ : Epi η₁ := epi_unit_app_of_isClosedImmersion i₁ G
      have hS₁ : (ShortComplex.mk (kernel.ι η₁) η₁ (kernel.condition η₁)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel η₁) inferInstance inferInstance
      have _ : IsLocallyNoetherian (Scheme.IdealSheafData.vanishingIdeal W₁).subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian i₁
      have _ : ((Scheme.Modules.pullback i₁).obj G).IsCoherent :=
        Scheme.Modules.instIsCoherentPullbackObj i₁ G
      have _ : ((Scheme.Modules.pushforward i₁).obj
          ((Scheme.Modules.pullback i₁).obj G)).IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite i₁ _
      have _ : ((𝟭 Z_red.Modules).obj G).IsCoherent := ‹_›
      have _ :
          ((Scheme.Modules.pullback i₁ ⋙ Scheme.Modules.pushforward i₁).obj G).IsCoherent :=
        ‹_›
      have _ : (kernel η₁).IsCoherent := Scheme.Modules.instIsCoherentKernel η₁
      have _ : ((Scheme.Modules.pushforward iZ).obj (kernel η₁)).IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
      have _ : ((Scheme.Modules.pushforward iZ).obj ((Scheme.Modules.pushforward i₁).obj
          ((Scheme.Modules.pullback i₁).obj G))).IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
      have hK_W₂ : IsSupportedOn (kernel η₁) W₂ :=
        isSupportedOn_kernel_unit_of_union hW_union G
      have hK_Z₂ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) Z₂ :=
        isSupportedOn_pushforward_of_isSupportedOn iZ hK_W₂ (Set.image_preimage_subset _ _)
      have hQ_W₁ : IsSupportedOn
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G)) W₁ :=
        isSupportedOn_pushforward_of_isClosedImmersion i₁ _ W₁ (by
          rw [Scheme.IdealSheafData.range_subschemeι,
            Scheme.IdealSheafData.coe_support_vanishingIdeal])
      have hQ_Z₁ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))) Z₁ :=
        isSupportedOn_pushforward_of_isSupportedOn iZ hQ_W₁ (Set.image_preimage_subset _ _)
      obtain ⟨mK, hmK⟩ :=
        ih Z₂ hZ₂_lt ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) hK_Z₂
      obtain ⟨mQ, hmQ⟩ := ih Z₁ hZ₁_lt ((Scheme.Modules.pushforward iZ).obj
        ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))) hQ_Z₁
      refine ⟨max mK mQ, fun m hm q hq ↦ ?_⟩
      let L'm := ((InvertibleSheaf.pullback iZ).obj L).npow m
      let E'_flf : FiniteLocallyFreeSheaf Z_red :=
        (InvertibleSheaf.toFiniteLocallyFree Z_red).obj L'm
      have _ : L'm.obj.IsLocallyFree := E'_flf.property.1
      have _ : L'm.obj.IsFinitePresentation := E'_flf.property.2
      have hSL := Scheme.Modules.shortExact_map_tensorLeft L'm.obj hS₁
      have h1 := pushforward_twist_subsingleton k iZ L m q (kernel η₁)
        (hmK m ((le_max_left _ _).trans hm) q hq)
      have h3 := pushforward_twist_subsingleton k iZ L m q
        ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))
        (hmQ m ((le_max_right _ _).trans hm) q hq)
      have h2 := Scheme.Modules.subsingleton_cohomology_X₂ hSL q h1 h3
      have _ : Subsingleton (Scheme.Modules.Cohomology (L'm.obj ⊗ G) q) := h2
      let eG : G ⊗ L'm.obj ≅ L'm.obj ⊗ G := β_ _ _
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eG q).symm.surjective.subsingleton
  · refine ⟨0, fun m _ q _ ↦ ?_⟩
    have hZ_emp : IsEmpty Z_red := ⟨fun z ↦ hZne ⟨iZ z, hiZ_mem z⟩⟩
    have hZ0 : IsZero (G ⊗ (((InvertibleSheaf.pullback iZ).obj L).npow m).obj) :=
      isZero_of_forall_stalk_subsingleton _ fun z ↦ hZ_emp.elim z
    exact subsingleton_cohomology_of_isZero hZ0 q

theorem isAmple_of_forall_integral (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] {n : ℕ}
    (hn : topologicalKrullDim Y ≤ (n : WithBot ℕ∞)) (L : InvertibleSheaf Y)
    (hW_amp : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      (ι : W ⟶ Y) [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))],
      W.varietyDim k ≤ n → 1 ≤ W.varietyDim k →
      ((InvertibleSheaf.pullback ι).obj L).IsAmple) :
    L.IsAmple := by
  have _ : IsProper (Y ↘ Spec (.of k)) := inferInstance
  refine isAmple_of_serre_vanishing k fun F _ ↦ ?_
  obtain ⟨m₀, hm₀⟩ := serre_vanishing_of_forall_integral k hn L hW_amp F
  exact ⟨m₀, fun m hm ↦ hm₀ m hm 1 Nat.one_pos⟩

/-- Multilinear polynomial expansion for `(Ls j)^{⊗ p} ⊗ Ms j`. -/
lemma snapperIntersection_tensor_npow_sum (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] {d : ℕ}
    (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (Ls Ms : Fin d → InvertibleSheaf X) (p : ℕ) (T : Finset (Fin d)) :
    snapperIntersection k d
        (fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j) =
      ∑ S ∈ T.powerset, (p : ℤ) ^ S.card *
        snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else Ms j) := by
  induction T using Finset.induction generalizing Ms with
  | empty => simp
  | @insert a T ha ih =>
    have hupd :
        (fun j ↦ if j ∈ insert a T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j) =
          Function.update
            (fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j) a
            (((Ls a).npow p).tensorProduct (Ms a)) := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp only [Finset.mem_insert_self, ↓reduceIte, Function.update_self]
      · simp [hj]
    rw [hupd, snapperIntersection_update_tensorProduct k hd]
    let Ms' : Fin d → InvertibleSheaf X := Function.update Ms a (Ls a)
    have hleft :
        snapperIntersection k d (Function.update
          (fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j) a
          ((Ls a).npow p)) =
          (p : ℤ) * ∑ S ∈ T.powerset, (p : ℤ) ^ S.card *
            snapperIntersection k d (fun j ↦ if j ∈ insert a S then Ls j else Ms j) := by
      rw [snapperIntersection_update_npow k hd]
      congr 1
      have heq1 :
          Function.update
              (fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j) a (Ls a) =
            fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms' j) else Ms' j := by
        ext j
        by_cases hj : j = a
        · subst hj; simp [ha, Ms']
        · simp [hj, Ms']
      rw [heq1, ih Ms']
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      congr 1
      refine congrArg (snapperIntersection k d) (funext fun j ↦ ?_)
      by_cases hj : j = a
      · subst hj; simp [Ms']
      · simp [hj, Ms']
    have hright :
        snapperIntersection k d (Function.update
          (fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j) a (Ms a)) =
          ∑ S ∈ T.powerset, (p : ℤ) ^ S.card *
            snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else Ms j) := by
      have heq2 :
          Function.update
              (fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j) a (Ms a) =
            fun j ↦ if j ∈ T then ((Ls j).npow p).tensorProduct (Ms j) else Ms j := by
        ext j
        by_cases hj : j = a
        · subst hj; simp [ha]
        · simp [hj]
      rw [heq2, ih Ms]
    rw [hleft, hright, Finset.mul_sum, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have h1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
        have h2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
        exact Finset.ext fun x ↦ by
          by_cases hx : x = a
          · subst hx; simp [h1, h2]
          · simpa [hx] using Finset.ext_iff.mp heq x), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hna : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hna, pow_succ', mul_assoc]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      obtain ⟨S', -, rfl⟩ := hS2
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

/-- Tensoring a globally generated sheaf `(L ⊗ H^m)` via Serre vanishing on projective `X`. -/
lemma exists_tensor_npow_isVeryAmple (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (L H : InvertibleSheaf X) (hH : H.IsAmple) :
    ∃ m : ℕ, 0 < m ∧ (H.npow m).IsVeryAmple k ∧
      (L.tensorProduct (H.npow m)).IsVeryAmple k := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨r₁, -, hr₁⟩ := hH.exists_forall_ge_npow_isVeryAmple k
  have hH_cls : (LineBundleClass.mk H).IsAmple := InvertibleSheaf.isAmple_iff.mp hH
  obtain ⟨r₂, -, hr₂⟩ := hH_cls.exists_forall_ge_isGloballyGenerated L
  let m := max r₁ (r₂ + r₁) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge1 : r₁ ≤ m := (le_max_left _ _).trans (Nat.le_succ _)
  have hHm_va : (H.npow m).IsVeryAmple k := hr₁ m hm_ge1
  let d := m - r₁
  have hd_ge : r₂ ≤ d := by omega
  obtain ⟨G, hG⟩ := LineBundleClass.mk_surjective
    (LineBundleClass.mk H ^ d * LineBundleClass.mk L)
  have hG_gg : G.IsGloballyGenerated := (hr₂ d hd_ge G hG).1
  have hL_va : ((H.npow r₁).tensorProduct G).IsVeryAmple k :=
    (hr₁ r₁ le_rfl).tensorProduct_of_isGloballyGenerated hG_gg
  have hmk : LineBundleClass.mk (L.tensorProduct (H.npow m)) =
      LineBundleClass.mk ((H.npow r₁).tensorProduct G) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct, hG,
      InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow]
    have hm_eq : r₁ + d = m := by omega
    rw [mul_comm (LineBundleClass.mk L), ← mul_assoc, ← pow_add, hm_eq]
  refine ⟨m, hm_pos, hHm_va, ?_⟩
  rw [← LineBundleClass.isVeryAmple_mk_iff (R := k), hmk,
    LineBundleClass.isVeryAmple_mk_iff (R := k)]
  exact hL_va

/-- A morphism from an integral proper variety to `ℙ^ℓ` whose pullback of `𝒪(1)` has positive
top self-intersection on every positive-dimensional integral closed subvariety is locally
quasi-finite. -/
lemma locallyQuasiFinite_of_pos_on_subvarieties (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {n ℓ : ℕ} (hn : 0 < n) (L : InvertibleSheaf X)
    (f : X ⟶ projectiveSpace k ℓ) [f.IsOver (Spec (.of k))]
    (hpb : LineBundleClass.mk (L.npow n) =
      LineBundleClass.pullback f (LineBundleClass.mk (projectiveSpaceTwistingOne k ℓ)))
    (hpos : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      (ι : W ⟶ X) [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))],
      1 ≤ W.varietyDim k →
      0 < snapperIntersection k (W.varietyDim k) (fun _ ↦ (InvertibleSheaf.pullback ι).obj L)) :
    LocallyQuasiFinite f := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have _ : IsSeparated (projectiveSpace k ℓ ↘ Spec (.of k)) := inferInstance
  have _ : IsProper f := MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated)
    f (projectiveSpace k ℓ ↘ Spec (.of k)) inferInstance (by
      rw [HomIsOver.comp_over (f := f) (S := Spec (.of k))]; infer_instance)
  have _ : LocallyOfFiniteType f := inferInstance
  rw [locallyQuasiFinite_iff_finite_preimage_singleton]
  intro y
  by_contra hinf
  let Fy := f.fiber y
  have hFy_inf : Infinite Fy :=
    (f.fiberHomeo y).toEquiv.infinite_iff.mpr (Set.infinite_coe_iff.mpr hinf)
  have _ : QuasiCompact (f.fiberToSpecResidueField y) := inferInstance
  have _ : CompactSpace Fy :=
    QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField y)
  have _ : NoetherianSpace Fy := by
    rw [noetherianSpace_iff_isCompact]
    intro s
    rw [← (f.fiberHomeo y).isCompact_image]
    exact NoetherianSpace.isCompact _
  have hFy_dim : (0 : WithBot ℕ∞) < topologicalKrullDim Fy := by
    by_contra hle
    push Not at hle
    have hfin_comp := NoetherianSpace.finite_irreducibleComponents (α := Fy)
    have hcomp_sub : ∀ C ∈ irreducibleComponents Fy, Set.Subsingleton C := by
      intro C hC
      have hC_cl : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
      have hC_irr : IsIrreducible C := hC.1
      let C_ir : IrreducibleCloseds Fy := ⟨C, hC_irr, hC_cl⟩
      obtain ⟨x₀, hx₀_gen⟩ := QuasiSober.sober hC_irr hC_cl
      intro a ha b hb
      have hpt_eq : ∀ z ∈ C, z = x₀ := fun z hz ↦ by
        by_contra hne
        have hz_ne : closure ({z} : Set Fy) ≠ C := fun heq ↦ hne (by
          have hspec : IsGenericPoint z C := by
            rw [isGenericPoint_def]; exact heq
          exact hspec.eq hx₀_gen)
        have hlt : (⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩ :
            IrreducibleCloseds Fy) < C_ir :=
          lt_of_le_of_ne (hC_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz))
            fun heq ↦ hz_ne (congrArg (fun S : IrreducibleCloseds Fy ↦ (S : Set Fy)) heq)
        have hpos_d : (0 : WithBot ℕ∞) < topologicalKrullDim Fy := Order.krullDim_pos_iff.mpr
          ⟨⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩, C_ir, hlt⟩
        exact absurd hpos_d (not_lt.mpr hle)
      exact (hpt_eq a ha).trans (hpt_eq b hb).symm
    have hcov : (Set.univ : Set Fy) = ⋃ C ∈ irreducibleComponents Fy, C := by
      rw [← Set.sUnion_eq_biUnion]
      exact (sUnion_irreducibleComponents).symm
    have huniv_fin : (Set.univ : Set Fy).Finite := by
      rw [hcov]
      exact hfin_comp.biUnion fun C hC ↦ (hcomp_sub C hC).finite
    exact absurd (Set.finite_univ_iff.mp huniv_fin) (not_finite_iff_infinite.mpr hFy_inf)
  obtain ⟨Z₁, Z₀, hZ_lt⟩ := Order.krullDim_pos_iff.mp hFy_dim
  obtain ⟨η₁, hη₁_gen⟩ := QuasiSober.sober Z₁.isIrreducible Z₁.isClosed
  obtain ⟨η₀, hη₀_gen⟩ := QuasiSober.sober Z₀.isIrreducible Z₀.isClosed
  have hη_ne : η₁ ≠ η₀ := fun heq ↦ hZ_lt.ne (by
    apply IrreducibleCloseds.ext
    rw [← isGenericPoint_def.mp hη₀_gen, ← isGenericPoint_def.mp hη₁_gen, heq])
  have hη₁_mem : η₁ ∈ Z₀.carrier := hZ_lt.le hη₁_gen.mem
  let p₁ : Fy ⟶ X := f.fiberι y
  have hp₁_inj : Function.Injective p₁ := by
    let e := f.fiberHomeo y
    intro a b hab
    exact e.injective (Subtype.ext hab)
  let x₀ := p₁ η₀
  let x₁ := p₁ η₁
  have hx_ne : x₁ ≠ x₀ := fun heq ↦ hη_ne (hp₁_inj heq)
  have hx₁_cl : x₁ ∈ closure ({x₀} : Set X) := by
    change η₁ ∈ (Z₀ : Set Fy) at hη₁_mem
    rw [← isGenericPoint_def.mp hη₀_gen] at hη₁_mem
    exact closure_mono (by rw [Set.image_singleton])
      (image_closure_subset_closure_image p₁.continuous ⟨η₁, hη₁_mem, rfl⟩)
  have hfx₀ : f x₀ = y := (f.fiberHomeo y η₀).2
  have hfx₁ : f x₁ = y := (f.fiberHomeo y η₁).2
  let IW := Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₀}, isClosed_closure⟩
  let W := IW.subscheme
  let iW := IW.subschemeι
  have _ : IsIntegral W :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal isIrreducible_singleton.closure
  let _ : W.Over (Spec (.of k)) := ⟨iW ≫ (X ↘ Spec (.of k))⟩
  have _ : iW.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsProper (W ↘ Spec (.of k)) := inferInstanceAs (IsProper (iW ≫ (X ↘ Spec (.of k))))
  have _ : LocallyOfFiniteType (W ↘ Spec (.of k)) := inferInstance
  let IV := Scheme.IdealSheafData.vanishingIdeal ⟨closure {y}, isClosed_closure⟩
  let V := IV.subscheme
  let iV := IV.subschemeι
  have _ : IsIntegral V :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal isIrreducible_singleton.closure
  let _ : V.Over (Spec (.of k)) := ⟨iV ≫ (projectiveSpace k ℓ ↘ Spec (.of k))⟩
  have _ : iV.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsProper (V ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (iV ≫ (projectiveSpace k ℓ ↘ Spec (.of k))))
  have _ : LocallyOfFiniteType (V ↘ Spec (.of k)) := inferInstance
  have hiW_range : Set.range iW = closure ({x₀} : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hiV_range : Set.range iV = closure ({y} : Set (projectiveSpace k ℓ)) := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hiW_gen : iW (genericPoint W) = x₀ := by
    obtain ⟨w₀, hw₀⟩ : x₀ ∈ Set.range iW :=
      hiW_range ▸ subset_closure (Set.mem_singleton x₀)
    have hsp : IsGenericPoint w₀ (Set.univ : Set W) := by
      rw [isGenericPoint_def]
      apply iW.isClosedEmbedding.injective.image_injective
      rw [← iW.isClosedEmbedding.closure_image_eq, Set.image_singleton, hw₀,
        Set.image_univ, hiW_range]
    exact (hw₀ ▸ congrArg iW (hsp.eq (genericPoint_spec W)).symm)
  have hiV_gen : iV (genericPoint V) = y := by
    obtain ⟨v₀, hv₀⟩ : y ∈ Set.range iV :=
      hiV_range ▸ subset_closure (Set.mem_singleton y)
    have hsp : IsGenericPoint v₀ (Set.univ : Set V) := by
      rw [isGenericPoint_def]
      apply iV.isClosedEmbedding.injective.image_injective
      rw [← iV.isClosedEmbedding.closure_image_eq, Set.image_singleton, hv₀,
        Set.image_univ, hiV_range]
    exact (hv₀ ▸ congrArg iV (hsp.eq (genericPoint_spec V)).symm)
  obtain ⟨x₁', hx₁'⟩ : x₁ ∈ Set.range iW := hiW_range ▸ hx₁_cl
  have hx₁'_ne : x₁' ≠ genericPoint W := fun heq ↦ hx_ne (by
    rw [← hx₁', heq, hiW_gen])
  have hker : iV.ker ≤ (iW ≫ f).ker := by
    intro U s hs
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    have hs0 : iV.app U.1 s = 0 := RingHom.mem_ker.mp ((Scheme.Hom.ker_apply iV U) ▸ hs)
    have hmap_gen : (iW ≫ f) (genericPoint W) = y := by
      rw [Scheme.Hom.comp_apply, hiW_gen, hfx₀]
    by_cases hyU : y ∈ U.1
    · have hgV : iV (genericPoint V) ∈ U.1 := hiV_gen.symm ▸ hyU
      have hgW : (iW ≫ f) (genericPoint W) ∈ U.1 := hmap_gen.symm ▸ hyU
      have hstV : iV.stalkMap (genericPoint V)
          ((projectiveSpace k ℓ).presheaf.germ U.1 (iV (genericPoint V)) hgV s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, hs0, map_zero]
      have hnuV : ¬ IsUnit ((projectiveSpace k ℓ).presheaf.germ U.1
          (iV (genericPoint V)) hgV s) := fun hu ↦
        not_isUnit_zero (hstV ▸ hu.map (iV.stalkMap (genericPoint V)).hom)
      have hnuW : ¬ IsUnit ((projectiveSpace k ℓ).presheaf.germ U.1
          ((iW ≫ f) (genericPoint W)) hgW s) := by
        have hnu_tr : ∀ (a b : projectiveSpace k ℓ) (ha : a ∈ U.1) (hb : b ∈ U.1), a = b →
            ¬ IsUnit ((projectiveSpace k ℓ).presheaf.germ U.1 a ha s) →
            ¬ IsUnit ((projectiveSpace k ℓ).presheaf.germ U.1 b hb s) := fun a b ha hb hab ↦ by
          subst hab; exact id
        exact hnu_tr _ _ hgV hgW (hiV_gen.trans hmap_gen.symm) hnuV
      have hstW : (iW ≫ f).stalkMap (genericPoint W)
          ((projectiveSpace k ℓ).presheaf.germ U.1 ((iW ≫ f) (genericPoint W)) hgW s) = 0 := by
        by_contra hne
        have hu : IsUnit ((iW ≫ f).stalkMap (genericPoint W)
            ((projectiveSpace k ℓ).presheaf.germ U.1 ((iW ≫ f) (genericPoint W)) hgW s)) :=
          isUnit_iff_ne_zero.mpr hne
        exact hnuW (isUnit_of_map_unit ((iW ≫ f).stalkMap (genericPoint W)).hom _ hu)
      rw [Scheme.Hom.germ_stalkMap_apply] at hstW
      exact germ_injective_of_isIntegral (X := W) (genericPoint W) hgW
        (hstW.trans (map_zero _).symm)
    · have hbot : (iW ≫ f) ⁻¹ᵁ U.1 = ⊥ := Opens.ext <| Set.eq_empty_iff_forall_notMem.mpr
        fun w hw ↦ hyU <| hmap_gen ▸
          ((genericPoint_spec W).mem_open_set_iff ((iW ≫ f) ⁻¹ᵁ U.1).isOpen).mpr
            ⟨w, trivial, hw⟩
      have _ : Subsingleton Γ(W, (iW ≫ f) ⁻¹ᵁ U.1) := hbot ▸ inferInstance
      exact Subsingleton.elim _ 0
  let g : W ⟶ V := IsClosedImmersion.lift iV (iW ≫ f) hker
  have hsq : g ≫ iV = iW ≫ f := IsClosedImmersion.lift_fac iV (iW ≫ f) hker
  have hover_g : g.IsOver (Spec (.of k)) := ⟨by
    rw [← HomIsOver.comp_over (f := iV) (S := Spec (.of k)), ← Category.assoc, hsq,
      Category.assoc, HomIsOver.comp_over (f := f) (S := Spec (.of k)),
      HomIsOver.comp_over (f := iW) (S := Spec (.of k))]⟩
  have hgen_g : g (genericPoint W) = genericPoint V := iV.isClosedEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, hiW_gen, hfx₀, hiV_gen])
  have hx₁'_g : g x₁' = genericPoint V := iV.isClosedEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, hx₁', hfx₁, hiV_gen])
  have hdom_g : IsDominant g := isDominant_iff_genericPoint_eq.mpr hgen_g
  have hW_pos : 1 ≤ W.varietyDim k := by
    have hx₁'_cl : closure ({x₁'} : Set W) ≠ Set.univ := fun heq ↦ hx₁'_ne (by
      have hsp : IsGenericPoint x₁' (Set.univ : Set W) := by
        rw [isGenericPoint_def]; exact heq
      exact hsp.eq (genericPoint_spec W))
    let W_top : IrreducibleCloseds W :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ W, isClosed_univ⟩
    have hC1 : (⟨closure {x₁'}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        IrreducibleCloseds W) < W_top := lt_of_le_of_ne (fun _ _ ↦ trivial) fun heq ↦
      hx₁'_cl (congrArg (fun C : IrreducibleCloseds W ↦ (C : Set W)) heq)
    have hlt : (0 : WithBot ℕ∞) < topologicalKrullDim W := Order.krullDim_pos_iff.mpr
      ⟨⟨closure {x₁'}, isIrreducible_singleton.closure, isClosed_closure⟩, W_top, hC1⟩
    rw [Scheme.topologicalKrullDim_eq_varietyDim k] at hlt
    exact_mod_cast hlt
  have hV_lt : V.varietyDim k < W.varietyDim k := by
    have hle : V.varietyDim k ≤ W.varietyDim k := Scheme.varietyDim_le_of_isDominant k g
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let _ := (g.functionFieldAlgHom k).toAlgebra
    have htr_add := _root_.trdeg_add_eq k V.functionField (A := W.functionField)
    have htrV : Algebra.trdeg k V.functionField = (V.varietyDim k : Cardinal) :=
      (Scheme.cast_varietyDim_eq_trdeg_functionField k).symm
    have htrW : Algebra.trdeg k W.functionField = (W.varietyDim k : Cardinal) :=
      (Scheme.cast_varietyDim_eq_trdeg_functionField k).symm
    have htr_zero : Algebra.trdeg V.functionField W.functionField = 0 := by
      rw [htrV, htrW, heq] at htr_add
      exact Cardinal.eq_of_add_eq_add_left (htr_add.trans (add_zero _).symm)
        Cardinal.natCast_lt_aleph0
    have halg : Algebra.IsAlgebraic V.functionField W.functionField :=
      _root_.trdeg_eq_zero_iff.mp htr_zero
    let R₁ := W.presheaf.stalk x₁'
    let φ : V.functionField →+* R₁ :=
      (V.presheaf.stalkSpecializes (specializes_of_eq hx₁'_g) ≫ g.stalkMap x₁').hom
    let hspW : genericPoint W ⤳ x₁' := (genericPoint_spec W).specializes (Set.mem_univ x₁')
    let ψ : R₁ →+* W.functionField := (W.presheaf.stalkSpecializes hspW).hom
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      obtain ⟨U, hx₁U, s, rfl⟩ := W.presheaf.exists_germ_eq r
      have hgenU : genericPoint W ∈ U :=
        ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr ⟨x₁', trivial, hx₁U⟩
      have hsg : W.presheaf.germ U (genericPoint W) hgenU s =
          W.presheaf.germ U (genericPoint W) hgenU 0 := by
        rw [map_zero,
          ← ConcreteCategory.congr_hom (W.presheaf.germ_stalkSpecializes hx₁U hspW) s]
        exact hr
      have hs0 : s = 0 := germ_injective_of_isIntegral (X := W) (genericPoint W) hgenU hsg
      rw [hs0, map_zero]
    have hcomp_eq : ψ.comp φ = (g.functionFieldAlgHom k).toRingHom := by
      have hcomp_hom : V.presheaf.stalkSpecializes (specializes_of_eq hx₁'_g) ≫
          g.stalkMap x₁' ≫ W.presheaf.stalkSpecializes hspW = g.functionFieldMap := by
        rw [← g.stalkSpecializes_stalkMap (genericPoint W) x₁' hspW, ← Category.assoc,
          TopCat.Presheaf.stalkSpecializes_comp]
        exact (Scheme.Hom.eq_functionFieldMap_iff g _).mpr (by
          rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
            Scheme.SpecMap_stalkMap_fromSpecStalk])
      ext z
      exact (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcomp_hom) z).trans
        (Scheme.Hom.functionFieldAlgHom_apply k g z).symm
    have hR₁_int : @Algebra.IsIntegral V.functionField R₁ _ _ φ.toAlgebra := by
      let _ := φ.toAlgebra
      refine ⟨fun r ↦ ?_⟩
      obtain ⟨p, hp0, hp⟩ := (halg.isAlgebraic (ψ r)).isIntegral
      refine ⟨p, hp0, hψ_inj ?_⟩
      rw [map_zero, Polynomial.hom_eval₂, RingHom.algebraMap_toAlgebra, hcomp_eq]
      exact hp
    have hR₁_field : IsField R₁ :=
      let _ := φ.toAlgebra
      have _ : IsDomain R₁ := hψ_inj.isDomain ψ
      isField_of_isIntegral_of_isField' (Field.toIsField V.functionField)
    let U : W.Opens := (W.affineCover.f (W.affineCover.idx x₁')).opensRange
    have hU : IsAffineOpen U := isAffineOpen_opensRange (W.affineCover.f _)
    let x₁U : U := ⟨x₁', W.affineCover.covers x₁'⟩
    have _ : Nonempty U := ⟨x₁U⟩
    have hgen_mem : genericPoint W ∈ U :=
      ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr ⟨x₁', trivial, x₁U.2⟩
    have hp_ne : (hU.primeIdealOf x₁U).asIdeal ≠ ⊥ := by
      intro heq_bot
      have heq_gen : hU.primeIdealOf x₁U = hU.primeIdealOf ⟨genericPoint W, hgen_mem⟩ := by
        rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
        exact PrimeSpectrum.ext heq_bot
      exact hx₁'_ne (by
        have h1 := congrArg hU.fromSpec heq_gen
        rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h1)
    obtain ⟨b, hb_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne
    have hg_ne : W.presheaf.germ U x₁' x₁U.2 b ≠ 0 := fun hz ↦
      hb_ne (germ_injective_of_isIntegral (X := W) x₁' x₁U.2 (hz.trans (map_zero _).symm))
    have hg_nonunit : ¬ IsUnit (W.presheaf.germ U x₁' x₁U.2 b) := by
      have hpr := hU.primeIdealOf_eq_map_closedPoint x₁U
      have hb_max : W.presheaf.germ U x₁' x₁U.2 b ∈ IsLocalRing.maximalIdeal R₁ := by
        change (Spec.map (W.presheaf.germ U x₁' x₁U.2) (IsLocalRing.closedPoint R₁)).asIdeal
          |> (b ∈ ·)
        rw [← hpr]
        exact hb_mem
      exact (IsLocalRing.mem_maximalIdeal _).mp hb_max
    exact hg_nonunit (isUnit_iff_exists_inv.mpr (hR₁_field.mul_inv_cancel hg_ne))
  have hzero : snapperIntersection k (W.varietyDim k)
      (fun _ ↦ (InvertibleSheaf.pullback g).obj
        ((InvertibleSheaf.pullback iV).obj (projectiveSpaceTwistingOne k ℓ))) = 0 :=
    snapperIntersection_pullback_eq_zero_of_target_varietyDim_lt k g le_rfl hV_lt _
  have hmk_eq : LineBundleClass.mk ((InvertibleSheaf.pullback iW).obj (L.npow n)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj
        ((InvertibleSheaf.pullback iV).obj (projectiveSpaceTwistingOne k ℓ))) := by
    rw [← LineBundleClass.pullback_mk, hpb, LineBundleClass.pullback_comp, ← hsq,
      ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
  have hpos_L := hpos W iW hW_pos
  have hpos_pow : 0 < snapperIntersection k (W.varietyDim k)
      (fun _ ↦ (InvertibleSheaf.pullback iW).obj (L.npow n)) := by
    have hcongr : snapperIntersection k (W.varietyDim k)
          (fun _ ↦ (InvertibleSheaf.pullback iW).obj (L.npow n)) =
        snapperIntersection k (W.varietyDim k)
          (fun _ ↦ ((InvertibleSheaf.pullback iW).obj L).npow n) :=
      (snapperIntersection_congr_iso k (fun _ ↦ pullbackPowIso iW L n)).symm
    rw [hcongr,
      snapperIntersection_npow_all k (le_of_eq (Scheme.topologicalKrullDim_eq_varietyDim k))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_pos (pow_pos (Int.natCast_pos.mpr hn) _) hpos_L
  have heq_zero : snapperIntersection k (W.varietyDim k)
      (fun _ ↦ (InvertibleSheaf.pullback iW).obj (L.npow n)) = 0 := by
    have h1 : snapperIntersection k (W.varietyDim k)
          (fun _ ↦ (InvertibleSheaf.pullback iW).obj (L.npow n)) =
        snapperIntersection k (W.varietyDim k) (fun _ ↦ (InvertibleSheaf.pullback g).obj
          ((InvertibleSheaf.pullback iV).obj (projectiveSpaceTwistingOne k ℓ))) := by
      simp only [snapperIntersection_def, hmk_eq]
    rw [h1, hzero]
  omega

private lemma exists_effectiveCartier_of_isGloballyGenerated {X : Scheme.{u}} [IsIntegral X]
    (G : InvertibleSheaf X) (hG : G.IsGloballyGenerated) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk G)⁻¹ := by
  obtain ⟨s, hs⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp hG) (genericPoint X)
  have hs0 : s ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs
    exact hs
  have hreg : G.IsRegularSection s := G.isRegularSection_iff_ne_zero.mpr hs0
  let I := G.zeroLocusIdealSheaf s
  let hI : I.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
  exact ⟨I, hI, hreg.mk_toInvertibleSheaf_zeroLocusIdealSheaf⟩

private lemma finiteCohomology_and_finrank_zero_of_subsingleton (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {L A : InvertibleSheaf X} {n q : ℕ}
    (hsub : Subsingleton (Scheme.Modules.Cohomology (A.obj ⊗ (L.npow n).obj) q)) :
    FiniteCohomology k q (LineBundleClass.mk L ^ n * LineBundleClass.mk A) ∧
      cohomologyFinrank k q (LineBundleClass.mk L ^ n * LineBundleClass.mk A) = 0 := by
  have hmk : LineBundleClass.mk L ^ n * LineBundleClass.mk A =
      LineBundleClass.mk (A.tensorProduct (L.npow n)) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, mul_comm]
  rw [hmk, finiteCohomology_mk, cohomologyFinrank_mk]
  let e : (A.tensorProduct (L.npow n)).obj ≅ A.obj ⊗ (L.npow n).obj :=
    InvertibleSheaf.tensorProductObjIso A (L.npow n)
  let eqv := Scheme.Modules.cohomologyBaseLinearEquivOfIso k e q
  have _ : Subsingleton (Scheme.Modules.Cohomology (A.tensorProduct (L.npow n)).obj q) :=
    eqv.injective.subsingleton
  have _ : Finite (Scheme.Modules.Cohomology (A.tensorProduct (L.npow n)).obj q) :=
    Finite.of_subsingleton
  exact ⟨Module.Finite.of_finite, Module.finrank_zero_of_subsingleton⟩

private lemma sections_surjective_of_cohomologyMap_one_inj (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hinj : Function.Injective (Scheme.Modules.cohomologyMapBaseLinear k X S.f 1)) :
    Function.Surjective (S.g.app ⊤) := by
  intro y
  have hδ0 : Scheme.Modules.cohomologyδ hS 0 1 rfl
      ((Scheme.Modules.cohomologyZeroEquiv S.X₃).symm y) = 0 := by
    apply hinj
    rw [map_zero, Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact (Scheme.Modules.exact_cohomologyδ_cohomologyMap hS 0 1 rfl).apply_apply_eq_zero _
  obtain ⟨x, hx⟩ :=
    (Scheme.Modules.exact_cohomologyMap_cohomologyδ hS 0 1 rfl _).mp hδ0
  refine ⟨Scheme.Modules.cohomologyZeroEquiv S.X₂ x, ?_⟩
  rw [← Scheme.Modules.cohomologyZeroEquiv_cohomologyMap, hx, AddEquiv.apply_symm_apply]

private lemma isAmple_pullback_of_pos_on_subvarieties (k : Type u) [Field k] {d₀ : ℕ}
    (hIH : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      [W.IsProjectiveOver k], 1 ≤ W.varietyDim k → W.varietyDim k ≤ d₀ →
      ∀ M : InvertibleSheaf W,
        (∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ W)
          [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
            0 < snapperIntersection k (V.varietyDim k)
              (fun _ ↦ (InvertibleSheaf.pullback ι).obj M)) →
        M.IsAmple)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X)
    (hpos : ∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ X)
      [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
        0 < snapperIntersection k (V.varietyDim k)
          (fun _ ↦ (InvertibleSheaf.pullback ι).obj L))
    {I : X.IdealSheafData} :
    let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of k))⟩
    ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      (ι : W ⟶ I.subscheme) [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))],
      W.varietyDim k ≤ d₀ → 1 ≤ W.varietyDim k →
      ((InvertibleSheaf.pullback ι).obj
        ((InvertibleSheaf.pullback I.subschemeι).obj L)).IsAmple := by
  have _ : IsProper (X ↘ Spec (.of k)) := inferInstance
  let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of k))⟩
  have _ : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  intro _ W _ _ ι _ _ hW_le hW_pos
  have _ : IsClosedImmersion (ι ≫ I.subschemeι) := inferInstance
  have _ : (ι ≫ I.subschemeι).IsOver (Spec (.of k)) := inferInstance
  have _ : W.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (ι ≫ I.subschemeι)
  have _ : IsProper (W ↘ Spec (.of k)) := inferInstance
  refine hIH W hW_pos hW_le _ fun V _ _ ιV _ _ hV_pos ↦ ?_
  have _ : IsClosedImmersion (ιV ≫ ι ≫ I.subschemeι) := inferInstance
  have _ : (ιV ≫ ι ≫ I.subschemeι).IsOver (Spec (.of k)) := inferInstance
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback ιV).obj
      ((InvertibleSheaf.pullback ι).obj ((InvertibleSheaf.pullback I.subschemeι).obj L))) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (ιV ≫ ι ≫ I.subschemeι)).obj L) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, Category.assoc]
  have heq : snapperIntersection k (V.varietyDim k) (fun _ ↦ (InvertibleSheaf.pullback ιV).obj
      ((InvertibleSheaf.pullback ι).obj ((InvertibleSheaf.pullback I.subschemeι).obj L))) =
      snapperIntersection k (V.varietyDim k)
        (fun _ ↦ (InvertibleSheaf.pullback (ιV ≫ ι ≫ I.subschemeι)).obj L) := by
    simp only [snapperIntersection_def, hmk]
  rw [heq]
  exact hpos V (ιV ≫ ι ≫ I.subschemeι) hV_pos

private lemma pullback_serre_vanishing_twist (k : Type u) [Field k] {d₀ : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (hdim_top : topologicalKrullDim X ≤ ((d₀ + 1 : ℕ) : WithBot ℕ∞))
    (L F : InvertibleSheaf X) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hsub_amp :
      let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of k))⟩
      ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
        (ι : W ⟶ I.subscheme) [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))],
        W.varietyDim k ≤ d₀ → 1 ≤ W.varietyDim k →
        ((InvertibleSheaf.pullback ι).obj
          ((InvertibleSheaf.pullback I.subschemeι).obj L)).IsAmple) :
    let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of k))⟩
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ, 1 ≤ q →
      FiniteCohomology k q
        (LineBundleClass.pullback I.subschemeι
          (LineBundleClass.mk L ^ n * LineBundleClass.mk F)) ∧
      cohomologyFinrank k q
        (LineBundleClass.pullback I.subschemeι
          (LineBundleClass.mk L ^ n * LineBundleClass.mk F)) = 0 := by
  have _ : IsProper (X ↘ Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let D := I.subscheme
  let iD := I.subschemeι
  let _ : D.Over (Spec (.of k)) := ⟨iD ≫ (X ↘ Spec (.of k))⟩
  have _ : iD.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : D.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k iD
  have _ : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian iD
  have _ : IsProper (D ↘ Spec (.of k)) := inferInstanceAs (IsProper (iD ≫ (X ↘ Spec (.of k))))
  have _ : IsNoetherian D := isNoetherian_of_finiteType (D ↘ Spec (.of k))
  have hD_dim : topologicalKrullDim D ≤ (d₀ : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartier hI hdim_top
  let LD := (InvertibleSheaf.pullback iD).obj L
  let FD := (InvertibleSheaf.pullback iD).obj F
  have _ : FD.obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree D).obj FD).property.2
  have _ : FD.obj.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr inferInstance
  obtain ⟨n₀, hn₀⟩ := serre_vanishing_of_forall_integral k hD_dim LD hsub_amp FD.obj
  refine ⟨n₀, fun n hn q hq ↦ ?_⟩
  have hsub := hn₀ n hn q hq
  have hres := finiteCohomology_and_finrank_zero_of_subsingleton k hsub
  have hpull : LineBundleClass.pullback iD (LineBundleClass.mk L ^ n * LineBundleClass.mk F) =
      LineBundleClass.mk LD ^ n * LineBundleClass.mk FD := by
    rw [← LineBundleClass.pullbackHom_apply iD, map_mul, map_pow,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
  rw [hpull]
  exact hres

private lemma cf_mul_ec_le {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (b : LineBundleClass X) {q : ℕ}
    (hq : 1 ≤ q) (h1 : FiniteCohomology k q b)
    (h2 : FiniteCohomology k (q - 1) (LineBundleClass.pullback I.subschemeι b)) :
    cohomologyFinrank k q (b * LineBundleClass.mk hI.toInvertibleSheaf) ≤
      cohomologyFinrank k q b +
        cohomologyFinrank k (q - 1) (LineBundleClass.pullback I.subschemeι b) :=
  (b.cohomologyFinrank_mul_mk_toInvertibleSheaf_le_add_pullback_of_isEffectiveCartier
    hI hq h1 h2).2

/-- Inductive Nakai–Moishezon step on a projective integral variety `X` of dim `d₀ + 1`. -/
theorem nakai_moishezon_step (k : Type u) [Field k] {d₀ : ℕ}
    (hIH : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      [W.IsProjectiveOver k], 1 ≤ W.varietyDim k → W.varietyDim k ≤ d₀ →
      ∀ M : InvertibleSheaf W,
        (∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ W)
          [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
            0 < snapperIntersection k (V.varietyDim k)
              (fun _ ↦ (InvertibleSheaf.pullback ι).obj M)) →
        M.IsAmple)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [X.IsProjectiveOver k]
    (hdim : X.varietyDim k = d₀ + 1) (L : InvertibleSheaf X)
    (hpos : ∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ X)
      [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
        0 < snapperIntersection k (V.varietyDim k)
          (fun _ ↦ (InvertibleSheaf.pullback ι).obj L)) :
    L.IsAmple := by
  have _ : IsProper (X ↘ Spec (.of k)) := inferInstance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have hdim_top : topologicalKrullDim X ≤ ((d₀ + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]
  obtain ⟨H, hH⟩ := exists_isAmple_of_isProjectiveOver k X
  obtain ⟨m, _, hA_va, hB_va⟩ := exists_tensor_npow_isVeryAmple k L H hH
  let A := H.npow m
  let B := L.tensorProduct A
  obtain ⟨IA, hIA, hIA_mk⟩ :=
    exists_effectiveCartier_of_isGloballyGenerated A hA_va.isGloballyGenerated
  obtain ⟨IB, hIB, hIB_mk⟩ :=
    exists_effectiveCartier_of_isGloballyGenerated B hB_va.isGloballyGenerated
  let _ : IA.subscheme.Over (Spec (.of k)) := ⟨IA.subschemeι ≫ (X ↘ Spec (.of k))⟩
  let _ : IB.subscheme.Over (Spec (.of k)) := ⟨IB.subschemeι ≫ (X ↘ Spec (.of k))⟩
  obtain ⟨nA, hnA⟩ := pullback_serre_vanishing_twist k hdim_top L A hIA
    (isAmple_pullback_of_pos_on_subvarieties k hIH L hpos)
  obtain ⟨nB, hnB⟩ := pullback_serre_vanishing_twist k hdim_top L B hIB
    (isAmple_pullback_of_pos_on_subvarieties k hIH L hpos)
  let N₀ := max nA nB
  have hfin_X : ∀ (a : LineBundleClass X) (q : ℕ), FiniteCohomology k q a := by
    intro a q
    obtain ⟨G, rfl⟩ := LineBundleClass.mk_surjective a
    rw [finiteCohomology_mk]
    have _ : G.obj.IsFinitePresentation :=
      ((InvertibleSheaf.toFiniteLocallyFree X).obj G).property.2
    have _ : G.obj.IsCoherent :=
      (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
        inferInstance
    exact finiteDimensional_cohomology_of_isProper k G.obj q
  have hstep_eq : ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 2 ≤ q →
      cohomologyFinrank k q (LineBundleClass.mk L ^ (n + 1)) =
        cohomologyFinrank k q (LineBundleClass.mk L ^ n) := by
    intro n hn q hq
    let b := LineBundleClass.mk L ^ n * LineBundleClass.mk B
    have hb_eq : b = LineBundleClass.mk L ^ (n + 1) * LineBundleClass.mk A := by
      dsimp only [b, B]
      rw [LineBundleClass.mk_tensorProduct, pow_succ, mul_assoc]
    have hA_eq : b * LineBundleClass.mk hIA.toInvertibleSheaf = LineBundleClass.mk L ^ (n + 1) := by
      rw [hb_eq, hIA_mk, mul_assoc, mul_inv_cancel, mul_one]
    have hB_eq : b * LineBundleClass.mk hIB.toInvertibleSheaf = LineBundleClass.mk L ^ n := by
      dsimp only [b]
      rw [hIB_mk, mul_assoc, mul_inv_cancel, mul_one]
    have hq1 : 1 ≤ q := by omega
    have hqm1 : 1 ≤ q - 1 := by omega
    have hnA' := hnA (n + 1) (by omega)
    have hnB' := hnB n ((le_max_right _ _).trans hn)
    have hA_top : cohomologyFinrank k q b ≤
        cohomologyFinrank k q (LineBundleClass.mk L ^ (n + 1)) := by
      have h1 := (LineBundleClass.cohomologyFinrank_le_add_pullback_of_isEffectiveCartier
        hIA (q := q) (hA_eq ▸ hfin_X _ q) (hb_eq ▸ (hnA' q hq1).1)).2
      have h2 := (hnA' q hq1).2
      rw [← hb_eq] at h2
      rw [hA_eq, h2, add_zero] at h1
      exact h1
    have hA_bot : cohomologyFinrank k q (LineBundleClass.mk L ^ (n + 1)) ≤
        cohomologyFinrank k q b := by
      have h1 := cf_mul_ec_le k hIA b hq1 (hfin_X b q) (hb_eq ▸ (hnA' (q - 1) hqm1).1)
      have h2 := (hnA' (q - 1) hqm1).2
      rw [← hb_eq] at h2
      rw [hA_eq, h2, add_zero] at h1
      exact h1
    have hB_top : cohomologyFinrank k q b ≤
        cohomologyFinrank k q (LineBundleClass.mk L ^ n) := by
      have h1 := (LineBundleClass.cohomologyFinrank_le_add_pullback_of_isEffectiveCartier
        hIB (q := q) (hB_eq ▸ hfin_X _ q) (hnB' q hq1).1).2
      rw [hB_eq, (hnB' q hq1).2, add_zero] at h1
      exact h1
    have hB_bot : cohomologyFinrank k q (LineBundleClass.mk L ^ n) ≤
        cohomologyFinrank k q b := by
      have h1 := cf_mul_ec_le k hIB b hq1 (hfin_X b q) (hnB' (q - 1) hqm1).1
      rw [hB_eq, (hnB' (q - 1) hqm1).2, add_zero] at h1
      exact h1
    omega
  have hconst_q : ∀ m : ℕ, ∀ q : ℕ, 2 ≤ q →
      cohomologyFinrank k q (LineBundleClass.mk L ^ (N₀ + m)) =
        cohomologyFinrank k q (LineBundleClass.mk L ^ N₀) := by
    intro r
    induction r with
    | zero => intro q _; rw [add_zero]
    | succ r ih =>
      intro q hq
      rw [← add_assoc, hstep_eq (N₀ + r) (Nat.le_add_right _ _) q hq, ih q hq]
  let d := d₀ + 1
  have htop_int : 0 < snapperIntersection k d (fun _ ↦ L) := by
    have h1 := hpos X (𝟙 X) (by rw [hdim]; omega)
    have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback (𝟙 X)).obj L) =
        LineBundleClass.mk L := by
      rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_id]
    have heq : snapperIntersection k (X.varietyDim k)
          (fun _ ↦ (InvertibleSheaf.pullback (𝟙 X)).obj L) =
        snapperIntersection k d (fun _ ↦ L) := by
      dsimp only [d]
      rw [hdim]
      simp only [snapperIntersection_def, hmk]
    omega
  have hchi_tend := tendsto_factorial_mul_eulerCharThrough_npow_div k hdim_top L
  have hchi_top : Tendsto
      (fun r : ℕ ↦ ((LineBundleClass.mk L ^ r).eulerCharThrough k d : ℝ))
      atTop atTop := by
    have hpow_top : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ d / (d.factorial : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ d) atTop atTop :=
        (tendsto_pow_atTop (Nat.succ_ne_zero d₀)).comp tendsto_natCast_atTop_atTop
      exact h1.atTop_div_const (by positivity)
    have hmul := Tendsto.pos_mul_atTop (Int.cast_pos.mpr htop_int) hchi_tend hpow_top
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
    have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hrpow : (r : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    dsimp only [d]
    field_simp [hfac, hrpow]
  let S₂ := (Finset.range (d + 1)).filter (2 ≤ ·)
  let C : ℤ := ∑ q ∈ S₂, (-1 : ℤ) ^ q *
    ((cohomologyFinrank k q (LineBundleClass.mk L ^ N₀) : ℕ) : ℤ)
  have hchi_ev := (tendsto_atTop.mp hchi_top) ((C : ℝ) + 1)
  rw [eventually_atTop] at hchi_ev
  obtain ⟨r₁, hr₁⟩ := hchi_ev
  let n := max N₀ 1 + r₁
  have hn_pos : 0 < n := by omega
  have hchi_gt : C < (LineBundleClass.mk L ^ n).eulerCharThrough k d := by
    have hr := hr₁ n (by omega)
    have hreal : (C : ℝ) < ((LineBundleClass.mk L ^ n).eulerCharThrough k d : ℝ) := by linarith
    exact_mod_cast hreal
  have hC_eq : ∑ q ∈ S₂, (-1 : ℤ) ^ q *
      ((cohomologyFinrank k q (LineBundleClass.mk L ^ n) : ℕ) : ℤ) = C := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2
    have heq_n : n = N₀ + (n - N₀) := by omega
    rw [heq_n, hconst_q (n - N₀) q hq2]
  have hchi_decomp : (LineBundleClass.mk L ^ n).eulerCharThrough k d =
      ((cohomologyFinrank k 0 (LineBundleClass.mk L ^ n) : ℕ) : ℤ) -
        ((cohomologyFinrank k 1 (LineBundleClass.mk L ^ n) : ℕ) : ℤ) + C := by
    rw [LineBundleClass.eulerCharThrough_def]
    have hsplit : Finset.range (d + 1) = insert 0 (insert 1 S₂) := by
      ext q
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter, S₂]
      omega
    rw [hsplit, Finset.sum_insert (by simp [S₂]), Finset.sum_insert (by simp [S₂]), hC_eq]
    simp only [pow_zero, one_mul, pow_one, neg_mul, one_mul]
    omega
  have hh0_pos : 0 < cohomologyFinrank k 0 (LineBundleClass.mk L ^ n) := by
    have h1 : 0 < ((cohomologyFinrank k 0 (LineBundleClass.mk L ^ n) : ℕ) : ℤ) := by omega
    exact_mod_cast h1
  let M := L.npow n
  have hfin_M0 : FiniteDimensional k (Scheme.Modules.Cohomology M.obj 0) := by
    have h1 := hfin_X (LineBundleClass.mk L ^ n) 0
    rwa [← InvertibleSheaf.mk_npow, finiteCohomology_mk] at h1
  have _ : Module.Finite k Γ(M.obj, ⊤) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X M.obj)
  have hh0_rank : 0 < Module.finrank k Γ(M.obj, ⊤) := by
    have hmk : LineBundleClass.mk L ^ n = LineBundleClass.mk M := (InvertibleSheaf.mk_npow L n).symm
    rw [hmk, cohomologyFinrank_mk] at hh0_pos
    rwa [(Scheme.Modules.cohomologyZeroBaseLinearEquiv k X M.obj).finrank_eq] at hh0_pos
  have _ : Nontrivial Γ(M.obj, ⊤) := Module.finrank_pos_iff.mp hh0_rank
  obtain ⟨t, ht⟩ := exists_ne (0 : Γ(M.obj, ⊤))
  have hreg : M.IsRegularSection t := M.isRegularSection_iff_ne_zero.mpr ht
  let IM := M.zeroLocusIdealSheaf t
  let hIM : IM.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
  have hIM_mk : LineBundleClass.mk hIM.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ :=
    hreg.mk_toInvertibleSheaf_zeroLocusIdealSheaf
  have hIM_compl : IM.support.compl = M.obj.nonvanishingLocus t :=
    M.compl_support_zeroLocusIdealSheaf t
  let D := IM.subscheme
  let iD := IM.subschemeι
  let _ : D.Over (Spec (.of k)) := ⟨iD ≫ (X ↘ Spec (.of k))⟩
  have _ : iD.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : D.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k iD
  have _ : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian iD
  have _ : IsProper (D ↘ Spec (.of k)) := inferInstanceAs (IsProper (iD ≫ (X ↘ Spec (.of k))))
  have _ : IsNoetherian D := isNoetherian_of_finiteType (D ↘ Spec (.of k))
  have _ : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace (D ↘ Spec (.of k))
  have hD_dim : topologicalKrullDim D ≤ (d₀ : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartier hIM hdim_top
  let MD := (InvertibleSheaf.pullback iD).obj M
  have hMD_amp : MD.IsAmple := by
    have hLD_amp : ((InvertibleSheaf.pullback iD).obj L).IsAmple :=
      isAmple_of_forall_integral k hD_dim ((InvertibleSheaf.pullback iD).obj L)
        (isAmple_pullback_of_pos_on_subvarieties k hIH L hpos)
    have hpow_cls :
        (LineBundleClass.mk (((InvertibleSheaf.pullback iD).obj L).npow n)).IsAmple := by
      rw [InvertibleSheaf.mk_npow]
      exact (InvertibleSheaf.isAmple_iff.mp hLD_amp).pow hn_pos
    have hmk_eq : LineBundleClass.mk MD =
        LineBundleClass.mk (((InvertibleSheaf.pullback iD).obj L).npow n) := by
      dsimp only [MD, M]
      rw [InvertibleSheaf.mk_npow ((InvertibleSheaf.pullback iD).obj L) n,
        ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        InvertibleSheaf.mk_npow L n, ← LineBundleClass.pullbackHom_apply iD,
        ← LineBundleClass.pullbackHom_apply iD, map_pow]
    rw [InvertibleSheaf.isAmple_iff, hmk_eq]
    exact hpow_cls
  obtain ⟨k₂, _, hk₂⟩ :=
    (InvertibleSheaf.isAmple_iff.mp hMD_amp).exists_forall_ge_isGloballyGenerated
      (InvertibleSheaf.trivial D)
  have hk₂' : ∀ s : ℕ, k₂ ≤ s → (MD.npow s).IsGloballyGenerated := by
    intro s hs
    have hmk_s : LineBundleClass.mk (MD.npow s) =
        LineBundleClass.mk MD ^ s * LineBundleClass.mk (InvertibleSheaf.trivial D) := by
      rw [InvertibleSheaf.mk_npow MD s, LineBundleClass.mk_trivial, mul_one]
    exact (hk₂ s hs (MD.npow s) hmk_s).1
  obtain ⟨k₁, hk₁⟩ := serre_vanishing_projective k hMD_amp (𝟙_ D.Modules)
  have hS_r : ∀ r : ℕ, ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ (M.npow r).obj) ∧
      Nonempty (S.X₂ ≅ (M.npow (r + 1)).obj) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward iD).obj (MD.npow (r + 1)).obj) := by
    intro r
    let Mr1 := M.npow (r + 1)
    let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj Mr1
    have hE : E.obj = Mr1.obj := ObjectProperty.ιOfLE_obj_obj _ Mr1
    let S : ShortComplex X.Modules :=
      (ShortComplex.mk _ _ IM.sheafι_toPushforwardSubscheme).map (tensorLeft E.obj)
    have hmk₁ : LineBundleClass.mk (Mr1.tensorProduct hIM.toInvertibleSheaf) =
        LineBundleClass.mk (M.npow r) := by
      dsimp only [Mr1]
      rw [LineBundleClass.mk_tensorProduct, hIM_mk, InvertibleSheaf.mk_npow M (r + 1),
        InvertibleSheaf.mk_npow M r, pow_succ, mul_inv_cancel_right]
    obtain ⟨e₁⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk₁
    have e_X1 : S.X₁ ≅ (M.npow r).obj :=
      eqToIso ((congrArg (· ⊗ IM.sheaf) hE).trans
        (congrArg (Mr1.obj ⊗ ·) hIM.toInvertibleSheaf_obj.symm)) ≪≫
        (InvertibleSheaf.tensorProductObjIso Mr1 hIM.toInvertibleSheaf).symm ≪≫ e₁
    have e_X2 : S.X₂ ≅ Mr1.obj :=
      eqToIso ((congrArg (· ⊗ _) hE).trans
        (congrArg (Mr1.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm)) ≪≫
        ρ_ Mr1.obj
    have hpb_iso : ((FiniteLocallyFreeSheaf.pullback iD).obj E).obj ≅ (MD.npow (r + 1)).obj :=
      eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj iD E).trans
        (by rw [hE]; dsimp only [Mr1]
            exact (InvertibleSheaf.pullback_obj_obj iD (M.npow (r + 1))).symm)) ≪≫
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D).ι.mapIso
          (pullbackPowIso iD M (r + 1))
    have e_X3 : S.X₃ ≅ (Scheme.Modules.pushforward iD).obj (MD.npow (r + 1)).obj :=
      eqToIso (congrArg (E.obj ⊗ (Scheme.Modules.pushforward iD).obj ·)
        (TauCeti.SheafOfModules.tensorUnit_eq D.sheaf).symm) ≪≫
        FiniteLocallyFreeSheaf.tensorPushforwardUnitIso iD E ≪≫
        (Scheme.Modules.pushforward iD).mapIso hpb_iso
    exact ⟨S, IM.shortExact_tensor_toPushforwardSubscheme E.obj,
      ⟨e_X1⟩, ⟨e_X2⟩, ⟨e_X3⟩⟩
  let h1 (r : ℕ) : ℕ := cohomologyFinrank k 1 (LineBundleClass.mk (M.npow r))
  have hh1_dec : ∀ r : ℕ, k₁ ≤ r → h1 (r + 1) ≤ h1 r := by
    intro r hr
    obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := hS_r r
    have hsub3 : Subsingleton (Scheme.Modules.Cohomology S.X₃ 1) := by
      let eu : (MD.npow (r + 1)).obj ≅ 𝟙_ D.Modules ⊗ (MD.npow (r + 1)).obj := (λ_ _).symm
      have hsub_t := hk₁ (r + 1) (by omega) 1 Nat.one_pos
      have hsub_md : Subsingleton (Scheme.Modules.Cohomology (MD.npow (r + 1)).obj 1) :=
        ⟨fun a b ↦ (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eu 1).injective
          (hsub_t.elim _ _)⟩
      have hsub_pf : Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pushforward iD).obj (MD.npow (r + 1)).obj) 1) :=
        ⟨fun a b ↦ (iD.cohomologyPushforwardBaseLinearEquiv k _ 1).injective
          (hsub_md.elim _ _)⟩
      exact ⟨fun a b ↦ (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e₃ 1).injective
        (hsub_pf.elim _ _)⟩
    have hsurj : Function.Surjective (Scheme.Modules.cohomologyMapBaseLinear k X S.f 1) := by
      rw [Scheme.Modules.coe_cohomologyMapBaseLinear]
      intro y
      have hy0 : Scheme.Modules.cohomologyMap S.g 1 y = 0 := Subsingleton.elim _ _
      exact (Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 1 y).mp hy0
    have hfd₁ : FiniteDimensional k (Scheme.Modules.Cohomology S.X₁ 1) :=
      (Scheme.Modules.finiteDimensional_cohomology_congr k e₁ 1).mpr
        (by rw [← finiteCohomology_mk]; exact hfin_X _ 1)
    have hfd₂ : FiniteDimensional k (Scheme.Modules.Cohomology S.X₂ 1) :=
      (Scheme.Modules.finiteDimensional_cohomology_congr k e₂ 1).mpr
        (by rw [← finiteCohomology_mk]; exact hfin_X _ 1)
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Scheme.Modules.finrank_cohomology_congr k e₁ 1,
      Scheme.Modules.finrank_cohomology_congr k e₂ 1,
      ← cohomologyFinrank_mk, ← cohomologyFinrank_mk] at hle
    exact hle
  have hex_min : ∃ r₀ : ℕ, k₁ ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → h1 r = h1 r₀ := by
    classical
    let P : ℕ → Prop := fun m ↦ ∃ r ≥ k₁, h1 r = m
    have hPne : ∃ m, P m := ⟨h1 k₁, k₁, le_rfl, rfl⟩
    obtain ⟨r₀, hr₀_ge, hr₀_eq⟩ := Nat.find_spec hPne
    refine ⟨r₀, hr₀_ge, fun r hr ↦ ?_⟩
    have hle : h1 r ≤ h1 r₀ := by
      obtain ⟨t_diff, rfl⟩ := Nat.exists_eq_add_of_le hr
      clear hr
      induction t_diff with
      | zero => rw [add_zero]
      | succ d_diff ih =>
        rw [← add_assoc]
        exact (hh1_dec (r₀ + d_diff) (hr₀_ge.trans (Nat.le_add_right _ _))).trans ih
    have hge : h1 r₀ ≤ h1 r := by
      rw [hr₀_eq]
      exact Nat.find_min' hPne ⟨r, hr₀_ge.trans hr, rfl⟩
    omega
  obtain ⟨r₀, hr₀_k1, hr₀_eq⟩ := hex_min
  let r := max r₀ k₂
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := hS_r r
  have hsurj_g : Function.Surjective (S.g.app ⊤) := by
    have hsurj1 : Function.Surjective (Scheme.Modules.cohomologyMapBaseLinear k X S.f 1) := by
      rw [Scheme.Modules.coe_cohomologyMapBaseLinear]
      intro y
      have hsub3 : Subsingleton (Scheme.Modules.Cohomology S.X₃ 1) := by
        let eu : (MD.npow (r + 1)).obj ≅ 𝟙_ D.Modules ⊗ (MD.npow (r + 1)).obj := (λ_ _).symm
        have hsub_t := hk₁ (r + 1) (by omega) 1 Nat.one_pos
        have hsub_md : Subsingleton (Scheme.Modules.Cohomology (MD.npow (r + 1)).obj 1) :=
          ⟨fun a b ↦ (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eu 1).injective
            (hsub_t.elim _ _)⟩
        have hsub_pf : Subsingleton (Scheme.Modules.Cohomology
            ((Scheme.Modules.pushforward iD).obj (MD.npow (r + 1)).obj) 1) :=
          ⟨fun a b ↦ (iD.cohomologyPushforwardBaseLinearEquiv k _ 1).injective
            (hsub_md.elim _ _)⟩
        exact ⟨fun a b ↦ (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e₃ 1).injective
          (hsub_pf.elim _ _)⟩
      exact (Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 1 y).mp (Subsingleton.elim _ _)
    have hfd₁ : FiniteDimensional k (Scheme.Modules.Cohomology S.X₁ 1) :=
      (Scheme.Modules.finiteDimensional_cohomology_congr k e₁ 1).mpr
        (by rw [← finiteCohomology_mk]; exact hfin_X _ 1)
    have hfd₂ : FiniteDimensional k (Scheme.Modules.Cohomology S.X₂ 1) :=
      (Scheme.Modules.finiteDimensional_cohomology_congr k e₂ 1).mpr
        (by rw [← finiteCohomology_mk]; exact hfin_X _ 1)
    have hrank_eq : Module.finrank k (Scheme.Modules.Cohomology S.X₁ 1) =
        Module.finrank k (Scheme.Modules.Cohomology S.X₂ 1) := by
      rw [Scheme.Modules.finrank_cohomology_congr k e₁ 1,
        Scheme.Modules.finrank_cohomology_congr k e₂ 1,
        ← cohomologyFinrank_mk, ← cohomologyFinrank_mk]
      exact (hr₀_eq r (le_max_left _ _)).trans
        (hr₀_eq (r + 1) ((le_max_left _ _).trans (Nat.le_succ r))).symm
    have hinj1 : Function.Injective (Scheme.Modules.cohomologyMapBaseLinear k X S.f 1) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mpr hsurj1
    exact sections_surjective_of_cohomologyMap_one_inj k hS hinj1
  let K := M.npow (r + 1)
  let KD := MD.npow (r + 1)
  have hKD_gg : KD.IsGloballyGenerated := hk₂' (r + 1) (by omega)
  let ψ : K.obj ⟶ (Scheme.Modules.pushforward iD).obj KD.obj := e₂.inv ≫ S.g ≫ e₃.hom
  have hψ_surj : Function.Surjective (ψ.app ⊤) := by
    refine (ConcreteCategory.bijective_of_isIso (e₃.hom.app ⊤)).2.comp
      (hsurj_g.comp (ConcreteCategory.bijective_of_isIso (e₂.inv.app ⊤)).2)
  have hK_gg : K.IsGloballyGenerated := by
    rw [InvertibleSheaf.isGloballyGenerated_iff]
    intro x
    by_cases hx : x ∈ IM.support
    · obtain ⟨z, hz⟩ := (IM.range_subschemeι).ge hx
      obtain ⟨tD, hztD⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp hKD_gg) z
      let tD' : Γ((Scheme.Modules.pushforward iD).obj KD.obj, ⊤) :=
        KD.obj.presheaf.map (eqToHom iD.preimage_top).op tD
      obtain ⟨s, hs⟩ := hψ_surj tD'
      refine ⟨s, ?_⟩
      by_contra hx_nmem
      obtain ⟨V, tv, hxV⟩ := Scheme.Modules.exists_mem_trivialization K.obj x
      let uV := Scheme.Modules.trivializationGenerator K.obj tv
      have huV_nv : K.obj.nonvanishingLocus uV = V :=
        Scheme.Modules.nonvanishingLocus_trivializationGenerator tv
      obtain ⟨rV, hrV⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus huV_nv.ge
        (K.obj.presheaf.map V.leTop.op s)
      have hrV_nmem : x ∉ X.basicOpen rV := by
        intro hxr
        apply hx_nmem
        have hmem_res : x ∈ K.obj.nonvanishingLocus (K.obj.presheaf.map V.leTop.op s) := by
          rw [← hrV, Scheme.Modules.nonvanishingLocus_smul, huV_nv]
          exact ⟨hxr, hxV⟩
        rw [Scheme.Modules.nonvanishingLocus_map] at hmem_res
        exact hmem_res.2
      let ψu : Γ(KD.obj, iD ⁻¹ᵁ V) := ψ.app V uV
      have hψ_res : KD.obj.presheaf.map (iD ⁻¹ᵁ V).leTop.op tD = (iD.app V rV) • ψu := by
        have hnat := ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality V.leTop.op) s
        have hsm : ψ.app V (rV • uV) = (iD.app V rV) • ψu := by
          rw [Scheme.Modules.Hom.app_smul]
          exact TauCeti.AlgebraicGeometry.pushforward_obj_smul iD KD.obj rV (ψ.app V uV)
        have hLHS : KD.obj.presheaf.map (iD ⁻¹ᵁ V).leTop.op tD =
            ((Scheme.Modules.pushforward iD).obj KD.obj).presheaf.map V.leTop.op
              (ψ.app ⊤ s) := by
          rw [hs]
          change _ = KD.obj.presheaf.map ((Opens.map iD.base).map V.leTop).op
            (KD.obj.presheaf.map (eqToHom iD.preimage_top).op tD)
          rw [← ConcreteCategory.comp_apply, ← KD.obj.presheaf.map_comp]
          rfl
        have h1 : KD.obj.presheaf.map (iD ⁻¹ᵁ V).leTop.op tD = ψ.app V (rV • uV) :=
          hLHS.trans (hnat.symm.trans (congrArg (ψ.app V) hrV.symm))
        exact h1.trans hsm
      have hz_pre : z ∈ iD ⁻¹ᵁ X.basicOpen rV := by
        have hz_lhs : z ∈ KD.obj.nonvanishingLocus
            (KD.obj.presheaf.map (iD ⁻¹ᵁ V).leTop.op tD) := by
          rw [Scheme.Modules.nonvanishingLocus_map]
          exact ⟨by change iD.base z ∈ V; dsimp only [iD]; rw [hz]; exact hxV, hztD⟩
        rw [hψ_res, Scheme.Modules.nonvanishingLocus_smul] at hz_lhs
        rw [Scheme.Hom.preimage_basicOpen]
        exact hz_lhs.1
      exact hrV_nmem (hz ▸ hz_pre)
    · refine ⟨M.npowSection (r + 1) ⊤ t, ?_⟩
      rw [M.nonvanishingLocus_npowSection_of_pos (Nat.succ_pos r) ⊤ t, ← hIM_compl]
      exact hx
  let m₀ := n * (r + 1)
  have hm₀_pos : 0 < m₀ := Nat.mul_pos hn_pos (Nat.succ_pos r)
  have hmk_K : LineBundleClass.mk (L.npow m₀) = LineBundleClass.mk K := by
    dsimp only [K, M, m₀]
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, pow_mul]
  obtain ⟨eK⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_K
  have hLm₀_gg : (L.npow m₀).IsGloballyGenerated :=
    (InvertibleSheaf.isGloballyGenerated_iff_of_iso eK.symm).mp hK_gg
  obtain ⟨ℓ, s, hs⟩ := hLm₀_gg.exists_fin_isGeneratingSectionFamily
  let f : X ⟶ projectiveSpace k ℓ := (L.npow m₀).toProjectiveSpace k s hs
  have _ : f.IsOver (Spec (.of k)) := ⟨(L.npow m₀).toProjectiveSpace_over s hs⟩
  have hpb : LineBundleClass.mk (L.npow m₀) =
      LineBundleClass.pullback f (LineBundleClass.mk (projectiveSpaceTwistingOne k ℓ)) := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
        ((L.npow m₀).pullbackTwistingIsoOfToProjectiveSpace k s hs).symm⟩
  have hLQF : LocallyQuasiFinite f :=
    locallyQuasiFinite_of_pos_on_subvarieties k hm₀_pos L f hpb hpos
  have _ : IsSeparated (projectiveSpace k ℓ ↘ Spec (.of k)) := inferInstance
  have _ : IsProper f := MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated)
    f (projectiveSpace k ℓ ↘ Spec (.of k)) inferInstance (by
      rw [HomIsOver.comp_over (f := f) (S := Spec (.of k))]; infer_instance)
  have _ : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  have hamp_pow : (LineBundleClass.mk (L.npow m₀)).IsAmple := by
    rw [hpb]
    exact (isAmple_projectiveSpaceTwistingOne k ℓ).pullback_of_isFinite f
  rw [InvertibleSheaf.mk_npow] at hamp_pow
  rw [InvertibleSheaf.isAmple_iff]
  exact (LineBundleClass.isAmple_pow_iff hm₀_pos).mp hamp_pow

end SnapperNakaiHelpers

end AlgebraicGeometry
