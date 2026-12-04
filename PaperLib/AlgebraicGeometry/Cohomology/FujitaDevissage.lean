module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveSerreVanishing
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniformTwistVanishing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Annihilator

import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Characteristic-Agnostic Fujita Reductions and Noetherian Devissage

This module establishes characteristic-agnostic reductions for Fujita vanishing:

1. **Structural reductions**: invariance under isomorphism of modules and Picard classes,
   reduction to a very ample tensor power `A^{⊗ r}`, base-field extension `k → K`, closed
   immersions, and short exact sequences.
2. **Noetherian devissage and descending `q`-induction**: filtering any coherent module `M` by
   powers of vanishing ideals reduces Fujita vanishing on a compact locally Noetherian scheme to
   proving it on each integral closed subscheme `Y` assuming it for all coherent modules on `Y`
   of proper support; descending induction on `q` via (under standard Lean axioms) Serre Theorem A
   further reduces
   each degree `q` on `Y ↪ ℙⁿ_K` to the structure sheaf `𝒪_Y`.

## Main declarations

* `AlgebraicGeometry.fujita_vanishing_of_npow`
* `AlgebraicGeometry.fujita_vanishing_of_fieldExtension`
* `AlgebraicGeometry.fujita_vanishing_of_closedImmersion`
* `AlgebraicGeometry.fujita_vanishing_of_shortExact`
* `AlgebraicGeometry.fujita_vanishing_of_integral_step`
* `AlgebraicGeometry.fujita_vanishing_at_deg_of_structureSheaf`
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry

/-! ### 1. Characteristic-Agnostic Reductions -/

section Reductions

theorem fujita_subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

theorem isLocallyFree_invertibleObjFV {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsLocallyFree := by
  have _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  exact inferInstanceAs M.IsLocallyFree

theorem isFiniteType_invertibleObjFV {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFiniteType := by
  have _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  exact inferInstanceAs M.IsFiniteType

theorem isFinitePresentation_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation := by
  have _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  exact inferInstanceAs M.IsFinitePresentation

theorem isQuasicoherent_invertibleObjFV {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent := by
  have _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  exact inferInstanceAs M.IsQuasicoherent

/-- Fujita vanishing is invariant under isomorphism of the module `M`. -/
theorem fujita_vanishing_congr_module {X : Scheme.{u}} (A : InvertibleSheaf X)
    {M N : X.Modules} (e : M ≅ N) :
    (∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q)) ↔
    (∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((N ⊗ (A.zpow m).obj) ⊗ G.obj) q)) := by
  refine exists_congr fun m₀ ↦ forall₂_congr fun m _ ↦ forall₂_congr fun G _ ↦
    forall₂_congr fun q _ ↦ ?_
  exact fujita_subsingleton_cohomology_congr
    (whiskerRightIso (whiskerRightIso e (A.zpow m).obj) G.obj) q

/-- Fujita vanishing depends only on the Picard class of `A`. -/
theorem fujita_vanishing_congr_lineBundle {X : Scheme.{u}} {A B : InvertibleSheaf X}
    (hAB : LineBundleClass.mk A = LineBundleClass.mk B) (M : X.Modules) :
    (∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q)) ↔
    (∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (B.zpow m).obj) ⊗ G.obj) q)) := by
  refine exists_congr fun m₀ ↦ forall₂_congr fun m _ ↦ forall₂_congr fun G _ ↦
    forall₂_congr fun q _ ↦ ?_
  have hmk : LineBundleClass.mk (A.zpow m) = LineBundleClass.mk (B.zpow m) := by
    rw [InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, hAB]
  obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact fujita_subsingleton_cohomology_congr (whiskerRightIso (whiskerLeftIso M em) G.obj) q

/-- Reduction of Fujita vanishing from `A` to any positive tensor power `A^{⊗ r}` (`r > 0`). -/
theorem fujita_vanishing_of_npow {X : Scheme.{u}}
    (A : InvertibleSheaf X) (M : X.Modules) {r : ℕ} (hr : 0 < r)
    (h : ∀ j : Fin r,
      ∃ m₀ : ℤ, ∀ k : ℤ, m₀ ≤ k → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
        ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology
            (((M ⊗ (A.zpow (j.1 : ℤ)).obj) ⊗ ((A.npow r).zpow k).obj) ⊗ G.obj) q)) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  choose mj hmj using h
  let M₀ : ℤ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ mj
  refine ⟨M₀ * (r : ℤ) + (r : ℤ), fun m hm G hG q hq ↦ ?_⟩
  let j : Fin r := ⟨(m % (r : ℤ)).toNat, by
    have hmod := Int.emod_nonneg m (by omega : (r : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < r)
    omega⟩
  let k : ℤ := m / (r : ℤ)
  have hk_ge : mj j ≤ k := by
    have h1 : M₀ ≤ k := by
      have hdiv := Int.mul_ediv_add_emod m (r : ℤ)
      have hmod_lt := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < r)
      nlinarith
    exact (Finset.le_sup' mj (Finset.mem_univ j)).trans h1
  have hcl : LineBundleClass.mk (A.zpow m) =
      LineBundleClass.mk
        (InvertibleSheaf.tensorProduct (A.zpow (j.1 : ℤ)) ((A.npow r).zpow k)) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
      InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_npow, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    have hdiv := Int.mul_ediv_add_emod m (r : ℤ)
    have hmod_nn := Int.emod_nonneg m (by omega : (r : ℤ) ≠ 0)
    dsimp [j, k]
    omega
  obtain ⟨eM⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
  let e : (M ⊗ (A.zpow m).obj) ⊗ G.obj ≅
      ((M ⊗ (A.zpow (j.1 : ℤ)).obj) ⊗ ((A.npow r).zpow k).obj) ⊗ G.obj :=
    whiskerRightIso
      (whiskerLeftIso M (eM ≪≫ InvertibleSheaf.tensorProductObjIso _ _) ≪≫ (α_ M _ _).symm) G.obj
  exact (fujita_subsingleton_cohomology_congr e q).mpr (hmj j k hk_ge G hG q hq)

/-- Base-field extension descends Fujita vanishing from `X ×_k K` to `X`. -/
theorem fujita_vanishing_of_fieldExtension {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (A : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent]
    (hK : let Y := Limits.pullback (X ↘ Spec (.of k))
            (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          let g : Y ⟶ X := Limits.pullback.fst _ _
          ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
            ∀ q : ℕ, 0 < q →
              Subsingleton (Cohomology
                (((Scheme.Modules.pullback g).obj M ⊗
                  (((InvertibleSheaf.pullback g).obj A).zpow m).obj) ⊗ G.obj) q)) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  let Y := Limits.pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let _ : Y.Over (Spec (.of K)) := ⟨Limits.pullback.snd _ _⟩
  let g : Y ⟶ X := Limits.pullback.fst _ _
  have Hpb : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback _ _
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  obtain ⟨m₀, hm₀⟩ := hK
  refine ⟨m₀, fun m hm G hG q hq ↦ ?_⟩
  have _ : (A.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (A.zpow m)
  have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
  have hcl : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (A.zpow m)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback g).obj A).zpow m) := by
    rw [InvertibleSheaf.mk_zpow, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      InvertibleSheaf.mk_zpow]
    simp only [← LineBundleClass.pullbackHom_apply, map_zpow]
  obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
  let ePull : (Scheme.Modules.pullback g).obj ((M ⊗ (A.zpow m).obj) ⊗ G.obj) ≅
      (((Scheme.Modules.pullback g).obj M ⊗
        (((InvertibleSheaf.pullback g).obj A).zpow m).obj) ⊗
        ((InvertibleSheaf.pullback g).obj G).obj) :=
    (Scheme.Modules.pullbackTensorRightIso g G.obj).app (M ⊗ (A.zpow m).obj) ≪≫
      whiskerRightIso
        ((Scheme.Modules.pullbackTensorRightIso g (A.zpow m).obj).app M ≪≫
          whiskerLeftIso ((Scheme.Modules.pullback g).obj M) em)
        ((InvertibleSheaf.pullback g).obj G).obj
  have hsubK : Subsingleton
      (Cohomology ((Scheme.Modules.pullback g).obj ((M ⊗ (A.zpow m).obj) ⊗ G.obj)) q) :=
    (fujita_subsingleton_cohomology_congr ePull q).mpr (hm₀ m hm _ (hG.pullback g) q hq)
  have hsub_ten : Subsingleton
      (TensorProduct k K (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q)) :=
    (cohomologyBaseChangeLinearEquiv Hpb
      ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q).toEquiv.subsingleton_congr.mpr
      hsubK
  let bV := Module.Basis.ofVectorSpace k (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q)
  refine subsingleton_iff_forall_eq 0 |>.mpr fun v ↦ bV.ext_elem fun idx ↦ ?_
  let φ : TensorProduct k K (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) →ₗ[k] K :=
    (TensorProduct.rid k K).toLinearMap.comp ((bV.coord idx).lTensor K)
  have hφ0 : φ (1 ⊗ₜ[k] v) = algebraMap k K 0 := by
    rw [hsub_ten.elim (1 ⊗ₜ[k] v) 0, map_zero, map_zero]
  have hφ_eval : φ (1 ⊗ₜ[k] v) = algebraMap k K (bV.repr v idx) := by
    simp [φ, Module.Basis.coord_apply, Algebra.smul_def]
  simp only [map_zero]
  exact (algebraMap k K).injective (hφ_eval.symm.trans hφ0)

/-- Fujita vanishing for a pushforward `j_* N` along a closed immersion `j : Y ⟶ X` follows from
Fujita vanishing for `(Y, j^* A, N)`. -/
theorem fujita_vanishing_of_closedImmersion {Y X : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
    (A : InvertibleSheaf X) (N : Y.Modules)
    (hN : ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology
          ((N ⊗ (((InvertibleSheaf.pullback j).obj A).zpow m).obj) ⊗ G.obj) q)) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology
          (((Scheme.Modules.pushforward j).obj N ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  obtain ⟨m₀, hm₀⟩ := hN
  refine ⟨m₀, fun m hm G hG q hq ↦ ?_⟩
  let AmFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj (A.zpow m)
  let GFLF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj G
  have hcl : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj (A.zpow m)) =
      LineBundleClass.mk (((InvertibleSheaf.pullback j).obj A).zpow m) := by
    rw [InvertibleSheaf.mk_zpow, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      InvertibleSheaf.mk_zpow]
    simp only [← LineBundleClass.pullbackHom_apply, map_zpow]
  obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
  let eAm : ((FiniteLocallyFreeSheaf.pullback j).obj AmFLF).obj ≅
      (((InvertibleSheaf.pullback j).obj A).zpow m).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j AmFLF) ≪≫ em
  let eG : ((FiniteLocallyFreeSheaf.pullback j).obj GFLF).obj ≅
      ((InvertibleSheaf.pullback j).obj G).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j GFLF)
  let e1 : (Scheme.Modules.pushforward j).obj N ⊗ (A.zpow m).obj ≅
      (Scheme.Modules.pushforward j).obj
        (N ⊗ (((InvertibleSheaf.pullback j).obj A).zpow m).obj) :=
    β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso j AmFLF).app N ≪≫
      (Scheme.Modules.pushforward j).mapIso (β_ _ N ≪≫ whiskerLeftIso N eAm)
  let N1 : Y.Modules := N ⊗ (((InvertibleSheaf.pullback j).obj A).zpow m).obj
  let e2 : ((Scheme.Modules.pushforward j).obj N ⊗ (A.zpow m).obj) ⊗ G.obj ≅
      (Scheme.Modules.pushforward j).obj (N1 ⊗ ((InvertibleSheaf.pullback j).obj G).obj) :=
    whiskerRightIso e1 G.obj ≪≫ β_ _ _ ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso j GFLF).app N1 ≪≫
      (Scheme.Modules.pushforward j).mapIso (β_ _ N1 ≪≫ whiskerLeftIso N1 eG)
  rw [fujita_subsingleton_cohomology_congr e2 q]
  exact (cohomologyPushforwardIso j _ q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
    (hm₀ m hm _ (hG.pullback j) q hq)

/-- Two-out-of-three extension of Fujita vanishing along a short exact sequence (middle term). -/
theorem fujita_vanishing_of_shortExact {X : Scheme.{u}} (A : InvertibleSheaf X)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : ∃ m₁ : ℤ, ∀ m : ℤ, m₁ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((S.X₁ ⊗ (A.zpow m).obj) ⊗ G.obj) q))
    (h₃ : ∃ m₃ : ℤ, ∀ m : ℤ, m₃ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((S.X₃ ⊗ (A.zpow m).obj) ⊗ G.obj) q)) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((S.X₂ ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  obtain ⟨m₁, hm₁⟩ := h₁
  obtain ⟨m₃, hm₃⟩ := h₃
  refine ⟨max m₁ m₃, fun m hm G hG q hq ↦ ?_⟩
  have _ : (A.zpow m).obj.IsLocallyFree := isLocallyFree_invertibleObjFV (A.zpow m)
  have _ : (A.zpow m).obj.IsFiniteType := isFiniteType_invertibleObjFV (A.zpow m)
  have _ : G.obj.IsLocallyFree := isLocallyFree_invertibleObjFV G
  have _ : G.obj.IsFiniteType := isFiniteType_invertibleObjFV G
  have hSm : (S.map (tensorRight (A.zpow m).obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorRight (A.zpow m).obj hS
  have hSmG : ((S.map (tensorRight (A.zpow m).obj)).map (tensorRight G.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorRight G.obj hSm
  exact Scheme.Modules.subsingleton_cohomology_X₂ hSmG q
    (hm₁ m ((le_max_left _ _).trans hm) G hG q hq)
    (hm₃ m ((le_max_right _ _).trans hm) G hG q hq)

/-- Degree-wise short-exact transfer to `S.X₃` in degree `q` from `S.X₂` in degree `q` and `S.X₁`
in degree `q + 1`. -/
theorem fujita_vanishing_at_deg_of_shortExact_X₃ {X : Scheme.{u}} (A : InvertibleSheaf X)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h₂ : ∃ m₂ : ℤ, ∀ m : ℤ, m₂ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      Subsingleton (Cohomology ((S.X₂ ⊗ (A.zpow m).obj) ⊗ G.obj) q))
    (h₁ : ∃ m₁ : ℤ, ∀ m : ℤ, m₁ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      Subsingleton (Cohomology ((S.X₁ ⊗ (A.zpow m).obj) ⊗ G.obj) (q + 1))) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      Subsingleton (Cohomology ((S.X₃ ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  obtain ⟨m₂, hm₂⟩ := h₂
  obtain ⟨m₁, hm₁⟩ := h₁
  refine ⟨max m₂ m₁, fun m hm G hG ↦ ?_⟩
  have _ : (A.zpow m).obj.IsLocallyFree := isLocallyFree_invertibleObjFV (A.zpow m)
  have _ : (A.zpow m).obj.IsFiniteType := isFiniteType_invertibleObjFV (A.zpow m)
  have _ : G.obj.IsLocallyFree := isLocallyFree_invertibleObjFV G
  have _ : G.obj.IsFiniteType := isFiniteType_invertibleObjFV G
  have hSm : (S.map (tensorRight (A.zpow m).obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorRight (A.zpow m).obj hS
  have hSmG : ((S.map (tensorRight (A.zpow m).obj)).map (tensorRight G.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorRight G.obj hSm
  exact Scheme.Modules.subsingleton_cohomology_X₃ hSmG q (q + 1) rfl
    (hm₂ m ((le_max_left _ _).trans hm) G hG)
    (hm₁ m ((le_max_right _ _).trans hm) G hG)

end Reductions

/-! ### 2. Noetherian Devissage to Integral Subschemes and Descending `q`-Induction -/

section Devissage

theorem coherent_finiteSections {X : Scheme.{u}} (M : X.Modules) [M.IsCoherent] :
    ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U) :=
  fun U ↦ (Scheme.Modules.isCoherent_sections_of_isAffineOpen M U.1 U.2).toFinite

private lemma mono_app_injective {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (U : X.Opens) : Function.Injective (f.app U) := by
  have _ : Mono (C := _root_.SheafOfModules X.ringCatSheaf) f :=
    inferInstanceAs (Mono (C := X.Modules) f)
  have hm := (_root_.SheafOfModules.evaluation X.ringCatSheaf (.op U)).map_mono f
  exact (ModuleCat.mono_iff_injective _).mp hm

/-- On a compact locally Noetherian scheme, if the support of `Ann(M)` is contained in a closed
subset `Z`, then a finite power of `vanishingIdeal Z` annihilates `M`. -/
theorem exists_pow_vanishingIdeal_le_annihilator {X : Scheme.{u}}
    [CompactSpace X] [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsCoherent] {Z : Closeds X}
    (hZ : (M.annihilator (coherent_finiteSections M)).support ≤ Z) :
    ∃ N : ℕ, (Scheme.IdealSheafData.vanishingIdeal Z) ^ N ≤
      M.annihilator (coherent_finiteSections M) := by
  let I := M.annihilator (coherent_finiteSections M)
  have hrad : Scheme.IdealSheafData.vanishingIdeal Z ≤ I.radical :=
    (Scheme.IdealSheafData.vanishingIdeal_antimono hZ).trans_eq
      Scheme.IdealSheafData.vanishingIdeal_support
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := by
    intro x _
    have hx : x ∈ (⨆ U : X.affineOpens, U.1 : X.Opens) := by
      rw [iSup_affineOpens_eq_top X]; trivial
    exact Set.mem_iUnion.mpr (Opens.mem_iSup.mp hx)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov
  have hn : ∀ U : X.affineOpens, ∃ k : ℕ,
      ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U) ^ k ≤ I.ideal U := fun U ↦ by
    have _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    exact Ideal.exists_pow_le_of_le_radical_of_fg (hrad U) (IsNoetherian.noetherian _)
  choose k hk using hn
  refine ⟨s.sup k, ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (U := fun i : s ↦ i.1) ?_ fun i ↦ ?_
  · refine top_unique fun x _ ↦ ?_
    obtain ⟨U, hUs, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨U, hUs⟩, hxU⟩
  · change ((Scheme.IdealSheafData.vanishingIdeal Z).ideal i.1) ^ (s.sup k) ≤ I.ideal i.1
    exact (Ideal.pow_le_pow_right (Finset.le_sup i.2)).trans (hk i.1)

/-- For any closed immersion `i : Z ⟶ X` and quasi-coherent `M`, the adjunction unit
`M ⟶ i_* (i^* M)` is an epimorphism. -/
theorem epi_unit_pushforward_pullback {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ ?_
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let _ := (i.app U).hom.toAlgebra
  have hsurj : Function.Surjective (TensorProduct.mk Γ(X, U) Γ(Z, i ⁻¹ᵁ U) Γ(M, U) 1) :=
    TensorProduct.mk_surjective Γ(X, U) Γ(M, U) Γ(Z, i ⁻¹ᵁ U) (i.app_surjective U hU)
  let e := i.pullbackSectionsEquiv M hU hV
  have hp : Function.Surjective (i.pullbackSections M U) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (e.symm y)
    refine ⟨x, e.symm.injective ?_⟩
    rw [i.pullbackSectionsEquiv_symm_pullbackSections M hU hV x]
    exact hx
  rwa [show ⇑(i.pullbackSections M U) = _ from funext (i.pullbackSections_apply M U)] at hp

/-- If `J * i.ker` annihilates a quasi-coherent module `M` along a closed immersion `i`, then `J`
annihilates `kernel (unit.app M)`. -/
theorem annihilator_kernel_unit_of_mul_ker_le {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] (J : X.IdealSheafData)
    (hJ : ∀ U : X.affineOpens, J.ideal U * i.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U)) :
    ∀ U : X.affineOpens,
      J.ideal U ≤
        Module.annihilator Γ(X, U)
          Γ(kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M), U) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  intro U r hr
  refine Module.mem_annihilator.mpr fun s ↦ ?_
  apply mono_app_injective (kernel.ι η) U.1
  rw [map_zero, Scheme.Modules.Hom.app_smul]
  set x : Γ(M, U) := (kernel.ι η).app U.1 s
  have hηx : η.app U.1 x = 0 := by
    have hcomp : (kernel.ι η ≫ η).app U.1 s = (0 : kernel η ⟶ _).app U.1 s :=
      congrArg (fun φ : kernel η ⟶ _ ↦ φ.app U.1 s) (kernel.condition η)
    exact hcomp
  have hV : IsAffineOpen (i ⁻¹ᵁ U.1) := U.2.preimage i
  let _ := (i.app U.1).hom.toAlgebra
  have hpb0 : i.pullbackSections M U.1 x = 0 := by
    rw [i.pullbackSections_apply M U.1]; exact hηx
  let e := i.pullbackSectionsEquiv M U.2 hV
  have htmul0 : (1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U)] x = 0 := by
    have h1 := i.pullbackSectionsEquiv_symm_pullbackSections M U.2 hV x
    rw [hpb0, map_zero] at h1
    exact h1.symm
  let K : Ideal Γ(X, U) := RingHom.ker (Algebra.ofId Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1))
  let e₀ := (Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1)) (i.app_surjective U.1 U.2)).symm
  let ψ : TensorProduct Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1) Γ(M, U) →ₗ[Γ(X, U)]
      Γ(M, U) ⧸ (K • (⊤ : Submodule Γ(X, U) Γ(M, U))) :=
    (TensorProduct.quotTensorEquivQuotSMul Γ(M, U) K).toLinearMap ∘ₗ
      e₀.toLinearEquiv.toLinearMap.rTensor Γ(M, U)
  have hψx : Submodule.Quotient.mk (p := K • (⊤ : Submodule Γ(X, U) Γ(M, U))) x = 0 := by
    have h0 := congrArg ψ htmul0
    rw [map_zero] at h0
    have h1 : ψ (1 ⊗ₜ[Γ(X, U)] x) = Submodule.Quotient.mk x := by
      change TensorProduct.quotTensorEquivQuotSMul Γ(M, U) K
        ((e₀ (1 : Γ(Z, i ⁻¹ᵁ U.1))) ⊗ₜ[Γ(X, U)] x) = Submodule.Quotient.mk x
      rw [map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
    exact h1.symm.trans h0
  have hxK : x ∈ K • (⊤ : Submodule Γ(X, U) Γ(M, U)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hψx
  have hrx : r • x ∈ (J.ideal U * i.ker.ideal U) • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
    have hKeq : K = i.ker.ideal U := (i.ker_apply U).symm
    rw [← hKeq, mul_smul]
    exact Submodule.smul_mem_smul hr hxK
  have hann_bot : (J.ideal U * i.ker.ideal U) • (⊤ : Submodule Γ(X, U) Γ(M, U)) = ⊥ :=
    eq_bot_iff.mpr <| (Submodule.smul_mono_left (hJ U)).trans_eq <| by
      rw [← Submodule.annihilator_top, Submodule.annihilator_smul]
  rw [hann_bot] at hrx
  exact (Submodule.mem_bot Γ(X, U)).mp hrx

/-- Pushforward along a closed immersion carries the support of a quasi-coherent module of finite
type to its direct image. -/
theorem support_annihilator_pushforward_closedImmersion
    {W X : Scheme.{u}} (j : W ⟶ X) [IsClosedImmersion j]
    (N : W.Modules) [N.IsQuasicoherent]
    (hN : ∀ U : W.affineOpens, Module.Finite Γ(W, U) Γ(N, U))
    (hjN : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ((Scheme.Modules.pushforward j).obj N, U)) :
    ((((Scheme.Modules.pushforward j).obj N).annihilator hjN).support : Set X) =
      j '' ((N.annihilator hN).support : Set W) := by
  ext x
  constructor
  · intro hx
    have hker : j.ker ≤ ((Scheme.Modules.pushforward j).obj N).annihilator hjN :=
      Scheme.Modules.ker_le_annihilator_of_iso_pushforward hjN j (Iso.refl _)
    have hxrange : x ∈ Set.range j := by
      have hx' : x ∈ (j.ker.support : Set X) := Scheme.IdealSheafData.support_antitone hker hx
      rwa [j.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq] at hx'
    obtain ⟨w, rfl⟩ := hxrange
    refine ⟨w, ?_, rfl⟩
    by_contra hw
    obtain ⟨_, ⟨U, hU, rfl⟩, hxw, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j w)) isOpen_univ
    let V : W.affineOpens := ⟨j ⁻¹ᵁ U, hU.preimage j⟩
    have hwV : w ∈ V.1 := hxw
    change w ∉ (N.annihilator hN).support at hw
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hwV,
      Scheme.Modules.annihilator_ideal,
      Scheme.mem_zeroLocus_iff] at hw
    push Not at hw
    obtain ⟨d, hdAnn, hwd⟩ := hw
    obtain ⟨d', hd'⟩ := j.app_surjective U hU d
    have hd'Ann : d' ∈ Module.annihilator Γ(X, U) Γ((Scheme.Modules.pushforward j).obj N, U) :=
      Module.mem_annihilator.mpr fun s ↦ by
        rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul, hd']
        exact Module.mem_annihilator.mp hdAnn s
    have hjd' : j w ∈ X.basicOpen d' := by
      change w ∈ j ⁻¹ᵁ X.basicOpen d'
      rwa [Scheme.preimage_basicOpen, hd']
    have hxzl := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxw).mp hx
    rw [Scheme.Modules.annihilator_ideal] at hxzl
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp hxzl d' hd'Ann hjd'
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxw, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j w)) isOpen_univ
    change j w ∈ (((Scheme.Modules.pushforward j).obj N).annihilator hjN).support
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxw,
      Scheme.Modules.annihilator_ideal, Scheme.mem_zeroLocus_iff]
    intro d' hd'Ann hjd'
    let V : W.affineOpens := ⟨j ⁻¹ᵁ U, hU.preimage j⟩
    have hwV : w ∈ V.1 := hxw
    have hdAnn : j.app U d' ∈ Module.annihilator Γ(W, V) Γ(N, V) :=
      Module.mem_annihilator.mpr fun s ↦ Module.mem_annihilator.mp hd'Ann s
    have hwd : w ∈ W.basicOpen (j.app U d') := by
      rw [← Scheme.preimage_basicOpen]; exact hjd'
    have hwzl := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hwV).mp hw
    rw [Scheme.Modules.annihilator_ideal] at hwzl
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp hwzl (j.app U d') hdAnn hwd

private lemma fujita_vanishing_of_annihilator_eq_top {X : Scheme.{u}}
    (A : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (htop : M.annihilator hM = ⊤) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  have hsub : ∀ U : X.Opens, Subsingleton Γ(M, U) := fun U ↦ by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun s ↦ ?_
    apply Scheme.Modules.sections_ext_of_isAffineOpen
    intro V hV hVU
    have h1 : (1 : Γ(X, V)) ∈ Module.annihilator Γ(X, V) Γ(M, V) := by
      have := congrArg (fun I : X.IdealSheafData ↦ I.ideal ⟨V, hV⟩) htop
      rw [Scheme.Modules.annihilator_ideal] at this
      rw [this]; trivial
    rw [map_zero, ← one_smul Γ(X, V) (M.presheaf.map (homOfLE hVU).op s)]
    exact Module.mem_annihilator.mp h1 _
  have hzero : IsZero M := by
    refine ⟨fun N ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩, fun N ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩⟩
    · refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      have hs : s = 0 := (hsub U).elim s 0
      rw [hs, map_zero, map_zero]
    · refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      exact (hsub U).elim _ _
  refine ⟨0, fun m _ G _ q _ ↦ ?_⟩
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have hz1 : IsZero (M ⊗ (A.zpow m).obj) :=
    (tensorRight (A.zpow m).obj).map_isZero hzero
  have hz2 : IsZero ((M ⊗ (A.zpow m).obj) ⊗ G.obj) :=
    (tensorRight G.obj).map_isZero hz1
  have hzH : IsZero ((cohomologyFunctor X q).obj ((M ⊗ (A.zpow m).obj) ⊗ G.obj)) :=
    (cohomologyFunctor X q).map_isZero hz2
  exact AddCommGrpCat.isZero_iff_subsingleton.mp hzH

private lemma fujita_vanishing_of_vanishingIdeal_pow {W : Scheme.{u}}
    [IsLocallyNoetherian W] (B : InvertibleSheaf W) (ZW : Closeds W)
    (hred : ∀ (P : W.Modules) [P.IsCoherent],
      Scheme.IdealSheafData.vanishingIdeal ZW ≤ P.annihilator (coherent_finiteSections P) →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf W), G.IsGloballyGenerated →
        ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((P ⊗ (B.zpow m).obj) ⊗ G.obj) q))
    (r : ℕ) (N : W.Modules) [N.IsCoherent]
    (hr : Scheme.IdealSheafData.vanishingIdeal ZW ^ r ≤
      N.annihilator (coherent_finiteSections N)) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf W), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((N ⊗ (B.zpow m).obj) ⊗ G.obj) q) := by
  induction r generalizing N with
  | zero =>
    have htop : N.annihilator (coherent_finiteSections N) = ⊤ :=
      top_unique (by simpa using hr)
    exact fujita_vanishing_of_annihilator_eq_top B N (coherent_finiteSections N) htop
  | succ r ihr =>
    let IZ := Scheme.IdealSheafData.vanishingIdeal ZW
    let ιZ := IZ.subschemeι
    let Q : W.Modules := (Scheme.Modules.pushforward ιZ).obj ((Scheme.Modules.pullback ιZ).obj N)
    let η : N ⟶ Q := (Scheme.Modules.pullbackPushforwardAdjunction ιZ).unit.app N
    have hη : Epi η := epi_unit_pushforward_pullback ιZ N
    have _ : IsLocallyNoetherian IZ.subscheme := LocallyOfFiniteType.isLocallyNoetherian ιZ
    have _ : ((Scheme.Modules.pullback ιZ).obj N).IsCoherent :=
      Scheme.Modules.instIsCoherentPullbackObj ιZ N
    have _ : Q.IsCoherent := Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite ιZ _
    let K : W.Modules := kernel η
    have _ : K.IsCoherent := Scheme.Modules.instIsCoherentKernel η
    let S : ShortComplex W.Modules := ShortComplex.mk (kernel.ι η) η (kernel.condition η)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η))
        inferInstance hη
    have hker_ann : IZ ^ r ≤ K.annihilator (coherent_finiteSections K) := by
      intro U
      rw [Scheme.Modules.annihilator_ideal]
      refine annihilator_kernel_unit_of_mul_ker_le ιZ N (IZ ^ r) (fun V ↦ ?_) U
      rw [IZ.ker_subschemeι]
      have h1 : (IZ ^ (r + 1)).ideal V ≤ (N.annihilator (coherent_finiteSections N)).ideal V := hr V
      rw [Scheme.Modules.annihilator_ideal] at h1
      exact h1
    have hq_ann : IZ ≤ Q.annihilator (coherent_finiteSections Q) := by
      have hker := Scheme.Modules.ker_le_annihilator_of_iso_pushforward
        (coherent_finiteSections Q) ιZ (Iso.refl _)
      exact IZ.ker_subschemeι.symm.trans_le hker
    have h1 := ihr K hker_ann
    have h3 := hred Q hq_ann
    exact @fujita_vanishing_of_shortExact W B S hS h1 h3

/-- **Noetherian devissage to integral closed subschemes**: on a compact locally Noetherian
`K`-scheme `X`, Fujita vanishing for every coherent `𝒪_X`-module follows if on every integral
closed subscheme `j : Y ↪ X` over `K`, Fujita vanishing for all coherent modules on `Y` of proper
support implies Fujita vanishing for all coherent modules on `Y`. -/
theorem fujita_vanishing_of_integral_step {K : Type u} [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [CompactSpace X] [IsLocallyNoetherian X]
    (A : InvertibleSheaf X)
    (hstep : ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [IsIntegral Y]
      (j : Y ⟶ X) [IsClosedImmersion j] [j.IsOver (Spec (.of K))],
      (∀ (C : Y.Modules) [C.IsCoherent],
        (C.annihilator (coherent_finiteSections C)).support < ⊤ →
        ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
          ∀ q : ℕ, 0 < q →
            Subsingleton (Cohomology
              ((C ⊗ (((InvertibleSheaf.pullback j).obj A).zpow m).obj) ⊗ G.obj) q)) →
      ∀ (N : Y.Modules) [N.IsCoherent],
        ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
          ∀ q : ℕ, 0 < q →
            Subsingleton (Cohomology
              ((N ⊗ (((InvertibleSheaf.pullback j).obj A).zpow m).obj) ⊗ G.obj) q))
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  have _ : IsNoetherian X := ⟨⟩
  have hmain : ∀ Z : Closeds X,
      ∀ (W : Scheme.{u}) [W.Over (Spec (.of K))]
        (j : W ⟶ X) [IsClosedImmersion j] [j.IsOver (Spec (.of K))]
        (N : W.Modules) [N.IsCoherent],
        (((Scheme.Modules.pushforward j).obj N).annihilator
          (coherent_finiteSections ((Scheme.Modules.pushforward j).obj N))).support ≤ Z →
        ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf W), G.IsGloballyGenerated →
          ∀ q : ℕ, 0 < q →
            Subsingleton (Cohomology
              ((N ⊗ (((InvertibleSheaf.pullback j).obj A).zpow m).obj) ⊗ G.obj) q) := by
    intro Z
    induction Z using WellFoundedLT.induction with
    | ind Z ih =>
      intro W _ j _ _ N _ hsuppZ
      have _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian j
      have _ : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace j
      let ZW : Closeds W := ⟨j ⁻¹' (Z : Set X), Z.isClosed.preimage j.continuous⟩
      have hsuppZW : (N.annihilator (coherent_finiteSections N)).support ≤ ZW := by
        intro w hw
        have hjw : j w ∈ ((((Scheme.Modules.pushforward j).obj N).annihilator
            (coherent_finiteSections ((Scheme.Modules.pushforward j).obj N))).support
            : Set X) := by
          rw [support_annihilator_pushforward_closedImmersion j N
            (coherent_finiteSections N)
            (coherent_finiteSections ((Scheme.Modules.pushforward j).obj N))]
          exact ⟨w, hw, rfl⟩
        exact hsuppZ hjw
      -- Step A: reduce to `vanishingIdeal ZW ≤ Ann(N)` by filtering by powers of `vanishingIdeal`
      suffices hred : ∀ (P : W.Modules) [P.IsCoherent],
          Scheme.IdealSheafData.vanishingIdeal ZW ≤ P.annihilator (coherent_finiteSections P) →
          ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf W), G.IsGloballyGenerated →
            ∀ q : ℕ, 0 < q →
              Subsingleton (Cohomology
                ((P ⊗ (((InvertibleSheaf.pullback j).obj A).zpow m).obj) ⊗ G.obj) q) by
        obtain ⟨r, hr⟩ := exists_pow_vanishingIdeal_le_annihilator N hsuppZW
        exact fujita_vanishing_of_vanishingIdeal_pow ((InvertibleSheaf.pullback j).obj A) ZW
          hred r N hr
      -- Step B: prove for `P` with `vanishingIdeal ZW ≤ Ann(P)`
      intro P _ hP
      by_cases hZempty : (Z : Set X) = ∅
      · have hZWbot : ZW = ⊥ := SetLike.ext' (by simp [ZW, hZempty])
        have htop : P.annihilator (coherent_finiteSections P) = ⊤ :=
          top_unique (by simpa [hZWbot] using hP)
        exact fujita_vanishing_of_annihilator_eq_top _ P (coherent_finiteSections P) htop
      by_cases hZirr : IsIrreducible (Z : Set X)
      · -- `Z` is irreducible: check whether `Z ⊆ Set.range j`
        by_cases hsub : (Z : Set X) ⊆ Set.range j
        · -- `ZW` is homeomorphic to `Z`, hence irreducible
          have hZW_irr : IsIrreducible (ZW : Set W) := by
            refine ⟨?_, ?_⟩
            · obtain ⟨x, hxZ⟩ := Set.nonempty_iff_ne_empty.mpr hZempty
              obtain ⟨w, rfl⟩ := hsub hxZ
              exact ⟨w, hxZ⟩
            · intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
              rw [j.isClosedEmbedding.isInducing.isOpen_iff] at hU₁ hU₂
              obtain ⟨V₁, hV₁, rfl⟩ := hU₁
              obtain ⟨V₂, hV₂, rfl⟩ := hU₂
              have hZ1 : ((Z : Set X) ∩ V₁).Nonempty := by
                obtain ⟨w, hwZ, hwV⟩ := hne₁; exact ⟨j w, hwZ, hwV⟩
              have hZ2 : ((Z : Set X) ∩ V₂).Nonempty := by
                obtain ⟨w, hwZ, hwV⟩ := hne₂; exact ⟨j w, hwZ, hwV⟩
              obtain ⟨x, hxZ, hxV₁, hxV₂⟩ := hZirr.2 V₁ V₂ hV₁ hV₂ hZ1 hZ2
              obtain ⟨w, rfl⟩ := hsub hxZ
              exact ⟨w, hxZ, hxV₁, hxV₂⟩
          let IZ := Scheme.IdealSheafData.vanishingIdeal ZW
          let Y := IZ.subscheme
          let ιY : Y ⟶ W := IZ.subschemeι
          let _ : Y.Over (Spec (.of K)) := ⟨ιY ≫ W ↘ Spec (.of K)⟩
          have _ : ιY.IsOver (Spec (.of K)) := ⟨rfl⟩
          have _ : (ιY ≫ j).IsOver (Spec (.of K)) := inferInstance
          have _ : IsIntegral Y :=
            Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZW_irr
          have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian ιY
          have _ : ((Scheme.Modules.pullback ιY).obj P).IsCoherent :=
            Scheme.Modules.instIsCoherentPullbackObj ιY P
          have hIsoP : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction ιY).unit.app P) :=
            Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator ιY P fun U ↦ by
              rw [IZ.ker_subschemeι]
              have hPU := hP U
              rwa [Scheme.Modules.annihilator_ideal] at hPU
          let eP : P ≅ (Scheme.Modules.pushforward ιY).obj ((Scheme.Modules.pullback ιY).obj P) :=
            asIso ((Scheme.Modules.pullbackPushforwardAdjunction ιY).unit.app P)
          rw [fujita_vanishing_congr_module _ eP]
          refine fujita_vanishing_of_closedImmersion ιY _ _ ?_
          have hclA : LineBundleClass.mk
                ((InvertibleSheaf.pullback ιY).obj ((InvertibleSheaf.pullback j).obj A)) =
              LineBundleClass.mk ((InvertibleSheaf.pullback (ιY ≫ j)).obj A) := by
            rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
              ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
          rw [fujita_vanishing_congr_lineBundle hclA]
          refine hstep Y (ιY ≫ j) (fun C _ hC_lt ↦ ?_) ((Scheme.Modules.pullback ιY).obj P)
          let Z' : Closeds X :=
            (((Scheme.Modules.pushforward (ιY ≫ j)).obj C).annihilator
              (coherent_finiteSections _)).support
          have hZ'_lt : Z' < Z := by
            have hrange : Set.range (ιY ≫ j) = (Z : Set X) := by
              ext x
              simp only [Set.mem_range, Scheme.Hom.comp_apply]
              constructor
              · rintro ⟨y, rfl⟩
                have hy : ιY y ∈ (ZW : Set W) := by
                  have h1 : ιY y ∈ Set.range ιY := ⟨y, rfl⟩
                  rwa [IZ.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
                exact hy
              · intro hxZ
                obtain ⟨w, rfl⟩ := hsub hxZ
                have hw : w ∈ Set.range ιY := by
                  rw [IZ.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
                  exact hxZ
                obtain ⟨y, rfl⟩ := hw
                exact ⟨y, rfl⟩
            have hZ'eq : (Z' : Set X) =
                (ιY ≫ j) '' ((C.annihilator (coherent_finiteSections C)).support : Set Y) :=
              support_annihilator_pushforward_closedImmersion (ιY ≫ j) C
                (coherent_finiteSections C) (coherent_finiteSections _)
            have hle : Z' ≤ Z := by
              intro x hx
              rw [← SetLike.mem_coe, hZ'eq] at hx
              obtain ⟨y, -, rfl⟩ := hx
              change (ιY ≫ j) y ∈ (Z : Set X)
              rw [← hrange]
              exact ⟨y, rfl⟩
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            have hne : (C.annihilator (coherent_finiteSections C)).support ≠ ⊤ := hC_lt.ne
            apply hne
            refine top_unique fun y _ ↦ ?_
            have hmem : (ιY ≫ j) y ∈ (Z' : Set X) := by
              rw [heq, ← hrange]; exact ⟨y, rfl⟩
            rw [hZ'eq] at hmem
            obtain ⟨y', hy', hyy'⟩ := hmem
            exact (ιY ≫ j).isClosedEmbedding.injective hyy' ▸ hy'
          exact ih Z' hZ'_lt Y (ιY ≫ j) C le_rfl
        · -- `Z` is not contained in `Set.range j`: replace `Z` by `Z ⊓ range j < Z`
          let Z' : Closeds X := Z ⊓ ⟨Set.range j, j.isClosedEmbedding.isClosed_range⟩
          have hZ'_lt : Z' < Z := lt_of_le_of_ne inf_le_left fun heq ↦ hsub fun x hx ↦
            (show x ∈ (Z' : Set X) from heq.symm ▸ hx).2
          have hsuppP : (((Scheme.Modules.pushforward j).obj P).annihilator
              (coherent_finiteSections _)).support ≤ Z' := by
            intro x hx
            rw [← SetLike.mem_coe, support_annihilator_pushforward_closedImmersion j P
              (coherent_finiteSections P) (coherent_finiteSections _)] at hx
            obtain ⟨w, hw, rfl⟩ := hx
            have hwZ : w ∈ ZW := by
              change w ∈ (ZW : Set W)
              rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal]
              exact Scheme.IdealSheafData.support_antitone hP hw
            exact ⟨hwZ, ⟨w, rfl⟩⟩
          exact ih Z' hZ'_lt W j P hsuppP
      · -- `Z` is nonempty and reducible: split `Z = Z₁ ⊔ Z₂` with `Z₁ < Z` and `Z₂ < Z`
        have hnotpre : ¬ IsPreirreducible (Z : Set X) := fun hpre ↦
          hZirr ⟨Set.nonempty_iff_ne_empty.mpr hZempty, hpre⟩
        rw [isPreirreducible_iff_isClosed_union_isClosed] at hnotpre
        push Not at hnotpre
        obtain ⟨F₁, F₂, hF₁, hF₂, hZF, hnot₁, hnot₂⟩ := hnotpre
        let Z₁ : Closeds X := Z ⊓ ⟨F₁, hF₁⟩
        let Z₂ : Closeds X := Z ⊓ ⟨F₂, hF₂⟩
        have hZ₁_lt : Z₁ < Z := lt_of_le_of_ne inf_le_left fun heq ↦ hnot₁ fun x hx ↦
          (show x ∈ (Z₁ : Set X) from heq.symm ▸ hx).2
        have hZ₂_lt : Z₂ < Z := lt_of_le_of_ne inf_le_left fun heq ↦ hnot₂ fun x hx ↦
          (show x ∈ (Z₂ : Set X) from heq.symm ▸ hx).2
        have hZeq : Z = Z₁ ⊔ Z₂ := by
          ext x
          simp only [Z₁, Z₂, Closeds.coe_sup, Closeds.coe_inf, Set.mem_union, Set.mem_inter_iff,
            Closeds.coe_mk]
          exact ⟨fun hx ↦ (hZF hx).imp (fun h1 ↦ ⟨hx, h1⟩) (fun h2 ↦ ⟨hx, h2⟩),
            fun h ↦ h.elim And.left And.left⟩
        let ZW₁ : Closeds W := ⟨j ⁻¹' (Z₁ : Set X), Z₁.isClosed.preimage j.continuous⟩
        let ZW₂ : Closeds W := ⟨j ⁻¹' (Z₂ : Set X), Z₂.isClosed.preimage j.continuous⟩
        have hZWeq : ZW = ZW₁ ⊔ ZW₂ := by
          ext w
          change j w ∈ (Z : Set X) ↔ j w ∈ (Z₁ : Set X) ∪ (Z₂ : Set X)
          rw [hZeq]; rfl
        let I₁ := Scheme.IdealSheafData.vanishingIdeal ZW₁
        let I₂ := Scheme.IdealSheafData.vanishingIdeal ZW₂
        have hmul : I₂ * I₁ ≤ P.annihilator (coherent_finiteSections P) := by
          refine le_trans ?_ hP
          rw [hZWeq, Scheme.IdealSheafData.vanishingIdeal_sup]
          exact le_inf (fun _ ↦ Ideal.mul_le_right) (fun _ ↦ Ideal.mul_le_left)
        let ι₁ := I₁.subschemeι
        let Q₁ : W.Modules :=
          (Scheme.Modules.pushforward ι₁).obj ((Scheme.Modules.pullback ι₁).obj P)
        let η₁ : P ⟶ Q₁ := (Scheme.Modules.pullbackPushforwardAdjunction ι₁).unit.app P
        have hη₁ : Epi η₁ := epi_unit_pushforward_pullback ι₁ P
        have _ : IsLocallyNoetherian I₁.subscheme := LocallyOfFiniteType.isLocallyNoetherian ι₁
        have _ : ((Scheme.Modules.pullback ι₁).obj P).IsCoherent :=
          Scheme.Modules.instIsCoherentPullbackObj ι₁ P
        have _ : Q₁.IsCoherent := Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite ι₁ _
        let K₁ : W.Modules := kernel η₁
        have _ : K₁.IsCoherent := Scheme.Modules.instIsCoherentKernel η₁
        let S : ShortComplex W.Modules := ShortComplex.mk (kernel.ι η₁) η₁ (kernel.condition η₁)
        have hS : S.ShortExact :=
          ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η₁))
            inferInstance hη₁
        have hK_supp : (((Scheme.Modules.pushforward j).obj K₁).annihilator
            (coherent_finiteSections _)).support ≤ Z₂ := by
          intro x hx
          rw [← SetLike.mem_coe, support_annihilator_pushforward_closedImmersion j K₁
            (coherent_finiteSections K₁) (coherent_finiteSections _)] at hx
          obtain ⟨w, hw, rfl⟩ := hx
          have hI₂_le : I₂ ≤ K₁.annihilator (coherent_finiteSections K₁) := by
            intro U
            rw [Scheme.Modules.annihilator_ideal]
            refine annihilator_kernel_unit_of_mul_ker_le ι₁ P I₂ (fun V ↦ ?_) U
            rw [I₁.ker_subschemeι]
            have hmulV := hmul V
            rwa [Scheme.Modules.annihilator_ideal] at hmulV
          have hw₂ : w ∈ ZW₂ := by
            change w ∈ (ZW₂ : Set W)
            rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal]
            exact Scheme.IdealSheafData.support_antitone hI₂_le hw
          exact hw₂
        have hQ_supp : (((Scheme.Modules.pushforward j).obj Q₁).annihilator
            (coherent_finiteSections _)).support ≤ Z₁ := by
          intro x hx
          rw [← SetLike.mem_coe, support_annihilator_pushforward_closedImmersion j Q₁
            (coherent_finiteSections Q₁) (coherent_finiteSections _)] at hx
          obtain ⟨w, hw, rfl⟩ := hx
          have hI₁_le : I₁ ≤ Q₁.annihilator (coherent_finiteSections Q₁) :=
            I₁.ker_subschemeι.symm.trans_le
              (Scheme.Modules.ker_le_annihilator_of_iso_pushforward
                (coherent_finiteSections Q₁) ι₁ (Iso.refl _))
          have hw₁ : w ∈ ZW₁ := by
            change w ∈ (ZW₁ : Set W)
            rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal]
            exact Scheme.IdealSheafData.support_antitone hI₁_le hw
          exact hw₁
        have h1 := ih Z₂ hZ₂_lt W j K₁ hK_supp
        have h3 := ih Z₁ hZ₁_lt W j Q₁ hQ_supp
        exact @fujita_vanishing_of_shortExact W ((InvertibleSheaf.pullback j).obj A) S hS h1 h3
  have hcl : LineBundleClass.mk ((InvertibleSheaf.pullback (𝟙 X)).obj A) =
      LineBundleClass.mk A := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_id]
  rw [← fujita_vanishing_congr_lineBundle hcl M]
  exact hmain ⊤ X (𝟙 X) M le_top

/-- On a closed subscheme `i : Y ↪ Proj (Sym_K (Fin (n+1) → K))` with `A = i^* 𝒪(1)`, uniform
globally generated vanishing in degree `q` for `𝒪_Y` together with uniform vanishing in degree
`q + 1` for all coherent sheaves on `Y` implies uniform vanishing in degree `q` for every coherent
sheaf on `Y`. -/
theorem fujita_vanishing_at_deg_of_structureSheaf {K : Type u} [Field K] {n : ℕ}
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (i : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)))
    [IsClosedImmersion i]
    (A : InvertibleSheaf Y)
    (hA : LineBundleClass.mk A =
      LineBundleClass.pullback i (LineBundleClass.mk (symTwistingOne K (Fin (n + 1) → K))))
    (q : ℕ)
    (hnext : ∀ (N : Y.Modules) [N.IsCoherent],
      ∃ m₁ : ℤ, ∀ m : ℤ, m₁ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
        Subsingleton (Cohomology ((N ⊗ (A.zpow m).obj) ⊗ G.obj) (q + 1)))
    (hO : ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
      Subsingleton (Cohomology ((𝟙_ Y.Modules ⊗ (A.zpow m).obj) ⊗ G.obj) q))
    (M : Y.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
      Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  let b := Pi.basisFun K (Fin (n + 1))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)
  let P := Proj 𝒜
  have _ : IsLocallyNoetherian P := by
    have _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K))
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian i
  have _ : HasFiniteBiproducts P.Modules := Abelian.hasFiniteBiproducts
  have _ : HasFiniteBiproducts Y.Modules := Abelian.hasFiniteBiproducts
  have _ : ((Scheme.Modules.pushforward i).obj M).IsCoherent :=
    Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite i M
  have hfin_sec (j : Fin (n + 1)) :
      Module.Finite Γ(P, Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K (Fin (n + 1) → K) (b j)))
        Γ((Scheme.Modules.pushforward i).obj M,
          Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K (Fin (n + 1) → K) (b j))) := by
    have haff := Proj.isAffineOpen_basicOpen 𝒜
      (SymmetricAlgebra.ι K (Fin (n + 1) → K) (b j))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K) (b j)) one_pos
    exact (Scheme.Modules.isCoherent_sections_of_isAffineOpen _ _ haff).toFinite
  obtain ⟨a, s, p, hp⟩ := Proj.exists_epi_biproduct_twistingSheaf
    (fun j ↦ SymmetricAlgebra.ι K (Fin (n + 1) → K) (b j))
    (fun j ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K) (b j))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) b b.span_eq)
    ((Scheme.Modules.pushforward i).obj M) hfin_sec
  let E : P.Modules := ⨁ fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))
  let p' : (Scheme.Modules.pullback i).obj E ⟶ M :=
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv E M).symm p
  have hp_fac : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app E ≫
      (Scheme.Modules.pushforward i).map p' = p := by
    change ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv E M) p' = p
    exact ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv E M).apply_symm_apply p
  have hEpiPush : Epi ((Scheme.Modules.pushforward i).map p') :=
    epi_of_epi_fac hp_fac
  have hTaCoh : (Proj.twistingSheaf 𝒜 (-(a : ℤ))).IsCoherent := by
    let Fa : _root_.SheafOfModules P.ringCatSheaf := Proj.twistingSheaf 𝒜 (-(a : ℤ))
    have _ : (Proj.twistingSheaf 𝒜 (-(a : ℤ))).IsFiniteType := inferInstanceAs Fa.IsFiniteType
    have _ : (Proj.twistingSheaf 𝒜 (-(a : ℤ))).IsQuasicoherent := inferInstance
    exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
      ⟨inferInstance, inferInstance⟩
  have _ : E.IsCoherent :=
    (Scheme.Modules.isCoherent P).prop_of_isLimit
      (biproduct.isLimit (fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))))
      fun _ ↦ hTaCoh
  have _ : ((Scheme.Modules.pullback i).obj E).IsCoherent :=
    Scheme.Modules.instIsCoherentPullbackObj i E
  have _ : ((Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj E)).IsQuasicoherent :=
    inferInstance
  have hp' : Epi p' := by
    have hloc : Sheaf.IsLocallySurjective
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y).map p') := by
      constructor
      intro V sec y hyV
      obtain ⟨U₀, hU₀, hpre⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
      have hiy : i y ∈ U₀ := by
        have : y ∈ i ⁻¹' U₀ := by rw [hpre]; exact hyV
        exact this
      obtain ⟨W, hW, hiyW, hWU₀⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨U₀, hU₀⟩) hiy
      have hpreW : i ⁻¹ᵁ W ≤ V := fun z hz ↦ by
        have : z ∈ i ⁻¹' U₀ := hWU₀ hz
        rwa [hpre] at this
      have hsurj := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen
        ((Scheme.Modules.pushforward i).map p') W hW
      obtain ⟨t, ht⟩ := hsurj (M.presheaf.map (homOfLE hpreW).op sec)
      exact ⟨i ⁻¹ᵁ W, homOfLE hpreW, ⟨t, ht⟩, hiyW⟩
    exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf Y).epi_of_epi_map
      (Sheaf.epi_of_isLocallySurjective _)
  let S : ShortComplex Y.Modules := ShortComplex.mk (kernel.ι p') p' (kernel.condition p')
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel p'))
      inferInstance hp'
  have _ : (kernel p').IsCoherent := Scheme.Modules.instIsCoherentKernel p'
  have hcovM : ⨆ v : Fin (n + 1) → K,
      Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K (Fin (n + 1) → K) v) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) id (by simp)
  have hpullTa : Nonempty ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (-(a : ℤ))) ≅
      (A.zpow (-(a : ℤ))).obj) := by
    let Oa : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 (-(a : ℤ)), inferInstance⟩
    have hOa : LineBundleClass.mk Oa =
        (LineBundleClass.mk (symTwistingOne K (Fin (n + 1) → K))) ^ (-(a : ℤ)) :=
      Proj.lineBundleClass_twistingSheaf_eq_zpow
        (SymmetricAlgebra.ι K (Fin (n + 1) → K))
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K))
        hcovM (-(a : ℤ))
    have hcl : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj Oa) =
        LineBundleClass.mk (A.zpow (-(a : ℤ))) := by
      rw [InvertibleSheaf.mk_zpow, hA, ← LineBundleClass.pullback_mk, hOa]
      simp only [← LineBundleClass.pullbackHom_apply, map_zpow]
    exact LineBundleClass.mk_eq_mk_iff.mp hcl
  obtain ⟨eTa⟩ := hpullTa
  -- Left-adjoint `pullback i` preserves finite biproducts
  let ePullE : (Scheme.Modules.pullback i).obj E ≅
      ⨁ fun _ : Fin s ↦ (A.zpow (-(a : ℤ))).obj :=
    (Scheme.Modules.pullback i).mapBiproduct (fun _ : Fin s ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) ≪≫
      biproduct.mapIso fun _ ↦ eTa
  obtain ⟨m₀, hm₀⟩ := hO
  have hE : ∃ m₂ : ℤ, ∀ m : ℤ, m₂ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
      Subsingleton (Cohomology
        ((((Scheme.Modules.pullback i).obj E) ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
    refine ⟨m₀ + (a : ℤ), fun m hm G hG ↦ ?_⟩
    let _ : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    obtain ⟨em⟩ := InvertibleSheaf.nonempty_tensor_zpow_iso A (-(a : ℤ)) m
    let eBip : (((Scheme.Modules.pullback i).obj E) ⊗ (A.zpow m).obj) ⊗ G.obj ≅
        ⨁ fun _ : Fin s ↦ ((𝟙_ Y.Modules ⊗ (A.zpow (-(a : ℤ) + m)).obj) ⊗ G.obj) :=
      whiskerRightIso
        (whiskerRightIso ePullE (A.zpow m).obj ≪≫
          rightDistributor (fun _ : Fin s ↦ (A.zpow (-(a : ℤ))).obj) (A.zpow m).obj) G.obj ≪≫
        rightDistributor (fun _ : Fin s ↦ (A.zpow (-(a : ℤ))).obj ⊗ (A.zpow m).obj) G.obj ≪≫
        biproduct.mapIso fun _ ↦
          whiskerRightIso (em ≪≫ (λ_ (A.zpow (-(a : ℤ) + m)).obj).symm) G.obj
    rw [fujita_subsingleton_cohomology_congr eBip q]
    have hbp := Scheme.Modules.cohomologyBiproductLinearEquiv K
      (fun _ : Fin s ↦ ((𝟙_ Y.Modules ⊗ (A.zpow (-(a : ℤ) + m)).obj) ⊗ G.obj)) q
    have _ : ∀ _ : Fin s,
        Subsingleton (Cohomology ((𝟙_ Y.Modules ⊗ (A.zpow (-(a : ℤ) + m)).obj) ⊗ G.obj) q) :=
      fun _ ↦ hm₀ (-(a : ℤ) + m) (by omega) G hG
    exact hbp.toEquiv.subsingleton_congr.mpr inferInstance
  exact fujita_vanishing_at_deg_of_shortExact_X₃ A hS q hE (hnext (kernel p'))

end Devissage


end AlgebraicGeometry
