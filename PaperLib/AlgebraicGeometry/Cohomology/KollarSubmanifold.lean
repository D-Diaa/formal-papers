/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarSubmanifoldBase

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Hyperplane
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Complex Submanifold Structure of Smooth Projective Varieties over `ℂ`

Building on `PaperLib.AlgebraicGeometry.Cohomology.KollarSubmanifoldBase`, this file proves
that every closed immersion `j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of relative
dimension `d` over `Spec ℂ` induces a holomorphic closed immersion into
`TauCeti.ComplexProjectiveSpace n` with:

1. Injective complex differentials `injective_mfderiv_projectiveSubmanifoldMap` at every point.
2. A canonical Kähler form `projectiveSubmanifoldKahlerForm` obtained by pulling back the
   Fubini–Study Kähler form along `projectiveSubmanifoldMap j`.
3. Surjective stalk maps `surjective_stalkMap_projectiveSubmanifoldLRSHom` whose kernels equal the
   image of `RingHom.ker (j.stalkMap p.toScheme).hom` under `(projectiveSpaceComparison n).stalkMap`
   (`ker_stalkMap_projectiveSubmanifoldLRSHom`).
-/

public section

open CategoryTheory Filter Opposite TopologicalSpace Topology
open scoped ContDiff Manifold Matrix TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

attribute [local instance] Scheme.Analytification.globalSectionsAlgebra
attribute [local instance] LocalSmoothChart.instFintypeι LocalSmoothChart.instFintypeσ
  LocalSmoothChart.instDecEqι LocalSmoothChart.instDecEqσ

noncomputable section

/-! ### 4. Immersion, Kähler form, and analytic–algebraic stalk comparison for closed immersions -/

section ClosedImmersionProperties

open IsManifold

/-- The `k`-th normal coordinate germ `(u, y) ↦ y k` at `(u₀, 0)` in `(Fin d → ℂ) × (Fin m → ℂ)`. -/
private noncomputable def normalCoordGerm {d m : ℕ} (u₀ : Fin d → ℂ) (k : Fin m) :
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, (Fin d → ℂ) × (Fin m → ℂ))
      ((Fin d → ℂ) × (Fin m → ℂ))).presheaf.stalk (u₀, (0 : Fin m → ℂ)) :=
  (OpenPartialHomeomorph.refl _).holomorphicLinearCoordinateGerm
    (by
      simpa using chart_mem_maximalAtlas (I := 𝓘(ℂ, (Fin d → ℂ) × (Fin m → ℂ)))
        (n := ω) (u₀, (0 : Fin m → ℂ)))
    (u₀, (0 : Fin m → ℂ))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) k).comp
      (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin m → ℂ)))
    (show (u₀, (0 : Fin m → ℂ)) ∈ (OpenPartialHomeomorph.refl _).source from Set.mem_univ _)

private lemma toFilterGerm_normalCoordGerm {d m : ℕ} (u₀ : Fin d → ℂ) (k : Fin m) :
    TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, (Fin d → ℂ) × (Fin m → ℂ))
      ((Fin d → ℂ) × (Fin m → ℂ)) (u₀, (0 : Fin m → ℂ)) (𝓝 (u₀, (0 : Fin m → ℂ))) le_rfl
      (normalCoordGerm u₀ k) = ↑(fun z : (Fin d → ℂ) × (Fin m → ℂ) ↦ z.2 k) := by
  rw [normalCoordGerm, OpenPartialHomeomorph.toFilterGerm_holomorphicLinearCoordinateGerm]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by simp)

private lemma toFilterGerm_stalkPullback_cast {E E' : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    {f : M → N} {a : M} {b : N} (hf : ∀ᶠ y in 𝓝 a, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f y)
    (hab : f a = b) (s : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E') N).presheaf.stalk b) :
    TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, E) M a (𝓝 a) le_rfl
      ((show (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E') N).presheaf.stalk b →+*
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E) M).presheaf.stalk a from
        hab ▸ TauCeti.holomorphicStructureSheaf.stalkPullback hf) s) =
    (TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, E') N b (𝓝 b) le_rfl s).compTendsto
      f (hab ▸ hf.self_of_nhds.continuousAt.tendsto) := by
  cases hab; exact TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPullback hf s

/-- Under `smoothStalkIso`, the stalk map of `ChartedSpace.locallyRingedSpaceMap` corresponds to
`TauCeti.holomorphicStructureSheaf.stalkPullback`. -/
private lemma smoothStalkIso_stalkMap_locallyRingedSpaceMap {E E' : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ω N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) (x : M)
    (s : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E') N).presheaf.stalk (f x)) :
    ((ChartedSpace.locallyRingedSpaceMap f (hf.of_le le_top)).stalkMap x).hom
        ((TauCeti.holomorphicStructureSheaf.smoothStalkIso 𝓘(ℂ, E') N (f x)).hom s) =
      (TauCeti.holomorphicStructureSheaf.smoothStalkIso 𝓘(ℂ, E) M x).hom
        (TauCeti.holomorphicStructureSheaf.stalkPullback (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, E'))
          (Eventually.of_forall fun _ ↦ hf.contMDiffAt) s) := by
  obtain ⟨U, hfx, t, rfl⟩ :=
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E') N).presheaf.exists_germ_eq s
  rw [TauCeti.holomorphicStructureSheaf.stalkPullback_eq_stalkPrecomp f hf x,
    TauCeti.holomorphicStructureSheaf.stalkPrecomp_germ 𝓘(ℂ, E) M f hf x U hfx t]
  have hL := TauCeti.holomorphicStructureSheaf.smoothStalkIso_hom_germ (I := 𝓘(ℂ, E')) (X := N)
    (f x) U hfx t
  have hR := TauCeti.holomorphicStructureSheaf.smoothStalkIso_hom_germ (I := 𝓘(ℂ, E)) (X := M)
    x ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) hfx
    (TauCeti.holomorphicStructureSheaf.precomp 𝓘(ℂ, E) M f hf (op U) t)
  rw [hL, hR]
  have hstalk := LocallyRingedSpace.stalkMap_germ_apply
    (ChartedSpace.locallyRingedSpaceMap f (hf.of_le le_top)) U x hfx
    (TauCeti.holomorphicStructureSheaf.smoothSectionsEquiv 𝓘(ℂ, E') N U t)
  refine hstalk.trans (congrArg _ (ContMDiffMap.ext fun y ↦ ?_))
  have h1 := TauCeti.holomorphicStructureSheaf.smoothSectionsEquiv_apply (I := 𝓘(ℂ, E')) (X := N)
    U t ⟨f y.1, y.2⟩
  have h2 := TauCeti.holomorphicStructureSheaf.smoothSectionsEquiv_apply (I := 𝓘(ℂ, E)) (X := M)
    ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)
    (TauCeti.holomorphicStructureSheaf.precomp 𝓘(ℂ, E) M f hf (op U) t) y
  have h3 := TauCeti.holomorphicStructureSheaf.precomp_apply 𝓘(ℂ, E) M f hf (op U) t y
  exact h1.trans (h3.symm.trans h2.symm)

/-- A holomorphic germ on `(Fin d → ℂ) × (Fin m → ℂ)` at `(u₀, 0)` that vanishes on
`u ↦ (u, 0)` belongs to the ideal generated by the `m` normal coordinate germs. -/
private lemma mem_ideal_span_coordGerms_of_stalkPullback_zero {d : ℕ} (u₀ : Fin d → ℂ) :
    ∀ (m : ℕ) (t : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, (Fin d → ℂ) × (Fin m → ℂ))
        ((Fin d → ℂ) × (Fin m → ℂ))).presheaf.stalk (u₀, (0 : Fin m → ℂ))),
      TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, (Fin d → ℂ) × (Fin m → ℂ)))
        (f := fun u : Fin d → ℂ ↦ (u, (0 : Fin m → ℂ)))
        (Eventually.of_forall fun _ ↦ (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
        t = 0 →
      t ∈ Ideal.span (Set.range (normalCoordGerm (m := m) u₀)) := by
  intro m
  induction m with
  | zero =>
    intro t ht
    have hbij := TauCeti.holomorphicStructureSheaf.stalkPullback_bijective
      (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, (Fin d → ℂ) × (Fin 0 → ℂ)))
      (f := fun u : Fin d → ℂ ↦ (u, (0 : Fin 0 → ℂ))) (a := u₀)
      (Eventually.of_forall fun _ ↦ (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
      (g := Prod.fst) (Eventually.of_forall fun _ ↦ contDiff_fst.contMDiff.contMDiffAt)
      (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _))
    have ht0 : t = 0 := hbij.1 (ht.trans (map_zero _).symm)
    rw [ht0]; exact Ideal.zero_mem _
  | succ m ih =>
    intro t ht
    let E₀ := (Fin d → ℂ) × (Fin m → ℂ)
    let E₁ := (Fin d → ℂ) × (Fin (m + 1) → ℂ)
    let fwd : E₁ →L[ℂ] E₀ × ℂ :=
      ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin (m + 1) → ℂ)).prod
        (ContinuousLinearMap.pi fun k : Fin m ↦
          (ContinuousLinearMap.proj (R := ℂ) k.castSucc).comp
            (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin (m + 1) → ℂ)))).prod
        ((ContinuousLinearMap.proj (R := ℂ) (Fin.last m)).comp
          (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin (m + 1) → ℂ)))
    let bwd : E₀ × ℂ →L[ℂ] E₁ :=
      ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin m → ℂ)).comp
        (ContinuousLinearMap.fst ℂ E₀ ℂ)).prod
        (ContinuousLinearMap.pi fun k : Fin (m + 1) ↦
          Fin.lastCases (motive := fun _ ↦ E₀ × ℂ →L[ℂ] ℂ)
            (ContinuousLinearMap.snd ℂ E₀ ℂ)
            (fun j ↦ (ContinuousLinearMap.proj (R := ℂ) j).comp
              ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin m → ℂ)).comp
                (ContinuousLinearMap.fst ℂ E₀ ℂ))) k)
    have hbwd_snd (u : Fin d → ℂ) (y : Fin m → ℂ) (c : ℂ) (k : Fin (m + 1)) :
        (bwd ((u, y), c)).2 k =
          Fin.lastCases (motive := fun _ ↦ ℂ) c (fun j ↦ y j) k := by
      change (Fin.lastCases (motive := fun _ ↦ E₀ × ℂ →L[ℂ] ℂ)
        (ContinuousLinearMap.snd ℂ E₀ ℂ)
        (fun j ↦ (ContinuousLinearMap.proj (R := ℂ) j).comp
          ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin m → ℂ)).comp
            (ContinuousLinearMap.fst ℂ E₀ ℂ))) k) ((u, y), c) = _
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp
    have hbf : ∀ z : E₁, bwd (fwd z) = z := fun ⟨u, y⟩ ↦ by
      refine Prod.ext rfl (funext fun k ↦ ?_)
      change (bwd ((u, fun j : Fin m ↦ y j.castSucc), y (Fin.last m))).2 k = y k
      rw [hbwd_snd]
      refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
    have hbwd0 : bwd ((u₀, (0 : Fin m → ℂ)), (0 : ℂ)) = (u₀, (0 : Fin (m + 1) → ℂ)) := by
      refine Prod.ext rfl (funext fun k ↦ ?_)
      rw [hbwd_snd u₀ 0 0 k]
      refine Fin.lastCases (by simp) (fun _ ↦ by simp) k
    have hfwd0 : fwd (u₀, (0 : Fin (m + 1) → ℂ)) = ((u₀, (0 : Fin m → ℂ)), (0 : ℂ)) := by
      refine Prod.ext (Prod.ext rfl (funext fun k ↦ ?_)) ?_
      · change (0 : Fin (m + 1) → ℂ) k.castSucc = 0; rfl
      · change (0 : Fin (m + 1) → ℂ) (Fin.last m) = 0; rfl
    let pbBwd : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E₁) E₁).presheaf.stalk
        (u₀, (0 : Fin (m + 1) → ℂ)) →+*
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E₀ × ℂ) (E₀ × ℂ)).presheaf.stalk
          ((u₀, (0 : Fin m → ℂ)), (0 : ℂ)) :=
      hbwd0 ▸ TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, E₀ × ℂ)) (J := 𝓘(ℂ, E₁)) (f := bwd) (a := ((u₀, 0), 0))
        (Eventually.of_forall fun _ ↦ bwd.contDiff.contMDiff.contMDiffAt)
    let pbFwd : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E₀ × ℂ) (E₀ × ℂ)).presheaf.stalk
        ((u₀, (0 : Fin m → ℂ)), (0 : ℂ)) →+*
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E₁) E₁).presheaf.stalk
          (u₀, (0 : Fin (m + 1) → ℂ)) :=
      hfwd0 ▸ TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, E₁)) (J := 𝓘(ℂ, E₀ × ℂ)) (f := fwd) (a := (u₀, 0))
        (Eventually.of_forall fun _ ↦ fwd.contDiff.contMDiff.contMDiffAt)
    have htoFG_bwd := toFilterGerm_stalkPullback_cast
      (f := bwd) (a := ((u₀, (0 : Fin m → ℂ)), (0 : ℂ)))
      (Eventually.of_forall fun _ ↦ bwd.contDiff.contMDiff.contMDiffAt) hbwd0
    have htoFG_fwd := toFilterGerm_stalkPullback_cast
      (f := fwd) (a := (u₀, (0 : Fin (m + 1) → ℂ)))
      (Eventually.of_forall fun _ ↦ fwd.contDiff.contMDiff.contMDiffAt) hfwd0
    have hinv_t : pbFwd (pbBwd t) = t := by
      apply TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective
        (u₀, (0 : Fin (m + 1) → ℂ))
      obtain ⟨φ, -, hφ⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq
        (u₀, (0 : Fin (m + 1) → ℂ)) t
      rw [htoFG_fwd, htoFG_bwd, hφ _ le_rfl, Germ.coe_compTendsto, Germ.coe_compTendsto,
        Germ.coe_eq]
      exact Eventually.of_forall fun z ↦ congrArg φ (hbf z)
    let t₁ := pbBwd t
    let r₁ := TauCeti.holomorphicStructureSheaf.restrictHyperplane (u₀, (0 : Fin m → ℂ)) 0 t₁
    have hr₁_zero : TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, E₀))
        (f := fun u : Fin d → ℂ ↦ (u, (0 : Fin m → ℂ)))
        (Eventually.of_forall fun _ ↦ (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
        r₁ = 0 := by
      apply TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective u₀
      rw [TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPullback,
        TauCeti.holomorphicStructureSheaf.toFilterGerm_restrictHyperplane, htoFG_bwd]
      have h0 := congrArg (TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Fin d → ℂ)
        (Fin d → ℂ) u₀ (𝓝 u₀) le_rfl) ht
      rw [TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPullback] at h0
      rw [← h0]; clear h0
      obtain ⟨φ, -, hφ⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq
        (u₀, (0 : Fin (m + 1) → ℂ)) t
      rw [hφ _ le_rfl, Germ.coe_compTendsto, Germ.coe_compTendsto, Germ.coe_compTendsto,
        Germ.coe_compTendsto, Germ.coe_eq]
      refine Eventually.of_forall fun u ↦ congrArg φ ?_
      refine Prod.ext rfl (funext fun k ↦ ?_)
      rw [hbwd_snd]; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
    have hr₁_mem := ih r₁ hr₁_zero
    let liftFst := TauCeti.holomorphicStructureSheaf.stalkPrecomp 𝓘(ℂ, E₀ × ℂ) (E₀ × ℂ)
      Prod.fst contDiff_fst.contMDiff ((u₀, (0 : Fin m → ℂ)), (0 : ℂ))
    let a := liftFst r₁
    have hdiff_zero : TauCeti.holomorphicStructureSheaf.restrictHyperplane (u₀, (0 : Fin m → ℂ)) 0
        (t₁ - a) = 0 := by
      rw [map_sub, TauCeti.holomorphicStructureSheaf.restrictHyperplane_stalkPrecomp_fst, sub_self]
    obtain ⟨q, hq⟩ := (TauCeti.holomorphicStructureSheaf.restrictHyperplane_eq_zero_iff
      (u₀, (0 : Fin m → ℂ)) 0 (t₁ - a)).mp hdiff_zero
    have ha_mem : pbFwd a ∈ Ideal.span (Set.range (normalCoordGerm (m := m + 1) u₀)) := by
      have hmap : pbFwd a ∈ Ideal.map (pbFwd.comp liftFst) _ :=
        Ideal.mem_map_of_mem (pbFwd.comp liftFst) hr₁_mem
      rw [Ideal.map_span] at hmap
      refine Ideal.span_mono ?_ hmap
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨k.castSucc, TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective
        (u₀, (0 : Fin (m + 1) → ℂ)) ?_⟩
      rw [RingHom.comp_apply, htoFG_fwd,
        TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPrecomp,
        toFilterGerm_normalCoordGerm, toFilterGerm_normalCoordGerm,
        Germ.coe_compTendsto, Germ.coe_compTendsto, Germ.coe_eq]
      exact Eventually.of_forall fun ⟨_, _⟩ ↦ rfl
    have hlast_eq : pbFwd (TauCeti.holomorphicStructureSheaf.hyperplaneCoordinateGerm
        (u₀, (0 : Fin m → ℂ)) 0) = normalCoordGerm (m := m + 1) u₀ (Fin.last m) := by
      apply TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective
        (u₀, (0 : Fin (m + 1) → ℂ))
      rw [htoFG_fwd, toFilterGerm_normalCoordGerm,
        OpenPartialHomeomorph.toFilterGerm_holomorphicLinearCoordinateGerm,
        Germ.coe_compTendsto, Germ.coe_eq]
      exact Eventually.of_forall fun ⟨u, y⟩ ↦ by
        change (fwd (u, y)).2 - 0 = y (Fin.last m)
        rw [sub_zero]; rfl
    have ht_split : t = pbFwd a + pbFwd (TauCeti.holomorphicStructureSheaf.hyperplaneCoordinateGerm
        (u₀, (0 : Fin m → ℂ)) 0) * pbFwd q := by
      rw [← map_mul, ← hq, ← map_add, add_sub_cancel, ← hinv_t]
    rw [ht_split]
    refine Ideal.add_mem _ ha_mem ?_
    rw [hlast_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Fin.last m, rfl⟩)

/-- Clearing denominators in a polynomial `F ∈ MvPolynomial ι ℂ` after substituting
`X k ↦ A k / g ^ (m k)`. -/
private lemma exists_cleared_mvPolynomial_eval {ι : Type*} {n : ℕ} {R : Type*} [CommRing R]
    [Algebra ℂ R] (ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R) (g : MvPolynomial (Fin n) ℂ)
    (v : ι → R) (A : ι → MvPolynomial (Fin n) ℂ) (m : ι → ℕ)
    (hrel : ∀ k : ι, v k * (ψ g) ^ (m k) = ψ (A k)) (F : MvPolynomial ι ℂ) :
    ∃ (N : ℕ) (F' : MvPolynomial (Fin n) ℂ),
      ψ F' = (ψ g) ^ N * MvPolynomial.aeval v F ∧
      ∀ (w : Fin n → ℂ), MvPolynomial.eval w g ≠ 0 →
        MvPolynomial.eval w F' = (MvPolynomial.eval w g) ^ N *
          MvPolynomial.eval (fun k ↦ MvPolynomial.eval w (A k) / (MvPolynomial.eval w g) ^ (m k))
            F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, MvPolynomial.C a, by simp, fun _ _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨Np, Fp, hp1, hp2⟩ := hp
    obtain ⟨Nq, Fq, hq1, hq2⟩ := hq
    refine ⟨max Np Nq, g ^ (max Np Nq - Np) * Fp + g ^ (max Np Nq - Nq) * Fq, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hp1, hq1, map_add, mul_add]
      congr 1 <;>
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    · intro w hw
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hp2 w hw, hq2 w hw, map_add, mul_add]
      congr 1 <;>
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  | mul_X p k hp =>
    obtain ⟨Np, Fp, hp1, hp2⟩ := hp
    refine ⟨Np + m k, Fp * A k, ?_, ?_⟩
    · rw [map_mul, hp1, ← hrel k, map_mul, MvPolynomial.aeval_X, pow_add]; ring
    · intro w hw
      have hgk : (MvPolynomial.eval w g) ^ (m k) ≠ 0 := pow_ne_zero _ hw
      rw [map_mul, hp2 w hw, map_mul, MvPolynomial.eval_X, pow_add]
      field_simp [hgk]

/-- Local straightening data around `p₀ ∈ X.Analytification ℂ` for a closed immersion
`j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of relative dimension `d`. -/
private structure LocalClosedImmersionData {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {d n : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] (p₀ : X.Analytification ℂ) where
  i : Fin (n + 1)
  hi₀ : projectiveSubmanifoldMap j p₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen i
  L : LocalSmoothChart X d
  hp₀_src : p₀ ∈ L.chart.source
  V_le : L.V ≤ j ⁻¹ᵁ projectiveSpaceBasicOpen ℂ n i
  hd_le : d ≤ n
  leftInv : (Fin n → ℂ) → (Fin d → ℂ)
  contDiffAt_leftInv : ContDiffAt ℂ ω leftInv
    (TauCeti.ComplexProjectiveSpace.affineChart i (projectiveSubmanifoldMap j p₀))
  leftInv_comp : ∀ᶠ u in 𝓝 (L.chart p₀),
    leftInv (TauCeti.ComplexProjectiveSpace.affineChart i
      (projectiveSubmanifoldMap j (L.chart.symm u))) = u
  eqPolys : Fin (n - d) → MvPolynomial (Fin n) ℂ
  eqPolys_vanish_V : ∀ k : Fin (n - d),
    X.presheaf.map (homOfLE V_le).op
      (j.app (projectiveSpaceBasicOpen ℂ n i) (projectiveSpacePolySection i (eqPolys k))) = 0
  straighten : OpenPartialHomeomorph (Fin n → ℂ) ((Fin d → ℂ) × (Fin (n - d) → ℂ))
  w₀_mem_source :
    TauCeti.ComplexProjectiveSpace.affineChart i (projectiveSubmanifoldMap j p₀) ∈
      straighten.source
  contDiffOn_straighten : ContDiffOn ℂ ω straighten straighten.source
  contDiffOn_straighten_symm : ContDiffOn ℂ ω straighten.symm straighten.target
  straighten_eq : ∀ w ∈ straighten.source,
    straighten w = (leftInv w, fun k ↦ MvPolynomial.eval w (eqPolys k))

/-- Construct `LocalClosedImmersionData` at any point `p₀ ∈ X.Analytification ℂ`. -/
private lemma exists_localClosedImmersionData {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {d n : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j]
    (p₀ : X.Analytification ℂ) :
    Nonempty (LocalClosedImmersionData (d := d) j p₀) := by
  classical
  obtain ⟨i, hi₀⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen
    (projectiveSubmanifoldMap j p₀)
  let W := projectiveSpaceBasicOpen ℂ n i
  have hW : IsAffineOpen W := IsAffine.of_isIso (kollarChartIso n i).hom
  let U := j ⁻¹ᵁ W
  have hU : IsAffineOpen U := IsAffineHom.isAffine_preimage W hW
  have hp₀U : p₀.toScheme ∈ U := by
    change j.base p₀.toScheme ∈ W
    rw [← Scheme.Analytification.toScheme_analytificationMap,
      ← cpnToAnalytification_projectiveSubmanifoldMap j p₀]
    exact (cpnToAnalytification_toScheme_mem_basicOpen_iff _ i).mpr hi₀
  obtain ⟨U₀, _, V₀, hV₀, hpV₀, e₀, hstd₀⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := d) (f := X ↘ Spec (.of ℂ)) p₀.toScheme
  obtain ⟨h₀, hh₀_le, hpV₁⟩ := hV₀.exists_basicOpen_le (V := V₀ ⊓ U) ⟨p₀.toScheme, hpV₀, hp₀U⟩ hpV₀
  let V₁ := X.basicOpen h₀
  have hV₁ : IsAffineOpen V₁ := hV₀.basicOpen h₀
  have hV₁V₀ : V₁ ≤ V₀ := hh₀_le.trans inf_le_left
  have hV₁U : V₁ ≤ U := hh₀_le.trans inf_le_right
  obtain ⟨fU, hfU_le, hpV_fU⟩ := hU.exists_basicOpen_le (V := V₁) ⟨p₀.toScheme, hpV₁⟩ hp₀U
  let fV₁ : Γ(X, V₁) := X.presheaf.map (homOfLE hV₁U).op fU
  let V := X.basicOpen fV₁
  have hV_eq_fU : V = X.basicOpen fU := by
    dsimp only [V, fV₁]; rw [Scheme.basicOpen_res, inf_eq_right.mpr hfU_le]
  have hpV : p₀.toScheme ∈ V := hV_eq_fU ▸ hpV_fU
  have hV : IsAffineOpen V := hV₁.basicOpen fV₁
  have hVV₁ : V ≤ V₁ := X.basicOpen_le fV₁
  have hVU : V ≤ U := hVV₁.trans hV₁U
  have hstd₁ : RingHom.IsStandardSmoothOfRelativeDimension d
      ((X ↘ Spec (.of ℂ)).appLE U₀ V₁ (hV₁V₀.trans e₀)).hom := by
    have hcomp : (X ↘ Spec (.of ℂ)).appLE U₀ V₁ (hV₁V₀.trans e₀) =
        (X ↘ Spec (.of ℂ)).appLE U₀ V₀ e₀ ≫ X.presheaf.map (homOfLE hV₁V₀).op := by
      rw [Scheme.Hom.appLE_map]
    rw [hcomp, CommRingCat.hom_comp]
    have _ : IsLocalization.Away h₀ Γ(X, V₁) := hV₀.isLocalization_basicOpen h₀
    exact zero_add d ▸
      (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway h₀).comp hstd₀
  have hstdV : RingHom.IsStandardSmoothOfRelativeDimension d
      ((X ↘ Spec (.of ℂ)).appLE U₀ V ((hVV₁.trans hV₁V₀).trans e₀)).hom := by
    have hcomp : (X ↘ Spec (.of ℂ)).appLE U₀ V ((hVV₁.trans hV₁V₀).trans e₀) =
        (X ↘ Spec (.of ℂ)).appLE U₀ V₁ (hV₁V₀.trans e₀) ≫ X.presheaf.map (homOfLE hVV₁).op := by
      rw [Scheme.Hom.appLE_map]
    rw [hcomp, CommRingCat.hom_comp]
    have _ : IsLocalization.Away fV₁ Γ(X, V) := hV₁.isLocalization_basicOpen fV₁
    exact zero_add d ▸
      (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway fV₁).comp hstd₁
  have hSmV : Algebra.IsStandardSmoothOfRelativeDimension d ℂ Γ((V : Scheme.{0}), ⊤) :=
    isStandardSmoothOfRelativeDimension_globalSections_open hpV _ hstdV
  obtain ⟨ι, σ, hFinσ, hFinι, P, hdim⟩ := hSmV.out
  obtain ⟨q₀_V, hq₀_V⟩ : p₀ ∈ Set.range (V.ι.analytificationMap (K := ℂ)) := by
    rw [V.ι.range_analytificationMap_of_isOpenImmersion, Scheme.Opens.opensRange_ι]; exact hpV
  obtain ⟨L, hLV, hp₀_src⟩ := exists_localSmoothChart_of_submersivePresentation V hV P hdim q₀_V
  rw [hq₀_V] at hp₀_src
  have hVU_L : L.V ≤ U := hLV.symm ▸ hVU
  have hV_eq_fU_L : L.V = X.basicOpen fU := hLV.trans hV_eq_fU
  have hpV_L : p₀.toScheme ∈ L.V := hLV.symm ▸ hpV
  obtain ⟨q₀, hq₀⟩ : p₀ ∈ Set.range (L.V.ι.analytificationMap (K := ℂ)) := by
    rw [L.V.ι.range_analytificationMap_of_isOpenImmersion, Scheme.Opens.opensRange_ι]; exact hpV_L
  let polyHomW : MvPolynomial (Fin n) ℂ →+* Γ(projectiveSpace ℂ n, W) :=
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv ≫
      (kollarChartIso n i).hom.appTop ≫ W.topIso.hom).hom
  have hpoly_iso : IsIso ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv ≫
      (kollarChartIso n i).hom.appTop ≫ W.topIso.hom) := by
    have _ : IsIso (kollarChartIso n i).hom.appTop :=
      ⟨(kollarChartIso n i).inv.appTop,
        by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
    infer_instance
  have hpoly_surj : Function.Surjective polyHomW :=
    (ConcreteCategory.isIso_iff_bijective _).mp hpoly_iso |>.2
  let φU : MvPolynomial (Fin n) ℂ →+* Γ(X, U) := (j.app W).hom.comp polyHomW
  have hφU_surj : Function.Surjective φU := (j.app_surjective W hW).comp hpoly_surj
  obtain ⟨g, hg⟩ := hφU_surj fU
  let resV : Γ(X, U) ⟶ Γ((L.V : Scheme.{0}), ⊤) :=
    X.presheaf.map (homOfLE hVU_L).op ≫ L.V.topIso.inv
  let ψV_ring : MvPolynomial (Fin n) ℂ →+* Γ((L.V : Scheme.{0}), ⊤) := resV.hom.comp φU
  have hψV_C (c : ℂ) : ψV_ring (MvPolynomial.C c) = algebraMap ℂ Γ((L.V : Scheme.{0}), ⊤) c := by
    have hproj_over : ((kollarChartIso n i).hom ≫
        (Spec (.of (MvPolynomial (Fin n) ℂ)) ↘ Spec (.of ℂ))) =
        (W.ι ≫ (projectiveSpace ℂ n ↘ Spec (.of ℂ))) :=
      comp_over (kollarChartIso n i).hom (Spec (.of ℂ))
    have hspec_C : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv (MvPolynomial.C c) =
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
          (Spec (.of (MvPolynomial (Fin n) ℂ)) ↘ Spec (.of ℂ)).appTop) c := by
      have hnat' := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)) :
          CommRingCat.of ℂ ⟶ CommRingCat.of (MvPolynomial (Fin n) ℂ))
      exact ConcreteCategory.congr_hom hnat' c
    change resV (j.app W (W.topIso.hom ((kollarChartIso n i).hom.appTop
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv (MvPolynomial.C c))))) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (L.V.ι ≫ (X ↘ Spec (.of ℂ))).appTop) c
    rw [hspec_C]
    have htop1 : (kollarChartIso n i).hom.appTop
        (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
          (Spec (.of (MvPolynomial (Fin n) ℂ)) ↘ Spec (.of ℂ)).appTop) c) =
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
          (W.ι ≫ (projectiveSpace ℂ n ↘ Spec (.of ℂ))).appTop) c := by
      rw [← hproj_over, Scheme.Hom.comp_appTop]; rfl
    rw [htop1]
    have hW_top_le : W ≤ (projectiveSpace ℂ n ↘ Spec (.of ℂ)) ⁻¹ᵁ ⊤ := by simp
    have hW_top : W.topIso.hom (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        (W.ι ≫ (projectiveSpace ℂ n ↘ Spec (.of ℂ))).appTop) c) =
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
          (projectiveSpace ℂ n ↘ Spec (.of ℂ)).appLE ⊤ W hW_top_le) c := by
      have hcomm := Scheme.Hom.appLE_comp_appLE W.ι
        (projectiveSpace ℂ n ↘ Spec (.of ℂ)) ⊤ W ⊤ hW_top_le
        (fun _ _ ↦ by change W.ι _ ∈ W; exact Subtype.prop _)
      rw [← opens_topIso_inv_eq_appLE W, appLE_top_top] at hcomm
      have h2 := congrArg (fun f ↦ ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f ≫ W.topIso.hom) c) hcomm
      rw [Category.assoc, W.topIso.inv_hom_id, Category.comp_id] at h2
      exact h2.symm
    rw [hW_top]
    have hcomp2 : (projectiveSpace ℂ n ↘ Spec (.of ℂ)).appLE ⊤ W hW_top_le ≫
        j.app W ≫ resV = (L.V.ι ≫ (X ↘ Spec (.of ℂ))).appTop := by
      have hres : j.app W ≫ X.presheaf.map (homOfLE hVU_L).op = j.appLE W L.V hVU_L := rfl
      dsimp only [resV]
      rw [← Category.assoc (j.app W), hres, ← Category.assoc, Scheme.Hom.appLE_comp_appLE,
        opens_topIso_inv_eq_appLE L.V, Scheme.Hom.appLE_comp_appLE, appLE_top_top]
      congr 1; rw [comp_over j (Spec (.of ℂ))]
    exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ·) hcomp2) c
  let ψV : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ((L.V : Scheme.{0}), ⊤) :=
    { ψV_ring with commutes' := hψV_C }
  -- Evaluate `ψV F` at any `q ∈ L.V(ℂ)`.
  have heval_ψV (q : (L.V : Scheme.{0}).Analytification ℂ) (F : MvPolynomial (Fin n) ℂ) :
      q.evalTop (ψV F) = MvPolynomial.eval
        (TauCeti.ComplexProjectiveSpace.affineChart i
          (projectiveSubmanifoldMap j (L.V.ι.analytificationMap q))) F := by
    let p := L.V.ι.analytificationMap q
    have hpV_mem : p.toScheme ∈ L.V := by
      rw [Scheme.Analytification.toScheme_analytificationMap]; exact q.toScheme.2
    have hpU_mem : p.toScheme ∈ U := hVU_L hpV_mem
    have hp_aff : projectiveSubmanifoldMap j p ∈ TauCeti.ComplexProjectiveSpace.affineOpen i := by
      rw [← cpnToAnalytification_toScheme_mem_basicOpen_iff,
        cpnToAnalytification_projectiveSubmanifoldMap,
        Scheme.Analytification.toScheme_analytificationMap]
      exact hpU_mem
    have htop_V : ⊤ ≤ p.hom ⁻¹ᵁ L.V :=
      Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hpV_mem
    have htop_U : ⊤ ≤ p.hom ⁻¹ᵁ U :=
      Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hpU_mem
    have htop_j : ⊤ ≤ (j.analytificationMap p).hom ⁻¹ᵁ W := by
      rw [Scheme.Hom.analytificationMap_hom]; exact htop_U
    have htop_q : ⊤ ≤ (cpnToAnalytification n (projectiveSubmanifoldMap j p)).hom ⁻¹ᵁ W := by
      rwa [cpnToAnalytification_projectiveSubmanifoldMap]
    rw [← evalSection_projectiveSpacePolySection i F hp_aff htop_q,
      evalSection_eq_of_eq (cpnToAnalytification_projectiveSubmanifoldMap j p) W htop_q htop_j,
      evalSection_analytificationMap j p W htop_j htop_U,
      ← Scheme.Analytification.evalSection_res hVU_L p htop_V htop_U,
      Scheme.Analytification.evalSection_apply, Scheme.Analytification.evalTop_apply]
    congr 1
    have hcomp := Scheme.Hom.appLE_comp_appLE q.hom L.V.ι L.V ⊤ ⊤
      (fun _ _ ↦ by change L.V.ι _ ∈ L.V; exact Subtype.prop _)
      (le_of_eq (Scheme.Hom.preimage_top _).symm)
    have h1 := ConcreteCategory.congr_hom hcomp
      (X.presheaf.map (homOfLE hVU_L).op (j.app W (projectiveSpacePolySection i F)))
    rw [← opens_topIso_inv_eq_appLE L.V, appLE_top_top, ConcreteCategory.comp_apply] at h1
    exact h1
  -- Clear denominators for each generator `L.P.val k` via `IsLocalization.Away fU`.
  have _ : IsLocalization.Away fU Γ(X, X.basicOpen fU) := hU.isLocalization_basicOpen fU
  have hex_A (k : L.ι) : ∃ (A : MvPolynomial (Fin n) ℂ) (m : ℕ),
      L.P.val k * (ψV g) ^ m = ψV A := by
    let x_b : Γ(X, X.basicOpen fU) :=
      X.presheaf.map (eqToHom hV_eq_fU_L.symm).op (L.V.topIso.hom (L.P.val k))
    obtain ⟨⟨aU, ⟨_, m, rfl⟩⟩, hmul⟩ := IsLocalization.surj (Submonoid.powers fU) x_b
    obtain ⟨A, hA⟩ := hφU_surj aU
    refine ⟨A, m, ?_⟩
    have h1 := congrArg (L.V.topIso.inv ∘ X.presheaf.map (eqToHom hV_eq_fU_L).op) hmul
    have hnat_map (r : Γ(X, U)) :
        X.presheaf.map (eqToHom hV_eq_fU_L).op (algebraMap Γ(X, U) Γ(X, X.basicOpen fU) r) =
        X.presheaf.map (homOfLE hVU_L).op r := by
      change (X.presheaf.map (homOfLE (X.basicOpen_le fU)).op ≫
        X.presheaf.map (eqToHom hV_eq_fU_L).op) r = _
      rw [← Functor.map_comp]; rfl
    have hxb : X.presheaf.map (eqToHom hV_eq_fU_L).op x_b = L.V.topIso.hom (L.P.val k) := by
      change (X.presheaf.map (eqToHom hV_eq_fU_L.symm).op ≫
        X.presheaf.map (eqToHom hV_eq_fU_L).op) _ = _
      rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    simp only [Function.comp_apply, map_mul, hxb, hnat_map] at h1
    change ((L.V.topIso.hom ≫ L.V.topIso.inv) (L.P.val k)) *
      (L.V.topIso.inv (X.presheaf.map (homOfLE hVU_L).op (fU ^ m))) =
      L.V.topIso.inv (X.presheaf.map (homOfLE hVU_L).op aU) at h1
    rw [L.V.topIso.hom_inv_id, ConcreteCategory.id_apply, map_pow, map_pow, ← hg, ← hA] at h1
    exact h1
  choose A m hAm using hex_A
  let _ := L.instFintypeι
  let _ := L.instFintypeσ
  let u₀ := L.chart p₀
  let w₀ := TauCeti.ComplexProjectiveSpace.affineChart i (projectiveSubmanifoldMap j p₀)
  have hu₀_tgt : u₀ ∈ L.chart.target := L.chart.map_source hp₀_src
  have hgw₀ : MvPolynomial.eval w₀ g ≠ 0 := by
    have hq₀_eq : L.V.ι.analytificationMap q₀ = p₀ := hq₀
    have hg_eq : q₀.evalTop (ψV g) = MvPolynomial.eval w₀ g := by
      simpa [w₀, hq₀_eq] using heval_ψV q₀ g
    rw [← hg_eq]
    have htop_U : ⊤ ≤ p₀.hom ⁻¹ᵁ U :=
      Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp₀U
    have hne := (Scheme.Analytification.toScheme_mem_basicOpen_iff p₀ htop_U fU).mp hpV_fU
    have htop_V : ⊤ ≤ p₀.hom ⁻¹ᵁ L.V :=
      Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hpV_L
    rw [← Scheme.Analytification.evalSection_res hVU_L p₀ htop_V htop_U fU, ← hg] at hne
    have htop_eq : q₀.evalTop (ψV g) = p₀.evalSection L.V htop_V
        (X.presheaf.map (homOfLE hVU_L).op (φU g)) := by
      have htop_q₀ : ⊤ ≤ (L.V.ι.analytificationMap q₀).hom ⁻¹ᵁ L.V := hq₀_eq.symm ▸ htop_V
      have hev_eq := evalSection_eq_of_eq hq₀_eq L.V htop_q₀ htop_V
        (X.presheaf.map (homOfLE hVU_L).op (φU g))
      rw [← hev_eq, Scheme.Analytification.evalSection_apply, Scheme.Analytification.evalTop_apply]
      congr 1
      have hcomp := Scheme.Hom.appLE_comp_appLE q₀.hom L.V.ι L.V ⊤ ⊤
        (fun _ _ ↦ by change L.V.ι _ ∈ L.V; exact Subtype.prop _)
        (le_of_eq (Scheme.Hom.preimage_top _).symm)
      have h1 := ConcreteCategory.congr_hom hcomp (X.presheaf.map (homOfLE hVU_L).op (φU g))
      rw [← opens_topIso_inv_eq_appLE L.V, appLE_top_top, ConcreteCategory.comp_apply] at h1
      exact h1
    rw [htop_eq]; exact hne
  -- Rational map `ρ : ℂ^n → (L.ι → ℂ)` and free-coordinate projection `leftInv = freeProj ∘ ρ`.
  let ρ : (Fin n → ℂ) → (L.ι → ℂ) :=
    fun w k ↦ MvPolynomial.eval w (A k) / (MvPolynomial.eval w g) ^ (m k)
  let freeProj : (L.ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun r : Fin d ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : L.ι ↦ ℂ) (L.coordEquiv (Sum.inl r))
  let leftInv : (Fin n → ℂ) → (Fin d → ℂ) := fun w ↦ freeProj (ρ w)
  have hρ_cd : ContDiffAt ℂ ω ρ w₀ :=
    contDiffAt_pi.mpr fun k ↦
      (contDiff_mvPolynomial_eval ω (A k)).contDiffAt.div
        ((contDiff_mvPolynomial_eval ω g).contDiffAt.pow (m k)) (pow_ne_zero _ hgw₀)
  have hleftInv_cd : ContDiffAt ℂ ω leftInv w₀ := freeProj.contDiff.contDiffAt.comp w₀ hρ_cd
  let γ : (Fin d → ℂ) → (Fin n → ℂ) :=
    fun u ↦ TauCeti.ComplexProjectiveSpace.affineChart i
      (projectiveSubmanifoldMap j (L.chart.symm u))
  have hγ_u₀ : γ u₀ = w₀ := by dsimp only [γ, u₀, w₀]; rw [L.chart.left_inv hp₀_src]
  have hρ_γ (u : Fin d → ℂ) (hu : u ∈ L.chart.target) (hgu : MvPolynomial.eval (γ u) g ≠ 0) :
      ρ (γ u) = L.ψ u := by
    obtain ⟨q, hq_eq, hq_val⟩ := L.chart_symm_eval_val u hu
    funext k
    have happ := congrArg q.evalTop (hAm k)
    rw [map_mul, map_pow, hq_val k, heval_ψV q g, heval_ψV q (A k)] at happ
    have hγq : TauCeti.ComplexProjectiveSpace.affineChart i
        (projectiveSubmanifoldMap j (L.V.ι.analytificationMap q)) = γ u := by
      dsimp only [γ]; rw [hq_eq]
    rw [hγq] at happ
    exact (eq_div_of_mul_eq (pow_ne_zero _ hgu) happ).symm
  -- Express `γ u r` as polynomial in `L.ψ u`, giving `ContDiffAt ℂ ω γ u₀`.
  let Q (r : Fin n) : MvPolynomial L.ι ℂ := L.P.σ (ψV (MvPolynomial.X r))
  have hγ_eq_Q (u : Fin d → ℂ) (hu : u ∈ L.chart.target) (r : Fin n) :
      γ u r = MvPolynomial.eval (L.ψ u) (Q r) := by
    obtain ⟨q, hq_eq, hq_val⟩ := L.chart_symm_eval_val u hu
    have h1 := heval_ψV q (MvPolynomial.X r)
    rw [MvPolynomial.eval_X, ← hq_eq] at h1
    change q.evalTop (ψV (MvPolynomial.X r)) = γ u r at h1
    rw [← h1, ← MvPolynomial.aeval_eq_eval]
    have halg : algebraMap ℂ Γ((L.V : Scheme.{0}), ⊤) =
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ((L.V : Scheme.{0}) ↘ Spec (.of ℂ)).appTop).hom := rfl
    have hψq : L.ψ u = fun k ↦ q.evalTopAlgHom halg (L.P.val k) := funext fun k ↦ (hq_val k).symm
    rw [hψq, ← MvPolynomial.comp_aeval_apply L.P.val (q.evalTopAlgHom halg) (Q r),
      L.P.aeval_val_σ]
    rfl
  have hγ_cd : ContDiffAt ℂ ω γ u₀ := by
    have hQ_cd : ContDiffAt ℂ ω (fun u r ↦ MvPolynomial.eval (L.ψ u) (Q r)) u₀ :=
      contDiffAt_pi.mpr fun r ↦ (contDiff_mvPolynomial_eval ω (Q r)).contDiffAt.comp u₀
        (L.contDiffOn_ψ.contDiffAt (L.chart.open_target.mem_nhds hu₀_tgt))
    refine hQ_cd.congr_of_eventuallyEq ?_
    filter_upwards [L.chart.open_target.mem_nhds hu₀_tgt] with u hu
    funext r; exact hγ_eq_Q u hu r
  have hleftInv_comp : ∀ᶠ u in 𝓝 u₀, leftInv (γ u) = u := by
    have hg_cont : ContinuousAt (fun u ↦ MvPolynomial.eval (γ u) g) u₀ :=
      ((contDiff_mvPolynomial_eval ω g).continuous.continuousAt.comp hγ_cd.continuousAt)
    filter_upwards [L.chart.open_target.mem_nhds hu₀_tgt,
      hg_cont.eventually_ne (by rwa [hγ_u₀])] with u hu hgu
    change freeProj (ρ (γ u)) = u
    rw [hρ_γ u hu hgu]; funext r; exact L.ψ_free u hu r
  -- Chain rule gives `fderiv leftInv w₀ ∘ fderiv γ u₀ = id`, hence `d ≤ n` and `finrank K = n - d`.
  have hderiv_comp : (fderiv ℂ leftInv w₀).comp (fderiv ℂ γ u₀) = ContinuousLinearMap.id ℂ _ := by
    have h1 : HasFDerivAt (leftInv ∘ γ) ((fderiv ℂ leftInv w₀).comp (fderiv ℂ γ u₀)) u₀ := by
      have hli : HasFDerivAt leftInv (fderiv ℂ leftInv (γ u₀)) (γ u₀) :=
        ((hγ_u₀.symm ▸ hleftInv_cd).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hli.comp u₀ (hγ_cd.differentiableAt (by simp)).hasFDerivAt
      rwa [hγ_u₀] at hcomp
    have h2 : HasFDerivAt (leftInv ∘ γ) (ContinuousLinearMap.id ℂ _) u₀ :=
      (hasFDerivAt_id u₀).congr_of_eventuallyEq hleftInv_comp
    exact h1.unique h2
  have hγ_inj : Function.Injective (fderiv ℂ γ u₀).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℂ leftInv w₀) fun v ↦ by
      simpa using congrArg (fun T : _ →L[ℂ] _ ↦ T v) hderiv_comp
  have hd_le : d ≤ n := by
    have h := LinearMap.finrank_le_finrank_of_injective hγ_inj
    simpa [Module.finrank_pi, Fintype.card_fin] using h
  -- Clear denominators in `Q r` and `L.P.relation s` to get polynomials in `ker ψV`.
  choose NQ Q' hQ'1 hQ'2 using fun r : Fin n ↦
    exists_cleared_mvPolynomial_eval ψV g L.P.val A m hAm (Q r)
  choose NR R' hR'1 hR'2 using fun s : L.σ ↦
    exists_cleared_mvPolynomial_eval ψV g L.P.val A m hAm (L.P.relation s)
  let G : Fin n ⊕ L.σ → MvPolynomial (Fin n) ℂ :=
    Sum.elim (fun r ↦ g ^ (NQ r) * MvPolynomial.X r - Q' r) R'
  have hG_ker (α : Fin n ⊕ L.σ) : ψV (G α) = 0 := by
    cases α with
    | inl r =>
      dsimp only [G, Sum.elim_inl]
      rw [map_sub, map_mul, map_pow, hQ'1 r, L.P.aeval_val_σ, sub_self]
    | inr s =>
      dsimp only [G, Sum.elim_inr]
      rw [hR'1 s, L.P.aeval_val_relation s, mul_zero]
  -- Joint kernel of `d(leftInv)(w₀)` and `{ d(G α)(w₀) }` is `{0}`.
  let K : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (fderiv ℂ leftInv w₀).toLinearMap
  have hK_joint (v : Fin n → ℂ) (hvK : v ∈ K)
      (hvG : ∀ α : Fin n ⊕ L.σ, fderiv ℂ (fun w ↦ MvPolynomial.eval w (G α)) w₀ v = 0) :
      v = 0 := by
    let ξ : L.ι → ℂ := fderiv ℂ ρ w₀ v
    have hρ_w₀ : ρ w₀ = L.ψ u₀ := hγ_u₀ ▸ hρ_γ u₀ hu₀_tgt (hγ_u₀.symm ▸ hgw₀)
    have hξ_free (r : Fin d) : ξ (L.coordEquiv (Sum.inl r)) = 0 := by
      have hfl : fderiv ℂ leftInv w₀ = freeProj.comp (fderiv ℂ ρ w₀) :=
        (freeProj.hasFDerivAt.comp w₀ (hρ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hv0 : fderiv ℂ leftInv w₀ v = 0 := hvK
      rw [hfl] at hv0
      exact congrFun hv0 r
    have hξ_rel (s : L.σ) :
        ∑ k : L.ι,
          MvPolynomial.eval (L.ψ u₀) (MvPolynomial.pderiv k (L.P.relation s)) * ξ k = 0 := by
      have hRs_ev : (fun w ↦ MvPolynomial.eval w (R' s)) =ᶠ[𝓝 w₀]
          fun w ↦ (MvPolynomial.eval w g) ^ (NR s) * MvPolynomial.eval (ρ w) (L.P.relation s) := by
        filter_upwards [(contDiff_mvPolynomial_eval ω g).continuous.continuousAt.eventually_ne hgw₀]
          with w hw
        exact hR'2 s w hw
      have hfd1 : HasFDerivAt (fun w ↦ MvPolynomial.eval (ρ w) (L.P.relation s))
          ((∑ k : L.ι, (MvPolynomial.eval (L.ψ u₀) (MvPolynomial.pderiv k (L.P.relation s))) •
            ContinuousLinearMap.proj (R := ℂ) k).comp (fderiv ℂ ρ w₀)) w₀ := by
        have h := (hasFDerivAt_mvPolynomial_eval (L.P.relation s) (ρ w₀)).comp w₀
          (hρ_cd.differentiableAt (by simp)).hasFDerivAt
        rw [hρ_w₀] at h; exact h
      have hfd2 := (((contDiff_mvPolynomial_eval ω g).contDiffAt.pow (NR s)).differentiableAt
        (by simp)).hasFDerivAt.mul hfd1
      have hval0 : MvPolynomial.eval (ρ w₀) (L.P.relation s) = 0 := by
        rw [hρ_w₀]; exact L.ψ_rel u₀ hu₀_tgt s
      have hfdR := hfd2.congr_of_eventuallyEq hRs_ev
      have h0 : fderiv ℂ (fun w ↦ MvPolynomial.eval w (R' s)) w₀ v = 0 := hvG (Sum.inr s)
      rw [hfdR.fderiv, hval0] at h0
      have h0' : (MvPolynomial.eval w₀ g) ^ (NR s) *
          (∑ k : L.ι, MvPolynomial.eval (L.ψ u₀) (MvPolynomial.pderiv k (L.P.relation s)) * ξ k) =
          0 := by
        simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using h0
      exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hgw₀)
    have hξ0 : ξ = 0 := L.jacobi_inj u₀ hu₀_tgt ξ hξ_free hξ_rel
    funext r
    have hFr_ev : (fun w ↦ MvPolynomial.eval w (G (Sum.inl r))) =ᶠ[𝓝 w₀]
        fun w ↦ (MvPolynomial.eval w g) ^ (NQ r) * (w r - MvPolynomial.eval (ρ w) (Q r)) := by
      filter_upwards [(contDiff_mvPolynomial_eval ω g).continuous.continuousAt.eventually_ne hgw₀]
        with w hw
      dsimp only [G, Sum.elim_inl]
      rw [map_sub, map_mul, map_pow, MvPolynomial.eval_X, hQ'2 r w hw, ← mul_sub]
    have hfdQ : HasFDerivAt (fun w ↦ MvPolynomial.eval (ρ w) (Q r))
        ((fderiv ℂ (fun z ↦ MvPolynomial.eval z (Q r)) (ρ w₀)).comp (fderiv ℂ ρ w₀)) w₀ := by
      exact ((contDiff_mvPolynomial_eval ω (Q r)).contDiffAt.differentiableAt
        (by simp)).hasFDerivAt.comp w₀ (hρ_cd.differentiableAt (by simp)).hasFDerivAt
    have hfdSub := ((ContinuousLinearMap.proj (R := ℂ) r).hasFDerivAt).sub hfdQ
    have hfd2 := (((contDiff_mvPolynomial_eval ω g).contDiffAt.pow (NQ r)).differentiableAt
      (by simp)).hasFDerivAt.mul hfdSub
    have hval0 : w₀ r - MvPolynomial.eval (ρ w₀) (Q r) = 0 := by
      rw [hρ_w₀, ← hγ_eq_Q u₀ hu₀_tgt r, hγ_u₀, sub_self]
    have hfdF := hfd2.congr_of_eventuallyEq hFr_ev
    have h0 : fderiv ℂ (fun w ↦ MvPolynomial.eval w (G (Sum.inl r))) w₀ v = 0 := hvG (Sum.inl r)
    rw [hfdF.fderiv] at h0
    have hval0' : ((⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) -
        fun w ↦ MvPolynomial.eval (ρ w) (Q r)) w₀) = 0 := hval0
    rw [hval0'] at h0
    have h0' : (MvPolynomial.eval w₀ g) ^ (NQ r) *
        (v r - fderiv ℂ (fun z ↦ MvPolynomial.eval z (Q r)) (ρ w₀) ξ) = 0 := by
      simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using h0
    have hv_sub : v r - fderiv ℂ (fun z ↦ MvPolynomial.eval z (Q r)) (ρ w₀) ξ = 0 :=
      (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hgw₀)
    rw [hξ0, map_zero, sub_zero] at hv_sub
    exact hv_sub
  -- Pick `n - d` polynomials from `G` whose differentials at `w₀` span `Dual ℂ K`.
  let φDual : Fin n ⊕ L.σ → (K →ₗ[ℂ] ℂ) := fun α ↦
    (fderiv ℂ (fun w ↦ MvPolynomial.eval w (G α)) w₀).toLinearMap.comp K.subtype
  have hspan_top : Submodule.span ℂ (Set.range φDual) = ⊤ := by
    let ev : K →ₗ[ℂ] (Fin n ⊕ L.σ → ℂ) :=
      { toFun := fun v α ↦ φDual α v, map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]; intro ⟨v, hvK⟩ hv0
      exact Subtype.ext (hK_joint v hvK fun α ↦ congrFun hv0 α)
    rw [eq_top_iff]; intro ℓ _
    obtain ⟨η, rfl⟩ := LinearMap.dualMap_surjective_iff.mpr hev_inj ℓ
    have hdecomp : ev.dualMap η = ∑ α : Fin n ⊕ L.σ, η (Pi.single α 1) • φDual α := by
      ext v
      simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hv_eq : ev v = ∑ α : Fin n ⊕ L.σ, (φDual α v) • Pi.single α (1 : ℂ) := by
        ext β; simp [ev, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq, map_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  obtain ⟨κ, a_idx, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℂ φDual
  rw [hspan_top] at ha_span
  have _ : Finite κ := Finite.of_injective a_idx ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let bK : Module.Basis κ ℂ (Module.Dual ℂ K) := Module.Basis.mk ha_li (le_of_eq ha_span.symm)
  have hfinK : Module.finrank ℂ K = n - d := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ leftInv w₀).toLinearMap
    have hsurj : Function.Surjective (fderiv ℂ leftInv w₀).toLinearMap :=
      Function.RightInverse.surjective (g := fderiv ℂ γ u₀) fun w ↦ by
        simpa using congrArg (fun T : _ →L[ℂ] _ ↦ T w) hderiv_comp
    rw [LinearMap.range_eq_top.mpr hsurj] at hrk
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hrk
    change d + Module.finrank ℂ K = n at hrk; omega
  have hfin_κ : Fintype.card κ = n - d := by
    have h1 := Module.finrank_eq_card_basis bK
    rw [Subspace.dual_finrank_eq, hfinK] at h1
    exact h1.symm
  let e_κ : Fin (n - d) ≃ κ := (Fintype.equivFinOfCardEq hfin_κ).symm
  let α : Fin (n - d) → Fin n ⊕ L.σ := fun k ↦ a_idx (e_κ k)
  let eqPolys : Fin (n - d) → MvPolynomial (Fin n) ℂ := fun k ↦ G (α k)
  -- Straightening map `Ψ : ℂ^n → ℂ^d × ℂ^(n-d)` is `C^ω` with invertible derivative at `w₀`.
  let Ψ : (Fin n → ℂ) → (Fin d → ℂ) × (Fin (n - d) → ℂ) :=
    fun w ↦ (leftInv w, fun k ↦ MvPolynomial.eval w (eqPolys k))
  let DΨ : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin (n - d) → ℂ) :=
    (fderiv ℂ leftInv w₀).prod (ContinuousLinearMap.pi fun k ↦
      fderiv ℂ (fun w ↦ MvPolynomial.eval w (eqPolys k)) w₀)
  have hΨ_cd : ContDiffAt ℂ ω Ψ w₀ :=
    hleftInv_cd.prodMk (contDiffAt_pi.mpr fun k ↦ (contDiff_mvPolynomial_eval ω _).contDiffAt)
  have hΨ_fd : HasFDerivAt Ψ DΨ w₀ :=
    (hleftInv_cd.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_pi.mpr fun k ↦
        ((contDiff_mvPolynomial_eval ω _).contDiffAt.differentiableAt (by simp)).hasFDerivAt)
  have hDΨ_inj : Function.Injective DΨ.toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hvK : v ∈ K := congrArg Prod.fst hv
    refine hK_joint v hvK fun β ↦ ?_
    have hβ_mem : φDual β ∈ Submodule.span ℂ (Set.range (φDual ∘ a_idx)) := by
      rw [ha_span]; trivial
    have hv_r : ∀ ℓ ∈ Set.range (φDual ∘ a_idx), ℓ ⟨v, hvK⟩ = 0 := by
      rintro _ ⟨k', rfl⟩
      have hk : α (e_κ.symm k') = a_idx k' := by simp [α]
      change φDual (a_idx k') ⟨v, hvK⟩ = 0
      rw [← hk]
      exact congrFun (congrArg Prod.snd hv) (e_κ.symm k')
    change φDual β ⟨v, hvK⟩ = 0
    refine Submodule.span_induction hv_r (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hβ_mem
  have hfin_Ψ : Module.finrank ℂ (Fin n → ℂ) =
      Module.finrank ℂ ((Fin d → ℂ) × (Fin (n - d) → ℂ)) := by
    simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_fin]; omega
  let DΨ_equiv : (Fin n → ℂ) ≃L[ℂ] (Fin d → ℂ) × (Fin (n - d) → ℂ) :=
    ContinuousLinearEquiv.ofBijective DΨ (LinearMap.ker_eq_bot.mpr hDΨ_inj)
      (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_Ψ).mp hDΨ_inj))
  obtain ⟨Φ, hw₀_Φ, hΦ_eq, hΦ_symm, hΦ_fwd⟩ :=
    exists_openPartialHomeomorph_analytic_of_contDiffAt (f' := DΨ_equiv) hΨ_cd hΨ_fd
  refine ⟨⟨i, hi₀, L, hp₀_src, hVU_L, hd_le, leftInv, hleftInv_cd, hleftInv_comp, eqPolys,
    fun k ↦ ?_, Φ, hw₀_Φ, hΦ_fwd, hΦ_symm, hΦ_eq⟩⟩
  have h0 : resV (j.app W (projectiveSpacePolySection i (eqPolys k))) = 0 := hG_ker (α k)
  exact (ConcreteCategory.isIso_iff_bijective L.V.topIso.inv).mp inferInstance |>.1
    (h0.trans (map_zero _).symm)

/-- For a closed immersion `j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of relative
dimension `d` over `Spec ℂ`, the induced holomorphic map `projectiveSubmanifoldMap j` has
injective complex differential at every point. -/
theorem injective_mfderiv_projectiveSubmanifoldMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {d n : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j]
    (p : X.Analytification ℂ) :
    Function.Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (projectiveSubmanifoldMap j) p) := by
  obtain ⟨D⟩ := exists_localClosedImmersionData (d := d) j p
  let q := projectiveSubmanifoldMap j p
  let g : TauCeti.ComplexProjectiveSpace n → X.Analytification ℂ :=
    fun y ↦ D.L.chart.symm (D.leftInv (TauCeti.ComplexProjectiveSpace.affineChart D.i y))
  have hli_eq : D.leftInv (TauCeti.ComplexProjectiveSpace.affineChart D.i q) = D.L.chart p := by
    have h0 := D.leftInv_comp.self_of_nhds
    rwa [D.L.chart.left_inv D.hp₀_src] at h0
  have hgq : g q = p := by dsimp only [g]; rw [hli_eq, D.L.chart.left_inv D.hp₀_src]
  have hg_mdiff : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin d → ℂ) g q := by
    have haff : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (TauCeti.ComplexProjectiveSpace.affineChart D.i) q :=
      (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas ((TauCeti.ComplexProjectiveSpace.mem_atlas_iff _).2
          ⟨D.i, rfl⟩))).contMDiffAt
        (by simpa [TauCeti.ComplexProjectiveSpace.affineChart_source] using
          (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds D.hi₀)
    have hsymm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω D.L.chart.symm (D.L.chart p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_localSmoothChart D.L)).contMDiffAt
        (D.L.chart.open_target.mem_nhds (D.L.chart.map_source D.hp₀_src))
    exact ((hsymm.comp_of_eq
      (D.contDiffAt_leftInv.contMDiffAt.comp q haff) hli_eq).mdifferentiableAt (by simp))
  have hgf : (g ∘ projectiveSubmanifoldMap j) =ᶠ[𝓝 p] id := by
    have hchart_at : ContinuousAt D.L.chart p :=
      D.L.chart.continuousOn.continuousAt (D.L.chart.open_source.mem_nhds D.hp₀_src)
    filter_upwards [D.L.chart.open_source.mem_nhds D.hp₀_src,
      hchart_at.eventually D.leftInv_comp] with x hx hxinv
    dsimp only [Function.comp_apply, g, id_eq]
    rw [D.L.chart.left_inv hx] at hxinv
    rw [hxinv, D.L.chart.left_inv hx]
  have hcomp : (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin d → ℂ) g q).comp
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) (projectiveSubmanifoldMap j) p) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (g ∘ projectiveSubmanifoldMap j) p :=
    (mfderiv_comp p hg_mdiff
      ((contMDiff_projectiveSubmanifoldMap j p).mdifferentiableAt (by simp))).symm
  have hcomp_id : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (g ∘ projectiveSubmanifoldMap j) p =
      (show TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) (g q) from
        hgq ▸ ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin d → ℂ) p)) := by
    have hmf := hgf.mfderiv_eq (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ))
    rw [mfderiv_id] at hmf
    have h1 : ∀ (y : X.Analytification ℂ) (hy : y = p),
        (hy ▸ ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin d → ℂ) p) :
          TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) y) =
        mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (g ∘ projectiveSubmanifoldMap j) p := by
      intro y hy; cases hy; exact hmf.symm
    exact (h1 (g q) hgq).symm
  intro v₁ v₂ hv
  have h1 := congrArg (fun T : TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ]
      TangentSpace 𝓘(ℂ, Fin d → ℂ) (g q) ↦ T v₁) (hcomp.trans hcomp_id)
  have h2 := congrArg (fun T : TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ]
      TangentSpace 𝓘(ℂ, Fin d → ℂ) (g q) ↦ T v₂) (hcomp.trans hcomp_id)
  have h3 : (show TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) (g q) from
      hgq ▸ ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin d → ℂ) p)) v₁ =
      (show TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) (g q) from
      hgq ▸ ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin d → ℂ) p)) v₂ := by
    rw [← h1, ← h2]; exact congrArg (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin d → ℂ) g q) hv
  have h4 : ∀ (y : X.Analytification ℂ) (hy : y = p) (w₁ w₂ : TangentSpace 𝓘(ℂ, Fin d → ℂ) p),
      (hy ▸ ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin d → ℂ) p) :
        TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) y) w₁ =
      (hy ▸ ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin d → ℂ) p) :
        TangentSpace 𝓘(ℂ, Fin d → ℂ) p →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) y) w₂ →
      w₁ = w₂ := by
    intro y hy _ _ h; cases hy; exact h
  exact h4 (g q) hgq v₁ v₂ h3

/-- The canonical Kähler two-form on `X.Analytification ℂ` obtained by pulling back the
Fubini–Study Kähler form on `ℂP^n` along `projectiveSubmanifoldMap j`. -/
@[expose]
noncomputable def projectiveSubmanifoldKahlerForm (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] :
    TauCeti.SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) (X.Analytification ℂ) :=
  TauCeti.SmoothForm.mpullback (projectiveSubmanifoldMap j)
    (by simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiff_projectiveSubmanifoldMap j).restrictScalars ℝ)
    (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm n)

theorem eval₂_projectiveSubmanifoldKahlerForm (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))]
    (p : X.Analytification ℂ) (v w : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    (projectiveSubmanifoldKahlerForm X d j).eval₂ p v w =
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm n).eval₂
        (projectiveSubmanifoldMap j p)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin n → ℂ) (projectiveSubmanifoldMap j) p v)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin n → ℂ) (projectiveSubmanifoldMap j) p w) :=
  TauCeti.SmoothForm.eval₂_mpullback _ _ _ _ _ _

/-- For any closed immersion `j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of
relative dimension `d` over `Spec ℂ`, `projectiveSubmanifoldKahlerForm X d j` is a Kähler form
on `X.Analytification ℂ`. -/
theorem isKahler_projectiveSubmanifoldKahlerForm (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j] :
    (projectiveSubmanifoldKahlerForm X d j).IsKahler (Fin d → ℂ) :=
  isKahler_mpullback_of_injective_mfderiv (contMDiff_projectiveSubmanifoldMap j)
    (injective_mfderiv_projectiveSubmanifoldMap j)
    (PaperLib.Geometry.Complex.ComplexProjectiveSpace.isKahler_fubiniStudyForm n)

/-- For a closed immersion `j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of relative
dimension `d` over `Spec ℂ`, the analytic morphism `projectiveSubmanifoldLRSHom X d j` induces a
surjective ring homomorphism on stalks at every point `p ∈ X.Analytification ℂ`. -/
theorem surjective_stalkMap_projectiveSubmanifoldLRSHom (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j]
    (p : X.Analytification ℂ) :
    Function.Surjective ((projectiveSubmanifoldLRSHom X d j).stalkMap p).hom := by
  obtain ⟨D⟩ := exists_localClosedImmersionData (d := d) j p
  let q := projectiveSubmanifoldMap j p
  let g : TauCeti.ComplexProjectiveSpace n → X.Analytification ℂ :=
    fun y ↦ D.L.chart.symm (D.leftInv (TauCeti.ComplexProjectiveSpace.affineChart D.i y))
  have hli_eq : D.leftInv (TauCeti.ComplexProjectiveSpace.affineChart D.i q) = D.L.chart p := by
    have h0 := D.leftInv_comp.self_of_nhds; rwa [D.L.chart.left_inv D.hp₀_src] at h0
  have hg_ev : ∀ᶠ y in 𝓝 q, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin d → ℂ) ω g y := by
    have haff_on : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (TauCeti.ComplexProjectiveSpace.affineChart D.i)
        (TauCeti.ComplexProjectiveSpace.affineChart D.i).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        ((TauCeti.ComplexProjectiveSpace.mem_atlas_iff _).2 ⟨D.i, rfl⟩))
    have hsymm_on : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω D.L.chart.symm D.L.chart.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_localSmoothChart D.L)
    have haff_at : ContinuousAt (TauCeti.ComplexProjectiveSpace.affineChart D.i) q :=
      (haff_on.contMDiffAt (by simpa [TauCeti.ComplexProjectiveSpace.affineChart_source] using
        (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds D.hi₀)).continuousAt
    have hli_mem : (D.leftInv ∘ TauCeti.ComplexProjectiveSpace.affineChart D.i) q ∈
        D.L.chart.target := by
      change D.leftInv (TauCeti.ComplexProjectiveSpace.affineChart D.i q) ∈ D.L.chart.target
      rw [hli_eq]; exact D.L.chart.map_source D.hp₀_src
    filter_upwards [
      (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds D.hi₀,
      haff_at.eventually (D.contDiffAt_leftInv.eventually (by simp)),
      (D.contDiffAt_leftInv.continuousAt.comp haff_at).eventually
        (D.L.chart.open_target.mem_nhds hli_mem)]
      with y hy hli_y htgt_y
    exact (hsymm_on.contMDiffAt (D.L.chart.open_target.mem_nhds htgt_y)).comp y
      (hli_y.contMDiffAt.comp y (haff_on.contMDiffAt
        (by simpa [TauCeti.ComplexProjectiveSpace.affineChart_source] using
          (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds hy)))
  have hgf : (g ∘ projectiveSubmanifoldMap j) =ᶠ[𝓝 p] id := by
    have hchart_at : ContinuousAt D.L.chart p :=
      D.L.chart.continuousOn.continuousAt (D.L.chart.open_source.mem_nhds D.hp₀_src)
    filter_upwards [D.L.chart.open_source.mem_nhds D.hp₀_src,
      hchart_at.eventually D.leftInv_comp] with x hx hxinv
    dsimp only [Function.comp_apply, g, id_eq]
    rw [D.L.chart.left_inv hx] at hxinv; rw [hxinv, D.L.chart.left_inv hx]
  have hsurj := TauCeti.holomorphicStructureSheaf.stalkPullback_surjective_of_eventually_leftInverse
    (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, Fin n → ℂ))
    (Eventually.of_forall fun _ ↦
      (contMDiff_omega_projectiveSubmanifoldMap j).contMDiffAt) hg_ev hgf
  intro t
  obtain ⟨t', rfl⟩ := (ConcreteCategory.isIso_iff_bijective
    (TauCeti.holomorphicStructureSheaf.smoothStalkIso 𝓘(ℂ, Fin d → ℂ)
      (X.Analytification ℂ) p).hom).mp inferInstance |>.2 t
  obtain ⟨s', hs'⟩ := hsurj t'
  refine ⟨(TauCeti.holomorphicStructureSheaf.smoothStalkIso 𝓘(ℂ, Fin n → ℂ)
    (TauCeti.ComplexProjectiveSpace n) q).hom s', ?_⟩
  have h := smoothStalkIso_stalkMap_locallyRingedSpaceMap
    (contMDiff_omega_projectiveSubmanifoldMap (d := d) j) p s'
  rw [hs'] at h; exact h

/-- For a closed immersion `j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of relative
dimension `d` over `Spec ℂ`, the kernel of the analytic stalk map
`(projectiveSubmanifoldLRSHom X d j).stalkMap p` equals the ideal generated by the image of the
algebraic stalk kernel `RingHom.ker (j.stalkMap p.toScheme).hom` under
`(projectiveSpaceComparison n).stalkMap (projectiveSubmanifoldMap j p)` (composed with the
canonical stalk identification from `j(p.toScheme) = ι_{ℂP^n}(j^{an}(p))`). -/
theorem ker_stalkMap_projectiveSubmanifoldLRSHom (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j]
    (p : X.Analytification ℂ) :
    RingHom.ker ((projectiveSubmanifoldLRSHom X d j).stalkMap p).hom =
      Ideal.map
        (((projectiveSpace ℂ n).presheaf.stalkSpecializes
          (specializes_of_eq (show (projectiveSpaceComparison n).base
            (projectiveSubmanifoldMap j p) = j.base p.toScheme by
            change (cpnToAnalytification n (projectiveSubmanifoldMap j p)).toScheme =
              j.base p.toScheme
            rw [cpnToAnalytification_projectiveSubmanifoldMap,
              Scheme.Analytification.toScheme_analytificationMap])) ≫
          (projectiveSpaceComparison n).stalkMap (projectiveSubmanifoldMap j p)).hom)
        (RingHom.ker (j.stalkMap p.toScheme).hom) := by
  let q := projectiveSubmanifoldMap j p
  have hbase_eq : (projectiveSpaceComparison n).base q = j.base p.toScheme := by
    change (cpnToAnalytification n q).toScheme = j.base p.toScheme
    rw [cpnToAnalytification_projectiveSubmanifoldMap,
      Scheme.Analytification.toScheme_analytificationMap]
  apply le_antisymm
  · intro s hs
    obtain ⟨D⟩ := exists_localClosedImmersionData (d := d) j p
    set u₀ := D.L.chart p
    set w₀ := TauCeti.ComplexProjectiveSpace.affineChart D.i q
    have heval_eqPolys (x : X.Analytification ℂ) (hxV : x.toScheme ∈ D.L.V)
        (hxaff : projectiveSubmanifoldMap j x ∈ TauCeti.ComplexProjectiveSpace.affineOpen D.i)
        (k : Fin (n - d)) :
        MvPolynomial.eval (TauCeti.ComplexProjectiveSpace.affineChart D.i
          (projectiveSubmanifoldMap j x)) (D.eqPolys k) = 0 := by
      have htop_V : ⊤ ≤ x.hom ⁻¹ᵁ D.L.V :=
        Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hxV
      have htop_U : ⊤ ≤ x.hom ⁻¹ᵁ j ⁻¹ᵁ projectiveSpaceBasicOpen ℂ n D.i :=
        htop_V.trans (x.hom.preimage_mono D.V_le)
      have htop_j : ⊤ ≤ (j.analytificationMap x).hom ⁻¹ᵁ projectiveSpaceBasicOpen ℂ n D.i := by
        rw [Scheme.Hom.analytificationMap_hom]; exact htop_U
      have htop_q : ⊤ ≤ (cpnToAnalytification n (projectiveSubmanifoldMap j x)).hom ⁻¹ᵁ
          projectiveSpaceBasicOpen ℂ n D.i := by
        rwa [cpnToAnalytification_projectiveSubmanifoldMap]
      rw [← evalSection_projectiveSpacePolySection D.i (D.eqPolys k) hxaff htop_q,
        evalSection_eq_of_eq (cpnToAnalytification_projectiveSubmanifoldMap j x) _ htop_q htop_j,
        evalSection_analytificationMap j x _ htop_j htop_U]
      have hres := Scheme.Analytification.evalSection_res D.V_le x htop_V htop_U
        (j.app (projectiveSpaceBasicOpen ℂ n D.i) (projectiveSpacePolySection D.i (D.eqPolys k)))
      rw [← hres, D.eqPolys_vanish_V k, map_zero]
    have hpV : p.toScheme ∈ D.L.V := by
      obtain ⟨q', hq'⟩ := D.L.source_subset_range D.hp₀_src
      have h1 : p.toScheme = (D.L.V.ι.analytificationMap q').toScheme :=
        congrArg Scheme.Analytification.toScheme hq'.symm
      rw [h1, Scheme.Analytification.toScheme_analytificationMap]; exact q'.toScheme.2
    have hΦ_w₀ : D.straighten w₀ = (u₀, 0) := by
      rw [D.straighten_eq w₀ D.w₀_mem_source]
      refine Prod.ext ?_ (funext fun k ↦ heval_eqPolys p hpV D.hi₀ k)
      have h0 := D.leftInv_comp.self_of_nhds; rwa [D.L.chart.left_inv D.hp₀_src] at h0
    let eQ := (TauCeti.holomorphicStructureSheaf.smoothStalkIso 𝓘(ℂ, Fin n → ℂ)
      (TauCeti.ComplexProjectiveSpace n) q)
    let s₀ := eQ.inv s
    have hs_eq : eQ.hom s₀ = s := ConcreteCategory.congr_hom eQ.inv_hom_id s
    have hpb_zero : TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, Fin n → ℂ))
        (Eventually.of_forall fun _ ↦
          (contMDiff_omega_projectiveSubmanifoldMap (d := d) j).contMDiffAt)
        s₀ = 0 := by
      have h1 := smoothStalkIso_stalkMap_locallyRingedSpaceMap
        (contMDiff_omega_projectiveSubmanifoldMap (d := d) j) p s₀
      change ((projectiveSubmanifoldLRSHom X d j).stalkMap p).hom (eQ.hom s₀) = _ at h1
      rw [hs_eq] at h1
      have hs0 : ((projectiveSubmanifoldLRSHom X d j).stalkMap p).hom s = 0 := hs
      rw [hs0] at h1
      exact (ConcreteCategory.isIso_iff_bijective
        (TauCeti.holomorphicStructureSheaf.smoothStalkIso 𝓘(ℂ, Fin d → ℂ)
          (X.Analytification ℂ) p).hom).mp inferInstance |>.1 (h1.symm.trans (map_zero _).symm)
    have hparam_ω : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (TauCeti.ComplexProjectiveSpace.affineParam D.i) :=
      ((contMDiff_affineParam D.i).mdifferentiable (by simp)).contMDiff
    have hΦ_symm_ev : ∀ᶠ z in 𝓝 (u₀, (0 : Fin (n - d) → ℂ)),
        ContMDiffAt 𝓘(ℂ, (Fin d → ℂ) × (Fin (n - d) → ℂ)) 𝓘(ℂ, Fin n → ℂ) ω
          D.straighten.symm z := by
      have hmem_tgt : (u₀, (0 : Fin (n - d) → ℂ)) ∈ D.straighten.target := by
        rw [← hΦ_w₀]; exact D.straighten.map_source D.w₀_mem_source
      filter_upwards [D.straighten.open_target.mem_nhds hmem_tgt] with z hz
      exact (D.contDiffOn_straighten_symm.contDiffAt
        (D.straighten.open_target.mem_nhds hz)).contMDiffAt
    have hΦ_fwd_ev : ∀ᶠ w in 𝓝 w₀,
        ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, (Fin d → ℂ) × (Fin (n - d) → ℂ)) ω D.straighten w := by
      filter_upwards [D.straighten.open_source.mem_nhds D.w₀_mem_source] with w hw
      exact (D.contDiffOn_straighten.contDiffAt
        (D.straighten.open_source.mem_nhds hw)).contMDiffAt
    have haff_ev : ∀ᶠ y in 𝓝 q, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (TauCeti.ComplexProjectiveSpace.affineChart D.i) y := by
      have haff_on : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
          (TauCeti.ComplexProjectiveSpace.affineChart D.i)
          (TauCeti.ComplexProjectiveSpace.affineChart D.i).source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
          ((TauCeti.ComplexProjectiveSpace.mem_atlas_iff _).2 ⟨D.i, rfl⟩))
      filter_upwards [(TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds D.hi₀]
        with y hy
      exact haff_on.contMDiffAt (by simpa [TauCeti.ComplexProjectiveSpace.affineChart_source] using
        (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds hy)
    have hΦ_symm_0 : D.straighten.symm (u₀, 0) = w₀ := by
      rw [← hΦ_w₀]; exact D.straighten.left_inv D.w₀_mem_source
    have hparam_w₀ : TauCeti.ComplexProjectiveSpace.affineParam D.i w₀ = q :=
      affineParam_affineChart_eq D.i D.hi₀
    have hmap0 :
        TauCeti.ComplexProjectiveSpace.affineParam D.i (D.straighten.symm (u₀, 0)) = q := by
      rw [hΦ_symm_0, hparam_w₀]
    let pbParam : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ)
        (TauCeti.ComplexProjectiveSpace n)).presheaf.stalk q →+*
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, (Fin d → ℂ) × (Fin (n - d) → ℂ))
          ((Fin d → ℂ) × (Fin (n - d) → ℂ))).presheaf.stalk (u₀, (0 : Fin (n - d) → ℂ)) :=
      hmap0 ▸ TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, (Fin d → ℂ) × (Fin (n - d) → ℂ))) (J := 𝓘(ℂ, Fin n → ℂ))
        (f := TauCeti.ComplexProjectiveSpace.affineParam D.i ∘ D.straighten.symm)
        (a := (u₀, (0 : Fin (n - d) → ℂ)))
        (hΦ_symm_ev.mono fun z hz ↦ hparam_ω.contMDiffAt.comp z hz)
    have htoFG_param := toFilterGerm_stalkPullback_cast
      (f := TauCeti.ComplexProjectiveSpace.affineParam D.i ∘ D.straighten.symm)
      (a := (u₀, (0 : Fin (n - d) → ℂ)))
      (hΦ_symm_ev.mono fun z hz ↦ hparam_ω.contMDiffAt.comp z hz) hmap0
    let t := pbParam s₀
    have ht_van : TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, (Fin d → ℂ) × (Fin (n - d) → ℂ)))
        (f := fun u : Fin d → ℂ ↦ (u, (0 : Fin (n - d) → ℂ)))
        (Eventually.of_forall fun _ ↦ (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
        t = 0 := by
      apply TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective u₀
      obtain ⟨φ, -, hφ⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq q s₀
      have hφ_symm : ∀ᶠ u in 𝓝 u₀,
          TauCeti.ComplexProjectiveSpace.affineParam D.i (D.straighten.symm (u, 0)) =
            projectiveSubmanifoldMap j (D.L.chart.symm u) := by
        have hsymm_cont : ContinuousAt (fun u ↦ projectiveSubmanifoldMap j (D.L.chart.symm u)) u₀ :=
          ((contMDiff_projectiveSubmanifoldMap (d := d) j).continuous.continuousAt.comp_of_eq
            (D.L.chart.symm.continuousOn.continuousAt
              (D.L.chart.open_target.mem_nhds (D.L.chart.map_source D.hp₀_src)))
            (D.L.chart.left_inv D.hp₀_src))
        have hγ_cont : ContinuousAt (fun u ↦ TauCeti.ComplexProjectiveSpace.affineChart D.i
            (projectiveSubmanifoldMap j (D.L.chart.symm u))) u₀ :=
          (haff_ev.self_of_nhds.continuousAt.comp_of_eq hsymm_cont
            (by rw [D.L.chart.left_inv D.hp₀_src]))
        filter_upwards [D.L.chart.open_target.mem_nhds (D.L.chart.map_source D.hp₀_src),
          hsymm_cont.eventually ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds
            (by simpa [u₀, D.L.chart.left_inv D.hp₀_src] using D.hi₀)),
          hγ_cont.eventually (D.straighten.open_source.mem_nhds
            (by simpa [w₀, u₀, D.L.chart.left_inv D.hp₀_src] using D.w₀_mem_source)),
          D.leftInv_comp] with u hu hu_aff hu_src hu_li
        have hΦγ : D.straighten (TauCeti.ComplexProjectiveSpace.affineChart D.i
            (projectiveSubmanifoldMap j (D.L.chart.symm u))) = (u, 0) := by
          rw [D.straighten_eq _ hu_src]
          refine Prod.ext hu_li (funext fun k ↦ heval_eqPolys (D.L.chart.symm u) ?_ hu_aff k)
          obtain ⟨q', hq'_eq, -⟩ := D.L.chart_symm_eval_val u hu
          rw [hq'_eq, Scheme.Analytification.toScheme_analytificationMap]; exact q'.toScheme.2
        rw [← hΦγ, D.straighten.left_inv hu_src, affineParam_affineChart_eq D.i hu_aff]
      have h0_p := congrArg (TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Fin d → ℂ)
        (X.Analytification ℂ) p (𝓝 p) le_rfl) hpb_zero
      rw [TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPullback, hφ _ le_rfl,
        Germ.coe_compTendsto, map_zero, ← Germ.coe_zero, Germ.coe_eq] at h0_p
      have h0_u : ∀ᶠ u in 𝓝 u₀, φ (projectiveSubmanifoldMap j (D.L.chart.symm u)) = 0 :=
        ((D.L.chart.symm.continuousOn.continuousAt
          (D.L.chart.open_target.mem_nhds (D.L.chart.map_source D.hp₀_src))).tendsto.mono_right
          (by rw [D.L.chart.left_inv D.hp₀_src])).eventually h0_p
      rw [TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPullback, htoFG_param, hφ _ le_rfl,
        map_zero, ← Germ.coe_zero, Germ.coe_compTendsto, Germ.coe_compTendsto, Germ.coe_eq]
      filter_upwards [hφ_symm, h0_u] with u hu1 hu2
      change φ (TauCeti.ComplexProjectiveSpace.affineParam D.i (D.straighten.symm (u, 0))) = 0
      rw [hu1, hu2]
    have ht_mem := mem_ideal_span_coordGerms_of_stalkPullback_zero u₀ (n - d) t ht_van
    let pbBack : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, (Fin d → ℂ) × (Fin (n - d) → ℂ))
        ((Fin d → ℂ) × (Fin (n - d) → ℂ))).presheaf.stalk (u₀, (0 : Fin (n - d) → ℂ)) →+*
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace n)).presheaf.stalk q :=
      hΦ_w₀ ▸ TauCeti.holomorphicStructureSheaf.stalkPullback
        (I := 𝓘(ℂ, Fin n → ℂ)) (J := 𝓘(ℂ, (Fin d → ℂ) × (Fin (n - d) → ℂ)))
        (f := D.straighten ∘ TauCeti.ComplexProjectiveSpace.affineChart D.i) (a := q)
        ((haff_ev.and (haff_ev.self_of_nhds.continuousAt.tendsto.eventually hΦ_fwd_ev)).mono
          fun y hy ↦ hy.2.comp y hy.1)
    have htoFG_back := toFilterGerm_stalkPullback_cast
      (f := D.straighten ∘ TauCeti.ComplexProjectiveSpace.affineChart D.i) (a := q)
      ((haff_ev.and (haff_ev.self_of_nhds.continuousAt.tendsto.eventually hΦ_fwd_ev)).mono
        fun y hy ↦ hy.2.comp y hy.1) hΦ_w₀
    have hrecover : pbBack t = s₀ := by
      apply TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective q
      obtain ⟨φ, -, hφ⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq q s₀
      rw [htoFG_back, htoFG_param, hφ _ le_rfl, Germ.coe_compTendsto, Germ.coe_compTendsto,
        Germ.coe_eq]
      filter_upwards [(TauCeti.ComplexProjectiveSpace.isOpen_affineOpen D.i).mem_nhds D.hi₀,
        haff_ev.self_of_nhds.continuousAt.eventually
          (D.straighten.open_source.mem_nhds D.w₀_mem_source)] with y hy hy_src
      change φ (TauCeti.ComplexProjectiveSpace.affineParam D.i
        (D.straighten.symm (D.straighten (TauCeti.ComplexProjectiveSpace.affineChart D.i y)))) =
        φ y
      rw [D.straighten.left_inv hy_src, affineParam_affineChart_eq D.i hy]
    let eQ_ring := eQ.commRingCatIsoToRingEquiv.toRingHom
    have hs_in : s ∈ Ideal.map (eQ_ring.comp pbBack)
        (Ideal.span (Set.range (normalCoordGerm (m := n - d) u₀))) := by
      have h2 := Ideal.mem_map_of_mem (eQ_ring.comp pbBack) ht_mem
      simpa [RingHom.comp_apply, eQ_ring, hrecover, hs_eq] using h2
    rw [Ideal.map_span] at hs_in
    refine Ideal.span_le.mpr ?_ hs_in
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    let W := projectiveSpaceBasicOpen ℂ n D.i
    have hqW : (projectiveSpaceComparison n).base q ∈ W :=
      (cpnToAnalytification_toScheme_mem_basicOpen_iff q D.i).mpr D.hi₀
    have hjW : j.base p.toScheme ∈ W := hbase_eq ▸ hqW
    let g_alg := (projectiveSpace ℂ n).presheaf.germ W (j.base p.toScheme) hjW
      (projectiveSpacePolySection D.i (D.eqPolys k))
    have hg_ker : g_alg ∈ RingHom.ker (j.stalkMap p.toScheme).hom := by
      change (j.toLRSHom.stalkMap p.toScheme) g_alg = 0
      rw [LocallyRingedSpace.stalkMap_germ_apply]
      have hres := X.presheaf.germ_res_apply (homOfLE D.V_le) p.toScheme hpV
        (j.app W (projectiveSpacePolySection D.i (D.eqPolys k)))
      rw [← hres, D.eqPolys_vanish_V k, map_zero]
    have hg_img : (((projectiveSpace ℂ n).presheaf.stalkSpecializes (specializes_of_eq hbase_eq) ≫
        (projectiveSpaceComparison n).stalkMap q).hom) g_alg =
        (eQ_ring.comp pbBack) (normalCoordGerm u₀ k) := by
      apply (ConcreteCategory.isIso_iff_bijective eQ.inv).mp inferInstance |>.1
      apply TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective q
      have hspec : (projectiveSpace ℂ n).presheaf.stalkSpecializes (specializes_of_eq hbase_eq)
          g_alg = (projectiveSpace ℂ n).presheaf.germ W _ hqW
            (projectiveSpacePolySection D.i (D.eqPolys k)) :=
        ConcreteCategory.congr_hom ((projectiveSpace ℂ n).presheaf.germ_stalkSpecializes
          hjW (specializes_of_eq hbase_eq)) _
      rw [CommRingCat.hom_comp, RingHom.comp_apply, hspec,
        LocallyRingedSpace.stalkMap_germ_apply]
      set W_an : Opens (TauCeti.ComplexProjectiveSpace n) :=
        (Opens.map (projectiveSpaceComparison n).base).obj W
      have hqW_an : q ∈ W_an := hqW
      let sec_an : (smoothSheafCommRing 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ)
          (TauCeti.ComplexProjectiveSpace n) ℂ).presheaf.obj (op W_an) :=
        (projectiveSpaceComparison n).c.app (op W) (projectiveSpacePolySection D.i (D.eqPolys k))
      have hlhs : eQ.inv ((smoothSheafCommRing 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ)
          (TauCeti.ComplexProjectiveSpace n) ℂ).presheaf.germ W_an q hqW_an sec_an) =
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ)
            (TauCeti.ComplexProjectiveSpace n)).presheaf.germ W_an q hqW_an
            ((TauCeti.holomorphicStructureSheaf.smoothSectionsEquiv 𝓘(ℂ, Fin n → ℂ)
              (TauCeti.ComplexProjectiveSpace n) W_an).symm sec_an) :=
        TauCeti.holomorphicStructureSheaf.smoothStalkIso_inv_germ q W_an hqW_an sec_an
      have hrhs : eQ.inv ((eQ_ring.comp pbBack) (normalCoordGerm u₀ k)) =
          pbBack (normalCoordGerm u₀ k) :=
        ConcreteCategory.congr_hom eQ.hom_inv_id (pbBack (normalCoordGerm u₀ k))
      change TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace n) q (𝓝 q) le_rfl
          (eQ.inv ((smoothSheafCommRing 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ)
            (TauCeti.ComplexProjectiveSpace n) ℂ).presheaf.germ W_an q hqW_an sec_an)) =
        TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace n) q (𝓝 q) le_rfl
          (eQ.inv ((eQ_ring.comp pbBack) (normalCoordGerm u₀ k)))
      rw [hlhs, hrhs, htoFG_back, toFilterGerm_normalCoordGerm, Germ.coe_compTendsto]
      rw [TauCeti.holomorphicStructureSheaf.toFilterGerm_germ (x := q) le_rfl hqW_an
        ((TauCeti.holomorphicStructureSheaf.smoothSectionsEquiv 𝓘(ℂ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace n) W_an).symm sec_an)
        (fun y ↦ MvPolynomial.eval (TauCeti.ComplexProjectiveSpace.affineChart D.i y)
          (D.eqPolys k))
        (fun y ↦ by
          have hy_aff : y.1 ∈ TauCeti.ComplexProjectiveSpace.affineOpen D.i :=
            (cpnToAnalytification_toScheme_mem_basicOpen_iff y.1 D.i).mp y.2
          have hval := TauCeti.holomorphicStructureSheaf.smoothSectionsEquiv_symm_apply
            (I := 𝓘(ℂ, Fin n → ℂ)) (X := TauCeti.ComplexProjectiveSpace n) W_an sec_an y
          rw [hval]
          exact evalSection_projectiveSpacePolySection D.i (D.eqPolys k) hy_aff
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2))]
      refine Germ.coe_eq.mpr ?_
      filter_upwards [haff_ev.self_of_nhds.continuousAt.eventually
          (D.straighten.open_source.mem_nhds D.w₀_mem_source)] with y hy_src
      change MvPolynomial.eval (TauCeti.ComplexProjectiveSpace.affineChart D.i y) (D.eqPolys k) =
        (D.straighten (TauCeti.ComplexProjectiveSpace.affineChart D.i y)).2 k
      rw [D.straighten_eq _ hy_src]
    rw [← hg_img]
    exact Ideal.mem_map_of_mem _ hg_ker
  · refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    obtain ⟨W, hjW, s_W, rfl⟩ := (projectiveSpace ℂ n).presheaf.exists_germ_eq a
    have hqW : (projectiveSpaceComparison n).base q ∈ W := hbase_eq.symm ▸ hjW
    have hpjW : p.toScheme ∈ j ⁻¹ᵁ W := hjW
    have hger : X.presheaf.germ (j ⁻¹ᵁ W) p.toScheme hpjW (j.app W s_W) = 0 := by
      have h0 : (j.toLRSHom.stalkMap p.toScheme)
          ((projectiveSpace ℂ n).presheaf.germ W (j.base p.toScheme) hjW s_W) = 0 := ha
      rwa [LocallyRingedSpace.stalkMap_germ_apply] at h0
    obtain ⟨V, hpV, iV, _, hres0⟩ := X.presheaf.germ_eq p.toScheme hpjW hpjW (j.app W s_W) 0
      (hger.trans (map_zero _).symm)
    rw [map_zero] at hres0
    have hVW : V ≤ j ⁻¹ᵁ W := leOfHom iV
    have hspec : (projectiveSpace ℂ n).presheaf.stalkSpecializes (specializes_of_eq hbase_eq)
        ((projectiveSpace ℂ n).presheaf.germ W (j.base p.toScheme) hjW s_W) =
        (projectiveSpace ℂ n).presheaf.germ W ((projectiveSpaceComparison n).base q) hqW s_W :=
      ConcreteCategory.congr_hom ((projectiveSpace ℂ n).presheaf.germ_stalkSpecializes
        hjW (specializes_of_eq hbase_eq)) s_W
    set W_an : Opens (TauCeti.ComplexProjectiveSpace n) :=
      (Opens.map (projectiveSpaceComparison n).base).obj W
    set W_X : Opens (X.Analytification ℂ) :=
      (Opens.map (projectiveSubmanifoldLRSHom X d j).base).obj W_an
    set V_an : Opens (X.Analytification ℂ) :=
      (Opens.map (smoothAnalytificationComparison X d).base).obj V
    have hVW_an : V_an ≤ W_X := fun x hx ↦ by
      have hxV : x.toScheme ∈ V := hx
      have hxW : j.base x.toScheme ∈ W := hVW hxV
      change (cpnToAnalytification n (projectiveSubmanifoldMap j x)).toScheme ∈ W
      rw [cpnToAnalytification_projectiveSubmanifoldMap,
        Scheme.Analytification.toScheme_analytificationMap]
      exact hxW
    have hpW_an : (projectiveSubmanifoldLRSHom X d j).base p ∈ W_an := hqW
    have hpV_an : p ∈ V_an := hpV
    change ((projectiveSubmanifoldLRSHom X d j).stalkMap p).hom
      (((projectiveSpaceComparison n).stalkMap q).hom
        ((projectiveSpace ℂ n).presheaf.stalkSpecializes (specializes_of_eq hbase_eq)
          ((projectiveSpace ℂ n).presheaf.germ W (j.base p.toScheme) hjW s_W))) = 0
    rw [hspec, LocallyRingedSpace.stalkMap_germ_apply]
    change ((projectiveSubmanifoldLRSHom X d j).stalkMap p)
      ((holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)).presheaf.germ
        W_an ((projectiveSubmanifoldLRSHom X d j).base p) hpW_an
        ((projectiveSpaceComparison n).c.app (op W) s_W)) = 0
    rw [LocallyRingedSpace.stalkMap_germ_apply]
    let sec_X := (projectiveSubmanifoldLRSHom X d j).c.app (op W_an)
      ((projectiveSpaceComparison n).c.app (op W) s_W)
    have hsec_zero : (holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)).presheaf.map
        (homOfLE hVW_an).op sec_X = 0 := by
      refine ContMDiffMap.ext fun ⟨x, hx⟩ ↦ ?_
      have hxV : x.toScheme ∈ V := hx
      have hxW : x.toScheme ∈ j ⁻¹ᵁ W := hVW hxV
      have htop_V : ⊤ ≤ x.hom ⁻¹ᵁ V :=
        Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hxV
      have htop_U : ⊤ ≤ x.hom ⁻¹ᵁ j ⁻¹ᵁ W :=
        Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hxW
      have htop_j : ⊤ ≤ (j.analytificationMap x).hom ⁻¹ᵁ W := by
        rw [Scheme.Hom.analytificationMap_hom]; exact htop_U
      have htop_q : ⊤ ≤ (cpnToAnalytification n (projectiveSubmanifoldMap j x)).hom ⁻¹ᵁ W := by
        rwa [cpnToAnalytification_projectiveSubmanifoldMap]
      change (cpnToAnalytification n (projectiveSubmanifoldMap j x)).evalSection W htop_q s_W = 0
      have hres0' : X.presheaf.map (homOfLE hVW).op (j.app W s_W) = 0 := hres0
      rw [evalSection_eq_of_eq (cpnToAnalytification_projectiveSubmanifoldMap j x) W htop_q htop_j,
        evalSection_analytificationMap j x W htop_j htop_U,
        ← Scheme.Analytification.evalSection_res hVW x htop_V htop_U, hres0', map_zero]
    have hres_germ := (holomorphicLocallyRingedSpace (Fin d → ℂ)
      (X.Analytification ℂ)).presheaf.germ_res_apply (homOfLE hVW_an) p hpV_an sec_X
    rw [← hres_germ, hsec_zero, map_zero]

end ClosedImmersionProperties

end

end AlgebraicGeometry.Kollar

