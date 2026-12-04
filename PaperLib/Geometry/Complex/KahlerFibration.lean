/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.TorusBundle
public import PaperLib.Geometry.Hodge.HiggsDolbeault
public import PaperLib.GroupTheory.Subgroup.VirtuallyAbelian
public import TauCeti.Geometry.Manifold.Complex.Submersion

import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Holomorphic Fibrations, Finite Étale Torus Quotients, and Augmented Irregularity

Foundational complex-manifold infrastructure for holomorphic fibrations, finite étale holomorphic
covers, finite étale torus quotients, and irregularity invariants:

- **Holomorphic fibrations**: `TauCeti.IsHolomorphicFibration`,
  `TauCeti.IsSmoothHolomorphicFibration`, `TauCeti.IsLocallyTrivialHolomorphicFibration`,
  `TauCeti.IsLocallyConstantHolomorphicFibration`, the implication chain
  locally constant `⇒` locally trivial `⇒` smooth `⇒` holomorphic fibration, closure laws, and
  `Prod.fst` for compact connected fibers.
- **Finite étale covers & torus quotients**: `TauCeti.IsFiniteEtaleHolomorphicCover`,
  `TauCeti.IsFiniteEtaleTorusQuotient`, stability under finite étale covers, compact complex tori
  `E / L`, and virtual abelianity of `FundamentalGroup`.
- **Irregularity**: `TauCeti.complexIrregularity`, pullback monotonicity (submersive and via
  Sard's theorem for Lindelöf manifolds), `TauCeti.augmentedIrregularitySet`,
  `TauCeti.augmentedIrregularity`, cover attainment (`Nat.sSup_mem`), descent of vanishing, and
  concrete `[Nontrivial]` witnesses on `OnePoint ℂ`, `TauCeti.GaussianComplexTorus`, and
  `TauCeti.GaussianComplexTorus × OnePoint ℂ`.

## Main declarations

- Holomorphic fibrations: `TauCeti.IsHolomorphicFibration`,
  `TauCeti.IsSmoothHolomorphicFibration`, `TauCeti.IsLocallyTrivialHolomorphicFibration`,
  `TauCeti.IsLocallyConstantHolomorphicFibration`, and `Prod.fst` theorems.
- Finite étale covers & torus quotients: `TauCeti.IsFiniteEtaleHolomorphicCover`,
  `TauCeti.IsFiniteEtaleTorusQuotient`, closure under covers, and `FundamentalGroup` virtual
  abelianity.
- Irregularity: `TauCeti.complexIrregularity`, pullback monotonicity,
  `TauCeti.augmentedIrregularitySet`, `TauCeti.augmentedIrregularity`, attainment, and descent.
- Witnesses on `OnePoint ℂ`, `TauCeti.GaussianComplexTorus`, and
  `TauCeti.GaussianComplexTorus × OnePoint ℂ`.
-/

@[expose] public section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### 1. Holomorphic fibrations and local-constancy hierarchy -/

section HolomorphicFibrations

universe uX uY uF

variable {E_X E_Y E_F H_X H_Y H_F : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℂ E_X]
  [NormedAddCommGroup E_Y] [NormedSpace ℂ E_Y]
  [NormedAddCommGroup E_F] [NormedSpace ℂ E_F]
  [TopologicalSpace H_X] [TopologicalSpace H_Y] [TopologicalSpace H_F]
  {X : Type uX} {Y : Type uY}
  [TopologicalSpace X] [ChartedSpace H_X X]
  [TopologicalSpace Y] [ChartedSpace H_Y Y]

variable (I_X : ModelWithCorners ℂ E_X H_X) (I_Y : ModelWithCorners ℂ E_Y H_Y) in
/-- A *holomorphic fibration* $\varphi : X \to Y$ between complex manifolds is a surjective,
proper holomorphic map with connected (preconnected) fibers. -/
def IsHolomorphicFibration (φ : X → Y) : Prop :=
  ContMDiff I_X I_Y ∞ φ ∧ Surjective φ ∧ IsProperMap φ ∧
    ∀ y : Y, IsPreconnected (φ ⁻¹' {y})

variable {I_X : ModelWithCorners ℂ E_X H_X} {I_Y : ModelWithCorners ℂ E_Y H_Y}

/-- Definitional equality for `TauCeti.IsHolomorphicFibration`. -/
theorem isHolomorphicFibration_def (φ : X → Y) :
    IsHolomorphicFibration I_X I_Y φ =
      (ContMDiff I_X I_Y ∞ φ ∧ Surjective φ ∧ IsProperMap φ ∧
        ∀ y : Y, IsPreconnected (φ ⁻¹' {y})) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsHolomorphicFibration`. -/
@[simp, grind =]
theorem isHolomorphicFibration_iff {φ : X → Y} :
    IsHolomorphicFibration I_X I_Y φ ↔
      ContMDiff I_X I_Y ∞ φ ∧ Surjective φ ∧ IsProperMap φ ∧
        ∀ y : Y, IsPreconnected (φ ⁻¹' {y}) :=
  Iff.rfl

namespace IsHolomorphicFibration

variable {φ : X → Y}

theorem contMDiff (hφ : IsHolomorphicFibration I_X I_Y φ) :
    ContMDiff I_X I_Y ∞ φ := hφ.1

theorem surjective (hφ : IsHolomorphicFibration I_X I_Y φ) : Surjective φ := hφ.2.1

theorem isProperMap (hφ : IsHolomorphicFibration I_X I_Y φ) : IsProperMap φ := hφ.2.2.1

theorem isPreconnected_fiber (hφ : IsHolomorphicFibration I_X I_Y φ) (y : Y) :
    IsPreconnected (φ ⁻¹' {y}) := hφ.2.2.2 y

/-- Every fiber of a holomorphic fibration is connected (nonempty and preconnected). -/
theorem isConnected_fiber (hφ : IsHolomorphicFibration I_X I_Y φ) (y : Y) :
    IsConnected (φ ⁻¹' {y}) :=
  ⟨let ⟨x, hx⟩ := hφ.surjective y; ⟨x, hx⟩, hφ.isPreconnected_fiber y⟩

/-- The identity map on a complex manifold is a holomorphic fibration. -/
protected theorem id (I_X : ModelWithCorners ℂ E_X H_X) :
    IsHolomorphicFibration I_X I_X (@id X) :=
  ⟨contMDiff_id, surjective_id, isProperMap_id, fun y ↦ by
    simpa only [preimage_id] using isPreconnected_singleton⟩

/-- The composition of two holomorphic fibrations is a holomorphic fibration. -/
theorem comp {E_Z H_Z : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℂ E_Z]
    [TopologicalSpace H_Z] {I_Z : ModelWithCorners ℂ E_Z H_Z}
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H_Z Z]
    {ψ : Y → Z} {φ : X → Y}
    (hψ : IsHolomorphicFibration I_Y I_Z ψ) (hφ : IsHolomorphicFibration I_X I_Y φ) :
    IsHolomorphicFibration I_X I_Z (ψ ∘ φ) := by
  refine ⟨hψ.contMDiff.comp hφ.contMDiff, hψ.surjective.comp hφ.surjective,
    hψ.isProperMap.comp hφ.isProperMap, fun z ↦ ?_⟩
  rw [preimage_comp]
  intro U V hU hV hsub ⟨xU, hxU_mem, hxU⟩ ⟨xV, hxV_mem, hxV⟩
  by_contra hdisj
  have hclosed : IsClosedMap φ := hφ.isProperMap.isClosedMap
  let U' : Set Y := (φ '' Uᶜ)ᶜ
  let V' : Set Y := (φ '' Vᶜ)ᶜ
  have hU'_open : IsOpen U' := (hclosed _ hU.isClosed_compl).isOpen_compl
  have hV'_open : IsOpen V' := (hclosed _ hV.isClosed_compl).isOpen_compl
  have hfib : ∀ y ∈ ψ ⁻¹' {z}, φ ⁻¹' {y} ⊆ U ∪ V := fun _ hy _ hx ↦
    hsub (show φ _ ∈ ψ ⁻¹' {z} from (show φ _ = _ from hx) ▸ hy)
  have hK_sub : ψ ⁻¹' {z} ⊆ U' ∪ V' := by
    intro y hy
    by_contra hnot
    simp only [mem_union, not_or, U', V', mem_compl_iff, not_not, mem_image] at hnot
    obtain ⟨⟨a, ha_notU, rfl⟩, ⟨b, hb_notV, hab⟩⟩ := hnot
    have haV : a ∈ V := (hfib _ hy (rfl : a ∈ φ ⁻¹' {φ a})).resolve_left ha_notU
    have hbU : b ∈ U := (hfib _ hy (hab : b ∈ φ ⁻¹' {φ a})).resolve_right hb_notV
    obtain ⟨w, hw_fib, hw_inter⟩ :=
      hφ.isPreconnected_fiber (φ a) U V hU hV (hfib _ hy) ⟨b, hab, hbU⟩ ⟨a, rfl, haV⟩
    exact hdisj
      ⟨w, show φ w ∈ ψ ⁻¹' {z} from (show φ w = φ a from hw_fib) ▸ hy, hw_inter⟩
  have hU'_ne : (ψ ⁻¹' {z} ∩ U').Nonempty := by
    refine ⟨φ xU, hxU_mem, fun ⟨x', hx', hfx⟩ ↦ ?_⟩
    have hx'V : x' ∈ V := (hfib _ hxU_mem hfx).resolve_left hx'
    obtain ⟨w, hw_fib, hw_inter⟩ := hφ.isPreconnected_fiber (φ xU) U V hU hV
      (hfib _ hxU_mem) ⟨xU, rfl, hxU⟩ ⟨x', hfx, hx'V⟩
    exact hdisj ⟨w,
      show φ w ∈ ψ ⁻¹' {z} from (show φ w = φ xU from hw_fib) ▸ hxU_mem, hw_inter⟩
  have hV'_ne : (ψ ⁻¹' {z} ∩ V').Nonempty := by
    refine ⟨φ xV, hxV_mem, fun ⟨x', hx', hfx⟩ ↦ ?_⟩
    have hx'U : x' ∈ U := (hfib _ hxV_mem hfx).resolve_right hx'
    obtain ⟨w, hw_fib, hw_inter⟩ := hφ.isPreconnected_fiber (φ xV) U V hU hV
      (hfib _ hxV_mem) ⟨x', hfx, hx'U⟩ ⟨xV, rfl, hxV⟩
    exact hdisj ⟨w,
      show φ w ∈ ψ ⁻¹' {z} from (show φ w = φ xV from hw_fib) ▸ hxV_mem, hw_inter⟩
  obtain ⟨y, hy_mem, hyU', hyV'⟩ :=
    hψ.isPreconnected_fiber z U' V' hU'_open hV'_open hK_sub hU'_ne hV'_ne
  obtain ⟨x, rfl⟩ := hφ.surjective y
  exact hdisj ⟨x, hy_mem, by_contra fun h ↦ hyU' ⟨x, h, rfl⟩,
    by_contra fun h ↦ hyV' ⟨x, h, rfl⟩⟩

end IsHolomorphicFibration

variable (I_X : ModelWithCorners ℂ E_X H_X) (I_Y : ModelWithCorners ℂ E_Y H_Y) in
/-- A *smooth holomorphic fibration* $\varphi : X \to Y$ is a holomorphic fibration that is
everywhere a holomorphic submersion. -/
def IsSmoothHolomorphicFibration (φ : X → Y) : Prop :=
  IsHolomorphicFibration I_X I_Y φ ∧ Manifold.IsSubmersion I_X I_Y ∞ φ

/-- Definitional equality for `TauCeti.IsSmoothHolomorphicFibration`. -/
theorem isSmoothHolomorphicFibration_def (φ : X → Y) :
    IsSmoothHolomorphicFibration I_X I_Y φ =
      (IsHolomorphicFibration I_X I_Y φ ∧ Manifold.IsSubmersion I_X I_Y ∞ φ) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsSmoothHolomorphicFibration`. -/
@[simp, grind =]
theorem isSmoothHolomorphicFibration_iff {φ : X → Y} :
    IsSmoothHolomorphicFibration I_X I_Y φ ↔
      IsHolomorphicFibration I_X I_Y φ ∧ Manifold.IsSubmersion I_X I_Y ∞ φ :=
  Iff.rfl

namespace IsSmoothHolomorphicFibration

variable {φ : X → Y}

theorem isHolomorphicFibration (hφ : IsSmoothHolomorphicFibration I_X I_Y φ) :
    IsHolomorphicFibration I_X I_Y φ := hφ.1

theorem isSubmersion (hφ : IsSmoothHolomorphicFibration I_X I_Y φ) :
    Manifold.IsSubmersion I_X I_Y ∞ φ := hφ.2

/-- The identity map on a complex manifold is a smooth holomorphic fibration. -/
protected theorem id (I_X : ModelWithCorners ℂ E_X H_X) [IsManifold I_X ∞ X] :
    IsSmoothHolomorphicFibration I_X I_X (@id X) :=
  ⟨IsHolomorphicFibration.id I_X, Manifold.IsSubmersion.id⟩

end IsSmoothHolomorphicFibration

/-- Between finite-dimensional complex manifolds, a holomorphic fibration is smooth if and only
if its complex differential is surjective at every point. -/
theorem isSmoothHolomorphicFibration_iff_surjective_mfderiv
    [FiniteDimensional ℂ E_X] [FiniteDimensional ℂ E_Y]
    [I_X.Boundaryless] [I_Y.Boundaryless]
    [IsManifold I_X 1 X] [IsManifold I_Y 1 Y] {φ : X → Y} :
    IsSmoothHolomorphicFibration I_X I_Y φ ↔
      IsHolomorphicFibration I_X I_Y φ ∧
        ∀ x : X, Surjective (mfderiv I_X I_Y φ x) := by
  refine ⟨fun h ↦ ⟨h.1, fun x ↦ h.2.surjective_mfderiv (by simp) x⟩,
    fun ⟨hφ, hs⟩ ↦ ⟨hφ, ?_⟩⟩
  have hmd := hφ.contMDiff.mdifferentiable (by simp)
  exact (hmd.isSubmersionOfComplement_of_surjective_mfderiv (n := ∞) (by simp) hs).isSubmersion

section FiberTrivializations

variable (I_X : ModelWithCorners ℂ E_X H_X) (I_Y : ModelWithCorners ℂ E_Y H_Y)
  (I_F : ModelWithCorners ℂ E_F H_F) (F : Type uF)
  [TopologicalSpace F] [ChartedSpace H_F F]

/-- A *locally trivial holomorphic fibration* $\varphi : X \to Y$ with typical fiber $F$ is a
holomorphic fibration admitting holomorphic local trivializations over an open cover of $Y$. -/
def IsLocallyTrivialHolomorphicFibration (φ : X → Y) : Prop :=
  IsHolomorphicFibration I_X I_Y φ ∧
    ∀ y : Y, ∃ (U : Set Y) (e : OpenPartialHomeomorph X (Y × F)),
      y ∈ U ∧ IsOpen U ∧ e.source = φ ⁻¹' U ∧ e.target = U ×ˢ Set.univ ∧
        (∀ x ∈ φ ⁻¹' U, (e x).1 = φ x) ∧
        ContMDiffOn I_X (I_Y.prod I_F) ∞ e e.source ∧
        ContMDiffOn (I_Y.prod I_F) I_X ∞ e.symm e.target

variable {I_X I_Y I_F F}

/-- Definitional equality for `TauCeti.IsLocallyTrivialHolomorphicFibration`. -/
theorem isLocallyTrivialHolomorphicFibration_def (φ : X → Y) :
    IsLocallyTrivialHolomorphicFibration I_X I_Y I_F F φ =
      (IsHolomorphicFibration I_X I_Y φ ∧
        ∀ y : Y, ∃ (U : Set Y) (e : OpenPartialHomeomorph X (Y × F)),
          y ∈ U ∧ IsOpen U ∧ e.source = φ ⁻¹' U ∧ e.target = U ×ˢ Set.univ ∧
            (∀ x ∈ φ ⁻¹' U, (e x).1 = φ x) ∧
            ContMDiffOn I_X (I_Y.prod I_F) ∞ e e.source ∧
            ContMDiffOn (I_Y.prod I_F) I_X ∞ e.symm e.target) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsLocallyTrivialHolomorphicFibration`. -/
@[simp, grind =]
theorem isLocallyTrivialHolomorphicFibration_iff {φ : X → Y} :
    IsLocallyTrivialHolomorphicFibration I_X I_Y I_F F φ ↔
      IsHolomorphicFibration I_X I_Y φ ∧
        ∀ y : Y, ∃ (U : Set Y) (e : OpenPartialHomeomorph X (Y × F)),
          y ∈ U ∧ IsOpen U ∧ e.source = φ ⁻¹' U ∧ e.target = U ×ˢ Set.univ ∧
            (∀ x ∈ φ ⁻¹' U, (e x).1 = φ x) ∧
            ContMDiffOn I_X (I_Y.prod I_F) ∞ e e.source ∧
            ContMDiffOn (I_Y.prod I_F) I_X ∞ e.symm e.target :=
  Iff.rfl

theorem IsLocallyTrivialHolomorphicFibration.isHolomorphicFibration {φ : X → Y}
    (hφ : IsLocallyTrivialHolomorphicFibration I_X I_Y I_F F φ) :
    IsHolomorphicFibration I_X I_Y φ := hφ.1

/-- Every locally trivial holomorphic fibration between finite-dimensional complex manifolds is a
smooth holomorphic fibration. -/
theorem IsLocallyTrivialHolomorphicFibration.isSmoothHolomorphicFibration
    [FiniteDimensional ℂ E_X] [FiniteDimensional ℂ E_Y]
    [I_X.Boundaryless] [I_Y.Boundaryless]
    [IsManifold I_X 1 X] [IsManifold I_Y 1 Y] {φ : X → Y}
    (hφ : IsLocallyTrivialHolomorphicFibration I_X I_Y I_F F φ) :
    IsSmoothHolomorphicFibration I_X I_Y φ := by
  rw [isSmoothHolomorphicFibration_iff_surjective_mfderiv]
  refine ⟨hφ.1, fun x ↦ ?_⟩
  obtain ⟨U, e, hyU, hU_open, hsrc, htgt, hproj, _, hesymm⟩ := hφ.2 (φ x)
  let z₀ : F := (e x).2
  let s : Y → X := fun y' ↦ e.symm (y', z₀)
  have hx_src : x ∈ e.source := by rw [hsrc]; exact hyU
  have hex : (e x).1 = φ x := hproj x (hsrc ▸ hx_src)
  have hs_diff : MDifferentiableAt I_Y I_X s (φ x) := by
    have hpair : ContMDiffAt I_Y (I_Y.prod I_F) ∞ (fun y' : Y ↦ (y', z₀)) (φ x) :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hesymm_at : ContMDiffAt (I_Y.prod I_F) I_X ∞ e.symm (φ x, z₀) :=
      hesymm.contMDiffAt (e.open_target.mem_nhds (by rw [htgt]; exact ⟨hyU, trivial⟩))
    exact (hesymm_at.comp (φ x) hpair).mdifferentiableAt (by simp)
  have hφ_diff : MDifferentiableAt I_X I_Y φ (s (φ x)) :=
    (hφ.1.contMDiff (s (φ x))).mdifferentiableAt (by simp)
  have hs_val : s (φ x) = x := by
    have heq : (φ x, z₀) = e x := Prod.ext hex.symm rfl
    change e.symm (φ x, z₀) = x
    rw [heq, e.left_inv hx_src]
  have hcomp_eq : φ ∘ s =ᶠ[𝓝 (φ x)] id := by
    filter_upwards [hU_open.mem_nhds hyU] with y' hy'
    have hy'_tgt : (y', z₀) ∈ e.target := by rw [htgt]; exact ⟨hy', trivial⟩
    have hmem : e.symm (y', z₀) ∈ φ ⁻¹' U := hsrc ▸ e.map_target hy'_tgt
    calc φ (s y') = (e (e.symm (y', z₀))).1 := (hproj _ hmem).symm
      _ = y' := by rw [e.right_inv hy'_tgt]
  have hcomp_deriv := mfderiv_comp (φ x) hφ_diff hs_diff
  rw [hcomp_eq.mfderiv_eq, mfderiv_id, hs_val] at hcomp_deriv
  intro v
  exact ⟨mfderiv I_Y I_X s (φ x) v, DFunLike.congr_fun hcomp_deriv.symm v⟩

variable (I_X I_Y I_F F) in
/-- A *locally constant holomorphic fibration* $\varphi : X \to Y$ with fiber $F$ is a holomorphic
fibration equipped with an open trivializing cover $\{U_i\}_{i \in \iota}$ of $Y$ whose fiber
transition maps $(y, z) \mapsto (e_j(e_i^{-1}(y, z)))_2$ are locally independent of $y$. -/
def IsLocallyConstantHolomorphicFibration (φ : X → Y) : Prop :=
  IsHolomorphicFibration I_X I_Y φ ∧
    ∃ (ι : Type (max uX uY uF)) (U : ι → Set Y)
      (e : ∀ _ : ι, OpenPartialHomeomorph X (Y × F)),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = Set.univ) ∧
      (∀ i, (e i).source = φ ⁻¹' U i ∧ (e i).target = U i ×ˢ Set.univ ∧
        (∀ x ∈ φ ⁻¹' U i, (e i x).1 = φ x) ∧
        ContMDiffOn I_X (I_Y.prod I_F) ∞ (e i) (e i).source ∧
        ContMDiffOn (I_Y.prod I_F) I_X ∞ (e i).symm (e i).target) ∧
      ∀ i j : ι, ∀ y₀ ∈ U i ∩ U j,
        ∃ W : Set Y, y₀ ∈ W ∧ IsOpen W ∧ W ⊆ U i ∩ U j ∧
          ∀ y₁ ∈ W, ∀ y₂ ∈ W, ∀ z : F,
            (e j ((e i).symm (y₁, z))).2 = (e j ((e i).symm (y₂, z))).2

/-- Definitional equality for `TauCeti.IsLocallyConstantHolomorphicFibration`. -/
theorem isLocallyConstantHolomorphicFibration_def (φ : X → Y) :
    IsLocallyConstantHolomorphicFibration I_X I_Y I_F F φ =
      (IsHolomorphicFibration I_X I_Y φ ∧
        ∃ (ι : Type (max uX uY uF)) (U : ι → Set Y)
          (e : ∀ _ : ι, OpenPartialHomeomorph X (Y × F)),
          (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = Set.univ) ∧
          (∀ i, (e i).source = φ ⁻¹' U i ∧ (e i).target = U i ×ˢ Set.univ ∧
            (∀ x ∈ φ ⁻¹' U i, (e i x).1 = φ x) ∧
            ContMDiffOn I_X (I_Y.prod I_F) ∞ (e i) (e i).source ∧
            ContMDiffOn (I_Y.prod I_F) I_X ∞ (e i).symm (e i).target) ∧
          ∀ i j : ι, ∀ y₀ ∈ U i ∩ U j,
            ∃ W : Set Y, y₀ ∈ W ∧ IsOpen W ∧ W ⊆ U i ∩ U j ∧
              ∀ y₁ ∈ W, ∀ y₂ ∈ W, ∀ z : F,
                (e j ((e i).symm (y₁, z))).2 = (e j ((e i).symm (y₂, z))).2) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsLocallyConstantHolomorphicFibration`. -/
@[simp, grind =]
theorem isLocallyConstantHolomorphicFibration_iff {φ : X → Y} :
    IsLocallyConstantHolomorphicFibration I_X I_Y I_F F φ ↔
      IsHolomorphicFibration I_X I_Y φ ∧
        ∃ (ι : Type (max uX uY uF)) (U : ι → Set Y)
          (e : ∀ _ : ι, OpenPartialHomeomorph X (Y × F)),
          (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = Set.univ) ∧
          (∀ i, (e i).source = φ ⁻¹' U i ∧ (e i).target = U i ×ˢ Set.univ ∧
            (∀ x ∈ φ ⁻¹' U i, (e i x).1 = φ x) ∧
            ContMDiffOn I_X (I_Y.prod I_F) ∞ (e i) (e i).source ∧
            ContMDiffOn (I_Y.prod I_F) I_X ∞ (e i).symm (e i).target) ∧
          ∀ i j : ι, ∀ y₀ ∈ U i ∩ U j,
            ∃ W : Set Y, y₀ ∈ W ∧ IsOpen W ∧ W ⊆ U i ∩ U j ∧
              ∀ y₁ ∈ W, ∀ y₂ ∈ W, ∀ z : F,
                (e j ((e i).symm (y₁, z))).2 = (e j ((e i).symm (y₂, z))).2 :=
  Iff.rfl

theorem IsLocallyConstantHolomorphicFibration.isHolomorphicFibration {φ : X → Y}
    (hφ : IsLocallyConstantHolomorphicFibration I_X I_Y I_F F φ) :
    IsHolomorphicFibration I_X I_Y φ := hφ.1

/-- Every locally constant holomorphic fibration is locally trivial. -/
theorem IsLocallyConstantHolomorphicFibration.isLocallyTrivialHolomorphicFibration {φ : X → Y}
    (hφ : IsLocallyConstantHolomorphicFibration I_X I_Y I_F F φ) :
    IsLocallyTrivialHolomorphicFibration I_X I_Y I_F F φ := by
  refine ⟨hφ.1, fun y ↦ ?_⟩
  obtain ⟨ι, U, e, hU_open, hcover, he, -⟩ := hφ.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ y)
  obtain ⟨hsrc, htgt, hproj, hmd, hmd_symm⟩ := he i
  exact ⟨U i, e i, hi, hU_open i, hsrc, htgt, hproj, hmd, hmd_symm⟩

section ProductProjection

/-- The first projection `Prod.fst : Y × F → Y` onto a complex manifold with compact connected
complex fiber `F` is a locally constant holomorphic fibration. -/
theorem isLocallyConstantHolomorphicFibration_fst [CompactSpace F] [ConnectedSpace F] :
    IsLocallyConstantHolomorphicFibration (I_Y.prod I_F) I_Y I_F F (@Prod.fst Y F) := by
  refine ⟨⟨contMDiff_fst, Prod.fst_surjective, isProperMap_fst_of_compactSpace,
    fun y ↦ ?_⟩, ?_⟩
  · have hpre : (@Prod.fst Y F) ⁻¹' {y} = ({y} : Set Y) ×ˢ (univ : Set F) := by
      ext p; simp
    rw [hpre]
    exact isPreconnected_singleton.prod isPreconnected_univ
  · refine ⟨PUnit.{max uY uF + 1}, fun _ ↦ univ, fun _ ↦ OpenPartialHomeomorph.refl (Y × F),
      fun _ ↦ isOpen_univ, by ext y; simp, fun _ ↦ ⟨by simp, by simp, fun _ _ ↦ rfl,
      contMDiffOn_id, contMDiffOn_id⟩, fun _ _ _ _ ↦
        ⟨univ, trivial, isOpen_univ, by simp, fun _ _ _ _ _ ↦ rfl⟩⟩

/-- The first projection `Prod.fst : Y × F → Y` with compact connected complex fiber `F` is a
locally trivial holomorphic fibration. -/
theorem isLocallyTrivialHolomorphicFibration_fst [CompactSpace F] [ConnectedSpace F] :
    IsLocallyTrivialHolomorphicFibration (I_Y.prod I_F) I_Y I_F F (@Prod.fst Y F) :=
  (isLocallyConstantHolomorphicFibration_fst (I_Y := I_Y) (I_F := I_F) (Y := Y) (F := F))
    |>.isLocallyTrivialHolomorphicFibration

/-- The first projection `Prod.fst : Y × F → Y` with compact connected complex fiber `F` is a
smooth holomorphic fibration. -/
theorem isSmoothHolomorphicFibration_fst [CompactSpace F] [ConnectedSpace F]
    [IsManifold I_Y ∞ Y] [IsManifold I_F ∞ F] :
    IsSmoothHolomorphicFibration (I_Y.prod I_F) I_Y (@Prod.fst Y F) :=
  ⟨(isLocallyConstantHolomorphicFibration_fst (I_Y := I_Y) (I_F := I_F)
      (Y := Y) (F := F)).isHolomorphicFibration,
    Manifold.isSubmersion_fst⟩

/-- The first projection `Prod.fst : Y × F → Y` with compact connected complex fiber `F` is a
holomorphic fibration. -/
theorem isHolomorphicFibration_fst [CompactSpace F] [ConnectedSpace F] :
    IsHolomorphicFibration (I_Y.prod I_F) I_Y (@Prod.fst Y F) :=
  (isLocallyConstantHolomorphicFibration_fst (I_Y := I_Y) (I_F := I_F) (Y := Y) (F := F))
    |>.isHolomorphicFibration

end ProductProjection

end FiberTrivializations

end HolomorphicFibrations

/-! ### 2. Finite étale holomorphic covers and finite étale torus quotients -/

section FiniteEtaleCovers

variable {E_X' E_X H_X' H_X : Type*}
  [NormedAddCommGroup E_X'] [NormedSpace ℂ E_X']
  [NormedAddCommGroup E_X] [NormedSpace ℂ E_X]
  [TopologicalSpace H_X'] [TopologicalSpace H_X]
  {X' X : Type*} [TopologicalSpace X'] [ChartedSpace H_X' X']
  [TopologicalSpace X] [ChartedSpace H_X X]

variable (I_X' : ModelWithCorners ℂ E_X' H_X') (I_X : ModelWithCorners ℂ E_X H_X) in
/-- A *finite étale holomorphic cover* $\nu : X' \to X$ is a finite topological covering map
that is everywhere a holomorphic local diffeomorphism. -/
def IsFiniteEtaleHolomorphicCover (ν : X' → X) : Prop :=
  IsFiniteCover ν ∧ IsLocalDiffeomorph I_X' I_X ∞ ν

variable {I_X' : ModelWithCorners ℂ E_X' H_X'} {I_X : ModelWithCorners ℂ E_X H_X}

/-- Definitional equality for `TauCeti.IsFiniteEtaleHolomorphicCover`. -/
theorem isFiniteEtaleHolomorphicCover_def (ν : X' → X) :
    IsFiniteEtaleHolomorphicCover I_X' I_X ν =
      (IsFiniteCover ν ∧ IsLocalDiffeomorph I_X' I_X ∞ ν) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsFiniteEtaleHolomorphicCover`. -/
@[simp, grind =]
theorem isFiniteEtaleHolomorphicCover_iff {ν : X' → X} :
    IsFiniteEtaleHolomorphicCover I_X' I_X ν ↔
      IsFiniteCover ν ∧ IsLocalDiffeomorph I_X' I_X ∞ ν :=
  Iff.rfl

namespace IsFiniteEtaleHolomorphicCover

variable {ν : X' → X}

theorem isFiniteCover (hν : IsFiniteEtaleHolomorphicCover I_X' I_X ν) :
    IsFiniteCover ν := hν.1

theorem isLocalDiffeomorph (hν : IsFiniteEtaleHolomorphicCover I_X' I_X ν) :
    IsLocalDiffeomorph I_X' I_X ∞ ν := hν.2

theorem contMDiff (hν : IsFiniteEtaleHolomorphicCover I_X' I_X ν) :
    ContMDiff I_X' I_X ∞ ν := hν.2.contMDiff

theorem surjective (hν : IsFiniteEtaleHolomorphicCover I_X' I_X ν) :
    Surjective ν := hν.1.surjective

/-- The identity map on a complex manifold is a finite étale holomorphic cover. -/
protected theorem id (I_X : ModelWithCorners ℂ E_X H_X) :
    IsFiniteEtaleHolomorphicCover I_X I_X (@id X) :=
  ⟨IsFiniteCover.id, (Diffeomorph.refl I_X X ∞).isLocalDiffeomorph⟩

/-- The composition of two finite étale holomorphic covers is a finite étale holomorphic cover. -/
theorem comp {E_X'' H_X'' : Type*} [NormedAddCommGroup E_X''] [NormedSpace ℂ E_X'']
    [TopologicalSpace H_X''] {I_X'' : ModelWithCorners ℂ E_X'' H_X''}
    {X'' : Type*} [TopologicalSpace X''] [ChartedSpace H_X'' X'']
    {μ : X'' → X'} {ν : X' → X}
    (hν : IsFiniteEtaleHolomorphicCover I_X' I_X ν)
    (hμ : IsFiniteEtaleHolomorphicCover I_X'' I_X' μ) :
    IsFiniteEtaleHolomorphicCover I_X'' I_X (ν ∘ μ) :=
  ⟨hν.isFiniteCover.comp hμ.isFiniteCover, fun x'' ↦
    (hμ.isLocalDiffeomorph x'').comp (K := I_X) (P := X) (hν.isLocalDiffeomorph (μ x''))⟩

/-- A finite étale holomorphic cover with nonempty domain equates the complex model dimensions. -/
theorem finrank_eq [Nonempty X']
    (hν : IsFiniteEtaleHolomorphicCover I_X' I_X ν) :
    Module.finrank ℂ E_X' = Module.finrank ℂ E_X := by
  obtain ⟨x'⟩ := ‹Nonempty X'›
  exact ((hν.isLocalDiffeomorph x').mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    |>.finrank_eq

end IsFiniteEtaleHolomorphicCover

variable (E_Y : Type*) [NormedAddCommGroup E_Y] [NormedSpace ℂ E_Y]

/-- A complex manifold $Y$ is a *finite étale torus quotient* if there exist a discrete lattice
$L \le \mathbb{C}^{\dim Y}$ with compact quotient $T = \mathbb{C}^{\dim Y}/L$ and a finite
étale holomorphic cover $\nu : T \to Y$. -/
def IsFiniteEtaleTorusQuotient (Y : Type*) [TopologicalSpace Y] [ChartedSpace E_Y Y] : Prop :=
  ∃ (L : AddSubgroup (Fin (Module.finrank ℂ E_Y) → ℂ)) (_ : DiscreteTopology L)
    (_ : CompactSpace (AddAction.orbitRel.Quotient L (Fin (Module.finrank ℂ E_Y) → ℂ)))
    (ν : AddAction.orbitRel.Quotient L (Fin (Module.finrank ℂ E_Y) → ℂ) → Y),
    IsFiniteEtaleHolomorphicCover 𝓘(ℂ, Fin (Module.finrank ℂ E_Y) → ℂ) 𝓘(ℂ, E_Y) ν

/-- Definitional equality for `TauCeti.IsFiniteEtaleTorusQuotient`. -/
theorem isFiniteEtaleTorusQuotient_def (Y : Type*) [TopologicalSpace Y] [ChartedSpace E_Y Y] :
    IsFiniteEtaleTorusQuotient E_Y Y =
      ∃ (L : AddSubgroup (Fin (Module.finrank ℂ E_Y) → ℂ)) (_ : DiscreteTopology L)
        (_ : CompactSpace (AddAction.orbitRel.Quotient L (Fin (Module.finrank ℂ E_Y) → ℂ)))
        (ν : AddAction.orbitRel.Quotient L (Fin (Module.finrank ℂ E_Y) → ℂ) → Y),
        IsFiniteEtaleHolomorphicCover
          𝓘(ℂ, Fin (Module.finrank ℂ E_Y) → ℂ) 𝓘(ℂ, E_Y) ν :=
  rfl

/-- Unfolding characterization of `TauCeti.IsFiniteEtaleTorusQuotient`. -/
@[simp, grind =]
theorem isFiniteEtaleTorusQuotient_iff {Y : Type*} [TopologicalSpace Y] [ChartedSpace E_Y Y] :
    IsFiniteEtaleTorusQuotient E_Y Y ↔
      ∃ (L : AddSubgroup (Fin (Module.finrank ℂ E_Y) → ℂ)) (_ : DiscreteTopology L)
        (_ : CompactSpace (AddAction.orbitRel.Quotient L (Fin (Module.finrank ℂ E_Y) → ℂ)))
        (ν : AddAction.orbitRel.Quotient L (Fin (Module.finrank ℂ E_Y) → ℂ) → Y),
        IsFiniteEtaleHolomorphicCover
          𝓘(ℂ, Fin (Module.finrank ℂ E_Y) → ℂ) 𝓘(ℂ, E_Y) ν :=
  Iff.rfl

variable {E_Y}

private lemma compactSpace_orbitRelQuotient_toIntSubmodule {V : Type*} [TopologicalSpace V]
    [AddCommGroup V] (L : AddSubgroup V) [CompactSpace (AddAction.orbitRel.Quotient L V)] :
    CompactSpace (AddAction.orbitRel.Quotient L.toIntSubmodule V) := by
  let f : AddAction.orbitRel.Quotient L V → AddAction.orbitRel.Quotient L.toIntSubmodule V :=
    Quotient.lift (Quotient.mk _) fun _ _ ⟨g, hg⟩ ↦ Quotient.sound ⟨⟨g.1, g.2⟩, hg⟩
  have hf : Continuous f := Continuous.quotient_lift continuous_quotient_mk' _
  have hsurj : Surjective f := fun q ↦ Quotient.inductionOn q fun v ↦ ⟨Quotient.mk _ v, rfl⟩
  exact ⟨by rw [← hsurj.range_eq, ← image_univ]; exact isCompact_univ.image hf⟩

private lemma isFiniteEtaleTorusQuotient_of_submodule_cover
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E_Y Y]
    (L : Submodule ℤ V) [DiscreteTopology L]
    [CompactSpace (AddAction.orbitRel.Quotient L V)]
    {ν : AddAction.orbitRel.Quotient L V → Y}
    (hν : IsFiniteEtaleHolomorphicCover 𝓘(ℂ, V) 𝓘(ℂ, E_Y) ν)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ E_Y) :
    IsFiniteEtaleTorusQuotient E_Y Y := by
  let eL : (Fin (Module.finrank ℂ E_Y) → ℂ) ≃L[ℂ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  let L' : Submodule ℤ (Fin (Module.finrank ℂ E_Y) → ℂ) :=
    L.comap (eL.toLinearMap.restrictScalars ℤ)
  have : DiscreteTopology L' :=
    DiscreteTopology.of_continuous_injective (f := fun x : L' ↦ (⟨eL x.1, x.2⟩ : L))
      ((eL.continuous.comp continuous_subtype_val).subtype_mk _)
      fun _ _ h ↦ Subtype.ext (eL.injective (congrArg Subtype.val h))
  have hmap : L'.map (eL.toLinearMap.restrictScalars ℤ) = L := by
    ext v
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, L', Submodule.mem_comap]
    exact ⟨fun ⟨_, hw, hwv⟩ ↦ hwv ▸ hw,
      fun hv ↦ ⟨eL.symm v, by simpa using hv, eL.apply_symm_apply v⟩⟩
  let Φ : AddAction.orbitRel.Quotient L' (Fin (Module.finrank ℂ E_Y) → ℂ)
      ≃ₘ^∞⟮𝓘(ℂ, Fin (Module.finrank ℂ E_Y) → ℂ), 𝓘(ℂ, V)⟯
      AddAction.orbitRel.Quotient L V :=
    L'.orbitRelQuotientDiffeomorph L (eL.toLinearEquiv.restrictScalars ℤ)
      hmap eL.contDiff eL.symm.contDiff
  have hcomp :
      CompactSpace (AddAction.orbitRel.Quotient L'.toAddSubgroup
        (Fin (Module.finrank ℂ E_Y) → ℂ)) :=
    Φ.toHomeomorph.symm.compactSpace
  have hΦ : IsFiniteEtaleHolomorphicCover
      𝓘(ℂ, Fin (Module.finrank ℂ E_Y) → ℂ) 𝓘(ℂ, V) Φ :=
    ⟨Φ.toHomeomorph.isFiniteCover, Φ.isLocalDiffeomorph⟩
  exact ⟨L'.toAddSubgroup, inferInstance, hcomp, ν ∘ Φ, hν.comp hΦ⟩

/-- Every compact complex torus `AddAction.orbitRel.Quotient L V` is a finite étale torus
quotient. -/
theorem isFiniteEtaleTorusQuotient_orbitRelQuotient
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (L : AddSubgroup V) [DiscreteTopology L]
    [CompactSpace (AddAction.orbitRel.Quotient L V)] :
    IsFiniteEtaleTorusQuotient V (AddAction.orbitRel.Quotient L V) := by
  have : DiscreteTopology L.toIntSubmodule := (inferInstance : DiscreteTopology L)
  have : CompactSpace (AddAction.orbitRel.Quotient L.toIntSubmodule V) :=
    compactSpace_orbitRelQuotient_toIntSubmodule L
  exact isFiniteEtaleTorusQuotient_of_submodule_cover L.toIntSubmodule
    (IsFiniteEtaleHolomorphicCover.id 𝓘(ℂ, V)) rfl

/-- Finite étale torus quotients are stable under further finite étale holomorphic covers
`Y' → Y`. -/
theorem IsFiniteEtaleTorusQuotient.of_isFiniteEtaleHolomorphicCover
    {E_Y' : Type*} [NormedAddCommGroup E_Y'] [NormedSpace ℂ E_Y']
    {Y' Y : Type*} [TopologicalSpace Y'] [ChartedSpace E_Y' Y']
    [TopologicalSpace Y] [ChartedSpace E_Y Y]
    {ν' : Y' → Y} (hν' : IsFiniteEtaleHolomorphicCover 𝓘(ℂ, E_Y') 𝓘(ℂ, E_Y) ν')
    (hY' : IsFiniteEtaleTorusQuotient E_Y' Y') :
    IsFiniteEtaleTorusQuotient E_Y Y := by
  obtain ⟨L, _, _, μ, hμ⟩ := hY'
  have : Nonempty Y' := ⟨μ (Quotient.mk _ 0)⟩
  have : DiscreteTopology L.toIntSubmodule := (inferInstance : DiscreteTopology L)
  have : CompactSpace (AddAction.orbitRel.Quotient L.toIntSubmodule
      (Fin (Module.finrank ℂ E_Y') → ℂ)) :=
    compactSpace_orbitRelQuotient_toIntSubmodule L
  exact isFiniteEtaleTorusQuotient_of_submodule_cover L.toIntSubmodule (hν'.comp hμ)
    (by simpa [Module.finrank_fin_fun] using hν'.finrank_eq)

/-- Every finite étale torus quotient has virtually abelian fundamental group at every point. -/
theorem IsFiniteEtaleTorusQuotient.isVirtuallyAbelian_fundamentalGroup
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E_Y Y]
    (hY : IsFiniteEtaleTorusQuotient E_Y Y) (y : Y) :
    Group.IsVirtuallyAbelian (FundamentalGroup Y y) := by
  obtain ⟨L, _, _, ν, hν⟩ := hY
  obtain ⟨x, rfl⟩ := hν.surjective y
  have :
      PathConnectedSpace (AddAction.orbitRel.Quotient L (Fin (Module.finrank ℂ E_Y) → ℂ)) :=
    Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  exact (hν.isFiniteCover.isVirtuallyAbelian_fundamentalGroup_iff x).mp
    (L.isVirtuallyAbelian_fundamentalGroup_orbitRelQuotient x)

end FiniteEtaleCovers

/-! ### 3. Irregularity and augmented irregularity -/

section Irregularity

variable {E_X : Type*} [NormedAddCommGroup E_X] [NormedSpace ℂ E_X]

variable (E_X) in
/-- The *irregularity* (holomorphic 1-form dimension) of a complex manifold `X`, defined as
`Module.finrank ℂ (TauCeti.HolomorphicOneForm E_X X)`. -/
noncomputable def complexIrregularity (X : Type*) [TopologicalSpace X] [ChartedSpace E_X X]
    [IsManifold 𝓘(ℂ, E_X) ∞ X] : ℕ :=
  Module.finrank ℂ (HolomorphicOneForm E_X X)

/-- Definitional equality for `TauCeti.complexIrregularity`. -/
theorem complexIrregularity_def (X : Type*) [TopologicalSpace X] [ChartedSpace E_X X]
    [IsManifold 𝓘(ℂ, E_X) ∞ X] :
    complexIrregularity E_X X = Module.finrank ℂ (HolomorphicOneForm E_X X) :=
  rfl

private noncomputable def holomorphicOneFormPullback
    {E_X' : Type*} [NormedAddCommGroup E_X'] [NormedSpace ℂ E_X']
    {X' X : Type*} [TopologicalSpace X'] [ChartedSpace E_X' X'] [IsManifold 𝓘(ℂ, E_X') ∞ X']
    [TopologicalSpace X] [ChartedSpace E_X X] [IsManifold 𝓘(ℂ, E_X) ∞ X]
    {ν : X' → X} (hν : ContMDiff 𝓘(ℂ, E_X') 𝓘(ℂ, E_X) ∞ ν) :
    HolomorphicOneForm E_X X →ₗ[ℂ] HolomorphicOneForm E_X' X' :=
  Dolbeault.closedForms.mpullback
    (by simpa only [modelWithCornersSelf_restrictScalars] using hν.restrictScalars ℝ)
    (isPseudoholomorphic_ofComplexManifold_iff.mpr (hν.mdifferentiable (by simp))) 1 0

/-- Pullback monotonicity of `complexIrregularity` along a surjective holomorphic map whose
differentials are all surjective. -/
theorem complexIrregularity_le_of_surjective_mfderiv
    {E_X' : Type*} [NormedAddCommGroup E_X'] [NormedSpace ℂ E_X']
    {X' X : Type*} [TopologicalSpace X'] [ChartedSpace E_X' X'] [IsManifold 𝓘(ℂ, E_X') ∞ X']
    [TopologicalSpace X] [ChartedSpace E_X X] [IsManifold 𝓘(ℂ, E_X) ∞ X]
    [FiniteDimensional ℂ (HolomorphicOneForm E_X' X')]
    {ν : X' → X} (hν : ContMDiff 𝓘(ℂ, E_X') 𝓘(ℂ, E_X) ∞ ν) (hsurj : Surjective ν)
    (hdf : ∀ x' : X', Surjective (mfderiv 𝓘(ℂ, E_X') 𝓘(ℂ, E_X) ν x')) :
    complexIrregularity E_X X ≤ complexIrregularity E_X' X' := by
  have _ : IsManifold 𝓘(ℝ, E_X') ∞ X' :=
    ‹IsManifold 𝓘(ℂ, E_X') ∞ X'›.restrictScalars ℝ
  have _ : IsManifold 𝓘(ℝ, E_X) ∞ X :=
    ‹IsManifold 𝓘(ℂ, E_X) ∞ X›.restrictScalars ℝ
  have hνR : ContMDiff 𝓘(ℝ, E_X') 𝓘(ℝ, E_X) ∞ ν := by
    simpa only [modelWithCornersSelf_restrictScalars] using hν.restrictScalars ℝ
  have hdfR : ∀ x' : X', Surjective (mfderiv 𝓘(ℝ, E_X') 𝓘(ℝ, E_X) ν x') := by
    intro x' v
    obtain ⟨w, hw⟩ := hdf x' v
    refine ⟨w, ?_⟩
    have hmd : MDifferentiableAt 𝓘(ℂ, E_X') 𝓘(ℂ, E_X) ν x' :=
      (hν x').mdifferentiableAt (by simp)
    have hmeq := DFunLike.congr_fun (MDifferentiableAt.mfderiv_restrictScalars ℝ hmd) w
    exact hmeq.trans hw
  have hinj : Injective (holomorphicOneFormPullback hν) := by
    intro α β hab
    have hrough : SmoothForm.mpullback ν hνR α.1.1 = SmoothForm.mpullback ν hνR β.1.1 := by
      ext x' v
      have hval := congrArg (fun γ : HolomorphicOneForm E_X' X' ↦ γ.1.1.1 x' v) hab
      simpa only [holomorphicOneFormPullback, Dolbeault.closedForms.coe_mpullback] using hval
    have heq := SmoothForm.mpullback_injective_of_surjective hνR hsurj hdfR hrough
    exact Subtype.ext (Subtype.ext heq)
  exact (holomorphicOneFormPullback hν).finrank_le_finrank_of_injective hinj

/-- A finite étale holomorphic cover cannot decrease `complexIrregularity`. -/
theorem IsFiniteEtaleHolomorphicCover.complexIrregularity_le
    {E_X' : Type*} [NormedAddCommGroup E_X'] [NormedSpace ℂ E_X']
    {X' X : Type*} [TopologicalSpace X'] [ChartedSpace E_X' X'] [IsManifold 𝓘(ℂ, E_X') ∞ X']
    [TopologicalSpace X] [ChartedSpace E_X X] [IsManifold 𝓘(ℂ, E_X) ∞ X]
    [FiniteDimensional ℂ (HolomorphicOneForm E_X' X')]
    {ν : X' → X} (hν : IsFiniteEtaleHolomorphicCover 𝓘(ℂ, E_X') 𝓘(ℂ, E_X) ν) :
    complexIrregularity E_X X ≤ complexIrregularity E_X' X' :=
  complexIrregularity_le_of_surjective_mfderiv hν.contMDiff hν.surjective fun x' ↦
    ((hν.isLocalDiffeomorph x').isInvertible_mfderiv (by simp)).surjective

/-- **Pullback monotonicity via Sard's theorem**: along any surjective holomorphic map
$\nu : X' \to X$ from a Lindelöf finite-dimensional complex manifold, pullback of holomorphic
1-forms is injective and hence `complexIrregularity E_X X ≤ complexIrregularity E_X' X'`. -/
theorem complexIrregularity_le_of_contMDiff_surjective
    {E_X' : Type*} [NormedAddCommGroup E_X'] [NormedSpace ℂ E_X'] [FiniteDimensional ℂ E_X']
    [FiniteDimensional ℂ E_X]
    {X' X : Type*} [TopologicalSpace X'] [ChartedSpace E_X' X'] [IsManifold 𝓘(ℂ, E_X') ∞ X']
    [LindelofSpace X']
    [TopologicalSpace X] [ChartedSpace E_X X] [IsManifold 𝓘(ℂ, E_X) ∞ X]
    [FiniteDimensional ℂ (HolomorphicOneForm E_X' X')]
    {ν : X' → X} (hν : ContMDiff 𝓘(ℂ, E_X') 𝓘(ℂ, E_X) ∞ ν)
    (hsurj : Surjective ν) :
    complexIrregularity E_X X ≤ complexIrregularity E_X' X' := by
  have _ : FiniteDimensional ℝ E_X' := FiniteDimensional.trans ℝ ℂ E_X'
  have _ : FiniteDimensional ℝ E_X := FiniteDimensional.trans ℝ ℂ E_X
  have _ := ‹IsManifold 𝓘(ℂ, E_X') ∞ X'›.restrictScalars ℝ
  have _ := ‹IsManifold 𝓘(ℂ, E_X) ∞ X›.restrictScalars ℝ
  have hνR : ContMDiff 𝓘(ℝ, E_X') 𝓘(ℝ, E_X) ∞ ν := by
    simpa only [modelWithCornersSelf_restrictScalars] using hν.restrictScalars ℝ
  have hdense : Dense {y : X | IsRegularValue 𝓘(ℝ, E_X') 𝓘(ℝ, E_X) ν y} :=
    hνR.dense_isRegularValue (by simp)
  have hinj : Injective (holomorphicOneFormPullback hν) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    ext x v
    by_contra hne
    let e := trivializationAt E_X (TangentSpace 𝓘(ℝ, E_X)) x
    let w : Fin 1 → E_X := fun i ↦ e.continuousLinearMapAt ℝ x (v i)
    have hcont : ContinuousAt (fun y : X ↦ α.1.1.1 y (e.symmL ℝ y ∘ w)) x :=
      ((isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
        α.1.1.isSmoothForm) x w).continuousAt
    have hx_eq : α.1.1.1 x (e.symmL ℝ x ∘ w) = α.1.1.1 x v := by
      congr 1
      ext i
      exact e.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt _ _ x) (v i)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ :=
      mem_nhds_iff.mp (hcont.eventually_ne (by rw [hx_eq]; exact hne))
    obtain ⟨y, hy_reg, hyU⟩ := hdense.exists_mem_open hU_open ⟨x, hxU⟩
    obtain ⟨x', rfl⟩ := hsurj y
    have hpul : mpullback 𝓘(ℝ, E_X') 𝓘(ℝ, E_X) ν α.1.1.1 x' =
        mpullback 𝓘(ℝ, E_X') 𝓘(ℝ, E_X) ν (0 : RoughForm 𝓘(ℝ, E_X) X ℂ 1) x' := by
      ext u
      have hval := congrArg (fun γ : HolomorphicOneForm E_X' X' ↦ γ.1.1.1 x' u) hα
      simp only [holomorphicOneFormPullback, Dolbeault.closedForms.coe_mpullback,
        SmoothForm.coe_mpullback] at hval
      rw [hval, mpullback_zero]
      rfl
    have hy0 : α.1.1.1 (ν x') = 0 :=
      (mpullback_apply_eq_mpullback_apply_iff
        (isRegularPoint_iff.mp (IsRegularValue.isRegularPoint hy_reg rfl))).mp hpul
    exact hU_sub hyU (by simp [hy0])
  exact (holomorphicOneFormPullback hν).finrank_le_finrank_of_injective hinj

section AugmentedIrregularity

universe u

variable (E_X) in
/-- The set of irregularities `complexIrregularity E_X X'` attained by connected finite étale
holomorphic covers `X' → X` in the same universe as `X`. -/
def augmentedIrregularitySet (X : Type u) [TopologicalSpace X] [ChartedSpace E_X X] : Set ℕ :=
  {q : ℕ | ∃ (X' : Type u) (_ : TopologicalSpace X') (_ : ChartedSpace E_X X')
    (_ : IsManifold 𝓘(ℂ, E_X) ∞ X') (_ : ConnectedSpace X') (ν : X' → X),
    IsFiniteEtaleHolomorphicCover 𝓘(ℂ, E_X) 𝓘(ℂ, E_X) ν ∧
      complexIrregularity E_X X' = q}

variable (E_X) in
/-- The *augmented irregularity* $\widetilde{q}(X)$ of a complex manifold $X$, defined as the
supremum of irregularities over all connected finite étale holomorphic covers $X' \to X$. -/
noncomputable def augmentedIrregularity (X : Type u) [TopologicalSpace X] [ChartedSpace E_X X] :
    ℕ :=
  sSup (augmentedIrregularitySet E_X X)

variable (E_X) in
/-- The irregularity of a connected complex manifold belongs to its augmented irregularity set
(witnessed by the identity cover). -/
theorem mem_augmentedIrregularitySet_self (X : Type u) [TopologicalSpace X] [ChartedSpace E_X X]
    [IsManifold 𝓘(ℂ, E_X) ∞ X] [ConnectedSpace X] :
    complexIrregularity E_X X ∈ augmentedIrregularitySet E_X X :=
  ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, id,
    IsFiniteEtaleHolomorphicCover.id 𝓘(ℂ, E_X), rfl⟩

/-- If every connected finite étale holomorphic cover of `X` has irregularity at most `B`, then
`augmentedIrregularitySet E_X X` is bounded above, satisfies
`complexIrregularity E_X X ≤ augmentedIrregularity E_X X ≤ B`, and `augmentedIrregularity E_X X`
is attained by some connected finite étale holomorphic cover. -/
theorem augmentedIrregularity_le_and_attained_of_forall_le {X : Type u} [TopologicalSpace X]
    [ChartedSpace E_X X] [IsManifold 𝓘(ℂ, E_X) ∞ X] [ConnectedSpace X] {B : ℕ}
    (hB : ∀ q ∈ augmentedIrregularitySet E_X X, q ≤ B) :
    BddAbove (augmentedIrregularitySet E_X X) ∧
      complexIrregularity E_X X ≤ augmentedIrregularity E_X X ∧
      augmentedIrregularity E_X X ≤ B ∧
      augmentedIrregularity E_X X ∈ augmentedIrregularitySet E_X X := by
  have hbdd : BddAbove (augmentedIrregularitySet E_X X) := ⟨B, hB⟩
  have hne : (augmentedIrregularitySet E_X X).Nonempty :=
    ⟨_, mem_augmentedIrregularitySet_self E_X X⟩
  exact ⟨hbdd, le_csSup hbdd (mem_augmentedIrregularitySet_self E_X X),
    csSup_le hne hB, Nat.sSup_mem hne hbdd⟩

/-- Any finite étale holomorphic cover `X₁ → X` has its augmented irregularity set contained in
that of `X`. -/
theorem augmentedIrregularitySet_subset_of_isFiniteEtaleHolomorphicCover
    {X₁ X : Type u} [TopologicalSpace X₁] [ChartedSpace E_X X₁]
    [TopologicalSpace X] [ChartedSpace E_X X] {ν₁ : X₁ → X}
    (hν₁ : IsFiniteEtaleHolomorphicCover 𝓘(ℂ, E_X) 𝓘(ℂ, E_X) ν₁) :
    augmentedIrregularitySet E_X X₁ ⊆ augmentedIrregularitySet E_X X := by
  rintro q ⟨X', _, _, _, _, μ, hμ, rfl⟩
  exact ⟨X', inferInstance, inferInstance, inferInstance, inferInstance,
    ν₁ ∘ μ, hν₁.comp hμ, rfl⟩

/-- Monotonicity of `augmentedIrregularity` under finite étale holomorphic covers when
`augmentedIrregularitySet E_X X` is bounded above. -/
theorem augmentedIrregularity_le_of_isFiniteEtaleHolomorphicCover
    {X₁ X : Type u} [TopologicalSpace X₁] [ChartedSpace E_X X₁]
    [IsManifold 𝓘(ℂ, E_X) ∞ X₁] [ConnectedSpace X₁]
    [TopologicalSpace X] [ChartedSpace E_X X] {ν₁ : X₁ → X}
    (hν₁ : IsFiniteEtaleHolomorphicCover 𝓘(ℂ, E_X) 𝓘(ℂ, E_X) ν₁)
    (hbdd : BddAbove (augmentedIrregularitySet E_X X)) :
    augmentedIrregularity E_X X₁ ≤ augmentedIrregularity E_X X :=
  csSup_le_csSup hbdd ⟨_, mem_augmentedIrregularitySet_self E_X X₁⟩
    (augmentedIrregularitySet_subset_of_isFiniteEtaleHolomorphicCover hν₁)

/-- Vanishing augmented irregularity descends along connected finite étale holomorphic covers. -/
theorem augmentedIrregularity_eq_zero_of_isFiniteEtaleHolomorphicCover
    {X₁ X : Type u} [TopologicalSpace X₁] [ChartedSpace E_X X₁]
    [IsManifold 𝓘(ℂ, E_X) ∞ X₁] [ConnectedSpace X₁]
    [TopologicalSpace X] [ChartedSpace E_X X] {ν₁ : X₁ → X}
    (hν₁ : IsFiniteEtaleHolomorphicCover 𝓘(ℂ, E_X) 𝓘(ℂ, E_X) ν₁)
    (hbdd : BddAbove (augmentedIrregularitySet E_X X))
    (h0 : augmentedIrregularity E_X X = 0) :
    augmentedIrregularity E_X X₁ = 0 :=
  Nat.eq_zero_of_le_zero <|
    (augmentedIrregularity_le_of_isFiniteEtaleHolomorphicCover hν₁ hbdd).trans_eq h0

end AugmentedIrregularity

end Irregularity

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

open PaperLib.Geometry.Complex (GaussianComplexTorus gaussianLattice)

/-- The irregularity of the Riemann sphere `OnePoint ℂ` is `0`. -/
@[simp]
theorem complexIrregularity_onePoint_eq_zero :
    complexIrregularity ℂ (OnePoint ℂ) = 0 := by
  have : Subsingleton (HolomorphicOneForm ℂ (OnePoint ℂ)) :=
    ⟨fun φ ψ ↦ (eq_zero_of_mem_holomorphicOneForm_onePoint φ).trans
      (eq_zero_of_mem_holomorphicOneForm_onePoint ψ).symm⟩
  rw [complexIrregularity_def]
  exact Module.finrank_zero_of_subsingleton

/-- `TauCeti.GaussianComplexTorus` is a finite étale torus quotient. -/
theorem isFiniteEtaleTorusQuotient_gaussianComplexTorus :
    IsFiniteEtaleTorusQuotient ℂ GaussianComplexTorus :=
  isFiniteEtaleTorusQuotient_of_submodule_cover gaussianLattice
    (IsFiniteEtaleHolomorphicCover.id 𝓘(ℂ, ℂ)) rfl

/-- The fundamental group of `TauCeti.GaussianComplexTorus` is virtually abelian at every point. -/
theorem isVirtuallyAbelian_fundamentalGroup_gaussianComplexTorus (x : GaussianComplexTorus) :
    Group.IsVirtuallyAbelian (FundamentalGroup GaussianComplexTorus x) :=
  isFiniteEtaleTorusQuotient_gaussianComplexTorus.isVirtuallyAbelian_fundamentalGroup x

/-- `TauCeti.GaussianComplexTorus` admits a nonzero holomorphic 1-form, so
`HolomorphicOneForm ℂ GaussianComplexTorus` is nontrivial. -/
theorem nontrivial_holomorphicOneForm_gaussianComplexTorus :
    Nontrivial (HolomorphicOneForm ℂ GaussianComplexTorus) := by
  refine ⟨⟨gaussianTorusHolomorphicOneForm, 0, fun h ↦ ?_⟩⟩
  have hz : HolomorphicOneForm.zeroLocus gaussianTorusHolomorphicOneForm = Set.univ := by
    rw [h, HolomorphicOneForm.zeroLocus_zero]
  rw [zeroLocus_gaussianTorusHolomorphicOneForm] at hz
  exact (hz ▸ trivial : (0 : GaussianComplexTorus) ∈ (∅ : Set GaussianComplexTorus))

/-- The product projection `GaussianComplexTorus × OnePoint ℂ → GaussianComplexTorus` is a
nontrivial locally constant holomorphic fibration. -/
theorem isLocallyConstantHolomorphicFibration_gaussianComplexTorus_prod_onePoint_fst :
    Nontrivial (GaussianComplexTorus × OnePoint ℂ) ∧ Nontrivial GaussianComplexTorus ∧
      IsLocallyConstantHolomorphicFibration
        (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint ℂ)
        (@Prod.fst GaussianComplexTorus (OnePoint ℂ)) :=
  ⟨inferInstance, inferInstance, isLocallyConstantHolomorphicFibration_fst⟩

/-- A constant map on `GaussianComplexTorus` is not a holomorphic fibration (negative witness). -/
theorem not_isHolomorphicFibration_const_gaussianComplexTorus :
    ¬ IsHolomorphicFibration 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun _ : GaussianComplexTorus ↦ (0 : GaussianComplexTorus)) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : GaussianComplexTorus)
  obtain ⟨_, hx⟩ := h.surjective a
  exact ha hx.symm

/-- The projection `GaussianComplexTorus × OnePoint ℂ → GaussianComplexTorus` is not a finite
étale holomorphic cover (negative witness: infinite fibers). -/
theorem not_isFiniteEtaleHolomorphicCover_prod_fst :
    ¬ IsFiniteEtaleHolomorphicCover (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ)
      (@Prod.fst GaussianComplexTorus (OnePoint ℂ)) := by
  intro h
  have hfin : Finite (((@Prod.fst GaussianComplexTorus (OnePoint ℂ)) ⁻¹' {0})) :=
    h.isFiniteCover.finite_fiber 0
  have : Finite ℂ := Finite.of_injective
    (fun z : ℂ ↦ (⟨(0, (z : OnePoint ℂ)), rfl⟩ :
      ((@Prod.fst GaussianComplexTorus (OnePoint ℂ)) ⁻¹' {0})))
    fun _ _ hab ↦ OnePoint.coe_eq_coe.mp (congrArg (fun p ↦ p.1.2) hab)
  exact not_finite ℂ

/-- The noncompact complex line `ℂ` is not a finite étale torus quotient (negative witness). -/
theorem not_isFiniteEtaleTorusQuotient_complex : ¬ IsFiniteEtaleTorusQuotient ℂ ℂ := by
  rintro ⟨L, _, _, ν, hν⟩
  have hcomp : CompactSpace ℂ := ⟨by
    rw [← hν.surjective.range_eq, ← image_univ]
    exact isCompact_univ.image hν.isFiniteCover.isCoveringMap.continuous⟩
  exact not_compactSpace_iff.mpr inferInstance hcomp

end Witnesses

end TauCeti
