/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TakensEmbedding.Basic
public import PaperLib.Dynamics.TakensEmbedding.PeriodicOrbit
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

import PaperLib.Dynamics.TakensEmbedding.LocalPerturbation
import PaperLib.Dynamics.TakensEmbedding.Openness
import PaperLib.Dynamics.TakensEmbedding.Sard
import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Density of Delay-Coordinate Immersions

This module proves the immersion-density half of Takens' embedding theorem under standard Lean
axioms, accompanying
(`\label{sec:takens-immersion-density}`).

Given a compact Hausdorff boundaryless $C^\infty$ manifold $M$ modelled on a $d$-dimensional real
normed space $E$ and a $C^2$ diffeomorphism $\varphi \in \mathrm{Diff}^2(M)$ whose periodic points
of period at most $2d$ are $2d$-elementary, the set of observables $g \in C^2(M, \mathbb{R})$
whose $(2d + 1)$-step delay-coordinate map is a $C^2$ immersion is dense in $C^2(M, \mathbb{R})$
equipped with the weak Whitney $C^2$ topology.

The proof separates the manifold into two regimes:
1. **Low-period locus**: the set $P$ of periodic points of period at most $2d$ is finite by
   `Dynamics.HasElementaryPeriodicPoints.finite_periodicPoints`. Orbit by orbit, localized scalar
   perturbations with prescribed differentials together with
   `Dynamics.exists_periodic_orbit_jet_perturbation` yield a nearby observable whose delay map has
   injective manifold differential at every point of $P$, and hence on a compact neighbourhood
   $K_P$ of $P$.
2. **Non-periodic complement**: every point $x \notin P$ has $2d + 1$ pairwise distinct iterates
   $x, \varphi(x), \dots, \varphi^{2d}(x)$, allowing chart-supported observables that act as an
   independent $(2d + 1) \times d$ matrix perturbation on the chart derivative. Eliminating kernel
   vectors across the $d$ compact faces of the $\ell^\infty$ unit cube via the dimension-drop Sard
   lemma `Dynamics.exists_notMem_image_of_finrank_lt` (since $2d - 1 < 2d + 1$) achieves
   injectivity on each patch of a finite cover while preserving previously achieved compact sets
   by `Dynamics.isOpen_setOf_mfderiv_injective_on_compact_delayCoordinateMap`.

## Main declarations

* `Dynamics.dense_setOf_isImmersion_delayCoordinateMap_of_hasElementaryPeriodicPoints`: density in
  the weak Whitney $C^2$ topology of observables yielding a $C^2$ delay-coordinate immersion into
  $\mathbb{R}^{2d + 1}$ for a fixed $C^2$ diffeomorphism with $2d$-elementary periodic points.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace Dynamics

section TopologyHelpers

variable {M : Type*} [TopologicalSpace M]

/-- In a Hausdorff space, any finite set of points admits pairwise disjoint open neighbourhoods. -/
private theorem exists_pairwise_disjoint_open_nhds [T2Space M] (s : Finset M) :
    ∃ U : M → Set M, (∀ x ∈ s, IsOpen (U x) ∧ x ∈ U x) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (U x) (U y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ ∅, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨U, hU_open, hU_disj⟩ := ih
    have hsep : ∀ y ∈ s, ∃ V W : Set M, IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ y ∈ W ∧ Disjoint V W :=
      fun y hy ↦ t2_separation (fun h ↦ ha (h ▸ hy))
    choose V W hV_open hW_open haV hyW hVW using fun y : {y // y ∈ s} ↦ hsep y.1 y.2
    let Ua : Set M := ⋂ y : {y // y ∈ s}, V y
    let U' : M → Set M := fun z ↦
      if z = a then Ua
      else if hzs : z ∈ s then U z ∩ W ⟨z, hzs⟩ else ∅
    refine ⟨U', ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp only [U', ↓reduceIte]
        exact ⟨isOpen_iInter_of_finite hV_open, mem_iInter.mpr haV⟩
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        simp only [U', hxa, ↓reduceIte, ↓reduceDIte, hxs]
        exact ⟨(hU_open x hxs).1.inter (hW_open ⟨x, hxs⟩),
          ⟨(hU_open x hxs).2, hyW ⟨x, hxs⟩⟩⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx_eq | hxs <;>
        rcases Finset.mem_insert.mp hy with hy_eq | hys
      · exact absurd (hx_eq.trans hy_eq.symm) hxy
      · have hya : y ≠ a := fun h ↦ ha (h ▸ hys)
        simp only [U', hx_eq, ↓reduceIte, hya, hys, ↓reduceDIte]
        exact (hVW ⟨y, hys⟩).mono (iInter_subset _ ⟨y, hys⟩) inter_subset_right
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        simp only [U', hxa, hy_eq, ↓reduceIte, hxs, ↓reduceDIte]
        exact (hVW ⟨x, hxs⟩).symm.mono inter_subset_right (iInter_subset _ ⟨x, hxs⟩)
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        have hya : y ≠ a := fun h ↦ ha (h ▸ hys)
        simp only [U', hxa, hya, ↓reduceIte, hxs, hys, ↓reduceDIte]
        exact (hU_disj x hxs y hys hxy).mono inter_subset_left inter_subset_left

/-- In a compact Hausdorff space, between any closed set `K` and open superset `O`, there is an
open set `V` with `K ⊆ V` and `closure V ⊆ O`. -/
private theorem exists_open_closure_subset [CompactSpace M] [T2Space M]
    {K O : Set M} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ O := by
  obtain ⟨V, W, hV, hW, hKV, hOW, hdisj⟩ :=
    normal_separation hK hO.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKO)
  refine ⟨V, hV, hKV, ?_⟩
  have hsub : closure V ⊆ Wᶜ :=
    closure_minimal hdisj.subset_compl_right hW.isClosed_compl
  exact hsub.trans (compl_subset_comm.mp hOW)

end TopologyHelpers

section DifferentialHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Manifold derivative of a real-valued function, typed uniformly as `E →L[ℝ] ℝ`. -/
private noncomputable def mfderivFun (f : M → ℝ) (x : M) : E →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x

/-- Manifold derivative of a `Fin m → ℝ`-valued map, typed uniformly as `E →L[ℝ] (Fin m → ℝ)`. -/
private noncomputable def mfderivDelay {m : ℕ} (f : M → Fin m → ℝ) (x : M) :
    E →L[ℝ] (Fin m → ℝ) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) f x

private theorem contMDiff_iterate_two {φ : M → M} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 φ) :
    ∀ k : ℕ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (φ^[k])
  | 0 => contMDiff_id
  | k + 1 => by
    rw [iterate_succ']
    exact hφ.comp (contMDiff_iterate_two hφ k)

private theorem contMDiffMap_sum_apply
    {ι : Type*} (s : Finset ι) (f : ι → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change f a x + (∑ i ∈ s, f i) x = f a x + ∑ i ∈ s, f i x
    rw [ih]

private theorem mfderivDelay_delayCoordinateMap_apply
    {m : ℕ} (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : M) (v : E) (j : Fin m) :
    mfderivDelay (E := E) (delayCoordinateMap m φ g) x v j =
      mfderivFun (E := E) g (φ^[j.1] x) (mfderivEnd (E := E) (φ^[j.1]) x v) := by
  let proj : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  have hmd_delay : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) (delayCoordinateMap m φ g) x :=
    (contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff).mdifferentiableAt (by decide)
  have hcomp_eq : ⇑proj ∘ delayCoordinateMap m φ g = ⇑g ∘ (φ^[j.1]) := by
    ext z
    simp [proj]
  have h1 : mfderivFun (E := E) (⇑proj ∘ delayCoordinateMap m φ g) x =
      proj.comp (mfderivDelay (E := E) (delayCoordinateMap m φ g) x) := by
    have hproj : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℝ) proj (delayCoordinateMap m φ g x) proj :=
      proj.hasMFDerivAt
    exact (hproj.comp x hmd_delay.hasMFDerivAt).mfderiv
  have h2 : mfderivFun (E := E) (⇑g ∘ (φ^[j.1])) x =
      (mfderivFun (E := E) g (φ^[j.1] x)).comp (mfderivEnd (E := E) (φ^[j.1]) x) := by
    have hmd_g : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (φ^[j.1] x) :=
      g.contMDiff.mdifferentiableAt (by decide)
    have hmd_it : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[j.1]) x :=
      (contMDiff_iterate_two φ.contMDiff j.1).mdifferentiableAt (by decide)
    exact mfderiv_comp x hmd_g hmd_it
  have h3 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (h1.symm.trans (hcomp_eq ▸ h2))
  simpa [proj] using h3

private theorem mfderivFun_add
    (f g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    mfderivFun (E := E) (⇑(f + g)) x =
      mfderivFun (E := E) f x + mfderivFun (E := E) g x := by
  have hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (mfderivFun (E := E) f x) :=
    (f.contMDiff.mdifferentiableAt (by decide)).hasMFDerivAt
  have hg : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x (mfderivFun (E := E) g x) :=
    (g.contMDiff.mdifferentiableAt (by decide)).hasMFDerivAt
  exact (hf.add hg).mfderiv

private theorem mfderivFun_smul
    (c : ℝ) (f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    mfderivFun (E := E) (⇑(c • f)) x = c • mfderivFun (E := E) f x := by
  have hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (mfderivFun (E := E) f x) :=
    (f.contMDiff.mdifferentiableAt (by decide)).hasMFDerivAt
  exact (hf.const_smul c).mfderiv

private theorem mfderivFun_sum
    {ι : Type*} (s : Finset ι) (f : ι → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    mfderivFun (E := E) (⇑(∑ i ∈ s, f i)) x =
      ∑ i ∈ s, mfderivFun (E := E) (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : M ↦ (0 : ℝ)) x = 0
    exact mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mfderivFun_add, ih]

private theorem mfderivFun_eq_zero_of_eq_zero_on_open
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hf : ∀ z ∈ U, f z = 0) :
    mfderivFun (E := E) f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hx) hf
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0
  rw [hev.mfderiv_eq]
  exact mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ))

private theorem isOpen_setOf_mfderiv_injective [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    {m : ℕ} (f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, Fin m → ℝ), Fin m → ℝ⟯) :
    IsOpen {x : M | Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) f x)} := by
  rw [isOpen_iff_eventually]
  intro x hx
  set ψ := extChartAt 𝓘(ℝ, E) x
  have hcd : ContDiffOn ℝ 2 (⇑f ∘ ψ.symm) ψ.target :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hcdAt : ContDiffAt ℝ 2 (⇑f ∘ ψ.symm) (ψ x) :=
    hcd.contDiffAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hcont : ContinuousAt (fderiv ℝ (⇑f ∘ ψ.symm)) (ψ x) :=
    (hcdAt.fderiv_right (m := 1) (by decide)).continuousAt
  have hinj_x : Function.Injective (fderiv ℝ (⇑f ∘ ψ.symm) (ψ x)) := by
    have h := (ContMDiffMap.injective_fderiv_extChartAt_iff (y := (0 : Fin m → ℝ)) f (by decide)
      (mem_extChartAt_source x) (by simp)).mpr hx
    simpa [ψ, extChartAt_model_space_eq_id] using h
  have hopen_inj : IsOpen {L : E →L[ℝ] (Fin m → ℝ) | Function.Injective L} :=
    ContinuousLinearMap.isOpen_injective
  have hev_u : ∀ᶠ u in 𝓝 (ψ x), Function.Injective (fderiv ℝ (⇑f ∘ ψ.symm) u) :=
    hcont.preimage_mem_nhds (hopen_inj.mem_nhds hinj_x)
  have hev_z : ∀ᶠ z in 𝓝 x, z ∈ ψ.source ∧ Function.Injective (fderiv ℝ (⇑f ∘ ψ.symm) (ψ z)) :=
    Filter.eventually_and.mpr ⟨(isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x),
      (continuousAt_extChartAt x).preimage_mem_nhds hev_u⟩
  filter_upwards [hev_z] with z ⟨hzs, hzinj⟩
  have h := (ContMDiffMap.injective_fderiv_extChartAt_iff (y := (0 : Fin m → ℝ)) f (by decide)
    hzs (by simp)).mp (by simpa [ψ, extChartAt_model_space_eq_id] using hzinj)
  exact h

end DifferentialHelpers

section OrbitHelpers

private theorem iterate_mod_of_fixed {M : Type*} {φ : M → M} {p : ℕ} {x : M}
    (hx : φ^[p] x = x) (k : ℕ) :
    φ^[k] x = φ^[k % p] x := by
  have hdiv : φ^[p * (k / p)] x = x := by
    rw [iterate_mul]
    exact Function.IsFixedPt.iterate hx (k / p)
  conv_lhs => rw [← Nat.mod_add_div k p]
  rw [iterate_add_apply, hdiv]

private theorem orbit_pairwise_ne {M : Type*} {φ : M → M} {p : ℕ} {x : M}
    (hmin : IsMinimalPeriodicPoint φ p x) (hφ : Function.Injective φ) :
    Function.Injective (fun s : Fin p ↦ φ^[s.1] x) := by
  have hmin' := (isMinimalPeriodicPoint_def φ p x).mp hmin
  intro s t hst
  dsimp only at hst
  rcases lt_trichotomy s.1 t.1 with hlt | heq | hgt
  · exfalso
    have hsub : φ^[t.1 - s.1] x = x := by
      have h1 : φ^[s.1] (φ^[t.1 - s.1] x) = φ^[s.1] x := by
        rw [← iterate_add_apply, Nat.add_sub_of_le hlt.le, hst]
      exact (hφ.iterate s.1) h1
    exact hmin'.2.2 (t.1 - s.1) (by omega) (by omega) hsub
  · exact Fin.ext heq
  · exfalso
    have hsub : φ^[s.1 - t.1] x = x := by
      have h1 : φ^[t.1] (φ^[s.1 - t.1] x) = φ^[t.1] x := by
        rw [← iterate_add_apply, Nat.add_sub_of_le hgt.le, hst]
      exact (hφ.iterate t.1) h1
    exact hmin'.2.2 (s.1 - t.1) (by omega) (by omega) hsub

end OrbitHelpers

section PeriodicLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

omit [CompactSpace M] in
/-- Single-orbit perturbation step on the periodic locus: makes the delay differential injective
along the entire minimal periodic orbit of `x`, while leaving the delay differential unchanged at
every periodic point outside the orbit of `x`. -/
private theorem exists_perturbation_periodic_orbit
    {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : HasElementaryPeriodicPoints (2 * Module.finrank ℝ E) φ)
    {p : ℕ} (hp1 : 1 ≤ p) (hp2d : p ≤ 2 * Module.finrank ℝ E)
    {x : M} (hmin : IsMinimalPeriodicPoint φ p x)
    (P_fin : Finset M)
    (hP_mem : ∀ z : M, (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Module.finrank ℝ E ∧ φ^[k] z = z) ↔ z ∈ P_fin)
    {g₀ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {U : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hU : IsOpen U) (hg₀ : g₀ ∈ U) :
    ∃ g₁ ∈ U,
      (∀ r : Fin p, Function.Injective
        (mfderivDelay (E := E) (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g₁)
          (φ^[r.1] x))) ∧
      ∀ y ∈ P_fin, (∀ s : Fin p, y ≠ φ^[s.1] x) →
        mfderivDelay (E := E) (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g₁) y =
        mfderivDelay (E := E) (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g₀) y := by
  classical
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  have hmin_fix : φ^[p] x = x := ((isMinimalPeriodicPoint_def φ p x).mp hmin).2.1
  obtain ⟨N, hN_open, hN_disj⟩ := exists_pairwise_disjoint_open_nhds P_fin
  have horb_mem : ∀ s : Fin p, φ^[s.1] x ∈ P_fin := fun s ↦
    (hP_mem _).mp ⟨p, hp1, hp2d,
      ((isMinimalPeriodicPoint_def φ p _).mp
        (isMinimalPeriodicPoint_iterate φ.bijective hmin s.1)).2.1⟩
  have horb_inj : Function.Injective (fun s : Fin p ↦ φ^[s.1] x) :=
    orbit_pairwise_ne hmin φ.injective
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let coord : Fin d → (E →L[ℝ] ℝ) := fun a ↦ (b.coord a).toContinuousLinearMap
  have hψ : ∀ sa : Fin p × Fin d, ∃ ψ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ z ∉ N (φ^[sa.1.1] x), ψ z = 0) ∧
      ψ (φ^[sa.1.1] x) = 0 ∧
      mfderivFun (E := E) ψ (φ^[sa.1.1] x) =
        (coord sa.2).comp (mfderivEnd (E := E) (φ.symm^[sa.1.1]) (φ^[sa.1.1] x)) := fun sa ↦
    exists_contMDiffMap_zero_mfderiv_eq (φ^[sa.1.1] x)
      (hN_open _ (horb_mem sa.1)).1 (hN_open _ (horb_mem sa.1)).2
      ((coord sa.2).comp (mfderivEnd (E := E) (φ.symm^[sa.1.1]) (φ^[sa.1.1] x)))
  choose ψ hψ_supp hψ_zero hψ_deriv using hψ
  let comb : (Fin p × Fin d → ℝ) → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun c ↦ g₀ + ∑ sa : Fin p × Fin d, c sa • ψ sa
  have hcomb_cont : Continuous comb := continuous_linearCombination_contMDiffMap g₀ ψ
  have hcomb_zero : comb 0 = g₀ := by simp [comb]
  have hnhds : comb ⁻¹' U ∈ 𝓝 (0 : Fin p × Fin d → ℝ) :=
    hcomb_cont.continuousAt.preimage_mem_nhds (hcomb_zero.symm ▸ hU.mem_nhds hg₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let B : ℝ := 1 + ∑ a : Fin d, ‖b a‖
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ a : Fin d, ‖b a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let ε : ℝ := δ / B
  have hε : 0 < ε := div_pos hδ hB_pos
  let A : E →L[ℝ] E := mfderivEnd (E := E) (φ^[p]) x
  have hsep : (LinearMap.charpoly A.toLinearMap).Separable :=
    ((isElementaryEnd_def (2 * d) A).mp
      ((hasElementaryPeriodicPoints_def (2 * d) φ).mp hφ p hp1 hp2d x hmin)).2
  let ℓ₀ : Fin p → (E →L[ℝ] ℝ) := fun s ↦
    (mfderivFun (E := E) g₀ (φ^[s.1] x)).comp (mfderivEnd (E := E) (φ^[s.1]) x)
  obtain ⟨η, hη_norm, hη_inj⟩ :=
    exists_periodic_orbit_jet_perturbation hp1 (show d ≤ m by omega) A hsep ℓ₀ hε
  let c : Fin p × Fin d → ℝ := fun sa ↦ η sa.1 (b sa.2)
  have hc_mem : comb c ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
    intro sa
    have hba : ‖b sa.2‖ < B := by
      have hle : ‖b sa.2‖ ≤ ∑ a : Fin d, ‖b a‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ sa.2)
      linarith
    calc ‖c sa‖ = ‖η sa.1 (b sa.2)‖ := rfl
      _ ≤ ‖η sa.1‖ * ‖b sa.2‖ := (η sa.1).le_opNorm (b sa.2)
      _ ≤ ‖η sa.1‖ * B := mul_le_mul_of_nonneg_left hba.le (norm_nonneg _)
      _ < ε * B := mul_lt_mul_of_pos_right (hη_norm sa.1) hB_pos
      _ = δ := div_mul_cancel₀ δ hB_pos.ne'
  have hmdφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ := φ.contMDiff.mdifferentiable (by decide)
  have hleft_inv : ∀ s : Fin p,
      (mfderivEnd (E := E) (φ.symm^[s.1]) (φ^[s.1] x)).comp (mfderivEnd (E := E) (φ^[s.1]) x) =
        ContinuousLinearMap.id ℝ E := by
    intro s
    have hid : (φ.symm^[s.1]) ∘ (φ^[s.1]) = id := funext fun z ↦ (φ.left_inv.iterate s.1) z
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) x
      ((contMDiff_iterate_two φ.symm.contMDiff s.1).mdifferentiableAt (by decide))
      ((contMDiff_iterate_two φ.contMDiff s.1).mdifferentiableAt (by decide))
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm^[s.1]) (φ^[s.1] x) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[s.1]) x = _
    rw [← h1, hid]
    exact mfderiv_id
  have hψ_vanish : ∀ (sa : Fin p × Fin d) (z : M), z ∈ P_fin → z ≠ φ^[sa.1.1] x →
      mfderivFun (E := E) (ψ sa) z = 0 := by
    intro sa z hz hne
    refine mfderivFun_eq_zero_of_eq_zero_on_open (hN_open z hz).1 (hN_open z hz).2 fun w hw ↦ ?_
    apply hψ_supp sa
    exact (hN_disj z hz (φ^[sa.1.1] x) (horb_mem sa.1) hne).notMem_of_mem_left hw
  have hcomb_orbit : ∀ (s : Fin p) (v : E),
      mfderivFun (E := E) (comb c) (φ^[s.1] x) (mfderivEnd (E := E) (φ^[s.1]) x v) =
        (ℓ₀ s + η s) v := by
    intro s v
    have hlin : mfderivFun (E := E) (comb c) (φ^[s.1] x) =
        mfderivFun (E := E) g₀ (φ^[s.1] x) +
          ∑ sa : Fin p × Fin d, c sa • mfderivFun (E := E) (ψ sa) (φ^[s.1] x) := by
      simp only [comb, mfderivFun_add, mfderivFun_sum, mfderivFun_smul]
    rw [hlin]
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]
    have hsum_eq :
        ∑ sa : Fin p × Fin d,
          c sa * mfderivFun (E := E) (ψ sa) (φ^[s.1] x) (mfderivEnd (E := E) (φ^[s.1]) x v) =
        η s v := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · have hterm : ∀ a : Fin d,
            c (s, a) *
              mfderivFun (E := E) (ψ (s, a)) (φ^[s.1] x) (mfderivEnd (E := E) (φ^[s.1]) x v) =
            b.repr v a * η s (b a) := by
          intro a
          rw [hψ_deriv (s, a)]
          have hl := congrArg (fun L : E →L[ℝ] E ↦ L v) (hleft_inv s)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hl ⊢
          rw [hl]
          simp only [coord, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, c]
          ring
        simp_rw [hterm]
        have hv : v = ∑ a : Fin d, b.repr v a • b a := (b.sum_repr v).symm
        conv_rhs => rw [hv, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : φ^[s.1] x ≠ φ^[s'.1] x := fun h ↦ hs' (horb_inj h).symm
        rw [hψ_vanish (s', a) (φ^[s.1] x) (horb_mem s) hne, zero_apply,
          mul_zero]
      · intro h
        exact absurd (Finset.mem_univ s) h
    rw [hsum_eq]
    rfl
  refine ⟨comb c, hc_mem, ?_, ?_⟩
  · intro r
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨v, rfl⟩ := (bijective_mfderivEnd_iterate φ r.1 x).2 w
    have hv0 : v = 0 := by
      refine hη_inj r v fun j ↦ ?_
      have hj := congrFun hw j
      rw [mfderivDelay_delayCoordinateMap_apply] at hj
      have hcomb_iter :
          mfderivEnd (E := E) (φ^[j.1]) (φ^[r.1] x) (mfderivEnd (E := E) (φ^[r.1]) x v) =
            mfderivEnd (E := E) (φ^[j.1 + r.1]) x v := by
        rw [mfderivEnd_iterate_add hmdφ j.1 r.1 x]
        rfl
      have hpt_eq : φ^[j.1] (φ^[r.1] x) = φ^[(j.1 + r.1) % p] x := by
        rw [← iterate_add_apply, iterate_mod_of_fixed hmin_fix (j.1 + r.1)]
      let s : Fin p := ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp1⟩
      let q : ℕ := (j.1 + r.1) / p
      have hdiv_eq : j.1 + r.1 = s.1 + p * q := (Nat.mod_add_div (j.1 + r.1) p).symm
      have hfix_pq : φ^[p * q] x = x := by
        rw [iterate_mul]
        exact Function.IsFixedPt.iterate hmin_fix q
      have hder_split :
          mfderivEnd (E := E) (φ^[j.1 + r.1]) x v =
            mfderivEnd (E := E) (φ^[s.1]) x ((A ^ q) v) := by
        rw [hdiv_eq, mfderivEnd_iterate_add hmdφ s.1 (p * q) x, hfix_pq,
          mfderivEnd_iterate_mul_of_fixed hmdφ hmin_fix q]
        rfl
      rw [hcomb_iter, hpt_eq, hder_split] at hj
      have hco : mfderivFun (E := E) (comb c) (φ^[s.1] x)
          (mfderivEnd (E := E) (φ^[s.1]) x ((A ^ q) v)) = (ℓ₀ s + η s) ((A ^ q) v) :=
        hcomb_orbit s ((A ^ q) v)
      exact hco.symm.trans hj
    rw [hv0, map_zero]
  · intro y hyP hy_not
    ext v j
    rw [mfderivDelay_delayCoordinateMap_apply, mfderivDelay_delayCoordinateMap_apply]
    have hy_iter_P : φ^[j.1] y ∈ P_fin := by
      obtain ⟨k, hk1, hk2d, hky⟩ := (hP_mem y).mpr hyP
      refine (hP_mem _).mp ⟨k, hk1, hk2d, ?_⟩
      rw [← iterate_add_apply, add_comm, iterate_add_apply, hky]
    have hy_iter_not : ∀ s : Fin p, φ^[j.1] y ≠ φ^[s.1] x := by
      intro s heq
      let q : ℕ := j.1 + 1
      have hle : j.1 ≤ p * q := by
        have : 1 * j.1 ≤ p * j.1 := Nat.mul_le_mul_right j.1 hp1
        have : p * j.1 ≤ p * q := Nat.mul_le_mul_left p (by omega)
        omega
      have hfix : φ^[p * q] x = x := by
        rw [iterate_mul]
        exact Function.IsFixedPt.iterate hmin_fix q
      have h1 : φ^[j.1] y = φ^[j.1] (φ^[s.1 + p * q - j.1] x) := by
        rw [← iterate_add_apply, Nat.add_sub_of_le (by omega), iterate_add_apply, hfix, heq]
      have hy_eq : y = φ^[s.1 + p * q - j.1] x := (φ.injective.iterate j.1) h1
      rw [iterate_mod_of_fixed hmin_fix] at hy_eq
      exact hy_not ⟨(s.1 + p * q - j.1) % p, Nat.mod_lt _ hp1⟩ hy_eq
    have hlin : mfderivFun (E := E) (comb c) (φ^[j.1] y) =
        mfderivFun (E := E) g₀ (φ^[j.1] y) +
          ∑ sa : Fin p × Fin d, c sa • mfderivFun (E := E) (ψ sa) (φ^[j.1] y) := by
      simp only [comb, mfderivFun_add, mfderivFun_sum, mfderivFun_smul]
    rw [hlin]
    have hsum0 : ∑ sa : Fin p × Fin d,
        c sa • mfderivFun (E := E) (ψ sa) (φ^[j.1] y) = 0 := by
      refine Finset.sum_eq_zero fun sa _ ↦ ?_
      rw [hψ_vanish sa (φ^[j.1] y) hy_iter_P (hy_iter_not sa.1), smul_zero]
    rw [hsum0, add_zero]

/-- Step 1: finds a nearby observable whose delay-coordinate map has injective manifold
differential at every periodic point of period at most `2 * dim E`. -/
private theorem exists_perturbation_all_periodic
    {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : HasElementaryPeriodicPoints (2 * Module.finrank ℝ E) φ)
    {g₀ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {U : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hU : IsOpen U) (hg₀ : g₀ ∈ U) :
    ∃ g₁ ∈ U, ∀ x : M,
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Module.finrank ℝ E ∧ φ^[k] x = x) →
      Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (2 * Module.finrank ℝ E + 1) → ℝ)
        (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g₁) x) := by
  classical
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  set P_fin : Finset M := hφ.finite_periodicPoints.toFinset
  have hP_mem : ∀ z : M, (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * d ∧ φ^[k] z = z) ↔ z ∈ P_fin := by
    intro z
    simp only [P_fin, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact Iff.rfl
  have hind : ∀ n : ℕ, ∀ S : Finset M, S.card ≤ n → S ⊆ P_fin →
      ∀ g ∈ U, (∀ y ∈ P_fin, y ∉ S →
        Function.Injective (mfderivDelay (E := E) (delayCoordinateMap m φ g) y)) →
      ∃ g₁ ∈ U, ∀ y ∈ P_fin,
        Function.Injective (mfderivDelay (E := E) (delayCoordinateMap m φ g₁) y) := by
    intro n
    induction n with
    | zero =>
      intro S hScard _ g hgU hgood
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
      exact ⟨g, hgU, fun y hyP ↦ hgood y hyP (by simp [hSempty])⟩
    | succ n ih =>
      intro S hScard hSP g hgU hgood
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
      · exact ⟨g, hgU, fun y hyP ↦ hgood y hyP (by simp)⟩
      · obtain ⟨k, hk1, hk2d, hkx⟩ := (hP_mem x).mpr (hSP hxS)
        obtain ⟨p, hp_dvd, hmin⟩ := exists_isMinimalPeriodicPoint_of_iterate_eq hk1 hkx
        have hp1 : 1 ≤ p := ((isMinimalPeriodicPoint_def φ p x).mp hmin).1
        have hp2d : p ≤ 2 * d := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hk2d
        obtain ⟨g', hg'U, hg'_orb, hg'_out⟩ :=
          exists_perturbation_periodic_orbit hφ hp1 hp2d hmin P_fin hP_mem hU hgU
        let O : Finset M := Finset.univ.image (fun s : Fin p ↦ φ^[s.1] x)
        have hxO : x ∈ O := Finset.mem_image.mpr ⟨⟨0, hp1⟩, Finset.mem_univ _, rfl⟩
        let S' : Finset M := S \ O
        have hS'card : S'.card ≤ n := by
          have hlt : S'.card < S.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
              have : x ∈ S' := heq ▸ hxS
              exact (Finset.mem_sdiff.mp this).2 hxO⟩)
          omega
        refine ih S' hS'card (Finset.sdiff_subset.trans hSP) g' hg'U fun y hyP hyS' ↦ ?_
        by_cases hyO : y ∈ O
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hyO
          exact hg'_orb r
        · have hy_not_orb : ∀ s : Fin p, y ≠ φ^[s.1] x := fun s heq ↦
            hyO (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, heq.symm⟩)
          have hyS : y ∉ S := fun h ↦ hyS' (Finset.mem_sdiff.mpr ⟨h, hyO⟩)
          rw [hg'_out y hyP hy_not_orb]
          exact hgood y hyP hyS
  obtain ⟨g₁, hg₁U, hg₁_inj⟩ :=
    hind P_fin.card P_fin le_rfl (Finset.Subset.refl _) g₀ hg₀ (fun _ hy hny ↦ absurd hy hny)
  exact ⟨g₁, hg₁U, fun x hx ↦ hg₁_inj x ((hP_mem x).mp hx)⟩

end PeriodicLocus

section LocalSardStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Matrix-encoded linear map `E →L[ℝ] (Fin m → ℝ)` sending basis vector `b a` to `C a`. -/
private noncomputable def linearPerturb {d m : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (C : Fin d → Fin m → ℝ) : E →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin m ↦ ∑ a : Fin d, C a j • (b.coord a).toContinuousLinearMap

private theorem linearPerturb_apply {d m : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (C : Fin d → Fin m → ℝ) (v : E) (j : Fin m) :
    linearPerturb b C v j = ∑ a : Fin d, C a j * b.repr v a := by
  simp only [linearPerturb, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]

private theorem linearPerturb_update_add {d m : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (C : Fin d → Fin m → ℝ) (r : Fin d) (Δ : Fin m → ℝ) {v : E} (hv : b.repr v r = 1) :
    linearPerturb b (Function.update C r (C r + Δ)) v = linearPerturb b C v + Δ := by
  classical
  ext j
  rw [Pi.add_apply, linearPerturb_apply, linearPerturb_apply]
  have h1 : ∀ a : Fin d, Function.update C r (C r + Δ) a j * b.repr v a =
      C a j * b.repr v a + (if a = r then Δ j else 0) := by
    intro a
    by_cases har : a = r
    · subst har
      simp [hv]
    · simp [har]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem continuous_linearPerturb_apply {d m : ℕ} (b : Module.Basis (Fin d) ℝ E) :
    Continuous (fun p : (Fin d → Fin m → ℝ) × E ↦ linearPerturb b p.1 p.2) := by
  refine continuous_pi fun j ↦ ?_
  have hcoord : ∀ a : Fin d, Continuous (fun v : E ↦ b.repr v a) := fun a ↦
    (b.coord a).toContinuousLinearMap.continuous
  simp_rw [linearPerturb_apply]
  exact continuous_finset_sum_real Finset.univ _ fun a _ ↦
    (((continuous_apply j).comp
      (continuous_apply a : Continuous fun C : Fin d → Fin m → ℝ ↦ C a)).comp
      continuous_fst).mul ((hcoord a).comp continuous_snd)

/-- Compact cube face `{v : E | b.repr v r = 1 ∧ ∀ s, |b.repr v s| ≤ 1}`. -/
private def cubeFace {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (r : Fin d) : Set E :=
  {v : E | b.repr v r = 1 ∧ ∀ s : Fin d, |b.repr v s| ≤ 1}

private theorem isCompact_cubeFace {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (r : Fin d) :
    IsCompact (cubeFace b r) := by
  let e : E ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let S : Set (Fin d → ℝ) := Q ∩ {w : Fin d → ℝ | w r = 1}
  have hS : IsCompact S := hQ.inter_right (isClosed_eq (continuous_apply r) continuous_const)
  have heq : cubeFace b r = e.symm '' S := by
    ext v
    constructor
    · intro ⟨hr, habs⟩
      refine ⟨e v, ⟨?_, hr⟩, e.symm_apply_apply v⟩
      intro s _
      exact abs_le.mp (habs s)
    · rintro ⟨w, ⟨hwQ, hwr⟩, rfl⟩
      have hev : ∀ s : Fin d, b.repr (e.symm w) s = w s := fun s ↦ by
        have h := e.apply_symm_apply w
        exact congrFun h s
      exact ⟨by rw [hev r, hwr], fun s ↦ by
        rw [hev s]
        exact abs_le.mpr (hwQ s (mem_univ s))⟩
  rw [heq]
  exact hS.image e.symm.continuous

/-- Openness of the set of perturbation matrices for which `fderiv F u + linearPerturb b C`
is nonvanishing on the compact cube faces `0, …, k - 1` over `K_D`. -/
private theorem isOpen_goodCubeFaces {d m : ℕ} (b : Module.Basis (Fin d) ℝ E)
    {K_D Ω : Set E} (hK : IsCompact K_D) (hΩ : IsOpen Ω) (hKΩ : K_D ⊆ Ω)
    {F : E → (Fin m → ℝ)} (hF : ContDiffOn ℝ 2 F Ω) (k : ℕ) :
    IsOpen {C : Fin d → Fin m → ℝ |
      ∀ r : Fin d, r.1 < k → ∀ u ∈ K_D, ∀ v ∈ cubeFace b r,
        (fderiv ℝ F u + linearPerturb b C) v ≠ 0} := by
  have heq : {C : Fin d → Fin m → ℝ |
        ∀ r : Fin d, r.1 < k → ∀ u ∈ K_D, ∀ v ∈ cubeFace b r,
          (fderiv ℝ F u + linearPerturb b C) v ≠ 0} =
      ⋂ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.1 < k),
        {C : Fin d → Fin m → ℝ | ∀ p ∈ K_D ×ˢ cubeFace b r,
          (fderiv ℝ F p.1 + linearPerturb b C) p.2 ≠ 0} := by
    ext C
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_prod, Prod.forall, and_imp]
    exact ⟨fun h r hr u v hu hv ↦ h r hr u hu v hv, fun h r hr u hu v hv ↦ h r hr u v hu hv⟩
  rw [heq]
  refine isOpen_biInter_finset fun r _ ↦ ?_
  rw [isOpen_iff_eventually]
  intro C₀ hC₀
  refine (hK.prod (isCompact_cubeFace b r)).eventually_forall_of_forall_eventually fun p hp ↦ ?_
  have hF_at : ContinuousAt (fderiv ℝ F) p.1 :=
    ((hF.contDiffAt (hΩ.mem_nhds (hKΩ hp.1))).fderiv_right (m := 1) (by decide)).continuousAt
  have h1 : ContinuousAt (fun q : (Fin d → Fin m → ℝ) × (E × E) ↦ fderiv ℝ F q.2.1) (C₀, p) :=
    ContinuousAt.comp (g := fderiv ℝ F) (f := fun q : (Fin d → Fin m → ℝ) × (E × E) ↦ q.2.1)
      hF_at (continuous_fst.comp continuous_snd).continuousAt
  have h2 : ContinuousAt (fun q : (Fin d → Fin m → ℝ) × (E × E) ↦ fderiv ℝ F q.2.1 q.2.2)
      (C₀, p) :=
    h1.clm_apply (continuous_snd.comp continuous_snd).continuousAt
  have h3 : Continuous (fun q : (Fin d → Fin m → ℝ) × (E × E) ↦ linearPerturb b q.1 q.2.2) :=
    (continuous_linearPerturb_apply b).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hcont : ContinuousAt
      (fun q : (Fin d → Fin m → ℝ) × (E × E) ↦
        (fderiv ℝ F q.2.1 + linearPerturb b q.1) q.2.2) (C₀, p) := by
    simpa only [add_apply] using h2.fun_add h3.continuousAt
  exact hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (hC₀ p hp))

/-- Inductive Mini-Sard step: given a matrix `C₀` inside an open set `O` of perturbation matrices,
modifies row `r` within `O` to eliminate kernel vectors on `cubeFace b r` over `K_D`. -/
private theorem exists_linearPerturb_cubeFace_step {d m : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (hfin : Module.finrank ℝ E = d) (hdm : 2 * d < m)
    {K_D Ω : Set E} (hΩ : IsOpen Ω) (hKΩ : K_D ⊆ Ω)
    {F : E → (Fin m → ℝ)} (hF : ContDiffOn ℝ 2 F Ω)
    {O : Set (Fin d → Fin m → ℝ)} (hO : IsOpen O) {C₀ : Fin d → Fin m → ℝ} (hC₀ : C₀ ∈ O)
    (r : Fin d) :
    ∃ C ∈ O, ∀ u ∈ K_D, ∀ v ∈ cubeFace b r, (fderiv ℝ F u + linearPerturb b C) v ≠ 0 := by
  classical
  have hF_diff : ∀ u ∈ Ω, DifferentiableAt ℝ (fderiv ℝ F) u := fun u hu ↦
    ((hF.contDiffAt (hΩ.mem_nhds hu)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)
  let upd : (Fin m → ℝ) → (Fin d → Fin m → ℝ) := fun Δ ↦ Function.update C₀ r (C₀ r + Δ)
  have hupd_cont : Continuous upd := by
    refine continuous_pi fun a ↦ ?_
    by_cases har : a = r
    · subst har
      simp only [upd, Function.update_self]
      exact continuous_const.add continuous_id
    · simp only [upd, Function.update_of_ne har]
      exact continuous_const
  have hupd_zero : upd 0 = C₀ := by
    ext a j
    by_cases har : a = r
    · subst har; simp [upd]
    · simp [upd, har]
  have hnhds : upd ⁻¹' O ∈ 𝓝 (0 : Fin m → ℝ) :=
    hupd_cont.continuousAt.preimage_mem_nhds (hupd_zero.symm ▸ hO.mem_nhds hC₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let vParam : ({s : Fin d // s ≠ r} → ℝ) → E :=
    fun w ↦ b r + ∑ s : {s : Fin d // s ≠ r}, w s • b s.1
  have hvParam_diff : Differentiable ℝ vParam := by
    refine (differentiable_const (b r)).add ?_
    refine Differentiable.fun_sum fun s _ ↦ ?_
    exact (differentiable_apply s).smul_const (b s.1)
  let Φ : E × ({s : Fin d // s ≠ r} → ℝ) → (Fin m → ℝ) :=
    fun p ↦ -((fderiv ℝ F p.1 + linearPerturb b C₀) (vParam p.2))
  have hdim_lt : Module.finrank ℝ (E × ({s : Fin d // s ≠ r} → ℝ)) <
      Module.finrank ℝ (Fin m → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, hfin]
    have hcard : Fintype.card {s : Fin d // s ≠ r} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard]
    omega
  obtain ⟨Δ, hΔ_norm, hΔ_not⟩ := exists_notMem_image_of_finrank_lt
    (U := K_D ×ˢ (Set.univ : Set ({s : Fin d // s ≠ r} → ℝ))) (f := Φ) hdim_lt (by
      rintro ⟨u, w⟩ ⟨huK, _⟩
      have h1 := DifferentiableAt.comp (g := fderiv ℝ F) (f := Prod.fst) (u, w)
        (hF_diff u (hKΩ huK)) differentiableAt_fst
      have h2 := DifferentiableAt.comp (g := vParam) (f := Prod.snd) (u, w)
        (hvParam_diff w) differentiableAt_snd
      have h3 := h1.clm_apply h2
      have h4 := (linearPerturb b C₀).differentiableAt.comp (u, w) h2
      have hsum : (fun p : E × ({s : Fin d // s ≠ r} → ℝ) ↦
          -(fderiv ℝ F p.1 (vParam p.2) + linearPerturb b C₀ (vParam p.2))) = Φ := by
        ext p j
        simp [Φ]
      rw [← hsum]
      exact (h3.fun_add h4).fun_neg) hδ
  have hΔ_mem : upd Δ ∈ O := hball (by simpa [Metric.mem_ball] using hΔ_norm)
  refine ⟨upd Δ, hΔ_mem, fun u huK v hvFace hzero ↦ ?_⟩
  apply hΔ_not
  let w : {s : Fin d // s ≠ r} → ℝ := fun s ↦ b.repr v s.1
  refine ⟨(u, w), ⟨huK, mem_univ _⟩, ?_⟩
  have hv_eq : vParam w = v := by
    have hvsum : v = ∑ s : Fin d, b.repr v s • b s := (b.sum_repr v).symm
    conv_rhs => rw [hvsum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hvFace.1, one_smul]
    dsimp only [vParam, w]
    congr 1
    exact (Finset.sum_subtype (Finset.univ.erase r) (by simp)
      (fun s ↦ b.repr v s • b s)).symm
  have hupd_eq : (fderiv ℝ F u + linearPerturb b (upd Δ)) v =
      (fderiv ℝ F u + linearPerturb b C₀) v + Δ := by
    simp only [add_apply, upd, linearPerturb_update_add b C₀ r Δ hvFace.1]
    abel
  rw [hupd_eq] at hzero
  simp only [Φ, hv_eq]
  exact (eq_neg_of_add_eq_zero_right hzero).symm

/-- Local Mini-Sard matrix perturbation: on a compact subset `K_D` of an open set `Ω ⊆ E` on which
`F : E → (Fin (2d + 1) → ℝ)` is `C²`, arbitrarily small linear perturbations make `fderiv F u + L`
injective for every `u ∈ K_D`. -/
private theorem exists_small_linearPerturb_injective_on_compact
    (hd : 1 ≤ Module.finrank ℝ E)
    {K_D Ω : Set E} (hK : IsCompact K_D) (hΩ : IsOpen Ω) (hKΩ : K_D ⊆ Ω)
    {F : E → (Fin (2 * Module.finrank ℝ E + 1) → ℝ)} (hF : ContDiffOn ℝ 2 F Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Fin (Module.finrank ℝ E) → Fin (2 * Module.finrank ℝ E + 1) → ℝ,
      (∀ a j, |C a j| < ε) ∧
      ∀ u ∈ K_D, Function.Injective (fderiv ℝ F u + linearPerturb (Module.finBasis ℝ E) C) := by
  classical
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let Good : ℕ → Set (Fin d → Fin m → ℝ) := fun k ↦
    {C | ∀ r : Fin d, r.1 < k → ∀ u ∈ K_D, ∀ v ∈ cubeFace b r,
      (fderiv ℝ F u + linearPerturb b C) v ≠ 0}
  let B₀ : Set (Fin d → Fin m → ℝ) := {C | ∀ a j, |C a j| < ε}
  have hB₀_open : IsOpen B₀ := by
    have heq : B₀ = ⋂ p : Fin d × Fin m, {C : Fin d → Fin m → ℝ | |C p.1 p.2| < ε} := by
      ext C
      simp [B₀]
    rw [heq]
    refine isOpen_iInter_of_finite fun p ↦ ?_
    exact isOpen_Iio.preimage
      (((continuous_apply p.2).comp
        (continuous_apply p.1 : Continuous fun C : Fin d → Fin m → ℝ ↦ C p.1)).abs)
  have hind : ∀ k : ℕ, k ≤ d → ∃ C ∈ B₀, C ∈ Good k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun _ _ ↦ by simpa using hε, fun r hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨C₀, hC₀B, hC₀Good⟩ := ih (Nat.le_of_succ_le hk)
      let r : Fin d := ⟨k, hk⟩
      have hO_open : IsOpen (B₀ ∩ Good k) :=
        hB₀_open.inter (isOpen_goodCubeFaces b hK hΩ hKΩ hF k)
      obtain ⟨C₁, hC₁O, hC₁r⟩ := exists_linearPerturb_cubeFace_step b rfl (by omega)
        hΩ hKΩ hF hO_open ⟨hC₀B, hC₀Good⟩ r
      refine ⟨C₁, hC₁O.1, fun r' hr' u huK v hvFace ↦ ?_⟩
      by_cases hlt : r'.1 < k
      · exact hC₁O.2 r' hlt u huK v hvFace
      · have hr'eq : r' = r := Fin.ext (by change r'.1 = k; omega)
        subst hr'eq
        exact hC₁r u huK v hvFace
  obtain ⟨C, hCB, hCGood⟩ := hind d le_rfl
  refine ⟨C, hCB, fun u huK ↦ ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image Finset.univ (fun s : Fin d ↦ |b.repr v s|) hne
  have hr_ne : b.repr v r ≠ 0 := by
    intro h0
    apply hv0
    apply b.repr.injective
    ext s
    have hle : |b.repr v s| ≤ |b.repr v r| := hr_max s (Finset.mem_univ s)
    rw [h0, abs_zero] at hle
    rw [map_zero]
    exact abs_nonpos_iff.mp hle
  let v' : E := (b.repr v r)⁻¹ • v
  have hv'Face : v' ∈ cubeFace b r := by
    refine ⟨?_, fun s ↦ ?_⟩
    · simp [v', inv_mul_cancel₀ hr_ne]
    · simp only [v', map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
      rw [inv_mul_le_iff₀ (abs_pos.mpr hr_ne), mul_one]
      exact hr_max s (Finset.mem_univ s)
  have hv'zero : (fderiv ℝ F u + linearPerturb b C) v' = 0 := by
    rw [show v' = (b.repr v r)⁻¹ • v from rfl, map_smul, hv, smul_zero]
  exact hCGood r r.2 u huK v' hv'Face hv'zero

/-- Local chart Mini-Sard perturbation: on a compact subset `D` inside a chart domain whose first
`2d + 1` iterates are pairwise disjoint, any open neighbourhood of `g` contains an observable `g'`
whose delay-coordinate differential is injective at every point of `D`. -/
private theorem exists_perturbation_injective_on_chart_compact
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E)
    (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (x₀ : M) {D D' V : Set M}
    (hD : IsCompact D) (hD' : IsCompact D') (hV : IsOpen V)
    (hDD' : D ⊆ interior D') (hD'V : D' ⊆ V)
    (hVs : V ⊆ (extChartAt 𝓘(ℝ, E) x₀).source)
    (hdisj : ∀ j k : Fin (2 * Module.finrank ℝ E + 1), j ≠ k →
      Disjoint (φ^[j.1] '' V) (φ^[k.1] '' V))
    {g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {W : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hW : IsOpen W) (hgW : g ∈ W) :
    ∃ g' ∈ W, ∀ z ∈ D,
      Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (2 * Module.finrank ℝ E + 1) → ℝ)
        (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g') z) := by
  classical
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  set e := extChartAt 𝓘(ℝ, E) x₀
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  have hψ₀ : ∀ a : Fin d, ∃ ψ₀ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ z ∉ V, ψ₀ z = 0) ∧
      (∀ z ∈ D', ψ₀ z = (b.coord a).toContinuousLinearMap (e z)) := fun a ↦
    exists_contMDiffMap_chartCoord_on_compact x₀ hD' hV hD'V hVs
      (b.coord a).toContinuousLinearMap
  choose ψ₀ hψ₀_supp hψ₀_eq using hψ₀
  let ψ : Fin d × Fin m → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun p ↦
    ⟨fun z ↦ ψ₀ p.1 (φ.symm^[p.2.1] z),
      (ψ₀ p.1).contMDiff.comp (contMDiff_iterate_two φ.symm.contMDiff p.2.1)⟩
  let comb : (Fin d × Fin m → ℝ) → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun c ↦ g + ∑ p : Fin d × Fin m, c p • ψ p
  have hcomb_cont : Continuous comb := continuous_linearCombination_contMDiffMap g ψ
  have hcomb_zero : comb 0 = g := by simp [comb]
  have hnhds : comb ⁻¹' W ∈ 𝓝 (0 : Fin d × Fin m → ℝ) :=
    hcomb_cont.continuousAt.preimage_mem_nhds (hcomb_zero.symm ▸ hW.mem_nhds hgW)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let K_D : Set E := e '' D
  let Ω : Set E := e.target ∩ e.symm ⁻¹' interior D'
  have hΩ_open : IsOpen Ω :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) isOpen_interior
  have hK_cpt : IsCompact K_D :=
    hD.image_of_continuousOn ((continuousOn_extChartAt x₀).mono
      ((hDD'.trans interior_subset).trans (hD'V.trans hVs)))
  have hKΩ : K_D ⊆ Ω := by
    rintro _ ⟨z, hzD, rfl⟩
    have hzs : z ∈ e.source := hVs (hD'V (interior_subset (hDD' hzD)))
    refine ⟨e.map_source hzs, ?_⟩
    change e.symm (e z) ∈ interior D'
    rw [e.left_inv hzs]
    exact hDD' hzD
  let F : E → (Fin m → ℝ) := delayCoordinateMap m φ g ∘ e.symm
  have hF_cd : ContDiffOn ℝ 2 F Ω :=
    ((contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x₀)).contDiffOn.mono inter_subset_left
  obtain ⟨C, hC_small, hC_inj⟩ :=
    exists_small_linearPerturb_injective_on_compact hd hK_cpt hΩ_open hKΩ hF_cd hε
  let c : Fin d × Fin m → ℝ := fun p ↦ C p.1 p.2
  have hc_mem : comb c ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro p
    simpa [c, Real.norm_eq_abs] using hC_small p.1 p.2
  refine ⟨comb c, hc_mem, fun z hzD ↦ ?_⟩
  have hzs : z ∈ e.source := hVs (hD'V (interior_subset (hDD' hzD)))
  have hez_K : e z ∈ K_D := ⟨z, hzD, rfl⟩
  have hez_Ω : e z ∈ Ω := hKΩ hez_K
  have hev : (delayCoordinateMap m φ (comb c) ∘ e.symm) =ᶠ[𝓝 (e z)]
      fun u ↦ F u + linearPerturb b C u := by
    filter_upwards [hΩ_open.mem_nhds hez_Ω] with u huΩ
    have hu_int : e.symm u ∈ interior D' := huΩ.2
    have hu_D' : e.symm u ∈ D' := interior_subset hu_int
    have hu_V : e.symm u ∈ V := hD'V hu_D'
    ext k
    simp only [Function.comp_apply, delayCoordinateMap_apply, Pi.add_apply, F,
      linearPerturb_apply, comb]
    have hcomb_eval : (g + ∑ p : Fin d × Fin m, c p • ψ p) (φ^[k.1] (e.symm u)) =
        g (φ^[k.1] (e.symm u)) + ∑ p : Fin d × Fin m, c p * ψ p (φ^[k.1] (e.symm u)) := by
      change g (φ^[k.1] (e.symm u)) +
          (∑ p : Fin d × Fin m, c p • ψ p) (φ^[k.1] (e.symm u)) = _
      rw [contMDiffMap_sum_apply]
      rfl
    rw [hcomb_eval]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · have hinv : (⇑φ.symm)^[k.1] ((⇑φ)^[k.1] (e.symm u)) = e.symm u :=
        (φ.left_inv.iterate k.1) (e.symm u)
      change C a k * ψ₀ a ((⇑φ.symm)^[k.1] ((⇑φ)^[k.1] (e.symm u))) = C a k * b.repr u a
      rw [hinv, hψ₀_eq a (e.symm u) hu_D', e.right_inv huΩ.1]
      simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    · intro j _ hjk
      have hnotV : φ.symm^[j.1] (φ^[k.1] (e.symm u)) ∉ V := by
        intro hmem
        have h1 : φ^[k.1] (e.symm u) ∈ φ^[j.1] '' V :=
          ⟨φ.symm^[j.1] (φ^[k.1] (e.symm u)), hmem, (φ.right_inv.iterate j.1) _⟩
        have h2 : φ^[k.1] (e.symm u) ∈ φ^[k.1] '' V := ⟨e.symm u, hu_V, rfl⟩
        exact (hdisj j k hjk).notMem_of_mem_left h1 h2
      simp [ψ, hψ₀_supp a _ hnotV]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hF_diff_z : DifferentiableAt ℝ F (e z) :=
    (hF_cd.contDiffAt (hΩ_open.mem_nhds hez_Ω)).differentiableAt (by decide)
  have hfderiv_eq : fderiv ℝ (delayCoordinateMap m φ (comb c) ∘ e.symm) (e z) =
      fderiv ℝ F (e z) + linearPerturb b C := by
    rw [hev.fderiv_eq]
    exact (hF_diff_z.hasFDerivAt.add (linearPerturb b C).hasFDerivAt).fderiv
  have hinj_fd : Function.Injective
      (fderiv ℝ (delayCoordinateMap m φ (comb c) ∘ e.symm) (e z)) := by
    rw [hfderiv_eq]
    exact hC_inj (e z) hez_K
  let f_comb : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, Fin m → ℝ), Fin m → ℝ⟯ :=
    delayCoordinateContMDiffMap m φ.toContMDiffMap (comb c)
  have h := (ContMDiffMap.injective_fderiv_extChartAt_iff (y := (0 : Fin m → ℝ)) f_comb
    (by decide) hzs (by simp)).mp
    (by simpa [f_comb, e, extChartAt_model_space_eq_id, coe_delayCoordinateContMDiffMap] using
      hinj_fd)
  exact h

end LocalSardStep

section MainTheorem

/-- **Density of delay-coordinate immersions** (proved under standard Lean axioms): on a compact
Hausdorff boundaryless $C^\infty$ manifold $M$ modelled on a $d$-dimensional real normed space $E$,
if a $C^2$ diffeomorphism $\varphi \in \mathrm{Diff}^2(M)$ has $2d$-elementary periodic points,
then the set of $C^2$ observables $g \in C^2(M, \mathbb{R})$ whose $(2d + 1)$-step
delay-coordinate map is a $C^2$ immersion is dense in the weak Whitney $C^2$ topology. -/
theorem dense_setOf_isImmersion_delayCoordinateMap_of_hasElementaryPeriodicPoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : HasElementaryPeriodicPoints (2 * Module.finrank ℝ E) φ) :
    Dense {g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin (2 * Module.finrank ℝ E + 1) → ℝ) 2
        (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g)} := by
  classical
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  by_cases hd0 : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have huniv : {g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) 2 (delayCoordinateMap m φ g)} = Set.univ := by
      ext g
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      refine (contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff).isImmersion_of_injective_mfderiv
        (by decide) fun x u v _ ↦ ?_
      exact (tangentSpaceCastModel 𝓘(ℝ, E) x).injective (Subsingleton.elim _ _)
    rw [huniv]
    exact dense_univ
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    rw [dense_iff_inter_open]
    intro U hU ⟨g₀, hg₀U⟩
    -- Step 1: achieve injectivity on the finite low-period locus `P`
    obtain ⟨g₁, hg₁U, hg₁P⟩ := exists_perturbation_all_periodic hφ hU hg₀U
    let P : Set M := {x : M | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * d ∧ φ^[k] x = x}
    have hP_closed : IsClosed P := hφ.finite_periodicPoints.isClosed
    let O_inj : Set M :=
      {z : M | Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ)
        (delayCoordinateMap m φ g₁) z)}
    have hO_inj_open : IsOpen O_inj :=
      isOpen_setOf_mfderiv_injective (delayCoordinateContMDiffMap m φ.toContMDiffMap g₁)
    obtain ⟨V_P, hV_P_open, hPV_P, hK_P_sub⟩ :=
      exists_open_closure_subset hP_closed hO_inj_open hg₁P
    let K_P : Set M := closure V_P
    have hK_P_cpt : IsCompact K_P := isClosed_closure.isCompact
    -- Step 2: cover the compact non-periodic complement `K := V_Pᶜ` by finitely many chart patches
    let K : Set M := V_Pᶜ
    have hK_cpt : IsCompact K := hV_P_open.isClosed_compl.isCompact
    have hpatch : ∀ x : M, x ∈ K →
        ∃ D D' V : Set M, IsCompact D ∧ IsCompact D' ∧ IsOpen V ∧
          x ∈ interior D ∧ D ⊆ interior D' ∧ D' ⊆ V ∧
          V ⊆ (extChartAt 𝓘(ℝ, E) x).source ∧
          ∀ j k : Fin m, j ≠ k → Disjoint (φ^[j.1] '' V) (φ^[k.1] '' V) := by
      intro x hxK
      have hx_notP : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * d → φ^[q] x ≠ x := fun q hq1 hq2d hqx ↦
        hxK (hPV_P ⟨q, hq1, hq2d, hqx⟩)
      have hit_inj : Function.Injective (fun j : Fin m ↦ φ^[j.1] x) :=
        pairwise_ne_iterate_of_not_periodic φ.injective hx_notP
      let orb : Finset M := Finset.univ.image (fun j : Fin m ↦ φ^[j.1] x)
      obtain ⟨N, hN_open, hN_disj⟩ := exists_pairwise_disjoint_open_nhds orb
      let V : Set M :=
        (extChartAt 𝓘(ℝ, E) x).source ∩ ⋂ j : Fin m, (φ^[j.1]) ⁻¹' N (φ^[j.1] x)
      have hV_open : IsOpen V :=
        (isOpen_extChartAt_source x).inter (isOpen_iInter_of_finite fun j ↦
          (hN_open _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1.preimage
            (φ.continuous.iterate j.1))
      have hxV : x ∈ V := ⟨mem_extChartAt_source x, mem_iInter.mpr fun j ↦
        (hN_open _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2⟩
      obtain ⟨W', hW'_open, hxW', hW'_cl⟩ :=
        exists_open_closure_subset isClosed_singleton hV_open (singleton_subset_iff.mpr hxV)
      let D' : Set M := closure W'
      have hD'_cpt : IsCompact D' := isClosed_closure.isCompact
      have hx_intD' : x ∈ interior D' :=
        interior_maximal subset_closure hW'_open (hxW' rfl)
      obtain ⟨W, hW_open, hxW, hW_cl⟩ :=
        exists_open_closure_subset isClosed_singleton isOpen_interior
          (singleton_subset_iff.mpr hx_intD')
      let D : Set M := closure W
      have hD_cpt : IsCompact D := isClosed_closure.isCompact
      have hx_intD : x ∈ interior D :=
        interior_maximal subset_closure hW_open (hxW rfl)
      refine ⟨D, D', V, hD_cpt, hD'_cpt, hV_open, hx_intD, hW_cl, hW'_cl, inter_subset_left,
        fun j k hjk ↦ ?_⟩
      have hj_mem : φ^[j.1] x ∈ orb := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hk_mem : φ^[k.1] x ∈ orb := Finset.mem_image_of_mem _ (Finset.mem_univ k)
      have hdisjN : Disjoint (N (φ^[j.1] x)) (N (φ^[k.1] x)) :=
        hN_disj _ hj_mem _ hk_mem (hit_inj.ne hjk)
      refine hdisjN.mono ?_ ?_
      · rintro _ ⟨z, hzV, rfl⟩
        exact mem_iInter.mp hzV.2 j
      · rintro _ ⟨z, hzV, rfl⟩
        exact mem_iInter.mp hzV.2 k
    choose D D' V hD_cpt hD'_cpt hV_open hx_intD hDD' hD'V hVs hdisj using
      fun x : {x // x ∈ K} ↦ hpatch x.1 x.2
    have hcov : K ⊆ ⋃ x : {x // x ∈ K}, interior (D x) := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hx_intD ⟨x, hx⟩⟩
    obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun x : {x // x ∈ K} ↦ interior (D x))
      (fun _ ↦ isOpen_interior) hcov
    -- Induct over the finite subcover `t`, preserving injectivity on previously handled compacts
    have hstep : ∀ s : Finset {x // x ∈ K},
        ∃ g ∈ U, ∀ z ∈ K_P ∪ ⋃ x ∈ s, D x,
          Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) (delayCoordinateMap m φ g) z) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨g₁, hg₁U, fun z hz ↦ ?_⟩
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hz
        exact hK_P_sub hz
      | @insert x₀ s hx₀ ih =>
        obtain ⟨g, hgU, hg_inj⟩ := ih
        let K_prev : Set M := K_P ∪ ⋃ x ∈ s, D x
        have hK_prev_cpt : IsCompact K_prev :=
          hK_P_cpt.union (s.finite_toSet.isCompact_biUnion fun x _ ↦ hD_cpt x)
        have hW_open : IsOpen (U ∩ {f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
            ∀ z ∈ K_prev, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ)
              (delayCoordinateMap m φ f) z)}) :=
          hU.inter (isOpen_setOf_mfderiv_injective_on_compact_delayCoordinateMap
            (by decide) m φ hK_prev_cpt)
        obtain ⟨g', ⟨hg'U, hg'_prev⟩, hg'_D⟩ :=
          exists_perturbation_injective_on_chart_compact hd φ x₀.1
            (hD_cpt x₀) (hD'_cpt x₀) (hV_open x₀) (hDD' x₀) (hD'V x₀) (hVs x₀) (hdisj x₀)
            hW_open ⟨hgU, hg_inj⟩
        refine ⟨g', hg'U, fun z hz ↦ ?_⟩
        rcases hz with hzK | hzU
        · exact hg'_prev z (Or.inl hzK)
        · obtain ⟨x, hx_mem, hzx⟩ := mem_iUnion₂.mp hzU
          rcases Finset.mem_insert.mp hx_mem with rfl | hxs
          · exact hg'_D z hzx
          · exact hg'_prev z (Or.inr (mem_iUnion₂.mpr ⟨x, hxs, hzx⟩))
    obtain ⟨g, hgU, hg_inj⟩ := hstep t
    refine ⟨g, hgU, ?_⟩
    refine (contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff).isImmersion_of_injective_mfderiv
      (by decide) fun z ↦ hg_inj z ?_
    by_cases hzV : z ∈ V_P
    · exact Or.inl (subset_closure hzV)
    · right
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht hzV)
      exact mem_iUnion₂.mpr ⟨x, hxt, interior_subset hzx⟩

end MainTheorem

end Dynamics
