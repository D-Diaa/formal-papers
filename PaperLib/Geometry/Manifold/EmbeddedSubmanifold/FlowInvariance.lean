/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.Flow.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flow Invariance of Embedded Submanifolds

On a boundaryless Hausdorff `C^r` real manifold `(M, I)` modeled on a real normed space `E` with
`2 ≤ r`, a `C^1` vector field `v` leaves a `d`-dimensional `C^r` embedded submanifold `Z ⊆ M`
locally invariant along its maximal flow `TauCeti.flowOf v` whenever `v` is tangent to `Z`
(`∀ z ∈ Z ∩ U, v z ∈ Manifold.submanifoldTangentSubspace I Z z`).

The proof proceeds in a `C^r` slice chart `e : OpenPartialHomeomorph M (F × G)` flattening `Z`
onto `Set.univ ×ˢ {0}`: because `2 = 1 + 1 ≤ r` and `v` is `C^1`,
`ContMDiffAt.contMDiffAt_mvfderiv_apply` ensures that the pushforward coordinate field
`W w := mvfderiv I e (e.symm w) (v (e.symm w))` is `C^1` on `e.target`, hence locally Lipschitz.
Integrating the reduced horizontal ODE `u' = (W (u, 0)).1` in `F` via
`exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless` and lifting `β t := (u t, 0)` produces a
solution of `β' = W ∘ β` by tangency (`Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv`);
local ODE uniqueness (`ODE_solution_unique_of_eventually`) then forces
`e (TauCeti.flowOf v t x) = (u t, 0)` near the base time, proving openness of the return set
inside `Set.uIcc 0 t`. Combining openness with relative closedness `closure Z ∩ U ⊆ Z` yields
invariance along any trajectory segment staying in `U`, and global invariance when `Z` is closed
(`Manifold.IsEmbeddedSubmanifold.flowOf_mem`).

Specializing to regular level sets yields flow invariance of regular fibers
(`Manifold.isRegularValue_flowOf_mem` and `Manifold.isRegularValue_flowOf_eq_normed`). In the
converse direction, at regularity `1 ≤ r`, any point whose maximal trajectory remains in `Z` near
time `0` has field value in `Manifold.submanifoldTangentSubspace I Z x`
(`Manifold.mem_submanifoldTangentSubspace_of_eventually_flowOf_mem`).

## Main results

- `Manifold.IsEmbeddedSubmanifold.flowOf_mem_of_uIcc`: invariance along `Set.uIcc 0 t` inside an
  open set `U` where `Z` is relatively closed (`closure Z ∩ U ⊆ Z`).
- `Manifold.IsEmbeddedSubmanifold.flowOf_mem`: global flow invariance for closed `C^r` embedded
  submanifolds (`2 ≤ r`).
- `Manifold.isRegularValue_flowOf_mem`: flow invariance of regular level sets `f ⁻¹' {c}` for `C^r`
  maps (`2 ≤ r`) with `mfderiv I J f z (v z) = 0` on the fiber.
- `Manifold.isRegularValue_flowOf_eq_normed`: normed-target specialization via
  `mvfderiv I f z (v z) = 0`.
- `Manifold.mem_submanifoldTangentSubspace_of_eventually_flowOf_mem`: converse tangency at `1 ≤ r`
  whenever `TauCeti.flowOf v t x ∈ Z` holds near `t = 0`.
- `Manifold.flowOf_rotational_mem_unitCircle`, `Manifold.not_flowOf_mem_Ioo_real`,
  `Manifold.not_flowOf_mem_zero_of_not_tangent`: positive and sharpness theorems in `ℝ × ℝ` and
  `ℝ`.

## References

- H. Whitney, *Differentiable Manifolds*, Ann. of Math. **37** (1936), 645–680,
  doi:10.2307/1968482.
- M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  doi:10.1007/978-1-4684-9449-5.
- F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer, 1983, doi:10.1007/978-1-4757-1799-0.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012, doi:10.1007/978-1-4419-9982-5.

## Tags

embedded submanifold, vector field, maximal flow, flow invariance, regular level set
-/

public section

open Filter Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Local slice-chart invariance and flow invariance along intervals -/

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private theorem isSliceChart_restrOpen_univ_zero {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} {Z U : Set M} {e : OpenPartialHomeomorph M (F × G)}
    (hU : IsOpen U) (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z)
    (he : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target) :
    TauCeti.IsSliceChart (e.restrOpen U hU) (Set.univ ×ˢ ({0} : Set G)) Z ∧
    ContMDiffOn I 𝓘(ℝ, F × G) r (e.restrOpen U hU) (e.restrOpen U hU).source ∧
    ContMDiffOn 𝓘(ℝ, F × G) I r (e.restrOpen U hU).symm (e.restrOpen U hU).target := by
  refine ⟨TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source] at hz
    exact hslice.mem_iff hz.1
  · exact he.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left)
  · refine hesymm.mono fun w hw ↦ ?_
    change w ∈ (e.restrOpen U hU).toPartialEquiv.target at hw
    rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
    exact hw.1

private theorem contDiffAt_pushforward_sliceChart {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} [IsManifold I 1 M] [IsManifold I r M] (hr : 2 ≤ r)
    {e : OpenPartialHomeomorph M (F × G)}
    (he : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target)
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {w : F × G} (hw : w ∈ e.target) :
    ContDiffAt ℝ 1 (fun q : F × G ↦ mvfderiv I e (e.symm q) (v (e.symm q))) w := by
  have : IsManifold I 2 M := .of_le hr
  have he2 : ContMDiffAt I 𝓘(ℝ, F × G) 2 e (e.symm w) :=
    (he.contMDiffAt (e.open_source.mem_nhds (e.map_target hw))).of_le hr
  have hmvf : ContMDiffAt I.tangent 𝓘(ℝ, F × G) 1
      (fun p : TangentBundle I M ↦ mvfderiv I e p.1 p.2) ⟨e.symm w, v (e.symm w)⟩ :=
    he2.contMDiffAt_mvfderiv_apply (m := 1) (by norm_num)
  have hv1 : ContMDiffAt I I.tangent 1
      (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (e.symm w) :=
    hv (e.symm w)
  have hsymm1 : ContMDiffAt 𝓘(ℝ, F × G) I 1 e.symm w :=
    (hesymm.contMDiffAt (e.open_target.mem_nhds hw)).of_le (le_trans (by norm_num) hr)
  exact contMDiffAt_iff_contDiffAt.1 ((hmvf.comp (e.symm w) hv1).comp w hsymm1)

private theorem mem_nhds_flowDomain_fst {v : (x : M) → TangentSpace I x} {t₀ : ℝ} {x : M}
    (ht₀ : (t₀, x) ∈ TauCeti.flowDomain v) :
    {t : ℝ | (t, x) ∈ TauCeti.flowDomain v} ∈ 𝓝 t₀ := by
  have hset : {t : ℝ | (t, x) ∈ TauCeti.flowDomain v} = maximalIntegralCurveInterval v x := by
    ext t
    exact TauCeti.mem_flowDomain
  rw [hset]
  exact isOpen_maximalIntegralCurveInterval.mem_nhds (TauCeti.mem_flowDomain.mp ht₀)

private theorem eventually_mem_of_isMIntegralCurveAt [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I 1 M] [IsManifold I r M] (hr : 2 ≤ r)
    {d : ℕ} {Z U : Set M} (hZ : IsEmbeddedSubmanifold I r d Z)
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hU : IsOpen U) (htan : ∀ z ∈ Z ∩ U, v z ∈ submanifoldTangentSubspace I Z z)
    {γ : ℝ → M} {t₀ : ℝ} (hγ : IsMIntegralCurveAt γ v t₀)
    (hz₀Z : γ t₀ ∈ Z) (hz₀U : γ t₀ ∈ U) :
    ∀ᶠ t in 𝓝 t₀, γ t ∈ Z := by
  -- Step 1: Restrict a `C^r` slice chart around `γ t₀` to `U` and form the `C^1` pushforward `W`.
  let F := Fin d → ℝ
  let G := Fin (Module.finrank ℝ E - d) → ℝ
  obtain ⟨e₀, hz₀src₀, hslice₀, he₀, he₀symm⟩ :=
    ((isEmbeddedSubmanifold_def I r d Z).1 hZ).2 (γ t₀) hz₀Z
  let e : OpenPartialHomeomorph M (F × G) := e₀.restrOpen U hU
  obtain ⟨hslice, he, hesymm⟩ := isSliceChart_restrOpen_univ_zero hU hslice₀ he₀ he₀symm
  have hz₀src : γ t₀ ∈ e.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hz₀src₀, hz₀U⟩
  have heU : e.source ⊆ U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  have hz₀tgt : e (γ t₀) ∈ e.target := e.map_source hz₀src
  have hz₀snd : (e (γ t₀)).2 = 0 := by
    have hmem := (hslice.mem_iff hz₀src).1 hz₀Z
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using hmem
  let W : F × G → F × G := fun w ↦ mvfderiv I e (e.symm w) (v (e.symm w))
  have hW : ∀ w ∈ e.target, ContDiffAt ℝ 1 W w := fun w hw ↦
    contDiffAt_pushforward_sliceChart hr he hesymm hv hw
  -- Step 2: Integrate the horizontal component `w₁` in `F` and lift `β t := (u t, 0)` by tangency.
  let w₁ : F → F := fun u ↦ (W (u, 0)).1
  let u₀ : F := (e (γ t₀)).1
  have hu₀_tgt : (u₀, (0 : G)) ∈ e.target := by
    have hpair : (u₀, (0 : G)) = e (γ t₀) := Prod.ext rfl hz₀snd.symm
    rwa [hpair]
  have hw₁ : ContDiffAt ℝ 1 w₁ u₀ :=
    (contDiffAt_fst (p := W (u₀, 0))).comp u₀
      ((hW (u₀, 0) hu₀_tgt).comp u₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hw₁M : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1
      (fun u : F ↦ (⟨u, w₁ u⟩ : TangentBundle 𝓘(ℝ, F) F)) u₀ :=
    contMDiffAt_vectorSpace_iff_contDiffAt.2 hw₁
  obtain ⟨u, hu₀, hu⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless t₀ hw₁M
  have hu_deriv : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (w₁ (u t)) t := by
    filter_upwards [hu] with t ht
    rw [hasDerivAt_iff_hasFDerivAt, ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact hasMFDerivAt_iff_hasFDerivAt.1 ht
  let β : ℝ → F × G := fun t ↦ (u t, 0)
  have hβ₀ : β t₀ = e (γ t₀) := Prod.ext hu₀ hz₀snd.symm
  have hβ_cont : ContinuousAt β t₀ := hu.continuousAt.prodMk continuousAt_const
  have hβ_tgt : ∀ᶠ t in 𝓝 t₀, β t ∈ e.target :=
    hβ_cont.preimage_mem_nhds (e.open_target.mem_nhds (hβ₀ ▸ hz₀tgt))
  have hβ_deriv : ∀ᶠ t in 𝓝 t₀, HasDerivAt β (W (β t)) t := by
    filter_upwards [hu_deriv, hβ_tgt] with t hdu hbt
    have hz_src : e.symm (β t) ∈ e.source := e.map_target hbt
    have hz_Z : e.symm (β t) ∈ Z := by
      refine (hslice.mem_iff hz_src).2 ?_
      rw [e.right_inv hbt]
      exact ⟨mem_univ _, rfl⟩
    have htan_z : v (e.symm (β t)) ∈ submanifoldTangentSubspace I Z (e.symm (β t)) :=
      htan (e.symm (β t)) ⟨hz_Z, heU hz_src⟩
    rw [submanifoldTangentSubspace_eq_ker_snd_mfderiv (le_trans (by norm_num) hr) hz_src hz_Z
      hslice he hesymm, LinearMap.mem_ker] at htan_z
    have hsnd0 : (W (β t)).2 = 0 := by
      change (mvfderiv I e (e.symm (β t)) (v (e.symm (β t)))).2 = 0
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact htan_z
    have hpair : (w₁ (u t), (0 : G)) = W (β t) := Prod.ext rfl hsnd0.symm
    simpa only [hpair] using hdu.prodMk (hasDerivAt_const t (0 : G))
  -- Step 3: Compare `α t := e (γ t)` with `β` via local Lipschitz ODE uniqueness.
  let α : ℝ → F × G := fun t ↦ e (γ t)
  have hγ_src : ∀ᶠ t in 𝓝 t₀, γ t ∈ e.source :=
    hγ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz₀src)
  have hα_deriv : ∀ᶠ t in 𝓝 t₀, HasDerivAt α (W (α t)) t := by
    filter_upwards [hγ, hγ_src] with t hγt hsrc
    have he_at : MDifferentiableAt I 𝓘(ℝ, F × G) e (γ t) :=
      (he.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt
        (ENat.one_le_iff_ne_zero_withTop.1 (le_trans (by norm_num) hr))
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve he_at hγt
    refine hd.congr_deriv ?_
    change mvfderiv I e (γ t) (v (γ t)) =
      (fun y ↦ mvfderiv I e y (v y)) (e.symm (e (γ t)))
    rw [e.left_inv hsrc]
  obtain ⟨K, s, hs, hlip⟩ := (hW (e (γ t₀)) hz₀tgt).exists_lipschitzOnWith
  have hα_cont : ContinuousAt α t₀ :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hz₀src)).comp hγ.continuousAt
  have hα_s : ∀ᶠ t in 𝓝 t₀, α t ∈ s := hα_cont.preimage_mem_nhds hs
  have hβ_s : ∀ᶠ t in 𝓝 t₀, β t ∈ s := hβ_cont.preimage_mem_nhds (hβ₀ ▸ hs)
  have hαβ : α =ᶠ[𝓝 t₀] β :=
    ODE_solution_unique_of_eventually (.of_forall fun _ ↦ hlip)
      (hα_deriv.and hα_s) (hβ_deriv.and hβ_s) hβ₀.symm
  filter_upwards [hαβ, hγ_src] with t ht hsrc
  refine (hslice.mem_iff hsrc).2 ⟨mem_univ _, ?_⟩
  change (e (γ t)).2 = 0
  simpa only [α, β] using congrArg Prod.snd ht

end Helpers

section FlowInvariance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **Local-to-segment flow invariance of embedded submanifolds.** Let `M` be a boundaryless
Hausdorff `C^r` real manifold with `2 ≤ r`, let `Z ⊆ M` be a `d`-dimensional `C^r` embedded
submanifold, and let `v` be a `C^1` vector field on `M`. Suppose `U ⊆ M` is open with
`closure Z ∩ U ⊆ Z` and `v z ∈ submanifoldTangentSubspace I Z z` for all `z ∈ Z ∩ U`. If `x ∈ Z`
and for every `s ∈ Set.uIcc 0 t` we have `(s, x) ∈ TauCeti.flowDomain v` and
`TauCeti.flowOf v s x ∈ U`, then `TauCeti.flowOf v t x ∈ Z`. -/
theorem IsEmbeddedSubmanifold.flowOf_mem_of_uIcc
    {r : ℕ∞ω} [IsManifold I 1 M] [IsManifold I r M] (hr : 2 ≤ r)
    {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z)
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) (hZc : closure Z ∩ U ⊆ Z)
    (htan : ∀ z ∈ Z ∩ U, v z ∈ submanifoldTangentSubspace I Z z)
    {t : ℝ} {x : M} (hx : x ∈ Z)
    (hdom : ∀ s ∈ Set.uIcc 0 t, (s, x) ∈ TauCeti.flowDomain v ∧ TauCeti.flowOf v s x ∈ U) :
    TauCeti.flowOf v t x ∈ Z := by
  let S : Set ℝ := Set.uIcc (0 : ℝ) t
  let γ : ℝ → M := fun s ↦ TauCeti.flowOf v s x
  let A : Set S := {s : S | γ s.1 ∈ Z}
  have hcurve : IsMIntegralCurveOn γ v S :=
    (TauCeti.isMIntegralCurveOn_flowOf hv x).mono fun s hs ↦ (hdom s hs).1
  have hcont : Continuous (fun s : S ↦ γ s.1) := hcurve.continuousOn.domRestrict
  -- Step 1: Relative closedness `closure Z ∩ U ⊆ Z` makes `A` closed in `S`.
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    have hcl : γ s.1 ∈ closure Z := by
      have hpre : A ⊆ (fun r : S ↦ γ r.1) ⁻¹' closure Z := fun r hrA ↦ subset_closure hrA
      exact (isClosed_closure.preimage hcont).closure_subset_iff.2 hpre hs
    exact hZc ⟨hcl, (hdom s.1 s.2).2⟩
  -- Step 2: Slice-chart ODE uniqueness makes `A` open in `S`.
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hdom_nhds : {r | (r, x) ∈ TauCeti.flowDomain v} ∈ 𝓝 s.1 :=
      mem_nhds_flowDomain_fst (hdom s.1 s.2).1
    have hγ_at : IsMIntegralCurveAt γ v s.1 :=
      (TauCeti.isMIntegralCurveOn_flowOf hv x).isMIntegralCurveAt hdom_nhds
    have hev : ∀ᶠ r in 𝓝 s.1, γ r ∈ Z :=
      eventually_mem_of_isMIntegralCurveAt hr hZ hv hU htan hγ_at hs (hdom s.1 s.2).2
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact Filter.preimage_mem_comap (nhdsWithin_le_nhds hev)
  -- Step 3: Connectedness of `S = uIcc 0 t` forces `A = univ`.
  have hA_nonempty : A.Nonempty :=
    ⟨⟨0, Set.left_mem_uIcc⟩, show γ 0 ∈ Z by dsimp only [γ]; rw [TauCeti.flowOf_zero]; exact hx⟩
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_nonempty
  exact Set.eq_univ_iff_forall.mp hA_univ ⟨t, Set.right_mem_uIcc⟩

/-- **Global flow invariance of closed embedded submanifolds.** Let `M` be a boundaryless
Hausdorff `C^r` real manifold with `2 ≤ r`, let `Z ⊆ M` be a closed `d`-dimensional `C^r` embedded
submanifold, and let `v` be a `C^1` vector field on `M` tangent to `Z` at every point of `Z`. Then
for any `x ∈ Z` and `(t, x) ∈ TauCeti.flowDomain v`, `TauCeti.flowOf v t x ∈ Z`. -/
theorem IsEmbeddedSubmanifold.flowOf_mem
    {r : ℕ∞ω} [IsManifold I 1 M] [IsManifold I r M] (hr : 2 ≤ r)
    {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z)
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hZc : IsClosed Z) (htan : ∀ z ∈ Z, v z ∈ submanifoldTangentSubspace I Z z)
    {t : ℝ} {x : M} (hx : x ∈ Z) (ht : (t, x) ∈ TauCeti.flowDomain v) :
    TauCeti.flowOf v t x ∈ Z := by
  have h0 : ((0 : ℝ), x) ∈ TauCeti.flowDomain v := TauCeti.mem_flowDomain_zero_of_mem ht
  have hsub : Set.uIcc (0 : ℝ) t ⊆ maximalIntegralCurveInterval v x :=
    ordConnected_maximalIntegralCurveInterval.uIcc_subset
      (TauCeti.mem_flowDomain.mp h0) (TauCeti.mem_flowDomain.mp ht)
  exact hZ.flowOf_mem_of_uIcc hr hv isOpen_univ (by rw [hZc.closure_eq, inter_univ])
    (fun z hz ↦ htan z hz.1) hx fun s hs ↦ ⟨TauCeti.mem_flowDomain.mpr (hsub hs), mem_univ _⟩

end FlowInvariance

/-! ### Regular level sets and normed-target specialization -/

section RegularLevel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **Flow invariance of regular level sets.** Let `f : M → N` be a `C^r` map (`2 ≤ r`) from a
finite-dimensional boundaryless Hausdorff `C^r` manifold to a finite-dimensional Hausdorff `C^r`
manifold with `finrank ℝ F ≤ finrank ℝ E`, and let `c ∈ N` be an interior regular value of `f`.
If a `C^1` vector field `v` satisfies `mfderiv I J f z (v z) = 0` at every `z ∈ f ⁻¹' {c}`, then
the maximal flow of `v` preserves `f ⁻¹' {c}` on `TauCeti.flowDomain v`. -/
theorem isRegularValue_flowOf_mem
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    [T2Space N] {r : ℕ∞ω} [IsManifold I 1 M] [IsManifold I r M] [IsManifold J r N] (hr : 2 ≤ r)
    {f : M → N} (hf : ContMDiff I J r f) {c : N}
    (hc : J.IsInteriorPoint c) (hreg : TauCeti.IsRegularValue I J f c)
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E)
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (htan : ∀ z ∈ f ⁻¹' {c}, mfderiv I J f z (v z) = 0)
    {t : ℝ} {x : M} (hx : x ∈ f ⁻¹' {c}) (ht : (t, x) ∈ TauCeti.flowDomain v) :
    TauCeti.flowOf v t x ∈ f ⁻¹' {c} := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hZ : IsEmbeddedSubmanifold I r (Module.finrank ℝ E - Module.finrank ℝ F) (f ⁻¹' {c}) :=
    isEmbeddedSubmanifold_preimage_regularValue hr1 hf hc hreg hdim
  have hZc : IsClosed (f ⁻¹' {c}) := isClosed_singleton.preimage hf.continuous
  refine hZ.flowOf_mem hr hv hZc (fun z hz ↦ ?_) hx ht
  rw [submanifoldTangentSubspace_preimage_regularValue hr1 hf hc hreg hz]
  exact htan z hz

/-- **Flow invariance of regular level sets (normed-target specialization).** If `f : M → F` is
`C^r` (`2 ≤ r`) into a finite-dimensional real normed space `F`, `c : F` is a regular value of `f`,
and `mvfderiv I f z (v z) = 0` for all `z` with `f z = c`, then `f x = c` and
`(t, x) ∈ TauCeti.flowDomain v` imply `f (TauCeti.flowOf v t x) = c`. -/
theorem isRegularValue_flowOf_eq_normed
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℕ∞ω} [IsManifold I 1 M] [IsManifold I r M] (hr : 2 ≤ r)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) r f) {c : F}
    (hreg : TauCeti.IsRegularValue I 𝓘(ℝ, F) f c)
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (htan : ∀ z, f z = c → mvfderiv I f z (v z) = 0)
    {t : ℝ} {x : M} (hx : f x = c) (ht : (t, x) ∈ TauCeti.flowDomain v) :
    f (TauCeti.flowOf v t x) = c := by
  have hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E := by
    have := (hreg.isRegularPoint hx).finrank_ker_mfderiv_add_finrank
    omega
  refine isRegularValue_flowOf_mem hr hf BoundarylessManifold.isInteriorPoint hreg hdim hv
    (fun z hz ↦ ?_) hx ht
  exact (NormedSpace.fromTangentSpace (f z)).injective ((htan z hz).trans (map_zero _).symm)

end RegularLevel

/-! ### Converse tangency from flow invariance -/

section Converse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]

/-- **Converse tangency from local flow invariance.** On a boundaryless Hausdorff `C^1` real
manifold modeled on a complete normed space `E` (hence on any `C^r` manifold with `1 ≤ r`), if a
`C^1` vector field `v` has `TauCeti.flowOf v t x ∈ Z` for all `t` in a neighborhood of `0`, then
`v x ∈ Manifold.submanifoldTangentSubspace I Z x`. -/
theorem mem_submanifoldTangentSubspace_of_eventually_flowOf_mem
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {Z : Set M} {x : M}
    (hmem : ∀ᶠ t in 𝓝 (0 : ℝ), TauCeti.flowOf v t x ∈ Z) :
    v x ∈ submanifoldTangentSubspace I Z x := by
  have hdom : {t | (t, x) ∈ TauCeti.flowDomain v} ∈ 𝓝 (0 : ℝ) :=
    mem_nhds_flowDomain_fst (TauCeti.mem_flowDomain_zero hv x)
  have hcurve : IsMIntegralCurveAt (fun t ↦ TauCeti.flowOf v t x) v 0 :=
    (TauCeti.isMIntegralCurveOn_flowOf hv x).isMIntegralCurveAt hdom
  have hcone : v x ∈ TauCeti.mtangentConeAt I Z x := by
    have h0eq : TauCeti.flowOf v 0 x = x := TauCeti.flowOf_zero v x
    have hc := hcurve.mem_mtangentConeAt hmem
    change v (TauCeti.flowOf v 0 x) ∈ TauCeti.mtangentConeAt I Z (TauCeti.flowOf v 0 x) at hc
    rw [← h0eq]
    exact hc
  rw [submanifoldTangentSubspace_eq_span_mtangentConeAt]
  exact Submodule.subset_span (M := TangentSpace I x) hcone

end Converse

/-! ### Examples and sharpness -/

section Examples

/-- The planar rotational flow of `q ↦ (-q.2, q.1)` preserves the unit circle
`{q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1}` for all real times. -/
theorem flowOf_rotational_mem_unitCircle {p : ℝ × ℝ}
    (hp : p ∈ ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1} : Set (ℝ × ℝ))) (t : ℝ) :
    TauCeti.flowOf (I := 𝓘(ℝ, ℝ × ℝ)) (fun q : ℝ × ℝ ↦ (-q.2, q.1)) t p ∈
      ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1} : Set (ℝ × ℝ)) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 + q.2 ^ 2
  let v : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ (-q.2, q.1)
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 f :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contMDiff
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent 1
      (fun q : ℝ × ℝ ↦ (⟨q, v q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    simpa only [v, one_mul] using TauCeti.contMDiff_planarRotation 1 1
  have hcomp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) v := by
    simpa only [v, one_mul] using TauCeti.isCompleteVectorField_planarRotation 1
  have hfd : ∀ (q : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q),
      mvfderiv 𝓘(ℝ, ℝ × ℝ) f q w =
        2 * q.1 * (NormedSpace.fromTangentSpace q w).1 +
          2 * q.2 * (NormedSpace.fromTangentSpace q w).2 := fun q w ↦ by
    have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
    have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
    have hdf : HasFDerivAt f
        ((2 • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 • q.2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (hfst.pow 2).add (hsnd.pow 2)
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hdf.fderiv]
    change (((2 • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 • q.2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (NormedSpace.fromTangentSpace q w)) =
      2 * q.1 * (NormedSpace.fromTangentSpace q w).1 +
        2 * q.2 * (NormedSpace.fromTangentSpace q w).2
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f 1 :=
    TauCeti.isRegularValue_iff.2 fun q hq ↦ by
      rw [TauCeti.isRegularPoint_iff_mvfderiv_ne_zero]
      intro hzero
      have h2 : mvfderiv 𝓘(ℝ, ℝ × ℝ) f q ((NormedSpace.fromTangentSpace q).symm q) = 0 := by
        rw [hzero, zero_apply]
      rw [hfd q _, ContinuousLinearEquiv.apply_symm_apply] at h2
      rw [show 2 * q.1 * q.1 + 2 * q.2 * q.2 = 2 * (q.1 ^ 2 + q.2 ^ 2) by ring,
        show q.1 ^ 2 + q.2 ^ 2 = 1 from hq] at h2
      norm_num at h2
  have htan : ∀ z, f z = 1 → mvfderiv 𝓘(ℝ, ℝ × ℝ) f z (v z) = 0 := fun z _ ↦ by
    rw [hfd z (v z), NormedSpace.fromTangentSpace_apply]
    dsimp only [v]
    ring
  exact isRegularValue_flowOf_eq_normed (I := 𝓘(ℝ, ℝ × ℝ)) (r := 2) le_rfl hf hreg hv htan hp
    (hcomp.mem_flowDomain t p)

/-- Sharpness of the closedness hypothesis: the open interval `(0, 1) ⊆ ℝ` is a `1`-dimensional
`C^∞` embedded submanifold to which the constant vector field `v ≡ 1` is everywhere tangent, yet
starting at `1 / 2 ∈ (0, 1)`, the flow exits `(0, 1)` at time `1`. -/
theorem not_flowOf_mem_Ioo_real :
    let Z : Set ℝ := Set.Ioo 0 1
    let v : (x : ℝ) → TangentSpace 𝓘(ℝ) x := fun _ ↦ (1 : ℝ)
    IsEmbeddedSubmanifold 𝓘(ℝ) ∞ 1 Z ∧
    CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ) ℝ)) ∧
    (∀ z ∈ Z, v z ∈ submanifoldTangentSubspace 𝓘(ℝ) Z z) ∧
    (1 / 2 : ℝ) ∈ Z ∧
    ((1 : ℝ), (1 / 2 : ℝ)) ∈ TauCeti.flowDomain v ∧
    TauCeti.flowOf v 1 (1 / 2 : ℝ) ∉ Z := by
  intro Z v
  refine ⟨by simpa only [Module.finrank_self] using
      isEmbeddedSubmanifold_isOpen (I := 𝓘(ℝ)) (r := ∞) isOpen_Ioo,
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const, ?_,
    ⟨by norm_num, by norm_num⟩,
    (TauCeti.isCompleteVectorField_const (1 : ℝ)).mem_flowDomain 1 (1 / 2 : ℝ), ?_⟩
  · intro z hz
    rw [submanifoldTangentSubspace_of_isOpen isOpen_Ioo hz]
    exact Submodule.mem_top
  · dsimp only [Z, v]
    change TauCeti.flowOf (I := 𝓘(ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 1 (1 / 2 : ℝ) ∉ Set.Ioo (0 : ℝ) 1
    rw [TauCeti.flowOf_const]
    norm_num

/-- Sharpness of the tangency hypothesis: `{0} ⊆ ℝ` is a closed `0`-dimensional `C^∞` embedded
submanifold, the constant vector field `v ≡ 1` is complete and not tangent to `{0}` at `0`, and
starting at `0 ∈ {0}`, the flow exits `{0}` at every nonzero time `t`. -/
theorem not_flowOf_mem_zero_of_not_tangent :
    let Z : Set ℝ := ({0} : Set ℝ)
    let v : (x : ℝ) → TangentSpace 𝓘(ℝ) x := fun _ ↦ (1 : ℝ)
    IsEmbeddedSubmanifold 𝓘(ℝ) ∞ 0 Z ∧
    IsClosed Z ∧
    CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ) ℝ)) ∧
    v 0 ∉ submanifoldTangentSubspace 𝓘(ℝ) Z 0 ∧
    (0 : ℝ) ∈ Z ∧
    ∀ t : ℝ, t ≠ 0 → (t, (0 : ℝ)) ∈ TauCeti.flowDomain v ∧ TauCeti.flowOf v t 0 ∉ Z := by
  intro Z v
  refine ⟨isEmbeddedSubmanifold_singleton_zero_real ∞, isClosed_singleton,
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const, ?_, mem_singleton (0 : ℝ),
    fun t ht ↦ ⟨(TauCeti.isCompleteVectorField_const (1 : ℝ)).mem_flowDomain t 0, ?_⟩⟩
  · rw [submanifoldTangentSubspace_singleton (r := 1) le_rfl 0]
    change (1 : ℝ) ≠ 0
    exact one_ne_zero
  · dsimp only [Z, v]
    change TauCeti.flowOf (I := 𝓘(ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) t 0 ∉ ({0} : Set ℝ)
    rw [TauCeti.flowOf_const]
    simpa only [smul_eq_mul, mul_one, zero_add, mem_singleton_iff] using ht

end Examples

end Manifold
