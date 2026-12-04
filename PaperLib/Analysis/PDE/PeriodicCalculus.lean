/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.LinearizedConvection
public import PaperLib.Analysis.PDE.PeriodicCube

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Space–Time Commutation, 3D Vector Identities, and Advective Maximum Principle

Domain-agnostic calculus for smooth periodic time-dependent PDEs on `EuclideanSpace ℝ (Fin d)`
and `EuclideanSpace ℝ (Fin 3)`, built directly on `PeriodicCube`, `Biharmonic`, `ConvectiveCurl`,
`IncompressibleFluid`, and `LinearizedConvection`:

1. **Periodicity preservation on 3D vector operators**: `IsCoordPeriodic.spatialCurl`,
   `IsCoordPeriodic.directionalConvection`, `IsCoordPeriodic.crossVec3`.
2. **Space–time Schwarz commutation & temporal calculus**: `HasDerivAt` and `deriv` commutation with
   `partialDeriv`, `spatialGrad`, `spatialDiv`, and `spatialCurl`, together with space–time
   slice regularity inheritance for `ContDiffOn` on `Set.univ ×ˢ I` and `hasDerivAt_crossVec3`.
3. **3D vector calculus & Ertel identities**: `inner_crossVec3_cyclic`, `crossVec3_crossVec3_right`,
   `crossVec3_crossVec3_left`, `spatialCurl_spatialGrad`, `spatialDiv_spatialCurl`,
   `spatialDiv_crossVec3`, `spatialCurl_crossVec3`, Lamb's identity,
   `spatialCurl_directionalConvection_self`, `directionalConvection_smul_fun`,
   `inner_directionalConvection_right`, `directionalConvection_inner`,
   `inner_spatialGrad_inner_spatialGrad`, `spatialGrad_inv`, and
   `spatialGrad_inv_cross_spatialGrad`.
4. **Periodic advective maximum principle & witnesses**: pointwise and supremum bounds under
   standard Lean axioms (`abs_le_iSup_abs_of_advection_zero`,
   `iSup_abs_le_init_of_advection_zero`) for smooth periodic solutions of
   $\partial_t q + \langle u, \nabla q \rangle = 0$, together with an exact traveling-wave witness.

## Main declarations

* `PDE.IsCoordPeriodic.spatialCurl`, `PDE.IsCoordPeriodic.directionalConvection`,
  `PDE.IsCoordPeriodic.crossVec3`.
* `PDE.contDiffOn_spaceSlice`, `PDE.contDiffOn_hasDerivAt_timeSlice`,
  `PDE.contDiffOn_differentiableAt_spaceSlice`, `PDE.hasDerivAt_partialDeriv_space`,
  `PDE.deriv_partialDeriv_comm`, `PDE.hasDerivAt_spatialGrad_space`, `PDE.deriv_spatialGrad_comm`,
  `PDE.hasDerivAt_spatialDiv_space`, `PDE.deriv_spatialDiv_comm`,
  `PDE.hasDerivAt_spatialCurl_space`, `PDE.deriv_spatialCurl_comm`, `PDE.hasDerivAt_crossVec3`.
* `PDE.contDiffOn_partialDeriv_uncurry`, `PDE.contDiffOn_spatialGrad_uncurry`,
  `PDE.contDiffOn_spatialDiv_uncurry`, `PDE.contDiffOn_spatialCurl_uncurry`.
* `PDE.inner_crossVec3_cyclic`, `PDE.crossVec3_crossVec3_right`, `PDE.crossVec3_crossVec3_left`,
  `PDE.spatialCurl_spatialGrad`, `PDE.spatialDiv_spatialCurl`, `PDE.spatialDiv_crossVec3`,
  `PDE.spatialCurl_crossVec3`, `PDE.directionalConvection_self_eq_half_grad_norm_sq_add_cross`,
  `PDE.spatialCurl_directionalConvection_self`, `PDE.directionalConvection_smul_fun`,
  `PDE.inner_directionalConvection_right`, `PDE.directionalConvection_inner`,
  `PDE.inner_spatialGrad_inner_spatialGrad`, `PDE.spatialGrad_inv`,
  `PDE.spatialGrad_inv_cross_spatialGrad`.
* `PDE.le_iSup_of_advection_zero`, `PDE.abs_le_iSup_abs_of_advection_zero`,
  `PDE.iSup_abs_le_init_of_advection_zero`, `PDE.advectionSinTravel`,
  `PDE.iSup_abs_advectionSinTravel_le`.
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter InnerProductSpace MeasureTheory Metric PaperLib.Analysis.PDE Set
  TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

private theorem euclidean3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private theorem differentiableAt_coord_vec {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

private theorem contDiffAt_coord_vec {d : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ n u x) (i : Fin d) :
    ContDiffAt ℝ n (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu

/-! ### Section 1: Periodicity Preservation on 3D Vector Operators -/

section PeriodicOperators

/-- Spatial curl preserves coordinate-$L$-periodicity on $\mathbb{R}^3$. -/
theorem IsCoordPeriodic.spatialCurl {L : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : IsCoordPeriodic L u) :
    IsCoordPeriodic L (spatialCurl u) := fun i x ↦ by
  have h0 := (hu.comp (fun v ↦ v 0)).partialDeriv
  have h1 := (hu.comp (fun v ↦ v 1)).partialDeriv
  have h2 := (hu.comp (fun v ↦ v 2)).partialDeriv
  ext j; fin_cases j <;> simp [h0 _ i x, h1 _ i x, h2 _ i x]

/-- Directional convection `(u · ∇) v` preserves coordinate-$L$-periodicity on $\mathbb{R}^d$. -/
theorem IsCoordPeriodic.directionalConvection {d : ℕ} {L : ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsCoordPeriodic L u) (hv : IsCoordPeriodic L v) :
    IsCoordPeriodic L (directionalConvection u v) := fun i x ↦ by
  rw [directionalConvection_apply, directionalConvection_apply, hv.fderiv i x, hu i x]

/-- Pointwise 3D cross product preserves coordinate-$L$-periodicity. -/
theorem IsCoordPeriodic.crossVec3 {L : ℝ}
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : IsCoordPeriodic L u) (hv : IsCoordPeriodic L v) :
    IsCoordPeriodic L (fun x ↦ crossVec3 (u x) (v x)) :=
  hu.comp₂ hv (fun a b ↦ TauCeti.PDE.crossVec3 a b)

end PeriodicOperators

/-! ### Section 2: Space–Time Regularity and Schwarz Commutation -/

section SpaceTimeCommutation

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint `ContDiffOn ℝ n` on `Set.univ ×ˢ I` (`IsOpen I`) restricts at any fixed time `t ∈ I`
to global spatial `ContDiff ℝ n`. -/
theorem contDiffOn_spaceSlice {n : WithTop ℕ∞} {I : Set ℝ} (hI : IsOpen I)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.univ ×ˢ I)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (fun x ↦ f x t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hfa : ContDiffAt ℝ n (Function.uncurry f) (x, t) :=
    hf.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht⟩)
  exact hfa.comp x (contDiff_id.prodMk contDiff_const).contDiffAt

/-- Joint `ContDiffOn ℝ n` (`1 ≤ n`) on `Set.univ ×ˢ I` (`IsOpen I`) yields temporal `HasDerivAt`
at every `(x, t)` with `t ∈ I`. -/
theorem contDiffOn_hasDerivAt_timeSlice {n : WithTop ℕ∞} (hn : 1 ≤ n) {I : Set ℝ} (hI : IsOpen I)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.univ ×ˢ I))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ f x s) (deriv (fun s ↦ f x s) t) t := by
  have hfa : ContDiffAt ℝ n (Function.uncurry f) (x, t) :=
    hf.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht⟩)
  have hd : DifferentiableAt ℝ (Function.uncurry f) (x, t) :=
    hfa.differentiableAt (by intro h0; rw [h0] at hn; exact absurd hn (by decide))
  exact (hd.comp t ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt

/-- Joint `ContDiffOn ℝ n` (`1 ≤ n`) on `Set.univ ×ˢ I` (`IsOpen I`) yields spatial
`DifferentiableAt` at every `(x, t)` with `t ∈ I`. -/
theorem contDiffOn_differentiableAt_spaceSlice {n : WithTop ℕ∞} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : IsOpen I) {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.univ ×ˢ I))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ (fun y ↦ f y t) x :=
  ((contDiffOn_spaceSlice hI hf ht).contDiffAt.differentiableAt
    (by intro h0; rw [h0] at hn; exact absurd hn (by decide)))

private theorem fderiv_spaceSlice_eventuallyEq_uncurry {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) (i : Fin d) :
    (fun s ↦ partialDeriv i (fun y ↦ f y s) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (Function.uncurry f) (x, s) (EuclideanSpace.single i 1, (0 : ℝ)) := by
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (hf.eventually (by simp))]
    with s hs
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (x, s) := hs.differentiableAt (by norm_num)
  have hcomp := hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
  have hfn : Function.uncurry f ∘ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, s)) = fun y ↦ f y s := rfl
  rw [hfn] at hcomp
  rw [partialDeriv_apply, hcomp.fderiv]
  rfl

private theorem deriv_timeSlice_eventuallyEq_uncurry {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    (fun y ↦ deriv (fun s ↦ f y s) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (Function.uncurry f) (y, t) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) := by
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hf.eventually (by simp))]
    with y hy
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (y, t) := hy.differentiableAt (by norm_num)
  have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) t :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) y t).hasDerivAt
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hcurve).deriv

/-- Space–time Schwarz commutation as `HasDerivAt` for coordinate partial derivatives:
if `Function.uncurry f` is `C²` at `(x, t)`, then `s ↦ ∂_i (f · s) x` has time derivative
`∂_i (∂_t f · t) x` at `t`. -/
theorem hasDerivAt_partialDeriv_space {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) (i : Fin d) :
    HasDerivAt (fun s ↦ partialDeriv i (fun y ↦ f y s) x)
      (partialDeriv i (fun y ↦ deriv (fun s ↦ f y s) t) x) t := by
  let ei : EuclideanSpace ℝ (Fin d) × ℝ := (EuclideanSpace.single i 1, (0 : ℝ))
  let et : EuclideanSpace ℝ (Fin d) × ℝ := (0, (1 : ℝ))
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_curve : HasDerivAt (fun s : ℝ ↦ (x, s)) et t :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).hasDerivAt
  have hht : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry f) (x, s) ei)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) et ei) t :=
    (ContinuousLinearMap.apply ℝ F ei).hasFDerivAt.comp_hasDerivAt t
      (hdf.hasFDerivAt.comp_hasDerivAt t ht_curve)
  have hx_deriv : partialDeriv i (fun y ↦ deriv (fun s ↦ f y s) t) x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) ei et := by
    rw [partialDeriv_congr_nhds i (deriv_timeSlice_eventuallyEq_uncurry hf), partialDeriv_apply]
    have hcomp := ((ContinuousLinearMap.apply ℝ F et).hasFDerivAt.comp x
      (hdf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t))).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ (Function.uncurry f) (y, t) et) x = _ at hcomp
    rw [hcomp]
    rfl
  rw [hx_deriv, ← hf.isSymmSndFDerivAt (by simp) et ei]
  exact hht.congr_of_eventuallyEq (fderiv_spaceSlice_eventuallyEq_uncurry hf i)

/-- Space–time Schwarz commutation in `deriv` form for coordinate partial derivatives:
if `Function.uncurry f` is `C²` at `(x, t)`, then `∂_t (∂_i f) = ∂_i (∂_t f)`. -/
theorem deriv_partialDeriv_comm {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) (i : Fin d) :
    deriv (fun s ↦ partialDeriv i (fun y ↦ f y s) x) t =
      partialDeriv i (fun y ↦ deriv (fun s ↦ f y s) t) x :=
  (hasDerivAt_partialDeriv_space hf i).deriv

/-- Space–time Schwarz commutation as `HasDerivAt` for the spatial gradient `spatialGrad`. -/
theorem hasDerivAt_spatialGrad_space {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun s ↦ spatialGrad (fun y ↦ f y s) x)
      (spatialGrad (fun y ↦ deriv (fun s ↦ f y s) t) x) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_partialDeriv_space hf i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hlhs : (fun s ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ f y s) x •
      EuclideanSpace.single i (1 : ℝ)) = fun s ↦ spatialGrad (fun y ↦ f y s) x := by
    ext s j
    simp only [spatialGrad_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [PiLp.smul_apply]
    · intro i _ hij; simp [PiLp.smul_apply, hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hrhs : (∑ i : Fin d, partialDeriv i (fun y ↦ deriv (fun s ↦ f y s) t) x •
      EuclideanSpace.single i (1 : ℝ)) = spatialGrad (fun y ↦ deriv (fun s ↦ f y s) t) x := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Space–time Schwarz commutation in `deriv` form for `spatialGrad`:
`∂_t (∇ f) = ∇ (∂_t f)`. -/
theorem deriv_spatialGrad_comm {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    deriv (fun s ↦ spatialGrad (fun y ↦ f y s) x) t =
      spatialGrad (fun y ↦ deriv (fun s ↦ f y s) t) x :=
  (hasDerivAt_spatialGrad_space hf).deriv

/-- Space–time Schwarz commutation as `HasDerivAt` for `spatialDiv`. -/
theorem hasDerivAt_spatialDiv_space {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ spatialDiv (fun y ↦ u y s) x)
      (spatialDiv (fun y ↦ deriv (fun s ↦ u y s) t) x) t := by
  have hcoord : ∀ i : Fin d,
      ContDiffAt ℝ 2 (Function.uncurry fun y s ↦ u y s i) (x, t) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (x, t) hu
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivAt_partialDeriv_space (hcoord i) i
  have heq_t : (fun s ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ u y s i) x) =
      fun s ↦ spatialDiv (fun y ↦ u y s) x := funext fun s ↦ (spatialDiv_apply _ x).symm
  have heq_r : (∑ i : Fin d, partialDeriv i (fun y ↦ deriv (fun s ↦ u y s i) t) x) =
      spatialDiv (fun y ↦ deriv (fun s ↦ u y s) t) x := by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine partialDeriv_congr_nhds i ?_
    filter_upwards
      [(continuousAt_id.prodMk continuousAt_const).eventually (hu.eventually (by simp))]
      with y hy
    have hyd : DifferentiableAt ℝ (fun s ↦ u y s) t :=
      (hy.differentiableAt (by norm_num)).comp t
        ((differentiableAt_const y).prodMk differentiableAt_id)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hyd.hasDerivAt).deriv
  rw [heq_t, heq_r] at hsum
  exact hsum

/-- Space–time Schwarz commutation in `deriv` form for `spatialDiv`:
`∂_t (div u) = div (∂_t u)`. -/
theorem deriv_spatialDiv_comm {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ spatialDiv (fun y ↦ u y s) x) t =
      spatialDiv (fun y ↦ deriv (fun s ↦ u y s) t) x :=
  (hasDerivAt_spatialDiv_space hu).deriv

/-- Space–time Schwarz commutation as `HasDerivAt` for `spatialCurl` on $\mathbb{R}^3$. -/
theorem hasDerivAt_spatialCurl_space {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ spatialCurl (fun y ↦ u y s) x)
      (spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x) t := by
  have hcoord : ∀ i : Fin 3,
      ContDiffAt ℝ 2 (Function.uncurry fun y s ↦ u y s i) (x, t) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (x, t) hu
  have hproj : ∀ k : Fin 3,
      (fun z ↦ deriv (fun s ↦ u z s) t k) =ᶠ[𝓝 x] fun z ↦ deriv (fun s ↦ u z s k) t := by
    intro k
    filter_upwards
      [(continuousAt_id.prodMk continuousAt_const).eventually (hu.eventually (by simp))]
      with z hz
    have hzd : DifferentiableAt ℝ (fun s ↦ u z s) t :=
      (hz.differentiableAt (by norm_num)).comp t
        ((differentiableAt_const z).prodMk differentiableAt_id)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hzd.hasDerivAt).deriv.symm
  have hpd_comm : ∀ a b : Fin 3,
      partialDeriv a (fun y ↦ deriv (fun s ↦ u y s b) t) x =
        partialDeriv a (fun y ↦ deriv (fun s ↦ u y s) t b) x := fun a b ↦
    partialDeriv_congr_nhds a (hproj b).symm
  have hd0 : HasDerivAt (fun s ↦ spatialCurl (fun y ↦ u y s) x 0)
      (spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x 0) t := by
    simpa only [spatialCurl_apply_zero, hpd_comm] using
      (hasDerivAt_partialDeriv_space (hcoord 2) 1).fun_sub
        (hasDerivAt_partialDeriv_space (hcoord 1) 2)
  have hd1 : HasDerivAt (fun s ↦ spatialCurl (fun y ↦ u y s) x 1)
      (spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x 1) t := by
    simpa only [spatialCurl_apply_one, hpd_comm] using
      (hasDerivAt_partialDeriv_space (hcoord 0) 2).fun_sub
        (hasDerivAt_partialDeriv_space (hcoord 2) 0)
  have hd2 : HasDerivAt (fun s ↦ spatialCurl (fun y ↦ u y s) x 2)
      (spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x 2) t := by
    simpa only [spatialCurl_apply_two, hpd_comm] using
      (hasDerivAt_partialDeriv_space (hcoord 1) 0).fun_sub
        (hasDerivAt_partialDeriv_space (hcoord 0) 1)
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun s ↦ spatialCurl (fun y ↦ u y s) x i)
      (spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x i) t := fun i ↦ by
    fin_cases i; exacts [hd0, hd1, hd2]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hcomp i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hlhs : (fun s ↦ ∑ i : Fin 3, spatialCurl (fun y ↦ u y s) x i •
      EuclideanSpace.single i (1 : ℝ)) = fun s ↦ spatialCurl (fun y ↦ u y s) x := by
    ext s j; fin_cases j <;> simp [Fin.sum_univ_three]
  have hrhs : (∑ i : Fin 3, spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x i •
      EuclideanSpace.single i (1 : ℝ)) = spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Space–time Schwarz commutation in `deriv` form for `spatialCurl` on $\mathbb{R}^3$:
`∂_t (curl u) = curl (∂_t u)`. -/
theorem deriv_spatialCurl_comm {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ spatialCurl (fun y ↦ u y s) x) t =
      spatialCurl (fun y ↦ deriv (fun s ↦ u y s) t) x :=
  (hasDerivAt_spatialCurl_space hu).deriv

section SliceRegularity

/-- On an open time interval `I`, `partialDeriv i` lowers joint space–time `ContDiffOn`
regularity by one order. -/
theorem contDiffOn_partialDeriv_uncurry {m n : WithTop ℕ∞} {I : Set ℝ} (hI : IsOpen I)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.univ ×ˢ I)) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiffOn ℝ m (Function.uncurry fun x t ↦ partialDeriv i (fun y ↦ f y t) x)
      (Set.univ ×ˢ I) := by
  have heq : EqOn (Function.uncurry fun x t ↦ partialDeriv i (fun y ↦ f y t) x)
      (fun w ↦ fderiv ℝ (Function.uncurry f) w (EuclideanSpace.single i 1, (0 : ℝ)))
      (Set.univ ×ˢ I) := by
    intro ⟨x, t⟩ ⟨_, ht⟩
    have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hm
    have hd : DifferentiableAt ℝ (Function.uncurry f) (x, t) :=
      (hf.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht⟩)).differentiableAt
        (by intro h0; rw [h0] at hn1; exact absurd hn1 (by decide))
    have hcomp := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    have hfn : Function.uncurry f ∘ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, t)) =
        fun y ↦ f y t := rfl
    rw [hfn] at hcomp
    simp only [Function.uncurry_apply_pair, partialDeriv_apply, hcomp.fderiv]
    rfl
  have hfd : ContDiffOn ℝ m
      (fun w ↦ fderiv ℝ (Function.uncurry f) w (EuclideanSpace.single i 1, (0 : ℝ)))
      (Set.univ ×ˢ I) := by
    intro ⟨x, t⟩ ⟨hx, ht⟩
    have hfa := (hf.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨hx, ht⟩)).fderiv_right hm
    exact (hfa.clm_apply contDiffAt_const).contDiffWithinAt
  exact hfd.congr heq

/-- On an open time interval `I`, `spatialGrad` lowers joint space–time `ContDiffOn` regularity by
one order. -/
theorem contDiffOn_spatialGrad_uncurry {m n : WithTop ℕ∞} {I : Set ℝ} (hI : IsOpen I)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.univ ×ˢ I)) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (Function.uncurry fun x t ↦ spatialGrad (fun y ↦ f y t) x)
      (Set.univ ×ˢ I) := by
  have heq : Function.uncurry (fun x t ↦ spatialGrad (fun y ↦ f y t) x) =
      fun w ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun i ↦ partialDeriv i (fun y ↦ f y w.2) w.1) := by
    ext ⟨x, t⟩ i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_partialDeriv_uncurry hI hf hm i)

/-- On an open time interval `I`, `spatialDiv` lowers joint space–time `ContDiffOn` regularity by
one order. -/
theorem contDiffOn_spatialDiv_uncurry {m n : WithTop ℕ∞} {I : Set ℝ} (hI : IsOpen I)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (Set.univ ×ˢ I)) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (Function.uncurry fun x t ↦ spatialDiv (fun y ↦ u y t) x)
      (Set.univ ×ˢ I) := by
  have heq : Function.uncurry (fun x t ↦ spatialDiv (fun y ↦ u y t) x) =
      fun w ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ u y w.2 i) w.1 := by
    ext ⟨x, t⟩; exact spatialDiv_apply _ x
  rw [heq]
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hpi : ContDiffOn ℝ n (Function.uncurry fun x t ↦ u x t i) (Set.univ ×ˢ I) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu
  exact contDiffOn_partialDeriv_uncurry hI hpi hm i

/-- On an open time interval `I`, `spatialCurl` lowers joint space–time `ContDiffOn` regularity on
$\mathbb{R}^3$ by one order. -/
theorem contDiffOn_spatialCurl_uncurry {m n : WithTop ℕ∞} {I : Set ℝ} (hI : IsOpen I)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (Set.univ ×ˢ I)) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (Function.uncurry fun x t ↦ spatialCurl (fun y ↦ u y t) x)
      (Set.univ ×ˢ I) := by
  have heq : Function.uncurry (fun x t ↦ spatialCurl (fun y ↦ u y t) x) =
      fun w ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![partialDeriv 1 (fun y ↦ u y w.2 2) w.1 - partialDeriv 2 (fun y ↦ u y w.2 1) w.1,
          partialDeriv 2 (fun y ↦ u y w.2 0) w.1 - partialDeriv 0 (fun y ↦ u y w.2 2) w.1,
          partialDeriv 0 (fun y ↦ u y w.2 1) w.1 - partialDeriv 1 (fun y ↦ u y w.2 0) w.1] := by
    ext ⟨x, t⟩ i; fin_cases i <;> rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  have hpd : ∀ a b : Fin 3,
      ContDiffOn ℝ m (fun w : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        partialDeriv a (fun y ↦ u y w.2 b) w.1) (Set.univ ×ˢ I) := by
    intro a b
    have hcomp : ContDiffOn ℝ n (Function.uncurry fun x t ↦ u x t b) (Set.univ ×ˢ I) :=
      (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp_contDiffOn hu
    exact contDiffOn_partialDeriv_uncurry hI hcomp hm a
  fin_cases i
  · exact (hpd 1 2).sub (hpd 2 1)
  · exact (hpd 2 0).sub (hpd 0 2)
  · exact (hpd 0 1).sub (hpd 1 0)

end SliceRegularity

/-- Product rule for time derivatives of the 3D cross product. -/
theorem hasDerivAt_crossVec3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)} {u' v' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ crossVec3 (u s) (v s)) (crossVec3 u' (v t) + crossVec3 (u t) v') t := by
  have hc_u : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu
  have hc_v : ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i) (v' i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hv
  have hd : ∀ i : Fin 3, HasDerivAt (fun s ↦ crossVec3 (u s) (v s) i)
      ((crossVec3 u' (v t) + crossVec3 (u t) v') i) t := fun i ↦ by
    fin_cases i
    · refine (((hc_u 1).fun_mul (hc_v 2)).fun_sub ((hc_u 2).fun_mul (hc_v 1))).congr_deriv ?_
      simp [crossVec3_apply_zero]; ring
    · refine (((hc_u 2).fun_mul (hc_v 0)).fun_sub ((hc_u 0).fun_mul (hc_v 2))).congr_deriv ?_
      simp [crossVec3_apply_one]; ring
    · refine (((hc_u 0).fun_mul (hc_v 1)).fun_sub ((hc_u 1).fun_mul (hc_v 0))).congr_deriv ?_
      simp [crossVec3_apply_two]; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hd i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hlhs : (fun s ↦ ∑ i : Fin 3, crossVec3 (u s) (v s) i •
      EuclideanSpace.single i (1 : ℝ)) = fun s ↦ crossVec3 (u s) (v s) := by
    ext s j; fin_cases j <;> simp [Fin.sum_univ_three]
  have hrhs : (∑ i : Fin 3, (crossVec3 u' (v t) + crossVec3 (u t) v') i •
      EuclideanSpace.single i (1 : ℝ)) = crossVec3 u' (v t) + crossVec3 (u t) v' := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  rw [hlhs, hrhs] at hsum
  exact hsum

end SpaceTimeCommutation

/-! ### Section 3: 3D Vector Calculus and Ertel-Type Differential Identities -/

section VectorIdentities3D

variable {d : ℕ}

/-- Scalar triple product cyclic identity: `⟪u × v, w⟫ = ⟪u, v × w⟫`. -/
theorem inner_crossVec3_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec3 u v, w⟫_ℝ = ⟪u, crossVec3 v w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]
  ring

/-- Vector triple product (BAC–CAB): `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem crossVec3_crossVec3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (crossVec3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  apply euclidean3_ext <;>
    simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three] <;> ring

/-- Vector triple product (left): `(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem crossVec3_crossVec3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (crossVec3 u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  apply euclidean3_ext <;>
    simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three] <;> ring

/-- Local congruence of `spatialCurl` on fields that agree on a neighborhood of `x`. -/
theorem spatialCurl_congr_nhds {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h : u =ᶠ[𝓝 x] v) :
    spatialCurl u x = spatialCurl v x := by
  have hcomp : ∀ i : Fin 3, (fun y ↦ u y i) =ᶠ[𝓝 x] fun y ↦ v y i :=
    fun i ↦ h.mono fun _ hy ↦ congrArg (· i) hy
  apply euclidean3_ext
  · simp [partialDeriv_congr_nhds _ (hcomp _)]
  · simp [partialDeriv_congr_nhds _ (hcomp _)]
  · simp [partialDeriv_congr_nhds _ (hcomp _)]

/-- **Curl of a gradient vanishes**: for `C²` scalar `f`, `curl (∇ f) x = 0`. -/
theorem spatialCurl_spatialGrad {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f x) :
    spatialCurl (spatialGrad f) x = 0 := by
  apply euclidean3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.zero_apply] <;>
    exact sub_eq_zero.mpr (partialDeriv_comm hf _ _)

/-- **Divergence of a curl vanishes**: for `C²` vector field `u`, `div (curl u) x = 0`. -/
theorem spatialDiv_spatialCurl {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) :
    spatialDiv (spatialCurl u) x = 0 := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y i) x := contDiffAt_coord_vec hu
  have hpd : ∀ a b : Fin 3, DifferentiableAt ℝ (partialDeriv a (fun y ↦ u y b)) x :=
    fun a b ↦ (ContDiffAt.partialDeriv (hc b) (m := 1) (by norm_num) a).differentiableAt
      one_ne_zero
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have h0 : partialDeriv 0 (fun y ↦ spatialCurl u y 0) x =
      partialDeriv 0 (partialDeriv 1 (fun y ↦ u y 2)) x -
        partialDeriv 0 (partialDeriv 2 (fun y ↦ u y 1)) x :=
    partialDeriv_sub 0 (hpd 1 2) (hpd 2 1)
  have h1 : partialDeriv 1 (fun y ↦ spatialCurl u y 1) x =
      partialDeriv 1 (partialDeriv 2 (fun y ↦ u y 0)) x -
        partialDeriv 1 (partialDeriv 0 (fun y ↦ u y 2)) x :=
    partialDeriv_sub 1 (hpd 2 0) (hpd 0 2)
  have h2 : partialDeriv 2 (fun y ↦ spatialCurl u y 2) x =
      partialDeriv 2 (partialDeriv 0 (fun y ↦ u y 1)) x -
        partialDeriv 2 (partialDeriv 1 (fun y ↦ u y 0)) x :=
    partialDeriv_sub 2 (hpd 0 1) (hpd 1 0)
  rw [h0, h1, h2, partialDeriv_comm (hc 2) 0 1, partialDeriv_comm (hc 1) 0 2,
    partialDeriv_comm (hc 0) 1 2]
  ring

private theorem partialDeriv_cross_pair {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (k a b c d : Fin 3) :
    partialDeriv k (fun y ↦ u y a * v y b - u y c * v y d) x =
      (partialDeriv k (fun y ↦ u y a) x * v x b + u x a * partialDeriv k (fun y ↦ v y b) x) -
        (partialDeriv k (fun y ↦ u y c) x * v x d + u x c * partialDeriv k (fun y ↦ v y d) x) := by
  have hdu := differentiableAt_coord_vec hu
  have hdv := differentiableAt_coord_vec hv
  rw [partialDeriv_sub k ((hdu a).fun_mul (hdv b)) ((hdu c).fun_mul (hdv d))]
  rw [partialDeriv_fun_mul k (hdu a) (hdv b), partialDeriv_fun_mul k (hdu c) (hdv d)]

/-- **Divergence of a cross product**: `div (u × v) = ⟪curl u, v⟫ - ⟪u, curl v⟫`. -/
theorem spatialDiv_crossVec3 {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ crossVec3 (u y) (v y)) x =
      ⟪spatialCurl u x, v x⟫_ℝ - ⟪u x, spatialCurl v x⟫_ℝ := by
  have hmul := partialDeriv_cross_pair hu hv
  rw [spatialDiv_apply, Fin.sum_univ_three]
  simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    hmul 0 1 2 2 1, hmul 1 2 0 0 2, hmul 2 0 1 1 0,
    PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two]
  ring

/-- **Curl of a cross product**:
`curl (u × v) = (div v) • u - (div u) • v + (v · ∇) u - (u · ∇) v`. -/
theorem spatialCurl_crossVec3 {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    spatialCurl (fun y ↦ crossVec3 (u y) (v y)) x =
      (spatialDiv v x • u x - spatialDiv u x • v x) +
        (directionalConvection v u x - directionalConvection u v x) := by
  have hmul := partialDeriv_cross_pair hu hv
  apply euclidean3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      hmul 1 0 1 1 0, hmul 2 2 0 0 2, hmul 0 2 0 0 2,
      hmul 1 1 2 2 1, hmul 2 1 2 2 1, hmul 0 0 1 1 0,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      spatialDiv_apply, directionalConvection_apply_coord hu, directionalConvection_apply_coord hv,
      Fin.sum_univ_three] <;> ring

/-- **Lamb's vector identity**:
`(u · ∇) u = (1 / 2 : ℝ) • ∇(|u|²) + (curl u) × u`. -/
theorem directionalConvection_self_eq_half_grad_norm_sq_add_cross
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) :
    directionalConvection u u x =
      (1 / 2 : ℝ) • spatialGrad (fun y ↦ ‖u y‖ ^ 2) x + crossVec3 (spatialCurl u x) (u x) := by
  have hnorm_sq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ∑ k : Fin 3, (u y k) ^ 2 := funext fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hgrad_norm : ∀ i : Fin 3,
      partialDeriv i (fun y ↦ ‖u y‖ ^ 2) x =
        2 * ∑ k : Fin 3, u x k * partialDeriv i (fun y ↦ u y k) x := fun i ↦ by
    have hdu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x :=
      differentiableAt_coord_vec hu
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hdu k).hasFDerivAt.pow 2
    rw [hnorm_sq, partialDeriv_apply, hsum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      partialDeriv_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    norm_num; ring
  apply euclidean3_ext <;>
    simp only [directionalConvection_apply_coord hu, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      spatialGrad_apply, hgrad_norm, crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two, Fin.sum_univ_three] <;>
    ring

/-- **Curl of self-convection** in 3D:
`curl ((u · ∇) u) = (u · ∇)(curl u) + (div u) • curl u - (curl u · ∇) u`. -/
theorem spatialCurl_directionalConvection_self
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) :
    spatialCurl (directionalConvection u u) x =
      directionalConvection u (spatialCurl u) x + spatialDiv u x • spatialCurl u x -
        directionalConvection (spatialCurl u) u x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hcurl_cd : ContDiffAt ℝ 1 (spatialCurl u) x := by
    have hc : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y i) x := contDiffAt_coord_vec hu
    have heq : spatialCurl u = fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![partialDeriv 1 (fun z ↦ u z 2) y - partialDeriv 2 (fun z ↦ u z 1) y,
          partialDeriv 2 (fun z ↦ u z 0) y - partialDeriv 0 (fun z ↦ u z 2) y,
          partialDeriv 0 (fun z ↦ u z 1) y - partialDeriv 1 (fun z ↦ u z 0) y] := by
      ext y i; fin_cases i <;> rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffAt x
      (contDiffAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (ContDiffAt.partialDeriv (hc 2) (by norm_num) 1).sub
        (ContDiffAt.partialDeriv (hc 1) (by norm_num) 2)
    · exact (ContDiffAt.partialDeriv (hc 0) (by norm_num) 2).sub
        (ContDiffAt.partialDeriv (hc 2) (by norm_num) 0)
    · exact (ContDiffAt.partialDeriv (hc 1) (by norm_num) 0).sub
        (ContDiffAt.partialDeriv (hc 0) (by norm_num) 1)
  have hcurl_diff : DifferentiableAt ℝ (spatialCurl u) x := hcurl_cd.differentiableAt one_ne_zero
  have hnorm_cd : ContDiffAt ℝ 2 (fun y ↦ ‖u y‖ ^ 2) x := by
    have hnorm_sq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦
        (u y 0) ^ 2 + ((u y 1) ^ 2 + (u y 2) ^ 2) := funext fun y ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    rw [hnorm_sq]
    exact ((contDiffAt_coord_vec hu 0).pow 2).add
      (((contDiffAt_coord_vec hu 1).pow 2).add ((contDiffAt_coord_vec hu 2).pow 2))
  have hgrad_diff : DifferentiableAt ℝ (spatialGrad (fun y ↦ ‖u y‖ ^ 2)) x :=
    (contDiffAt_spatialGrad hnorm_cd (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcross_diff : DifferentiableAt ℝ (fun y ↦ crossVec3 (spatialCurl u y) (u y)) x := by
    have hcd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ crossVec3 (spatialCurl u y) (u y) i) x := by
      have hdu := differentiableAt_coord_vec hu1
      have hdc := differentiableAt_coord_vec hcurl_diff
      intro i; fin_cases i
      · exact ((hdc 1).fun_mul (hdu 2)).fun_sub ((hdc 2).fun_mul (hdu 1))
      · exact ((hdc 2).fun_mul (hdu 0)).fun_sub ((hdc 0).fun_mul (hdu 2))
      · exact ((hdc 0).fun_mul (hdu 1)).fun_sub ((hdc 1).fun_mul (hdu 0))
    have hpi : DifferentiableAt ℝ (fun y ↦ WithLp.ofLp (crossVec3 (spatialCurl u y) (u y))) x :=
      differentiableAt_pi.mpr hcd
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp
      x hpi
  have hev : directionalConvection u u =ᶠ[𝓝 x]
      fun y ↦ (1 / 2 : ℝ) • spatialGrad (fun z ↦ ‖u z‖ ^ 2) y +
        crossVec3 (spatialCurl u y) (u y) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact directionalConvection_self_eq_half_grad_norm_sq_add_cross
      (hy.differentiableAt (by norm_num))
  rw [spatialCurl_congr_nhds hev]
  have hadd := spatialCurl_add (x := x)
    (u := fun y ↦ (1 / 2 : ℝ) • spatialGrad (fun z ↦ ‖u z‖ ^ 2) y)
    (v := fun y ↦ crossVec3 (spatialCurl u y) (u y)) (hgrad_diff.const_smul (1 / 2 : ℝ))
    hcross_diff
  rw [hadd, spatialCurl_const_smul (1 / 2 : ℝ) hgrad_diff,
    spatialCurl_spatialGrad hnorm_cd, smul_zero, zero_add,
    spatialCurl_crossVec3 hcurl_diff hu1,
    spatialDiv_spatialCurl hu, zero_smul, sub_zero]
  abel

/-- Product rule for directional convection of a scalar-rescaled vector field:
`(u · ∇)(g • v) = ⟪u, ∇ g⟫ • v + g • (u · ∇) v`. -/
theorem directionalConvection_smul_fun
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x)
    (hv : DifferentiableAt ℝ v x) :
    directionalConvection u (fun y ↦ g y • v y) x =
      ⟪u x, spatialGrad g x⟫_ℝ • v x + g x • directionalConvection u v x := by
  ext i
  have hsum : DifferentiableAt ℝ (fun y ↦ g y • v y) x := hg.smul hv
  rw [directionalConvection_apply_coord hsum i, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, directionalConvection_apply_coord hv i,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, spatialGrad_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul := partialDeriv_fun_mul (f := g) (g := fun y ↦ v y i) j hg
    (differentiableAt_coord_vec hv i)
  change u x j * partialDeriv j (fun y ↦ g y * v y i) x = _
  rw [hmul]
  ring

/-- Kinetic-energy identity for directional convection:
`⟪v, (u · ∇) v⟫ = ⟪u, ∇((1 / 2) * ‖v‖²)⟫`. -/
theorem inner_directionalConvection_right
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    ⟪v x, directionalConvection u v x⟫_ℝ =
      ⟪u x, spatialGrad (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) x⟫_ℝ := by
  have hnorm_sq : (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin d, (v y i) ^ 2 := funext fun y ↦ by
    congr 1; rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hdv : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ v y i) x :=
    differentiableAt_coord_vec hv
  have hgrad_j : ∀ j : Fin d,
      partialDeriv j (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) x =
        ∑ i : Fin d, v x i * partialDeriv j (fun y ↦ v y i) x := fun j ↦ by
    have hsum0 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hdv i).hasFDerivAt.pow 2
    have hsum := hsum0.const_mul (1 / 2 : ℝ)
    have hfn : (fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin d, (v y i) ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * ((fun z ↦ ∑ i : Fin d, (v z i) ^ 2) y) := rfl
    rw [hnorm_sq, hfn, partialDeriv_apply, hsum.fderiv]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
      partialDeriv_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    norm_num; ring
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, directionalConvection_apply_coord hv,
    spatialGrad_apply, hgrad_j, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Gradient of an inner product along a vector field:
`⟪w, ∇⟪u, v⟫⟫ = ⟪(w · ∇) u, v⟫ + ⟪u, (w · ∇) v⟫`. -/
theorem directionalConvection_inner
    {u v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    ⟪w x, spatialGrad (fun y ↦ ⟪u y, v y⟫_ℝ) x⟫_ℝ =
      ⟪directionalConvection w u x, v x⟫_ℝ + ⟪u x, directionalConvection w v x⟫_ℝ := by
  have hdu : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ u y i) x := differentiableAt_coord_vec hu
  have hdv : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ v y i) x := differentiableAt_coord_vec hv
  have hinner : (fun y ↦ ⟪u y, v y⟫_ℝ) = fun y ↦ ∑ i : Fin d, u y i * v y i := funext fun y ↦ by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hgrad_j : ∀ j : Fin d,
      partialDeriv j (fun y ↦ ⟪u y, v y⟫_ℝ) x =
        ∑ i : Fin d, (partialDeriv j (fun y ↦ u y i) x * v x i +
          u x i * partialDeriv j (fun y ↦ v y i) x) := fun j ↦ by
    rw [hinner, partialDeriv_sum Finset.univ j fun i _ ↦ (hdu i).fun_mul (hdv i)]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_fun_mul j (hdu i) (hdv i)
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, spatialGrad_apply, hgrad_j,
    directionalConvection_apply_coord hu, directionalConvection_apply_coord hv,
    Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 1
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Advective-gradient Hessian identity** (core of Ertel's potential vorticity theorem):
`⟪w, ∇⟪u, ∇ ρ⟫⟫ = ⟪(w · ∇) u, ∇ ρ⟫ + ⟪w, (u · ∇)(∇ ρ)⟫`. -/
theorem inner_spatialGrad_inner_spatialGrad
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hρ : ContDiffAt ℝ 2 ρ x) :
    ⟪w x, spatialGrad (fun y ↦ ⟪u y, spatialGrad ρ y⟫_ℝ) x⟫_ℝ =
      ⟪directionalConvection w u x, spatialGrad ρ x⟫_ℝ +
        ⟪w x, directionalConvection u (spatialGrad ρ) x⟫_ℝ := by
  have hgrad_diff : DifferentiableAt ℝ (spatialGrad ρ) x :=
    differentiableAt_spatialGrad_of_contDiffAt hρ
  rw [directionalConvection_inner (w := w) hu hgrad_diff]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, directionalConvection_apply_coord hgrad_diff,
    spatialGrad_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_comm hρ j i]
  ring

/-- Gradient of the reciprocal of a nonvanishing scalar function:
`∇(ρ⁻¹) = -(ρ ^ 2)⁻¹ • ∇ ρ`. -/
theorem spatialGrad_inv {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ x) (hρ_ne : ρ x ≠ 0) :
    spatialGrad (fun y ↦ (ρ y)⁻¹) x = -((ρ x) ^ 2)⁻¹ • spatialGrad ρ x := by
  ext i
  have hinv := (hasFDerivAt_inv hρ_ne).comp x hρ.hasFDerivAt
  have hfderiv : fderiv ℝ (fun y ↦ (ρ y)⁻¹) x = fderiv ℝ ((fun z : ℝ ↦ z⁻¹) ∘ ρ) x := rfl
  rw [spatialGrad_apply, partialDeriv_apply, PiLp.smul_apply, smul_eq_mul, hfderiv, hinv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, spatialGrad_apply, partialDeriv_apply]
  ring

/-- Cross product simplification for baroclinic torque:
`∇(ρ⁻¹) × ∇ P = -((ρ ^ 2)⁻¹ • (∇ ρ × ∇ P))`. -/
theorem spatialGrad_inv_cross_spatialGrad {ρ P : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ : DifferentiableAt ℝ ρ x) (hρ_ne : ρ x ≠ 0) :
    crossVec3 (spatialGrad (fun y ↦ (ρ y)⁻¹) x) (spatialGrad P x) =
      -((ρ x) ^ 2)⁻¹ • crossVec3 (spatialGrad ρ x) (spatialGrad P x) := by
  rw [spatialGrad_inv hρ hρ_ne, crossVec3_smul_left, neg_smul]

end VectorIdentities3D

/-! ### Section 4: Periodic Advective Maximum Principle (Standard Lean Axioms) -/

section AdvectiveMaximumPrinciple

variable {d : ℕ}

private theorem nonneg_deriv_of_isMaxOn_Icc {g : ℝ → ℝ} {t' : ℝ}
    (ht' : 0 < t') {g' : ℝ} (hg : HasDerivAt g g' t')
    (hmax : ∀ s ∈ Set.Icc 0 t', g s ≤ g t') : 0 ≤ g' := by
  have htend : Tendsto (fun s ↦ (s - t')⁻¹ * (g s - g t')) (𝓝[<] t') (𝓝 g') :=
    hg.tendsto_slope.mono_left (nhdsWithin_mono _ fun y (hy : y < t') ↦ ne_of_lt hy)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT ht'] with s hs
  have h1 : s - t' < 0 := sub_neg.mpr hs.2
  have h2 : g s - g t' ≤ 0 := sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le⟩)
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr h1.le) h2

/-- **Periodic advective maximum principle (one-sided)**: if `q` is $C^1$ in space–time on
`Set.univ ×ˢ I` (`IsOpen I`, `Icc 0 t ⊆ I`), coordinate-$L$-periodic in space (`0 < L`) for
all `s ∈ Icc 0 t`, and solves $\partial_t q + \langle u, \nabla q \rangle = 0$ on
`Set.univ ×ˢ Icc 0 t`, then `q x t ≤ ⨆ y, q y 0` for all `x`. -/
theorem le_iSup_of_advection_zero {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) {I : Set ℝ}
    (hI : IsOpen I) (hTI : Set.Icc 0 t ⊆ I)
    {q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 1 (Function.uncurry q) (Set.univ ×ˢ I))
    (hq_per : ∀ s ∈ Set.Icc 0 t, IsCoordPeriodic L (fun x ↦ q x s))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc 0 t,
      deriv (fun τ ↦ q x τ) s + ⟪u x s, spatialGrad (fun y ↦ q y s) x⟫_ℝ = 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    q x₀ t ≤ ⨆ y, q y 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have hbdd0 : BddAbove (Set.range fun y ↦ q y 0) :=
    (hq_per 0 h0_mem).bddAbove_range hL (contDiffOn_spaceSlice hI hq_cd (hTI h0_mem)).continuous
  set M₀ := ⨆ y, q y 0
  have hε : ∀ ε > 0, q x₀ t ≤ M₀ + ε * t := by
    intro ε hε_pos
    let w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ q p.1 p.2 - ε * p.2
    have hw_cont : ContinuousOn w (periodicCube d L ×ˢ Set.Icc 0 t) := by
      refine (hq_cd.continuousOn.mono ?_).sub (continuous_const.mul continuous_snd).continuousOn
      exact fun ⟨_, s⟩ ⟨_, hs⟩ ↦ ⟨trivial, hTI hs⟩
    have hK_ne : (periodicCube d L ×ˢ Set.Icc 0 t).Nonempty :=
      ⟨(0, 0), zero_mem_periodicCube hL.le, h0_mem⟩
    have hK_cpt : IsCompact (periodicCube d L ×ˢ Set.Icc 0 t) :=
      (isCompact_periodicCube d L).prod isCompact_Icc
    obtain ⟨⟨xStar, tStar⟩, ⟨hxStar_cube, htStar_Icc⟩, hmax⟩ :=
      hK_cpt.exists_isMaxOn hK_ne hw_cont
    have hxStar_space : IsLocalMax (fun y ↦ q y tStar) xStar := by
      refine IsMaxOn.isLocalMax (s := Set.univ) (fun y _ ↦ ?_) Filter.univ_mem
      obtain ⟨y', hy'_cube, hy'_eq⟩ := (hq_per tStar htStar_Icc).exists_mem_periodicCube_eq hL y
      have hle : q y' tStar - ε * tStar ≤ q xStar tStar - ε * tStar :=
        hmax (⟨hy'_cube, htStar_Icc⟩ : (y', tStar) ∈ periodicCube d L ×ˢ Set.Icc 0 t)
      change q y tStar ≤ q xStar tStar
      rw [← hy'_eq]
      exact (sub_le_sub_iff_right (ε * tStar)).mp hle
    have hxStar_diff : DifferentiableAt ℝ (fun y ↦ q y tStar) xStar :=
      contDiffOn_differentiableAt_spaceSlice le_rfl hI hq_cd xStar (hTI htStar_Icc)
    have hgrad_zero : spatialGrad (fun y ↦ q y tStar) xStar = 0 := by
      ext i
      rw [spatialGrad_apply, partialDeriv_apply, hxStar_space.fderiv_eq_zero]
      simp
    rcases eq_or_lt_of_le htStar_Icc.1 with ht0 | ht_pos
    · have ht0' : (0 : ℝ) = tStar := ht0
      obtain ⟨x', hx'_cube, hx'_eq⟩ :=
        (hq_per t ⟨ht, le_rfl⟩).exists_mem_periodicCube_eq hL x₀
      have hle : q x' t - ε * t ≤ q xStar tStar - ε * tStar :=
        hmax (⟨hx'_cube, ⟨ht, le_rfl⟩⟩ : (x', t) ∈ periodicCube d L ×ˢ Set.Icc 0 t)
      rw [← ht0', mul_zero, sub_zero] at hle
      have hM : q xStar 0 ≤ M₀ := le_ciSup hbdd0 xStar
      linarith [hx'_eq]
    · have htStar_deriv : HasDerivAt (fun s ↦ q xStar s) (deriv (fun τ ↦ q xStar τ) tStar)
          tStar :=
        contDiffOn_hasDerivAt_timeSlice le_rfl hI hq_cd xStar (hTI htStar_Icc)
      have hw_deriv : HasDerivAt (fun s ↦ q xStar s - ε * s)
          (deriv (fun τ ↦ q xStar τ) tStar - ε) tStar := by
        simpa only [mul_one, id_eq] using
          htStar_deriv.fun_sub ((hasDerivAt_id tStar).const_mul ε)
      have hmax_t : ∀ s ∈ Set.Icc 0 tStar, q xStar s - ε * s ≤ q xStar tStar - ε * tStar :=
        fun s hs ↦ hmax (⟨hxStar_cube, ⟨hs.1, hs.2.trans htStar_Icc.2⟩⟩ :
          (xStar, s) ∈ periodicCube d L ×ˢ Set.Icc 0 t)
      have hge_eps : 0 ≤ deriv (fun τ ↦ q xStar τ) tStar - ε :=
        nonneg_deriv_of_isMaxOn_Icc ht_pos hw_deriv hmax_t
      have hpde_pt := hpde xStar tStar htStar_Icc
      rw [hgrad_zero, inner_zero_right, add_zero] at hpde_pt
      linarith
  exact le_of_forall_pos_le_add fun δ hδ ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · linarith [hε 1 one_pos]
    · have h1 := hε (δ / t) (div_pos hδ ht_pos)
      rwa [div_mul_cancel₀ δ ht_pos.ne'] at h1

/-- **Periodic advective maximum principle (pointwise absolute value)**:
`|q x t| ≤ ⨆ y, |q y 0|` for smooth periodic solutions of
$\partial_t q + \langle u, \nabla q \rangle = 0$. -/
theorem abs_le_iSup_abs_of_advection_zero {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) {I : Set ℝ}
    (hI : IsOpen I) (hTI : Set.Icc 0 t ⊆ I)
    {q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 1 (Function.uncurry q) (Set.univ ×ˢ I))
    (hq_per : ∀ s ∈ Set.Icc 0 t, IsCoordPeriodic L (fun x ↦ q x s))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc 0 t,
      deriv (fun τ ↦ q x τ) s + ⟪u x s, spatialGrad (fun y ↦ q y s) x⟫_ℝ = 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    |q x₀ t| ≤ ⨆ y, |q y 0| := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have hcont0 : Continuous (fun y ↦ q y 0) :=
    (contDiffOn_spaceSlice hI hq_cd (hTI h0_mem)).continuous
  have hbdd_abs : BddAbove (Set.range fun y ↦ |q y 0|) :=
    (hq_per 0 h0_mem).bddAbove_range_abs hL hcont0
  have hpos := le_iSup_of_advection_zero hL ht hI hTI hq_cd hq_per hpde x₀
  have hpos_le_abs : (⨆ y, q y 0) ≤ ⨆ y, |q y 0| :=
    ciSup_mono hbdd_abs fun y ↦ le_abs_self (q y 0)
  have hneg_cd : ContDiffOn ℝ 1 (Function.uncurry fun x s ↦ -q x s) (Set.univ ×ˢ I) :=
    hq_cd.neg
  have hneg_per : ∀ s ∈ Set.Icc 0 t, IsCoordPeriodic L (fun x ↦ -q x s) :=
    fun s hs ↦ (hq_per s hs).neg
  have hneg_pde : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc 0 t,
      deriv (fun τ ↦ -q x τ) s + ⟪u x s, spatialGrad (fun y ↦ -q y s) x⟫_ℝ = 0 := by
    intro x s hs
    have hgrad_neg : spatialGrad (fun y ↦ -q y s) x = -spatialGrad (fun y ↦ q y s) x := by
      ext i; simp [spatialGrad_apply, partialDeriv_neg]
    have hd_neg : deriv (fun τ ↦ -q x τ) s = -deriv (fun τ ↦ q x τ) s := by simp
    rw [hd_neg, hgrad_neg, inner_neg_right]
    linarith [hpde x s hs]
  have hneg := le_iSup_of_advection_zero hL ht hI hTI hneg_cd hneg_per hneg_pde x₀
  have hneg_le_abs : (⨆ y, -q y 0) ≤ ⨆ y, |q y 0| :=
    ciSup_mono hbdd_abs fun y ↦ neg_le_abs (q y 0)
  exact abs_le.mpr ⟨by linarith, hpos.trans hpos_le_abs⟩

/-- **Periodic advective maximum principle ($L^\infty$ form)**:
`⨆ x, |q x t| ≤ ⨆ x, |q x 0|` for smooth periodic solutions of
$\partial_t q + \langle u, \nabla q \rangle = 0$. -/
theorem iSup_abs_le_init_of_advection_zero {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) {I : Set ℝ}
    (hI : IsOpen I) (hTI : Set.Icc 0 t ⊆ I)
    {q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 1 (Function.uncurry q) (Set.univ ×ˢ I))
    (hq_per : ∀ s ∈ Set.Icc 0 t, IsCoordPeriodic L (fun x ↦ q x s))
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc 0 t,
      deriv (fun τ ↦ q x τ) s + ⟪u x s, spatialGrad (fun y ↦ q y s) x⟫_ℝ = 0) :
    (⨆ x, |q x t|) ≤ ⨆ x, |q x 0| :=
  ciSup_le fun x ↦ abs_le_iSup_abs_of_advection_zero hL ht hI hTI hq_cd hq_per hpde x

/-- Traveling wave `(x, t) ↦ sin(x₀ - t)` advected by the unit first coordinate velocity. -/
def advectionSinTravel (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.sin (x 0 - t)

theorem advectionSinTravel_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    advectionSinTravel x t = Real.sin (x 0 - t) := rfl

@[simp, grind =]
theorem advectionSinTravel_apply (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    advectionSinTravel x t = Real.sin (x 0 - t) := rfl

/-- Concrete positive witness for the periodic advective maximum principle: `advectionSinTravel`
satisfies `⨆ x, |advectionSinTravel x t| ≤ ⨆ x, |advectionSinTravel x 0|` for `0 ≤ t`. -/
theorem iSup_abs_advectionSinTravel_le {t : ℝ} (ht : 0 ≤ t) :
    (⨆ x, |advectionSinTravel x t|) ≤ ⨆ x, |advectionSinTravel x 0| := by
  have hcd : ContDiff ℝ 1 (Function.uncurry advectionSinTravel) :=
    Real.contDiff_sin.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      contDiff_fst).sub contDiff_snd)
  have hper : ∀ s ∈ Set.Icc 0 t, IsCoordPeriodic (2 * Real.pi) (fun x ↦ advectionSinTravel x s) :=
    fun s _ i x ↦ by
      by_cases hi : i = 0
      · subst hi
        simp only [advectionSinTravel, PiLp.add_apply, PiLp.single_apply, ite_true]
        rw [add_sub_right_comm, Real.sin_add_two_pi]
      · simp [advectionSinTravel, hi]
  have hpde : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ s ∈ Set.Icc 0 t,
      deriv (fun τ ↦ advectionSinTravel x τ) s +
        ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
          spatialGrad (fun y ↦ advectionSinTravel y s) x⟫_ℝ = 0 := by
    intro x s _
    have hdt : deriv (fun τ ↦ advectionSinTravel x τ) s = -Real.cos (x 0 - s) := by
      have hlin := (hasDerivAt_id s).const_sub (x 0)
      have hsin := (Real.hasDerivAt_sin (x 0 - s)).comp s hlin
      have hfn : deriv (fun τ ↦ advectionSinTravel x τ) s =
          deriv (Real.sin ∘ HSub.hSub (x 0)) s := rfl
      rw [hfn, hsin.deriv]
      ring
    have hdx0 : partialDeriv 0 (fun y ↦ advectionSinTravel y s) x = Real.cos (x 0 - s) := by
      have hproj :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).sub_const s
      have hsin := (Real.hasDerivAt_sin (x 0 - s)).comp_hasFDerivAt x hproj
      have hfn : partialDeriv 0 (fun y ↦ advectionSinTravel y s) x =
          partialDeriv 0 (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) y - s) x := rfl
      rw [hfn, partialDeriv_apply, hsin.fderiv]
      simp [EuclideanSpace.proj]
    rw [hdt, EuclideanSpace.inner_single_left]
    simp only [conj_trivial, one_mul, spatialGrad_apply, hdx0]
    ring
  exact iSup_abs_le_init_of_advection_zero (by positivity) ht isOpen_univ (subset_univ _)
    hcd.contDiffOn hper hpde

end AdvectiveMaximumPrinciple

end PDE
