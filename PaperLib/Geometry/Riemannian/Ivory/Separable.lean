/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed-Partial and Log-Ratio Separability on Open Convex Domains

This module characterizes additive separability of real-valued `C²` functions on open convex
subsets `O ⊆ TauCeti.CoordinateSpace n` via the vanishing of off-diagonal second coordinate
derivatives `TauCeti.coordinateDeriv [i, j] g = 0` (`i ≠ j`), together with 2D rectangular
specializations, bridges to `partialFst` and `partialSnd` on `ℝ × ℝ`, and multiplicative
log-ratio separability for positive `C²` functions, all formalized under standard Lean axioms.

## Main declarations

* `PaperLib.DifferentialGeometry.coordProj`, `PaperLib.DifferentialGeometry.coordProj_def`,
  `PaperLib.DifferentialGeometry.coordProj_apply`,
  `PaperLib.DifferentialGeometry.mem_coordProj_image_of_mem`,
  `PaperLib.DifferentialGeometry.isOpenMap_coordProj`,
  `PaperLib.DifferentialGeometry.IsOpen.coordProj_image`,
  `PaperLib.DifferentialGeometry.Convex.coordProj_image`: continuous linear coordinate
  projections `TauCeti.CoordinateSpace n →L[ℝ] ℝ` and openness/convexity of projected
  coordinate intervals `coordProj i '' O`.
* `PaperLib.DifferentialGeometry.ContDiffOn.coordinateDeriv_of_le`,
  `PaperLib.DifferentialGeometry.ContDiffAt.coordinateDeriv_pair_comm`,
  `PaperLib.DifferentialGeometry.ContDiffOn.coordinateDeriv_pair_comm`: local `ContDiffOn`
  regularity and Schwarz symmetry of `TauCeti.coordinateDeriv` on open subsets of
  `TauCeti.CoordinateSpace n`.
* `PaperLib.DifferentialGeometry.coordinateDeriv_eq_of_coord_eq_of_forall_ne`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_eq_of_coord_eq`: fiber constancy of
  `coordinateDeriv [i] g` along `i`-slices `u i = v i` of an open convex set.
* `PaperLib.DifferentialGeometry.ContDiffOn.exists_const_add_sum_of_coordinateDeriv_eq_zero`,
  `PaperLib.DifferentialGeometry.ContDiffOn.exists_sum_of_coordinateDeriv_eq_zero`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_sum_eq_zero`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_finset_sum_eq_zero`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_eq_zero_iff_exists_const_add_sum`:
  general-dimension (`n : ℕ`, including `n = 0`, and `[NeZero n]`) equivalence between
  vanishing mixed coordinate derivatives and additive decomposition `g u = C + ∑ i, U i (u i)`
  with `U i` `C²` on `coordProj i '' O`.
* `PaperLib.DifferentialGeometry.coordPlaneEquiv`,
  `PaperLib.DifferentialGeometry.coordPlaneEquiv_def`,
  `PaperLib.DifferentialGeometry.coordPlaneEquiv_apply`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_zero_comp_coordPlaneEquiv`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_one_comp_coordPlaneEquiv`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_zero_one_comp_coordPlaneEquiv`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_one_zero_comp_coordPlaneEquiv`,
  `PaperLib.DifferentialGeometry.partialFst_comp_coordPlaneEquiv_symm`,
  `PaperLib.DifferentialGeometry.partialSnd_comp_coordPlaneEquiv_symm`,
  `PaperLib.DifferentialGeometry.partialFst_partialSnd_comp_coordPlaneEquiv_symm`: continuous
  linear equivalence `TauCeti.CoordinateSpace 2 ≃L[ℝ] ℝ × ℝ` and first/second
  partial-derivative bridges to `partialFst` and `partialSnd`.
* `PaperLib.DifferentialGeometry.exists_add_sep_of_coordinateDeriv_eq_zero_rect`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_add_sep_eq_zero_rect`,
  `PaperLib.DifferentialGeometry.exists_add_sep_of_partialFst_partialSnd_eq_zero_rect`:
  2D open-rectangle additive separability `g p = U (p 0) + V (p 1)`.
* `PaperLib.DifferentialGeometry.exists_div_sep_of_coordinateDeriv_log_eq_zero`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_log_div_sep_eq_zero`,
  `PaperLib.DifferentialGeometry.exists_div_sep_of_partialFst_partialSnd_log_eq_zero`:
  multiplicative log-ratio separability `E p / G p = α (p 0) / β (p 1)` for positive `C²`
  functions on 2D open rectangles.
* `PaperLib.DifferentialGeometry.coordinateDeriv_sq_add_sin_eq_zero`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_log_sq_sin_ratio_eq_zero`,
  `PaperLib.DifferentialGeometry.coordinateDeriv_mul_coords_eq_one`,
  `PaperLib.DifferentialGeometry.not_exists_add_sep_mul_on_unitSquare`,
  `PaperLib.DifferentialGeometry.not_exists_const_add_sum_of_nonconvex_puncturedAntidiag`:
  positive benchmark witnesses (`u ^ 2 + sin v` and `(1 + u ^ 2) / (2 + sin v)`) and
  sharpness counterexamples (`u * v` on `(-1, 1)²` and non-convexity obstruction on the
  punctured antidiagonal square).

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser Boston, 1992
  (ISBN `9780817634902`, DOI: `10.1007/978-1-4757-2201-7`).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2012 (DOI: `10.1007/978-1-4419-9982-5`).
* P. Stäckel, *Ueber die Bewegung eines Punktes in einer n-fachen Mannigfaltigkeit*, Math. Ann.
  **42** (1893), no. 4, 537–563 (DOI: `10.1007/bf01447379`).
* L. P. Eisenhart, *Separable Systems of Stackel*, Ann. of Math. **35** (1934), no. 2, 284
  (DOI: `10.2307/1968433`).
* S. Benenti, *Intrinsic characterization of the variable separation in the Hamilton–Jacobi
  equation*, J. Math. Phys. **38** (1997), no. 12, 6578–6602 (DOI: `10.1063/1.532226`).
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

namespace PaperLib.DifferentialGeometry

/-! ### 1. Coordinate Projections and Open Convex Coordinate Images -/

section CoordProj

/-- Continuous linear projection onto the `i`-th coordinate of `TauCeti.CoordinateSpace n`. -/
@[expose]
noncomputable def coordProj {n : ℕ} (i : Fin n) : CoordinateSpace n →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- Definitional unfolding of `PaperLib.DifferentialGeometry.coordProj` as
`EuclideanSpace.proj`. -/
theorem coordProj_def {n : ℕ} (i : Fin n) :
    coordProj i = (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ) := rfl

@[simp, grind =]
theorem coordProj_apply {n : ℕ} (i : Fin n) (u : CoordinateSpace n) :
    coordProj i u = u i := rfl

/-- If `u ∈ O`, then its `i`-th coordinate `u i` belongs to `coordProj i '' O`. -/
theorem mem_coordProj_image_of_mem {n : ℕ} {O : Set (CoordinateSpace n)} {u : CoordinateSpace n}
    (hu : u ∈ O) (i : Fin n) : u i ∈ coordProj i '' O :=
  ⟨u, hu, rfl⟩

/-- Every coordinate projection `coordProj i : CoordinateSpace n →L[ℝ] ℝ` is an open map. -/
theorem isOpenMap_coordProj {n : ℕ} (i : Fin n) : IsOpenMap (coordProj i) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  let φ : ℝ → CoordinateSpace n := fun s ↦ u + (s - u i) • EuclideanSpace.single i 1
  have hφ_cont : Continuous φ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hφ_base : φ (u i) ∈ U := by simpa [φ] using hu
  filter_upwards [hφ_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hφ_base)] with s hs
  refine ⟨φ s, hs, ?_⟩
  simp [φ]

/-- The image of an open set `O ⊆ CoordinateSpace n` under `coordProj i` is open in `ℝ`. -/
theorem IsOpen.coordProj_image {n : ℕ} {O : Set (CoordinateSpace n)} (hO : IsOpen O)
    (i : Fin n) : IsOpen (coordProj i '' O) :=
  isOpenMap_coordProj i O hO

/-- The image of a convex set `O ⊆ CoordinateSpace n` under `coordProj i` is convex in `ℝ`. -/
theorem Convex.coordProj_image {n : ℕ} {O : Set (CoordinateSpace n)} (hO : Convex ℝ O)
    (i : Fin n) : Convex ℝ (coordProj i '' O) :=
  hO.linear_image (coordProj i).toLinearMap

end CoordProj

/-! ### 2. Local `ContDiffOn` Regularity, Schwarz Symmetry, and Slice Constancy -/

section FiberConstancy

/-- Differentiating a `C^N` map on an open subset `O ⊆ CoordinateSpace n` along a coordinate word
`α` yields a `C^m` map on `O` whenever `m + α.length ≤ N`. -/
theorem ContDiffOn.coordinateDeriv_of_le {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {N m : WithTop ℕ∞}
    {O : Set (CoordinateSpace n)} {f : CoordinateSpace n → A}
    (hf : ContDiffOn ℝ N f O) (hO : IsOpen O) (α : List (Fin n)) (hm : m + α.length ≤ N) :
    ContDiffOn ℝ m (coordinateDeriv α f) O := by
  rw [coordinateDeriv_eq_iteratedFDerivAlong]
  exact hf.iteratedFDerivAlong hO _ (by simpa using hm)

/-- Local Schwarz symmetry for `coordinateDeriv`: if `f : CoordinateSpace n → A` is `C²` at `x`,
then `coordinateDeriv [j, l] f x = coordinateDeriv [l, j] f x`. -/
theorem ContDiffAt.coordinateDeriv_pair_comm {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {f : CoordinateSpace n → A}
    {x : CoordinateSpace n} (hf : ContDiffAt ℝ 2 f x) (j l : Fin n) :
    coordinateDeriv [j, l] f x = coordinateDeriv [l, j] f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hstep (a b : Fin n) : coordinateDeriv [a, b] f x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    have hb : coordinateDeriv [b] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1) :=
      funext fun y ↦ by rw [coordinateDeriv_cons, coordinateDeriv_nil]
    rw [coordinateDeriv_cons, hb, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hstep, hstep]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-- Local Schwarz symmetry on an open set `O`: for `f : CoordinateSpace n → A` of class `C²` on `O`
and `x ∈ O`, `coordinateDeriv [j, l] f x = coordinateDeriv [l, j] f x`. -/
theorem ContDiffOn.coordinateDeriv_pair_comm {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {O : Set (CoordinateSpace n)}
    {f : CoordinateSpace n → A} (hf : ContDiffOn ℝ 2 f O) (hO : IsOpen O)
    (j l : Fin n) {x : CoordinateSpace n} (hx : x ∈ O) :
    coordinateDeriv [j, l] f x = coordinateDeriv [l, j] f x :=
  ContDiffAt.coordinateDeriv_pair_comm (hf.contDiffAt (hO.mem_nhds hx)) j l

/-- Helper: a real-valued function on `ℝ` with zero derivative at every point of `[0, 1]` takes
equal values at `0` and `1`. -/
private lemma eq_of_hasDerivAt_zero_on_Icc {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t) : φ 0 = φ 1 := by
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦
    (hφ t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Set.Ioo 0 1) := fun t ht ↦
    (hφ t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ zero_lt_one hcont hdiff
  have hc0 : deriv φ c = 0 := (hφ c (Set.Ioo_subset_Icc_self hc)).deriv
  rw [hc0, sub_zero, div_one] at hslope
  linarith

/-- Single-index fiber constancy along `i`-slices: if `O ⊆ CoordinateSpace n` is open and convex,
`g` is `C²` on `O`, and `coordinateDeriv [i, j] g = 0` on `O` for every `j ≠ i`, then
`coordinateDeriv [i] g u = coordinateDeriv [i] g v` whenever `u, v ∈ O` satisfy `u i = v i`. -/
theorem coordinateDeriv_eq_of_coord_eq_of_forall_ne {n : ℕ} {O : Set (CoordinateSpace n)}
    (hO : IsOpen O) (hOc : Convex ℝ O) {g : CoordinateSpace n → ℝ} (hg : ContDiffOn ℝ 2 g O)
    {i : Fin n} (hmixed : ∀ j : Fin n, i ≠ j → ∀ w ∈ O, coordinateDeriv [i, j] g w = 0)
    {u v : CoordinateSpace n} (hu : u ∈ O) (hv : v ∈ O) (huv : u i = v i) :
    coordinateDeriv [i] g u = coordinateDeriv [i] g v := by
  let γ : ℝ → CoordinateSpace n := AffineMap.lineMap u v
  have hgi_cd : ContDiffOn ℝ 1 (coordinateDeriv [i] g) O :=
    ContDiffOn.coordinateDeriv_of_le hg hO [i] (by norm_num)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ coordinateDeriv [i] g (γ s)) 0 t := by
    intro t ht
    have hγt : γ t ∈ O := hOc.segment_subset hu hv (lineMap_mem_segment ℝ u v ht)
    have hd : DifferentiableAt ℝ (coordinateDeriv [i] g) (γ t) :=
      (hgi_cd.contDiffAt (hO.mem_nhds hγt)).differentiableAt one_ne_zero
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    have hzero : fderiv ℝ (coordinateDeriv [i] g) (γ t) (v - u) = 0 := by
      rw [(fderiv ℝ (coordinateDeriv [i] g) (γ t)).apply_eq_sum_single (v - u)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PiLp.sub_apply, ← coordinateDeriv_cons j [i] g (γ t), smul_eq_mul]
      by_cases hji : j = i
      · subst hji
        simp [huv]
      · rw [ContDiffOn.coordinateDeriv_pair_comm hg hO j i hγt,
          hmixed j (Ne.symm hji) (γ t) hγt, mul_zero]
    rwa [hzero] at hcomp
  simpa [γ] using eq_of_hasDerivAt_zero_on_Icc hderiv

/-- Fiber constancy along `i`-slices: if `O ⊆ CoordinateSpace n` is open and convex, `g` is `C²`
on `O`, and all off-diagonal mixed partials `coordinateDeriv [i, j] g` (`i ≠ j`) vanish on `O`,
then `coordinateDeriv [i] g u = coordinateDeriv [i] g v` for all `u, v ∈ O` with `u i = v i`. -/
theorem coordinateDeriv_eq_of_coord_eq {n : ℕ} {O : Set (CoordinateSpace n)}
    (hO : IsOpen O) (hOc : Convex ℝ O) {g : CoordinateSpace n → ℝ} (hg : ContDiffOn ℝ 2 g O)
    (hmixed : ∀ i j : Fin n, i ≠ j → ∀ w ∈ O, coordinateDeriv [i, j] g w = 0)
    {i : Fin n} {u v : CoordinateSpace n} (hu : u ∈ O) (hv : v ∈ O) (huv : u i = v i) :
    coordinateDeriv [i] g u = coordinateDeriv [i] g v :=
  coordinateDeriv_eq_of_coord_eq_of_forall_ne hO hOc hg (hmixed i) hu hv huv

end FiberConstancy

/-! ### 3. General-Dimension Mixed-Partial Separability -/

section GeneralSeparability

/-- Helper: Fundamental Theorem of Calculus on an open convex subset `I ⊆ ℝ` anchored at `a ∈ I`. -/
private lemma hasDerivAt_intervalIntegral_on_convex {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    HasDerivAt (fun t ↦ ∫ s in a..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hIc.ordConnected.uIcc_subset ha hx)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hI x hx)
    (hf.continuousAt (hI.mem_nhds hx))

/-- **Multivariable mixed-partial separability** on open convex domains (`n : ℕ`, including
`n = 0`): if `O ⊆ CoordinateSpace n` is open and convex, `g : CoordinateSpace n → ℝ` is `C²` on
`O`, and `coordinateDeriv [i, j] g u = 0` for all `i ≠ j` and `u ∈ O`, then there exist `C : ℝ`
and `C²` single-variable profiles `U i` on `coordProj i '' O` such that
`g u = C + ∑ i, U i (u i)` for every `u ∈ O`. -/
theorem ContDiffOn.exists_const_add_sum_of_coordinateDeriv_eq_zero {n : ℕ}
    {O : Set (CoordinateSpace n)} {g : CoordinateSpace n → ℝ} (hg : ContDiffOn ℝ 2 g O)
    (hO : IsOpen O) (hOc : Convex ℝ O)
    (hmixed : ∀ i j : Fin n, i ≠ j → ∀ u ∈ O, coordinateDeriv [i, j] g u = 0) :
    ∃ (C : ℝ) (U : Fin n → ℝ → ℝ),
      (∀ i, ContDiffOn ℝ 2 (U i) (coordProj i '' O)) ∧
      ∀ u ∈ O, g u = C + ∑ i : Fin n, U i (u i) := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, fun _ _ ↦ 0, fun _ ↦ contDiffOn_const, fun _ hu ↦ False.elim hu⟩
  let f : Fin n → ℝ → ℝ := fun i x ↦
    if hx : x ∈ coordProj i '' O then coordinateDeriv [i] g hx.choose else 0
  have hf_eval (i : Fin n) {w : CoordinateSpace n} (hw : w ∈ O) :
      f i (w i) = coordinateDeriv [i] g w := by
    have hmem : w i ∈ coordProj i '' O := mem_coordProj_image_of_mem hw i
    simp only [f, hmem, ↓reduceDIte]
    exact coordinateDeriv_eq_of_coord_eq hO hOc hg hmixed hmem.choose_spec.1 hw hmem.choose_spec.2
  have hf_cd (i : Fin n) : ContDiffOn ℝ 1 (f i) (coordProj i '' O) := by
    rintro _ ⟨w₀, hw₀, rfl⟩
    let σ : ℝ → CoordinateSpace n := fun x ↦ w₀ + (x - w₀ i) • EuclideanSpace.single i 1
    have hσ_cd : ContDiff ℝ 1 σ :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
    have hσ_mem : σ (w₀ i) ∈ O := by simpa [σ] using hw₀
    have hgi_cd : ContDiffOn ℝ 1 (coordinateDeriv [i] g) O :=
      ContDiffOn.coordinateDeriv_of_le hg hO [i] (by norm_num)
    have hcomp : ContDiffAt ℝ 1 (fun x ↦ coordinateDeriv [i] g (σ x)) (w₀ i) :=
      (hgi_cd.contDiffAt (hO.mem_nhds hσ_mem)).comp (w₀ i) hσ_cd.contDiffAt
    have hev : f i =ᶠ[𝓝 (w₀ i)] fun x ↦ coordinateDeriv [i] g (σ x) := by
      filter_upwards [hσ_cd.continuous.continuousAt.preimage_mem_nhds
        (hO.mem_nhds hσ_mem)] with x hx
      have hcoord : σ x i = x := by simp [σ]
      simpa [hcoord] using hf_eval i hx
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  let U : Fin n → ℝ → ℝ := fun i x ↦ ∫ s in (u₀ i)..x, f i s
  have hU_deriv (i : Fin n) {x : ℝ} (hx : x ∈ coordProj i '' O) :
      HasDerivAt (U i) (f i x) x :=
    hasDerivAt_intervalIntegral_on_convex (IsOpen.coordProj_image hO i)
      (Convex.coordProj_image hOc i) (mem_coordProj_image_of_mem hu₀ i) hx
      (hf_cd i).continuousOn
  have hU_cd (i : Fin n) : ContDiffOn ℝ 2 (U i) (coordProj i '' O) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (IsOpen.coordProj_image hO i)]
    refine ⟨fun x hx ↦ (hU_deriv i hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (hf_cd i).congr fun x hx ↦ (hU_deriv i hx).deriv
  refine ⟨g u₀, U, hU_cd, fun u hu ↦ ?_⟩
  let H : CoordinateSpace n → ℝ := fun w ↦ g w - (g u₀ + ∑ i : Fin n, U i (w i))
  have hH_fderiv {w : CoordinateSpace n} (hw : w ∈ O) :
      HasFDerivAt H (0 : CoordinateSpace n →L[ℝ] ℝ) w := by
    have hg_fd : HasFDerivAt g (fderiv ℝ g w) w :=
      ((hg.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hsum_fd : HasFDerivAt (fun z : CoordinateSpace n ↦ ∑ i : Fin n, U i (z i))
        (∑ i : Fin n, f i (w i) • coordProj i) w := by
      have hterm (i : Fin n) : HasFDerivAt (fun z : CoordinateSpace n ↦ U i (z i))
          (f i (w i) • coordProj i) w := by
        simpa [Function.comp_def] using
          (hU_deriv i (mem_coordProj_image_of_mem hw i)).comp_hasFDerivAt w
            (coordProj i).hasFDerivAt
      exact HasFDerivAt.fun_sum fun i _ ↦ hterm i
    have hdiff := hg_fd.sub ((hasFDerivAt_const (g u₀) w).add hsum_fd)
    have hL : fderiv ℝ g w - (0 + ∑ i : Fin n, f i (w i) • coordProj i) = 0 := by
      ext d
      rw [sub_apply, add_apply, zero_apply, zero_add, sum_apply,
        (fderiv ℝ g w).apply_eq_sum_single d, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, coordProj_apply, hf_eval i hw, coordinateDeriv_cons,
        coordinateDeriv_nil, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [hL] at hdiff
    exact hdiff
  let γ : ℝ → CoordinateSpace n := AffineMap.lineMap u₀ u
  have hH_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ H (γ s)) 0 t := by
    intro t ht
    have hγt : γ t ∈ O := hOc.segment_subset hu₀ hu (lineMap_mem_segment ℝ u₀ u ht)
    simpa [Function.comp_def] using (hH_fderiv hγt).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have h01 : H u₀ = H u := by simpa [γ] using eq_of_hasDerivAt_zero_on_Icc hH_seg
  have hHu₀ : H u₀ = 0 := by simp [H, U]
  linarith [show H u = 0 from hHu₀ ▸ h01.symm]

/-- Positive-dimension (`[NeZero n]`) mixed-partial separability: absorbs the additive constant `C`
into `U 0`, yielding `g u = ∑ i, U i (u i)` with each `U i` of class `C²` on `coordProj i '' O`. -/
theorem ContDiffOn.exists_sum_of_coordinateDeriv_eq_zero {n : ℕ} [NeZero n]
    {O : Set (CoordinateSpace n)} {g : CoordinateSpace n → ℝ} (hg : ContDiffOn ℝ 2 g O)
    (hO : IsOpen O) (hOc : Convex ℝ O)
    (hmixed : ∀ i j : Fin n, i ≠ j → ∀ u ∈ O, coordinateDeriv [i, j] g u = 0) :
    ∃ U : Fin n → ℝ → ℝ,
      (∀ i, ContDiffOn ℝ 2 (U i) (coordProj i '' O)) ∧
      ∀ u ∈ O, g u = ∑ i : Fin n, U i (u i) := by
  obtain ⟨C, U, hU, hsum⟩ :=
    ContDiffOn.exists_const_add_sum_of_coordinateDeriv_eq_zero hg hO hOc hmixed
  refine ⟨fun i x ↦ if i = 0 then C + U 0 x else U i x, fun i ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi
      simpa using contDiffOn_const.add (hU 0)
    · simpa [hi] using hU i
  · rw [hsum u hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
    simp only [↓reduceIte, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ 0 := Finset.ne_of_mem_erase hi
    simp [hne]

/-- Helper: off-diagonal second coordinate derivative of a single-coordinate profile
`u ↦ V (u k)` vanishes on an open domain `O` where `V` is `C²` on `coordProj k '' O`. -/
private lemma coordinateDeriv_single_profile_eq_zero {n : ℕ} {O : Set (CoordinateSpace n)}
    (hO : IsOpen O) {k i j : Fin n} (hij : i ≠ j) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V (coordProj k '' O)) {u : CoordinateSpace n} (hu : u ∈ O) :
    coordinateDeriv [i, j] (fun w : CoordinateSpace n ↦ V (w k)) u = 0 := by
  have hfirst : ∀ w ∈ O, coordinateDeriv [j] (fun z : CoordinateSpace n ↦ V (z k)) w =
      if j = k then deriv V (w k) else 0 := by
    intro w hw
    have hw_k : w k ∈ coordProj k '' O := mem_coordProj_image_of_mem hw k
    have hdV : HasDerivAt V (deriv V (w k)) (w k) :=
      ((hV.contDiffAt ((IsOpen.coordProj_image hO k).mem_nhds hw_k)).differentiableAt
        (by norm_num)).hasDerivAt
    have hfd : HasFDerivAt (fun z : CoordinateSpace n ↦ V (z k))
        (deriv V (w k) • coordProj k) w := by
      simpa [Function.comp_def] using hdV.comp_hasFDerivAt w (coordProj k).hasFDerivAt
    rw [coordinateDeriv_cons, coordinateDeriv_nil, hfd.fderiv]
    simp [PiLp.single_apply, eq_comm]
  have hev : coordinateDeriv [j] (fun z : CoordinateSpace n ↦ V (z k)) =ᶠ[𝓝 u]
      fun w : CoordinateSpace n ↦ if j = k then deriv V (w k) else 0 := by
    filter_upwards [hO.mem_nhds hu] with w hw
    exact hfirst w hw
  rw [coordinateDeriv_cons, hev.fderiv_eq]
  by_cases hjk : j = k
  · subst hjk
    have hik : i ≠ j := hij
    have hdV_cd : ContDiffOn ℝ 1 (deriv V) (coordProj j '' O) :=
      hV.deriv_of_isOpen (IsOpen.coordProj_image hO j) (by norm_num)
    have hu_j : u j ∈ coordProj j '' O := mem_coordProj_image_of_mem hu j
    have hd2 : HasDerivAt (deriv V) (deriv (deriv V) (u j)) (u j) :=
      ((hdV_cd.contDiffAt ((IsOpen.coordProj_image hO j).mem_nhds hu_j)).differentiableAt
        one_ne_zero).hasDerivAt
    have hfd2 : HasFDerivAt (fun w : CoordinateSpace n ↦ deriv V (w j))
        (deriv (deriv V) (u j) • coordProj j) u := by
      simpa [Function.comp_def] using hd2.comp_hasFDerivAt u (coordProj j).hasFDerivAt
    simp [hfd2.fderiv, hik.symm]
  · simp [hjk]

/-- Converse to
`PaperLib.DifferentialGeometry.ContDiffOn.exists_const_add_sum_of_coordinateDeriv_eq_zero`: if `O`
is open and each `U k : ℝ → ℝ` is `C²` on `coordProj k '' O`, then every off-diagonal mixed partial
`coordinateDeriv [i, j]` (`i ≠ j`) of `u ↦ C + ∑ k, U k (u k)` vanishes on `O`. -/
theorem coordinateDeriv_sum_eq_zero {n : ℕ} {O : Set (CoordinateSpace n)} (hO : IsOpen O)
    (C : ℝ) {U : Fin n → ℝ → ℝ} (hU : ∀ k : Fin n, ContDiffOn ℝ 2 (U k) (coordProj k '' O))
    {i j : Fin n} (hij : i ≠ j) {u : CoordinateSpace n} (hu : u ∈ O) :
    coordinateDeriv [i, j] (fun w : CoordinateSpace n ↦ C + ∑ k : Fin n, U k (w k)) u = 0 := by
  let g : Fin n → CoordinateSpace n → ℝ := fun k w ↦ U k (w k)
  have hg_cd (k : Fin n) : ContDiffOn ℝ 2 (g k) O :=
    (hU k).comp (coordProj k).contDiff.contDiffOn (Set.mapsTo_image _ _)
  have hsum_step : ∀ s : Finset (Fin n),
      coordinateDeriv [i, j] (∑ k ∈ s, g k) u =
        ∑ k ∈ s, coordinateDeriv [i, j] (g k) u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hs_cd : ContDiffOn ℝ 2 (∑ k ∈ s, g k) O := by
        rw [Finset.sum_fn]
        exact ContDiffOn.sum fun k _ ↦ hg_cd k
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coordinateDeriv_eq_iteratedFDerivAlong,
        iteratedFDerivAlong_add_apply_of_isOpen (hg_cd a) hs_cd hO _ (by simp) hu,
        ← coordinateDeriv_eq_iteratedFDerivAlong, ← coordinateDeriv_eq_iteratedFDerivAlong, ih]
  have hsum_all_cd : ContDiffOn ℝ 2 (∑ k : Fin n, g k) O := by
    rw [Finset.sum_fn]
    exact ContDiffOn.sum fun k _ ↦ hg_cd k
  have hfun : (fun w : CoordinateSpace n ↦ C + ∑ k : Fin n, U k (w k)) =
      (fun _ : CoordinateSpace n ↦ C) + ∑ k : Fin n, g k := by
    ext w
    simp [g]
  rw [hfun, coordinateDeriv_eq_iteratedFDerivAlong,
    iteratedFDerivAlong_add_apply_of_isOpen contDiffOn_const hsum_all_cd hO _ (by simp) hu,
    ← coordinateDeriv_eq_iteratedFDerivAlong, ← coordinateDeriv_eq_iteratedFDerivAlong,
    coordinateDeriv_const C (by simp), Pi.zero_apply, zero_add, hsum_step]
  exact Finset.sum_eq_zero fun k _ ↦
    coordinateDeriv_single_profile_eq_zero hO hij (hU k) hu

/-- Pure-sum specialization (`C = 0`) of
`PaperLib.DifferentialGeometry.coordinateDeriv_sum_eq_zero`. -/
theorem coordinateDeriv_finset_sum_eq_zero {n : ℕ} {O : Set (CoordinateSpace n)} (hO : IsOpen O)
    {U : Fin n → ℝ → ℝ} (hU : ∀ k : Fin n, ContDiffOn ℝ 2 (U k) (coordProj k '' O))
    {i j : Fin n} (hij : i ≠ j) {u : CoordinateSpace n} (hu : u ∈ O) :
    coordinateDeriv [i, j] (fun w : CoordinateSpace n ↦ ∑ k : Fin n, U k (w k)) u = 0 := by
  simpa using coordinateDeriv_sum_eq_zero hO 0 hU hij hu

/-- Complete characterization of additive separability for `C²` functions on open convex subsets
`O ⊆ CoordinateSpace n`: all off-diagonal mixed partials vanish on `O` if and only if `g`
decomposes on `O` as `C + ∑ i, U i (u i)` for `C²` single-variable profiles `U i`. -/
theorem coordinateDeriv_eq_zero_iff_exists_const_add_sum {n : ℕ} {O : Set (CoordinateSpace n)}
    (hO : IsOpen O) (hOc : Convex ℝ O) {g : CoordinateSpace n → ℝ} (hg : ContDiffOn ℝ 2 g O) :
    (∀ i j : Fin n, i ≠ j → ∀ u ∈ O, coordinateDeriv [i, j] g u = 0) ↔
      ∃ (C : ℝ) (U : Fin n → ℝ → ℝ),
        (∀ i, ContDiffOn ℝ 2 (U i) (coordProj i '' O)) ∧
        ∀ u ∈ O, g u = C + ∑ i : Fin n, U i (u i) := by
  refine ⟨ContDiffOn.exists_const_add_sum_of_coordinateDeriv_eq_zero hg hO hOc, ?_⟩
  rintro ⟨C, U, hU, hgeq⟩ i j hij u hu
  have hev : g =ᶠ[𝓝 u] fun w : CoordinateSpace n ↦ C + ∑ k : Fin n, U k (w k) := by
    filter_upwards [hO.mem_nhds hu] with w hw
    exact hgeq w hw
  rw [(hev.coordinateDeriv [i, j]).eq_of_nhds]
  exact coordinateDeriv_sum_eq_zero hO C hU hij hu

end GeneralSeparability

/-! ### 4. Planar Equivalence, Bridges to `partialFst`/`partialSnd`, and 2D Rectangles -/

section PlanarRectangle

/-- Continuous linear equivalence identifying `TauCeti.CoordinateSpace 2` with `ℝ × ℝ` via
`p ↦ (p 0, p 1)`. -/
@[expose]
noncomputable def coordPlaneEquiv : CoordinateSpace 2 ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- Definitional unfolding of `PaperLib.DifferentialGeometry.coordPlaneEquiv`. -/
theorem coordPlaneEquiv_def :
    coordPlaneEquiv =
      (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) := rfl

@[simp, grind =]
theorem coordPlaneEquiv_apply (p : CoordinateSpace 2) :
    coordPlaneEquiv p = (p 0, p 1) := rfl

@[simp, grind =]
theorem coordPlaneEquiv_symm_apply_zero (q : ℝ × ℝ) :
    coordPlaneEquiv.symm q 0 = q.1 := rfl

@[simp, grind =]
theorem coordPlaneEquiv_symm_apply_one (q : ℝ × ℝ) :
    coordPlaneEquiv.symm q 1 = q.2 := rfl

theorem coordPlaneEquiv_single_zero (a : ℝ) :
    coordPlaneEquiv (EuclideanSpace.single 0 a) = (a, 0) := by
  ext <;> simp

theorem coordPlaneEquiv_single_one (b : ℝ) :
    coordPlaneEquiv (EuclideanSpace.single 1 b) = (0, b) := by
  ext <;> simp

@[simp, grind =]
theorem preimage_coordPlaneEquiv_prod (I J : Set ℝ) :
    coordPlaneEquiv ⁻¹' (I ×ˢ J) = {p : CoordinateSpace 2 | p 0 ∈ I ∧ p 1 ∈ J} := rfl

/-- First coordinate derivative `coordinateDeriv [0]` of `F ∘ coordPlaneEquiv` agrees with
`partialFst F` on any open planar domain `Ω ⊆ ℝ × ℝ` where `F` is `C¹`. -/
theorem coordinateDeriv_zero_comp_coordPlaneEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) {p : CoordinateSpace 2} (hp : coordPlaneEquiv p ∈ Ω) :
    coordinateDeriv [0] (F ∘ coordPlaneEquiv) p = partialFst F (coordPlaneEquiv p) := by
  have hd : HasFDerivAt F (fderiv ℝ F (coordPlaneEquiv p)) (coordPlaneEquiv p) :=
    ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hd.comp p coordPlaneEquiv.hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coordPlaneEquiv_single_zero,
    ← hF.partialFst_eq_fderiv hΩ le_rfl hp]

/-- Second coordinate derivative `coordinateDeriv [1]` of `F ∘ coordPlaneEquiv` agrees with
`partialSnd F` on any open planar domain `Ω ⊆ ℝ × ℝ` where `F` is `C¹`. -/
theorem coordinateDeriv_one_comp_coordPlaneEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) {p : CoordinateSpace 2} (hp : coordPlaneEquiv p ∈ Ω) :
    coordinateDeriv [1] (F ∘ coordPlaneEquiv) p = partialSnd F (coordPlaneEquiv p) := by
  have hd : HasFDerivAt F (fderiv ℝ F (coordPlaneEquiv p)) (coordPlaneEquiv p) :=
    ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hd.comp p coordPlaneEquiv.hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coordPlaneEquiv_single_one,
    ← hF.partialSnd_eq_fderiv hΩ le_rfl hp]

/-- Mixed coordinate derivative `coordinateDeriv [0, 1]` of `F ∘ coordPlaneEquiv` agrees with
`partialFst (partialSnd F)` on any open planar domain `Ω ⊆ ℝ × ℝ` where `F` is `C²`. -/
theorem coordinateDeriv_zero_one_comp_coordPlaneEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 2 F Ω) {p : CoordinateSpace 2} (hp : coordPlaneEquiv p ∈ Ω) :
    coordinateDeriv [0, 1] (F ∘ coordPlaneEquiv) p =
      partialFst (partialSnd F) (coordPlaneEquiv p) := by
  have hF1 : ContDiffOn ℝ 1 F Ω := hF.of_le (by norm_num)
  have hev : coordinateDeriv [1] (F ∘ coordPlaneEquiv) =ᶠ[𝓝 p]
      (partialSnd F ∘ coordPlaneEquiv) := by
    filter_upwards [(hΩ.preimage coordPlaneEquiv.continuous).mem_nhds hp] with q hq
    exact coordinateDeriv_one_comp_coordPlaneEquiv hΩ hF1 hq
  rw [← List.singleton_append, coordinateDeriv_append, (hev.coordinateDeriv [0]).eq_of_nhds,
    coordinateDeriv_zero_comp_coordPlaneEquiv hΩ (hF.partialSnd hΩ) hp]

/-- Mixed coordinate derivative `coordinateDeriv [1, 0]` of `F ∘ coordPlaneEquiv` agrees with
`partialSnd (partialFst F)` on any open planar domain `Ω ⊆ ℝ × ℝ` where `F` is `C²`. -/
theorem coordinateDeriv_one_zero_comp_coordPlaneEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 2 F Ω) {p : CoordinateSpace 2} (hp : coordPlaneEquiv p ∈ Ω) :
    coordinateDeriv [1, 0] (F ∘ coordPlaneEquiv) p =
      partialSnd (partialFst F) (coordPlaneEquiv p) := by
  have hF1 : ContDiffOn ℝ 1 F Ω := hF.of_le (by norm_num)
  have hev : coordinateDeriv [0] (F ∘ coordPlaneEquiv) =ᶠ[𝓝 p]
      (partialFst F ∘ coordPlaneEquiv) := by
    filter_upwards [(hΩ.preimage coordPlaneEquiv.continuous).mem_nhds hp] with q hq
    exact coordinateDeriv_zero_comp_coordPlaneEquiv hΩ hF1 hq
  rw [← List.singleton_append, coordinateDeriv_append, (hev.coordinateDeriv [1]).eq_of_nhds,
    coordinateDeriv_one_comp_coordPlaneEquiv hΩ (hF.partialFst hΩ) hp]

private lemma comp_coordPlaneEquiv_symm_comp {E : Type*} (g : CoordinateSpace 2 → E) :
    (g ∘ coordPlaneEquiv.symm) ∘ coordPlaneEquiv = g :=
  funext fun x ↦ congrArg g (coordPlaneEquiv.symm_apply_apply x)

private lemma contDiffOn_comp_coordPlaneEquiv_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : WithTop ℕ∞} {O : Set (CoordinateSpace 2)} {g : CoordinateSpace 2 → E}
    (hg : ContDiffOn ℝ k g O) :
    ContDiffOn ℝ k (g ∘ coordPlaneEquiv.symm) (coordPlaneEquiv.symm ⁻¹' O) :=
  hg.comp coordPlaneEquiv.symm.contDiff.contDiffOn fun _ h ↦ h

/-- Inverse bridge: `partialFst` of `g ∘ coordPlaneEquiv.symm` equals `coordinateDeriv [0] g` on
any open subset `O ⊆ CoordinateSpace 2` where `g` is `C¹`. -/
theorem partialFst_comp_coordPlaneEquiv_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set (CoordinateSpace 2)} (hO : IsOpen O) {g : CoordinateSpace 2 → E}
    (hg : ContDiffOn ℝ 1 g O) {q : ℝ × ℝ} (hq : coordPlaneEquiv.symm q ∈ O) :
    partialFst (g ∘ coordPlaneEquiv.symm) q = coordinateDeriv [0] g (coordPlaneEquiv.symm q) := by
  have h := (coordinateDeriv_zero_comp_coordPlaneEquiv
    (hO.preimage coordPlaneEquiv.symm.continuous) (contDiffOn_comp_coordPlaneEquiv_symm hg)
    (p := coordPlaneEquiv.symm q) (by rwa [coordPlaneEquiv.apply_symm_apply])).symm
  rwa [comp_coordPlaneEquiv_symm_comp, coordPlaneEquiv.apply_symm_apply] at h

/-- Inverse bridge: `partialSnd` of `g ∘ coordPlaneEquiv.symm` equals `coordinateDeriv [1] g` on
any open subset `O ⊆ CoordinateSpace 2` where `g` is `C¹`. -/
theorem partialSnd_comp_coordPlaneEquiv_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set (CoordinateSpace 2)} (hO : IsOpen O) {g : CoordinateSpace 2 → E}
    (hg : ContDiffOn ℝ 1 g O) {q : ℝ × ℝ} (hq : coordPlaneEquiv.symm q ∈ O) :
    partialSnd (g ∘ coordPlaneEquiv.symm) q = coordinateDeriv [1] g (coordPlaneEquiv.symm q) := by
  have h := (coordinateDeriv_one_comp_coordPlaneEquiv
    (hO.preimage coordPlaneEquiv.symm.continuous) (contDiffOn_comp_coordPlaneEquiv_symm hg)
    (p := coordPlaneEquiv.symm q) (by rwa [coordPlaneEquiv.apply_symm_apply])).symm
  rwa [comp_coordPlaneEquiv_symm_comp, coordPlaneEquiv.apply_symm_apply] at h

/-- Inverse mixed-partial bridge: `partialFst (partialSnd (g ∘ coordPlaneEquiv.symm))` equals
`coordinateDeriv [0, 1] g` on any open subset `O ⊆ CoordinateSpace 2` where `g` is `C²`. -/
theorem partialFst_partialSnd_comp_coordPlaneEquiv_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set (CoordinateSpace 2)} (hO : IsOpen O) {g : CoordinateSpace 2 → E}
    (hg : ContDiffOn ℝ 2 g O) {q : ℝ × ℝ} (hq : coordPlaneEquiv.symm q ∈ O) :
    partialFst (partialSnd (g ∘ coordPlaneEquiv.symm)) q =
      coordinateDeriv [0, 1] g (coordPlaneEquiv.symm q) := by
  have h := (coordinateDeriv_zero_one_comp_coordPlaneEquiv
    (hO.preimage coordPlaneEquiv.symm.continuous) (contDiffOn_comp_coordPlaneEquiv_symm hg)
    (p := coordPlaneEquiv.symm q) (by rwa [coordPlaneEquiv.apply_symm_apply])).symm
  rwa [comp_coordPlaneEquiv_symm_comp, coordPlaneEquiv.apply_symm_apply] at h

/-- **2D open-rectangle additive separability** on `CoordinateSpace 2`: if `I, J ⊆ ℝ` are open and
convex, `g : CoordinateSpace 2 → ℝ` is `C²` on `{p | p 0 ∈ I ∧ p 1 ∈ J}`, and
`coordinateDeriv [0, 1] g p = 0` on that rectangle, then `g p = U (p 0) + V (p 1)` for `C²`
functions `U` on `I` and `V` on `J`. -/
theorem exists_add_sep_of_coordinateDeriv_eq_zero_rect {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {g : CoordinateSpace 2 → ℝ} (hg : ContDiffOn ℝ 2 g {p | p 0 ∈ I ∧ p 1 ∈ J})
    (hzero : ∀ p, p 0 ∈ I → p 1 ∈ J → coordinateDeriv [0, 1] g p = 0) :
    ∃ U V : ℝ → ℝ, ContDiffOn ℝ 2 U I ∧ ContDiffOn ℝ 2 V J ∧
      ∀ p, p 0 ∈ I → p 1 ∈ J → g p = U (p 0) + V (p 1) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, contDiffOn_const, contDiffOn_const, fun _ h _ ↦ False.elim h⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, contDiffOn_const, contDiffOn_const, fun _ _ h ↦ False.elim h⟩
  let R : Set (CoordinateSpace 2) := {p | p 0 ∈ I ∧ p 1 ∈ J}
  have hR_open : IsOpen R :=
    (hI.preimage (coordProj 0).continuous).inter (hJ.preimage (coordProj 1).continuous)
  have hR_conv : Convex ℝ R :=
    (hIc.linear_preimage (coordProj 0).toLinearMap).inter
      (hJc.linear_preimage (coordProj 1).toLinearMap)
  have hmixed : ∀ i j : Fin 2, i ≠ j → ∀ p ∈ R, coordinateDeriv [i, j] g p = 0 := by
    intro i j hij p hp
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
    · exact absurd rfl hij
    · exact hzero p hp.1 hp.2
    · rw [ContDiffOn.coordinateDeriv_pair_comm hg hR_open 1 0 hp]
      exact hzero p hp.1 hp.2
    · exact absurd rfl hij
  obtain ⟨W, hW, hsum⟩ :=
    ContDiffOn.exists_sum_of_coordinateDeriv_eq_zero hg hR_open hR_conv hmixed
  have hproj0 : coordProj 0 '' R = I := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.1
    · intro hx
      exact ⟨coordPlaneEquiv.symm (x, v₀), ⟨hx, hv₀⟩, rfl⟩
  have hproj1 : coordProj 1 '' R = J := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.2
    · intro hy
      exact ⟨coordPlaneEquiv.symm (u₀, y), ⟨hu₀, hy⟩, rfl⟩
  refine ⟨W 0, W 1, hproj0 ▸ hW 0, hproj1 ▸ hW 1, fun p hp0 hp1 ↦ ?_⟩
  simpa [Fin.sum_univ_two] using hsum p ⟨hp0, hp1⟩

/-- Converse on 2D open rectangles: if `U` is `C²` on `I` and `V` is `C²` on `J` (`I, J` open),
then `coordinateDeriv [0, 1] (fun p ↦ U (p 0) + V (p 1)) p = 0` for `p 0 ∈ I`, `p 1 ∈ J`. -/
theorem coordinateDeriv_add_sep_eq_zero_rect {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {U V : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U I) (hV : ContDiffOn ℝ 2 V J)
    {p : CoordinateSpace 2} (hp0 : p 0 ∈ I) (hp1 : p 1 ∈ J) :
    coordinateDeriv [0, 1] (fun q : CoordinateSpace 2 ↦ U (q 0) + V (q 1)) p = 0 := by
  let R : Set (CoordinateSpace 2) := {q | q 0 ∈ I ∧ q 1 ∈ J}
  have hR_open : IsOpen R :=
    (hI.preimage (coordProj 0).continuous).inter (hJ.preimage (coordProj 1).continuous)
  let W : Fin 2 → ℝ → ℝ := fun k ↦ if k = 0 then U else V
  have hW (k : Fin 2) : ContDiffOn ℝ 2 (W k) (coordProj k '' R) := by
    fin_cases k
    · change ContDiffOn ℝ 2 U (coordProj 0 '' R)
      exact hU.mono fun _ ⟨q, hq, hqx⟩ ↦ hqx ▸ hq.1
    · change ContDiffOn ℝ 2 V (coordProj 1 '' R)
      exact hV.mono fun _ ⟨q, hq, hqy⟩ ↦ hqy ▸ hq.2
  have hfun : (fun q : CoordinateSpace 2 ↦ U (q 0) + V (q 1)) =
      fun q : CoordinateSpace 2 ↦ ∑ k : Fin 2, W k (q k) := by
    ext q
    simp [W, Fin.sum_univ_two]
  rw [hfun]
  exact coordinateDeriv_finset_sum_eq_zero hR_open hW (by decide) ⟨hp0, hp1⟩

/-- Planar (`ℝ × ℝ`) open-rectangle additive separability via `partialFst` and `partialSnd`: if
`I, J ⊆ ℝ` are open and convex and `F : ℝ × ℝ → ℝ` is `C²` on `I ×ˢ J` with
`partialFst (partialSnd F) = 0` on `I ×ˢ J`, then `F q = U q.1 + V q.2` for `C²` functions `U` on
`I` and `V` on `J`. -/
theorem exists_add_sep_of_partialFst_partialSnd_eq_zero_rect {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (I ×ˢ J))
    (hzero : ∀ q ∈ I ×ˢ J, partialFst (partialSnd F) q = 0) :
    ∃ U V : ℝ → ℝ, ContDiffOn ℝ 2 U I ∧ ContDiffOn ℝ 2 V J ∧
      ∀ q ∈ I ×ˢ J, F q = U q.1 + V q.2 := by
  have hg : ContDiffOn ℝ 2 (F ∘ coordPlaneEquiv) {p : CoordinateSpace 2 | p 0 ∈ I ∧ p 1 ∈ J} :=
    hF.comp coordPlaneEquiv.contDiff.contDiffOn fun p hp ↦ hp
  obtain ⟨U, V, hU, hV, hsep⟩ := exists_add_sep_of_coordinateDeriv_eq_zero_rect hI hIc hJ hJc hg
    fun p hp0 hp1 ↦ by
      rw [coordinateDeriv_zero_one_comp_coordPlaneEquiv (hI.prod hJ) hF ⟨hp0, hp1⟩]
      exact hzero (coordPlaneEquiv p) ⟨hp0, hp1⟩
  refine ⟨U, V, hU, hV, fun q hq ↦ ?_⟩
  simpa using hsep (coordPlaneEquiv.symm q) hq.1 hq.2

end PlanarRectangle

/-! ### 5. Log-Ratio Separability for Positive `C²` Functions -/

section LogRatioSeparability

/-- **Log-ratio separability** on 2D open convex rectangles: if `E, G : CoordinateSpace 2 → ℝ` are
positive `C²` functions on `{p | p 0 ∈ I ∧ p 1 ∈ J}` (`I, J` open and convex) satisfying
`coordinateDeriv [0, 1] (fun q ↦ Real.log (E q / G q)) p = 0`, then there exist positive `C²`
functions `α` on `I` and `β` on `J` such that `E p / G p = α (p 0) / β (p 1)`. -/
theorem exists_div_sep_of_coordinateDeriv_log_eq_zero {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {E G : CoordinateSpace 2 → ℝ}
    (hE : ContDiffOn ℝ 2 E {p | p 0 ∈ I ∧ p 1 ∈ J})
    (hG : ContDiffOn ℝ 2 G {p | p 0 ∈ I ∧ p 1 ∈ J})
    (hE_pos : ∀ p, p 0 ∈ I → p 1 ∈ J → 0 < E p)
    (hG_pos : ∀ p, p 0 ∈ I → p 1 ∈ J → 0 < G p)
    (hlog : ∀ p, p 0 ∈ I → p 1 ∈ J →
      coordinateDeriv [0, 1] (fun q ↦ Real.log (E q / G q)) p = 0) :
    ∃ α β : ℝ → ℝ, ContDiffOn ℝ 2 α I ∧ ContDiffOn ℝ 2 β J ∧
      (∀ u ∈ I, 0 < α u) ∧ (∀ v ∈ J, 0 < β v) ∧
      ∀ p, p 0 ∈ I → p 1 ∈ J → E p / G p = α (p 0) / β (p 1) := by
  have hquot_cd : ContDiffOn ℝ 2 (fun q ↦ E q / G q) {p | p 0 ∈ I ∧ p 1 ∈ J} :=
    hE.div hG fun p hp ↦ (hG_pos p hp.1 hp.2).ne'
  have hlog_cd : ContDiffOn ℝ 2 (fun q ↦ Real.log (E q / G q)) {p | p 0 ∈ I ∧ p 1 ∈ J} :=
    hquot_cd.log fun p hp ↦ (div_pos (hE_pos p hp.1 hp.2) (hG_pos p hp.1 hp.2)).ne'
  obtain ⟨U, V, hU, hV, hUV⟩ :=
    exists_add_sep_of_coordinateDeriv_eq_zero_rect hI hIc hJ hJc hlog_cd hlog
  refine ⟨fun u ↦ Real.exp (U u), fun v ↦ Real.exp (-V v),
    Real.contDiff_exp.comp_contDiffOn hU, Real.contDiff_exp.comp_contDiffOn hV.neg,
    fun u _ ↦ Real.exp_pos _, fun v _ ↦ Real.exp_pos _, fun p hp0 hp1 ↦ ?_⟩
  have hpos : 0 < E p / G p := div_pos (hE_pos p hp0 hp1) (hG_pos p hp0 hp1)
  rw [← Real.exp_log hpos, hUV p hp0 hp1, ← Real.exp_sub, sub_neg_eq_add]

/-- Converse to `PaperLib.DifferentialGeometry.exists_div_sep_of_coordinateDeriv_log_eq_zero`:
if `E p / G p` factors on an open rectangle `{p | p 0 ∈ I ∧ p 1 ∈ J}` as `α (p 0) / β (p 1)` for
positive `C²` profiles `α` on `I` and `β` on `J`, then
`coordinateDeriv [0, 1] (fun q ↦ Real.log (E q / G q)) p = 0`. -/
theorem coordinateDeriv_log_div_sep_eq_zero {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {E G : CoordinateSpace 2 → ℝ} {α β : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α I) (hβ : ContDiffOn ℝ 2 β J)
    (hα_pos : ∀ u ∈ I, 0 < α u) (hβ_pos : ∀ v ∈ J, 0 < β v)
    (hsep : ∀ p, p 0 ∈ I → p 1 ∈ J → E p / G p = α (p 0) / β (p 1))
    {p : CoordinateSpace 2} (hp0 : p 0 ∈ I) (hp1 : p 1 ∈ J) :
    coordinateDeriv [0, 1] (fun q ↦ Real.log (E q / G q)) p = 0 := by
  let R : Set (CoordinateSpace 2) := {q | q 0 ∈ I ∧ q 1 ∈ J}
  have hR_open : IsOpen R :=
    (hI.preimage (coordProj 0).continuous).inter (hJ.preimage (coordProj 1).continuous)
  have hev : (fun q : CoordinateSpace 2 ↦ Real.log (E q / G q)) =ᶠ[𝓝 p]
      fun q : CoordinateSpace 2 ↦ Real.log (α (q 0)) + (-Real.log (β (q 1))) := by
    filter_upwards [hR_open.mem_nhds ⟨hp0, hp1⟩] with q hq
    rw [hsep q hq.1 hq.2, Real.log_div (hα_pos _ hq.1).ne' (hβ_pos _ hq.2).ne', sub_eq_add_neg]
  rw [(hev.coordinateDeriv [0, 1]).eq_of_nhds]
  exact coordinateDeriv_add_sep_eq_zero_rect hI hJ
    (hα.log fun u hu ↦ (hα_pos u hu).ne')
    ((hβ.log fun v hv ↦ (hβ_pos v hv).ne').neg) hp0 hp1

/-- Planar (`ℝ × ℝ`) log-ratio separability via `partialFst` and `partialSnd`: for positive `C²`
functions `E, G : ℝ × ℝ → ℝ` on `I ×ˢ J` (`I, J` open and convex) with
`partialFst (partialSnd (fun q ↦ Real.log (E q / G q))) = 0` on `I ×ˢ J`, there exist positive `C²`
functions `α` on `I` and `β` on `J` with `E q / G q = α q.1 / β q.2`. -/
theorem exists_div_sep_of_partialFst_partialSnd_log_eq_zero {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {E G : ℝ × ℝ → ℝ} (hE : ContDiffOn ℝ 2 E (I ×ˢ J)) (hG : ContDiffOn ℝ 2 G (I ×ˢ J))
    (hE_pos : ∀ q ∈ I ×ˢ J, 0 < E q) (hG_pos : ∀ q ∈ I ×ˢ J, 0 < G q)
    (hlog : ∀ q ∈ I ×ˢ J, partialFst (partialSnd (fun r ↦ Real.log (E r / G r))) q = 0) :
    ∃ α β : ℝ → ℝ, ContDiffOn ℝ 2 α I ∧ ContDiffOn ℝ 2 β J ∧
      (∀ u ∈ I, 0 < α u) ∧ (∀ v ∈ J, 0 < β v) ∧
      ∀ q ∈ I ×ˢ J, E q / G q = α q.1 / β q.2 := by
  have hE' : ContDiffOn ℝ 2 (E ∘ coordPlaneEquiv) {p : CoordinateSpace 2 | p 0 ∈ I ∧ p 1 ∈ J} :=
    hE.comp coordPlaneEquiv.contDiff.contDiffOn fun p hp ↦ hp
  have hG' : ContDiffOn ℝ 2 (G ∘ coordPlaneEquiv) {p : CoordinateSpace 2 | p 0 ∈ I ∧ p 1 ∈ J} :=
    hG.comp coordPlaneEquiv.contDiff.contDiffOn fun p hp ↦ hp
  have hL : ContDiffOn ℝ 2 (fun r : ℝ × ℝ ↦ Real.log (E r / G r)) (I ×ˢ J) :=
    (hE.div hG fun q hq ↦ (hG_pos q hq).ne').log fun q hq ↦
      (div_pos (hE_pos q hq) (hG_pos q hq)).ne'
  obtain ⟨α, β, hα, hβ, hα_pos, hβ_pos, hsep⟩ :=
    exists_div_sep_of_coordinateDeriv_log_eq_zero hI hIc hJ hJc hE' hG'
      (fun p hp0 hp1 ↦ hE_pos _ ⟨hp0, hp1⟩) (fun p hp0 hp1 ↦ hG_pos _ ⟨hp0, hp1⟩)
      fun p hp0 hp1 ↦ by
        change coordinateDeriv [0, 1] ((fun r ↦ Real.log (E r / G r)) ∘ coordPlaneEquiv) p = 0
        rw [coordinateDeriv_zero_one_comp_coordPlaneEquiv (hI.prod hJ) hL ⟨hp0, hp1⟩]
        exact hlog _ ⟨hp0, hp1⟩
  refine ⟨α, β, hα, hβ, hα_pos, hβ_pos, fun q hq ↦ ?_⟩
  simpa using hsep (coordPlaneEquiv.symm q) hq.1 hq.2

end LogRatioSeparability

/-! ### 6. Positive Benchmark Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive additive-separability witness: the `C²` function `p ↦ p 0 ^ 2 + Real.sin (p 1)` on
`CoordinateSpace 2` has vanishing mixed coordinate derivative `coordinateDeriv [0, 1]`
everywhere. -/
theorem coordinateDeriv_sq_add_sin_eq_zero (p : CoordinateSpace 2) :
    coordinateDeriv [0, 1] (fun q : CoordinateSpace 2 ↦ q 0 ^ 2 + Real.sin (q 1)) p = 0 :=
  coordinateDeriv_add_sep_eq_zero_rect isOpen_univ isOpen_univ
    (contDiffOn_id.pow 2) Real.contDiff_sin.contDiffOn (Set.mem_univ _) (Set.mem_univ _)

/-- Positive log-ratio separability witness: the positive `C²` functions `E p = 1 + p 0 ^ 2` and
`G p = 2 + Real.sin (p 1)` on `CoordinateSpace 2` satisfy `0 < E p`, `0 < G p`, and
`coordinateDeriv [0, 1] (fun q ↦ Real.log (E q / G q)) p = 0` everywhere. -/
theorem coordinateDeriv_log_sq_sin_ratio_eq_zero (p : CoordinateSpace 2) :
    0 < 1 + p 0 ^ 2 ∧ 0 < 2 + Real.sin (p 1) ∧
      coordinateDeriv [0, 1]
        (fun q : CoordinateSpace 2 ↦ Real.log ((1 + q 0 ^ 2) / (2 + Real.sin (q 1)))) p = 0 := by
  have h1 : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u ↦ by positivity
  have h2 : ∀ v : ℝ, 0 < 2 + Real.sin v := fun v ↦ by linarith [Real.neg_one_le_sin v]
  refine ⟨h1 (p 0), h2 (p 1), ?_⟩
  exact coordinateDeriv_log_div_sep_eq_zero isOpen_univ isOpen_univ
    (contDiffOn_const.add (contDiffOn_id.pow 2))
    (contDiffOn_const.add Real.contDiff_sin.contDiffOn)
    (fun u _ ↦ h1 u) (fun v _ ↦ h2 v) (fun _ _ _ ↦ rfl) (Set.mem_univ _) (Set.mem_univ _)

/-- Nonzero mixed-partial witness: the bilinear product `p ↦ p 0 * p 1` on `CoordinateSpace 2` has
mixed coordinate derivative `coordinateDeriv [0, 1] (fun q ↦ q 0 * q 1) p = 1` at every point. -/
theorem coordinateDeriv_mul_coords_eq_one (p : CoordinateSpace 2) :
    coordinateDeriv [0, 1] (fun q : CoordinateSpace 2 ↦ q 0 * q 1) p = 1 := by
  have h1 : coordinateDeriv [1] (fun q : CoordinateSpace 2 ↦ q 0 * q 1) =
      ⇑(coordProj (n := 2) 0) := by
    ext q
    have hfd : HasFDerivAt (fun r : CoordinateSpace 2 ↦ r 0 * r 1)
        (q 0 • coordProj 1 + q 1 • coordProj 0) q :=
      ((coordProj (n := 2) 0).hasFDerivAt (x := q)).fun_mul
        ((coordProj (n := 2) 1).hasFDerivAt (x := q))
    rw [coordinateDeriv_cons, coordinateDeriv_nil, hfd.fderiv]
    simp
  rw [coordinateDeriv_cons, h1, (coordProj (n := 2) 0).fderiv]
  simp

/-- Sharpness counterexample for vanishing mixed partial: the smooth product `p ↦ p 0 * p 1` cannot
be decomposed as `U (p 0) + V (p 1)` on the open unit square `(-1, 1) × (-1, 1)`. -/
theorem not_exists_add_sep_mul_on_unitSquare :
    ¬ ∃ U V : ℝ → ℝ, ∀ p : CoordinateSpace 2,
      p 0 ∈ Set.Ioo (-1 : ℝ) 1 → p 1 ∈ Set.Ioo (-1 : ℝ) 1 →
      p 0 * p 1 = U (p 0) + V (p 1) := by
  rintro ⟨U, V, hsep⟩
  have h00 := hsep (coordPlaneEquiv.symm (0, 0)) (by norm_num) (by norm_num)
  have h10 := hsep (coordPlaneEquiv.symm (1 / 2, 0)) (by norm_num) (by norm_num)
  have h01 := hsep (coordPlaneEquiv.symm (0, 1 / 2)) (by norm_num) (by norm_num)
  have h11 := hsep (coordPlaneEquiv.symm (1 / 2, 1 / 2)) (by norm_num) (by norm_num)
  simp only [coordPlaneEquiv_symm_apply_zero, coordPlaneEquiv_symm_apply_one] at h00 h10 h01 h11
  linarith

/-- Sharpness counterexample for `Convex ℝ O`: on the open non-convex punctured-antidiagonal square
`O = {p : CoordinateSpace 2 | p 0 ∈ (-1, 1) ∧ p 1 ∈ (-1, 1) ∧ p 0 + p 1 ≠ 0}`, both coordinate
projections `coordProj i '' O = (-1, 1)` are open and convex, and the locally constant indicator
`g p = if 0 < p 0 + p 1 then 1 else 0` is `C²` on `O` with `coordinateDeriv [i, j] g = 0` on `O`,
yet `g` admits no additive decomposition `C + ∑ i, U i (p i)` on `O`. -/
theorem not_exists_const_add_sum_of_nonconvex_puncturedAntidiag :
    let O : Set (CoordinateSpace 2) :=
      {p | p 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p 0 + p 1 ≠ 0}
    let g : CoordinateSpace 2 → ℝ := fun p ↦ if 0 < p 0 + p 1 then 1 else 0
    IsOpen O ∧ (∀ i : Fin 2, Convex ℝ (coordProj i '' O)) ∧ ContDiffOn ℝ 2 g O ∧
      (∀ i j : Fin 2, i ≠ j → ∀ p ∈ O, coordinateDeriv [i, j] g p = 0) ∧
      ¬ ∃ (C : ℝ) (U : Fin 2 → ℝ → ℝ), ∀ p ∈ O, g p = C + ∑ i : Fin 2, U i (p i) := by
  intro O g
  have hsum_cont : Continuous (fun p : CoordinateSpace 2 ↦ p 0 + p 1) :=
    (coordProj 0).continuous.add (coordProj 1).continuous
  have hO_open : IsOpen O :=
    (isOpen_Ioo.preimage (coordProj 0).continuous).inter
      ((isOpen_Ioo.preimage (coordProj 1).continuous).inter
        (isOpen_ne_fun hsum_cont continuous_const))
  have hproj (i : Fin 2) : coordProj i '' O = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      fin_cases i
      · exact hp.1
      · exact hp.2.1
    · intro hx
      let y : ℝ := if x = 0 then 1 / 2 else 0
      have hy : y ∈ Set.Ioo (-1 : ℝ) 1 := by
        by_cases hx0 : x = 0 <;> (simp only [y, hx0, ↓reduceIte]; norm_num)
      have hxy : x + y ≠ 0 ∧ y + x ≠ 0 := by
        by_cases hx0 : x = 0 <;> simp [y, hx0]
      fin_cases i
      · exact ⟨coordPlaneEquiv.symm (x, y), ⟨hx, hy, hxy.1⟩, rfl⟩
      · exact ⟨coordPlaneEquiv.symm (y, x), ⟨hy, hx, hxy.2⟩, rfl⟩
  have hloc (p : CoordinateSpace 2) (hp : p ∈ O) :
      ∃ c : ℝ, g =ᶠ[𝓝 p] fun _ ↦ c := by
    rcases lt_trichotomy 0 (p 0 + p 1) with hpos | heq | hneg
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hsum_cont).mem_nhds hpos] with q hq
      simp [g, hq]
    · exact absurd heq.symm hp.2.2
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_lt hsum_cont continuous_const).mem_nhds hneg] with q hq
      simp [g, hq.not_gt]
  have hg_cd : ContDiffOn ℝ 2 g O := by
    intro p hp
    obtain ⟨c, hc⟩ := hloc p hp
    exact (contDiffAt_const.congr_of_eventuallyEq hc).contDiffWithinAt
  have hmixed : ∀ i j : Fin 2, i ≠ j → ∀ p ∈ O, coordinateDeriv [i, j] g p = 0 := by
    intro i j _ p hp
    obtain ⟨c, hc⟩ := hloc p hp
    rw [(hc.coordinateDeriv [i, j]).eq_of_nhds, coordinateDeriv_const c (by simp), Pi.zero_apply]
  refine ⟨hO_open, fun i ↦ (hproj i).symm ▸ convex_Ioo (-1 : ℝ) 1, hg_cd, hmixed, ?_⟩
  rintro ⟨C, U, hsep⟩
  have hpp := hsep (coordPlaneEquiv.symm (1 / 4, 1 / 4))
    ⟨by norm_num, by norm_num, by norm_num⟩
  have hpm := hsep (coordPlaneEquiv.symm (1 / 4, -3 / 4))
    ⟨by norm_num, by norm_num, by norm_num⟩
  have hmp := hsep (coordPlaneEquiv.symm (-3 / 4, 1 / 4))
    ⟨by norm_num, by norm_num, by norm_num⟩
  have hmm := hsep (coordPlaneEquiv.symm (-3 / 4, -3 / 4))
    ⟨by norm_num, by norm_num, by norm_num⟩
  simp only [g, coordPlaneEquiv_symm_apply_zero, coordPlaneEquiv_symm_apply_one,
    Fin.sum_univ_two] at hpp hpm hmp hmm
  norm_num at hpp hpm hmp hmm
  linarith

end Witnesses

end PaperLib.DifferentialGeometry
