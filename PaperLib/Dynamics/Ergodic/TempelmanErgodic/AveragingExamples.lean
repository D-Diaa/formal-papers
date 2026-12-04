/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.ConvexGeometry

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.MaximalPointwise
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Tempelman Pointwise Averaging for Euclidean Convex Bodies, Lattices, and Densities

Combines the abstract Tempelman maximal and dominated pointwise averaging theory
(`PaperLib.Dynamics.Ergodic.TempelmanErgodic.MaximalPointwise`) with the Euclidean convex geometry,
lattice discretization, and subgraph-lift estimates
(`PaperLib.Dynamics.Ergodic.TempelmanErgodic.ConvexGeometry`) to establish pointwise (and hence
$L^2$ mean) averaging on $(\mathbb{R}^m, \lambda_m)$ and $(\mathbb{Z}^m, \mu_{\mathrm{cnt}})$:

1. **Euclidean convex bodies**: growing bounded measurable convex sets containing balls of radii
   $r_n \to \infty$ in `Fin m → ℝ` and `EuclideanSpace ℝ (Fin m)`.
2. **Integer lattice restrictions**: lattice point sets `latticePoints (T n)` in `Fin m → ℤ`
   of growing bounded convex sets containing balls of radii $r_n \to \infty$.
3. **Homothetic dilates**: `c n • A` for bounded measurable positive-volume sets $A$ with
   $c_n \to \infty$, via dyadic ball dominance and dominated weighted averaging.
4. **Weighted probability densities**: concave densities on growing bounded measurable convex sets
   (via uniform $L^\infty$ envelopes and subgraph-lift $L^1$ translation moduli) and rescaled
   bounded compactly supported densities `rescaleDensity (c n) p`.
5. **Concrete `[Nontrivial]` witnesses**: growing symmetric hypercubes in `Fin m → ℝ`, growing
   lattice balls in `Fin m → ℤ`, and the rescaled/concave tent density `max (1 - |x 0|) 0` on
   `[-1, 1] ⊆ Fin 1 → ℝ`.

## Main declarations

- `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_of_convex_ball_subset`,
  `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_of_convex_ball_subset_euclidean`.
- `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_latticePoints_of_convex`.
- `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_smul`.
- `PaperLib.MeasureTheory.isPointwiseAveragingMeasureSeq_withDensity_of_concave`,
  `PaperLib.MeasureTheory.isPointwiseAveragingMeasureSeq_withDensity_of_rescaleDensity`.
- `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_volume_hypercube`,
  `PaperLib.MeasureTheory.isPointwiseAveragingSetSeq_count_latticeBall`,
  `PaperLib.MeasureTheory.tentDensity`,
  `PaperLib.MeasureTheory.integral_tentDensity_eq_one`,
  `PaperLib.MeasureTheory.isPointwiseAveragingMeasureSeq_withDensity_rescale_tent`.

## References

* A. A. Tempelman, *Ergodic theorems for general dynamical systems*, Trudy Moskov. Mat. Obšč.
  **26** (1972), 95–132.
* A. A. Tempelman, *Ergodic Theorems for Group Actions: Informational and Thermodynamical
  Aspects*, Mathematics and Its Applications, vol. 78, Kluwer Academic Publishers, 1992.
* U. Krengel, *Ergodic Theorems*, de Gruyter Studies in Mathematics, vol. 6, Walter de Gruyter,
  1985.
* E. Lindenstrauss, *Pointwise theorems for amenable groups*, Invent. Math. **146** (2001),
  259–295.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace PaperLib.MeasureTheory

universe u v w

/-! ### 1. Shift, Transfer, and Dyadic-Domination Helpers -/

section Helpers

private lemma isPointwiseAveragingSetSeq_of_shift {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {μ : Measure G} {T : ℕ → Set G} (n₀ : ℕ)
    (hT : ∀ᶠ n in atTop, MeasurableSet (T n) ∧ μ (T n) ≠ 0 ∧ μ (T n) ≠ ∞)
    (hshift : IsPointwiseAveragingSetSeq.{u, v} μ (fun k ↦ T (k + n₀))) :
    IsPointwiseAveragingSetSeq.{u, v} μ T := by
  refine isPointwiseAveragingSetSeq_iff.mpr ⟨hT, fun P _ γ hγ f hf ↦ ?_⟩
  filter_upwards [(isPointwiseAveragingSetSeq_iff.mp hshift).2 P γ hγ f hf] with ω hω
  exact (tendsto_add_atTop_iff_nat n₀).mp hω

private lemma isPointwiseAveragingMeasureSeq_of_shift {G : Type v} [AddMonoid G]
    [MeasurableSpace G] {ν : ℕ → Measure G} (n₀ : ℕ)
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hshift : IsPointwiseAveragingMeasureSeq.{u, v} (fun k ↦ ν (k + n₀))) :
    IsPointwiseAveragingMeasureSeq.{u, v} ν := by
  refine isPointwiseAveragingMeasureSeq_iff.mpr ⟨hν, fun P _ γ hγ f hf ↦ ?_⟩
  filter_upwards [(isPointwiseAveragingMeasureSeq_iff.mp hshift).2 P γ hγ f hf] with ω hω
  exact (tendsto_add_atTop_iff_nat n₀).mp hω

private lemma isBounded_volume_ne_top' {m : ℕ} {A : Set (Fin m → ℝ)}
    (hbdd : Bornology.IsBounded A) : volume A ≠ ∞ :=
  let ⟨_, hR⟩ := hbdd.subset_closedBall (0 : Fin m → ℝ)
  ((measure_mono hR).trans_lt measure_closedBall_lt_top).ne

private lemma integrable_of_integral_eq_one_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (hp : ∫ x, p x ∂μ = 1) : Integrable p μ := by
  by_contra hni
  have h0 : ∫ x, p x ∂μ = 0 := integral_undef hni
  linarith

private lemma hasWeakTypeMaximalSetSeq_comp {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {μ : Measure G} {S : ℕ → Set G} {K : ℝ} (hS : HasWeakTypeMaximalSetSeq.{u, v} μ S K)
    (σ : ℕ → ℕ) : HasWeakTypeMaximalSetSeq.{u, v} μ (fun k ↦ S (σ k)) K := by
  rw [hasWeakTypeMaximalSetSeq_iff] at hS ⊢
  intro Ω _ P _ γ hγ f hf lam hlam
  refine (measure_mono ?_).trans (hS P γ hγ f hf hlam)
  intro ω ⟨k, hk⟩
  exact ⟨σ k, hk⟩

private lemma hasWeakTypeMaximalSetSeq_dyadicBall (m : ℕ) :
    HasWeakTypeMaximalSetSeq.{u, 0} (volume : Measure (Fin m → ℝ))
      (fun j : ℕ ↦ Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ j))
      (((8 * (max m 1 : ℕ) : ℝ) ^ m) ^ 2) := by
  refine hasWeakTypeMaximalSetSeq_of_monotone_doubling (C := (8 * (max m 1 : ℕ) : ℝ) ^ m)
    (by positivity)
    (fun i j hij ↦ Metric.ball_subset_ball (pow_le_pow_right₀ (by norm_num) hij))
    (fun _ ↦ measurableSet_ball)
    (fun j ↦ Metric.measure_ball_pos volume _ (by positivity))
    (fun j ↦ measure_ball_lt_top.ne)
    (fun j ↦ volume_sub_self_le_of_convex (convex_ball _ _) Metric.isBounded_ball
      (Metric.measure_ball_pos volume _ (by positivity)))

private lemma isPointwiseAveragingSetSeq_image_addEquiv {G : Type v} {G' : Type w}
    [AddMonoid G] [AddMonoid G'] [MeasurableSpace G] [MeasurableSpace G']
    {μ : Measure G} {μ' : Measure G'} (e : G ≃+ G') (he_meas : Measurable e)
    (he_symm_meas : Measurable e.symm) (he_mp : MeasurePreserving e μ μ')
    {T : ℕ → Set G} (hT : IsPointwiseAveragingSetSeq.{u, v} μ T) :
    IsPointwiseAveragingSetSeq.{u, w} μ' (fun n ↦ e '' T n) := by
  let eM : G ≃ᵐ G' := ⟨e.toEquiv, he_meas, he_symm_meas⟩
  have himg_pre : ∀ s : Set G, e '' s = eM.symm ⁻¹' s := fun s ↦ by
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, eM] using hy,
      fun hx ↦ ⟨eM.symm x, hx, by simp [eM]⟩⟩
  have hmeas_eq : ∀ {s : Set G}, MeasurableSet s → μ' (e '' s) = μ s := fun {s} hs ↦ by
    rw [himg_pre]
    have hpre : (e : G → G') ⁻¹' (eM.symm ⁻¹' s) = s := by ext x; simp [eM]
    have hme : μ' (eM.symm ⁻¹' s) = μ ((e : G → G') ⁻¹' (eM.symm ⁻¹' s)) :=
      (he_mp.measure_preimage (he_symm_meas hs).nullMeasurableSet).symm
    rw [hme, hpre]
  have hT' := isPointwiseAveragingSetSeq_iff.mp hT
  refine isPointwiseAveragingSetSeq_iff.mpr
    ⟨hT'.1.mono fun n ⟨hm, h0, htop⟩ ↦ ?_, fun {Ω} _ P _ γ hγ f hf ↦ ?_⟩
  · refine ⟨(himg_pre (T n)).symm ▸ he_symm_meas hm, ?_, ?_⟩ <;> rwa [hmeas_eq hm]
  · have hγ₀ : IsMeasurePreservingAddAction (γ ∘ e) P :=
      hγ.comp_addMonoidHom (π := e.toAddMonoidHom) he_meas
    have hsig : addActionInvariantSigma (γ ∘ e) P = addActionInvariantSigma γ P :=
      addActionInvariantSigma_comp_of_surjective e.surjective
    obtain ⟨N, hN⟩ := eventually_atTop.mp hT'.1
    have havg : ∀ n ω, MeasurableSet (T n) →
        addActionSetAvg μ' (e '' T n) γ f ω = addActionSetAvg μ (T n) (γ ∘ e) f ω := by
      intro n ω hm
      rw [addActionSetAvg_eq_addActionMeasureAvg, addActionSetAvg_eq_addActionMeasureAvg,
        addActionMeasureAvg_def, addActionMeasureAvg_def, hmeas_eq hm,
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
      congr 2
      rw [← he_mp.map_eq]
      change ∫ x in e '' T n, f (γ x ω) ∂Measure.map eM μ = _
      rw [setIntegral_map_equiv eM (fun g' ↦ f (γ g' ω)) (e '' T n)]
      have hpre : (eM : G → G') ⁻¹' (e '' T n) = T n := by ext x; simp [eM]
      rw [hpre]; rfl
    filter_upwards [hT'.2 P (γ ∘ e) hγ₀ f hf] with ω hω
    rw [← hsig]
    exact hω.congr' ((eventually_ge_atTop N).mono fun n hn ↦ (havg n ω (hN n hn).1).symm)

end Helpers

/-! ### 2. Euclidean Convex Bodies and Lattice Restrictions -/

section EuclideanAndLattice

/-- **Tempelman's Pointwise Ergodic Theorem for Growing Euclidean Convex Bodies**
(`Fin m → ℝ`): every monotone sequence of bounded measurable convex sets containing balls
`Metric.ball (c n) (r n)` with `Tendsto r atTop atTop` is a pointwise averaging sequence of sets
with respect to Lebesgue measure `volume`. -/
theorem isPointwiseAveragingSetSeq_of_convex_ball_subset {m : ℕ}
    {T : ℕ → Set (Fin m → ℝ)} {c : ℕ → Fin m → ℝ} {r : ℕ → ℝ}
    (hmono : Monotone T) (hconv : ∀ n, Convex ℝ (T n)) (hmeas : ∀ n, MeasurableSet (T n))
    (hbdd : ∀ n, Bornology.IsBounded (T n)) (hball : ∀ n, Metric.ball (c n) (r n) ⊆ T n)
    (hr : Tendsto r atTop atTop) :
    IsPointwiseAveragingSetSeq.{u, 0} volume T := by
  have hfoel := isAddFoelner_volume_of_convex_ball_subset
    (Eventually.of_forall hconv) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbdd) (Eventually.of_forall hball) hr
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hr.eventually_gt_atTop 0)
  refine isPointwiseAveragingSetSeq_of_shift n₀
    (hfoel.eventually_measurableSet.and
      (hfoel.eventually_meas_ne_zero.and hfoel.eventually_meas_ne_top)) ?_
  have hfoel' := isAddFoelner_volume_of_convex_ball_subset (l := atTop)
    (A := fun k ↦ T (k + n₀)) (c := fun k ↦ c (k + n₀)) (r := fun k ↦ r (k + n₀))
    (Eventually.of_forall fun k ↦ hconv _) (Eventually.of_forall fun k ↦ hmeas _)
    (Eventually.of_forall fun k ↦ hbdd _) (Eventually.of_forall fun k ↦ hball _)
    (hr.comp (tendsto_add_atTop_nat n₀))
  exact isPointwiseAveragingSetSeq_of_monotone_doubling_isAddFoelner
    (C := (8 * (max m 1 : ℕ) : ℝ) ^ m) (by positivity)
    (fun i j hij ↦ hmono (Nat.add_le_add_right hij n₀))
    (fun k ↦ hmeas _)
    (fun k ↦ (Metric.measure_ball_pos volume _ (hn₀ _ (Nat.le_add_left n₀ k))).trans_le
      (measure_mono (hball _)))
    (fun k ↦ isBounded_volume_ne_top' (hbdd _))
    (fun k ↦ volume_sub_self_le_of_convex (hconv _) (hbdd _)
      ((Metric.measure_ball_pos volume _ (hn₀ _ (Nat.le_add_left n₀ k))).trans_le
        (measure_mono (hball _))))
    hfoel'

/-- **Tempelman's Pointwise Ergodic Theorem for Growing Convex Bodies in
`EuclideanSpace ℝ (Fin m)`**: every monotone sequence of bounded measurable convex sets containing
$L^2$-balls `Metric.ball (c n) (r n)` with `Tendsto r atTop atTop` is a pointwise averaging
sequence of sets with respect to Lebesgue measure `volume`. -/
theorem isPointwiseAveragingSetSeq_of_convex_ball_subset_euclidean {m : ℕ}
    {T : ℕ → Set (EuclideanSpace ℝ (Fin m))} {c : ℕ → EuclideanSpace ℝ (Fin m)}
    {r : ℕ → ℝ} (hmono : Monotone T) (hconv : ∀ n, Convex ℝ (T n))
    (hmeas : ∀ n, MeasurableSet (T n)) (hbdd : ∀ n, Bornology.IsBounded (T n))
    (hball : ∀ n, Metric.ball (c n) (r n) ⊆ T n) (hr : Tendsto r atTop atTop) :
    IsPointwiseAveragingSetSeq.{u, 0} volume T := by
  let eL := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv
  have hT' : IsPointwiseAveragingSetSeq.{u, 0} volume (fun n ↦ eL '' T n) := by
    refine isPointwiseAveragingSetSeq_of_convex_ball_subset
      (c := fun n ↦ eL (c n)) (r := fun n ↦ r n / √(max m 1 : ℝ))
      (fun i j hij ↦ Set.image_mono (hmono hij))
      (fun n ↦ (hconv n).linear_image eL.toLinearEquiv.toLinearMap)
      (fun n ↦ eL.toHomeomorph.measurableEmbedding.measurableSet_image.mpr (hmeas n))
      (fun n ↦ by
        simpa using eL.toContinuousLinearMap.lipschitzWith.isBounded_image (hbdd n))
      (fun n x hx ↦ ⟨WithLp.toLp 2 x, hball n (by
        simpa [eL] using ball_div_sqrt_max_subset_preimage_toLp_ball (eL (c n)) (r n) hx), rfl⟩)
      (hr.atTop_div_const (Real.sqrt_pos.mpr (by positivity)))
  have himg : (fun n ↦ eL.symm '' (eL '' T n)) = T := funext fun n ↦ by
    ext x; simp [eL]
  rw [← himg]
  exact isPointwiseAveragingSetSeq_image_addEquiv eL.symm.toAddEquiv
    eL.symm.continuous.measurable eL.continuous.measurable (PiLp.volume_preserving_toLp (Fin m)) hT'

/-- **Tempelman's Pointwise Ergodic Theorem for Lattice Restrictions**: for any monotone sequence
of bounded convex sets `(T n)` in `Fin m → ℝ` containing balls `Metric.ball (c n) (r n)` with
`Tendsto r atTop atTop`, the integer lattice restrictions `latticePoints (T n)` form a pointwise
averaging sequence of sets on `(Fin m → ℤ, Measure.count)`. -/
theorem isPointwiseAveragingSetSeq_latticePoints_of_convex {m : ℕ}
    {T : ℕ → Set (Fin m → ℝ)} {c : ℕ → Fin m → ℝ} {r : ℕ → ℝ}
    (hmono : Monotone T) (hconv : ∀ n, Convex ℝ (T n))
    (hbdd : ∀ n, Bornology.IsBounded (T n)) (hball : ∀ n, Metric.ball (c n) (r n) ⊆ T n)
    (hr : Tendsto r atTop atTop) :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count (fun n ↦ latticePoints (T n)) := by
  have hfoel := isAddFoelner_count_latticePoints_of_convex
    (Eventually.of_forall hconv) (Eventually.of_forall hbdd) (Eventually.of_forall hball) hr
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hr.eventually_gt_atTop 2)
  refine isPointwiseAveragingSetSeq_of_shift n₀
    (hfoel.eventually_measurableSet.and
      (hfoel.eventually_meas_ne_zero.and hfoel.eventually_meas_ne_top)) ?_
  have hfoel' := isAddFoelner_count_latticePoints_of_convex (l := atTop)
    (A := fun k ↦ T (k + n₀)) (c := fun k ↦ c (k + n₀)) (r := fun k ↦ r (k + n₀))
    (Eventually.of_forall fun k ↦ hconv _) (Eventually.of_forall fun k ↦ hbdd _)
    (Eventually.of_forall fun k ↦ hball _) (hr.comp (tendsto_add_atTop_nat n₀))
  refine isPointwiseAveragingSetSeq_of_monotone_doubling_isAddFoelner
    (C := (24 * (max m 1 : ℕ) : ℝ) ^ m) (by positivity)
    (fun i j hij _ hk ↦ hmono (Nat.add_le_add_right hij n₀) hk)
    (fun _ ↦ MeasurableSet.of_discrete)
    (fun k ↦ by
      have hr2 := hn₀ _ (Nat.le_add_left n₀ k)
      have hpow : (0 : ℝ) < (1 - 1 / r (k + n₀)) ^ m :=
        pow_pos (by linarith [(div_lt_one (by linarith)).mpr (by linarith : 1 < r (k + n₀))]) m
      have hvol : 0 < volume (closure (T (k + n₀))) :=
        (Metric.measure_ball_pos volume _ (by linarith)).trans_le
          (measure_mono ((hball _).trans subset_closure))
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpow).ne' hvol.ne').trans_le
        (count_latticePoints_sandwich (hconv _) (by linarith) (hball _)).1)
    (fun k ↦ (Measure.count_apply_lt_top.mpr (finite_latticePoints_of_isBounded (hbdd _))).ne)
    (fun k ↦ count_latticePoints_sub_self_le_of_convex (hconv _) (hbdd _)
      (hn₀ _ (Nat.le_add_left n₀ k)).le (hball _))
    hfoel'

end EuclideanAndLattice

/-! ### 3. Homothetic Dilates `c n • A` -/

section Homothetic

/-- **Tempelman's Pointwise Ergodic Theorem for Homothetic Dilates**: for any bounded measurable
positive-volume set `A ⊆ Fin m → ℝ` and any sequence `c : ℕ → ℝ` with
`Tendsto c atTop atTop`, the homothetic dilates `c n • A` form a pointwise averaging sequence of
sets on `(Fin m → ℝ, volume)`. -/
theorem isPointwiseAveragingSetSeq_smul {m : ℕ} {A : Set (Fin m → ℝ)}
    (hmeas : MeasurableSet A) (hbdd : Bornology.IsBounded A) (hpos : 0 < volume A)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    IsPointwiseAveragingSetSeq.{u, 0} volume (fun n ↦ c n • A) := by
  have hfoel := isAddFoelner_volume_smul hmeas hbdd hpos hc
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hc.eventually_ge_atTop 1)
  refine isPointwiseAveragingSetSeq_of_shift n₀
    (hfoel.eventually_measurableSet.and
      (hfoel.eventually_meas_ne_zero.and hfoel.eventually_meas_ne_top)) ?_
  let T' : ℕ → Set (Fin m → ℝ) := fun k ↦ c (k + n₀) • A
  have hT'_meas : ∀ k, MeasurableSet (T' k) := fun k ↦ hmeas.const_smul₀ (c (k + n₀))
  have hT'_pos : ∀ k, 0 < volume (T' k) := fun k ↦ by
    have hc1 : 0 < c (k + n₀) := zero_lt_one.trans_le (hn₀ _ (Nat.le_add_left n₀ k))
    rw [Measure.addHaar_smul_of_nonneg volume hc1.le, Module.finrank_fin_fun]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hc1 m)).ne' hpos.ne'
  have hT'_top : ∀ k, volume (T' k) ≠ ∞ := fun k ↦ by
    have hc1 : 0 ≤ c (k + n₀) := zero_le_one.trans (hn₀ _ (Nat.le_add_left n₀ k))
    rw [Measure.addHaar_smul_of_nonneg volume hc1, Module.finrank_fin_fun]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isBounded_volume_ne_top' hbdd)
  have hT'_ev : ∀ᶠ k in atTop,
      MeasurableSet (T' k) ∧ volume (T' k) ≠ 0 ∧ volume (T' k) ≠ ∞ :=
    Eventually.of_forall fun k ↦ ⟨hT'_meas k, (hT'_pos k).ne', hT'_top k⟩
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : Fin m → ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hAR : A ⊆ Metric.ball (0 : Fin m → ℝ) R := fun x hx ↦ by
    have hx' : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    simpa [Metric.mem_ball, dist_zero_right, R] using
      hx'.trans_lt (by linarith [le_max_left R₀ 0])
  choose σ hσ_sub _ hσ_vol using fun k : ℕ ↦
    exists_dyadic_ball_dominance_smul hR1 hAR (hn₀ _ (Nat.le_add_left n₀ k))
  let B : ℕ → Set (Fin m → ℝ) := fun j ↦ Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ j)
  let C_dom : ℝ := (2 * R) ^ m * (volume (Metric.ball (0 : Fin m → ℝ) 1)).toReal /
    (volume A).toReal
  have hC_dom_nn : 0 ≤ C_dom := by positivity
  have hvolA_top : volume A ≠ ∞ := isBounded_volume_ne_top' hbdd
  have hvolB1_top : volume (Metric.ball (0 : Fin m → ℝ) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hvol_dom : ∀ k, volume (B (σ k)) ≤ ENNReal.ofReal C_dom * volume (T' k) := fun k ↦ by
    have hmul := hσ_vol k
    have h_eq : ENNReal.ofReal ((2 * R) ^ m) * volume (Metric.ball (0 : Fin m → ℝ) 1) =
        ENNReal.ofReal C_dom * volume A := by
      rw [← ENNReal.ofReal_toReal hvolB1_top, ← ENNReal.ofReal_toReal hvolA_top,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_dom_nn]
      congr 1; dsimp [C_dom]
      rw [div_mul_cancel₀ _ (ENNReal.toReal_pos hpos.ne' hvolA_top).ne']
    rw [h_eq, mul_right_comm] at hmul
    exact (ENNReal.mul_le_mul_iff_left hpos.ne' hvolA_top).mp hmul
  let p : ℕ → (Fin m → ℝ) → ℝ :=
    fun k g ↦ (volume (T' k)).toReal⁻¹ * (T' k).indicator 1 g
  have hp_meas : ∀ k, Measurable (p k) := fun k ↦
    measurable_const.mul (measurable_const.indicator (hT'_meas k))
  have hp_nn : ∀ k g, 0 ≤ p k g := fun k g ↦
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hp_int1 : ∀ k, ∫ g, p k g = 1 := fun k ↦ by
    have hT'_pos_r : 0 < (volume (T' k)).toReal :=
      ENNReal.toReal_pos (hT'_pos k).ne' (hT'_top k)
    rw [integral_const_mul, integral_indicator (hT'_meas k)]
    change (volume (T' k)).toReal⁻¹ * ∫ _x in T' k, (1 : ℝ) = 1
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, inv_mul_cancel₀ hT'_pos_r.ne']
  have hB_pos : ∀ k, 0 < volume (B (σ k)) := fun k ↦
    Metric.measure_ball_pos volume _ (by positivity)
  have hB_top : ∀ k, volume (B (σ k)) ≠ ∞ := fun _ ↦ measure_ball_lt_top.ne
  have hp_dom : ∀ k, ∀ᵐ g ∂volume,
      p k g ≤ C_dom / (volume (B (σ k))).toReal * (B (σ k)).indicator 1 g := fun k ↦
    Eventually.of_forall fun g ↦ by
      dsimp only [p]
      by_cases hg : g ∈ T' k
      · have hgB : g ∈ B (σ k) := hσ_sub k hg
        simp only [Set.indicator_of_mem hg, Set.indicator_of_mem hgB, Pi.one_apply, mul_one]
        have hT'_pos_r : 0 < (volume (T' k)).toReal :=
          ENNReal.toReal_pos (hT'_pos k).ne' (hT'_top k)
        have hB_pos_r : 0 < (volume (B (σ k))).toReal :=
          ENNReal.toReal_pos (hB_pos k).ne' (hB_top k)
        have hle_r : (volume (B (σ k))).toReal ≤ C_dom * (volume (T' k)).toReal := by
          have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT'_top k))
            (hvol_dom k)
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_dom_nn] at this
        rw [inv_le_iff_one_le_mul₀ hT'_pos_r, div_mul_eq_mul_div, one_le_div hB_pos_r]
        linarith
      · simp only [Set.indicator_of_notMem hg, mul_zero]
        exact mul_nonneg (div_nonneg hC_dom_nn ENNReal.toReal_nonneg)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hp_inv : ∀ h : Fin m → ℝ,
      Tendsto (fun k ↦ ∫ g, |p k (g + h) - p k g|) atTop (𝓝 0) := by
    intro h
    let φ : (Fin m → ℝ) → ℝ := A.indicator 1
    have hφ_int : Integrable φ volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hvolA_top)).integrable_indicator hmeas
    have hL1 :
        Tendsto (fun k ↦ ∫ x, ‖φ (x + (c (k + n₀))⁻¹ • h) - φ x‖)
          atTop (𝓝 0) := by
      have h_sub :
          Tendsto (fun k ↦ -((c (k + n₀))⁻¹ • h)) atTop (𝓝 (0 : Fin m → ℝ)) := by
        simpa [Function.comp_def, neg_zero] using
          ((tendsto_inv_atTop_zero.comp (hc.comp (tendsto_add_atTop_nat n₀))).smul_const h).neg
      have h1 := hφ_int.tendsto_integral_norm_translate_sub h_sub
      simp only [sub_neg_eq_add, sub_zero] at h1
      exact h1
    have hlim : Tendsto (fun k ↦ (volume A).toReal⁻¹ *
        ∫ x, ‖φ (x + (c (k + n₀))⁻¹ • h) - φ x‖) atTop (𝓝 0) := by
      simpa using hL1.const_mul (volume A).toReal⁻¹
    refine hlim.congr fun k ↦ ?_
    have hc1 : 0 < c (k + n₀) := zero_lt_one.trans_le (hn₀ _ (Nat.le_add_left n₀ k))
    have hvol_T' : (volume (T' k)).toReal = c (k + n₀) ^ m * (volume A).toReal := by
      dsimp [T']
      rw [Measure.addHaar_smul_of_nonneg volume hc1.le, Module.finrank_fin_fun, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hc1.le m)]
    have hfun : (fun g ↦ |p k (g + h) - p k g|) = fun g ↦ (volume (T' k)).toReal⁻¹ *
        |φ ((c (k + n₀))⁻¹ • g + (c (k + n₀))⁻¹ • h) -
          φ ((c (k + n₀))⁻¹ • g)| := by
      ext g
      have hmem : ∀ z : Fin m → ℝ,
          z ∈ T' k ↔ (c (k + n₀))⁻¹ • z ∈ A := fun z ↦ by
        simp only [T', Set.mem_smul_set]
        exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ by
            rw [← ha_eq, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]; exact ha,
          fun hz ↦ ⟨(c (k + n₀))⁻¹ • z, hz, by
            rw [smul_smul, mul_inv_cancel₀ hc1.ne', one_smul]⟩⟩
      have hind : ∀ z : Fin m → ℝ, (T' k).indicator (1 : (Fin m → ℝ) → ℝ) z =
          φ ((c (k + n₀))⁻¹ • z) := fun z ↦ by
        dsimp [φ]
        by_cases hz : z ∈ T' k
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hmem z).mp hz), Pi.one_apply,
            Pi.one_apply]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt (hmem z).mpr hz)]
      dsimp only [p]
      rw [hind (g + h), hind g, smul_add, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg volume
        (fun u ↦ |φ (u + (c (k + n₀))⁻¹ • h) - φ u|) hc1.le,
      Module.finrank_fin_fun, smul_eq_mul, hvol_T', mul_inv, mul_comm (c (k + n₀) ^ m)⁻¹,
      mul_assoc, ← mul_assoc (c (k + n₀) ^ m)⁻¹, inv_mul_cancel₀ (pow_pos hc1 m).ne',
      one_mul]
    rfl
  have havg_m := isPointwiseAveragingMeasureSeq_withDensity_of_dominated
    (fun _ ↦ measurableSet_ball) hB_pos hB_top (sq_nonneg _)
    (hasWeakTypeMaximalSetSeq_comp (hasWeakTypeMaximalSetSeq_dyadicBall m) σ)
    hp_meas hp_nn hp_int1 hC_dom_nn hp_dom hp_inv
  have hmeas_eq : (fun k ↦ volume.withDensity fun g ↦ ENNReal.ofReal (p k g)) =
      fun k ↦ (volume (T' k))⁻¹ • volume.restrict (T' k) := funext fun k ↦ by
    have hfun : (fun g ↦ ENNReal.ofReal (p k g)) =
        (T' k).indicator (fun _ ↦ (volume (T' k))⁻¹) := by
      ext g
      by_cases hg : g ∈ T' k
      · simp only [p, Set.indicator_of_mem hg, Pi.one_apply, mul_one]
        rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (hT'_pos k).ne' (hT'_top k)),
          ENNReal.ofReal_toReal (hT'_top k)]
      · simp [p, hg]
    rw [hfun, withDensity_indicator (hT'_meas k), withDensity_const]
  rw [hmeas_eq] at havg_m
  exact (isPointwiseAveragingSetSeq_iff_measureSeq hT'_ev).mpr havg_m

end Homothetic

/-! ### 4. Weighted Probability Densities: Concave and Rescaled Kernels -/

section WeightedDensities

/-- **Tempelman's Pointwise Ergodic Theorem for Concave Probability Densities**: let `(S n)`
be a monotone sequence of bounded measurable convex subsets of `Fin m → ℝ` containing balls
`Metric.ball (c n) (r n)` with `Tendsto r atTop atTop`, and let `p n` be measurable nonnegative
probability densities (`∫ x, p n x = 1`) vanishing outside `S n` and concave on `S n`. Then the
weighted probability measures `volume.withDensity (fun x ↦ ENNReal.ofReal (p n x))` form a
pointwise averaging sequence. -/
theorem isPointwiseAveragingMeasureSeq_withDensity_of_concave {m : ℕ}
    {S : ℕ → Set (Fin m → ℝ)} {c : ℕ → Fin m → ℝ} {r : ℕ → ℝ}
    {p : ℕ → (Fin m → ℝ) → ℝ}
    (hmono : Monotone S) (hconv : ∀ n, Convex ℝ (S n)) (hmeas : ∀ n, MeasurableSet (S n))
    (hbdd : ∀ n, Bornology.IsBounded (S n)) (hball : ∀ n, Metric.ball (c n) (r n) ⊆ S n)
    (hr : Tendsto r atTop atTop) (hconc : ∀ n, ConcaveOn ℝ (S n) (p n))
    (hp_meas : ∀ n, Measurable (p n)) (hp_nn : ∀ n x, 0 ≤ p n x)
    (hp_supp : ∀ n x, x ∉ S n → p n x = 0) (hp_int : ∀ n, ∫ x, p n x = 1) :
    IsPointwiseAveragingMeasureSeq.{u, 0}
      (fun n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p n x)) := by
  have hprob : ∀ᶠ n in atTop,
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p n x)) :=
    Eventually.of_forall fun n ↦
      isProbabilityMeasure_withDensity_ofReal volume (hp_nn n) (hp_int n)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hr.eventually_gt_atTop 0)
  refine isPointwiseAveragingMeasureSeq_of_shift n₀ hprob ?_
  have hind : ∀ n, (S n).indicator (p n) = p n := fun n ↦ funext fun x ↦ by
    by_cases hx : x ∈ S n
    · exact Set.indicator_of_mem hx (p n)
    · exact (Set.indicator_of_notMem hx (p n)).trans (hp_supp n x hx).symm
  have hp_setInt : ∀ n, ∫ x in S n, p n x = 1 := fun n ↦ by
    rw [← integral_indicator (hmeas n), hind n, hp_int n]
  refine isPointwiseAveragingMeasureSeq_withDensity_of_monotone_doubling
    (C := (8 * (max m 1 : ℕ) : ℝ) ^ m) (by positivity)
    (fun i j hij ↦ hmono (Nat.add_le_add_right hij n₀))
    (fun k ↦ hmeas _)
    (fun k ↦ (Metric.measure_ball_pos volume _ (hn₀ _ (Nat.le_add_left n₀ k))).trans_le
      (measure_mono (hball _)))
    (fun k ↦ isBounded_volume_ne_top' (hbdd _))
    (fun k ↦ volume_sub_self_le_of_convex (hconv _) (hbdd _)
      ((Metric.measure_ball_pos volume _ (hn₀ _ (Nat.le_add_left n₀ k))).trans_le
        (measure_mono (hball _))))
    (fun k ↦ hp_meas _) (fun k ↦ hp_nn _) (fun k ↦ hp_int _) (M := (2 : ℝ) ^ (m + 1))
    (by positivity)
    (fun k ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ S (k + n₀)
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        exact concave_density_le_of_integral_eq_one (hconv _) (hmeas _) (hbdd _)
          (hconc _) (fun y _ ↦ hp_nn _ y) (hp_setInt _) hx
      · rw [hp_supp _ x hx, Set.indicator_of_notMem hx, mul_zero])
    (fun h ↦ by
      have hlim := tendsto_integral_abs_indicator_sub_of_concave (l := atTop)
        (S := fun k ↦ S (k + n₀)) (p := fun k ↦ p (k + n₀))
        (c := fun k ↦ c (k + n₀)) (r := fun k ↦ r (k + n₀))
        (Eventually.of_forall fun k ↦ hconv _) (Eventually.of_forall fun k ↦ hmeas _)
        (Eventually.of_forall fun k ↦ hconc _) (Eventually.of_forall fun k ↦ hp_meas _)
        (Eventually.of_forall fun k x _ ↦ hp_nn _ x) (Eventually.of_forall fun k ↦ hp_setInt _)
        (Eventually.of_forall fun k ↦ hball _) (hr.comp (tendsto_add_atTop_nat n₀)) (-h)
      simpa only [hind, sub_neg_eq_add] using hlim)

/-- **Tempelman's Pointwise Ergodic Theorem for Rescaled Compactly Supported Densities**:
for any bounded, compactly supported, measurable nonnegative probability density
`p : (Fin m → ℝ) → ℝ` (`∫ x, p x = 1`) and any sequence `c : ℕ → ℝ` with
`Tendsto c atTop atTop`, the rescaled probability measures
`volume.withDensity (fun x ↦ ENNReal.ofReal (rescaleDensity (c n) p x))` form a pointwise
averaging sequence. -/
theorem isPointwiseAveragingMeasureSeq_withDensity_of_rescaleDensity {m : ℕ}
    {p : (Fin m → ℝ) → ℝ} {c : ℕ → ℝ} (hp_meas : Measurable p)
    (hp_nn : ∀ x, 0 ≤ p x)
    (hp_int : ∫ x, p x = 1) (hp_bdd : BddAbove (Set.range p)) (hp_supp : HasCompactSupport p)
    (hc : Tendsto c atTop atTop) :
    IsPointwiseAveragingMeasureSeq.{u, 0}
      (fun n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (rescaleDensity (c n) p x)) := by
  have hprob : ∀ᶠ n in atTop,
      IsProbabilityMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (rescaleDensity (c n) p x)) :=
    (hc.eventually_gt_atTop 0).mono fun n hn ↦ isProbabilityMeasure_withDensity_ofReal volume
      (fun x ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hn.le) m) (hp_nn _))
      ((integral_rescaleDensity hn p).trans hp_int)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hc.eventually_ge_atTop 1)
  refine isPointwiseAveragingMeasureSeq_of_shift n₀ hprob ?_
  obtain ⟨M₀, hM₀⟩ := hp_bdd
  let M : ℝ := max M₀ 0
  have _hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hp_le : ∀ x, p x ≤ M := fun x ↦ (hM₀ ⟨x, rfl⟩).trans (le_max_left M₀ 0)
  obtain ⟨R₀, hR₀⟩ := hp_supp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hp_zero : ∀ x, x ∉ Metric.ball (0 : Fin m → ℝ) R → p x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hxt ↦ hx <| by
      have hx' : ‖x‖ ≤ R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hxt
      simpa [Metric.mem_ball, dist_zero_right, R] using
        hx'.trans_lt (by linarith [le_max_left R₀ 0])
  let σ : ℕ → ℕ := fun k ↦ Nat.clog 2 ⌈c (k + n₀) * R⌉₊
  let B : ℕ → Set (Fin m → ℝ) := fun j ↦ Metric.ball (0 : Fin m → ℝ) ((2 : ℝ) ^ j)
  have hB_pos : ∀ k, 0 < volume (B (σ k)) := fun k ↦
    Metric.measure_ball_pos volume _ (by positivity)
  have hB_top : ∀ k, volume (B (σ k)) ≠ ∞ := fun _ ↦ measure_ball_lt_top.ne
  let C_dom : ℝ := M * (2 * R) ^ m * (volume (Metric.ball (0 : Fin m → ℝ) 1)).toReal
  have hC_dom_nn : 0 ≤ C_dom := by positivity
  have hp_int_l1 : Integrable p volume := integrable_of_integral_eq_one_aux hp_int
  have hp_dom : ∀ k, ∀ᵐ x ∂volume,
      rescaleDensity (c (k + n₀)) p x ≤
        C_dom / (volume (B (σ k))).toReal * (B (σ k)).indicator 1 x := fun k ↦
    Eventually.of_forall fun x ↦ by
      have hc1 : 1 ≤ c (k + n₀) := hn₀ _ (Nat.le_add_left n₀ k)
      have hc_pos : 0 < c (k + n₀) := zero_lt_one.trans_le hc1
      have hcR1 : 1 ≤ c (k + n₀) * R := hc1.trans (le_mul_of_one_le_right hc_pos.le hR1)
      have hpow_ge : c (k + n₀) * R ≤ (2 : ℝ) ^ σ k := (Nat.le_ceil _).trans
        (by exact_mod_cast Nat.le_pow_clog (by norm_num) ⌈c (k + n₀) * R⌉₊)
      have hpow_le : (2 : ℝ) ^ σ k ≤ 2 * (c (k + n₀) * R) := by
        rcases Nat.eq_zero_or_pos (σ k) with hk0 | hkpos
        · simp only [hk0, pow_zero]; linarith
        · have hlt : 2 ^ (σ k - 1) < ⌈c (k + n₀) * R⌉₊ := Nat.lt_of_not_ge fun hle ↦ by
            have h := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
            change σ k ≤ σ k - 1 at h; omega
          have hceil_lt := Nat.ceil_lt_add_one (zero_lt_one.trans_le hcR1).le
          have hcast :
              ((2 ^ (σ k - 1) : ℕ) : ℝ) + 1 ≤ (⌈c (k + n₀) * R⌉₊ : ℝ) := by
            exact_mod_cast hlt
          calc (2 : ℝ) ^ σ k = (2 : ℝ) ^ (σ k - 1) * 2 := by
                rw [← pow_succ, Nat.sub_add_cancel hkpos]
            _ ≤ 2 * (c (k + n₀) * R) := by push_cast at hcast; linarith
      by_cases hx : x ∈ B (σ k)
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        have hball_eq : volume (B (σ k)) =
            ENNReal.ofReal (((2 : ℝ) ^ σ k) ^ m) *
              volume (Metric.ball (0 : Fin m → ℝ) 1) := by
          have heq :
              B (σ k) = ((2 : ℝ) ^ σ k) • Metric.ball (0 : Fin m → ℝ) 1 :=
            Set.ext fun z ↦ by
            simp only [B, Metric.mem_ball, dist_zero_right, Set.mem_smul_set]
            refine ⟨fun hz ↦ ⟨((2 : ℝ) ^ σ k)⁻¹ • z, ?_,
                by rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩,
              fun ⟨y, hy, hyz⟩ ↦ by
                rw [← hyz, norm_smul, Real.norm_of_nonneg (by positivity)]
                exact (mul_lt_mul_of_pos_left hy (by positivity)).trans_eq (mul_one _)⟩
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact (mul_lt_mul_of_pos_left hz (by positivity)).trans_eq
              (inv_mul_cancel₀ (by positivity))
          rw [heq, Measure.addHaar_smul_of_nonneg volume (by positivity), Module.finrank_fin_fun]
        have hvol_le : (volume (B (σ k))).toReal ≤
            (2 * R) ^ m * c (k + n₀) ^ m *
              (volume (Metric.ball (0 : Fin m → ℝ) 1)).toReal := by
          rw [hball_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          have hp_le' : ((2 : ℝ) ^ σ k) ^ m ≤ (2 * R) ^ m * c (k + n₀) ^ m := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (hpow_le.trans_eq (by ring)) m
          exact mul_le_mul_of_nonneg_right hp_le' ENNReal.toReal_nonneg
        have hB_pos_r : 0 < (volume (B (σ k))).toReal :=
          ENNReal.toReal_pos (hB_pos k).ne' (hB_top k)
        calc rescaleDensity (c (k + n₀)) p x
            ≤ (c (k + n₀))⁻¹ ^ m * M := rescaleDensity_le_of_le hc_pos hp_le x
          _ ≤ C_dom / (volume (B (σ k))).toReal := by
              rw [le_div_iff₀ hB_pos_r]
              calc (c (k + n₀))⁻¹ ^ m * M * (volume (B (σ k))).toReal
                  ≤ (c (k + n₀))⁻¹ ^ m * M *
                      ((2 * R) ^ m * c (k + n₀) ^ m *
                        (volume (Metric.ball (0 : Fin m → ℝ) 1)).toReal) := by gcongr
                _ = C_dom := by
                    dsimp [C_dom]; rw [inv_pow]
                    field_simp [(pow_pos hc_pos m).ne']
      · rw [Set.indicator_of_notMem hx, mul_zero]
        have hnot_ball : (c (k + n₀))⁻¹ • x ∉ Metric.ball (0 : Fin m → ℝ) R := by
          simp only [B, Metric.mem_ball, dist_zero_right, not_lt, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)] at hx ⊢
          rw [← div_eq_inv_mul, le_div_iff₀ hc_pos]
          linarith
        simp [rescaleDensity_apply, hp_zero _ hnot_ball]
  refine isPointwiseAveragingMeasureSeq_withDensity_of_dominated
    (fun _ ↦ measurableSet_ball) hB_pos hB_top (sq_nonneg _)
    (hasWeakTypeMaximalSetSeq_comp (hasWeakTypeMaximalSetSeq_dyadicBall m) σ)
    (fun k ↦ measurable_const.mul (hp_meas.comp (measurable_const_smul (c (k + n₀))⁻¹)))
    (fun k x ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans
      (hn₀ _ (Nat.le_add_left n₀ k)))) m) (hp_nn _))
    (fun k ↦ (integral_rescaleDensity
      (zero_lt_one.trans_le (hn₀ _ (Nat.le_add_left n₀ k))) p).trans hp_int)
    hC_dom_nn hp_dom (fun h ↦ by
      have hlim := tendsto_integral_abs_rescaleDensity_sub hp_int_l1
        (hc.comp (tendsto_add_atTop_nat n₀)) (-h)
      simpa only [Function.comp_def, sub_neg_eq_add] using hlim)

end WeightedDensities

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness on `Fin m → ℝ`: growing symmetric hypercubes `[-(n + 1), n + 1]^m` form a
pointwise averaging (and hence $L^2$ mean averaging) sequence of sets with respect to `volume`. -/
theorem isPointwiseAveragingSetSeq_volume_hypercube (m : ℕ) :
    IsPointwiseAveragingSetSeq.{u, 0} volume
      (fun n : ℕ ↦ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-(n + 1 : ℝ)) (n + 1))) := by
  refine isPointwiseAveragingSetSeq_of_convex_ball_subset (c := fun _ ↦ 0)
    (r := fun n ↦ (n : ℝ) + 1) ?_
    (fun n ↦ convex_pi fun _ _ ↦ convex_Icc _ _)
    (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    (fun n ↦ isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) + 1, fun x hx ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ abs_le.mpr (hx i trivial)⟩)
    (fun n x hx i _ ↦ ?_)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  · intro i j hij x hx k _
    have hle : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨by linarith [(hx k trivial).1], by linarith [(hx k trivial).2]⟩
  · simp only [Metric.mem_ball, dist_zero_right] at hx
    have habs := abs_lt.mp ((norm_le_pi_norm x i).trans_lt hx)
    exact ⟨habs.1.le, habs.2.le⟩

/-- Positive witness on `Fin m → ℤ`: growing lattice balls
`latticePoints (Metric.ball 0 (n + 2))` form a pointwise averaging (and hence $L^2$ mean
averaging) sequence of sets with respect to `Measure.count`. -/
theorem isPointwiseAveragingSetSeq_count_latticeBall (m : ℕ) :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count
      (fun n : ℕ ↦ latticePoints (Metric.ball (0 : Fin m → ℝ) (n + 2))) :=
  isPointwiseAveragingSetSeq_latticePoints_of_convex
    (fun _ _ hij _ hk ↦ Metric.ball_subset_ball (by gcongr) hk)
    (fun n ↦ convex_ball (0 : Fin m → ℝ) (n + 2))
    (fun _ ↦ Metric.isBounded_ball) (fun _ ↦ Subset.rfl)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-- The symmetric tent density `x ↦ max (1 - |x 0|) 0` supported on
`[-1, 1] ⊆ Fin 1 → ℝ`. -/
@[expose] def tentDensity (x : Fin 1 → ℝ) : ℝ := max (1 - |x 0|) 0

lemma tentDensity_def (x : Fin 1 → ℝ) : tentDensity x = max (1 - |x 0|) 0 := rfl

@[grind =]
lemma tentDensity_apply (x : Fin 1 → ℝ) : tentDensity x = max (1 - |x 0|) 0 := rfl

/-- `tentDensity` is Borel measurable. -/
theorem measurable_tentDensity : Measurable tentDensity :=
  (continuous_const.sub (continuous_abs.comp (continuous_apply 0))).max continuous_const
    |>.measurable

/-- `tentDensity` is everywhere nonnegative. -/
theorem tentDensity_nonneg (x : Fin 1 → ℝ) : 0 ≤ tentDensity x := le_max_right _ _

/-- `tentDensity` is bounded above by `1`. -/
theorem tentDensity_le_one (x : Fin 1 → ℝ) : tentDensity x ≤ 1 :=
  max_le (sub_le_self 1 (abs_nonneg _)) zero_le_one

/-- `tentDensity` is compactly supported inside `[-1, 1] ⊆ Fin 1 → ℝ`. -/
theorem hasCompactSupport_tentDensity : HasCompactSupport tentDensity := by
  let Q : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsupp : Function.support tentDensity ⊆ Q := fun x hx i _ ↦ by
    rw [Fin.fin_one_eq_zero i]
    by_contra hnot
    have hgt : 1 < |x 0| := lt_of_not_ge fun hle ↦ hnot (abs_le.mp hle)
    exact hx (max_eq_right (by linarith))
  exact HasCompactSupport.of_support_subset_isCompact hQ_comp hsupp

/-- `tentDensity` integrates to `1` on `(Fin 1 → ℝ, volume)`. -/
theorem integral_tentDensity_eq_one : ∫ x : Fin 1 → ℝ, tentDensity x = 1 := by
  have heq : ∫ x : Fin 1 → ℝ, tentDensity x = ∫ t : ℝ, max (1 - |t|) 0 := by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have hfun : (fun x : Fin 1 → ℝ ↦ tentDensity x) =
        fun x ↦ (fun t : ℝ ↦ max (1 - |t|) 0) (e x) := rfl
    rw [hfun, ← hmp.integral_comp']
  rw [heq]
  have h_eq_ind : (fun t : ℝ ↦ max (1 - |t|) 0) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - |t|) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht, max_eq_left (sub_nonneg.mpr (abs_le.mpr ht))]
    · rw [Set.indicator_of_notMem ht, max_eq_right]
      have hgt : 1 < |t| := lt_of_not_ge fun hle ↦ ht (abs_le.mp hle)
      linarith
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (-1 : ℝ)) (b := 0) (c := 1) (f := fun t ↦ 1 - |t|)
    ((continuous_const.sub continuous_abs).intervalIntegrable _ _)
    ((continuous_const.sub continuous_abs).intervalIntegrable _ _)
  rw [h_eq_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), ← hadj]
  have hL : ∫ t in (-1 : ℝ)..0, (1 - |t|) = (1 : ℝ) / 2 := by
    have hc : Set.EqOn (fun t : ℝ ↦ 1 - |t|) (fun t ↦ 1 + t) (Set.uIcc (-1) 0) :=
        fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      dsimp only; rw [abs_of_nonpos ht.2, sub_neg_eq_add]
    rw [intervalIntegral.integral_congr hc]
    have hd :
        ∀ t ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun s : ℝ ↦ s + s * s / 2) (1 + t) t :=
      fun t _ ↦ by
        have hmul := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
        exact ((hasDerivAt_id t).add hmul).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  have hR : ∫ t in (0 : ℝ)..1, (1 - |t|) = (1 : ℝ) / 2 := by
    have hc : Set.EqOn (fun t : ℝ ↦ 1 - |t|) (fun t ↦ 1 - t) (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      dsimp only; rw [abs_of_nonneg ht.1]
    rw [intervalIntegral.integral_congr hc]
    have hd :
        ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s * s / 2) (1 - t) t :=
      fun t _ ↦ by
        have hmul := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
        exact ((hasDerivAt_id t).sub hmul).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  linarith

/-- Positive witness on `Fin 1 → ℝ`: the rescaled tent densities
`rescaleDensity (n + 1) tentDensity` form a pointwise averaging (and $L^2$ mean averaging) sequence
of probability measures on `Fin 1 → ℝ` (simultaneously witnessing both
`isPointwiseAveragingMeasureSeq_withDensity_of_rescaleDensity` and
`isPointwiseAveragingMeasureSeq_withDensity_of_concave`). -/
theorem isPointwiseAveragingMeasureSeq_withDensity_rescale_tent :
    IsPointwiseAveragingMeasureSeq.{u, 0}
      (fun n : ℕ ↦ volume.withDensity fun x ↦
        ENNReal.ofReal (rescaleDensity (n + 1 : ℝ) tentDensity x)) :=
  isPointwiseAveragingMeasureSeq_withDensity_of_rescaleDensity
    measurable_tentDensity tentDensity_nonneg integral_tentDensity_eq_one
    ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ tentDensity_le_one x⟩ hasCompactSupport_tentDensity
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-- Concavity of the rescaled tent densities `rescaleDensity (n + 1) tentDensity` on
`[-(n + 1), n + 1] ⊆ Fin 1 → ℝ`, confirming the active hypotheses of
`isPointwiseAveragingMeasureSeq_withDensity_of_concave`. -/
theorem concaveOn_rescaleDensity_tent (n : ℕ) :
    ConcaveOn ℝ (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-(n + 1 : ℝ)) (n + 1)))
      (rescaleDensity (n + 1 : ℝ) tentDensity) := by
  let S : Set (Fin 1 → ℝ) :=
    Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-(n + 1 : ℝ)) (n + 1))
  have hc_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine ⟨convex_pi fun _ _ ↦ convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h_inv_mem : ∀ z ∈ S,
      (n + 1 : ℝ)⁻¹ • z ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) :=
    fun z hz i _ ↦ by
      have hzi := hz i trivial
      simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by rw [← div_eq_inv_mul, le_div_iff₀ hc_pos]; linarith [hzi.1],
        by rw [← div_eq_inv_mul, div_le_iff₀ hc_pos]; linarith [hzi.2]⟩
  have hconc := concaveOn_tent_unitInterval.2 (h_inv_mem x hx) (h_inv_mem y hy) ha hb hab
  simp only [rescaleDensity_apply, pow_one, smul_add, smul_smul, smul_eq_mul]
  calc a * ((n + 1 : ℝ)⁻¹ * tentDensity ((n + 1 : ℝ)⁻¹ • x)) +
        b * ((n + 1 : ℝ)⁻¹ * tentDensity ((n + 1 : ℝ)⁻¹ • y))
      = (n + 1 : ℝ)⁻¹ * (a * max (1 - |((n + 1 : ℝ)⁻¹ • x) 0|) 0 +
          b * max (1 - |((n + 1 : ℝ)⁻¹ • y) 0|) 0) := by
          simp only [tentDensity_apply]; ring
    _ ≤ (n + 1 : ℝ)⁻¹ *
          tentDensity (((n + 1 : ℝ)⁻¹ * a) • x + ((n + 1 : ℝ)⁻¹ * b) • y) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc_pos.le)
          simpa only [smul_eq_mul, smul_add, smul_smul, tentDensity_apply,
            mul_comm (n + 1 : ℝ)⁻¹] using hconc

end Witnesses

end PaperLib.MeasureTheory
