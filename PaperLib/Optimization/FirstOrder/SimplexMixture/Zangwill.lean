/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SimplexMixture.MultiplicativeIter

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.Ultrafilter

/-!
# Zangwill Global Convergence, Boundary Zero Convergence, and Hybrid Alternating Ascent

Global convergence theory for simplex mixture log-likelihood maximization built on
`PaperLib.Optimization.FirstOrder.SimplexMixture.Basic` and
`PaperLib.Optimization.FirstOrder.SimplexMixture.MultiplicativeIter`:

1. **Zangwill global convergence theorems**: general set-valued (`zangwill_clusterPt_of_isCompact`)
   and continuous (`zangwill_clusterPt_of_continuousOn`, `zangwill_tendsto_of_isCompact`) Zangwill
   theorems on compact sets in arbitrary/Hausdorff topological spaces.
2. **Discrete Ostrowski convergence and Peters–Walker global convergence**: discrete ball-locking
   for finite cluster sets (`tendsto_of_isCompact_dist_tendsto_zero_of_finite_clusterPt`), boundary
   zero convergence to `IsMixtureKKT`, finiteness of `psiBar` fixed points under injectivity, and
   full convergence of `psiBarIter`.
3. **Continuous boundary-escaping ascent and hybrid alternating iteration**: `simplexAscentStep`
   with quantitative quadratic ascent bound and strict increase outside `IsMixtureKKT`, and global
   convergence of `hybridAlternatingIter` from arbitrary active-positive distributions (including
   simplex boundary faces).
4. **Nontrivial binary contraction and boundary-escape witnesses**: explicit `8 / 9` contraction on
   `diagMixKernel`, convergence of `psiBarIter` to the boundary optimum `(1, 0)` of
   `boundaryMixKernel`, boundary trap `(0, 1)` of pure `psiBarIter`, and escape of
   `hybridAlternatingIter`.

## Main definitions

- `PaperLib.Optimization.SimplexMixture.simplexAscentStep`: continuous boundary-escaping
  projected gradient ascent step on the probability simplex.
- `PaperLib.Optimization.SimplexMixture.hybridAlternatingIter`: alternating hybrid iteration
  applying `simplexAscentStep` on even steps and `psiBar` on odd steps.
- `PaperLib.Optimization.SimplexMixture.boundaryMixKernel`: asymmetric binary mixture kernel
  `[[2, 1], [3, 1]]` with boundary KKT optimum `(1, 0)` and non-KKT fixed point `(0, 1)`.

## Main results

- `PaperLib.Optimization.SimplexMixture.zangwill_clusterPt_of_isCompact`,
  `PaperLib.Optimization.SimplexMixture.zangwill_clusterPt_of_continuousOn`,
  `PaperLib.Optimization.SimplexMixture.zangwill_tendsto_of_isCompact`,
  `PaperLib.Optimization.SimplexMixture.tendsto_of_isCompact_dist_tendsto_zero_of_finite_clusterPt`.
- `PaperLib.Optimization.SimplexMixture.isMixtureKKT_of_tendsto_psiBarIter`,
  `PaperLib.Optimization.SimplexMixture.finite_fixedPoints_psiBar`,
  `PaperLib.Optimization.SimplexMixture.exists_tendsto_psiBarIter_fixedPoint`,
  `PaperLib.Optimization.SimplexMixture.tendsto_psiBarIter_of_pos`.
- `PaperLib.Optimization.SimplexMixture.continuousOn_simplexAscentStep`,
  `PaperLib.Optimization.SimplexMixture.isProbDist_simplexAscentStep`,
  `PaperLib.Optimization.SimplexMixture.linearResponse_simplexAscentStep_pos_and_ge`,
  `PaperLib.Optimization.SimplexMixture.mixtureLogLik_lt_simplexAscentStep_of_not_isMixtureKKT`,
  `PaperLib.Optimization.SimplexMixture.mapClusterPt_isMixtureKKT_hybridAlternatingIter_even`,
  `PaperLib.Optimization.SimplexMixture.tendsto_hybridAlternatingIter_of_injective`.
- `PaperLib.Optimization.SimplexMixture.diagMixKernel_half_id_sub_petersWalkerQ`,
  `PaperLib.Optimization.SimplexMixture.isMixtureKKT_boundaryMixKernel_one`,
  `PaperLib.Optimization.SimplexMixture.psiBarIter_boundaryMixKernel_zero`,
  `PaperLib.Optimization.SimplexMixture.tendsto_psiBarIter_boundaryMixKernel_half`,
  `PaperLib.Optimization.SimplexMixture.tendsto_hybridAlternatingIter_boundaryMixKernel_zero`.

## References

- C. F. Jeff Wu, *On the Convergence Properties of the EM Algorithm*,
  The Annals of Statistics (1983), DOI: 10.1214/aos/1176346060.
- Bruce G. Lindsay, *The Geometry of Mixture Likelihoods: A General Theory*,
  The Annals of Statistics (1983), DOI: 10.1214/aos/1176346059.
- Geoffrey McLachlan and David Peel, *Finite Mixture Models*, John Wiley & Sons (2000),
  DOI: 10.1002/0471721182.
- Jorge M. Nocedal and Stephen J. Wright, *Numerical Optimization*, Springer (2006),
  DOI: 10.1007/978-0-387-40065-5.
-/

public section

open Filter Finset ProbabilityTheory
open scoped Topology

namespace PaperLib.Optimization.SimplexMixture

/-! ### Zangwill global convergence and discrete Ostrowski theorem -/

section ZangwillAndBoundary

/-- **Zangwill global convergence theorem (set-valued closed-graph form)** on compact sets in an
arbitrary topological space: every cluster point of a monotone orbit inside compact `K` belongs to
the stationary set `Ω`. -/
theorem zangwill_clusterPt_of_isCompact {X : Type*} [TopologicalSpace X] {K Ω : Set X}
    (hK : IsCompact K) (A : X → Set X) (f : X → ℝ)
    (hA_closed : IsClosed {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 ∈ A p.1})
    (hf_cont : ContinuousOn f K)
    (hstrict : ∀ a ∈ K, a ∉ Ω → ∀ b ∈ A a, f a < f b)
    {x : ℕ → X} (hx_mem : ∀ᶠ s in atTop, x s ∈ K)
    (hx_step : ∀ᶠ s in atTop, x (s + 1) ∈ A (x s))
    (hf_mono : Monotone (f ∘ x))
    {z : X} (hz_mem : z ∈ K) (hz : MapClusterPt z atTop x) : z ∈ Ω := by
  by_contra hzΩ
  obtain ⟨u, hu_le, hu_lim⟩ := mapClusterPt_iff_ultrafilter.mp hz
  have hu_tend : Tendsto x u (𝓝 z) := hu_lim
  have hu_shift_le : (u.map (fun s ↦ s + 1) : Filter ℕ) ≤ atTop :=
    (tendsto_add_atTop_nat 1).mono_left hu_le
  have hu_mem : ∀ᶠ s in u, x s ∈ K := hu_le hx_mem
  have hu_mem1 : ∀ᶠ s in u, x (s + 1) ∈ K := hu_shift_le hx_mem
  have hu_step : ∀ᶠ s in u, x (s + 1) ∈ A (x s) := hu_le hx_step
  have hmem_map1 : K ∈ u.map (fun s ↦ x (s + 1)) := hu_mem1
  obtain ⟨z', hz'_mem, hz'_lim⟩ := hK.ultrafilter_le_nhds' (u.map (fun s ↦ x (s + 1))) hmem_map1
  have hu_tend1 : Tendsto (fun s ↦ x (s + 1)) u (𝓝 z') := hz'_lim
  have hpair_tend : Tendsto (fun s ↦ (x s, x (s + 1))) u (𝓝 (z, z')) := by
    rw [nhds_prod_eq]; exact hu_tend.prodMk hu_tend1
  have hpair_ev : ∀ᶠ s in u, (x s, x (s + 1)) ∈ {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 ∈ A p.1} := by
    filter_upwards [hu_mem, hu_mem1, hu_step] with s hs hs1 hst
    exact ⟨hs, hs1, hst⟩
  have hpair_mem : (z, z') ∈ {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 ∈ A p.1} :=
    hA_closed.mem_of_tendsto hpair_tend hpair_ev
  have hbdd : BddAbove (Set.range (f ∘ x)) := by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hf_cont).bddAbove
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx_mem
    refine ⟨M, ?_⟩
    rintro _ ⟨s, rfl⟩
    rcases le_or_gt N s with hs | hs
    · exact hM ⟨x s, hN s hs, rfl⟩
    · exact (hf_mono hs.le).trans (hM ⟨x N, hN N le_rfl, rfl⟩)
  have hL := tendsto_atTop_ciSup hf_mono hbdd
  have hfx_u : Tendsto (fun s ↦ f (x s)) u (𝓝 (⨆ s, f (x s))) := hL.mono_left hu_le
  have hfx1_u : Tendsto (fun s ↦ f (x (s + 1))) u (𝓝 (⨆ s, f (x s))) :=
    (hL.comp (tendsto_add_atTop_nat 1)).mono_left hu_le
  have hfz : Tendsto (fun s ↦ f (x s)) u (𝓝 (f z)) :=
    (hf_cont z hz_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hu_tend hu_mem)
  have hfz' : Tendsto (fun s ↦ f (x (s + 1))) u (𝓝 (f z')) :=
    (hf_cont z' hz'_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hu_tend1 hu_mem1)
  have hfz_eq : f z = ⨆ s, f (x s) := tendsto_nhds_unique hfz hfx_u
  have hfz'_eq : f z' = ⨆ s, f (x s) := tendsto_nhds_unique hfz' hfx1_u
  have hstrict_lt := hstrict z hz_mem hzΩ z' hpair_mem.2.2
  linarith

/-- **Zangwill global convergence theorem (continuous single-valued map)** on compact sets in a
Hausdorff space. -/
theorem zangwill_clusterPt_of_continuousOn {X : Type*} [TopologicalSpace X] [T2Space X]
    {K Ω : Set X} (hK : IsCompact K) (T : X → X) (f : X → ℝ)
    (hT_cont : ContinuousOn T K) (hf_cont : ContinuousOn f K)
    (hstrict : ∀ a ∈ K, a ∉ Ω → f a < f (T a))
    {x : ℕ → X} (hx_mem : ∀ᶠ s in atTop, x s ∈ K)
    (hx_step : ∀ᶠ s in atTop, x (s + 1) = T (x s))
    (hf_mono : Monotone (f ∘ x))
    {z : X} (hz_mem : z ∈ K) (hz : MapClusterPt z atTop x) : z ∈ Ω := by
  let A : X → Set X := fun a ↦ {T a}
  have hA_closed : IsClosed {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 ∈ A p.1} := by
    have hK2 : IsClosed (K ×ˢ K) := hK.isClosed.prod hK.isClosed
    have hcont : ContinuousOn (fun p : X × X ↦ (T p.1, p.2)) (K ×ˢ K) :=
      (hT_cont.comp continuousOn_fst (fun p (hp : p ∈ K ×ˢ K) ↦ hp.1)).prodMk continuousOn_snd
    have hpre := hcont.preimage_isClosed_of_isClosed hK2 isClosed_diagonal
    convert hpre using 1
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
      Set.mem_diagonal_iff, A, Set.mem_singleton_iff, eq_comm]
    tauto
  refine zangwill_clusterPt_of_isCompact hK A f hA_closed hf_cont
    (fun a ha hΩ b hb ↦ by rcases Set.mem_singleton_iff.mp hb with rfl; exact hstrict a ha hΩ)
    hx_mem (by simpa [A] using hx_step) hf_mono hz_mem hz

/-- **Zangwill full sequence convergence** when the stationary set inside compact `K` consists of
a unique target `xStar`. -/
theorem zangwill_tendsto_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {K Ω : Set X} (hK : IsCompact K) (T : X → X) (f : X → ℝ)
    (hT_cont : ContinuousOn T K) (hf_cont : ContinuousOn f K)
    (hstrict : ∀ a ∈ K, a ∉ Ω → f a < f (T a))
    {x : ℕ → X} (hx_mem : ∀ᶠ s in atTop, x s ∈ K)
    (hx_step : ∀ᶠ s in atTop, x (s + 1) = T (x s))
    (hf_mono : Monotone (f ∘ x))
    {xStar : X} (hunique : ∀ z ∈ K, z ∈ Ω → z = xStar) :
    Tendsto x atTop (𝓝 xStar) :=
  hK.tendsto_nhds_of_unique_mapClusterPt hx_mem fun z hz_mem hz ↦
    hunique z hz_mem (zangwill_clusterPt_of_continuousOn hK T f hT_cont hf_cont hstrict
      hx_mem hx_step hf_mono hz_mem hz)

/-- **Discrete Ostrowski convergence theorem**: any sequence in a compact set `K` of a metric
space whose successive steps satisfy `dist (x (s + 1)) (x s) → 0` and whose cluster points in `K`
lie in a finite set `S` converges to some point `xStar ∈ S`. -/
theorem tendsto_of_isCompact_dist_tendsto_zero_of_finite_clusterPt {X : Type*} [MetricSpace X]
    {K S : Set X} (hK : IsCompact K) (hS_fin : S.Finite) {x : ℕ → X}
    (hx_mem : ∀ᶠ s in atTop, x s ∈ K)
    (hstep : Tendsto (fun s ↦ dist (x (s + 1)) (x s)) atTop (𝓝 0))
    (hcluster : ∀ z ∈ K, MapClusterPt z atTop x → z ∈ S) :
    ∃ xStar ∈ S, Tendsto x atTop (𝓝 xStar) := by
  let C : Set X := {z ∈ K | MapClusterPt z atTop x}
  have hC_ne : C.Nonempty := by
    obtain ⟨u, hu_le⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
    have hmem : K ∈ u.map x := hu_le hx_mem
    obtain ⟨z, hz_mem, hz_lim⟩ := hK.ultrafilter_le_nhds' (u.map x) hmem
    exact ⟨z, hz_mem, mapClusterPt_iff_ultrafilter.mpr ⟨u, hu_le, hz_lim⟩⟩
  obtain ⟨xStar, hxStar⟩ := hC_ne
  have hC_sub_S : C ⊆ S := fun z hz ↦ hcluster z hz.1 hz.2
  have hC_fin : C.Finite := hS_fin.subset hC_sub_S
  have hC_sub : ∀ z ∈ C, z = xStar := fun z hz ↦ by
    classical
    by_contra hne
    have hsep : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ C, y ≠ xStar → 3 * r ≤ dist xStar y := by
      let F : Finset X := hC_fin.toFinset.erase xStar
      have hF_ne : F.Nonempty := ⟨z, Finset.mem_erase.mpr ⟨hne, hC_fin.mem_toFinset.mpr hz⟩⟩
      let m := F.inf' hF_ne (fun y ↦ dist xStar y)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hF_ne).mpr fun y hy ↦
        dist_pos.mpr (Finset.mem_erase.mp hy).1.symm
      refine ⟨m / 3, by positivity, fun y hy hyne ↦ ?_⟩
      have hyF : y ∈ F := Finset.mem_erase.mpr ⟨hyne, hC_fin.mem_toFinset.mpr hy⟩
      have hle := Finset.inf'_le (fun y ↦ dist xStar y) hyF
      linarith
    obtain ⟨r, hr_pos, hr_sep⟩ := hsep
    let A : Set X := {y ∈ K | r ≤ dist xStar y ∧ dist xStar y ≤ 2 * r}
    have hA_closed : IsClosed A := hK.isClosed.inter
      ((isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
        (isClosed_le (continuous_const.dist continuous_id) continuous_const))
    have hC_sub_Ac : C ⊆ Aᶜ := fun y hy hyA ↦ by
      by_cases hyx : y = xStar
      · subst hyx; simp only [A, Set.mem_ofPred_eq, dist_self] at hyA; linarith
      · have := hr_sep y hy hyx; simp only [A, Set.mem_ofPred_eq] at hyA; linarith
    have hev_notA : ∀ᶠ s in atTop, x s ∉ A := by
      by_contra hnot
      have hfreq : ∃ᶠ s in atTop, x s ∈ K ∩ A := by
        rw [Filter.frequently_atTop]
        intro N
        have hnot' : ¬ ∀ᶠ s in atTop, x s ∉ A := hnot
        rw [Filter.not_eventually, Filter.frequently_atTop] at hnot'
        obtain ⟨M, hM⟩ := eventually_atTop.mp hx_mem
        obtain ⟨s, hs, hsA⟩ := hnot' (max N M)
        exact ⟨s, (le_max_left N M).trans hs, hM s ((le_max_right N M).trans hs),
          not_not.mp hsA⟩
      obtain ⟨y, hyKA, hyC⟩ := (hK.inter_right hA_closed).exists_mapClusterPt_of_frequently hfreq
      exact hC_sub_Ac ⟨hyKA.1, hyC⟩ hyKA.2
    have hev_step : ∀ᶠ s in atTop, dist (x (s + 1)) (x s) < r := hstep (Iio_mem_nhds hr_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_mem.and (hev_notA.and hev_step))
    have hfreq : ∃ᶠ s in atTop, dist xStar (x s) < r :=
      (hxStar.2.frequently (Metric.ball_mem_nhds xStar hr_pos)).mono fun s hs ↦ by
        simpa [Metric.mem_ball, dist_comm] using hs
    obtain ⟨s₀, hs₀N, hs₀_ball⟩ := hfreq.forall_exists_of_atTop N
    have hstay : ∀ k : ℕ, dist xStar (x (s₀ + k)) < r := fun k ↦ by
      induction k with
      | zero => simpa using hs₀_ball
      | succ k ih =>
          have hk := hN (s₀ + k + 1) (by omega)
          have hstepk := (hN (s₀ + k) (by omega)).2.2
          have htri : dist xStar (x (s₀ + k + 1)) < 2 * r := by
            calc
              dist xStar (x (s₀ + k + 1))
                  ≤ dist xStar (x (s₀ + k)) + dist (x (s₀ + k + 1)) (x (s₀ + k)) :=
                    by rw [dist_comm (x (s₀ + k + 1)) (x (s₀ + k))]; exact dist_triangle ..
              _ < r + r := add_lt_add ih hstepk
              _ = 2 * r := by ring
          by_contra! hge
          exact hk.2.1 ⟨hk.1, hge, htri.le⟩
    have hfreq_z : ∃ᶠ s in atTop, dist z (x s) < r :=
      (hz.2.frequently (Metric.ball_mem_nhds z hr_pos)).mono fun s hs ↦ by
        simpa [Metric.mem_ball, dist_comm] using hs
    obtain ⟨s₁, hs₁, hs₁_ball⟩ := hfreq_z.forall_exists_of_atTop s₀
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs₁
    have hz_ball := hstay k
    have h3 : 3 * r ≤ dist xStar z := hr_sep z hz hne
    have htri := dist_triangle xStar (x (s₀ + k)) z
    rw [dist_comm (x (s₀ + k)) z] at htri
    linarith
  exact ⟨xStar, hC_sub_S hxStar, hK.tendsto_nhds_of_unique_mapClusterPt hx_mem fun z hz1 hz2 ↦
    hC_sub z ⟨hz1, hz2⟩⟩

/-! ### Boundary zero convergence and Peters–Walker global convergence -/

section SimplexConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private lemma isOpen_activeNeZeroResponse [Finite κ] (K : κ → ι → ℝ) (w : κ → ℝ) :
    IsOpen {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} := by
  rw [show {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} =
      ⋂ i : κ, {p : ι → ℝ | w i ≠ 0 → linearResponse K p i ≠ 0} by ext; simp]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · simpa [hwi] using (continuous_linearResponse K i).isOpen_preimage _ isOpen_ne

/-- **Boundary zero convergence**: if `psiBarIter K w p₀` starts from a strictly positive
distribution (`∀ j, 0 < p₀ j`) and converges to `pStar`, then `IsMixtureKKT K w pStar`. -/
theorem isMixtureKKT_of_tendsto_psiBarIter (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ pStar : ι → ℝ} (hp₀ : IsProbDist p₀)
    (hp₀_pos : ∀ j, 0 < p₀ j) (hp₀_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i)
    (htend : Tendsto (psiBarIter K w p₀) atTop (𝓝 pStar)) : IsMixtureKKT K w pStar := by
  have hcomp := isCompact_ascentLevelSet K hw_nn hK_nn p₀
  have hpStar_mem : pStar ∈ ascentLevelSet K w p₀ :=
    hcomp.isClosed.mem_of_tendsto htend (Eventually.of_forall fun s ↦
      psiBarIter_mem_ascentLevelSet K hw_nn hw_sum hK_nn hp₀ hp₀_resp s)
  obtain ⟨hpStar_prob, hpStar_resp, _⟩ := mem_ascentLevelSet_iff.mp hpStar_mem
  have hnhds : {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} ∈ 𝓝 pStar :=
    (isOpen_activeNeZeroResponse K w).mem_nhds fun i hi ↦ (hpStar_resp i hi).ne'
  have hcont_bar : ContinuousAt (psiBar K w) pStar :=
    (continuousOn_psiBar K w).continuousAt hnhds
  have htend_succ : Tendsto (fun s ↦ psiBar K w (psiBarIter K w p₀ s)) atTop (𝓝 pStar) := by
    simpa only [Function.comp_def, psiBarIter_succ] using htend.comp (tendsto_add_atTop_nat 1)
  have hfix : psiBar K w pStar = pStar :=
    tendsto_nhds_unique (hcont_bar.tendsto.comp htend) htend_succ
  rw [isMixtureKKT_iff]
  refine ⟨hpStar_prob, fun j ↦ ?_, (psiBar_eq_self_iff K w hpStar_prob.nonneg).mp hfix⟩
  by_contra! hgt
  have hex_obs : ∃ i₀ : κ, 0 < w i₀ ∧ 0 < K i₀ j := by
    by_contra! hno
    have hzero : psiCoord K w pStar j = 0 := by
      rw [psiCoord_apply, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hw_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
        have hK0 : K i j = 0 := le_antisymm (hno i hw_pos) (hK_nn i j)
        simp [hK0]
    linarith
  obtain ⟨i₀, hwi₀, hKi₀j⟩ := hex_obs
  have hpos_all : ∀ s : ℕ, 0 < psiBarIter K w p₀ s j := fun s ↦ by
    induction s with
    | zero => simpa only [psiBarIter_zero] using hp₀_pos j
    | succ s ih =>
        have hs := isProbDist_and_pos_psiBarIter K hw_nn hw_sum hK_nn hp₀ hp₀_resp s
        have hpsi_s : 0 < psiCoord K w (psiBarIter K w p₀ s) j := by
          rw [psiCoord_apply]
          refine mul_pos (inv_pos.mpr hw_sum) (lt_of_lt_of_le
            (mul_pos hwi₀ (div_pos hKi₀j (hs.2 i₀ hwi₀.ne')))
            (Finset.single_le_sum
              (f := fun i ↦ w i * (K i j / linearResponse K (psiBarIter K w p₀ s) i))
              (fun i _ ↦ by
                by_cases hwi : w i = 0
                · rw [hwi, zero_mul]
                · exact mul_nonneg (hw_nn i) (div_nonneg (hK_nn i j) (hs.2 i hwi).le))
              (Finset.mem_univ i₀)))
        simpa [psiBarIter_succ, psiBar_apply] using mul_pos ih hpsi_s
  have hcont_psi : ContinuousAt (fun p : ι → ℝ ↦ psiCoord K w p j) pStar :=
    (continuousOn_psiCoord K w j).continuousAt hnhds
  have hev_gt : ∀ᶠ s in atTop, 1 < psiCoord K w (psiBarIter K w p₀ s) j :=
    (hcont_psi.tendsto.comp htend) (Ioi_mem_nhds hgt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_gt
  have hmono_tail : ∀ k : ℕ, psiBarIter K w p₀ N j ≤ psiBarIter K w p₀ (N + k) j := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        rw [← add_assoc, psiBarIter_succ, psiBar_apply]
        have hgt1 := hN (N + k) (Nat.le_add_right N k)
        exact ih.trans (le_mul_of_one_le_right (hpos_all (N + k)).le hgt1.le)
  have hpStarj_pos : 0 < pStar j := by
    have htend_j : Tendsto (fun k ↦ psiBarIter K w p₀ (N + k) j) atTop (𝓝 (pStar j)) := by
      have hshift : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
        simpa [add_comm] using tendsto_add_atTop_nat N
      exact (continuous_apply j).continuousAt.tendsto.comp (htend.comp hshift)
    exact lt_of_lt_of_le (hpos_all N) (ge_of_tendsto htend_j (Eventually.of_forall hmono_tail))
  have heq1 := (psiBar_eq_self_iff K w hpStar_prob.nonneg).mp hfix j hpStarj_pos
  linarith

/-- Under weighted injectivity of `linearResponse K` on `zeroSumSubspace ι`, the fixed-point
set `{p ∈ ascentLevelSet K w p₀ | psiBar K w p = p}` is finite (at most one fixed point per
support face). -/
theorem finite_fixedPoints_psiBar (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0)
    (p₀ : ι → ℝ) :
    {p ∈ ascentLevelSet K w p₀ | psiBar K w p = p}.Finite := by
  classical
  let supp : (ι → ℝ) → Finset ι := fun p ↦ Finset.univ.filter (fun j ↦ 0 < p j)
  refine Set.Finite.of_finite_image (Set.finite_univ.subset (Set.subset_univ _))
    (f := supp) ?_
  intro p₁ hp₁ p₂ hp₂ hsupp
  have hvi : ∀ a b : ι → ℝ, a ∈ ascentLevelSet K w p₀ → b ∈ ascentLevelSet K w p₀ →
      psiBar K w a = a → supp a = supp b →
      ∑ j, (b j - a j) * psiCoord K w a j = 0 := fun a b ha hb hfix hab ↦ by
    obtain ⟨ha_prob, _, _⟩ := mem_ascentLevelSet_iff.mp ha
    obtain ⟨hb_prob, _, _⟩ := mem_ascentLevelSet_iff.mp hb
    have ha_one : ∀ j, 0 < a j → psiCoord K w a j = 1 :=
      (psiBar_eq_self_iff K w ha_prob.nonneg).mp hfix
    have hzero : ∀ j, a j = 0 → b j = 0 := fun j haj ↦ by
      by_contra hbj
      have hmem_b : j ∈ supp b := Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, lt_of_le_of_ne (hb_prob.nonneg j) (Ne.symm hbj)⟩
      rw [← hab, Finset.mem_filter] at hmem_b
      linarith [hmem_b.2]
    have hterm : ∀ j, (b j - a j) * psiCoord K w a j = b j - a j := fun j ↦ by
      rcases (ha_prob.nonneg j).eq_or_lt with hj0 | hjpos
      · simp [← hj0, hzero j hj0.symm]
      · rw [ha_one j hjpos, mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, ha_prob.sum_eq_one, hb_prob.sum_eq_one, sub_self]
  obtain ⟨hp₁_prob, hp₁_resp, _⟩ := mem_ascentLevelSet_iff.mp hp₁.1
  obtain ⟨hp₂_prob, hp₂_resp, _⟩ := mem_ascentLevelSet_iff.mp hp₂.1
  have h12 := mixtureLogLik_sub_le_weighted_sum K hw_nn hw_sum.ne' hp₁_resp hp₂_resp
  have h21 := mixtureLogLik_sub_le_weighted_sum K hw_nn hw_sum.ne' hp₂_resp hp₁_resp
  rw [hvi p₁ p₂ hp₁.1 hp₂.1 hp₁.2 hsupp, mul_zero] at h12
  rw [hvi p₂ p₁ hp₂.1 hp₁.1 hp₂.2 hsupp.symm, mul_zero] at h21
  have heq_tan : mixtureLogLik K w p₂ - mixtureLogLik K w p₁ =
      (∑ i, w i) * ∑ j, (p₂ j - p₁ j) * psiCoord K w p₁ j := by
    rw [hvi p₁ p₂ hp₁.1 hp₂.1 hp₁.2 hsupp, mul_zero]; linarith
  have hlin_eq := (mixtureLogLik_sub_eq_weighted_sum_iff K hw_nn hw_sum.ne'
    hp₁_resp hp₂_resp).mp heq_tan
  have hu0 : ∑ j, (p₂ - p₁) j = 0 := by
    simp [Finset.sum_sub_distrib, hp₁_prob.sum_eq_one, hp₂_prob.sum_eq_one]
  exact (sub_eq_zero.mp (hinj (p₂ - p₁) hu0 fun i hi ↦ by
    rw [linearResponse_sub, sub_eq_zero]; exact hlin_eq i hi)).symm

/-- **Global fixed-point convergence of `psiBarIter`** from any active-positive starting
distribution under weighted injectivity of `linearResponse K`. -/
theorem exists_tendsto_psiBarIter_fixedPoint (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0)
    {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀) (hp₀_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) :
    ∃ pStar ∈ ascentLevelSet K w p₀,
      psiBar K w pStar = pStar ∧ Tendsto (psiBarIter K w p₀) atTop (𝓝 pStar) := by
  have hcomp := isCompact_ascentLevelSet K hw_nn hK_nn p₀
  have hS_fin := finite_fixedPoints_psiBar K hw_nn hw_sum hinj p₀
  have hx_mem : ∀ᶠ s in atTop, psiBarIter K w p₀ s ∈ ascentLevelSet K w p₀ :=
    Eventually.of_forall (psiBarIter_mem_ascentLevelSet K hw_nn hw_sum hK_nn hp₀ hp₀_resp)
  have hstep : Tendsto (fun s ↦ dist (psiBarIter K w p₀ (s + 1)) (psiBarIter K w p₀ s))
      atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_psiBarIter_succ_sub_zero K hw_nn hw_sum hK_nn hp₀ hp₀_resp
  have hcluster : ∀ z ∈ ascentLevelSet K w p₀,
      MapClusterPt z atTop (psiBarIter K w p₀) →
      z ∈ {p ∈ ascentLevelSet K w p₀ | psiBar K w p = p} := fun z hz_mem hz ↦ by
    refine ⟨hz_mem, ?_⟩
    exact zangwill_clusterPt_of_continuousOn hcomp (psiBar K w) (mixtureLogLik K w)
      ((continuousOn_psiBar K w).mono fun p hp i hi ↦
        ((mem_ascentLevelSet_iff.mp hp).2.1 i hi).ne')
      ((continuousOn_mixtureLogLik K w).mono fun p hp i hi ↦
        ((mem_ascentLevelSet_iff.mp hp).2.1 i hi).ne')
      (Ω := {p | psiBar K w p = p})
      (fun a ha hne ↦ mixtureLogLik_lt_mixtureLogLik_psiBar_of_ne K hw_nn hw_sum hK_nn
        (mem_ascentLevelSet_iff.mp ha).1 (mem_ascentLevelSet_iff.mp ha).2.1 hne)
      hx_mem (Eventually.of_forall (psiBarIter_succ K w p₀))
      (mixtureLogLik_psiBarIter_mono K hw_nn hw_sum hK_nn hp₀ hp₀_resp)
      hz_mem hz
  obtain ⟨pStar, hpStar_mem, hpStar_tend⟩ :=
    tendsto_of_isCompact_dist_tendsto_zero_of_finite_clusterPt hcomp hS_fin hx_mem hstep hcluster
  exact ⟨pStar, hpStar_mem.1, hpStar_mem.2, hpStar_tend⟩

/-- **Global KKT convergence of `psiBarIter` from interior starts** under weighted injectivity of
`linearResponse K`. -/
theorem tendsto_psiBarIter_of_pos (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0)
    {p₀ pStar : ι → ℝ} (hp₀ : IsProbDist p₀) (hp₀_pos : ∀ j, 0 < p₀ j)
    (hp₀_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i)
    (hkkt : IsMixtureKKT K w pStar) (hpStar_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K pStar i) :
    Tendsto (psiBarIter K w p₀) atTop (𝓝 pStar) := by
  obtain ⟨p₁, hp₁_mem, _, hp₁_tend⟩ :=
    exists_tendsto_psiBarIter_fixedPoint K hw_nn hw_sum hK_nn hinj hp₀ hp₀_resp
  have hkkt₁ := isMixtureKKT_of_tendsto_psiBarIter K hw_nn hw_sum hK_nn hp₀ hp₀_pos hp₀_resp
    hp₁_tend
  have heq := eq_of_isMixtureKKT_of_injective K hw_nn hw_sum hinj hkkt₁ hkkt
    (mem_ascentLevelSet_iff.mp hp₁_mem).2.1 hpStar_resp
  exact heq ▸ hp₁_tend

/-! ### Continuous boundary-escaping ascent step and hybrid alternating convergence -/

/-- Continuous boundary-escaping projected gradient ascent step on `{p | IsProbDist p}`:
increases positive weights strictly wherever `1 < psiCoord K w p j`, escaping boundary traps. -/
noncomputable def simplexAscentStep (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) (j : ι) : ℝ :=
  let v : ι → ℝ := fun k ↦ max (psiCoord K w p k - 1) 0
  let S : ℝ := ∑ k, v k
  let D : ℝ := 1 + 2 * S +
    2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2
  p j + (v j - S * p j) / D

/-- Definitional unfolding of `simplexAscentStep`. -/
theorem simplexAscentStep_def (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    simplexAscentStep K w p = fun j ↦
      p j + (max (psiCoord K w p j - 1) 0 -
        (∑ k, max (psiCoord K w p k - 1) 0) * p j) /
        (1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
          2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2) := by rfl

/-- Coordinatewise evaluation of `simplexAscentStep`. -/
@[grind =]
lemma simplexAscentStep_apply (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) (j : ι) :
    simplexAscentStep K w p j =
      p j + (max (psiCoord K w p j - 1) 0 -
        (∑ k, max (psiCoord K w p k - 1) 0) * p j) /
        (1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
          2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2) := by rfl

private lemma simplexAscentDenom_ge {K : κ → ι → ℝ} {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (p : ι → ℝ) :
    1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) ≤
      1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
        2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2 := by
  have hnonneg : 0 ≤ 2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2 :=
    mul_nonneg (mul_nonneg two_pos.le (inv_nonneg.mpr hw_sum.le))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
  linarith

private lemma simplexAscentDenom_pos {K : κ → ι → ℝ} {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (p : ι → ℝ) :
    0 < 1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
      2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2 := by
  have hS : 0 ≤ ∑ k, max (psiCoord K w p k - 1) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
  linarith [simplexAscentDenom_ge (K := K) hw_nn hw_sum p]

/-- Continuity of `simplexAscentStep K w` on active-nonzero vectors. -/
theorem continuousOn_simplexAscentStep (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) :
    ContinuousOn (simplexAscentStep K w)
      {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} := by
  let U : Set (ι → ℝ) := {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0}
  have hv_cont : ∀ k, ContinuousOn (fun p : ι → ℝ ↦ max (psiCoord K w p k - 1) 0) U := fun k ↦
    ((continuousOn_psiCoord K w k).sub continuousOn_const).sup continuousOn_const
  have hS_cont : ContinuousOn (fun p : ι → ℝ ↦ ∑ k, max (psiCoord K w p k - 1) 0) U :=
    continuousOn_finsetSum Finset.univ fun k _ ↦ hv_cont k
  have hD_cont : ContinuousOn (fun p : ι → ℝ ↦
      1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
        2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2) U := by
    refine (continuousOn_const.add (continuousOn_const.mul hS_cont)).add
      (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_))
    by_cases hwi : w i = 0
    · simpa [hwi] using continuousOn_const
    · refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦ ?_)
      have hdiv : ContinuousOn (fun p : ι → ℝ ↦ K i k / linearResponse K p i) U :=
        continuousOn_const.div (continuous_linearResponse K i).continuousOn fun p hp ↦ hp i hwi
      exact (hdiv.sub continuousOn_const).pow 2
  refine continuousOn_pi.mpr fun j ↦ ?_
  exact ((continuous_apply j).continuousOn.add
    (((hv_cont j).sub (hS_cont.mul (continuous_apply j).continuousOn)).div hD_cont
      fun p _ ↦ (simplexAscentDenom_pos (K := K) hw_nn hw_sum p).ne')).congr fun _ _ ↦ rfl

/-- Simplex invariance of `simplexAscentStep`. -/
theorem isProbDist_simplexAscentStep (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) {p : ι → ℝ} (hp : IsProbDist p) :
    IsProbDist (simplexAscentStep K w p) := by
  let S : ℝ := ∑ k, max (psiCoord K w p k - 1) 0
  let D : ℝ := 1 + 2 * S +
    2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2
  have hD_ge : 1 + 2 * S ≤ D := simplexAscentDenom_ge hw_nn hw_sum p
  have hD_pos : 0 < D := simplexAscentDenom_pos hw_nn hw_sum p
  have hS_le : S ≤ D := by linarith
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [simplexAscentStep_apply]
    have hcoeff : 0 ≤ 1 - S / D := sub_nonneg.mpr ((div_le_one hD_pos).mpr hS_le)
    have heq : p j + (max (psiCoord K w p j - 1) 0 - S * p j) / D =
        (1 - S / D) * p j + max (psiCoord K w p j - 1) 0 / D := by
      field_simp [hD_pos.ne']; ring
    rw [heq]
    exact add_nonneg (mul_nonneg hcoeff (hp.nonneg j)) (div_nonneg (le_max_right _ 0) hD_pos.le)
  · simp only [simplexAscentStep_apply, Finset.sum_add_distrib, hp.sum_eq_one]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_eq_one,
      mul_one, sub_self, zero_div, add_zero]

private lemma sub_sq_le_log_one_add {u : ℝ} (hu : -(1 / 2) ≤ u) : u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
  have hg_deriv : ∀ t : ℝ, -(1 : ℝ) < t → HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t :=
      fun t ht ↦ by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith
    have hlog := ((hasDerivAt_id' t).const_add 1).log h1t
    have hpoly := (hasDerivAt_id' t).sub ((hasDerivAt_id' t).pow 2)
    refine (hlog.sub hpoly).congr_deriv ?_
    field_simp [h1t]
    ring
  rcases le_or_gt u 0 with hu0 | hu0
  · have hanti : AntitoneOn g (Set.Icc (-(1 / 2)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact ((continuousOn_const.add continuousOn_id).log fun t ht ↦ by
          change (1 : ℝ) + t ≠ 0; linarith [ht.1]).sub (continuousOn_id.sub (continuousOn_id.pow 2))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t (by linarith [ht.1])).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith [ht.1])) (by linarith [ht.1])
    have h0 := hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    simpa [g] using h0
  · have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuousOn_const.add continuousOn_id).log fun t ht ↦ by
          change (1 : ℝ) + t ≠ 0; linarith [Set.mem_Ici.mp ht]).sub
          (continuousOn_id.sub (continuousOn_id.pow 2))
      · intro t ht
        rw [interior_Ici] at ht
        exact (hg_deriv t (by linarith [Set.mem_Ioi.mp ht])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hg_deriv t (by linarith [Set.mem_Ioi.mp ht])).deriv]
        exact div_nonneg (mul_nonneg (Set.mem_Ioi.mp ht).le (by linarith [Set.mem_Ioi.mp ht]))
          (by linarith [Set.mem_Ioi.mp ht])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0.le) hu0.le
    simpa [g] using h0

/-- Quantitative ascent lower bound and active-positivity preservation for `simplexAscentStep`. -/
theorem linearResponse_simplexAscentStep_pos_and_ge (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) :
    (∀ i, w i ≠ 0 → 0 < linearResponse K (simplexAscentStep K w p) i) ∧
      (∑ i, w i) * (∑ j, max (psiCoord K w p j - 1) 0 ^ 2) /
        (2 * (1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
          2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2)) ≤
        mixtureLogLik K w (simplexAscentStep K w p) - mixtureLogLik K w p := by
  let v : ι → ℝ := fun j ↦ max (psiCoord K w p j - 1) 0
  let S : ℝ := ∑ j, v j
  let D : ℝ := 1 + 2 * S +
    2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2
  have hv_nn : ∀ j, 0 ≤ v j := fun j ↦ le_max_right _ 0
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hv_nn j
  have hD_ge : 1 + 2 * S ≤ D := simplexAscentDenom_ge hw_nn hw_sum p
  have hD_pos : 0 < D := simplexAscentDenom_pos hw_nn hw_sum p
  let q : ι → ℝ := simplexAscentStep K w p
  let u : κ → ℝ := fun i ↦ (linearResponse K q i - linearResponse K p i) / linearResponse K p i
  have hu_eq : ∀ i, w i ≠ 0 →
      u i = D⁻¹ * ∑ j, v j * (K i j / linearResponse K p i - 1) := fun i hwi ↦ by
    have hr := (hpos i hwi).ne'
    have hdiff : linearResponse K q i - linearResponse K p i =
        D⁻¹ * ∑ j, (v j - S * p j) * K i j := by
      have hsum_q : linearResponse K q i =
          linearResponse K p i + (∑ j, (v j - S * p j) * K i j) / D := by
        rw [linearResponse_apply, linearResponse_apply]
        calc
          ∑ j, q j * K i j
              = ∑ j, (p j * K i j + (v j - S * p j) * K i j / D) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                change (p j + (v j - S * p j) / D) * K i j = _
                ring
          _ = (∑ j, p j * K i j) + (∑ j, (v j - S * p j) * K i j) / D := by
                rw [Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hsum_q, add_sub_cancel_left, div_eq_inv_mul]
    have hsum_p : ∑ j, (S * p j) * (K i j / linearResponse K p i) = S := by
      have hfact : ∑ j, (S * p j) * (K i j / linearResponse K p i) =
          S * ((∑ j, p j * K i j) / linearResponse K p i) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfact, ← linearResponse_apply, div_self hr, mul_one]
    calc
      u i = (D⁻¹ * ∑ j, (v j - S * p j) * K i j) / linearResponse K p i := by rw [← hdiff]
      _ = D⁻¹ * ((∑ j, v j * (K i j / linearResponse K p i)) -
            ∑ j, (S * p j) * (K i j / linearResponse K p i)) := by
          rw [mul_div_assoc]; congr 1; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = D⁻¹ * ∑ j, v j * (K i j / linearResponse K p i - 1) := by
          rw [hsum_p]; congr 1
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, S]
  have hu_ge : ∀ i, w i ≠ 0 → -(1 / 2) ≤ u i := fun i hwi ↦ by
    rw [hu_eq i hwi]
    have hterm_ge : ∀ j, -v j ≤ v j * (K i j / linearResponse K p i - 1) := fun j ↦ by
      have hK_nn_ij : 0 ≤ K i j / linearResponse K p i := div_nonneg (hK_nn i j) (hpos i hwi).le
      nlinarith [hv_nn j]
    have hsum_ge : -S ≤ ∑ j, v j * (K i j / linearResponse K p i - 1) := by
      simpa [S, Finset.sum_neg_distrib] using Finset.sum_le_sum fun j _ ↦ hterm_ge j
    have h1 : -(S / D) ≤ D⁻¹ * ∑ j, v j * (K i j / linearResponse K p i - 1) := by
      rw [div_eq_inv_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hD_pos.le)
    have h2 : -(1 / 2 : ℝ) ≤ -(S / D) := by
      rw [neg_le_neg_iff, div_le_div_iff₀ hD_pos two_pos, one_mul]
      linarith
    exact h2.trans h1
  have hq_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K q i := fun i hwi ↦ by
    have h1u : (1 / 2 : ℝ) ≤ 1 + u i := by linarith [hu_ge i hwi]
    have hdiv : linearResponse K q i = linearResponse K p i * (1 + u i) := by
      have hr := (hpos i hwi).ne'
      simp only [u]
      field_simp [hr]
      ring
    rw [hdiv]
    exact mul_pos (hpos i hwi) (lt_of_lt_of_le (by norm_num) h1u)
  refine ⟨hq_pos, ?_⟩
  have hlog_ge : ∑ i, w i * (u i - u i ^ 2) ≤ mixtureLogLik K w q - mixtureLogLik K w p := by
    rw [mixtureLogLik_def, mixtureLogLik_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hr := (hpos i hwi).ne'
      have hlog : linearResponse K q i / linearResponse K p i = 1 + u i := by
        simp only [u]; field_simp [hr]; ring
      rw [← mul_sub, ← Real.log_div (hq_pos i hwi).ne' hr, hlog]
      exact mul_le_mul_of_nonneg_left (sub_sq_le_log_one_add (hu_ge i hwi)) (hw_nn i)
  have hlin_sum : ∑ i, w i * u i = D⁻¹ * (∑ i, w i) * ∑ j, v j ^ 2 := by
    have hterm : ∀ i, w i * u i = D⁻¹ * ∑ j, v j * (w i * (K i j / linearResponse K p i - 1)) :=
        fun i ↦ by
      by_cases hwi : w i = 0
      · simp [hwi]
      · rw [hu_eq i hwi, ← mul_assoc, mul_comm (w i) D⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hv_sq : ∀ j, v j * (psiCoord K w p j - 1) = v j ^ 2 := fun j ↦ by
      dsimp only [v]
      rcases le_total (psiCoord K w p j - 1) 0 with hle | hge
      · rw [max_eq_right hle, zero_mul, zero_pow (by norm_num)]
      · rw [max_eq_left hge, sq]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∑ j, ∑ i, v j * (w i * (K i j / linearResponse K p i - 1)) =
        (∑ i, w i) * ∑ j, v j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← hv_sq j]
      have hsub_psi : ∑ i, w i * (K i j / linearResponse K p i - 1) =
          (∑ i, w i) * (psiCoord K w p j - 1) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, psiCoord_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hw_sum.ne', one_mul]
      rw [hsub_psi]; ring
    rw [hinner]; ring
  have hquad_le : ∑ i, w i * u i ^ 2 ≤
      D⁻¹ ^ 2 * (∑ j, v j ^ 2) * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2 := by
    have hi_le : ∀ i, w i * u i ^ 2 ≤
        D⁻¹ ^ 2 * (∑ j, v j ^ 2) * (w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2) :=
        fun i ↦ by
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          v (fun k ↦ K i k / linearResponse K p i - 1)
        rw [hu_eq i hwi, mul_pow]
        have h1 : w i * (D⁻¹ ^ 2 * (∑ j, v j * (K i j / linearResponse K p i - 1)) ^ 2) ≤
            w i * (D⁻¹ ^ 2 * ((∑ j, v j ^ 2) * ∑ k, (K i k / linearResponse K p i - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)) (hw_nn i)
        linarith
    calc
      ∑ i, w i * u i ^ 2
          ≤ ∑ i, D⁻¹ ^ 2 * (∑ j, v j ^ 2) *
              (w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = D⁻¹ ^ 2 * (∑ j, v j ^ 2) * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2 := by
            rw [← Finset.mul_sum]
  have hfactor : D⁻¹ * (∑ i, w i) * ∑ j, v j ^ 2 -
      D⁻¹ ^ 2 * (∑ j, v j ^ 2) * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2 =
      D⁻¹ * (∑ i, w i) * (∑ j, v j ^ 2) *
        (1 - D⁻¹ * ((∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2)) := by
    field_simp [hw_sum.ne']
  have hhalf : (1 / 2 : ℝ) ≤
      1 - D⁻¹ * ((∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2) := by
    have hdiv : D⁻¹ * ((∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2) ≤
        1 / 2 := by
      rw [inv_mul_eq_div, div_le_div_iff₀ hD_pos two_pos, one_mul]
      dsimp only [D]
      linarith
    linarith
  have hpre : (∑ i, w i) * (∑ j, v j ^ 2) / (2 * D) ≤
      D⁻¹ * (∑ i, w i) * (∑ j, v j ^ 2) * (1 / 2) := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc]; ring_nf; exact le_rfl
  have hmain : D⁻¹ * (∑ i, w i) * (∑ j, v j ^ 2) * (1 / 2) ≤
      ∑ i, w i * (u i - u i ^ 2) := by
    have hpos_coeff : 0 ≤ D⁻¹ * (∑ i, w i) * ∑ j, v j ^ 2 :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hD_pos.le) hw_sum.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hdiff : ∑ i, w i * (u i - u i ^ 2) = (∑ i, w i * u i) - ∑ i, w i * u i ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, hlin_sum]
    calc
      D⁻¹ * (∑ i, w i) * (∑ j, v j ^ 2) * (1 / 2)
          ≤ D⁻¹ * (∑ i, w i) * (∑ j, v j ^ 2) *
              (1 - D⁻¹ * ((∑ i, w i)⁻¹ *
                ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hhalf hpos_coeff
      _ = D⁻¹ * (∑ i, w i) * ∑ j, v j ^ 2 -
            D⁻¹ ^ 2 * (∑ j, v j ^ 2) * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2 :=
            hfactor.symm
      _ ≤ D⁻¹ * (∑ i, w i) * ∑ j, v j ^ 2 - ∑ i, w i * u i ^ 2 := sub_le_sub_left hquad_le _
  exact hpre.trans (hmain.trans hlog_ge)

lemma mixtureLogLik_le_simplexAscentStep (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) :
    mixtureLogLik K w p ≤ mixtureLogLik K w (simplexAscentStep K w p) := by
  have hge := (linearResponse_simplexAscentStep_pos_and_ge K hw_nn hw_sum hK_nn hpos).2
  have hnn : 0 ≤ (∑ i, w i) * (∑ j, max (psiCoord K w p j - 1) 0 ^ 2) /
      (2 * (1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
        2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2)) :=
    div_nonneg (mul_nonneg hw_sum.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_pos two_pos (simplexAscentDenom_pos hw_nn hw_sum p)).le
  linarith

/-- Strict ascent under `simplexAscentStep` iff `¬ IsMixtureKKT K w p`. -/
theorem mixtureLogLik_lt_simplexAscentStep_of_not_isMixtureKKT (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hp : IsProbDist p) (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i)
    (hnot : ¬ IsMixtureKKT K w p) :
    mixtureLogLik K w p < mixtureLogLik K w (simplexAscentStep K w p) := by
  have h34 := (isMixtureKKT_tfae K hw_nn hw_sum hp hpos).out 3 4
  have hex : ∃ j, 1 < psiCoord K w p j := by
    by_contra! hle
    exact hnot (h34.mpr hle)
  obtain ⟨j₀, hj₀⟩ := hex
  have hvj₀ : 0 < max (psiCoord K w p j₀ - 1) 0 := lt_max_of_lt_left (sub_pos.mpr hj₀)
  have hsum_pos : 0 < ∑ j, max (psiCoord K w p j - 1) 0 ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos hvj₀⟩
  have hpos_step : 0 < (∑ i, w i) * (∑ j, max (psiCoord K w p j - 1) 0 ^ 2) /
      (2 * (1 + 2 * (∑ k, max (psiCoord K w p k - 1) 0) +
        2 * (∑ i, w i)⁻¹ * ∑ i, w i * ∑ k, (K i k / linearResponse K p i - 1) ^ 2)) :=
    div_pos (mul_pos hw_sum hsum_pos) (mul_pos two_pos (simplexAscentDenom_pos hw_nn hw_sum p))
  have hge := (linearResponse_simplexAscentStep_pos_and_ge K hw_nn hw_sum hK_nn hpos).2
  linarith

lemma simplexAscentStep_eq_self_of_isMixtureKKT (K : κ → ι → ℝ) (w : κ → ℝ) {p : ι → ℝ}
    (hkkt : IsMixtureKKT K w p) : simplexAscentStep K w p = p := by
  ext j
  have h0 : ∀ k, max (psiCoord K w p k - 1) 0 = 0 := fun k ↦
    max_eq_right (sub_nonpos.mpr ((isMixtureKKT_iff.mp hkkt).2.1 k))
  rw [simplexAscentStep_apply]
  simp only [h0, Finset.sum_const_zero, zero_mul, sub_zero, zero_div, add_zero]

/-- Alternating hybrid iteration applying `simplexAscentStep` on even steps and `psiBar` on odd
steps, combining EM contraction with boundary-escaping KKT ascent. -/
noncomputable def hybridAlternatingIter (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => p₀
  | s + 1 => if Even s then simplexAscentStep K w (hybridAlternatingIter K w p₀ s)
             else psiBar K w (hybridAlternatingIter K w p₀ s)

/-- Definitional unfolding of `hybridAlternatingIter`. -/
theorem hybridAlternatingIter_def (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) :
    hybridAlternatingIter K w p₀ = fun s ↦ Nat.rec p₀
      (fun k prev ↦ if Even k then simplexAscentStep K w prev else psiBar K w prev) s := by
  funext s
  induction s with
  | zero => rfl
  | succ s ih => simp only [hybridAlternatingIter, ih]

/-- Base step of `hybridAlternatingIter`. -/
@[simp, grind =]
lemma hybridAlternatingIter_zero (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) :
    hybridAlternatingIter K w p₀ 0 = p₀ := by rfl

/-- Recursive step of `hybridAlternatingIter`. -/
@[simp, grind =]
lemma hybridAlternatingIter_succ (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) (s : ℕ) :
    hybridAlternatingIter K w p₀ (s + 1) =
      if Even s then simplexAscentStep K w (hybridAlternatingIter K w p₀ s)
      else psiBar K w (hybridAlternatingIter K w p₀ s) := by rfl

private lemma hybridAlternatingIter_mem_and_mono (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ : ι → ℝ}
    (hp₀ : IsProbDist p₀) (hp₀_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) :
    (∀ s, hybridAlternatingIter K w p₀ s ∈ ascentLevelSet K w p₀) ∧
      Monotone (fun s ↦ mixtureLogLik K w (hybridAlternatingIter K w p₀ s)) := by
  have hstep : ∀ s, (IsProbDist (hybridAlternatingIter K w p₀ s) ∧
        ∀ i, w i ≠ 0 → 0 < linearResponse K (hybridAlternatingIter K w p₀ s) i) ∧
      mixtureLogLik K w (hybridAlternatingIter K w p₀ s) ≤
        mixtureLogLik K w (hybridAlternatingIter K w p₀ (s + 1)) := by
    have hinvar : ∀ s, IsProbDist (hybridAlternatingIter K w p₀ s) ∧
        ∀ i, w i ≠ 0 → 0 < linearResponse K (hybridAlternatingIter K w p₀ s) i := fun s ↦ by
      induction s with
      | zero => exact ⟨hp₀, hp₀_resp⟩
      | succ s ih =>
          rw [hybridAlternatingIter_succ]
          split_ifs
          · exact ⟨isProbDist_simplexAscentStep K hw_nn hw_sum ih.1,
              (linearResponse_simplexAscentStep_pos_and_ge K hw_nn hw_sum hK_nn ih.2).1⟩
          · exact ⟨isProbDist_psiBar K hw_nn hw_sum hK_nn ih.1 ih.2,
              linearResponse_psiBar_pos K hw_nn hw_sum hK_nn ih.1 ih.2⟩
    intro s
    refine ⟨hinvar s, ?_⟩
    rw [hybridAlternatingIter_succ]
    split_ifs
    · exact mixtureLogLik_le_simplexAscentStep K hw_nn hw_sum hK_nn (hinvar s).2
    · exact mixtureLogLik_le_mixtureLogLik_psiBar K hw_nn hw_sum hK_nn (hinvar s).1 (hinvar s).2
  have hmono : Monotone (fun s ↦ mixtureLogLik K w (hybridAlternatingIter K w p₀ s)) :=
    monotone_nat_of_le_succ fun s ↦ (hstep s).2
  exact ⟨fun s ↦ ⟨(hstep s).1.1, (hstep s).1.2, hmono (Nat.zero_le s)⟩, hmono⟩

/-- Every cluster point of the even-indexed subsequence `hybridAlternatingIter K w p₀ (2 * k)` is
an `IsMixtureKKT K w` stationary distribution, regardless of boundary zeros of `p₀`. -/
theorem mapClusterPt_isMixtureKKT_hybridAlternatingIter_even (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ : ι → ℝ}
    (hp₀ : IsProbDist p₀) (hp₀_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i)
    {z : ι → ℝ} (hz_mem : z ∈ ascentLevelSet K w p₀)
    (hz : MapClusterPt z atTop (fun k ↦ hybridAlternatingIter K w p₀ (2 * k))) :
    IsMixtureKKT K w z := by
  let H : (ι → ℝ) → (ι → ℝ) := fun p ↦ psiBar K w (simplexAscentStep K w p)
  have hH_cont : ContinuousOn H (ascentLevelSet K w p₀) := by
    have hcont1 : ContinuousOn (simplexAscentStep K w) (ascentLevelSet K w p₀) :=
      (continuousOn_simplexAscentStep K hw_nn hw_sum).mono fun p hp i hi ↦
        ((mem_ascentLevelSet_iff.mp hp).2.1 i hi).ne'
    refine (continuousOn_psiBar K w).comp hcont1 fun p hp i hi ↦ ?_
    exact ((linearResponse_simplexAscentStep_pos_and_ge K hw_nn hw_sum hK_nn
      (mem_ascentLevelSet_iff.mp hp).2.1).1 i hi).ne'
  have h_even_step : ∀ k : ℕ,
      hybridAlternatingIter K w p₀ (2 * (k + 1)) = H (hybridAlternatingIter K w p₀ (2 * k)) :=
      fun k ↦ by
    have heven : Even (2 * k) := ⟨k, two_mul k⟩
    have hodd : ¬ Even (2 * k + 1) := fun ⟨m, hm⟩ ↦ by omega
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hybridAlternatingIter_succ,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hodd h), hybridAlternatingIter_succ,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h heven)]
  have hm := hybridAlternatingIter_mem_and_mono K hw_nn hw_sum hK_nn hp₀ hp₀_resp
  exact zangwill_clusterPt_of_continuousOn (isCompact_ascentLevelSet K hw_nn hK_nn p₀) H
    (mixtureLogLik K w) hH_cont
    ((continuousOn_mixtureLogLik K w).mono fun p hp i hi ↦
      ((mem_ascentLevelSet_iff.mp hp).2.1 i hi).ne')
    (Ω := {p | IsMixtureKKT K w p})
    (fun a ha hnot ↦ by
      obtain ⟨ha_prob, ha_resp, _⟩ := mem_ascentLevelSet_iff.mp ha
      have hs := isProbDist_simplexAscentStep K hw_nn hw_sum ha_prob
      have hs_pos :=
        (linearResponse_simplexAscentStep_pos_and_ge K hw_nn hw_sum hK_nn ha_resp).1
      have h1 := mixtureLogLik_lt_simplexAscentStep_of_not_isMixtureKKT K hw_nn hw_sum hK_nn
        ha_prob ha_resp hnot
      have h2 := mixtureLogLik_le_mixtureLogLik_psiBar K hw_nn hw_sum hK_nn hs hs_pos
      exact lt_of_lt_of_le h1 h2)
    (Eventually.of_forall fun k ↦ hm.1 (2 * k))
    (Eventually.of_forall h_even_step)
    (fun m n hmn ↦ hm.2 (Nat.mul_le_mul_left 2 hmn))
    hz_mem hz

/-- **Global convergence of `hybridAlternatingIter` from any active-positive distribution**
(including simplex boundary faces) under weighted injectivity of `linearResponse K`. -/
theorem tendsto_hybridAlternatingIter_of_injective (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0)
    {p₀ pStar : ι → ℝ} (hp₀ : IsProbDist p₀) (hp₀_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i)
    (hkkt : IsMixtureKKT K w pStar) (hpStar_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K pStar i) :
    Tendsto (hybridAlternatingIter K w p₀) atTop (𝓝 pStar) := by
  have hm := hybridAlternatingIter_mem_and_mono K hw_nn hw_sum hK_nn hp₀ hp₀_resp
  have hcomp := isCompact_ascentLevelSet K hw_nn hK_nn p₀
  have heven_tend : Tendsto (fun k ↦ hybridAlternatingIter K w p₀ (2 * k)) atTop (𝓝 pStar) := by
    refine hcomp.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k ↦ hm.1 (2 * k)) fun z hz_mem hz ↦ ?_
    have hkkt_z := mapClusterPt_isMixtureKKT_hybridAlternatingIter_even K hw_nn hw_sum hK_nn
      hp₀ hp₀_resp hz_mem hz
    exact eq_of_isMixtureKKT_of_injective K hw_nn hw_sum hinj hkkt_z hkkt
      (mem_ascentLevelSet_iff.mp hz_mem).2.1 hpStar_resp
  have hcont_step : ContinuousAt (simplexAscentStep K w) pStar :=
    (continuousOn_simplexAscentStep K hw_nn hw_sum).continuousAt
      ((isOpen_activeNeZeroResponse K w).mem_nhds fun i hi ↦ (hpStar_resp i hi).ne')
  have hodd_tend : Tendsto (fun k ↦ hybridAlternatingIter K w p₀ (2 * k + 1)) atTop (𝓝 pStar) := by
    have heq : (fun k ↦ hybridAlternatingIter K w p₀ (2 * k + 1)) =
        fun k ↦ simplexAscentStep K w (hybridAlternatingIter K w p₀ (2 * k)) := by
      ext k j; simp [hybridAlternatingIter_succ]
    rw [heq, ← simplexAscentStep_eq_self_of_isMixtureKKT K w hkkt]
    exact hcont_step.tendsto.comp heven_tend
  rw [Metric.tendsto_atTop] at heven_tend hodd_tend ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven_tend ε hε
  obtain ⟨N₂, hN₂⟩ := hodd_tend ε hε
  refine ⟨2 * max N₁ N₂, fun s hs ↦ ?_⟩
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

end SimplexConvergence

end ZangwillAndBoundary

/-! ### Nontrivial binary contraction and boundary-escape witnesses on `Fin 2` -/

section ConvergenceWitnesses

/-- Explicit spectral contraction on `zeroSumSubspace (Fin 2)` for `diagMixKernel` at
`binaryPrior (1 / 2)`: `(Id - Q) u = (8 / 9) • u` with Rayleigh factor `8 / 9 ∈ (0, 1)`. -/
theorem diagMixKernel_half_id_sub_petersWalkerQ (u : Fin 2 → ℝ) (hu : u ∈ zeroSumSubspace (Fin 2)) :
    u - petersWalkerQ diagMixKernel (1 : Fin 2 → ℝ) (binaryPrior (1 / 2)) u =
      (8 / 9 : ℝ) • u := by
  have hu01 : u 0 + u 1 = 0 := by simpa [Fin.sum_univ_two] using mem_zeroSumSubspace_iff.mp hu
  ext j
  fin_cases j
  · change u 0 - petersWalkerQ diagMixKernel (1 : Fin 2 → ℝ) (binaryPrior (1 / 2)) u 0 =
      (8 / 9 : ℝ) * u 0
    simp only [petersWalkerQ_apply, linearResponse_apply, Fin.sum_univ_two, Pi.one_apply,
      diagMixKernel_apply, binaryPrior_zero, binaryPrior_one]
    norm_num
    linarith
  · change u 1 - petersWalkerQ diagMixKernel (1 : Fin 2 → ℝ) (binaryPrior (1 / 2)) u 1 =
      (8 / 9 : ℝ) * u 1
    simp only [petersWalkerQ_apply, linearResponse_apply, Fin.sum_univ_two, Pi.one_apply,
      diagMixKernel_apply, binaryPrior_zero, binaryPrior_one]
    norm_num
    linarith

/-- Asymmetric binary mixture kernel `[[2, 1], [3, 1]]` whose unique KKT global maximizer lies at
the boundary vertex `(1, 0) = binaryPrior 1`, while `(0, 1) = binaryPrior 0` is a non-KKT fixed
point of `psiBar`. -/
def boundaryMixKernel (i j : Fin 2) : ℝ :=
  if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 3 else 1)

/-- Definitional unfolding of `boundaryMixKernel`. -/
theorem boundaryMixKernel_def (i j : Fin 2) :
    boundaryMixKernel i j =
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 3 else 1) := by rfl

/-- Pointwise evaluation of `boundaryMixKernel`. -/
@[grind =]
lemma boundaryMixKernel_apply (i j : Fin 2) :
    boundaryMixKernel i j =
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 3 else 1) := by rfl

private lemma boundaryMixKernel_nonneg (i j : Fin 2) : 0 ≤ boundaryMixKernel i j := by
  fin_cases i <;> fin_cases j <;> simp [boundaryMixKernel_apply]

private lemma boundaryMixKernel_injective (u : Fin 2 → ℝ) (hu : ∑ j, u j = 0)
    (hlin : ∀ i, (1 : Fin 2 → ℝ) i ≠ 0 → linearResponse boundaryMixKernel u i = 0) : u = 0 := by
  have hsum : u 0 + u 1 = 0 := by simpa [Fin.sum_univ_two] using hu
  have h0 := hlin 0 one_ne_zero
  simp only [linearResponse_apply, Fin.sum_univ_two, boundaryMixKernel_apply] at h0
  norm_num at h0
  ext j
  fin_cases j
  · change u 0 = 0; linarith
  · change u 1 = 0; linarith

/-- Boundary vertex `binaryPrior 1 = (1, 0)` is an `IsMixtureKKT` optimum of
`boundaryMixKernel`, whereas `binaryPrior 0 = (0, 1)` fails `IsMixtureKKT`. -/
theorem isMixtureKKT_boundaryMixKernel_one :
    IsMixtureKKT boundaryMixKernel (1 : Fin 2 → ℝ) (binaryPrior 1) ∧
      ¬ IsMixtureKKT boundaryMixKernel (1 : Fin 2 → ℝ) (binaryPrior 0) := by
  refine ⟨?_, ?_⟩
  · rw [isMixtureKKT_iff]
    refine ⟨isProbDist_binaryPrior zero_le_one le_rfl, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;>
      · simp only [psiCoord_apply, linearResponse_apply, Fin.sum_univ_two, Pi.one_apply,
          boundaryMixKernel_apply, binaryPrior_zero, binaryPrior_one]
        norm_num
    · fin_cases j
      · simp only [psiCoord_apply, linearResponse_apply, Fin.sum_univ_two, Pi.one_apply,
          boundaryMixKernel_apply, binaryPrior_zero, binaryPrior_one]
        norm_num
      · simp only [Fin.mk_one, binaryPrior_one, sub_self, lt_self_iff_false] at hj
  · intro hkkt
    have h0 := (isMixtureKKT_iff.mp hkkt).2.1 0
    simp only [psiCoord_apply, linearResponse_apply, Fin.sum_univ_two, Pi.one_apply,
      boundaryMixKernel_apply, binaryPrior_zero, binaryPrior_one] at h0
    norm_num at h0

/-- Starting from `binaryPrior 0 = (0, 1)`, pure `psiBarIter` stays trapped at `(0, 1)` forever. -/
theorem psiBarIter_boundaryMixKernel_zero (s : ℕ) :
    psiBarIter boundaryMixKernel (1 : Fin 2 → ℝ) (binaryPrior 0) s = binaryPrior 0 := by
  induction s with
  | zero => exact psiBarIter_zero _ _ _
  | succ s ih =>
      rw [psiBarIter_succ, ih]
      ext j
      fin_cases j
      · simp [psiBar_apply, binaryPrior_zero]
      · simp [psiBar_apply, psiCoord_apply, linearResponse_apply, boundaryMixKernel_apply,
          binaryPrior_zero, binaryPrior_one]

/-- Starting from `binaryPrior (1 / 2)`, `psiBarIter` converges to the boundary optimum
`binaryPrior 1 = (1, 0)`. -/
theorem tendsto_psiBarIter_boundaryMixKernel_half :
    Tendsto (psiBarIter boundaryMixKernel (1 : Fin 2 → ℝ) (binaryPrior (1 / 2)))
      atTop (𝓝 (binaryPrior 1)) := by
  refine tendsto_psiBarIter_of_pos boundaryMixKernel (fun _ ↦ zero_le_one) (by simp)
    boundaryMixKernel_nonneg boundaryMixKernel_injective
    (isProbDist_binaryPrior (by norm_num) (by norm_num))
    (fun j ↦ by
      fin_cases j
      · simp [binaryPrior_zero]
      · simp only [Fin.mk_one, binaryPrior_one]; norm_num)
    (fun i _ ↦ by
      fin_cases i <;>
      · simp [linearResponse_apply, Fin.sum_univ_two, boundaryMixKernel_apply,
          binaryPrior_zero, binaryPrior_one]; norm_num)
    isMixtureKKT_boundaryMixKernel_one.1
    (fun i _ ↦ by
      fin_cases i <;>
      · simp [linearResponse_apply, Fin.sum_univ_two, boundaryMixKernel_apply,
          binaryPrior_zero, binaryPrior_one])

/-- Starting from the trap vertex `binaryPrior 0 = (0, 1)`, `hybridAlternatingIter` escapes the
boundary trap and converges globally to `binaryPrior 1 = (1, 0)`. -/
theorem tendsto_hybridAlternatingIter_boundaryMixKernel_zero :
    Tendsto (hybridAlternatingIter boundaryMixKernel (1 : Fin 2 → ℝ) (binaryPrior 0))
      atTop (𝓝 (binaryPrior 1)) := by
  refine tendsto_hybridAlternatingIter_of_injective boundaryMixKernel (fun _ ↦ zero_le_one)
    (by simp) boundaryMixKernel_nonneg boundaryMixKernel_injective
    (isProbDist_binaryPrior le_rfl zero_le_one)
    (fun i _ ↦ by
      fin_cases i <;>
      · simp [linearResponse_apply, Fin.sum_univ_two, boundaryMixKernel_apply,
          binaryPrior_zero, binaryPrior_one])
    isMixtureKKT_boundaryMixKernel_one.1
    (fun i _ ↦ by
      fin_cases i <;>
      · simp [linearResponse_apply, Fin.sum_univ_two, boundaryMixKernel_apply,
          binaryPrior_zero, binaryPrior_one])

end ConvergenceWitnesses

end PaperLib.Optimization.SimplexMixture
