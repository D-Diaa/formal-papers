module

public import PaperLib.Dynamics.IteratedFunctionSystem.ParabolicIFS.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Distortion Bounds and Sharpness Witnesses for Parabolic Iterated Function Systems

This module establishes local logarithmic distortion and contraction bounds near neutral fixed
points at $0$ for $C^2$ parabolic iterated function systems (`PaperLib.Dynamics.IsParabolicIFS`)
on $[0, 1]$ with nonvanishing derivatives, together with concrete genuine-carrier and
hypothesis-sharpness witnesses on $[0, 1]$:
1. **Local distortion and contraction lemma**: uniform logarithmic distortion and lower
   derivative-to-interval bounds (`PaperLib.Dynamics.exists_distortion_bounds_parabolic`).
2. **Concrete genuine-carrier and sharpness witnesses**:
   - the all-parabolic Farey IFS `PaperLib.Dynamics.fareyIFS`, showing that parabolic IFSs need not
     possess any non-parabolic index (`PaperLib.Dynamics.fareyIFS_all_parabolic`);
   - the mixed parabolic/hyperbolic IFS `PaperLib.Dynamics.parabolicHypWitness`, verifying joint
     satisfiability with both parabolic and non-parabolic branches and refuting un-logged ratio
     bounds (`PaperLib.Dynamics.not_unlogged_distortion_parabolicHypWitness`);
   - the critical quadratic-constant parabolic IFS `PaperLib.Dynamics.quadConstIFS`, showing
     sharpness of the nonvanishing-derivative hypothesis even when `Real.log` is present;
   - the $C^{1, 1/2}$ non-$C^2$ parabolic IFS `PaperLib.Dynamics.c1NonC2ParabolicIFS` with strictly
     positive derivatives everywhere on $[0, 1]$, showing sharpness of $C^2$ regularity for
     Lipschitz logarithmic distortion.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.fareyIFS`: Farey parabolic IFS on `[0, 1]` with all indices parabolic.
- `PaperLib.Dynamics.parabolicHypWitness`: mixed parabolic/hyperbolic IFS witness on `[0, 1]`.
- `PaperLib.Dynamics.quadConstIFS`: $C^2$ parabolic IFS on `[0, 1]` with a critical point at `1`.
- `PaperLib.Dynamics.c1NonC2ParabolicIFS`: $C^{1, 1/2}$ non-$C^2$ parabolic IFS on `[0, 1]` with
  strictly positive derivatives.

## Main results

- `PaperLib.Dynamics.exists_distortion_bounds_parabolic`: local logarithmic distortion and
  derivative-to-interval contraction bounds near parabolic fixed points at `0`.
- `PaperLib.Dynamics.isParabolicIFS_fareyIFS`, `PaperLib.Dynamics.fareyIFS_contDiffOn_two`,
  `PaperLib.Dynamics.fareyIFS_deriv_ne_zero`, `PaperLib.Dynamics.fareyIFS_all_parabolic`:
  regularity, nonvanishing derivatives, and all-parabolic verification for
  `PaperLib.Dynamics.fareyIFS`.
- `PaperLib.Dynamics.isParabolicIFS_parabolicHypWitness`,
  `PaperLib.Dynamics.isParabolicIndex_parabolicHypWitness_zero`,
  `PaperLib.Dynamics.not_isParabolicIndex_parabolicHypWitness_one`,
  `PaperLib.Dynamics.parabolicHypWitness_contDiffOn_two`,
  `PaperLib.Dynamics.parabolicHypWitness_deriv_ne_zero`,
  `PaperLib.Dynamics.not_unlogged_distortion_parabolicHypWitness`: mixed parabolic/hyperbolic
  witness properties and disproof of the un-logged distortion inequality.
- `PaperLib.Dynamics.isParabolicIFS_quadConstIFS`, `PaperLib.Dynamics.quadConstIFS_contDiffOn_two`,
  `PaperLib.Dynamics.quadConstIFS_deriv_zero_at_one`,
  `PaperLib.Dynamics.exists_gt_log_distortion_quadConstIFS`: failure of Lipschitz logarithmic
  distortion when `deriv = 0` is permitted.
- `PaperLib.Dynamics.isParabolicIFS_c1NonC2ParabolicIFS`,
  `PaperLib.Dynamics.c1NonC2ParabolicIFS_deriv_pos`,
  `PaperLib.Dynamics.not_contDiffOn_two_c1NonC2ParabolicIFS`,
  `PaperLib.Dynamics.exists_gt_log_distortion_c1NonC2ParabolicIFS`: failure of $C^2$ regularity
  and Lipschitz logarithmic distortion for a positive-derivative $C^1$ parabolic IFS.

## References

* R. D. Mauldin and M. Urbański, *Parabolic iterated function systems*, Ergodic Theory Dynam.
  Systems **20** (2000), no. 5, 1423–1447, doi:10.1017/S0143385700000778.
* R. D. Mauldin and M. Urbański, *Fractal Measures for Parabolic IFS*, Adv. Math. (2002),
  doi:10.1006/aima.2001.2049.
* R. D. Mauldin and M. Urbański, *Graph Directed Markov Systems: Geometry and Dynamics of Limit
  Sets*, Cambridge University Press, 2003, doi:10.1017/CBO9780511543050.
* K. Simon, B. Solomyak, and M. Urbański, *Invariant measures for parabolic IFS with overlaps and
  random continued fractions*, Trans. Amer. Math. Soc. (2001), doi:10.1090/S0002-9947-01-02873-2.
-/

public section

open Set Filter Metric
open scoped NNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Section 1: Local Distortion and Contraction Lemma -/

section LocalDistortion

variable {ι : Type*} {φ : ι → ℝ → ℝ}

private lemma image_Icc_subset_closure_image_Ioo_unit {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : f '' Icc 0 1 ⊆ closure (f '' Ioo 0 1) := by
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  rw [← hcl]
  exact (hcl.symm ▸ hf).image_closure

private lemma deriv_iterate_eq_prod {f : ℝ → ℝ} {X : Set ℝ}
    (hmaps : MapsTo f X X) (hdiff : ∀ x ∈ X, DifferentiableAt ℝ f x) (n : ℕ) {x : ℝ}
    (hx : x ∈ X) :
    DifferentiableAt ℝ (f^[n]) x ∧
      deriv (f^[n]) x = ∏ k ∈ Finset.range n, deriv f (f^[k] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      obtain ⟨hdn, hprod⟩ := ih
      have hfn : f^[n] x ∈ X := hmaps.iterate n hx
      have hcomp : DifferentiableAt ℝ (f ∘ f^[n]) x := (hdiff _ hfn).comp x hdn
      refine ⟨Function.iterate_succ' f n ▸ hcomp, ?_⟩
      rw [Function.iterate_succ', deriv_comp x (hdiff _ hfn) hdn, hprod,
        Finset.prod_range_succ, mul_comm]

private lemma exists_distortion_bounds_single (h : IsParabolicIFS φ (Icc 0 1))
    (hC2 : ∀ i : ι, ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (φ i) U)
    (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    {j : ι} (hfix0 : φ j 0 = 0) (hder0 : |deriv (φ j) 0| = 1) :
    ∃ K₀ ≥ 1, ∃ K₁ > 0,
      (∀ x ∈ Icc (φ j 1) 1, ∀ y ∈ Icc (φ j 1) 1, ∀ n : ℕ, 1 ≤ n →
        Real.log (|deriv ((φ j)^[n]) y| / |deriv ((φ j)^[n]) x|) ≤ K₀ * |x - y|) ∧
      (∀ i : ι, i ≠ j → ∀ x ∈ Icc 0 1, ∀ n : ℕ, 2 ≤ n →
        K₁ ≤ |deriv ((φ j)^[n]) (φ i x)| / |((φ j)^[n]) 1 - ((φ j)^[n - 1]) 1|) := by
  let f : ℝ → ℝ := φ j
  have hf0 : f 0 = 0 := hfix0
  have hf_maps : MapsTo f (Icc 0 1) (Icc 0 1) := h.mapsTo_X j
  have hf_diff : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x := fun x hx ↦ h.differentiableAt_X j hx
  have hf_cont : ContinuousOn f (Icc 0 1) := h.continuousOn_X j
  have hfd_cont : ContinuousOn (deriv f) (Icc 0 1) := h.continuousOn_deriv_X j
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨U, hU, hXU, hcd2⟩ := hC2 j
  have hfd0 : deriv f 0 = 1 := (eq_or_eq_neg_of_abs_eq hder0).resolve_right fun hm1 ↦ by
    have hev := ((hcd2.continuousOn_deriv_of_isOpen hU (by norm_num)).continuousAt
      (hU.mem_nhds (hXU h0_mem))).eventually (Iio_mem_nhds (by linarith : deriv f 0 < 0))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    let t : ℝ := min 1 (δ / 2)
    have ht0 : 0 < t := lt_min zero_lt_one (half_pos hδ)
    have htIcc : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right (min_le_left _ _)
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f ht0 (hf_cont.mono htIcc)
      (fun z hz ↦ (hf_diff z (htIcc (Ioo_subset_Icc_self hz))).differentiableWithinAt)
    have hdc : deriv f c < 0 := hball (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
      linarith [hc.2, min_le_right 1 (δ / 2)])
    rw [hf0, sub_zero, sub_zero] at hce
    have hslope : f t = deriv f c * t := by rw [hce, div_mul_cancel₀ _ ht0.ne']
    nlinarith [(hf_maps (htIcc (right_mem_Icc.mpr ht0.le))).1]
  have hfd_pos : ∀ x ∈ Icc 0 1, 0 < deriv f x := fun x hx ↦ by
    by_contra hle; push Not at hle
    obtain ⟨w, hw, hw0⟩ := (isPreconnected_Icc.image _ hfd_cont).ordConnected.out ⟨x, hx, rfl⟩
      ⟨0, h0_mem, hfd0⟩ ⟨(lt_of_le_of_ne hle (hne0 j x hx)).le, zero_le_one⟩
    exact hne0 j w hw hw0
  have hf_mono : StrictMonoOn f (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf_cont fun z hz ↦ hfd_pos z (interior_subset hz)
  have hfn_mono : ∀ k : ℕ, StrictMonoOn (f^[k]) (Icc 0 1) :=
    Nat.rec strictMonoOn_id fun k ih ↦
      Function.iterate_succ' f k ▸ hf_mono.comp ih (hf_maps.iterate k)
  have hf_lt : ∀ x ∈ Ioc (0 : ℝ) 1, f x < x := fun x hx ↦ by
    have hsub : Icc 0 x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hx.1 (hf_cont.mono hsub)
      (fun z hz ↦ (hf_diff z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
    have hdc := h.deriv_lt_one_of_ne_fixed h0_mem hder0 (hsub (Ioo_subset_Icc_self hc)) hc.1.ne'
    rw [abs_of_pos (hfd_pos c (hsub (Ioo_subset_Icc_self hc)))] at hdc
    rw [hf0, sub_zero, sub_zero] at hce
    have hfx : f x = deriv f c * x := by rw [hce, div_mul_cancel₀ _ hx.1.ne']
    nlinarith [hx.1]
  have hf1_pos : 0 < f 1 := hf0 ▸ hf_mono h0_mem h1_mem zero_lt_one
  have hf1_lt : f 1 < 1 := hf_lt 1 ⟨zero_lt_one, le_rfl⟩
  let q : ℕ → ℝ := fun k ↦ f^[k] 1
  have hq_mem : ∀ k, q k ∈ Ioc (0 : ℝ) 1 := Nat.rec ⟨zero_lt_one, le_rfl⟩ fun k ih ↦ by
    dsimp only [q]; rw [Function.iterate_succ_apply']
    exact ⟨hf0 ▸ hf_mono h0_mem ⟨ih.1.le, ih.2⟩ ih.1, (hf_lt _ ih).le.trans ih.2⟩
  have hq_anti : ∀ k, q (k + 1) < q k := fun k ↦ by
    dsimp only [q]; rw [Function.iterate_succ_apply']; exact hf_lt _ (hq_mem k)
  have hq_sum : ∀ m : ℕ, ∑ k ∈ Finset.range m, (q k - q (k + 1)) = 1 - q m :=
    Nat.rec (by simp [q]) fun m ih ↦ by rw [Finset.sum_range_succ, ih]; ring
  have hfn_pos : ∀ k, ∀ x ∈ Icc 0 1, 0 < deriv (f^[k]) x := fun k x hx ↦ by
    rw [(deriv_iterate_eq_prod hf_maps hf_diff k hx).2]
    exact Finset.prod_pos fun m _ ↦ hfd_pos _ (hf_maps.iterate m hx)
  have hcd_d : ContDiffOn ℝ 1 (deriv f) U :=
    hcd2.deriv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hlog_deriv : ∀ x ∈ Icc 0 1,
      HasDerivAt (fun z ↦ Real.log (deriv f z)) (deriv (deriv f) x / deriv f x) x := fun x hx ↦
    ((hcd_d.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hXU hx))).hasDerivAt.log
      (hfd_pos x hx).ne'
  obtain ⟨zM, _, hzM_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩
    (((hcd_d.continuousOn_deriv_of_isOpen hU le_rfl).mono hXU).div hfd_cont
      fun x hx ↦ (hfd_pos x hx).ne').abs
  let M : ℝ := |deriv (deriv f) zM / deriv f zM|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hlog_lip : ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1,
      |Real.log (deriv f u) - Real.log (deriv f v)| ≤ M * |u - v| := fun u hu v hv ↦
    abs_sub_image_le_of_abs_deriv_le (convex_Icc 0 1)
      (fun z hz ↦ (hlog_deriv z hz).differentiableAt)
      (fun z hz ↦ by rw [(hlog_deriv z hz).deriv]; exact hzM_max hz) hu hv
  have hlog_fn : ∀ (m : ℕ) {u v : ℝ}, u ∈ Icc 0 1 → v ∈ Icc 0 1 →
      Real.log (deriv (f^[m]) v / deriv (f^[m]) u) =
        ∑ k ∈ Finset.range m, (Real.log (deriv f (f^[k] v)) - Real.log (deriv f (f^[k] u))) :=
    fun m _ _ hu hv ↦ by
      rw [Real.log_div (hfn_pos m _ hv).ne' (hfn_pos m _ hu).ne',
        (deriv_iterate_eq_prod hf_maps hf_diff m hv).2,
        (deriv_iterate_eq_prod hf_maps hf_diff m hu).2,
        Real.log_prod fun k _ ↦ (hfd_pos _ (hf_maps.iterate k hv)).ne',
        Real.log_prod fun k _ ↦ (hfd_pos _ (hf_maps.iterate k hu)).ne', Finset.sum_sub_distrib]
  have hJ_maps : ∀ k : ℕ, ∀ x ∈ Icc (f 1) 1, f^[k] x ∈ Icc (q (k + 1)) (q k) := fun k x hx ↦ by
    have hq_succ : q (k + 1) = f^[k] (f 1) := by dsimp only [q]; rw [Function.iterate_succ_apply]
    exact ⟨hq_succ ▸ (hfn_mono k).monotoneOn ⟨hf1_pos.le, hf1_lt.le⟩
      ⟨hf1_pos.le.trans hx.1, hx.2⟩ hx.1,
      (hfn_mono k).monotoneOn ⟨hf1_pos.le.trans hx.1, hx.2⟩ h1_mem hx.2⟩
  have hbd_unif : ∀ (m : ℕ) {u v : ℝ}, u ∈ Icc (f 1) 1 → v ∈ Icc (f 1) 1 →
      deriv (f^[m]) v ≤ Real.exp M * deriv (f^[m]) u := fun m {u v} hu hv ↦ by
    have huI : u ∈ Icc 0 1 := ⟨hf1_pos.le.trans hu.1, hu.2⟩
    have hvI : v ∈ Icc 0 1 := ⟨hf1_pos.le.trans hv.1, hv.2⟩
    refine (div_le_iff₀ (hfn_pos m u huI)).mp
      ((Real.log_le_iff_le_exp (div_pos (hfn_pos m v hvI) (hfn_pos m u huI))).mp ?_)
    rw [hlog_fn m huI hvI]
    calc ∑ k ∈ Finset.range m, (Real.log (deriv f (f^[k] v)) - Real.log (deriv f (f^[k] u)))
        ≤ ∑ k ∈ Finset.range m, M * (q k - q (k + 1)) := Finset.sum_le_sum fun k _ ↦ by
          refine (le_abs_self _).trans ((hlog_lip _ (hf_maps.iterate k hvI)
            _ (hf_maps.iterate k huI)).trans ?_)
          refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hM0
          · linarith [(hJ_maps k v hv).1, (hJ_maps k u hu).2]
          · linarith [(hJ_maps k v hv).2, (hJ_maps k u hu).1]
      _ = M * (1 - q m) := by rw [← Finset.mul_sum, hq_sum m]
      _ ≤ M := by nlinarith [(hq_mem m).1]
  have hfn_cont : ∀ k : ℕ, ContinuousOn (f^[k]) (Icc 0 1) :=
    Nat.rec continuousOn_id fun k ih ↦
      Function.iterate_succ' f k ▸ hf_cont.comp ih (hf_maps.iterate k)
  let K₀ : ℝ := max 1 (M * Real.exp M / (1 - f 1))
  obtain ⟨zc, hzc, hzc_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hfd_cont
  let c_j : ℝ := deriv f zc
  have hcj_pos : 0 < c_j := hfd_pos zc hzc
  let K₁ : ℝ := Real.exp (-M) * c_j / (1 - f 1)
  refine ⟨K₀, le_max_left _ _, K₁,
    div_pos (mul_pos (Real.exp_pos _) hcj_pos) (sub_pos.mpr hf1_lt), ?_, ?_⟩
  · intro x hx y hy n _
    have hxI : x ∈ Icc 0 1 := ⟨hf1_pos.le.trans hx.1, hx.2⟩
    have hyI : y ∈ Icc 0 1 := ⟨hf1_pos.le.trans hy.1, hy.2⟩
    have hJsub : Icc (f 1) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hf1_pos.le
    rw [abs_of_pos (hfn_pos n y hyI), abs_of_pos (hfn_pos n x hxI), hlog_fn n hxI hyI]
    have hmvt_int : ∀ (k : ℕ) {u v : ℝ}, u ∈ Icc (f 1) 1 → v ∈ Icc (f 1) 1 → u < v →
        ∃ ξ ∈ Icc (f 1) 1, f^[k] v - f^[k] u = deriv (f^[k]) ξ * (v - u) := fun k u v hu hv huv ↦ by
      have hsub : Icc u v ⊆ Icc (f 1) 1 := (convex_Icc (f 1) 1).ordConnected.out hu hv
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (f^[k]) huv
        ((hfn_cont k).mono (hsub.trans hJsub))
        (fun z hz ↦ (deriv_iterate_eq_prod hf_maps hf_diff k
          (hJsub (hsub (Ioo_subset_Icc_self hz)))).1.differentiableWithinAt)
      refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ), ?_⟩
      rw [hξ_eq, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
    have hstep : ∀ k : ℕ, |f^[k] y - f^[k] x| ≤
        (Real.exp M / (1 - f 1)) * (q k - q (k + 1)) * |x - y| := fun k ↦ by
      obtain ⟨η, hη, hη_eq⟩ := hmvt_int k ⟨le_rfl, hf1_lt.le⟩ ⟨hf1_lt.le, le_rfl⟩ hf1_lt
      have hq_diff : q k - q (k + 1) = deriv (f^[k]) η * (1 - f 1) := by
        simpa [q, Function.iterate_succ_apply] using hη_eq
      have hmvt : ∃ ξ ∈ Icc (f 1) 1, |f^[k] y - f^[k] x| = deriv (f^[k]) ξ * |x - y| := by
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · obtain ⟨ξ, hξ, heq⟩ := hmvt_int k hx hy hxy
          exact ⟨ξ, hξ, by rw [heq, abs_mul, abs_of_pos (hfn_pos k ξ (hJsub hξ)),
            abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]⟩
        · exact ⟨1, right_mem_Icc.mpr hf1_lt.le, by simp⟩
        · obtain ⟨ξ, hξ, heq⟩ := hmvt_int k hy hx hyx
          exact ⟨ξ, hξ, by rw [abs_sub_comm (f^[k] y), heq, abs_mul,
            abs_of_pos (hfn_pos k ξ (hJsub hξ)), abs_of_pos (sub_pos.mpr hyx)]⟩
      obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt
      rw [hξ_eq, hq_diff, show (Real.exp M / (1 - f 1)) * (deriv (f^[k]) η * (1 - f 1)) =
          Real.exp M * deriv (f^[k]) η by field_simp [(sub_pos.mpr hf1_lt).ne']]
      exact mul_le_mul_of_nonneg_right (hbd_unif k hη hξ) (abs_nonneg _)
    calc ∑ k ∈ Finset.range n, (Real.log (deriv f (f^[k] y)) - Real.log (deriv f (f^[k] x)))
        ≤ ∑ k ∈ Finset.range n, M * ((Real.exp M / (1 - f 1)) * (q k - q (k + 1)) * |x - y|) :=
          Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans
            ((hlog_lip _ (hf_maps.iterate k hyI) _ (hf_maps.iterate k hxI)).trans
              (mul_le_mul_of_nonneg_left (hstep k) hM0))
      _ = (M * Real.exp M / (1 - f 1)) * (1 - q n) * |x - y| := by
          rw [← hq_sum n, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (M * Real.exp M / (1 - f 1)) * |x - y| := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right
            (div_nonneg (mul_nonneg hM0 (Real.exp_pos M).le) (sub_pos.mpr hf1_lt).le)
            (by linarith [(hq_mem n).1])) (abs_nonneg _)
      _ ≤ K₀ * |x - y| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  · intro i hij x hx n hn
    have hfi_mem : φ i x ∈ Icc (f 1) 1 := by
      have hdisj : Disjoint (f '' Ioo 0 1) (φ i '' Ioo 0 1) := by
        simpa [interior_Icc] using (satisfiesIntervalOSC_iff.mp h.osc) hij.symm
      have hfIoo : Ioo 0 (f 1) ⊆ f '' Ioo 0 1 := fun t ht ↦ by
        obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc zero_le_one hf_cont
          ⟨hf0.symm ▸ ht.1.le, ht.2.le⟩
        exact ⟨z, ⟨lt_of_le_of_ne hz.1 fun h0 ↦ ht.1.ne (by rw [← hzt, ← h0, hf0]),
          lt_of_le_of_ne hz.2 fun h1 ↦ ht.2.ne (by rw [← hzt, h1])⟩, hzt⟩
      have hS_conn : IsPreconnected (φ i '' Ioo 0 1) :=
        isPreconnected_Ioo.image (φ i) ((h.continuousOn_X i).mono Ioo_subset_Icc_self)
      have hpos_ex : ∃ y ∈ φ i '' Ioo 0 1, 0 < y := by
        by_contra hall; push Not at hall
        have h14 : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
        have h12 : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
        have hEq : φ i (1 / 4) = φ i (1 / 2) := by
          linarith [(h.mapsTo_X i (Ioo_subset_Icc_self h14)).1,
            (h.mapsTo_X i (Ioo_subset_Icc_self h12)).1,
            hall _ ⟨1 / 4, h14, rfl⟩, hall _ ⟨1 / 2, h12, rfl⟩]
        have hsub : Icc (1 / 4 : ℝ) (1 / 2) ⊆ Icc 0 1 :=
          fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (φ i) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
          ((h.continuousOn_X i).mono hsub) (fun z hz ↦
            (h.differentiableAt_X i (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
        rw [hEq, sub_self, zero_div] at hce; exact hne0 i c (hsub (Ioo_subset_Icc_self hc)) hce
      have hIoo_ge : φ i '' Ioo 0 1 ⊆ Icc (f 1) 1 := fun w hw ↦ by
        have hwX := (image_mono Ioo_subset_Icc_self).trans (h.mapsTo_X i).image_subset hw
        refine ⟨le_of_not_gt fun hlt ↦ ?_, hwX.2⟩
        obtain ⟨y, hy, hy0⟩ := hpos_ex
        have hy_ge : f 1 ≤ y :=
          le_of_not_gt fun hylt ↦ disjoint_left.mp hdisj (hfIoo ⟨hy0, hylt⟩) hy
        rcases eq_or_lt_of_le hwX.1 with hw0 | hw0
        · exact disjoint_left.mp hdisj
            (@hfIoo (f 1 / 2) ⟨by linarith [hf1_pos], by linarith [hf1_pos]⟩)
            (hS_conn.ordConnected.out hw hy ⟨by linarith [hf1_pos], by linarith [hf1_pos]⟩)
        · exact disjoint_left.mp hdisj (hfIoo ⟨hw0, hlt⟩) hw
      exact (image_Icc_subset_closure_image_Ioo_unit (h.continuousOn_X i)).trans
        (isClosed_Icc.closure_subset_iff.mpr hIoo_ge) ⟨x, hx, rfl⟩
    have hJsub : Icc (f 1) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hf1_pos.le
    obtain ⟨z, hz, hz_eq⟩ := exists_deriv_eq_slope (f^[n]) hf1_lt ((hfn_cont n).mono hJsub)
      (fun t ht ↦ (deriv_iterate_eq_prod hf_maps hf_diff n
        (hJsub (Ioo_subset_Icc_self ht))).1.differentiableWithinAt)
    have hqn_diff : q n - q (n + 1) = deriv (f^[n]) z * (1 - f 1) := by
      have hq1 : q (n + 1) = f^[n] (f 1) := by dsimp only [q]; rw [Function.iterate_succ_apply]
      rw [hq1, hz_eq, div_mul_cancel₀ _ (sub_pos.mpr hf1_lt).ne']
    have hq_lt : q n < q (n - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hq_anti (n - 1)
    have hsub_q : Icc (q n) (q (n - 1)) ⊆ Icc 0 1 := fun t ht ↦
      ⟨(hq_mem n).1.le.trans ht.1, ht.2.trans (hq_mem (n - 1)).2⟩
    obtain ⟨w, hw, hw_eq⟩ := exists_deriv_eq_slope f hq_lt (hf_cont.mono hsub_q)
      (fun t ht ↦ (hf_diff t (hsub_q (Ioo_subset_Icc_self ht))).differentiableWithinAt)
    have hq_step : c_j * (q (n - 1) - q n) ≤ q n - q (n + 1) := by
      have h1 : f (q (n - 1)) = q n := by
        dsimp only [q]
        rw [← Function.iterate_succ_apply' f (n - 1) 1, show (n - 1).succ = n by omega]
      have h2 : f (q n) = q (n + 1) := by dsimp only [q]; rw [Function.iterate_succ_apply' f n 1]
      have hslope : f (q (n - 1)) - f (q n) = deriv f w * (q (n - 1) - q n) := by
        rw [hw_eq, div_mul_cancel₀ _ (sub_pos.mpr hq_lt).ne']
      rw [show q n - q (n + 1) = f (q (n - 1)) - f (q n) by rw [h1, h2], hslope]
      exact mul_le_mul_of_nonneg_right
        (hzc_min (hsub_q (Ioo_subset_Icc_self hw))) (sub_pos.mpr hq_lt).le
    have hden_pos : 0 < q (n - 1) - q n := sub_pos.mpr hq_lt
    rw [show |(f^[n]) 1 - (f^[n - 1]) 1| = q (n - 1) - q n by
        dsimp only [q]; rw [abs_sub_comm, abs_of_pos hden_pos],
      abs_of_pos (hfn_pos n (φ i x) (h.mapsTo_X i hx)), le_div_iff₀ hden_pos]
    have hcomb : c_j * (q (n - 1) - q n) ≤ Real.exp M * deriv (f^[n]) (φ i x) * (1 - f 1) :=
      hq_step.trans (hqn_diff.trans_le
        (mul_le_mul_of_nonneg_right (hbd_unif n hfi_mem (Ioo_subset_Icc_self hz))
          (sub_pos.mpr hf1_lt).le))
    have hexp_mul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-M)).le
    have hsimp : Real.exp (-M) * (Real.exp M * deriv (f^[n]) (φ i x) * (1 - f 1)) =
        deriv (f^[n]) (φ i x) * (1 - f 1) := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hsimp] at hexp_mul
    convert (div_le_iff₀ (sub_pos.mpr hf1_lt)).mpr hexp_mul using 1; dsimp only [K₁]; ring

/-- **Repaired Local Distortion and Contraction Lemma**: for any $C^2$ parabolic IFS on `[0, 1]`
with nonvanishing derivatives on `[0, 1]`, there exist uniform constants `K₀ ≥ 1` and `K₁ > 0`
such that for every parabolic branch `φ j` fixing `0` with `|deriv (φ j) 0| = 1`:
- (a) logarithmic distortion along iterates `(φ j)^[n]` (`n ≥ 1`) is `K₀`-Lipschitz on `[φ j 1, 1]`;
- (b) for every `i ≠ j`, `x ∈ [0, 1]`, and `n ≥ 2`, `|deriv (φ j^[n]) (φ i x)|` dominates
  `K₁ * |(φ j^[n]) 1 - (φ j^[n - 1]) 1|`. -/
theorem exists_distortion_bounds_parabolic (h : IsParabolicIFS φ (Icc 0 1))
    (hC2 : ∀ i : ι, ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (φ i) U)
    (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0) :
    ∃ K₀ ≥ 1, ∃ K₁ > 0, ∀ j : ι, φ j 0 = 0 → |deriv (φ j) 0| = 1 →
      (∀ x ∈ Icc (φ j 1) 1, ∀ y ∈ Icc (φ j 1) 1, ∀ n : ℕ, 1 ≤ n →
        Real.log (|deriv ((φ j)^[n]) y| / |deriv ((φ j)^[n]) x|) ≤ K₀ * |x - y|) ∧
      (∀ i : ι, i ≠ j → ∀ x ∈ Icc 0 1, ∀ n : ℕ, 2 ≤ n →
        K₁ ≤ |deriv ((φ j)^[n]) (φ i x)| / |((φ j)^[n]) 1 - ((φ j)^[n - 1]) 1|) := by
  classical
  let P : Set ι := {j : ι | φ j 0 = 0 ∧ |deriv (φ j) 0| = 1}
  have hP_fin : P.Finite := h.finite_parabolicIndex.subset fun j hj ↦
    isParabolicIndex_iff.mpr ⟨0, left_mem_Icc.mpr zero_le_one, hj.1, hj.2⟩
  let S : Finset ι := hP_fin.toFinset
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨1, le_rfl, 1, zero_lt_one, fun j h0 hd0 ↦ ?_⟩
    exfalso
    have hjS : j ∈ S := hP_fin.mem_toFinset.mpr ⟨h0, hd0⟩
    simp [hS_emp] at hjS
  · choose K₀_fn hK₀_ge1 K₁_fn hK₁_pos hbounds using fun j : S ↦
      exists_distortion_bounds_single h hC2 hne0
        (hP_fin.mem_toFinset.mp j.2).1 (hP_fin.mem_toFinset.mp j.2).2
    let j₀ : S := ⟨hS_ne.choose, hS_ne.choose_spec⟩
    let K₀ : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ _⟩ K₀_fn
    let K₁ : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ _⟩ K₁_fn
    have hK₀ : 1 ≤ K₀ := (hK₀_ge1 j₀).trans (Finset.le_sup' K₀_fn (Finset.mem_univ _))
    have hK₁ : 0 < K₁ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hK₁_pos j
    refine ⟨K₀, hK₀, K₁, hK₁, fun j h0 hd0 ↦ ?_⟩
    let jS : S := ⟨j, hP_fin.mem_toFinset.mpr ⟨h0, hd0⟩⟩
    refine ⟨fun x hx y hy n hn ↦ ((hbounds jS).1 x hx y hy n hn).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' K₀_fn (Finset.mem_univ jS)) (abs_nonneg _)),
      fun i hij x hx n hn ↦ (Finset.inf'_le K₁_fn (Finset.mem_univ jS)).trans
        ((hbounds jS).2 i hij x hx n hn)⟩

end LocalDistortion

/-! ### Section 2: Concrete Genuine-Carrier Witnesses -/

section Witnesses

private noncomputable def lftMap (a b p q : ℝ) (x : ℝ) : ℝ :=
  (a * x + b * (1 - x)) / (p * x + q * (1 - x))

private lemma hasDerivAt_lftMap {a b p q x : ℝ} (hden : p * x + q * (1 - x) ≠ 0) :
    HasDerivAt (lftMap a b p q) ((a * q - b * p) / (p * x + q * (1 - x)) ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ a * t + b * (1 - t)) (a * 1 + b * (0 - 1)) x :=
    ((hasDerivAt_id x).const_mul a).add
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul b)
  have h2 : HasDerivAt (fun t ↦ p * t + q * (1 - t)) (p * 1 + q * (0 - 1)) x :=
    ((hasDerivAt_id x).const_mul p).add
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul q)
  exact (h1.div h2 hden).congr_deriv (by ring)

private lemma lftMap_distortion {a b p q K : ℝ} (hp : 0 < p) (hq : 0 < q) (hK : 1 ≤ K)
    (hpq : p ≤ K * q) (hqp : q ≤ K * p) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |deriv (lftMap a b p q) x| ≤ K ^ 2 * |deriv (lftMap a b p q) y| := by
  have hdx : 0 < p * x + q * (1 - x) := by nlinarith [hx.1, hx.2]
  have hdy : 0 < p * y + q * (1 - y) := by nlinarith [hy.1, hy.2]
  rw [(hasDerivAt_lftMap hdx.ne').deriv, (hasDerivAt_lftMap hdy.ne').deriv, abs_div, abs_div,
    abs_of_pos (sq_pos_of_pos hdx), abs_of_pos (sq_pos_of_pos hdy)]
  have hratio : p * y + q * (1 - y) ≤ K * (p * x + q * (1 - x)) := by
    have hmin : min p q ≤ p * x + q * (1 - x) := by
      rcases le_total p q with hle | hge
      · rw [min_eq_left hle]; nlinarith [hx.1, hx.2]
      · rw [min_eq_right hge]; nlinarith [hx.1, hx.2]
    have hmax : p * y + q * (1 - y) ≤ max p q := by
      rcases le_total p q with hle | hge
      · rw [max_eq_right hle]; nlinarith [hy.1, hy.2]
      · rw [max_eq_left hge]; nlinarith [hy.1, hy.2]
    have hmax_le : max p q ≤ K * min p q := by
      rcases le_total p q with hle | hge
      · rw [max_eq_right hle, min_eq_left hle]; exact hqp
      · rw [max_eq_left hge, min_eq_right hge]; exact hpq
    exact hmax.trans (hmax_le.trans (mul_le_mul_of_nonneg_left hmin (zero_le_one.trans hK)))
  have hsq : (p * y + q * (1 - y)) ^ 2 ≤ K ^ 2 * (p * x + q * (1 - x)) ^ 2 := by
    have := mul_self_le_mul_self hdy.le hratio
    linarith [show (K * (p * x + q * (1 - x))) ^ 2 = K ^ 2 * (p * x + q * (1 - x)) ^ 2 by ring]
  rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hdx) (sq_pos_of_pos hdy)]
  have := mul_le_mul_of_nonneg_left hsq (abs_nonneg (a * q - b * p))
  linarith

private lemma deriv_eq_of_eqOn_nbhd {f g : ℝ → ℝ} {a b : ℝ}
    (heq : ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧ EqOn f g U) {x : ℝ} (hx : x ∈ Icc a b) :
    deriv f x = deriv g x := by
  obtain ⟨U, hU, hsub, hfg⟩ := heq
  exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds (hsub hx)) hfg)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma mkTwoBranchParabolicIFS {φ : Fin 2 → ℝ → ℝ}
    (hmaps : ∀ i : Fin 2, MapsTo (φ i) (Icc 0 1) (Icc 0 1))
    (hC1 : ∀ i : Fin 2, ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 1 (φ i) U)
    (hdisj : Disjoint (φ 0 '' Ioo 0 1) (φ 1 '' Ioo 0 1))
    (hcontr : ∀ i : Fin 2, ∀ x ∈ Icc 0 1, |deriv (φ i) x| ≤ 1)
    (hparab : ∀ i : Fin 2, ∀ x ∈ Icc 0 1, |deriv (φ i) x| = 1 →
      φ i x = x ∧ ∀ y ∈ Icc 0 1, φ i y = y → y = x)
    (hfin : Set.Finite {p : Fin 2 × ℝ | p.2 ∈ Icc 0 1 ∧ φ p.1 p.2 = p.2 ∧ |deriv (φ p.1) p.2| = 1})
    (hbd : ∃ C ≥ 1, ∀ (ω : ℕ → Fin 2) (n : ℕ), 2 ≤ n →
      (¬ IsParabolicIndex φ (Icc 0 1) (ω (n - 1)) ∨ ω (n - 2) ≠ ω (n - 1)) →
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
        |deriv (wordMap φ (seqRestrict ω n)) x| ≤ C * |deriv (wordMap φ (seqRestrict ω n)) y|) :
    IsParabolicIFS φ (Icc 0 1) := by
  have hInt : IsIntervalIFS φ (Icc 0 1) :=
    isIntervalIFS_iff.mpr ⟨inferInstance, inferInstance, ⟨0, 1, zero_lt_one, rfl⟩, hmaps, hC1⟩
  refine isParabolicIFS_iff.mpr ⟨hInt, satisfiesIntervalOSC_iff.mpr fun i j hij ↦ ?_,
    hcontr, hparab, hfin, hbd⟩
  dsimp only
  rw [interior_Icc]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · exact (hij rfl).elim
  · exact hdisj
  · exact hdisj.symm
  · exact (hij rfl).elim

/-- The Farey parabolic IFS on `[0, 1]`: `φ 0 x = x / (x + 1)` and `φ 1 x = 1 / (2 - x)`. -/
noncomputable def fareyIFS : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then x / (x + 1) else 1 / (2 - x)

lemma fareyIFS_def (i : Fin 2) (x : ℝ) :
    fareyIFS i x = if i = 0 then x / (x + 1) else 1 / (2 - x) := by rfl

@[simp, grind =]
lemma fareyIFS_zero (x : ℝ) : fareyIFS 0 x = x / (x + 1) := by rfl

@[simp, grind =]
lemma fareyIFS_one (x : ℝ) : fareyIFS 1 x = 1 / (2 - x) := by rfl

private lemma fareyIFS_hasDerivAt_zero {x : ℝ} (hx : x + 1 ≠ 0) :
    HasDerivAt (fareyIFS 0) (1 / (x + 1) ^ 2) x := by
  have h : HasDerivAt (fun t ↦ t / (t + 1))
      ((1 * (x + 1) - x * (1 + 0)) / (x + 1) ^ 2) x :=
    (hasDerivAt_id x).div ((hasDerivAt_id x).add (hasDerivAt_const x (1 : ℝ))) hx
  exact h.congr_deriv (by ring)

private lemma fareyIFS_hasDerivAt_one {x : ℝ} (hx : 2 - x ≠ 0) :
    HasDerivAt (fareyIFS 1) (1 / (2 - x) ^ 2) x := by
  have h : HasDerivAt (fun t ↦ 1 / (2 - t))
      ((0 * (2 - x) - 1 * (0 - 1)) / (2 - x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)) hx
  exact h.congr_deriv (by ring)

private lemma fareyIFS_isOpen_preimage_zero {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (Ioi (-1 : ℝ) ∩ fareyIFS 0 ⁻¹' U) := by
  refine isOpen_iff_mem_nhds.mpr fun x ⟨hx1, hxU⟩ ↦ Filter.inter_mem (isOpen_Ioi.mem_nhds hx1) ?_
  have hne : x + 1 ≠ 0 := by have := mem_Ioi.mp hx1; linarith
  exact (fareyIFS_hasDerivAt_zero hne).continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)

private lemma fareyIFS_isOpen_preimage_one {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (Iio (2 : ℝ) ∩ fareyIFS 1 ⁻¹' U) := by
  refine isOpen_iff_mem_nhds.mpr fun x ⟨hx2, hxU⟩ ↦ Filter.inter_mem (isOpen_Iio.mem_nhds hx2) ?_
  have hne : 2 - x ≠ 0 := by have := mem_Iio.mp hx2; linarith
  exact (fareyIFS_hasDerivAt_one hne).continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)

/-- Both branches of `PaperLib.Dynamics.fareyIFS` are $C^2$ on open neighborhoods of `[0, 1]`. -/
theorem fareyIFS_contDiffOn_two :
    ∀ i : Fin 2, ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (fareyIFS i) U := by
  intro i
  fin_cases i
  · refine ⟨Ioi (-1 : ℝ), isOpen_Ioi, fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1]), ?_⟩
    exact contDiffOn_id.div (contDiffOn_id.add contDiffOn_const) fun x hx ↦ by
      have hx' : -1 < x := mem_Ioi.mp hx; linarith
  · refine ⟨Iio (2 : ℝ), isOpen_Iio, fun x hx ↦ mem_Iio.mpr (by linarith [hx.2]), ?_⟩
    exact contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun x hx ↦ by
      have hx' : x < 2 := mem_Iio.mp hx; linarith

/-- Both branches of `PaperLib.Dynamics.fareyIFS` have nonvanishing derivatives on `[0, 1]`. -/
theorem fareyIFS_deriv_ne_zero :
    ∀ i : Fin 2, ∀ x ∈ Icc 0 1, deriv (fareyIFS i) x ≠ 0 := by
  intro i x hx
  rcases fin2_cases i with rfl | rfl
  · have hpos : 0 < x + 1 := by linarith [hx.1]
    rw [(fareyIFS_hasDerivAt_zero hpos.ne').deriv]
    exact (div_pos zero_lt_one (sq_pos_of_pos hpos)).ne'
  · have hpos : 0 < 2 - x := by linarith [hx.2]
    rw [(fareyIFS_hasDerivAt_one hpos.ne').deriv]
    exact (div_pos zero_lt_one (sq_pos_of_pos hpos)).ne'

private lemma fareyIFS_wordMap_lft (w : Word (Fin 2)) :
    ∃ a b p q : ℝ, 1 ≤ p ∧ 1 ≤ q ∧
      ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ EqOn (wordMap fareyIFS w) (lftMap a b p q) U := by
  refine List.reverseRecOn w ?_ ?_
  · refine ⟨1, 0, 1, 1, le_rfl, le_rfl, univ, isOpen_univ, subset_univ _, fun x _ ↦ ?_⟩
    simp [lftMap]
  · intro u i ⟨a, b, p, q, hp, hq, U, hU, hXU, hEq⟩
    rcases fin2_cases i with rfl | rfl
    · refine ⟨a + b, b, p + q, q, by linarith, hq,
        Ioi (-1 : ℝ) ∩ fareyIFS 0 ⁻¹' U, fareyIFS_isOpen_preimage_zero hU,
        fun x hx ↦ ⟨mem_Ioi.mpr (by linarith [hx.1]), hXU ⟨div_nonneg hx.1 (by linarith [hx.1]),
          (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩⟩, fun x hx ↦ ?_⟩
      rw [wordMap_append, Function.comp_apply, wordMap_singleton, hEq hx.2]
      have hx1 : x + 1 ≠ 0 := by have := mem_Ioi.mp hx.1; linarith
      dsimp only [lftMap]; rw [fareyIFS_zero]
      have h1 : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp [hx1]; ring
      rw [h1]; field_simp [hx1]; ring
    · refine ⟨a, a + b, p, p + q, hp, by linarith,
        Iio (2 : ℝ) ∩ fareyIFS 1 ⁻¹' U, fareyIFS_isOpen_preimage_one hU,
        fun x hx ↦ ⟨mem_Iio.mpr (by linarith [hx.2]), hXU ⟨div_nonneg zero_le_one
          (by linarith [hx.2]), (div_le_one (by linarith [hx.2])).mpr (by linarith [hx.2])⟩⟩,
        fun x hx ↦ ?_⟩
      rw [wordMap_append, Function.comp_apply, wordMap_singleton, hEq hx.2]
      have hx2 : 2 - x ≠ 0 := by have := mem_Iio.mp hx.1; linarith
      dsimp only [lftMap]; rw [fareyIFS_one]
      have h1 : 1 - 1 / (2 - x) = (1 - x) / (2 - x) := by field_simp [hx2]; ring
      rw [h1]; field_simp [hx2]; ring

/-- Every index of `PaperLib.Dynamics.fareyIFS` is parabolic, illustrating why the finite
hyperbolic subsystem approximation requires at least one non-parabolic index. -/
theorem fareyIFS_all_parabolic : ∀ i : Fin 2, IsParabolicIndex fareyIFS (Icc 0 1) i := by
  intro i
  rcases fin2_cases i with rfl | rfl
  · exact isParabolicIndex_iff.mpr ⟨0, left_mem_Icc.mpr zero_le_one, by simp, by
      rw [(fareyIFS_hasDerivAt_zero (by norm_num)).deriv]; norm_num⟩
  · exact isParabolicIndex_iff.mpr ⟨1, right_mem_Icc.mpr zero_le_one, by norm_num, by
      rw [(fareyIFS_hasDerivAt_one (by norm_num)).deriv]; norm_num⟩

/-- The Farey IFS `PaperLib.Dynamics.fareyIFS` is a parabolic IFS on `[0, 1]`. -/
theorem isParabolicIFS_fareyIFS : IsParabolicIFS fareyIFS (Icc 0 1) := by
  have hmaps : ∀ i : Fin 2, MapsTo (fareyIFS i) (Icc 0 1) (Icc 0 1) := fun i x hx ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact ⟨div_nonneg hx.1 (by linarith [hx.1]),
        (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩
    · exact ⟨div_nonneg zero_le_one (by linarith [hx.2]),
        (div_le_one (by linarith [hx.2])).mpr (by linarith [hx.2])⟩
  refine mkTwoBranchParabolicIFS hmaps
    (fun i ↦ let ⟨U, hU, hsub, hcd⟩ := fareyIFS_contDiffOn_two i
      ⟨U, hU, hsub, hcd.of_le (by norm_num)⟩)
    (disjoint_left.mpr fun _ ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩ ↦ by
      have hxy : fareyIFS 0 x = fareyIFS 1 y := hfx.trans hfy.symm
      rw [fareyIFS_zero, fareyIFS_one] at hxy
      have h1 : x / (x + 1) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith [hx.1]) zero_lt_two]; linarith [hx.2]
      have h2 : 1 / 2 < 1 / (2 - y) := by
        rw [div_lt_div_iff₀ zero_lt_two (by linarith [hy.2])]; linarith [hy.1]
      linarith)
    (fun i x hx ↦ by
      rcases fin2_cases i with rfl | rfl
      · have hpos : 0 < x + 1 := by linarith [hx.1]
        rw [(fareyIFS_hasDerivAt_zero hpos.ne').deriv,
          abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos))]
        exact (div_le_one (sq_pos_of_pos hpos)).mpr (by nlinarith [hx.1])
      · have hpos : 0 < 2 - x := by linarith [hx.2]
        rw [(fareyIFS_hasDerivAt_one hpos.ne').deriv,
          abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos))]
        exact (div_le_one (sq_pos_of_pos hpos)).mpr (by nlinarith [hx.2]))
    (fun i x hx hder ↦ by
      rcases fin2_cases i with rfl | rfl
      · have hpos : 0 < x + 1 := by linarith [hx.1]
        rw [(fareyIFS_hasDerivAt_zero hpos.ne').deriv,
          abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos)),
          div_eq_one_iff_eq (sq_pos_of_pos hpos).ne'] at hder
        have hx0 : x = 0 := by nlinarith [hx.1]
        subst hx0
        refine ⟨by simp, fun y hy hfix ↦ ?_⟩
        simp only [fareyIFS_zero] at hfix
        have := (div_eq_iff (by linarith [hy.1] : y + 1 ≠ 0)).mp hfix
        nlinarith [hy.1]
      · have hpos : 0 < 2 - x := by linarith [hx.2]
        rw [(fareyIFS_hasDerivAt_one hpos.ne').deriv,
          abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos)),
          div_eq_one_iff_eq (sq_pos_of_pos hpos).ne'] at hder
        have hx1 : x = 1 := by nlinarith [hx.2]
        subst hx1
        refine ⟨by norm_num, fun y hy hfix ↦ ?_⟩
        simp only [fareyIFS_one] at hfix
        have := (div_eq_iff (by linarith [hy.2] : 2 - y ≠ 0)).mp hfix
        nlinarith [hy.2])
    (((Set.finite_univ (α := Fin 2)).prod (Set.toFinite ({0, 1} : Set ℝ))).subset fun ⟨i, x⟩
        ⟨hx, _, hder⟩ ↦ by
      refine ⟨mem_univ i, ?_⟩
      rcases fin2_cases i with rfl | rfl
      · have hpos : 0 < x + 1 := by linarith [hx.1]
        rw [(fareyIFS_hasDerivAt_zero hpos.ne').deriv,
          abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos)),
          div_eq_one_iff_eq (sq_pos_of_pos hpos).ne'] at hder
        left; nlinarith [hx.1]
      · have hpos : 0 < 2 - x := by linarith [hx.2]
        rw [(fareyIFS_hasDerivAt_one hpos.ne').deriv,
          abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos)),
          div_eq_one_iff_eq (sq_pos_of_pos hpos).ne'] at hder
        right; exact mem_singleton_iff.mpr (by nlinarith [hx.2]))
    ⟨4, by norm_num, fun ω n hn hcond x hx y hy ↦ ?_⟩
  have hne : ω (n - 2) ≠ ω (n - 1) := by
    rcases hcond with hnp | hne
    · exact (hnp (fareyIFS_all_parabolic (ω (n - 1)))).elim
    · exact hne
  have hsplit : seqRestrict ω n = seqRestrict ω (n - 2) ++ [ω (n - 2), ω (n - 1)] := by
    have hn2 : n = (n - 2) + 1 + 1 := by omega
    nth_rw 1 [hn2]
    rw [seqRestrict_succ_append, seqRestrict_succ_append, List.append_assoc]
    have h1 : n - 2 + 1 = n - 1 := by omega
    rw [h1]; rfl
  obtain ⟨a, b, p, q, hp, hq, U, hU, hXU, hEq⟩ := fareyIFS_wordMap_lft (seqRestrict ω (n - 2))
  have hstep : ∃ a' b' p' q' : ℝ, 0 < p' ∧ 0 < q' ∧ p' ≤ 2 * q' ∧ q' ≤ 2 * p' ∧
      ∃ V : Set ℝ, IsOpen V ∧ Icc 0 1 ⊆ V ∧
        EqOn (wordMap fareyIFS (seqRestrict ω n)) (lftMap a' b' p' q') V := by
    rcases fin2_cases (ω (n - 2)) with h20 | h21 <;>
      rcases fin2_cases (ω (n - 1)) with h10 | h11
    · exact (hne (h20.trans h10.symm)).elim
    · refine ⟨a + b, a + 2 * b, p + q, p + 2 * q, by linarith, by linarith,
        by linarith, by linarith,
        Iio (2 : ℝ) ∩ fareyIFS 1 ⁻¹' (Ioi (-1 : ℝ) ∩ fareyIFS 0 ⁻¹' U),
        fareyIFS_isOpen_preimage_one (fareyIFS_isOpen_preimage_zero hU),
        fun t ht ↦ ⟨mem_Iio.mpr (by linarith [ht.2]), mem_Ioi.mpr (by linarith [(hmaps 1 ht).1]),
          hXU (hmaps 0 (hmaps 1 ht))⟩, fun t ht ↦ ?_⟩
      rw [hsplit, h20, h11, wordMap_append, Function.comp_apply, wordMap_cons,
        Function.comp_apply, wordMap_singleton, hEq ht.2.2]
      have h2t : 2 - t ≠ 0 := by have := mem_Iio.mp ht.1; linarith
      have h3t : 3 - t ≠ 0 := by have := mem_Iio.mp ht.1; linarith
      dsimp only [lftMap]; rw [fareyIFS_zero, fareyIFS_one]
      have hd1 : 1 / (2 - t) + 1 = (3 - t) / (2 - t) := by field_simp [h2t]; ring
      have hc : 1 / (2 - t) / (1 / (2 - t) + 1) = 1 / (3 - t) := by
        rw [hd1]; field_simp [h2t, h3t]
      have hc1 : 1 - 1 / (3 - t) = (2 - t) / (3 - t) := by field_simp [h3t]; ring
      rw [hc, hc1]; field_simp [h3t]; ring
    · refine ⟨2 * a + b, a + b, 2 * p + q, p + q, by linarith, by linarith,
        by linarith, by linarith,
        Ioi (-1 : ℝ) ∩ fareyIFS 0 ⁻¹' (Iio (2 : ℝ) ∩ fareyIFS 1 ⁻¹' U),
        fareyIFS_isOpen_preimage_zero (fareyIFS_isOpen_preimage_one hU),
        fun t ht ↦ ⟨mem_Ioi.mpr (by linarith [ht.1]), mem_Iio.mpr (by linarith [(hmaps 0 ht).2]),
          hXU (hmaps 1 (hmaps 0 ht))⟩, fun t ht ↦ ?_⟩
      rw [hsplit, h21, h10, wordMap_append, Function.comp_apply, wordMap_cons,
        Function.comp_apply, wordMap_singleton, hEq ht.2.2]
      have ht1 : t + 1 ≠ 0 := by have := mem_Ioi.mp ht.1; linarith
      have ht2 : t + 2 ≠ 0 := by have := mem_Ioi.mp ht.1; linarith
      dsimp only [lftMap]; rw [fareyIFS_zero, fareyIFS_one]
      have hd1 : 2 - t / (t + 1) = (t + 2) / (t + 1) := by field_simp [ht1]; ring
      have hc : 1 / (2 - t / (t + 1)) = (t + 1) / (t + 2) := by
        rw [hd1]; field_simp [ht1, ht2]
      have hc1 : 1 - (t + 1) / (t + 2) = 1 / (t + 2) := by field_simp [ht2]; ring
      rw [hc, hc1]; field_simp [ht2]; ring
    · exact (hne (h21.trans h11.symm)).elim
  obtain ⟨a', b', p', q', hp', hq', hpq', hqp', V, hV, hXV, hEqV⟩ := hstep
  rw [deriv_eq_of_eqOn_nbhd ⟨V, hV, hXV, hEqV⟩ hx, deriv_eq_of_eqOn_nbhd ⟨V, hV, hXV, hEqV⟩ hy]
  have h4 := lftMap_distortion (a := a') (b := b') hp' hq' (by norm_num : (1 : ℝ) ≤ 2)
    hpq' hqp' hx hy
  linarith

private noncomputable def affineLFTIFS (c d : ℝ) : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then x / (x + 1) else (x + c) / d

private lemma affineLFTIFS_wordMap_lft {c d : ℝ} (hc : 0 ≤ c) (hcd : 1 + c ≤ d) (w : Word (Fin 2)) :
    ∃ a b p q : ℝ, 1 ≤ p ∧ 1 ≤ q ∧
      ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧
        EqOn (wordMap (affineLFTIFS c d) w) (lftMap a b p q) U := by
  have hd_pos : 0 < d := by linarith
  refine List.reverseRecOn w ?_ ?_
  · refine ⟨1, 0, 1, 1, le_rfl, le_rfl, univ, isOpen_univ, subset_univ _, fun x _ ↦ ?_⟩
    simp [lftMap]
  · intro u i ⟨a, b, p, q, hp, hq, U, hU, hXU, hEq⟩
    rcases fin2_cases i with rfl | rfl
    · refine ⟨a + b, b, p + q, q, by linarith, hq,
        Ioi (-1 : ℝ) ∩ fareyIFS 0 ⁻¹' U, fareyIFS_isOpen_preimage_zero hU,
        fun x hx ↦ ⟨mem_Ioi.mpr (by linarith [hx.1]), hXU ⟨div_nonneg hx.1 (by linarith [hx.1]),
          (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩⟩, fun x hx ↦ ?_⟩
      rw [wordMap_append, Function.comp_apply, wordMap_singleton]
      have hxU : fareyIFS 0 x ∈ U := hx.2
      rw [fareyIFS_zero] at hxU
      have h0 : affineLFTIFS c d 0 x = x / (x + 1) := rfl
      rw [h0, hEq hxU]
      have hx1 : x + 1 ≠ 0 := by have := mem_Ioi.mp hx.1; linarith
      dsimp only [lftMap]
      have h1 : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp [hx1]; ring
      rw [h1]; field_simp [hx1]; ring
    · refine ⟨(1 + c) * a + (d - 1 - c) * b, c * a + (d - c) * b,
        (1 + c) * p + (d - 1 - c) * q, c * p + (d - c) * q,
        by nlinarith, by nlinarith, (fun t : ℝ ↦ (t + c) / d) ⁻¹' U,
        hU.preimage ((continuous_id.add continuous_const).div_const d),
        fun x hx ↦ hXU ⟨div_nonneg (by linarith [hx.1]) hd_pos.le,
          (div_le_one hd_pos).mpr (by linarith [hx.2])⟩, fun x hx ↦ ?_⟩
      rw [wordMap_append, Function.comp_apply, wordMap_singleton]
      have h1 : affineLFTIFS c d 1 x = (x + c) / d := rfl
      rw [h1, hEq hx]
      dsimp only [lftMap]
      have hnum : a * ((x + c) / d) + b * (1 - (x + c) / d) =
          (((1 + c) * a + (d - 1 - c) * b) * x + (c * a + (d - c) * b) * (1 - x)) / d := by
        field_simp [hd_pos.ne']; ring
      have hden : p * ((x + c) / d) + q * (1 - (x + c) / d) =
          (((1 + c) * p + (d - 1 - c) * q) * x + (c * p + (d - c) * q) * (1 - x)) / d := by
        field_simp [hd_pos.ne']; ring
      rw [hnum, hden, div_div_div_cancel_right₀ hd_pos.ne']

private noncomputable def affineLFTCrossRatio (c d : ℝ) : ℝ :=
  max (max ((1 + c) / c) ((d - 1 - c) / (d - c))) (max (c / (1 + c)) ((d - c) / (d - 1 - c)))

private lemma affineLFTIFS_wordMap_append_one_distortion {c d : ℝ}
    (hc1 : 1 ≤ c) (hc2 : 1 ≤ d - 1 - c) (w : Word (Fin 2)) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |deriv (wordMap (affineLFTIFS c d) (w ++ [1])) x| ≤
      (affineLFTCrossRatio c d) ^ 2 * |deriv (wordMap (affineLFTIFS c d) (w ++ [1])) y| := by
  have hd_pos : 0 < d := by linarith
  have h1c_pos : 0 < 1 + c := by linarith
  have hd1c_pos : 0 < d - 1 - c := by linarith
  have hdc_pos : 0 < d - c := by linarith
  have hc_pos : 0 < c := by linarith
  let K : ℝ := affineLFTCrossRatio c d
  have h11 : 1 + c ≤ K * c := (div_le_iff₀ hc_pos).mp ((le_max_left _ _).trans (le_max_left _ _))
  have h12 : d - 1 - c ≤ K * (d - c) :=
    (div_le_iff₀ hdc_pos).mp ((le_max_right _ _).trans (le_max_left _ _))
  have h21 : c ≤ K * (1 + c) :=
    (div_le_iff₀ h1c_pos).mp ((le_max_left _ _).trans (le_max_right _ _))
  have h22 : d - c ≤ K * (d - 1 - c) :=
    (div_le_iff₀ hd1c_pos).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hK1 : 1 ≤ K := by nlinarith
  obtain ⟨a, b, p, q, hp, hq, U, hU, hXU, hEq⟩ :=
    affineLFTIFS_wordMap_lft (c := c) (d := d) (by linarith) (by linarith) w
  let V : Set ℝ := (fun t : ℝ ↦ (t + c) / d) ⁻¹' U
  have hV_open : IsOpen V := hU.preimage ((continuous_id.add continuous_const).div_const d)
  have hXV : Icc 0 1 ⊆ V := fun t ht ↦ hXU ⟨div_nonneg (by linarith [ht.1]) hd_pos.le,
    (div_le_one hd_pos).mpr (by linarith [ht.2])⟩
  let p' : ℝ := (1 + c) * p + (d - 1 - c) * q
  let q' : ℝ := c * p + (d - c) * q
  have hEqV : EqOn (wordMap (affineLFTIFS c d) (w ++ [1]))
      (lftMap ((1 + c) * a + (d - 1 - c) * b) (c * a + (d - c) * b) p' q') V := by
    intro t ht
    rw [wordMap_append, Function.comp_apply, wordMap_singleton]
    have h1 : affineLFTIFS c d 1 t = (t + c) / d := rfl
    rw [h1, hEq ht]; dsimp only [lftMap, p', q']
    have hnum : a * ((t + c) / d) + b * (1 - (t + c) / d) =
        (((1 + c) * a + (d - 1 - c) * b) * t + (c * a + (d - c) * b) * (1 - t)) / d := by
      field_simp [hd_pos.ne']; ring
    have hden : p * ((t + c) / d) + q * (1 - (t + c) / d) =
        (((1 + c) * p + (d - 1 - c) * q) * t + (c * p + (d - c) * q) * (1 - t)) / d := by
      field_simp [hd_pos.ne']; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hd_pos.ne']
  have hpq : p' ≤ K * q' := by
    dsimp only [p', q']
    calc (1 + c) * p + (d - 1 - c) * q ≤ K * c * p + K * (d - c) * q :=
          add_le_add (mul_le_mul_of_nonneg_right h11 (zero_le_one.trans hp))
            (mul_le_mul_of_nonneg_right h12 (zero_le_one.trans hq))
      _ = K * (c * p + (d - c) * q) := by ring
  have hqp : q' ≤ K * p' := by
    dsimp only [p', q']
    calc c * p + (d - c) * q ≤ K * (1 + c) * p + K * (d - 1 - c) * q :=
          add_le_add (mul_le_mul_of_nonneg_right h21 (zero_le_one.trans hp))
            (mul_le_mul_of_nonneg_right h22 (zero_le_one.trans hq))
      _ = K * ((1 + c) * p + (d - 1 - c) * q) := by ring
  rw [deriv_eq_of_eqOn_nbhd ⟨V, hV_open, hXV, hEqV⟩ hx,
    deriv_eq_of_eqOn_nbhd ⟨V, hV_open, hXV, hEqV⟩ hy]
  exact lftMap_distortion (by dsimp [p']; nlinarith) (by dsimp [q']; nlinarith) hK1 hpq hqp hx hy

/-- Mixed parabolic/hyperbolic IFS witness on `[0, 1]`: `φ 0 x = x / (x + 1)` (parabolic at `0`)
and `φ 1 x = (x + 2) / 4` (uniformly hyperbolic with slope `1 / 4`). -/
noncomputable def parabolicHypWitness : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then x / (x + 1) else (x + 2) / 4

lemma parabolicHypWitness_def (i : Fin 2) (x : ℝ) :
    parabolicHypWitness i x = if i = 0 then x / (x + 1) else (x + 2) / 4 := by rfl

@[simp, grind =]
lemma parabolicHypWitness_zero (x : ℝ) : parabolicHypWitness 0 x = x / (x + 1) := by rfl

@[simp, grind =]
lemma parabolicHypWitness_one (x : ℝ) : parabolicHypWitness 1 x = (x + 2) / 4 := by rfl

private lemma parabolicHypWitness_hasDerivAt_zero {x : ℝ} (hx : x + 1 ≠ 0) :
    HasDerivAt (parabolicHypWitness 0) (1 / (x + 1) ^ 2) x :=
  fareyIFS_hasDerivAt_zero hx

private lemma parabolicHypWitness_hasDerivAt_one (x : ℝ) :
    HasDerivAt (parabolicHypWitness 1) (1 / 4) x :=
  (((hasDerivAt_id x).add (hasDerivAt_const x (2 : ℝ))).div_const 4).congr_deriv (by ring)

/-- Both branches of `PaperLib.Dynamics.parabolicHypWitness` are $C^2$ on open neighborhoods of
`[0, 1]`. -/
theorem parabolicHypWitness_contDiffOn_two :
    ∀ i : Fin 2,
      ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (parabolicHypWitness i) U := by
  intro i
  fin_cases i
  · exact fareyIFS_contDiffOn_two 0
  · exact ⟨univ, isOpen_univ, subset_univ _, (contDiffOn_id.add contDiffOn_const).div_const 4⟩

/-- Both branches of `PaperLib.Dynamics.parabolicHypWitness` have nonvanishing derivatives on
`[0, 1]`. -/
theorem parabolicHypWitness_deriv_ne_zero :
    ∀ i : Fin 2, ∀ x ∈ Icc 0 1, deriv (parabolicHypWitness i) x ≠ 0 := by
  intro i x hx
  rcases fin2_cases i with rfl | rfl
  · exact fareyIFS_deriv_ne_zero 0 x hx
  · rw [(parabolicHypWitness_hasDerivAt_one x).deriv]; norm_num

/-- Index `0` of `PaperLib.Dynamics.parabolicHypWitness` is parabolic (fixing `0` with derivative
`1`). -/
theorem isParabolicIndex_parabolicHypWitness_zero :
    IsParabolicIndex parabolicHypWitness (Icc 0 1) 0 :=
  isParabolicIndex_iff.mpr ⟨0, left_mem_Icc.mpr zero_le_one, by simp, by
    rw [(parabolicHypWitness_hasDerivAt_zero (by norm_num)).deriv]; norm_num⟩

/-- Index `1` of `PaperLib.Dynamics.parabolicHypWitness` is not parabolic (its derivative is
`1 / 4`). -/
theorem not_isParabolicIndex_parabolicHypWitness_one :
    ¬ IsParabolicIndex parabolicHypWitness (Icc 0 1) 1 := by
  intro h
  obtain ⟨x₀, _, _, hder⟩ := isParabolicIndex_iff.mp h
  rw [(parabolicHypWitness_hasDerivAt_one x₀).deriv] at hder
  norm_num at hder

/-- The mixed parabolic/hyperbolic IFS `PaperLib.Dynamics.parabolicHypWitness` is a parabolic IFS
on `[0, 1]`. -/
theorem isParabolicIFS_parabolicHypWitness : IsParabolicIFS parabolicHypWitness (Icc 0 1) := by
  have hmaps : ∀ i : Fin 2, MapsTo (parabolicHypWitness i) (Icc 0 1) (Icc 0 1) := fun i x hx ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact isParabolicIFS_fareyIFS.mapsTo_X 0 hx
    · rw [parabolicHypWitness_one]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine mkTwoBranchParabolicIFS hmaps
    (fun i ↦ let ⟨U, hU, hsub, hcd⟩ := parabolicHypWitness_contDiffOn_two i
      ⟨U, hU, hsub, hcd.of_le (by norm_num)⟩)
    (disjoint_left.mpr fun _ ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩ ↦ by
      have hxy : parabolicHypWitness 0 x = parabolicHypWitness 1 y := hfx.trans hfy.symm
      rw [parabolicHypWitness_zero, parabolicHypWitness_one] at hxy
      have h1 : x / (x + 1) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith [hx.1]) zero_lt_two]; linarith [hx.2]
      linarith [hy.1])
    (fun i x hx ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact isParabolicIFS_fareyIFS.deriv_le_one 0 x hx
      · rw [(parabolicHypWitness_hasDerivAt_one x).deriv]; norm_num)
    (fun i x hx hder ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact isParabolicIFS_fareyIFS.unique_fixed_of_deriv_eq_one 0 x hx hder
      · rw [(parabolicHypWitness_hasDerivAt_one x).deriv] at hder; norm_num at hder)
    ((Set.toFinite ({((0 : Fin 2), (0 : ℝ))} : Set (Fin 2 × ℝ))).subset fun ⟨i, x⟩
        ⟨hx, _, hder⟩ ↦ by
      rcases fin2_cases i with rfl | rfl
      · have hpos : 0 < x + 1 := by linarith [hx.1]
        rw [(parabolicHypWitness_hasDerivAt_zero hpos.ne').deriv,
          abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos)),
          div_eq_one_iff_eq (sq_pos_of_pos hpos).ne'] at hder
        exact mem_singleton_iff.mpr (Prod.ext rfl (by nlinarith [hx.1]))
      · rw [(parabolicHypWitness_hasDerivAt_one x).deriv] at hder; norm_num at hder)
    ⟨36, by norm_num, fun ω n hn hcond x hx y hy ↦ ?_⟩
  have hsplit1 : seqRestrict ω n = seqRestrict ω (n - 1) ++ [ω (n - 1)] := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]; exact seqRestrict_succ_append ω (n - 1)
  change |deriv (wordMap (affineLFTIFS 2 4) (seqRestrict ω n)) x| ≤
    36 * |deriv (wordMap (affineLFTIFS 2 4) (seqRestrict ω n)) y|
  rcases fin2_cases (ω (n - 1)) with h10 | h11
  · have h21 : ω (n - 2) = 1 := by
      rcases hcond with hnp | hne
      · exact (hnp (h10 ▸ isParabolicIndex_parabolicHypWitness_zero)).elim
      · exact (fin2_cases (ω (n - 2))).resolve_left fun h20 ↦ hne (h20.trans h10.symm)
    have hsplit2 : seqRestrict ω n = (seqRestrict ω (n - 2) ++ [1]) ++ [0] := by
      nth_rw 1 [show n = (n - 2) + 1 + 1 by omega]
      rw [seqRestrict_succ_append, seqRestrict_succ_append, show n - 2 + 1 = n - 1 by omega,
        h21, h10]
    have hchain : ∀ t ∈ Icc (0 : ℝ) 1,
        deriv (wordMap (affineLFTIFS 2 4) (seqRestrict ω n)) t =
          deriv (wordMap (affineLFTIFS 2 4) (seqRestrict ω (n - 2) ++ [1]))
            (parabolicHypWitness 0 t) * deriv (parabolicHypWitness 0) t := fun t ht ↦ by
      rw [hsplit2, wordMap_append, wordMap_singleton]
      obtain ⟨_, _, p, q, _, _, U, hU, hXU, hEq⟩ :=
        affineLFTIFS_wordMap_lft (c := 2) (d := 4) (by norm_num) (by norm_num)
          (seqRestrict ω (n - 2) ++ [1])
      have hzt := hmaps 0 ht
      have hden : p * parabolicHypWitness 0 t + q * (1 - parabolicHypWitness 0 t) ≠ 0 :=
        (by nlinarith [hzt.1, hzt.2] :
          0 < p * parabolicHypWitness 0 t + q * (1 - parabolicHypWitness 0 t)).ne'
      change deriv ((wordMap (affineLFTIFS 2 4) (seqRestrict ω (n - 2) ++ [1])) ∘
        (parabolicHypWitness 0)) t = _
      exact deriv_comp t (((hasDerivAt_lftMap hden).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds (hXU hzt)) hEq)).differentiableAt)
        (isParabolicIFS_fareyIFS.differentiableAt_X 0 ht)
    rw [hchain x hx, hchain y hy, abs_mul, abs_mul]
    have hpref := affineLFTIFS_wordMap_append_one_distortion
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 4 - 1 - 2)
      (seqRestrict ω (n - 2)) (hmaps 0 hx) (hmaps 0 hy)
    rw [show affineLFTCrossRatio 2 4 = 2 by unfold affineLFTCrossRatio; norm_num] at hpref
    have hdx_le1 : |deriv (parabolicHypWitness 0) x| ≤ 1 :=
      isParabolicIFS_fareyIFS.deriv_le_one 0 x hx
    have hdy_ge : 1 / 4 ≤ |deriv (parabolicHypWitness 0) y| := by
      have hpos : 0 < y + 1 := by linarith [hy.1]
      rw [(parabolicHypWitness_hasDerivAt_zero hpos.ne').deriv,
        abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hpos)),
        div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hpos)]
      nlinarith [hy.1, hy.2]
    have hmul := mul_le_mul hpref (by linarith : |deriv (parabolicHypWitness 0) x| ≤
        4 * |deriv (parabolicHypWitness 0) y|)
      (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
    have hp := mul_nonneg
      (abs_nonneg (deriv (wordMap (affineLFTIFS 2 4) (seqRestrict ω (n - 2) ++ [1]))
        (parabolicHypWitness 0 y))) (abs_nonneg (deriv (parabolicHypWitness 0) y))
    linarith
  · rw [hsplit1, h11]
    have hpref := affineLFTIFS_wordMap_append_one_distortion
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 4 - 1 - 2)
      (seqRestrict ω (n - 1)) hx hy
    rw [show affineLFTCrossRatio 2 4 = 2 by unfold affineLFTCrossRatio; norm_num] at hpref
    linarith [abs_nonneg (deriv (wordMap (affineLFTIFS 2 4) (seqRestrict ω (n - 1) ++ [1])) y)]

/-- Disproof of the un-logged local distortion inequality: on
`PaperLib.Dynamics.parabolicHypWitness`, at `x = y = 1` and `n = 1`, the ratio
`|deriv φ₀ 1| / |deriv φ₀ 1| = 1` exceeds `K₀ * |1 - 1| = 0` for every `K₀ : ℝ`. -/
theorem not_unlogged_distortion_parabolicHypWitness (K₀ : ℝ) :
    ¬ (∀ x ∈ Icc (parabolicHypWitness 0 1) 1, ∀ y ∈ Icc (parabolicHypWitness 0 1) 1,
        ∀ n : ℕ, 1 ≤ n →
          |deriv ((parabolicHypWitness 0)^[n]) y| / |deriv ((parabolicHypWitness 0)^[n]) x| ≤
            K₀ * |x - y|) := fun h ↦ by
  have h1 := h 1 ⟨by norm_num, le_rfl⟩ 1 ⟨by norm_num, le_rfl⟩ 1 le_rfl
  simp only [Function.iterate_one, sub_self, abs_zero, mul_zero] at h1
  rw [(parabolicHypWitness_hasDerivAt_zero (by norm_num)).deriv] at h1; norm_num at h1

/-- Quadratic-constant parabolic IFS on `[0, 1]`: `φ 0 x = x - x ^ 2 / 2` (parabolic at `0` with a
critical point at `1`) and `φ 1 x = 3 / 4` (constant). -/
noncomputable def quadConstIFS : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then x - x ^ 2 / 2 else 3 / 4

lemma quadConstIFS_def (i : Fin 2) (x : ℝ) :
    quadConstIFS i x = if i = 0 then x - x ^ 2 / 2 else 3 / 4 := by rfl

@[simp, grind =]
lemma quadConstIFS_zero (x : ℝ) : quadConstIFS 0 x = x - x ^ 2 / 2 := by rfl

@[simp, grind =]
lemma quadConstIFS_one (x : ℝ) : quadConstIFS 1 x = 3 / 4 := by rfl

private lemma quadConstIFS_hasDerivAt_zero (x : ℝ) :
    HasDerivAt (quadConstIFS 0) (1 - x) x :=
  ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const (2 : ℝ))).congr_deriv (by ring)

private lemma quadConstIFS_hasDerivAt_one (x : ℝ) :
    HasDerivAt (quadConstIFS 1) 0 x := hasDerivAt_const x (3 / 4 : ℝ)

/-- Both branches of `PaperLib.Dynamics.quadConstIFS` are $C^2$ on `univ` (hence on open
neighborhoods of `[0, 1]`). -/
theorem quadConstIFS_contDiffOn_two :
    ∀ i : Fin 2, ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (quadConstIFS i) U := by
  intro i; fin_cases i
  · exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_id.sub ((contDiffOn_id.pow 2).div_const 2)⟩
  · exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

/-- Branch `0` of `PaperLib.Dynamics.quadConstIFS` has vanishing derivative at `1`. -/
theorem quadConstIFS_deriv_zero_at_one : deriv (quadConstIFS 0) 1 = 0 := by
  rw [(quadConstIFS_hasDerivAt_zero 1).deriv]; ring

private lemma quadConstIFS_wordMap_const_of_mem (w : Word (Fin 2)) (hw : (1 : Fin 2) ∈ w) :
    ∃ c : ℝ, wordMap quadConstIFS w = fun _ ↦ c := by
  induction w with
  | nil => simp at hw
  | cons i u ih =>
      rcases List.mem_cons.mp hw with rfl | hu
      · exact ⟨3 / 4, by ext x; simp⟩
      · obtain ⟨c, hc⟩ := ih hu
        exact ⟨quadConstIFS i c, by ext x; rw [wordMap_cons, Function.comp_apply, hc]⟩

/-- `PaperLib.Dynamics.quadConstIFS` is a $C^2$ parabolic IFS on `[0, 1]`. -/
theorem isParabolicIFS_quadConstIFS : IsParabolicIFS quadConstIFS (Icc 0 1) := by
  refine mkTwoBranchParabolicIFS
    (fun i x hx ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [quadConstIFS_zero]; exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg x, hx.2]⟩
      · rw [quadConstIFS_one]; norm_num)
    (fun i ↦ let ⟨U, hU, hsub, hcd⟩ := quadConstIFS_contDiffOn_two i
      ⟨U, hU, hsub, hcd.of_le (by norm_num)⟩)
    (disjoint_left.mpr fun _ ⟨x, hx, hfx⟩ ⟨y, _, hfy⟩ ↦ by
      have hxy := hfx.trans hfy.symm
      rw [quadConstIFS_zero, quadConstIFS_one] at hxy; nlinarith [sq_nonneg (1 - x), hx.1, hx.2])
    (fun i x hx ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [(quadConstIFS_hasDerivAt_zero x).deriv, abs_of_nonneg (by linarith [hx.2])]
        linarith [hx.1]
      · rw [(quadConstIFS_hasDerivAt_one x).deriv]; norm_num)
    (fun i x hx hder ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [(quadConstIFS_hasDerivAt_zero x).deriv, abs_of_nonneg (by linarith [hx.2])] at hder
        obtain rfl : x = 0 := by linarith
        refine ⟨by norm_num, fun y _ hfix ↦ ?_⟩
        simp only [quadConstIFS_zero] at hfix; nlinarith [sq_nonneg y]
      · rw [(quadConstIFS_hasDerivAt_one x).deriv] at hder; norm_num at hder)
    ((Set.toFinite ({((0 : Fin 2), (0 : ℝ))} : Set (Fin 2 × ℝ))).subset fun ⟨i, x⟩
        ⟨hx, _, hder⟩ ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [(quadConstIFS_hasDerivAt_zero x).deriv, abs_of_nonneg (by linarith [hx.2])] at hder
        exact mem_singleton_iff.mpr (Prod.ext rfl (by linarith))
      · rw [(quadConstIFS_hasDerivAt_one x).deriv] at hder; norm_num at hder)
    ⟨1, le_rfl, fun ω n hn hcond x _ y _ ↦ ?_⟩
  have hmem1 : (1 : Fin 2) ∈ seqRestrict ω n := by
    nth_rw 1 [show n = (n - 2) + 1 + 1 by omega]
    rw [seqRestrict_succ_append, seqRestrict_succ_append, List.append_assoc,
      show n - 2 + 1 = n - 1 by omega, List.mem_append]
    right
    rcases fin2_cases (ω (n - 1)) with h10 | h11
    · rcases hcond with hnp | hne
      · exact (hnp (h10 ▸ isParabolicIndex_iff.mpr ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num,
          by rw [(quadConstIFS_hasDerivAt_zero 0).deriv]; norm_num⟩)).elim
      · simp [(fin2_cases (ω (n - 2))).resolve_left fun h20 ↦ hne (h20.trans h10.symm)]
    · simp [h11]
  obtain ⟨c, hc⟩ := quadConstIFS_wordMap_const_of_mem (seqRestrict ω n) hmem1
  rw [hc]; simp

/-- Sharpness of the nonvanishing-derivative hypothesis in
`PaperLib.Dynamics.exists_distortion_bounds_parabolic`: on `PaperLib.Dynamics.quadConstIFS`, for
every `K₀ : ℝ`, there exist `x, y ∈ [quadConstIFS 0 1, 1]` whose logarithmic derivative ratio
exceeds `K₀ * |x - y|`. -/
theorem exists_gt_log_distortion_quadConstIFS (K₀ : ℝ) :
    ∃ x ∈ Icc (quadConstIFS 0 1) 1, ∃ y ∈ Icc (quadConstIFS 0 1) 1,
      K₀ * |x - y| < Real.log (|deriv (quadConstIFS 0) y| / |deriv (quadConstIFS 0) x|) := by
  let M : ℝ := max K₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  let δ : ℝ := (4 * Real.exp M)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos M))
  have hδ_le : δ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (mul_pos (by norm_num) (Real.exp_pos M)) (by norm_num)]
    linarith [Real.one_le_exp (by linarith : 0 ≤ M)]
  refine ⟨1 - δ, ⟨by rw [quadConstIFS_zero]; linarith, by linarith⟩,
    1 / 2, ⟨by rw [quadConstIFS_zero]; norm_num, by norm_num⟩, ?_⟩
  rw [(quadConstIFS_hasDerivAt_zero (1 - δ)).deriv, (quadConstIFS_hasDerivAt_zero (1 / 2)).deriv,
    show |(1 : ℝ) - (1 - δ)| = δ by rw [sub_sub_cancel]; exact abs_of_pos hδ_pos,
    show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) / δ = 2 * Real.exp M by dsimp [δ]; field_simp [(Real.exp_pos M).ne']; ring,
    Real.log_mul (by norm_num) (Real.exp_pos M).ne', Real.log_exp]
  have hdist : |1 - δ - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hKM : K₀ * |1 - δ - 1 / 2| ≤ M :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hdist (by linarith)).trans (by linarith))
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private noncomputable def cuspTerm (x : ℝ) : ℝ :=
  max 0 (x - 3 / 4) * Real.sqrt (max 0 (x - 3 / 4))

private lemma hasDerivAt_cuspTerm (x : ℝ) :
    HasDerivAt cuspTerm ((3 / 2) * Real.sqrt (max 0 (x - 3 / 4))) x := by
  rcases lt_trichotomy x (3 / 4) with hlt | rfl | hgt
  · rw [max_eq_left (by linarith), Real.sqrt_zero, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    simp [cuspTerm, max_eq_left (by linarith [mem_Iio.mp hy] : y - 3 / 4 ≤ 0)]
  · rw [sub_self, max_self, Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ mem_nhdsWithin_of_mem_nhds
      (Metric.mem_nhds_iff.mpr
        ⟨min 1 (ε ^ 2), lt_min zero_lt_one (sq_pos_of_pos hε), fun t ht ↦ ?_⟩)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    dsimp only [Real.dist_eq, sub_zero, cuspTerm]; simp only [Set.mem_ofPred_eq]
    rw [sub_self, max_self, Real.sqrt_zero, mul_zero, sub_zero,
      show (3 / 4 : ℝ) + t - 3 / 4 = t by ring]
    rcases le_or_gt t 0 with ht0 | ht0
    · simp [max_eq_left ht0, hε]
    · rw [abs_of_pos ht0] at ht
      rw [max_eq_right ht0.le, smul_eq_mul, sub_zero, inv_mul_cancel_left₀ ht0.ne',
        abs_of_nonneg (Real.sqrt_nonneg t)]
      exact (Real.sqrt_lt_sqrt ht0.le (ht.trans_le (min_le_right _ _))).trans_le
        (by rw [Real.sqrt_sq hε.le])
  · have hpos : 0 < x - 3 / 4 := sub_pos.mpr hgt
    rw [max_eq_right hpos.le]
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 3 / 4) 1 x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (3 / 4 : ℝ))).congr_deriv (by ring)
    have hprod := hsub.mul ((Real.hasDerivAt_sqrt hpos.ne').comp x hsub)
    have hval : 1 * Real.sqrt (x - 3 / 4) +
        (x - 3 / 4) * (1 / (2 * Real.sqrt (x - 3 / 4)) * 1) =
        (3 / 2) * Real.sqrt (x - 3 / 4) := by
      let r : ℝ := Real.sqrt (x - 3 / 4)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : x - 3 / 4 = r ^ 2 := (Real.sq_sqrt hpos.le).symm
      change 1 * r + (x - 3 / 4) * (1 / (2 * r) * 1) = (3 / 2) * r
      rw [hr2]; field_simp [hr.ne']; ring
    refine (hprod.congr_deriv hval).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    simp [cuspTerm, max_eq_right (sub_pos.mpr (mem_Ioi.mp hy)).le]

/-- $C^{1, 1/2}$ non-$C^2$ parabolic IFS on `[0, 1]` with strictly positive derivatives:
`φ 0 x = x / (x + 1) - (1 / 6) * max 0 (x - 3 / 4) ^ (3 / 2)` (parabolic at `0`, with a
$C^{1, 1/2}$ cusp at `3 / 4 ∈ [φ 0 1, 1]`) and `φ 1 x = (x + 10) / 16` (mapping `[0, 1]` into
`[5 / 8, 11 / 16] ⊆ (23 / 48, 3 / 4)`). -/
noncomputable def c1NonC2ParabolicIFS : Fin 2 → ℝ → ℝ :=
  fun i x ↦
    if i = 0 then x / (x + 1) - (1 / 6) * (max 0 (x - 3 / 4) * Real.sqrt (max 0 (x - 3 / 4)))
    else (x + 10) / 16

lemma c1NonC2ParabolicIFS_def (i : Fin 2) (x : ℝ) :
    c1NonC2ParabolicIFS i x =
      if i = 0 then x / (x + 1) - (1 / 6) * (max 0 (x - 3 / 4) * Real.sqrt (max 0 (x - 3 / 4)))
      else (x + 10) / 16 := by rfl

@[simp, grind =]
lemma c1NonC2ParabolicIFS_zero (x : ℝ) :
    c1NonC2ParabolicIFS 0 x =
      x / (x + 1) - (1 / 6) * (max 0 (x - 3 / 4) * Real.sqrt (max 0 (x - 3 / 4))) := by rfl

@[simp, grind =]
lemma c1NonC2ParabolicIFS_one (x : ℝ) : c1NonC2ParabolicIFS 1 x = (x + 10) / 16 := by rfl

private lemma c1NonC2ParabolicIFS_hasDerivAt_zero {x : ℝ} (hx : x + 1 ≠ 0) :
    HasDerivAt (c1NonC2ParabolicIFS 0)
      (1 / (x + 1) ^ 2 - (1 / 4) * Real.sqrt (max 0 (x - 3 / 4))) x :=
  ((fareyIFS_hasDerivAt_zero hx).sub
    ((hasDerivAt_cuspTerm x).const_mul (1 / 6))).congr_deriv (by ring)

private lemma c1NonC2ParabolicIFS_hasDerivAt_one (x : ℝ) :
    HasDerivAt (c1NonC2ParabolicIFS 1) (1 / 16) x :=
  (((hasDerivAt_id x).add (hasDerivAt_const x (10 : ℝ))).div_const 16).congr_deriv (by ring)

private lemma c1NonC2ParabolicIFS_contDiffOn_one (i : Fin 2) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 1 (c1NonC2ParabolicIFS i) U := by
  rcases fin2_cases i with rfl | rfl
  · refine ⟨Ioi (-1 : ℝ), isOpen_Ioi, fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1]), ?_⟩
    have hlft : ContDiffOn ℝ 1 (fun x : ℝ ↦ x / (x + 1)) (Ioi (-1 : ℝ)) :=
      contDiffOn_id.div (contDiffOn_id.add contDiffOn_const) fun x hx ↦ by
        have := mem_Ioi.mp hx; linarith
    have hd : ∀ x, HasDerivAt (fun t : ℝ ↦ (1 / 6) * cuspTerm t)
        ((1 / 4) * Real.sqrt (max 0 (x - 3 / 4))) x := fun x ↦
      ((hasDerivAt_cuspTerm x).const_mul (1 / 6)).congr_deriv (by ring)
    have hcusp : ContDiff ℝ 1 (fun x : ℝ ↦ (1 / 6) * cuspTerm x) :=
      contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, by
        rw [show deriv (fun t : ℝ ↦ (1 / 6) * cuspTerm t) =
            fun x ↦ (1 / 4) * Real.sqrt (max 0 (x - 3 / 4)) from funext fun x ↦ (hd x).deriv]
        exact continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.max (continuous_id.sub continuous_const)))⟩
    exact hlft.sub hcusp.contDiffOn
  · exact ⟨univ, isOpen_univ, subset_univ _, (contDiffOn_id.add contDiffOn_const).div_const 16⟩

private lemma c1NonC2ParabolicIFS_zero_one : c1NonC2ParabolicIFS 0 1 = 23 / 48 := by
  rw [c1NonC2ParabolicIFS_zero, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
    max_eq_right (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

private lemma c1NonC2ParabolicIFS_zero_bounds {x : ℝ} (hx : x ∈ Icc 0 1) :
    c1NonC2ParabolicIFS 0 x ∈ Icc 0 (23 / 48) ∧
      1 / 8 ≤ deriv (c1NonC2ParabolicIFS 0) x ∧ deriv (c1NonC2ParabolicIFS 0) x ≤ 1 := by
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  have hd_eq := (c1NonC2ParabolicIFS_hasDerivAt_zero hx1.ne').deriv
  have h1 : (1 / 4 : ℝ) ≤ 1 / (x + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hx1)]; nlinarith [hx.1, hx.2]
  have h2 : 1 / (x + 1) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hx1)).mpr (by nlinarith [hx.1])
  have hsqrt_bound : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (max 0 (t - 3 / 4)) ≤ 1 / 2 := fun t ht ↦
    (Real.sqrt_le_sqrt (max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by linarith [ht.2]))).trans_eq
      (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hsqrt := hsqrt_bound x hx
  have hsqrt_nn := Real.sqrt_nonneg (max 0 (x - 3 / 4))
  refine ⟨?_, by rw [hd_eq]; linarith, by rw [hd_eq]; linarith⟩
  obtain ⟨U, _, hXU, hcd⟩ := c1NonC2ParabolicIFS_contDiffOn_one 0
  have hmono : StrictMonoOn (c1NonC2ParabolicIFS 0) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hcd.continuousOn.mono hXU) fun z hz ↦ by
      have hz' := interior_subset hz
      have hz1 : 0 < z + 1 := by linarith [hz'.1]
      have ha : (1 / 4 : ℝ) ≤ 1 / (z + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hz1)]; nlinarith [hz'.1, hz'.2]
      rw [(c1NonC2ParabolicIFS_hasDerivAt_zero hz1.ne').deriv]; linarith [hsqrt_bound z hz']
  have hv0 : c1NonC2ParabolicIFS 0 0 = 0 := by
    rw [c1NonC2ParabolicIFS_zero, max_eq_left (by norm_num)]; norm_num
  exact ⟨hv0 ▸ hmono.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1,
    c1NonC2ParabolicIFS_zero_one ▸ hmono.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2⟩

/-- Every branch of `PaperLib.Dynamics.c1NonC2ParabolicIFS` has strictly positive derivative on
`[0, 1]`. -/
theorem c1NonC2ParabolicIFS_deriv_pos :
    ∀ i : Fin 2, ∀ x ∈ Icc 0 1, 0 < deriv (c1NonC2ParabolicIFS i) x := by
  intro i x hx; rcases fin2_cases i with rfl | rfl
  · linarith [(c1NonC2ParabolicIFS_zero_bounds hx).2.1]
  · rw [(c1NonC2ParabolicIFS_hasDerivAt_one x).deriv]; norm_num

private lemma c1NonC2ParabolicIFS_mapsTo_11_16 (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c1NonC2ParabolicIFS i t ∈ Icc 0 (11 / 16) := by
  rcases fin2_cases i with rfl | rfl
  · exact ⟨(c1NonC2ParabolicIFS_zero_bounds ht).1.1,
      (c1NonC2ParabolicIFS_zero_bounds ht).1.2.trans (by norm_num)⟩
  · rw [c1NonC2ParabolicIFS_one]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma affineLFTIFS_10_16_mapsTo_11_16 (w : Word (Fin 2)) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) (11 / 16)) :
    wordMap (affineLFTIFS 10 16) w z ∈ Icc 0 (11 / 16) := by
  induction w with
  | nil => exact hz
  | cons i u ih =>
      rw [wordMap_cons, Function.comp_apply]
      rcases fin2_cases i with rfl | rfl
      · change (wordMap (affineLFTIFS 10 16) u z) / (wordMap (affineLFTIFS 10 16) u z + 1) ∈ _
        have hden : 0 < wordMap (affineLFTIFS 10 16) u z + 1 := by linarith [ih.1]
        exact ⟨div_nonneg ih.1 hden.le, (div_le_iff₀ hden).mpr (by nlinarith [ih.1, ih.2])⟩
      · change (wordMap (affineLFTIFS 10 16) u z + 10) / 16 ∈ _
        exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma exists_open_eqOn_c1NonC2_smoothLFT (w : Word (Fin 2)) :
    ∃ V : Set ℝ, IsOpen V ∧ Icc (0 : ℝ) (11 / 16) ⊆ V ∧
      EqOn (wordMap c1NonC2ParabolicIFS w) (wordMap (affineLFTIFS 10 16) w) V := by
  have hInt : IsIntervalIFS (affineLFTIFS 10 16) (Icc 0 1) :=
    isIntervalIFS_iff.mpr ⟨inferInstance, inferInstance, ⟨0, 1, zero_lt_one, rfl⟩,
      fun i x hx ↦ by
        rcases fin2_cases i with rfl | rfl
        · exact isParabolicIFS_fareyIFS.mapsTo_X 0 hx
        · change (x + 10) / 16 ∈ Icc 0 1; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun i ↦ by
        rcases fin2_cases i with rfl | rfl
        · obtain ⟨U, hU, hsub, hcd⟩ := fareyIFS_contDiffOn_two 0
          exact ⟨U, hU, hsub, hcd.of_le (by norm_num)⟩
        · exact ⟨univ, isOpen_univ, subset_univ _,
            (contDiffOn_id.add contDiffOn_const).div_const 16⟩⟩
  induction w with
  | nil => exact ⟨univ, isOpen_univ, subset_univ _, fun _ _ ↦ rfl⟩
  | cons i u ih =>
      obtain ⟨Vu, hVu, hsub_u, hEq_u⟩ := ih
      obtain ⟨Uu, hUu, hXUu, hcdu⟩ := hInt.wordMap_contDiffOn_X u
      refine ⟨Vu ∩ (Uu ∩ wordMap (affineLFTIFS 10 16) u ⁻¹' Iio (3 / 4 : ℝ)),
        hVu.inter (hcdu.continuousOn.isOpen_inter_preimage hUu isOpen_Iio),
        fun z hz ↦ ⟨hsub_u hz, hXUu ⟨hz.1, hz.2.trans (by norm_num)⟩,
          (affineLFTIFS_10_16_mapsTo_11_16 u hz).2.trans_lt (by norm_num)⟩, fun z hz ↦ ?_⟩
      rw [wordMap_cons, wordMap_cons, Function.comp_apply, Function.comp_apply, hEq_u hz.1]
      rcases fin2_cases i with rfl | rfl
      · simp [c1NonC2ParabolicIFS_zero, affineLFTIFS,
          max_eq_left (by have := mem_Iio.mp hz.2.2; linarith :
            wordMap (affineLFTIFS 10 16) u z - 3 / 4 ≤ 0)]
      · rfl

/-- `PaperLib.Dynamics.c1NonC2ParabolicIFS` is a $C^1$ parabolic IFS on `[0, 1]`. -/
theorem isParabolicIFS_c1NonC2ParabolicIFS : IsParabolicIFS c1NonC2ParabolicIFS (Icc 0 1) := by
  have hmaps : ∀ i : Fin 2, MapsTo (c1NonC2ParabolicIFS i) (Icc 0 1) (Icc 0 1) := fun i x hx ↦
    ⟨(c1NonC2ParabolicIFS_mapsTo_11_16 i hx).1,
      (c1NonC2ParabolicIFS_mapsTo_11_16 i hx).2.trans (by norm_num)⟩
  have hfix0_only : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (c1NonC2ParabolicIFS 0) x| = 1 → x = 0 :=
    fun x hx hder ↦ by
      rw [abs_of_pos (c1NonC2ParabolicIFS_deriv_pos 0 x hx)] at hder
      have hx1 : 0 < x + 1 := by linarith [hx.1]
      rw [(c1NonC2ParabolicIFS_hasDerivAt_zero hx1.ne').deriv] at hder
      have hle1 := (one_le_div (sq_pos_of_pos hx1)).mp
        (by linarith [Real.sqrt_nonneg (max 0 (x - 3 / 4))] : 1 ≤ 1 / (x + 1) ^ 2)
      nlinarith [hx.1]
  refine mkTwoBranchParabolicIFS hmaps c1NonC2ParabolicIFS_contDiffOn_one
    (disjoint_left.mpr fun _ ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩ ↦ by
      have h0 := (c1NonC2ParabolicIFS_zero_bounds (Ioo_subset_Icc_self hx)).1.2
      rw [← hfx, ← hfy, c1NonC2ParabolicIFS_one] at *; linarith [hy.1])
    (fun i x hx ↦ by
      rcases fin2_cases i with rfl | rfl
      · rw [abs_of_pos (c1NonC2ParabolicIFS_deriv_pos 0 x hx)]
        exact (c1NonC2ParabolicIFS_zero_bounds hx).2.2
      · rw [(c1NonC2ParabolicIFS_hasDerivAt_one x).deriv]; norm_num)
    (fun i x hx hder ↦ by
      rcases fin2_cases i with rfl | rfl
      · obtain rfl := hfix0_only x hx hder
        refine ⟨by rw [c1NonC2ParabolicIFS_zero, max_eq_left (by norm_num)]; norm_num,
          fun y hy hfix ↦ ?_⟩
        rw [c1NonC2ParabolicIFS_zero] at hfix
        have hy1 : 0 < y + 1 := by linarith [hy.1]
        have hcusp_nn : 0 ≤ (1 / 6) * (max 0 (y - 3 / 4) * Real.sqrt (max 0 (y - 3 / 4))) :=
          mul_nonneg (by norm_num) (mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _))
        have := (le_div_iff₀ hy1).mp (by linarith : y ≤ y / (y + 1))
        nlinarith [hy.1]
      · rw [(c1NonC2ParabolicIFS_hasDerivAt_one x).deriv] at hder; norm_num at hder)
    ((Set.toFinite ({((0 : Fin 2), (0 : ℝ))} : Set (Fin 2 × ℝ))).subset fun ⟨i, x⟩
        ⟨hx, _, hder⟩ ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact mem_singleton_iff.mpr (Prod.ext rfl (hfix0_only x hx hder))
      · rw [(c1NonC2ParabolicIFS_hasDerivAt_one x).deriv] at hder; norm_num at hder)
    ⟨40, by norm_num, fun ω n hn hcond x hx y hy ↦ ?_⟩
  have hsplit1 : seqRestrict ω n = seqRestrict ω (n - 1) ++ [ω (n - 1)] := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]; exact seqRestrict_succ_append ω (n - 1)
  let u_pref : Word (Fin 2) := seqRestrict ω (n - 1)
  obtain ⟨a, b, p, q, _, _, U, hU, hXU, hEq⟩ :=
    affineLFTIFS_wordMap_lft (c := 10) (d := 16) (by norm_num) (by norm_num) u_pref
  obtain ⟨V, hV, hXV, hEqV⟩ := exists_open_eqOn_c1NonC2_smoothLFT u_pref
  let Uw : Set ℝ := V ∩ U
  have hUw_open : IsOpen Uw := hV.inter hU
  have hXUw : Icc (0 : ℝ) (11 / 16) ⊆ Uw := fun z hz ↦
    ⟨hXV hz, hXU ⟨hz.1, by linarith [hz.2]⟩⟩
  have hEq_pref : EqOn (wordMap c1NonC2ParabolicIFS u_pref) (lftMap a b p q) Uw :=
    fun z hz ↦ (hEqV hz.1).trans (hEq hz.2)
  have hchain : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (wordMap c1NonC2ParabolicIFS (seqRestrict ω n)) t =
        deriv (wordMap (affineLFTIFS 10 16) u_pref) (c1NonC2ParabolicIFS (ω (n - 1)) t) *
          deriv (c1NonC2ParabolicIFS (ω (n - 1))) t := fun t ht ↦ by
    rw [hsplit1, wordMap_append, wordMap_singleton]
    have hzt := c1NonC2ParabolicIFS_mapsTo_11_16 (ω (n - 1)) ht
    have hdiff_in : DifferentiableAt ℝ (c1NonC2ParabolicIFS (ω (n - 1))) t := by
      rcases fin2_cases (ω (n - 1)) with h0 | h1
      · rw [h0]; exact (c1NonC2ParabolicIFS_hasDerivAt_zero (by linarith [ht.1])).differentiableAt
      · rw [h1]; exact (c1NonC2ParabolicIFS_hasDerivAt_one t).differentiableAt
    have hev_pref := Filter.eventuallyEq_of_mem (hUw_open.mem_nhds (hXUw hzt)) hEq_pref
    have hev_s := Filter.eventuallyEq_of_mem (hU.mem_nhds (hXU ⟨hzt.1, by linarith [hzt.2]⟩)) hEq
    have hden_z : p * c1NonC2ParabolicIFS (ω (n - 1)) t +
        q * (1 - c1NonC2ParabolicIFS (ω (n - 1)) t) ≠ 0 :=
      (by nlinarith [hzt.1, hzt.2] :
        0 < p * c1NonC2ParabolicIFS (ω (n - 1)) t +
          q * (1 - c1NonC2ParabolicIFS (ω (n - 1)) t)).ne'
    change deriv ((wordMap c1NonC2ParabolicIFS u_pref) ∘ (c1NonC2ParabolicIFS (ω (n - 1)))) t = _
    rw [deriv_comp t (((hasDerivAt_lftMap hden_z).congr_of_eventuallyEq hev_pref).differentiableAt)
      hdiff_in, hev_pref.deriv_eq, hev_s.deriv_eq]
  rw [hchain x hx, hchain y hy, abs_mul, abs_mul]
  rcases fin2_cases (ω (n - 1)) with h10 | h11
  · have h21 : ω (n - 2) = 1 := by
      rcases hcond with hnp | hne
      · exact (hnp (h10 ▸ isParabolicIndex_iff.mpr ⟨0, left_mem_Icc.mpr zero_le_one,
          by rw [c1NonC2ParabolicIFS_zero, max_eq_left (by norm_num)]; norm_num,
          by rw [(c1NonC2ParabolicIFS_hasDerivAt_zero (by norm_num)).deriv,
               max_eq_left (by norm_num), Real.sqrt_zero]; norm_num⟩)).elim
      · exact (fin2_cases (ω (n - 2))).resolve_left fun h20 ↦ hne (h20.trans h10.symm)
    have hu_split : u_pref = seqRestrict ω (n - 2) ++ [1] := by
      dsimp only [u_pref]
      rw [show n - 1 = (n - 2) + 1 by omega, seqRestrict_succ_append, h21]
    rw [h10, hu_split]
    have hpref := affineLFTIFS_wordMap_append_one_distortion
      (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (1 : ℝ) ≤ 16 - 1 - 10)
      (seqRestrict ω (n - 2)) (hmaps 0 hx) (hmaps 0 hy)
    rw [show affineLFTCrossRatio 10 16 = 6 / 5 by unfold affineLFTCrossRatio; norm_num] at hpref
    have hdx_hi : |deriv (c1NonC2ParabolicIFS 0) x| ≤ 1 := by
      rw [abs_of_pos (c1NonC2ParabolicIFS_deriv_pos 0 x hx)]
      exact (c1NonC2ParabolicIFS_zero_bounds hx).2.2
    have hdy_lo : 1 / 8 ≤ |deriv (c1NonC2ParabolicIFS 0) y| := by
      rw [abs_of_pos (c1NonC2ParabolicIFS_deriv_pos 0 y hy)]
      exact (c1NonC2ParabolicIFS_zero_bounds hy).2.1
    calc |deriv (wordMap (affineLFTIFS 10 16) _) (c1NonC2ParabolicIFS 0 x)| *
            |deriv (c1NonC2ParabolicIFS 0) x|
        ≤ ((6 / 5 : ℝ) ^ 2 *
            |deriv (wordMap (affineLFTIFS 10 16) _) (c1NonC2ParabolicIFS 0 y)|) *
            (8 * |deriv (c1NonC2ParabolicIFS 0) y|) :=
          mul_le_mul hpref (by linarith) (abs_nonneg _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      _ ≤ (5 * |deriv (wordMap (affineLFTIFS 10 16) _) (c1NonC2ParabolicIFS 0 y)|) *
            (8 * |deriv (c1NonC2ParabolicIFS 0) y|) := by gcongr; norm_num
      _ = 40 * (|deriv (wordMap (affineLFTIFS 10 16) _) (c1NonC2ParabolicIFS 0 y)| *
            |deriv (c1NonC2ParabolicIFS 0) y|) := by ring
  · rw [h11, (c1NonC2ParabolicIFS_hasDerivAt_one x).deriv,
      (c1NonC2ParabolicIFS_hasDerivAt_one y).deriv]
    have hpref := affineLFTIFS_wordMap_append_one_distortion
      (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (1 : ℝ) ≤ 16 - 1 - 10) u_pref hx hy
    rw [show affineLFTCrossRatio 10 16 = 6 / 5 by unfold affineLFTCrossRatio; norm_num] at hpref
    have h1_eq : affineLFTIFS 10 16 1 = c1NonC2ParabolicIFS 1 := rfl
    have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        deriv (wordMap (affineLFTIFS 10 16) (u_pref ++ [1])) t =
          deriv (wordMap (affineLFTIFS 10 16) u_pref) (c1NonC2ParabolicIFS 1 t) * (1 / 16) :=
      fun t ht ↦ by
        rw [wordMap_append, wordMap_singleton]
        have hzt := hmaps 1 ht
        have hev_s := Filter.eventuallyEq_of_mem (hU.mem_nhds (hXU hzt)) hEq
        have hden_z : p * c1NonC2ParabolicIFS 1 t + q * (1 - c1NonC2ParabolicIFS 1 t) ≠ 0 :=
          (by nlinarith [hzt.1, hzt.2] :
            0 < p * c1NonC2ParabolicIFS 1 t + q * (1 - c1NonC2ParabolicIFS 1 t)).ne'
        have hdiff_in : HasDerivAt (affineLFTIFS 10 16 1) (1 / 16) t :=
          c1NonC2ParabolicIFS_hasDerivAt_one t
        change deriv ((wordMap (affineLFTIFS 10 16) u_pref) ∘ (affineLFTIFS 10 16 1)) t = _
        rw [deriv_comp t
          (h1_eq ▸ ((hasDerivAt_lftMap hden_z).congr_of_eventuallyEq hev_s).differentiableAt)
          hdiff_in.differentiableAt, hdiff_in.deriv, h1_eq]
    rw [hcomp_deriv x hx, hcomp_deriv y hy, abs_mul, abs_mul] at hpref
    nlinarith [abs_nonneg (deriv (wordMap (affineLFTIFS 10 16) u_pref) (c1NonC2ParabolicIFS 1 y)),
      abs_nonneg (deriv (wordMap (affineLFTIFS 10 16) u_pref) (c1NonC2ParabolicIFS 1 x))]

/-- Sharpness of $C^2$ regularity in `PaperLib.Dynamics.exists_distortion_bounds_parabolic`: on
the $C^1$ parabolic IFS `PaperLib.Dynamics.c1NonC2ParabolicIFS` with strictly positive derivatives
on `[0, 1]`, local logarithmic distortion on `[c1NonC2ParabolicIFS 0 1, 1]` fails to be Lipschitz
at `n = 1`. -/
theorem exists_gt_log_distortion_c1NonC2ParabolicIFS (K₀ : ℝ) :
    ∃ x ∈ Icc (c1NonC2ParabolicIFS 0 1) 1, ∃ y ∈ Icc (c1NonC2ParabolicIFS 0 1) 1,
      K₀ * |x - y| <
        Real.log (|deriv (c1NonC2ParabolicIFS 0) y| / |deriv (c1NonC2ParabolicIFS 0) x|) := by
  let M : ℝ := max K₀ 1 + 2
  let δ : ℝ := min (1 / 16) ((4 * M) ^ 2)⁻¹
  have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr (sq_pos_of_pos (by positivity)))
  have hδ_le16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_leM : δ ≤ ((4 * M) ^ 2)⁻¹ := min_le_right _ _
  have hM_δ : M * δ ≤ Real.sqrt δ / 4 := by
    have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    have hle_inv : Real.sqrt δ ≤ (4 * M)⁻¹ :=
      (Real.sqrt_le_sqrt hδ_leM).trans_eq
        ((Real.sqrt_inv _).trans (by rw [Real.sqrt_sq (by positivity)]))
    have hmul : 4 * M ≤ (Real.sqrt δ)⁻¹ := (le_inv_comm₀ hsq_pos (by positivity)).mp hle_inv
    have hmul' : Real.sqrt δ * (4 * M) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hmul hsq_pos.le
      rwa [mul_inv_cancel₀ hsq_pos.ne'] at this
    let s : ℝ := Real.sqrt δ
    have hs2 : δ = s ^ 2 := (Real.sq_sqrt hδ_pos.le).symm
    change M * δ ≤ s / 4; rw [hs2]; change s * (4 * M) ≤ 1 at hmul'; nlinarith [Real.sqrt_nonneg δ]
  let x : ℝ := 3 / 4 + δ
  let y : ℝ := 3 / 4
  have hx_mem : x ∈ Icc (c1NonC2ParabolicIFS 0 1) 1 :=
    ⟨by rw [c1NonC2ParabolicIFS_zero_one]; dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hy_mem : y ∈ Icc (c1NonC2ParabolicIFS 0 1) 1 :=
    ⟨by rw [c1NonC2ParabolicIFS_zero_one]; dsimp [y]; norm_num, by dsimp [y]; norm_num⟩
  refine ⟨x, hx_mem, y, hy_mem, ?_⟩
  have hx01 : x ∈ Icc 0 1 := ⟨by dsimp [x]; linarith, hx_mem.2⟩
  have hy01 : y ∈ Icc 0 1 := ⟨by dsimp [y]; norm_num, hy_mem.2⟩
  have hdx_pos : 0 < deriv (c1NonC2ParabolicIFS 0) x := c1NonC2ParabolicIFS_deriv_pos 0 x hx01
  have hdy_pos : 0 < deriv (c1NonC2ParabolicIFS 0) y := c1NonC2ParabolicIFS_deriv_pos 0 y hy01
  rw [abs_of_pos hdy_pos, abs_of_pos hdx_pos]
  have hlog_lb : (deriv (c1NonC2ParabolicIFS 0) y - deriv (c1NonC2ParabolicIFS 0) x) /
      deriv (c1NonC2ParabolicIFS 0) y ≤
      Real.log (deriv (c1NonC2ParabolicIFS 0) y / deriv (c1NonC2ParabolicIFS 0) x) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hdx_pos hdy_pos)
    have hinv : Real.log (deriv (c1NonC2ParabolicIFS 0) x / deriv (c1NonC2ParabolicIFS 0) y) =
        -Real.log (deriv (c1NonC2ParabolicIFS 0) y / deriv (c1NonC2ParabolicIFS 0) x) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at h1
    have h2 : 1 - deriv (c1NonC2ParabolicIFS 0) x / deriv (c1NonC2ParabolicIFS 0) y =
        (deriv (c1NonC2ParabolicIFS 0) y - deriv (c1NonC2ParabolicIFS 0) x) /
          deriv (c1NonC2ParabolicIFS 0) y := by field_simp [hdy_pos.ne']
    linarith
  have hdy_le1 : deriv (c1NonC2ParabolicIFS 0) y ≤ 1 := (c1NonC2ParabolicIFS_zero_bounds hy01).2.2
  have hdiff_ge : Real.sqrt δ / 4 ≤
      deriv (c1NonC2ParabolicIFS 0) y - deriv (c1NonC2ParabolicIFS 0) x := by
    rw [(c1NonC2ParabolicIFS_hasDerivAt_zero (by norm_num)).deriv,
      (c1NonC2ParabolicIFS_hasDerivAt_zero (by dsimp [x]; linarith)).deriv,
      show y - 3 / 4 = 0 by dsimp [y]; ring, max_self, Real.sqrt_zero,
      show x - 3 / 4 = δ by dsimp [x]; ring, max_eq_right hδ_pos.le]
    have hmon_lft : 1 / (x + 1) ^ 2 ≤ 1 / (y + 1) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by dsimp [x]; linarith))
        (sq_pos_of_pos (by dsimp [y]; norm_num))]
      dsimp [x, y]; nlinarith
    linarith
  have hquot_ge : Real.sqrt δ / 4 ≤
      (deriv (c1NonC2ParabolicIFS 0) y - deriv (c1NonC2ParabolicIFS 0) x) /
        deriv (c1NonC2ParabolicIFS 0) y :=
    hdiff_ge.trans (by
      rw [le_div_iff₀ hdy_pos]
      exact mul_le_of_le_one_right (le_trans (by positivity) hdiff_ge) hdy_le1)
  rw [show |x - y| = δ by rw [show x - y = δ by dsimp [x, y]; ring, abs_of_pos hδ_pos]]
  exact (mul_lt_mul_of_pos_right (by dsimp [M]; linarith [le_max_left K₀ 1]) hδ_pos).trans_le
    (hM_δ.trans (hquot_ge.trans hlog_lb))

/-- Branch `0` of `PaperLib.Dynamics.c1NonC2ParabolicIFS` is not $C^2$ on any open neighborhood
of `[0, 1]` because its derivative has a square-root cusp at `3 / 4`. -/
theorem not_contDiffOn_two_c1NonC2ParabolicIFS :
    ¬ (∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (c1NonC2ParabolicIFS 0) U) := by
  rintro ⟨U0, hU0, hXU0, hcd0⟩
  have hC2 : ∀ i : Fin 2,
      ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (c1NonC2ParabolicIFS i) U := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact ⟨U0, hU0, hXU0, hcd0⟩
    · exact ⟨univ, isOpen_univ, subset_univ _, (contDiffOn_id.add contDiffOn_const).div_const 16⟩
  obtain ⟨K₀, _, _, _, hloc⟩ := exists_distortion_bounds_parabolic
    isParabolicIFS_c1NonC2ParabolicIFS hC2 fun i x hx ↦ (c1NonC2ParabolicIFS_deriv_pos i x hx).ne'
  have h0 : c1NonC2ParabolicIFS 0 0 = 0 := by
    rw [c1NonC2ParabolicIFS_zero, max_eq_left (by norm_num)]; norm_num
  have hd0 : |deriv (c1NonC2ParabolicIFS 0) 0| = 1 := by
    rw [(c1NonC2ParabolicIFS_hasDerivAt_zero (by norm_num)).deriv,
      max_eq_left (by norm_num), Real.sqrt_zero]; norm_num
  obtain ⟨x, hx, y, hy, hgt⟩ := exists_gt_log_distortion_c1NonC2ParabolicIFS K₀
  have hle := (hloc 0 h0 hd0).1 x hx y hy 1 le_rfl
  simp only [Function.iterate_one] at hle; linarith

end Witnesses

end PaperLib.Dynamics
