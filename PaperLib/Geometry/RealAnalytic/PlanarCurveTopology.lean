module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import TauCeti.Topology.FilledHull

import PaperLib.Geometry.ComplexAnalytic.LocalParametrization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Analysis.Polynomial.RealRoots.Ordered
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Topology of Filled Hulls and Frontiers Bounded by Planar Real-Analytic Zero Sets

This module develops topological properties of the filled hull `TauCeti.filledHull U₀` of an open
subset `U₀` in a proper real normed space (in particular `ℂ`) and proves local connectedness of
`frontier U₀` and `frontier (TauCeti.filledHull U₀)` when `U₀` avoids and is bounded by the zero
locus of a non-degenerate real-analytic function `g : ℂ → ℝ`.

## Main declarations

* `RealAnalytic.isOpen_filledHull`: `TauCeti.filledHull U₀` is open whenever `U₀` is open in a
  proper normed space.
* `RealAnalytic.isBounded_filledHull`: `TauCeti.filledHull U₀` is bounded whenever `U₀` is
  bounded.
* `RealAnalytic.filledHull_filledHull`: idempotence of `TauCeti.filledHull`.
* `RealAnalytic.isConnected_filledHull`: connectedness of `TauCeti.filledHull U₀` for open
  connected `U₀` in a nontrivial proper real normed space.
* `RealAnalytic.isSimplyConnected_filledHull`: simple connectedness of `TauCeti.filledHull U₀` for
  open connected `U₀ ⊆ ℂ`.
* `RealAnalytic.frontier_filledHull_subset`: `frontier (TauCeti.filledHull U₀) ⊆ frontier U₀` for
  open `U₀`.
* `RealAnalytic.locallyConnectedSpace_frontier_of_realAnalytic_zero`: local connectedness of
  `frontier U₀` when `frontier U₀ ⊆ {z ∈ B | g z = 0}` and `U₀ ⊆ {g ≠ 0}`.
* `RealAnalytic.locallyConnectedSpace_frontier_filledHull_of_realAnalytic_zero`:
  local connectedness of `frontier (TauCeti.filledHull U₀)` when
  `frontier U₀ ⊆ {z ∈ B | g z = 0}` and `U₀ ⊆ {g ≠ 0}`.
* `RealAnalytic.locallyConnectedSpace_frontier_filledHull_of_isPreconnected`: preconnected-domain
  corollary requiring only `∃ z ∈ B, g z ≠ 0`.
-/

public section

open Bornology Complex Filter Metric Polynomial Set Topology
open TauCeti (filledHull filledHull_mono mem_filledHull_iff
  mem_filledHull_iff_of_mem_connectedComponentIn subset_filledHull
  subset_filledHull_of_frontier_subset)

namespace RealAnalytic

/-! ### 1. Topological properties of filled hulls of open sets -/

/-- In a proper normed additive commutative group, the filled hull of any open set is open. -/
theorem isOpen_filledHull {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {U₀ : Set E} (hU₀ : IsOpen U₀) : IsOpen (filledHull U₀) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases hzU₀ : z ∈ U₀
  · exact Filter.mem_of_superset (hU₀.mem_nhds hzU₀) subset_filledHull
  · have hz_comp : IsCompact (connectedComponentIn U₀ᶜ z) :=
      Metric.isCompact_of_isClosed_isBounded hU₀.isClosed_compl.connectedComponentIn
        (mem_filledHull_iff.1 hz)
    obtain ⟨V, hVo, hCV, hVc, hVU₀⟩ :=
      hU₀.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hz_comp
    have hV_sub : V ⊆ filledHull U₀ :=
      subset_filledHull_of_frontier_subset (hVc.isBounded.subset subset_closure)
        (disjoint_compl_right_iff_subset.1 hVU₀)
    exact Filter.mem_of_superset (hVo.mem_nhds (hCV (mem_connectedComponentIn hzU₀))) hV_sub

/-- The filled hull of a bounded subset of a real seminormed space is bounded. -/
theorem isBounded_filledHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U₀ : Set E} (hU₀ : IsBounded U₀) : IsBounded (filledHull U₀) :=
  TauCeti.isBounded_filledHull.mpr hU₀

/-- Idempotence of `TauCeti.filledHull` on any topological space with a bornology. -/
theorem filledHull_filledHull {E : Type*} [TopologicalSpace E] [Bornology E]
    (K : Set E) : filledHull (filledHull K) = filledHull K := by
  refine Subset.antisymm (fun z hz ↦ by_contra fun hzK ↦ ?_) subset_filledHull
  have hcomp : connectedComponentIn (filledHull K)ᶜ z = connectedComponentIn Kᶜ z := by
    refine Subset.antisymm
      (connectedComponentIn_mono z (compl_subset_compl.mpr subset_filledHull)) ?_
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn fun h ↦ hzK (subset_filledHull h)) fun _ hw hwH ↦
        hzK ((mem_filledHull_iff_of_mem_connectedComponentIn hw).mp hwH)
  rw [mem_filledHull_iff, hcomp] at hz
  exact hzK (mem_filledHull_iff.mpr hz)

/-- In a nontrivial proper real normed space, the filled hull of a connected open set is
connected. -/
theorem isConnected_filledHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {U₀ : Set E} (hU₀ : IsOpen U₀) (hc : IsConnected U₀) :
    IsConnected (filledHull U₀) := by
  obtain ⟨u₀, hu₀⟩ := hc.nonempty
  refine ⟨⟨u₀, subset_filledHull hu₀⟩, ?_⟩
  have hsub_u₀ : ∀ z ∈ filledHull U₀, z ∈ connectedComponentIn (filledHull U₀) u₀ := by
    intro z hz
    by_cases hzU₀ : z ∈ U₀
    · exact hc.isPreconnected.subset_connectedComponentIn hu₀ subset_filledHull hzU₀
    · have hz_comp : IsCompact (connectedComponentIn U₀ᶜ z) :=
        Metric.isCompact_of_isClosed_isBounded hU₀.isClosed_compl.connectedComponentIn
          (mem_filledHull_iff.1 hz)
      obtain ⟨V, hVo, hCV, hVc, hVU₀⟩ :=
        hU₀.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hz_comp
      have hfrV_sub : frontier V ⊆ U₀ := disjoint_compl_right_iff_subset.1 hVU₀
      have hV_sub : V ⊆ filledHull U₀ :=
        subset_filledHull_of_frontier_subset (hVc.isBounded.subset subset_closure) hfrV_sub
      set V' := connectedComponentIn V z
      have hzV : z ∈ V := hCV (mem_connectedComponentIn hzU₀)
      have hzV' : z ∈ V' := mem_connectedComponentIn hzV
      have hV'_ne : V'.Nonempty := ⟨z, hzV'⟩
      have hV'_bdd : IsBounded V' :=
        (hVc.isBounded.subset subset_closure).subset (connectedComponentIn_subset V z)
      have hV'_ne_univ : V' ≠ univ := fun h ↦
        NormedSpace.unbounded_univ ℝ E (h ▸ hV'_bdd)
      obtain ⟨p, hpfr⟩ := nonempty_frontier_iff.2 ⟨hV'_ne, hV'_ne_univ⟩
      have hp_not_V : p ∉ V := TauCeti.frontier_connectedComponentIn_subset_compl hVo z hpfr
      have hp_cl_V : p ∈ closure V :=
        closure_mono (connectedComponentIn_subset V z) hpfr.1
      have hp_U₀ : p ∈ U₀ := hfrV_sub ⟨hp_cl_V, by rwa [hVo.interior_eq]⟩
      have hp_comp : p ∈ connectedComponentIn (filledHull U₀) u₀ :=
        hc.isPreconnected.subset_connectedComponentIn hu₀ subset_filledHull hp_U₀
      have hinsert_pc : IsPreconnected (insert p V') :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert p V')
          (insert_subset hpfr.1 subset_closure)
      have hinsert_sub : insert p V' ⊆ filledHull U₀ :=
        insert_subset (subset_filledHull hp_U₀)
          ((connectedComponentIn_subset V z).trans hV_sub)
      rw [connectedComponentIn_eq hp_comp]
      exact hinsert_pc.subset_connectedComponentIn (mem_insert p V') hinsert_sub
        (mem_insert_of_mem p hzV')
  have heq : filledHull U₀ = connectedComponentIn (filledHull U₀) u₀ :=
    Subset.antisymm hsub_u₀ (connectedComponentIn_subset _ _)
  rw [heq]
  exact isPreconnected_connectedComponentIn

/-- The filled hull of any connected open subset of `ℂ` is simply connected. -/
theorem isSimplyConnected_filledHull {U₀ : Set ℂ} (hU₀ : IsOpen U₀) (hc : IsConnected U₀) :
    IsSimplyConnected (filledHull U₀) :=
  TauCeti.isSimplyConnected_of_filledHull_subset (isOpen_filledHull hU₀)
    (isConnected_filledHull hU₀ hc) (filledHull_filledHull U₀).subset

/-- For any open subset `U₀` of a proper real normed space, the frontier of
`TauCeti.filledHull U₀` is contained in `frontier U₀`. -/
theorem frontier_filledHull_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {U₀ : Set E} (hU₀ : IsOpen U₀) :
    frontier (filledHull U₀) ⊆ frontier U₀ := by
  intro z hz
  have hΩo : IsOpen (filledHull U₀) := isOpen_filledHull hU₀
  have hz_not_Ω : z ∉ filledHull U₀ := by
    have := hz.2
    rwa [hΩo.interior_eq] at this
  have hz_not_intU₀ : z ∉ interior U₀ := fun h ↦
    hz_not_Ω (subset_filledHull (interior_subset h))
  refine ⟨?_, hz_not_intU₀⟩
  by_contra hz_not_cl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hz_not_cl
  have hball_compl : ball z r ⊆ U₀ᶜ := hball.trans (compl_subset_compl.2 subset_closure)
  have hball_comp : ball z r ⊆ connectedComponentIn U₀ᶜ z :=
    (convex_ball z r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr) hball_compl
  obtain ⟨y, hy_ball, hy_Ω⟩ :=
    mem_closure_iff.1 hz.1 (ball z r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  exact hz_not_Ω ((mem_filledHull_iff_of_mem_connectedComponentIn (hball_comp hy_ball)).1 hy_Ω)

/-! ### 2. Local Connectedness of Frontiers Bounded by Planar Real-Analytic Zero Sets -/

private lemma exists_frame_analyticAt_ne_zero {B : Set ℂ} (hB : IsOpen B) {g : ℂ → ℝ}
    (hg : AnalyticOnNhd ℝ g B) (hnz : ∀ z ∈ B, ¬ (g =ᶠ[𝓝 z] 0)) {z₀ : ℂ}
    (hz₀B : z₀ ∈ B) (hz₀ : g z₀ = 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ,
      AnalyticAt ℝ (fun p : ℝ × ℝ ↦ g (z₀ + L p)) (0, 0) ∧
      g (z₀ + L (0, 0)) = 0 ∧
      ¬ ((fun y : ℝ ↦ g (z₀ + L (0, y))) =ᶠ[𝓝 0] 0) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hB z₀ hz₀B
  have hne : ∃ z₁ ∈ ball z₀ r₀, g z₁ ≠ 0 := by
    by_contra! hall
    exact hnz z₀ hz₀B (Filter.eventually_of_mem (ball_mem_nhds z₀ hr₀) hall)
  obtain ⟨z₁, hz₁_ball, hz₁_nz⟩ := hne
  set v : ℂ := z₁ - z₀
  have hv : v ≠ 0 := fun h ↦ hz₁_nz (by
    have hz_eq : z₁ = z₀ := sub_eq_zero.1 h
    rwa [hz_eq])
  have hv_norm : ‖v‖ < r₀ := by simpa [v, dist_eq_norm] using mem_ball.1 hz₁_ball
  let fL : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun p ↦ (p.2 : ℂ) * v + (p.1 : ℂ) * (Complex.I * v)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add]
        push_cast
        ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
          RingHom.id_apply]
        push_cast
        ring }
  let gL : ℂ →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ ((z / v).im, (z / v).re)
      map_add' := fun z w ↦ by simp [add_div]
      map_smul' := fun c z ↦ by
        simp only [Complex.real_smul, Prod.smul_mk, smul_eq_mul, RingHom.id_apply,
          mul_div_assoc, Complex.im_ofReal_mul, Complex.re_ofReal_mul] }
  have hfg : ∀ z, fL (gL z) = z := fun z ↦ by
    change ((z / v).re : ℂ) * v + ((z / v).im : ℂ) * (Complex.I * v) = z
    have hsum : ((z / v).re : ℂ) + ((z / v).im : ℂ) * Complex.I = z / v :=
      Complex.re_add_im (z / v)
    calc ((z / v).re : ℂ) * v + ((z / v).im : ℂ) * (Complex.I * v)
        = (((z / v).re : ℂ) + ((z / v).im : ℂ) * Complex.I) * v := by ring
      _ = (z / v) * v := by rw [hsum]
      _ = z := div_mul_cancel₀ z hv
  have hgf : ∀ p, gL (fL p) = p := fun p ↦ by
    have hdiv : fL p / v = (p.2 : ℂ) + (p.1 : ℂ) * Complex.I := by
      change ((p.2 : ℂ) * v + (p.1 : ℂ) * (Complex.I * v)) / v = _
      field_simp [hv]
    ext <;> simp [gL, hdiv]
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap fL gL (LinearMap.ext hfg) (LinearMap.ext hgf)
      continuous_toFun := fL.continuous_of_finiteDimensional
      continuous_invFun := gL.continuous_of_finiteDimensional }
  have hL0 : L (0, 0) = 0 := map_zero L
  have hL0y (y : ℝ) : L (0, y) = (y : ℂ) * v := by
    change (y : ℂ) * v + ((0 : ℝ) : ℂ) * (Complex.I * v) = (y : ℂ) * v
    simp
  have han : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ g (z₀ + L p)) (0, 0) := by
    refine (hg z₀ hz₀B).comp_of_eq ?_ (by rw [hL0, add_zero])
    exact analyticAt_const.add (L.toContinuousLinearMap.analyticAt (0, 0))
  refine ⟨L, han, by rw [hL0, add_zero, hz₀], fun h_ev ↦ ?_⟩
  let J : Set ℝ := Ioo (-r₀ / ‖v‖) (r₀ / ‖v‖)
  have hJ_mem {t : ℝ} (ht : t ∈ J) : z₀ + L (0, t) ∈ ball z₀ r₀ := by
    simp only [hL0y, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have ht_abs : |t| < r₀ / ‖v‖ := by
      rw [abs_lt]
      exact ⟨by simpa only [neg_div] using ht.1, ht.2⟩
    exact (mul_lt_mul_of_pos_right ht_abs (norm_pos_iff.2 hv)).trans_eq
      (div_mul_cancel₀ r₀ (norm_ne_zero_iff.2 hv))
  have h_an_J : AnalyticOnNhd ℝ (fun t : ℝ ↦ g (z₀ + L (0, t))) J := fun t ht ↦ by
    have hlin : AnalyticAt ℝ (fun t : ℝ ↦ z₀ + (t : ℂ) * v) t :=
      analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
    have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ g (z₀ + (t : ℂ) * v)) t :=
      (hg _ (hball (hJ_mem ht))).comp_of_eq hlin (by rw [← hL0y])
    exact hcomp.congr (Filter.Eventually.of_forall fun s ↦ by dsimp; rw [hL0y])
  have hneg : -r₀ / ‖v‖ < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos hr₀ (norm_pos_iff.2 hv)
  have h0J : (0 : ℝ) ∈ J := ⟨hneg, div_pos hr₀ (norm_pos_iff.2 hv)⟩
  have h1J : (1 : ℝ) ∈ J :=
    ⟨lt_trans hneg one_pos, (one_lt_div (norm_pos_iff.2 hv)).2 hv_norm⟩
  have h_eq1 := h_an_J.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0J
    h_ev h1J
  simp only [Pi.zero_apply] at h_eq1
  have hz₁_eq : z₀ + L (0, 1) = z₁ := by
    rw [hL0y]
    simp [v]
  rw [hz₁_eq] at h_eq1
  exact hz₁_nz h_eq1

private lemma norm_lt_of_isRoot_monicOfCoeff {d : ℕ} (hd : 0 < d) {c : Fin d → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hc : ∀ i, ‖c i‖ < (min 1 ε) ^ d / (d + 1)) {w : ℂ}
    (hw : (TauCeti.Polynomial.monicOfCoeff c).IsRoot w) : ‖w‖ < ε := by
  set r : ℝ := min 1 ε
  have hr_pos : 0 < r := lt_min one_pos hε
  have hr_le1 : r ≤ 1 := min_le_left 1 ε
  have hr_leε : r ≤ ε := min_le_right 1 ε
  by_contra hnot
  have hr_le_w : r ≤ ‖w‖ := hr_leε.trans (not_lt.1 hnot)
  have hev : w ^ d = -∑ i : Fin d, c i * w ^ (i : ℕ) := by
    have h0 := hw.eq_zero
    rw [TauCeti.Polynomial.eval_monicOfCoeff] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hnorm_le : ‖w‖ ^ d ≤ ∑ i : Fin d, ‖c i‖ * ‖w‖ ^ (i : ℕ) := by
    calc ‖w‖ ^ d = ‖w ^ d‖ := (norm_pow w d).symm
      _ = ‖∑ i : Fin d, c i * w ^ (i : ℕ)‖ := by rw [hev, norm_neg]
      _ ≤ ∑ i : Fin d, ‖c i * w ^ (i : ℕ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖c i‖ * ‖w‖ ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rcases le_or_gt 1 ‖w‖ with hw1 | hw1
  · have hsum : ∑ i : Fin d, ‖c i‖ * ‖w‖ ^ (i : ℕ) < ‖w‖ ^ d := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          ‖c i‖ * ‖w‖ ^ (i : ℕ) < (1 / ((d : ℝ) + 1)) * ‖w‖ ^ (d - 1) := fun i _ ↦ by
        have hci : ‖c i‖ < 1 / ((d : ℝ) + 1) := by
          refine (hc i).trans_le ?_
          exact div_le_div_of_nonneg_right (pow_le_one₀ hr_pos.le hr_le1) (by positivity)
        have hpow : ‖w‖ ^ (i : ℕ) ≤ ‖w‖ ^ (d - 1) :=
          pow_le_pow_right₀ hw1 (Nat.le_sub_one_of_lt i.isLt)
        exact (mul_lt_mul_of_pos_right hci (by positivity)).trans_le
          (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      calc ∑ i : Fin d, ‖c i‖ * ‖w‖ ^ (i : ℕ)
          < ∑ _i : Fin d, (1 / ((d : ℝ) + 1)) * ‖w‖ ^ (d - 1) :=
            Finset.sum_lt_sum_of_nonempty hne hterm
        _ = ((d : ℝ) / ((d : ℝ) + 1)) * ‖w‖ ^ (d - 1) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ 1 * ‖w‖ ^ (d - 1) := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = ‖w‖ ^ (d - 1) := one_mul _
        _ ≤ ‖w‖ ^ d := pow_le_pow_right₀ hw1 (Nat.sub_le d 1)
    linarith
  · have hsum : ∑ i : Fin d, ‖c i‖ * ‖w‖ ^ (i : ℕ) < r ^ d := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          ‖c i‖ * ‖w‖ ^ (i : ℕ) < r ^ d / ((d : ℝ) + 1) := fun i _ ↦ by
        have hpow : ‖w‖ ^ (i : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1.le
        calc ‖c i‖ * ‖w‖ ^ (i : ℕ) ≤ ‖c i‖ * 1 := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖c i‖ := mul_one _
          _ < r ^ d / ((d : ℝ) + 1) := hc i
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      calc ∑ i : Fin d, ‖c i‖ * ‖w‖ ^ (i : ℕ)
          < ∑ _i : Fin d, r ^ d / ((d : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty hne hterm
        _ = ((d : ℝ) / ((d : ℝ) + 1)) * r ^ d := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ 1 * r ^ d := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = r ^ d := one_mul _
    have hrw_pow : r ^ d ≤ ‖w‖ ^ d := pow_le_pow_left₀ hr_pos.le hr_le_w d
    linarith

private lemma rootMultiplicity_map_star (p : ℂ[X]) (w : ℂ) :
    (p.map (starRingEnd ℂ)).rootMultiplicity w = p.rootMultiplicity (star w) := by
  by_cases hp : p = 0
  · subst hp; simp
  have hp_map : p.map (starRingEnd ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  refine le_antisymm ?_ ?_
  · refine (Polynomial.le_rootMultiplicity_iff hp).2 ?_
    have hdvd := Polynomial.pow_rootMultiplicity_dvd (p.map (starRingEnd ℂ)) w
    have hmap := Polynomial.map_dvd (starRingEnd ℂ) hdvd
    have hcomp : (p.map (starRingEnd ℂ)).map (starRingEnd ℂ) = p := by
      simp [Polynomial.map_map]
    rw [hcomp, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmap
    simpa using hmap
  · refine (Polynomial.le_rootMultiplicity_iff hp_map).2 ?_
    have hdvd := Polynomial.pow_rootMultiplicity_dvd p (star w)
    have hmap := Polynomial.map_dvd (starRingEnd ℂ) hdvd
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmap
    simpa using hmap

private lemma exists_weierstrass_real_coeffs {h : ℝ × ℝ → ℝ}
    (hh_an : AnalyticAt ℝ h (0, 0)) (hh0 : h (0, 0) = 0)
    (hh_nz : ¬ ((fun y : ℝ ↦ h (0, y)) =ᶠ[𝓝 0] 0)) :
    ∃ (d : ℕ) (_ : 0 < d) (a₀ b₀ : ℝ) (_ : 0 < a₀) (_ : 0 < b₀) (c : Fin d → ℂ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (c i) (ball 0 a₀)) ∧
      (∀ i, c i 0 = 0) ∧
      (∀ x ∈ Ioo (-a₀) a₀, ∀ i, (c i (x : ℂ)).im = 0) ∧
      (∀ (x y : ℝ), x ∈ Ioo (-a₀) a₀ → y ∈ Ioo (-b₀) b₀ →
        (h (x, y) = 0 ↔
          (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x : ℂ))).IsRoot (y : ℂ))) ∧
      (∀ x ∈ Ioo (-a₀) a₀, ∀ y : ℝ,
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x : ℂ))).IsRoot (y : ℂ) →
          y ∈ Ioo (-b₀) b₀) ∧
      (∀ (ε : ℝ) (_ : 0 < ε), ∃ (δ : ℝ) (_ : 0 < δ), ∀ x ∈ Ioo (-δ) δ, ∀ y : ℝ,
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x : ℂ))).IsRoot (y : ℂ) → |y| < ε) := by
  let h₁ : (Unit → ℝ) × ℝ → ℝ := fun p ↦ h (p.1 (), p.2)
  have hh₁_an : AnalyticAt ℝ h₁ (0, 0) := by
    refine hh_an.comp_of_eq ?_ (by simp)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).comp
      (ContinuousLinearMap.fst ℝ (Unit → ℝ) ℝ)).analyticAt (0, 0) |>.prod analyticAt_snd
  obtain ⟨F₁, hF₁_an, hF₁_real, hF₁_star⟩ := hh₁_an.exists_complexification_prod
  let F : ℂ × ℂ → ℂ := fun p ↦ F₁ (fun _ ↦ p.1, p.2)
  have hF_an : AnalyticAt ℂ F (0, 0) := by
    let lin : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    have harg : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (fun _ : Unit ↦ p.1, p.2)) (0, 0) :=
      ((lin.comp (ContinuousLinearMap.fst ℂ ℂ ℂ)).analyticAt (0, 0)).prod analyticAt_snd
    exact hF₁_an.comp_of_eq harg (by ext <;> simp)
  have hF_real : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), F (p.1, p.2) = h p := by
    let emb : ℝ × ℝ → (Unit → ℝ) × ℝ := fun p ↦ (fun _ ↦ p.1, p.2)
    have hemb : Tendsto emb (𝓝 (0, 0)) (𝓝 (0, 0)) :=
      ((continuous_pi fun _ ↦ continuous_fst).prodMk continuous_snd).tendsto' (0, 0) (0, 0) rfl
    filter_upwards [hemb.eventually hF₁_real] with p hp
    exact hp
  have hF_star (x w : ℂ) : F (star x, star w) = star (F (x, w)) := by
    change F₁ (star (fun _ : Unit ↦ x, w)) = star (F₁ (fun _ : Unit ↦ x, w))
    exact hF₁_star (fun _ ↦ x, w)
  have hF_slice_an : AnalyticAt ℂ (fun w : ℂ ↦ F (0, w)) 0 :=
    hF_an.comp_of_eq (analyticAt_const.prod analyticAt_id) (by simp)
  have hF_slice_ne_top : analyticOrderAt (fun w : ℂ ↦ F (0, w)) 0 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hcont : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝 0) (𝓝 0) :=
      Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
    have h0y : Tendsto (fun y : ℝ ↦ ((0 : ℝ), y)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto' 0 (0, 0) rfl
    apply hh_nz
    filter_upwards [hcont.eventually htop, h0y.eventually hF_real] with y hyF hyh
    simp only [Complex.ofReal_zero] at hyF hyh
    exact Complex.ofReal_injective (hyh.symm.trans hyF)
  have hF00 : F (0, 0) = 0 := by
    have h00 := hF_real.self_of_nhds
    simpa [hh0] using h00
  have hF_slice_ne_zero : analyticOrderAt (fun w : ℂ ↦ F (0, w)) 0 ≠ 0 :=
    mt hF_slice_an.analyticOrderAt_eq_zero.1 (not_not.2 hF00)
  cases hord : analyticOrderAt (fun w : ℂ ↦ F (0, w)) 0 with
  | top => exact (hF_slice_ne_top hord).elim
  | coe d =>
    have hd : 0 < d := by
      rw [hord] at hF_slice_ne_zero
      exact Nat.pos_of_ne_zero (by simpa using hF_slice_ne_zero)
    obtain ⟨c, U, hc_an, hc0, hU_an, hU0, hprep⟩ :=
      hF_an.exists_weierstrassPreparation hord
    obtain ⟨r_U, hr_U, hU_ball⟩ :=
      Metric.isOpen_iff.1 (isOpen_analyticAt ℂ U) (0, 0) hU_an
    obtain ⟨r_F, hr_F, hF_ball⟩ :=
      Metric.isOpen_iff.1 (isOpen_analyticAt ℂ F) (0, 0) hF_an
    obtain ⟨r_Unz, hr_Unz, hU_nz_ball⟩ :=
      Metric.mem_nhds_iff.1 (hU_an.continuousAt.eventually_ne hU0)
    obtain ⟨r_prep, hr_prep, hprep_ball⟩ := Metric.mem_nhds_iff.1 hprep
    obtain ⟨r_real, hr_real, hreal_ball⟩ := Metric.mem_nhds_iff.1 hF_real
    have hmin_pos : 0 < min (min r_U r_F) (min r_Unz (min r_prep r_real)) := by positivity
    set b₀ : ℝ := min (min r_U r_F) (min r_Unz (min r_prep r_real)) / 2
    have hb₀_pos : 0 < b₀ := by positivity
    have hb₀_le_min : b₀ ≤ min (min r_U r_F) (min r_Unz (min r_prep r_real)) :=
      half_le_self hmin_pos.le
    have hb₀_le_U : b₀ ≤ r_U :=
      hb₀_le_min.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hb₀_le_prep : b₀ ≤ r_prep :=
      hb₀_le_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hb₀_le_Unz : b₀ ≤ r_Unz :=
      hb₀_le_min.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hb₀_le_real : b₀ ≤ r_real :=
      hb₀_le_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hU_an_prod {x w : ℂ} (hx : x ∈ ball 0 b₀) (hw : w ∈ ball 0 b₀) :
        AnalyticAt ℂ U (x, w) := hU_ball (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.1 hx).trans_le hb₀_le_U, (mem_ball.1 hw).trans_le hb₀_le_U⟩)
    have hc_all : ∀ᶠ x in 𝓝 (0 : ℂ), (∀ i : Fin d, AnalyticAt ℂ (c i) x) ∧
        ∀ i : Fin d, ‖c i x‖ < (min 1 b₀) ^ d / (d + 1) := by
      refine (eventually_all.2 fun i ↦ (hc_an i).eventually_analyticAt).and
        (eventually_all.2 fun i ↦ ?_)
      have h0 : ‖c i 0‖ < (min 1 b₀) ^ d / (d + 1) := by
        rw [hc0 i, norm_zero]
        exact div_pos (pow_pos (lt_min one_pos hb₀_pos) d) (by positivity)
      exact ((hc_an i).continuousAt.norm.eventually_lt continuousAt_const h0)
    obtain ⟨r_c, hr_c, hc_ball⟩ := Metric.mem_nhds_iff.1 hc_all
    set a₀ : ℝ := min b₀ r_c
    have ha₀_pos : 0 < a₀ := lt_min hb₀_pos hr_c
    have ha₀_le_b₀ : a₀ ≤ b₀ := min_le_left b₀ r_c
    have hc_an_on (i : Fin d) : AnalyticOnNhd ℂ (c i) (ball 0 a₀) := fun z hz ↦
      (hc_ball (mem_ball.2 ((mem_ball.1 hz).trans_le (min_le_right b₀ r_c)))).1 i
    have hroot_in {z : ℂ} (hz : z ∈ ball 0 a₀) {w : ℂ}
        (hw : (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z)).IsRoot w) :
        w ∈ ball 0 b₀ := by
      rw [mem_ball_zero_iff]
      refine norm_lt_of_isRoot_monicOfCoeff hd hb₀_pos ?_ hw
      intro i
      exact (hc_ball (mem_ball.2 ((mem_ball.1 hz).trans_le (min_le_right b₀ r_c)))).2 i
    have hprod_mem {x w : ℂ} (hx : x ∈ ball 0 a₀) (hw : w ∈ ball 0 b₀) :
        F (x, w) = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)).eval w * U (x, w) ∧
        U (x, w) ≠ 0 := by
      have hx' : dist x 0 < b₀ := (mem_ball.1 hx).trans_le ha₀_le_b₀
      have hw' : dist w 0 < b₀ := mem_ball.1 hw
      have hdist : dist (x, w) (0, 0) < b₀ := by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨hx', hw'⟩
      refine ⟨?_, hU_nz_ball (mem_ball.2 (hdist.trans_le hb₀_le_Unz))⟩
      have hpr : F (x, w) =
          (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)).eval (w - 0) * U (x, w) :=
        hprep_ball (mem_ball.2 (hdist.trans_le hb₀_le_prep))
      simpa only [sub_zero] using hpr
    have hc_real : ∀ x ∈ Ioo (-a₀) a₀, ∀ i, (c i (x : ℂ)).im = 0 := by
      intro x hx
      have hx_ball : (x : ℂ) ∈ ball 0 a₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hx
      let Px := TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x : ℂ))
      have hPx_monic : Px.Monic := TauCeti.Polynomial.monic_monicOfCoeff _
      have hPx_ne : Px ≠ 0 := hPx_monic.ne_zero
      have hmult_le : ∀ w ∈ ball (0 : ℂ) b₀,
          Px.rootMultiplicity w ≤ Px.rootMultiplicity (star w) := by
        intro w hw
        by_contra! hm_lt
        set k := Px.rootMultiplicity w
        set m := Px.rootMultiplicity (star w)
        obtain ⟨Q₁, hQ₁, hQ₁_ndvd⟩ :=
          Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Px hPx_ne w
        obtain ⟨Q₂, hQ₂, hQ₂_ndvd⟩ :=
          Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Px hPx_ne (star w)
        have hQ₁_ne : Q₁.eval w ≠ 0 := fun h ↦ hQ₁_ndvd (Polynomial.dvd_iff_isRoot.2 h)
        have hQ₂_ne : Q₂.eval (star w) ≠ 0 :=
          fun h ↦ hQ₂_ndvd (Polynomial.dvd_iff_isRoot.2 h)
        have hw_star : star w ∈ ball (0 : ℂ) b₀ := by
          simpa only [mem_ball_zero_iff, norm_star] using hw
        have hU_w := (hprod_mem hx_ball hw).2
        have hU_sw := (hprod_mem hx_ball hw_star).2
        have h_ev_ball1 : ∀ᶠ h : ℂ in 𝓝 0, w + star h ∈ ball 0 b₀ :=
          ((continuous_const.add continuous_star).tendsto' 0 w (by simp)).eventually
            (isOpen_ball.mem_nhds hw)
        have h_ev_ball2 : ∀ᶠ h : ℂ in 𝓝 0, star w + h ∈ ball 0 b₀ :=
          ((continuous_const.add continuous_id).tendsto' 0 (star w) (by simp)).eventually
            (isOpen_ball.mem_nhds hw_star)
        have h_ev_eq : ∀ᶠ h : ℂ in 𝓝[≠] 0,
            Q₂.eval (star w + h) * U ((x : ℂ), star w + h) =
              h ^ (k - m) * star (Q₁.eval (w + star h) * U ((x : ℂ), w + star h)) := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h_ev_ball1,
            nhdsWithin_le_nhds h_ev_ball2] with h hh_ne h1 h2
          have hPx_eq : Px = TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x : ℂ)) := rfl
          have hF1 : F ((x : ℂ), w + star h) =
              (star h) ^ k * Q₁.eval (w + star h) * U ((x : ℂ), w + star h) := by
            rw [(hprod_mem hx_ball h1).1, ← hPx_eq, hQ₁]
            simp [k, mul_assoc]
          have hF2 : F ((x : ℂ), star w + h) =
              h ^ m * Q₂.eval (star w + h) * U ((x : ℂ), star w + h) := by
            rw [(hprod_mem hx_ball h2).1, ← hPx_eq, hQ₂]
            simp [m, mul_assoc]
          have hsym : F ((x : ℂ), star w + h) = star (F ((x : ℂ), w + star h)) := by
            have hstar_x : star (x : ℂ) = (x : ℂ) := by simp
            have hstar_w : star (w + star h) = star w + h := by simp
            rw [← hF_star (x : ℂ) (w + star h), hstar_x, hstar_w]
          rw [hF2, hF1, star_mul, star_mul, star_pow, star_star] at hsym
          have hpow : h ^ k = h ^ m * h ^ (k - m) := by
            rw [← pow_add, Nat.add_sub_cancel' hm_lt.le]
          rw [hpow] at hsym
          have hmul_eq : h ^ m * (Q₂.eval (star w + h) * U ((x : ℂ), star w + h)) =
              h ^ m * (h ^ (k - m) *
                star (Q₁.eval (w + star h) * U ((x : ℂ), w + star h))) := by
            rw [star_mul]
            linear_combination hsym
          exact mul_left_cancel₀ (pow_ne_zero m hh_ne) hmul_eq
        have hx_b₀ : (x : ℂ) ∈ ball 0 b₀ :=
          mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx_ball).trans_le ha₀_le_b₀)
        have hU_cont1 : ContinuousAt (fun h : ℂ ↦ U ((x : ℂ), w + star h)) 0 :=
          ((hU_an_prod hx_b₀ hw).continuousAt).comp_of_eq
            (continuous_const.prodMk (continuous_const.add continuous_star)).continuousAt
            (by simp)
        have hU_cont2 : ContinuousAt (fun h : ℂ ↦ U ((x : ℂ), star w + h)) 0 :=
          ((hU_an_prod hx_b₀ hw_star).continuousAt).comp_of_eq
            (continuous_const.prodMk (continuous_const.add continuous_id)).continuousAt (by simp)
        have hlim_L : Tendsto (fun h : ℂ ↦ Q₂.eval (star w + h) * U ((x : ℂ), star w + h))
            (𝓝[≠] 0) (𝓝 (Q₂.eval (star w) * U ((x : ℂ), star w))) := by
          refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          have hc : ContinuousAt (fun h : ℂ ↦ Q₂.eval (star w + h) * U ((x : ℂ), star w + h)) 0 :=
            (Q₂.continuous.comp (continuous_const.add continuous_id)).continuousAt.mul hU_cont2
          simpa using hc.tendsto
        have hlim_R : Tendsto
            (fun h : ℂ ↦ h ^ (k - m) * star (Q₁.eval (w + star h) * U ((x : ℂ), w + star h)))
            (𝓝[≠] 0) (𝓝 0) := by
          refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          have hpow0 : Tendsto (fun h : ℂ ↦ h ^ (k - m)) (𝓝 0) (𝓝 0) :=
            (continuous_pow (k - m)).tendsto' 0 0 (zero_pow (Nat.sub_ne_zero_of_lt hm_lt))
          have hq : Tendsto
              (fun h : ℂ ↦ star (Q₁.eval (w + star h) * U ((x : ℂ), w + star h)))
              (𝓝 0) (𝓝 (star (Q₁.eval w * U ((x : ℂ), w)))) := by
            refine continuous_star.continuousAt.tendsto.comp ?_
            have hc : ContinuousAt
                (fun h : ℂ ↦ Q₁.eval (w + star h) * U ((x : ℂ), w + star h)) 0 :=
              (Q₁.continuous.comp (continuous_const.add continuous_star)).continuousAt.mul
                hU_cont1
            simpa using hc.tendsto
          simpa only [zero_mul] using hpow0.mul hq
        exact mul_ne_zero hQ₂_ne hU_sw (tendsto_nhds_unique (hlim_L.congr' h_ev_eq) hlim_R)
      have hmult_eq : ∀ w : ℂ, Px.rootMultiplicity (star w) = Px.rootMultiplicity w := by
        intro w
        by_cases hw : w ∈ ball (0 : ℂ) b₀
        · have hw_star : star w ∈ ball (0 : ℂ) b₀ := by
            simpa only [mem_ball_zero_iff, norm_star] using hw
          exact le_antisymm ((hmult_le (star w) hw_star).trans_eq (by simp)) (hmult_le w hw)
        · have hw_not_root : ¬ Px.IsRoot w := fun hr ↦ hw (hroot_in hx_ball hr)
          have hsw_not_root : ¬ Px.IsRoot (star w) := fun hr ↦
            hw (by simpa only [mem_ball_zero_iff, norm_star] using hroot_in hx_ball hr)
          rw [Polynomial.rootMultiplicity_eq_zero hw_not_root,
            Polynomial.rootMultiplicity_eq_zero hsw_not_root]
      have hroots_eq : (Px.map (starRingEnd ℂ)).roots = Px.roots := by
        ext w
        rw [Polynomial.count_roots, Polynomial.count_roots, rootMultiplicity_map_star, hmult_eq]
      have hPx_map_eq : Px.map (starRingEnd ℂ) = Px := by
        have hs₁ : (Px.map (starRingEnd ℂ)).Splits := IsAlgClosed.splits _
        have hs₂ : Px.Splits := IsAlgClosed.splits _
        calc Px.map (starRingEnd ℂ)
            = ((Px.map (starRingEnd ℂ)).roots.map (X - C ·)).prod :=
              hs₁.eq_prod_roots_of_monic (hPx_monic.map _)
          _ = (Px.roots.map (X - C ·)).prod := by rw [hroots_eq]
          _ = Px := (hs₂.eq_prod_roots_of_monic hPx_monic).symm
      intro i
      have hci := congrArg (fun p : ℂ[X] ↦ p.coeff (i : ℕ)) hPx_map_eq
      rw [Polynomial.coeff_map, TauCeti.Polynomial.coeff_monicOfCoeff] at hci
      change star (c i (x : ℂ)) = c i (x : ℂ) at hci
      have him := congrArg Complex.im hci
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    refine ⟨d, hd, a₀, b₀, ha₀_pos, hb₀_pos, c, hc_an_on, hc0, hc_real, ?_, ?_, ?_⟩
    · intro x y hx hy
      have hx_ball : (x : ℂ) ∈ ball 0 a₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hx
      have hy_ball : (y : ℂ) ∈ ball 0 b₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hy
      have hdist_r : dist (x, y) (0, 0) < r_real := by
        rw [Prod.dist_eq, max_lt_iff]
        have hx' : |x| < b₀ := (abs_lt.2 hx).trans_le ha₀_le_b₀
        have hy' : |y| < b₀ := abs_lt.2 hy
        simp only [Real.dist_eq, sub_zero]
        exact ⟨hx'.trans_le hb₀_le_real, hy'.trans_le hb₀_le_real⟩
      have hFh : F ((x : ℂ), (y : ℂ)) = (h (x, y) : ℂ) := hreal_ball (mem_ball.2 hdist_r)
      obtain ⟨hprod, hUnz⟩ := hprod_mem hx_ball hy_ball
      rw [← Complex.ofReal_eq_zero, ← hFh, hprod, mul_eq_zero]
      simp [hUnz, Polynomial.IsRoot.def]
    · intro x hx y hy_root
      have hx_ball : (x : ℂ) ∈ ball 0 a₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hx
      have hy_ball := hroot_in hx_ball hy_root
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hy_ball
      exact hy_ball
    · intro ε hε
      have h_all : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : Fin d, ‖c i (x : ℂ)‖ < (min 1 ε) ^ d / (d + 1) :=
        eventually_all.2 fun i ↦ by
          have h0 : ‖c i (0 : ℂ)‖ < (min 1 ε) ^ d / (d + 1) := by
            rw [hc0 i, norm_zero]
            exact div_pos (pow_pos (lt_min one_pos hε) d) (by positivity)
          have hcont : ContinuousAt (fun x : ℝ ↦ c i (x : ℂ)) 0 :=
            (hc_an i).continuousAt.comp_of_eq
              (Complex.continuous_ofReal.continuousAt (x := 0)) Complex.ofReal_zero
          exact hcont.norm.eventually_lt continuousAt_const h0
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.1 h_all
      refine ⟨δ, hδ, fun x hx y hy_root ↦ ?_⟩
      have hx' : x ∈ ball (0 : ℝ) δ := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact hx
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        norm_lt_of_isRoot_monicOfCoeff hd hε (hδ_ball hx') hy_root

private lemma exists_continuousOn_ordered_real_roots_on_Ioo
    {d : ℕ} {a₀ : ℝ} {c : Fin d → ℂ → ℂ}
    (hc_an : ∀ i, AnalyticOnNhd ℂ (c i) (ball 0 a₀))
    (hc_real : ∀ x ∈ Ioo (-a₀) a₀, ∀ i, (c i (x : ℂ)).im = 0)
    {δ : ℂ → ℂ}
    (hsep : ∀ u₁ ∈ ball (0 : ℂ) a₀, δ u₁ ≠ 0 →
      ∃ (e : ℕ) (_ : 0 < e) (μ : Fin e → ℕ) (W : Set ℂ) (ψ : Fin e → ℂ → ℂ),
        (∀ j, 0 < μ j) ∧ IsOpen W ∧ u₁ ∈ W ∧ W ⊆ ball 0 a₀ ∧
        (∀ j, AnalyticOnNhd ℂ (ψ j) W) ∧ (∀ u ∈ W, Function.Injective (fun j ↦ ψ j u)) ∧
        ∀ u ∈ W, TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k u) =
          ∏ j : Fin e, (X - C (ψ j u)) ^ μ j)
    {l r : ℝ} (hlr : l < r) (hsub : Ioo l r ⊆ Ioo (-a₀) a₀)
    (hδ_nz : ∀ x ∈ Ioo l r, δ (x : ℂ) ≠ 0) :
    ∃ (m : ℕ) (R : Fin m → ℝ → ℝ),
      (∀ j, ContinuousOn (R j) (Ioo l r)) ∧
      (∀ x ∈ Ioo l r, StrictMono (fun j ↦ R j x)) ∧
      (∀ x ∈ Ioo l r, ∀ y : ℝ,
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x : ℂ))).IsRoot (y : ℂ) ↔
          ∃ j, R j x = y) := by
  let B := ↥(Ioo l r)
  have : PreconnectedSpace B := Subtype.preconnectedSpace isPreconnected_Ioo
  have : Nonempty B := ⟨⟨(l + r) / 2, by linarith, by linarith⟩⟩
  let F : B → ℝ[X] := fun x ↦ TauCeti.Polynomial.monicOfCoeff (fun i ↦ (c i (x.1 : ℂ)).re)
  have hx_ball (x : B) : (x.1 : ℂ) ∈ ball 0 a₀ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hsub x.2
  have hF_cont : ∀ i ≤ d, Continuous (fun x : B ↦ (F x).coeff i) := by
    intro i hi
    rcases lt_or_eq_of_le hi with hi_lt | hi_eq
    · have hc_cont : Continuous (fun x : B ↦ c ⟨i, hi_lt⟩ (x.1 : ℂ)) := by
        rw [continuous_iff_continuousAt]
        intro x
        exact ((hc_an ⟨i, hi_lt⟩ _ (hx_ball x)).continuousAt).comp_of_eq
          (Complex.continuous_ofReal.continuousAt.comp continuous_subtype_val.continuousAt) rfl
      have hre := Complex.continuous_re.comp hc_cont
      refine hre.congr fun x ↦ ?_
      change (c ⟨i, hi_lt⟩ (x.1 : ℂ)).re =
        (TauCeti.Polynomial.monicOfCoeff (fun k ↦ (c k (x.1 : ℂ)).re)).coeff (⟨i, hi_lt⟩ : Fin d)
      rw [TauCeti.Polynomial.coeff_monicOfCoeff]
    · rw [hi_eq]
      have h1 : (fun x : B ↦ (F x).coeff d) = fun _ ↦ (1 : ℝ) := funext fun x ↦
        TauCeti.Polynomial.coeff_monicOfCoeff_self _
      rw [h1]
      exact continuous_const
  have hF_deg : ∀ x : B, (F x).degree = d := fun x ↦ by
    rw [Polynomial.degree_eq_natDegree (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero,
      TauCeti.Polynomial.natDegree_monicOfCoeff]
  have hF_map (x : B) :
      (F x).map (algebraMap ℝ ℂ) = TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x.1 : ℂ)) := by
    change (TauCeti.Polynomial.monicOfCoeff (fun i ↦ (c i (x.1 : ℂ)).re)).map (algebraMap ℝ ℂ) = _
    rw [TauCeti.Polynomial.map_monicOfCoeff]
    congr 1
    ext i
    exact Complex.ext rfl (by simp [hc_real x.1 (hsub x.2) i])
  have hF_card : ∀ x₀ : B,
      ∀ᶠ x in 𝓝 x₀, ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card := by
    intro x₀
    obtain ⟨e, _, μ, W, ψ, hμ_pos, hW_open, hx₀W, _, _, hψ_inj, hψ_prod⟩ :=
      hsep (x₀.1 : ℂ) (hx_ball x₀) (hδ_nz x₀.1 x₀.2)
    have hcard_on : ∀ x : B, (x.1 : ℂ) ∈ W → ((F x).aroots ℂ).toFinset.card = e := by
      intro x hxW
      have haroots : (F x).aroots ℂ = (∏ j : Fin e, (X - C (ψ j (x.1 : ℂ))) ^ μ j).roots := by
        rw [Polynomial.aroots_def, hF_map x, hψ_prod _ hxW]
      have hne0 : (∏ j : Fin e, (X - C (ψ j (x.1 : ℂ))) ^ μ j) ≠ 0 :=
        (monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C _).pow _).ne_zero
      have hfin : ((F x).aroots ℂ).toFinset =
          Finset.univ.image (fun j : Fin e ↦ ψ j (x.1 : ℂ)) := by
        ext w
        rw [haroots, Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def,
          eval_prod, Finset.prod_eq_zero_iff, Finset.mem_image]
        simp only [Finset.mem_univ, eval_pow, eval_sub, eval_X, eval_C, true_and]
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨j, (sub_eq_zero.1 ((pow_eq_zero_iff (hμ_pos j).ne').1 hj)).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j, by simp [(hμ_pos j).ne']⟩
      rw [hfin, Finset.card_image_of_injective _ (hψ_inj _ hxW), Finset.card_fin]
    have hcont_emb : Continuous (fun x : B ↦ (x.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_subtype_val
    filter_upwards [(hW_open.preimage hcont_emb).mem_nhds hx₀W] with x hxW
    rw [hcard_on x hxW, hcard_on x₀ hx₀W]
  obtain ⟨m, r', hr_cont, hr_mono, hr_roots, _⟩ :=
    Polynomial.exists_continuous_ordered_roots_of_preconnectedSpace hF_cont hF_deg hF_card
  classical
  let R : Fin m → ℝ → ℝ := fun j x ↦ if hx : x ∈ Ioo l r then r' ⟨x, hx⟩ j else 0
  refine ⟨m, R, ?_, ?_, ?_⟩
  · intro j
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hr_cont j).congr fun x ↦ by
      dsimp [R]; split_ifs with h
      · rfl
      · exact (h x.2).elim
  · intro x hx
    have hR_eq (j : Fin m) : R j x = r' ⟨x, hx⟩ j := dite_eq_left hx
    simpa only [hR_eq] using hr_mono ⟨x, hx⟩
  · intro x hx y
    have h1 : (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (x : ℂ))).IsRoot (y : ℂ) ↔
        (F ⟨x, hx⟩).IsRoot y := by
      rw [← hF_map ⟨x, hx⟩]
      exact Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective
    have hR_eq (j : Fin m) : R j x = r' ⟨x, hx⟩ j := dite_eq_left hx
    rw [h1, hr_roots ⟨x, hx⟩ y]
    simp only [hR_eq]

private lemma isPreconnected_strip {l r : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Ioo l r)) (hf₂ : ContinuousOn f₂ (Ioo l r))
    (hlt : ∀ x ∈ Ioo l r, f₁ x < f₂ x) :
    IsPreconnected {p : ℝ × ℝ | p.1 ∈ Ioo l r ∧ f₁ p.1 < p.2 ∧ p.2 < f₂ p.1} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo l r ∧ f₁ p.1 < p.2 ∧ p.2 < f₂ p.1}
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, (1 - p.2) * f₁ p.1 + p.2 * f₂ p.1)
  have hΨ_cont : ContinuousOn Ψ (Ioo l r ×ˢ Ioo (0 : ℝ) 1) := by
    refine continuousOn_fst.prodMk ?_
    have hfst : ContinuousOn Prod.fst (Ioo l r ×ˢ Ioo (0 : ℝ) 1) := continuousOn_fst
    refine ((continuousOn_const.sub continuousOn_snd).mul
      (hf₁.comp hfst (fun _ hp ↦ hp.1))).add ?_
    exact continuousOn_snd.mul (hf₂.comp hfst (fun _ hp ↦ hp.1))
  have hS_eq : S = Ψ '' (Ioo l r ×ˢ Ioo (0 : ℝ) 1) := by
    ext ⟨x, y⟩
    simp only [S, Ψ, Set.mem_ofPred_eq, mem_image, mem_prod, Prod.ext_iff]
    constructor
    · rintro ⟨hx, h1, h2⟩
      have hdiff : 0 < f₂ x - f₁ x := sub_pos.2 (hlt x hx)
      refine ⟨(x, (y - f₁ x) / (f₂ x - f₁ x)), ⟨hx, ?_, ?_⟩, rfl, ?_⟩
      · exact div_pos (sub_pos.2 h1) hdiff
      · rw [div_lt_one hdiff]; linarith
      · field_simp [hdiff.ne']; ring
    · rintro ⟨⟨x', t⟩, ⟨hx', ht0, ht1⟩, rfl, rfl⟩
      have hdiff : 0 < f₂ x' - f₁ x' := sub_pos.2 (hlt x' hx')
      refine ⟨hx', ?_, ?_⟩
      · have : 0 < t * (f₂ x' - f₁ x') := mul_pos ht0 hdiff
        linarith
      · have : 0 < (1 - t) * (f₂ x' - f₁ x') := mul_pos (sub_pos.2 ht1) hdiff
        linarith
  change IsPreconnected S
  rw [hS_eq]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image Ψ hΨ_cont

private lemma arc_mem_frontier_or_disjoint
    (φ : (ℝ × ℝ) ≃ₜ ℂ) {g : ℂ → ℝ} {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hfr_zero : ∀ z ∈ frontier Ω, g z = 0)
    (hdich : ∀ {Γ : Set ℂ}, IsPreconnected Γ → (∀ z ∈ Γ, g z = 0) → Γ ⊆ Ω ∨ Disjoint Γ Ω)
    {l r b : ℝ} {m : ℕ} {R : Fin m → ℝ → ℝ}
    (hR_cont : ∀ j, ContinuousOn (R j) (Ioo l r))
    (hR_mono : ∀ x ∈ Ioo l r, StrictMono (fun j ↦ R j x))
    (hR_bd : ∀ x ∈ Ioo l r, ∀ j, R j x ∈ Ioo (-b) b)
    (hg_iff : ∀ x ∈ Ioo l r, ∀ y ∈ Ioo (-b) b, (g (φ (x, y)) = 0 ↔ ∃ j, R j x = y))
    (j : Fin m) :
    let Γ := (fun x ↦ (x, R j x)) '' Ioo l r
    Γ ⊆ frontier (φ ⁻¹' Ω) ∨ Disjoint Γ (frontier (φ ⁻¹' Ω)) := by
  intro Γ
  let Ω' := φ ⁻¹' Ω
  have hΩ'_open : IsOpen Ω' := hΩ_open.preimage φ.continuous
  have hfr_eq : φ ⁻¹' frontier Ω = frontier Ω' := φ.preimage_frontier Ω
  have hΓ_pc : IsPreconnected (φ '' Γ) := by
    have hcont : ContinuousOn (fun x ↦ φ (x, R j x)) (Ioo l r) :=
      φ.continuous.comp_continuousOn (continuousOn_id.prodMk (hR_cont j))
    simpa [Γ, Set.image_image] using isPreconnected_Ioo.image _ hcont
  have hΓ_zero : ∀ z ∈ φ '' Γ, g z = 0 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hg_iff x hx (R j x) (hR_bd x hx j)).2 ⟨j, rfl⟩
  rcases hdich hΓ_pc hΓ_zero with hsub | hdisj
  · right
    have hsub' : Γ ⊆ Ω' := fun p hp ↦ hsub (Set.mem_image_of_mem φ hp)
    exact Set.disjoint_left.2 fun p hp hfr ↦ (hΩ'_open.interior_eq ▸ hfr.2) (hsub' hp)
  · have hdisj' : Disjoint Γ Ω' :=
      Set.disjoint_left.2 fun p hp hpΩ' ↦
        Set.disjoint_left.1 hdisj (Set.mem_image_of_mem φ hp) hpΩ'
    let lower : ℝ → ℝ := fun x ↦
      if hj : 0 < (j : ℕ) then R ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ x else -b
    let upper : ℝ → ℝ := fun x ↦
      if hj : (j : ℕ) + 1 < m then R ⟨(j : ℕ) + 1, hj⟩ x else b
    have hlow_cont : ContinuousOn lower (Ioo l r) := by
      dsimp only [lower]
      split_ifs with hj
      · exact hR_cont _
      · exact continuousOn_const
    have hup_cont : ContinuousOn upper (Ioo l r) := by
      dsimp only [upper]
      split_ifs with hj
      · exact hR_cont _
      · exact continuousOn_const
    have hlow_lt : ∀ x ∈ Ioo l r, lower x < R j x := fun x hx ↦ by
      dsimp only [lower]
      split_ifs with hj
      · exact hR_mono x hx (Fin.mk_lt_mk.2 (Nat.sub_lt hj one_pos))
      · exact (hR_bd x hx j).1
    have hup_gt : ∀ x ∈ Ioo l r, R j x < upper x := fun x hx ↦ by
      dsimp only [upper]
      split_ifs with hj
      · exact hR_mono x hx (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
      · exact (hR_bd x hx j).2
    have hlow_ge : ∀ x ∈ Ioo l r, -b ≤ lower x := fun x hx ↦ by
      dsimp only [lower]
      split_ifs with hj
      · exact (hR_bd x hx _).1.le
      · exact le_rfl
    have hup_le : ∀ x ∈ Ioo l r, upper x ≤ b := fun x hx ↦ by
      dsimp only [upper]
      split_ifs with hj
      · exact (hR_bd x hx _).2.le
      · exact le_rfl
    let S_below : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo l r ∧ lower p.1 < p.2 ∧ p.2 < R j p.1}
    let S_above : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo l r ∧ R j p.1 < p.2 ∧ p.2 < upper p.1}
    have hSb_pc : IsPreconnected S_below := isPreconnected_strip hlow_cont (hR_cont j) hlow_lt
    have hSa_pc : IsPreconnected S_above := isPreconnected_strip (hR_cont j) hup_cont hup_gt
    have hSb_disj : Disjoint S_below (frontier Ω') := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx, hy1, hy2⟩ hfr
      have hy_bd : y ∈ Ioo (-b) b :=
        ⟨(hlow_ge x hx).trans_lt hy1, hy2.trans (hR_bd x hx j).2⟩
      have hz_fr : φ (x, y) ∈ frontier Ω := by rwa [← hfr_eq] at hfr
      obtain ⟨k, hk⟩ := (hg_iff x hx y hy_bd).1 (hfr_zero _ hz_fr)
      by_cases hj : 0 < (j : ℕ)
      · have hlow_eq :
            lower x = R ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ x := by
          dsimp only [lower]; split_ifs; rfl
        rcases le_or_gt (k : ℕ) ((j : ℕ) - 1) with hk_le | hk_gt
        · have hR_le : R k x ≤ lower x := by
            rw [hlow_eq]
            exact (hR_mono x hx).monotone (Fin.mk_le_mk.2 hk_le)
          linarith
        · have hR_ge : R j x ≤ R k x :=
            (hR_mono x hx).monotone (Fin.mk_le_mk.2 (by omega))
          linarith
      · have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hj
        have hR_ge : R j x ≤ R k x := (hR_mono x hx).monotone (Fin.mk_le_mk.2 (by omega))
        linarith
    have hSa_disj : Disjoint S_above (frontier Ω') := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx, hy1, hy2⟩ hfr
      have hy_bd : y ∈ Ioo (-b) b :=
        ⟨(hR_bd x hx j).1.trans hy1, hy2.trans_le (hup_le x hx)⟩
      have hz_fr : φ (x, y) ∈ frontier Ω := by rwa [← hfr_eq] at hfr
      obtain ⟨k, hk⟩ := (hg_iff x hx y hy_bd).1 (hfr_zero _ hz_fr)
      by_cases hj : (j : ℕ) + 1 < m
      · have hup_eq : upper x = R ⟨(j : ℕ) + 1, hj⟩ x := by
          dsimp only [upper]; split_ifs; rfl
        rcases le_or_gt (k : ℕ) (j : ℕ) with hk_le | hk_gt
        · have hR_le : R k x ≤ R j x := (hR_mono x hx).monotone (Fin.mk_le_mk.2 hk_le)
          linarith
        · have hR_ge : upper x ≤ R k x := by
            rw [hup_eq]
            exact (hR_mono x hx).monotone (Fin.mk_le_mk.2 hk_gt)
          linarith
      · have hR_le : R k x ≤ R j x :=
          (hR_mono x hx).monotone (Fin.mk_le_mk.2 (by omega))
        linarith
    have hSb_cases := hSb_pc.subset_interior_or_subset_compl_closure hSb_disj
    have hSa_cases := hSa_pc.subset_interior_or_subset_compl_closure hSa_disj
    rw [hΩ'_open.interior_eq] at hSb_cases hSa_cases
    have hcl_below : Γ ⊆ closure S_below := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hgap : 0 < R j x - lower x := sub_pos.2 (hlow_lt x hx)
      set δ := min (ε / 2) ((R j x - lower x) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hgap)
      refine ⟨(x, R j x - δ), ⟨hx, ?_, by linarith⟩, ?_⟩
      · have hδ_le : δ ≤ (R j x - lower x) / 2 := min_le_right _ _
        linarith
      · rw [Prod.dist_eq, max_lt_iff]
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        refine ⟨by simpa using hε, ?_⟩
        rw [Real.dist_eq, show R j x - (R j x - δ) = δ by ring, abs_of_pos hδ_pos]
        linarith
    have hcl_above : Γ ⊆ closure S_above := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hgap : 0 < upper x - R j x := sub_pos.2 (hup_gt x hx)
      set δ := min (ε / 2) ((upper x - R j x) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hgap)
      refine ⟨(x, R j x + δ), ⟨hx, by linarith, ?_⟩, ?_⟩
      · have hδ_le : δ ≤ (upper x - R j x) / 2 := min_le_right _ _
        linarith
      · rw [Prod.dist_eq, max_lt_iff]
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        refine ⟨by simpa using hε, ?_⟩
        rw [Real.dist_eq, show R j x - (R j x + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        linarith
    rcases hSb_cases with hSb_sub | hSb_compl
    · left
      intro p hp
      refine ⟨closure_mono hSb_sub (hcl_below hp), ?_⟩
      rw [hΩ'_open.interior_eq]
      exact Set.disjoint_left.1 hdisj' hp
    · rcases hSa_cases with hSa_sub | hSa_compl
      · left
        intro p hp
        refine ⟨closure_mono hSa_sub (hcl_above hp), ?_⟩
        rw [hΩ'_open.interior_eq]
        exact Set.disjoint_left.1 hdisj' hp
      · right
        let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo l r ∧ lower p.1 < p.2 ∧ p.2 < upper p.1}
        have hU_open : IsOpen U := by
          rw [isOpen_iff_mem_nhds]
          rintro ⟨x, y⟩ ⟨hx, hy1, hy2⟩
          have hlow_at : ContinuousAt lower x := hlow_cont.continuousAt (isOpen_Ioo.mem_nhds hx)
          have hup_at : ContinuousAt upper x := hup_cont.continuousAt (isOpen_Ioo.mem_nhds hx)
          have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), p.1 ∈ Ioo l r :=
            continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hx)
          have hlow_comp : ContinuousAt (fun p : ℝ × ℝ ↦ lower p.1) (x, y) :=
            ContinuousAt.comp (f := Prod.fst) (g := lower) hlow_at continuousAt_fst
          have hup_comp : ContinuousAt (fun p : ℝ × ℝ ↦ upper p.1) (x, y) :=
            ContinuousAt.comp (f := Prod.fst) (g := upper) hup_at continuousAt_fst
          have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), lower p.1 < p.2 :=
            hlow_comp.eventually_lt continuousAt_snd hy1
          have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), p.2 < upper p.1 :=
            (continuousAt_snd : ContinuousAt Prod.snd (x, y)).eventually_lt hup_comp hy2
          filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
          exact ⟨hp1, hp2, hp3⟩
        have hΓ_sub_U : Γ ⊆ U := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨hx, hlow_lt x hx, hup_gt x hx⟩
        have hU_disj : Disjoint U Ω' := by
          rw [Set.disjoint_left]
          rintro ⟨x, y⟩ ⟨hx, hy1, hy2⟩ hpΩ'
          rcases lt_trichotomy y (R j x) with hlt | rfl | hgt
          · exact hSb_compl ⟨hx, hy1, hlt⟩ (subset_closure hpΩ')
          · exact Set.disjoint_left.1 hdisj' ⟨x, hx, rfl⟩ hpΩ'
          · exact hSa_compl ⟨hx, hgt, hy2⟩ (subset_closure hpΩ')
        rw [Set.disjoint_left]
        intro p hp hfr
        have hp_not_cl : p ∉ closure Ω' := fun hcl ↦ by
          obtain ⟨q, hqU, hqΩ'⟩ := mem_closure_iff.1 hcl U hU_open (hΓ_sub_U hp)
          exact Set.disjoint_left.1 hU_disj hqU hqΩ'
        exact hp_not_cl hfr.1

private lemma locallyConnectedSpace_frontier_aux
    {B Ω : Set ℂ} {g : ℂ → ℝ} (hB : IsOpen B) (hg : AnalyticOnNhd ℝ g B)
    (hnz : ∀ z ∈ B, ¬ (g =ᶠ[𝓝 z] 0)) (hΩ : IsOpen Ω)
    (hΩ_fr : frontier Ω ⊆ {z ∈ B | g z = 0})
    (hdich : ∀ {Γ : Set ℂ}, IsPreconnected Γ → (∀ z ∈ Γ, g z = 0) → Γ ⊆ Ω ∨ Disjoint Γ Ω) :
    LocallyConnectedSpace (frontier Ω) := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨z₀, hz₀_fr⟩ N hN
  obtain ⟨hz₀B, hz₀_zero⟩ := hΩ_fr hz₀_fr
  obtain ⟨U_open, hU_Nhds, hU_sub⟩ := (mem_nhds_subtype _ _ _).1 hN
  obtain ⟨r_U, hr_U, hU_ball⟩ := Metric.mem_nhds_iff.1 hU_Nhds
  obtain ⟨L, han, hL0, hslice_nz⟩ := exists_frame_analyticAt_ne_zero hB hg hnz hz₀B hz₀_zero
  let φ : (ℝ × ℝ) ≃ₜ ℂ := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  have hφ_apply (p : ℝ × ℝ) : φ p = z₀ + L p := rfl
  let h : ℝ × ℝ → ℝ := fun p ↦ g (φ p)
  have hh0 : h (0, 0) = 0 := hL0
  obtain ⟨d, hd, a₀, b₀, ha₀_pos, hb₀_pos, c, hc_an, hc0, hc_real, hh_iff, _, hroot_bd⟩ :=
    exists_weierstrass_real_coeffs han hh0 hslice_nz
  have hφ0 : φ (0, 0) = z₀ := by
    rw [hφ_apply, show L (0, 0) = 0 from map_zero L, add_zero]
  have hφ_nhds : ∀ᶠ p in 𝓝 (0, 0), φ p ∈ ball z₀ r_U ∩ B :=
    φ.continuous.continuousAt.eventually
      (by rw [hφ0]; exact (isOpen_ball.inter hB).mem_nhds ⟨mem_ball_self hr_U, hz₀B⟩)
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.1 hφ_nhds
  obtain ⟨δ_sep, hδ_an, ⟨u_nz, hu_nz_ball, hδ_nz_pt⟩, hsep⟩ :=
    ComplexAnalytic.exists_analyticOnNhd_separable_roots isOpen_ball
      ⟨0, mem_ball_self ha₀_pos⟩ hd hc_an
  let K : Set ℂ := Complex.ofReal '' Icc (-a₀ / 2) (a₀ / 2)
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K ⊆ ball 0 a₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfin_ℂ : {z ∈ K | δ_sep z = 0}.Finite :=
    hδ_an.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_ball hu_nz_ball hδ_nz_pt
      hK_comp hK_sub
  let Z_real : Set ℝ := {x ∈ Icc (-a₀ / 2) (a₀ / 2) | δ_sep (x : ℂ) = 0} \ {0}
  have hZ_fin : Z_real.Finite := by
    refine Finite.of_finite_image (hfin_ℂ.subset ?_) Complex.ofReal_injective.injOn
    rintro _ ⟨x, ⟨⟨hx, hzx⟩, _⟩, rfl⟩
    exact ⟨Set.mem_image_of_mem _ hx, hzx⟩
  let S_abs : Finset ℝ := hZ_fin.toFinset.image abs
  let a₁ : ℝ := if hne : S_abs.Nonempty then min (a₀ / 2) (S_abs.min' hne) else a₀ / 2
  have ha₁_pos : 0 < a₁ := by
    dsimp only [a₁]
    split_ifs with hne
    · refine lt_min (half_pos ha₀_pos) ?_
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hxZ : x ∈ Z_real := hZ_fin.mem_toFinset.1 hx
      exact abs_pos.2 hxZ.2
    · exact half_pos ha₀_pos
  have ha₁_le : a₁ ≤ a₀ / 2 := by
    dsimp only [a₁]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδ_punct : ∀ x ∈ Ioo (-a₁) a₁, x ≠ 0 → δ_sep (x : ℂ) ≠ 0 := by
    intro x hx hx0 hzero
    have hx_abs : |x| < a₁ := abs_lt.2 hx
    have hx_Icc : x ∈ Icc (-a₀ / 2) (a₀ / 2) := by
      have h1 : |x| ≤ a₀ / 2 := hx_abs.le.trans ha₁_le
      rw [abs_le] at h1
      exact ⟨by linarith [h1.1], h1.2⟩
    have hx_Z : x ∈ Z_real := ⟨⟨hx_Icc, hzero⟩, hx0⟩
    have hmem_abs : |x| ∈ S_abs := Finset.mem_image_of_mem abs (hZ_fin.mem_toFinset.2 hx_Z)
    dsimp only [a₁] at hx_abs
    split_ifs at hx_abs with hne
    · have := (S_abs.min'_le |x| hmem_abs).trans_lt (hx_abs.trans_le (min_le_right _ _))
      exact lt_irrefl _ this
    · exact hne ⟨|x|, hmem_abs⟩
  let b : ℝ := min b₀ r₁
  have hb_pos : 0 < b := lt_min hb₀_pos hr₁
  obtain ⟨δ_b, hδ_b, hroot_b⟩ := hroot_bd b hb_pos
  let a : ℝ := min (min a₁ r₁) δ_b
  have ha_pos : 0 < a := lt_min (lt_min ha₁_pos hr₁) hδ_b
  have ha_le_a₁ : a ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ha_le_r₁ : a ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have ha_le_δb : a ≤ δ_b := min_le_right _ _
  have ha_lt_a₀ : a < a₀ := by linarith [ha_le_a₁, ha₁_le, ha₀_pos]
  have hb_le_b₀ : b ≤ b₀ := min_le_left b₀ r₁
  have hb_le_r₁ : b ≤ r₁ := min_le_right b₀ r₁
  have hpos_sub : Ioo 0 a ⊆ Ioo (-a₀) a₀ := fun x hx ↦
    ⟨by linarith [hx.1, ha₀_pos], hx.2.trans ha_lt_a₀⟩
  have hneg_sub : Ioo (-a) 0 ⊆ Ioo (-a₀) a₀ := fun x hx ↦
    ⟨by linarith [hx.1, ha_lt_a₀], hx.2.trans ha₀_pos⟩
  have hpos_δ : ∀ x ∈ Ioo 0 a, δ_sep (x : ℂ) ≠ 0 := fun x hx ↦
    hδ_punct x ⟨by linarith [hx.1, ha₁_pos], hx.2.trans_le ha_le_a₁⟩ hx.1.ne'
  have hneg_δ : ∀ x ∈ Ioo (-a) 0, δ_sep (x : ℂ) ≠ 0 := fun x hx ↦
    hδ_punct x ⟨by linarith [hx.1, ha_le_a₁], hx.2.trans ha₁_pos⟩ hx.2.ne
  obtain ⟨mp, Rp, hRp_cont, hRp_mono, hRp_root⟩ :=
    exists_continuousOn_ordered_real_roots_on_Ioo hc_an hc_real hsep ha_pos hpos_sub hpos_δ
  obtain ⟨mn, Rn, hRn_cont, hRn_mono, hRn_root⟩ :=
    exists_continuousOn_ordered_real_roots_on_Ioo hc_an hc_real hsep (neg_lt_zero.2 ha_pos)
      hneg_sub hneg_δ
  have hRp_bd : ∀ x ∈ Ioo 0 a, ∀ j, Rp j x ∈ Ioo (-b) b := fun x hx j ↦
    abs_lt.1 (hroot_b x ⟨by linarith [hx.1, hδ_b], hx.2.trans_le ha_le_δb⟩ (Rp j x)
      ((hRp_root x hx (Rp j x)).2 ⟨j, rfl⟩))
  have hRn_bd : ∀ x ∈ Ioo (-a) 0, ∀ j, Rn j x ∈ Ioo (-b) b := fun x hx j ↦
    abs_lt.1 (hroot_b x ⟨by linarith [hx.1, ha_le_δb], hx.2.trans hδ_b⟩ (Rn j x)
      ((hRn_root x hx (Rn j x)).2 ⟨j, rfl⟩))
  have hg_pos_iff : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo (-b) b,
      (g (φ (x, y)) = 0 ↔ ∃ j, Rp j x = y) := fun x hx y hy ↦ by
    have hy₀ : y ∈ Ioo (-b₀) b₀ := ⟨by linarith [hy.1, hb_le_b₀], hy.2.trans_le hb_le_b₀⟩
    exact (hh_iff x y (hpos_sub hx) hy₀).trans (hRp_root x hx y)
  have hg_neg_iff : ∀ x ∈ Ioo (-a) 0, ∀ y ∈ Ioo (-b) b,
      (g (φ (x, y)) = 0 ↔ ∃ j, Rn j x = y) := fun x hx y hy ↦ by
    have hy₀ : y ∈ Ioo (-b₀) b₀ := ⟨by linarith [hy.1, hb_le_b₀], hy.2.trans_le hb_le_b₀⟩
    exact (hh_iff x y (hneg_sub hx) hy₀).trans (hRn_root x hx y)
  have hfr_zero : ∀ z ∈ frontier Ω, g z = 0 := fun z hz ↦ (hΩ_fr hz).2
  have harcp := fun j ↦ arc_mem_frontier_or_disjoint φ hΩ hfr_zero hdich
    hRp_cont hRp_mono hRp_bd hg_pos_iff j
  have harcn := fun j ↦ arc_mem_frontier_or_disjoint φ hΩ hfr_zero hdich
    hRn_cont hRn_mono hRn_bd hg_neg_iff j
  let Ω' := φ ⁻¹' Ω
  have hfr_eq : φ ⁻¹' frontier Ω = frontier Ω' := φ.preimage_frontier Ω
  let Rp_ext : Fin mp → ℝ → ℝ := fun j x ↦ if x = 0 then 0 else Rp j x
  let Rn_ext : Fin mn → ℝ → ℝ := fun j x ↦ if x = 0 then 0 else Rn j x
  have hRp_ext_cont (j : Fin mp) : ContinuousOn (fun x ↦ (x, Rp_ext j x)) (Ico 0 a) := by
    refine continuousOn_id.prodMk fun x₀ hx₀ ↦ ?_
    rcases eq_or_ne x₀ 0 with rfl | hx₀0
    · have h0 : Rp_ext j 0 = 0 := by simp [Rp_ext]
      rw [ContinuousWithinAt, h0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_bd⟩ := hroot_bd ε hε
      refine ⟨min a δ, lt_min ha_pos hδ, fun x hx hdist ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [Rp_ext, hx0, hε]
      · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hx_Ioo : x ∈ Ioo 0 a := ⟨hx_pos, hx.2⟩
        have hx_δ : x ∈ Ioo (-δ) δ := by
          rw [Real.dist_eq, sub_zero, abs_lt] at hdist
          exact ⟨by linarith [hdist.1, min_le_right a δ], hdist.2.trans_le (min_le_right a δ)⟩
        have hroot := (hRp_root x hx_Ioo (Rp j x)).2 ⟨j, rfl⟩
        simpa [Rp_ext, hx0, Real.dist_eq] using hδ_bd x hx_δ (Rp j x) hroot
    · have hx₀_Ioo : x₀ ∈ Ioo 0 a := ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀0), hx₀.2⟩
      have hcont_at : ContinuousAt (Rp j) x₀ :=
        (hRp_cont j).continuousAt (isOpen_Ioo.mem_nhds hx₀_Ioo)
      have heq : Rp_ext j =ᶠ[𝓝 x₀] Rp j := by
        filter_upwards [isOpen_Ioo.mem_nhds hx₀_Ioo] with x hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.1.ne'
      exact (hcont_at.congr heq.symm).continuousWithinAt
  have hRn_ext_cont (j : Fin mn) : ContinuousOn (fun x ↦ (x, Rn_ext j x)) (Ioc (-a) 0) := by
    refine continuousOn_id.prodMk fun x₀ hx₀ ↦ ?_
    rcases eq_or_ne x₀ 0 with rfl | hx₀0
    · have h0 : Rn_ext j 0 = 0 := by simp [Rn_ext]
      rw [ContinuousWithinAt, h0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_bd⟩ := hroot_bd ε hε
      refine ⟨min a δ, lt_min ha_pos hδ, fun x hx hdist ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [Rn_ext, hx0, hε]
      · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have hx_Ioo : x ∈ Ioo (-a) 0 := ⟨hx.1, hx_neg⟩
        have hx_δ : x ∈ Ioo (-δ) δ := by
          rw [Real.dist_eq, sub_zero, abs_lt] at hdist
          exact ⟨by linarith [hdist.1, min_le_right a δ], hdist.2.trans_le (min_le_right a δ)⟩
        have hroot := (hRn_root x hx_Ioo (Rn j x)).2 ⟨j, rfl⟩
        simpa [Rn_ext, hx0, Real.dist_eq] using hδ_bd x hx_δ (Rn j x) hroot
    · have hx₀_Ioo : x₀ ∈ Ioo (-a) 0 := ⟨hx₀.1, lt_of_le_of_ne hx₀.2 hx₀0⟩
      have hcont_at : ContinuousAt (Rn j) x₀ :=
        (hRn_cont j).continuousAt (isOpen_Ioo.mem_nhds hx₀_Ioo)
      have heq : Rn_ext j =ᶠ[𝓝 x₀] Rn j := by
        filter_upwards [isOpen_Ioo.mem_nhds hx₀_Ioo] with x hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.2.ne
      exact (hcont_at.congr heq.symm).continuousWithinAt
  let Gp : Fin mp → Set (ℝ × ℝ) := fun j ↦ (fun x ↦ (x, Rp j x)) '' Ioo 0 a
  let Gn : Fin mn → Set (ℝ × ℝ) := fun j ↦ (fun x ↦ (x, Rn j x)) '' Ioo (-a) 0
  let Gp0 : Fin mp → Set (ℝ × ℝ) := fun j ↦ (fun x ↦ (x, Rp_ext j x)) '' Ico 0 a
  let Gn0 : Fin mn → Set (ℝ × ℝ) := fun j ↦ (fun x ↦ (x, Rn_ext j x)) '' Ioc (-a) 0
  have hGp0_eq (j : Fin mp) : Gp0 j = insert (0, 0) (Gp j) := by
    ext ⟨x, y⟩
    simp only [Gp0, Gp, mem_image, mem_Ico, mem_Ioo, mem_insert_iff, Prod.ext_iff]
    constructor
    · rintro ⟨t, ⟨ht0, hta⟩, rfl, rfl⟩
      by_cases ht : t = 0
      · left; exact ⟨ht, by simp [Rp_ext, ht]⟩
      · right
        exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm ht), hta⟩, rfl,
          (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨t, ⟨ht0, hta⟩, rfl, rfl⟩)
      · exact ⟨0, ⟨le_rfl, ha_pos⟩, rfl, by simp [Rp_ext]⟩
      · exact ⟨t, ⟨ht0.le, hta⟩, rfl, ite_eq_right_iff.mpr fun h ↦ absurd h ht0.ne'⟩
  have hGn0_eq (j : Fin mn) : Gn0 j = insert (0, 0) (Gn j) := by
    ext ⟨x, y⟩
    simp only [Gn0, Gn, mem_image, mem_Ioc, mem_Ioo, mem_insert_iff, Prod.ext_iff]
    constructor
    · rintro ⟨t, ⟨hta, ht0⟩, rfl, rfl⟩
      by_cases ht : t = 0
      · left; exact ⟨ht, by simp [Rn_ext, ht]⟩
      · right
        exact ⟨t, ⟨hta, lt_of_le_of_ne ht0 ht⟩, rfl,
          (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨t, ⟨hta, ht0⟩, rfl, rfl⟩)
      · exact ⟨0, ⟨neg_lt_zero.2 ha_pos, le_rfl⟩, rfl, by simp [Rn_ext]⟩
      · exact ⟨t, ⟨hta, ht0.le⟩, rfl, ite_eq_right_iff.mpr fun h ↦ absurd h ht0.ne⟩
  let Q : Set (ℝ × ℝ) := Ioo (-a) a ×ˢ Ioo (-b) b
  have h00_Q : (0, 0) ∈ Q := ⟨⟨neg_lt_zero.2 ha_pos, ha_pos⟩, ⟨neg_lt_zero.2 hb_pos, hb_pos⟩⟩
  have h00_fr : (0, 0) ∈ frontier Ω' := by
    rw [← hfr_eq, mem_preimage, hφ0]
    exact hz₀_fr
  have hQ_sub : φ '' Q ⊆ ball z₀ r_U ∩ B := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine hr₁_ball ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨(abs_lt.2 hx).trans_le ha_le_r₁, (abs_lt.2 hy).trans_le hb_le_r₁⟩
  let C : Set (Set (ℝ × ℝ)) :=
    insert {(0, 0)}
      ((Set.range fun j : {j : Fin mp // Gp j ⊆ frontier Ω'} ↦ Gp0 j.1) ∪
       (Set.range fun j : {j : Fin mn // Gn j ⊆ frontier Ω'} ↦ Gn0 j.1))
  have hC_cov : Q ∩ frontier Ω' = ⋃₀ C := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨hx, hy⟩, hfr⟩
      have hz_fr : φ (x, y) ∈ frontier Ω := by rwa [← hfr_eq] at hfr
      have hgz : g (φ (x, y)) = 0 := hfr_zero _ hz_fr
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · obtain ⟨j, hj⟩ := (hg_neg_iff x ⟨hx.1, hx_neg⟩ y hy).1 hgz
        have hpΓ : (x, y) ∈ Gn j := ⟨x, ⟨hx.1, hx_neg⟩, by simp [hj]⟩
        have hj_sub : Gn j ⊆ frontier Ω' := by
          rcases harcn j with hsub | hdisj
          · exact hsub
          · exact (Set.disjoint_left.1 hdisj hpΓ hfr).elim
        refine ⟨Gn0 j, Or.inr (Or.inr ⟨⟨j, hj_sub⟩, rfl⟩), ?_⟩
        rw [hGn0_eq j]
        exact Or.inr hpΓ
      · have hy₀ : y ∈ Ioo (-b₀) b₀ := ⟨by linarith [hy.1, hb_le_b₀], hy.2.trans_le hb_le_b₀⟩
        have hroot0 := (hh_iff 0 y ⟨neg_lt_zero.2 ha₀_pos, ha₀_pos⟩ hy₀).1 hgz
        rw [Polynomial.IsRoot.def, TauCeti.Polynomial.eval_monicOfCoeff] at hroot0
        have hsum0 : (∑ i : Fin d, c i ((0 : ℝ) : ℂ) * (y : ℂ) ^ (i : ℕ)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i]
        rw [hsum0, add_zero, pow_eq_zero_iff hd.ne', Complex.ofReal_eq_zero] at hroot0
        subst hroot0
        exact ⟨{(0, 0)}, Or.inl rfl, rfl⟩
      · obtain ⟨j, hj⟩ := (hg_pos_iff x ⟨hx_pos, hx.2⟩ y hy).1 hgz
        have hpΓ : (x, y) ∈ Gp j := ⟨x, ⟨hx_pos, hx.2⟩, by simp [hj]⟩
        have hj_sub : Gp j ⊆ frontier Ω' := by
          rcases harcp j with hsub | hdisj
          · exact hsub
          · exact (Set.disjoint_left.1 hdisj hpΓ hfr).elim
        refine ⟨Gp0 j, Or.inr (Or.inl ⟨⟨j, hj_sub⟩, rfl⟩), ?_⟩
        rw [hGp0_eq j]
        exact Or.inr hpΓ
    · rintro ⟨s, hsC, hps⟩
      rcases hsC with rfl | (⟨⟨j, hj_sub⟩, rfl⟩ | ⟨⟨j, hj_sub⟩, rfl⟩)
      · rw [mem_singleton_iff.1 hps]
        exact ⟨h00_Q, h00_fr⟩
      · dsimp only at hps
        rw [hGp0_eq j] at hps
        rcases hps with h00 | ⟨t, ht, hpt⟩
        · rw [h00]
          exact ⟨h00_Q, h00_fr⟩
        · rw [← hpt]
          exact ⟨⟨⟨by linarith [ht.1, ha_pos], ht.2⟩, hRp_bd t ht j⟩,
            hj_sub ⟨t, ht, rfl⟩⟩
      · dsimp only at hps
        rw [hGn0_eq j] at hps
        rcases hps with h00 | ⟨t, ht, hpt⟩
        · rw [h00]
          exact ⟨h00_Q, h00_fr⟩
        · rw [← hpt]
          exact ⟨⟨⟨ht.1, ht.2.trans ha_pos⟩, hRn_bd t ht j⟩,
            hj_sub ⟨t, ht, rfl⟩⟩
  have hQfr_pc : IsPreconnected (Q ∩ frontier Ω') := by
    rw [hC_cov]
    refine isPreconnected_sUnion (0, 0) C ?_ ?_
    · rintro s (rfl | ⟨⟨j, _⟩, rfl⟩ | ⟨⟨j, _⟩, rfl⟩)
      · exact rfl
      · dsimp only; rw [hGp0_eq j]; exact Or.inl rfl
      · dsimp only; rw [hGn0_eq j]; exact Or.inl rfl
    · rintro s (rfl | ⟨⟨j, _⟩, rfl⟩ | ⟨⟨j, _⟩, rfl⟩)
      · exact isPreconnected_singleton
      · exact isPreconnected_Ico.image _ (hRp_ext_cont j)
      · exact isPreconnected_Ioc.image _ (hRn_ext_cont j)
  let V : Set (frontier Ω) := Subtype.val ⁻¹' (φ '' Q)
  have hφQ_open : IsOpen (φ '' Q) := φ.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  refine ⟨V, (hφQ_open.preimage continuous_subtype_val).mem_nhds ?_, ?_, ?_⟩
  · rw [Set.mem_preimage]
    change z₀ ∈ φ '' Q
    rw [← hφ0]
    exact Set.mem_image_of_mem φ h00_Q
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have him : Subtype.val '' V = (φ '' Q) ∩ frontier Ω := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have him2 : (φ '' Q) ∩ frontier Ω = φ '' (Q ∩ frontier Ω') := by
      rw [← hfr_eq, Set.image_inter φ.injective, Set.image_preimage_eq _ φ.surjective]
    rw [him, him2, φ.isPreconnected_image]
    exact hQfr_pc
  · intro ⟨z, hz⟩ hzV
    exact hU_sub (hU_ball (hQ_sub hzV).1)

/-- If `U₀ ⊆ ℂ` is open, avoids the zero locus of a real-analytic function `g : ℂ → ℝ` on an
open set `B ⊆ ℂ` that is not locally identically zero anywhere on `B`, and satisfies
`frontier U₀ ⊆ {z ∈ B | g z = 0}`, then `frontier U₀` is locally connected. -/
theorem locallyConnectedSpace_frontier_of_realAnalytic_zero
    {B U₀ : Set ℂ} {g : ℂ → ℝ} (hB : IsOpen B) (hg : AnalyticOnNhd ℝ g B)
    (hnz : ∀ z ∈ B, ¬ (g =ᶠ[𝓝 z] 0)) (hU₀ : IsOpen U₀) (hU₀_nz : ∀ z ∈ U₀, g z ≠ 0)
    (hU₀_fr : frontier U₀ ⊆ {z ∈ B | g z = 0}) :
    LocallyConnectedSpace (frontier U₀) :=
  locallyConnectedSpace_frontier_aux hB hg hnz hU₀ hU₀_fr fun _ hΓ0 ↦
    Or.inr (Set.disjoint_left.2 fun z hzΓ hzU₀ ↦ hU₀_nz z hzU₀ (hΓ0 z hzΓ))

/-- If `U₀ ⊆ ℂ` is open, avoids the zero locus of a real-analytic function `g : ℂ → ℝ` on an
open set `B ⊆ ℂ` that is not locally identically zero anywhere on `B`, and satisfies
`frontier U₀ ⊆ {z ∈ B | g z = 0}`, then `frontier (TauCeti.filledHull U₀)` is locally
connected. -/
theorem locallyConnectedSpace_frontier_filledHull_of_realAnalytic_zero
    {B U₀ : Set ℂ} {g : ℂ → ℝ} (hB : IsOpen B) (hg : AnalyticOnNhd ℝ g B)
    (hnz : ∀ z ∈ B, ¬ (g =ᶠ[𝓝 z] 0)) (hU₀ : IsOpen U₀) (hU₀_nz : ∀ z ∈ U₀, g z ≠ 0)
    (hU₀_fr : frontier U₀ ⊆ {z ∈ B | g z = 0}) :
    LocallyConnectedSpace (frontier (filledHull U₀)) := by
  refine locallyConnectedSpace_frontier_aux hB hg hnz (isOpen_filledHull hU₀)
    ((frontier_filledHull_subset hU₀).trans hU₀_fr) ?_
  intro Γ hΓpc hΓ0
  have hdisj : Disjoint Γ U₀ :=
    Set.disjoint_left.2 fun z hzΓ hzU₀ ↦ hU₀_nz z hzU₀ (hΓ0 z hzΓ)
  by_cases hne : (Γ ∩ filledHull U₀).Nonempty
  · exact Or.inl (hΓpc.subset_filledHull hdisj hne)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne))

/-- Preconnected-domain variant of
`RealAnalytic.locallyConnectedSpace_frontier_filledHull_of_realAnalytic_zero`: when `B` is
preconnected, it suffices that `g` be nonzero at a single point of `B`. -/
theorem locallyConnectedSpace_frontier_filledHull_of_isPreconnected
    {B U₀ : Set ℂ} {g : ℂ → ℝ} (hB : IsOpen B) (hBc : IsPreconnected B)
    (hg : AnalyticOnNhd ℝ g B) (hne : ∃ z ∈ B, g z ≠ 0) (hU₀ : IsOpen U₀)
    (hU₀_nz : ∀ z ∈ U₀, g z ≠ 0) (hU₀_fr : frontier U₀ ⊆ {z ∈ B | g z = 0}) :
    LocallyConnectedSpace (frontier (filledHull U₀)) := by
  refine locallyConnectedSpace_frontier_filledHull_of_realAnalytic_zero hB hg ?_ hU₀ hU₀_nz hU₀_fr
  intro z hz hev
  obtain ⟨z₁, hz₁B, hz₁_nz⟩ := hne
  exact hz₁_nz (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hBc hz hev hz₁B)

end RealAnalytic
