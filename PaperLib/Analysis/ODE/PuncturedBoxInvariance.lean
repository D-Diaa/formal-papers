module

public import PaperLib.Analysis.ODE.CoordBoxInvariance
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Punctured Coordinate-Box Global Existence, Uniqueness, and Forward Invariance

This module establishes global forward existence, uniqueness, and positive invariance on punctured
coordinate boxes `ODE.coordBox 0 B \ {0}` (`∀ i, 0 < B i`) for autonomous ordinary differential
equations `x'(t) = v (x t)` on `ι → ℝ` whose vector field may have a singularity at the origin `0`
(as in normalized or moment-closure compartmental epidemic systems):

1. **General open-domain punctured-box existence** (`ODE.exists_global_sol_puncturedBox_of_open`,
   `ODE.exists_global_sol_puncturedBox_of_contDiffOn`): when `Ω ⊇ coordBox 0 B \ {0}` is open,
   `v` is locally Lipschitz (or `C¹`) on `Ω`, inward-pointing on `coordBox 0 B \ {0}`, and satisfies
   a linear total-mass lower bound `-c * ∑ i, x i ≤ ∑ i, v x i` on `coordBox 0 B \ {0}`, every
   `x₀ ∈ coordBox 0 B \ {0}` admits a global trajectory `x : ℝ → (ι → ℝ)` remaining in
   `coordBox 0 B \ {0}` for all `t ≥ 0`.
2. **Positive-mass half-space corollary and uniqueness** (`ODE.exists_global_sol_puncturedBox`,
   `ODE.eqOn_Ici_of_sol_puncturedBox_of_open`): specializes `Ω` to the open half-space
   `{x | 0 < ∑ i, x i}` and proves uniqueness of trajectories in `coordBox 0 B \ {0}` on `[0, ∞)`.
3. **Planar witnesses and sharpness** (`ODE.exists_global_sol_puncturedBox_fin_two_witness`,
   `ODE.puncturedBox_sum_bound_sharp_fin_two`): a saturated-incidence two-group SIS witness and a
   sharpness counterexample showing that dropping the linear total-mass lower bound permits
   finite-time extinction at `0` even for smooth inward-pointing fields on `{x | 0 < x 0 + x 1}`.

## Main declarations

- `ODE.exists_global_sol_puncturedBox_of_open`, `ODE.exists_global_sol_puncturedBox_of_contDiffOn`,
  `ODE.exists_global_sol_puncturedBox`, `ODE.eqOn_Ici_of_sol_puncturedBox_of_open`.
- `ODE.exists_global_sol_puncturedBox_fin_two_witness`, `ODE.puncturedBox_sum_bound_sharp_fin_two`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

/-! ## Open-Domain and Positive-Mass Punctured-Box Global Existence -/

section PuncturedBox

private theorem exists_sol_on_Icc_puncturedBox_of_open {ι : Type*} [Fintype ι] {B : ι → ℝ}
    (hB : ∀ i, 0 < B i) {Ω : Set (ι → ℝ)} (hΩ : IsOpen Ω)
    (hbox : coordBox 0 B \ {0} ⊆ Ω) {v : (ι → ℝ) → (ι → ℝ)}
    (hv_lip : LocallyLipschitzOn Ω v)
    (hv_inward : ∀ x ∈ coordBox 0 B \ {0}, ∀ i,
      (x i = 0 → 0 ≤ v x i) ∧ (x i = B i → v x i ≤ 0))
    {c : ℝ} (hv_sum : ∀ x ∈ coordBox 0 B \ {0}, -c * ∑ i, x i ≤ ∑ i, v x i)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ coordBox 0 B) (hx₀_ne : x₀ ≠ 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ y : ℝ → (ι → ℝ),
      y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, y t ∈ coordBox 0 B ∧
        ((∑ i, x₀ i) / 2) * Real.exp (-max c 0 * T) ≤ ∑ i, y t i ∧
        HasDerivAt y (v (y t)) t) := by
  have hB_le : ∀ i, (0 : ℝ) ≤ B i := fun i ↦ (hB i).le
  set m₀ : ℝ := ∑ i, x₀ i
  have hm₀_pos : 0 < m₀ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx₀_ne
    exact Finset.sum_pos' (fun i _ ↦ (hx₀ i).1)
      ⟨i₀, Finset.mem_univ i₀, (hx₀ i₀).1.lt_of_ne' hi₀⟩
  set cPos : ℝ := max c 0
  have hcPos_nn : 0 ≤ cPos := le_max_right c 0
  have hc_le : c ≤ cPos := le_max_left c 0
  set ε : ℝ := (m₀ / 2) * Real.exp (-cPos * T)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ m₀ := by
    have hexp1 : Real.exp (-cPos * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hcPos_nn, hT])
    exact (mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by linarith)
  let Khalf : Set (ι → ℝ) := {z ∈ coordBox 0 B | ε / 2 ≤ ∑ i, z i}
  let K : Set (ι → ℝ) := {z ∈ coordBox 0 B | ε ≤ ∑ i, z i}
  have hsum_cont : Continuous fun z : ι → ℝ ↦ ∑ i, z i := by fun_prop
  have hKhalf_comp : IsCompact Khalf :=
    (isCompact_coordBox 0 B).inter_right (isClosed_Ici.preimage hsum_cont)
  have hK_closed : IsClosed K :=
    (isClosed_coordBox 0 B).inter (isClosed_Ici.preimage hsum_cont)
  have hKhalf_punct : Khalf ⊆ coordBox 0 B \ {0} := fun z hz ↦
    ⟨hz.1, fun hz0 ↦ by have hsum := hz.2; rw [hz0] at hsum; simp at hsum; linarith⟩
  obtain ⟨M, hM_comp, hKhalf_M, hMΩ⟩ :=
    exists_compact_between hKhalf_comp hΩ (hKhalf_punct.trans hbox)
  obtain ⟨L, hLv⟩ := (hv_lip.mono hMΩ).exists_lipschitzOnWith_of_compact hM_comp
  obtain ⟨w, hw_lip, hw_eq⟩ := (hLv.mono (hKhalf_M.trans interior_subset)).extend_pi
  let wClamp : (ι → ℝ) → (ι → ℝ) := fun z ↦ w (clampCoordBox 0 B hB_le z)
  have hwClamp_lip : LipschitzWith L wClamp := LipschitzWith.of_dist_le_mul fun a b ↦
    (hw_lip.dist_le_mul _ _).trans <| mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul] using
        (lipschitzWith_one_clampCoordBox 0 B hB_le).dist_le_mul a b) L.2
  let y : ℝ → (ι → ℝ) := globalSolution wClamp hwClamp_lip x₀
  have hy0 : y 0 = x₀ := globalSolution_zero wClamp hwClamp_lip x₀
  have hy_deriv : ∀ t, HasDerivAt y (wClamp (y t)) t :=
    hasDerivAt_globalSolution wClamp hwClamp_lip x₀
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  have hK_to_Khalf : ∀ z ∈ K, z ∈ Khalf := fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  have hK_punct : ∀ z ∈ K, z ∈ coordBox 0 B \ {0} := fun z hz ↦ hKhalf_punct (hK_to_Khalf z hz)
  let A : Set ℝ := {s ∈ Icc 0 T | ∀ r ∈ Icc 0 s, y r ∈ K}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hT.le⟩, fun r hr ↦ by
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    subst hr0
    exact ⟨hy0 ▸ hx₀, by simp [hy0, m₀, hε_le]⟩⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    have hsub_Icc : closure A ⊆ Icc 0 T := closure_minimal (fun _ hu ↦ hu.1) isClosed_Icc
    have hsub_K : closure A ⊆ y ⁻¹' K :=
      closure_minimal (fun u hu ↦ hu.2 u ⟨hu.1.1, le_rfl⟩) (hK_closed.preimage hy_cont)
    intro s hs
    refine ⟨hsub_Icc hs, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hrs
    · exact hsub_K hs
    · obtain ⟨s', hs'_gt, hs'_A⟩ := mem_closure_iff_nhds.mp hs (Ioi r) (Ioi_mem_nhds hrs)
      exact hs'_A.2 r ⟨hr.1, hs'_gt.le⟩
  set tStar : ℝ := sSup A
  have htStar_mem : tStar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have htStar_eq : tStar = T := by
    by_contra hne
    have htStar_lt : tStar < T := lt_of_le_of_ne htStar_mem.1.2 hne
    let φ : ℝ → ℝ := fun s ↦ ∑ i, clampCoordBox 0 B hB_le (y s) i
    have hφ_cont : Continuous φ :=
      hsum_cont.comp ((continuous_clampCoordBox 0 B hB_le).comp hy_cont)
    have htStar_K : y tStar ∈ K := htStar_mem.2 tStar ⟨htStar_mem.1.1, le_rfl⟩
    have hφ_tStar : ε / 2 < φ tStar := by
      change ε / 2 < ∑ i, clampCoordBox 0 B hB_le (y tStar) i
      rw [clampCoordBox_eq_self 0 B hB_le htStar_K.1]
      linarith [htStar_K.2]
    obtain ⟨δ₀, hδ₀, hδ₀_mem⟩ :=
      Metric.isOpen_iff.mp (isOpen_Ioi.preimage hφ_cont) tStar hφ_tStar
    let tEnd : ℝ := min T (tStar + δ₀ / 2)
    have htStar_lt_end : tStar < tEnd := lt_min htStar_lt (by linarith)
    have hz_Khalf : ∀ s ∈ Icc tStar tEnd, clampCoordBox 0 B hB_le (y s) ∈ Khalf := fun s hs ↦ by
      have hdist : dist s tStar < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_right T (tStar + δ₀ / 2)]
      exact ⟨clampCoordBox_mem 0 B hB_le (y s), (hδ₀_mem hdist).le⟩
    have hz_punct : ∀ s ∈ Icc tStar tEnd, clampCoordBox 0 B hB_le (y s) ∈ coordBox 0 B \ {0} :=
      fun s hs ↦ hKhalf_punct (hz_Khalf s hs)
    have hwClamp_eq : ∀ s ∈ Icc tStar tEnd,
        wClamp (y s) = v (clampCoordBox 0 B hB_le (y s)) := fun s hs ↦
      (hw_eq (hz_Khalf s hs)).symm
    have hy_box_tail : ∀ s ∈ Icc tStar tEnd, y s ∈ coordBox 0 B :=
      mem_coordBox_of_clamped_inward hB_le hy_cont.continuousOn (fun s _ ↦ hy_deriv s) htStar_K.1
        (f := fun s ↦ wClamp (y s)) (g := fun s ↦ v (clampCoordBox 0 B hB_le (y s)))
        (L := 0) (fun s hs ↦ by rw [hwClamp_eq s (Ioo_subset_Icc_self hs)]; simp)
        (fun s hs i ↦ hv_inward _ (hz_punct s (Ioo_subset_Icc_self hs)) i)
    have htEnd_nn : 0 ≤ tEnd := htStar_mem.1.1.trans htStar_lt_end.le
    have hy_punct_all : ∀ s ∈ Icc 0 tEnd, y s ∈ coordBox 0 B \ {0} := fun s hs ↦ by
      rcases le_total s tStar with hle | hge
      · exact hK_punct (y s) (htStar_mem.2 s ⟨hs.1, hle⟩)
      · have hs' : s ∈ Icc tStar tEnd := ⟨hge, hs.2⟩
        have hclamp := clampCoordBox_eq_self 0 B hB_le (hy_box_tail s hs')
        simpa [hclamp] using hz_punct s hs'
    have hy_deriv_all : ∀ s ∈ Icc 0 tEnd, HasDerivAt y (v (y s)) s := fun s hs ↦ by
      rcases le_total s tStar with hle | hge
      · have hyK := htStar_mem.2 s ⟨hs.1, hle⟩
        have hvc : wClamp (y s) = v (y s) := by
          dsimp only [wClamp]
          rw [clampCoordBox_eq_self 0 B hB_le hyK.1, ← hw_eq (hK_to_Khalf (y s) hyK)]
        exact hvc ▸ hy_deriv s
      · have hs' : s ∈ Icc tStar tEnd := ⟨hge, hs.2⟩
        have hvc : wClamp (y s) = v (y s) := by
          rw [hwClamp_eq s hs', clampCoordBox_eq_self 0 B hB_le (hy_box_tail s hs')]
        exact hvc ▸ hy_deriv s
    let S : ℝ → ℝ := fun s ↦ ∑ i, y s i
    have hS_cont : ContinuousOn S (Icc 0 tEnd) := by
      change ContinuousOn (fun s ↦ ∑ i : ι, y s i) (Icc 0 tEnd); fun_prop
    have hS_deriv : ∀ s ∈ Ioo 0 tEnd, HasDerivAt S (∑ i, v (y s) i) s := fun s hs ↦
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp (hy_deriv_all s (Ioo_subset_Icc_self hs))) i
    have hS_ineq : ∀ s ∈ Ioo 0 tEnd, 0 ≤ (∑ i, v (y s) i) + c * S s := fun s hs ↦ by
      linarith [hv_sum (y s) (hy_punct_all s (Ioo_subset_Icc_self hs))]
    have hy_K_all : ∀ s ∈ Icc 0 tEnd, y s ∈ K := fun s hs ↦ by
      refine ⟨(hy_punct_all s hs).1, ?_⟩
      have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hs.1
        (hS_cont.mono (Icc_subset_Icc_right hs.2)) continuousOn_const intervalIntegrable_const
        (fun r hr ↦ hS_deriv r ⟨hr.1, hr.2.trans_le hs.2⟩)
        (fun r hr ↦ hS_ineq r ⟨hr.1, hr.2.trans_le hs.2⟩)
      simp only [S, hy0, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcmp
      have hexp_le : Real.exp (-cPos * T) ≤ Real.exp (-(s * c)) := by
        rw [Real.exp_le_exp]
        have hsT : s ≤ T := hs.2.trans (min_le_left _ _)
        nlinarith [hcPos_nn, hc_le, hs.1]
      exact (mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le hm₀_pos.le).trans hcmp
    linarith [le_csSup hA_bdd (⟨⟨htEnd_nn, min_le_left _ _⟩, hy_K_all⟩ : tEnd ∈ A)]
  have hyK : ∀ t ∈ Icc 0 T, y t ∈ K := htStar_eq ▸ htStar_mem.2
  refine ⟨y, hy0, fun t ht ↦ ⟨(hyK t ht).1, (hyK t ht).2, ?_⟩⟩
  have hvc : wClamp (y t) = v (y t) := by
    dsimp only [wClamp]
    rw [clampCoordBox_eq_self 0 B hB_le (hyK t ht).1, ← hw_eq (hK_to_Khalf (y t) (hyK t ht))]
  exact hvc ▸ hy_deriv t

/-- **Global existence and forward invariance on the punctured box `coordBox 0 B \ {0}`** on an
open domain `Ω ⊇ coordBox 0 B \ {0}`: if `∀ i, 0 < B i`, `v` is locally Lipschitz on `Ω`,
inward-pointing on `coordBox 0 B \ {0}`, and satisfies `-c * ∑ i, x i ≤ ∑ i, v x i` on
`coordBox 0 B \ {0}`, then every initial state `x₀ ∈ coordBox 0 B \ {0}` admits a global trajectory
`x : ℝ → (ι → ℝ)` with `x 0 = x₀` remaining in `coordBox 0 B \ {0}` for all `t ≥ 0`. -/
theorem exists_global_sol_puncturedBox_of_open {ι : Type*} [Fintype ι] {B : ι → ℝ}
    (hB : ∀ i, 0 < B i) {Ω : Set (ι → ℝ)} (hΩ : IsOpen Ω)
    (hbox : coordBox 0 B \ {0} ⊆ Ω) {v : (ι → ℝ) → (ι → ℝ)}
    (hv_lip : LocallyLipschitzOn Ω v)
    (hv_inward : ∀ x ∈ coordBox 0 B \ {0}, ∀ i,
      (x i = 0 → 0 ≤ v x i) ∧ (x i = B i → v x i ≤ 0))
    {c : ℝ} (hv_sum : ∀ x ∈ coordBox 0 B \ {0}, -c * ∑ i, x i ≤ ∑ i, v x i)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ coordBox 0 B) (hx₀_ne : x₀ ≠ 0) :
    ∃ x : ℝ → (ι → ℝ),
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox 0 B ∧ x t ≠ 0 ∧ HasDerivAt x (v (x t)) t := by
  set m₀ : ℝ := ∑ i, x₀ i
  have hm₀_pos : 0 < m₀ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx₀_ne
    exact Finset.sum_pos' (fun i _ ↦ (hx₀ i).1)
      ⟨i₀, Finset.mem_univ i₀, (hx₀ i₀).1.lt_of_ne' hi₀⟩
  set cPos : ℝ := max c 0
  have hcPos_nn : 0 ≤ cPos := le_max_right c 0
  have hex_k : ∀ k : ℕ, ∃ y : ℝ → (ι → ℝ),
      y 0 = x₀ ∧
      (∀ t ∈ Icc 0 (k + 1 : ℝ), y t ∈ coordBox 0 B ∧
        ((∑ i, x₀ i) / 2) * Real.exp (-cPos * (k + 1 : ℝ)) ≤ ∑ i, y t i ∧
        HasDerivAt y (v (y t)) t) := fun _ ↦
    exists_sol_on_Icc_puncturedBox_of_open hB hΩ hbox hv_lip hv_inward hv_sum
      hx₀ hx₀_ne (by positivity)
  choose y hy0 hy_prop using hex_k
  have hy_agree : ∀ k m : ℕ, k ≤ m → ∀ t ∈ Icc 0 (k + 1 : ℝ), y k t = y m t := by
    intro k m hkm t ht
    set εm : ℝ := (m₀ / 2) * Real.exp (-cPos * (m + 1 : ℝ))
    have hεm_pos : 0 < εm := by positivity
    let Khalfm : Set (ι → ℝ) := {z ∈ coordBox 0 B | εm ≤ ∑ i, z i}
    have hsum_cont : Continuous fun z : ι → ℝ ↦ ∑ i, z i := by fun_prop
    have hKhalfm_comp : IsCompact Khalfm :=
      (isCompact_coordBox 0 B).inter_right (isClosed_Ici.preimage hsum_cont)
    have hKhalfm_sub : Khalfm ⊆ Ω := fun z hz ↦
      hbox ⟨hz.1, fun hz0 ↦ by have hsum := hz.2; rw [hz0] at hsum; simp at hsum; linarith⟩
    obtain ⟨Lm, hLmv⟩ :=
      (hv_lip.mono hKhalfm_sub).exists_lipschitzOnWith_of_compact hKhalfm_comp
    have hkm_real : (k + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hkm
    have hε_le : εm ≤ (m₀ / 2) * Real.exp (-cPos * (k + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hcPos_nn, hkm_real]))
        (by positivity)
    have hyk_mem : ∀ s ∈ Ioo 0 (k + 1 : ℝ), y k s ∈ Khalfm := fun s hs ↦
      ⟨(hy_prop k s (Ioo_subset_Icc_self hs)).1,
        hε_le.trans (hy_prop k s (Ioo_subset_Icc_self hs)).2.1⟩
    have hym_mem : ∀ s ∈ Ioo 0 (k + 1 : ℝ), y m s ∈ Khalfm := fun s hs ↦ by
      have hs' : s ∈ Icc 0 (m + 1 : ℝ) := ⟨hs.1.le, hs.2.le.trans hkm_real⟩
      exact ⟨(hy_prop m s hs').1, (hy_prop m s hs').2.1⟩
    have hyk_cont : ContinuousOn (y k) (Icc 0 (k + 1 : ℝ)) := fun s hs ↦
      (hy_prop k s hs).2.2.continuousAt.continuousWithinAt
    have hym_cont : ContinuousOn (y m) (Icc 0 (k + 1 : ℝ)) := fun s hs ↦
      (hy_prop m s ⟨hs.1, hs.2.trans hkm_real⟩).2.2.continuousAt.continuousWithinAt
    have hgr := norm_sol_sub_le_of_perturbed (v₁ := fun _ z ↦ v z) (v₂ := fun _ z ↦ v z)
      (s := fun _ ↦ Khalfm) (a := 0) (b := (k + 1 : ℝ)) (L := Lm) (δ := 0)
      hyk_cont (fun s hs ↦ (hy_prop k s (Ioo_subset_Icc_self hs)).2.2) hyk_mem
      hym_cont (fun s hs ↦ (hy_prop m s ⟨hs.1.le, hs.2.le.trans hkm_real⟩).2.2) hym_mem
      (fun _ _ z₁ hz₁ z₂ hz₂ ↦ hLmv.norm_sub_le hz₁ hz₂) (fun _ _ ↦ by simp) t ht
    rw [hy0 k, hy0 m, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  let x : ℝ → (ι → ℝ) := fun t ↦ y (Nat.floor (max t 0)) t
  refine ⟨x, by simp [x, hy0 0], fun t₀ ht₀ ↦ ?_⟩
  set k : ℕ := Nat.floor t₀
  have hk_eq : Nat.floor (max t₀ 0) = k := by rw [max_eq_left ht₀]
  have ht₀_Icc : t₀ ∈ Icc 0 (k + 1 : ℝ) := ⟨ht₀, (Nat.lt_floor_add_one t₀).le⟩
  have hx_t₀ : x t₀ = y k t₀ := by simp [x, hk_eq]
  have hbox_t₀ : x t₀ ∈ coordBox 0 B := hx_t₀ ▸ (hy_prop k t₀ ht₀_Icc).1
  have hne0 : x t₀ ≠ 0 := fun hz ↦ by
    have hsum := (hy_prop k t₀ ht₀_Icc).2.1
    rw [← hx_t₀, hz] at hsum
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
    have hpos : (0 : ℝ) < ((∑ i, x₀ i) / 2) * Real.exp (-cPos * (k + 1 : ℝ)) := by positivity
    linarith
  have hx_ev : x =ᶠ[𝓝 t₀] y k := by
    have ht₀_mem : t₀ ∈ Ioo ((k : ℝ) - 1) (k + 1 : ℝ) :=
      ⟨by linarith [Nat.floor_le ht₀], Nat.lt_floor_add_one t₀⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht₀_mem] with s hs
    have hmax_lt : max s 0 < (k + 1 : ℝ) := max_lt hs.2 (by positivity)
    set m : ℕ := Nat.floor (max s 0)
    have hm_le : m ≤ k := by
      rw [← Nat.lt_add_one_iff, ← @Nat.cast_lt ℝ]
      exact (Nat.floor_le (le_max_right s 0)).trans_lt (by exact_mod_cast hmax_lt)
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · simp [x, m, hm_eq]
    · have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le m |>.trans_lt hm_lt)
      have hs_nn : 0 ≤ s := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        linarith [hs.1]
      have hs_lt : s < (m + 1 : ℝ) := by
        simpa [m, max_eq_left hs_nn] using Nat.lt_floor_add_one s
      exact hy_agree m k hm_lt.le s ⟨hs_nn, hs_lt.le⟩
  exact ⟨hbox_t₀, hne0, hx_t₀ ▸ (hy_prop k t₀ ht₀_Icc).2.2.congr_of_eventuallyEq hx_ev⟩

/-- **`C¹` open-domain punctured-box global existence**: if `∀ i, 0 < B i`, `Ω ⊇ coordBox 0 B \ {0}`
is open (possibly non-convex), `v` is `C¹` on `Ω`, inward-pointing on `coordBox 0 B \ {0}`, and
satisfies `-c * ∑ i, x i ≤ ∑ i, v x i` on `coordBox 0 B \ {0}`, then every
`x₀ ∈ coordBox 0 B \ {0}` admits a global trajectory in `coordBox 0 B \ {0}` on `[0, ∞)`. -/
theorem exists_global_sol_puncturedBox_of_contDiffOn {ι : Type*} [Fintype ι] {B : ι → ℝ}
    (hB : ∀ i, 0 < B i) {Ω : Set (ι → ℝ)} (hΩ : IsOpen Ω)
    (hbox : coordBox 0 B \ {0} ⊆ Ω) {v : (ι → ℝ) → (ι → ℝ)}
    (hv_smooth : ContDiffOn ℝ 1 v Ω)
    (hv_inward : ∀ x ∈ coordBox 0 B \ {0}, ∀ i,
      (x i = 0 → 0 ≤ v x i) ∧ (x i = B i → v x i ≤ 0))
    {c : ℝ} (hv_sum : ∀ x ∈ coordBox 0 B \ {0}, -c * ∑ i, x i ≤ ∑ i, v x i)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ coordBox 0 B) (hx₀_ne : x₀ ≠ 0) :
    ∃ x : ℝ → (ι → ℝ),
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox 0 B ∧ x t ≠ 0 ∧ HasDerivAt x (v (x t)) t := by
  have hv_lip : LocallyLipschitzOn Ω v := fun x hx ↦ by
    obtain ⟨K, u, hu, hKu⟩ := (hv_smooth.contDiffAt (hΩ.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, u, nhdsWithin_le_nhds hu, hKu⟩
  exact exists_global_sol_puncturedBox_of_open hB hΩ hbox hv_lip hv_inward hv_sum hx₀ hx₀_ne

/-- **Global existence and forward invariance on the punctured coordinate box `coordBox 0 B \ {0}`**
for autonomous ODEs `x' = v (x t)` locally Lipschitz on the open positive-mass half-space
`{x | 0 < ∑ i, x i}`, inward-pointing on `coordBox 0 B \ {0}`, and satisfying
`-c * ∑ i, x i ≤ ∑ i, v x i` on `coordBox 0 B \ {0}`. -/
theorem exists_global_sol_puncturedBox {ι : Type*} [Fintype ι] {B : ι → ℝ}
    (hB : ∀ i, 0 < B i) {v : (ι → ℝ) → (ι → ℝ)}
    (hv_lip : LocallyLipschitzOn {x : ι → ℝ | 0 < ∑ i, x i} v)
    (hv_inward : ∀ x ∈ coordBox 0 B \ {0}, ∀ i,
      (x i = 0 → 0 ≤ v x i) ∧ (x i = B i → v x i ≤ 0))
    {c : ℝ} (hv_sum : ∀ x ∈ coordBox 0 B \ {0}, -c * ∑ i, x i ≤ ∑ i, v x i)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ coordBox 0 B) (hx₀_ne : x₀ ≠ 0) :
    ∃ x : ℝ → (ι → ℝ),
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox 0 B ∧ x t ≠ 0 ∧ HasDerivAt x (v (x t)) t := by
  have hΩ : IsOpen {x : ι → ℝ | 0 < ∑ i, x i} :=
    isOpen_Ioi.preimage (by fun_prop : Continuous fun x : ι → ℝ ↦ ∑ i, x i)
  have hbox : coordBox 0 B \ {0} ⊆ {x : ι → ℝ | 0 < ∑ i, x i} := fun x hx ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx.2
    exact Finset.sum_pos' (fun i _ ↦ (hx.1 i).1)
      ⟨i₀, Finset.mem_univ i₀, (hx.1 i₀).1.lt_of_ne' hi₀⟩
  exact exists_global_sol_puncturedBox_of_open hB hΩ hbox hv_lip hv_inward hv_sum hx₀ hx₀_ne

/-- **Uniqueness on `[0, ∞)` inside `coordBox 0 B \ {0}`**: any two continuous curves starting at
the same point, remaining in `coordBox 0 B \ {0}` for `t ≥ 0`, and solving `x'(t) = v (x t)` on
`(0, ∞)` agree on `[0, ∞)` whenever `v` is locally Lipschitz on an open set `Ω` containing
`coordBox 0 B \ {0}`. -/
theorem eqOn_Ici_of_sol_puncturedBox_of_open {ι : Type*} [Fintype ι] {B : ι → ℝ}
    {Ω : Set (ι → ℝ)} (hΩ : IsOpen Ω) (hbox : coordBox 0 B \ {0} ⊆ Ω)
    {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LocallyLipschitzOn Ω v)
    {x y : ℝ → (ι → ℝ)} (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hxy0 : x 0 = y 0)
    (hx_mem : ∀ t ≥ 0, x t ∈ coordBox 0 B \ {0}) (hy_mem : ∀ t ≥ 0, y t ∈ coordBox 0 B \ {0})
    (hx_deriv : ∀ t > 0, HasDerivAt x (v (x t)) t)
    (hy_deriv : ∀ t > 0, HasDerivAt y (v (y t)) t) :
    EqOn x y (Ici 0) := by
  intro t ht
  let Kset : Set (ι → ℝ) := x '' Icc 0 t ∪ y '' Icc 0 t
  have hK_comp : IsCompact Kset :=
    (isCompact_Icc.image_of_continuousOn (hx_cont.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn (hy_cont.mono Icc_subset_Ici_self))
  have hK_sub : Kset ⊆ Ω := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hbox (hx_mem s hs.1)
    · exact hbox (hy_mem s hs.1)
  obtain ⟨M, hM_comp, hKM, hMΩ⟩ := exists_compact_between hK_comp hΩ hK_sub
  obtain ⟨L, hLv⟩ := (hv_lip.mono hMΩ).exists_lipschitzOnWith_of_compact hM_comp
  have hLK : LipschitzOnWith L v Kset := hLv.mono (hKM.trans interior_subset)
  have hgr := norm_sol_sub_le_of_perturbed (v₁ := fun _ z ↦ v z) (v₂ := fun _ z ↦ v z)
    (s := fun _ ↦ Kset) (a := 0) (b := t) (L := L) (δ := 0)
    (hx_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_deriv s hs.1)
    (fun s hs ↦ Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
    (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1)
    (fun s hs ↦ Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
    (fun _ _ z₁ hz₁ z₂ hz₂ ↦ hLK.norm_sub_le hz₁ hz₂) (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  rw [hxy0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

end PuncturedBox

/-! ## Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 → ℝ`: the saturated-incidence two-group SIS vector field
`v x i = (1 - x i) * (B *ᵥ x) i / (1 + x 0 + x 1) - γ i * x i` is locally Lipschitz on
`{x | 0 < x 0 + x 1}`, inward-pointing on `coordBox 0 (fun _ ↦ 1) \ {0}`, satisfies
`-3 * (x 0 + x 1) ≤ v x 0 + v x 1`, and admits global solutions on `coordBox 0 (fun _ ↦ 1) \ {0}`
for every nonzero initial state. -/
theorem exists_global_sol_puncturedBox_fin_two_witness :
    let B : Fin 2 → ℝ := fun _ ↦ 1
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
      (1 - x i) * (if i = 0 then x 0 + x 1 else 3 * x 0 + 2 * x 1) / (1 + x 0 + x 1) -
        (if i = 0 then 3 * x 0 else 2 * x 1)
    ∀ x₀ ∈ coordBox 0 B, x₀ ≠ 0 →
      ∃ x : ℝ → (Fin 2 → ℝ),
        x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox 0 B ∧ x t ≠ 0 ∧ HasDerivAt x (v (x t)) t := by
  intro B v x₀ hx₀ hx₀_ne
  let Ω : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 0 < ∑ i, x i}
  have hΩ : IsOpen Ω :=
    isOpen_Ioi.preimage (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ ∑ i, x i)
  have hbox : coordBox 0 B \ {0} ⊆ Ω := fun x hx ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx.2
    exact Finset.sum_pos' (fun i _ ↦ (hx.1 i).1)
      ⟨i₀, Finset.mem_univ i₀, (hx.1 i₀).1.lt_of_ne' hi₀⟩
  have hv_smooth : ContDiffOn ℝ 1 v Ω := by
    rw [contDiffOn_pi]; intro i
    have hdenom : ∀ x ∈ Ω, 1 + x 0 + x 1 ≠ 0 := fun x hx ↦ by
      have hsum : 0 < x 0 + x 1 := by simpa [Ω, Fin.sum_univ_two] using hx
      linarith
    fin_cases i
    · change ContDiffOn ℝ 1
        (fun x : Fin 2 → ℝ ↦ (1 - x 0) * (x 0 + x 1) / (1 + x 0 + x 1) - 3 * x 0) Ω
      fun_prop (disch := assumption)
    · change ContDiffOn ℝ 1
        (fun x : Fin 2 → ℝ ↦ (1 - x 1) * (3 * x 0 + 2 * x 1) / (1 + x 0 + x 1) - 2 * x 1) Ω
      fun_prop (disch := assumption)
  refine exists_global_sol_puncturedBox_of_contDiffOn (fun _ ↦ zero_lt_one) hΩ hbox hv_smooth
    ?_ (c := 3) ?_ hx₀ hx₀_ne
  · intro x hx i
    have hx0_nn : 0 ≤ x 0 := (hx.1 0).1
    have hx1_nn : 0 ≤ x 1 := (hx.1 1).1
    fin_cases i
    · refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩
      · have hx0' : x 0 = 0 := hx0
        change 0 ≤ (1 - x 0) * (x 0 + x 1) / (1 + x 0 + x 1) - 3 * x 0
        rw [hx0', sub_zero, zero_add, one_mul, mul_zero, sub_zero]
        exact div_nonneg hx1_nn (by linarith)
      · have hx1' : x 0 = 1 := hx1
        change (1 - x 0) * (x 0 + x 1) / (1 + x 0 + x 1) - 3 * x 0 ≤ 0
        rw [hx1', sub_self, zero_mul, zero_div, zero_sub]; norm_num
    · refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩
      · have hx0' : x 1 = 0 := hx0
        change 0 ≤ (1 - x 1) * (3 * x 0 + 2 * x 1) / (1 + x 0 + x 1) - 2 * x 1
        rw [hx0', sub_zero, mul_zero, add_zero, sub_zero]
        exact div_nonneg (by linarith) (by linarith)
      · have hx1' : x 1 = 1 := hx1
        change (1 - x 1) * (3 * x 0 + 2 * x 1) / (1 + x 0 + x 1) - 2 * x 1 ≤ 0
        rw [hx1', sub_self, zero_mul, zero_div, zero_sub]; norm_num
  · intro x hx
    have hx0_nn : 0 ≤ x 0 := (hx.1 0).1
    have hx0_le : x 0 ≤ 1 := (hx.1 0).2
    have hx1_nn : 0 ≤ x 1 := (hx.1 1).1
    have hx1_le : x 1 ≤ 1 := (hx.1 1).2
    have hdenom_pos : 0 < 1 + x 0 + x 1 := by linarith
    have hterm0 : 0 ≤ (1 - x 0) * (x 0 + x 1) / (1 + x 0 + x 1) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hdenom_pos.le
    have hterm1 : 0 ≤ (1 - x 1) * (3 * x 0 + 2 * x 1) / (1 + x 0 + x 1) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hdenom_pos.le
    simp only [Fin.sum_univ_two]
    change -3 * (x 0 + x 1) ≤
      ((1 - x 0) * (x 0 + x 1) / (1 + x 0 + x 1) - 3 * x 0) +
        ((1 - x 1) * (3 * x 0 + 2 * x 1) / (1 + x 0 + x 1) - 2 * x 1)
    linarith

/-- Sharpness witness on `Fin 2 → ℝ`: the normalized unit-speed decay field
`v x i = -x i / (x 0 + x 1)` is locally Lipschitz on `{x | 0 < ∑ i, x i}` and inward-pointing on
`coordBox 0 (fun _ ↦ 1) \ {0}`, yet violates the linear total-mass lower bound
`∃ c, ∀ x ∈ coordBox 0 B \ {0}, -c * ∑ i, x i ≤ ∑ i, v x i` and admits no global trajectory in
`coordBox 0 (fun _ ↦ 1) \ {0}` starting at `(1 / 2, 1 / 2)` (due to finite-time extinction at `0`).
-/
theorem puncturedBox_sum_bound_sharp_fin_two :
    let B : Fin 2 → ℝ := fun _ ↦ 1
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ -x i / (x 0 + x 1)
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    LocallyLipschitzOn {x : Fin 2 → ℝ | 0 < ∑ i, x i} v ∧
      (∀ x ∈ coordBox 0 B \ {0}, ∀ i, (x i = 0 → 0 ≤ v x i) ∧ (x i = B i → v x i ≤ 0)) ∧
      x₀ ∈ coordBox 0 B ∧ x₀ ≠ 0 ∧
      (¬ ∃ c : ℝ, ∀ x ∈ coordBox 0 B \ {0}, -c * ∑ i, x i ≤ ∑ i, v x i) ∧
      (¬ ∃ x : ℝ → (Fin 2 → ℝ),
        x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox 0 B ∧ x t ≠ 0 ∧ HasDerivAt x (v (x t)) t) := by
  intro B v x₀
  let Ω : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 0 < ∑ i, x i}
  have hΩ_open : IsOpen Ω :=
    isOpen_Ioi.preimage (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ ∑ i, x i)
  have hsum_pos_of_punct : ∀ x ∈ coordBox 0 B \ {0}, 0 < x 0 + x 1 := fun x hx ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx.2
    have hpos : 0 < ∑ i : Fin 2, x i := Finset.sum_pos' (fun i _ ↦ (hx.1 i).1)
      ⟨i₀, Finset.mem_univ i₀, (hx.1 i₀).1.lt_of_ne' hi₀⟩
    simpa [Fin.sum_univ_two] using hpos
  have hv_smooth : ContDiffOn ℝ 1 v Ω := by
    rw [contDiffOn_pi]; intro i
    have hdenom : ∀ x ∈ Ω, x 0 + x 1 ≠ 0 := fun x hx ↦ by
      have hsum : 0 < x 0 + x 1 := by simpa [Ω, Fin.sum_univ_two] using hx
      linarith
    fin_cases i
    · change ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ -x 0 / (x 0 + x 1)) Ω
      fun_prop (disch := assumption)
    · change ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ -x 1 / (x 0 + x 1)) Ω
      fun_prop (disch := assumption)
  have hv_lip : LocallyLipschitzOn Ω v := fun x hx ↦ by
    obtain ⟨K, u, hu, hKu⟩ := (hv_smooth.contDiffAt (hΩ_open.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, u, nhdsWithin_le_nhds hu, hKu⟩
  refine ⟨hv_lip, fun x hx i ↦ ?_, fun _ ↦ by norm_num [x₀, B],
    fun h0 ↦ by have := congrFun h0 0; norm_num [x₀] at this, ?_, ?_⟩
  · have hs : 0 < x 0 + x 1 := hsum_pos_of_punct x hx
    refine ⟨fun hxi0 ↦ ?_, fun hxi1 ↦ ?_⟩
    · simp [v, hxi0]
    · simp only [v, B] at hxi1 ⊢
      rw [hxi1]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le
  · rintro ⟨c, hc⟩
    set δ : ℝ := min (1 / 2) (1 / (2 * (max c 0 + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    let z : Fin 2 → ℝ := fun _ ↦ δ / 2
    have hz_mem : z ∈ coordBox 0 B \ {0} :=
      ⟨fun _ ↦ ⟨by dsimp [z]; positivity, by dsimp [z, B]; linarith⟩,
        fun hz0 ↦ by have := congrFun hz0 0; dsimp [z] at this; linarith⟩
    have hbound := hc z hz_mem
    have hvz : ∑ i : Fin 2, v z i = -1 := by
      simp only [Fin.sum_univ_two, v, z]
      field_simp [hδ_pos.ne']
      ring
    have hsumz : ∑ i : Fin 2, z i = δ := by simp [z]; ring
    rw [hvz, hsumz] at hbound
    have hc_le : c ≤ max c 0 := le_max_left c 0
    have hδ_c : δ * (max c 0 + 1) ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * (max c 0 + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (show (0 : ℝ) < 2 * (max c 0 + 1) by positivity)).mp h1
      linarith
    nlinarith [le_max_right c 0]
  · rintro ⟨x, hx0, hx⟩
    let g : ℝ → ℝ := fun t ↦ (x t 0 + x t 1) + t
    have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt g 0 t := fun t ht ↦ by
      obtain ⟨hx_box, hx_ne, hxd⟩ := hx t ht
      have hs_ne : (x t 0 + x t 1) ≠ 0 := (hsum_pos_of_punct (x t) ⟨hx_box, hx_ne⟩).ne'
      have hd0 : HasDerivAt (fun s ↦ x s 0) (v (x t) 0) t := (hasDerivAt_pi.mp hxd) 0
      have hd1 : HasDerivAt (fun s ↦ x s 1) (v (x t) 1) t := (hasDerivAt_pi.mp hxd) 1
      have hsum_v : v (x t) 0 + v (x t) 1 + 1 = 0 := by
        dsimp [v]; field_simp [hs_ne]; ring
      exact hsum_v ▸ ((hd0.fun_add hd1).fun_add (hasDerivAt_id t))
    have hg_cont : ContinuousOn g (Icc 0 2) := fun t ht ↦
      (hg_deriv t ht.1).continuousAt.continuousWithinAt
    have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 2) hg_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_deriv t ht.1.le).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
    have hg2_le : g 2 ≤ g 0 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hg0 : g 0 = 1 := by simp [g, hx0, x₀]; norm_num
    have hx2_box := (hx 2 (by norm_num)).1
    have hx2_0 : 0 ≤ x 2 0 := (hx2_box 0).1
    have hx2_1 : 0 ≤ x 2 1 := (hx2_box 1).1
    dsimp [g] at hg2_le
    linarith

end Witnesses

end ODE
