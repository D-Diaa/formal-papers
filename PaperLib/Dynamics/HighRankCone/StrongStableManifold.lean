module

public import PaperLib.Dynamics.HighRankCone.ExponentialSeparation
public import PaperLib.Dynamics.HighRankCone.MonotoneFlow

import PaperLib.Dynamics.Hyperbolic.LocalInvariantManifold
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Dynamics.Flow.Variational

/-!
# Local Strong-Stable Graphs Along Exponential Separations

This module constructs local strong-stable invariant graphs at fixed points with non-dominated
expanding direction (`β < α` and `β < 1`, permitting zero or negative Lyapunov exponents along the
complementary factor $E_0$), transfers $k$-Lyapunov bounds along convergent trajectories, and
discharges the Feng–Wang–Wu non-positive $k$-Lyapunov alternative under standard Lean axioms.

## Main declarations

- `Dynamics.exists_invariant_strong_stable_graph_of_hasStrictFDerivAt`: abstract Banach-space
  local strong-stable graph theorem via radial cutoff and contraction in a weighted $1$-Lipschitz
  graph metric.
- `Dynamics.KExpSeparation.exists_local_strong_stable_graph_of_isStationaryPt`: local
  $1$-Lipschitz strong-stable graph at a stationary point $p \in K$ with $\lambda_{k, p} \le 0$.
- `Dynamics.KExpSeparation.mem_pseudoOrderedSet_union_singletonOmegaSet_of_isStationaryPt`:
  non-positive $k$-Lyapunov alternative when $\omega(x)$ contains a stationary point in $K$.
- `Dynamics.KExpSeparation.kLyapunovExp_le_of_tendsto`: lower transfer $\lambda_{k, p} \le
  \lambda_{k, z}$ along convergent orbits $\Phi_t(z) \to p$ inside $K$.
- `Dynamics.KExpSeparation.exists_tendsto_isStationaryPt_or_mem_pseudoOrderedSet`: case split
  at a regular point $z \in K \cap \omega(x)$ with $\lambda_{k, z} \le 0$ between convergence to
  a stationary limit and $x \in Q_C(\Phi)$.
- `Dynamics.KExpSeparation.fww_mem_pseudoOrderedSet_union_singletonOmegaSet_of_nonpos_kLyapunovExp`:
  Feng–Wang–Wu non-positive $k$-Lyapunov alternative discharged under standard Lean axioms.
-/

public section

open Filter Function Set Topology Metric
open scoped NNReal BoundedContinuousFunction

namespace Dynamics

section AbstractStrongStableGraph

private structure StrongStableGraph (F₀ E₀ : Type*)
    [NormedAddCommGroup F₀] [NormedAddCommGroup E₀] where
  toFun : F₀ → E₀
  map_zero' : toFun 0 = 0
  lipschitz' : LipschitzWith 1 toFun

private instance instFunLikeStrongStableGraph {F₀ E₀ : Type*}
    [NormedAddCommGroup F₀] [NormedAddCommGroup E₀] :
    FunLike (StrongStableGraph F₀ E₀) F₀ E₀ where
  coe := StrongStableGraph.toFun
  coe_injective φ₁ φ₂ h := by
    cases φ₁
    cases φ₂
    congr

private lemma strongStableGraph_ext {F₀ E₀ : Type*} [NormedAddCommGroup F₀]
    [NormedAddCommGroup E₀] {φ₁ φ₂ : StrongStableGraph F₀ E₀} (h : ∀ w, φ₁ w = φ₂ w) :
    φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

private noncomputable instance instNonemptyStrongStableGraph {F₀ E₀ : Type*}
    [NormedAddCommGroup F₀] [NormedAddCommGroup E₀] :
    Nonempty (StrongStableGraph F₀ E₀) :=
  ⟨⟨fun _ ↦ 0, rfl, (LipschitzWith.const 0).weaken (by norm_num)⟩⟩

private lemma strongStableGraph_map_zero {F₀ E₀ : Type*} [NormedAddCommGroup F₀]
    [NormedAddCommGroup E₀] (φ : StrongStableGraph F₀ E₀) : φ 0 = 0 :=
  φ.map_zero'

private lemma strongStableGraph_lipschitz {F₀ E₀ : Type*} [NormedAddCommGroup F₀]
    [NormedAddCommGroup E₀] (φ : StrongStableGraph F₀ E₀) : LipschitzWith 1 φ :=
  φ.lipschitz'

private lemma strongStableGraph_norm_apply_le {F₀ E₀ : Type*} [NormedAddCommGroup F₀]
    [NormedAddCommGroup E₀] (φ : StrongStableGraph F₀ E₀) (w : F₀) : ‖φ w‖ ≤ ‖w‖ := by
  have hd := φ.lipschitz'.dist_le_mul w 0
  change dist (φ w) (φ 0) ≤ (1 : ℝ≥0) * dist w 0 at hd
  rw [strongStableGraph_map_zero] at hd
  simpa [dist_eq_norm] using hd

private lemma bddAbove_strongStableGraph_distRatio {F₀ E₀ : Type*}
    [NormedAddCommGroup F₀] [NormedAddCommGroup E₀] (φ₁ φ₂ : StrongStableGraph F₀ E₀) :
    BddAbove (range fun w : {w : F₀ // w ≠ 0} ↦ ‖φ₁ w.1 - φ₂ w.1‖ / ‖w.1‖) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr w.2
  refine (div_le_iff₀ hw_pos).mpr ?_
  calc ‖φ₁ w.1 - φ₂ w.1‖
      ≤ ‖φ₁ w.1‖ + ‖φ₂ w.1‖ := norm_sub_le _ _
    _ ≤ ‖w.1‖ + ‖w.1‖ :=
        add_le_add (strongStableGraph_norm_apply_le φ₁ w.1)
          (strongStableGraph_norm_apply_le φ₂ w.1)
    _ = 2 * ‖w.1‖ := by ring

private noncomputable def strongStableGraphDist {F₀ E₀ : Type*} [NormedAddCommGroup F₀]
    [NormedAddCommGroup E₀] (φ₁ φ₂ : StrongStableGraph F₀ E₀) : ℝ :=
  ⨆ w : {w : F₀ // w ≠ 0}, ‖φ₁ w.1 - φ₂ w.1‖ / ‖w.1‖

private instance instNonemptyNeZero {F₀ : Type*} [Zero F₀] [Nontrivial F₀] :
    Nonempty {w : F₀ // w ≠ 0} :=
  let ⟨w, hw⟩ := exists_ne (0 : F₀)
  ⟨⟨w, hw⟩⟩

private noncomputable instance instMetricSpaceStrongStableGraph {F₀ E₀ : Type*}
    [NormedAddCommGroup F₀] [NormedAddCommGroup E₀] [Nontrivial F₀] :
    MetricSpace (StrongStableGraph F₀ E₀) where
  dist := strongStableGraphDist
  dist_self φ := by simp [strongStableGraphDist]
  dist_comm φ₁ φ₂ := by simp [strongStableGraphDist, norm_sub_rev]
  dist_triangle φ₁ φ₂ φ₃ := by
    refine ciSup_le fun w ↦ ?_
    have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr w.2
    have htri : ‖φ₁ w.1 - φ₃ w.1‖ / ‖w.1‖ ≤
        ‖φ₁ w.1 - φ₂ w.1‖ / ‖w.1‖ + ‖φ₂ w.1 - φ₃ w.1‖ / ‖w.1‖ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) hw_pos.le
    exact htri.trans (add_le_add
      (le_ciSup (bddAbove_strongStableGraph_distRatio φ₁ φ₂) w)
      (le_ciSup (bddAbove_strongStableGraph_distRatio φ₂ φ₃) w))
  eq_of_dist_eq_zero {φ₁ φ₂} h := strongStableGraph_ext fun w ↦ by
    by_cases hw : w = 0
    · simp [hw, strongStableGraph_map_zero]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      change strongStableGraphDist φ₁ φ₂ = 0 at h
      have hle : ‖φ₁ w - φ₂ w‖ / ‖w‖ ≤ 0 :=
        (le_ciSup (bddAbove_strongStableGraph_distRatio φ₁ φ₂) ⟨w, hw⟩).trans_eq h
      have h0 : ‖φ₁ w - φ₂ w‖ ≤ 0 := by
        simpa using (div_le_iff₀ hw_pos).mp hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

private lemma strongStableGraph_dist_apply_le {F₀ E₀ : Type*} [NormedAddCommGroup F₀]
    [NormedAddCommGroup E₀] [Nontrivial F₀] (φ₁ φ₂ : StrongStableGraph F₀ E₀) (w : F₀) :
    ‖φ₁ w - φ₂ w‖ ≤ dist φ₁ φ₂ * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    rw [strongStableGraph_map_zero, strongStableGraph_map_zero, sub_self, norm_zero, norm_zero,
      mul_zero]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    change ‖φ₁ w - φ₂ w‖ ≤ strongStableGraphDist φ₁ φ₂ * ‖w‖
    exact (div_le_iff₀ hw_pos).mp
      (le_ciSup (bddAbove_strongStableGraph_distRatio φ₁ φ₂) ⟨w, hw⟩)

private instance instCompleteSpaceStrongStableGraph {F₀ E₀ : Type*}
    [NormedAddCommGroup F₀] [NormedAddCommGroup E₀] [Nontrivial F₀] [CompleteSpace E₀] :
    CompleteSpace (StrongStableGraph F₀ E₀) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_pt : ∀ w : F₀, CauchySeq (fun m ↦ u m w) := fun w ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / (‖w‖ + 1)) (by positivity)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := strongStableGraph_dist_apply_le (u m) (u k) w
    have hlt := hN m hm k hk
    have hw_lt : ‖w‖ < ‖w‖ + 1 := lt_add_one _
    calc ‖u m w - u k w‖
        ≤ dist (u m) (u k) * ‖w‖ := hle
      _ ≤ (ε / (‖w‖ + 1)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right hlt.le (norm_nonneg w)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          exact mul_lt_mul_of_pos_left hw_lt hε
  choose g hg using fun w ↦ cauchySeq_tendsto_of_complete (hcauchy_pt w)
  have hg0 : g 0 = 0 := by
    have h0 : Tendsto (fun m : ℕ ↦ u m (0 : F₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m ↦ (strongStableGraph_map_zero (u m)).symm
    exact tendsto_nhds_unique (hg 0) h0
  have hglip : LipschitzWith 1 g := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_
    refine le_of_tendsto_of_tendsto ((hg w₁).dist (hg w₂)) tendsto_const_nhds
      (Eventually.of_forall fun m ↦ ?_)
    have hm := (strongStableGraph_lipschitz (u m)).dist_le_mul w₁ w₂
    simpa using hm
  let φ_lim : StrongStableGraph F₀ E₀ := ⟨g, hg0, hglip⟩
  refine ⟨φ_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hle_dist : dist (u m) φ_lim ≤ ε / 2 := by
    change strongStableGraphDist (u m) φ_lim ≤ ε / 2
    refine ciSup_le fun w ↦ ?_
    have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr w.2
    have hlim_ratio : Tendsto (fun k : ℕ ↦ ‖u m w.1 - u k w.1‖ / ‖w.1‖) atTop
        (𝓝 (‖u m w.1 - g w.1‖ / ‖w.1‖)) :=
      ((tendsto_const_nhds.sub (hg w.1)).norm).div_const ‖w.1‖
    refine le_of_tendsto hlim_ratio ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (div_le_iff₀ hw_pos).mpr
      ((strongStableGraph_dist_apply_le (u m) (u k) w.1).trans
        (mul_le_mul_of_nonneg_right (hN m hm k hk).le hw_pos.le))
  exact hle_dist.trans_lt (half_lt_self hε)

private lemma approximates_zero_on_closedBall_prod {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : E → F}
    (hN : HasStrictFDerivAt N (0 : E →L[ℝ] F) 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ r > 0, LipschitzOnWith η N (closedBall 0 r) := by
  obtain ⟨s, hs_nhds, hs_app⟩ := hN.approximates_deriv_on_nhds (Or.inr hη)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  refine ⟨r₁ / 2, half_pos hr₁, ?_⟩
  have hsub : closedBall (0 : E) (r₁ / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  simpa using (hs_app.mono_set hsub).lipschitzOnWith

/-- **Abstract Local Strong-Stable Graph Theorem** for a real normed space $F_0$ and a real
Banach space $E_0$: if $f : F_0 \times E_0 \to F_0 \times E_0$ satisfies $f(0) = 0$ and
$Df(0) = B_F \times B_E$ with $B_E$ invertible, $\|B_F\| \le \beta$,
$\|B_E^{-1}\| \le \alpha^{-1}$, $0 \le \beta < \alpha$, and $\beta < 1$, then there exist
$\delta > 0$, $\theta \in [0, 1)$, and a $1$-Lipschitz map $\varphi : F_0 \to E_0$ with
$\varphi(0) = 0$ whose graph over $\overline{B}(0, \delta) \subseteq F_0$ is forward $f$-invariant
and converges exponentially to $0$. -/
theorem exists_invariant_strong_stable_graph_of_hasStrictFDerivAt
    {F₀ E₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    {f : F₀ × E₀ → F₀ × E₀} {B_F : F₀ →L[ℝ] F₀} {B_E : E₀ ≃L[ℝ] E₀} {β α : ℝ}
    (hf0 : f 0 = 0)
    (hf_deriv : HasStrictFDerivAt f (B_F.prodMap (B_E : E₀ →L[ℝ] E₀)) 0)
    (hβ0 : 0 ≤ β) (hβα : β < α) (hβ1 : β < 1)
    (hB_F : ‖B_F‖ ≤ β) (hB_E : ‖(B_E.symm : E₀ →L[ℝ] E₀)‖ ≤ α⁻¹) :
    ∃ (δ θ : ℝ) (φ : F₀ → E₀),
      0 < δ ∧ 0 ≤ θ ∧ θ < 1 ∧ φ 0 = 0 ∧ LipschitzWith 1 φ ∧
      ∀ w : F₀, ‖w‖ ≤ δ →
        (∀ m : ℕ, ‖(f^[m] (w, φ w)).1‖ ≤ θ ^ m * ‖w‖ ∧
          (f^[m] (w, φ w)).2 = φ (f^[m] (w, φ w)).1) ∧
        Tendsto (fun m : ℕ ↦ f^[m] (w, φ w)) atTop (𝓝 0) := by
  have hα_pos : 0 < α := hβ0.trans_lt hβα
  rcases subsingleton_or_nontrivial F₀ with hsub | hnt
  · refine ⟨1, 0, fun _ ↦ 0, one_pos, le_rfl, one_pos, rfl,
      (LipschitzWith.const 0).weaken (by norm_num), fun w _ ↦ ?_⟩
    have hw0 : w = 0 := Subsingleton.elim w 0
    subst hw0
    have hiter : ∀ m : ℕ, f^[m] ((0 : F₀), (0 : E₀)) = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => simpa [Function.iterate_succ_apply', ih] using hf0
    refine ⟨fun m ↦ by rw [hiter m]; simp, ?_⟩
    simp [hiter]
  · let ε : ℝ := min ((1 - β) / 4) ((α - β) / 12)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    let η : ℝ≥0 := ⟨ε, hε_pos.le⟩
    let L₀ : F₀ × E₀ →L[ℝ] F₀ × E₀ := B_F.prodMap (B_E : E₀ →L[ℝ] E₀)
    let N : F₀ × E₀ → F₀ × E₀ := fun z ↦ f z - L₀ z
    have hN0 : N 0 = 0 := by simp [N, hf0]
    have hN_deriv : HasStrictFDerivAt N (0 : F₀ × E₀ →L[ℝ] F₀ × E₀) 0 :=
      sub_self L₀ ▸ hf_deriv.sub L₀.hasStrictFDerivAt
    obtain ⟨δ, hδ_pos, hN_lip⟩ :=
      approximates_zero_on_closedBall_prod hN_deriv (show (0 : ℝ≥0) < η from hε_pos)
    let N_cut : F₀ × E₀ →ᵇ F₀ × E₀ := radialCutoffBcf N δ hδ_pos.le hN0 hN_lip
    have hN_cut_0 : N_cut 0 = 0 := radialCutoffBcf_zero N δ hδ_pos.le hN0 hN_lip
    have hN_cut_0' : N_cut ((0 : F₀), (0 : E₀)) = 0 := hN_cut_0
    have hN_cut_lip : LipschitzWith (2 * η) ⇑N_cut :=
      lipschitzWith_radialCutoffBcf N δ hδ_pos.le hN0 hN_lip
    have hN_cut_lip_apply : ∀ z₁ z₂ : F₀ × E₀,
        ‖N_cut z₁ - N_cut z₂‖ ≤ 2 * ε * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      have hd := hN_cut_lip.dist_le_mul z₁ z₂
      rw [dist_eq_norm, dist_eq_norm] at hd
      have hcoe : ((2 * η : ℝ≥0) : ℝ) = 2 * ε := by push_cast [η]; rfl
      rwa [hcoe] at hd
    have hN_cut_fst : ∀ z₁ z₂ : F₀ × E₀,
        ‖(N_cut z₁).1 - (N_cut z₂).1‖ ≤ 2 * ε * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
      (norm_fst_le (N_cut z₁ - N_cut z₂)).trans (hN_cut_lip_apply z₁ z₂)
    have hN_cut_snd : ∀ z₁ z₂ : F₀ × E₀,
        ‖(N_cut z₁).2 - (N_cut z₂).2‖ ≤ 2 * ε * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
      (norm_snd_le (N_cut z₁ - N_cut z₂)).trans (hN_cut_lip_apply z₁ z₂)
    let θ : ℝ := β + 2 * ε
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith [hε_pos.le]
    have hθ_lt : θ < 1 := by
      have hε1 : ε ≤ (1 - β) / 4 := min_le_left _ _
      dsimp [θ]
      linarith
    have h4ε_le : β + 4 * ε ≤ α := by
      have hε2 : ε ≤ (α - β) / 12 := min_le_right _ _
      linarith
    have h6ε_lt : β + 6 * ε < α := by
      have hε2 : ε ≤ (α - β) / 12 := min_le_right _ _
      linarith
    let K_real : ℝ := α⁻¹ * (β + 6 * ε)
    have hK_nn : 0 ≤ K_real := mul_nonneg (inv_nonneg.mpr hα_pos.le) (by linarith [hε_pos.le])
    have hK_lt : K_real < 1 := (inv_mul_lt_iff₀ hα_pos).mpr (h6ε_lt.trans_eq (mul_one α).symm)
    let K_nn : ℝ≥0 := ⟨K_real, hK_nn⟩
    let stepW : StrongStableGraph F₀ E₀ → F₀ → F₀ :=
      fun φ w ↦ B_F w + (N_cut (w, φ w)).1
    have hstepW_0 : ∀ φ : StrongStableGraph F₀ E₀, stepW φ 0 = 0 := fun φ ↦ by
      simp [stepW, strongStableGraph_map_zero, hN_cut_0']
    have hstepW_lip : ∀ (φ : StrongStableGraph F₀ E₀) (w₁ w₂ : F₀),
        ‖stepW φ w₁ - stepW φ w₂‖ ≤ (β + 2 * ε) * ‖w₁ - w₂‖ := fun φ w₁ w₂ ↦ by
      have hprod : ‖((w₁, φ w₁) : F₀ × E₀) - (w₂, φ w₂)‖ ≤ ‖w₁ - w₂‖ := by
        rw [Prod.norm_def]
        exact max_le le_rfl
          (by simpa [dist_eq_norm] using (strongStableGraph_lipschitz φ).dist_le_mul w₁ w₂)
      have hrew : stepW φ w₁ - stepW φ w₂ =
          B_F (w₁ - w₂) + ((N_cut (w₁, φ w₁)).1 - (N_cut (w₂, φ w₂)).1) := by
        dsimp [stepW]
        rw [map_sub]
        abel
      rw [hrew]
      calc ‖B_F (w₁ - w₂) + ((N_cut (w₁, φ w₁)).1 - (N_cut (w₂, φ w₂)).1)‖
          ≤ ‖B_F (w₁ - w₂)‖ + ‖(N_cut (w₁, φ w₁)).1 - (N_cut (w₂, φ w₂)).1‖ := norm_add_le _ _
        _ ≤ β * ‖w₁ - w₂‖ + 2 * ε * ‖((w₁, φ w₁) : F₀ × E₀) - (w₂, φ w₂)‖ :=
            add_le_add ((B_F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB_F (norm_nonneg _)))
              (hN_cut_fst _ _)
        _ ≤ β * ‖w₁ - w₂‖ + 2 * ε * ‖w₁ - w₂‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod (by positivity))
        _ = (β + 2 * ε) * ‖w₁ - w₂‖ := by ring
    let Tfun : StrongStableGraph F₀ E₀ → F₀ → E₀ :=
      fun φ w ↦ B_E.symm (φ (stepW φ w) - (N_cut (w, φ w)).2)
    let T : StrongStableGraph F₀ E₀ → StrongStableGraph F₀ E₀ := fun φ ↦
      { toFun := Tfun φ
        map_zero' := by simp [Tfun, hstepW_0, strongStableGraph_map_zero, hN_cut_0']
        lipschitz' := lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ by
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
          have hprod : ‖((w₁, φ w₁) : F₀ × E₀) - (w₂, φ w₂)‖ ≤ ‖w₁ - w₂‖ := by
            rw [Prod.norm_def]
            exact max_le le_rfl
              (by simpa [dist_eq_norm] using (strongStableGraph_lipschitz φ).dist_le_mul w₁ w₂)
          have hφ_step : ‖φ (stepW φ w₁) - φ (stepW φ w₂)‖ ≤ (β + 2 * ε) * ‖w₁ - w₂‖ := by
            have h1 : ‖φ (stepW φ w₁) - φ (stepW φ w₂)‖ ≤ ‖stepW φ w₁ - stepW φ w₂‖ := by
              simpa [dist_eq_norm] using
                (strongStableGraph_lipschitz φ).dist_le_mul (stepW φ w₁) (stepW φ w₂)
            exact h1.trans (hstepW_lip φ w₁ w₂)
          have hN2 : ‖(N_cut (w₁, φ w₁)).2 - (N_cut (w₂, φ w₂)).2‖ ≤ 2 * ε * ‖w₁ - w₂‖ :=
            (hN_cut_snd _ _).trans (mul_le_mul_of_nonneg_left hprod (by positivity))
          have harg : ‖(φ (stepW φ w₁) - (N_cut (w₁, φ w₁)).2) -
              (φ (stepW φ w₂) - (N_cut (w₂, φ w₂)).2)‖ ≤ (β + 4 * ε) * ‖w₁ - w₂‖ := by
            have hrew : (φ (stepW φ w₁) - (N_cut (w₁, φ w₁)).2) -
                (φ (stepW φ w₂) - (N_cut (w₂, φ w₂)).2) =
                (φ (stepW φ w₁) - φ (stepW φ w₂)) -
                  ((N_cut (w₁, φ w₁)).2 - (N_cut (w₂, φ w₂)).2) := by abel
            rw [hrew]
            exact (norm_sub_le _ _).trans (by linarith)
          calc ‖Tfun φ w₁ - Tfun φ w₂‖
              = ‖(B_E.symm : E₀ →L[ℝ] E₀) ((φ (stepW φ w₁) - (N_cut (w₁, φ w₁)).2) -
                  (φ (stepW φ w₂) - (N_cut (w₂, φ w₂)).2))‖ := by
                dsimp [Tfun]; rw [← map_sub]
            _ ≤ α⁻¹ * ((β + 4 * ε) * ‖w₁ - w₂‖) :=
                ((B_E.symm : E₀ →L[ℝ] E₀).le_opNorm _).trans
                  (mul_le_mul hB_E harg (norm_nonneg _) (inv_nonneg.mpr hα_pos.le))
            _ = (α⁻¹ * (β + 4 * ε)) * ‖w₁ - w₂‖ := by ring
            _ ≤ 1 * ‖w₁ - w₂‖ :=
                mul_le_mul_of_nonneg_right
                  ((inv_mul_le_iff₀ hα_pos).mpr (h4ε_le.trans_eq (mul_one α).symm)) (norm_nonneg _)
            _ = ‖w₁ - w₂‖ := one_mul _ }
    have hT_con : ContractingWith K_nn T := by
      refine ⟨hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_⟩
      change strongStableGraphDist (T φ₁) (T φ₂) ≤ K_real * dist φ₁ φ₂
      refine ciSup_le fun w ↦ ?_
      have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr w.2
      refine (div_le_iff₀ hw_pos).mpr ?_
      have hdiff_prod : ‖((w.1, φ₁ w.1) : F₀ × E₀) - (w.1, φ₂ w.1)‖ ≤ dist φ₁ φ₂ * ‖w.1‖ := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
        exact max_le (mul_nonneg dist_nonneg hw_pos.le)
          (strongStableGraph_dist_apply_le φ₁ φ₂ w.1)
      have hW_norm : ‖stepW φ₁ w.1‖ ≤ (β + 2 * ε) * ‖w.1‖ := by
        simpa [hstepW_0 φ₁] using hstepW_lip φ₁ w.1 0
      have hW_diff : ‖stepW φ₁ w.1 - stepW φ₂ w.1‖ ≤ 2 * ε * (dist φ₁ φ₂ * ‖w.1‖) := by
        have hrew : stepW φ₁ w.1 - stepW φ₂ w.1 =
            (N_cut (w.1, φ₁ w.1)).1 - (N_cut (w.1, φ₂ w.1)).1 := by
          dsimp [stepW]; abel
        rw [hrew]
        exact (hN_cut_fst _ _).trans (mul_le_mul_of_nonneg_left hdiff_prod (by positivity))
      have hterm1 : ‖φ₁ (stepW φ₁ w.1) - φ₂ (stepW φ₁ w.1)‖ ≤
          dist φ₁ φ₂ * ((β + 2 * ε) * ‖w.1‖) :=
        (strongStableGraph_dist_apply_le φ₁ φ₂ (stepW φ₁ w.1)).trans
          (mul_le_mul_of_nonneg_left hW_norm dist_nonneg)
      have hterm2 : ‖φ₂ (stepW φ₁ w.1) - φ₂ (stepW φ₂ w.1)‖ ≤
          2 * ε * (dist φ₁ φ₂ * ‖w.1‖) := by
        have h1 : ‖φ₂ (stepW φ₁ w.1) - φ₂ (stepW φ₂ w.1)‖ ≤ ‖stepW φ₁ w.1 - stepW φ₂ w.1‖ := by
          simpa [dist_eq_norm] using
            (strongStableGraph_lipschitz φ₂).dist_le_mul (stepW φ₁ w.1) (stepW φ₂ w.1)
        exact h1.trans hW_diff
      have hterm3 : ‖(N_cut (w.1, φ₁ w.1)).2 - (N_cut (w.1, φ₂ w.1)).2‖ ≤
          2 * ε * (dist φ₁ φ₂ * ‖w.1‖) :=
        (hN_cut_snd _ _).trans (mul_le_mul_of_nonneg_left hdiff_prod (by positivity))
      have hrew_arg : (φ₁ (stepW φ₁ w.1) - (N_cut (w.1, φ₁ w.1)).2) -
          (φ₂ (stepW φ₂ w.1) - (N_cut (w.1, φ₂ w.1)).2) =
          (φ₁ (stepW φ₁ w.1) - φ₂ (stepW φ₁ w.1)) +
            (φ₂ (stepW φ₁ w.1) - φ₂ (stepW φ₂ w.1)) -
            ((N_cut (w.1, φ₁ w.1)).2 - (N_cut (w.1, φ₂ w.1)).2) := by abel
      have harg_le : ‖(φ₁ (stepW φ₁ w.1) - (N_cut (w.1, φ₁ w.1)).2) -
          (φ₂ (stepW φ₂ w.1) - (N_cut (w.1, φ₂ w.1)).2)‖ ≤
          (β + 6 * ε) * (dist φ₁ φ₂ * ‖w.1‖) := by
        rw [hrew_arg]
        calc ‖(φ₁ (stepW φ₁ w.1) - φ₂ (stepW φ₁ w.1)) +
              (φ₂ (stepW φ₁ w.1) - φ₂ (stepW φ₂ w.1)) -
              ((N_cut (w.1, φ₁ w.1)).2 - (N_cut (w.1, φ₂ w.1)).2)‖
            ≤ ‖(φ₁ (stepW φ₁ w.1) - φ₂ (stepW φ₁ w.1)) +
                (φ₂ (stepW φ₁ w.1) - φ₂ (stepW φ₂ w.1))‖ +
                ‖(N_cut (w.1, φ₁ w.1)).2 - (N_cut (w.1, φ₂ w.1)).2‖ := norm_sub_le _ _
          _ ≤ (‖φ₁ (stepW φ₁ w.1) - φ₂ (stepW φ₁ w.1)‖ +
                ‖φ₂ (stepW φ₁ w.1) - φ₂ (stepW φ₂ w.1)‖) +
                ‖(N_cut (w.1, φ₁ w.1)).2 - (N_cut (w.1, φ₂ w.1)).2‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ dist φ₁ φ₂ * ((β + 2 * ε) * ‖w.1‖) +
                2 * ε * (dist φ₁ φ₂ * ‖w.1‖) + 2 * ε * (dist φ₁ φ₂ * ‖w.1‖) := by linarith
          _ = (β + 6 * ε) * (dist φ₁ φ₂ * ‖w.1‖) := by ring
      calc ‖T φ₁ w.1 - T φ₂ w.1‖
          = ‖(B_E.symm : E₀ →L[ℝ] E₀) ((φ₁ (stepW φ₁ w.1) - (N_cut (w.1, φ₁ w.1)).2) -
              (φ₂ (stepW φ₂ w.1) - (N_cut (w.1, φ₂ w.1)).2))‖ := by
            change ‖Tfun φ₁ w.1 - Tfun φ₂ w.1‖ = _
            dsimp [Tfun]
            rw [← map_sub]
        _ ≤ α⁻¹ * ((β + 6 * ε) * (dist φ₁ φ₂ * ‖w.1‖)) :=
            ((B_E.symm : E₀ →L[ℝ] E₀).le_opNorm _).trans
              (mul_le_mul hB_E harg_le (norm_nonneg _) (inv_nonneg.mpr hα_pos.le))
        _ = (K_real * dist φ₁ φ₂) * ‖w.1‖ := by dsimp [K_real]; ring
    let φ : StrongStableGraph F₀ E₀ := hT_con.fixedPoint T
    have hφ_fixed : T φ = φ := hT_con.fixedPoint_isFixedPt
    have hstep_f : ∀ w' : F₀, ‖w'‖ ≤ δ →
        f (w', φ w') = (stepW φ w', φ (stepW φ w')) := fun w' hw' ↦ by
      have hprod_norm : ‖((w', φ w') : F₀ × E₀)‖ ≤ δ := by
        rw [Prod.norm_def]
        exact max_le hw' ((strongStableGraph_norm_apply_le φ w').trans hw')
      have hcut_eq : N_cut (w', φ w') = N (w', φ w') :=
        radialCutoffBcf_eq_self N δ hδ_pos.le hN0 hN_lip hprod_norm
      have hBE_eq : B_E (φ w') + (N_cut (w', φ w')).2 = φ (stepW φ w') := by
        have hpt := congrArg (fun ψ : StrongStableGraph F₀ E₀ ↦ ψ w') hφ_fixed
        change B_E.symm (φ (stepW φ w') - (N_cut (w', φ w')).2) = φ w' at hpt
        have happ := congrArg B_E hpt
        rw [B_E.apply_symm_apply] at happ
        exact (eq_add_of_sub_eq happ).symm
      ext
      · have h1 := congrArg Prod.fst hcut_eq
        dsimp [N, L₀] at h1
        dsimp [stepW]
        rw [h1, add_comm, sub_add_cancel]
      · have h2 := congrArg Prod.snd hcut_eq
        dsimp [N, L₀] at h2
        rw [← hBE_eq, h2, add_comm, sub_add_cancel]
    refine ⟨δ, θ, φ, hδ_pos, hθ_nn, hθ_lt, strongStableGraph_map_zero φ,
      strongStableGraph_lipschitz φ, fun w hw ↦ ?_⟩
    have hinv : ∀ m : ℕ, ‖(f^[m] (w, φ w)).1‖ ≤ θ ^ m * ‖w‖ ∧
        (f^[m] (w, φ w)).2 = φ (f^[m] (w, φ w)).1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨hwm, hvm⟩ := ih
        have hwm_δ : ‖(f^[m] (w, φ w)).1‖ ≤ δ := by
          have hpow1 : θ ^ m ≤ 1 := pow_le_one₀ hθ_nn hθ_lt.le
          calc ‖(f^[m] (w, φ w)).1‖
              ≤ θ ^ m * ‖w‖ := hwm
            _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hpow1 (norm_nonneg w)
            _ = ‖w‖ := one_mul _
            _ ≤ δ := hw
        have hz_eq : f^[m] (w, φ w) = ((f^[m] (w, φ w)).1, φ (f^[m] (w, φ w)).1) :=
          Prod.ext rfl hvm
        rw [Function.iterate_succ_apply', hz_eq, hstep_f _ hwm_δ]
        refine ⟨?_, rfl⟩
        have hstep_le : ‖stepW φ (f^[m] (w, φ w)).1‖ ≤ θ * ‖(f^[m] (w, φ w)).1‖ := by
          simpa [hstepW_0 φ, θ] using hstepW_lip φ (f^[m] (w, φ w)).1 0
        calc ‖stepW φ (f^[m] (w, φ w)).1‖
            ≤ θ * ‖(f^[m] (w, φ w)).1‖ := hstep_le
          _ ≤ θ * (θ ^ m * ‖w‖) := mul_le_mul_of_nonneg_left hwm hθ_nn
          _ = θ ^ (m + 1) * ‖w‖ := by rw [pow_succ']; ring
    refine ⟨hinv, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).mul_const ‖w‖)
    obtain ⟨hwm, hvm⟩ := hinv m
    rw [Prod.norm_def]
    exact max_le hwm (by rw [hvm]; exact (strongStableGraph_norm_apply_le φ _).trans hwm)

end AbstractStrongStableGraph

section FlowHelpers

private lemma differentiable_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) : Differentiable ℝ (Φ t) :=
  (hΦ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable one_ne_zero

private lemma continuous_fderiv_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) :
    Continuous (fun x : E ↦ fderiv ℝ (Φ t) x) :=
  (hΦ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).continuous_fderiv one_ne_zero

private noncomputable def orbitVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : Flow ℝ E) (y : E) : E :=
  fderiv ℝ (uncurry Φ) (0, y) (1, 0)

private lemma hasDerivAt_flow_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (y : E) :
    HasDerivAt (fun s : ℝ ↦ Φ s y) (orbitVelocity Φ y) 0 := by
  have hf : HasFDerivAt (uncurry Φ) (fderiv ℝ (uncurry Φ) (0, y)) (0, y) :=
    (hΦ.differentiable one_ne_zero (0, y)).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : E)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
  simpa [orbitVelocity, Function.comp_def] using hf.comp_hasDerivAt 0 hg

private lemma hasDerivAt_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (z₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Φ s z₀) (orbitVelocity Φ (Φ t z₀)) t := by
  have h0 : HasDerivAt (fun u : ℝ ↦ Φ u (Φ t z₀)) (orbitVelocity Φ (Φ t z₀)) 0 :=
    hasDerivAt_flow_at_zero hΦ (Φ t z₀)
  have hcomp := h0.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  simp only [id_eq, one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← Φ.map_add, sub_add_cancel]

private lemma orbitVelocity_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) (z₀ : E) :
    orbitVelocity Φ (Φ t z₀) = fderiv ℝ (Φ t) z₀ (orbitVelocity Φ z₀) :=
  (Flow.fderiv_apply_of_hasDerivAt (hasDerivAt_flow_at_zero hΦ z₀)
    (hasDerivAt_flow_at_zero hΦ (Φ t z₀)) (differentiable_flow_apply hΦ t z₀)).symm

private lemma isStationaryPt_of_orbitVelocity_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) {z₀ : E}
    (hv : orbitVelocity Φ z₀ = 0) : Φ.IsStationaryPt z₀ := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ Φ s z₀) :=
    fun t ↦ (hasDerivAt_flow_apply hΦ z₀ t).differentiableAt
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ Φ s z₀) t = 0 := fun t ↦ by
    rw [(hasDerivAt_flow_apply hΦ z₀ t).deriv, orbitVelocity_flow_apply hΦ t z₀, hv, map_zero]
  intro t
  rw [is_const_of_deriv_eq_zero hdiff hderiv t 0, Φ.map_zero_apply]

private lemma mem_toEuclidean_iff_starProjectionMap {r N : ℕ}
    (V : TauCeti.finiteGrassmannian ℝ r N) (u : EuclideanSpace ℝ (Fin N)) :
    u ∈ V.toEuclidean ↔ TauCeti.finiteGrassmannian.starProjectionMap V u = u := by
  rw [← TauCeti.finiteGrassmannian.range_starProjectionMap V, LinearMap.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨u, h⟩⟩
  change TauCeti.finiteGrassmannian.starProjectionMap V w = u at hw
  have hidem := TauCeti.finiteGrassmannian.isIdempotentElem_starProjectionMap V
  have hmul : TauCeti.finiteGrassmannian.starProjectionMap V
      (TauCeti.finiteGrassmannian.starProjectionMap V w) =
      TauCeti.finiteGrassmannian.starProjectionMap V w :=
    congrArg (fun T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ T w) hidem
  rw [← hw, hmul]

private lemma exists_unit_mem_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} (hW : 1 ≤ Module.finrank ℝ W) :
    ((W : Set E) ∩ Metric.sphere 0 1).Nonempty := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (M := W) (by omega)
  obtain ⟨w, hw0⟩ := exists_ne (0 : W)
  have hn : 0 < ‖(w : E)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hw0)
  refine ⟨‖(w : E)‖⁻¹ • (w : E), W.smul_mem _ w.2, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne']

end FlowHelpers

namespace KExpSeparation

section KExpSeparationStrongStable

private lemma exists_nhds_subspaceInfNorm_ge {k n : ℕ} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (p : K) {T b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < subspaceInfNorm (fderiv ℝ (Φ T) p.1) (S.domBundle p).toEuclidean) :
    ∃ V : Set K, IsOpen V ∧ p ∈ V ∧ ∀ z ∈ V,
      b ≤ subspaceInfNorm (fderiv ℝ (Φ T) z.1) (S.domBundle z).toEuclidean := by
  set a : ℝ := (b + subspaceInfNorm (fderiv ℝ (Φ T) p.1) (S.domBundle p).toEuclidean) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha_lt : a < subspaceInfNorm (fderiv ℝ (Φ T) p.1) (S.domBundle p).toEuclidean := by
    dsimp [a]; linarith
  let Pproj : K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun z ↦ TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)
  let Lmap : K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun z ↦ fderiv ℝ (Φ T) z.1
  have hP_cont : Continuous Pproj :=
    TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp S.continuous_domBundle
  have hL_cont : Continuous Lmap :=
    (continuous_fderiv_flow_apply hΦ T).comp continuous_subtype_val
  let g : K → ℝ := fun z ↦
    a * (1 - ‖Pproj z - Pproj p‖) - ‖Lmap z - Lmap p‖ - ‖Lmap p‖ * ‖Pproj z - Pproj p‖
  have hg_cont : Continuous g :=
    ((continuous_const.mul (continuous_const.sub (hP_cont.sub continuous_const).norm)).sub
      (hL_cont.sub continuous_const).norm).sub
      (continuous_const.mul (hP_cont.sub continuous_const).norm)
  refine ⟨{z : K | b < g z}, isOpen_lt continuous_const hg_cont, ?_, fun z hz ↦ ?_⟩
  · change b < g p
    have hgp : g p = a := by simp [g]
    dsimp [a] at hgp
    linarith
  · rw [subspaceInfNorm_def]
    have hfin : 1 ≤ Module.finrank ℝ (S.domBundle z).toEuclidean := by
      rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact S.rank_pos
    refine le_csInf ((exists_unit_mem_submodule hfin).image _) fun _ hy ↦ ?_
    rcases hy with ⟨v, ⟨hvE, hvS⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hvS
    have hPv : Pproj z v = v := (mem_toEuclidean_iff_starProjectionMap (S.domBundle z) v).mp hvE
    have hPw_mem : Pproj p v ∈ (S.domBundle p).toEuclidean := by
      rw [← TauCeti.finiteGrassmannian.range_starProjectionMap (S.domBundle p)]
      exact LinearMap.mem_range_self _ _
    have hdiffP : ‖(Pproj z - Pproj p) v‖ ≤ ‖Pproj z - Pproj p‖ := by
      simpa [hvS] using (Pproj z - Pproj p).le_opNorm v
    have hPw_norm : 1 - ‖Pproj z - Pproj p‖ ≤ ‖Pproj p v‖ := by
      have htri : ‖v‖ ≤ ‖Pproj p v‖ + ‖(Pproj z - Pproj p) v‖ := by
        calc ‖v‖ = ‖Pproj p v + (Pproj z v - Pproj p v)‖ := by rw [hPv, add_sub_cancel]
          _ ≤ ‖Pproj p v‖ + ‖(Pproj z - Pproj p) v‖ := norm_add_le _ _
      linarith [hvS]
    have hLwPw : a * (1 - ‖Pproj z - Pproj p‖) ≤ ‖Lmap p (Pproj p v)‖ :=
      (mul_le_mul_of_nonneg_left hPw_norm ha_pos.le).trans <|
        (mul_le_mul_of_nonneg_right ha_lt.le (norm_nonneg _)).trans
          (subspaceInfNorm_mul_norm_le _ hPw_mem)
    have herr : ‖Lmap p (Pproj p v) - Lmap z v‖ ≤
        ‖Lmap z - Lmap p‖ + ‖Lmap p‖ * ‖Pproj z - Pproj p‖ := by
      have hrew : Lmap p (Pproj p v) - Lmap z v =
          -((Lmap z - Lmap p) v + Lmap p ((Pproj z - Pproj p) v)) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, map_sub, hPv]; abel
      rw [hrew, norm_neg]
      exact (norm_add_le _ _).trans (add_le_add
        (by simpa [hvS] using (Lmap z - Lmap p).le_opNorm v)
        (((Lmap p).le_opNorm _).trans (mul_le_mul_of_nonneg_left hdiffP (norm_nonneg _))))
    have htri3 : ‖Lmap p (Pproj p v)‖ ≤ ‖Lmap z v‖ + ‖Lmap p (Pproj p v) - Lmap z v‖ := by
      calc ‖Lmap p (Pproj p v)‖ = ‖Lmap z v + (Lmap p (Pproj p v) - Lmap z v)‖ := by abel_nf
        _ ≤ ‖Lmap z v‖ + ‖Lmap p (Pproj p v) - Lmap z v‖ := norm_add_le _ _
    exact hz.le.trans (by dsimp only [g] at *; linarith)

/-- **Local strong-stable graph at a stationary point** $p \in K$ with non-positive
$k$-Lyapunov exponent $\lambda_{k, p} \le 0$: there exist $\delta > 0$ and a $1$-Lipschitz map
$\varphi : F_p \to E_p$ with $\varphi(0) = 0$ such that every point $p + w + \varphi(w)$ with
$\|w\| \le \delta$ converges forward in time to $p$. -/
theorem exists_local_strong_stable_graph_of_isStationaryPt
    {k n : ℕ} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (S : KExpSeparation k n Φ K) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hK_inv : IsInvariant Φ K) {p : K} (hp_stat : Φ.IsStationaryPt p.1)
    (hp_nonpos : S.kLyapunovExp p ≤ 0) :
    ∃ (δ : ℝ) (φ : (S.compBundle p).toEuclidean → (S.domBundle p).toEuclidean),
      0 < δ ∧ φ 0 = 0 ∧ LipschitzWith 1 φ ∧
      ∀ w : (S.compBundle p).toEuclidean, ‖w‖ ≤ δ →
        Tendsto (fun t : ℝ ↦ Φ t (p.1 + w.1 + (φ w).1)) atTop (𝓝 p.1) := by
  let F_p := (S.compBundle p).toEuclidean
  let E_p := (S.domBundle p).toEuclidean
  let Q_comp : EuclideanSpace ℝ (Fin n) →L[ℝ] F_p :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - S.projDom p).codRestrict
      F_p (S.sub_projDom_mem_compBundle p)
  let Q_dom : EuclideanSpace ℝ (Fin n) →L[ℝ] E_p :=
    (S.projDom p).codRestrict E_p (S.projDom_mem_domBundle p)
  let P_sum : F_p × E_p →L[ℝ] EuclideanSpace ℝ (Fin n) := F_p.subtypeL.coprod E_p.subtypeL
  let Q_split : EuclideanSpace ℝ (Fin n) →L[ℝ] F_p × E_p := Q_comp.prod Q_dom
  have hPQ : LeftInverse Q_split P_sum := fun ⟨w, v⟩ ↦ by
    have hproj : S.projDom p (w.1 + v.1) = v.1 := by
      rw [map_add, S.projDom_eq_zero p w.2, S.projDom_eq_self p v.2, zero_add]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (w.1 + v.1) - S.projDom p (w.1 + v.1) = w.1
      rw [hproj, add_sub_cancel_right]
    · change S.projDom p (w.1 + v.1) = v.1
      exact hproj
  have hQP : RightInverse Q_split P_sum := fun u ↦ by
    change (u - S.projDom p u) + S.projDom p u = u
    exact sub_add_cancel u _
  let e : (F_p × E_p) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.equivOfInverse P_sum Q_split hPQ hQP
  have he_apply : ∀ w : F_p, ∀ v : E_p, e (w, v) = w.1 + v.1 := fun _ _ ↦ rfl
  let r : ℝ := Real.log S.rate
  have hr_neg : r < 0 := Real.log_neg S.rate_pos S.rate_lt_one
  have hr2_pos : 0 < -r / 2 := by linarith
  have htend1 : Tendsto (fun t : ℝ ↦ S.constM * Real.exp (r * t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr_neg))
  have htend2 : Tendsto (fun t : ℝ ↦ S.constM * Real.exp ((r / 2) * t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
  have hp_reg : S.IsKLyapunovRegular p := S.isKLyapunovRegular_of_isStationaryPt hΦ hK_inv hp_stat
  have hev_rate1 : ∀ᶠ t : ℝ in atTop, S.constM * Real.exp (r * t) < 1 :=
    htend1.eventually (gt_mem_nhds one_pos)
  have hev_rate2 : ∀ᶠ t : ℝ in atTop, S.constM * Real.exp ((r / 2) * t) < 1 :=
    htend2.eventually (gt_mem_nhds one_pos)
  have hev_lyap : ∀ᶠ t : ℝ in atTop,
      Real.log (subspaceInfNorm (fderiv ℝ (Φ t) p.1) E_p) / t < -r / 2 :=
    hp_reg.eventually (gt_mem_nhds (by linarith : S.kLyapunovExp p < -r / 2))
  obtain ⟨T, hT_pos, hT_r1, hT_r2, hT_lyap⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (hev_rate1.and (hev_rate2.and hev_lyap))).exists
  have hp_eq : ∀ t : ℝ, (⟨Φ t p.1, hK_inv t p.2⟩ : K) = p := fun t ↦ Subtype.ext (hp_stat t)
  have hmapF : ∀ w ∈ F_p, fderiv ℝ (Φ T) p.1 w ∈ F_p := fun w hw ↦ by
    have hm := S.map_compBundle_le p hT_pos (hK_inv T p.2) (Submodule.mem_map_of_mem hw)
    rwa [hp_eq T] at hm
  have hmapE : ∀ t : ℝ, ∀ v ∈ E_p, fderiv ℝ (Φ t) p.1 v ∈ E_p := fun t v hv ↦ by
    have hm := S.map_domBundle_all hΦ hK_inv p t
    rw [hp_eq t] at hm
    dsimp only [E_p] at *
    rw [← hm]
    exact Submodule.mem_map_of_mem hv
  let B_F : F_p →L[ℝ] F_p :=
    ((fderiv ℝ (Φ T) p.1).comp F_p.subtypeL).codRestrict F_p fun w ↦ hmapF w.1 w.2
  let BE_fwd : E_p →L[ℝ] E_p :=
    ((fderiv ℝ (Φ T) p.1).comp E_p.subtypeL).codRestrict E_p fun v ↦ hmapE T v.1 v.2
  let BE_bwd : E_p →L[ℝ] E_p :=
    ((fderiv ℝ (Φ (-T)) p.1).comp E_p.subtypeL).codRestrict E_p fun v ↦ hmapE (-T) v.1 v.2
  have hBE_left : LeftInverse BE_bwd BE_fwd := fun v ↦ Subtype.ext <| by
    have hc := Flow.fderiv_neg_comp (differentiable_flow_apply hΦ (-T) (Φ T p.1))
      (differentiable_flow_apply hΦ T p.1)
    rw [hp_stat T] at hc
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L v.1) hc
  have hBE_right : RightInverse BE_bwd BE_fwd := fun v ↦ Subtype.ext <| by
    have hc := Flow.fderiv_comp_neg (differentiable_flow_apply hΦ (-T) (Φ T p.1))
      (differentiable_flow_apply hΦ T p.1)
    rw [hp_stat T] at hc
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L v.1) hc
  let B_E : E_p ≃L[ℝ] E_p := ContinuousLinearEquiv.equivOfInverse BE_fwd BE_bwd hBE_left hBE_right
  let α : ℝ := subspaceInfNorm (fderiv ℝ (Φ T) p.1) E_p
  let β : ℝ := S.constM * S.rate ^ T * α
  have hα_pos : 0 < α := S.subspaceInfNorm_pos hΦ p T
  have hSrateT : S.rate ^ T = Real.exp (r * T) := Real.rpow_def_of_pos S.rate_pos T
  have hα_lt : α < Real.exp ((-r / 2) * T) :=
    (Real.log_lt_iff_lt_exp hα_pos).mp ((div_lt_iff₀ hT_pos).mp hT_lyap)
  have hβ0 : 0 ≤ β := by
    have hM := S.constM_pos.le
    have hr := (Real.rpow_pos_of_pos S.rate_pos T).le
    exact mul_nonneg (mul_nonneg hM hr) hα_pos.le
  have hβα : β < α := by
    have hr1 : S.constM * S.rate ^ T < 1 := by simpa [hSrateT] using hT_r1
    simpa [β] using mul_lt_of_lt_one_left hα_pos hr1
  have hβ1 : β < 1 := by
    calc β = S.constM * Real.exp (r * T) * α := by simp [β, hSrateT]
      _ ≤ S.constM * Real.exp (r * T) * Real.exp ((-r / 2) * T) :=
          mul_le_mul_of_nonneg_left hα_lt.le
            (mul_nonneg S.constM_pos.le (Real.exp_pos _).le)
      _ = S.constM * Real.exp ((r / 2) * T) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ < 1 := hT_r2
  have hB_F : ‖B_F‖ ≤ β := ContinuousLinearMap.opNorm_le_bound _ hβ0 fun w ↦ by
    change ‖fderiv ℝ (Φ T) p.1 w.1‖ ≤ β * ‖w.1‖
    have hle := S.norm_fderiv_comp_le_mul_subspaceInfNorm p w.2 hT_pos.le
    dsimp only [β, α]
    exact hle.trans_eq (by ring)
  have hB_E : ‖(B_E.symm : E_p →L[ℝ] E_p)‖ ≤ α⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα_pos.le) fun u ↦ by
      let v : E_p := B_E.symm u
      have hv_eq : fderiv ℝ (Φ T) p.1 v.1 = u.1 := congrArg Subtype.val (B_E.apply_symm_apply u)
      have hmul : α * ‖v.1‖ ≤ ‖u.1‖ := by
        simpa [hv_eq] using subspaceInfNorm_mul_norm_le (fderiv ℝ (Φ T) p.1) v.2
      exact (le_inv_mul_iff₀ hα_pos).mpr hmul
  let f : F_p × E_p → F_p × E_p := fun z ↦ e.symm (Φ T (p.1 + e z) - p.1)
  have hf0 : f 0 = 0 := by simp [f, hp_stat T]
  have hf_deriv : HasStrictFDerivAt f (B_F.prodMap (B_E : E_p →L[ℝ] E_p)) 0 := by
    have hg1 : HasStrictFDerivAt (fun z : F_p × E_p ↦ p.1 + e z)
        (e : F_p × E_p →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 :=
      (e : F_p × E_p →L[ℝ] EuclideanSpace ℝ (Fin n)).hasStrictFDerivAt.const_add p.1
    have hΦT : ContDiff ℝ 1 (Φ T) := hΦ.comp (contDiff_const.prodMk contDiff_id)
    have hΦT_deriv : HasStrictFDerivAt (Φ T) (fderiv ℝ (Φ T) p.1) (p.1 + e 0) := by
      simpa using hΦT.hasStrictFDerivAt (x := p.1) one_ne_zero
    have hf2 : HasStrictFDerivAt (fun z : F_p × E_p ↦ Φ T (p.1 + e z) - p.1)
        ((fderiv ℝ (Φ T) p.1).comp (e : F_p × E_p →L[ℝ] EuclideanSpace ℝ (Fin n))) 0 :=
      (hΦT_deriv.comp 0 hg1).sub_const p.1
    have hf3 : HasStrictFDerivAt f
        ((e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] F_p × E_p).comp
          ((fderiv ℝ (Φ T) p.1).comp (e : F_p × E_p →L[ℝ] EuclideanSpace ℝ (Fin n)))) 0 :=
      (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] F_p × E_p).hasStrictFDerivAt.comp 0 hf2
    have hL_eq : (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] F_p × E_p).comp
        ((fderiv ℝ (Φ T) p.1).comp (e : F_p × E_p →L[ℝ] EuclideanSpace ℝ (Fin n))) =
        B_F.prodMap (B_E : E_p →L[ℝ] E_p) := by
      apply ContinuousLinearMap.ext
      rintro ⟨w, v⟩
      have heq : fderiv ℝ (Φ T) p.1 (w.1 + v.1) = e (B_F w, B_E v) := by
        rw [map_add, he_apply]; rfl
      change e.symm (fderiv ℝ (Φ T) p.1 (w.1 + v.1)) = (B_F w, B_E v)
      rw [heq, e.symm_apply_apply]
    rwa [hL_eq] at hf3
  obtain ⟨δ, _, φ, hδ_pos, _, _, hφ0, hφ_lip, hφ_dyn⟩ :=
    exists_invariant_strong_stable_graph_of_hasStrictFDerivAt hf0 hf_deriv hβ0 hβα hβ1 hB_F hB_E
  refine ⟨δ, φ, hδ_pos, hφ0, hφ_lip, fun w hw ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := p.1 + w.1 + (φ w).1
  have hiter : ∀ m : ℕ, p.1 + e (f^[m] (w, φ w)) = Φ ((m : ℝ) * T) y := fun m ↦ by
    induction m with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, Φ.map_zero_apply, y]
      rw [he_apply, add_assoc]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [f]
      rw [e.apply_symm_apply, add_sub_cancel, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm ((m : ℝ) * T) T, Φ.map_add]
  have htend_nat : Tendsto (fun m : ℕ ↦ Φ ((m : ℝ) * T) y) atTop (𝓝 p.1) := by
    have ht0 : Tendsto (fun m : ℕ ↦ p.1 + e (f^[m] (w, φ w))) atTop (𝓝 (p.1 + e 0)) :=
      tendsto_const_nhds.add (e.continuous.continuousAt.tendsto.comp (hφ_dyn w hw).2)
    simpa [hiter] using ht0
  refine tendsto_nhds.mpr fun U hU_open hpU ↦ ?_
  have hn_open : IsOpen ((uncurry Φ) ⁻¹' U) := hU_open.preimage hΦ.continuous
  have hn_sub : Icc (0 : ℝ) T ×ˢ ({p.1} : Set (EuclideanSpace ℝ (Fin n))) ⊆ (uncurry Φ) ⁻¹' U :=
    by
    rintro ⟨s, q⟩ ⟨_, hq⟩
    rw [mem_singleton_iff] at hq
    subst hq
    simpa [hp_stat s] using hpU
  obtain ⟨u, v, _, hv_open, hu_sub, hv_sub, huv_sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hn_open hn_sub
  have hpv : p.1 ∈ v := hv_sub (mem_singleton _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_nat.eventually (hv_open.mem_nhds hpv))
  refine eventually_atTop.mpr ⟨(M : ℝ) * T, fun t ht ↦ ?_⟩
  let m : ℕ := ⌊t / T⌋₊
  have hm_ge : M ≤ m := Nat.le_floor ((le_div_iff₀ hT_pos).mpr ht)
  have ht_nn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg M) hT_pos.le).trans ht
  have hs_mem : t - (m : ℝ) * T ∈ Icc (0 : ℝ) T := by
    have hm1 := (le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg ht_nn hT_pos.le))
    have hm2 := ((div_lt_iff₀ hT_pos).mp (Nat.lt_floor_add_one (t / T))).le
    exact ⟨by linarith, by linarith⟩
  have hmem_prod : (t - (m : ℝ) * T, Φ ((m : ℝ) * T) y) ∈ u ×ˢ v :=
    ⟨hu_sub hs_mem, hM m hm_ge⟩
  have hmem_U : Φ (t - (m : ℝ) * T) (Φ ((m : ℝ) * T) y) ∈ U := huv_sub hmem_prod
  simpa [← Φ.map_add, sub_add_cancel] using hmem_U

/-- If $\omega(x)$ contains a stationary point $p \in K$ with $\lambda_{k, p} \le 0$ and
$\mathcal{O}^+(x)$ is bounded, then $x \in Q_C(\Phi) \cup S(\Phi)$. -/
theorem mem_pseudoOrderedSet_union_singletonOmegaSet_of_isStationaryPt
    {k n : ℕ} {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (S : KExpSeparation k n Φ K)
    (hH : SatisfiesHighRankConeHyp k α C Φ)
    (hbdd : Bornology.IsBounded (Φ.posOrbit x)) (hK_inv : IsInvariant Φ K)
    (hSC : S.IsAssociatedWithCone C) {p : K} (hp_mem : p.1 ∈ Φ.omegaLimitPt x)
    (hp_stat : Φ.IsStationaryPt p.1) (hp_nonpos : S.kLyapunovExp p ≤ 0) :
    x ∈ pseudoOrderedSet C Φ ∪ singletonOmegaSet Φ := by
  by_cases hxQ : x ∈ pseudoOrderedSet C Φ
  · exact Or.inl hxQ
  by_cases hxS : x ∈ singletonOmegaSet Φ
  · exact Or.inr hxS
  exfalso
  have hq_exists : ∃ q ∈ Φ.omegaLimitPt x, q ≠ p.1 := by
    by_contra hnone
    push Not at hnone
    have hω_eq : Φ.omegaLimitPt x = {p.1} := by
      ext y
      exact ⟨fun hy ↦ mem_singleton_iff.mpr (hnone y hy),
        fun hy ↦ (mem_singleton_iff.mp hy).symm ▸ hp_mem⟩
    exact hxS (mem_singletonOmegaSet_iff.mpr ⟨p.1, hω_eq⟩)
  obtain ⟨q, hq_mem, hqp⟩ := hq_exists
  obtain ⟨δ, φ, hδ_pos, _, _, hφ_conv⟩ :=
    S.exists_local_strong_stable_graph_of_isStationaryPt
      hH.isC1AlphaFlow.contDiff hK_inv hp_stat hp_nonpos
  let Q_comp : EuclideanSpace ℝ (Fin n) →L[ℝ] (S.compBundle p).toEuclidean :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - S.projDom p).codRestrict
      (S.compBundle p).toEuclidean (S.sub_projDom_mem_compBundle p)
  let δ' : ℝ := δ / (‖Q_comp‖ + 1)
  have hδ'_pos : 0 < δ' := by positivity
  have hfreq_p : ∃ᶠ t : ℝ in atTop, Φ t x ∈ Metric.ball p.1 δ' :=
    (Flow.mem_omegaLimitPt_iff_mapClusterPt.mp hp_mem).frequently
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ'_pos))
  obtain ⟨t₀, ht₀_nn, ht₀_ball⟩ := frequently_atTop.mp hfreq_p 0
  let u₀ : EuclideanSpace ℝ (Fin n) := Φ t₀ x - p.1
  let w₀ : (S.compBundle p).toEuclidean := Q_comp u₀
  let v₀ : (S.domBundle p).toEuclidean := ⟨S.projDom p u₀, S.projDom_mem_domBundle p u₀⟩
  have hw₀_le : ‖w₀‖ ≤ δ := by
    have hu₀_lt : ‖u₀‖ < δ' := by simpa [u₀, dist_eq_norm] using ht₀_ball
    have hle1 : ‖w₀‖ ≤ ‖Q_comp‖ * δ' :=
      (Q_comp.le_opNorm u₀).trans (mul_le_mul_of_nonneg_left hu₀_lt.le (norm_nonneg _))
    have hle2 : ‖Q_comp‖ * δ' ≤ δ := by
      dsimp [δ']
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg Q_comp, hδ_pos]
    exact hle1.trans hle2
  let y₀ : EuclideanSpace ℝ (Fin n) := p.1 + w₀.1 + (φ w₀).1
  have hy₀_lim : Tendsto (fun t : ℝ ↦ Φ t y₀) atTop (𝓝 p.1) := hφ_conv w₀ hw₀_le
  have hxt₀_eq : Φ t₀ x = p.1 + w₀.1 + v₀.1 := by
    change Φ t₀ x = p.1 + (u₀ - S.projDom p u₀) + S.projDom p u₀
    dsimp [u₀]
    rw [add_assoc, sub_add_cancel, add_sub_cancel]
  by_cases hxy : Φ t₀ x = y₀
  · have hlim_x : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 p.1) := by
      have hshift : Tendsto (fun t : ℝ ↦ Φ (t + t₀) x) atTop (𝓝 p.1) := by
        simpa [Φ.map_add, hxy] using hy₀_lim
      exact (hshift.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)).congr fun s ↦ by
        simp [Function.comp_apply, neg_add_cancel_right]
    exact hxS ((mem_singletonOmegaSet_iff_exists_stationaryPt_tendsto hbdd).mpr
      ⟨p.1, hp_stat, hlim_x⟩)
  · have hdiff_E : Φ t₀ x - y₀ ∈ (S.domBundle p).toEuclidean := by
      have heq : Φ t₀ x - y₀ = v₀.1 - (φ w₀).1 := by
        rw [hxt₀_eq]; dsimp [y₀]; abel_nf
      rw [heq]
      exact (S.domBundle p).toEuclidean.sub_mem v₀.2 (φ w₀).2
    have hdiff_int : Φ t₀ x - y₀ ∈ interior C :=
      (hSC.isKProbe_domBundle p).diff_zero_subset_interior ⟨hdiff_E, sub_ne_zero.mpr hxy⟩
    have hord_0 : ConeOrdered C (Φ t₀ x) y₀ := interior_subset hdiff_int
    have hord_t : ∀ t : ℝ, 0 ≤ t → ConeOrdered C (Φ (t + t₀) x) (Φ t y₀) := fun t ht ↦ by
      simpa [Φ.map_add] using hH.isConeMonotone hord_0 ht
    have hseq : ∀ m : ℕ, ∃ t : ℝ, max t₀ (m : ℝ) ≤ t ∧ dist (Φ t x) q < (m + 1 : ℝ)⁻¹ :=
      fun m ↦ (frequently_atTop.mp ((Flow.mem_omegaLimitPt_iff_mapClusterPt.mp hq_mem).frequently
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))))) (max t₀ (m : ℝ))
    choose t_seq ht_ge ht_dist using hseq
    let s_seq : ℕ → ℝ := fun m ↦ t_seq m - t₀
    have hs_nn : ∀ m : ℕ, 0 ≤ s_seq m := fun m ↦
      sub_nonneg.mpr ((le_max_left t₀ (m : ℝ)).trans (ht_ge m))
    have hs_atTop : Tendsto s_seq atTop atTop := tendsto_atTop.mpr fun B ↦ by
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_ge (B + t₀)
      refine ⟨N, fun m hm ↦ ?_⟩
      have hm1 : (m : ℝ) ≤ t_seq m := (le_max_right t₀ (m : ℝ)).trans (ht_ge m)
      have hm2 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      dsimp [s_seq]
      linarith
    have hq_lim : Tendsto (fun m : ℕ ↦ Φ (s_seq m + t₀) x) atTop (𝓝 q) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have hrew : s_seq m + t₀ = t_seq m := sub_add_cancel _ _
      rw [hrew]
      have hinv : (m + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := by
        gcongr
      exact (ht_dist m).trans (hinv.trans_lt (by simpa using hN))
    have hp_lim : Tendsto (fun m : ℕ ↦ Φ (s_seq m) y₀) atTop (𝓝 p.1) :=
      hy₀_lim.comp hs_atTop
    have hord_qp : ConeOrdered C q p.1 :=
      hH.isKCone.isClosed.mem_of_tendsto (hq_lim.sub hp_lim)
        (Eventually.of_forall fun m ↦ hord_t (s_seq m) (hs_nn m))
    have hq1_ne : Φ 1 q ≠ p.1 := fun h1 ↦ hqp <| by
      have := congrArg (Φ (-1)) h1
      simpa [Φ.map_neg_apply_map, hp_stat (-1)] using this
    have hord1 : ConeStronglyOrdered C (Φ 1 q) p.1 := by
      simpa [hp_stat 1] using hH.isStronglyConeMonotone hqp hord_qp one_pos
    obtain ⟨U, V, hU_open, hV_open, hqU, hpV, hdisj, hUV⟩ :=
      exists_disjoint_open_setConeStronglyOrdered hq1_ne hord1
    have hq1_mem : Φ 1 q ∈ Φ.omegaLimitPt x := Φ.isInvariant_omegaLimitPt x 1 hq_mem
    have hfreqU : ∃ᶠ t : ℝ in atTop, Φ t x ∈ U :=
      (Flow.mem_omegaLimitPt_iff_mapClusterPt.mp hq1_mem).frequently (hU_open.mem_nhds hqU)
    have hfreqV : ∃ᶠ t : ℝ in atTop, Φ t x ∈ V :=
      (Flow.mem_omegaLimitPt_iff_mapClusterPt.mp hp_mem).frequently (hV_open.mem_nhds hpV)
    obtain ⟨t₁, ht₁, hΦt₁⟩ := frequently_atTop.mp hfreqU 0
    obtain ⟨t₂, ht₂, hΦt₂⟩ := frequently_atTop.mp hfreqV 0
    have hne12 : Φ t₁ x ≠ Φ t₂ x := hdisj.ne_of_mem hΦt₁ hΦt₂
    have hord12 : ConeOrdered C (Φ t₁ x) (Φ t₂ x) := (hUV (Φ t₁ x) hΦt₁ (Φ t₂ x) hΦt₂).coneOrdered
    exact hxQ (mem_pseudoOrderedSet_iff.mpr ⟨t₁, ht₁, t₂, ht₂, hne12, hord12⟩)

/-- **Lower transfer of $k$-Lyapunov bounds along convergent orbits**: if
$\Phi_t(z) \to p$ as $t \to \infty$ inside a compact invariant set $K$, then
$\lambda_{k, p} \le \lambda_{k, z}$. -/
theorem kLyapunovExp_le_of_tendsto {k n : ℕ} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    {z p : K} (htend : Tendsto (fun t : ℝ ↦ Φ t z.1) atTop (𝓝 p.1)) :
    S.kLyapunovExp p ≤ S.kLyapunovExp z := by
  by_contra hlt
  push Not at hlt
  set μ : ℝ := (S.kLyapunovExp z + S.kLyapunovExp p) / 2
  set μ' : ℝ := (μ + S.kLyapunovExp p) / 2
  set μ'' : ℝ := (μ + μ') / 2
  have hlt1 : S.kLyapunovExp z < μ := by dsimp [μ]; linarith
  have hlt2 : μ < μ'' := by dsimp [μ, μ', μ'']; linarith
  have hlt2' : μ'' < μ' := by dsimp [μ, μ', μ'']; linarith
  have hlt3 : μ' < S.kLyapunovExp p := by dsimp [μ, μ']; linarith
  have hp_stat : Φ.IsStationaryPt p.1 := Flow.isStationaryPt_of_tendsto_atTop htend
  have hp_reg : S.IsKLyapunovRegular p := S.isKLyapunovRegular_of_isStationaryPt hΦ hK_inv hp_stat
  obtain ⟨T, hT_pos, hT_bound⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hp_reg.eventually (lt_mem_nhds hlt3))).exists
  have hμ'_lt :
      Real.exp (μ' * T) < subspaceInfNorm (fderiv ℝ (Φ T) p.1) (S.domBundle p).toEuclidean :=
    (Real.lt_log_iff_exp_lt (S.subspaceInfNorm_pos hΦ p T)).mp
      ((lt_div_iff₀ (zero_lt_one.trans_le hT_pos)).mp hT_bound)
  have hμ_lt : Real.exp (μ'' * T) < Real.exp (μ' * T) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt2' (zero_lt_one.trans_le hT_pos))
  obtain ⟨V, hV_open, hpV, hV_bound⟩ :=
    S.exists_nhds_subspaceInfNorm_ge hΦ p (Real.exp_pos (μ'' * T)) (hμ_lt.trans hμ'_lt)
  have htend_K : Tendsto (fun t : ℝ ↦ (⟨Φ t z.1, hK_inv t z.2⟩ : K)) atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr htend
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (htend_K.eventually (hV_open.mem_nhds hpV)))
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (hT₀ T₀ le_rfl).1
  let m₀ : ℝ := subspaceInfNorm (fderiv ℝ (Φ T₀) z.1) (S.domBundle z).toEuclidean
  have hm₀_pos : 0 < m₀ := S.subspaceInfNorm_pos hΦ z T₀
  have hm_pow : ∀ j : ℕ, Real.exp (μ'' * ((j : ℝ) * T)) * m₀ ≤
      subspaceInfNorm (fderiv ℝ (Φ (T₀ + (j : ℝ) * T)) z.1) (S.domBundle z).toEuclidean :=
    fun j ↦ by
    induction j with
    | zero => simp [m₀]
    | succ j ih =>
      let zj : K := ⟨Φ (T₀ + (j : ℝ) * T) z.1, hK_inv (T₀ + (j : ℝ) * T) z.2⟩
      have htj_ge : T₀ ≤ T₀ + (j : ℝ) * T := by
        have hT0_pos : 0 ≤ (j : ℝ) * T :=
          mul_nonneg (Nat.cast_nonneg j) (zero_le_one.trans hT_pos)
        linarith
      have hj_mem : zj ∈ V := (hT₀ (T₀ + (j : ℝ) * T) htj_ge).2
      have hstep : Real.exp (μ'' * T) ≤
          subspaceInfNorm (fderiv ℝ (Φ T) zj.1) (S.domBundle zj).toEuclidean :=
        hV_bound zj hj_mem
      have hmul := S.subspaceInfNorm_mul_le hΦ hK_inv z (T₀ + (j : ℝ) * T) T
      have hsplit : T₀ + ((j + 1 : ℕ) : ℝ) * T = T₀ + (j : ℝ) * T + T := by push_cast; ring
      have hexp_eq : Real.exp (μ'' * (((j + 1 : ℕ) : ℝ) * T)) =
          Real.exp (μ'' * T) * Real.exp (μ'' * ((j : ℝ) * T)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hsplit, hexp_eq, mul_assoc]
      exact (mul_le_mul hstep ih (mul_nonneg (Real.exp_pos _).le hm₀_pos.le)
        ((Real.exp_pos _).le.trans hstep)).trans hmul
  have hev_z : ∀ᶠ t : ℝ in atTop,
      Real.log (subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean) / t < μ :=
    eventually_lt_of_limsup_lt hlt1 (S.isBoundedUnder_log_subspaceInfNorm hΦ hK_compact hK_inv z)
  have htend_j : Tendsto (fun j : ℕ ↦ T₀ + (j : ℝ) * T) atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Filter.Tendsto.atTop_mul_const (zero_lt_one.trans_le hT_pos) tendsto_natCast_atTop_atTop)
  have htend_quot : Tendsto
      (fun j : ℕ ↦ (μ'' * ((j : ℝ) * T) + Real.log m₀) / (T₀ + (j : ℝ) * T)) atTop (𝓝 μ'') := by
    have hrew : (fun j : ℕ ↦ (μ'' * ((j : ℝ) * T) + Real.log m₀) / (T₀ + (j : ℝ) * T)) =
        fun j : ℕ ↦ μ'' - (μ'' * T₀ - Real.log m₀) / (T₀ + (j : ℝ) * T) := by
      ext j
      have hpos : 0 < T₀ + (j : ℝ) * T := by positivity
      field_simp [hpos.ne']
      ring
    rw [hrew]
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htend_j)
  have hev_lb : ∀ᶠ j : ℕ in atTop,
      μ < (μ'' * ((j : ℝ) * T) + Real.log m₀) / (T₀ + (j : ℝ) * T) :=
    htend_quot.eventually (lt_mem_nhds hlt2)
  have hev_ub : ∀ᶠ j : ℕ in atTop,
      Real.log (subspaceInfNorm (fderiv ℝ (Φ (T₀ + (j : ℝ) * T)) z.1)
        (S.domBundle z).toEuclidean) / (T₀ + (j : ℝ) * T) < μ :=
    htend_j.eventually hev_z
  obtain ⟨j, hj_lb, hj_ub⟩ := (hev_lb.and hev_ub).exists
  have ht_pos : 0 < T₀ + (j : ℝ) * T := by positivity
  have hlog_le : μ'' * ((j : ℝ) * T) + Real.log m₀ ≤
      Real.log (subspaceInfNorm (fderiv ℝ (Φ (T₀ + (j : ℝ) * T)) z.1)
        (S.domBundle z).toEuclidean) := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hm₀_pos) (hm_pow j)
    rwa [Real.log_mul (Real.exp_pos _).ne' hm₀_pos.ne', Real.log_exp] at h1
  have hdiv_le := div_le_div_of_nonneg_right hlog_le ht_pos.le
  linarith

/-- Along a $k$-exponential separation, if a Lyapunov-regular point $z \in K \cap \omega(x)$
has $\lambda_{k, z} \le 0$, then either $\Phi_t(z)$ converges as $t \to \infty$ to a stationary
point $p_0 \in \mathbb{R}^n$ or $x \in Q_C(\Phi)$. -/
theorem exists_tendsto_isStationaryPt_or_mem_pseudoOrderedSet
    {k n : ℕ} {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (S : KExpSeparation k n Φ K)
    (hH : SatisfiesHighRankConeHyp k α C Φ)
    (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    (hSC : S.IsAssociatedWithCone C) {z : K} (hz_mem : z.1 ∈ Φ.omegaLimitPt x)
    (hz_reg : S.IsKLyapunovRegular z) (hz_nonpos : S.kLyapunovExp z ≤ 0) :
    (∃ p₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun t : ℝ ↦ Φ t z.1) atTop (𝓝 p₀) ∧ Φ.IsStationaryPt p₀) ∨
      x ∈ pseudoOrderedSet C Φ := by
  have hΦ : ContDiff ℝ 1 (uncurry Φ) := hH.isC1AlphaFlow.contDiff
  let vz : EuclideanSpace ℝ (Fin n) := orbitVelocity Φ z.1
  by_cases hvz0 : vz = 0
  · have hz_stat : Φ.IsStationaryPt z.1 := isStationaryPt_of_orbitVelocity_eq_zero hΦ hvz0
    exact Or.inl ⟨z.1, tendsto_const_nhds.congr fun t ↦ (hz_stat t).symm, hz_stat⟩
  · by_cases hvzF : vz ∈ (S.compBundle z).toEuclidean
    · let r : ℝ := Real.log S.rate
      have hr_neg : r < 0 := Real.log_neg S.rate_pos S.rate_lt_one
      let c : ℝ := -r / 2
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hev_rate : ∀ᶠ t : ℝ in atTop,
          Real.log (subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean) / t < c :=
        hz_reg.eventually (gt_mem_nhds (by linarith : S.kLyapunovExp z < c))
      obtain ⟨T₀, hT₀⟩ :=
        eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and hev_rate)
      let A : ℝ := S.constM * ‖vz‖
      have hA_pos : 0 < A := mul_pos S.constM_pos (norm_pos_iff.mpr hvz0)
      have hvel_bound : ∀ t : ℝ, T₀ ≤ t →
          ‖orbitVelocity Φ (Φ t z.1)‖ ≤ A * Real.exp (-c * t) := fun t ht ↦ by
        have ht_pos : 0 < t := zero_lt_one.trans_le (hT₀ t ht).1
        have hm_le : subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean ≤
            Real.exp (c * t) :=
          (Real.log_le_iff_le_exp (S.subspaceInfNorm_pos hΦ z t)).mp
            ((div_le_iff₀ ht_pos).mp (hT₀ t ht).2.le)
        have hrate_eq : S.rate ^ t = Real.exp (r * t) := Real.rpow_def_of_pos S.rate_pos t
        have hdom := S.norm_fderiv_comp_le_mul_subspaceInfNorm z hvzF ht_pos.le
        rw [orbitVelocity_flow_apply hΦ t z.1]
        calc ‖fderiv ℝ (Φ t) z.1 vz‖
            ≤ S.constM * ‖vz‖ * S.rate ^ t *
                subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean := hdom
          _ ≤ A * Real.exp (r * t) * Real.exp (c * t) := by
              rw [hrate_eq]
              exact mul_le_mul_of_nonneg_left hm_le
                (mul_nonneg hA_pos.le (Real.exp_pos _).le)
          _ = A * Real.exp (-c * t) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              dsimp [c]
              ring
      have hdiff_bound : ∀ a b : ℝ, T₀ ≤ a → a ≤ b →
          ‖Φ b z.1 - Φ a z.1‖ ≤ (A / c) * Real.exp (-c * a) := fun a b ha hab ↦ by
        let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Φ s z.1 - Φ a z.1
        let B : ℝ → ℝ := fun s ↦ (A / c) * (Real.exp (-c * a) - Real.exp (-c * s))
        let B' : ℝ → ℝ := fun s ↦ A * Real.exp (-c * s)
        have hg_cont : ContinuousOn g (Icc a b) :=
          ((hΦ.continuous.comp (continuous_id.prodMk continuous_const)).sub
            continuous_const).continuousOn
        have hg_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt g (orbitVelocity Φ (Φ s z.1)) (Ici s) s :=
          fun s _ ↦ ((hasDerivAt_flow_apply hΦ z.1 s).sub_const (Φ a z.1)).hasDerivWithinAt
        have hga : ‖g a‖ ≤ B a := by simp [g, B]
        have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) s := by
            simpa using (hasDerivAt_id s).const_mul (-c)
          have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (Real.exp (-c * s) * (-c)) s :=
            (Real.hasDerivAt_exp (-c * s)).comp s hlin
          have hsub : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * a) - Real.exp (-c * u))
              (0 - Real.exp (-c * s) * (-c)) s :=
            (hasDerivAt_const s (Real.exp (-c * a))).sub hexp
          have hmul := hsub.const_mul (A / c)
          have hval : (A / c) * (0 - Real.exp (-c * s) * (-c)) = B' s := by
            dsimp [B']; field_simp [hc_pos.ne']; ring
          rwa [hval] at hmul
        have hbound : ∀ s ∈ Ico a b, ‖orbitVelocity Φ (Φ s z.1)‖ ≤ B' s :=
          fun s hs ↦ hvel_bound s (ha.trans hs.1)
        have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
          hg_cont hg_deriv hga hB_deriv hbound (right_mem_Icc.mpr hab)
        have hB_le : B b ≤ (A / c) * Real.exp (-c * a) := by
          dsimp [B]
          have hsub_le : Real.exp (-c * a) - Real.exp (-c * b) ≤ Real.exp (-c * a) :=
            sub_le_self _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hsub_le (div_nonneg hA_pos.le hc_pos.le)
        exact hle.trans hB_le
      have htail_lim : Tendsto (fun t : ℝ ↦ (A / c) * Real.exp (-c * t)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)))
      have hcauchy_nat : CauchySeq (fun m : ℕ ↦ Φ (m : ℝ) z.1) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨R, hR⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds hε))
        obtain ⟨N, hN⟩ := exists_nat_ge (max T₀ R)
        have hle_dist : ∀ {m k : ℕ}, N ≤ m → m ≤ k →
            dist (Φ (m : ℝ) z.1) (Φ (k : ℝ) z.1) < ε := fun {m k} hm hmk ↦ by
          rw [dist_eq_norm, norm_sub_rev]
          have hNa : max T₀ R ≤ (N : ℝ) := hN
          have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          have hmk_real : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
          have hm_T₀ : T₀ ≤ (m : ℝ) := (le_max_left T₀ R).trans (hNa.trans hNm)
          have hm_R : R ≤ (m : ℝ) := (le_max_right T₀ R).trans (hNa.trans hNm)
          exact (hdiff_bound m k hm_T₀ hmk_real).trans_lt (hR m hm_R)
        refine ⟨N, fun m hm k hk ↦ ?_⟩
        rcases le_total m k with hmk | hkm
        · exact hle_dist hm hmk
        · rw [dist_comm]
          exact hle_dist hk hkm
      obtain ⟨p₀, hp₀_nat⟩ := cauchySeq_tendsto_of_complete hcauchy_nat
      have htend_p₀ : Tendsto (fun t : ℝ ↦ Φ t z.1) atTop (𝓝 p₀) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨R, hR⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hε)))
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          (hp₀_nat.eventually (Metric.ball_mem_nhds p₀ (half_pos hε)))
        refine ⟨max T₀ R, fun t ht ↦ ?_⟩
        obtain ⟨m, hm_ge⟩ := exists_nat_ge (max t (M : ℝ))
        have hm_t : t ≤ (m : ℝ) := (le_max_left t (M : ℝ)).trans hm_ge
        have hm_M : M ≤ m := by exact_mod_cast (le_max_right t (M : ℝ)).trans hm_ge
        have ht_T₀ : T₀ ≤ t := (le_max_left T₀ R).trans ht
        have ht_R : R ≤ t := (le_max_right T₀ R).trans ht
        have hd1 : dist (Φ t z.1) (Φ (m : ℝ) z.1) < ε / 2 := by
          rw [dist_comm, dist_eq_norm]
          exact (hdiff_bound t m ht_T₀ hm_t).trans_lt (hR t ht_R)
        have hd2 : dist (Φ (m : ℝ) z.1) p₀ < ε / 2 := hM m hm_M
        exact (dist_triangle (Φ t z.1) (Φ (m : ℝ) z.1) p₀).trans_lt
          ((add_lt_add hd1 hd2).trans_eq (add_halves ε))
      exact Or.inl ⟨p₀, htend_p₀, Flow.isStationaryPt_of_tendsto_atTop htend_p₀⟩
    · obtain ⟨T, _, hT_int⟩ := S.eventually_fderiv_mem_interior_of_notMem_compBundle
        hΦ hK_compact hK_inv hH.isKCone hSC z hvzF
      have hvel_int : orbitVelocity Φ (Φ (T + 1) z.1) ∈ interior C \ {0} := by
        rw [orbitVelocity_flow_apply hΦ (T + 1) z.1]
        exact hT_int (T + 1) (lt_add_one T)
      have hQ1 : Φ (T + 1) z.1 ∈ pseudoOrderedSet C Φ :=
        hH.isKCone.mem_pseudoOrderedSet_of_hasDerivAt_mem_interior
          (hasDerivAt_flow_at_zero hΦ (Φ (T + 1) z.1)) hvel_int.1 hvel_int.2
      have hzQ : z.1 ∈ pseudoOrderedSet C Φ :=
        (apply_mem_pseudoOrderedSet_iff hH.isConeMonotone (T + 1) z.1).mp hQ1
      exact Or.inr (mem_pseudoOrderedSet_of_mem_omegaLimitPt
        hH.isStronglyConeMonotone hz_mem hzQ)

/-- **Feng–Wang–Wu Non-Positive $k$-Lyapunov Alternative** (under standard Lean axioms): let
$(k, \alpha, C, \Phi)$ satisfy the high-rank cone hypothesis on $\mathbb{R}^n$, let
$x \in \mathbb{R}^n$ have bounded forward orbit $\mathcal{O}^+(x)$, and let $S$ be a
$k$-exponential separation along a compact $\Phi$-invariant subset $K$ associated with $C$. If
there exists a Lyapunov-regular point $z \in K \cap \omega(x)$ with $\lambda_{k, z} \le 0$, then
$x \in Q_C(\Phi) \cup S(\Phi)$. -/
theorem fww_mem_pseudoOrderedSet_union_singletonOmegaSet_of_nonpos_kLyapunovExp
    {k n : ℕ} {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (S : KExpSeparation k n Φ K)
    (hH : SatisfiesHighRankConeHyp k α C Φ)
    (hbdd : Bornology.IsBounded (Φ.posOrbit x))
    (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    (hSC : S.IsAssociatedWithCone C)
    {z : K} (hz_mem : z.1 ∈ Φ.omegaLimitPt x)
    (hz_reg : S.IsKLyapunovRegular z) (hz_nonpos : S.kLyapunovExp z ≤ 0) :
    x ∈ pseudoOrderedSet C Φ ∪ singletonOmegaSet Φ := by
  rcases S.exists_tendsto_isStationaryPt_or_mem_pseudoOrderedSet
      hH hK_compact hK_inv hSC hz_mem hz_reg hz_nonpos with
    ⟨p₀, htend_p₀, hp₀_stat⟩ | hxQ
  · have hp₀_K : p₀ ∈ K := hK_compact.isClosed.mem_of_tendsto htend_p₀
      (Eventually.of_forall fun t ↦ hK_inv t z.2)
    let p : K := ⟨p₀, hp₀_K⟩
    have hp_mem : p.1 ∈ Φ.omegaLimitPt x :=
      (Φ.isClosed_omegaLimitPt x).mem_of_tendsto htend_p₀
        (Eventually.of_forall fun t ↦ Φ.isInvariant_omegaLimitPt x t hz_mem)
    have hp_nonpos : S.kLyapunovExp p ≤ 0 :=
      (S.kLyapunovExp_le_of_tendsto hH.isC1AlphaFlow.contDiff hK_compact hK_inv htend_p₀).trans
        hz_nonpos
    exact S.mem_pseudoOrderedSet_union_singletonOmegaSet_of_isStationaryPt
      hH hbdd hK_inv hSC hp_mem hp₀_stat hp_nonpos
  · exact Or.inl hxQ

end KExpSeparationStrongStable

end KExpSeparation

end Dynamics


