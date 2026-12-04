/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.InnerTangentCone

import Mathlib.Topology.Order.Basic

/-!
# Hypertangent Cones, Constrained Clarke Directional Derivatives, and Exterior Cone Properties

Clarke's hypertangent cone, constrained Clarke generalized directional derivatives, sequential
non-descent and sphere-density stationarity, and the Vicente–Custódio boundary exterior cone
property in real seminormed and normed vector spaces, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.VariationalAnalysis.hypertangentCone`: Clarke's hypertangent cone to `S` at `x`.
- `PaperLib.VariationalAnalysis.clarkeDirDerivWithin`: constrained Clarke generalized directional
  derivative of `f : E → ℝ` within `S` at `x` in direction `v`.
- `PaperLib.VariationalAnalysis.HasExteriorConeProperty`: Vicente–Custódio exterior cone property
  at boundary points of `S`.

## Main results

- **Hypertangent cone structure and tangent inclusions**:
  `PaperLib.VariationalAnalysis.mem_of_mem_hypertangentCone`,
  `PaperLib.VariationalAnalysis.hypertangentCone_empty`,
  `PaperLib.VariationalAnalysis.hypertangentCone_of_notMem`,
  `PaperLib.VariationalAnalysis.ball_half_subset_hypertangentCone`,
  `PaperLib.VariationalAnalysis.isOpen_hypertangentCone`,
  `PaperLib.VariationalAnalysis.smul_mem_hypertangentCone`,
  `PaperLib.VariationalAnalysis.add_mem_hypertangentCone`,
  `PaperLib.VariationalAnalysis.convex_hypertangentCone`,
  `PaperLib.VariationalAnalysis.hypertangentCone_univ_of_mem_interior`,
  `PaperLib.VariationalAnalysis.hypertangentCone_univ`,
  `PaperLib.VariationalAnalysis.zero_mem_hypertangentCone_iff`,
  `PaperLib.VariationalAnalysis.hypertangentCone_subset_innerTangentCone`,
  `PaperLib.VariationalAnalysis.hypertangentCone_subset_posTangentConeAt`.
- **Constrained Clarke directional derivative calculus**:
  `PaperLib.VariationalAnalysis.nhdsWithin_hypertangent_eq`,
  `PaperLib.VariationalAnalysis.hypertangent_filter_neBot`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_zero_right`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_zero_right_of_mem`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_eq_clarkeDirDeriv_of_mem_interior`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_univ`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_le_clarkeDirDeriv`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_eq_limsup_nhdsWithin`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_smul_right_of_pos`,
  `PaperLib.VariationalAnalysis.neg_mul_norm_le_clarkeDirDerivWithin`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_le_mul_norm`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_ne_bot`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_ne_top`,
  `PaperLib.VariationalAnalysis.coe_toReal_clarkeDirDerivWithin`,
  `PaperLib.VariationalAnalysis.abs_toReal_clarkeDirDerivWithin_le`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_add_le`,
  `PaperLib.VariationalAnalysis.abs_toReal_clarkeDirDerivWithin_sub_le`,
  `PaperLib.VariationalAnalysis.abs_toReal_clarkeDirDerivWithin_sub_le_of_ball`.
- **Optimality, sequential non-descent stationarity, and sphere density**
  (in `PaperLib.VariationalAnalysis`):
  `clarkeDirDeriv_nonneg_of_tendsto_step`,
  `clarkeDirDeriv_nonneg_of_mem_hypertangentCone`,
  `clarkeDirDeriv_nonneg_of_mem_closure`,
  `nonneg_clarkeDirDerivWithin_of_tendsto_non_descent`,
  `nonneg_toReal_clarkeDirDerivWithin_of_tendsto_non_descent`,
  `nonneg_clarkeDirDerivWithin_forall_hypertangent_of_dense`,
  `nonneg_clarkeDirDerivWithin_forall_hypertangent_of_dense_normalized`,
  `nonneg_clarkeDirDerivWithin_forall_hypertangent_of_sphere_subset_closure`.
- **Exterior cone regularity and concrete witnesses**:
  `PaperLib.VariationalAnalysis.hasExteriorConeProperty_Icc`,
  `PaperLib.VariationalAnalysis.hypertangentCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.one_mem_hypertangentCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.neg_one_notMem_hypertangentCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.zero_notMem_hypertangentCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_neg_abs_Ici_zero`.

## References

- F. H. Clarke, *Optimization and Nonsmooth Analysis*, Classics in Applied Mathematics, vol. 5,
  SIAM, Philadelphia, 1990, `doi:10.1137/1.9781611971309`.
- R. T. Rockafellar, *Clarke's tangent cones and the boundaries of closed sets in $\mathbb{R}^n$*,
  Nonlinear Anal. (1979), `doi:10.1016/0362-546x(79)90044-0`.
- R. T. Rockafellar, *Generalized directional derivatives and subgradients of nonconvex functions*,
  Canad. J. Math. **32** (1980), no. 2, 257–280, `doi:10.4153/cjm-1980-020-7`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  `doi:10.1007/978-3-642-02431-3`.
- C. Audet and J. E. Dennis Jr., *Mesh Adaptive Direct Search Algorithms for Constrained
  Optimization*, SIAM J. Optim. (2006), `doi:10.1137/040603371`.
- L. N. Vicente and A. L. Custódio, *Analysis of direct searches for discontinuous functions*,
  Math. Program. (2010), `doi:10.1007/s10107-010-0429-8`.
- C. Audet and W. Hare, *Derivative-Free and Blackbox Optimization*, Springer, 2017,
  `doi:10.1007/978-3-032-00906-7`.

## Tags

hypertangent cone, Clarke directional derivative, variational analysis, direct search,
exterior cone property, nonsmooth optimization
-/

public section

open Filter Set
open scoped Topology
open VariationalAnalysis

namespace PaperLib.VariationalAnalysis

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_limsup {α : Type*} {l : Filter α} {u v : α → EReal}
    (h : ∀ᶠ x in l, u x ≤ v x) : Filter.limsup u l ≤ Filter.limsup v l := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_coe_pos_mul_inv_cancel {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * z) = z := by
  induction z with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hc)),
      EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hc)),
      EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma nonneg_ereal_of_forall_neg_pos_le {z : EReal}
    (hz : ∀ δ > (0 : ℝ), ((-δ : ℝ) : EReal) ≤ z) : 0 ≤ z := by
  induction z with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 (hz 1 zero_lt_one)))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_nonneg]
    by_contra hr
    push Not at hr
    linarith [EReal.coe_le_coe_iff.1 (hz (-r / 2) (by linarith))]

private lemma nhdsWithin_prod_Ioi_eq {E : Type*} [TopologicalSpace E] (S : Set E) (x : E) :
    𝓝[S ×ˢ Set.Ioi (0 : ℝ)] (x, (0 : ℝ)) = 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ) := by
  change 𝓝 (x, (0 : ℝ)) ⊓ 𝓟 (S ×ˢ Set.Ioi (0 : ℝ)) = _
  rw [nhds_prod_eq, ← Filter.prod_principal_principal, Filter.prod_inf_prod]
  rfl

private lemma nhdsWithin_prod_Ioi_neBot {E : Type*} [TopologicalSpace E] {S : Set E} {x : E}
    (hx : x ∈ closure S) : (𝓝[S ×ˢ Set.Ioi (0 : ℝ)] (x, (0 : ℝ))).NeBot := by
  rw [nhdsWithin_prod_Ioi_eq]
  exact prod_neBot.2 ⟨mem_closure_iff_nhdsWithin_neBot.mp hx, inferInstance⟩

private lemma add_smul_mem_nhds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {x : E} (hU : U ∈ 𝓝 x) (v : E) :
    {p : E × ℝ | p.1 + p.2 • v ∈ U} ∈ 𝓝 (x, (0 : ℝ)) :=
  (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt.preimage_mem_nhds
    (by simpa using hU)

/-! ### Hypertangent Cones -/

section Hypertangent

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Clarke's hypertangent cone to `S : Set E` at `x : E`: directions `v` with `x ∈ S` admitting
`ε > 0` such that `y + t • w ∈ S` whenever `y ∈ S ∩ Metric.ball x ε`, `w ∈ Metric.ball v ε`,
and `t ∈ Set.Ioo (0 : ℝ) ε`. -/
def hypertangentCone (S : Set E) (x : E) : Set E :=
  {v : E | x ∈ S ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ y ∈ S ∩ Metric.ball x ε, ∀ w ∈ Metric.ball v ε, ∀ t ∈ Set.Ioo (0 : ℝ) ε, y + t • w ∈ S}

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.hypertangentCone`. -/
theorem hypertangentCone_def (S : Set E) (x : E) :
    hypertangentCone S x = {v : E | x ∈ S ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ S ∩ Metric.ball x ε, ∀ w ∈ Metric.ball v ε, ∀ t ∈ Set.Ioo (0 : ℝ) ε,
        y + t • w ∈ S} := by
  rfl

/-- Membership characterization for `PaperLib.VariationalAnalysis.hypertangentCone`. -/
@[grind =]
theorem mem_hypertangentCone_iff {S : Set E} {x v : E} :
    v ∈ hypertangentCone S x ↔ x ∈ S ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ S ∩ Metric.ball x ε, ∀ w ∈ Metric.ball v ε, ∀ t ∈ Set.Ioo (0 : ℝ) ε,
        y + t • w ∈ S := by
  rfl

/-- Membership in `hypertangentCone S x` implies `x ∈ S`. -/
theorem mem_of_mem_hypertangentCone {S : Set E} {x v : E} (hv : v ∈ hypertangentCone S x) :
    x ∈ S :=
  hv.1

/-- The hypertangent cone to the empty set is empty. -/
@[simp]
theorem hypertangentCone_empty (x : E) : hypertangentCone (∅ : Set E) x = ∅ := by
  ext v
  simp [mem_hypertangentCone_iff]

/-- If `x ∉ S`, then `hypertangentCone S x` is empty. -/
theorem hypertangentCone_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    hypertangentCone S x = ∅ := by
  ext v
  simp [mem_hypertangentCone_iff, hx]

/-- If `ε > 0` witnesses `v ∈ hypertangentCone S x`, then the open ball `Metric.ball v (ε / 2)`
is contained in `hypertangentCone S x`. -/
theorem ball_half_subset_hypertangentCone {S : Set E} {x v : E} {ε : ℝ}
    (hx : x ∈ S) (hε : 0 < ε)
    (hcone : ∀ y ∈ S ∩ Metric.ball x ε, ∀ w ∈ Metric.ball v ε, ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      y + t • w ∈ S) :
    Metric.ball v (ε / 2) ⊆ hypertangentCone S x := by
  intro v' hv'
  refine ⟨hx, ε / 2, half_pos hε, fun y hy w hw t ht ↦ ?_⟩
  refine hcone y ⟨hy.1, Metric.ball_subset_ball (half_le_self hε.le) hy.2⟩ w ?_ t
    ⟨ht.1, ht.2.trans (half_lt_self hε)⟩
  rw [Metric.mem_ball] at hw hv' ⊢
  exact (dist_triangle w v' v).trans_lt (by linarith)

/-- The hypertangent cone `hypertangentCone S x` is open in `E`. -/
theorem isOpen_hypertangentCone (S : Set E) (x : E) : IsOpen (hypertangentCone S x) :=
  Metric.isOpen_iff.2 fun _ ⟨hx, ε, hε, hcone⟩ ↦
    ⟨ε / 2, half_pos hε, ball_half_subset_hypertangentCone hx hε hcone⟩

/-- Positive scalar multiples of hypertangent directions remain hypertangent. -/
theorem smul_mem_hypertangentCone {S : Set E} {x v : E} (hv : v ∈ hypertangentCone S x)
    {c : ℝ} (hc : 0 < c) : c • v ∈ hypertangentCone S x := by
  rcases hv with ⟨hx, ε, hε, hcone⟩
  let δ : ℝ := min ε (min (c * ε) (ε / c))
  have hδ : 0 < δ := lt_min hε (lt_min (mul_pos hc hε) (div_pos hε hc))
  refine ⟨hx, δ, hδ, fun y hy w hw t ht ↦ ?_⟩
  have hy' : y ∈ S ∩ Metric.ball x ε :=
    ⟨hy.1, Metric.ball_subset_ball (min_le_left _ _) hy.2⟩
  have hw' : c⁻¹ • w ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hsmul : c⁻¹ • w - v = c⁻¹ • (w - c • v) := by
      rw [smul_sub, inv_smul_smul₀ hc.ne']
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    have h1 : ‖w - c • v‖ < c * ε :=
      hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc c⁻¹ * ‖w - c • v‖ < c⁻¹ * (c * ε) := mul_lt_mul_of_pos_left h1 (inv_pos.2 hc)
      _ = ε := inv_mul_cancel_left₀ hc.ne' ε
  have ht' : c * t ∈ Set.Ioo (0 : ℝ) ε := by
    refine ⟨mul_pos hc ht.1, ?_⟩
    have ht1 : t < ε / c := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc c * t < c * (ε / c) := mul_lt_mul_of_pos_left ht1 hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  have hstep := hcone y hy' (c⁻¹ • w) hw' (c * t) ht'
  rwa [smul_smul, mul_comm c t, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one] at hstep

/-- The hypertangent cone is closed under vector addition. -/
theorem add_mem_hypertangentCone {S : Set E} {x v₁ v₂ : E}
    (hv₁ : v₁ ∈ hypertangentCone S x) (hv₂ : v₂ ∈ hypertangentCone S x) :
    v₁ + v₂ ∈ hypertangentCone S x := by
  rcases hv₁ with ⟨hx, ε₁, hε₁, hcone₁⟩
  rcases hv₂ with ⟨_, ε₂, hε₂, hcone₂⟩
  let ε : ℝ := min (ε₁ / (2 * (‖v₂‖ + 1))) (min (ε₁ / 2) ε₂)
  refine ⟨hx, ε, lt_min (div_pos hε₁ (by positivity)) (lt_min (half_pos hε₁) hε₂),
    fun y hy w hw t ht ↦ ?_⟩
  have hε_half : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂_le : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hy₁_ball : y + t • v₂ ∈ Metric.ball x ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm, show y + t • v₂ - x = (y - x) + t • v₂ by abel]
    have hyx : ‖y - x‖ < ε₁ / 2 :=
      (dist_eq_norm y x ▸ Metric.mem_ball.1 hy.2).trans_le hε_half
    have htv₂ : ‖t • v₂‖ < ε₁ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.1.le).trans_lt
        (mul_lt_mul_of_pos_right ht.2 (by positivity))).trans_le
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq (by field_simp))
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hw₁ : w - v₂ ∈ Metric.ball v₁ ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rw [show w - v₂ - v₁ = w - (v₁ + v₂) by abel]
    exact hw.trans_le (hε_half.trans (half_le_self hε₁.le))
  have hy₂_mem : y + t • v₂ ∈ S :=
    hcone₂ y ⟨hy.1, Metric.ball_subset_ball hε₂_le hy.2⟩ v₂ (Metric.mem_ball_self hε₂) t
      ⟨ht.1, ht.2.trans_le hε₂_le⟩
  simpa only [show y + t • v₂ + t • (w - v₂) = y + t • w by rw [smul_sub]; abel] using
    hcone₁ (y + t • v₂) ⟨hy₂_mem, hy₁_ball⟩ (w - v₂) hw₁ t
      ⟨ht.1, ht.2.trans_le (hε_half.trans (half_le_self hε₁.le))⟩

/-- The hypertangent cone `hypertangentCone S x` is convex. -/
theorem convex_hypertangentCone (S : Set E) (x : E) : Convex ℝ (hypertangentCone S x) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    rw [zero_smul, zero_add, hab, one_smul]
    exact hv₂
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab
      rw [zero_smul, add_zero, hab, one_smul]
      exact hv₁
    · exact add_mem_hypertangentCone
        (smul_mem_hypertangentCone hv₁ ha_pos) (smul_mem_hypertangentCone hv₂ hb_pos)

/-- Every direction is hypertangent at an interior point of `S`. -/
theorem hypertangentCone_univ_of_mem_interior {S : Set E} {x : E} (hx : x ∈ interior S) :
    hypertangentCone S x = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, mem_hypertangentCone_iff]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  let δ : ℝ := min (r / 2) (min 1 (r / (2 * (‖v‖ + 1))))
  have hδ : 0 < δ := lt_min (half_pos hr) (lt_min zero_lt_one (div_pos hr (by positivity)))
  refine ⟨interior_subset hx, δ, hδ, fun y hy w hw t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
  have hyx0 : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
  have hyx : ‖y - x‖ < r / 2 := hyx0.trans_le (min_le_left _ _)
  have hw1 : ‖w - v‖ < 1 := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwnorm : ‖w‖ ≤ ‖v‖ + 1 := by
    have htri : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - v) v
    linarith
  have ht1 : t < r / (2 * (‖v‖ + 1)) :=
    ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdiff : y + t • w - x = (y - x) + t • w := add_sub_right_comm y (t • w) x
  rw [hdiff]
  calc ‖(y - x) + t • w‖ ≤ ‖y - x‖ + ‖t • w‖ := norm_add_le _ _
    _ = ‖y - x‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    _ < r / 2 + (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by
      apply add_lt_add hyx
      calc t * ‖w‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left hwnorm ht.1.le
        _ < (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht1 (by positivity)
    _ = r / 2 + r / 2 := by field_simp
    _ = r := add_halves r

/-- The hypertangent cone to `Set.univ` at any point is `Set.univ`. -/
@[simp]
theorem hypertangentCone_univ (x : E) : hypertangentCone (Set.univ : Set E) x = Set.univ :=
  hypertangentCone_univ_of_mem_interior (by simp)

/-- Zero belongs to `hypertangentCone S x` iff `x ∈ interior S`. -/
theorem zero_mem_hypertangentCone_iff {S : Set E} {x : E} :
    (0 : E) ∈ hypertangentCone S x ↔ x ∈ interior S := by
  refine ⟨?_, fun hx ↦ by rw [hypertangentCone_univ_of_mem_interior hx]; trivial⟩
  rintro ⟨hx, ε, hε, hcone⟩
  refine mem_interior_iff_mem_nhds.2
    (Metric.mem_nhds_iff.2 ⟨ε ^ 2 / 2, by positivity, fun y hy ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hw : (2 / ε) • (y - x) ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_lt_mul_of_pos_left hy (by positivity)).trans_eq (by field_simp)
  have hmem := hcone x ⟨hx, Metric.mem_ball_self hε⟩ ((2 / ε) • (y - x)) hw (ε / 2)
    ⟨half_pos hε, half_lt_self hε⟩
  rwa [show x + (ε / 2) • ((2 / ε) • (y - x)) = y by
    rw [smul_smul, show (ε / 2) * (2 / ε) = 1 by field_simp, one_smul, add_sub_cancel]] at hmem

/-- Every hypertangent direction belongs to the inner tangent cone. -/
theorem hypertangentCone_subset_innerTangentCone (S : Set E) (x : E) :
    hypertangentCone S x ⊆ innerTangentCone S x := by
  rintro v ⟨hx, ε, hε, hcone⟩
  refine ⟨subset_closure hx, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  simp [Metric.infDist_zero_of_mem
    (hcone x ⟨hx, Metric.mem_ball_self hε⟩ v (Metric.mem_ball_self hε) t ht)]

/-- Every hypertangent direction belongs to Mathlib's `posTangentConeAt S x`. -/
theorem hypertangentCone_subset_posTangentConeAt (S : Set E) (x : E) :
    hypertangentCone S x ⊆ posTangentConeAt S x :=
  (hypertangentCone_subset_innerTangentCone S x).trans
    (innerTangentCone_subset_posTangentConeAt S x)

end Hypertangent

/-! ### Constrained Clarke Generalized Directional Derivatives -/

section ClarkeDirDerivWithin

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constrained Clarke generalized directional derivative of `f : E → ℝ` within `S : Set E`
at `x : E` in direction `v : E`. -/
noncomputable def clarkeDirDerivWithin (f : E → ℝ) (S : Set E) (x v : E) : EReal :=
  Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
    (𝓝[(S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ S}] (x, 0))

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.clarkeDirDerivWithin`. -/
theorem clarkeDirDerivWithin_def (f : E → ℝ) (S : Set E) (x v : E) :
    clarkeDirDerivWithin f S x v =
      Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
        (𝓝[(S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ S}] (x, 0)) := by
  rfl

/-- Along a hypertangent direction `v ∈ hypertangentCone S x`, restricting `(y, t)` to pairs with
`y + t • v ∈ S` does not change the neighborhood filter `𝓝[S ×ˢ Set.Ioi 0] (x, 0)`. -/
theorem nhdsWithin_hypertangent_eq {S : Set E} {x v : E} (hv : v ∈ hypertangentCone S x) :
    𝓝[(S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ S}] (x, (0 : ℝ)) =
      𝓝[S ×ˢ Set.Ioi (0 : ℝ)] (x, (0 : ℝ)) := by
  refine le_antisymm (nhdsWithin_mono _ inter_subset_left)
    (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
  rcases hv with ⟨_, ε, hε, hcone⟩
  filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds (Metric.ball_mem_nhds x hε) (Iio_mem_nhds hε)),
    self_mem_nhdsWithin] with p hp_nb hp_mem
  exact ⟨hp_mem, hcone p.1 ⟨hp_mem.1, hp_nb.1⟩ v (Metric.mem_ball_self hε) p.2 ⟨hp_mem.2, hp_nb.2⟩⟩

/-- When `v ∈ hypertangentCone S x`, the constrained Clarke directional derivative filter is
`NeBot`. -/
theorem hypertangent_filter_neBot {S : Set E} {x v : E} (hv : v ∈ hypertangentCone S x) :
    (𝓝[(S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ S}] (x, (0 : ℝ))).NeBot := by
  rw [nhdsWithin_hypertangent_eq hv]
  exact nhdsWithin_prod_Ioi_neBot (subset_closure hv.1)

/-- For `x ∈ closure S`, the constrained Clarke directional derivative in direction `0`
vanishes. -/
@[simp]
theorem clarkeDirDerivWithin_zero_right (f : E → ℝ) {S : Set E} {x : E} (hx : x ∈ closure S) :
    clarkeDirDerivWithin f S x 0 = 0 := by
  have hset : (S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • (0 : E) ∈ S} =
      S ×ˢ Set.Ioi (0 : ℝ) := by
    ext p
    simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, smul_zero, add_zero, and_iff_left_iff_imp]
    exact fun hp ↦ hp.1
  have hne := nhdsWithin_prod_Ioi_neBot hx
  rw [clarkeDirDerivWithin_def, hset]
  simp

/-- For `x ∈ S`, the constrained Clarke directional derivative in direction `0` vanishes. -/
@[simp]
theorem clarkeDirDerivWithin_zero_right_of_mem (f : E → ℝ) {S : Set E} {x : E} (hx : x ∈ S) :
    clarkeDirDerivWithin f S x 0 = 0 :=
  clarkeDirDerivWithin_zero_right f (subset_closure hx)

/-- When `x ∈ interior S`, `clarkeDirDerivWithin f S x v` equals `clarkeDirDeriv f x v`. -/
theorem clarkeDirDerivWithin_eq_clarkeDirDeriv_of_mem_interior (f : E → ℝ) {S : Set E} {x : E}
    (hx : x ∈ interior S) (v : E) : clarkeDirDerivWithin f S x v = clarkeDirDeriv f x v := by
  have hS : S ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hflt : 𝓝[(S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ S}] (x, (0 : ℝ)) =
      𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
    rw [← nhdsWithin_univ (a := x), ← nhdsWithin_prod_Ioi_eq]
    refine le_antisymm
      (nhdsWithin_mono _ (inter_subset_left.trans (prod_mono_left (subset_univ _))))
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
    filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem
        (continuous_fst.continuousAt.preimage_mem_nhds hS) (add_smul_mem_nhds hS v)),
      self_mem_nhdsWithin] with p ⟨hp1, hp2⟩ hp_mem
    exact ⟨⟨hp1, hp_mem.2⟩, hp2⟩
  rw [clarkeDirDerivWithin_def, clarkeDirDeriv_def, hflt]

/-- On `Set.univ`, `clarkeDirDerivWithin` coincides with `clarkeDirDeriv`. -/
@[simp]
theorem clarkeDirDerivWithin_univ (f : E → ℝ) (x v : E) :
    clarkeDirDerivWithin f Set.univ x v = clarkeDirDeriv f x v :=
  clarkeDirDerivWithin_eq_clarkeDirDeriv_of_mem_interior f (by simp) v

/-- `clarkeDirDerivWithin f S x v` is always bounded above by `clarkeDirDeriv f x v`. -/
theorem clarkeDirDerivWithin_le_clarkeDirDeriv (f : E → ℝ) (S : Set E) (x v : E) :
    clarkeDirDerivWithin f S x v ≤ clarkeDirDeriv f x v := by
  rw [clarkeDirDerivWithin_def, clarkeDirDeriv_def]
  refine limsup_comp_le_of_tendsto ?_
    (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
  rw [← nhdsWithin_univ (a := x), ← nhdsWithin_prod_Ioi_eq]
  exact tendsto_id.mono_left
    (nhdsWithin_mono _ (inter_subset_left.trans (prod_mono_left (subset_univ _))))

/-- For `v ∈ hypertangentCone S x`, `clarkeDirDerivWithin f S x v` equals the upper limit along
`𝓝[S ×ˢ Set.Ioi (0 : ℝ)] (x, 0)`. -/
theorem clarkeDirDerivWithin_eq_limsup_nhdsWithin (f : E → ℝ) {S : Set E} {x v : E}
    (hv : v ∈ hypertangentCone S x) :
    clarkeDirDerivWithin f S x v =
      Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
        (𝓝[S ×ˢ Set.Ioi (0 : ℝ)] (x, (0 : ℝ))) := by
  rw [clarkeDirDerivWithin_def, nhdsWithin_hypertangent_eq hv]

/-- Positive homogeneity in the direction argument: for `0 < c`,
`clarkeDirDerivWithin f S x (c • v) = (c : EReal) * clarkeDirDerivWithin f S x v`. -/
theorem clarkeDirDerivWithin_smul_right_of_pos (f : E → ℝ) (S : Set E) (x v : E)
    {c : ℝ} (hc : 0 < c) :
    clarkeDirDerivWithin f S x (c • v) = (c : EReal) * clarkeDirDerivWithin f S x v := by
  have hle : ∀ (w : E) {a : ℝ}, 0 < a →
      clarkeDirDerivWithin f S x (a • w) ≤ (a : EReal) * clarkeDirDerivWithin f S x w :=
    fun w {a} ha ↦ by
      let T : E → Set (E × ℝ) := fun u ↦ (S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • u ∈ S}
      let Φ : E × ℝ → E × ℝ := fun p ↦ (p.1, a * p.2)
      have hΦ_lim : Tendsto Φ (𝓝[T (a • w)] (x, (0 : ℝ))) (𝓝[T w] (x, (0 : ℝ))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun p hp ↦ ?_⟩
        · exact (by simpa [Φ] using (continuous_fst.prodMk
            (continuous_const.mul continuous_snd)).tendsto (x, (0 : ℝ))
            : Tendsto Φ (𝓝 (x, (0 : ℝ))) (𝓝 (x, (0 : ℝ)))).mono_left nhdsWithin_le_nhds
        · refine ⟨⟨hp.1.1, mul_pos ha hp.1.2⟩, ?_⟩
          change p.1 + (a * p.2) • w ∈ S
          rw [mul_comm a p.2, mul_smul]
          exact hp.2
      by_cases hne : (𝓝[T (a • w)] (x, (0 : ℝ))).NeBot
      · have hcomp := limsup_comp_le_of_tendsto hΦ_lim
          (fun p : E × ℝ ↦ (((f (p.1 + p.2 • w) - f p.1) / p.2 : ℝ) : EReal))
        rw [clarkeDirDerivWithin_def, clarkeDirDerivWithin_def]
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hcomp (EReal.coe_nonneg.2 ha.le))
        rw [← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha.le)
          (EReal.coe_ne_top a)]
        congr 1
        ext p
        dsimp only [Φ]
        rw [← EReal.coe_mul, smul_smul, mul_comm p.2 a, mul_div_assoc',
          mul_div_mul_left _ _ ha.ne']
      · rw [clarkeDirDerivWithin_def]
        change Filter.limsup _ (𝓝[T (a • w)] (x, (0 : ℝ))) ≤ _
        rw [Filter.not_neBot.1 hne, Filter.limsup_eq]
        simp
  refine le_antisymm (hle v hc) ?_
  have hinv := hle (c • v) (inv_pos.2 hc)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  exact (mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.2 hc.le)).trans_eq
    (ereal_coe_pos_mul_inv_cancel hc _)

/-- Lower Lipschitz bound `-(K * ‖v‖) ≤ clarkeDirDerivWithin f S x v` under
`IsLocallyLipschitzWithAt K f x` and `v ∈ hypertangentCone S x`. -/
theorem neg_mul_norm_le_clarkeDirDerivWithin
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {S : Set E} {v : E} (hv : v ∈ hypertangentCone S x) :
    ((-(K * ‖v‖) : ℝ) : EReal) ≤ clarkeDirDerivWithin f S x v := by
  have hne := hypertangent_filter_neBot hv
  rcases hf with ⟨_, U, hU, hlip⟩
  refine ereal_le_limsup_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem
      (continuous_fst.continuousAt.preimage_mem_nhds hU) (add_smul_mem_nhds hU v)),
    self_mem_nhdsWithin] with p ⟨hp1, hp2⟩ hp_mem
  have ht : 0 < p.2 := hp_mem.1.2
  rw [EReal.coe_le_coe_iff, le_div_iff₀ ht]
  have h := (le_abs_self _).trans (hlip _ hp1 _ hp2)
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at h
  nlinarith

/-- Upper Lipschitz bound `clarkeDirDerivWithin f S x v ≤ K * ‖v‖`. -/
theorem clarkeDirDerivWithin_le_mul_norm
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x) (S : Set E) (v : E) :
    clarkeDirDerivWithin f S x v ≤ ((K * ‖v‖ : ℝ) : EReal) :=
  (clarkeDirDerivWithin_le_clarkeDirDeriv f S x v).trans (hf.clarkeDirDeriv_le_mul_norm v)

/-- Under `IsLocallyLipschitzWithAt K f x` and `v ∈ hypertangentCone S x`,
`clarkeDirDerivWithin f S x v ≠ ⊥`. -/
theorem clarkeDirDerivWithin_ne_bot
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {S : Set E} {v : E} (hv : v ∈ hypertangentCone S x) :
    clarkeDirDerivWithin f S x v ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (neg_mul_norm_le_clarkeDirDerivWithin hf hv)

/-- Under `IsLocallyLipschitzWithAt K f x`, `clarkeDirDerivWithin f S x v ≠ ⊤`. -/
theorem clarkeDirDerivWithin_ne_top
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x) (S : Set E) (v : E) :
    clarkeDirDerivWithin f S x v ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (clarkeDirDerivWithin_le_mul_norm hf S v)

/-- Under `IsLocallyLipschitzWithAt K f x` and `v ∈ hypertangentCone S x`,
`((clarkeDirDerivWithin f S x v).toReal : EReal) = clarkeDirDerivWithin f S x v`. -/
theorem coe_toReal_clarkeDirDerivWithin
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {S : Set E} {v : E} (hv : v ∈ hypertangentCone S x) :
    ((clarkeDirDerivWithin f S x v).toReal : EReal) = clarkeDirDerivWithin f S x v :=
  EReal.coe_toReal (clarkeDirDerivWithin_ne_top hf S v) (clarkeDirDerivWithin_ne_bot hf hv)

/-- Real norm bound `|(clarkeDirDerivWithin f S x v).toReal| ≤ K * ‖v‖`. -/
theorem abs_toReal_clarkeDirDerivWithin_le
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {S : Set E} {v : E} (hv : v ∈ hypertangentCone S x) :
    |(clarkeDirDerivWithin f S x v).toReal| ≤ K * ‖v‖ :=
  abs_le.2 ⟨EReal.coe_le_coe_iff.1 ((neg_mul_norm_le_clarkeDirDerivWithin hf hv).trans_eq
      (coe_toReal_clarkeDirDerivWithin hf hv).symm),
    EReal.coe_le_coe_iff.1 ((coe_toReal_clarkeDirDerivWithin hf hv).trans_le
      (clarkeDirDerivWithin_le_mul_norm hf S v))⟩

/-- Directional subadditivity of `clarkeDirDerivWithin` on `hypertangentCone S x`. -/
theorem clarkeDirDerivWithin_add_le
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {S : Set E} {v w : E} (hv : v ∈ hypertangentCone S x) (hw : w ∈ hypertangentCone S x) :
    clarkeDirDerivWithin f S x (v + w) ≤
      clarkeDirDerivWithin f S x v + clarkeDirDerivWithin f S x w := by
  let l := 𝓝[S ×ˢ Set.Ioi (0 : ℝ)] (x, (0 : ℝ))
  let u₁ : E × ℝ → EReal :=
    fun p ↦ (((f ((p.1 + p.2 • w) + p.2 • v) - f (p.1 + p.2 • w)) / p.2 : ℝ) : EReal)
  let u₂ : E × ℝ → EReal := fun p ↦ (((f (p.1 + p.2 • w) - f p.1) / p.2 : ℝ) : EReal)
  have hdecomp : (fun p : E × ℝ ↦ (((f (p.1 + p.2 • (v + w)) - f p.1) / p.2 : ℝ) : EReal)) =
      u₁ + u₂ := by
    ext p
    change _ = u₁ p + u₂ p
    dsimp only [u₁, u₂]
    rw [← EReal.coe_add, smul_add, ← add_assoc, add_right_comm p.1 (p.2 • v) (p.2 • w)]
    congr 1
    ring
  have hshear : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • w, p.2)) l l :=
    tendsto_nhdsWithin_iff.2 ⟨(by simpa using ((continuous_fst.add
      (continuous_snd.smul continuous_const)).prodMk continuous_snd).tendsto (x, (0 : ℝ))
      : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • w, p.2)) (𝓝 (x, (0 : ℝ)))
        (𝓝 (x, (0 : ℝ)))).mono_left nhdsWithin_le_nhds,
      (by dsimp only [l]; rw [← nhdsWithin_hypertangent_eq hw]; exact self_mem_nhdsWithin
        : ∀ᶠ p : E × ℝ in l, p ∈ S ×ˢ Set.Ioi (0 : ℝ) ∧ p.1 + p.2 • w ∈ S).mono
        fun p ⟨hp_mem, hpw⟩ ↦ ⟨hpw, hp_mem.2⟩⟩
  have hu₁ : Filter.limsup u₁ l ≤ clarkeDirDerivWithin f S x v := by
    rw [clarkeDirDerivWithin_eq_limsup_nhdsWithin f hv]
    exact limsup_comp_le_of_tendsto hshear
      (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
  rw [clarkeDirDerivWithin_eq_limsup_nhdsWithin f (add_mem_hypertangentCone hv hw),
    clarkeDirDerivWithin_eq_limsup_nhdsWithin f hw, hdecomp]
  refine (EReal.limsup_add_le (.inr ?_) (.inr ?_)).trans (add_le_add hu₁ le_rfl)
  · change Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • w) - f p.1) / p.2 : ℝ) : EReal)) l ≠ ⊤
    rw [← clarkeDirDerivWithin_eq_limsup_nhdsWithin f hw]
    exact clarkeDirDerivWithin_ne_top hf S w
  · change Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • w) - f p.1) / p.2 : ℝ) : EReal)) l ≠ ⊥
    rw [← clarkeDirDerivWithin_eq_limsup_nhdsWithin f hw]
    exact clarkeDirDerivWithin_ne_bot hf hw

/-- Directional `K`-Lipschitz continuity of `(clarkeDirDerivWithin f S x ·).toReal` on
`hypertangentCone S x` under `IsLocallyLipschitzWithAt K f x`. -/
theorem abs_toReal_clarkeDirDerivWithin_sub_le
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {S : Set E} {v w : E} (hv : v ∈ hypertangentCone S x) (hw : w ∈ hypertangentCone S x) :
    |(clarkeDirDerivWithin f S x v).toReal - (clarkeDirDerivWithin f S x w).toReal| ≤
      K * ‖v - w‖ := by
  have hone : ∀ {a b : E}, a ∈ hypertangentCone S x → b ∈ hypertangentCone S x →
      (clarkeDirDerivWithin f S x a).toReal - (clarkeDirDerivWithin f S x b).toReal ≤
        K * ‖a - b‖ := fun {a b} ha hb ↦ by
    let l := 𝓝[S ×ˢ Set.Ioi (0 : ℝ)] (x, (0 : ℝ))
    have hne := nhdsWithin_prod_Ioi_neBot (subset_closure ha.1)
    rcases id hf with ⟨_, U, hU, hlip⟩
    have hle_pt : ∀ᶠ p : E × ℝ in l, (((f (p.1 + p.2 • a) - f p.1) / p.2 : ℝ) : EReal) ≤
        (((f (p.1 + p.2 • b) - f p.1) / p.2 : ℝ) : EReal) + ((K * ‖a - b‖ : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (add_smul_mem_nhds hU a),
        nhdsWithin_le_nhds (add_smul_mem_nhds hU b)] with p hp_mem hpa hpb
      have ht : 0 < p.2 := hp_mem.2
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have h1 := (le_abs_self _).trans (hlip _ hpa _ hpb)
      rw [show (p.1 + p.2 • a) - (p.1 + p.2 • b) = p.2 • (a - b) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg ht.le] at h1
      have hdiv : (f (p.1 + p.2 • a) - f (p.1 + p.2 • b)) / p.2 ≤ K * ‖a - b‖ :=
        (div_le_iff₀ ht).2 (by linarith)
      linarith [show (f (p.1 + p.2 • a) - f p.1) / p.2 - (f (p.1 + p.2 • b) - f p.1) / p.2 =
        (f (p.1 + p.2 • a) - f (p.1 + p.2 • b)) / p.2 by ring]
    have hereal : clarkeDirDerivWithin f S x a ≤
        clarkeDirDerivWithin f S x b + ((K * ‖a - b‖ : ℝ) : EReal) := by
      rw [clarkeDirDerivWithin_eq_limsup_nhdsWithin f ha,
        clarkeDirDerivWithin_eq_limsup_nhdsWithin f hb]
      exact (ereal_limsup_le_limsup hle_pt).trans ((EReal.limsup_add_le
        (.inr (by rw [Filter.limsup_const]; exact EReal.coe_ne_top _))
        (.inr (by rw [Filter.limsup_const]; exact EReal.coe_ne_bot _))).trans
        (by rw [Filter.limsup_const]))
    rw [← coe_toReal_clarkeDirDerivWithin hf ha, ← coe_toReal_clarkeDirDerivWithin hf hb,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hereal
    linarith
  exact abs_sub_le_iff.2 ⟨hone hv hw, norm_sub_rev v w ▸ hone hw hv⟩

/-- Local directional `K`-Lipschitz continuity of `(clarkeDirDerivWithin f S x ·).toReal` on
the half-radius ball `Metric.ball v (ε / 2)` around a hypertangent witness `ε`. -/
theorem abs_toReal_clarkeDirDerivWithin_sub_le_of_ball
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {S : Set E} {v v' : E} {ε : ℝ} (hx : x ∈ S) (hε : 0 < ε)
    (hcone : ∀ y ∈ S ∩ Metric.ball x ε, ∀ w ∈ Metric.ball v ε, ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      y + t • w ∈ S) (hv' : v' ∈ Metric.ball v (ε / 2)) :
    |(clarkeDirDerivWithin f S x v).toReal - (clarkeDirDerivWithin f S x v').toReal| ≤
      K * ‖v - v'‖ :=
  abs_toReal_clarkeDirDerivWithin_sub_le hf ⟨hx, ε, hε, hcone⟩
    (ball_half_subset_hypertangentCone hx hε hcone hv')

end ClarkeDirDerivWithin

/-! ### Clarke Optimality, Non-Descent Stationarity, and Sphere Density -/

section ClarkeOptimality

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f : E → ℝ` is locally Lipschitz at `x`, `x_k → x`, `v_k → v`, `t_k > 0` converges to `0`,
and `(f (x_k + t_k • v_k) - f (x_k)) / t_k` is bounded below by `-r_k` with `r_k → 0`, then
`0 ≤ clarkeDirDeriv f x v`. -/
theorem clarkeDirDeriv_nonneg_of_tendsto_step {f : E → ℝ} {x v : E}
    (hf : IsLocallyLipschitzAt f x)
    {xSeq vSeq : ℕ → E} {tSeq rSeq : ℕ → ℝ}
    (hxSeq : Tendsto xSeq atTop (𝓝 x)) (hvSeq : Tendsto vSeq atTop (𝓝 v))
    (htPos : ∀ k, 0 < tSeq k) (htSeq : Tendsto tSeq atTop (𝓝 0))
    (hrSeq : Tendsto rSeq atTop (𝓝 0))
    (hstep : ∀ᶠ k in atTop, -rSeq k ≤ (f (xSeq k + tSeq k • vSeq k) - f (xSeq k)) / tSeq k) :
    (0 : EReal) ≤ clarkeDirDeriv f x v := by
  obtain ⟨K, _, U, hU, hlip⟩ := hf
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  let ρ : ℝ := min (δ / 2) (δ / (2 * (‖v‖ + 1)))
  have hρ : 0 < ρ := lt_min (half_pos hδ) (div_pos hδ (by positivity))
  have hev_x : ∀ᶠ k in atTop, xSeq k ∈ Metric.ball x ρ := hxSeq (Metric.ball_mem_nhds x hρ)
  have hev_v : ∀ᶠ k in atTop, ‖vSeq k - v‖ < 1 := by
    have : ∀ᶠ k in atTop, vSeq k ∈ Metric.ball v 1 := hvSeq (Metric.ball_mem_nhds v zero_lt_one)
    filter_upwards [this] with k hk
    simpa [Metric.mem_ball, dist_eq_norm] using hk
  have hev_t : ∀ᶠ k in atTop, tSeq k < ρ := htSeq (Iio_mem_nhds hρ)
  have hev_bound : ∀ᶠ k in atTop,
      -rSeq k - K * ‖vSeq k - v‖ ≤ (f (xSeq k + tSeq k • v) - f (xSeq k)) / tSeq k := by
    filter_upwards [hstep, hev_x, hev_v, hev_t] with k hk hxk hvk htk
    have hxk0 : ‖xSeq k - x‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hxk
    have hxkU : xSeq k + tSeq k • v ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
      have hx1 : ‖xSeq k - x‖ < δ / 2 := hxk0.trans_le (min_le_left _ _)
      have ht1 : tSeq k < δ / (2 * (‖v‖ + 1)) := htk.trans_le (min_le_right _ _)
      calc ‖(xSeq k - x) + tSeq k • v‖ ≤ ‖xSeq k - x‖ + ‖tSeq k • v‖ := norm_add_le _ _
        _ = ‖xSeq k - x‖ + tSeq k * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (htPos k).le]
        _ < δ / 2 + (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by
          apply add_lt_add hx1
          calc tSeq k * ‖v‖ ≤ tSeq k * (‖v‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) (htPos k).le
            _ < (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                mul_lt_mul_of_pos_right ht1 (by positivity)
        _ = δ := by field_simp; ring
    have hxkvkU : xSeq k + tSeq k • vSeq k ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
      have hx1 : ‖xSeq k - x‖ < δ / 2 := hxk0.trans_le (min_le_left _ _)
      have ht1 : tSeq k < δ / (2 * (‖v‖ + 1)) := htk.trans_le (min_le_right _ _)
      have hvn : ‖vSeq k‖ ≤ ‖v‖ + 1 := by
        have htri : ‖vSeq k‖ ≤ ‖vSeq k - v‖ + ‖v‖ := by
          simpa [sub_add_cancel] using norm_add_le (vSeq k - v) v
        linarith
      calc ‖(xSeq k - x) + tSeq k • vSeq k‖ ≤ ‖xSeq k - x‖ + ‖tSeq k • vSeq k‖ := norm_add_le _ _
        _ = ‖xSeq k - x‖ + tSeq k * ‖vSeq k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (htPos k).le]
        _ < δ / 2 + (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by
          apply add_lt_add hx1
          calc tSeq k * ‖vSeq k‖ ≤ tSeq k * (‖v‖ + 1) :=
                mul_le_mul_of_nonneg_left hvn (htPos k).le
            _ < (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                mul_lt_mul_of_pos_right ht1 (by positivity)
        _ = δ := by field_simp; ring
    have hdiff : f (xSeq k + tSeq k • vSeq k) - f (xSeq k + tSeq k • v) ≤
        K * (tSeq k * ‖vSeq k - v‖) := by
      have h1 := hlip (xSeq k + tSeq k • vSeq k) hxkvkU (xSeq k + tSeq k • v) hxkU
      have hsub : (xSeq k + tSeq k • vSeq k) - (xSeq k + tSeq k • v) = tSeq k • (vSeq k - v) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
      rw [hsub, norm_smul, Real.norm_of_nonneg (htPos k).le] at h1
      exact (le_abs_self _).trans h1
    have hdiv : (f (xSeq k + tSeq k • vSeq k) - f (xSeq k + tSeq k • v)) / tSeq k ≤
        K * ‖vSeq k - v‖ := by
      rw [div_le_iff₀ (htPos k)]
      linarith
    have hsplit : (f (xSeq k + tSeq k • v) - f (xSeq k)) / tSeq k =
        (f (xSeq k + tSeq k • vSeq k) - f (xSeq k)) / tSeq k -
        (f (xSeq k + tSeq k • vSeq k) - f (xSeq k + tSeq k • v)) / tSeq k := by
      ring
    linarith
  have ht_within : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq htSeq
      (Eventually.of_forall htPos)
  have hp_tendsto : Tendsto (fun k ↦ (xSeq k, tSeq k)) atTop (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    hxSeq.prodMk ht_within
  have hlim_rhs : Tendsto (fun k ↦ -rSeq k - K * ‖vSeq k - v‖) atTop (𝓝 0) := by
    have hvn0 : Tendsto (fun k ↦ ‖vSeq k - v‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (tendsto_sub_nhds_zero_iff.2 hvSeq).norm
    simpa using hrSeq.neg.sub (hvn0.const_mul K)
  rw [clarkeDirDeriv_def]
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha1, ha2⟩ := exists_between hlt
  refine not_le_of_gt ha1 (le_limsup_of_frequently_le (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
    (u := fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
    ?_ (by isBoundedDefault))
  have ha_lt : a < ((0 : ℝ) : EReal) := ha2
  have hev_a : ∀ᶠ k in atTop,
      a ≤ (((f (xSeq k + tSeq k • v) - f (xSeq k)) / tSeq k : ℝ) : EReal) := by
    rcases eq_bot_or_bot_lt a with rfl | hbot
    · exact Eventually.of_forall fun _ ↦ bot_le
    · lift a to ℝ using ⟨ha_lt.ne_top, hbot.ne'⟩
      rw [EReal.coe_lt_coe_iff] at ha_lt
      have hev1 : ∀ᶠ k in atTop, a < -rSeq k - K * ‖vSeq k - v‖ :=
        hlim_rhs (Ioi_mem_nhds ha_lt)
      filter_upwards [hev1, hev_bound] with k hk1 hk2
      exact EReal.coe_le_coe_iff.2 (hk1.le.trans hk2)
  rw [Filter.frequently_iff]
  intro W hW
  have hW' : ∀ᶠ k in atTop, (xSeq k, tSeq k) ∈ W := hp_tendsto hW
  obtain ⟨k, hkW, hka⟩ := (hW'.and hev_a).exists
  exact ⟨(xSeq k, tSeq k), hkW, hka⟩

/-- If `f : E → ℝ` is locally Lipschitz at `x`, `v ∈ hypertangentCone S x`, `x_k ∈ S` converges to
`x`, `v_k → v`, `t_k > 0` converges to `0`, and `(f (x_k + t_k • v_k) - f (x_k)) / t_k ≥ -r_k`
whenever `x_k + t_k • v_k ∈ S` (with `r_k → 0`), then `0 ≤ clarkeDirDeriv f x v`. -/
theorem clarkeDirDeriv_nonneg_of_mem_hypertangentCone {f : E → ℝ} {S : Set E} {x v : E}
    (hf : IsLocallyLipschitzAt f x) (hv : v ∈ hypertangentCone S x)
    {xSeq vSeq : ℕ → E} {tSeq rSeq : ℕ → ℝ}
    (hxSeq_mem : ∀ k, xSeq k ∈ S)
    (hxSeq : Tendsto xSeq atTop (𝓝 x)) (hvSeq : Tendsto vSeq atTop (𝓝 v))
    (htPos : ∀ k, 0 < tSeq k) (htSeq : Tendsto tSeq atTop (𝓝 0))
    (hrSeq : Tendsto rSeq atTop (𝓝 0))
    (hstep : ∀ᶠ k in atTop,
      xSeq k + tSeq k • vSeq k ∈ S →
        -rSeq k ≤ (f (xSeq k + tSeq k • vSeq k) - f (xSeq k)) / tSeq k) :
    (0 : EReal) ≤ clarkeDirDeriv f x v := by
  obtain ⟨_, ε, hε, hhyp⟩ := mem_hypertangentCone_iff.1 hv
  have hev_x : ∀ᶠ k in atTop, xSeq k ∈ Metric.ball x ε := hxSeq (Metric.ball_mem_nhds x hε)
  have hev_v : ∀ᶠ k in atTop, vSeq k ∈ Metric.ball v ε := hvSeq (Metric.ball_mem_nhds v hε)
  have hev_t : ∀ᶠ k in atTop, tSeq k ∈ Set.Ioo 0 ε := by
    filter_upwards [htSeq (Iio_mem_nhds hε)] with k htk
    exact ⟨htPos k, htk⟩
  have hstep' : ∀ᶠ k in atTop, -rSeq k ≤ (f (xSeq k + tSeq k • vSeq k) - f (xSeq k)) / tSeq k := by
    filter_upwards [hstep, hev_x, hev_v, hev_t] with k hk hxk hvk htk
    exact hk (hhyp (xSeq k) ⟨hxSeq_mem k, hxk⟩ (vSeq k) hvk (tSeq k) htk)
  exact clarkeDirDeriv_nonneg_of_tendsto_step hf hxSeq hvSeq htPos htSeq hrSeq hstep'

/-- If `f : E → ℝ` is locally Lipschitz at `x` and `0 ≤ clarkeDirDeriv f x v` holds on a set
`D` whose closure contains `d`, then `0 ≤ clarkeDirDeriv f x d`. -/
theorem clarkeDirDeriv_nonneg_of_mem_closure {f : E → ℝ} {x d : E}
    (hf : IsLocallyLipschitzAt f x) {D : Set E}
    (hD : ∀ v ∈ D, (0 : EReal) ≤ clarkeDirDeriv f x v) (hd : d ∈ closure D) :
    (0 : EReal) ≤ clarkeDirDeriv f x d := by
  obtain ⟨K, hK⟩ := hf
  rw [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_nonneg]
  rw [mem_closure_iff_seq_limit] at hd
  obtain ⟨u, huD, hu_lim⟩ := hd
  have hcont : Continuous (fun w : E ↦ (clarkeDirDeriv f x w).toReal) := by
    rw [continuous_iff_continuousAt]
    intro w
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (K + 1), div_pos hε (by linarith [hK.nonneg]), fun w' hw' ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hK.abs_toReal_clarkeDirDeriv_sub_le w' w
    rw [dist_eq_norm] at hw'
    have hK1 : 0 < K + 1 := by linarith [hK.nonneg]
    calc |(clarkeDirDeriv f x w').toReal - (clarkeDirDeriv f x w).toReal| ≤ K * ‖w' - w‖ := h1
      _ ≤ (K + 1) * ‖w' - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hw' hK1
      _ = ε := mul_div_cancel₀ ε hK1.ne'
  have hseq_nonneg : ∀ n, 0 ≤ (clarkeDirDeriv f x (u n)).toReal := fun n ↦ by
    have h0 := hD (u n) (huD n)
    rw [← hK.coe_toReal_clarkeDirDeriv (u n), EReal.coe_nonneg] at h0
    exact h0
  exact isClosed_Ici.mem_of_tendsto (hcont.continuousAt.tendsto.comp hu_lim)
    (Eventually.of_forall hseq_nonneg)

/-- Sequential Clarke stationarity along hypertangent directions: if `f` is locally Lipschitz at
`x`, `v ∈ hypertangentCone S x`, `w k ∈ S` tends to `x`, `d k` tends to `v`, `t k > 0` tends to
`0`, and `f (w k) ≤ f (w k + t k • d k)` eventually, then `0 ≤ clarkeDirDerivWithin f S x v`. -/
theorem nonneg_clarkeDirDerivWithin_of_tendsto_non_descent
    {f : E → ℝ} {S : Set E} {x v : E} (hf : IsLocallyLipschitzAt f x)
    (hv : v ∈ hypertangentCone S x) {w d : ℕ → E} {t : ℕ → ℝ}
    (hw_mem : ∀ k, w k ∈ S) (hw : Tendsto w atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 v))
    (ht_pos : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hnondesc : ∀ᶠ k in atTop, f (w k) ≤ f (w k + t k • d k)) :
    0 ≤ clarkeDirDerivWithin f S x v := by
  rcases hf with ⟨K, _, U, hU, hlip⟩
  rcases hv with ⟨_, ε, hε, hcone⟩
  let T : Set (E × ℝ) := (S ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ S}
  have hpair : Tendsto (fun k ↦ (w k, t k)) atTop (𝓝[T] (x, (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by rw [nhds_prod_eq]; exact hw.prodMk ht, ?_⟩
    filter_upwards [hw.eventually (Metric.ball_mem_nhds x hε),
      ht.eventually (Iio_mem_nhds hε)] with k hwk htk
    exact ⟨⟨hw_mem k, ht_pos k⟩,
      hcone (w k) ⟨hw_mem k, hwk⟩ v (Metric.mem_ball_self hε) (t k) ⟨ht_pos k, htk⟩⟩
  refine nonneg_ereal_of_forall_neg_pos_le fun δ hδ ↦
    (ereal_le_limsup_of_eventually_le ?_).trans (limsup_comp_le_of_tendsto hpair
      (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)))
  have hnorm_lim : Tendsto (fun k ↦ K * ‖v - d k‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul
      (by simpa only [sub_self] using (tendsto_const_nhds (x := v)).sub hd :
        Tendsto (fun k ↦ v - d k) atTop (𝓝 0)).norm
  filter_upwards [(by simpa only [zero_smul, add_zero] using hw.add (ht.smul_const v)
      : Tendsto (fun k ↦ w k + t k • v) atTop (𝓝 x)).eventually hU,
    (by simpa only [zero_smul, add_zero] using hw.add (ht.smul hd)
      : Tendsto (fun k ↦ w k + t k • d k) atTop (𝓝 x)).eventually hU,
    hnondesc, hnorm_lim.eventually (Iio_mem_nhds hδ)] with k hU₁ hU₂ hnd hbd
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (ht_pos k)]
  have h1 := (le_abs_self _).trans (hlip _ hU₂ _ hU₁)
  rw [show (w k + t k • d k) - (w k + t k • v) = t k • (d k - v) by rw [smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg (ht_pos k).le, norm_sub_rev] at h1
  nlinarith [ht_pos k]

/-- Real-valued sequential Clarke stationarity along hypertangent directions. -/
theorem nonneg_toReal_clarkeDirDerivWithin_of_tendsto_non_descent
    {f : E → ℝ} {S : Set E} {x v : E} (hf : IsLocallyLipschitzAt f x)
    (hv : v ∈ hypertangentCone S x) {w d : ℕ → E} {t : ℕ → ℝ}
    (hw_mem : ∀ k, w k ∈ S) (hw : Tendsto w atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 v))
    (ht_pos : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hnondesc : ∀ᶠ k in atTop, f (w k) ≤ f (w k + t k • d k)) :
    0 ≤ (clarkeDirDerivWithin f S x v).toReal :=
  EReal.toReal_nonneg (nonneg_clarkeDirDerivWithin_of_tendsto_non_descent hf hv hw_mem hw hd
    ht_pos ht hnondesc)

end ClarkeOptimality

section SphereDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sphere-density stationarity extension: if `f` is locally Lipschitz at `x`, `D : Set E` is
dense in `{u : E | ‖u‖ = 1}`, and `0 ≤ clarkeDirDerivWithin f S x d` for every
`d ∈ D ∩ hypertangentCone S x`, then `0 ≤ clarkeDirDerivWithin f S x v` for all
`v ∈ hypertangentCone S x` (including `v = 0`). -/
theorem nonneg_clarkeDirDerivWithin_forall_hypertangent_of_dense
    {f : E → ℝ} {S : Set E} {x : E} {D : Set E} (hf : IsLocallyLipschitzAt f x)
    (hD : ∀ u : E, ‖u‖ = 1 → ∀ δ > (0 : ℝ), ∃ d ∈ D, ‖d - u‖ < δ)
    (hnonneg : ∀ d ∈ D, d ∈ hypertangentCone S x → 0 ≤ clarkeDirDerivWithin f S x d) :
    ∀ v ∈ hypertangentCone S x, 0 ≤ clarkeDirDerivWithin f S x v := by
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0
    rw [clarkeDirDerivWithin_zero_right_of_mem f hv.1]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : E := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hu : u ∈ hypertangentCone S x := smul_mem_hypertangentCone hv (inv_pos.mpr hv_pos)
    rcases hf with ⟨K, hK⟩
    have hu_nonneg : 0 ≤ clarkeDirDerivWithin f S x u := by
      rw [← coe_toReal_clarkeDirDerivWithin hK hu, EReal.coe_nonneg]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rcases hu with ⟨hx, ε, hε, hcone⟩
      obtain ⟨d, hdD, hdu⟩ := hD u hu_norm (min (ε / 2) (δ / (K + 1)))
        (lt_min (half_pos hε) (div_pos hδ (by linarith [hK.nonneg])))
      have hd_cone : d ∈ hypertangentCone S x := ball_half_subset_hypertangentCone hx hε hcone
        (by rw [Metric.mem_ball, dist_eq_norm]; exact hdu.trans_le (min_le_left _ _))
      have h1 : K * ‖u - d‖ ≤ δ := by
        rw [norm_sub_rev]
        exact ((mul_le_mul_of_nonneg_left (hdu.le.trans (min_le_right _ _)) hK.nonneg).trans
          (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le
            (by linarith [hK.nonneg])))).trans_eq (mul_div_cancel₀ δ (by linarith [hK.nonneg]))
      linarith [(abs_le.1 (abs_toReal_clarkeDirDerivWithin_sub_le hK ⟨hx, ε, hε, hcone⟩
        hd_cone)).1, EReal.toReal_nonneg (hnonneg d hdD hd_cone)]
    rw [show v = ‖v‖ • u by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul],
      clarkeDirDerivWithin_smul_right_of_pos f S x u hv_pos]
    exact mul_nonneg (EReal.coe_nonneg.2 hv_pos.le) hu_nonneg

/-- Normalized sphere-density stationarity extension: if `f` is locally Lipschitz at `x`,
`{‖d‖⁻¹ • d | d ∈ D}` is dense in `{u : E | ‖u‖ = 1}`, and `0 ≤ clarkeDirDerivWithin f S x d`
for every `d ∈ D ∩ hypertangentCone S x`, then `0 ≤ clarkeDirDerivWithin f S x v` for all
`v ∈ hypertangentCone S x` (including `v = 0`). -/
theorem nonneg_clarkeDirDerivWithin_forall_hypertangent_of_dense_normalized
    {f : E → ℝ} {S : Set E} {x : E} {D : Set E} (hf : IsLocallyLipschitzAt f x)
    (hD : ∀ u : E, ‖u‖ = 1 → ∀ δ > (0 : ℝ), ∃ d ∈ D, ‖‖d‖⁻¹ • d - u‖ < δ)
    (hnonneg : ∀ d ∈ D, d ∈ hypertangentCone S x → 0 ≤ clarkeDirDerivWithin f S x d) :
    ∀ v ∈ hypertangentCone S x, 0 ≤ clarkeDirDerivWithin f S x v := by
  refine nonneg_clarkeDirDerivWithin_forall_hypertangent_of_dense hf
    (D := {w : E | ∃ d ∈ D, d ≠ 0 ∧ w = ‖d‖⁻¹ • d}) ?_ ?_
  · intro u hu δ hδ
    obtain ⟨d, hdD, hdu⟩ := hD u hu (min δ 1) (lt_min hδ zero_lt_one)
    have hd0 : d ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, hu] at hdu
      linarith [min_le_right δ 1]
    exact ⟨‖d‖⁻¹ • d, ⟨d, hdD, hd0, rfl⟩, hdu.trans_le (min_le_left _ _)⟩
  · rintro _ ⟨d, hdD, hd0, rfl⟩ hcone
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hd_cone : d ∈ hypertangentCone S x := by
      simpa only [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul] using
        smul_mem_hypertangentCone hcone hd_pos
    rw [clarkeDirDerivWithin_smul_right_of_pos f S x d (inv_pos.mpr hd_pos)]
    exact mul_nonneg (EReal.coe_nonneg.2 (inv_nonneg.mpr hd_pos.le)) (hnonneg d hdD hd_cone)

/-- Closure formulation of sphere-density stationarity extension
(`Metric.sphere 0 1 ⊆ closure D`). -/
theorem nonneg_clarkeDirDerivWithin_forall_hypertangent_of_sphere_subset_closure
    {f : E → ℝ} {S : Set E} {x : E} {D : Set E} (hf : IsLocallyLipschitzAt f x)
    (hD : Metric.sphere (0 : E) 1 ⊆ closure D)
    (hnonneg : ∀ d ∈ D, d ∈ hypertangentCone S x → 0 ≤ clarkeDirDerivWithin f S x d) :
    ∀ v ∈ hypertangentCone S x, 0 ≤ clarkeDirDerivWithin f S x v := by
  refine nonneg_clarkeDirDerivWithin_forall_hypertangent_of_dense hf ?_ hnonneg
  intro u hu δ hδ
  obtain ⟨d, hdD, hdu⟩ := Metric.mem_closure_iff.1
    (hD (by simpa [Metric.mem_sphere, dist_zero_right] using hu)) δ hδ
  rw [dist_eq_norm, norm_sub_rev] at hdu
  exact ⟨d, hdD, hdu⟩

end SphereDensity

/-! ### Exterior Cone Property -/

section ExteriorCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vicente–Custódio exterior cone property: at every boundary point `y ∈ frontier S`, there exist
a direction `v`, radius `r > 0`, and step bound `δ > 0` such that `y + t • w ∉ S` for all
`t ∈ Set.Ioo 0 δ` and `w ∈ Metric.ball v r`. -/
def HasExteriorConeProperty (S : Set E) : Prop :=
  ∀ y ∈ frontier S, ∃ (v : E) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ w ∈ Metric.ball v r, y + t • w ∉ S

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.HasExteriorConeProperty`. -/
theorem hasExteriorConeProperty_def (S : Set E) :
    HasExteriorConeProperty S =
      (∀ y ∈ frontier S, ∃ (v : E) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ w ∈ Metric.ball v r, y + t • w ∉ S) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.HasExteriorConeProperty`. -/
theorem hasExteriorConeProperty_iff (S : Set E) :
    HasExteriorConeProperty S ↔
      ∀ y ∈ frontier S, ∃ (v : E) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ w ∈ Metric.ball v r, y + t • w ∉ S := by
  rfl

/-- Every closed interval `Set.Icc a b` in `ℝ` with `a < b` has the exterior cone property. -/
theorem hasExteriorConeProperty_Icc {a b : ℝ} (hab : a < b) :
    HasExteriorConeProperty (Set.Icc a b) := by
  rw [hasExteriorConeProperty_iff]
  intro y hy
  rw [frontier_Icc hab.le] at hy
  rcases hy with hy | hy
  · subst hy
    refine ⟨-1, 1 / 2, 1, by norm_num, zero_lt_one, fun t ht w hw hmem ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hw_neg : w < -1 / 2 := by linarith [(abs_lt.1 hw).2]
    have htw : t * w < 0 := mul_neg_of_pos_of_neg ht.1 (by linarith)
    have hle : y ≤ y + t * w := hmem.1
    linarith
  · subst hy
    refine ⟨1, 1 / 2, 1, by norm_num, zero_lt_one, fun t ht w hw hmem ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hw_pos : 1 / 2 < w := by linarith [(abs_lt.1 hw).1]
    have htw : 0 < t * w := mul_pos ht.1 (by linarith)
    have hle : y + t * w ≤ y := hmem.2
    linarith

end ExteriorCone

/-! ### Concrete Witnesses -/

section Witnesses

example : HasExteriorConeProperty (Set.Icc (-2 : ℝ) 0) :=
  hasExteriorConeProperty_Icc (by norm_num)

/-- Exact hypertangent cone to `Set.Ici (0 : ℝ)` at `0`:
`hypertangentCone (Set.Ici 0) 0 = Set.Ioi 0`. -/
theorem hypertangentCone_Ici_zero : hypertangentCone (Set.Ici (0 : ℝ)) 0 = Set.Ioi 0 := by
  ext v
  refine ⟨fun ⟨_, ε, hε, hcone⟩ ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hv_le
    simp only [Set.mem_Ioi, not_lt] at hv_le
    have hw : v - ε / 2 ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, show v - ε / 2 - v = -(ε / 2) by ring,
        abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hmem := hcone 0 ⟨(le_rfl : (0 : ℝ) ≤ 0), Metric.mem_ball_self hε⟩ (v - ε / 2) hw
      (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
    rw [Set.mem_Ici, smul_eq_mul, zero_add] at hmem
    nlinarith
  · have hv_pos : 0 < v := hv
    refine ⟨(le_rfl : (0 : ℝ) ≤ 0), v / 2, half_pos hv_pos, fun y hy w hw t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hw_pos : 0 < w := by linarith [(abs_lt.1 hw).1]
    have hy_nonneg : 0 ≤ y := hy.1
    rw [Set.mem_Ici, smul_eq_mul]
    nlinarith [ht.1]

/-- Positive witness: `(1 : ℝ) ∈ hypertangentCone (Set.Ici (0 : ℝ)) 0`. -/
theorem one_mem_hypertangentCone_Ici_zero :
    (1 : ℝ) ∈ hypertangentCone (Set.Ici (0 : ℝ)) 0 := by
  rw [hypertangentCone_Ici_zero]
  exact zero_lt_one

/-- Negative witness: `(-1 : ℝ) ∉ hypertangentCone (Set.Ici (0 : ℝ)) 0`. -/
theorem neg_one_notMem_hypertangentCone_Ici_zero :
    (-1 : ℝ) ∉ hypertangentCone (Set.Ici (0 : ℝ)) 0 := by
  rw [hypertangentCone_Ici_zero]
  norm_num

/-- Boundary separation witness: `(0 : ℝ) ∈ innerTangentCone (Set.Ici (0 : ℝ)) 0`, whereas
`(0 : ℝ) ∉ hypertangentCone (Set.Ici (0 : ℝ)) 0`. -/
theorem zero_notMem_hypertangentCone_Ici_zero :
    (0 : ℝ) ∉ hypertangentCone (Set.Ici (0 : ℝ)) 0 := by
  rw [hypertangentCone_Ici_zero]
  exact lt_irrefl 0

/-- Constrained vs unconstrained Clarke directional derivative witness: for `t ↦ -|t|` on
`Set.Ici 0` at `0` in direction `1`, `clarkeDirDerivWithin (fun t ↦ -|t|) (Set.Ici 0) 0 1 = -1`
(strictly below `clarkeDirDeriv (fun t ↦ -|t|) 0 1 = 1`). -/
theorem clarkeDirDerivWithin_neg_abs_Ici_zero :
    clarkeDirDerivWithin (fun t : ℝ ↦ -|t|) (Set.Ici 0) 0 1 = -1 := by
  have hne := hypertangent_filter_neBot one_mem_hypertangentCone_Ici_zero
  rw [clarkeDirDerivWithin_def]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp1 : 0 ≤ p.1 := hp.1.1
  have hp2 : 0 < p.2 := hp.1.2
  rw [smul_eq_mul, mul_one, abs_of_nonneg (by linarith : 0 ≤ p.1 + p.2), abs_of_nonneg hp1]
  rw [show (- (p.1 + p.2) - -p.1) / p.2 = -1 by field_simp [hp2.ne']; ring]
  rfl

end Witnesses

end PaperLib.VariationalAnalysis
