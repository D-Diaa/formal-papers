/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import PaperLib.Optimization.VariationalAnalysis.HorizonSumRule

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Marginal Function Calculus, Fréchet Error Bounds, and Smooth Chain Rules

Finite-dimensional Hilbert-space variational calculus building on
`PaperLib.Optimization.VariationalAnalysis.HorizonSumRule` and
`PaperLib.Optimization.Minimax.CompactDanskinSubdiff`:

1. **Parametric marginal function calculus**: `marginalInf`, `marginalArgmin`, indicator horizon
   collapse `innerHorizonSubdiff (charIndicator S) x = innerLimitingNormalCone S x`, the
   coderivative-qualified Mordukhovich marginal subdifferential inclusion
   `innerLimitingSubdiff_marginal_subset`, and its locally Lipschitz specialization.
2. **Fréchet-subdifferential global linear error bound**: extended-real and real linear error bounds
   `infEDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff` and
   `infDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff` (Ioffe 2000 Ch. 3 Prop. 1).
3. **Compact-parameter convex supremum and surjective smooth chain rules**: Valadier–Zălinescu
   closed convex hull formula `subdifferential_sSup_compact_eq_closure_convexHull`,
   Mordukhovich's surjective strict-Fréchet chain rule
   `innerLimitingSubdiff_comp_eq_adjoint_image_of_surjective`, and its convex subdifferential
   corollaries.
4. **Sharpness witness**: failure of equality in the limiting subdifferential chain rule when the
   linearization is not surjective
   (`not_innerLimitingSubdiff_comp_eq_adjoint_image_min_abs_finTwo`).

## Main declarations

- `VariationalAnalysis.marginalInf`, `VariationalAnalysis.marginalInf_def`,
  `VariationalAnalysis.marginalArgmin`, `VariationalAnalysis.marginalArgmin_def`,
  `VariationalAnalysis.mem_marginalArgmin_iff`,
  `VariationalAnalysis.innerHorizonSubdiff_charIndicator_eq_innerLimitingNormalCone`,
  `VariationalAnalysis.innerLimitingSubdiff_marginal_subset`,
  `VariationalAnalysis.innerLimitingSubdiff_marginal_subset_of_isLocallyLipschitzAt`.
- `VariationalAnalysis.infEDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff`,
  `VariationalAnalysis.infDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff`.
- `VariationalAnalysis.subdifferential_sSup_compact_eq_closure_convexHull`,
  `VariationalAnalysis.innerLimitingSubdiff_comp_eq_adjoint_image_of_surjective`,
  `VariationalAnalysis.subdifferential_comp_eq_adjoint_image_of_hasStrictFDerivAt`,
  `VariationalAnalysis.subdifferential_comp_eq_adjoint_image_of_surjective`.
- `VariationalAnalysis.not_innerLimitingSubdiff_comp_eq_adjoint_image_min_abs_finTwo`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma toDual_eq_innerSL' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma withLp_prod_inner {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (a₁ b₁ : H₁) (a₂ b₂ : H₂) :
    ⟪WithLp.toLp 2 (a₁, a₂), WithLp.toLp 2 (b₁, b₂)⟫_ℝ = ⟪a₁, b₁⟫_ℝ + ⟪a₂, b₂⟫_ℝ := by
  simp [WithLp.prod_inner_apply]

private lemma norm_fst_le_withLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (q : WithLp 2 (H₁ × H₂)) : ‖q.ofLp.1‖ ≤ ‖q‖ := by
  have h1 : ‖q.ofLp.1‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact abs_norm q.ofLp.1 ▸ abs_norm q ▸ Real.le_sqrt_of_sq_le h1 |> fun h ↦ by
    simpa [Real.sqrt_sq (norm_nonneg _)] using h

private lemma norm_withLp_le_add {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (x : H₁) (y : H₂) : ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  have h : ‖WithLp.toLp 2 (x, y)‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2
    nlinarith [norm_nonneg x, norm_nonneg y]
  have h1 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    at h1

private lemma norm_prod_le_withLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (q : WithLp 2 (H₁ × H₂)) : ‖q.ofLp‖ ≤ ‖q‖ :=
  max_le (norm_fst_le_withLp q) <| by
    have h2 : ‖q.ofLp.2‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

private lemma norm_withLp_le_two_mul_prod {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (p : H₁ × H₂) : ‖WithLp.toLp 2 p‖ ≤ 2 * ‖p‖ := by
  calc ‖WithLp.toLp 2 p‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_withLp_le_add p.1 p.2
    _ ≤ ‖p‖ + ‖p‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * ‖p‖ := by ring

private lemma isLocallyLowerSemicontinuousAt_of_lsc_ne_bot {H : Type*} [NormedAddCommGroup H]
    {f : H → EReal} {x : H}
    (hf_lsc : LowerSemicontinuous f) (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    IsLocallyLowerSemicontinuousAt f x :=
  hf_lsc.isLocallyLowerSemicontinuousAt hbot htop

private lemma mem_innerLimitingNormalCone_graph_iff_coderivative {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {G : H₁ → Set H₂} {x u₁ : H₁} {y u₂ : H₂} :
    WithLp.toLp 2 (u₁, u₂) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph G) (WithLp.toLp 2 (x, y)) ↔
      u₁ ∈ innerLimitingCoderivative G x y (-u₂) := by
  let Γ : Set (WithLp 2 (H₁ × H₂)) := WithLp.ofLp ⁻¹' SetValuedMap.graph G
  have hfre : ∀ (a c : H₁) (b d : H₂),
      WithLp.toLp 2 (c, d) ∈ innerFrechetNormalCone Γ (WithLp.toLp 2 (a, b)) ↔
        c ∈ innerRegularCoderivative G a b (-d) := fun a c b d ↦ by
    rw [mem_innerFrechetNormalCone_iff_exists_pos, mem_innerRegularCoderivative_iff,
      mem_regularCoderivative_iff, mem_frechetNormalCone_iff_exists_pos]
    simp only [SetValuedMap.mem_graph_iff]
    refine and_congr Iff.rfl ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ := h (ε / 2) (half_pos hε)
      refine ⟨δ / 2, half_pos hδ, fun p hp hpnorm ↦ ?_⟩
      have hqnorm : ‖WithLp.toLp 2 p - WithLp.toLp 2 (a, b)‖ < δ := by
        calc ‖WithLp.toLp 2 p - WithLp.toLp 2 (a, b)‖
            = ‖WithLp.toLp 2 (p - (a, b))‖ := rfl
          _ ≤ 2 * ‖p - (a, b)‖ := norm_withLp_le_two_mul_prod _
          _ < 2 * (δ / 2) := by linarith
          _ = δ := by ring
      have h1 := hball (WithLp.toLp 2 p) hp hqnorm
      rw [withLp_prod_inner] at h1
      change ⟪c, p.1 - a⟫_ℝ - ⟪-d, p.2 - b⟫_ℝ ≤ ε * ‖p - (a, b)‖
      rw [inner_neg_left, sub_neg_eq_add]
      calc ⟪c, p.1 - a⟫_ℝ + ⟪d, p.2 - b⟫_ℝ
          ≤ (ε / 2) * ‖WithLp.toLp 2 (p - (a, b))‖ := h1
        _ ≤ (ε / 2) * (2 * ‖p - (a, b)‖) :=
          mul_le_mul_of_nonneg_left (norm_withLp_le_two_mul_prod _) (half_pos hε).le
        _ = ε * ‖p - (a, b)‖ := by ring
    · obtain ⟨δ, hδ, hball⟩ := h ε hε
      refine ⟨δ, hδ, fun q hq hqnorm ↦ ?_⟩
      have hpnorm : ‖q.ofLp - (a, b)‖ < δ :=
        (norm_prod_le_withLp (q - WithLp.toLp 2 (a, b))).trans_lt hqnorm
      have h1 := hball q.ofLp hq hpnorm
      change ⟪c, q.ofLp.1 - a⟫_ℝ - ⟪-d, q.ofLp.2 - b⟫_ℝ ≤ ε * ‖q.ofLp - (a, b)‖ at h1
      rw [inner_neg_left, sub_neg_eq_add] at h1
      rw [show q - WithLp.toLp 2 (a, b) = WithLp.toLp 2 (q.ofLp.1 - a, q.ofLp.2 - b) from rfl,
        withLp_prod_inner]
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_prod_le_withLp (q - WithLp.toLp 2 (a, b)))
        hε.le)
  constructor
  · intro h
    rcases mem_innerLimitingNormalCone_iff_exists_seq.1 h with ⟨q, r, hqΓ, hq, hr, hcone⟩
    refine mem_innerLimitingCoderivative_iff_exists_seq.2
      ⟨fun n ↦ (q n).ofLp.1, fun n ↦ (r n).ofLp.1, fun n ↦ (q n).ofLp.2,
        fun n ↦ -(r n).ofLp.2, fun n ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := hcone n
      rw [show q n = WithLp.toLp 2 ((q n).ofLp.1, (q n).ofLp.2) from rfl,
        show r n = WithLp.toLp 2 ((r n).ofLp.1, (r n).ofLp.2) from rfl, hfre] at h0
      simpa using h0
    · exact (continuous_fst.tendsto (x, y)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous.tendsto _ |>.comp hq)
    · exact (continuous_snd.tendsto (x, y)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous.tendsto _ |>.comp hq)
    · exact ((continuous_snd.tendsto (u₁, u₂)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous.tendsto _ |>.comp hr)).neg
    · exact (continuous_fst.tendsto (u₁, u₂)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous.tendsto _ |>.comp hr)
  · intro h
    rcases mem_innerLimitingCoderivative_iff_exists_seq.1 h with
      ⟨xn, an, yn, bn, hreg, hx, hy, hb, ha⟩
    refine mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨fun n ↦ WithLp.toLp 2 (xn n, yn n), fun n ↦ WithLp.toLp 2 (an n, -(bn n)),
        fun n ↦ (hreg n).1, ?_, ?_, fun n ↦ ?_⟩
    · exact (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.tendsto _ |>.comp
        (hx.prodMk_nhds hy)
    · have hlim : Tendsto (fun n ↦ (an n, -(bn n))) atTop (𝓝 (u₁, u₂)) := by
        simpa using ha.prodMk_nhds hb.neg
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.tendsto _ |>.comp hlim
    · rw [hfre, neg_neg]
      exact hreg n

/-! ### Marginal Function Subdifferential Calculus -/

section MarginalFunction

/-- The extended-real parametric marginal infimum `marginalInf ψ G x = ⨅ y ∈ G x, ψ (x, y)`
on a product space `X × Y`. -/
noncomputable def marginalInf {X Y : Type*} (ψ : X × Y → EReal) (G : X → Set Y) (x : X) :
    EReal :=
  ⨅ y ∈ G x, ψ (x, y)

/-- Definitional unfolding of `VariationalAnalysis.marginalInf`. -/
theorem marginalInf_def {X Y : Type*} (ψ : X × Y → EReal) (G : X → Set Y) (x : X) :
    marginalInf ψ G x = ⨅ y ∈ G x, ψ (x, y) := rfl

/-- Upper bound on `marginalInf ψ G x` by any feasible point `y ∈ G x`. -/
theorem marginalInf_le_of_mem {X Y : Type*} {ψ : X × Y → EReal} {G : X → Set Y}
    {x : X} {y : Y} (hy : y ∈ G x) : marginalInf ψ G x ≤ ψ (x, y) :=
  iInf₂_le y hy

/-- The argminimum multifunction
`marginalArgmin ψ G x = {y ∈ G x | ψ (x, y) = marginalInf ψ G x}`. -/
def marginalArgmin {X Y : Type*} (ψ : X × Y → EReal) (G : X → Set Y) (x : X) : Set Y :=
  {y ∈ G x | ψ (x, y) = marginalInf ψ G x}

/-- Definitional unfolding of `VariationalAnalysis.marginalArgmin`. -/
theorem marginalArgmin_def {X Y : Type*} (ψ : X × Y → EReal) (G : X → Set Y) (x : X) :
    marginalArgmin ψ G x = {y ∈ G x | ψ (x, y) = marginalInf ψ G x} := rfl

/-- Membership characterization for `VariationalAnalysis.marginalArgmin`. -/
@[simp, grind =]
theorem mem_marginalArgmin_iff {X Y : Type*} {ψ : X × Y → EReal} {G : X → Set Y} {x : X}
    {y : Y} :
    y ∈ marginalArgmin ψ G x ↔ y ∈ G x ∧ ψ (x, y) = marginalInf ψ G x := Iff.rfl

/-- At any `x ∈ S` on a finite-dimensional real inner product space, the primal horizon
subdifferential of `charIndicator S` equals `innerLimitingNormalCone S x`. -/
theorem innerHorizonSubdiff_charIndicator_eq_innerLimitingNormalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} {x : H} (hx : x ∈ S) :
    innerHorizonSubdiff (charIndicator S) x = innerLimitingNormalCone S x := by
  classical
  have hfre : ∀ u : H,
      innerFrechetSubdiff (charIndicator S) u =
        if u ∈ S then innerFrechetNormalCone S u else ∅ := fun u ↦ by
    ext v
    by_cases hu : u ∈ S
    · have hite : (if u ∈ S then innerFrechetNormalCone S u else ∅) = innerFrechetNormalCone S u :=
        by split_ifs; rfl
      rw [hite, mem_innerFrechetSubdiff_iff_exists_pos, mem_innerFrechetNormalCone_iff_exists_pos]
      have h0 : charIndicator S u = 0 := charIndicator_of_mem hu
      refine ⟨fun ⟨_, _, h⟩ ↦ ⟨hu, fun ε hε ↦ ?_⟩,
        fun ⟨_, h⟩ ↦ ⟨by simp [h0], by simp [h0], fun ε hε ↦ ?_⟩⟩
      · obtain ⟨δ, hδ, hball⟩ := h ε hε
        refine ⟨δ, hδ, fun y hy hy_norm ↦ ?_⟩
        have h1 := hball y hy_norm
        rw [h0, charIndicator_of_mem hy, EReal.toReal_zero, zero_add, ← EReal.coe_zero,
          EReal.coe_le_coe_iff] at h1
        linarith
      · obtain ⟨δ, hδ, hball⟩ := h ε hε
        refine ⟨δ, hδ, fun y hy_norm ↦ ?_⟩
        by_cases hy : y ∈ S
        · rw [h0, charIndicator_of_mem hy, EReal.toReal_zero, zero_add, ← EReal.coe_zero,
            EReal.coe_le_coe_iff]
          linarith [hball y hy hy_norm]
        · simp [charIndicator_of_notMem hy]
    · have hite : (if u ∈ S then innerFrechetNormalCone S u else ∅) = ∅ := by
        split_ifs
        rfl
      rw [hite]
      refine iff_of_false (fun hv ↦ ?_) (Set.notMem_empty v)
      exact hv.2.1 (charIndicator_of_notMem hu)
  ext v
  rw [mem_innerHorizonSubdiff_iff]
  have hfin : charIndicator S x = 0 := charIndicator_of_mem hx
  constructor
  · rintro ⟨_, _, u, ξ, t, ht_pos, ht0, hmem, hu, _, hlim⟩
    let Φ := (InnerProductSpace.toDual ℝ H).symm
    have hmem_cone : ∀ n, Φ (t n • ξ n) ∈ innerFrechetNormalCone S (u n) := fun n ↦ by
      have hn : Φ (ξ n) ∈ innerFrechetSubdiff (charIndicator S) (u n) := by
        rw [mem_innerFrechetSubdiff_iff]
        simpa [Φ, toDual_eq_innerSL'] using hmem n
      rw [hfre (u n)] at hn
      split_ifs at hn with hun
      · have hsmul : Φ (t n • ξ n) = t n • Φ (ξ n) := map_smul Φ (t n) (ξ n)
        rw [hsmul]
        exact smul_mem_innerFrechetNormalCone (ht_pos n).le
          (by simpa [Φ, mem_innerFrechetNormalCone_iff] using hn)
      · exact False.elim (Set.notMem_empty _ hn)
    have huS : ∀ n, u n ∈ S := fun n ↦ (hmem_cone n).1
    have hΦ_lim : Tendsto (fun n ↦ Φ (t n • ξ n)) atTop (𝓝 v) := by
      have h0 := (Φ.continuous.tendsto (innerSL ℝ v)).comp hlim
      rwa [← toDual_eq_innerSL', LinearIsometryEquiv.symm_apply_apply] at h0
    exact mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨u, fun n ↦ Φ (t n • ξ n), huS, hu, hΦ_lim, hmem_cone⟩
  · intro hv
    rcases mem_innerLimitingNormalCone_iff_exists_seq.1 hv with ⟨u, w, huS, hu, hw, hcone⟩
    refine ⟨by simp [hfin], by simp [hfin], u,
      fun n ↦ innerSL ℝ (((n : ℝ) + 1) • w n),
      fun n ↦ ((n : ℝ) + 1)⁻¹,
      fun n ↦ inv_pos.2 (by positivity),
      tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ by rw [one_div]),
      fun n ↦ ?_, hu,
      tendsto_const_nhds.congr (fun n ↦ by simp [hfin, charIndicator_of_mem (huS n)]),
      ?_⟩
    · change ((n : ℝ) + 1) • w n ∈ innerFrechetSubdiff (charIndicator S) (u n)
      have hite : (if u n ∈ S then innerFrechetNormalCone S (u n) else ∅) =
          innerFrechetNormalCone S (u n) := by
        split_ifs with h'
        · rfl
        · exact False.elim (h' (huS n))
      rw [hfre (u n), hite]
      exact smul_mem_innerFrechetNormalCone (by positivity) (hcone n)
    · have heq : (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • innerSL ℝ (((n : ℝ) + 1) • w n)) =
          fun n ↦ innerSL ℝ (w n) := funext fun n ↦ by
        rw [← map_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [heq]
      exact (innerSL ℝ).continuous.tendsto v |>.comp hw

private lemma mem_innerFrechetSubdiff_marginal_add_charIndicator {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] {ψ : WithLp 2 (H₁ × H₂) → EReal} {G : H₁ → Set H₂}
    (hψ_lsc : LowerSemicontinuous ψ) {x : H₁} {y : H₂} {w : H₁}
    (hy : y ∈ marginalArgmin (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G x)
    (hw : w ∈ innerFrechetSubdiff (marginalInf (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G) x) :
    WithLp.toLp 2 (w, (0 : H₂)) ∈
      innerFrechetSubdiff
        (fun q ↦ ψ q + charIndicator (WithLp.ofLp ⁻¹' SetValuedMap.graph G) q)
        (WithLp.toLp 2 (x, y)) := by
  let ψ' : H₁ × H₂ → EReal := fun p ↦ ψ (WithLp.toLp 2 p)
  let μ : H₁ → EReal := marginalInf ψ' G
  let Γ : Set (WithLp 2 (H₁ × H₂)) := WithLp.ofLp ⁻¹' SetValuedMap.graph G
  let q₀ : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x, y)
  have hq₀Γ : q₀ ∈ Γ := hy.1
  have hq₀_eq : ψ q₀ + charIndicator Γ q₀ = μ x := by
    rw [charIndicator_of_mem hq₀Γ, add_zero]
    exact hy.2
  have hμ_fin := mem_innerFrechetSubdiff_iff_exists_pos.1 hw
  have hψ_lt : (((μ x).toReal - 1 : ℝ) : EReal) < ψ q₀ := by
    have hy2 : ψ q₀ = μ x := hy.2
    rw [hy2]
    have hμ_eq : μ x = ((μ x).toReal : EReal) := (EReal.coe_toReal hμ_fin.2.1 hμ_fin.1).symm
    have hlt : (((μ x).toReal - 1 : ℝ) : EReal) < ((μ x).toReal : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith)
    exact hlt.trans_eq hμ_eq.symm
  obtain ⟨δ', hδ', hball'⟩ :=
    Metric.mem_nhds_iff.1 (hψ_lsc.lowerSemicontinuousAt q₀ _ hψ_lt)
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨by rw [hq₀_eq]; exact hμ_fin.1, by rw [hq₀_eq]; exact hμ_fin.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hμ_fin.2.2 ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun q hq ↦ ?_⟩
  have hq_nbot : ψ q ≠ ⊥ := fun hbot ↦ by
    have hlt : (((μ x).toReal - 1 : ℝ) : EReal) < ψ q := hball' (Metric.mem_ball.2 (by
      rw [dist_eq_norm]
      exact hq.trans_le (min_le_right _ _)))
    rw [hbot] at hlt
    exact (EReal.bot_lt_coe _).not_ge hlt.le
  by_cases hqΓ : q ∈ Γ
  · rw [hq₀_eq, charIndicator_of_mem hqΓ, add_zero]
    have hq₁_norm : ‖q.ofLp.1 - x‖ < δ :=
      (norm_fst_le_withLp (q - q₀)).trans_lt (hq.trans_le (min_le_left _ _))
    have h1 := (hball q.ofLp.1 hq₁_norm).trans (marginalInf_le_of_mem hqΓ)
    have hle_real : ((μ x).toReal + ⟪WithLp.toLp 2 (w, (0 : H₂)), q - q₀⟫_ℝ - ε * ‖q - q₀‖ : ℝ) ≤
        (μ x).toReal + ⟪w, q.ofLp.1 - x⟫_ℝ - ε * ‖q.ofLp.1 - x‖ := by
      have h_in : ⟪WithLp.toLp 2 (w, (0 : H₂)), q - q₀⟫_ℝ = ⟪w, q.ofLp.1 - x⟫_ℝ := by
        rw [show q - q₀ = WithLp.toLp 2 (q.ofLp.1 - x, q.ofLp.2 - y) from rfl,
          withLp_prod_inner, inner_zero_left, add_zero]
      have h_norm : ε * ‖q.ofLp.1 - x‖ ≤ ε * ‖q - q₀‖ :=
        mul_le_mul_of_nonneg_left (norm_fst_le_withLp (q - q₀)) hε.le
      linarith
    exact (EReal.coe_le_coe_iff.2 hle_real).trans h1
  · rw [charIndicator_of_notMem hqΓ, EReal.add_top_of_ne_bot hq_nbot]
    exact le_top

private lemma innerLimitingSubdiff_charIndicator_eq_innerLimitingNormalCone' {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} {x : H} (hx : x ∈ S) :
    innerLimitingSubdiff (charIndicator S) x = innerLimitingNormalCone S x := by
  classical
  have hfre : ∀ u : H,
      innerFrechetSubdiff (charIndicator S) u =
        if u ∈ S then innerFrechetNormalCone S u else ∅ := fun u ↦ by
    ext v
    by_cases hu : u ∈ S
    · have hite : (if u ∈ S then innerFrechetNormalCone S u else ∅) = innerFrechetNormalCone S u :=
        by split_ifs; rfl
      rw [hite, mem_innerFrechetSubdiff_iff_exists_pos, mem_innerFrechetNormalCone_iff_exists_pos]
      have h0 : charIndicator S u = 0 := charIndicator_of_mem hu
      refine ⟨fun ⟨_, _, h⟩ ↦ ⟨hu, fun ε hε ↦ ?_⟩,
        fun ⟨_, h⟩ ↦ ⟨by simp [h0], by simp [h0], fun ε hε ↦ ?_⟩⟩
      · obtain ⟨δ, hδ, hball⟩ := h ε hε
        refine ⟨δ, hδ, fun y hy hy_norm ↦ ?_⟩
        have h1 := hball y hy_norm
        rw [h0, charIndicator_of_mem hy, EReal.toReal_zero, zero_add, ← EReal.coe_zero,
          EReal.coe_le_coe_iff] at h1
        linarith
      · obtain ⟨δ, hδ, hball⟩ := h ε hε
        refine ⟨δ, hδ, fun y hy_norm ↦ ?_⟩
        by_cases hy : y ∈ S
        · rw [h0, charIndicator_of_mem hy, EReal.toReal_zero, zero_add, ← EReal.coe_zero,
            EReal.coe_le_coe_iff]
          linarith [hball y hy hy_norm]
        · simp [charIndicator_of_notMem hy]
    · have hite : (if u ∈ S then innerFrechetNormalCone S u else ∅) = ∅ := by
        split_ifs
        rfl
      rw [hite]
      refine iff_of_false (fun hv ↦ ?_) (Set.notMem_empty v)
      exact hv.2.1 (charIndicator_of_notMem hu)
  ext v
  have hfin : charIndicator S x = 0 := charIndicator_of_mem hx
  rw [mem_innerLimitingSubdiff_iff_exists_seq, mem_innerLimitingNormalCone_iff_exists_seq]
  constructor
  · rintro ⟨_, _, u, d, hmem, hu, _, hlim⟩
    have hmem_cone : ∀ n, d n ∈ innerFrechetNormalCone S (u n) := fun n ↦ by
      have hn := hmem n
      rw [hfre (u n)] at hn
      split_ifs at hn with hun
      · exact hn
      · exact False.elim (Set.notMem_empty _ hn)
    exact ⟨u, d, fun n ↦ (hmem_cone n).1, hu, hlim, hmem_cone⟩
  · rintro ⟨u, d, huS, hu, hd, hcone⟩
    refine ⟨by simp [hfin], by simp [hfin], u, d, fun n ↦ ?_, hu, ?_, hd⟩
    · have hite : (if u n ∈ S then innerFrechetNormalCone S (u n) else ∅) =
          innerFrechetNormalCone S (u n) := by
        split_ifs with h'
        · rfl
        · exact False.elim (h' (huS n))
      rw [hfre (u n), hite]
      exact hcone n
    · exact tendsto_const_nhds.congr fun n ↦ by simp [hfin, charIndicator_of_mem (huS n)]

/-- **Marginal function subdifferential outer estimate** (Mordukhovich 2018 Thm. 4.1(ii),
finite-dimensional Hilbert primal form): for lower semicontinuous `ψ : WithLp 2 (H₁ × H₂) → EReal`
and a closed-graph multifunction `G : H₁ → Set H₂` whose argminimum map `M` is locally bounded
around `xBar` (and nonempty on finite values of `marginalInf`), under the horizon/coderivative
qualification condition at every `(xBar, yBar)` with `yBar ∈ M xBar`,
`innerLimitingSubdiff (marginalInf (fun p ↦ ψ (WithLp.toLp 2 p)) G) xBar ⊆
  {w | ∃ yBar ∈ M xBar, ∃ u₁ u₂,
    WithLp.toLp 2 (u₁, u₂) ∈ innerLimitingSubdiff ψ (WithLp.toLp 2 (xBar, yBar)) ∧
    w - u₁ ∈ innerLimitingCoderivative G xBar yBar u₂}`. -/
theorem innerLimitingSubdiff_marginal_subset {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {ψ : WithLp 2 (H₁ × H₂) → EReal} {G : H₁ → Set H₂} {xBar : H₁}
    (hG_cl : IsClosed (WithLp.ofLp ⁻¹' SetValuedMap.graph G : Set (WithLp 2 (H₁ × H₂))))
    (hψ_lsc : LowerSemicontinuous ψ)
    (hM_bdd : ∃ U ∈ 𝓝 xBar, ∃ R : ℝ, ∀ x ∈ U,
      (marginalInf (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G x ≠ ⊥ →
        marginalInf (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G x ≠ ⊤ →
        (marginalArgmin (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G x).Nonempty) ∧
      ∀ y ∈ marginalArgmin (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G x, ‖y‖ ≤ R)
    (hqual : ∀ yBar ∈ marginalArgmin (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G xBar,
      ∀ u₁ : H₁, ∀ u₂ : H₂,
        WithLp.toLp 2 (u₁, u₂) ∈ innerHorizonSubdiff ψ (WithLp.toLp 2 (xBar, yBar)) →
        (-u₁) ∈ innerLimitingCoderivative G xBar yBar u₂ → u₁ = 0 ∧ u₂ = 0) :
    innerLimitingSubdiff
        (fun x ↦ marginalInf (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G x) xBar ⊆
      {w : H₁ | ∃ yBar ∈ marginalArgmin (fun p : H₁ × H₂ ↦ ψ (WithLp.toLp 2 p)) G xBar,
        ∃ u₁ : H₁, ∃ u₂ : H₂,
          WithLp.toLp 2 (u₁, u₂) ∈ innerLimitingSubdiff ψ (WithLp.toLp 2 (xBar, yBar)) ∧
          w - u₁ ∈ innerLimitingCoderivative G xBar yBar u₂} := by
  let ψ' : H₁ × H₂ → EReal := fun p ↦ ψ (WithLp.toLp 2 p)
  let μ : H₁ → EReal := marginalInf ψ' G
  let M : H₁ → Set H₂ := marginalArgmin ψ' G
  let Γ : Set (WithLp 2 (H₁ × H₂)) := WithLp.ofLp ⁻¹' SetValuedMap.graph G
  obtain ⟨U₀, hU₀, R₀, hMR⟩ := hM_bdd
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 hU₀
  intro w hw
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hw
  rcases hw with ⟨hμ_bot, hμ_top, xn, wn, hfre, hxn, hval_m, hwn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hxn.eventually (Metric.ball_mem_nhds xBar (half_pos hr₀)))
  have hex_yn (n : ℕ) : xn (n + N) ∈ U₀ ∧ (M (xn (n + N))).Nonempty := by
    have hxn_U : xn (n + N) ∈ U₀ := hr₀_sub (Metric.ball_subset_ball (half_le_self hr₀.le)
      (hN (n + N) (Nat.le_add_left N n)))
    have hfin := mem_innerFrechetSubdiff_iff_exists_pos.1 (hfre (n + N))
    exact ⟨hxn_U, (hMR (xn (n + N)) hxn_U).1 hfin.1 hfin.2.1⟩
  let yn : ℕ → H₂ := fun n ↦ (hex_yn n).2.some
  have hyn_mem (n : ℕ) : yn n ∈ M (xn (n + N)) := (hex_yn n).2.some_mem
  have hyn_bd (n : ℕ) : yn n ∈ Metric.closedBall (0 : H₂) (max R₀ 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((hMR (xn (n + N)) (hex_yn n).1).2 (yn n) (hyn_mem n)).trans (le_max_left _ _)
  obtain ⟨yBar, _, φ, hφ, hyBar_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (max R₀ 0)).tendsto_subseq hyn_bd
  have hxn_sub : Tendsto (fun k ↦ xn (φ k + N)) atTop (𝓝 xBar) :=
    hxn.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hwn_sub : Tendsto (fun k ↦ wn (φ k + N)) atTop (𝓝 w) :=
    hwn.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hval_sub : Tendsto (fun k ↦ (μ (xn (φ k + N))).toReal) atTop (𝓝 (μ xBar).toReal) :=
    hval_m.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  let q_seq : ℕ → WithLp 2 (H₁ × H₂) := fun k ↦ WithLp.toLp 2 (xn (φ k + N), yn (φ k))
  let qBar : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (xBar, yBar)
  have hq_lim : Tendsto q_seq atTop (𝓝 qBar) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.tendsto _ |>.comp
      (hxn_sub.prodMk_nhds hyBar_lim)
  have hqBar_Γ : qBar ∈ Γ := hG_cl.mem_of_tendsto hq_lim
    (Eventually.of_forall fun k ↦ (hyn_mem (φ k)).1)
  have hyBar_G : yBar ∈ G xBar := hqBar_Γ
  have hμ_le_yBar : μ xBar ≤ ψ qBar := marginalInf_le_of_mem hyBar_G
  have hyBar_le_μ : ψ qBar ≤ μ xBar := by
    refine le_of_not_gt fun hgt ↦ ?_
    obtain ⟨b, hb₁, hb₂⟩ : ∃ b : ℝ, μ xBar < (b : EReal) ∧ (b : EReal) < ψ qBar := by
      have hμ_eq : μ xBar = ((μ xBar).toReal : EReal) := (EReal.coe_toReal hμ_top hμ_bot).symm
      cases hq : ψ qBar with
      | bot =>
        exact False.elim ((hμ_le_yBar.trans_eq hq).not_gt ((EReal.bot_lt_coe _).trans_le
          (by rw [hμ_eq])))
      | top =>
        refine ⟨(μ xBar).toReal + 1, ?_, EReal.coe_lt_top _⟩
        conv_lhs => rw [hμ_eq]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      | coe s =>
        have hgt' : ((μ xBar).toReal : EReal) < (s : EReal) := by
          rw [← hμ_eq, ← hq]; exact hgt
        rw [EReal.coe_lt_coe_iff] at hgt'
        refine ⟨((μ xBar).toReal + s) / 2, ?_, ?_⟩
        · conv_lhs => rw [hμ_eq]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        · rw [EReal.coe_lt_coe_iff]; linarith
    have hb₁' : (μ xBar).toReal < b := by
      have hμ_eq : μ xBar = ((μ xBar).toReal : EReal) := (EReal.coe_toReal hμ_top hμ_bot).symm
      rw [hμ_eq, EReal.coe_lt_coe_iff] at hb₁
      exact hb₁
    obtain ⟨k, hk₁, hk₂⟩ :=
      ((hq_lim.eventually (hψ_lsc.lowerSemicontinuousAt qBar (b : EReal) hb₂)).and
        (hval_sub.eventually (Iio_mem_nhds hb₁'))).exists
    have hfin := mem_innerFrechetSubdiff_iff_exists_pos.1 (hfre (φ k + N))
    have h_eq : ψ (q_seq k) = ((μ (xn (φ k + N))).toReal : EReal) :=
      (hyn_mem (φ k)).2.trans (EReal.coe_toReal hfin.2.1 hfin.1).symm
    change (b : EReal) < ψ (q_seq k) at hk₁
    rw [h_eq, EReal.coe_lt_coe_iff] at hk₁
    exact (hk₁.trans hk₂).false
  have hyBar_M : yBar ∈ M xBar := ⟨hyBar_G, le_antisymm hyBar_le_μ hμ_le_yBar⟩
  have hsum_eqBar : ψ qBar + charIndicator Γ qBar = μ xBar := by
    rw [charIndicator_of_mem hqBar_Γ, add_zero]
    exact hyBar_M.2
  have hsum_mem : WithLp.toLp 2 (w, (0 : H₂)) ∈
      innerLimitingSubdiff (fun q ↦ ψ q + charIndicator Γ q) qBar := by
    refine mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨by rw [hsum_eqBar]; exact hμ_bot, by rw [hsum_eqBar]; exact hμ_top,
        q_seq, fun k ↦ WithLp.toLp 2 (wn (φ k + N), (0 : H₂)), fun k ↦ ?_, hq_lim, ?_, ?_⟩
    · exact mem_innerFrechetSubdiff_marginal_add_charIndicator hψ_lsc (hyn_mem (φ k))
        (hfre (φ k + N))
    · have heq_val : (fun k ↦ (ψ (q_seq k) + charIndicator Γ (q_seq k)).toReal) =
          fun k ↦ (μ (xn (φ k + N))).toReal := funext fun k ↦ by
        have hmem_k : q_seq k ∈ Γ := (hyn_mem (φ k)).1
        rw [charIndicator_of_mem hmem_k, add_zero]
        exact congrArg EReal.toReal (hyn_mem (φ k)).2
      rw [heq_val, hsum_eqBar]
      exact hval_sub
    · have hlim : Tendsto (fun k ↦ (wn (φ k + N), (0 : H₂))) atTop (𝓝 (w, (0 : H₂))) :=
        hwn_sub.prodMk_nhds tendsto_const_nhds
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.tendsto _ |>.comp hlim
  have hψ_loc : IsLocallyLowerSemicontinuousAt ψ qBar :=
    isLocallyLowerSemicontinuousAt_of_lsc_ne_bot hψ_lsc
      (by change ψ' (xBar, yBar) ≠ ⊥; rw [hyBar_M.2]; exact hμ_bot)
      (by change ψ' (xBar, yBar) ≠ ⊤; rw [hyBar_M.2]; exact hμ_top)
  have hΓ_loc : IsLocallyLowerSemicontinuousAt (charIndicator Γ) qBar :=
    isLocallyLowerSemicontinuousAt_charIndicator hqBar_Γ
      ⟨1, zero_lt_one, hG_cl.inter Metric.isClosed_closedBall⟩
  have hqual_sum : ∀ v : WithLp 2 (H₁ × H₂),
      v ∈ innerHorizonSubdiff ψ qBar → -v ∈ innerHorizonSubdiff (charIndicator Γ) qBar →
      v = 0 := fun v hv₁ hv₂ ↦ by
    rw [innerHorizonSubdiff_charIndicator_eq_innerLimitingNormalCone hqBar_Γ] at hv₂
    have hneg : WithLp.toLp 2 (-v.ofLp.1, -v.ofLp.2) = -v := rfl
    rw [← hneg, mem_innerLimitingNormalCone_graph_iff_coderivative, neg_neg] at hv₂
    have hv_eq : WithLp.toLp 2 (v.ofLp.1, v.ofLp.2) = v := rfl
    have h0 := hqual yBar hyBar_M v.ofLp.1 v.ofLp.2 (hv_eq.symm ▸ hv₁) hv₂
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).injective (Prod.ext h0.1 h0.2)
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_sum⟩ :=
    innerLimitingSubdiff_add_subset_of_innerHorizonSubdiff hψ_loc hΓ_loc hqual_sum hsum_mem
  rw [innerLimitingSubdiff_charIndicator_eq_innerLimitingNormalCone' hqBar_Γ] at hp₂
  have hp₂_eq : WithLp.toLp 2 (p₂.ofLp.1, p₂.ofLp.2) = p₂ := rfl
  rw [← hp₂_eq, mem_innerLimitingNormalCone_graph_iff_coderivative] at hp₂
  have hw₁ : p₁.ofLp.1 + p₂.ofLp.1 = w := by
    have h := congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ z.ofLp.1) hp_sum
    simpa using h
  have hw₂ : p₁.ofLp.2 + p₂.ofLp.2 = 0 := by
    have h := congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ z.ofLp.2) hp_sum
    simpa using h
  have hp₂_fst : p₂.ofLp.1 = w - p₁.ofLp.1 := eq_sub_of_add_eq' hw₁
  have hp₂_snd : -p₂.ofLp.2 = p₁.ofLp.2 := by
    have h0 : p₁.ofLp.2 = -p₂.ofLp.2 := eq_neg_of_add_eq_zero_left hw₂
    exact h0.symm
  rw [hp₂_fst, hp₂_snd] at hp₂
  exact ⟨yBar, hyBar_M, p₁.ofLp.1, p₁.ofLp.2, hp₁, hp₂⟩

/-- Convenience specialization of `innerLimitingSubdiff_marginal_subset` for a locally Lipschitz
real-valued objective `(fun p ↦ (ψ p : EReal))`, where `innerHorizonSubdiff` collapses to `{0}`
and the horizon qualification holds automatically. -/
theorem innerLimitingSubdiff_marginal_subset_of_isLocallyLipschitzAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {ψ : WithLp 2 (H₁ × H₂) → ℝ} {G : H₁ → Set H₂} {xBar : H₁}
    (hG_cl : IsClosed (WithLp.ofLp ⁻¹' SetValuedMap.graph G : Set (WithLp 2 (H₁ × H₂))))
    (hψ_cont : Continuous ψ)
    (hM_bdd : ∃ U ∈ 𝓝 xBar, ∃ R : ℝ, ∀ x ∈ U,
      (marginalInf (fun p : H₁ × H₂ ↦ (ψ (WithLp.toLp 2 p) : EReal)) G x ≠ ⊥ →
        marginalInf (fun p : H₁ × H₂ ↦ (ψ (WithLp.toLp 2 p) : EReal)) G x ≠ ⊤ →
        (marginalArgmin (fun p : H₁ × H₂ ↦ (ψ (WithLp.toLp 2 p) : EReal)) G x).Nonempty) ∧
      ∀ y ∈ marginalArgmin (fun p : H₁ × H₂ ↦ (ψ (WithLp.toLp 2 p) : EReal)) G x, ‖y‖ ≤ R)
    (hψ_lip : ∀ yBar ∈
      marginalArgmin (fun p : H₁ × H₂ ↦ (ψ (WithLp.toLp 2 p) : EReal)) G xBar,
      IsLocallyLipschitzAt ψ (WithLp.toLp 2 (xBar, yBar))) :
    innerLimitingSubdiff
        (fun x ↦ marginalInf (fun p : H₁ × H₂ ↦ (ψ (WithLp.toLp 2 p) : EReal)) G x) xBar ⊆
      {w : H₁ | ∃ yBar ∈
          marginalArgmin (fun p : H₁ × H₂ ↦ (ψ (WithLp.toLp 2 p) : EReal)) G xBar,
        ∃ u₁ : H₁, ∃ u₂ : H₂,
          WithLp.toLp 2 (u₁, u₂) ∈
            innerLimitingSubdiff (fun q ↦ (ψ q : EReal)) (WithLp.toLp 2 (xBar, yBar)) ∧
          w - u₁ ∈ innerLimitingCoderivative G xBar yBar u₂} := by
  refine innerLimitingSubdiff_marginal_subset hG_cl
    (continuous_coe_real_ereal.comp hψ_cont).lowerSemicontinuous hM_bdd ?_
  intro yBar hyBar u₁ u₂ hu₁₂ _
  have hcol : innerHorizonSubdiff (fun q ↦ (ψ q : EReal)) (WithLp.toLp 2 (xBar, yBar)) = {0} := by
    ext v
    rw [mem_innerHorizonSubdiff_iff,
      horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt (hψ_lip yBar hyBar),
      mem_singleton_iff, mem_singleton_iff]
    refine ⟨fun h ↦ ext_inner_right ℝ fun y ↦ by
        simpa [innerSL_apply_apply] using DFunLike.congr_fun h y,
      fun h ↦ by simp [h]⟩
  change WithLp.toLp 2 (u₁, u₂) ∈
    innerHorizonSubdiff (fun q ↦ (ψ q : EReal)) (WithLp.toLp 2 (xBar, yBar)) at hu₁₂
  rw [hcol, mem_singleton_iff] at hu₁₂
  exact ⟨congrArg (fun q : WithLp 2 (H₁ × H₂) ↦ q.ofLp.1) hu₁₂,
    congrArg (fun q : WithLp 2 (H₁ × H₂) ↦ q.ofLp.2) hu₁₂⟩

end MarginalFunction

/-! ### Fréchet-Subdifferential Global Linear Error Bound -/

section FrechetErrorBound

private lemma lowerSemicontinuous_max_zero {H : Type*} [TopologicalSpace H] {φ : H → EReal}
    (hφ : LowerSemicontinuous φ) : LowerSemicontinuous (fun z ↦ max (φ z) 0) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  have heq : (fun z ↦ max (φ z) 0) ⁻¹' Set.Ioi a =
      (φ ⁻¹' Set.Ioi a) ∪ {z : H | a < 0} := by
    ext z; simp [lt_max_iff]
  rw [heq]
  exact (hφ.isOpen_preimage a).union (by by_cases h : a < 0 <;> simp [h])

private lemma lsc_add_coe_global {α : Type*} [TopologicalSpace α] {f : α → EReal} {g : α → ℝ}
    (hf : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change a < f x + (g x : EReal) at hx
  rcases eq_or_ne (f x) ⊤ with htop | hntop
  · cases a using EReal.rec with
    | bot =>
      refine Filter.Eventually.of_forall fun y ↦ ?_
      change (⊥ : EReal) < f y + (g y : EReal)
      cases hfy : f y with
      | bot => exact False.elim (hf_bot y hfy)
      | top => rw [EReal.top_add_coe]; exact (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
      | coe r => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
    | top => rw [htop, EReal.top_add_coe] at hx; exact False.elim (lt_irrefl _ hx)
    | coe a₀ =>
      let M : ℝ := a₀ + 1 - g x
      have hM : (M : EReal) < f x := htop ▸ EReal.coe_lt_top M
      filter_upwards [hf.lowerSemicontinuousAt x (M : EReal) hM,
        hg.continuousAt.tendsto (Ioi_mem_nhds (sub_lt_self (g x) zero_lt_one))] with y hyf hyg
      change (a₀ : EReal) < f y + (g y : EReal)
      cases hfy : f y with
      | bot => exact False.elim (hf_bot y hfy)
      | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top a₀
      | coe r =>
        change (M : EReal) < f y at hyf
        rw [hfy, EReal.coe_lt_coe_iff] at hyf
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        have hg_lt : g x - 1 < g y := hyg
        dsimp [M] at hyf; linarith
  · have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hntop (hf_bot x)).symm
    obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < (f x).toReal + g x := by
      cases a using EReal.rec with
      | bot => exact ⟨(f x).toReal + g x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => rw [hfx_eq, ← EReal.coe_add] at hx; exact False.elim (not_top_lt hx)
      | coe a₀ =>
        rw [hfx_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx
        exact ⟨(a₀ + ((f x).toReal + g x)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let τ : ℝ := ((f x).toReal + g x - b) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith
    have hf_lt : (((f x).toReal - τ : ℝ) : EReal) < f x := by
      conv_rhs => rw [hfx_eq]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    filter_upwards [hf.lowerSemicontinuousAt x _ hf_lt,
      hg.continuousAt.tendsto (Ioi_mem_nhds (sub_lt_self (g x) hτ))] with y hyf hyg
    change a < f y + (g y : EReal)
    cases hfy : f y with
    | bot => exact False.elim (hf_bot y hfy)
    | top => rw [EReal.top_add_coe]; exact hab.trans (EReal.coe_lt_top b)
    | coe r =>
      change (((f x).toReal - τ : ℝ) : EReal) < f y at hyf
      rw [hfy, EReal.coe_lt_coe_iff] at hyf
      have hg_lt : g x - τ < g y := hyg
      exact hab.trans (EReal.coe_lt_coe_iff.2 (by dsimp [τ] at *; linarith))

/-- **Finite-dimensional Fréchet-subdifferential global linear error bound** (Ioffe 2000 Ch. 3
Prop. 1): if `φ : H → EReal` is lower semicontinuous on `H`, never takes `⊥`, is finite at some
`x₀`, and satisfies `∀ x, 0 < φ x → ∀ v ∈ innerFrechetSubdiff φ x, γ ≤ ‖v‖` for `γ > 0`, then
`{z | φ z ≤ 0}.Nonempty` and `(Metric.infEDist x {z | φ z ≤ 0}).toEReal ≤ max (φ x) 0 / γ` for
every `x : H`. -/
theorem infEDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} (hφ_lsc : LowerSemicontinuous φ) (hφ_nbot : ∀ x, φ x ≠ ⊥)
    (hφ_proper : ∃ x₀, φ x₀ < ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hslope : ∀ x, (0 : EReal) < φ x → ∀ v ∈ innerFrechetSubdiff φ x, γ ≤ ‖v‖) :
    {z : H | φ z ≤ 0}.Nonempty ∧
      ∀ x : H, (Metric.infEDist x {z : H | φ z ≤ 0}).toEReal ≤
        max (φ x) 0 / (γ : EReal) := by
  let S : Set H := {z : H | φ z ≤ 0}
  have hstep : ∀ (x : H) (_hx : φ x < ⊤) (γ' : ℝ) (_hγ' : 0 < γ') (_hγ'_lt : γ' < γ),
      ∃ y ∈ S, γ' * ‖y - x‖ ≤ (max (φ x) 0).toReal := by
    intro x hx_lt γ' hγ' hγ'_lt
    let m₀ : ℝ := (max (φ x) 0).toReal
    have hm₀_nn : 0 ≤ m₀ := EReal.toReal_nonneg (le_max_right _ _)
    have hm₀_top : max (φ x) 0 ≠ ⊤ := by simp [hx_lt.ne]
    have hm₀_bot : max (φ x) 0 ≠ ⊥ :=
      ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (le_max_right _ _))
    have hm₀_eq : max (φ x) 0 = (m₀ : EReal) := (EReal.coe_toReal hm₀_top hm₀_bot).symm
    let R : ℝ := (m₀ + 1) / γ' + 1
    have hR : 0 < R := by positivity
    let B : Set H := Metric.closedBall x R
    let F : H → EReal := fun z ↦ max (φ z) 0 + ((γ' * ‖z - x‖ : ℝ) : EReal)
    have hF_lsc : LowerSemicontinuous F :=
      lsc_add_coe_global (lowerSemicontinuous_max_zero hφ_lsc)
        (fun z ↦ ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (le_max_right _ _)))
        (continuous_const.mul (continuous_id.sub continuous_const).norm)
    obtain ⟨y, hyB, hy_min⟩ := (hF_lsc.lowerSemicontinuousOn B).exists_isMinOn
      ⟨x, Metric.mem_closedBall_self hR.le⟩ (isCompact_closedBall x R)
    have hy_le_x : F y ≤ (m₀ : EReal) := by
      have h1 := hy_min (Metric.mem_closedBall_self hR.le)
      simpa [F, hm₀_eq] using h1
    have hy_norm_le : γ' * ‖y - x‖ ≤ m₀ := by
      have hnn : (0 : EReal) ≤ max (φ y) 0 := le_max_right _ _
      have h2 : ((γ' * ‖y - x‖ : ℝ) : EReal) ≤ (m₀ : EReal) := by
        calc ((γ' * ‖y - x‖ : ℝ) : EReal) = 0 + ((γ' * ‖y - x‖ : ℝ) : EReal) := (zero_add _).symm
          _ ≤ max (φ y) 0 + ((γ' * ‖y - x‖ : ℝ) : EReal) := add_le_add hnn le_rfl
          _ = F y := rfl
          _ ≤ (m₀ : EReal) := hy_le_x
      exact EReal.coe_le_coe_iff.1 h2
    have hy_lt_R : ‖y - x‖ < R := by
      have h1 : ‖y - x‖ ≤ m₀ / γ' := (le_div_iff₀ hγ').2 (by linarith)
      have h2 : m₀ / γ' < (m₀ + 1) / γ' := div_lt_div_of_pos_right (by linarith) hγ'
      dsimp [R]; linarith
    by_cases hyS : y ∈ S
    · exact ⟨y, hyS, hy_norm_le⟩
    · exfalso
      have hy_pos : (0 : EReal) < φ y := not_le.1 hyS
      have hy_ntop : φ y ≠ ⊤ := fun htop ↦ by
        have h1 := hy_le_x
        have htop' : F y = ⊤ := by
          dsimp [F]
          rw [htop, max_eq_left le_top]
          exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
        rw [htop'] at h1
        exact EReal.coe_ne_top m₀ (top_le_iff.1 h1)
      have hy_real_pos : 0 < (φ y).toReal := by
        have h0 := hy_pos
        rw [← EReal.coe_toReal hy_ntop (hφ_nbot y), ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h0
        exact h0
      let γ'' : ℝ := (γ' + γ) / 2
      have hγ'_lt_γ'' : γ' < γ'' := by dsimp [γ'']; linarith
      have hγ''_lt_γ : γ'' < γ := by dsimp [γ'']; linarith
      have hγ''_pos : 0 < γ'' := by linarith
      obtain ⟨δ₁, hδ₁, hball₁⟩ :=
        Metric.mem_nhds_iff.1 ((hφ_lsc.isOpen_preimage 0).mem_nhds hy_pos)
      let r : ℝ := min (δ₁ / 2) ((R - ‖y - x‖) / 2)
      have hr_pos : 0 < r := lt_min (half_pos hδ₁) (half_pos (sub_pos.2 hy_lt_R))
      have hball_S_pos : ∀ z ∈ Metric.closedBall y r, (0 : EReal) < φ z := fun z hz ↦
        hball₁ (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
          ((min_le_left _ _).trans_lt (half_lt_self hδ₁))))
      have hball_B : ∀ z ∈ Metric.closedBall y r, z ∈ B := fun z hz ↦
        Metric.mem_closedBall.2 <| by
          have hz' : ‖z - y‖ ≤ (R - ‖y - x‖) / 2 := by
            rw [← dist_eq_norm]
            exact (Metric.mem_closedBall.1 hz).trans (min_le_right _ _)
          have h1 : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub z y x
          rw [dist_eq_norm]
          linarith [sub_pos.2 hy_lt_R]
      have hloc_ek : ∀ z ∈ Metric.closedBall y r,
          ((φ y).toReal : EReal) ≤ φ z + ((γ' * ‖z - y‖ : ℝ) : EReal) := fun z hz ↦ by
        have hmin := hy_min (hball_B z hz)
        have hzy_pos : (0 : EReal) < φ z := hball_S_pos z hz
        dsimp [F] at hmin
        rw [max_eq_left hy_pos.le, max_eq_left hzy_pos.le] at hmin
        cases hfz : φ z with
        | bot => exact False.elim (hφ_nbot z hfz)
        | top => rw [EReal.top_add_coe]; exact le_top
        | coe s =>
          rw [← EReal.coe_toReal hy_ntop (hφ_nbot y), hfz] at hmin
          have hmin' : (φ y).toReal + γ' * ‖y - x‖ ≤ s + γ' * ‖z - x‖ := by
            simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hmin
          have hreal : (φ y).toReal ≤ s + γ' * ‖z - y‖ := by
            have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub z y x
            have hprod : γ' * ‖z - x‖ ≤ γ' * (‖z - y‖ + ‖y - x‖) :=
              mul_le_mul_of_nonneg_left htri hγ'.le
            linarith
          simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using hreal
      let β : ℝ := min 1 (((γ'' - γ') * r) / (2 * γ''))
      have hβ_pos : 0 < β := lt_min zero_lt_one (by positivity)
      let θ : H → ℝ := fun z ↦ Real.sqrt (‖z - y‖ ^ 2 + β ^ 2)
      have hθ_pos : ∀ z, 0 < θ z := fun z ↦
        Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ_pos))
      let G : H → EReal := fun z ↦ φ z + ((γ'' * θ z : ℝ) : EReal)
      have hθ_cont : Continuous θ :=
        (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).sqrt
      have hG_lsc : LowerSemicontinuous G :=
        lsc_add_coe_global hφ_lsc hφ_nbot (continuous_const.mul hθ_cont)
      obtain ⟨z₀, hz₀_cb, hz₀_min⟩ :=
        (hG_lsc.lowerSemicontinuousOn (Metric.closedBall y r)).exists_isMinOn
          ⟨y, Metric.mem_closedBall_self hr_pos.le⟩ (isCompact_closedBall y r)
      have hz₀_val : G z₀ ≤ G y := hz₀_min (Metric.mem_closedBall_self hr_pos.le)
      have hz₀_ntop : φ z₀ ≠ ⊤ := fun htop ↦ by
        have hGy : G y = (((φ y).toReal + γ'' * β : ℝ) : EReal) := by
          dsimp [G, θ]
          rw [sub_self, norm_zero, sq, zero_mul, zero_add, Real.sqrt_sq hβ_pos.le,
            ← EReal.coe_toReal hy_ntop (hφ_nbot y)]
          norm_cast
        have hGz₀ : G z₀ = ⊤ := by
          dsimp [G]; rw [htop]; exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
        rw [hGy, hGz₀] at hz₀_val
        exact EReal.coe_ne_top _ (top_le_iff.1 hz₀_val)
      have hz₀_ball : z₀ ∈ Metric.ball y r := by
        refine Metric.mem_ball.2 (lt_of_not_ge fun hge ↦ ?_)
        rw [dist_eq_norm] at hge
        have hθ_ge : r ≤ θ z₀ := by
          have h1 : r ^ 2 ≤ ‖z₀ - y‖ ^ 2 + β ^ 2 := by nlinarith [sq_nonneg β]
          simpa [Real.sqrt_sq hr_pos.le] using Real.sqrt_le_sqrt h1
        have hz₀_ek := hloc_ek z₀ hz₀_cb
        rw [← EReal.coe_toReal hz₀_ntop (hφ_nbot z₀), ← EReal.coe_add, EReal.coe_le_coe_iff]
          at hz₀_ek
        have hG_real : (φ z₀).toReal + γ'' * θ z₀ ≤ (φ y).toReal + γ'' * β := by
          have h1 := hz₀_val
          dsimp [G] at h1
          have hθy : θ y = β := by simp [θ, Real.sqrt_sq hβ_pos.le]
          rw [hθy, ← EReal.coe_toReal hz₀_ntop (hφ_nbot z₀),
            ← EReal.coe_toReal hy_ntop (hφ_nbot y)] at h1
          simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using h1
        have hz₀_norm_le : ‖z₀ - y‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz₀_cb
        have hβ_bd : γ'' * β ≤ (γ'' - γ') * r / 2 := by
          have h1 : β ≤ ((γ'' - γ') * r) / (2 * γ'') := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_left h1 hγ''_pos.le
          calc γ'' * β ≤ γ'' * (((γ'' - γ') * r) / (2 * γ'')) := h2
            _ = (γ'' - γ') * r / 2 := by field_simp [hγ''_pos.ne']
        have hr_le : (φ z₀).toReal + γ'' * r ≤ (φ z₀).toReal + γ' * r + (γ'' - γ') * r / 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hθ_ge hγ''_pos.le,
            mul_le_mul_of_nonneg_left hz₀_norm_le hγ'.le]
        have hpos_gap : 0 < (γ'' - γ') * r := mul_pos (sub_pos.2 hγ'_lt_γ'') hr_pos
        linarith
      let g₀ : H := (γ'' / θ z₀) • (z₀ - y)
      have hg₀_norm : ‖g₀‖ ≤ γ'' := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hγ''_pos (hθ_pos z₀)).le, div_mul_eq_mul_div,
          div_le_iff₀ (hθ_pos z₀)]
        have hle : ‖z₀ - y‖ ≤ θ z₀ := by
          have h1 : ‖z₀ - y‖ ^ 2 ≤ ‖z₀ - y‖ ^ 2 + β ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
          simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h1
        exact mul_le_mul_of_nonneg_left hle hγ''_pos.le
      have hderiv_θ : HasFDerivAt (fun z ↦ γ'' * θ z) (innerSL ℝ g₀) z₀ := by
        have hsq : HasFDerivAt (fun z ↦ ‖z - y‖ ^ 2 + β ^ 2)
            ((2 : ℝ) • innerSL ℝ (z₀ - y)) z₀ := by
          have h1 := ((hasStrictFDerivAt_norm_sq (z₀ - y)).hasFDerivAt.comp z₀
            ((hasFDerivAt_id z₀).sub_const y)).add_const (β ^ 2)
          exact h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp)
        have hsqrt := (Real.hasDerivAt_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos hβ_pos)).ne').comp_hasFDerivAt z₀ hsq
        refine (hsqrt.const_mul γ'').congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, g₀, real_inner_smul_left]
        dsimp [θ]
        field_simp [(hθ_pos z₀).ne']
      have hz₀_fre : -g₀ ∈ innerFrechetSubdiff φ z₀ := by
        rw [mem_innerFrechetSubdiff_iff_exists_pos]
        refine ⟨hφ_nbot z₀, hz₀_ntop, fun ε hε ↦ ?_⟩
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1
          (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₀_ball)
            (hderiv_θ.isLittleO.bound hε))
        refine ⟨δ₂, hδ₂, fun z hz ↦ ?_⟩
        obtain ⟨hz_r, hz_err⟩ := hball₂ (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
        have hz_min := hz₀_min (Metric.ball_subset_closedBall hz_r)
        cases hfz : φ z with
        | bot => exact False.elim (hφ_nbot z hfz)
        | top => exact le_top
        | coe s =>
          dsimp [G] at hz_min
          rw [hfz, ← EReal.coe_toReal hz₀_ntop (hφ_nbot z₀)] at hz_min
          have hz_min' : (φ z₀).toReal + γ'' * θ z₀ ≤ s + γ'' * θ z := by
            simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hz_min
          change ‖γ'' * θ z - γ'' * θ z₀ - (innerSL ℝ g₀) (z - z₀)‖ ≤ ε * ‖z - z₀‖ at hz_err
          rw [Real.norm_eq_abs, innerSL_apply_apply] at hz_err
          rw [EReal.coe_le_coe_iff, inner_neg_left]
          linarith [(abs_le.1 hz_err).2]
      have h_ge := hslope z₀ (hball_S_pos z₀ hz₀_cb) (-g₀) hz₀_fre
      rw [norm_neg] at h_ge
      linarith
  obtain ⟨x₀, hx₀⟩ := hφ_proper
  obtain ⟨z₀, hz₀, -⟩ := hstep x₀ hx₀ (γ / 2) (half_pos hγ) (half_lt_self hγ)
  have hSne : S.Nonempty := ⟨z₀, hz₀⟩
  refine ⟨hSne, fun x ↦ ?_⟩
  rcases eq_or_ne (φ x) ⊤ with hx_top | hx_ntop
  · rw [hx_top, max_eq_left le_top]
    have htop_div : (⊤ : EReal) / (γ : EReal) = ⊤ := by
      change (⊤ : EReal) * (γ : EReal)⁻¹ = ⊤
      rw [← EReal.coe_inv, EReal.top_mul_of_pos (EReal.coe_pos.2 (inv_pos.2 hγ))]
    rw [htop_div]
    exact le_top
  · have hx_lt : φ x < ⊤ := lt_top_iff_ne_top.2 hx_ntop
    have hinf_le : Metric.infDist x S ≤ (max (φ x) 0).toReal / γ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let m₀ : ℝ := (max (φ x) 0).toReal
      have hm₀_nn : 0 ≤ m₀ := EReal.toReal_nonneg (le_max_right _ _)
      have hlim : Tendsto (fun k : ℕ ↦ m₀ / (γ * ((k : ℝ) + 1) / ((k : ℝ) + 2)))
          atTop (𝓝 (m₀ / γ)) := by
        have hden : Tendsto (fun k : ℕ ↦ γ * (((k : ℝ) + 1) / ((k : ℝ) + 2))) atTop (𝓝 γ) := by
          have hk : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
            have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
                fun k : ℕ ↦ 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := funext fun k ↦ by
              have hne : (k : ℝ) + 2 ≠ 0 := by positivity
              push_cast; field_simp [hne]; ring
            rw [heq]
            have hinv : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            simpa using tendsto_const_nhds.sub hinv
          simpa using tendsto_const_nhds.mul hk
        have hden' : Tendsto (fun k : ℕ ↦ γ * ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 γ) :=
          hden.congr fun k ↦ by ring
        exact tendsto_const_nhds.div hden' hγ.ne'
      obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right (m₀ / γ) hε))).exists
      let γ' : ℝ := γ * ((k : ℝ) + 1) / ((k : ℝ) + 2)
      have hγ'_pos : 0 < γ' := by positivity
      have hγ'_lt : γ' < γ := by
        dsimp [γ']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      obtain ⟨y, hyS, hy_norm⟩ := hstep x hx_lt γ' hγ'_pos hγ'_lt
      have h1 : Metric.infDist x S ≤ ‖y - x‖ := by
        rw [← dist_eq_norm, dist_comm]
        exact Metric.infDist_le_dist_of_mem hyS
      have h2 : ‖y - x‖ ≤ m₀ / γ' := (le_div_iff₀ hγ'_pos).2 (by linarith)
      exact h1.trans (h2.trans (le_of_lt hk))
    have hed : (Metric.infEDist x S).toEReal = (Metric.infDist x S : EReal) := by
      have hntop : Metric.infEDist x S ≠ ⊤ := Metric.infEDist_ne_top hSne
      cases h : Metric.infEDist x S with
      | top => exact False.elim (hntop h)
      | coe r =>
        change ((r : ℝ≥0∞).toEReal) = (Metric.infDist x S : EReal)
        rw [Metric.infDist, h]
        rfl
    have hmax_div : max (φ x) 0 / (γ : EReal) = ((max (φ x) 0).toReal / γ : ℝ) := by
      have htop' : max (φ x) 0 ≠ ⊤ := by simp [hx_ntop]
      have hbot' : max (φ x) 0 ≠ ⊥ :=
        ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (le_max_right _ _))
      conv_lhs => rw [← EReal.coe_toReal htop' hbot', ← EReal.coe_div]
    rw [hed, hmax_div, EReal.coe_le_coe_iff]
    exact hinf_le

/-- Real-valued version of `infEDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff` when
`φ x < ⊤`. -/
theorem infDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : H → EReal} (hφ_lsc : LowerSemicontinuous φ) (hφ_nbot : ∀ x, φ x ≠ ⊥)
    (hφ_proper : ∃ x₀, φ x₀ < ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hslope : ∀ x, (0 : EReal) < φ x → ∀ v ∈ innerFrechetSubdiff φ x, γ ≤ ‖v‖)
    {x : H} (hx_top : φ x < ⊤) :
    Metric.infDist x {z : H | φ z ≤ 0} ≤ max (φ x).toReal 0 / γ := by
  have h1 := infEDist_sublevel_le_div_of_forall_mem_innerFrechetSubdiff hφ_lsc hφ_nbot hφ_proper
    hγ hslope
  have h2 := h1.2 x
  have hed : (Metric.infEDist x {z : H | φ z ≤ 0}).toEReal =
      (Metric.infDist x {z : H | φ z ≤ 0} : EReal) := by
    have hntop : Metric.infEDist x {z : H | φ z ≤ 0} ≠ ⊤ := Metric.infEDist_ne_top h1.1
    cases h : Metric.infEDist x {z : H | φ z ≤ 0} with
    | top => exact False.elim (hntop h)
    | coe r =>
      change ((r : ℝ≥0∞).toEReal) = (Metric.infDist x {z : H | φ z ≤ 0} : EReal)
      rw [Metric.infDist, h]
      rfl
  have hmax_eq : max (φ x) 0 = (max (φ x).toReal 0 : ℝ) := by
    have hfx_eq : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx_top.ne (hφ_nbot x)).symm
    rcases le_total (φ x).toReal 0 with hle | hge
    · rw [max_eq_right (hfx_eq ▸ EReal.coe_le_coe_iff.2 hle), max_eq_right hle, EReal.coe_zero]
    · rw [max_eq_left (hfx_eq ▸ EReal.coe_le_coe_iff.2 hge), max_eq_left hge, ← hfx_eq]
  rw [hed, hmax_eq, ← EReal.coe_div, EReal.coe_le_coe_iff] at h2
  exact h2

end FrechetErrorBound

/-! ### Compact-Parameter Convex Supremum and Surjective Smooth Chain Rules -/

section CompactSupAndChain

/-- **Valadier–Zălinescu compact-parameter convex supremum subdifferential formula** (Zălinescu
Thm. 2.4.18, finite-dimensional Hilbert form): for a nonempty compact parameter set `Z` in a
topological space `α`, if `g : H → α → ℝ` is convex on `Set.univ` in `x` for every `z ∈ Z` and
continuous in `z ∈ Z` for every `x : H`, then
`TauCeti.subdifferential (innerₗ H) (fun x ↦ (sSup ((fun z ↦ g x z) '' Z) : EReal)) xBar =
  closure (convexHull ℝ (⋃ z ∈ {z ∈ Z | g xBar z = sSup ((fun w ↦ g xBar w) '' Z)},
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (g x z : EReal)) xBar))`. -/
theorem subdifferential_sSup_compact_eq_closure_convexHull {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Z : Set α} (hZ_ne : Z.Nonempty) (hZ_comp : IsCompact Z)
    {g : H → α → ℝ} {xBar : H}
    (hconv : ∀ z ∈ Z, ConvexOn ℝ Set.univ (fun x ↦ g x z))
    (hcont : ∀ x : H, ContinuousOn (fun z ↦ g x z) Z) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ((sSup ((fun z ↦ g x z) '' Z) : ℝ) : EReal))
        xBar =
      closure (convexHull ℝ
        (⋃ z ∈ {z ∈ Z | g xBar z = sSup ((fun w ↦ g xBar w) '' Z)},
          TauCeti.subdifferential (innerₗ H) (fun x ↦ (g x z : EReal)) xBar)) := by
  let Φ : α → H → ℝ := fun z x ↦ g x z
  have hsup_eq : ∀ x : H, sSup ((fun z ↦ g x z) '' Z) = Optimization.supEnvelope Z Φ x :=
    fun x ↦ by rw [Optimization.supEnvelope_def]
  have hact_eq :
      {z ∈ Z | g xBar z = sSup ((fun w ↦ g xBar w) '' Z)} = Optimization.activeSupSet Z Φ xBar := by
    ext z; simp [Optimization.activeSupSet_def, hsup_eq xBar, Φ]
  have hdan := Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull
    hZ_ne hZ_comp hconv hcont xBar
  have hfun : (fun x ↦ ((sSup ((fun z ↦ g x z) '' Z) : ℝ) : EReal)) =
      fun x ↦ (Optimization.supEnvelope Z Φ x : EReal) :=
    funext fun x ↦ congrArg Real.toEReal (hsup_eq x)
  rw [hfun, hdan, hact_eq]
  let f := Optimization.supEnvelope Z Φ
  let U := ⋃ z ∈ Optimization.activeSupSet Z Φ xBar,
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ z x : EReal)) xBar
  have hconv_f : ConvexOn ℝ Set.univ f :=
    Optimization.convexOn_supEnvelope convex_univ hZ_ne hZ_comp hconv fun x _ ↦ hcont x
  have hf_cont : Continuous f :=
    Optimization.continuous_supEnvelope hZ_ne hZ_comp hconv hcont
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.continuousAt_iff.1 (hf_cont.continuousAt (x := xBar)) 1 zero_lt_one
  have hcl : IsClosed (convexHull ℝ U) := by
    have hK : IsCompact (convexHull ℝ U) := by
      have hK_cl : IsClosed U := by
        rw [← closure_subset_iff_isClosed]; intro g₀ hg₀
        have hF_ne : (𝓝 g₀ ⊓ 𝓟 U).NeBot := mem_closure_iff_clusterPt.1 hg₀
        let 𝓕' : Filter U := Filter.comap Subtype.val (𝓝 g₀ ⊓ 𝓟 U)
        have hF'_ne : 𝓕'.NeBot := Filter.comap_neBot_iff.2 fun {t} ht ↦ by
          obtain ⟨w, hwt, hwU⟩ := hF_ne.nonempty_of_mem
            (Filter.inter_mem ht (Filter.mem_inf_of_right (Filter.mem_principal_self U)))
          exact ⟨⟨w, hwU⟩, hwt⟩
        have hsel_ex : ∀ u : U, ∃ p ∈ Optimization.activeSupSet Z Φ xBar,
            u.1 ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ p x : EReal)) xBar := fun u ↦
          let ⟨p, hp, hsub⟩ := Set.mem_iUnion₂.1 u.2; ⟨p, hp, hsub⟩
        choose sel hselA hselSub using hsel_ex
        obtain ⟨pstar, hpstarA, hclA⟩ :=
          (Optimization.isCompact_activeSupSet hZ_comp (hcont xBar)) (f := Filter.map sel 𝓕')
            (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hselA))
        let 𝓖 : Filter U := 𝓕' ⊓ Filter.comap sel (𝓝 pstar)
        have hG_ne : 𝓖.NeBot := Filter.inf_neBot_iff.2 fun {A'} hA' {B'} hB' ↦ by
          obtain ⟨W, hW, hWB⟩ := Filter.mem_comap.1 hB'
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hdisj : A' ⊆ sel ⁻¹' Wᶜ := fun x hx hfx ↦ by
            have hmem : x ∈ A' ∩ B' := ⟨hx, hWB hfx⟩; rwa [hemp] at hmem
          have hWc : Wᶜ ∈ Filter.map sel 𝓕' := Filter.mem_map.2 (Filter.mem_of_superset hA' hdisj)
          have hmem_inf : W ∩ Wᶜ ∈ 𝓝 pstar ⊓ Filter.map sel 𝓕' :=
            Filter.inter_mem_inf hW hWc
          rw [Set.inter_compl_self] at hmem_inf
          exact @Filter.empty_notMem _ _ (Filter.NeBot.mk hclA.1) hmem_inf
        have htend_val : Tendsto (fun u : U ↦ u.1) 𝓖 (𝓝 g₀) :=
          (Filter.tendsto_comap.mono_right inf_le_left).mono_left inf_le_left
        have htend_selP : Tendsto sel 𝓖 (𝓝[Z] pstar) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sel
            (Filter.tendsto_comap.mono_left inf_le_right)
            (Filter.Eventually.of_forall fun u ↦ (hselA u).1)
        have htend_Φ (y : H) : Tendsto (fun u : U ↦ Φ (sel u) y) 𝓖 (𝓝 (Φ pstar y)) :=
          ((hcont y pstar hpstarA.1).tendsto).comp htend_selP
        refine Set.mem_iUnion₂.2 ⟨pstar, hpstarA,
          (TauCeti.mem_subdifferential_coe_iff (innerₗ H) _).2 fun y ↦ ?_⟩
        have hle : ∀ u : U, Φ (sel u) xBar + ⟪y - xBar, u.1⟫_ℝ ≤ Φ (sel u) y := fun u ↦ by
          simpa only [innerₗ_apply_apply] using
            (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (Φ (sel u))).1 (hselSub u) y
        simpa only [innerₗ_apply_apply] using le_of_tendsto_of_tendsto
          ((htend_Φ xBar).add (tendsto_const_nhds.inner htend_val)) (htend_Φ y)
          (Filter.Eventually.of_forall hle)
      have hK_bdd : Bornology.IsBounded U := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
        refine ⟨2 / (δ / 3), fun v hv ↦ ?_⟩
        obtain ⟨z, hzA, hzv⟩ := Set.mem_iUnion₂.1 hv
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hv0 : v = 0
        · rw [hv0, norm_zero]; positivity
        · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
          let r : ℝ := δ / 3
          have hr : 0 < r := by positivity
          let y : H := xBar + (r / ‖v‖) • v
          have hy_dist : dist y xBar < δ := by
            rw [dist_eq_norm, show y - xBar = (r / ‖v‖) • v by simp [y], norm_smul,
              Real.norm_of_nonneg (div_nonneg hr.le hvn_pos.le), div_mul_cancel₀ _ hvn_pos.ne']
            dsimp [r]; linarith
          have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (Φ z)).1 hzv y
          rw [show y - xBar = (r / ‖v‖) • v by simp [y], innerₗ_apply_apply,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hzA.2] at hsub
          have hinner : r / ‖v‖ * ‖v‖ ^ 2 = r * ‖v‖ := by field_simp [hvn_pos.ne']
          have hle_env : Φ z y ≤ f y := Optimization.le_supEnvelope hZ_comp (hcont y) hzA.1
          have hoy : |f y - f xBar| ≤ 1 := by simpa [Real.dist_eq] using (hδ_ball hy_dist).le
          have hoy' := (abs_le.1 hoy).2
          rw [le_div_iff₀ hr, mul_comm]; linarith
      exact IsCompact.convexHull (Metric.isCompact_of_isClosed_isBounded hK_cl hK_bdd)
    exact hK.isClosed
  rw [hcl.closure_eq]

/-- **Mordukhovich surjective strict-Fréchet chain rule for `innerLimitingSubdiff`**
(Mordukhovich 2006 Prop. 1.112(i), finite-dimensional Hilbert form): if `ψ : H₂ → ℝ` is locally
Lipschitz at `g xBar` and `g : H₁ → H₂` satisfies `HasStrictFDerivAt g L xBar` with
`Function.Surjective L`, then
`innerLimitingSubdiff (fun x ↦ (ψ (g x) : EReal)) xBar =
  ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (ψ y : EReal)) (g xBar)`. -/
theorem innerLimitingSubdiff_comp_eq_adjoint_image_of_surjective {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {ψ : H₂ → ℝ} {g : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {xBar : H₁}
    (hψ : IsLocallyLipschitzAt ψ (g xBar))
    (hg : HasStrictFDerivAt g L xBar) (hsurj : Function.Surjective L) :
    innerLimitingSubdiff (fun x ↦ (ψ (g x) : EReal)) xBar =
      ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (ψ y : EReal)) (g xBar) := by
  refine Subset.antisymm (innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt hψ hg) ?_
  rintro _ ⟨v, hv, rfl⟩
  let K : Submodule ℝ H₁ := LinearMap.ker L.toLinearMap
  let Q : H₁ →L[ℝ] K :=
    { toLinearMap := (K.starProjection.toLinearMap).codRestrict K fun x ↦
        Submodule.starProjection_apply_mem K x
      cont := K.starProjection.continuous.subtype_mk _ }
  have hQ_eq : ∀ x : H₁, (Q x : H₁) = K.starProjection x := fun _ ↦ rfl
  let G : H₁ → WithLp 2 (H₂ × K) := fun u ↦ WithLp.toLp 2 (g u, Q u)
  let Φ : H₁ →L[ℝ] WithLp 2 (H₂ × K) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).symm.toContinuousLinearMap.comp (L.prod Q)
  have hG_strict : HasStrictFDerivAt G Φ xBar :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).symm.toContinuousLinearMap.hasStrictFDerivAt.comp
      xBar (hg.prodMk Q.hasStrictFDerivAt)
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun u hu ↦ ?_, fun q ↦ ?_⟩
    · have hLu : L u = 0 := congrArg (fun z : WithLp 2 (H₂ × K) ↦ z.ofLp.1) hu
      have hQu : Q u = 0 := congrArg (fun z : WithLp 2 (H₂ × K) ↦ z.ofLp.2) hu
      have huK : u ∈ K := hLu
      have hPself : K.starProjection u = u := Submodule.starProjection_eq_self_iff.2 huK
      have hQ0 : K.starProjection u = 0 := by rw [← hQ_eq u, hQu]; rfl
      exact (hQ0.symm.trans hPself).symm
    · obtain ⟨u₀, hu₀⟩ := hsurj q.ofLp.1
      let u : H₁ := u₀ + ((q.ofLp.2 : H₁) - (Q u₀ : H₁))
      refine ⟨u, (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).injective (Prod.ext ?_ ?_)⟩
      · have hqK : L (q.ofLp.2 : H₁) = 0 := q.ofLp.2.2
        have hPK : L (Q u₀ : H₁) = 0 := (Q u₀).2
        change L (u₀ + ((q.ofLp.2 : H₁) - (Q u₀ : H₁))) = q.ofLp.1
        rw [map_add, map_sub, hu₀, hqK, hPK, sub_self, add_zero]
      · apply Subtype.ext
        change K.starProjection (u₀ + ((q.ofLp.2 : H₁) - (Q u₀ : H₁))) = (q.ofLp.2 : H₁)
        have hPq : K.starProjection (q.ofLp.2 : H₁) = q.ofLp.2 :=
          Submodule.starProjection_eq_self_iff.2 q.ofLp.2.2
        have hPP : K.starProjection (Q u₀ : H₁) = Q u₀ :=
          Submodule.starProjection_eq_self_iff.2 (Q u₀).2
        rw [map_add, map_sub, hPq, hPP, ← hQ_eq u₀]
        abel
  let ψ_ext : WithLp 2 (H₂ × K) → ℝ := fun q ↦ ψ q.ofLp.1
  have hψ_ext_lip : IsLocallyLipschitzAt ψ_ext (G xBar) := by
    obtain ⟨M, hM, U, hU, hLip⟩ := hψ
    refine ⟨M, hM, (fun q : WithLp 2 (H₂ × K) ↦ q.ofLp.1) ⁻¹' U, ?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    · refine ((continuous_fst.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).continuous).continuousAt
        (x := G xBar)).preimage_mem_nhds hU
    · have h1 := hLip q₁.ofLp.1 hq₁ q₂.ofLp.1 hq₂
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_fst_le_withLp (q₁ - q₂)) hM)
  have hchain := innerLimitingSubdiff_comp_eq_of_diffeo hψ_ext_lip hG_strict hΦ_bij
  have hcomp_eq : (fun x ↦ (ψ_ext (G x) : EReal)) = fun x ↦ (ψ (g x) : EReal) := rfl
  rw [hcomp_eq] at hchain
  rw [hchain]
  have hv_ext : WithLp.toLp 2 (v, (0 : K)) ∈ innerLimitingSubdiff (fun q ↦ (ψ_ext q : EReal))
      (G xBar) := by
    rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hv with ⟨_, _, yn, dn, hfre, hy, hval, hd⟩
    refine mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
        fun n ↦ WithLp.toLp 2 (yn n, Q xBar), fun n ↦ WithLp.toLp 2 (dn n, (0 : K)),
        fun n ↦ ?_, ?_, ?_, ?_⟩
    · rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hfre n)).2.2 ε hε
      refine ⟨δ, hδ, fun q hq ↦ ?_⟩
      have hq₁ : ‖q.ofLp.1 - yn n‖ < δ :=
        (norm_fst_le_withLp (q - WithLp.toLp 2 (yn n, Q xBar))).trans_lt hq
      have h1 := hball q.ofLp.1 hq₁
      simp only [ψ_ext, EReal.toReal_coe, EReal.coe_le_coe_iff] at h1 ⊢
      have h_in : ⟪WithLp.toLp 2 (dn n, (0 : K)), q - WithLp.toLp 2 (yn n, Q xBar)⟫_ℝ =
          ⟪dn n, q.ofLp.1 - yn n⟫_ℝ := by
        rw [show q - WithLp.toLp 2 (yn n, Q xBar) =
            WithLp.toLp 2 (q.ofLp.1 - yn n, q.ofLp.2 - Q xBar) from rfl,
          withLp_prod_inner, inner_zero_left, add_zero]
      rw [h_in]
      have h_norm : ε * ‖q.ofLp.1 - yn n‖ ≤ ε * ‖q - WithLp.toLp 2 (yn n, Q xBar)‖ :=
        mul_le_mul_of_nonneg_left (norm_fst_le_withLp (q - WithLp.toLp 2 (yn n, Q xBar))) hε.le
      linarith
    · exact (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).symm.continuous.tendsto _ |>.comp
        (hy.prodMk_nhds tendsto_const_nhds)
    · simpa [ψ_ext, G] using hval
    · exact (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).symm.continuous.tendsto _ |>.comp
        (hd.prodMk_nhds tendsto_const_nhds)
  have hadj_eq : ContinuousLinearMap.adjoint Φ (WithLp.toLp 2 (v, (0 : K))) =
      ContinuousLinearMap.adjoint L v := by
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    change ⟪WithLp.toLp 2 (v, (0 : K)), WithLp.toLp 2 (L h, Q h)⟫_ℝ = ⟪v, L h⟫_ℝ
    rw [withLp_prod_inner, inner_zero_left, add_zero]
  exact ⟨WithLp.toLp 2 (v, (0 : K)), hv_ext, hadj_eq⟩

/-- Surjective strict-Fréchet chain rule for convex `ψ` under `HasStrictFDerivAt g L xBar`
and `ConvexOn ℝ Set.univ (ψ ∘ g)`. -/
theorem subdifferential_comp_eq_adjoint_image_of_surjective {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {ψ : H₂ → ℝ} {g : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {xBar : H₁}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hcomp_conv : ConvexOn ℝ Set.univ (ψ ∘ g))
    (hg : HasStrictFDerivAt g L xBar) (hsurj : Function.Surjective L) :
    TauCeti.subdifferential (innerₗ H₁) (fun x ↦ (ψ (g x) : EReal)) xBar =
      ContinuousLinearMap.adjoint L ''
        TauCeti.subdifferential (innerₗ H₂) (fun y ↦ (ψ y : EReal)) (g xBar) := by
  have hcomp_eq : (fun x ↦ (ψ (g x) : EReal)) = fun x ↦ ((ψ ∘ g) x : EReal) := rfl
  rw [hcomp_eq, ← innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hcomp_conv,
    ← innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hψ_conv]
  have hψ_loc : IsLocallyLipschitzAt ψ (g xBar) := by
    obtain ⟨K, U, hU, hLip⟩ := hψ_conv.locallyLipschitz (g xBar)
    refine ⟨(K : ℝ), K.coe_nonneg, U, hU, fun x hx y hy ↦ ?_⟩
    simpa [Real.dist_eq, dist_eq_norm, NNReal.smul_def] using hLip.dist_le_mul x hx y hy
  exact innerLimitingSubdiff_comp_eq_adjoint_image_of_surjective hψ_loc hg hsurj

end CompactSupAndChain

/-! ### Sharpness Witness Without Surjectivity -/

section Witness

/-- Sharpness witness for `innerLimitingSubdiff_comp_eq_adjoint_image_of_surjective`: without
surjectivity of `L`, `innerLimitingSubdiff (ψ ∘ g) 0 ≠ adjoint L '' innerLimitingSubdiff ψ (g 0)`
for `ψ y = min |y 0| |y 1|` on `EuclideanSpace ℝ (Fin 2)` and `g t = EuclideanSpace.single 0 t`. -/
theorem not_innerLimitingSubdiff_comp_eq_adjoint_image_min_abs_finTwo :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 2))
      (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsLocallyLipschitzAt ψ (g 0) ∧ HasStrictFDerivAt g L 0 ∧
      innerLimitingSubdiff (fun x ↦ (ψ (g x) : EReal)) 0 ≠
        ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (ψ y : EReal)) (g 0) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ min |y 0| |y 1|
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := L
  have hψ_lip : IsLocallyLipschitzAt ψ (g 0) := by
    refine ⟨2, by positivity, Set.univ, Filter.univ_mem, fun x _ y _ ↦ ?_⟩
    dsimp [ψ]
    have h0 : |x 0| - |y 0| ≤ ‖x - y‖ :=
      (abs_sub_abs_le_abs_sub _ _).trans (PiLp.norm_apply_le (x - y) 0)
    have h1 : |x 1| - |y 1| ≤ ‖x - y‖ :=
      (abs_sub_abs_le_abs_sub _ _).trans (PiLp.norm_apply_le (x - y) 1)
    have h0' : |y 0| - |x 0| ≤ ‖x - y‖ := by
      rw [norm_sub_rev]; exact (abs_sub_abs_le_abs_sub _ _).trans (PiLp.norm_apply_le (y - x) 0)
    have h1' : |y 1| - |x 1| ≤ ‖x - y‖ := by
      rw [norm_sub_rev]; exact (abs_sub_abs_le_abs_sub _ _).trans (PiLp.norm_apply_le (y - x) 1)
    have hlo1 : min |y 0| |y 1| - ‖x - y‖ ≤ |x 0| :=
      sub_le_iff_le_add.2 ((min_le_left |y 0| |y 1|).trans (by linarith))
    have hlo2 : min |y 0| |y 1| - ‖x - y‖ ≤ |x 1| :=
      sub_le_iff_le_add.2 ((min_le_right |y 0| |y 1|).trans (by linarith))
    have hhi1 : min |x 0| |x 1| - ‖x - y‖ ≤ |y 0| :=
      sub_le_iff_le_add.2 ((min_le_left |x 0| |x 1|).trans (by linarith))
    have hhi2 : min |x 0| |x 1| - ‖x - y‖ ≤ |y 1| :=
      sub_le_iff_le_add.2 ((min_le_right |x 0| |x 1|).trans (by linarith))
    have hlo : min |y 0| |y 1| - 2 * ‖x - y‖ ≤ min |x 0| |x 1| := by
      have h2 := le_min hlo1 hlo2
      linarith [norm_nonneg (x - y)]
    have hhi : min |x 0| |x 1| - min |y 0| |y 1| ≤ 2 * ‖x - y‖ := by
      have h2 := le_min hhi1 hhi2
      linarith [norm_nonneg (x - y)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hg : HasStrictFDerivAt g L 0 := L.hasStrictFDerivAt
  have hcomp0 : (fun x : ℝ ↦ (ψ (g x) : EReal)) = fun _ ↦ (0 : EReal) := by
    ext x
    have h1 : (g x) 1 = 0 := by simp [g, L]
    simp [ψ, h1]
  have hLHS : (1 : ℝ) ∉ innerLimitingSubdiff (fun x ↦ (ψ (g x) : EReal)) 0 := by
    rw [hcomp0]
    intro h1
    rcases mem_innerLimitingSubdiff_iff_exists_seq.1 h1 with ⟨_, _, u, d, hfre, _, _, hd⟩
    have hd0 : ∀ n, d n = 0 := fun n ↦ by
      by_contra hnz
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hfre n)).2.2
        (|d n| / 2) (half_pos (abs_pos.2 hnz))
      let s : ℝ := if 0 < d n then (δ / 2) else -(δ / 2)
      have hsn : ‖u n + s - u n‖ < δ := by
        rw [add_sub_cancel_left, Real.norm_eq_abs]
        dsimp [s]; split_ifs <;> simp [abs_neg, abs_of_pos (half_pos hδ), half_lt_self hδ]
      have hmem := hball (u n + s) hsn
      simp only [add_sub_cancel_left, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hmem
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at hmem
      dsimp [s] at hmem
      split_ifs at hmem with hpos
      · have hs1 : |δ / 2| = δ / 2 := abs_of_pos (half_pos hδ)
        have hd1 : |d n| = d n := abs_of_pos hpos
        rw [hs1, hd1] at hmem
        have hpos_m : 0 < d n * δ := mul_pos hpos hδ
        have h_rw : (0 : ℝ) + (δ / 2) * d n - d n / 2 * (δ / 2) = (1 / 4 : ℝ) * (d n * δ) := by
          ring
        rw [h_rw] at hmem
        linarith
      · have hs1 : |-(δ / 2)| = δ / 2 := by rw [abs_neg, abs_of_pos (half_pos hδ)]
        have hd1 : |d n| = -d n := abs_of_nonpos (not_lt.1 hpos)
        rw [hs1, hd1] at hmem
        have hdn : 0 < -d n := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hnz)
        have hneg_m : 0 < (-d n) * δ := mul_pos hdn hδ
        have h_rw : (0 : ℝ) + -(δ / 2) * d n - -d n / 2 * (δ / 2) =
            (1 / 4 : ℝ) * ((-d n) * δ) := by ring
        rw [h_rw] at hmem
        linarith
    have hlim0 : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.congr fun n ↦ (hd0 n).symm
    exact one_ne_zero (tendsto_nhds_unique hd hlim0)
  have hRHS : (1 : ℝ) ∈
      ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (ψ y : EReal)) (g 0) := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let yn : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      WithLp.toLp 2 ![((1 : ℝ) / ((n : ℝ) + 1)), ((2 : ℝ) / ((n : ℝ) + 1))]
    have hy_lim : Tendsto yn atTop (𝓝 (g 0)) := by
      have hg0 : g 0 = 0 := map_zero L
      rw [hg0, tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ n : ℕ, ‖yn n - 0‖ ≤ 3 * (1 / ((n : ℝ) + 1)) := fun n ↦ by
        rw [sub_zero, ← Real.sqrt_sq (norm_nonneg (yn n)), EuclideanSpace.norm_sq_eq]
        have h0 : ‖(yn n) 0‖ ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
          change ‖1 / ((n : ℝ) + 1)‖ ^ 2 = _; rw [Real.norm_of_nonneg (by positivity)]
        have h1 : ‖(yn n) 1‖ ^ 2 = (2 / ((n : ℝ) + 1)) ^ 2 := by
          change ‖2 / ((n : ℝ) + 1)‖ ^ 2 = _; rw [Real.norm_of_nonneg (by positivity)]
        rw [Fin.sum_univ_two, h0, h1]
        have hsq : (1 / ((n : ℝ) + 1)) ^ 2 + (2 / ((n : ℝ) + 1)) ^ 2 ≤
            (3 * (1 / ((n : ℝ) + 1))) ^ 2 := by
          have heq : (3 * (1 / ((n : ℝ) + 1))) ^ 2 -
              ((1 / ((n : ℝ) + 1)) ^ 2 + (2 / ((n : ℝ) + 1)) ^ 2) =
              4 * (1 / ((n : ℝ) + 1)) ^ 2 := by ring
          have hnn : 0 ≤ 4 * (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
          linarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hlim_3 : Tendsto (fun n : ℕ ↦ 3 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim_3
    have he₀_mem : e₀ ∈ innerLimitingSubdiff (fun y ↦ (ψ y : EReal)) (g 0) := by
      refine mem_innerLimitingSubdiff_iff_exists_seq.2
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, yn, fun _ ↦ e₀, fun n ↦ ?_, hy_lim, ?_,
          tendsto_const_nhds⟩
      · rw [mem_innerFrechetSubdiff_iff_exists_pos]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
        refine ⟨(1 : ℝ) / (2 * ((n : ℝ) + 1)), by positivity, fun z hz ↦ ?_⟩
        have hz0 : ‖z - yn n‖ < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := hz
        have h_z0_pos : 0 < z 0 := by
          have h0 := (PiLp.norm_apply_le (z - yn n) 0).trans_lt hz0
          have hy0 : (yn n) 0 = (1 : ℝ) / ((n : ℝ) + 1) := rfl
          rw [PiLp.sub_apply, hy0, Real.norm_eq_abs, abs_lt] at h0
          have hden : 0 < (n : ℝ) + 1 := by positivity
          have hhalf : 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by
            field_simp [hden.ne']
          linarith
        have h_z0_le_z1 : z 0 ≤ z 1 := by
          have h0 := (PiLp.norm_apply_le (z - yn n) 0).trans_lt hz0
          have h1 := (PiLp.norm_apply_le (z - yn n) 1).trans_lt hz0
          have hy0 : (yn n) 0 = (1 : ℝ) / ((n : ℝ) + 1) := rfl
          have hy1 : (yn n) 1 = (2 : ℝ) / ((n : ℝ) + 1) := rfl
          rw [PiLp.sub_apply, hy0, Real.norm_eq_abs, abs_lt] at h0
          rw [PiLp.sub_apply, hy1, Real.norm_eq_abs, abs_lt] at h1
          have hden : 0 < (n : ℝ) + 1 := by positivity
          have hdiff : 2 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
            field_simp [hden.ne']; ring
          have hhalf : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) =
              1 / ((n : ℝ) + 1) := by
            field_simp [hden.ne']; ring
          linarith
        have hψz : ψ z = z 0 := by
          dsimp [ψ]
          rw [abs_of_pos h_z0_pos, abs_of_pos (lt_of_lt_of_le h_z0_pos h_z0_le_z1),
            min_eq_left h_z0_le_z1]
        have hψy : ψ (yn n) = (yn n) 0 := by
          dsimp [ψ]
          have hy0_pos : (0 : ℝ) < (yn n) 0 := by change 0 < 1 / ((n : ℝ) + 1); positivity
          have hy0_le : (yn n) 0 ≤ (yn n) 1 := by
            change (1 : ℝ) / ((n : ℝ) + 1) ≤ (2 : ℝ) / ((n : ℝ) + 1)
            exact div_le_div_of_nonneg_right one_le_two (by positivity)
          rw [abs_of_pos hy0_pos, abs_of_pos (lt_of_lt_of_le hy0_pos hy0_le), min_eq_left hy0_le]
        rw [EReal.toReal_coe, EReal.coe_le_coe_iff, hψz, hψy,
          EuclideanSpace.inner_single_left, PiLp.sub_apply, starRingEnd_apply,
          star_trivial, one_mul]
        linarith [mul_nonneg hε.le (norm_nonneg (z - yn n))]
      · have h_tend : Tendsto (fun n ↦ ψ (yn n)) atTop (𝓝 (ψ (g 0))) := by
          have hcont : Continuous ψ :=
            (continuous_abs.comp (continuous_apply 0 |>.comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous)).min
              (continuous_abs.comp (continuous_apply 1 |>.comp
                (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous))
          exact (hcont.tendsto (g 0)).comp hy_lim
        simpa [EReal.toReal_coe] using h_tend
    refine ⟨e₀, he₀_mem, ?_⟩
    have hadj : ContinuousLinearMap.adjoint L e₀ = 1 := by
      have h1 : ⟪ContinuousLinearMap.adjoint L e₀, (1 : ℝ)⟫_ℝ = ⟪e₀, L (1 : ℝ)⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_left L (1 : ℝ) e₀
      have hL1 : L (1 : ℝ) = e₀ := by simp [L, e₀]
      rw [hL1, real_inner_self_eq_norm_sq, show ‖e₀‖ = 1 by simp [e₀]] at h1
      simpa [RCLike.inner_apply, conj_trivial] using h1
    exact hadj
  refine ⟨ψ, g, L, hψ_lip, hg, fun heq ↦ ?_⟩
  rw [← heq] at hRHS
  exact hLHS hRHS

end Witness

end VariationalAnalysis
