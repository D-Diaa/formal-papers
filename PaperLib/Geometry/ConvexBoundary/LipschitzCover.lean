module

public import PaperLib.Geometry.ConvexBoundary.ProjectionGraph
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Normed.Lp.GraphDomain

import TauCeti.Analysis.Convex.Differentiability
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Lipschitz Graph Covers of Convex Boundaries

Every boundary point of an open convex set `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` admits a unit
outward supporting normal `ν`, so by pigeonhole on `∑ i, (ν i) ^ 2 = 1`, some axis `i` satisfies
`|ν i| ≥ 1 / √(n + 1)`. Partitioning `frontier Ω` by axis and sign gives `2 * (n + 1)` closed
steep domains `ConvexBoundary.lowerChartDomain Ω i L` and `ConvexBoundary.upperChartDomain Ω i L`
over which the vertical graph functions from `ProjectionGraph` are `L`-Lipschitz and cover
`frontier Ω` exactly whenever `L ≥ √n`.

Relaxing `L₀ := √(n + ε / 2)` to `L := √(n + ε)` (`ε > 0`) uses almost-everywhere differentiability
of convex functions and outer semicontinuity of their subdifferentials to place almost every point
of each `L₀`-steep domain in `interior` of the `L`-steep domain, yielding `k ≤ 2 * (n + 1)`
nonempty-interior closed domains whose `√(n + ε)`-Lipschitz graphs cover `frontier Ω` up to a
`μHE[n]`-null set.

## Main declarations

- `ConvexBoundary.lowerChartDomain`, `ConvexBoundary.upperChartDomain`,
  `ConvexBoundary.lowerChartDomain_mono`, `ConvexBoundary.upperChartDomain_mono`,
  `ConvexBoundary.isClosed_lowerChartDomain`, `ConvexBoundary.isClosed_upperChartDomain`:
  steep-normal chart domains and closedness.
- `ConvexBoundary.lipschitzOnWith_toReal_lowerGraph_lowerChartDomain`,
  `ConvexBoundary.lipschitzOnWith_toReal_upperGraph_upperChartDomain`,
  `ConvexBoundary.frontier_eq_iUnion_lowerChart_union_upperChart`,
  `ConvexBoundary.exists_exact_lipschitzCover`:
  `L`-Lipschitz regularity and exact covering of `frontier Ω` for `L ≥ √n`.
- `ConvexBoundary.volume_lowerChartDomain_sdiff_interior_eq_zero`,
  `ConvexBoundary.volume_upperChartDomain_sdiff_interior_eq_zero`,
  `ConvexBoundary.exists_lipschitzCover_nonempty_interior`:
  `μHE[n]`-almost-everywhere cover by at most `2 * (n + 1)` nonempty-interior closed domains.
- `ConvexBoundary.unitBall_mem_lowerChartDomain_and_upperChartDomain`,
  `ConvexBoundary.lowerHalfSpace_chartDomains`:
  non-vacuity, non-membership, and omitted-chart witnesses in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ConvexBoundary

/-! ### Internal steep-normal helper theory on `WithLp 2 (ℝ × E)` -/

section NormAlgebra

private lemma normalGraphEmbedding_eq_toLp {E : Type*} (f : E → ℝ) (x' : E) :
    TauCeti.normalGraphEmbedding f x' = WithLp.toLp 2 (f x', x') :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

private lemma normalGraphEmbedding_eq_of_eq {E : Type*} {f g : E → ℝ} {x' : E} (h : f x' = g x') :
    TauCeti.normalGraphEmbedding f x' = TauCeti.normalGraphEmbedding g x' :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp [h]) (by simp))

private lemma normalGraphEmbedding_eq_self {E : Type*} {f : E → ℝ} {p : WithLp 2 (ℝ × E)}
    (h : f p.snd = p.fst) : TauCeti.normalGraphEmbedding f p.snd = p :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp [h]) (by simp))

private lemma neg_inv_sqrt_le_of_le {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) :
    -(1 / Real.sqrt (1 + L₁ ^ 2)) ≤ -(1 / Real.sqrt (1 + L₂ ^ 2)) := by
  have h1 : 0 < Real.sqrt (1 + L₁ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : Real.sqrt (1 + L₁ ^ 2) ≤ Real.sqrt (1 + L₂ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  linarith [one_div_le_one_div_of_le h1 hle]

private lemma prod_norm_sq_eq_one {E : Type*} [NormedAddCommGroup E]
    {ν : WithLp 2 (ℝ × E)} (hnorm : ‖ν‖ = 1) : ν.fst ^ 2 + ‖ν.snd‖ ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 ν
  rw [hnorm, one_pow, Real.norm_eq_abs, sq_abs] at h
  exact h.symm

private lemma norm_neg_inv_smul_le_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a L : ℝ} (ha : a < 0) (v : E) : ‖(-a⁻¹) • v‖ ≤ L ↔ ‖v‖ ≤ L * (-a) := by
  have hpos : 0 < -a := neg_pos.2 ha
  rw [norm_smul, Real.norm_of_nonneg (by rw [← inv_neg]; exact inv_nonneg.2 hpos.le),
    ← inv_neg, inv_mul_le_iff₀ hpos, mul_comm (-a) L]

private lemma norm_snd_le_mul_neg_fst_of_fst_le {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} (hL : 0 ≤ L) {ν : WithLp 2 (ℝ × E)} (hnorm : ‖ν‖ = 1)
    (hfst : ν.fst ≤ -(1 / Real.sqrt (1 + L ^ 2))) :
    ν.fst < 0 ∧ ‖ν.snd‖ ≤ L * (-ν.fst) := by
  have hinv_pos : 0 < 1 / Real.sqrt (1 + L ^ 2) := one_div_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hneg : ν.fst < 0 := hfst.trans_lt (neg_lt_zero.2 hinv_pos)
  have hsq_pos : 0 < 1 + L ^ 2 := by positivity
  have hsq_fst : 1 / (1 + L ^ 2) ≤ (-ν.fst) ^ 2 := by
    have h1 := pow_le_pow_left₀ hinv_pos.le (show 1 / Real.sqrt (1 + L ^ 2) ≤ -ν.fst by linarith) 2
    rwa [div_pow, one_pow, Real.sq_sqrt hsq_pos.le] at h1
  have hsum := prod_norm_sq_eq_one hnorm
  have hmul : 1 ≤ (1 + L ^ 2) * (-ν.fst) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq_fst hsq_pos.le
    rwa [mul_one_div_cancel hsq_pos.ne'] at this
  have hsq_snd : ‖ν.snd‖ ^ 2 ≤ (L * (-ν.fst)) ^ 2 := by nlinarith [neg_sq ν.fst]
  exact ⟨hneg, by nlinarith [norm_nonneg ν.snd, mul_nonneg hL (neg_nonneg.2 hneg.le)]⟩

private lemma fst_le_neg_inv_sqrt_of_norm_snd_le {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} {ν : WithLp 2 (ℝ × E)} (hnorm : ‖ν‖ = 1) (hneg : ν.fst < 0)
    (hsnd : ‖ν.snd‖ ≤ L * (-ν.fst)) :
    ν.fst ≤ -(1 / Real.sqrt (1 + L ^ 2)) := by
  have hsum := prod_norm_sq_eq_one hnorm
  have hsq_snd : ‖ν.snd‖ ^ 2 ≤ (L * (-ν.fst)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
  have hsq_pos : 0 < 1 + L ^ 2 := by positivity
  have hmul : 1 ≤ (1 + L ^ 2) * (-ν.fst) ^ 2 := by nlinarith [neg_sq ν.fst]
  have hsq_fst : (1 / Real.sqrt (1 + L ^ 2)) ^ 2 ≤ (-ν.fst) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hsq_pos.le, div_le_iff₀ hsq_pos]; linarith
  have hle : 1 / Real.sqrt (1 + L ^ 2) ≤ -ν.fst := by
    nlinarith [neg_nonneg.2 hneg.le, show (0 : ℝ) ≤ 1 / Real.sqrt (1 + L ^ 2) by positivity]
  linarith

private lemma exists_unit_supporting_normal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {Ω : Set F} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) {x : F} (hx : x ∉ Ω) :
    ∃ ν : F, ‖ν‖ = 1 ∧ ∀ y ∈ Ω, ⟪y - x, ν⟫_ℝ < 0 := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen hx
  set w : F := (InnerProductSpace.toDual ℝ F).symm f
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hf0 : f = 0 := by simpa [w] using congrArg (InnerProductSpace.toDual ℝ F) hw0
    have hlt := hf y₀ hy₀
    simp [hf0] at hlt
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw_ne, fun y hy ↦ ?_⟩
  have hsub : f (y - x) < 0 := by rw [map_sub]; exact sub_lt_zero.2 (hf y hy)
  have heq : f (y - x) = ⟪w, y - x⟫_ℝ := by simp [w]
  rw [heq, real_inner_comm] at hsub
  rw [inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw_ne)) hsub

end NormAlgebra

section InternalSteep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection of the first coordinate `(t, x') ↦ (-t, x')` on `WithLp 2 (ℝ × E)`. -/
private def negFstEquiv : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) where
  toFun p := WithLp.toLp 2 (-p.fst, p.snd)
  invFun p := WithLp.toLp 2 (-p.fst, p.snd)
  map_add' p q := WithLp.ofLp_injective 2 (Prod.ext (neg_add p.fst q.fst) rfl)
  map_smul' c p := WithLp.ofLp_injective 2 (Prod.ext (mul_neg c p.fst).symm rfl)
  left_inv p := WithLp.ofLp_injective 2 (Prod.ext (neg_neg p.fst) rfl)
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext (neg_neg p.fst) rfl)
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]; simp

private lemma negFstEquiv_apply_fst (p : WithLp 2 (ℝ × E)) : (negFstEquiv p).fst = -p.fst := rfl

private lemma negFstEquiv_toLp (t : ℝ) (x' : E) :
    negFstEquiv (WithLp.toLp 2 (t, x')) = WithLp.toLp 2 (-t, x') := rfl

private lemma negFstEquiv_involutive (p : WithLp 2 (ℝ × E)) : negFstEquiv (negFstEquiv p) = p :=
  WithLp.ofLp_injective 2 (Prod.ext (neg_neg p.fst) rfl)

private lemma negFstEquiv_inner (p q : WithLp 2 (ℝ × E)) :
    ⟪negFstEquiv p, negFstEquiv q⟫_ℝ = ⟪p, q⟫_ℝ := by simp [negFstEquiv, WithLp.prod_inner_apply]

private lemma closure_negFstEquiv_image (Ω : Set (WithLp 2 (ℝ × E))) :
    closure (negFstEquiv '' Ω) = negFstEquiv '' closure Ω :=
  (negFstEquiv.toHomeomorph.image_closure Ω).symm

private lemma snd_image_closure_negFstEquiv (Ω : Set (WithLp 2 (ℝ × E))) :
    WithLp.snd '' closure (negFstEquiv '' Ω) = WithLp.snd '' closure Ω := by
  rw [closure_negFstEquiv_image, image_image]; rfl

private lemma lowerGraph_negFstEquiv_image (Ω : Set (WithLp 2 (ℝ × E))) (x' : E) :
    lowerGraph (negFstEquiv '' Ω) x' = -upperGraph Ω x' := by
  have hmem (t : ℝ) :
      WithLp.toLp 2 (t, x') ∈ closure (negFstEquiv '' Ω) ↔
        WithLp.toLp 2 (-t, x') ∈ closure Ω := by
    rw [closure_negFstEquiv_image]
    refine ⟨?_, fun ht ↦ ⟨WithLp.toLp 2 (-t, x'), ht, by simp [negFstEquiv_toLp]⟩⟩
    rintro ⟨p, hp, hpeq⟩
    have h1 := congrArg negFstEquiv hpeq
    rw [negFstEquiv_involutive, negFstEquiv_toLp] at h1
    simpa [← h1] using hp
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg, upperGraph_le_iff]
    intro t ht
    simpa only [EReal.coe_neg, neg_neg] using
      EReal.neg_le_neg_iff.2 (lowerGraph_le_of_mem_closure ((hmem (-t)).2 (by simpa using ht)))
  · rw [le_lowerGraph_iff]
    intro t ht
    simpa only [EReal.coe_neg, neg_neg] using
      EReal.neg_le_neg_iff.2 (le_upperGraph_of_mem_closure ((hmem t).1 ht))

private lemma toReal_lowerGraph_negFstEquiv_image (Ω : Set (WithLp 2 (ℝ × E))) (x' : E) :
    (lowerGraph (negFstEquiv '' Ω) x').toReal = -(upperGraph Ω x').toReal := by
  rw [lowerGraph_negFstEquiv_image, EReal.toReal_neg_eq]

/-- Steep-normal lower graph domain of `Ω ⊆ WithLp 2 (ℝ × E)` with slope bound `L`. -/
private def lowerSteepDomain (Ω : Set (WithLp 2 (ℝ × E))) (L : ℝ) : Set E :=
  {x' : E | x' ∈ WithLp.snd '' closure Ω ∧
    ∃ ν : WithLp 2 (ℝ × E), ‖ν‖ = 1 ∧ ν.fst ≤ -(1 / Real.sqrt (1 + L ^ 2)) ∧
      ∀ y ∈ Ω, ⟪y - WithLp.toLp 2 ((lowerGraph Ω x').toReal, x'), ν⟫_ℝ ≤ 0}

private lemma lipschitzOnWith_toReal_lowerGraph_lowerSteepDomain
    (Ω : Set (WithLp 2 (ℝ × E))) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzOnWith L.toNNReal (fun x' : E ↦ (lowerGraph Ω x').toReal)
      (lowerSteepDomain Ω L) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x' hx' y' hy'
  have hstep : ∀ a ∈ lowerSteepDomain Ω L, ∀ b ∈ lowerSteepDomain Ω L,
      (lowerGraph Ω a).toReal - (lowerGraph Ω b).toReal ≤ L * dist a b := by
    rintro a ⟨-, ν, hnorm, hfst, hsupp⟩ b ⟨hb_snd, -⟩
    obtain ⟨hneg, hsnd⟩ := norm_snd_le_mul_neg_fst_of_fst_le hL hnorm hfst
    have hge := toReal_lowerGraph_ge_of_inner_le hsupp hneg hb_snd
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hge
    have hdiv_le : -⟪b - a, ν.snd⟫_ℝ / (-ν.fst) ≤ L * ‖a - b‖ := by
      have hcs : -⟪b - a, ν.snd⟫_ℝ ≤ ‖a - b‖ * ‖ν.snd‖ := by
        rw [← inner_neg_left, neg_sub]
        exact (le_abs_self _).trans (abs_real_inner_le_norm (a - b) ν.snd)
      rw [div_le_iff₀ (neg_pos.2 hneg)]
      calc -⟪b - a, ν.snd⟫_ℝ ≤ ‖a - b‖ * ‖ν.snd‖ := hcs
        _ ≤ ‖a - b‖ * (L * (-ν.fst)) := mul_le_mul_of_nonneg_left hsnd (norm_nonneg _)
        _ = L * ‖a - b‖ * (-ν.fst) := by ring
    have hrew : ⟪b - a, ν.snd⟫_ℝ / ν.fst = -⟪b - a, ν.snd⟫_ℝ / (-ν.fst) := (neg_div_neg_eq _ _).symm
    rw [dist_eq_norm]; linarith
  have h2 := hstep y' hy' x' hx'; rw [dist_comm] at h2
  rw [Real.dist_eq, Real.coe_toNNReal L hL]
  exact abs_sub_le_iff.2 ⟨hstep x' hx' y' hy', h2⟩

private lemma isClosed_lowerSteepDomain [FiniteDimensional ℝ E]
    (Ω : Set (WithLp 2 (ℝ × E))) {L : ℝ} (hL : 0 ≤ L) :
    IsClosed (lowerSteepDomain Ω L) := by
  refine IsSeqClosed.isClosed fun u x' hu hx' ↦ ?_
  have hlip := lipschitzOnWith_toReal_lowerGraph_lowerSteepDomain Ω hL
  have hcauchy_g : CauchySeq (fun k ↦ (lowerGraph Ω (u k)).toReal) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hL1 : 0 < L + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx'.cauchySeq (ε / (L + 1)) (div_pos hε hL1)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hdist := hlip.dist_le_mul (u m) (hu m) (u k) (hu k)
    rw [Real.coe_toNNReal L hL] at hdist
    calc dist (lowerGraph Ω (u m)).toReal (lowerGraph Ω (u k)).toReal
        ≤ L * dist (u m) (u k) := hdist
      _ ≤ (L + 1) * dist (u m) (u k) := by nlinarith [dist_nonneg (x := u m) (y := u k)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left (hN m hm k hk) hL1
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  obtain ⟨t₀, ht₀⟩ := cauchySeq_tendsto_of_complete hcauchy_g
  choose ν hν_norm hν_fst hν_supp using fun k ↦ (hu k).2
  obtain ⟨ν₀, hν₀_mem, φ, hφ_mono, hν_tendsto⟩ :=
    (isCompact_sphere (0 : WithLp 2 (ℝ × E)) 1).tendsto_subseq
      (fun k ↦ by simpa [mem_sphere_zero_iff_norm] using hν_norm k)
  have hν₀_norm : ‖ν₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hν₀_mem
  have hν₀_fst : ν₀.fst ≤ -(1 / Real.sqrt (1 + L ^ 2)) :=
    le_of_tendsto ((WithLp.continuous_fst 2 ℝ E).continuousAt.tendsto.comp hν_tendsto)
      (Eventually.of_forall fun k ↦ hν_fst (φ k))
  let p : ℕ → WithLp 2 (ℝ × E) := fun k ↦ WithLp.toLp 2 ((lowerGraph Ω (u k)).toReal, u k)
  let p₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (t₀, x')
  have hp_tendsto : Tendsto p atTop (𝓝 p₀) :=
    (WithLp.prod_continuous_toLp 2 ℝ E).continuousAt.tendsto.comp (ht₀.prodMk_nhds hx')
  have hp₀_cl : p₀ ∈ closure Ω :=
    isClosed_closure.mem_of_tendsto hp_tendsto (Eventually.of_forall fun k ↦
      toLp_toReal_lowerGraph_mem_closure
        (lowerGraph_ne_bot_of_inner_le (hν_supp k)
          (norm_snd_le_mul_neg_fst_of_fst_le hL (hν_norm k) (hν_fst k)).1 (u k))
        (lowerGraph_ne_top_of_mem_snd_closure (hu k).1))
  have hp₀_supp : ∀ y ∈ Ω, ⟪y - p₀, ν₀⟫_ℝ ≤ 0 := fun y hy ↦
    le_of_tendsto
      ((tendsto_const_nhds.sub (hp_tendsto.comp hφ_mono.tendsto_atTop)).inner hν_tendsto)
      (Eventually.of_forall fun k ↦ hν_supp (φ k) y hy)
  have hval : lowerGraph Ω x' = (t₀ : EReal) :=
    lowerGraph_eq_of_mem_closure_of_inner_le hp₀_cl hp₀_supp
      (norm_snd_le_mul_neg_fst_of_fst_le hL hν₀_norm hν₀_fst).1
  have htoReal : (lowerGraph Ω x').toReal = t₀ := by rw [hval, EReal.toReal_coe]
  exact ⟨⟨p₀, hp₀_cl, rfl⟩, ν₀, hν₀_norm, hν₀_fst, fun y hy ↦ by rw [htoReal]; exact hp₀_supp y hy⟩

private lemma convex_epigraph_lowerGraph {Ω : Set (WithLp 2 (ℝ × E))} (hconv : Convex ℝ Ω)
    (hbot : ∀ x' : E, lowerGraph Ω x' ≠ ⊥) :
    Convex ℝ {p : E × ℝ | lowerGraph Ω p.1 ≤ (p.2 : EReal)} := by
  classical
  have hset : {p : E × ℝ | lowerGraph Ω p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | (if p.1 ∈ WithLp.snd '' closure Ω then ((lowerGraph Ω p.1).toReal : EReal)
        else ⊤) ≤ (p.2 : EReal)} := by
    ext p
    change lowerGraph Ω p.1 ≤ (p.2 : EReal) ↔ _
    by_cases hx' : p.1 ∈ WithLp.snd '' closure Ω
    · simp only [hx', ite_true, Set.mem_ofPred_eq,
        EReal.coe_toReal (lowerGraph_ne_top_of_mem_snd_closure hx') (hbot p.1)]
    · simp only [hx', ite_false, Set.mem_ofPred_eq, lowerGraph_eq_top_of_notMem_snd_closure hx']
  rw [hset]
  exact TauCeti.convexOn_iff_convex_epigraph_ite.1
    (convexOn_toReal_lowerGraph hconv fun x' _ ↦ hbot x')

private lemma mem_subdifferential_lowerGraph_of_inner_le {Ω : Set (WithLp 2 (ℝ × E))}
    {x' : E} (hx' : x' ∈ WithLp.snd '' closure Ω) {ν : WithLp 2 (ℝ × E)} (hneg : ν.fst < 0)
    (hsupp : ∀ y ∈ Ω, ⟪y - WithLp.toLp 2 ((lowerGraph Ω x').toReal, x'), ν⟫_ℝ ≤ 0) :
    (-(ν.fst)⁻¹) • ν.snd ∈ TauCeti.subdifferential (innerₗ E) (lowerGraph Ω) x' := by
  have hbot : lowerGraph Ω x' ≠ ⊥ := lowerGraph_ne_bot_of_inner_le hsupp hneg x'
  have htop : lowerGraph Ω x' ≠ ⊤ := lowerGraph_ne_top_of_mem_snd_closure hx'
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hbot, htop, fun z' ↦ ?_⟩
  by_cases hz' : z' ∈ WithLp.snd '' closure Ω
  · have hge := toReal_lowerGraph_ge_of_inner_le hsupp hneg hz'
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hge
    rw [← EReal.coe_toReal htop hbot,
      ← EReal.coe_toReal (lowerGraph_ne_top_of_mem_snd_closure hz')
        (lowerGraph_ne_bot_of_inner_le hsupp hneg z'), ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [innerₗ_apply_apply, inner_smul_right]
    rw [show -(ν.fst)⁻¹ * ⟪z' - x', ν.snd⟫_ℝ = -(⟪z' - x', ν.snd⟫_ℝ / ν.fst) by
      rw [div_eq_inv_mul, neg_mul]]
    linarith [show (lowerGraph Ω x').toReal + -(⟪z' - x', ν.snd⟫_ℝ / ν.fst) =
      (lowerGraph Ω x').toReal - ⟪z' - x', ν.snd⟫_ℝ / ν.fst by ring]
  · rw [lowerGraph_eq_top_of_notMem_snd_closure hz']; exact le_top

private lemma mem_interior_lowerSteepDomain_of_differentiableAt [CompleteSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {L₀ L : ℝ} (hL₀ : 0 ≤ L₀) (hL : L₀ < L) {x' : E}
    (hx'_steep : x' ∈ lowerSteepDomain Ω L₀) (hx'_snd : x' ∈ WithLp.snd '' Ω)
    (hdiff : DifferentiableAt ℝ (fun z' : E ↦ (lowerGraph Ω z').toReal) x') :
    x' ∈ interior (lowerSteepDomain Ω L) := by
  obtain ⟨hx'_cl, ν₀, hν₀_norm, hν₀_fst, hν₀_supp⟩ := hx'_steep
  obtain ⟨hν₀_neg, hν₀_snd⟩ := norm_snd_le_mul_neg_fst_of_fst_le hL₀ hν₀_norm hν₀_fst
  have hbot : ∀ z' : E, lowerGraph Ω z' ≠ ⊥ := lowerGraph_ne_bot_of_inner_le hν₀_supp hν₀_neg
  have hU_open : IsOpen (WithLp.snd '' Ω) := by
    rw [snd_image_eq_interior_snd_image_closure hopen hconv]; exact isOpen_interior
  have hU_nhds : WithLp.snd '' Ω ∈ 𝓝 x' := hU_open.mem_nhds hx'_snd
  have hdom : ∀ᶠ z' in 𝓝 x', lowerGraph Ω z' ≠ ⊤ := by
    filter_upwards [hU_nhds] with z' hz'
    exact lowerGraph_ne_top_of_mem_snd_closure (image_mono subset_closure hz')
  set v₀ : E := (-(ν₀.fst)⁻¹) • ν₀.snd
  have hgrad_eq : gradient (fun z' : E ↦ (lowerGraph Ω z').toReal) x' = v₀ :=
    TauCeti.gradient_toReal_eq_of_mem_subdifferential
      (mem_subdifferential_lowerGraph_of_inner_le hx'_cl hν₀_neg hν₀_supp) hdom hdiff
  have hgrad_norm : ‖v₀‖ ≤ L₀ := (norm_neg_inv_smul_le_iff hν₀_neg ν₀.snd).2 hν₀_snd
  have hsemi := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le hdom
    (hgrad_eq ▸ hdiff.hasGradientAt) (sub_pos.2 hL)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hU_nhds, hsemi] with z' hz'_snd hz'_sub
  have hz'_cl : z' ∈ WithLp.snd '' closure Ω := image_mono subset_closure hz'_snd
  set pz : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((lowerGraph Ω z').toReal, z')
  have hpz_notMem : pz ∉ Ω := by
    have h := (toLp_toReal_lowerGraph_mem_frontier hopen (hbot z')
      (lowerGraph_ne_top_of_mem_snd_closure hz'_cl)).2
    rwa [hopen.interior_eq] at h
  obtain ⟨q, hq_mem, hq_snd⟩ := hz'_snd
  obtain ⟨ν, hν_norm, hν_lt⟩ := exists_unit_supporting_normal hopen hconv ⟨q, hq_mem⟩ hpz_notMem
  have hν_supp : ∀ y ∈ Ω, ⟪y - pz, ν⟫_ℝ ≤ 0 := fun y hy ↦ (hν_lt y hy).le
  have hq_gt : (lowerGraph Ω z').toReal < q.fst := by
    have hlt :=
      ((mem_iff_mem_snd_image_and_lowerGraph_lt_lt_upperGraph hopen hconv q).1 hq_mem).2.1
    rwa [hq_snd, ← EReal.coe_toReal (lowerGraph_ne_top_of_mem_snd_closure hz'_cl) (hbot z'),
      EReal.coe_lt_coe_iff] at hlt
  have hν_neg : ν.fst < 0 := by
    have hq_lt := hν_lt q hq_mem
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      RCLike.inner_apply, conj_trivial, pz] at hq_lt
    change ν.fst * (q.fst - (lowerGraph Ω z').toReal) + ⟪q.snd - z', ν.snd⟫_ℝ < 0 at hq_lt
    rw [hq_snd, sub_self, inner_zero_left, add_zero] at hq_lt
    nlinarith
  have hclose : ‖(-(ν.fst)⁻¹) • ν.snd - v₀‖ ≤ L - L₀ :=
    hz'_sub _ (mem_subdifferential_lowerGraph_of_inner_le hz'_cl hν_neg hν_supp)
  have hnorm_le : ‖(-(ν.fst)⁻¹) • ν.snd‖ ≤ L := by
    calc ‖(-(ν.fst)⁻¹) • ν.snd‖
        = ‖((-(ν.fst)⁻¹) • ν.snd - v₀) + v₀‖ := by abel_nf
      _ ≤ ‖(-(ν.fst)⁻¹) • ν.snd - v₀‖ + ‖v₀‖ := norm_add_le _ _
      _ ≤ (L - L₀) + L₀ := add_le_add hclose hgrad_norm
      _ = L := by ring
  exact ⟨hz'_cl, ν, hν_norm,
    fst_le_neg_inv_sqrt_of_norm_snd_le hν_norm hν_neg
      ((norm_neg_inv_smul_le_iff hν_neg ν.snd).1 hnorm_le),
    hν_supp⟩

private lemma volume_lowerSteepDomain_sdiff_interior_eq_zero
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set (WithLp 2 (ℝ × E))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {L₀ L : ℝ} (hL₀ : 0 ≤ L₀) (hL : L₀ < L) :
    μ (lowerSteepDomain Ω L₀ \ interior (lowerSteepDomain Ω L)) = 0 := by
  rcases (lowerSteepDomain Ω L₀).eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · simp [hemp]
  obtain ⟨-, ν₀, hν₀_norm, hν₀_fst, hν₀_supp⟩ := hz₀
  have hbot : ∀ x' : E, lowerGraph Ω x' ≠ ⊥ :=
    lowerGraph_ne_bot_of_inner_le hν₀_supp
      (norm_snd_le_mul_neg_fst_of_fst_le hL₀ hν₀_norm hν₀_fst).1
  have hae := TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := μ)
    (convex_epigraph_lowerGraph hconv hbot) hbot
  refine measure_mono_null (fun x' hx' ↦ ?_) (ae_iff.1 hae)
  intro hgood
  obtain ⟨hev_ne_top, hdiff⟩ := hgood (lowerGraph_ne_top_of_mem_snd_closure hx'.1.1)
  have hx'_snd : x' ∈ WithLp.snd '' Ω := by
    rw [snd_image_eq_interior_snd_image_closure hopen hconv, mem_interior_iff_mem_nhds]
    exact hev_ne_top.mono fun z' hz' ↦ lowerGraph_ne_top_iff.1 hz'
  exact hx'.2 (mem_interior_lowerSteepDomain_of_differentiableAt hopen hconv hL₀ hL hx'.1
    hx'_snd hdiff)

end InternalSteep

/-! ### Steep-normal lower and upper chart domains in `EuclideanSpace ℝ (Fin (n + 1))` -/

section ChartDomains

variable {n : ℕ}

/-- The steep-normal lower chart domain of `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` along axis
`i : Fin (n + 1)` with slope bound `L`: base points `x'` in the projected closure admitting a unit
outward supporting normal `ν` at `((lowerGraph Ω_i x').toReal, x')` with
`ν.fst ≤ -(1 / √(1 + L ^ 2))`. -/
def lowerChartDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x' : EuclideanSpace ℝ (Fin n) |
    x' ∈ WithLp.snd '' closure (coordSplitEquiv n i '' Ω) ∧
    ∃ ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)), ‖ν‖ = 1 ∧
      ν.fst ≤ -(1 / Real.sqrt (1 + L ^ 2)) ∧
      ∀ y ∈ coordSplitEquiv n i '' Ω,
        ⟪y - WithLp.toLp 2 ((lowerGraph (coordSplitEquiv n i '' Ω) x').toReal, x'), ν⟫_ℝ ≤ 0}

/-- The steep-normal upper chart domain of `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` along axis
`i : Fin (n + 1)` with slope bound `L`: base points `x'` in the projected closure admitting a unit
outward supporting normal `ν` at `((upperGraph Ω_i x').toReal, x')` with
`1 / √(1 + L ^ 2) ≤ ν.fst`. -/
def upperChartDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x' : EuclideanSpace ℝ (Fin n) |
    x' ∈ WithLp.snd '' closure (coordSplitEquiv n i '' Ω) ∧
    ∃ ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)), ‖ν‖ = 1 ∧
      1 / Real.sqrt (1 + L ^ 2) ≤ ν.fst ∧
      ∀ y ∈ coordSplitEquiv n i '' Ω,
        ⟪y - WithLp.toLp 2 ((upperGraph (coordSplitEquiv n i '' Ω) x').toReal, x'), ν⟫_ℝ ≤ 0}

theorem lowerChartDomain_def (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) (L : ℝ) :
    lowerChartDomain Ω i L =
      {x' : EuclideanSpace ℝ (Fin n) | x' ∈ WithLp.snd '' closure (coordSplitEquiv n i '' Ω) ∧
        ∃ ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)), ‖ν‖ = 1 ∧
          ν.fst ≤ -(1 / Real.sqrt (1 + L ^ 2)) ∧ ∀ y ∈ coordSplitEquiv n i '' Ω,
            ⟪y - WithLp.toLp 2 ((lowerGraph (coordSplitEquiv n i '' Ω) x').toReal, x'),
              ν⟫_ℝ ≤ 0} := by rfl

theorem upperChartDomain_def (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) (L : ℝ) :
    upperChartDomain Ω i L =
      {x' : EuclideanSpace ℝ (Fin n) | x' ∈ WithLp.snd '' closure (coordSplitEquiv n i '' Ω) ∧
        ∃ ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)), ‖ν‖ = 1 ∧
          1 / Real.sqrt (1 + L ^ 2) ≤ ν.fst ∧ ∀ y ∈ coordSplitEquiv n i '' Ω,
            ⟪y - WithLp.toLp 2 ((upperGraph (coordSplitEquiv n i '' Ω) x').toReal, x'),
              ν⟫_ℝ ≤ 0} := by rfl

@[simp, grind =]
theorem mem_lowerChartDomain {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {i : Fin (n + 1)} {L : ℝ}
    {x' : EuclideanSpace ℝ (Fin n)} :
    x' ∈ lowerChartDomain Ω i L ↔
      x' ∈ WithLp.snd '' closure (coordSplitEquiv n i '' Ω) ∧
      ∃ ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)), ‖ν‖ = 1 ∧
        ν.fst ≤ -(1 / Real.sqrt (1 + L ^ 2)) ∧ ∀ y ∈ coordSplitEquiv n i '' Ω,
          ⟪y - WithLp.toLp 2 ((lowerGraph (coordSplitEquiv n i '' Ω) x').toReal, x'), ν⟫_ℝ ≤ 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_upperChartDomain {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {i : Fin (n + 1)} {L : ℝ}
    {x' : EuclideanSpace ℝ (Fin n)} :
    x' ∈ upperChartDomain Ω i L ↔
      x' ∈ WithLp.snd '' closure (coordSplitEquiv n i '' Ω) ∧
      ∃ ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)), ‖ν‖ = 1 ∧
        1 / Real.sqrt (1 + L ^ 2) ≤ ν.fst ∧ ∀ y ∈ coordSplitEquiv n i '' Ω,
          ⟪y - WithLp.toLp 2 ((upperGraph (coordSplitEquiv n i '' Ω) x').toReal, x'), ν⟫_ℝ ≤ 0 :=
  Iff.rfl

@[simp, grind =]
theorem lowerChartDomain_empty (i : Fin (n + 1)) (L : ℝ) :
    lowerChartDomain (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) i L = ∅ := by ext x'; simp

@[simp, grind =]
theorem upperChartDomain_empty (i : Fin (n + 1)) (L : ℝ) :
    upperChartDomain (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) i L = ∅ := by ext x'; simp

private lemma upperChartDomain_eq_lowerSteepDomain_negFst
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) (L : ℝ) :
    upperChartDomain Ω i L =
      lowerSteepDomain (negFstEquiv '' (coordSplitEquiv n i '' Ω)) L := by
  ext x'
  simp only [mem_upperChartDomain, lowerSteepDomain, mem_ofPred_eq,
    snd_image_closure_negFstEquiv, toReal_lowerGraph_negFstEquiv_image]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ν, hnorm, hfst, hsupp⟩
    refine ⟨negFstEquiv ν, by simpa using hnorm, by rw [negFstEquiv_apply_fst]; linarith, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← negFstEquiv_toLp, ← map_sub, negFstEquiv_inner]
    exact hsupp y hy
  · rintro ⟨ν, hnorm, hfst, hsupp⟩
    refine ⟨negFstEquiv ν, by simpa using hnorm, by rw [negFstEquiv_apply_fst]; linarith,
      fun y hy ↦ ?_⟩
    have hsub : y - WithLp.toLp 2 ((upperGraph (coordSplitEquiv n i '' Ω) x').toReal, x') =
        negFstEquiv (negFstEquiv y -
          WithLp.toLp 2 (-(upperGraph (coordSplitEquiv n i '' Ω) x').toReal, x')) := by
      rw [map_sub, negFstEquiv_involutive, negFstEquiv_toLp, neg_neg]
    rw [hsub, negFstEquiv_inner]
    exact hsupp _ ⟨y, hy, rfl⟩

/-- `lowerChartDomain` is monotone in the nonnegative slope bound `L`. -/
theorem lowerChartDomain_mono {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {i : Fin (n + 1)}
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) :
    lowerChartDomain Ω i L₁ ⊆ lowerChartDomain Ω i L₂ := by
  rintro x' ⟨hx', ν, hnorm, hfst, hsupp⟩
  exact ⟨hx', ν, hnorm, hfst.trans (neg_inv_sqrt_le_of_le hL₁ hL), hsupp⟩

/-- `upperChartDomain` is monotone in the nonnegative slope bound `L`. -/
theorem upperChartDomain_mono {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {i : Fin (n + 1)}
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) :
    upperChartDomain Ω i L₁ ⊆ upperChartDomain Ω i L₂ := by
  rintro x' ⟨hx', ν, hnorm, hfst, hsupp⟩
  exact ⟨hx', ν, hnorm, by linarith [neg_inv_sqrt_le_of_le hL₁ hL], hsupp⟩

/-- Every steep-normal lower chart domain `lowerChartDomain Ω i L` (`0 ≤ L`) is closed. -/
theorem isClosed_lowerChartDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1))
    {L : ℝ} (hL : 0 ≤ L) : IsClosed (lowerChartDomain Ω i L) :=
  isClosed_lowerSteepDomain (coordSplitEquiv n i '' Ω) hL

/-- Every steep-normal upper chart domain `upperChartDomain Ω i L` (`0 ≤ L`) is closed. -/
theorem isClosed_upperChartDomain (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1))
    {L : ℝ} (hL : 0 ≤ L) : IsClosed (upperChartDomain Ω i L) := by
  rw [upperChartDomain_eq_lowerSteepDomain_negFst]
  exact isClosed_lowerSteepDomain _ hL

/-- On `lowerChartDomain Ω i L` (`0 ≤ L`), the real lower graph function is `L`-Lipschitz. -/
theorem lipschitzOnWith_toReal_lowerGraph_lowerChartDomain
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzOnWith L.toNNReal
      (fun x' : EuclideanSpace ℝ (Fin n) ↦ (lowerGraph (coordSplitEquiv n i '' Ω) x').toReal)
      (lowerChartDomain Ω i L) :=
  lipschitzOnWith_toReal_lowerGraph_lowerSteepDomain (coordSplitEquiv n i '' Ω) hL

/-- On `upperChartDomain Ω i L` (`0 ≤ L`), the real upper graph function is `L`-Lipschitz. -/
theorem lipschitzOnWith_toReal_upperGraph_upperChartDomain
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzOnWith L.toNNReal
      (fun x' : EuclideanSpace ℝ (Fin n) ↦ (upperGraph (coordSplitEquiv n i '' Ω) x').toReal)
      (upperChartDomain Ω i L) := by
  rw [upperChartDomain_eq_lowerSteepDomain_negFst, lipschitzOnWith_iff_dist_le_mul]
  have hlip := lipschitzOnWith_toReal_lowerGraph_lowerSteepDomain
    (negFstEquiv '' (coordSplitEquiv n i '' Ω)) hL
  intro x' hx' y' hy'
  simpa [toReal_lowerGraph_negFstEquiv_image, dist_neg_neg] using hlip.dist_le_mul x' hx' y' hy'

private lemma symm_coordSplitEquiv_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (i : Fin (n + 1)) {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (hp : p ∈ frontier (coordSplitEquiv n i '' Ω)) :
    (coordSplitEquiv n i).symm p ∈ frontier Ω := by
  have hfr : (coordSplitEquiv n i) '' frontier Ω = frontier (coordSplitEquiv n i '' Ω) :=
    (coordSplitEquiv n i).toHomeomorph.image_frontier Ω
  rw [← hfr] at hp
  obtain ⟨z, hz, rfl⟩ := hp; simpa using hz

/-- For an open set `Ω`, the lower graph over `lowerChartDomain Ω i L` lies inside `frontier Ω`. -/
theorem lowerChart_subset_frontier {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hopen : IsOpen Ω) (i : Fin (n + 1)) (L : ℝ) :
    (coordSplitEquiv n i).symm ''
      (TauCeti.normalGraphEmbedding
        (fun x' ↦ (lowerGraph (coordSplitEquiv n i '' Ω) x').toReal) ''
        lowerChartDomain Ω i L) ⊆ frontier Ω := by
  rintro _ ⟨_, ⟨x', ⟨hx', ν, _, hfst, hsupp⟩, rfl⟩, rfl⟩
  refine symm_coordSplitEquiv_mem_frontier i ?_
  rw [normalGraphEmbedding_eq_toLp]
  exact toLp_toReal_lowerGraph_mem_frontier_of_inner_le
    ((coordSplitEquiv n i).toHomeomorph.isOpenMap Ω hopen) hsupp
    (hfst.trans_lt (neg_lt_zero.2 (one_div_pos.2 (Real.sqrt_pos.2 (by positivity))))) hx'

/-- For an open set `Ω`, the upper graph over `upperChartDomain Ω i L` lies inside `frontier Ω`. -/
theorem upperChart_subset_frontier {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hopen : IsOpen Ω) (i : Fin (n + 1)) (L : ℝ) :
    (coordSplitEquiv n i).symm ''
      (TauCeti.normalGraphEmbedding
        (fun x' ↦ (upperGraph (coordSplitEquiv n i '' Ω) x').toReal) ''
        upperChartDomain Ω i L) ⊆ frontier Ω := by
  rintro _ ⟨_, ⟨x', ⟨hx', ν, _, hfst, hsupp⟩, rfl⟩, rfl⟩
  refine symm_coordSplitEquiv_mem_frontier i ?_
  rw [normalGraphEmbedding_eq_toLp]
  exact toLp_toReal_upperGraph_mem_frontier_of_inner_le
    ((coordSplitEquiv n i).toHomeomorph.isOpenMap Ω hopen) hsupp
    (lt_of_lt_of_le (one_div_pos.2 (Real.sqrt_pos.2 (by positivity))) hfst) hx'

end ChartDomains

/-! ### Exact supporting-hyperplane Lipschitz graph cover -/

section ExactCover

variable {n : ℕ}

private lemma exists_coord_abs_ge_of_norm_eq_one {ν : EuclideanSpace ℝ (Fin (n + 1))}
    (hnorm : ‖ν‖ = 1) {L : ℝ} (hL : Real.sqrt n ≤ L) :
    ∃ i : Fin (n + 1), 1 / Real.sqrt (1 + L ^ 2) ≤ |ν i| := by
  have hsum : ∑ i : Fin (n + 1), (ν i) ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq ν
    rw [hnorm, one_pow] at h
    exact h.symm
  have hcard : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hex : ∃ i : Fin (n + 1), 1 / ((n : ℝ) + 1) ≤ (ν i) ^ 2 := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_one_div_cancel hcard.ne', hsum] at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨i, hi⟩ := hex
  have hn_le : (n : ℝ) ≤ L ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg n) hL 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hsq_pos : 0 < 1 + L ^ 2 := by positivity
  have hsq_eq : (1 / Real.sqrt (1 + L ^ 2)) ^ 2 ≤ |ν i| ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hsq_pos.le, sq_abs]
    exact (one_div_le_one_div_of_le hcard (by linarith)).trans hi
  exact ⟨i, by nlinarith [abs_nonneg (ν i), show (0 : ℝ) ≤ 1 / Real.sqrt (1 + L ^ 2) by positivity]⟩

/-- **Exact supporting-hyperplane cover of a convex boundary.** For any open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` and slope bound `L ≥ √n`, `frontier Ω` is the exact union of
the `2 * (n + 1)` lower and upper vertical graphs over `lowerChartDomain Ω i L` and
`upperChartDomain Ω i L`. -/
theorem frontier_eq_iUnion_lowerChart_union_upperChart
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {L : ℝ} (hL : Real.sqrt n ≤ L) :
    frontier Ω =
      (⋃ i : Fin (n + 1), (coordSplitEquiv n i).symm ''
        (TauCeti.normalGraphEmbedding
          (fun x' ↦ (lowerGraph (coordSplitEquiv n i '' Ω) x').toReal) ''
          lowerChartDomain Ω i L)) ∪
      (⋃ i : Fin (n + 1), (coordSplitEquiv n i).symm ''
        (TauCeti.normalGraphEmbedding
          (fun x' ↦ (upperGraph (coordSplitEquiv n i '' Ω) x').toReal) ''
          upperChartDomain Ω i L)) := by
  refine Subset.antisymm ?_
    (union_subset (iUnion_subset fun i ↦ lowerChart_subset_frontier hopen i L)
      (iUnion_subset fun i ↦ upperChart_subset_frontier hopen i L))
  intro x hx
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp at hx
  have hx_notMem : x ∉ Ω := by
    have h := hx.2
    rwa [hopen.interior_eq] at h
  obtain ⟨ν, hν_norm, hν_lt⟩ := exists_unit_supporting_normal hopen hconv hne hx_notMem
  obtain ⟨i, hi⟩ := exists_coord_abs_ge_of_norm_eq_one hν_norm hL
  set T := coordSplitEquiv n i
  set p := T x
  set ν_i := T ν
  have hp_cl : p ∈ closure (T '' Ω) := by
    have hcl : T '' closure Ω = closure (T '' Ω) := T.toHomeomorph.image_closure Ω
    rw [← hcl]; exact ⟨x, hx.1, rfl⟩
  have hνi_norm : ‖ν_i‖ = 1 := by simpa [ν_i] using hν_norm
  have hνi_supp : ∀ y ∈ T '' Ω, ⟪y - p, ν_i⟫_ℝ ≤ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← map_sub, T.inner_map_map]
    exact (hν_lt z hz).le
  have hp_eq : WithLp.toLp 2 (p.fst, p.snd) = p := WithLp.ofLp_injective 2 rfl
  rcases le_or_gt 0 (ν i) with hsign | hsign
  · have hfst : 1 / Real.sqrt (1 + L ^ 2) ≤ ν_i.fst := by
      rw [coordSplitEquiv_apply_fst]; rwa [abs_of_nonneg hsign] at hi
    have hpos : 0 < ν_i.fst := lt_of_lt_of_le (one_div_pos.2 (Real.sqrt_pos.2 (by positivity))) hfst
    have htoReal : (upperGraph (T '' Ω) p.snd).toReal = p.fst := by
      rw [upperGraph_eq_of_mem_closure_of_inner_le hp_cl hνi_supp hpos, EReal.toReal_coe]
    have hmem_dom : p.snd ∈ upperChartDomain Ω i L :=
      ⟨⟨p, hp_cl, rfl⟩, ν_i, hνi_norm, hfst, fun y hy ↦ by rw [htoReal, hp_eq]; exact hνi_supp y hy⟩
    exact Or.inr (mem_iUnion.2 ⟨i, p, ⟨p.snd, hmem_dom, normalGraphEmbedding_eq_self htoReal⟩,
      T.symm_apply_apply x⟩)
  · have hfst : ν_i.fst ≤ -(1 / Real.sqrt (1 + L ^ 2)) := by
      rw [coordSplitEquiv_apply_fst]; rw [abs_of_neg hsign] at hi; linarith
    have hneg : ν_i.fst < 0 := hfst.trans_lt (neg_lt_zero.2
      (one_div_pos.2 (Real.sqrt_pos.2 (by positivity))))
    have htoReal : (lowerGraph (T '' Ω) p.snd).toReal = p.fst := by
      rw [lowerGraph_eq_of_mem_closure_of_inner_le hp_cl hνi_supp hneg, EReal.toReal_coe]
    have hmem_dom : p.snd ∈ lowerChartDomain Ω i L :=
      ⟨⟨p, hp_cl, rfl⟩, ν_i, hνi_norm, hfst, fun y hy ↦ by rw [htoReal, hp_eq]; exact hνi_supp y hy⟩
    exact Or.inl (mem_iUnion.2 ⟨i, p, ⟨p.snd, hmem_dom, normalGraphEmbedding_eq_self htoReal⟩,
      T.symm_apply_apply x⟩)

/-- **Global Lipschitz extension cover of a convex boundary.** For any open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` and any `L ≥ √n`, there exist globally `L`-Lipschitz
functions `gLow gHigh : Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ` matching the lower and upper
graph functions on the closed steep domains `lowerChartDomain Ω i L` and `upperChartDomain Ω i L`,
whose `2 * (n + 1)` graphs cover `frontier Ω` exactly. -/
theorem exists_exact_lipschitzCover {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {L : ℝ} (hL : Real.sqrt n ≤ L) :
    ∃ (gLow gHigh : Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, LipschitzWith L.toNNReal (gLow i)) ∧
      (∀ i, LipschitzWith L.toNNReal (gHigh i)) ∧
      (∀ i, EqOn (gLow i) (fun x' ↦ (lowerGraph (coordSplitEquiv n i '' Ω) x').toReal)
        (lowerChartDomain Ω i L)) ∧
      (∀ i, EqOn (gHigh i) (fun x' ↦ (upperGraph (coordSplitEquiv n i '' Ω) x').toReal)
        (upperChartDomain Ω i L)) ∧
      frontier Ω =
        (⋃ i : Fin (n + 1), (coordSplitEquiv n i).symm ''
          (TauCeti.normalGraphEmbedding (gLow i) '' lowerChartDomain Ω i L)) ∪
        (⋃ i : Fin (n + 1), (coordSplitEquiv n i).symm ''
          (TauCeti.normalGraphEmbedding (gHigh i) '' upperChartDomain Ω i L)) := by
  have hL_nonneg : 0 ≤ L := (Real.sqrt_nonneg n).trans hL
  choose gLow hgLow_lip hgLow_eq using fun i : Fin (n + 1) ↦
    (lipschitzOnWith_toReal_lowerGraph_lowerChartDomain Ω i hL_nonneg).extend_real
  choose gHigh hgHigh_lip hgHigh_eq using fun i : Fin (n + 1) ↦
    (lipschitzOnWith_toReal_upperGraph_upperChartDomain Ω i hL_nonneg).extend_real
  refine ⟨gLow, gHigh, hgLow_lip, hgHigh_lip, fun i ↦ (hgLow_eq i).symm,
    fun i ↦ (hgHigh_eq i).symm, ?_⟩
  rw [frontier_eq_iUnion_lowerChart_union_upperChart hopen hconv hL]
  congr 1 <;> refine iUnion_congr fun i ↦ congrArg _ (image_congr fun x' hx' ↦ ?_)
  · exact normalGraphEmbedding_eq_of_eq (hgLow_eq i hx')
  · exact normalGraphEmbedding_eq_of_eq (hgHigh_eq i hx')

end ExactCover

/-! ### Lipschitz graph cover with nonempty-interior closed domains -/

section NonemptyInteriorCover

variable {n : ℕ}

/-- Almost every point of `lowerChartDomain Ω i L₀` lies in the interior of
`lowerChartDomain Ω i L` whenever `0 ≤ L₀ < L` and `Ω` is open and convex. -/
theorem volume_lowerChartDomain_sdiff_interior_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (i : Fin (n + 1)) {L₀ L : ℝ} (hL₀ : 0 ≤ L₀) (hL : L₀ < L) :
    volume (lowerChartDomain Ω i L₀ \ interior (lowerChartDomain Ω i L)) = 0 :=
  volume_lowerSteepDomain_sdiff_interior_eq_zero
    ((coordSplitEquiv n i).toHomeomorph.isOpenMap Ω hopen)
    (hconv.linear_image (coordSplitEquiv n i).toLinearMap) hL₀ hL

/-- Almost every point of `upperChartDomain Ω i L₀` lies in the interior of
`upperChartDomain Ω i L` whenever `0 ≤ L₀ < L` and `Ω` is open and convex. -/
theorem volume_upperChartDomain_sdiff_interior_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (i : Fin (n + 1)) {L₀ L : ℝ} (hL₀ : 0 ≤ L₀) (hL : L₀ < L) :
    volume (upperChartDomain Ω i L₀ \ interior (upperChartDomain Ω i L)) = 0 := by
  rw [upperChartDomain_eq_lowerSteepDomain_negFst Ω i L₀,
    upperChartDomain_eq_lowerSteepDomain_negFst Ω i L]
  exact volume_lowerSteepDomain_sdiff_interior_eq_zero
    (negFstEquiv.toHomeomorph.isOpenMap _ ((coordSplitEquiv n i).toHomeomorph.isOpenMap Ω hopen))
    ((hconv.linear_image (coordSplitEquiv n i).toLinearMap).linear_image negFstEquiv.toLinearMap)
    hL₀ hL

/-- **Lipschitz graph decomposition of a convex boundary with nonempty-interior closed domains.**
For any `ε > 0` and any open convex set `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))`, there exist
`k ≤ 2 * (n + 1)` closed sets `W j ⊆ EuclideanSpace ℝ (Fin n)` with nonempty interior, globally
`√(n + ε)`-Lipschitz functions `g j : EuclideanSpace ℝ (Fin n) → ℝ`, and linear isometries
`T j : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))` such that
every graph image `T j '' (TauCeti.normalGraphEmbedding (g j) '' W j)` is contained in
`frontier Ω` and their union covers `frontier Ω` up to a `μHE[n]`-null set. -/
theorem exists_lipschitzCover_nonempty_interior {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (W : Fin k → Set (EuclideanSpace ℝ (Fin n)))
      (g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
      (T : Fin k → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))),
      k ≤ 2 * (n + 1) ∧
      (∀ j : Fin k, IsClosed (W j)) ∧
      (∀ j : Fin k, (interior (W j)).Nonempty) ∧
      (∀ j : Fin k, LipschitzWith (Real.sqrt ((n : ℝ) + ε)).toNNReal (g j)) ∧
      (∀ j : Fin k, T j '' (TauCeti.normalGraphEmbedding (g j) '' W j) ⊆ frontier Ω) ∧
      μHE[n] (frontier Ω \
        ⋃ j : Fin k, T j '' (TauCeti.normalGraphEmbedding (g j) '' W j)) = 0 := by
  classical
  set L₀ : ℝ := Real.sqrt ((n : ℝ) + ε / 2)
  set L : ℝ := Real.sqrt ((n : ℝ) + ε)
  have hL₀_ge : Real.sqrt n ≤ L₀ := Real.sqrt_le_sqrt (by linarith)
  have hL₀_nonneg : 0 ≤ L₀ := Real.sqrt_nonneg _
  have hL_gt : L₀ < L := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hL_ge : Real.sqrt n ≤ L := hL₀_ge.trans hL_gt.le
  have hL_nonneg : 0 ≤ L := hL₀_nonneg.trans hL_gt.le
  obtain ⟨gLow, gHigh, hgLow_lip, hgHigh_lip, hgLow_eq, hgHigh_eq, _⟩ :=
    exists_exact_lipschitzCover hopen hconv hL_ge
  let D₀ : Fin (n + 1) ⊕ Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    Sum.elim (fun i ↦ lowerChartDomain Ω i L₀) (fun i ↦ upperChartDomain Ω i L₀)
  let D : Fin (n + 1) ⊕ Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    Sum.elim (fun i ↦ lowerChartDomain Ω i L) (fun i ↦ upperChartDomain Ω i L)
  let gAll : Fin (n + 1) ⊕ Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ := Sum.elim gLow gHigh
  let TAll : Fin (n + 1) ⊕ Fin (n + 1) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    Sum.elim (fun i ↦ (coordSplitEquiv n i).symm) (fun i ↦ (coordSplitEquiv n i).symm)
  have hD_closed : ∀ c, IsClosed (D c) :=
    Sum.rec (fun i ↦ isClosed_lowerChartDomain Ω i hL_nonneg)
      (fun i ↦ isClosed_upperChartDomain Ω i hL_nonneg)
  have hgAll_lip : ∀ c, LipschitzWith L.toNNReal (gAll c) := Sum.rec hgLow_lip hgHigh_lip
  have hD_front : ∀ c, TAll c '' (TauCeti.normalGraphEmbedding (gAll c) '' D c) ⊆ frontier Ω :=
    Sum.rec
      (fun i ↦ (image_mono (image_congr fun _ hx' ↦
        normalGraphEmbedding_eq_of_eq (hgLow_eq i hx')).subset).trans
        (lowerChart_subset_frontier hopen i L))
      (fun i ↦ (image_mono (image_congr fun _ hx' ↦
        normalGraphEmbedding_eq_of_eq (hgHigh_eq i hx')).subset).trans
        (upperChart_subset_frontier hopen i L))
  have hD₀_null : ∀ c, volume (D₀ c \ interior (D c)) = 0 :=
    Sum.rec (fun i ↦ volume_lowerChartDomain_sdiff_interior_eq_zero hopen hconv i hL₀_nonneg hL_gt)
      (fun i ↦ volume_upperChartDomain_sdiff_interior_eq_zero hopen hconv i hL₀_nonneg hL_gt)
  have hfront_cov :
      frontier Ω ⊆ ⋃ c, TAll c '' (TauCeti.normalGraphEmbedding (gAll c) '' D₀ c) := by
    rw [frontier_eq_iUnion_lowerChart_union_upperChart hopen hconv hL₀_ge]
    refine union_subset (iUnion_subset fun i ↦ ?_) (iUnion_subset fun i ↦ ?_)
    · exact (image_mono (image_congr fun _ hx' ↦ normalGraphEmbedding_eq_of_eq
        (hgLow_eq i (lowerChartDomain_mono hL₀_nonneg hL_gt.le hx')).symm).subset).trans
        (subset_iUnion (fun c ↦ TAll c '' (TauCeti.normalGraphEmbedding (gAll c) '' D₀ c))
          (Sum.inl i))
    · exact (image_mono (image_congr fun _ hx' ↦ normalGraphEmbedding_eq_of_eq
        (hgHigh_eq i (upperChartDomain_mono hL₀_nonneg hL_gt.le hx')).symm).subset).trans
        (subset_iUnion (fun c ↦ TAll c '' (TauCeti.normalGraphEmbedding (gAll c) '' D₀ c))
          (Sum.inr i))
  have hlift_null : ∀ (c : Fin (n + 1) ⊕ Fin (n + 1)) (s : Set (EuclideanSpace ℝ (Fin n))),
      volume s = 0 → μHE[n] (TAll c '' (TauCeti.normalGraphEmbedding (gAll c) '' s)) = 0 := by
    intro c s hs
    rw [(TAll c).isometry.euclideanHausdorffMeasure_image]
    have h :=
      ((hgAll_lip c).euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff s).2 hs
    rwa [finrank_euclideanSpace_fin] at h
  let active : Finset (Fin (n + 1) ⊕ Fin (n + 1)) :=
    Finset.univ.filter fun c ↦ (interior (D c)).Nonempty
  let k : ℕ := active.card
  let e : Fin k ≃ {c // c ∈ active} := (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm
  let W : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ closure (interior (D (e j).1))
  let g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦ gAll (e j).1
  let T : Fin k → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) := fun j ↦ TAll (e j).1
  refine ⟨k, W, g, T,
    by simpa [k, Fintype.card_sum, Fintype.card_fin, two_mul] using Finset.card_le_univ active,
    fun _ ↦ isClosed_closure,
    fun j ↦ ((Finset.mem_filter.1 (e j).2).2).mono
      (interior_maximal subset_closure isOpen_interior),
    fun j ↦ hgAll_lip (e j).1,
    fun j ↦ (image_mono (image_mono (closure_minimal interior_subset (hD_closed (e j).1)))).trans
      (hD_front (e j).1), ?_⟩
  have hsdiff_sub :
      frontier Ω \ (⋃ j : Fin k, T j '' (TauCeti.normalGraphEmbedding (g j) '' W j)) ⊆
        ⋃ c : Fin (n + 1) ⊕ Fin (n + 1),
          TAll c '' (TauCeti.normalGraphEmbedding (gAll c) '' (D₀ c \ interior (D c))) := by
    intro x ⟨hx_front, hx_not⟩
    obtain ⟨c, _, ⟨z, hzD₀, rfl⟩, rfl⟩ := mem_iUnion.1 (hfront_cov hx_front)
    refine mem_iUnion.2 ⟨c, _, ⟨z, ⟨hzD₀, fun hz_int ↦ hx_not ?_⟩, rfl⟩, rfl⟩
    have hc_act : c ∈ active := Finset.mem_filter.2 ⟨Finset.mem_univ c, ⟨z, hz_int⟩⟩
    let j : Fin k := e.symm ⟨c, hc_act⟩
    have hj_eq : (e j).1 = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc_act⟩)
    refine mem_iUnion.2 ⟨j, ?_⟩
    change TAll c (TauCeti.normalGraphEmbedding (gAll c) z) ∈
      TAll (e j).1 '' (TauCeti.normalGraphEmbedding (gAll (e j).1) ''
        closure (interior (D (e j).1)))
    rw [hj_eq]
    exact ⟨_, ⟨z, subset_closure hz_int, rfl⟩, rfl⟩
  exact measure_mono_null hsdiff_sub (measure_iUnion_null fun c ↦ hlift_null c _ (hD₀_null c))

end NonemptyInteriorCover

/-! ### Non-vacuity and omitted-chart witnesses -/

section Witnesses

private lemma one_div_sqrt_two_le_one : 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) ≤ 1 :=
  div_le_one_of_le₀ (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)) (by positivity)

private lemma norm_toLp_unit_zero (s : ℝ) (hs : |s| = 1) :
    ‖WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 1)))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, hs]

/-- Positive and negative membership witness on the open unit disk in `EuclideanSpace ℝ (Fin 2)`:
`0` belongs to both `lowerChartDomain B 0 1` and `upperChartDomain B 0 1`, whereas the equatorial
projection `1` does not belong to `lowerChartDomain B 0 1`. -/
theorem unitBall_mem_lowerChartDomain_and_upperChartDomain :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    IsOpen B ∧ Convex ℝ B ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ lowerChartDomain B 0 1 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ upperChartDomain B 0 1 ∧
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ∉ lowerChartDomain B 0 1 := by
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set B' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) := coordSplitEquiv 1 0 '' B
  have hB'_eq : B' = Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) 1 := by
    ext p
    refine ⟨?_, fun hp ↦
      ⟨(coordSplitEquiv 1 0).symm p, ?_, (coordSplitEquiv 1 0).apply_symm_apply p⟩⟩
    · rintro ⟨x, hx, rfl⟩; rw [Metric.mem_ball, dist_zero_right] at hx ⊢; simpa using hx
    · rw [Metric.mem_ball, dist_zero_right] at hp ⊢; simpa using hp
  have hcl : closure B' = Metric.closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) 1 := by
    rw [hB'_eq, closure_ball _ one_ne_zero]
  obtain ⟨_, _, hlow0, hup0⟩ := unitBall_lowerGraph_zero
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 1)) ∈ WithLp.snd '' closure B' :=
    ⟨WithLp.toLp 2 ((0 : ℝ), 0), by rw [hcl, Metric.mem_closedBall, dist_zero_right]; simp, rfl⟩
  have hfst_lt : ∀ y ∈ B', |y.fst| < 1 := fun y hy ↦ by
    rw [hB'_eq, Metric.mem_ball, dist_zero_right] at hy
    exact (Real.norm_eq_abs y.fst ▸ WithLp.norm_fst_le (x := y)).trans_lt hy
  refine ⟨Metric.isOpen_ball, convex_ball _ _, ?_, ?_, ?_⟩
  · refine ⟨h0_cl, WithLp.toLp 2 ((-1 : ℝ), 0), norm_toLp_unit_zero (-1) (by norm_num),
      by change (-1 : ℝ) ≤ _; linarith [one_div_sqrt_two_le_one], fun y hy ↦ ?_⟩
    rw [show (lowerGraph B' 0).toReal = -1 by rw [hlow0, EReal.toReal_coe]]
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      RCLike.inner_apply, conj_trivial, inner_zero_right, add_zero]
    change (-1 : ℝ) * (y.fst - -1) ≤ 0; linarith [(abs_lt.1 (hfst_lt y hy)).1]
  · refine ⟨h0_cl, WithLp.toLp 2 ((1 : ℝ), 0), norm_toLp_unit_zero 1 (by norm_num),
      one_div_sqrt_two_le_one, fun y hy ↦ ?_⟩
    rw [show (upperGraph B' 0).toReal = 1 by rw [hup0, EReal.toReal_coe]]
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      RCLike.inner_apply, conj_trivial, inner_zero_right, add_zero]
    change (1 : ℝ) * (y.fst - 1) ≤ 0; linarith [(abs_lt.1 (hfst_lt y hy)).2]
  · set e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have he₁_sq : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e₁]
    have hlow_e₁ : (lowerGraph B' e₁).toReal = 0 := by
      have heq : lowerGraph B' e₁ = ((0 : ℝ) : EReal) :=
        le_antisymm (lowerGraph_le_of_mem_closure <| by
          rw [hcl, Metric.mem_closedBall, dist_zero_right,
            ← sq_le_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [he₁_sq])
          (le_lowerGraph_iff.2 fun t ht ↦ by
            rw [hcl, Metric.mem_closedBall, dist_zero_right,
              ← sq_le_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2] at ht
            simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, he₁_sq,
              one_pow] at ht
            rw [show t = 0 by nlinarith])
      rw [heq, EReal.toReal_coe]
    rintro ⟨-, ν, hnorm, hfst, hsupp⟩
    have hneg : ν.fst < 0 := (norm_snd_le_mul_neg_fst_of_fst_le zero_le_one hnorm hfst).1
    have hden : 0 < |⟪e₁, ν.snd⟫_ℝ| + 1 := by positivity
    set t : ℝ := min (1 / 2) ((-ν.fst) / (2 * (|⟪e₁, ν.snd⟫_ℝ| + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.2 hneg) (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hmem : WithLp.toLp 2 (-t, (1 - t ^ 2) • e₁) ∈ B' := by
      rw [hB'_eq, Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, neg_sq, norm_smul,
        mul_pow, he₁_sq, mul_one, one_pow]
      nlinarith [mul_pos (sq_pos_of_pos ht0) (sub_pos.2 (show t ^ 2 < 1 by nlinarith))]
    have h := hsupp _ hmem
    rw [hlow_e₁] at h
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_zero,
      RCLike.inner_apply, conj_trivial] at h
    rw [sub_smul, one_smul, sub_sub_cancel_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real] at h
    change ν.fst * (-t) + -(t ^ 2 * ⟪e₁, ν.snd⟫_ℝ) ≤ 0 at h
    have h' : -ν.fst - t * ⟪e₁, ν.snd⟫_ℝ ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith : t * (-ν.fst - t * ⟪e₁, ν.snd⟫_ℝ) ≤ 0) ht0
    have h1 : t * ⟪e₁, ν.snd⟫_ℝ ≤ t * (|⟪e₁, ν.snd⟫_ℝ| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) ht0.le
    have h2 : t * (|⟪e₁, ν.snd⟫_ℝ| + 1) ≤ (-ν.fst) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le).trans_eq (by field_simp [hden.ne'])
    linarith

/-- Half-space and omitted-chart witness in `EuclideanSpace ℝ (Fin 2)`: for the open half-space
`H = {x | x 0 < 0}`, `upperChartDomain H 0 1 = univ` (hence has nonempty interior), whereas the
other three charts `lowerChartDomain H 0 L`, `lowerChartDomain H 1 L`, and
`upperChartDomain H 1 L` are all empty for every `L ≥ 0` and are omitted in the nonempty-interior
cover. -/
theorem lowerHalfSpace_chartDomains :
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
    IsOpen H ∧ Convex ℝ H ∧
      upperChartDomain H 0 1 = univ ∧
      (∀ L : ℝ, 0 ≤ L → lowerChartDomain H 0 L = ∅) ∧
      (∀ L : ℝ, 0 ≤ L → lowerChartDomain H 1 L = ∅) ∧
      (∀ L : ℝ, 0 ≤ L → upperChartDomain H 1 L = ∅) := by
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
  have hopen : IsOpen H := isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
  have hconv : Convex ℝ H := fun x hx y hy a b ha hb hab ↦ by
    change a * x 0 + b * y 0 < 0
    have hx' : x 0 < 0 := hx; have hy' : y 0 < 0 := hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [show b = 1 by linarith]; linarith
    · nlinarith
  have hH0 : coordSplitEquiv 1 0 '' H =
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.fst < 0} := by
    ext p
    refine ⟨by rintro ⟨x, hx, rfl⟩; change (coordSplitEquiv 1 0 x).fst < 0
               rw [coordSplitEquiv_apply_fst]; exact hx,
      fun hp ↦ ⟨(coordSplitEquiv 1 0).symm p,
        by change (coordSplitEquiv 1 0).symm p 0 < 0; rwa [coordSplitEquiv_symm_apply_same],
        (coordSplitEquiv 1 0).apply_symm_apply p⟩⟩
  have hno_axis1 : ∀ (x' : EuclideanSpace ℝ (Fin 1)) (t₀ : ℝ)
      (ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))), ν.fst ≠ 0 →
      ¬ ∀ y ∈ coordSplitEquiv 1 1 '' H, ⟪y - WithLp.toLp 2 (t₀, x'), ν⟫_ℝ ≤ 0 := by
    intro x' t₀ ν hne hsupp
    set C : ℝ := ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) - x', ν.snd⟫_ℝ
    have hmem : WithLp.toLp 2 (t₀ + (1 - C) / ν.fst, WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) ∈
        coordSplitEquiv 1 1 '' H := by
      refine ⟨(coordSplitEquiv 1 1).symm _, ?_, (coordSplitEquiv 1 1).apply_symm_apply _⟩
      change (coordSplitEquiv 1 1).symm _ 0 < 0
      rw [show (0 : Fin 2) = (1 : Fin 2).succAbove (0 : Fin 1) by decide,
        coordSplitEquiv_symm_apply_succAbove]
      norm_num
    have h := hsupp _ hmem
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      RCLike.inner_apply, conj_trivial] at h
    change ν.fst * (t₀ + (1 - C) / ν.fst - t₀) + C ≤ 0 at h
    have hcalc : ν.fst * (t₀ + (1 - C) / ν.fst - t₀) + C = 1 := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hne]; ring
    linarith
  obtain ⟨_, _, hlow_bot, hup_zero⟩ := lowerHalfSpace_lowerGraph_and_upperGraph
  refine ⟨hopen, hconv, ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun x' ↦ ?_
    rw [mem_upperChartDomain, hH0]
    have hcl_mem : WithLp.toLp 2 ((0 : ℝ), x') ∈
        closure {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.fst < 0} := by
      have h := toLp_toReal_upperGraph_mem_closure
        (by rw [hup_zero x']; exact EReal.coe_ne_bot 0)
        (by rw [hup_zero x']; exact EReal.coe_ne_top 0)
      rwa [hup_zero x', EReal.toReal_coe] at h
    refine ⟨⟨WithLp.toLp 2 (0, x'), hcl_mem, rfl⟩, WithLp.toLp 2 ((1 : ℝ), 0),
      norm_toLp_unit_zero 1 (by norm_num), one_div_sqrt_two_le_one, fun y hy ↦ ?_⟩
    rw [hup_zero x', EReal.toReal_coe]
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_zero,
      RCLike.inner_apply, conj_trivial, inner_zero_right, add_zero, one_mul]
    exact le_of_lt hy
  · intro L hL
    refine eq_empty_of_forall_notMem fun x' hx' ↦ ?_
    rw [mem_lowerChartDomain, hH0] at hx'
    obtain ⟨-, ν, hnorm, hfst, hsupp⟩ := hx'
    exact lowerGraph_ne_bot_of_inner_le hsupp
      (norm_snd_le_mul_neg_fst_of_fst_le hL hnorm hfst).1 x' (hlow_bot x')
  · intro L hL
    refine eq_empty_of_forall_notMem ?_
    rintro x' ⟨-, ν, hnorm, hfst, hsupp⟩
    exact hno_axis1 x' _ ν (norm_snd_le_mul_neg_fst_of_fst_le hL hnorm hfst).1.ne hsupp
  · intro L _
    refine eq_empty_of_forall_notMem ?_
    rintro x' ⟨-, ν, -, hfst, hsupp⟩
    exact hno_axis1 x' _ ν
      (lt_of_lt_of_le (one_div_pos.2 (Real.sqrt_pos.2 (by positivity))) hfst).ne' hsupp

end Witnesses

end ConvexBoundary

end
