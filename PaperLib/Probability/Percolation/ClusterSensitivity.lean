module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Percolation.FiniteClusterTail
public import PaperLib.Probability.Percolation.LocalClusterSum

import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.KestenSupercritical
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PlanarPeierls
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical Cluster-Sensitivity Stretched-Exponential Concentration

This module combines the countable Bernoulli moment Efron–Stein inequality and single-edge
sensitivity of `SimpleGraph.localClusterPatternSum`
(`PaperLib.Probability.Percolation.LocalClusterSum`) with the supercritical finite-cluster
volume tail (`PaperLib.Probability.Percolation.FiniteClusterTail`) to establish uniform
stretched-exponential concentration for spatial sums of local observables restricted to the unique
infinite open cluster on $\mathbb{Z}^d$ ($d \ge 2$), together with standard Lean axioms boundary
evaluations
and supercritical locality-sharpness counterexamples.

## Main declarations

- `PaperLib.SimpleGraph.localClusterPatternSum_stretched_exp_tail`: `@[megatheorem_corollary]`
  uniform stretched-exponential concentration for supercritical local cluster-pattern sums.
- `PaperLib.SimpleGraph.localClusterPatternSum_univ_allTrue`,
  `PaperLib.SimpleGraph.bondMeasure_one_localClusterPatternSum_univ`,
  `PaperLib.SimpleGraph.not_localClusterPatternSum_stretched_exp_without_locality`,
  `exists_supercritical_not_localClusterPatternSum_stretched_exp_without_locality`:
  evaluation (under standard Lean axioms) at $p = 1$ and supercritical locality-sharpness
  counterexamples.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Combinatorics.Grid Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology symmDiff

/-! ### 1. Stretched-Exponential Concentration of Local Cluster-Pattern Sums -/

section StretchedExponentialConcentration

private lemma rpow_add_le_two_rpow_mul_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  have h2 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]
  exact (Real.rpow_le_rpow (add_nonneg ha hb) h1 hq).trans <|
    (Real.mul_rpow (by norm_num) (le_max_of_le_left ha)).trans_le
      (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma rpow_add_le_add_rpow_of_le_one {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    simp [Real.zero_rpow hr0.ne']
  · have hθ_le : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ ≤ θ ^ r := fun θ hθ0 hθ1 ↦ by
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simp [Real.zero_rpow hr0.ne']
      · have hinv_pow : θ⁻¹ ^ r ≤ θ⁻¹ := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (one_le_inv₀ hθ_pos |>.mpr hθ1) hr1
        rw [Real.inv_rpow hθ0] at hinv_pow
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hθ_pos r) hθ_pos).mp hinv_pow
    have h1 := hθ_le (a / (a + b)) (div_nonneg ha hpos.le)
      (div_le_one_of_le₀ (by linarith) hpos.le)
    have h2 := hθ_le (b / (a + b)) (div_nonneg hb hpos.le)
      (div_le_one_of_le₀ (by linarith) hpos.le)
    rw [Real.div_rpow ha hpos.le] at h1; rw [Real.div_rpow hb hpos.le] at h2
    refine (one_le_div (Real.rpow_pos_of_pos hpos r)).mp ?_
    rw [add_div, show (1 : ℝ) = a / (a + b) + b / (a + b) by rw [← add_div, div_self hpos.ne']]
    exact add_le_add h1 h2

private lemma integral_rpow_two_div_le_of_le_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z X Y : Ω → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hZ_le : ∀ ω, Z ω ≤ X ω + Y ω)
    (hZ_int : Integrable (fun ω ↦ (Z ω) ^ q) μ)
    (hX_int : Integrable (fun ω ↦ (X ω) ^ q) μ)
    (hY_int : Integrable (fun ω ↦ (Y ω) ^ q) μ) :
    (∫ ω, (Z ω) ^ q ∂μ) ^ (2 / q) ≤
      4 * ((∫ ω, (X ω) ^ q ∂μ) ^ (2 / q) + (∫ ω, (Y ω) ^ q ∂μ) ^ (2 / q)) := by
  have hq0 : 0 < q := by linarith
  have hXY_int : Integrable (fun ω ↦ (2 : ℝ) ^ q * ((X ω) ^ q + (Y ω) ^ q)) μ :=
    (hX_int.add hY_int).const_mul _
  have hint : ∫ ω, (Z ω) ^ q ∂μ ≤
      (2 : ℝ) ^ q * ((∫ ω, (X ω) ^ q ∂μ) + (∫ ω, (Y ω) ^ q ∂μ)) :=
    (integral_mono hZ_int hXY_int fun ω ↦
      (Real.rpow_le_rpow (hZ_nn ω) (hZ_le ω) hq0.le).trans
        (rpow_add_le_two_rpow_mul_add (hX_nn ω) (hY_nn ω) hq0.le)).trans_eq <| by
      rw [integral_const_mul, integral_add hX_int hY_int]
  have hIX : 0 ≤ ∫ ω, (X ω) ^ q ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) q
  have hIY : 0 ≤ ∫ ω, (Y ω) ^ q ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hY_nn ω) q
  refine (Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) q)
    hint (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (add_nonneg hIX hIY),
    ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  norm_num only
  exact mul_le_mul_of_nonneg_left
    (rpow_add_le_add_rpow_of_le_one hIX hIY (by positivity) ((div_le_one hq0).mpr hq)) (by norm_num)

private lemma summable_intLattice_pow_exp_neg {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Summable (fun w : Fin d → ℤ ↦
      ((intLInfNorm w : ℝ) ^ (2 * d)) * Real.exp (-c * (intLInfNorm w : ℝ) ^ β)) := by
  let h : ℕ → ℝ := fun k ↦
    ((2 * k + 1 : ℕ) : ℝ) ^ d * (((k : ℝ) ^ (2 * d)) * Real.exp (-c * (k : ℝ) ^ β))
  have hh_nn : ∀ k, 0 ≤ h k := fun _ ↦ by positivity
  have hh_sum : Summable h := by
    have htend : Tendsto
        (fun k : ℕ ↦ ((k : ℝ) ^ (3 * d + 2)) * Real.exp (-c * (k : ℝ) ^ β))
        atTop (nhds 0) := by
      have hu : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ β) atTop atTop :=
        (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
      refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (((3 * d + 2 : ℕ) : ℝ) / β) c hc).comp hu).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (Nat.cast_nonneg k), mul_div_cancel₀ _ hβ.ne', Real.rpow_natCast,
        neg_mul]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (((tendsto_order.mp htend).2 1 zero_lt_one).mono fun _ hk ↦ hk.le)
    refine Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left ((3 : ℝ) ^ d)) ?_
    rw [eventually_atTop]; refine ⟨max 1 K₀, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := le_of_max_le_left hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_of_nonneg (hh_nn k)]
    have h2k : ((2 * k + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * (k : ℝ) ^ d := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d
      push_cast; linarith [show (1 : ℝ) ≤ (k : ℝ) from Nat.one_le_cast.mpr hk1]
    have hpow : (k : ℝ) ^ d * (k : ℝ) ^ (2 * d) = (k : ℝ) ^ (3 * d + 2) / (k : ℝ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hk_pos.ne'), ← pow_add, ← pow_add]; congr 1; omega
    refine (mul_le_mul_of_nonneg_right h2k (by positivity)).trans ?_
    rw [show ((3 : ℝ) ^ d * (k : ℝ) ^ d) * (((k : ℝ) ^ (2 * d)) * Real.exp (-c * (k : ℝ) ^ β)) =
      (3 : ℝ) ^ d * (((k : ℝ) ^ d * (k : ℝ) ^ (2 * d)) * Real.exp (-c * (k : ℝ) ^ β)) by ring,
      hpow, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hK₀ k (le_of_max_le_right hk)) (sq_nonneg _)) (by positivity)
  let f : (Fin d → ℤ) → ℝ := fun w ↦
    ((intLInfNorm w : ℝ) ^ (2 * d)) * Real.exp (-c * (intLInfNorm w : ℝ) ^ β)
  refine summable_of_sum_le (fun _ ↦ by dsimp [f]; positivity) (c := ∑' k, h k) fun S ↦ ?_
  let N : ℕ := S.sup intLInfNorm
  rw [(Finset.sum_fiberwise_of_maps_to (t := Finset.range (N + 1)) (g := intLInfNorm)
    (fun w hw ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw))) f).symm]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hh_sum.sum_le_tsum _ fun k _ ↦ hh_nn k)
  have hsub : S.filter (fun w ↦ intLInfNorm w = k) ⊆ intLInfBall 0 k := fun w hw ↦ by
    rw [mem_intLInfBall, intLInfDist_zero_left]; exact (Finset.mem_filter.mp hw).2.le
  rw [Finset.sum_congr rfl fun w hw ↦
    show f w = ((k : ℝ) ^ (2 * d)) * Real.exp (-c * (k : ℝ) ^ β) by
      dsimp [f]; rw [(Finset.mem_filter.mp hw).2], Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (by positivity)).trans_eq (by dsimp [h]; rw [card_intLInfBall, Nat.cast_pow])

private lemma summable_edgeSet_proj {d : ℕ} {g : (Fin d → ℤ) → ℝ}
    (hg_nn : ∀ w, 0 ≤ g w) (hg_sum : Summable g)
    (π : (intLatticeGraph d).edgeSet → Fin d → ℤ) (hπ : ∀ e, π e ∈ e.1) :
    Summable (fun e : (intLatticeGraph d).edgeSet ↦ g (π e)) := by
  classical
  refine summable_of_sum_le (fun e ↦ hg_nn (π e)) (c := (2 * d : ℝ) * ∑' w, g w) fun F ↦ ?_
  let S : Finset (Fin d → ℤ) := F.image π
  rw [(Finset.sum_fiberwise_of_maps_to (t := S)
    (fun e he ↦ Finset.mem_image_of_mem π he) _).symm]
  have hfiber : ∀ w ∈ S, (∑ e ∈ F with π e = w, g (π e)) ≤ (2 * d : ℝ) * g w := fun w _ ↦ by
    have hsub : F.filter (fun e ↦ π e = w) ⊆ intLatticeIncidentEdges d {w} := fun e he ↦
      mem_intLatticeIncidentEdges.mpr ⟨w, Finset.mem_singleton_self w,
        (Finset.mem_filter.mp he).2 ▸ hπ e⟩
    have hcard : (F.filter (fun e ↦ π e = w)).card ≤ 2 * d :=
      (Finset.card_le_card hsub).trans ((card_intLatticeIncidentEdges_le d {w}).trans_eq (by simp))
    rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg_nn w)
  exact (Finset.sum_le_sum hfiber).trans <| (Finset.mul_sum S g (2 * d : ℝ)).symm.trans_le <|
    mul_le_mul_of_nonneg_left (hg_sum.sum_le_tsum S fun w _ ↦ hg_nn w) (by positivity)

private lemma summable_edgeSet_endpoint_sum {d : ℕ} {g : (Fin d → ℤ) → ℝ}
    (hg_nn : ∀ w, 0 ≤ g w) (hg_sum : Summable g) :
    Summable (fun e : (intLatticeGraph d).edgeSet ↦ g e.1.out.1 + g e.1.out.2) :=
  (summable_edgeSet_proj hg_nn hg_sum (fun e ↦ e.1.out.1) fun e ↦ Sym2.out_fst_mem e.1).add
    (summable_edgeSet_proj hg_nn hg_sum (fun e ↦ e.1.out.2) fun e ↦ Sym2.out_snd_mem e.1)

private lemma measurable_clusterFlipCount (d : ℕ) (B : Finset (Fin d → ℤ))
    (e : (intLatticeGraph d).edgeSet) :
    Measurable (fun ω : (intLatticeGraph d).BondConfig ↦
      ((((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) \
        (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩
          (B : Set (Fin d → ℤ))).ncard : ℝ)) := by
  classical
  let E : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig := fun x ↦
    (setCoord · e true) ⁻¹' (intLatticeGraph d).bondInfClusterEvent x ∩
      (setCoord · e false) ⁻¹' ((intLatticeGraph d).bondInfClusterEvent x)ᶜ
  have hEq : (fun ω : (intLatticeGraph d).BondConfig ↦
      ((((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) \
        (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩
          (B : Set (Fin d → ℤ))).ncard : ℝ)) =
      fun ω ↦ ∑ x ∈ B, (E x).indicator (1 : (intLatticeGraph d).BondConfig → ℝ) ω := by
    ext ω
    let B' := B.filter fun x ↦ ω ∈ E x
    rw [show ((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) \
        (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩
          (B : Set (Fin d → ℤ)) = (B' : Set (Fin d → ℤ)) by
      ext x; simp [B', E, mem_uniqueInfBondCluster, mem_bondInfClusterEvent, and_comm],
      Set.ncard_coe_finset]
    dsimp only [B']; rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : ω ∈ E x
    · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  rw [hEq]
  exact Finset.measurable_sum B fun x _ ↦ measurable_one.indicator <|
    (((intLatticeGraph d).measurableSet_bondInfClusterEvent x).preimage
      (measurable_setCoord e true)).inter
      (((intLatticeGraph d).measurableSet_bondInfClusterEvent x).compl.preimage
        (measurable_setCoord e false))

private lemma localClusterPatternSum_near_edge_le {d : ℕ} {p : unitInterval}
    {B : Finset (Fin d → ℤ)} {B_mom q s : ℝ} (hB_mom : 0 ≤ B_mom) (hq2 : 2 ≤ q)
    (hmom : ∀ (e : (intLatticeGraph d).edgeSet) (w : Fin d → ℤ),
      Integrable (fun ω ↦ finiteBondClusterCard d w (setCoord ω e false) ^ q)
          ((intLatticeGraph d).bondMeasure p) ∧
        ∫ ω, finiteBondClusterCard d w (setCoord ω e false) ^ q
            ∂((intLatticeGraph d).bondMeasure p) ≤
          (B_mom * q ^ s) ^ q)
    (e : (intLatticeGraph d).edgeSet) :
    let μ := (intLatticeGraph d).bondMeasure p
    let D_cl : (intLatticeGraph d).BondConfig → ℝ := fun ω ↦
      ((((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) \
        (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩
          (B : Set (Fin d → ℤ))).ncard : ℝ)
    (∫ ω, (D_cl ω) ^ q ∂μ) ^ (2 / q) ≤ 8 * B_mom ^ 2 * q ^ (2 * s) := by
  classical
  intro μ D_cl
  have hq0 : 0 < q := by linarith
  have h2q_pos : 0 < 2 / q := by positivity
  have hD_cl_nn : ∀ ω, 0 ≤ D_cl ω := fun _ ↦ Nat.cast_nonneg _
  have hD_cl_le_card : ∀ ω, D_cl ω ≤ (B.card : ℝ) := fun _ ↦ by
    dsimp [D_cl]
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right B.finite_toSet).trans_eq
      (Set.ncard_coe_finset B)
  have hD_cl_int : Integrable (fun ω ↦ (D_cl ω) ^ q) μ :=
    Integrable.of_bound
      ((measurable_clusterFlipCount d B e).pow_const q).stronglyMeasurable.aestronglyMeasurable
      ((B.card : ℝ) ^ q) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD_cl_nn ω) q)]
        exact Real.rpow_le_rpow (hD_cl_nn ω) (hD_cl_le_card ω) hq0.le)
  let u := e.1.out.1
  let v := e.1.out.2
  have he_uv : e.1 = s(u, v) := (Sym2.mk_fst_out_snd_out e.1).symm
  obtain ⟨hint_u, hbd_u⟩ := hmom e u
  obtain ⟨hint_v, hbd_v⟩ := hmom e v
  have hstep := integral_rpow_two_div_le_of_le_add (μ := μ) hq2 hD_cl_nn
    (fun ω ↦ finiteBondClusterCard_nonneg d u (setCoord ω e false))
    (fun ω ↦ finiteBondClusterCard_nonneg d v (setCoord ω e false))
    (fun ω ↦ by
      dsimp [D_cl]; rw [← uniqueInfBondCluster_setCoord_symmDiff (intLatticeGraph d) ω e]
      exact cast_ncard_uniqueInfBondCluster_setCoord_symmDiff_le ω e he_uv B)
    hD_cl_int hint_u hint_v
  have hpow_w : ∀ w, (∫ ω, finiteBondClusterCard d w (setCoord ω e false) ^ q ∂μ) ≤
      (B_mom * q ^ s) ^ q →
      (∫ ω, finiteBondClusterCard d w (setCoord ω e false) ^ q ∂μ) ^ (2 / q) ≤
        B_mom ^ 2 * q ^ (2 * s) := fun w hbd ↦
    (Real.rpow_le_rpow
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (finiteBondClusterCard_nonneg d w _) q)
      hbd h2q_pos.le).trans_eq <| by
        rw [← Real.rpow_mul (mul_nonneg hB_mom (Real.rpow_nonneg hq0.le _)),
          mul_div_cancel₀ _ hq0.ne', Real.rpow_two,
          mul_pow, ← Real.rpow_natCast (q ^ s) 2, ← Real.rpow_mul hq0.le]
        congr 2; push_cast; ring
  have h1 := hpow_w u hbd_u
  have h2 := hpow_w v hbd_v
  linarith

private lemma localClusterPatternSum_far_edge_le {d : ℕ} {p : unitInterval}
    {R : ℕ} (hR : 1 ≤ R) {B : Finset (Fin d → ℤ)} (hB : B ⊆ intLInfBall 0 R)
    {C_tail c_tail α γ c₁ q : ℝ} (hC_tail : 0 < C_tail) (hc_tail : 0 < c_tail)
    (hγ_pos : 0 < γ) (hγ_le_half_α : γ ≤ α / 2)
    (hq_def : q = (R : ℝ) ^ γ) (hq2 : 2 ≤ q)
    (hc₁_def : c₁ = 2 * c_tail * (1 / 2 : ℝ) ^ (α / 2))
    (htail : ∀ (e : (intLatticeGraph d).edgeSet) (w : Fin d → ℤ) (n : ℕ),
      ((intLatticeGraph d).bondMeasure p).real
          {ω | ((intLatticeGraph d).bondCluster (setCoord ω e false) w).Finite ∧
            n ≤ ((intLatticeGraph d).bondCluster (setCoord ω e false) w).ncard} ≤
        C_tail * Real.exp (-c_tail * (n : ℝ) ^ α))
    {e : (intLatticeGraph d).edgeSet}
    (he_far : e ∉ intLatticeIncidentEdges d (intLInfBall 0 (2 * R))) :
    let μ := (intLatticeGraph d).bondMeasure p
    let g_far : (Fin d → ℤ) → ℝ := fun w ↦
      ((intLInfNorm w : ℝ) ^ (2 * d)) * Real.exp (-c₁ * (intLInfNorm w : ℝ) ^ (α / 2))
    let D_cl : (intLatticeGraph d).BondConfig → ℝ := fun ω ↦
      ((((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) \
        (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩
          (B : Set (Fin d → ℤ))).ncard : ℝ)
    (∫ ω, (D_cl ω) ^ q ∂μ) ^ (2 / q) ≤ max 1 C_tail * (g_far e.1.out.1 + g_far e.1.out.2) := by
  classical
  intro μ g_far D_cl
  have hR_one : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hq0 : 0 < q := by linarith
  have h2q_pos : 0 < 2 / q := by positivity
  have h2q_le1 : 2 / q ≤ 1 := (div_le_one hq0).mpr hq2
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (mul_pos hγ_pos zero_lt_two)
      (by linarith)
  have hD_cl_nn : ∀ ω, 0 ≤ D_cl ω := fun _ ↦ Nat.cast_nonneg _
  have hD_cl_le_card : ∀ ω, D_cl ω ≤ (B.card : ℝ) := fun _ ↦ by
    dsimp [D_cl]
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right B.finite_toSet).trans_eq
      (Set.ncard_coe_finset B)
  have hD_cl_int : Integrable (fun ω ↦ (D_cl ω) ^ q) μ :=
    Integrable.of_bound
      ((measurable_clusterFlipCount d B e).pow_const q).stronglyMeasurable.aestronglyMeasurable
      ((B.card : ℝ) ^ q) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD_cl_nn ω) q)]
        exact Real.rpow_le_rpow (hD_cl_nn ω) (hD_cl_le_card ω) hq0.le)
  let u := e.1.out.1
  let v := e.1.out.2
  have he_uv : e.1 = s(u, v) := (Sym2.mk_fst_out_snd_out e.1).symm
  have hw_norm : ∀ w, w ∈ e.1 → 2 * R + 1 ≤ intLInfNorm w := fun w hwe ↦ by
    by_contra hlt
    exact he_far (mem_intLatticeIncidentEdges.mpr
      ⟨w, mem_intLInfBall.mpr (by rw [intLInfDist_zero_left]; omega), hwe⟩)
  let F_ev : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig := fun w ↦
    {ω | ((intLatticeGraph d).bondCluster (setCoord ω e false) w).Finite ∧
      intLInfNorm w - R ≤ ((intLatticeGraph d).bondCluster (setCoord ω e false) w).ncard}
  have hmF : ∀ w, MeasurableSet (F_ev w) := fun w ↦
    (measurableSet_finite_and_le_ncard_bondCluster (intLatticeGraph d) w _).preimage
      (measurable_setCoord e false)
  let VR : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ d
  have hVR_nn : 0 ≤ VR := by positivity
  have hB_le_VR : (B.card : ℝ) ≤ VR := by
    have h : B.card ≤ (2 * R + 1) ^ d := card_intLInfBall (0 : Fin d → ℤ) R ▸ Finset.card_le_card hB
    dsimp [VR]; rw [← Nat.cast_pow]; exact Nat.cast_le.mpr h
  have hpt : ∀ ω, (D_cl ω) ^ q ≤ (F_ev u ∪ F_ev v).indicator (fun _ ↦ VR ^ q) ω := by
    intro ω; by_cases hω : ω ∈ F_ev u ∪ F_ev v
    · rw [Set.indicator_of_mem hω]
      exact Real.rpow_le_rpow (hD_cl_nn ω) ((hD_cl_le_card ω).trans hB_le_VR) hq0.le
    · rw [Set.indicator_of_notMem hω]
      have hzero : D_cl ω = 0 := by
        by_contra hne
        obtain ⟨z, hz_diff, hzB⟩ := (Set.ncard_pos
          (B.finite_toSet.subset Set.inter_subset_right)).mp
          (Nat.pos_of_ne_zero (by dsimp [D_cl] at hne; exact_mod_cast hne))
        have hzR : intLInfNorm z ≤ R := by
          simpa [intLInfDist_zero_left] using mem_intLInfBall.mp (hB hzB)
        have hreach_imp : ∀ w,
            z ∈ (if ((intLatticeGraph d).bondCluster (setCoord ω e false) w).Finite then
              (intLatticeGraph d).bondCluster (setCoord ω e false) w else ∅) →
            ω ∈ F_ev w := fun w hzw ↦ by
          by_cases hfin : ((intLatticeGraph d).bondCluster (setCoord ω e false) w).Finite
          · rw [ite_eq_left hfin] at hzw
            have hdiam := intLInfDist_add_one_le_ncard_bondCluster_of_reachable hfin hzw
            have htri := intLInfDist_triangle 0 z w
            rw [intLInfDist_zero_left, intLInfDist_zero_left] at htri
            exact ⟨hfin, by omega⟩
          · rw [ite_eq_right hfin] at hzw; exact hzw.elim
        rcases uniqueInfBondCluster_setCoord_diff_subset (intLatticeGraph d) ω e he_uv hz_diff
          with hzu | hzv
        · exact hω (Or.inl (hreach_imp u hzu))
        · exact hω (Or.inr (hreach_imp v hzv))
      rw [hzero, Real.zero_rpow hq0.ne']
  let mu : ℕ := intLInfNorm u - R
  let mv : ℕ := intLInfNorm v - R
  have hint_le : ∫ ω, (D_cl ω) ^ q ∂μ ≤
      VR ^ q * C_tail *
        (Real.exp (-c_tail * (mu : ℝ) ^ α) + Real.exp (-c_tail * (mv : ℝ) ^ α)) := by
    refine (integral_mono hD_cl_int ((integrable_const _).indicator ((hmF u).union (hmF v)))
      hpt).trans ?_
    rw [integral_indicator_const _ ((hmF u).union (hmF v)), smul_eq_mul,
      show VR ^ q * C_tail *
          (Real.exp (-c_tail * (mu : ℝ) ^ α) + Real.exp (-c_tail * (mv : ℝ) ^ α)) =
        (C_tail * Real.exp (-c_tail * (mu : ℝ) ^ α) +
          C_tail * Real.exp (-c_tail * (mv : ℝ) ^ α)) * VR ^ q by ring]
    exact mul_le_mul_of_nonneg_right ((measureReal_union_le _ _).trans
      (add_le_add (htail e u mu) (htail e v mv))) (by positivity)
  have hterm_w : ∀ w : Fin d → ℤ, 2 * R + 1 ≤ intLInfNorm w →
      VR ^ 2 * (Real.exp (-c_tail * ((intLInfNorm w - R : ℕ) : ℝ) ^ α)) ^ (2 / q) ≤
        g_far w := fun w hw ↦ by
    have hVR_le : VR ^ 2 ≤ ((intLInfNorm w : ℝ) ^ (2 * d)) := by
      dsimp [VR]; rw [← pow_mul, Nat.mul_comm d 2]
      exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ))
        (Nat.cast_le.mpr hw) (2 * d)
    have hmw_ge_R : (R : ℝ) ≤ ((intLInfNorm w - R : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hmw_pos : (0 : ℝ) < ((intLInfNorm w - R : ℕ) : ℝ) := lt_of_lt_of_le hR_pos hmw_ge_R
    have hq_le_mw : q ≤ ((intLInfNorm w - R : ℕ) : ℝ) ^ (α / 2) := by
      rw [hq_def]
      exact (Real.rpow_le_rpow_of_exponent_le hR_one hγ_le_half_α).trans
        (Real.rpow_le_rpow hR_pos.le hmw_ge_R (by positivity))
    have hmw_half : (intLInfNorm w : ℝ) / 2 ≤ ((intLInfNorm w - R : ℕ) : ℝ) := by
      have hreal : (intLInfNorm w : ℝ) ≤ 2 * ((intLInfNorm w - R : ℕ) : ℝ) := by
        exact_mod_cast (show intLInfNorm w ≤ 2 * (intLInfNorm w - R) by omega)
      linarith
    have hdiv_ge : ((intLInfNorm w : ℝ) / 2) ^ (α / 2) ≤
        (((intLInfNorm w - R : ℕ) : ℝ) ^ α) / q := by
      rw [le_div_iff₀ hq0, show ((intLInfNorm w - R : ℕ) : ℝ) ^ α =
        ((intLInfNorm w - R : ℕ) : ℝ) ^ (α / 2) * ((intLInfNorm w - R : ℕ) : ℝ) ^ (α / 2) by
        rw [← Real.rpow_add hmw_pos, add_halves]]
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hmw_half (by positivity))
        hq_le_mw hq0.le (by positivity)
    have hexp_le : (Real.exp (-c_tail * ((intLInfNorm w - R : ℕ) : ℝ) ^ α)) ^ (2 / q) ≤
        Real.exp (-c₁ * (intLInfNorm w : ℝ) ^ (α / 2)) := by
      rw [← Real.exp_mul]; refine Real.exp_le_exp.mpr ?_
      have hrew2 : (1 / 2 : ℝ) ^ (α / 2) * (intLInfNorm w : ℝ) ^ (α / 2) =
          ((intLInfNorm w : ℝ) / 2) ^ (α / 2) := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; congr 1; ring
      rw [show -c_tail * ((intLInfNorm w - R : ℕ) : ℝ) ^ α * (2 / q) =
          -(2 * c_tail * ((((intLInfNorm w - R : ℕ) : ℝ) ^ α) / q)) by ring,
        show -c₁ * (intLInfNorm w : ℝ) ^ (α / 2) =
          -(2 * c_tail * ((1 / 2 : ℝ) ^ (α / 2) * (intLInfNorm w : ℝ) ^ (α / 2))) by
          rw [hc₁_def]; ring, hrew2, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
    exact mul_le_mul hVR_le hexp_le (by positivity) (by positivity)
  have hC_pow : C_tail ^ (2 / q) ≤ max 1 C_tail := by
    rcases le_or_gt C_tail 1 with hle1 | hgt1
    · exact (Real.rpow_le_rpow hC_tail.le hle1 h2q_pos.le).trans
        ((Real.one_rpow _).trans_le (le_max_left 1 C_tail))
    · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le h2q_le1).trans
        ((Real.rpow_one C_tail).trans_le (le_max_right 1 C_tail))
  refine (Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hD_cl_nn ω) q)
    hint_le h2q_pos.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hC_tail.le,
    ← Real.rpow_mul hVR_nn, mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hC_pow (sq_nonneg VR))
    (rpow_add_le_add_rpow_of_le_one (Real.exp_nonneg _) (Real.exp_nonneg _)
      h2q_pos h2q_le1) (by positivity) (by positivity)).trans ?_
  rw [show VR ^ 2 * max 1 C_tail *
      ((Real.exp (-c_tail * (mu : ℝ) ^ α)) ^ (2 / q) +
        (Real.exp (-c_tail * (mv : ℝ) ^ α)) ^ (2 / q)) =
    max 1 C_tail * (VR ^ 2 * (Real.exp (-c_tail * (mu : ℝ) ^ α)) ^ (2 / q) +
      VR ^ 2 * (Real.exp (-c_tail * (mv : ℝ) ^ α)) ^ (2 / q)) by ring]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hterm_w u (hw_norm u (Sym2.out_fst_mem e.1)))
      (hterm_w v (hw_norm v (Sym2.out_snd_mem e.1)))) (by positivity)

private lemma localClusterPatternSum_markov_exp_tail {d : ℕ} {p : unitInterval}
    {R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R) {B : Finset (Fin d → ℤ)}
    {A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig} (hA_meas : ∀ x ∈ B, MeasurableSet (A x))
    {C_tot c_dev q t : ℝ} (hC_tot : 0 < C_tot) (hc_dev : 0 < c_dev)
    (hq0 : 0 < q) (hR_large : ((C_tot / c_dev) * Real.exp 1) ^ 2 + 1 ≤ (R : ℝ))
    (ht : c_dev * (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤ t)
    (hnorm_le : (∫ ω, |localClusterPatternSum d B A ω -
        ∫ ω', localClusterPatternSum d B A ω' ∂(intLatticeGraph d).bondMeasure p| ^ q
          ∂(intLatticeGraph d).bondMeasure p) ^ (1 / q) ≤
      C_tot * (R : ℝ) ^ ((d : ℝ) / 2 + 1 / 4)) :
    ((intLatticeGraph d).bondMeasure p).real
        {ω | t ≤ |localClusterPatternSum d B A ω -
          ∫ ω', localClusterPatternSum d B A ω' ∂(intLatticeGraph d).bondMeasure p|} ≤
      Real.exp (-q) := by
  let μ := (intLatticeGraph d).bondMeasure p
  let S := localClusterPatternSum d B A
  have hS_meas : Measurable S := measurable_localClusterPatternSum hA_meas
  have hS_bdd : ∀ ω, |S ω| ≤ (B.card : ℝ) := fun ω ↦ by
    rw [abs_of_nonneg (localClusterPatternSum_nonneg d B A ω)]
    exact localClusterPatternSum_le_card d B A ω
  have hR_one : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hratio : (C_tot * (R : ℝ) ^ ((d : ℝ) / 2 + 1 / 4)) / t ≤ Real.exp (-1) := by
    have hsqrtR : (C_tot / c_dev) * Real.exp 1 ≤ Real.sqrt (R : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hdiv_sqrt : (C_tot / c_dev) * (Real.sqrt (R : ℝ))⁻¹ ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hR_pos),
        inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
      exact hsqrtR
    have hpow_le : (R : ℝ) ^ ((d : ℝ) / 2 + 1 / 4) / (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤
        (Real.sqrt (R : ℝ))⁻¹ := by
      rw [← Real.rpow_sub hR_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hR_pos.le]
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
      exact Real.rpow_le_rpow_of_exponent_le hR_one (by linarith)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans ?_
    rw [mul_div_mul_comm]
    exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hdiv_sqrt
  let X : (intLatticeGraph d).BondConfig → ℝ := fun ω ↦ S ω - ∫ ω', S ω' ∂μ
  have hXabs_meas : Measurable (fun ω ↦ |X ω|) :=
    continuous_abs.measurable.comp (hS_meas.sub measurable_const)
  have hX_int : Integrable (fun ω ↦ |X ω| ^ q) μ := by
    have hS_int : Integrable S μ :=
      Integrable.of_bound hS_meas.stronglyMeasurable.aestronglyMeasurable (B.card : ℝ)
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hS_bdd ω)
    have hm_bdd : |∫ ω', S ω' ∂μ| ≤ (B.card : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm S).trans
        ((integral_mono hS_int.norm (integrable_const (B.card : ℝ)) fun ω ↦ by
          simpa only [Real.norm_eq_abs] using hS_bdd ω).trans_eq (by simp))
    refine Integrable.of_bound (hXabs_meas.pow_const q).stronglyMeasurable.aestronglyMeasurable
      ((2 * (B.card : ℝ)) ^ q) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    have htri := abs_sub (S ω) (∫ ω', S ω' ∂μ)
    have hSb := hS_bdd ω
    linarith
  let E_dev : Set (intLatticeGraph d).BondConfig := {ω | t ≤ |X ω|}
  have hmarkov : t ^ q * μ.real E_dev ≤ ∫ ω, |X ω| ^ q ∂μ := by
    rw [show t ^ q * μ.real E_dev = ∫ _ω in E_dev, t ^ q ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact (setIntegral_mono_on (integrable_const _).integrableOn hX_int.integrableOn
      (measurableSet_le measurable_const hXabs_meas)
      fun _ hω ↦ Real.rpow_le_rpow ht_pos.le hω hq0.le).trans
      (setIntegral_le_integral hX_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q))
  have hmom_le : ∫ ω, |X ω| ^ q ∂μ ≤ t ^ q * Real.exp (-q) := by
    have h1 : (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ Real.exp (-1) * t :=
      (div_le_iff₀ ht_pos).mp ((div_le_div_of_nonneg_right hnorm_le ht_pos.le).trans hratio)
    have hnn : 0 ≤ ∫ ω, |X ω| ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    rw [show ∫ ω, |X ω| ^ q ∂μ = ((∫ ω, |X ω| ^ q ∂μ) ^ (1 / q)) ^ q by
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one]]
    refine (Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hq0.le).trans_eq ?_
    rw [mul_comm (Real.exp (-1)) t, Real.mul_rpow ht_pos.le (Real.exp_nonneg _),
      ← Real.exp_mul, neg_one_mul]
  exact le_of_mul_le_mul_left (hmarkov.trans hmom_le) (Real.rpow_pos_of_pos ht_pos q)

private lemma localClusterPatternSum_tsum_bound_le {d : ℕ} (hd : 2 ≤ d)
    {R r_loc : ℕ} (hR : 1 ≤ R)
    {C_loc B_mom C_tail γ s q C_near C_far C_loc_sum C_sum : ℝ}
    (hC_loc : 0 < C_loc) (hr_loc : ((r_loc : ℝ) + 1) ≤ C_loc * (R : ℝ) ^ (1 / (8 * (d : ℝ))))
    (hγ_le_inv8s : γ ≤ 1 / (8 * s)) (hs_pos : 0 < s) (hq_def : q = (R : ℝ) ^ γ)
    {H_far : (intLatticeGraph d).edgeSet → ℝ} (hH_nn : ∀ e, 0 ≤ H_far e) (hH_sum : Summable H_far)
    (hC_near : C_near = 32 * (2 * (d : ℝ) * (5 : ℝ) ^ d) * B_mom ^ 2)
    (hC_far : C_far = 4 * max 1 C_tail * (∑' e, H_far e))
    (hC_loc_sum : C_loc_sum = 16 * (2 * (d : ℝ) * (2 * C_loc + 3) ^ d) * (2 * C_loc) ^ (2 * d))
    (hC_sum : C_sum = C_near + C_far + C_loc_sum + 1)
    {D : (intLatticeGraph d).edgeSet → ℝ} (hD_nn : ∀ e, 0 ≤ D e)
    (hD_near : ∀ e ∈ intLatticeIncidentEdges d (intLInfBall 0 (2 * R)),
      D e ≤ 32 * B_mom ^ 2 * q ^ (2 * s) + (if e ∈ intLatticeIncidentEdges d
        (intLInfBall 0 (R + r_loc)) then 4 * (2 * (2 * r_loc + 1 : ℕ) ^ d : ℝ) ^ 2 else 0))
    (hD_far : ∀ e ∉ intLatticeIncidentEdges d (intLInfBall 0 (2 * R)),
      D e ≤ 4 * max 1 C_tail * H_far e + (if e ∈ intLatticeIncidentEdges d
        (intLInfBall 0 (R + r_loc)) then 4 * (2 * (2 * r_loc + 1 : ℕ) ^ d : ℝ) ^ 2 else 0)) :
    Summable D ∧ ∑' e, D e ≤ C_sum * (R : ℝ) ^ ((d : ℝ) + 1 / 4) := by
  classical
  have hR_one : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  let E_near := intLatticeIncidentEdges d (intLInfBall 0 (2 * R))
  let E_loc := intLatticeIncidentEdges d (intLInfBall 0 (R + r_loc))
  let f_near : (intLatticeGraph d).edgeSet → ℝ :=
    fun e ↦ if e ∈ E_near then 32 * B_mom ^ 2 * q ^ (2 * s) else 0
  let f_far : (intLatticeGraph d).edgeSet → ℝ :=
    fun e ↦ if e ∈ E_near then 0 else 4 * max 1 C_tail * H_far e
  let f_M : (intLatticeGraph d).edgeSet → ℝ := fun e ↦
    if e ∈ E_loc then 4 * (2 * ((2 * r_loc + 1 : ℕ) : ℝ) ^ d) ^ 2 else 0
  have hsum_near : Summable f_near :=
    summable_of_ne_finset_zero (s := E_near) fun e he ↦ ite_eq_right he
  have hsum_far : Summable f_far :=
    Summable.of_nonneg_of_le
      (fun e ↦ by
        dsimp [f_far]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (hH_nn e))
      (fun e ↦ by
        dsimp [f_far]; split_ifs
        · exact mul_nonneg (by positivity) (hH_nn e)
        · exact le_rfl)
      (hH_sum.mul_left (4 * max 1 C_tail))
  have hsum_M : Summable f_M :=
    summable_of_ne_finset_zero (s := E_loc) fun e he ↦ ite_eq_right he
  have hdom_le : ∀ e, D e ≤ f_near e + f_far e + f_M e := fun e ↦ by
    dsimp [f_near, f_far, f_M]
    by_cases he : e ∈ E_near
    · rw [ite_eq_left he, ite_eq_left he]
      have h1 := hD_near e he
      have h2 : (if e ∈ E_loc then (4 : ℝ) * (2 * ((2 * r_loc + 1 : ℕ) : ℝ) ^ d) ^ 2 else 0) =
          if e ∈ intLatticeIncidentEdges d (intLInfBall 0 (R + r_loc)) then
            4 * (2 * ((2 * r_loc + 1 : ℕ) : ℝ) ^ d) ^ 2 else 0 := rfl
      linarith
    · rw [ite_eq_right he, ite_eq_right he, zero_add]
      have h1 := hD_far e he
      have h2 : (if e ∈ E_loc then (4 : ℝ) * (2 * ((2 * r_loc + 1 : ℕ) : ℝ) ^ d) ^ 2 else 0) =
          if e ∈ intLatticeIncidentEdges d (intLInfBall 0 (R + r_loc)) then
            4 * (2 * ((2 * r_loc + 1 : ℕ) : ℝ) ^ d) ^ 2 else 0 := rfl
      linarith
  have hdom_sum : Summable (fun e ↦ f_near e + f_far e + f_M e) :=
    (hsum_near.add hsum_far).add hsum_M
  have hD_sum : Summable D := Summable.of_nonneg_of_le hD_nn hdom_le hdom_sum
  refine ⟨hD_sum, ?_⟩
  have htsum_near : (∑' e, f_near e) ≤ C_near * (R : ℝ) ^ ((d : ℝ) + 1 / 4) := by
    rw [tsum_eq_sum (s := E_near) fun e he ↦ ite_eq_right he,
      Finset.sum_congr rfl fun e he ↦ ite_eq_left he, Finset.sum_const, nsmul_eq_mul]
    have hcard_near : (E_near.card : ℝ) ≤ (2 * (d : ℝ) * (5 : ℝ) ^ d) * (R : ℝ) ^ (d : ℝ) := by
      have h1 : E_near.card ≤ 2 * d * (4 * R + 1) ^ d := by
        simpa [E_near, Nat.mul_assoc, show 2 * (2 * R) = 4 * R by ring] using
          card_intLatticeIncidentEdges_intLInfBall_le (0 : Fin d → ℤ) (2 * R)
      have h2 : ((4 * R + 1 : ℕ) : ℝ) ^ d ≤ (5 : ℝ) ^ d * (R : ℝ) ^ d := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d; push_cast; linarith
      exact (show (E_near.card : ℝ) ≤ 2 * (d : ℝ) * ((4 * R + 1 : ℕ) : ℝ) ^ d by
        exact_mod_cast h1).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
          (by rw [Real.rpow_natCast]; ring))
    have hqs_le : q ^ (2 * s) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hq_def, ← Real.rpow_mul hR_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hR_one ?_
      have hmul := mul_le_mul_of_nonneg_right hγ_le_inv8s (by positivity : 0 ≤ 2 * s)
      have hsimp : (1 / (8 * s)) * (2 * s) = (1 / 4 : ℝ) := by field_simp [hs_pos.ne']; ring
      linarith
    have hqs_nn : 0 ≤ q ^ (2 * s) := by
      rw [hq_def]; exact Real.rpow_nonneg (Real.rpow_nonneg hR_pos.le γ) (2 * s)
    refine (mul_le_mul hcard_near (mul_le_mul_of_nonneg_left hqs_le (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    rw [hC_near, show ((2 * (d : ℝ) * (5 : ℝ) ^ d) * (R : ℝ) ^ (d : ℝ)) *
        (32 * B_mom ^ 2 * (R : ℝ) ^ (1 / 4 : ℝ)) =
      (32 * (2 * (d : ℝ) * (5 : ℝ) ^ d) * B_mom ^ 2) *
        ((R : ℝ) ^ (d : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hR_pos]
  have htsum_far : (∑' e, f_far e) ≤ C_far * (R : ℝ) ^ ((d : ℝ) + 1 / 4) := by
    have hle_Cfar : (∑' e, f_far e) ≤ C_far := by
      rw [hC_far, ← tsum_mul_left]
      exact hsum_far.tsum_le_tsum
        (fun e ↦ by
          dsimp [f_far]; split_ifs
          · exact mul_nonneg (by positivity) (hH_nn e)
          · exact le_rfl)
        (hH_sum.mul_left _)
    have hCfar_nn : 0 ≤ C_far := by
      rw [hC_far]; exact mul_nonneg (by positivity) (tsum_nonneg hH_nn)
    exact hle_Cfar.trans (by
      simpa using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow hR_one (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1 / 4)) hCfar_nn)
  have htsum_M : (∑' e, f_M e) ≤ C_loc_sum * (R : ℝ) ^ ((d : ℝ) + 1 / 4) := by
    rw [tsum_eq_sum (s := E_loc) fun e he ↦ ite_eq_right he]
    have hcongr : ∀ e ∈ E_loc, f_M e = 16 * ((2 * r_loc + 1 : ℕ) : ℝ) ^ (2 * d) := fun e he ↦ by
      dsimp [f_M]; rw [ite_eq_left he, mul_pow, ← pow_mul]; push_cast; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hd2_real : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hr_le_CR : (r_loc : ℝ) ≤ C_loc * (R : ℝ) := by
      have hpow : (R : ℝ) ^ (1 / (8 * (d : ℝ))) ≤ (R : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR_one
          ((div_le_one (by positivity)).mpr (by linarith))
      linarith [mul_le_mul_of_nonneg_left hpow hC_loc.le]
    have hcard_Eloc :
        (E_loc.card : ℝ) ≤ (2 * (d : ℝ) * (2 * C_loc + 3) ^ d) * (R : ℝ) ^ (d : ℝ) := by
      have h1 := card_intLatticeIncidentEdges_intLInfBall_le (0 : Fin d → ℤ) (R + r_loc)
      have h2 : ((2 * (R + r_loc) + 1 : ℕ) : ℝ) ^ d ≤ (2 * C_loc + 3) ^ d * (R : ℝ) ^ d := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d; push_cast; linarith
      exact (show (E_loc.card : ℝ) ≤ 2 * (d : ℝ) * ((2 * (R + r_loc) + 1 : ℕ) : ℝ) ^ d by
        exact_mod_cast h1).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
          (by rw [Real.rpow_natCast]; ring))
    have hr_pow : ((2 * r_loc + 1 : ℕ) : ℝ) ^ (2 * d) ≤
        (2 * C_loc) ^ (2 * d) * (R : ℝ) ^ (1 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ (by positivity) (show ((2 * r_loc + 1 : ℕ) : ℝ) ≤
        2 * C_loc * (R : ℝ) ^ (1 / (8 * (d : ℝ))) by push_cast; linarith) (2 * d)).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 / (8 * (d : ℝ)))) (2 * d),
        ← Real.rpow_mul hR_pos.le]
      congr 2; push_cast; field_simp; ring
    refine (mul_le_mul hcard_Eloc (mul_le_mul_of_nonneg_left hr_pow (by norm_num))
      (by positivity) (by positivity)).trans_eq ?_
    rw [hC_loc_sum, show ((2 * (d : ℝ) * (2 * C_loc + 3) ^ d) * (R : ℝ) ^ (d : ℝ)) *
        (16 * ((2 * C_loc) ^ (2 * d) * (R : ℝ) ^ (1 / 4 : ℝ))) =
      (16 * (2 * (d : ℝ) * (2 * C_loc + 3) ^ d) * (2 * C_loc) ^ (2 * d)) *
        ((R : ℝ) ^ (d : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hR_pos]
  refine (hD_sum.tsum_le_tsum hdom_le hdom_sum).trans ?_
  rw [(hsum_near.add hsum_far).tsum_add hsum_M, hsum_near.tsum_add hsum_far]
  refine (add_le_add (add_le_add htsum_near htsum_far) htsum_M).trans ?_
  have hpos := Real.rpow_pos_of_pos hR_pos ((d : ℝ) + 1 / 4)
  rw [hC_sum]; linarith

/-- **Uniform supercritical stretched-exponential concentration for local cluster-pattern sums**:
for $d \ge 2$, supercritical $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, any $c_{\mathrm{dev}} > 0$,
and any $C_{\mathrm{loc}} > 0$, there exist $C, \gamma > 0$ (uniform over
all $R, r_{\mathrm{loc}}, B, A, t$) such that whenever $R \ge 1$, $r_{\mathrm{loc}} + 1 \le
C_{\mathrm{loc}} R^{1 / (8 d)}$, $B \subseteq B^\infty_R(0)$, each $A_x$ ($x \in B$) is measurable
and invariant outside `intLatticeIncidentEdges d (intLInfBall x r_loc)`, and $t \ge
c_{\mathrm{dev}} R^{d - 1 / 4}$,
$$\mathbb{P}_p\bigl(\bigl|S_B(\omega) - \mathbb{E}_p[S_B]\bigr| \ge t\bigr) \le C \exp(-R^\gamma).$$
-/
@[megatheorem_corollary]
theorem localClusterPatternSum_stretched_exp_tail {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ))
    {c_dev C_loc : ℝ} (hc_dev : 0 < c_dev) (hC_loc : 0 < C_loc) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (R r_loc : ℕ), 1 ≤ R → ((r_loc : ℝ) + 1) ≤ C_loc * (R : ℝ) ^ (1 / (8 * (d : ℝ))) →
      ∀ (B : Finset (Fin d → ℤ)), B ⊆ intLInfBall 0 R →
      ∀ (A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig),
        (∀ x ∈ B, MeasurableSet (A x)) →
        (∀ x ∈ B, ∀ ω e b, e ∉ intLatticeIncidentEdges d (intLInfBall x r_loc) →
          (setCoord ω e b ∈ A x ↔ ω ∈ A x)) →
      ∀ t : ℝ, c_dev * (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤ t →
        ((intLatticeGraph d).bondMeasure p).real
            {ω | t ≤ |localClusterPatternSum d B A ω -
              ∫ ω', localClusterPatternSum d B A ω' ∂(intLatticeGraph d).bondMeasure p|} ≤
          C * Real.exp (-((R : ℝ) ^ γ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := ((d - 1 : ℕ) : ℝ) / (d : ℝ)
  let s : ℝ := (d : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := div_pos hd_pos hd1_pos
  let γ : ℝ := min (α / 2) (1 / (8 * s))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_le_half_α : γ ≤ α / 2 := min_le_left _ _
  have hγ_le_inv8s : γ ≤ 1 / (8 * s) := min_le_right _ _
  obtain ⟨B_mom, hB_mom, hmom⟩ := integral_rpow_finiteBondClusterCard_setCoord_false_le hd hp
  obtain ⟨C_tail, c_tail, hC_tail, hc_tail, htail⟩ :=
    kesten_zhang_finite_bondCluster_setCoord_false_tail hd hp
  let c₁ : ℝ := 2 * c_tail * (1 / 2 : ℝ) ^ (α / 2)
  let g_far : (Fin d → ℤ) → ℝ := fun w ↦
    ((intLInfNorm w : ℝ) ^ (2 * d)) * Real.exp (-c₁ * (intLInfNorm w : ℝ) ^ (α / 2))
  have hg_nn : ∀ w, 0 ≤ g_far w := fun _ ↦ by dsimp [g_far]; positivity
  have hg_sum : Summable g_far := summable_intLattice_pow_exp_neg (by positivity) (by positivity)
  let H_far : (intLatticeGraph d).edgeSet → ℝ := fun e ↦ g_far e.1.out.1 + g_far e.1.out.2
  have hH_nn : ∀ e, 0 ≤ H_far e := fun _ ↦ add_nonneg (hg_nn _) (hg_nn _)
  have hH_sum : Summable H_far := summable_edgeSet_endpoint_sum hg_nn hg_sum
  let C_near : ℝ := 32 * (2 * (d : ℝ) * (5 : ℝ) ^ d) * B_mom ^ 2
  let C_far : ℝ := 4 * max 1 C_tail * (∑' e, H_far e)
  let C_loc_sum : ℝ := 16 * (2 * (d : ℝ) * (2 * C_loc + 3) ^ d) * (2 * C_loc) ^ (2 * d)
  let C_sum : ℝ := C_near + C_far + C_loc_sum + 1
  have hC_sum_pos : 0 < C_sum := by
    have h2 : 0 ≤ C_far := mul_nonneg (by positivity) (tsum_nonneg hH_nn)
    dsimp [C_sum, C_near, C_loc_sum]; positivity
  let C_tot : ℝ := 2 * Real.sqrt (2 * bblmKappa) * Real.sqrt C_sum
  have hC_tot_pos : 0 < C_tot :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) bblmKappa_pos)))
      (Real.sqrt_pos.mpr hC_sum_pos)
  let R₁ : ℝ := max ((2 : ℝ) ^ (1 / γ)) (((C_tot / c_dev) * Real.exp 1) ^ 2 + 1)
  refine ⟨max 1 (Real.exp (R₁ ^ γ)), γ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hγ_pos,
    fun R r_loc hR hr_loc B hB A hA_meas hA_loc t ht ↦ ?_⟩
  let μ := (intLatticeGraph d).bondMeasure p
  let S := localClusterPatternSum d B A
  have hR_one : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  rcases lt_or_ge (R : ℝ) R₁ with hR_small | hR_large
  · refine measureReal_le_one.trans ?_
    calc (1 : ℝ) = Real.exp ((R : ℝ) ^ γ) * Real.exp (-((R : ℝ) ^ γ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ max 1 (Real.exp (R₁ ^ γ)) * Real.exp (-((R : ℝ) ^ γ)) :=
          mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.mpr (Real.rpow_le_rpow hR_pos.le hR_small.le hγ_pos.le)).trans
              (le_max_right 1 (Real.exp (R₁ ^ γ))))
            (Real.exp_nonneg _)
  · let q : ℝ := (R : ℝ) ^ γ
    have hq2 : 2 ≤ q := by
      have h2 : (2 : ℝ) ^ (1 / γ) ≤ (R : ℝ) := (le_max_left _ _).trans hR_large
      rw [show (2 : ℝ) = ((2 : ℝ) ^ (1 / γ)) ^ γ by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]]
      exact Real.rpow_le_rpow (by positivity) h2 hγ_pos.le
    have hq0 : 0 < q := by linarith
    have hq1 : 1 ≤ q := by linarith
    let D_cl : (intLatticeGraph d).edgeSet → (intLatticeGraph d).BondConfig → ℝ :=
      fun e ω ↦ ((((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) \
        (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩
          (B : Set (Fin d → ℤ))).ncard : ℝ)
    let M_loc : (intLatticeGraph d).edgeSet → ℝ := fun e ↦
      if e ∈ intLatticeIncidentEdges d (intLInfBall 0 (R + r_loc)) then
        (2 * (2 * r_loc + 1) ^ d : ℝ)
      else 0
    let D : (intLatticeGraph d).edgeSet → (intLatticeGraph d).BondConfig → ℝ :=
      fun e ω ↦ D_cl e ω + M_loc e
    have hD_cl_meas : ∀ e, Measurable (D_cl e) := measurable_clusterFlipCount d B
    have hD_cl_nn : ∀ e ω, 0 ≤ D_cl e ω := fun _ _ ↦ Nat.cast_nonneg _
    have hD_cl_le_card : ∀ e ω, D_cl e ω ≤ (B.card : ℝ) := fun _ _ ↦ by
      dsimp [D_cl]
      exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right B.finite_toSet).trans_eq
        (Set.ncard_coe_finset B)
    have hM_nn : ∀ e, 0 ≤ M_loc e := fun _ ↦ by dsimp [M_loc]; split_ifs <;> positivity
    have hD_meas : ∀ e, Measurable (D e) := fun e ↦ (hD_cl_meas e).add measurable_const
    have hD_nn : ∀ e ω, 0 ≤ D e ω := fun e ω ↦ add_nonneg (hD_cl_nn e ω) (hM_nn e)
    have hD_cl_int : ∀ e, Integrable (fun ω ↦ (D_cl e ω) ^ q) μ := fun e ↦
      Integrable.of_bound ((hD_cl_meas e).pow_const q).stronglyMeasurable.aestronglyMeasurable
        ((B.card : ℝ) ^ q) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD_cl_nn e ω) q)]
          exact Real.rpow_le_rpow (hD_cl_nn e ω) (hD_cl_le_card e ω) hq0.le)
    have hD_int : ∀ e, Integrable (fun ω ↦ (D e ω) ^ q) μ := fun e ↦
      Integrable.of_bound ((hD_meas e).pow_const q).stronglyMeasurable.aestronglyMeasurable
        (((B.card : ℝ) + M_loc e) ^ q) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD_nn e ω) q)]
          exact Real.rpow_le_rpow (hD_nn e ω) (add_le_add (hD_cl_le_card e ω) le_rfl) hq0.le)
    have hsplit_edge : ∀ e, (∫ ω, (D e ω) ^ q ∂μ) ^ (2 / q) ≤
        4 * (∫ ω, (D_cl e ω) ^ q ∂μ) ^ (2 / q) + 4 * (M_loc e) ^ 2 := fun e ↦ by
      have h := integral_rpow_two_div_le_of_le_add (μ := μ) hq2 (hD_nn e) (hD_cl_nn e)
        (fun _ ↦ hM_nn e) (fun _ ↦ le_rfl) (hD_int e) (hD_cl_int e) (integrable_const _)
      rwa [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (hM_nn e),
        mul_div_cancel₀ _ hq0.ne', Real.rpow_two, mul_add] at h
    have hM_eq : ∀ e, 4 * (M_loc e) ^ 2 = if e ∈ intLatticeIncidentEdges d
        (intLInfBall 0 (R + r_loc)) then 4 * (2 * (2 * r_loc + 1 : ℕ) ^ d : ℝ) ^ 2 else 0 :=
      fun e ↦ by dsimp [M_loc]; split_ifs <;> simp
    obtain ⟨hD_sum, htsum_total⟩ := localClusterPatternSum_tsum_bound_le hd hR hC_loc hr_loc
      hγ_le_inv8s hs_pos (rfl : q = (R : ℝ) ^ γ) hH_nn hH_sum
      (rfl : C_near = _) (rfl : C_far = _) (rfl : C_loc_sum = _) (rfl : C_sum = _)
      (D := fun e ↦ (∫ ω, (D e ω) ^ q ∂μ) ^ (2 / q))
      (fun e ↦ Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hD_nn e ω) q) _)
      (fun e _ ↦ (hsplit_edge e).trans <| by
        rw [← hM_eq e]
        linarith [localClusterPatternSum_near_edge_le (p := p) (B := B) hB_mom.le hq2
          (fun e w ↦ hmom e w hq1) e])
      (fun e he ↦ (hsplit_edge e).trans <| by
        rw [← hM_eq e]
        linarith [localClusterPatternSum_far_edge_le hR hB hC_tail hc_tail hγ_pos hγ_le_half_α rfl
          hq2 rfl htail he])
    have hS_meas : Measurable S := measurable_localClusterPatternSum hA_meas
    have hS_bdd : ∀ ω, |S ω| ≤ (B.card : ℝ) := fun ω ↦ by
      rw [abs_of_nonneg (localClusterPatternSum_nonneg d B A ω)]
      exact localClusterPatternSum_le_card d B A ω
    have hmes : (∫ ω, |S ω - ∫ ω', S ω' ∂μ| ^ q ∂μ) ^ (1 / q) ≤
        2 * Real.sqrt (2 * bblmKappa * q) *
          Real.sqrt (∑' e, (∫ ω, (D e ω) ^ q ∂μ) ^ (2 / q)) := by
      dsimp [μ]; rw [bondMeasure_def, bernoulliHomMeasure_def]
      exact bernoulliProdMeasure_lp_sub_mean_le (fun _ ↦ p) (Nat.cast_nonneg B.card) hq2
        hS_meas hS_bdd hD_meas hD_nn
        (fun e ω b ↦ abs_localClusterPatternSum_sub_setCoord_le hB hA_loc e ω b) hD_int hD_sum
    have hsqrt_q : Real.sqrt q ≤ (R : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; dsimp [q]; rw [← Real.rpow_mul hR_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hR_one ?_
      have h1_le_s : 1 ≤ s := (one_le_div hd1_pos).mpr (Nat.cast_le.mpr (by omega))
      have hγ8 : γ ≤ 1 / 8 := hγ_le_inv8s.trans <|
        (div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by norm_num)).mpr (by linarith)
      linarith
    have hsqrt_sum : Real.sqrt (∑' e, (∫ ω, (D e ω) ^ q ∂μ) ^ (2 / q)) ≤
        Real.sqrt C_sum * (R : ℝ) ^ ((d : ℝ) / 2 + 1 / 8) := by
      refine (Real.sqrt_le_sqrt htsum_total).trans_eq ?_
      rw [Real.sqrt_mul hC_sum_pos.le ((R : ℝ) ^ ((d : ℝ) + 1 / 4)),
        Real.sqrt_eq_rpow ((R : ℝ) ^ ((d : ℝ) + 1 / 4)), ← Real.rpow_mul hR_pos.le]
      congr 2; ring
    have hnorm_le : (∫ ω, |S ω - ∫ ω', S ω' ∂μ| ^ q ∂μ) ^ (1 / q) ≤
        C_tot * (R : ℝ) ^ ((d : ℝ) / 2 + 1 / 4) := by
      refine hmes.trans ?_
      rw [Real.sqrt_mul (mul_nonneg (by norm_num) bblmKappa_pos.le) q, ← mul_assoc]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_q (by positivity))
        hsqrt_sum (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      rw [show 2 * Real.sqrt (2 * bblmKappa) * (R : ℝ) ^ (1 / 8 : ℝ) *
        (Real.sqrt C_sum * (R : ℝ) ^ ((d : ℝ) / 2 + 1 / 8)) =
        C_tot * ((R : ℝ) ^ (1 / 8 : ℝ) * (R : ℝ) ^ ((d : ℝ) / 2 + 1 / 8)) by
          dsimp [C_tot]; ring, ← Real.rpow_add hR_pos]
      congr 2; ring
    exact (one_mul (Real.exp (-q)) ▸ localClusterPatternSum_markov_exp_tail hd hR hA_meas hC_tot_pos
      hc_dev hq0 ((le_max_right ((2 : ℝ) ^ (1 / γ)) _).trans hR_large) ht hnorm_le).trans
      (mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.exp_nonneg _))

end StretchedExponentialConcentration

/-! ### 2. Boundary Evaluation and Locality-Sharpness Counterexample (under standard Lean axioms)-/

section StandardLeanAxiomsWitnessesAndSharpness

/-- In the all-open bond configuration on $\mathbb{Z}^d$ ($d \ge 1$), the cluster-pattern sum with
trivial local event $A_x = \mathrm{univ}$ equals $|B|$. -/
theorem localClusterPatternSum_univ_allTrue {d : ℕ} (hd : 1 ≤ d) (B : Finset (Fin d → ℤ)) :
    localClusterPatternSum d B (fun _ ↦ Set.univ) (fun _ ↦ true) = (B.card : ℝ) := by
  classical
  have huniv : ∀ x : Fin d → ℤ,
      x ∈ (intLatticeGraph d).uniqueInfBondCluster (fun _ ↦ true) := fun x ↦ by
    rw [mem_uniqueInfBondCluster]
    have hcl : (intLatticeGraph d).bondCluster (fun _ ↦ true) x = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ by
        rw [mem_bondCluster, bondOpenGraph_true]
        exact (connected_intLatticeGraph d).preconnected x y
    rw [hcl]
    exact Set.infinite_univ_iff.mpr <| Infinite.of_injective
      (fun n : ℕ ↦ intAxisPoint d ⟨0, hd⟩ (n : ℤ)) fun m n h ↦ by
        exact_mod_cast (by simpa only [intAxisPoint_apply_self] using congrFun h ⟨0, hd⟩ :
          (m : ℤ) = (n : ℤ))
  rw [localClusterPatternSum_def]; simp [huniv]

/-- At $p = 1$ ($d \ge 1$), the expectation of `localClusterPatternSum d B (fun _ ↦ Set.univ)`
under `(intLatticeGraph d).bondMeasure 1` equals $|B|$. -/
theorem bondMeasure_one_localClusterPatternSum_univ {d : ℕ} (hd : 1 ≤ d)
    (B : Finset (Fin d → ℤ)) :
    ∫ ω, localClusterPatternSum d B (fun _ ↦ Set.univ) ω ∂(intLatticeGraph d).bondMeasure 1 =
      (B.card : ℝ) := by
  rw [integral_localClusterPatternSum (fun _ _ ↦ MeasurableSet.univ)]
  have hterm : ∀ x : Fin d → ℤ,
      ((intLatticeGraph d).bondMeasure 1).real
        ({ω | x ∈ (intLatticeGraph d).uniqueInfBondCluster ω} ∩ Set.univ) = 1 := fun x ↦ by
    rw [Set.inter_univ, show {ω : (intLatticeGraph d).BondConfig |
        x ∈ (intLatticeGraph d).uniqueInfBondCluster ω} =
      (intLatticeGraph d).bondInfClusterEvent x by
        ext ω; simp [mem_uniqueInfBondCluster, mem_bondInfClusterEvent], ← bondTheta_def]
    refine (intLatticeGraph d).bondTheta_one_of_infinite ?_
    refine (Set.infinite_univ_iff.mpr <| Infinite.of_injective
      (fun n : ℕ ↦ intAxisPoint d ⟨0, hd⟩ (n : ℤ)) fun m n h ↦ by
        exact_mod_cast (by simpa only [intAxisPoint_apply_self] using congrFun h ⟨0, hd⟩ :
          (m : ℤ) = (n : ℤ))).mono fun y _ ↦ (connected_intLatticeGraph d).preconnected x y
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]; simp

/-- **Sharpness of the spatial locality hypothesis in `localClusterPatternSum_stretched_exp_tail`**
(standard Lean axioms only): for every $d \ge 1$ and interior supercritical parameter
$p \in (p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0), 1)$, there exist a measurable family $A$ (violating
only the spatial locality hypothesis) and $c_{\mathrm{dev}} > 0$ for which stretched-exponential
decay fails at scale $c_{\mathrm{dev}} R^{d - 1 / 4}$. -/
theorem not_localClusterPatternSum_stretched_exp_without_locality {d : ℕ} (hd : 1 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig) (c_dev : ℝ),
      (∀ x, MeasurableSet (A x)) ∧ 0 < c_dev ∧
      ¬∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
        ∀ R : ℕ, 1 ≤ R →
          ((intLatticeGraph d).bondMeasure p).real
            {ω | c_dev * (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤
              |localClusterPatternSum d (intLInfBall 0 R) A ω -
                ∫ ω', localClusterPatternSum d (intLInfBall 0 R) A ω'
                  ∂(intLatticeGraph d).bondMeasure p|} ≤
            C * Real.exp (-((R : ℝ) ^ γ)) := by
  classical
  have hadj₀ : (intLatticeGraph d).Adj 0 (intAxisPoint d ⟨0, hd⟩ 1) := by
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_zero_left]; simp
  let e₀ : (intLatticeGraph d).edgeSet := ⟨s(0, intAxisPoint d ⟨0, hd⟩ 1),
    (intLatticeGraph d).mem_edgeSet.mpr hadj₀⟩
  let E_open : Set (intLatticeGraph d).BondConfig := {ω | ω e₀ = true}
  let E_closed : Set (intLatticeGraph d).BondConfig := {ω | ω e₀ = false}
  let A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig := fun _ ↦ E_open
  have hm_open : MeasurableSet E_open :=
    (measurableSet_singleton true).preimage (measurable_pi_apply e₀)
  have hθ_pos : 0 < (intLatticeGraph d).bondTheta p 0 :=
    (intLatticeGraph d).bondTheta_pos_of_bondCritProb_lt (connected_intLatticeGraph d) hp 0
  have hp_pos : 0 < (p : ℝ) := by
    rcases eq_or_lt_of_le p.2.1 with hp0 | hpos
    · have hpz : p = 0 := Subtype.ext hp0.symm; subst hpz; simp [bondTheta_zero] at hθ_pos
    · exact hpos
  let c_dev : ℝ := (p : ℝ) * (intLatticeGraph d).bondTheta p 0
  have hc_dev_pos : 0 < c_dev := mul_pos hp_pos hθ_pos
  refine ⟨A, c_dev, fun _ ↦ hm_open, hc_dev_pos, ?_⟩
  rintro ⟨C, γ, -, hγ, hbound⟩
  let μ := (intLatticeGraph d).bondMeasure p
  have hnot_tf : ¬ (true ≤ false) := by decide
  have hE_open_upper : IsUpperSet E_open := fun ω ω' hle hω ↦ by
    have h := hle e₀
    change ω e₀ = true at hω; change ω' e₀ = true
    rw [hω] at h
    cases h' : ω' e₀
    · rw [h'] at h; exact (hnot_tf h).elim
    · rfl
  have hlow : ∀ R : ℕ, 1 ≤ R → 1 - (p : ℝ) ≤ C * Real.exp (-((R : ℝ) ^ γ)) := fun R hR ↦ by
    let B := intLInfBall (0 : Fin d → ℤ) R
    have hmean_ge : c_dev * (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤
        ∫ ω', localClusterPatternSum d B A ω' ∂μ := by
      rw [integral_localClusterPatternSum (fun _ _ ↦ hm_open)]
      have hterm_ge : ∀ x ∈ B,
          c_dev ≤ μ.real ({ω | x ∈ (intLatticeGraph d).uniqueInfBondCluster ω} ∩ A x) := by
        intro x _
        rw [show {ω : (intLatticeGraph d).BondConfig |
            x ∈ (intLatticeGraph d).uniqueInfBondCluster ω} =
          (intLatticeGraph d).bondInfClusterEvent x by
            ext ω; simp [mem_uniqueInfBondCluster, mem_bondInfClusterEvent]]
        have hfkg : μ.real ((intLatticeGraph d).bondInfClusterEvent x) * μ.real E_open ≤
            μ.real ((intLatticeGraph d).bondInfClusterEvent x ∩ E_open) := by
          dsimp [μ]; rw [bondMeasure_def, bernoulliHomMeasure_def]
          exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (fun _ ↦ p)
            ((intLatticeGraph d).isUpperSet_bondInfClusterEvent x) hE_open_upper
            ((intLatticeGraph d).measurableSet_bondInfClusterEvent x) hm_open
        have hθ_x : μ.real ((intLatticeGraph d).bondInfClusterEvent x) =
            (intLatticeGraph d).bondTheta p 0 := by
          rw [← bondTheta_def, bondTheta_intLatticeGraph_eq p x]
        have hp_e : μ.real E_open = (p : ℝ) := by
          dsimp [μ, E_open]
          rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
        rwa [hθ_x, hp_e, mul_comm] at hfkg
      have hcard_ge : (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤ (B.card : ℝ) := by
        refine (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hR)
          (by linarith : ((d : ℝ) - 1 / 4) ≤ (d : ℝ))).trans ?_
        rw [Real.rpow_natCast, card_intLInfBall]
        exact_mod_cast Nat.pow_le_pow_left (by omega) d
      exact (mul_comm c_dev _ ▸ mul_le_mul_of_nonneg_right hcard_ge hc_dev_pos.le).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] :
          (B.card : ℝ) * c_dev = ∑ _x ∈ B, c_dev).trans_le (Finset.sum_le_sum hterm_ge))
    have hsub : E_closed ⊆ {ω | c_dev * (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤
        |localClusterPatternSum d B A ω - ∫ ω', localClusterPatternSum d B A ω' ∂μ|} := by
      intro ω hω
      have hS0 : localClusterPatternSum d B A ω = 0 := by
        rw [localClusterPatternSum_def]
        refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ ?_
        have htrue : ω e₀ = true := h.2
        have hfalse : ω e₀ = false := hω
        rw [hfalse] at htrue; exact Bool.false_ne_true htrue
      rw [Set.mem_ofPred_eq, hS0, zero_sub, abs_neg,
        abs_of_nonneg (integral_nonneg fun ω' ↦ localClusterPatternSum_nonneg d B A ω')]
      exact hmean_ge
    have hprob_closed : μ.real E_closed = 1 - (p : ℝ) := by
      dsimp [μ, E_closed]
      rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]
    exact hprob_closed.symm.trans_le ((measureReal_mono hsub).trans (hbound R hR))
  have htend : Tendsto (fun R : ℕ ↦ C * Real.exp (-((R : ℝ) ^ γ))) atTop (nhds 0) := by
    have harg : Tendsto (fun R : ℕ ↦ (R : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun R : ℕ ↦ Real.exp (-((R : ℝ) ^ γ))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
    simpa only [mul_zero] using hexp.const_mul C
  linarith [ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hlow⟩)]

/-- Concrete supercritical locality-sharpness witness in every dimension $d \ge 2$ at
$p = 3 / 4 \in (p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0), 1)$. -/
theorem exists_supercritical_not_localClusterPatternSum_stretched_exp_without_locality
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ (p : unitInterval) (A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig) (c_dev : ℝ),
      (intLatticeGraph d).bondCritProb 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      (∀ x, MeasurableSet (A x)) ∧ 0 < c_dev ∧
      ¬∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
        ∀ R : ℕ, 1 ≤ R →
          ((intLatticeGraph d).bondMeasure p).real
            {ω | c_dev * (R : ℝ) ^ ((d : ℝ) - 1 / 4) ≤
              |localClusterPatternSum d (intLInfBall 0 R) A ω -
                ∫ ω', localClusterPatternSum d (intLInfBall 0 R) A ω'
                  ∂(intLatticeGraph d).bondMeasure p|} ≤
            C * Real.exp (-((R : ℝ) ^ γ)) := by
  let p : unitInterval := ⟨3 / 4, by norm_num⟩
  have hp_gt : (intLatticeGraph d).bondCritProb 0 < (p : ℝ) :=
    lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_half hd 0) (by norm_num [p])
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  obtain ⟨A, c_dev, hmA, hc_dev, hnot⟩ :=
    not_localClusterPatternSum_stretched_exp_without_locality (by omega) hp_gt hp1
  exact ⟨p, A, c_dev, hp_gt, hp1, hmA, hc_dev, hnot⟩

end StandardLeanAxiomsWitnessesAndSharpness

end PaperLib.SimpleGraph
