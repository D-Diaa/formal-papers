module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Shalom's Product Reduced 1-Cohomology Vanishing Theorem

We prove the circumcenter lemma for bounded 1-cocycles and Shalom's vanishing theorem for
reduced 1-cohomology of products of second-countable locally compact groups acting orthogonally
on a real Hilbert space:

1. `Group.BurgerMozes.exists_fixed_of_bounded_cocycle`: every bounded 1-cocycle of an orthogonal
   representation on a complete real Hilbert space is a 1-coboundary.
2. `Group.BurgerMozes.reducedCohomology_vanishing_prod`: if `G₁, G₂` are second-countable
   topological groups, `K₁ ≤ G₁` is a compact open subgroup, and `π : G₁ × G₂ →* (ℋ ≃ₗᵢ[ℝ] ℋ)` is
   a strongly continuous orthogonal representation on a complete real Hilbert space with
   `ℋ^{G₁} = 0` and `ℋ^{G₂} = 0`, then every continuous 1-cocycle `b : G₁ × G₂ → ℋ` lies in the
   closure of the 1-coboundaries uniformly on compact subsets of `G₁ × G₂`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace Group.BurgerMozes

/-! ### 1. Circumcenter Lemma for Bounded 1-Cocycles -/

section HilbertCircumcenter

private lemma parallelogram_midpoint {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (u v y : ℋ) :
    ‖u - v‖ ^ 2 = 2 * ‖u - y‖ ^ 2 + 2 * ‖v - y‖ ^ 2 - 4 * ‖((1 / 2 : ℝ) • (u + v)) - y‖ ^ 2 := by
  have h1 : (u - y) + (v - y) = (2 : ℝ) • (((1 / 2 : ℝ) • (u + v)) - y) := by
    rw [smul_sub, smul_smul]; norm_num; module
  have h2 : (u - y) - (v - y) = u - v := by abel
  have hp := parallelogram_law_with_norm ℝ (u - y) (v - y)
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
  nlinarith

/-- Any bounded 1-cocycle for an orthogonal representation of a group on a complete real Hilbert
space is a coboundary (via the unique circumcenter of its orbit). -/
theorem exists_fixed_of_bounded_cocycle {K : Type*} [Group K]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (ρ : K →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : K → ℋ)
    (hb_cocycle : ∀ k₁ k₂ : K, b (k₁ * k₂) = b k₁ + ρ k₁ (b k₂))
    {M : ℝ} (hb_bdd : ∀ k : K, ‖b k‖ ≤ M) :
    ∃ v : ℋ, ∀ k : K, b k = ρ k v - v := by
  have hM : 0 ≤ M := (norm_nonneg (b 1)).trans (hb_bdd 1)
  let A : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ x : ℋ, ∀ k : K, ‖b k - x‖ ≤ r}
  have hA_nonempty : A.Nonempty := ⟨M, hM, 0, fun k ↦ by simpa using hb_bdd k⟩
  have hA_bddBelow : BddBelow A := ⟨0, fun r hr ↦ hr.1⟩
  let R : ℝ := sInf A
  have hR_nonneg : 0 ≤ R := le_csInf hA_nonempty (fun r hr ↦ hr.1)
  have hsq_bound : ∀ {u v : ℋ} {r₁ r₂ : ℝ},
      (∀ k, ‖b k - u‖ ≤ r₁) → (∀ k, ‖b k - v‖ ≤ r₂) →
      ‖u - v‖ ^ 2 ≤ 2 * r₁ ^ 2 + 2 * r₂ ^ 2 - 4 * R ^ 2 := by
    intro u v r₁ r₂ hu hv
    by_contra hlt
    push Not at hlt
    have h4 : 0 < 4 * R ^ 2 + ‖u - v‖ ^ 2 - (2 * r₁ ^ 2 + 2 * r₂ ^ 2) := by linarith
    have hRpos : 0 < R := by
      by_contra hR0
      have hRz : R = 0 := le_antisymm (not_lt.mp hR0) hR_nonneg
      have := parallelogram_midpoint u v (b 1)
      have h1 : ‖u - b 1‖ ≤ r₁ := by rw [norm_sub_rev]; exact hu 1
      have h2 : ‖v - b 1‖ ≤ r₂ := by rw [norm_sub_rev]; exact hv 1
      have h1s : ‖u - b 1‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg (u - b 1)]
      have h2s : ‖v - b 1‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith [norm_nonneg (v - b 1)]
      nlinarith [sq_nonneg ‖((1 / 2 : ℝ) • (u + v)) - b 1‖]
    let m := (1 / 2 : ℝ) • (u + v)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
        4 * (R - δ) ^ 2 > 2 * r₁ ^ 2 + 2 * r₂ ^ 2 - ‖u - v‖ ^ 2 := by
      let d := (4 * R ^ 2 + ‖u - v‖ ^ 2 - (2 * r₁ ^ 2 + 2 * r₂ ^ 2)) / (16 * R)
      refine ⟨min (R / 2) d, lt_min (half_pos hRpos) (div_pos h4 (by positivity)),
        (min_le_left _ _).trans_lt (half_lt_self hRpos), ?_⟩
      have hd1 : min (R / 2) d ≤ d := min_le_right _ _
      have h8 : 8 * R * min (R / 2) d ≤ 8 * R * d :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
      have h8d : 8 * R * d = (4 * R ^ 2 + ‖u - v‖ ^ 2 - (2 * r₁ ^ 2 + 2 * r₂ ^ 2)) / 2 := by
        dsimp [d]; field_simp; ring
      nlinarith [sq_nonneg (min (R / 2) d)]
    have hnot : R - δ ∉ A := fun hmem ↦ not_lt_of_ge (csInf_le hA_bddBelow hmem) (by linarith)
    have hex : ∃ k : K, R - δ < ‖b k - m‖ := by
      by_contra hall
      push Not at hall
      exact hnot ⟨by linarith, m, hall⟩
    obtain ⟨k, hk⟩ := hex
    have hp := parallelogram_midpoint u v (b k)
    have hu1 : ‖u - b k‖ ≤ r₁ := by rw [norm_sub_rev]; exact hu k
    have hv1 : ‖v - b k‖ ≤ r₂ := by rw [norm_sub_rev]; exact hv k
    have hm1 : R - δ < ‖m - b k‖ := by rwa [norm_sub_rev]
    have hu2 : ‖u - b k‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg (u - b k)]
    have hv2 : ‖v - b k‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith [norm_nonneg (v - b k)]
    have hm2 : (R - δ) ^ 2 < ‖m - b k‖ ^ 2 := by nlinarith [hδ_lt.1]
    nlinarith [hδ_lt.2]
  have hseq_ex : ∀ n : ℕ, ∃ x : ℋ, ∀ k : K, ‖b k - x‖ ≤ R + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, hrA, hrl⟩ := exists_lt_of_csInf_lt hA_nonempty (lt_add_of_pos_right R hpos)
    obtain ⟨-, x, hx⟩ := hrA
    exact ⟨x, fun k ↦ (hx k).trans hrl.le⟩
  choose x hx using hseq_ex
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * R + 4) / (ε ^ 2) + 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := hsq_bound (hx m) (hx n)
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hinv_le1 : 1 / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one hN1]; linarith
    have hinv_lt : (8 * R + 4) * (1 / ((N : ℝ) + 1)) < ε ^ 2 := by
      have h1 : (8 * R + 4) / ε ^ 2 < (N : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at h1
      calc (8 * R + 4) * (1 / ((N : ℝ) + 1)) = (8 * R + 4) / ((N : ℝ) + 1) := by ring
        _ < ε ^ 2 := (div_lt_iff₀ hN1).mpr (by linarith)
    have hsq_lt : ‖x m - x n‖ ^ 2 < ε ^ 2 := by
      have h1 : (R + 1 / ((m : ℝ) + 1)) ^ 2 ≤ (R + 1 / ((N : ℝ) + 1)) ^ 2 := by
        nlinarith [hR_nonneg, show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
      have h2 : (R + 1 / ((n : ℝ) + 1)) ^ 2 ≤ (R + 1 / ((N : ℝ) + 1)) ^ 2 := by
        nlinarith [hR_nonneg, show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      have hsq1 : (1 / ((N : ℝ) + 1)) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
        nlinarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
      nlinarith
    nlinarith [norm_nonneg (x m - x n)]
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx₀_rad : ∀ k : K, ‖b k - x₀‖ ≤ R := fun k ↦ by
    have ht1 : Tendsto (fun n ↦ ‖b k - x n‖) atTop (𝓝 ‖b k - x₀‖) :=
      ((continuous_const.sub continuous_id).norm.tendsto x₀).comp hx₀
    have ht2 : Tendsto (fun n : ℕ ↦ R + 1 / ((n : ℝ) + 1)) atTop (𝓝 (R + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht2
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun n ↦ hx n k)
  refine ⟨-x₀, fun k₀ ↦ ?_⟩
  have hy_rad : ∀ k : K, ‖b k - (ρ k₀ x₀ + b k₀)‖ ≤ R := fun k ↦ by
    have hk : b k = b k₀ + ρ k₀ (b (k₀⁻¹ * k)) := by
      rw [← hb_cocycle k₀ (k₀⁻¹ * k), mul_inv_cancel_left]
    have hsub : b k - (ρ k₀ x₀ + b k₀) = ρ k₀ (b (k₀⁻¹ * k) - x₀) := by
      rw [hk, map_sub]; abel
    rw [hsub, (ρ k₀).norm_map]
    exact hx₀_rad (k₀⁻¹ * k)
  have hdiff0 : ‖x₀ - (ρ k₀ x₀ + b k₀)‖ ^ 2 ≤ 0 := by
    have := hsq_bound hx₀_rad hy_rad
    linarith
  have heq : x₀ = ρ k₀ x₀ + b k₀ := sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [norm_nonneg (x₀ - (ρ k₀ x₀ + b k₀))]))
  rw [map_neg]
  calc b k₀ = x₀ - ρ k₀ x₀ := eq_sub_of_add_eq' heq.symm
    _ = -ρ k₀ x₀ - -x₀ := by abel

end HilbertCircumcenter

/-! ### 2. Shared Hilbert-Space Operator Helpers & Product Vanishing -/

section ProductReducedCohomology

private lemma linearIsometryEquiv_mul_apply {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (U V : ℋ ≃ₗᵢ[ℝ] ℋ) (x : ℋ) : (U * V) x = U (V x) := rfl

private lemma linearIsometryEquiv_one_apply {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (x : ℋ) : (1 : ℋ ≃ₗᵢ[ℝ] ℋ) x = x := rfl

/-- Adjoint formula for an orthogonal group representation. -/
lemma orth_inner_symm {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    {G : Type*} [Group G] (π : G →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (g : G) (x y : ℋ) :
    ⟪π g x, y⟫ = ⟪x, π g⁻¹ y⟫ := by
  have hy : π g (π g⁻¹ y) = y := by
    rw [← linearIsometryEquiv_mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  conv_lhs => rw [← hy]
  exact (π g).inner_map_map x (π g⁻¹ y)

/-- Contraction powers remain contractions. -/
lemma opNorm_pow_le_one {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    {T : ℋ →L[ℝ] ℋ} (hT : ‖T‖ ≤ 1) : ∀ k : ℕ, ‖T ^ k‖ ≤ 1
  | 0 => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  | k + 1 => by
    rw [pow_succ']
    calc ‖T.comp (T ^ k)‖ ≤ ‖T‖ * ‖T ^ k‖ := ContinuousLinearMap.opNorm_comp_le T (T ^ k)
      _ ≤ 1 * 1 := mul_le_mul hT (opNorm_pow_le_one hT k) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private abbrev toCLM {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (U : ℋ ≃ₗᵢ[ℝ] ℋ) : ℋ →L[ℝ] ℋ :=
  U.toLinearIsometry.toContinuousLinearMap

private lemma opNorm_toCLM_le_one {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (U : ℋ ≃ₗᵢ[ℝ] ℋ) :
    ‖toCLM U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [toCLM]

private def optionNatEquiv : Option ℕ ≃ ℕ where
  toFun
    | none => 0
    | some n => n + 1
  invFun
    | 0 => none
    | n + 1 => some n
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv
    | 0 => rfl
    | _ + 1 => rfl

private lemma summable_option_nat_iff {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] {f : Option ℕ → M} :
    Summable f ↔ Summable (fun n : ℕ ↦ f (some n)) := by
  have h1 : Summable f ↔ Summable (fun n : ℕ ↦ f (optionNatEquiv.symm n)) :=
    (optionNatEquiv.symm.summable_iff).symm
  rw [h1, ← summable_nat_add_iff 1]
  rfl

private lemma tsum_option_nat {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [T2Space M] {f : Option ℕ → M} (hf : Summable f) :
    ∑' i : Option ℕ, f i = f none + ∑' n : ℕ, f (some n) := by
  rw [← optionNatEquiv.symm.tsum_eq f]
  exact (optionNatEquiv.symm.summable_iff.mpr hf).tsum_eq_zero_add

private lemma starProjection_selfAdjoint {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (V : Submodule ℝ ℋ) [V.HasOrthogonalProjection] (x y : ℋ) :
    ⟪V.starProjection x, y⟫ = ⟪x, V.starProjection y⟫ := by
  have hx : ⟪x - V.starProjection x, V.starProjection y⟫ = 0 :=
    V.starProjection_inner_eq_zero x (V.starProjection y) (V.starProjection_apply_mem y)
  have hy : ⟪y - V.starProjection y, V.starProjection x⟫ = 0 :=
    V.starProjection_inner_eq_zero y (V.starProjection x) (V.starProjection_apply_mem x)
  rw [inner_sub_left] at hx hy
  rw [real_inner_comm y (V.starProjection x)]
  linarith [real_inner_comm (V.starProjection x) (V.starProjection y)]

private lemma starProjection_inner_self {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (V : Submodule ℝ ℋ) [V.HasOrthogonalProjection] (x : ℋ) :
    ⟪V.starProjection x, x⟫ = ‖V.starProjection x‖ ^ 2 := by
  have hx : ⟪x - V.starProjection x, V.starProjection x⟫ = 0 :=
    V.starProjection_inner_eq_zero x (V.starProjection x) (V.starProjection_apply_mem x)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hx
  linarith

private lemma starProjection_comm_of_invariant {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (V : Submodule ℝ ℋ) [V.HasOrthogonalProjection]
    (U : ℋ ≃ₗᵢ[ℝ] ℋ) (hU : ∀ v ∈ V, U v ∈ V) (hUinv : ∀ v ∈ V, U.symm v ∈ V) (x : ℋ) :
    U (V.starProjection x) = V.starProjection (U x) := by
  symm
  refine V.eq_starProjection_of_mem_orthogonal (hU _ (V.starProjection_apply_mem x)) ?_
  rw [Submodule.mem_orthogonal']
  intro w hw
  rw [← map_sub, ← U.apply_symm_apply w, U.inner_map_map]
  exact V.starProjection_inner_eq_zero x (U.symm w) (hUinv w hw)

/-- An injective bounded self-adjoint operator on a Hilbert space has dense range. -/
lemma dense_range_of_selfAdjoint_inj {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] (L : ℋ →L[ℝ] ℋ)
    (hL_sa : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫) (hL_inj : ∀ x, L x = 0 → x = 0) :
    Dense (LinearMap.range L.toLinearMap : Set ℋ) := by
  have horth : (LinearMap.range L.toLinearMap)ᗮ = ⊥ := by
    ext z
    simp only [Submodule.mem_orthogonal, Submodule.mem_bot, LinearMap.mem_range]
    constructor
    · intro hz
      have h1 : ∀ a : ℋ, ⟪a, L z⟫ = 0 := fun a ↦ by
        rw [← hL_sa]; exact hz (L a) ⟨a, rfl⟩
      exact hL_inj z (inner_self_eq_zero.mp (h1 (L z)))
    · rintro rfl _ _; exact inner_zero_right _
  have htop : (LinearMap.range L.toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  rw [dense_iff_closure_eq]
  exact congrArg (fun M : Submodule ℝ ℋ ↦ (M : Set ℋ)) htop

private lemma resolvent_id_sub {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] (T : ℋ →L[ℝ] ℋ) (hT_norm : ‖T‖ ≤ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let R : ℋ →L[ℝ] ℋ := ∑' k : ℕ, (r ^ k) • (T ^ k)
    let P : ℋ →L[ℝ] ℋ := (1 - r) • (R.comp T)
    ‖R‖ ≤ (1 - r)⁻¹ ∧ ‖P‖ ≤ 1 ∧
      R.comp (ContinuousLinearMap.id ℝ ℋ - T) = ContinuousLinearMap.id ℝ ℋ - P ∧
      (ContinuousLinearMap.id ℝ ℋ - T).comp R = ContinuousLinearMap.id ℝ ℋ - P ∧
      P.comp (ContinuousLinearMap.id ℝ ℋ - T) =
        (1 - r) • (T.comp (ContinuousLinearMap.id ℝ ℋ - P)) := by
  have hsum_r : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0.le hr1
  have hnorm_k : ∀ k : ℕ, ‖(r ^ k) • (T ^ k)‖ ≤ r ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le k)]
    have hTk : ‖T ^ k‖ ≤ 1 := opNorm_pow_le_one hT_norm k
    nlinarith [pow_nonneg hr0.le k]
  have hsum_R_norm : Summable (fun k : ℕ ↦ ‖(r ^ k) • (T ^ k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_k hsum_r
  have hsum_R : Summable (fun k : ℕ ↦ (r ^ k) • (T ^ k)) :=
    Summable.of_norm_bounded hsum_r hnorm_k
  let R : ℋ →L[ℝ] ℋ := ∑' k : ℕ, (r ^ k) • (T ^ k)
  let P : ℋ →L[ℝ] ℋ := (1 - r) • (R.comp T)
  have hR_norm : ‖R‖ ≤ (1 - r)⁻¹ := by
    calc ‖R‖ ≤ ∑' k : ℕ, ‖(r ^ k) • (T ^ k)‖ := norm_tsum_le_tsum_norm hsum_R_norm
      _ ≤ ∑' k : ℕ, r ^ k := Summable.tsum_le_tsum hnorm_k hsum_R_norm hsum_r
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0.le hr1
  have hP_norm : ‖P‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 - r) * ‖R.comp T‖ ≤ (1 - r) * (‖R‖ * ‖T‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le R T) (by linarith)
      _ ≤ (1 - r) * ((1 - r)⁻¹ * 1) := by gcongr
      _ = 1 := by field_simp
  have hsum_RT : Summable (fun k : ℕ ↦ ((r ^ k) • (T ^ k)).comp T) :=
    (hsum_R.hasSum.map (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip T).toLinearMap)
      (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip T).continuous)).summable
  have hR_shift : R = ContinuousLinearMap.id ℝ ℋ + r • (R.comp T) := by
    have h0 := hsum_R.tsum_eq_zero_add
    have hcomp_R : R.comp T = ∑' k : ℕ, ((r ^ k) • (T ^ k)).comp T :=
      ((hsum_R.hasSum.map (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip T).toLinearMap)
        (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip T).continuous)).tsum_eq).symm
    have htail : (∑' k : ℕ, (r ^ (k + 1)) • (T ^ (k + 1))) = r • (R.comp T) := by
      rw [hcomp_R, ← hsum_RT.tsum_const_smul r]
      refine tsum_congr fun k ↦ ?_
      ext v
      rw [pow_succ, pow_succ]
      change (r ^ k * r) • ((T ^ k) (T v)) = r • ((r ^ k) • ((T ^ k) (T v)))
      rw [smul_smul, mul_comm]
    conv_lhs => rw [show R = ∑' k : ℕ, (r ^ k) • (T ^ k) from rfl, h0, htail]
    rw [pow_zero, pow_zero, one_smul]; rfl
  have hRT_comm : R.comp T = T.comp R := by
    have hL : R.comp T = ∑' k : ℕ, ((r ^ k) • (T ^ k)).comp T :=
      ((hsum_R.hasSum.map (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip T).toLinearMap)
        (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip T).continuous)).tsum_eq).symm
    have hR' : T.comp R = ∑' k : ℕ, T.comp ((r ^ k) • (T ^ k)) :=
      ((hsum_R.hasSum.map ((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ T).toLinearMap)
        ((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ T).continuous)).tsum_eq).symm
    rw [hL, hR']
    refine tsum_congr fun k ↦ ?_
    ext v
    have hTk : (T ^ k) (T v) = T ((T ^ k) v) := by
      change ((T ^ k) * T) v = (T * (T ^ k)) v
      rw [Commute.pow_self T k]
    simp [hTk]
  have hR_sub : R.comp (ContinuousLinearMap.id ℝ ℋ - T) = ContinuousLinearMap.id ℝ ℋ - P := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
    calc R - R.comp T = (ContinuousLinearMap.id ℝ ℋ + r • (R.comp T)) - R.comp T := by
          rw [← hR_shift]
      _ = ContinuousLinearMap.id ℝ ℋ - (1 - r) • (R.comp T) := by
          rw [sub_smul, one_smul]; abel
  have hsub_R : (ContinuousLinearMap.id ℝ ℋ - T).comp R = ContinuousLinearMap.id ℝ ℋ - P := by
    calc (ContinuousLinearMap.id ℝ ℋ - T).comp R
        = R - T.comp R := by rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
      _ = R - R.comp T := by rw [hRT_comm]
      _ = R.comp (ContinuousLinearMap.id ℝ ℋ - T) := by
          rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      _ = ContinuousLinearMap.id ℝ ℋ - P := hR_sub
  have hP_sub : P.comp (ContinuousLinearMap.id ℝ ℋ - T) =
      (1 - r) • (T.comp (ContinuousLinearMap.id ℝ ℋ - P)) := by
    ext v
    have h1 : P ((ContinuousLinearMap.id ℝ ℋ - T) v) =
        (1 - r) • (T (R ((ContinuousLinearMap.id ℝ ℋ - T) v))) := by
      change (1 - r) • ((R.comp T) ((ContinuousLinearMap.id ℝ ℋ - T) v)) = _
      rw [hRT_comm]; rfl
    change P ((ContinuousLinearMap.id ℝ ℋ - T) v) = _
    rw [h1]
    have h2 : R ((ContinuousLinearMap.id ℝ ℋ - T) v) = (ContinuousLinearMap.id ℝ ℋ - P) v :=
      DFunLike.congr_fun hR_sub v
    rw [h2]; rfl
  exact ⟨hR_norm, hP_norm, hR_sub, hsub_R, hP_sub⟩

private lemma resolvent_comm_of_comm {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] (T : ℋ →L[ℝ] ℋ) (hT_norm : ‖T‖ ≤ 1) (U : ℋ →L[ℝ] ℋ)
    (hcomm : U.comp T = T.comp U) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    U.comp (∑' k : ℕ, (r ^ k) • (T ^ k)) = (∑' k : ℕ, (r ^ k) • (T ^ k)).comp U := by
  have hsum_r : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0.le hr1
  have hsum_R : Summable (fun k : ℕ ↦ (r ^ k) • (T ^ k)) :=
    Summable.of_norm_bounded hsum_r fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le k)]
      have hTk : ‖T ^ k‖ ≤ 1 := opNorm_pow_le_one hT_norm k
      nlinarith [pow_nonneg hr0.le k]
  have hL : U.comp (∑' k : ℕ, (r ^ k) • (T ^ k)) =
      ∑' k : ℕ, U.comp ((r ^ k) • (T ^ k)) :=
    ((hsum_R.hasSum.map ((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ U).toLinearMap)
      ((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ U).continuous)).tsum_eq).symm
  have hR : (∑' k : ℕ, (r ^ k) • (T ^ k)).comp U =
      ∑' k : ℕ, ((r ^ k) • (T ^ k)).comp U :=
    ((hsum_R.hasSum.map (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip U).toLinearMap)
      (((ContinuousLinearMap.compL ℝ ℋ ℋ ℋ).flip U).continuous)).tsum_eq).symm
  rw [hL, hR]
  refine tsum_congr fun k ↦ ?_
  have hpow : U * (T ^ k) = (T ^ k) * U := Commute.pow_right hcomm k
  ext v
  have hpow' : U ((T ^ k) v) = (T ^ k) (U v) := DFunLike.congr_fun hpow v
  simp [hpow']

private lemma resolvent_sa {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] (T : ℋ →L[ℝ] ℋ) (hT_norm : ‖T‖ ≤ 1)
    (hT_sa : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let R : ℋ →L[ℝ] ℋ := ∑' k : ℕ, (r ^ k) • (T ^ k)
    ∀ x y : ℋ, ⟪R x, y⟫ = ⟪x, R y⟫ := by
  intro R
  have hsum_r : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0.le hr1
  have hsum_R : Summable (fun k : ℕ ↦ (r ^ k) • (T ^ k)) :=
    Summable.of_norm_bounded hsum_r fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le k)]
      have hTk : ‖T ^ k‖ ≤ 1 := opNorm_pow_le_one hT_norm k
      nlinarith [pow_nonneg hr0.le k]
  have hpow_sa : ∀ (k : ℕ) (x y : ℋ), ⟪(T ^ k) x, y⟫ = ⟪x, (T ^ k) y⟫ := fun k ↦ by
    induction k with
    | zero => intro x y; rfl
    | succ k ih =>
      intro x y
      rw [pow_succ']
      change ⟪T ((T ^ k) x), y⟫ = ⟪x, T ((T ^ k) y)⟫
      rw [hT_sa, ih]
      have hcomm : T ((T ^ k) y) = (T ^ k) (T y) := by
        change (T * (T ^ k)) y = ((T ^ k) * T) y
        rw [Commute.pow_self T k]
      rw [← hcomm]
  have hR_apply : ∀ x : ℋ, R x = ∑' k : ℕ, (r ^ k) • ((T ^ k) x) := fun x ↦
    ((hsum_R.hasSum.map (ContinuousLinearMap.apply ℝ ℋ x).toLinearMap
      (ContinuousLinearMap.apply ℝ ℋ x).continuous).tsum_eq).symm
  have hsum_v : ∀ x : ℋ, Summable (fun k : ℕ ↦ (r ^ k) • ((T ^ k) x)) := fun x ↦
    (hsum_R.hasSum.map (ContinuousLinearMap.apply ℝ ℋ x).toLinearMap
      (ContinuousLinearMap.apply ℝ ℋ x).continuous).summable
  intro x y
  rw [hR_apply x, hR_apply y]
  have hL : ⟪∑' k : ℕ, (r ^ k) • ((T ^ k) x), y⟫ =
      ∑' k : ℕ, r ^ k * ⟪(T ^ k) x, y⟫ := by
    have hmap : ∑' k : ℕ, ⟪y, (r ^ k) • ((T ^ k) x)⟫ =
        ⟪y, ∑' k : ℕ, (r ^ k) • ((T ^ k) x)⟫ :=
      ((hsum_v x).hasSum.map ((innerSL ℝ y).toLinearMap) (innerSL ℝ y).continuous).tsum_eq
    rw [real_inner_comm, ← hmap]
    exact tsum_congr fun k ↦ by rw [inner_smul_right, real_inner_comm]
  have hR' : ⟪x, ∑' k : ℕ, (r ^ k) • ((T ^ k) y)⟫ =
      ∑' k : ℕ, r ^ k * ⟪x, (T ^ k) y⟫ := by
    have hmap : ∑' k : ℕ, ⟪x, (r ^ k) • ((T ^ k) y)⟫ =
        ⟪x, ∑' k : ℕ, (r ^ k) • ((T ^ k) y)⟫ :=
      ((hsum_v y).hasSum.map ((innerSL ℝ x).toLinearMap) (innerSL ℝ x).continuous).tsum_eq
    rw [← hmap]
    exact tsum_congr fun k ↦ by rw [inner_smul_right]
  rw [hL, hR']
  exact tsum_congr fun k ↦ by rw [hpow_sa k x y]

private lemma resolvent_P_tendsto_zero {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (T : ℋ →L[ℝ] ℋ) (hT_norm : ‖T‖ ≤ 1)
    (hT_sa : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hker : ∀ x : ℋ, T x = x → x = 0) (y : ℋ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ r : ℝ, r₀ ≤ r → r < 1 →
        ‖((1 - r) • ((∑' k : ℕ, (r ^ k) • (T ^ k)).comp T)) y‖ < ε := by
  let L : ℋ →L[ℝ] ℋ := ContinuousLinearMap.id ℝ ℋ - T
  have hdense : Dense (LinearMap.range L.toLinearMap : Set ℋ) :=
    dense_range_of_selfAdjoint_inj L
      (fun a b ↦ by
        change ⟪a - T a, b⟫ = ⟪a, b - T b⟫
        rw [inner_sub_left, inner_sub_right, hT_sa a b])
      (fun z hz ↦ hker z (sub_eq_zero.mp hz).symm)
  obtain ⟨u, ⟨x, rfl⟩, hux⟩ := Metric.mem_closure_iff.mp (hdense y) (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hux
  let r₀ : ℝ := max (1 / 2) (1 - ε / (4 * (‖x‖ + 1)))
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (by
    have : 0 < ε / (4 * (‖x‖ + 1)) := by positivity
    linarith)
  refine ⟨r₀, hr₀_pos, hr₀_lt, fun r hr0 hr1 ↦ ?_⟩
  have hr_pos : 0 < r := hr₀_pos.trans_le hr0
  obtain ⟨-, hP_norm, -, -, hP_sub⟩ := resolvent_id_sub T hT_norm hr_pos hr1
  let P : ℋ →L[ℝ] ℋ := (1 - r) • ((∑' k : ℕ, (r ^ k) • (T ^ k)).comp T)
  have h1 : ‖P (y - L x)‖ < ε / 2 := by
    calc ‖P (y - L x)‖ ≤ ‖P‖ * ‖y - L x‖ := P.le_opNorm _
      _ ≤ 1 * ‖y - L x‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
      _ = ‖y - L x‖ := one_mul _
      _ < ε / 2 := hux
  have h2 : ‖P (L x)‖ ≤ ε / 2 := by
    have hEq : P (L x) = (1 - r) • (T ((ContinuousLinearMap.id ℝ ℋ - P) x)) :=
      DFunLike.congr_fun hP_sub x
    rw [hEq, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hTx : ‖T ((ContinuousLinearMap.id ℝ ℋ - P) x)‖ ≤ 2 * ‖x‖ := by
      calc ‖T (x - P x)‖ ≤ ‖T‖ * ‖x - P x‖ := T.le_opNorm _
        _ ≤ 1 * ‖x - P x‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)
        _ = ‖x - P x‖ := one_mul _
        _ ≤ ‖x‖ + ‖P x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖P‖ * ‖x‖ := add_le_add le_rfl (P.le_opNorm x)
        _ ≤ ‖x‖ + 1 * ‖x‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg x))
        _ = 2 * ‖x‖ := by ring
    have h1r : 1 - r ≤ ε / (4 * (‖x‖ + 1)) := by
      have := le_trans (le_max_right (1 / 2) (1 - ε / (4 * (‖x‖ + 1)))) hr0
      linarith
    have hdenom : 0 < ‖x‖ + 1 := by positivity
    calc (1 - r) * ‖T (x - P x)‖ ≤ (1 - r) * (2 * ‖x‖) :=
          mul_le_mul_of_nonneg_left hTx (by linarith)
      _ ≤ (ε / (4 * (‖x‖ + 1))) * (2 * ‖x‖) :=
          mul_le_mul_of_nonneg_right h1r (by positivity)
      _ = (ε / 2) * (‖x‖ / (‖x‖ + 1)) := by field_simp; ring
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hdenom).mpr (by linarith)) (by linarith)
      _ = ε / 2 := mul_one _
  calc ‖P y‖ = ‖P (y - L x) + P (L x)‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖P (y - L x)‖ + ‖P (L x)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 h2
    _ = ε := add_halves ε

private lemma resolvent_P_uniform_compact {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (T : ℋ →L[ℝ] ℋ) (hT_norm : ‖T‖ ≤ 1)
    (hT_sa : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hker : ∀ x : ℋ, T x = x → x = 0)
    {K : Set ℋ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ y ∈ K,
        ‖((1 - r) • ((∑' k : ℕ, (r ^ k) • (T ^ k)).comp T)) y‖ < ε := by
  obtain ⟨F0, -, hF0_fin, hcov⟩ := hK.elim_finite_subcover_image
    (c := fun y : ℋ ↦ Metric.ball y (ε / 2)) (fun _ _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self (half_pos hε)))
  let F : Finset ℋ := hF0_fin.toFinset
  by_cases hF : F.Nonempty
  · have hpt : ∀ y : F, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
        ∀ r : ℝ, r₀ ≤ r → r < 1 →
          ‖((1 - r) • ((∑' k : ℕ, (r ^ k) • (T ^ k)).comp T)) y.1‖ < ε / 2 :=
      fun y ↦ resolvent_P_tendsto_zero T hT_norm hT_sa hker y.1 (half_pos hε)
    choose rF hrF0 hrF1 hrF using hpt
    let r₀ : ℝ := F.attach.sup' hF.attach rF
    have hr₀_pos : 0 < r₀ := by
      obtain ⟨y, hy⟩ := hF
      exact (hrF0 ⟨y, hy⟩).trans_le (Finset.le_sup' rF (Finset.mem_attach F ⟨y, hy⟩))
    have hr₀_lt : r₀ < 1 := (Finset.sup'_lt_iff hF.attach).mpr fun y _ ↦ hrF1 y
    refine ⟨r₀, hr₀_pos, hr₀_lt, fun r hr0 hr1 y hyK ↦ ?_⟩
    obtain ⟨z, hzF0, hyz⟩ := Set.mem_iUnion₂.mp (hcov hyK)
    have hzF : z ∈ F := hF0_fin.mem_toFinset.mpr hzF0
    rw [Metric.mem_ball, dist_eq_norm] at hyz
    obtain ⟨-, hP_norm, -, -, -⟩ := resolvent_id_sub T hT_norm (hr₀_pos.trans_le hr0) hr1
    let P : ℋ →L[ℝ] ℋ := (1 - r) • ((∑' k : ℕ, (r ^ k) • (T ^ k)).comp T)
    have h1 : ‖P (y - z)‖ < ε / 2 := by
      calc ‖P (y - z)‖ ≤ ‖P‖ * ‖y - z‖ := P.le_opNorm _
        _ ≤ 1 * ‖y - z‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
        _ = ‖y - z‖ := one_mul _
        _ < ε / 2 := hyz
    have h2 : ‖P z‖ < ε / 2 :=
      hrF ⟨z, hzF⟩ r ((Finset.le_sup' rF (Finset.mem_attach F ⟨z, hzF⟩)).trans hr0) hr1
    calc ‖P y‖ = ‖P (y - z) + P z‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖P (y - z)‖ + ‖P z‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · refine ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ y hyK ↦ ?_⟩
    exfalso
    obtain ⟨z, hzF0, -⟩ := Set.mem_iUnion₂.mp (hcov hyK)
    exact hF ⟨z, hF0_fin.mem_toFinset.mpr hzF0⟩

private lemma exists_dense_seq_containing {G : Type*} [TopologicalSpace G]
    [SecondCountableTopology G] [Nonempty G] (F : Finset G) :
    ∃ s : ℕ → G, DenseRange s ∧ ∀ g ∈ F, ∃ n : ℕ, s n = g := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq G
  let L : List G := F.toList
  let s : ℕ → G := fun n ↦ if h : n < L.length then L[n] else u (n - L.length)
  refine ⟨s, ?_, fun g hg ↦ ?_⟩
  · rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hx : x ∈ closure (Set.range u) := hu x
    refine closure_mono ?_ hx
    rintro _ ⟨k, rfl⟩
    refine ⟨k + L.length, ?_⟩
    simp [s]
  · have hgL : g ∈ L := Finset.mem_toList.mpr hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgL
    exact ⟨i, by simp [s, hi]⟩

private noncomputable def shalomDiagFun
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (π : G₁ × G₂ →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (g₂ : G₂)
    (y : lp (fun _ : Option ℕ ↦ ℋ) 2) : lp (fun _ : Option ℕ ↦ ℋ) 2 :=
  ⟨fun i ↦ π (1, g₂) (y i), by
    refine memℓp_gen ?_
    simp_rw [ENNReal.toReal_ofNat, Real.rpow_two, (π (1, g₂)).norm_map,
      ← real_inner_self_eq_norm_sq]
    exact lp.summable_inner y y⟩

private noncomputable def shalomDiagAct
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (π : G₁ × G₂ →* (ℋ ≃ₗᵢ[ℝ] ℋ)) :
    G₂ →* (lp (fun _ : Option ℕ ↦ ℋ) 2 ≃ₗᵢ[ℝ] lp (fun _ : Option ℕ ↦ ℋ) 2) where
  toFun g₂ :=
    { toFun := shalomDiagFun π g₂
      invFun := shalomDiagFun π g₂⁻¹
      left_inv := fun y ↦ by
        ext i; change π (1, g₂⁻¹) (π (1, g₂) (y i)) = y i
        rw [← linearIsometryEquiv_mul_apply, ← map_mul]
        have h1 : ((1 : G₁), g₂⁻¹) * (1, g₂) = 1 := by ext <;> simp
        rw [h1, map_one]; rfl
      right_inv := fun y ↦ by
        ext i; change π (1, g₂) (π (1, g₂⁻¹) (y i)) = y i
        rw [← linearIsometryEquiv_mul_apply, ← map_mul]
        have h1 : ((1 : G₁), g₂) * (1, g₂⁻¹) = 1 := by ext <;> simp
        rw [h1, map_one]; rfl
      map_add' := fun y₁ y₂ ↦ by ext i; exact map_add (π (1, g₂)) (y₁ i) (y₂ i)
      map_smul' := fun r y ↦ by ext i; exact map_smul (π (1, g₂)) r (y i)
      norm_map' := fun y ↦ by
        change ‖shalomDiagFun π g₂ y‖ = ‖y‖
        have hsq : ‖shalomDiagFun π g₂ y‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            lp.inner_eq_tsum, lp.inner_eq_tsum]
          exact tsum_congr fun i ↦ (π (1, g₂)).inner_map_map (y i) (y i)
        nlinarith [norm_nonneg (shalomDiagFun π g₂ y), norm_nonneg y] }
  map_one' := by
    ext y i; change π (1, 1) (y i) = y i
    rw [show ((1 : G₁), (1 : G₂)) = 1 from rfl, map_one]; rfl
  map_mul' g₂ h₂ := by
    ext y i; change π (1, g₂ * h₂) (y i) = π (1, g₂) (π (1, h₂) (y i))
    rw [show ((1 : G₁), g₂ * h₂) = (1, g₂) * (1, h₂) from by ext <;> simp, map_mul]; rfl

private lemma shalom_Ar_norm_le
    {ℋ E : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℋ →L[ℝ] ℋ) (hT_norm : ‖T‖ ≤ 1)
    (hT_sa : ∀ x y : ℋ, ⟪T x, y⟫ = ⟪x, T y⟫) (hT_pos : ∀ x : ℋ, 0 ≤ ⟪T x, x⟫)
    (Φ : ℋ →L[ℝ] E) (Φadj : E →L[ℝ] ℋ)
    (hΦ_inner_adj : ∀ (v : ℋ) (y : E), ⟪Φ v, y⟫ = ⟪v, Φadj y⟫)
    (hΦadj_Φ : Φadj.comp Φ = ContinuousLinearMap.id ℝ ℋ - T)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (y : E) :
    ‖Φ ((∑' k : ℕ, (r ^ k) • (T ^ k)) (Φadj y))‖ ≤ ‖y‖ := by
  let R : ℋ →L[ℝ] ℋ := ∑' k : ℕ, (r ^ k) • (T ^ k)
  let P : ℋ →L[ℝ] ℋ := (1 - r) • (R.comp T)
  obtain ⟨-, -, -, hsub_R, -⟩ := resolvent_id_sub T hT_norm hr0 hr1
  have hR_sa := resolvent_sa T hT_norm hT_sa hr0 hr1
  let A : E →L[ℝ] E := (Φ.comp R).comp Φadj
  have hA_sq : ⟪A y, A y⟫ = ⟪(ContinuousLinearMap.id ℝ ℋ - P) (R (Φadj y)), Φadj y⟫ := by
    change ⟪Φ (R (Φadj y)), Φ (R (Φadj y))⟫ = _
    rw [hΦ_inner_adj]
    have h1 : Φadj (Φ (R (Φadj y))) = (ContinuousLinearMap.id ℝ ℋ - T) (R (Φadj y)) :=
      DFunLike.congr_fun hΦadj_Φ (R (Φadj y))
    rw [h1, real_inner_comm]
    have h2 : (ContinuousLinearMap.id ℝ ℋ - T) (R (Φadj y)) =
        (ContinuousLinearMap.id ℝ ℋ - P) (Φadj y) :=
      DFunLike.congr_fun hsub_R (Φadj y)
    rw [h2, ← hR_sa]
    have hPR : P.comp R = R.comp P := by
      have hRT : R.comp T = T.comp R :=
        (resolvent_comm_of_comm T hT_norm T rfl hr0 hr1).symm
      ext v
      change (1 - r) • (R (T (R v))) = R ((1 - r) • (R (T v)))
      rw [map_smul]; congr 1
      have h1' : T (R v) = R (T v) := DFunLike.congr_fun hRT.symm v
      rw [h1']
    have h3 : (ContinuousLinearMap.id ℝ ℋ - P) (R (Φadj y)) =
        R ((ContinuousLinearMap.id ℝ ℋ - P) (Φadj y)) := by
      change R (Φadj y) - P (R (Φadj y)) = R (Φadj y - P (Φadj y))
      rw [map_sub]; congr 1
      exact DFunLike.congr_fun hPR (Φadj y)
    rw [← h3]
  have hA_self : ⟪A y, y⟫ = ⟪R (Φadj y), Φadj y⟫ := by
    change ⟪Φ (R (Φadj y)), y⟫ = _; exact hΦ_inner_adj _ _
  have hdiff_nonneg : 0 ≤ ⟪A y, y⟫ - ⟪A y, A y⟫ := by
    rw [hA_self, hA_sq, ← inner_sub_left]
    have hsub : R (Φadj y) - (ContinuousLinearMap.id ℝ ℋ - P) (R (Φadj y)) =
        P (R (Φadj y)) := by
      change R (Φadj y) - (R (Φadj y) - P (R (Φadj y))) = P (R (Φadj y)); abel
    rw [hsub]
    change 0 ≤ ⟪(1 - r) • (R (T (R (Φadj y)))), Φadj y⟫
    rw [inner_smul_left, conj_trivial, hR_sa]
    exact mul_nonneg (by linarith) (hT_pos (R (Φadj y)))
  have hnorm_sq : ‖A y‖ ^ 2 ≤ ‖A y‖ * ‖y‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (le_of_sub_nonneg hdiff_nonneg).trans (real_inner_le_norm (A y) y)
  change ‖A y‖ ≤ ‖y‖
  by_cases hAy : ‖A y‖ = 0
  · rw [hAy]; exact norm_nonneg y
  · exact le_of_mul_le_mul_left (by simpa [sq] using hnorm_sq)
      (lt_of_le_of_ne (norm_nonneg (A y)) (Ne.symm hAy))

private lemma shalom_approx_from_operators
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂]
    (K₁ : Subgroup G₁)
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (π : G₁ × G₂ →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (b' : G₁ × G₂ → ℋ) (hb'_cont : Continuous b')
    (hb'_cocycle : ∀ g h : G₁ × G₂, b' (g * h) = b' g + π g (b' h))
    (hb'_K₁ : ∀ k₁ ∈ K₁, b' (k₁, 1) = 0)
    (C : Set (G₁ × G₂)) (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε)
    (F₁ : Finset G₁)
    (hF₁_cov : ∀ g₁ ∈ Prod.fst '' C, ∃ g₀ ∈ F₁, ∃ k₁ ∈ K₁, g₀ * k₁ = g₁)
    (s : ℕ → G₁) (hs_F₁ : ∀ g ∈ F₁, ∃ n, s n = g)
    (c : ℕ → ℝ) (hc_pos : ∀ n, 0 < c n)
    (V_K : Submodule ℝ ℋ) [CompleteSpace V_K]
    (hV_K : ∀ v ∈ V_K, ∀ k₁ ∈ K₁, π (k₁, 1) v = v)
    (T : ℋ →L[ℝ] ℋ) (hT_norm : ‖T‖ ≤ 1)
    (hT_sa : ∀ x y : ℋ, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hT_pos : ∀ x : ℋ, 0 ≤ ⟪T x, x⟫)
    (hker_T : ∀ v : ℋ, T v = v → v = 0)
    (hT_comm : ∀ g₂ : G₂, (toCLM (π (1, g₂))).comp T = T.comp (toCLM (π (1, g₂))))
    (Φ : ℋ →L[ℝ] lp (fun _ : Option ℕ ↦ ℋ) 2) (hΦ_opNorm : ‖Φ‖ ≤ 2)
    (hΦ_none : ∀ v, (Φ v) none = (1 / Real.sqrt 2) • (v - V_K.starProjection v))
    (hΦ_some : ∀ v n, (Φ v) (some n) = Real.sqrt (c n / 4) • (π (s n, 1) v - v))
    (Φadj : lp (fun _ : Option ℕ ↦ ℋ) 2 →L[ℝ] ℋ)
    (hΦ_inner_adj : ∀ (v : ℋ) (y : lp (fun _ : Option ℕ ↦ ℋ) 2), ⟪Φ v, y⟫ = ⟪v, Φadj y⟫)
    (hΦadj_Φ : Φadj.comp Φ = ContinuousLinearMap.id ℝ ℋ - T)
    (x : lp (fun _ : Option ℕ ↦ ℋ) 2) (hx_none : x none = 0)
    (hx_some : ∀ n, x (some n) = Real.sqrt (c n / 4) • b' (s n, 1))
    (hx_mem_M : x ∈ (LinearMap.range Φ.toLinearMap).topologicalClosure)
    (hdiag_x : ∀ g₂ : G₂, shalomDiagAct π g₂ x - x = Φ (b' (1, g₂)))
    (hΦadj_diag : ∀ (g₂ : G₂) (y : lp (fun _ : Option ℕ ↦ ℋ) 2),
      π (1, g₂) (Φadj y) = Φadj (shalomDiagAct π g₂ y)) :
    ∃ w' : ℋ, ∀ g ∈ C, ‖b' g - (π g w' - w')‖ < ε := by
  let P_K : ℋ →L[ℝ] ℋ := V_K.starProjection
  let C₂ : Set G₂ := Prod.snd '' C
  have hC₂ : IsCompact C₂ := hC.image continuous_snd
  let δ_min : ℝ := if hF₁ : F₁.Nonempty then
      F₁.attach.inf' hF₁.attach (fun g ↦ Real.sqrt (c (hs_F₁ g.1 g.2).choose / 4))
    else 1
  have hδ_min_pos : 0 < δ_min := by
    dsimp [δ_min]
    split_ifs with hF₁
    · exact (Finset.lt_inf'_iff hF₁.attach).mpr fun g _ ↦
        Real.sqrt_pos.mpr (div_pos (hc_pos _) (by norm_num))
    · norm_num
  let η : ℝ := min (ε / 12) (δ_min * (ε / 6))
  have hη_pos : 0 < η := lt_min (by positivity) (mul_pos hδ_min_pos (by positivity))
  obtain ⟨y₀, ⟨u₀, rfl⟩, hu₀⟩ :=
    Metric.mem_closure_iff.mp hx_mem_M (η / 3) (by positivity)
  rw [dist_eq_norm] at hu₀
  obtain ⟨r₁, hr₁0, hr₁1, hr₁⟩ :=
    resolvent_P_tendsto_zero T hT_norm hT_sa hker_T u₀ (ε := η / 6) (by positivity)
  have hbC₂ : IsCompact ((fun g₂ : G₂ ↦ b' (1, g₂)) '' C₂) :=
    hC₂.image (hb'_cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨r₂, hr₂0, hr₂1, hr₂⟩ :=
    resolvent_P_uniform_compact T hT_norm hT_sa hker_T hbC₂ (ε := ε / 3) (by positivity)
  let r : ℝ := max r₁ r₂
  have hr0 : 0 < r := lt_of_lt_of_le hr₁0 (le_max_left _ _)
  have hr1 : r < 1 := max_lt hr₁1 hr₂1
  let R : ℋ →L[ℝ] ℋ := ∑' k : ℕ, (r ^ k) • (T ^ k)
  let P : ℋ →L[ℝ] ℋ := (1 - r) • (R.comp T)
  obtain ⟨-, -, hR_sub, -, -⟩ := resolvent_id_sub T hT_norm hr0 hr1
  let w' : ℋ := R (Φadj x)
  have hΦw'_x : ‖Φ w' - x‖ < η := by
    have hAu₀ : Φ (R (Φadj (Φ u₀))) = Φ u₀ - Φ (P u₀) := by
      have h1 : Φadj (Φ u₀) = (ContinuousLinearMap.id ℝ ℋ - T) u₀ :=
        DFunLike.congr_fun hΦadj_Φ u₀
      have h2 : R ((ContinuousLinearMap.id ℝ ℋ - T) u₀) = u₀ - P u₀ :=
        DFunLike.congr_fun hR_sub u₀
      rw [h1, h2, map_sub]
    have hsplit : Φ w' - x =
        Φ (R (Φadj (x - Φ u₀))) - Φ (P u₀) + (Φ u₀ - x) := by
      dsimp [w']
      rw [map_sub, map_sub, map_sub, hAu₀]
      abel
    have h1 : ‖Φ (R (Φadj (x - Φ u₀)))‖ < η / 3 :=
      (shalom_Ar_norm_le T hT_norm hT_sa hT_pos Φ Φadj hΦ_inner_adj hΦadj_Φ
        hr0 hr1 (x - Φ u₀)).trans_lt hu₀
    have h2 : ‖Φ (P u₀)‖ < η / 3 := by
      calc ‖Φ (P u₀)‖ ≤ 2 * ‖P u₀‖ :=
            (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΦ_opNorm (norm_nonneg _))
        _ < 2 * (η / 6) :=
            mul_lt_mul_of_pos_left (hr₁ r (le_max_left _ _) hr1) (by norm_num)
        _ = η / 3 := by ring
    have h3 : ‖Φ u₀ - x‖ < η / 3 := by rwa [norm_sub_rev]
    rw [hsplit]
    calc ‖Φ (R (Φadj (x - Φ u₀))) - Φ (P u₀) + (Φ u₀ - x)‖
        ≤ ‖Φ (R (Φadj (x - Φ u₀))) - Φ (P u₀)‖ + ‖Φ u₀ - x‖ := norm_add_le _ _
      _ ≤ (‖Φ (R (Φadj (x - Φ u₀)))‖ + ‖Φ (P u₀)‖) + ‖Φ u₀ - x‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ < η / 3 + η / 3 + η / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = η := by ring
  have hK₁_err : ∀ k₁ ∈ K₁, ‖π (k₁, 1) w' - w'‖ < ε / 3 := fun k₁ hk₁ ↦ by
    have hcoord0 : ‖(Φ w' - x) none‖ ≤ ‖Φ w' - x‖ :=
      lp.norm_apply_le_norm (by norm_num) _ none
    have h0 : (Φ w' - x) none = (1 / Real.sqrt 2) • (w' - P_K w') := by
      change (Φ w') none - x none = _
      rw [hx_none, sub_zero, hΦ_none]
    rw [h0, norm_smul, Real.norm_of_nonneg (by positivity)] at hcoord0
    have h1 : ‖w' - P_K w'‖ < ε / 6 := by
      have hsq2 : Real.sqrt 2 ≤ 2 :=
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have hη1 : η ≤ ε / 12 := min_le_left _ _
      have hmul : ‖w' - P_K w'‖ = Real.sqrt 2 * (1 / Real.sqrt 2 * ‖w' - P_K w'‖) := by
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp
      rw [hmul]
      calc Real.sqrt 2 * (1 / Real.sqrt 2 * ‖w' - P_K w'‖)
          ≤ 2 * ‖Φ w' - x‖ := mul_le_mul hsq2 hcoord0 (by positivity) (by norm_num)
        _ < 2 * (ε / 12) := mul_lt_mul_of_pos_left (hΦw'_x.trans_le hη1) (by norm_num)
        _ = ε / 6 := by ring
    have hfix : π (k₁, 1) (P_K w') = P_K w' :=
      hV_K (P_K w') (V_K.starProjection_apply_mem w') k₁ hk₁
    have hsub : π (k₁, 1) w' - w' = π (k₁, 1) (w' - P_K w') - (w' - P_K w') := by
      rw [map_sub, hfix]; abel
    rw [hsub]
    calc ‖π (k₁, 1) (w' - P_K w') - (w' - P_K w')‖
        ≤ ‖π (k₁, 1) (w' - P_K w')‖ + ‖w' - P_K w'‖ := norm_sub_le _ _
      _ = 2 * ‖w' - P_K w'‖ := by rw [(π (k₁, 1)).norm_map]; ring
      _ < ε / 3 := by linarith
  have hC₁_err : ∀ g₁ ∈ Prod.fst '' C, ‖b' (g₁, 1) - (π (g₁, 1) w' - w')‖ < 2 * ε / 3 :=
    fun g₁ hg₁ ↦ by
      obtain ⟨g₀, hg₀F, k₁, hk₁, rfl⟩ := hF₁_cov g₁ hg₁
      have hF₁_ne : F₁.Nonempty := ⟨g₀, hg₀F⟩
      let n : ℕ := (hs_F₁ g₀ hg₀F).choose
      have hsn : s n = g₀ := (hs_F₁ g₀ hg₀F).choose_spec
      have hcoordn : ‖(Φ w' - x) (some n)‖ ≤ ‖Φ w' - x‖ :=
        lp.norm_apply_le_norm (by norm_num) _ (some n)
      have hn_eq : (Φ w' - x) (some n) =
          Real.sqrt (c n / 4) • ((π (g₀, 1) w' - w') - b' (g₀, 1)) := by
        change (Φ w') (some n) - x (some n) = _
        rw [hΦ_some, hx_some, hsn, ← smul_sub]
      rw [hn_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hcoordn
      have hδ_le : δ_min ≤ Real.sqrt (c n / 4) := by
        dsimp [δ_min]
        simp only [hF₁_ne, ↓reduceDIte]
        exact Finset.inf'_le (fun g : F₁ ↦ Real.sqrt (c (hs_F₁ g.1 g.2).choose / 4))
          (Finset.mem_attach F₁ ⟨g₀, hg₀F⟩)
      have hg₀_err : ‖b' (g₀, 1) - (π (g₀, 1) w' - w')‖ < ε / 3 := by
        rw [norm_sub_rev]
        have hη2 : η ≤ δ_min * (ε / 6) := min_le_right _ _
        have hmul : δ_min * ‖(π (g₀, 1) w' - w') - b' (g₀, 1)‖ < δ_min * (ε / 6) := by
          calc δ_min * ‖(π (g₀, 1) w' - w') - b' (g₀, 1)‖
              ≤ Real.sqrt (c n / 4) * ‖(π (g₀, 1) w' - w') - b' (g₀, 1)‖ :=
                mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
            _ ≤ ‖Φ w' - x‖ := hcoordn
            _ < η := hΦw'_x
            _ ≤ δ_min * (ε / 6) := hη2
        have hlt6 := lt_of_mul_lt_mul_left hmul hδ_min_pos.le
        linarith
      have hb_mul : b' (g₀ * k₁, 1) = b' (g₀, 1) := by
        have h1 : (g₀ * k₁, (1 : G₂)) = (g₀, 1) * (k₁, 1) := by ext <;> simp
        rw [h1, hb'_cocycle, hb'_K₁ k₁ hk₁, map_zero, add_zero]
      have hπ_mul : π (g₀ * k₁, 1) w' - w' =
          (π (g₀, 1) w' - w') + π (g₀, 1) (π (k₁, 1) w' - w') := by
        have h1 : (g₀ * k₁, (1 : G₂)) = (g₀, 1) * (k₁, 1) := by ext <;> simp
        rw [h1, map_mul, linearIsometryEquiv_mul_apply, map_sub]; abel
      have hsub : b' (g₀ * k₁, 1) - (π (g₀ * k₁, 1) w' - w') =
          (b' (g₀, 1) - (π (g₀, 1) w' - w')) - π (g₀, 1) (π (k₁, 1) w' - w') := by
        rw [hb_mul, hπ_mul]; abel
      rw [hsub]
      calc ‖(b' (g₀, 1) - (π (g₀, 1) w' - w')) - π (g₀, 1) (π (k₁, 1) w' - w')‖
          ≤ ‖b' (g₀, 1) - (π (g₀, 1) w' - w')‖ + ‖π (g₀, 1) (π (k₁, 1) w' - w')‖ := norm_sub_le _ _
        _ = ‖b' (g₀, 1) - (π (g₀, 1) w' - w')‖ + ‖π (k₁, 1) w' - w'‖ := by
            rw [(π (g₀, 1)).norm_map]
        _ < ε / 3 + ε / 3 := add_lt_add hg₀_err (hK₁_err k₁ hk₁)
        _ = 2 * ε / 3 := by ring
  have hC₂_err : ∀ g₂ ∈ C₂, ‖b' (1, g₂) - (π (1, g₂) w' - w')‖ < ε / 3 := fun g₂ hg₂ ↦ by
    have hR_comm : π (1, g₂) (R (Φadj x)) = R (π (1, g₂) (Φadj x)) :=
      DFunLike.congr_fun
        (resolvent_comm_of_comm T hT_norm (toCLM (π (1, g₂))) (hT_comm g₂) hr0 hr1)
        (Φadj x)
    have hdiff : π (1, g₂) w' - w' = b' (1, g₂) - P (b' (1, g₂)) := by
      dsimp [w']
      rw [hR_comm, ← map_sub, hΦadj_diag g₂ x, ← map_sub, hdiag_x g₂]
      have h1 : Φadj (Φ (b' (1, g₂))) = (ContinuousLinearMap.id ℝ ℋ - T) (b' (1, g₂)) :=
        DFunLike.congr_fun hΦadj_Φ (b' (1, g₂))
      rw [h1]
      exact DFunLike.congr_fun hR_sub (b' (1, g₂))
    have hEq : b' (1, g₂) - (π (1, g₂) w' - w') = P (b' (1, g₂)) := by rw [hdiff]; abel
    rw [hEq]
    exact hr₂ r (le_max_right _ _) hr1 (b' (1, g₂)) ⟨g₂, hg₂, rfl⟩
  refine ⟨w', fun g hgC ↦ ?_⟩
  have hg_prod : g = (g.1, 1) * (1, g.2) := by ext <;> simp
  have hdecomp : b' g - (π g w' - w') =
      (b' (g.1, 1) - (π (g.1, 1) w' - w')) +
        π (g.1, 1) (b' (1, g.2) - (π (1, g.2) w' - w')) := by
    conv_lhs => rw [hg_prod]
    rw [hb'_cocycle, map_mul, linearIsometryEquiv_mul_apply, map_sub, map_sub]
    abel
  rw [hdecomp]
  calc ‖(b' (g.1, 1) - (π (g.1, 1) w' - w')) +
        π (g.1, 1) (b' (1, g.2) - (π (1, g.2) w' - w'))‖
      ≤ ‖b' (g.1, 1) - (π (g.1, 1) w' - w')‖ +
        ‖π (g.1, 1) (b' (1, g.2) - (π (1, g.2) w' - w'))‖ := norm_add_le _ _
    _ = ‖b' (g.1, 1) - (π (g.1, 1) w' - w')‖ +
        ‖b' (1, g.2) - (π (1, g.2) w' - w')‖ := by rw [(π (g.1, 1)).norm_map]
    _ < 2 * ε / 3 + ε / 3 := add_lt_add (hC₁_err g.1 ⟨g, hgC, rfl⟩) (hC₂_err g.2 ⟨g, hgC, rfl⟩)
    _ = ε := by ring

/-- Shalom's product reduced-cohomology vanishing theorem: for second-countable topological groups
`G₁, G₂` with a compact open subgroup `K₁ ≤ G₁`, if `π : G₁ × G₂ →* (ℋ ≃ₗᵢ[ℝ] ℋ)` is a strongly
continuous orthogonal representation with `ℋ^{G₁} = 0` and `ℋ^{G₂} = 0`, then every continuous
1-cocycle `b : G₁ × G₂ → ℋ` can be approximated uniformly on any compact subset `C ⊆ G₁ × G₂`
by 1-coboundaries `g ↦ π g w - w`. -/
theorem reducedCohomology_vanishing_prod
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [SecondCountableTopology G₁]
    [Group G₂] [TopologicalSpace G₂]
    (K₁ : Subgroup G₁) (hK₁_open : IsOpen (K₁ : Set G₁))
    (hK₁_compact : IsCompact (K₁ : Set G₁))
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (π : G₁ × G₂ →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (hπ_cont : ∀ v : ℋ, Continuous (fun g : G₁ × G₂ ↦ π g v))
    (hinv₁ : ∀ v : ℋ, (∀ g₁ : G₁, π (g₁, 1) v = v) → v = 0)
    (hinv₂ : ∀ v : ℋ, (∀ g₂ : G₂, π (1, g₂) v = v) → v = 0)
    (b : G₁ × G₂ → ℋ) (hb_cont : Continuous b)
    (hb_cocycle : ∀ g h : G₁ × G₂, b (g * h) = b g + π g (b h))
    (C : Set (G₁ × G₂)) (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℋ, ∀ g ∈ C, ‖b g - (π g w - w)‖ < ε := by
  classical
  let ρK : K₁ →* (ℋ ≃ₗᵢ[ℝ] ℋ) :=
    { toFun := fun k ↦ π (k.1, 1)
      map_one' := by change π (1, 1) = 1; exact map_one π
      map_mul' := fun k₁ k₂ ↦ by
        have h : ((k₁ * k₂ : K₁).1, (1 : G₂)) = (k₁.1, 1) * (k₂.1, 1) := by ext <;> simp
        rw [h, map_mul] }
  have hbK_bdd : ∃ M : ℝ, ∀ k : K₁, ‖b (k.1, 1)‖ ≤ M := by
    have hcomp : IsCompact ((fun g₁ : G₁ ↦ ‖b (g₁, 1)‖) '' (K₁ : Set G₁)) :=
      hK₁_compact.image
        (hb_cont.comp (continuous_id.prodMk continuous_const)).norm
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨M, fun k ↦ ?_⟩
    have hm := hM ⟨k.1, k.2, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    exact hm
  obtain ⟨M₀, hM₀⟩ := hbK_bdd
  obtain ⟨v₀, hv₀⟩ := exists_fixed_of_bounded_cocycle ρK (fun k : K₁ ↦ b (k.1, 1))
    (fun k₁ k₂ ↦ by
      have h : ((k₁ * k₂ : K₁).1, (1 : G₂)) = (k₁.1, 1) * (k₂.1, 1) := by ext <;> simp
      rw [h, hb_cocycle]; rfl)
    hM₀
  let b' : G₁ × G₂ → ℋ := fun g ↦ b g - (π g v₀ - v₀)
  have hb'_cont : Continuous b' := hb_cont.sub ((hπ_cont v₀).sub continuous_const)
  have hb'_cocycle : ∀ g h : G₁ × G₂, b' (g * h) = b' g + π g (b' h) := fun g h ↦ by
    dsimp [b']
    rw [hb_cocycle, map_mul, linearIsometryEquiv_mul_apply, map_sub, map_sub]
    abel
  have hb'_K₁ : ∀ k₁ ∈ K₁, b' (k₁, 1) = 0 := fun k₁ hk₁ ↦ by
    dsimp [b']; rw [hv₀ ⟨k₁, hk₁⟩]; exact sub_self _
  have hb'_comm : ∀ (g₁ : G₁) (g₂ : G₂),
      π (g₁, 1) (b' (1, g₂)) - b' (1, g₂) = π (1, g₂) (b' (g₁, 1)) - b' (g₁, 1) := fun g₁ g₂ ↦ by
    have heq : (g₁, (1 : G₂)) * (1, g₂) = (1, g₂) * (g₁, 1) := by ext <;> simp
    have h1 := hb'_cocycle (g₁, 1) (1, g₂)
    have h2 := hb'_cocycle (1, g₂) (g₁, 1)
    rw [heq] at h1
    have h3 : b' (g₁, 1) + π (g₁, 1) (b' (1, g₂)) = b' (1, g₂) + π (1, g₂) (b' (g₁, 1)) :=
      h1.symm.trans h2
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (b' (g₁, 1)), h3, add_comm]
  let C₁ : Set G₁ := Prod.fst '' C
  let C₂ : Set G₂ := Prod.snd '' C
  have hC₁ : IsCompact C₁ := hC.image continuous_fst
  have hC₂ : IsCompact C₂ := hC.image continuous_snd
  obtain ⟨F₁_set, -, hF₁_fin, hF₁_cov⟩ := hC₁.elim_finite_subcover_image
    (c := fun g₁ : G₁ ↦ (g₁ * ·) '' (K₁ : Set G₁))
    (fun g₁ _ ↦ (Homeomorph.mulLeft g₁).isOpenMap _ hK₁_open)
    (fun g₁ hg₁ ↦ Set.mem_biUnion hg₁ ⟨1, K₁.one_mem, mul_one g₁⟩)
  let F₁ : Finset G₁ := hF₁_fin.toFinset
  obtain ⟨s, hs_dense, hs_F₁⟩ := exists_dense_seq_containing F₁
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
      Nat.succ_injective
  let u : ℕ → ℝ := fun n ↦
    (2 : ℝ)⁻¹ ^ (n + 1) / (1 + ‖b' (s n, 1)‖ ^ 2 + ‖b' ((s n)⁻¹, 1)‖ ^ 2)
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by positivity
  have hu_le : ∀ n, u n ≤ (2 : ℝ)⁻¹ ^ (n + 1) := fun n ↦ by
    dsimp [u]
    refine div_le_self (by positivity) ?_
    nlinarith [sq_nonneg ‖b' (s n, 1)‖, sq_nonneg ‖b' ((s n)⁻¹, 1)‖]
  have hu_sum : Summable u :=
    Summable.of_nonneg_of_le (fun n ↦ (hu_pos n).le) hu_le hgeom
  have hu_tsum_pos : 0 < ∑' n, u n :=
    lt_of_lt_of_le (hu_pos 0) (hu_sum.le_tsum 0 fun n _ ↦ (hu_pos n).le)
  let c : ℕ → ℝ := fun n ↦ u n / (2 * ∑' k, u k)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ div_pos (hu_pos n) (by positivity)
  have hc_sum : Summable c := hu_sum.div_const _
  have hc_tsum : ∑' n, c n = 1 / 2 := by
    dsimp [c]; rw [tsum_div_const]; field_simp
  have hc_b_sum : Summable (fun n ↦ c n * ‖b' (s n, 1)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hgeom.div_const (2 * ∑' k, u k))
    have hle1 : ‖b' (s n, 1)‖ ^ 2 ≤ 1 + ‖b' (s n, 1)‖ ^ 2 + ‖b' ((s n)⁻¹, 1)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖b' ((s n)⁻¹, 1)‖]
    have hden : 0 < 1 + ‖b' (s n, 1)‖ ^ 2 + ‖b' ((s n)⁻¹, 1)‖ ^ 2 := by positivity
    have hu_b : u n * ‖b' (s n, 1)‖ ^ 2 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      dsimp [u]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
    dsimp [c]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu_b (by positivity)
  let V_K : Submodule ℝ ℋ :=
    { carrier := {v : ℋ | ∀ k₁ ∈ K₁, π (k₁, 1) v = v}
      add_mem' := fun ha hb k₁ hk₁ ↦ by rw [map_add, ha k₁ hk₁, hb k₁ hk₁]
      zero_mem' := fun k₁ _ ↦ map_zero _
      smul_mem' := fun r _ ha k₁ hk₁ ↦ by rw [map_smul, ha k₁ hk₁] }
  have hVK_closed : IsClosed (V_K : Set ℋ) := by
    have heq : (V_K : Set ℋ) = ⋂ k₁ : K₁, {v : ℋ | π (k₁.1, 1) v = v} := by
      ext v; simp [V_K]
    rw [heq]
    exact isClosed_iInter fun k₁ ↦ isClosed_eq (π (k₁.1, 1)).continuous continuous_id
  have _ : CompleteSpace V_K := hVK_closed.completeSpace_coe
  let P_K : ℋ →L[ℝ] ℋ := V_K.starProjection
  have hPK_norm : ‖P_K‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    have h0 : ‖V_K.starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 := starProjection_inner_self V_K v
      have h2 := real_inner_le_norm (V_K.starProjection v) v
      nlinarith [norm_nonneg (V_K.starProjection v)]
    nlinarith [norm_nonneg (V_K.starProjection v), norm_nonneg v]
  let U₁ : ℕ → (ℋ →L[ℝ] ℋ) := fun n ↦
    c n • (toCLM (π (s n, 1)) + toCLM (π ((s n)⁻¹, 1)))
  have hU₁_norm : ∀ n, ‖U₁ n‖ ≤ 2 * c n := fun n ↦ by
    dsimp [U₁]
    rw [norm_smul, Real.norm_of_nonneg (hc_pos n).le]
    have h1 := norm_add_le (toCLM (π (s n, 1))) (toCLM (π ((s n)⁻¹, 1)))
    have h2 := opNorm_toCLM_le_one (π (s n, 1))
    have h3 := opNorm_toCLM_le_one (π ((s n)⁻¹, 1))
    nlinarith [hc_pos n]
  have hU₁_sum_norm : Summable (fun n ↦ ‖U₁ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hU₁_norm (hc_sum.mul_left 2)
  have hU₁_sum : Summable U₁ := Summable.of_norm_bounded (hc_sum.mul_left 2) hU₁_norm
  let T₁ : ℋ →L[ℝ] ℋ := ∑' n, U₁ n
  have hT₁_apply : ∀ v : ℋ, T₁ v =
      ∑' n, c n • (π (s n, 1) v + π ((s n)⁻¹, 1) v) := fun v ↦
    ((hU₁_sum.hasSum.map (ContinuousLinearMap.apply ℝ ℋ v).toLinearMap
      (ContinuousLinearMap.apply ℝ ℋ v).continuous).tsum_eq).symm
  have hT₁_norm : ‖T₁‖ ≤ 1 := by
    calc ‖T₁‖ ≤ ∑' n, ‖U₁ n‖ := norm_tsum_le_tsum_norm hU₁_sum_norm
      _ ≤ ∑' n, 2 * c n := Summable.tsum_le_tsum hU₁_norm hU₁_sum_norm (hc_sum.mul_left 2)
      _ = 2 * ∑' n, c n := tsum_mul_left
      _ = 1 := by rw [hc_tsum]; ring
  have hT₁_sa : ∀ x y : ℋ, ⟪T₁ x, y⟫ = ⟪x, T₁ y⟫ := fun x y ↦ by
    have hsum_x : Summable (fun n ↦ c n • (π (s n, 1) x + π ((s n)⁻¹, 1) x)) :=
      (hU₁_sum.hasSum.map (ContinuousLinearMap.apply ℝ ℋ x).toLinearMap
        (ContinuousLinearMap.apply ℝ ℋ x).continuous).summable
    have hsum_y : Summable (fun n ↦ c n • (π (s n, 1) y + π ((s n)⁻¹, 1) y)) :=
      (hU₁_sum.hasSum.map (ContinuousLinearMap.apply ℝ ℋ y).toLinearMap
        (ContinuousLinearMap.apply ℝ ℋ y).continuous).summable
    rw [hT₁_apply x, hT₁_apply y]
    have hL : ⟪∑' n, c n • (π (s n, 1) x + π ((s n)⁻¹, 1) x), y⟫ =
        ∑' n, c n * ⟪π (s n, 1) x + π ((s n)⁻¹, 1) x, y⟫ := by
      have hm : ∑' n, ⟪y, c n • (π (s n, 1) x + π ((s n)⁻¹, 1) x)⟫ =
          ⟪y, ∑' n, c n • (π (s n, 1) x + π ((s n)⁻¹, 1) x)⟫ :=
        (hsum_x.hasSum.map (innerSL ℝ y).toLinearMap (innerSL ℝ y).continuous).tsum_eq
      rw [real_inner_comm, ← hm]
      exact tsum_congr fun n ↦ by rw [inner_smul_right, real_inner_comm]
    have hR : ⟪x, ∑' n, c n • (π (s n, 1) y + π ((s n)⁻¹, 1) y)⟫ =
        ∑' n, c n * ⟪x, π (s n, 1) y + π ((s n)⁻¹, 1) y⟫ := by
      have hm : ∑' n, ⟪x, c n • (π (s n, 1) y + π ((s n)⁻¹, 1) y)⟫ =
          ⟪x, ∑' n, c n • (π (s n, 1) y + π ((s n)⁻¹, 1) y)⟫ :=
        (hsum_y.hasSum.map (innerSL ℝ x).toLinearMap (innerSL ℝ x).continuous).tsum_eq
      rw [← hm]
      exact tsum_congr fun n ↦ by rw [inner_smul_right]
    rw [hL, hR]
    refine tsum_congr fun n ↦ congrArg (c n * ·) ?_
    rw [inner_add_left, inner_add_right,
      orth_inner_symm π (s n, 1) x y, orth_inner_symm π ((s n)⁻¹, 1) x y]
    have h1 : (s n, (1 : G₂))⁻¹ = ((s n)⁻¹, 1) := by ext <;> simp
    have h2 : ((s n)⁻¹, (1 : G₂))⁻¹ = (s n, 1) := by ext <;> simp
    rw [h1, h2, add_comm]
  let T : ℋ →L[ℝ] ℋ :=
    (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℋ + (1 / 2 : ℝ) • P_K + (1 / 4 : ℝ) • T₁
  have hT_norm : ‖T‖ ≤ 1 := by
    have h1 : ‖(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℋ‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hid : ‖ContinuousLinearMap.id ℝ ℋ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      linarith
    have h2 : ‖(1 / 2 : ℝ) • P_K‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have h3 : ‖(1 / 4 : ℝ) • T₁‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    calc ‖T‖ ≤ ‖(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℋ + (1 / 2 : ℝ) • P_K‖ +
          ‖(1 / 4 : ℝ) • T₁‖ := norm_add_le _ _
      _ ≤ (‖(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℋ‖ + ‖(1 / 2 : ℝ) • P_K‖) +
          ‖(1 / 4 : ℝ) • T₁‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 1 := by linarith
  have hT_sa : ∀ x y : ℋ, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y ↦ by
    simp only [T, P_K, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, starProjection_selfAdjoint V_K, hT₁_sa]
  have hT_pos : ∀ x : ℋ, 0 ≤ ⟪T x, x⟫ := fun x ↦ by
    simp only [T, P_K, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, starProjection_inner_self V_K]
    have hT₁_le : -‖x‖ ^ 2 ≤ ⟪T₁ x, x⟫ := by
      have h1 : |⟪T₁ x, x⟫| ≤ ‖T₁ x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      have h2 : ‖T₁ x‖ ≤ ‖x‖ := (T₁.le_opNorm x).trans
        (by nlinarith [norm_nonneg x])
      nlinarith [(abs_le.mp h1).1, norm_nonneg x]
    nlinarith [sq_nonneg ‖V_K.starProjection x‖]
  let E := lp (fun _ : Option ℕ ↦ ℋ) 2
  have hΦ_mem : ∀ v : ℋ,
      Memℓp (fun i : Option ℕ ↦ match i with
        | none => (1 / Real.sqrt 2) • (v - P_K v)
        | some n => Real.sqrt (c n / 4) • (π (s n, 1) v - v)) 2 := fun v ↦ by
    refine memℓp_gen ?_
    rw [ENNReal.toReal_ofNat, summable_option_nat_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hc_sum.mul_right (‖v‖ ^ 2))
    rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    have hdiff : ‖π (s n, 1) v - v‖ ≤ 2 * ‖v‖ := by
      calc ‖π (s n, 1) v - v‖ ≤ ‖π (s n, 1) v‖ + ‖v‖ := norm_sub_le _ _
        _ = 2 * ‖v‖ := by rw [(π (s n, 1)).norm_map]; ring
    have hsq : ‖π (s n, 1) v - v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg (π (s n, 1) v - v), norm_nonneg v]
    nlinarith [hc_pos n]
  let Φlin : ℋ →ₗ[ℝ] E :=
    { toFun := fun v ↦ ⟨fun i ↦ match i with
        | none => (1 / Real.sqrt 2) • (v - P_K v)
        | some n => Real.sqrt (c n / 4) • (π (s n, 1) v - v), hΦ_mem v⟩
      map_add' := fun v w ↦ by
        ext i; cases i with
        | none =>
          change (1 / Real.sqrt 2) • ((v + w) - P_K (v + w)) =
            (1 / Real.sqrt 2) • (v - P_K v) + (1 / Real.sqrt 2) • (w - P_K w)
          rw [map_add, ← sub_add_sub_comm, smul_add]
        | some n =>
          change Real.sqrt (c n / 4) • (π (s n, 1) (v + w) - (v + w)) =
            Real.sqrt (c n / 4) • (π (s n, 1) v - v) +
              Real.sqrt (c n / 4) • (π (s n, 1) w - w)
          rw [map_add, ← sub_add_sub_comm, smul_add]
      map_smul' := fun r v ↦ by
        ext i; cases i with
        | none =>
          change (1 / Real.sqrt 2) • (r • v - P_K (r • v)) =
            r • ((1 / Real.sqrt 2) • (v - P_K v))
          rw [map_smul, ← smul_sub, smul_comm]
        | some n =>
          change Real.sqrt (c n / 4) • (π (s n, 1) (r • v) - r • v) =
            r • (Real.sqrt (c n / 4) • (π (s n, 1) v - v))
          rw [map_smul, ← smul_sub, smul_comm] }
  have hΦ_bound : ∀ v : ℋ, ‖Φlin v‖ ≤ 2 * ‖v‖ := fun v ↦ by
    have hsq : ‖Φlin v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_option_nat]
      · have h0 : ⟪(Φlin v) none, (Φlin v) none⟫ ≤ (1 / 2) * ‖v‖ ^ 2 := by
          change ⟪(1 / Real.sqrt 2) • (v - P_K v), (1 / Real.sqrt 2) • (v - P_K v)⟫ ≤ _
          rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
            one_div, inv_pow, Real.sq_sqrt (by norm_num)]
          have hsub : ‖v - P_K v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
            have := V_K.starProjection_inner_eq_zero v (V_K.starProjection v)
              (V_K.starProjection_apply_mem v)
            have hpyth : ‖v‖ ^ 2 = ‖v - P_K v‖ ^ 2 + ‖P_K v‖ ^ 2 := by
              have h1 := norm_add_sq_real (v - P_K v) (P_K v)
              rw [sub_add_cancel] at h1
              change ‖v‖ ^ 2 = ‖v - V_K.starProjection v‖ ^ 2 +
                2 * ⟪v - V_K.starProjection v, V_K.starProjection v⟫ +
                ‖V_K.starProjection v‖ ^ 2 at h1
              linarith
            nlinarith [sq_nonneg ‖P_K v‖]
          linarith
        have htail : (∑' n, ⟪(Φlin v) (some n), (Φlin v) (some n)⟫) ≤ (1 / 2) * ‖v‖ ^ 2 := by
          have hterm : ∀ n, ⟪(Φlin v) (some n), (Φlin v) (some n)⟫ ≤ c n * ‖v‖ ^ 2 := fun n ↦ by
            change ⟪Real.sqrt (c n / 4) • (π (s n, 1) v - v),
              Real.sqrt (c n / 4) • (π (s n, 1) v - v)⟫ ≤ _
            rw [real_inner_self_eq_norm_sq, norm_smul,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
            have hd : ‖π (s n, 1) v - v‖ ≤ 2 * ‖v‖ := by
              calc ‖π (s n, 1) v - v‖ ≤ ‖π (s n, 1) v‖ + ‖v‖ := norm_sub_le _ _
                _ = 2 * ‖v‖ := by rw [(π (s n, 1)).norm_map]; ring
            have hdsq : ‖π (s n, 1) v - v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
              nlinarith [norm_nonneg (π (s n, 1) v - v), norm_nonneg v]
            nlinarith [hc_pos n, hdsq]
          have hsum_t : Summable (fun n ↦ ⟪(Φlin v) (some n), (Φlin v) (some n)⟫) :=
            Summable.of_nonneg_of_le (fun _ ↦ real_inner_self_nonneg) hterm
              (hc_sum.mul_right (‖v‖ ^ 2))
          calc ∑' n, ⟪(Φlin v) (some n), (Φlin v) (some n)⟫
              ≤ ∑' n, c n * ‖v‖ ^ 2 :=
                Summable.tsum_le_tsum hterm hsum_t (hc_sum.mul_right (‖v‖ ^ 2))
            _ = (∑' n, c n) * ‖v‖ ^ 2 := tsum_mul_right
            _ = (1 / 2) * ‖v‖ ^ 2 := by rw [hc_tsum]
        nlinarith [sq_nonneg ‖v‖]
      · exact lp.summable_inner (Φlin v) (Φlin v)
    nlinarith [norm_nonneg (Φlin v), norm_nonneg v]
  let Φ : ℋ →L[ℝ] E := Φlin.mkContinuous 2 hΦ_bound
  have hΦ_opNorm : ‖Φ‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hΦ_none : ∀ v, (Φ v) none = (1 / Real.sqrt 2) • (v - P_K v) := fun _ ↦ rfl
  have hΦ_some : ∀ v n, (Φ v) (some n) = Real.sqrt (c n / 4) • (π (s n, 1) v - v) :=
    fun _ _ ↦ rfl
  have hΦadj_sum : ∀ y : E,
      Summable (fun n ↦ Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) (y (some n)) - y (some n))) := by
    intro y
    have hy_sq : Summable (fun n ↦ ‖y (some n)‖ ^ 2) := by
      have h1 := lp.summable_inner (𝕜 := ℝ) y y
      rw [summable_option_nat_iff] at h1
      simpa only [real_inner_self_eq_norm_sq] using h1
    refine Summable.of_norm_bounded (hc_sum.add hy_sq) fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hd : ‖π ((s n)⁻¹, 1) (y (some n)) - y (some n)‖ ≤ 2 * ‖y (some n)‖ := by
      calc ‖π ((s n)⁻¹, 1) (y (some n)) - y (some n)‖
          ≤ ‖π ((s n)⁻¹, 1) (y (some n))‖ + ‖y (some n)‖ := norm_sub_le _ _
        _ = 2 * ‖y (some n)‖ := by rw [(π ((s n)⁻¹, 1)).norm_map]; ring
    have hsq : Real.sqrt (c n / 4) * 2 = Real.sqrt (c n) := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hcs : Real.sqrt (c n) * ‖y (some n)‖ ≤ c n + ‖y (some n)‖ ^ 2 := by
      have h0 : 0 ≤ (Real.sqrt (c n) - ‖y (some n)‖) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt (hc_pos n).le] at h0
      nlinarith [mul_nonneg (Real.sqrt_nonneg (c n)) (norm_nonneg (y (some n)))]
    calc Real.sqrt (c n / 4) * ‖π ((s n)⁻¹, 1) (y (some n)) - y (some n)‖
        ≤ Real.sqrt (c n / 4) * (2 * ‖y (some n)‖) :=
          mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)
      _ = Real.sqrt (c n) * ‖y (some n)‖ := by rw [← mul_assoc, hsq]
      _ ≤ c n + ‖y (some n)‖ ^ 2 := hcs
  let ΦadjLin : E →ₗ[ℝ] ℋ :=
    { toFun := fun y ↦ (1 / Real.sqrt 2) • (y none - P_K (y none)) +
        ∑' n, Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) (y (some n)) - y (some n))
      map_add' := fun y₁ y₂ ↦ by
        have hadd : ∀ i, (y₁ + y₂) i = y₁ i + y₂ i := fun i ↦ congrFun (lp.coeFn_add y₁ y₂) i
        have h1 : (y₁ + y₂) none - P_K ((y₁ + y₂) none) =
            (y₁ none - P_K (y₁ none)) + (y₂ none - P_K (y₂ none)) := by
          rw [hadd, map_add]; abel
        have h2 : (∑' n, Real.sqrt (c n / 4) •
            (π ((s n)⁻¹, 1) ((y₁ + y₂) (some n)) - (y₁ + y₂) (some n))) =
            (∑' n, Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) (y₁ (some n)) - y₁ (some n))) +
            (∑' n, Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) (y₂ (some n)) - y₂ (some n))) := by
          rw [← Summable.tsum_add (hΦadj_sum y₁) (hΦadj_sum y₂)]
          refine tsum_congr fun n ↦ ?_
          rw [hadd, map_add, ← sub_add_sub_comm, smul_add]
        rw [h1, smul_add, h2]; abel
      map_smul' := fun r y ↦ by
        have hsmul : ∀ i, (r • y) i = r • y i := fun i ↦ congrFun (lp.coeFn_smul r y) i
        simp only [RingHom.id_apply, hsmul, smul_add]
        congr 1
        · rw [map_smul, ← smul_sub, smul_comm]
        · rw [← (hΦadj_sum y).tsum_const_smul r]
          refine tsum_congr fun n ↦ ?_
          rw [map_smul, ← smul_sub, smul_comm] }
  have hΦ_inner_adj : ∀ (v : ℋ) (y : E), ⟪Φ v, y⟫ = ⟪v, ΦadjLin y⟫ := fun v y ↦ by
    rw [lp.inner_eq_tsum, tsum_option_nat]
    · dsimp [ΦadjLin]
      rw [inner_add_right]
      congr 1
      · rw [hΦ_none, inner_smul_left, inner_smul_right, conj_trivial,
          inner_sub_left, inner_sub_right, starProjection_selfAdjoint V_K]
      · have hm : ∑' n, ⟪v, Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) (y (some n)) - y (some n))⟫ =
            ⟪v, ∑' n, Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) (y (some n)) - y (some n))⟫ :=
          ((hΦadj_sum y).hasSum.map (innerSL ℝ v).toLinearMap (innerSL ℝ v).continuous).tsum_eq
        rw [← hm]
        refine tsum_congr fun n ↦ ?_
        rw [hΦ_some, inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left,
          inner_sub_right, orth_inner_symm π (s n, 1) v (y (some n))]
        have h1 : (s n, (1 : G₂))⁻¹ = ((s n)⁻¹, 1) := by ext <;> simp
        rw [h1]
    · exact lp.summable_inner (Φ v) y
  have hΦadj_bound : ∀ y : E, ‖ΦadjLin y‖ ≤ 2 * ‖y‖ := fun y ↦ by
    by_cases hy0 : ΦadjLin y = 0
    · rw [hy0, norm_zero]; positivity
    · have h1 := hΦ_inner_adj (ΦadjLin y) y
      have h2 := real_inner_le_norm (Φ (ΦadjLin y)) y
      have h3 : ‖Φ (ΦadjLin y)‖ ≤ 2 * ‖ΦadjLin y‖ :=
        (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΦ_opNorm (norm_nonneg _))
      rw [real_inner_self_eq_norm_sq] at h1
      have hpos : 0 < ‖ΦadjLin y‖ := norm_pos_iff.mpr hy0
      nlinarith [norm_nonneg y]
  let Φadj : E →L[ℝ] ℋ := ΦadjLin.mkContinuous 2 hΦadj_bound
  have hΦadj_Φ : Φadj.comp Φ = ContinuousLinearMap.id ℝ ℋ - T := by
    ext v
    have h1 : P_K (v - P_K v) = 0 := by
      have hmem : P_K v ∈ V_K := V_K.starProjection_apply_mem v
      have hidem : P_K (P_K v) = P_K v := Submodule.starProjection_eq_self_iff.mpr hmem
      rw [map_sub, hidem, sub_self]
    have hnone : (1 / Real.sqrt 2) • ((Φ v) none - P_K ((Φ v) none)) =
        (1 / 2 : ℝ) • (v - P_K v) := by
      rw [hΦ_none, map_smul, h1, smul_zero, sub_zero, smul_smul, one_div, ← mul_inv,
        Real.mul_self_sqrt (by norm_num), ← one_div]
    have hsome :
        (∑' n, Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) ((Φ v) (some n)) - (Φ v) (some n))) =
        (1 / 4 : ℝ) • (v - T₁ v) := by
      have hterm : ∀ n, Real.sqrt (c n / 4) •
            (π ((s n)⁻¹, 1) ((Φ v) (some n)) - (Φ v) (some n)) =
          (c n / 4) • ((2 : ℝ) • v - (π (s n, 1) v + π ((s n)⁻¹, 1) v)) := fun n ↦ by
        rw [hΦ_some, map_smul, ← smul_sub, smul_smul, Real.mul_self_sqrt (by positivity),
          map_sub]
        have hcan : π ((s n)⁻¹, 1) (π (s n, 1) v) = v := by
          rw [← linearIsometryEquiv_mul_apply, ← map_mul]
          have h1' : ((s n)⁻¹, (1 : G₂)) * (s n, 1) = 1 := by ext <;> simp
          rw [h1', map_one]; rfl
        rw [hcan]; congr 1; module
      simp_rw [hterm]
      have hsum_v1 : Summable (fun n ↦ (c n / 4) • ((2 : ℝ) • v)) :=
        ((hc_sum.div_const 4).smul_const ((2 : ℝ) • v))
      have hsum_v : Summable (fun n ↦ c n • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) :=
        (hU₁_sum.hasSum.map (ContinuousLinearMap.apply ℝ ℋ v).toLinearMap
          (ContinuousLinearMap.apply ℝ ℋ v).continuous).summable
      have hsum_v2 : Summable (fun n ↦ (c n / 4) • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) := by
        have heq : (fun n ↦ (c n / 4) • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) =
            fun n ↦ (1 / 4 : ℝ) • (c n • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) :=
          funext fun n ↦ by rw [smul_smul]; congr 1; ring
        rw [heq]; exact hsum_v.const_smul (1 / 4 : ℝ)
      have hsub_eq :
          (fun n ↦ (c n / 4) • ((2 : ℝ) • v - (π (s n, 1) v + π ((s n)⁻¹, 1) v))) =
          fun n ↦ (c n / 4) • ((2 : ℝ) • v) -
            (c n / 4) • (π (s n, 1) v + π ((s n)⁻¹, 1) v) :=
        funext fun n ↦ smul_sub _ _ _
      rw [hsub_eq, Summable.tsum_sub hsum_v1 hsum_v2]
      have hA : (∑' n, (c n / 4) • ((2 : ℝ) • v)) = (1 / 4 : ℝ) • v := by
        rw [(hc_sum.div_const 4).tsum_smul_const ((2 : ℝ) • v), tsum_div_const, hc_tsum, smul_smul]
        congr 1; ring
      have hB : (∑' n, (c n / 4) • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) = (1 / 4 : ℝ) • T₁ v := by
        rw [hT₁_apply, ← hsum_v.tsum_const_smul (1 / 4 : ℝ)]
        exact tsum_congr fun n ↦ by rw [smul_smul]; congr 1; ring
      rw [hA, hB, ← smul_sub]
    change (1 / Real.sqrt 2) • ((Φ v) none - P_K ((Φ v) none)) +
      ∑' n, Real.sqrt (c n / 4) • (π ((s n)⁻¹, 1) ((Φ v) (some n)) - (Φ v) (some n)) =
      v - ((1 / 4 : ℝ) • v + (1 / 2 : ℝ) • P_K v + (1 / 4 : ℝ) • T₁ v)
    rw [hnone, hsome]
    module
  have hker_T : ∀ v : ℋ, T v = v → v = 0 := fun v hv ↦ by
    have h0 : ⟪(ContinuousLinearMap.id ℝ ℋ - T) v, v⟫ = 0 := by
      change ⟪v - T v, v⟫ = 0; rw [hv, sub_self, inner_zero_left]
    have hΦ0 : Φ v = 0 := by
      have h1 : ‖Φ v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hΦ_inner_adj]
        change ⟪v, (Φadj.comp Φ) v⟫ = 0
        rw [hΦadj_Φ, real_inner_comm]
        exact h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hsn : ∀ n : ℕ, π (s n, 1) v = v := fun n ↦ by
      have h1 : (Φ v) (some n) = 0 := by rw [hΦ0]; rfl
      rw [hΦ_some, smul_eq_zero] at h1
      rcases h1 with hsq | hd
      · exfalso; exact (Real.sqrt_pos.mpr (by positivity)).ne' hsq
      · exact sub_eq_zero.mp hd
    refine hinv₁ v fun g₁ ↦ ?_
    have hcont : Continuous (fun x : G₁ ↦ π (x, 1) v) :=
      (hπ_cont v).comp (continuous_id.prodMk continuous_const)
    have hcl : IsClosed {x : G₁ | π (x, 1) v = v} := isClosed_eq hcont continuous_const
    have hmem : g₁ ∈ closure (Set.range s) := hs_dense g₁
    exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact hsn n) hcl hmem
  have hx_mem : Memℓp (fun i : Option ℕ ↦ match i with
      | none => (0 : ℋ)
      | some n => Real.sqrt (c n / 4) • b' (s n, 1)) 2 := by
    refine memℓp_gen ?_
    rw [ENNReal.toReal_ofNat, summable_option_nat_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hc_b_sum.div_const 4)
    rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    ring_nf; rfl
  let x : E := ⟨fun i ↦ match i with
    | none => (0 : ℋ)
    | some n => Real.sqrt (c n / 4) • b' (s n, 1), hx_mem⟩
  let diagAct : G₂ →* (E ≃ₗᵢ[ℝ] E) := shalomDiagAct π
  have hPK_comm : ∀ (g₂ : G₂) (v : ℋ), π (1, g₂) (P_K v) = P_K (π (1, g₂) v) := fun g₂ v ↦ by
    refine starProjection_comm_of_invariant V_K (π (1, g₂)) ?_ ?_ v
    · intro u hu k₁ hk₁
      have hc : (k₁, (1 : G₂)) * (1, g₂) = (1, g₂) * (k₁, 1) := by ext <;> simp
      rw [← linearIsometryEquiv_mul_apply, ← map_mul, hc, map_mul,
        linearIsometryEquiv_mul_apply, hu k₁ hk₁]
    · intro u hu k₁ hk₁
      have hsymm : (π (1, g₂)).symm = π (1, g₂⁻¹) := by
        have h1 : (π (1, g₂))⁻¹ = π (1, g₂⁻¹) := by
          rw [← map_inv]; congr 1; ext <;> simp
        exact h1
      rw [hsymm]
      have hc : (k₁, (1 : G₂)) * (1, g₂⁻¹) = (1, g₂⁻¹) * (k₁, 1) := by ext <;> simp
      rw [← linearIsometryEquiv_mul_apply, ← map_mul, hc, map_mul,
        linearIsometryEquiv_mul_apply, hu k₁ hk₁]
  have hdiag_Φ : ∀ (g₂ : G₂) (v : ℋ), diagAct g₂ (Φ v) = Φ (π (1, g₂) v) := fun g₂ v ↦ by
    ext i; cases i with
    | none =>
      change π (1, g₂) ((1 / Real.sqrt 2) • (v - P_K v)) =
        (1 / Real.sqrt 2) • (π (1, g₂) v - P_K (π (1, g₂) v))
      rw [map_smul, map_sub, hPK_comm]
    | some n =>
      change π (1, g₂) (Real.sqrt (c n / 4) • (π (s n, 1) v - v)) =
        Real.sqrt (c n / 4) • (π (s n, 1) (π (1, g₂) v) - π (1, g₂) v)
      rw [map_smul, map_sub, ← linearIsometryEquiv_mul_apply, ← map_mul,
        ← linearIsometryEquiv_mul_apply, ← map_mul]
      have hc : ((1 : G₁), g₂) * (s n, 1) = (s n, 1) * (1, g₂) := by ext <;> simp
      rw [hc]
  have hdiag_x : ∀ g₂ : G₂, diagAct g₂ x - x = Φ (b' (1, g₂)) := fun g₂ ↦ by
    ext i; cases i with
    | none =>
      have hb_VK : b' (1, g₂) ∈ V_K := fun k₁ hk₁ ↦ by
        have hc := hb'_comm k₁ g₂
        rw [hb'_K₁ k₁ hk₁, map_zero, sub_zero] at hc
        exact sub_eq_zero.mp hc
      have hPK_b : P_K (b' (1, g₂)) = b' (1, g₂) :=
        Submodule.starProjection_eq_self_iff.mpr hb_VK
      change π (1, g₂) 0 - 0 = (1 / Real.sqrt 2) • (b' (1, g₂) - P_K (b' (1, g₂)))
      rw [map_zero, sub_zero, hPK_b, sub_self, smul_zero]
    | some n =>
      change π (1, g₂) (Real.sqrt (c n / 4) • b' (s n, 1)) -
        Real.sqrt (c n / 4) • b' (s n, 1) =
        Real.sqrt (c n / 4) • (π (s n, 1) (b' (1, g₂)) - b' (1, g₂))
      rw [map_smul, ← smul_sub, hb'_comm]
  let M : Submodule ℝ E := (LinearMap.range Φ.toLinearMap).topologicalClosure
  have _ : CompleteSpace M :=
    (LinearMap.range Φ.toLinearMap).isClosed_topologicalClosure.completeSpace_coe
  have hx_mem_M : x ∈ M := by
    have hM_inv : ∀ (g₂ : G₂) (y : E), y ∈ M → diagAct g₂ y ∈ M := fun g₂ y hy ↦ by
      have hsub : (diagAct g₂) '' (LinearMap.range Φ.toLinearMap : Set E) ⊆
          (LinearMap.range Φ.toLinearMap : Set E) := by
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨π (1, g₂) v, (hdiag_Φ g₂ v).symm⟩
      have himg : diagAct g₂ y ∈
          (diagAct g₂) '' closure (LinearMap.range Φ.toLinearMap : Set E) :=
        ⟨y, hy, rfl⟩
      exact closure_minimal (hsub.trans (Submodule.le_topologicalClosure _))
        (LinearMap.range Φ.toLinearMap).isClosed_topologicalClosure
        (image_closure_subset_closure_image (diagAct g₂).continuous himg)
    have hQ_comm : ∀ g₂ : G₂,
        diagAct g₂ (Mᗮ.starProjection x) = Mᗮ.starProjection (diagAct g₂ x) :=
      fun g₂ ↦ by
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
          map_sub]
        congr 1
        refine starProjection_comm_of_invariant M (diagAct g₂) (hM_inv g₂) (fun y hy ↦ ?_) x
        have hsymm : (diagAct g₂).symm = diagAct g₂⁻¹ := by
          change (diagAct g₂)⁻¹ = diagAct g₂⁻¹
          rw [← map_inv]
        rw [hsymm]; exact hM_inv g₂⁻¹ y hy
    have hQx_inv : ∀ g₂ : G₂,
        diagAct g₂ (Mᗮ.starProjection x) = Mᗮ.starProjection x := fun g₂ ↦ by
      rw [hQ_comm g₂]
      have hdiff : diagAct g₂ x - x ∈ M := by
        rw [hdiag_x g₂]; exact Submodule.le_topologicalClosure _ ⟨b' (1, g₂), rfl⟩
      have h0 : Mᗮ.starProjection (diagAct g₂ x - x) = 0 := by
        rw [Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.mpr hdiff, sub_self]
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    have hQx0 : Mᗮ.starProjection x = 0 := by
      ext i
      refine hinv₂ ((Mᗮ.starProjection x) i) fun g₂ ↦ ?_
      exact congrArg (fun z : E ↦ z i) (hQx_inv g₂)
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at hQx0
    rw [hQx0]; exact M.starProjection_apply_mem x
  have hT_comm : ∀ g₂ : G₂,
      (toCLM (π (1, g₂))).comp T = T.comp (toCLM (π (1, g₂))) :=
    fun g₂ ↦ by
      ext v
      have hT₁_c : π (1, g₂) (T₁ v) = T₁ (π (1, g₂) v) := by
        rw [hT₁_apply, hT₁_apply]
        have hsum_v : Summable (fun n ↦ c n • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) :=
          (hU₁_sum.hasSum.map (ContinuousLinearMap.apply ℝ ℋ v).toLinearMap
            (ContinuousLinearMap.apply ℝ ℋ v).continuous).summable
        have hm :
            ∑' n, π (1, g₂) (c n • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) =
              π (1, g₂) (∑' n, c n • (π (s n, 1) v + π ((s n)⁻¹, 1) v)) :=
          (hsum_v.hasSum.map (π (1, g₂)).toLinearMap (π (1, g₂)).continuous).tsum_eq
        rw [← hm]
        refine tsum_congr fun n ↦ ?_
        rw [map_smul, map_add]
        have hc1 : ((1 : G₁), g₂) * (s n, 1) = (s n, 1) * (1, g₂) := by ext <;> simp
        have hc2 : ((1 : G₁), g₂) * ((s n)⁻¹, 1) = ((s n)⁻¹, 1) * (1, g₂) := by ext <;> simp
        simp only [← linearIsometryEquiv_mul_apply, ← map_mul, hc1, hc2]
      change π (1, g₂) ((1 / 4 : ℝ) • v + (1 / 2 : ℝ) • P_K v + (1 / 4 : ℝ) • T₁ v) =
        (1 / 4 : ℝ) • π (1, g₂) v + (1 / 2 : ℝ) • P_K (π (1, g₂) v) +
          (1 / 4 : ℝ) • T₁ (π (1, g₂) v)
      rw [map_add, map_add, map_smul, map_smul, map_smul, hPK_comm, hT₁_c]
  have hΦ_inner_adj' : ∀ (v : ℋ) (y : E), ⟪Φ v, y⟫ = ⟪v, Φadj y⟫ := hΦ_inner_adj
  have hΦadj_diag : ∀ (g₂ : G₂) (y : E),
      π (1, g₂) (Φadj y) = Φadj (diagAct g₂ y) := fun g₂ y ↦ by
    refine ext_inner_left ℝ fun v ↦ ?_
    have hinvg : ((1 : G₁), g₂)⁻¹ = (1, g₂⁻¹) := by ext <;> simp
    have h1 : ⟪v, π (1, g₂) (Φadj y)⟫ = ⟪π (1, g₂⁻¹) v, Φadj y⟫ := by
      rw [← hinvg, orth_inner_symm π (1, g₂)⁻¹ v (Φadj y), inv_inv]
    rw [h1, ← hΦ_inner_adj' (π (1, g₂⁻¹) v) y, ← hΦ_inner_adj' v (diagAct g₂ y),
      ← hdiag_Φ g₂⁻¹ v, orth_inner_symm diagAct g₂⁻¹ (Φ v) y, inv_inv]
  have hF₁_cov' : ∀ g₁ ∈ Prod.fst '' C, ∃ g₀ ∈ F₁, ∃ k₁ ∈ K₁, g₀ * k₁ = g₁ := fun g₁ hg₁ ↦ by
    obtain ⟨g₀, hg₀, k₁, hk₁, rfl⟩ := Set.mem_iUnion₂.mp (hF₁_cov hg₁)
    exact ⟨g₀, hF₁_fin.mem_toFinset.mpr hg₀, k₁, hk₁, rfl⟩
  obtain ⟨w', hw'⟩ := shalom_approx_from_operators K₁ π b' hb'_cont hb'_cocycle hb'_K₁ C hC hε
    F₁ hF₁_cov' s hs_F₁ c hc_pos V_K (fun _ hv ↦ hv) T hT_norm hT_sa hT_pos hker_T hT_comm
    Φ hΦ_opNorm hΦ_none hΦ_some Φadj hΦ_inner_adj' hΦadj_Φ x rfl (fun _ ↦ rfl)
    hx_mem_M hdiag_x hΦadj_diag
  refine ⟨w' + v₀, fun g hgC ↦ ?_⟩
  have hshift : b g - (π g (w' + v₀) - (w' + v₀)) = b' g - (π g w' - w') := by
    dsimp [b']; rw [map_add]; abel
  rw [hshift]
  exact hw' g hgC

end ProductReducedCohomology

end Group.BurgerMozes
