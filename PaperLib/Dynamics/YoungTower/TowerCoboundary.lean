module

public import PaperLib.Dynamics.YoungTower.ExcursionWords
public import PaperLib.Dynamics.YoungTower.HyperbolicTower
public import PaperLib.Dynamics.YoungTower.WeightedHolder

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Browder $L^2$-Coboundary Criterion and Hyperbolic Tower Coboundary Lifting

Establishes the Hilbert-space / $L^2$ Browder coboundary theorem from uniformly bounded $L^2$
Birkhoff sums (`Dynamics.exists_integrable_coboundary_of_bdd_eLpNorm_two`) and lifts quotient
transfer-operator coboundaries with `exp(α * V)` roof-envelope growth back to ambient $L^1$
coboundaries on `(M, T, towerModeledMeasure T ν)` under standard Lean axioms.

## Main declarations

- `Dynamics.exists_integrable_coboundary_of_bdd_eLpNorm_two`
- `Dynamics.IsHyperbolicYoungTower.exists_coboundary_of_quotient_cohomologous`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

/-! ### Section 1: Hilbert-Space and $L^2$ Browder Coboundary Theorem -/

section BrowderCoboundary

private lemma exists_coboundary_of_bdd_geom_sums {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : H →L[ℝ] H) (v : H) {C : ℝ}
    (hS : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, (U ^ i) v‖ ≤ C) :
    ∃ u₀ : H, U u₀ - u₀ = v := by
  let S : ℕ → H := fun n ↦ ∑ i ∈ Finset.range n, (U ^ i) v
  have hS0 : S 0 = 0 := by simp [S]
  have hS_succ : ∀ n : ℕ, S (n + 1) = v + U (S n) := fun n ↦ by
    dsimp only [S]
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    change v + ∑ i ∈ Finset.range n, (U ^ (i + 1)) v = v + U (∑ i ∈ Finset.range n, (U ^ i) v)
    congr 1
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', clm_mul_apply]
  let r : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hr0 : ∀ k : ℕ, 0 < r k := fun k ↦
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hr1 : ∀ k : ℕ, r k < 1 := fun k ↦ sub_lt_self 1 (by positivity)
  have h1_sub_r : ∀ k : ℕ, 1 - r k = ((k : ℝ) + 2)⁻¹ := fun k ↦ by dsimp only [r]; ring
  have h1_sub_pos : ∀ k : ℕ, 0 < 1 - r k := fun k ↦ sub_pos.mpr (hr1 k)
  have hsum_A : ∀ k : ℕ, Summable (fun n : ℕ ↦ r k ^ n • S (n + 1)) := fun k ↦ by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (hr0 k).le (hr1 k)).mul_left C) fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (hr0 k) n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS (n + 1)) (pow_nonneg (hr0 k).le n)
  let A : ℕ → H := fun k ↦ ∑' n : ℕ, r k ^ n • S (n + 1)
  let u : ℕ → H := fun k ↦ -((1 - r k) • A k)
  have hu_norm : ∀ k : ℕ, ‖u k‖ ≤ C := fun k ↦ by
    have hAn : ‖A k‖ ≤ C * (1 - r k)⁻¹ := by
      have hg : HasSum (fun n : ℕ ↦ C * r k ^ n) (C * (1 - r k)⁻¹) :=
        (hasSum_geometric_of_lt_one (hr0 k).le (hr1 k)).mul_left C
      refine le_of_tendsto_of_tendsto
        ((continuous_norm.tendsto (A k)).comp (hsum_A k).hasSum.tendsto_sum_nat)
        hg.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (hr0 k) n), mul_comm]
      exact mul_le_mul_of_nonneg_right (hS (n + 1)) (pow_nonneg (hr0 k).le n)
    dsimp only [u]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (h1_sub_pos k)]
    calc (1 - r k) * ‖A k‖ ≤ (1 - r k) * (C * (1 - r k)⁻¹) :=
          mul_le_mul_of_nonneg_left hAn (h1_sub_pos k).le
      _ = C := by field_simp [(h1_sub_pos k).ne']
  have hres : ∀ k : ℕ, U (u k) - u k - v = (1 - r k) • U (u k) := fun k ↦ by
    have hv_hs : HasSum (fun n : ℕ ↦ r k ^ n • v) ((1 - r k)⁻¹ • v) := by
      simpa using ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasSum
        (hasSum_geometric_of_lt_one (hr0 k).le (hr1 k))
    have hS0_hs : HasSum (fun n : ℕ ↦ r k ^ n • S n) (r k • A k) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, one_smul, hS0, sub_zero]
      have hmul := ((hsum_A k).hasSum).const_smul (r k)
      refine hmul.congr_fun ?_
      intro n
      rw [pow_succ', mul_smul]
    have hUS_hs : HasSum (fun n : ℕ ↦ r k ^ n • U (S n)) (r k • U (A k)) := by
      have h1 := U.hasSum hS0_hs
      rw [map_smul] at h1
      exact h1.congr_fun fun n ↦ (map_smul U (r k ^ n) (S n)).symm
    have hA_eq : A k = (1 - r k)⁻¹ • v + r k • U (A k) := by
      have hadd := hv_hs.add hUS_hs
      have hcongr : (fun n : ℕ ↦ r k ^ n • S (n + 1)) =
          fun n : ℕ ↦ r k ^ n • v + r k ^ n • U (S n) :=
        funext fun n ↦ by rw [hS_succ n, smul_add]
      exact (hsum_A k).hasSum.unique (hcongr ▸ hadd)
    have hsmul_A : (1 - r k) • A k = v + r k • U ((1 - r k) • A k) := by
      calc (1 - r k) • A k
        _ = (1 - r k) • ((1 - r k)⁻¹ • v + r k • U (A k)) := congrArg _ hA_eq
        _ = v + (1 - r k) • (r k • U (A k)) := by
            rw [smul_add, smul_smul, mul_inv_cancel₀ (h1_sub_pos k).ne', one_smul]
        _ = v + r k • U ((1 - r k) • A k) := by
            rw [smul_comm (1 - r k) (r k), map_smul]
    have hneg_u : -u k = v - r k • U (u k) := by
      calc -u k = (1 - r k) • A k := neg_neg _
        _ = v + r k • U ((1 - r k) • A k) := hsmul_A
        _ = v - r k • U (u k) := by dsimp only [u]; rw [map_neg, smul_neg, sub_neg_eq_add]
    calc U (u k) - u k - v = U (u k) + (-u k) - v := by abel
      _ = U (u k) + (v - r k • U (u k)) - v := by rw [hneg_u]
      _ = (1 : ℝ) • U (u k) - r k • U (u k) := by rw [one_smul]; abel
      _ = (1 - r k) • U (u k) := (sub_smul 1 (r k) (U (u k))).symm
  have htend_Uv : Tendsto (fun k : ℕ ↦ U (u k) - u k) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ * (‖U‖ * C)) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (2 : ℝ))))).mul_const (‖U‖ * C)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
    rw [hres k, norm_smul, Real.norm_eq_abs, abs_of_pos (h1_sub_pos k), h1_sub_r k]
    exact mul_le_mul_of_nonneg_left
      ((U.le_opNorm (u k)).trans (mul_le_mul_of_nonneg_left (hu_norm k) (norm_nonneg U)))
      (by positivity)
  let ξ : ℕ → WeakDual ℝ H := fun k ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u k))
  let K_ball : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C
  have hξ_mem : ∀ k : ℕ, ξ k ∈ K_ball := fun k ↦ by
    change WeakDual.toStrongDual (ξ k) ∈ Metric.closedBall 0 C
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [ξ]
    rw [StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map]
    exact hu_norm k
  have hle_K : Filter.map ξ atTop ≤ Filter.principal K_ball :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hξ_mem))
  obtain ⟨ξ₀, _, hcl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C) hle_K
  let u₀ : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ξ₀)
  have hinner_eq : ∀ w : H, inner ℝ (U u₀ - u₀) w = inner ℝ v w := fun w ↦ by
    let ℓ_w : StrongDual ℝ H := (InnerProductSpace.toDual ℝ H w).comp U
    let w' : H := (InnerProductSpace.toDual ℝ H).symm ℓ_w - w
    have hpair : ∀ z : H, inner ℝ z w' = inner ℝ (U z - z) w := fun z ↦ by
      calc inner ℝ z w'
        _ = inner ℝ z ((InnerProductSpace.toDual ℝ H).symm ℓ_w) - inner ℝ z w :=
            inner_sub_right z ((InnerProductSpace.toDual ℝ H).symm ℓ_w) w
        _ = inner ℝ ((InnerProductSpace.toDual ℝ H).symm ℓ_w) z - inner ℝ z w := by
            rw [real_inner_comm _ z]
        _ = ℓ_w z - inner ℝ z w := by
            rw [InnerProductSpace.toDual_symm_apply]
        _ = inner ℝ w (U z) - inner ℝ z w := by
            dsimp only [ℓ_w]
            rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
        _ = inner ℝ (U z) w - inner ℝ z w := by
            rw [real_inner_comm (U z) w]
        _ = inner ℝ (U z - z) w := (inner_sub_left (U z) z w).symm
    have hξ_eval : ∀ k : ℕ, ξ k w' = inner ℝ (U (u k) - u k) w := fun k ↦ by
      dsimp only [ξ]
      rw [StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply, hpair]
    have hξ₀_eval : ξ₀ w' = inner ℝ (U u₀ - u₀) w := by
      rw [← WeakDual.toStrongDual_apply, ← InnerProductSpace.toDual_symm_apply, ← hpair u₀]
    let ev : WeakDual ℝ H → ℝ := fun φ ↦ φ w'
    have hev_cont : Continuous ev := WeakDual.eval_continuous w'
    have htend_ev : Tendsto (ev ∘ ξ) atTop (𝓝 (inner ℝ v w)) := by
      have h1 := ((InnerProductSpace.toDual ℝ H w).continuous.tendsto v).comp htend_Uv
      refine (h1.congr fun k ↦ ?_).trans_eq ?_
      · dsimp only [ev, Function.comp_apply]
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm _ w, ← hξ_eval k]
      · rw [InnerProductSpace.toDual_apply_apply, real_inner_comm v w]
    have hnb_src : (𝓝 ξ₀ ⊓ Filter.map ξ atTop).NeBot := hcl.neBot
    have hnb_img : (Filter.map ev (𝓝 ξ₀ ⊓ Filter.map ξ atTop)).NeBot := Filter.map_neBot
    have hle_nhds : Filter.map ev (𝓝 ξ₀ ⊓ Filter.map ξ atTop) ≤
        𝓝 (ev ξ₀) ⊓ 𝓝 (inner ℝ v w) := by
      refine (Filter.map_inf_le).trans (inf_le_inf hev_cont.continuousAt ?_)
      rw [Filter.map_map]
      exact htend_ev
    have hnb_both : (𝓝 (ev ξ₀) ⊓ 𝓝 (inner ℝ v w)).NeBot := hnb_img.mono hle_nhds
    have heq := eq_of_nhds_neBot hnb_both
    dsimp only [ev] at heq
    rwa [hξ₀_eval] at heq
  refine ⟨u₀, ?_⟩
  have hself : inner ℝ (U u₀ - u₀ - v) (U u₀ - u₀ - v) = 0 := by
    rw [inner_sub_left, hinner_eq (U u₀ - u₀ - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- **Browder $L^2$-Coboundary Criterion**: On any finite measure space `(α, μ)` with a
measure-preserving map `T : α → α`, if `φ ∈ L^2(μ)` has uniformly bounded $L^2(\mu)$-norms of its
Birkhoff sums `eLpNorm (birkhoffSum T φ n) 2 μ ≤ C`, then `φ` is an $L^1(\mu)$-coboundary
`φ =ᵐ[μ] ψ ∘ T - ψ` with `ψ ∈ L^1(μ)` (in fact `ψ ∈ L^2(μ)`). -/
theorem exists_integrable_coboundary_of_bdd_eLpNorm_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    {φ : α → ℝ} (hφ_L2 : MemLp φ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ n : ℕ, eLpNorm (birkhoffSum T φ n) 2 μ ≤ ENNReal.ofReal C) :
    ∃ ψ : α → ℝ, Integrable ψ μ ∧ φ =ᵐ[μ] fun x ↦ ψ (T x) - ψ x := by
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
  let v : Lp ℝ 2 μ := hφ_L2.toLp φ
  have hUi : ∀ i : ℕ, (U ^ i) v =
      (hφ_L2.comp_measurePreserving (hT.iterate i)).toLp (φ ∘ T^[i]) := by
    intro i; induction i with
    | zero =>
      rw [pow_zero]
      exact MemLp.toLp_congr hφ_L2 _ EventuallyEq.rfl
    | succ i ih =>
      rw [pow_succ', clm_mul_apply, ih]
      change Lp.compMeasurePreserving T hT
        ((hφ_L2.comp_measurePreserving (hT.iterate i)).toLp (φ ∘ T^[i])) = _
      rw [Lp.toLp_compMeasurePreserving]
      exact MemLp.toLp_congr _ _
        (ae_of_all _ fun x ↦ by dsimp only [Function.comp_apply]; rw [Function.iterate_succ_apply])
  have hBS_mem : ∀ n : ℕ, MemLp (birkhoffSum T φ n) 2 μ := by
    intro n; induction n with
    | zero =>
      rw [birkhoffSum_zero]
      exact MemLp.zero
    | succ n ih =>
      rw [birkhoffSum_succ]
      exact ih.add (hφ_L2.comp_measurePreserving (hT.iterate n))
  have hBS_toLp : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (U ^ i) v) = (hBS_mem n).toLp (birkhoffSum T φ n) := by
    intro n; induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      symm
      rw [Lp.eq_zero_iff_ae_eq_zero]
      exact (MemLp.coeFn_toLp (hBS_mem 0)).trans (ae_of_all _ fun x ↦ by simp [birkhoffSum_zero])
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hUi n, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp [birkhoffSum_succ])
  have hnorm_le : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, (U ^ i) v‖ ≤ C := fun n ↦ by
    rw [hBS_toLp n, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbdd n)).trans_eq (ENNReal.toReal_ofReal hC)
  obtain ⟨u₀, hu₀⟩ := exists_coboundary_of_bdd_geom_sums U v hnorm_le
  refine ⟨u₀, (Lp.memLp u₀).integrable one_le_two, ?_⟩
  have hv_ae : (v : α → ℝ) =ᵐ[μ] φ := hφ_L2.coeFn_toLp
  have hUu₀_ae : (U u₀ : α → ℝ) =ᵐ[μ] fun x ↦ u₀ (T x) :=
    Lp.coeFn_compMeasurePreserving u₀ hT
  have hsub_ae : ((U u₀ - u₀ : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ (U u₀ : α → ℝ) x - u₀ x :=
    Lp.coeFn_sub (U u₀) u₀
  rw [hu₀] at hsub_ae
  filter_upwards [hv_ae, hsub_ae, hUu₀_ae] with x hx1 hx2 hx3
  rw [← hx1, hx2, hx3]

end BrowderCoboundary

/-! ### Section 2: Hyperbolic Tower Coboundary Lifting -/

section TowerCoboundaryLift

private lemma measurable_comp_nat_index_tc {X : Type*} [MeasurableSpace X] {R : X → ℕ}
    (hRm : Measurable R) {g : ℕ → X → ℝ} (hg : ∀ n, Measurable (g n)) :
    Measurable (fun x : X ↦ g (R x) x) := by
  intro U hU
  have hpre : (fun x : X ↦ g (R x) x) ⁻¹' U =
      ⋃ n : ℕ, { x : X | R x = n } ∩ (g n ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨R x, rfl, hx⟩, fun ⟨n, hn, hx⟩ ↦ hn ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hRm (measurableSet_singleton n)).inter (hg n hU)

namespace IsHyperbolicYoungTower

variable {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {T : M → M} {Λ : Set M} {Ws Wu : Λ → Set Λ}
  {R : Λ → ℕ} {f : Λ → Λ} {ν : Measure Λ}
  {πbar : Λ → Q} {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q}
  {β₁ K : ℝ}

/-- Lifts a `νbar`-a.e. quotient coboundary `Φbar + g - g ∘ fbar =ᵐ[νbar] 0` with `exp(α * V)`
growth to an ambient $L^1$-coboundary on `(M, T, towerModeledMeasure T ν)` via $L^2$ lifting to
`YoungTower R` and `exists_integrable_coboundary_of_bdd_eLpNorm_two`. -/
theorem exists_coboundary_of_quotient_cohomologous
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {ρ α C_u C_g B_φ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α)
    (hCu : 0 ≤ C_u) (hBφ : 0 ≤ B_φ)
    (hInt_3w : Integrable (fun y : Q ↦ Real.exp (3 * α * roofEnvelope fbar h.quotRoof ρ y)) νbar)
    {φ : M → ℝ} (hφ_m : Measurable φ) (hφ_bdd : ∀ z, |φ z| ≤ B_φ)
    {u_sb : Λ → ℝ} (hu_m : Measurable u_sb)
    (hu_bdd : ∀ x : Λ, |u_sb x| ≤ C_u * roofEnvelope fbar h.quotRoof ρ (πbar x))
    {Φbar g : Q → ℝ} (hg_m : Measurable g)
    (hg_bdd : ∀ y : Q, |g y| ≤ C_g * Real.exp (α * roofEnvelope fbar h.quotRoof ρ y))
    (hcohom : ∀ x : Λ, πbar x ∈ GoodRoofSet fbar h.quotRoof ρ →
      birkhoffSum T φ (R x) (x : M) = Φbar (πbar x) - u_sb (f x) + u_sb x)
    (hgk_zero : ∀ᵐ y ∂νbar, Φbar y + g y - g (fbar y) = 0) :
    ∃ ψ : M → ℝ, Integrable ψ (towerModeledMeasure T (R := R) ν) ∧
      φ =ᵐ[towerModeledMeasure T (R := R) ν] fun z ↦ ψ (T z) - ψ z := by
  let S := GoodRoofSet fbar h.quotRoof ρ
  let V := roofEnvelope fbar h.quotRoof ρ
  let μ_Δ := YoungTower.measure ν R
  let μ_M := towerModeledMeasure T (R := R) ν
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_ν
  have : IsProbabilityMeasure νbar := h.gibbsMarkov.isProbabilityMeasure_inv
  have : IsProbabilityMeasure μ_Δ := h.isProbabilityMeasure_towerMeasure
  have : IsProbabilityMeasure μ_M := h.isProbabilityMeasure_towerModeledMeasure
  let Ψ_Δ : YoungTower R → ℝ := fun p ↦
    -u_sb p.baseProj + g (πbar p.baseProj) + birkhoffSum T φ p.level (p.baseProj : M)
  have hΨ_m : Measurable Ψ_Δ :=
    ((hu_m.neg.comp YoungTower.measurable_baseProj).add
      (hg_m.comp (h.measurable_πbar.comp YoungTower.measurable_baseProj))).add
      (measurable_comp_nat_index_tc YoungTower.measurable_level
        (g := fun n (p : YoungTower R) ↦ birkhoffSum T φ n (p.baseProj : M)) fun n ↦ by
          unfold birkhoffSum
          exact Finset.measurable_sum _ fun i _ ↦
            hφ_m.comp ((h.measurable_T.iterate i).comp
              (measurable_subtype_coe.comp YoungTower.measurable_baseProj)))
  have hae_S_q : ∀ᵐ y ∂νbar, y ∈ S := ae_iff.mpr
    (measure_compl_goodRoofSet_eq_zero h.gibbsMarkov.measurePreserving_inv
      h.measurable_quotRoof h.integrable_quotRoof hρ0 hρ1)
  have hmp_π : MeasurePreserving πbar ν νbar := ⟨h.measurable_πbar, h.map_πbar_ν⟩
  have hae_Δ : ∀ᵐ p ∂μ_Δ, πbar p.baseProj ∈ S ∧
      Φbar (πbar p.baseProj) + g (πbar p.baseProj) - g (fbar (πbar p.baseProj)) = 0 :=
    ae_tower_of_ae_base h.measurable_R
      (hmp_π.quasiMeasurePreserving.ae (hae_S_q.and hgk_zero))
  have hΨ_cob : φ ∘ towerProj T (R := R) =ᵐ[μ_Δ] fun p ↦ Ψ_Δ (h.towerMap p) - Ψ_Δ p := by
    filter_upwards [hae_Δ] with p ⟨hpS, hgk_p⟩
    rw [Function.comp_apply, towerMap_def]
    by_cases hlt : p.level + 1 < R p.baseProj
    · rw [YoungTower.map_of_lt f h.one_le_R hlt]
      dsimp only [Ψ_Δ]
      simp only [birkhoffSum_succ, Pi.add_apply, Function.comp_apply, towerProj_def]
      ring
    · have heq_R : R p.baseProj = p.level + 1 := by have := p.level_lt; omega
      rw [YoungTower.map_of_not_lt f h.one_le_R hlt]
      dsimp only [Ψ_Δ]
      simp only [YoungTower.baseProj_baseIncl, YoungTower.level_baseIncl, birkhoffSum_zero,
        Pi.zero_apply, add_zero]
      have hbs_R : birkhoffSum T φ (R p.baseProj) (p.baseProj : M) =
          birkhoffSum T φ p.level (p.baseProj : M) + φ (towerProj T p) := by
        rw [heq_R, birkhoffSum_succ, Pi.add_apply, Function.comp_apply, towerProj_def]
      rw [hcohom p.baseProj hpS] at hbs_R
      rw [h.semiconj_πbar p.baseProj]
      linarith [hbs_R, hgk_p]
  have hlin_exp : ∀ z : ℝ, 0 ≤ z → z ≤ α⁻¹ * Real.exp (α * z) := fun z _ ↦ by
    have h1 : α * z ≤ Real.exp (α * z) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (α * z))
    exact (le_inv_mul_iff₀ hα0).mpr h1
  set C_Ψ : ℝ := C_u * α⁻¹ + C_g + B_φ * α⁻¹
  have hΨ_L2 : MemLp Ψ_Δ 2 μ_Δ := by
    rw [memLp_two_iff_integrable_sq hΨ_m.aestronglyMeasurable]
    have hpt_Ψ : ∀ p : YoungTower R, πbar p.baseProj ∈ S →
        Ψ_Δ p ^ 2 ≤ C_Ψ ^ 2 * Real.exp (2 * α * V (πbar p.baseProj)) := fun p hpS ↦ by
      set y := πbar p.baseProj
      have hVy_nn : 0 ≤ V y := roofEnvelope_nonneg _ _ _ _
      have hR_le_V : (p.level : ℝ) ≤ V y := by
        have h1 : (p.level : ℝ) ≤ (h.quotRoof y : ℝ) := by
          rw [h.quotRoof_apply]; exact_mod_cast p.level_lt.le
        refine h1.trans ?_
        dsimp only [V]
        rw [roofEnvelope_eq_add_mul hρ0 hpS]
        exact le_add_of_nonneg_right (mul_nonneg hρ0.le (roofEnvelope_nonneg _ _ _ _))
      have hb_bs : |birkhoffSum T φ p.level (p.baseProj : M)| ≤
          (B_φ * α⁻¹) * Real.exp (α * V y) := by
        calc |birkhoffSum T φ p.level (p.baseProj : M)|
          _ ≤ ∑ i ∈ Finset.range p.level, |φ (T^[i] (p.baseProj : M))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range p.level, B_φ := Finset.sum_le_sum fun _ _ ↦ hφ_bdd _
          _ = B_φ * (p.level : ℝ) := by simp [mul_comm]
          _ ≤ B_φ * (α⁻¹ * Real.exp (α * V y)) :=
              mul_le_mul_of_nonneg_left (hR_le_V.trans (hlin_exp (V y) hVy_nn)) hBφ
          _ = (B_φ * α⁻¹) * Real.exp (α * V y) := by ring
      have hb_u : |u_sb p.baseProj| ≤ (C_u * α⁻¹) * Real.exp (α * V y) :=
        (hu_bdd p.baseProj).trans
          ((mul_le_mul_of_nonneg_left (hlin_exp (V y) hVy_nn) hCu).trans_eq (by ring))
      have hb_all : |Ψ_Δ p| ≤ C_Ψ * Real.exp (α * V y) := by
        dsimp only [Ψ_Δ]
        calc |-u_sb p.baseProj + g y + birkhoffSum T φ p.level (p.baseProj : M)|
          _ ≤ |-u_sb p.baseProj| + |g y| + |birkhoffSum T φ p.level (p.baseProj : M)| := by
              linarith [abs_add_le (-u_sb p.baseProj + g y)
                (birkhoffSum T φ p.level (p.baseProj : M)), abs_add_le (-u_sb p.baseProj) (g y)]
          _ = |u_sb p.baseProj| + |g y| + |birkhoffSum T φ p.level (p.baseProj : M)| := by
              rw [abs_neg]
          _ ≤ (C_u * α⁻¹) * Real.exp (α * V y) + C_g * Real.exp (α * V y) +
                (B_φ * α⁻¹) * Real.exp (α * V y) :=
              add_le_add (add_le_add hb_u (hg_bdd y)) hb_bs
          _ = C_Ψ * Real.exp (α * V y) := by dsimp only [C_Ψ]; ring
      have hsq : |Ψ_Δ p| ^ 2 ≤ (C_Ψ * Real.exp (α * V y)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb_all 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring)
    have hexp2_Δ : Integrable (fun p : YoungTower R ↦
        Real.exp (2 * α * V (πbar p.baseProj))) μ_Δ := by
      have hg_q_m : Measurable (fun q : YoungTower h.quotRoof ↦
          Real.exp (2 * α * V q.baseProj)) :=
        Real.measurable_exp.comp
          (((measurable_roofEnvelope h.gibbsMarkov.measurable_f h.measurable_quotRoof ρ).comp
            YoungTower.measurable_baseProj).const_mul (2 * α))
      have hg_q_int : Integrable (fun q : YoungTower h.quotRoof ↦
          Real.exp (2 * α * V q.baseProj)) (YoungTower.measure νbar h.quotRoof) := by
        refine ⟨hg_q_m.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          YoungTower.measure_def, lintegral_smul_measure, smul_eq_mul,
          lintegral_rawMeasure_comp_baseProj (μX := νbar) h.measurable_quotRoof
            (g := fun y : Q ↦ ENNReal.ofReal (Real.exp (2 * α * V y)))
            (ENNReal.measurable_ofReal.comp
              (Real.measurable_exp.comp
                ((measurable_roofEnvelope h.gibbsMarkov.measurable_f
                  h.measurable_quotRoof ρ).const_mul (2 * α))))]
        have hlin_3w : ∫⁻ y : Q,
            (h.quotRoof y : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * α * V y)) ∂νbar < ⊤ := by
          have hmaj : ∀ᵐ y ∂νbar,
              (h.quotRoof y : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * α * V y)) ≤
                ENNReal.ofReal (α⁻¹ * Real.exp (3 * α * V y)) :=
            hae_S_q.mono fun y hyS ↦ by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hRV : (h.quotRoof y : ℝ) ≤ V y := by
                dsimp only [V]
                rw [roofEnvelope_eq_add_mul hρ0 hyS]
                exact le_add_of_nonneg_right (mul_nonneg hρ0.le (roofEnvelope_nonneg _ _ _ _))
              calc (h.quotRoof y : ℝ) * Real.exp (2 * α * V y)
                _ ≤ (α⁻¹ * Real.exp (α * V y)) * Real.exp (2 * α * V y) :=
                    mul_le_mul_of_nonneg_right
                      (hRV.trans (hlin_exp (V y) (roofEnvelope_nonneg _ _ _ _)))
                      (Real.exp_pos _).le
                _ = α⁻¹ * Real.exp (3 * α * V y) := by
                    rw [mul_assoc, ← Real.exp_add]
                    congr 2; ring
          refine lt_of_le_of_lt (lintegral_mono_ae hmaj) ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hInt_3w.const_mul α⁻¹)
            (ae_of_all _ fun _ ↦ by positivity)]
          exact ENNReal.ofReal_lt_top
        have hR_pos : 0 < ∫ y : Q, (h.quotRoof y : ℝ) ∂νbar :=
          lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y : Q, (1 : ℝ) ∂νbar).trans_le
            (integral_mono (integrable_const 1) h.integrable_quotRoof
              fun y ↦ by exact_mod_cast h.one_le_quotRoof y)
        rw [lintegral_roof_eq_ofReal_excur h.integrable_quotRoof]
        exact ENNReal.mul_lt_top
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hR_pos)) hlin_3w
      exact h.measurePreserving_quotTowerProj.integrable_comp_of_integrable hg_q_int
    refine Integrable.mono' (hexp2_Δ.const_mul (C_Ψ ^ 2))
      (hΨ_m.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_Δ] with p ⟨hpS, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_Ψ p hpS
  have hφ_L2 : MemLp φ 2 μ_M :=
    MemLp.of_bound hφ_m.aestronglyMeasurable B_φ
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hφ_bdd z)
  let w_Δ : Lp ℝ 2 μ_Δ := hΨ_L2.toLp Ψ_Δ
  let U_Δ : Lp ℝ 2 μ_Δ →L[ℝ] Lp ℝ 2 μ_Δ :=
    (Lp.compMeasurePreservingₗᵢ ℝ h.towerMap h.measurePreserving_towerMap).toContinuousLinearMap
  have hU_iter_ae : ∀ n : ℕ, ((U_Δ ^ n) w_Δ : YoungTower R → ℝ) =ᵐ[μ_Δ]
      fun p ↦ Ψ_Δ (h.towerMap^[n] p) := by
    intro n; induction n with
    | zero =>
      rw [pow_zero]
      exact hΨ_L2.coeFn_toLp
    | succ n ih =>
      rw [pow_succ', clm_mul_apply]
      have h1 : (U_Δ ((U_Δ ^ n) w_Δ) : YoungTower R → ℝ) =ᵐ[μ_Δ]
          fun p ↦ ((U_Δ ^ n) w_Δ : YoungTower R → ℝ) (h.towerMap p) :=
        Lp.coeFn_compMeasurePreserving ((U_Δ ^ n) w_Δ) h.measurePreserving_towerMap
      have h2 := h.measurePreserving_towerMap.quasiMeasurePreserving.ae ih
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, hp2, Function.iterate_succ_apply]
  have hBS_Δ_ae : ∀ n : ℕ,
      birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) n =ᵐ[μ_Δ]
        fun p ↦ Ψ_Δ (h.towerMap^[n] p) - Ψ_Δ p := by
    intro n; induction n with
    | zero => exact ae_of_all _ fun p ↦ by simp [birkhoffSum_zero]
    | succ n ih =>
      have hstep := (h.measurePreserving_towerMap.iterate n).quasiMeasurePreserving.ae hΨ_cob
      filter_upwards [ih, hstep] with p hp1 hp2
      rw [birkhoffSum_succ, Pi.add_apply, Function.comp_apply, hp1, hp2,
        Function.iterate_succ_apply']
      ring
  have hBS_M_L2 : ∀ n : ℕ, MemLp (birkhoffSum T φ n) 2 μ_M := by
    intro n; induction n with
    | zero =>
      rw [birkhoffSum_zero]
      exact MemLp.zero
    | succ n ih =>
      rw [birkhoffSum_succ]
      exact ih.add (hφ_L2.comp_measurePreserving (h.measurePreserving_modeled_T.iterate n))
  have hU_norm_le : ∀ n : ℕ, ‖(U_Δ ^ n) w_Δ‖ ≤ ‖w_Δ‖ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', clm_mul_apply]
      change ‖Lp.compMeasurePreserving h.towerMap h.measurePreserving_towerMap
        ((U_Δ ^ n) w_Δ)‖ ≤ ‖w_Δ‖
      rw [Lp.norm_compMeasurePreserving]
      exact ih
  refine exists_integrable_coboundary_of_bdd_eLpNorm_two h.measurePreserving_modeled_T hφ_L2
    (show 0 ≤ 2 * ‖w_Δ‖ by positivity) fun n ↦ ?_
  let g_M : Lp ℝ 2 μ_M := (hBS_M_L2 n).toLp (birkhoffSum T φ n)
  let g_Δ : Lp ℝ 2 μ_Δ := Lp.compMeasurePreserving (towerProj T) h.measurePreserving_towerProj g_M
  have hg_eq : g_Δ = (U_Δ ^ n) w_Δ - w_Δ := by
    rw [← sub_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
    have h1 : (g_Δ : YoungTower R → ℝ) =ᵐ[μ_Δ] birkhoffSum T φ n ∘ towerProj T (R := R) :=
      (Lp.coeFn_compMeasurePreserving g_M h.measurePreserving_towerProj).trans
        (h.measurePreserving_towerProj.quasiMeasurePreserving.ae (hBS_M_L2 n).coeFn_toLp)
    have h2 : ((U_Δ ^ n) w_Δ - w_Δ : Lp ℝ 2 μ_Δ) =ᵐ[μ_Δ]
        fun p ↦ Ψ_Δ (h.towerMap^[n] p) - Ψ_Δ p := by
      filter_upwards [Lp.coeFn_sub ((U_Δ ^ n) w_Δ) w_Δ, hU_iter_ae n, hΨ_L2.coeFn_toLp]
        with p hp_sub hp_un hp_w
      rw [hp_sub, Pi.sub_apply, hp_un, hp_w]
    filter_upwards [Lp.coeFn_sub g_Δ ((U_Δ ^ n) w_Δ - w_Δ), h1, hBS_Δ_ae n, h2]
      with p hp_sub hp1 hp_bs hp2
    have hproj_eq : (birkhoffSum T φ n ∘ towerProj T (R := R)) p =
        birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) n p := by
      simpa only [Function.comp_apply, Function.iterate_zero_apply] using
        (h.birkhoffSum_towerProj_eq φ n 0 p).symm
    rw [Pi.zero_apply, hp_sub, Pi.sub_apply, hp1, hproj_eq, hp_bs, hp2, sub_self]
  have hnorm_gM : ‖g_M‖ ≤ 2 * ‖w_Δ‖ := by
    rw [← Lp.norm_compMeasurePreserving g_M h.measurePreserving_towerProj]
    change ‖g_Δ‖ ≤ 2 * ‖w_Δ‖
    rw [hg_eq]
    calc ‖(U_Δ ^ n) w_Δ - w_Δ‖ ≤ ‖(U_Δ ^ n) w_Δ‖ + ‖w_Δ‖ := norm_sub_le _ _
      _ ≤ ‖w_Δ‖ + ‖w_Δ‖ := add_le_add (hU_norm_le n) le_rfl
      _ = 2 * ‖w_Δ‖ := (two_mul _).symm
  rw [← ENNReal.ofReal_toReal (hBS_M_L2 n).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal ((Lp.norm_toLp (birkhoffSum T φ n) (hBS_M_L2 n)).symm ▸ hnorm_gM)

end IsHyperbolicYoungTower

end TowerCoboundaryLift

end Dynamics

end
