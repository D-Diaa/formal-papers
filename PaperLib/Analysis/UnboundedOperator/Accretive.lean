/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.PartialOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Theory of Nonlinear Accretive and $m$-Accretive Operators

Main structural theorems for partially defined nonlinear accretive and $m$-accretive operators on
real normed, Banach, and inner product spaces:

1. **Resolvent Injectivity & Parameter Propagation**: injectivity of $S_\lambda = \mathrm{id} +
   \lambda T$, propagation of accretivity from $(0, \lambda_0]$ to $(0, \infty)$, and Minty–Browder
   propagation of surjectivity from a single $\lambda_0 > 0$ to all $\lambda > 0$ on Banach spaces.
2. **Closedness & Inclusion Uniqueness**: closedness of $m$-accretive operators, the
   maximal-restriction uniqueness lemma ($T_1 \subseteq T_2$ with $\mathrm{id} + \lambda T_1$
   surjective and $\mathrm{id} + \lambda T_2$ injective implies $T_1 = T_2$), sequential closedness
   and graph closure, and preservation of accretivity under closure.
3. **Directional Norm Bracket & Hilbert Specialization**: existence of the directional derivative
   $[u, z] = \lim_{\lambda \to 0^+} \lambda^{-1}(\|u + \lambda z\| - \|u\|)$, equivalence
   `[u - v, T u - T v] ≥ 0 ↔ IsAccretive T`, equivalence with Hilbert-space monotonicity, and
   self-adjointness of symmetric $m$-accretive linear operators.
4. **Witnesses**: concrete positive and negative witnesses on `ℝ` and `ℓ²(ℕ)`.

## Main declarations

- `Analysis.IsAccretive.shifted_injective`, `Analysis.isAccretive_of_Ioc`,
  `Analysis.isMAccretive_of_exists_surjective`, `Analysis.IsMAccretive.isClosedOperator`
- `Analysis.eq_of_le_of_surjective_of_injective`,
  `Analysis.eq_of_le_of_isMAccretive_of_isAccretive`
- `Analysis.IsAccretive.closure`, `Analysis.normBracket`,
  `Analysis.isAccretive_iff_normBracket_nonneg`
- `Analysis.isAccretive_iff_real_inner_nonneg`, `Analysis.IsMAccretive.isSelfAdjoint_of_isSymmetric`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

/-! ### 1. Injectivity, Small-Parameter Propagation, and Minty–Browder Theorem -/

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An accretive operator has $\mathrm{id} + \lambda T$ injective on `T.domain` for all `λ > 0`. -/
theorem IsAccretive.shifted_injective {T : PartialOperator E E} (hT : IsAccretive T)
    {lam : ℝ} (hlam : 0 < lam) :
    T.IsShiftedInjective lam := by
  intro u hu v hv heq
  have hle : ‖u - v‖ ≤ 0 := by
    simpa [heq] using hT hlam hu hv
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- A priori resolvent contraction estimate for accretive operators. -/
theorem IsAccretive.norm_sub_le_of_shifted_eq {T : PartialOperator E E} (hT : IsAccretive T)
    {lam : ℝ} (hlam : 0 < lam) {u v : E} (hu : u ∈ T.domain) (hv : v ∈ T.domain)
    {y₁ y₂ : E} (h₁ : u + lam • T.apply u hu = y₁) (h₂ : v + lam • T.apply v hv = y₂) :
    ‖u - v‖ ≤ ‖y₁ - y₂‖ := by
  have hle := hT hlam hu hv
  simpa [h₁, h₂] using hle

/-- If the accretivity inequality holds for all $\mu \in (0, \lambda_0]$ with some fixed
$\lambda_0 > 0$, then `T` is accretive for all $\lambda > 0$. -/
theorem isAccretive_of_Ioc {T : PartialOperator E E} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h : ∀ ⦃mu : ℝ⦄, 0 < mu → mu ≤ lam₀ →
      ∀ ⦃u⦄ (hu : u ∈ T.domain) ⦃v⦄ (hv : v ∈ T.domain),
        ‖u - v‖ ≤ ‖(u + mu • T.apply u hu) - (v + mu • T.apply v hv)‖) :
    IsAccretive T := by
  intro lam hlam u hu v hv
  set mu : ℝ := min lam lam₀
  have hmu_pos : 0 < mu := lt_min hlam hlam₀
  have hmu_le : mu ≤ lam₀ := min_le_right lam lam₀
  have hmu_le_lam : mu ≤ lam := min_le_left lam lam₀
  set t : ℝ := mu / lam
  have ht_pos : 0 < t := div_pos hmu_pos hlam
  have ht_le : t ≤ 1 := (div_le_one hlam).mpr hmu_le_lam
  set x : E := u - v
  set z : E := T.apply u hu - T.apply v hv
  have hconv : x + mu • z = (1 - t) • x + t • (x + lam • z) := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    calc x + mu • z = x + (t * lam) • z := by simp [t, div_mul_cancel₀ _ hlam_ne]
      _ = (1 - t) • x + t • (x + lam • z) := by
        rw [smul_add, sub_smul, one_smul, smul_smul]
        abel
  have hdiff1 : (u + mu • T.apply u hu) - (v + mu • T.apply v hv) = x + mu • z := by
    simp only [x, z, smul_sub]
    abel
  have hdiff2 : (u + lam • T.apply u hu) - (v + lam • T.apply v hv) = x + lam • z := by
    simp only [x, z, smul_sub]
    abel
  have h1 : ‖x‖ ≤ ‖x + mu • z‖ := by simpa [x, hdiff1] using h hmu_pos hmu_le hu hv
  have h2 : ‖x + mu • z‖ ≤ (1 - t) * ‖x‖ + t * ‖x + lam • z‖ := by
    rw [hconv]
    calc ‖(1 - t) • x + t • (x + lam • z)‖
        ≤ ‖(1 - t) • x‖ + ‖t • (x + lam • z)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖x + lam • z‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr ht_le), norm_smul_of_nonneg ht_pos.le]
  have h3 : t * ‖x‖ ≤ t * ‖x + lam • z‖ := by linarith
  have h4 : ‖x‖ ≤ ‖x + lam • z‖ := (mul_le_mul_iff_right₀ ht_pos).mp h3
  simpa [x, hdiff2] using h4

private lemma shifted_surjective_of_gt_half [CompleteSpace E] {T : PartialOperator E E}
    (hT : IsAccretive T) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hsurj : T.IsShiftedSurjective lam₀)
    {lam : ℝ} (hgt : lam₀ / 2 < lam) :
    T.IsShiftedSurjective lam := by
  have hlam : 0 < lam := by linarith
  choose J hJdom hJeq using hsurj
  set k : ℝ := |1 - lam₀ / lam|
  have hk_lt : k < 1 := by
    rw [abs_lt]
    have h1 : lam₀ / lam < 2 := (div_lt_iff₀ hlam).mpr (by linarith)
    have h0 : 0 < lam₀ / lam := div_pos hlam₀ hlam
    constructor <;> linarith
  intro y
  let kNN : ℝ≥0 := ⟨|1 - lam₀ / lam|, abs_nonneg _⟩
  let F : E → E := fun w ↦ J ((lam₀ / lam) • y + (1 - lam₀ / lam) • w)
  have hF_lip : LipschitzWith kNN F := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    set z₁ := (lam₀ / lam) • y + (1 - lam₀ / lam) • w₁
    set z₂ := (lam₀ / lam) • y + (1 - lam₀ / lam) • w₂
    calc ‖J z₁ - J z₂‖
        ≤ ‖z₁ - z₂‖ := hT.norm_sub_le_of_shifted_eq hlam₀ (hJdom z₁) (hJdom z₂) (hJeq z₁) (hJeq z₂)
      _ = ‖(1 - lam₀ / lam) • (w₁ - w₂)‖ := by
        have hz : z₁ - z₂ = (1 - lam₀ / lam) • (w₁ - w₂) := by
          simp only [z₁, z₂, smul_sub]
          abel
        rw [hz]
      _ = (kNN : ℝ) * ‖w₁ - w₂‖ := by rw [norm_smul, Real.norm_eq_abs]; rfl
  have hcontract : ContractingWith kNN F := ⟨hk_lt, hF_lip⟩
  set u := hcontract.fixedPoint F
  have hu_fix : F u = u := hcontract.fixedPoint_isFixedPt
  set z := (lam₀ / lam) • y + (1 - lam₀ / lam) • u
  have hu_eq : J z = u := hu_fix
  have hu_dom : u ∈ T.domain := hu_eq ▸ hJdom z
  refine ⟨u, hu_dom, ?_⟩
  have hS : u + lam₀ • T.apply u hu_dom = z := by
    have h := hJeq z
    simp only [hu_eq] at h
    exact h
  have hT_eq : lam₀ • T.apply u hu_dom = (lam₀ / lam) • (y - u) := by
    have h1 : lam₀ • T.apply u hu_dom = z - u := eq_sub_of_add_eq' hS
    rw [h1]
    simp only [z, sub_smul, one_smul, smul_sub]
    abel
  have hT_single : T.apply u hu_dom = (1 / lam) • (y - u) := by
    have h := congrArg (fun v : E ↦ lam₀⁻¹ • v) hT_eq
    have hcoeff : lam₀⁻¹ * (lam₀ / lam) = 1 / lam := by field_simp [hlam₀.ne', hlam.ne']
    rw [smul_smul, inv_mul_cancel₀ hlam₀.ne', one_smul, smul_smul, hcoeff] at h
    exact h
  rw [hT_single, smul_smul, mul_one_div, div_self hlam.ne', one_smul]
  abel

/-- **Minty–Browder parameter propagation**: on a real Banach space, an accretive operator is
$m$-accretive as soon as $\mathrm{id} + \lambda_0 T$ is surjective for a single $\lambda_0 > 0$. -/
theorem isMAccretive_of_exists_surjective [CompleteSpace E] {T : PartialOperator E E}
    (hT : IsAccretive T) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hsurj : T.IsShiftedSurjective lam₀) :
    IsMAccretive T := by
  refine ⟨hT, fun lam hlam ↦ ?_⟩
  have hstep : ∀ n : ℕ, T.IsShiftedSurjective ((2 / 3 : ℝ) ^ n * lam₀) := by
    intro n
    induction n with
    | zero => simpa using hsurj
    | succ n ih =>
      have hn_pos : 0 < (2 / 3 : ℝ) ^ n * lam₀ := by positivity
      refine shifted_surjective_of_gt_half hT hn_pos ih ?_
      rw [pow_succ']
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hlam hlam₀) (by norm_num : (2 / 3 : ℝ) < 1)
  have hlt : (2 / 3 : ℝ) ^ n * lam₀ / 2 < lam := by
    have h1 : (2 / 3 : ℝ) ^ n * lam₀ < lam := (lt_div_iff₀ hlam₀).mp hn
    linarith
  exact shifted_surjective_of_gt_half hT (by positivity) (hstep n) hlt

/-- Every $m$-accretive operator has closed graph in $E \times E$. -/
theorem IsMAccretive.isClosedOperator {T : PartialOperator E E} (hT : IsMAccretive T) :
    IsClosedOperator T := by
  rw [isClosedOperator_iff, ← isSeqClosed_iff_isClosed]
  intro p q hp_mem hp_tendsto
  have hu_dom : ∀ n, (p n).1 ∈ T.domain := fun n ↦ (hp_mem n).1
  have hu_eq : ∀ n, T.apply (p n).1 (hu_dom n) = (p n).2 := fun n ↦ (hp_mem n).2
  have h1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_tendsto
  have h2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp hp_tendsto
  obtain ⟨w, hw_dom, hw_eq⟩ := hT.2 zero_lt_one (q.1 + (1 : ℝ) • q.2)
  have hconv : Tendsto (fun n ↦ (p n).1) atTop (𝓝 w) := by
    rw [Metric.tendsto_atTop] at h1 h2 ⊢
    intro eps heps
    obtain ⟨N₁, hN₁⟩ := h1 (eps / 2) (half_pos heps)
    obtain ⟨N₂, hN₂⟩ := h2 (eps / 2) (half_pos heps)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := hT.1.norm_sub_le_of_shifted_eq zero_lt_one (hu_dom n) hw_dom rfl hw_eq
    rw [hu_eq n] at hle
    have hdiff : ((p n).1 + (1 : ℝ) • (p n).2) - (q.1 + (1 : ℝ) • q.2) =
        ((p n).1 - q.1) + ((p n).2 - q.2) := by
      simp only [one_smul]
      abel
    rw [hdiff] at hle
    have hn1 : dist (p n).1 q.1 < eps / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn2 : dist (p n).2 q.2 < eps / 2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [dist_eq_norm] at hn1 hn2
    calc ‖(p n).1 - w‖
        ≤ ‖((p n).1 - q.1) + ((p n).2 - q.2)‖ := hle
      _ ≤ ‖(p n).1 - q.1‖ + ‖(p n).2 - q.2‖ := norm_add_le _ _
      _ < eps / 2 + eps / 2 := add_lt_add hn1 hn2
      _ = eps := add_halves eps
  have hqw : q.1 = w := tendsto_nhds_unique h1 hconv
  have hq_dom : q.1 ∈ T.domain := hqw ▸ hw_dom
  refine ⟨hq_dom, ?_⟩
  have hS : q.1 + T.apply q.1 hq_dom = q.1 + q.2 := by
    rcases hqw with rfl
    simpa only [one_smul] using hw_eq
  exact add_left_cancel hS

/-- **Maximal-restriction inclusion principle**: if $T_1 \le T_2$, $\mathrm{id} + \lambda T_1$ is
surjective onto $E$, and $\mathrm{id} + \lambda T_2$ is injective on $\mathrm{dom}(T_2)$ for some
$\lambda > 0$, then $T_1 = T_2$. -/
theorem eq_of_le_of_surjective_of_injective {T₁ T₂ : PartialOperator E E} (hle : T₁ ≤ T₂)
    {lam : ℝ} (hsurj : T₁.IsShiftedSurjective lam) (hinj : T₂.IsShiftedInjective lam) :
    T₁ = T₂ := by
  have hsub : T₂.domain ⊆ T₁.domain := by
    intro u hu₂
    obtain ⟨v, hv₁, hv_eq⟩ := hsurj (u + lam • T₂.apply u hu₂)
    have hv₂ : v ∈ T₂.domain := hle.1 hv₁
    have h_eq : v + lam • T₂.apply v hv₂ = u + lam • T₂.apply u hu₂ := by
      rw [hle.2 v hv₁]
      exact hv_eq
    have huv : v = u := hinj hv₂ hu₂ h_eq
    exact huv ▸ hv₁
  exact le_antisymm hle ⟨hsub, fun x hx ↦ (hle.2 x (hsub hx)).symm⟩

/-- In particular, if $T_1 \le T_2$ with $T_1$ $m$-accretive and $T_2$ accretive,
then $T_1 = T_2$. -/
theorem eq_of_le_of_isMAccretive_of_isAccretive {T₁ T₂ : PartialOperator E E} (hle : T₁ ≤ T₂)
    (hT₁ : IsMAccretive T₁) (hT₂ : IsAccretive T₂) :
    T₁ = T₂ :=
  eq_of_le_of_surjective_of_injective hle (hT₁.2 zero_lt_one) (hT₂.shifted_injective zero_lt_one)

end Banach

/-! ### 2. Sequential Closedness, Closability, and Closure of Accretive Operators -/

section ClosureTop

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [FirstCountableTopology E] [FirstCountableTopology F]

/-- Sequential characterization of graph closedness in first-countable topological spaces. -/
theorem isClosedOperator_iff_seq (T : PartialOperator E F) :
    IsClosedOperator T ↔
      ∀ (u : ℕ → E) (hu : ∀ n, u n ∈ T.domain) (x : E) (y : F),
        Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ T.apply (u n) (hu n)) atTop (𝓝 y) →
        ∃ hx : x ∈ T.domain, T.apply x hx = y := by
  rw [isClosedOperator_iff, ← isSeqClosed_iff_isClosed]
  constructor
  · intro h u hu x y hux huy
    have hlim : Tendsto (fun n ↦ (u n, T.apply (u n) (hu n))) atTop (𝓝 (x, y)) := by
      rw [nhds_prod_eq]
      exact hux.prodMk huy
    exact h (fun n ↦ T.apply_mem_graph (hu n)) hlim
  · intro h p q hp hpq
    exact h (fun n ↦ (p n).1) (fun n ↦ (hp n).1) q.1 q.2
      (continuous_fst.continuousAt.tendsto.comp hpq)
      ((continuous_snd.continuousAt.tendsto.comp hpq).congr fun n ↦ (hp n).2.symm)

/-- Sequential characterization of membership in `(T.closure).domain`. -/
theorem mem_closure_domain_iff_seq (T : PartialOperator E F) (x : E) :
    x ∈ T.closure.domain ↔
      ∃ (u : ℕ → E) (hu : ∀ n, u n ∈ T.domain) (y : F),
        Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦ T.apply (u n) (hu n)) atTop (𝓝 y) := by
  rw [PartialOperator.closure_domain]
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_closure_iff_seq_limit] at hy
    obtain ⟨p, hp_mem, hp_lim⟩ := hy
    refine ⟨fun n ↦ (p n).1, fun n ↦ (hp_mem n).1, y,
      continuous_fst.continuousAt.tendsto.comp hp_lim, ?_⟩
    exact (continuous_snd.continuousAt.tendsto.comp hp_lim).congr fun n ↦ (hp_mem n).2.symm
  · rintro ⟨u, hu, y, hux, huy⟩
    refine ⟨y, mem_closure_iff_seq_limit.mpr ?_⟩
    have hlim : Tendsto (fun n ↦ (u n, T.apply (u n) (hu n))) atTop (𝓝 (x, y)) := by
      rw [nhds_prod_eq]
      exact hux.prodMk huy
    exact ⟨fun n ↦ (u n, T.apply (u n) (hu n)), fun n ↦ T.apply_mem_graph (hu n), hlim⟩

/-- Sequential characterization of `T.closure.apply x hx = y` for a closable operator `T`. -/
theorem closure_apply_eq_iff_seq {T : PartialOperator E F} (hT : IsClosableOperator T)
    (x : E) (hx : x ∈ T.closure.domain) (y : F) :
    T.closure.apply x hx = y ↔
      ∃ (u : ℕ → E) (hu : ∀ n, u n ∈ T.domain),
        Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦ T.apply (u n) (hu n)) atTop (𝓝 y) := by
  constructor
  · rintro rfl
    have hmem := T.closure_apply_mem_closure hx
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨p, hp_mem, hp_lim⟩ := hmem
    refine ⟨fun n ↦ (p n).1, fun n ↦ (hp_mem n).1,
      continuous_fst.continuousAt.tendsto.comp hp_lim, ?_⟩
    exact (continuous_snd.continuousAt.tendsto.comp hp_lim).congr fun n ↦ (hp_mem n).2.symm
  · rintro ⟨u, hu, hux, huy⟩
    have hmem : (x, y) ∈ _root_.closure T.graph := by
      rw [mem_closure_iff_seq_limit]
      have hlim : Tendsto (fun n ↦ (u n, T.apply (u n) (hu n))) atTop (𝓝 (x, y)) := by
        rw [nhds_prod_eq]
        exact hux.prodMk huy
      exact ⟨fun n ↦ (u n, T.apply (u n) (hu n)), fun n ↦ T.apply_mem_graph (hu n), hlim⟩
    exact T.closure_apply_eq hT hx hmem

end ClosureTop

section ClosureGeneral

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- If `T ≤ S` and `S` is closed, then `T` is closable. -/
theorem IsClosableOperator.of_le_isClosedOperator {T S : PartialOperator E F} (hle : T ≤ S)
    (hS : IsClosedOperator S) :
    IsClosableOperator T := by
  intro x y₁ y₂ hy₁ hy₂
  have hsub : _root_.closure T.graph ⊆ S.graph :=
    hS.closure_subset_iff.mpr (PartialOperator.graph_mono hle)
  obtain ⟨_, h1⟩ := hsub hy₁
  obtain ⟨_, h2⟩ := hsub hy₂
  exact h1.symm.trans h2

/-- If `T ≤ S` and `S` is closed, then `T.closure ≤ S`. -/
theorem PartialOperator.closure_le_of_le_isClosedOperator {T S : PartialOperator E F} (hle : T ≤ S)
    (hS : IsClosedOperator S) :
    T.closure ≤ S := by
  have hsub : _root_.closure T.graph ⊆ S.graph :=
    hS.closure_subset_iff.mpr (PartialOperator.graph_mono hle)
  refine ⟨fun x hx ↦ (hsub (T.closure_apply_mem_closure hx)).1, fun x hx ↦ ?_⟩
  obtain ⟨_, heq⟩ := hsub (T.closure_apply_mem_closure hx)
  exact heq

end ClosureGeneral

section ClosureAccretive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closure of a closable accretive operator is accretive. -/
theorem IsAccretive.closure {T : PartialOperator E E} (hT : IsAccretive T)
    (hclos : IsClosableOperator T) :
    IsAccretive T.closure := by
  intro lam hlam u hu v hv
  obtain ⟨uₙ, huₙ, hux, huy⟩ := (closure_apply_eq_iff_seq hclos u hu (T.closure.apply u hu)).mp rfl
  obtain ⟨vₙ, hvₙ, hvx, hvy⟩ := (closure_apply_eq_iff_seq hclos v hv (T.closure.apply v hv)).mp rfl
  have hle : ∀ n : ℕ, ‖uₙ n - vₙ n‖ ≤
      ‖(uₙ n + lam • T.apply (uₙ n) (huₙ n)) - (vₙ n + lam • T.apply (vₙ n) (hvₙ n))‖ :=
    fun n ↦ hT hlam (huₙ n) (hvₙ n)
  have hlim1 : Tendsto (fun n ↦ ‖uₙ n - vₙ n‖) atTop (𝓝 ‖u - v‖) :=
    (hux.sub hvx).norm
  have hlim2 : Tendsto (fun n ↦
      ‖(uₙ n + lam • T.apply (uₙ n) (huₙ n)) - (vₙ n + lam • T.apply (vₙ n) (hvₙ n))‖)
      atTop (𝓝 ‖(u + lam • T.closure.apply u hu) - (v + lam • T.closure.apply v hv)‖) :=
    ((hux.add (huy.const_smul lam)).sub (hvx.add (hvy.const_smul lam))).norm
  exact le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hle)

/-- Every densely defined accretive linear operator on a real normed space is closable
(Lumer–Phillips closability lemma). -/
theorem isClosableOperator_of_isAccretive_dense {A : E →ₗ.[ℝ] E}
    (hA : IsAccretive (toPartialOperator A)) (hdense : Dense (A.domain : Set E)) :
    IsClosableOperator (toPartialOperator A) := by
  intro x y₁ y₂ hy₁ hy₂
  rw [mem_closure_iff_seq_limit] at hy₁ hy₂
  obtain ⟨p₁, hp₁_mem, hp₁_lim⟩ := hy₁
  obtain ⟨p₂, hp₂_mem, hp₂_lim⟩ := hy₂
  have h1x : Tendsto (fun n ↦ (p₁ n).1) atTop (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp hp₁_lim
  have h1y : Tendsto (fun n ↦ (p₁ n).2) atTop (𝓝 y₁) :=
    continuous_snd.continuousAt.tendsto.comp hp₁_lim
  have h2x : Tendsto (fun n ↦ (p₂ n).1) atTop (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp hp₂_lim
  have h2y : Tendsto (fun n ↦ (p₂ n).2) atTop (𝓝 y₂) :=
    continuous_snd.continuousAt.tendsto.comp hp₂_lim
  set u : ℕ → E := fun n ↦ (p₁ n).1 - (p₂ n).1
  have hu_dom : ∀ n, u n ∈ A.domain := fun n ↦
    A.domain.sub_mem (hp₁_mem n).1 (hp₂_mem n).1
  have hu_lim : Tendsto u atTop (𝓝 (0 : E)) := by
    simpa [u] using h1x.sub h2x
  have hAu_lim : Tendsto (fun n ↦ A ⟨u n, hu_dom n⟩) atTop (𝓝 (y₁ - y₂)) := by
    have heq : (fun n ↦ A ⟨u n, hu_dom n⟩) = fun n ↦ (p₁ n).2 - (p₂ n).2 := by
      ext n
      have h1 : A ⟨(p₁ n).1, (hp₁_mem n).1⟩ = (p₁ n).2 := (hp₁_mem n).2
      have h2 : A ⟨(p₂ n).1, (hp₂_mem n).1⟩ = (p₂ n).2 := (hp₂_mem n).2
      have hsub : A ⟨u n, hu_dom n⟩ =
          A ⟨(p₁ n).1, (hp₁_mem n).1⟩ - A ⟨(p₂ n).1, (hp₂_mem n).1⟩ :=
        A.map_sub ⟨(p₁ n).1, (hp₁_mem n).1⟩ ⟨(p₂ n).1, (hp₂_mem n).1⟩
      rw [hsub, h1, h2]
    rw [heq]
    exact h1y.sub h2y
  set y : E := y₁ - y₂
  have hnorm_le : ∀ v : E, ∀ hv : v ∈ A.domain, ‖v‖ ≤ ‖v + y‖ := by
    intro v hv
    have ht_le : ∀ t : ℝ, 0 < t → ‖v‖ ≤ ‖(v + y) + t • A ⟨v, hv⟩‖ := by
      intro t ht
      have hdom_n : ∀ n, u n + t • v ∈ A.domain := fun n ↦
        A.domain.add_mem (hu_dom n) (A.domain.smul_mem t hv)
      have hacc_n : ∀ n, ‖u n + t • v‖ ≤
          ‖(u n + t • v) + t • (toPartialOperator A).apply (u n + t • v) (hdom_n n)‖ := by
        intro n
        have h := hA ht (hdom_n n) A.domain.zero_mem
        have h0 : (toPartialOperator A).apply (0 : E) A.domain.zero_mem = 0 := A.map_zero
        simpa [h0, smul_zero, sub_zero] using h
      have hlim_lhs : Tendsto (fun n ↦ ‖u n + t • v‖) atTop (𝓝 ‖t • v‖) := by
        simpa using (hu_lim.add tendsto_const_nhds).norm
      have hlim_rhs : Tendsto (fun n ↦
          ‖(u n + t • v) + t • (toPartialOperator A).apply (u n + t • v) (hdom_n n)‖)
          atTop (𝓝 ‖t • ((v + y) + t • A ⟨v, hv⟩)‖) := by
        have hconv :=
          (((hu_lim.add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t • v) atTop _)).add
            (hAu_lim.const_smul t)).add
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (t * t) • A ⟨v, hv⟩) atTop _)).norm
        have htarget : (0 : E) + t • v + t • y + (t * t) • A ⟨v, hv⟩ =
            t • ((v + y) + t • A ⟨v, hv⟩) := by
          rw [zero_add, smul_add, smul_add, smul_smul]
        rw [htarget] at hconv
        refine hconv.congr fun n ↦ ?_
        have hadd : (toPartialOperator A).apply (u n + t • v) (hdom_n n) =
            A ⟨u n, hu_dom n⟩ + t • A ⟨v, hv⟩ := by
          change A (⟨u n, hu_dom n⟩ + t • ⟨v, hv⟩) = A ⟨u n, hu_dom n⟩ + t • A ⟨v, hv⟩
          rw [A.map_add, A.map_smul]
        rw [hadd, smul_add, smul_smul, add_assoc]
      have ht_norm : ‖t • v‖ ≤ ‖t • ((v + y) + t • A ⟨v, hv⟩)‖ :=
        le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hacc_n)
      rw [norm_smul_of_nonneg ht.le, norm_smul_of_nonneg ht.le] at ht_norm
      exact (mul_le_mul_iff_right₀ ht).mp ht_norm
    have hseq_t : Tendsto (fun k : ℕ ↦ ‖(v + y) + (((k : ℝ) + 1)⁻¹) • A ⟨v, hv⟩‖)
        atTop (𝓝 ‖v + y‖) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ ↦ (v + y) + (((k : ℝ) + 1)⁻¹) • A ⟨v, hv⟩)
          atTop (𝓝 (v + y)) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ v + y) atTop _).add
          (hinv.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ A ⟨v, hv⟩) atTop _))
      exact h1.norm
    exact ge_of_tendsto hseq_t (Eventually.of_forall fun k ↦ ht_le _ (by positivity))
  have hy_mem : -y ∈ _root_.closure (A.domain : Set E) := hdense (-y)
  rw [mem_closure_iff_seq_limit] at hy_mem
  obtain ⟨v, hv_mem, hv_lim⟩ := hy_mem
  have hv_le : ∀ k : ℕ, ‖v k‖ ≤ ‖v k - (-y)‖ := fun k ↦ by
    simpa [sub_eq_add_neg] using hnorm_le (v k) (hv_mem k)
  have h1 : Tendsto (fun k : ℕ ↦ ‖v k‖) atTop (𝓝 ‖-y‖) := hv_lim.norm
  have h2 : Tendsto (fun k : ℕ ↦ ‖v k - (-y)‖) atTop (𝓝 ‖(-y) - (-y)‖) :=
    (hv_lim.sub tendsto_const_nhds).norm
  have hny : ‖-y‖ ≤ 0 := by
    simpa using le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall hv_le)
  rw [norm_neg, norm_le_zero_iff] at hny
  exact sub_eq_zero.mp hny

end ClosureAccretive

/-! ### 3. Directional Norm Bracket and Hilbert-Space Monotonicity -/

section Bracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference quotient `(‖u + λ • z‖ - ‖u‖) / λ` defining the directional norm bracket. -/
noncomputable def normBracketQuot (u z : E) (lam : ℝ) : ℝ :=
  (‖u + lam • z‖ - ‖u‖) / lam

/-- Monotonicity of `normBracketQuot u z` on `(0, ∞)`. -/
theorem normBracketQuot_mono (u z : E) {mu lam : ℝ} (hmu : 0 < mu) (hle : mu ≤ lam) :
    normBracketQuot u z mu ≤ normBracketQuot u z lam := by
  have hlam : 0 < lam := lt_of_lt_of_le hmu hle
  set t : ℝ := mu / lam
  have ht_pos : 0 < t := div_pos hmu hlam
  have ht_le : t ≤ 1 := (div_le_one hlam).mpr hle
  have hconv : u + mu • z = (1 - t) • u + t • (u + lam • z) := by
    calc u + mu • z = u + (t * lam) • z := by simp [t, div_mul_cancel₀ _ hlam.ne']
      _ = (1 - t) • u + t • (u + lam • z) := by
        rw [smul_add, sub_smul, one_smul, smul_smul]
        abel
  have hnorm : ‖u + mu • z‖ ≤ (1 - t) * ‖u‖ + t * ‖u + lam • z‖ := by
    rw [hconv]
    calc ‖(1 - t) • u + t • (u + lam • z)‖
        ≤ ‖(1 - t) • u‖ + ‖t • (u + lam • z)‖ := norm_add_le _ _
      _ = (1 - t) * ‖u‖ + t * ‖u + lam • z‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr ht_le), norm_smul_of_nonneg ht_pos.le]
  have hsub : ‖u + mu • z‖ - ‖u‖ ≤ t * (‖u + lam • z‖ - ‖u‖) := by linarith
  rw [normBracketQuot, normBracketQuot, div_le_div_iff₀ hmu hlam]
  have hmul : (‖u + mu • z‖ - ‖u‖) * lam ≤ (t * (‖u + lam • z‖ - ‖u‖)) * lam :=
    mul_le_mul_of_nonneg_right hsub hlam.le
  have hcalc : (t * (‖u + lam • z‖ - ‖u‖)) * lam = (‖u + lam • z‖ - ‖u‖) * mu := by
    simp only [t]
    field_simp [hlam.ne']
  linarith

/-- Lower bound `-‖z‖ ≤ normBracketQuot u z lam` for `lam > 0`. -/
theorem neg_norm_le_normBracketQuot (u z : E) {lam : ℝ} (hlam : 0 < lam) :
    -‖z‖ ≤ normBracketQuot u z lam := by
  rw [normBracketQuot, le_div_iff₀ hlam]
  have h1 : ‖u‖ - ‖lam • z‖ ≤ ‖u + lam • z‖ := by
    have h := norm_sub_norm_le u (-(lam • z))
    simpa [sub_neg_eq_add, norm_neg] using h
  rw [norm_smul_of_nonneg hlam.le] at h1
  linarith

/-- The right-hand directional derivative of the norm at `u` in the direction `z`:
`[u, z] = lim_{λ → 0⁺} λ⁻¹ (‖u + λ • z‖ - ‖u‖)`. -/
noncomputable def normBracket (u z : E) : ℝ :=
  sInf (normBracketQuot u z '' Ioi 0)

/-- The directional norm bracket `[u, z]` is the limit as `λ → 0⁺` of `(‖u + λ • z‖ - ‖u‖) / λ`. -/
theorem tendsto_normBracketQuot (u z : E) :
    Tendsto (normBracketQuot u z) (𝓝[>] 0) (𝓝 (normBracket u z)) := by
  have hbdd : BddBelow (normBracketQuot u z '' Ioi 0) :=
    ⟨-‖z‖, by rintro _ ⟨lam, hlam, rfl⟩; exact neg_norm_le_normBracketQuot u z hlam⟩
  have hne : (normBracketQuot u z '' Ioi 0).Nonempty := ⟨normBracketQuot u z 1, 1, zero_lt_one, rfl⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro eps heps
  obtain ⟨y, ⟨lam₀, hlam₀, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ heps)
  change normBracketQuot u z lam₀ < normBracket u z + eps at hy_lt
  refine ⟨lam₀, hlam₀, fun lam hlam_mem hdist ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam_mem
  have hlam_le : lam ≤ lam₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hdist
    exact hdist.le
  have hle1 : normBracket u z ≤ normBracketQuot u z lam :=
    csInf_le hbdd ⟨lam, hlam_pos, rfl⟩
  have hle2 : normBracketQuot u z lam ≤ normBracketQuot u z lam₀ :=
    normBracketQuot_mono u z hlam_pos hlam_le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- `[u, z] ≥ 0` if and only if `‖u‖ ≤ ‖u + λ • z‖` for all `λ > 0`. -/
theorem normBracket_nonneg_iff (u z : E) :
    0 ≤ normBracket u z ↔ ∀ ⦃lam : ℝ⦄, 0 < lam → ‖u‖ ≤ ‖u + lam • z‖ := by
  have hbdd : BddBelow (normBracketQuot u z '' Ioi 0) :=
    ⟨-‖z‖, by rintro _ ⟨lam, hlam, rfl⟩; exact neg_norm_le_normBracketQuot u z hlam⟩
  have hne : (normBracketQuot u z '' Ioi 0).Nonempty := ⟨normBracketQuot u z 1, 1, zero_lt_one, rfl⟩
  rw [normBracket, le_csInf_iff hbdd hne]
  constructor
  · intro h lam hlam
    have hq := h (normBracketQuot u z lam) ⟨lam, hlam, rfl⟩
    rw [normBracketQuot, le_div_iff₀ hlam, zero_mul, sub_nonneg] at hq
    exact hq
  · rintro h _ ⟨lam, hlam, rfl⟩
    rw [normBracketQuot, le_div_iff₀ hlam, zero_mul, sub_nonneg]
    exact h hlam

/-- An operator `T` is accretive if and only if `[u - v, T u - T v] ≥ 0` for all
`u, v ∈ T.domain`. -/
theorem isAccretive_iff_normBracket_nonneg (T : PartialOperator E E) :
    IsAccretive T ↔
      ∀ ⦃u⦄ (hu : u ∈ T.domain) ⦃v⦄ (hv : v ∈ T.domain),
        0 ≤ normBracket (u - v) (T.apply u hu - T.apply v hv) := by
  constructor
  · intro hT u hu v hv
    rw [normBracket_nonneg_iff]
    intro lam hlam
    have hle := hT hlam hu hv
    have hdiff : (u + lam • T.apply u hu) - (v + lam • T.apply v hv) =
        (u - v) + lam • (T.apply u hu - T.apply v hv) := by
      simp only [smul_sub]
      abel
    simpa [hdiff] using hle
  · intro hT lam hlam u hu v hv
    have hb := (normBracket_nonneg_iff (u - v) (T.apply u hu - T.apply v hv)).mp (hT hu hv) hlam
    have hdiff : (u + lam • T.apply u hu) - (v + lam • T.apply v hv) =
        (u - v) + lam • (T.apply u hu - T.apply v hv) := by
      simp only [smul_sub]
      abel
    simpa [hdiff] using hb

end Bracket

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a real inner product space, `T` is accretive if and only if `T` is monotone:
`⟪T u - T v, u - v⟫_ℝ ≥ 0` for all `u, v ∈ T.domain`. -/
theorem isAccretive_iff_real_inner_nonneg (T : PartialOperator H H) :
    IsAccretive T ↔
      ∀ ⦃u⦄ (hu : u ∈ T.domain) ⦃v⦄ (hv : v ∈ T.domain),
        0 ≤ ⟪T.apply u hu - T.apply v hv, u - v⟫_ℝ := by
  constructor
  · intro hT u hu v hv
    set x : H := u - v
    set z : H := T.apply u hu - T.apply v hv
    have hlam_ineq : ∀ lam : ℝ, 0 < lam → 0 ≤ 2 * ⟪z, x⟫_ℝ + lam * ‖z‖ ^ 2 := by
      intro lam hlam
      have hsq : ‖x‖ ^ 2 ≤ ‖x + lam • z‖ ^ 2 := by
        have h1 : ‖x‖ ≤ ‖x + lam • z‖ := by
          have h := hT hlam hu hv
          have hdiff : (u + lam • T.apply u hu) - (v + lam • T.apply v hv) = x + lam • z := by
            simp only [x, z, smul_sub]
            abel
          simpa [x, hdiff] using h
        exact sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (x + lam • z)]) h1
      have hcomm : ⟪x, z⟫_ℝ = ⟪z, x⟫_ℝ := real_inner_comm z x
      rw [norm_add_sq_real, real_inner_smul_right, hcomm, norm_smul_of_nonneg hlam.le,
        mul_pow] at hsq
      have h3 : 0 ≤ lam * (2 * ⟪z, x⟫_ℝ + lam * ‖z‖ ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_right h3 hlam
    by_contra hneg
    push Not at hneg
    rcases eq_or_ne ‖z‖ 0 with hz0 | hzne
    · have h0 := hlam_ineq 1 zero_lt_one
      rw [hz0, sq, mul_zero, mul_zero, add_zero] at h0
      linarith
    · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_iff.mpr hzne
      set lam := -⟪z, x⟫_ℝ / ‖z‖ ^ 2
      have hlam_pos : 0 < lam := div_pos (neg_pos.mpr hneg) hz_pos
      have h0 := hlam_ineq lam hlam_pos
      have hcalc : 2 * ⟪z, x⟫_ℝ + lam * ‖z‖ ^ 2 = ⟪z, x⟫_ℝ := by
        simp only [lam, div_mul_cancel₀ _ hz_pos.ne']
        ring
      rw [hcalc] at h0
      linarith
  · intro hT lam hlam u hu v hv
    set x : H := u - v
    set z : H := T.apply u hu - T.apply v hv
    have hdiff : (u + lam • T.apply u hu) - (v + lam • T.apply v hv) = x + lam • z := by
      simp only [x, z, smul_sub]
      abel
    rw [hdiff]
    have hsq : ‖x‖ ^ 2 ≤ ‖x + lam • z‖ ^ 2 := by
      have hcomm : ⟪x, z⟫_ℝ = ⟪z, x⟫_ℝ := real_inner_comm z x
      have hinner : 0 ≤ ⟪z, x⟫_ℝ := hT hu hv
      rw [norm_add_sq_real, real_inner_smul_right, hcomm]
      have h1 : 0 ≤ 2 * (lam * ⟪z, x⟫_ℝ) := mul_nonneg (by positivity) (mul_nonneg hlam.le hinner)
      have h2 : 0 ≤ ‖lam • z‖ ^ 2 := sq_nonneg _
      linarith
    exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2

/-- Every symmetric $m$-accretive linear operator on a real Hilbert space is densely defined and
self-adjoint. -/
theorem IsMAccretive.isSelfAdjoint_of_isSymmetric [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hsym : A.IsFormalAdjoint A) (hmacc : IsMAccretive (toPartialOperator A)) :
    IsSelfAdjoint A := by
  have hacc_inner := (isAccretive_iff_real_inner_nonneg (toPartialOperator A)).mp hmacc.1
  have hdense : Dense (A.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
    rw [Submodule.eq_top_iff']
    intro y
    rw [Submodule.mem_orthogonal']
    intro w hw
    obtain ⟨u, hu, hu_eq⟩ := hmacc.2 zero_lt_one w
    have hu_orth : ⟪u, w⟫_ℝ = 0 := hw u hu
    have hnonneg : 0 ≤ ⟪A ⟨u, hu⟩, u⟫_ℝ := by
      have h := hacc_inner hu A.domain.zero_mem
      have h0 : A ⟨0, A.domain.zero_mem⟩ = 0 := A.map_zero
      change 0 ≤ ⟪A ⟨u, hu⟩ - A ⟨0, A.domain.zero_mem⟩, u - 0⟫_ℝ at h
      simpa [h0] using h
    have happ_u : (toPartialOperator A).apply u hu = A ⟨u, hu⟩ := rfl
    have hnorm_sq : ‖u‖ ^ 2 + ⟪A ⟨u, hu⟩, u⟫_ℝ = 0 := by
      calc ‖u‖ ^ 2 + ⟪A ⟨u, hu⟩, u⟫_ℝ
          = ⟪u, u⟫_ℝ + ⟪u, A ⟨u, hu⟩⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq, real_inner_comm (A ⟨u, hu⟩) u]
        _ = ⟪u, u + (1 : ℝ) • (toPartialOperator A).apply u hu⟫_ℝ := by
            rw [one_smul, happ_u, inner_add_right]
        _ = ⟪u, w⟫_ℝ := by rw [hu_eq]
        _ = 0 := hu_orth
    have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u‖]))
    have hw0 : w = 0 := by
      rw [happ_u] at hu_eq
      subst hu0
      have h0 : A ⟨0, hu⟩ = 0 := A.map_zero
      simpa [h0] using hu_eq.symm
    simp [hw0]
  have hle : A ≤ A.adjoint := hsym.le_adjoint hdense
  rw [LinearPMap.isSelfAdjoint_def]
  refine LinearPMap.ext (le_antisymm ?_ hle.1) ?_
  · intro w hw
    obtain ⟨u, hu, hu_eq⟩ := hmacc.2 zero_lt_one (w + A.adjoint ⟨w, hw⟩)
    have huw : u = w := by
      obtain ⟨v, hv, hv_eq⟩ := hmacc.2 zero_lt_one (u - w)
      have happ_u : (toPartialOperator A).apply u hu = A ⟨u, hu⟩ := rfl
      have happ_v : (toPartialOperator A).apply v hv = A ⟨v, hv⟩ := rfl
      have hadj : ⟪A.adjoint ⟨w, hw⟩, v⟫_ℝ = ⟪w, A ⟨v, hv⟩⟫_ℝ :=
        LinearPMap.adjoint_isFormalAdjoint hdense ⟨w, hw⟩ ⟨v, hv⟩
      have h1 : ⟪u, v + (1 : ℝ) • (toPartialOperator A).apply v hv⟫_ℝ =
          ⟪w, v + (1 : ℝ) • (toPartialOperator A).apply v hv⟫_ℝ := by
        calc ⟪u, v + (1 : ℝ) • (toPartialOperator A).apply v hv⟫_ℝ
            = ⟪u, v⟫_ℝ + ⟪u, A ⟨v, hv⟩⟫_ℝ := by
              rw [one_smul, happ_v, inner_add_right]
          _ = ⟪u, v⟫_ℝ + ⟪A ⟨u, hu⟩, v⟫_ℝ := by
              rw [hsym ⟨u, hu⟩ ⟨v, hv⟩]
          _ = ⟪u + (1 : ℝ) • (toPartialOperator A).apply u hu, v⟫_ℝ := by
              rw [one_smul, happ_u, inner_add_left]
          _ = ⟪w + A.adjoint ⟨w, hw⟩, v⟫_ℝ := by rw [hu_eq]
          _ = ⟪w, v⟫_ℝ + ⟪A.adjoint ⟨w, hw⟩, v⟫_ℝ := by rw [inner_add_left]
          _ = ⟪w, v⟫_ℝ + ⟪w, A ⟨v, hv⟩⟫_ℝ := by rw [hadj]
          _ = ⟪w, v + (1 : ℝ) • (toPartialOperator A).apply v hv⟫_ℝ := by
              rw [one_smul, happ_v, inner_add_right]
      have h2 : ⟪u - w, u - w⟫_ℝ = 0 := by
        calc ⟪u - w, u - w⟫_ℝ
            = ⟪u, u - w⟫_ℝ - ⟪w, u - w⟫_ℝ := inner_sub_left u w (u - w)
          _ = ⟪u, v + (1 : ℝ) • (toPartialOperator A).apply v hv⟫_ℝ -
                ⟪w, v + (1 : ℝ) • (toPartialOperator A).apply v hv⟫_ℝ := by rw [hv_eq]
          _ = 0 := sub_eq_zero.mpr h1
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)
    exact (huw ▸ hu : w ∈ A.domain)
  · intro x hf hg
    exact (hle.2 (x := ⟨x, hg⟩) (y := ⟨x, hf⟩) rfl).symm

end Hilbert

section DissipativeBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A partial linear operator `A : E →ₗ.[ℝ] E` is dissipative in the sense of `TauCeti.Semigroups`
if and only if `-A` is accretive. -/
theorem isAccretive_neg_iff_isDissipative (A : E →ₗ.[ℝ] E) :
    IsAccretive (toPartialOperator (-A)) ↔ TauCeti.Semigroups.IsDissipative A := by
  rw [isAccretive_iff, TauCeti.Semigroups.isDissipative_iff]
  constructor
  · intro h lam hlam x
    have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    have hle := h hinv x.2 (-A).domain.zero_mem
    have hle' : ‖(x : E)‖ ≤ ‖(x : E) + -(lam⁻¹ • A x)‖ := by
      have h0 : (-A) ⟨0, (-A).domain.zero_mem⟩ = 0 := (-A).map_zero
      have hneg : (-A) ⟨(x : E), x.2⟩ = -A x := rfl
      simpa [toPartialOperator_apply, h0, hneg, smul_neg] using hle
    have hscale : lam * ‖(x : E)‖ ≤ lam * ‖(x : E) + -(lam⁻¹ • A x)‖ :=
      mul_le_mul_of_nonneg_left hle' hlam.le
    have hid : lam • ((x : E) + -(lam⁻¹ • A x)) = lam • (x : E) - A x := by
      rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, sub_eq_add_neg]
    nth_rw 2 [← norm_smul_of_nonneg hlam.le] at hscale
    rw [hid] at hscale
    exact hscale
  · intro h lam hlam u hu v hv
    have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    have hle : lam⁻¹ * ‖u - v‖ ≤ ‖lam⁻¹ • (u - v) - A ⟨u - v, A.domain.sub_mem hu hv⟩‖ :=
      h lam⁻¹ hinv ⟨u - v, A.domain.sub_mem hu hv⟩
    have hscale :
        lam * (lam⁻¹ * ‖u - v‖) ≤
          lam * ‖lam⁻¹ • (u - v) - A ⟨u - v, A.domain.sub_mem hu hv⟩‖ :=
      mul_le_mul_of_nonneg_left hle hlam.le
    rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, ← norm_smul_of_nonneg hlam.le] at hscale
    have hid : lam • (lam⁻¹ • (u - v) - A ⟨u - v, A.domain.sub_mem hu hv⟩) =
        (u + lam • (toPartialOperator (-A)).apply u hu) -
          (v + lam • (toPartialOperator (-A)).apply v hv) := by
      have hsub : A ⟨u - v, A.domain.sub_mem hu hv⟩ = A ⟨u, hu⟩ - A ⟨v, hv⟩ :=
        A.map_sub ⟨u, hu⟩ ⟨v, hv⟩
      have hnu : (toPartialOperator (-A)).apply u hu = -A ⟨u, hu⟩ := rfl
      have hnv : (toPartialOperator (-A)).apply v hv = -A ⟨v, hv⟩ := rfl
      rw [hsub, hnu, hnv, smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      module
    rw [hid] at hscale
    exact hscale

/-- On a real Banach space, `-A` is $m$-accretive if and only if `A` is $m$-dissipative in the
sense of `TauCeti.Semigroups`. -/
theorem isMAccretive_neg_iff_isMDissipative [CompleteSpace E] (A : E →ₗ.[ℝ] E) :
    IsMAccretive (toPartialOperator (-A)) ↔ TauCeti.Semigroups.IsMDissipative A := by
  rw [isMAccretive_iff, TauCeti.Semigroups.isMDissipative_iff, isAccretive_neg_iff_isDissipative]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    obtain ⟨x, hx, hx_eq⟩ := h zero_lt_one y
    refine ⟨⟨x, hx⟩, ?_⟩
    have hnx : (toPartialOperator (-A)).apply x hx = -A ⟨x, hx⟩ := rfl
    rw [hnx, one_smul, ← sub_eq_add_neg] at hx_eq
    simpa [one_smul] using hx_eq
  · rintro ⟨lam₀, hlam₀, hsurj⟩
    intro lam hlam y
    have hmacc : IsMAccretive (toPartialOperator (-A)) := by
      refine isMAccretive_of_exists_surjective ?_ (inv_pos.mpr hlam₀) fun z ↦ ?_
      · rwa [isAccretive_neg_iff_isDissipative]
      · obtain ⟨x, hx_eq⟩ := hsurj (lam₀ • z)
        refine ⟨x.1, x.2, ?_⟩
        have h1 := congrArg (fun w : E ↦ lam₀⁻¹ • w) hx_eq
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ hlam₀.ne', one_smul] at h1
        have hnx : (toPartialOperator (-A)).apply x.1 x.2 = -A x := rfl
        rw [hnx, smul_neg, ← sub_eq_add_neg]
        exact h1
    exact hmacc.2 hlam y

end DissipativeBridge

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The identity operator on `ℝ` as a total `PartialOperator ℝ ℝ`. -/
def idPartialOperator : PartialOperator ℝ ℝ where
  domain := univ
  toFun x := x.1

@[simp]
theorem idPartialOperator_domain : idPartialOperator.domain = univ := rfl

@[simp]
theorem idPartialOperator_apply (x : ℝ) (hx : x ∈ idPartialOperator.domain) :
    idPartialOperator.apply x hx = x := rfl

/-- `idPartialOperator` is $m$-accretive on `ℝ`. -/
theorem isMAccretive_idPartialOperator : IsMAccretive idPartialOperator := by
  refine ⟨fun lam hlam u _ v _ ↦ ?_, fun lam hlam y ↦ ?_⟩
  · simp only [idPartialOperator_apply, smul_eq_mul, Real.norm_eq_abs]
    have heq : u + lam * u - (v + lam * v) = (1 + lam) * (u - v) := by ring
    have habs : |1 + lam| = 1 + lam := abs_of_pos (by linarith)
    rw [heq, abs_mul, habs]
    calc |u - v| = 1 * |u - v| := (one_mul _).symm
      _ ≤ (1 + lam) * |u - v| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · refine ⟨y / (1 + lam), mem_univ _, ?_⟩
    have happ : idPartialOperator.apply (y / (1 + lam)) (mem_univ _) = y / (1 + lam) := rfl
    rw [happ, smul_eq_mul]
    have hne : (1 : ℝ) + lam ≠ 0 := by linarith
    field_simp [hne]

/-- The negative identity operator `-id` on `ℝ` is not accretive (negative witness). -/
theorem not_isAccretive_negIdPartialOperator :
    ¬ IsAccretive { domain := (univ : Set ℝ), toFun := fun x ↦ -x.1 } := by
  intro h
  have hle := h zero_lt_one (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ))
  simp only [PartialOperator.apply_mk, smul_eq_mul, one_mul, add_neg_cancel, neg_zero, add_zero,
    sub_zero, norm_one, norm_zero] at hle
  linarith

/-- Restricting `id` to finitely supported sequences `c₀₀(ℕ) ⊆ ℓ²(ℕ)` is accretive yet not
$m$-accretive because `(id + id)(c₀₀) = c₀₀ ≠ ℓ²(ℕ)`. -/
def finsuppIdPartialOperator :
    PartialOperator (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) where
  domain := {x | Set.Finite {n : ℕ | x n ≠ 0}}
  toFun x := x.1

@[simp]
theorem finsuppIdPartialOperator_apply (x : lp (fun _ : ℕ ↦ ℝ) 2)
    (hx : x ∈ finsuppIdPartialOperator.domain) :
    finsuppIdPartialOperator.apply x hx = x := rfl

/-- `finsuppIdPartialOperator` is accretive on `ℓ²(ℕ)` (positive witness on an infinite-dimensional
Hilbert space). -/
theorem isAccretive_finsuppIdPartialOperator : IsAccretive finsuppIdPartialOperator := by
  intro lam hlam u _ v _
  simp only [finsuppIdPartialOperator_apply]
  have heq : (u + lam • u) - (v + lam • v) = (1 + lam) • (u - v) := by
    rw [add_smul, one_smul, smul_sub]
    abel
  rw [heq, norm_smul_of_nonneg (by linarith)]
  calc ‖u - v‖ = 1 * ‖u - v‖ := (one_mul _).symm
    _ ≤ (1 + lam) * ‖u - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- `finsuppIdPartialOperator` is not $m$-accretive on `ℓ²(ℕ)` (negative witness on an
infinite-dimensional Hilbert space: `1 / (n + 1)` lies in `ℓ²(ℕ)` but not in `Rg(id + T)`). -/
theorem not_isMAccretive_finsuppIdPartialOperator :
    ¬ IsMAccretive finsuppIdPartialOperator := by
  intro ⟨_, hsurj⟩
  have hmem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at h
    refine h.congr fun n ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_inv]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg hpos]
    simp [Nat.cast_add, Nat.cast_one]
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, hmem⟩
  obtain ⟨u, hu, hu_eq⟩ := hsurj zero_lt_one y
  simp only [finsuppIdPartialOperator_apply, one_smul] at hu_eq
  have hinf : ¬ Set.Finite {n : ℕ | u n ≠ 0} := by
    have hsub : {n : ℕ | u n ≠ 0} = univ := by
      ext n
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      have hcoord : u n + u n = ((n : ℝ) + 1)⁻¹ := by
        have h := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f n) hu_eq
        simpa [y] using h
      intro hu0
      rw [hu0, add_zero] at hcoord
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    rw [hsub]
    exact Set.infinite_univ
  exact hinf hu

end Witnesses

end Analysis
