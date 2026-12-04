module

public import PaperLib.Combinatorics.CentralSet.PartialSemigroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ultrafilter Weak/WOT Limits and the IP van der Corput Lemma in Hilbert Spaces

This module develops ultrafilter weak limits (`PaperLib.Dynamics.weakIPLim`), weak operator
topology (WOT) ultrafilter limits (`PaperLib.Dynamics.wotIPLim`), self-adjointness of contractive
idempotent projections, ordered `Finset ℕ` chain extraction from idempotent ultrafilters in
`Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ)`, and the Hilbert-space IP van der Corput
lemma, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.weakIPLim`, `PaperLib.Dynamics.wotIPLim`: weak and WOT ultrafilter limits
  in complex Hilbert spaces.
- `PaperLib.Dynamics.nonemptyFinsetBiUnion`: union of a nonempty finite subcollection of nonempty
  finite sets bundled as `PartialSemigroup.NonemptyFinset β`.

## Main results

- `PaperLib.Dynamics.weakIPLim_inner`, `PaperLib.Dynamics.tendsto_inner_weakIPLim`,
  `PaperLib.Dynamics.norm_weakIPLim_le`, `PaperLib.Dynamics.weakIPLim_add`,
  `PaperLib.Dynamics.weakIPLim_smul`, `PaperLib.Dynamics.weakIPLim_continuousLinearMap`:
  algebraic, norm, and continuity properties of `weakIPLim`.
- `PaperLib.Dynamics.wotIPLim_apply`, `PaperLib.Dynamics.wotIPLim_inner`,
  `PaperLib.Dynamics.tendsto_inner_wotIPLim`, `PaperLib.Dynamics.norm_wotIPLim_le`,
  `PaperLib.Dynamics.wotIPLim_commute_clm`, `PaperLib.Dynamics.wotIPLim_commute`,
  `PaperLib.Dynamics.wotIPLim_adjoint`: WOT ultrafilter limit properties.
- `PaperLib.Dynamics.isSelfAdjoint_of_mul_self_of_norm_le_one`,
  `PaperLib.Dynamics.isStarProjection_of_mul_self_of_norm_le_one`,
  `PaperLib.Dynamics.tendsto_norm_sub_self_of_wotIPLim_eq`: self-adjointness of contractive
  idempotents and strong convergence at WOT fixed points.
- `PaperLib.Dynamics.exists_orderedFinset_chain_of_idempotent`,
  `PaperLib.Dynamics.weakIPLim_eq_zero_of_ipVanDerCorput`: ordered block extraction along
  idempotent ultrafilters and the Hilbert-space IP van der Corput lemma.

## References

* V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*, Ergodic
  Theory Dynam. Systems **16** (1996), no. 5, 963–974, doi:10.1017/S0143385700010142.
* N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification*, 2nd ed., De Gruyter,
  2012, ISBN 978-3-11-025623-9.

## Tags

ergodic theory, ultrafilter limit, weak operator topology, IP van der Corput, idempotent
-/

public section

open Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PaperLib.Dynamics

/-! ### 1. Weak Ultrafilter Limits in Complex Hilbert Spaces -/

section WeakIPLim

private lemma exists_tendsto_inner_of_bounded {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : Ultrafilter α) {u : α → H} {C : ℝ}
    (hbdd : ∀ a, ‖u a‖ ≤ C) (y : H) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) (C * ‖y‖),
      Filter.Tendsto (fun a ↦ ⟪u a, y⟫_ℂ) q (𝓝 z) := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) (C * ‖y‖)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (C * ‖y‖)
  have hmem : K ∈ (q.map (fun a ↦ ⟪u a, y⟫_ℂ) : Filter ℂ) := by
    change {a : α | ⟪u a, y⟫_ℂ ∈ K} ∈ q
    refine Filter.mem_of_superset Filter.univ_mem fun a _ ↦ ?_
    simp only [K, Metric.mem_closedBall, dist_zero_right]
    calc
      ‖⟪u a, y⟫_ℂ‖ ≤ ‖u a‖ * ‖y‖ := norm_inner_le_norm (u a) y
      _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (hbdd a) (norm_nonneg y)
  obtain ⟨z, hzK, hz⟩ := hK_compact.ultrafilter_le_nhds' (q.map (fun a ↦ ⟪u a, y⟫_ℂ)) hmem
  exact ⟨z, hzK, hz⟩

private lemma tendsto_limUnder_inner_of_bounded {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : Ultrafilter α) {u : α → H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C) (y : H) :
    Filter.Tendsto (fun a ↦ ⟪u a, y⟫_ℂ) q
      (𝓝 (Filter.limUnder (q : Filter α) (fun a ↦ ⟪u a, y⟫_ℂ))) := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨z, _, hz⟩ := exists_tendsto_inner_of_bounded q hC y
  exact tendsto_nhds_limUnder ⟨z, hz⟩

private lemma norm_limUnder_inner_le {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : Ultrafilter α) {u : α → H} {C : ℝ}
    (hbdd : ∀ a, ‖u a‖ ≤ C) (y : H) :
    ‖Filter.limUnder (q : Filter α) (fun a ↦ ⟪u a, y⟫_ℂ)‖ ≤ C * ‖y‖ := by
  obtain ⟨z, hzK, hz⟩ := exists_tendsto_inner_of_bounded q hbdd y
  rw [hz.limUnder_eq]
  simpa [Metric.mem_closedBall, dist_zero_right] using hzK

private noncomputable def weakIPLimLinear {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : Ultrafilter α) {u : α → H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C) : H →ₗ[ℂ] ℂ where
  toFun y := Filter.limUnder (q : Filter α) (fun a ↦ ⟪u a, y⟫_ℂ)
  map_add' y₁ y₂ := by
    have ht₁ := tendsto_limUnder_inner_of_bounded q hbdd y₁
    have ht₂ := tendsto_limUnder_inner_of_bounded q hbdd y₂
    have hadd : Filter.Tendsto (fun a ↦ ⟪u a, y₁ + y₂⟫_ℂ) q
        (𝓝 (Filter.limUnder (q : Filter α) (fun a ↦ ⟪u a, y₁⟫_ℂ) +
          Filter.limUnder (q : Filter α) (fun a ↦ ⟪u a, y₂⟫_ℂ))) := by
      simpa only [inner_add_right] using ht₁.add ht₂
    exact hadd.limUnder_eq
  map_smul' c y := by
    have ht := tendsto_limUnder_inner_of_bounded q hbdd y
    have hsmul : Filter.Tendsto (fun a ↦ ⟪u a, c • y⟫_ℂ) q
        (𝓝 (c * Filter.limUnder (q : Filter α) (fun a ↦ ⟪u a, y⟫_ℂ))) := by
      simpa only [inner_smul_right] using ht.const_mul c
    exact hsmul.limUnder_eq

private noncomputable def weakIPLimDual {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : Ultrafilter α) {u : α → H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C) : StrongDual ℂ H :=
  (weakIPLimLinear q hbdd).mkContinuous (Classical.choose hbdd)
    (norm_limUnder_inner_le q (Classical.choose_spec hbdd))

/-- Weak ultrafilter limit of a family `u : α → H` along `q : Ultrafilter α` in a complex Hilbert
space `H`, constructed via Fréchet--Riesz duality (`InnerProductSpace.toDual ℂ H`) when `u` is
norm-bounded and defaulting to `0` otherwise. -/
noncomputable def weakIPLim {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) (u : α → H) : H := by
  classical
  exact if hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C then
    (InnerProductSpace.toDual ℂ H).symm (weakIPLimDual q hbdd)
  else 0

/-- When `u : α → H` is not norm-bounded, `Dynamics.weakIPLim q u` defaults to `0`. -/
theorem weakIPLim_of_not_bounded {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : Ultrafilter α) {u : α → H}
    (hunbdd : ¬ ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C) : weakIPLim q u = 0 := by
  classical
  change (if hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C then
    (InnerProductSpace.toDual ℂ H).symm (weakIPLimDual q hbdd) else 0) = 0
  simp [hunbdd]

/-- Inner-product evaluation of `weakIPLim q u` for a norm-bounded family `u : α → H`. -/
theorem weakIPLim_inner {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {u : α → H} (hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C)
    (y : H) :
    ⟪weakIPLim q u, y⟫_ℂ = Filter.limUnder (q : Filter α) (fun a ↦ ⟪u a, y⟫_ℂ) := by
  classical
  have hdef : weakIPLim q u = (InnerProductSpace.toDual ℂ H).symm (weakIPLimDual q hbdd) := by
    change (if h : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C then
      (InnerProductSpace.toDual ℂ H).symm (weakIPLimDual q h) else 0) = _
    simp [hbdd]
  rw [hdef, InnerProductSpace.toDual_symm_apply]
  rfl

/-- `Ultrafilter.lim` formulation of `Dynamics.weakIPLim_inner`. -/
theorem weakIPLim_inner_eq_ultrafilterLim {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : Ultrafilter α) {u : α → H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C) (y : H) :
    ⟪weakIPLim q u, y⟫_ℂ = (q.map (fun a ↦ ⟪u a, y⟫_ℂ)).lim :=
  weakIPLim_inner q hbdd y

/-- Weak convergence of `u` along `q` to `weakIPLim q u` tested against every `y : H`. -/
theorem tendsto_inner_weakIPLim {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {u : α → H} (hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C)
    (y : H) :
    Filter.Tendsto (fun a ↦ ⟪u a, y⟫_ℂ) q (𝓝 ⟪weakIPLim q u, y⟫_ℂ) := by
  rw [weakIPLim_inner q hbdd y]
  exact tendsto_limUnder_inner_of_bounded q hbdd y

/-- Constant families converge to their value under `Dynamics.weakIPLim`. -/
@[simp]
theorem weakIPLim_const {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) (x : H) :
    weakIPLim q (fun _ ↦ x) = x := by
  refine ext_inner_right ℂ fun y ↦ ?_
  have hbdd : ∃ C : ℝ, ∀ _ : α, ‖x‖ ≤ C := ⟨‖x‖, fun _ ↦ le_rfl⟩
  rw [weakIPLim_inner q hbdd y]
  exact (tendsto_const_nhds (x := ⟪x, y⟫_ℂ)).limUnder_eq

/-- Norm bound `‖weakIPLim q u‖ ≤ C` when `‖u a‖ ≤ C` uniformly (`0 ≤ C`). -/
theorem norm_weakIPLim_le {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {u : α → H} {C : ℝ}
    (hbdd : ∀ a, ‖u a‖ ≤ C) (hC : 0 ≤ C) :
    ‖weakIPLim q u‖ ≤ C := by
  have hdual : ‖InnerProductSpace.toDual ℂ H (weakIPLim q u)‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, weakIPLim_inner q ⟨C, hbdd⟩ y]
    exact norm_limUnder_inner_le q hbdd y
  simpa only [LinearIsometryEquiv.norm_map] using hdual

/-- Additivity of `Dynamics.weakIPLim` for norm-bounded families. -/
theorem weakIPLim_add {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {u₁ u₂ : α → H}
    (hbdd₁ : ∃ C₁ : ℝ, ∀ a, ‖u₁ a‖ ≤ C₁) (hbdd₂ : ∃ C₂ : ℝ, ∀ a, ‖u₂ a‖ ≤ C₂) :
    weakIPLim q (fun a ↦ u₁ a + u₂ a) = weakIPLim q u₁ + weakIPLim q u₂ := by
  obtain ⟨C₁, hC₁⟩ := hbdd₁
  obtain ⟨C₂, hC₂⟩ := hbdd₂
  have hbdd_sum : ∃ C : ℝ, ∀ a, ‖u₁ a + u₂ a‖ ≤ C :=
    ⟨C₁ + C₂, fun a ↦ (norm_add_le (u₁ a) (u₂ a)).trans (add_le_add (hC₁ a) (hC₂ a))⟩
  refine ext_inner_right ℂ fun y ↦ ?_
  have ht := tendsto_inner_weakIPLim q hbdd_sum y
  have ht₁ := tendsto_inner_weakIPLim q ⟨C₁, hC₁⟩ y
  have ht₂ := tendsto_inner_weakIPLim q ⟨C₂, hC₂⟩ y
  have ht_sum : Filter.Tendsto (fun a ↦ ⟪u₁ a + u₂ a, y⟫_ℂ) q
      (𝓝 ⟪weakIPLim q u₁ + weakIPLim q u₂, y⟫_ℂ) := by
    simpa only [inner_add_left] using ht₁.add ht₂
  exact tendsto_nhds_unique ht ht_sum

/-- Scalar homogeneity of `Dynamics.weakIPLim` for arbitrary families `u : α → H`. -/
theorem weakIPLim_smul {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) (c : ℂ) (u : α → H) :
    weakIPLim q (fun a ↦ c • u a) = c • weakIPLim q u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    simpa only using weakIPLim_const q (0 : H)
  · by_cases hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C
    · obtain ⟨C, hC⟩ := hbdd
      have hbdd_smul : ∃ C' : ℝ, ∀ a, ‖c • u a‖ ≤ C' :=
        ⟨‖c‖ * C, fun a ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hC a) (norm_nonneg c)⟩
      refine ext_inner_right ℂ fun y ↦ ?_
      have ht := tendsto_inner_weakIPLim q hbdd_smul y
      have htu := tendsto_inner_weakIPLim q ⟨C, hC⟩ y
      have hts : Filter.Tendsto (fun a ↦ ⟪c • u a, y⟫_ℂ) q
          (𝓝 ⟪c • weakIPLim q u, y⟫_ℂ) := by
        simpa only [inner_smul_left] using htu.const_mul (conj c)
      exact tendsto_nhds_unique ht hts
    · have hunbdd_smul : ¬ ∃ C' : ℝ, ∀ a, ‖c • u a‖ ≤ C' := by
        rintro ⟨C', hC'⟩
        apply hbdd
        refine ⟨‖c‖⁻¹ * C', fun a ↦ ?_⟩
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        calc
          ‖u a‖ = ‖c‖⁻¹ * ‖c • u a‖ := by
            rw [norm_smul, inv_mul_cancel_left₀ hcpos.ne']
          _ ≤ ‖c‖⁻¹ * C' := mul_le_mul_of_nonneg_left (hC' a) (inv_nonneg.mpr hcpos.le)
      rw [weakIPLim_of_not_bounded q hbdd, weakIPLim_of_not_bounded q hunbdd_smul, smul_zero]

/-- Bounded linear operators commute with `Dynamics.weakIPLim` on bounded families. -/
theorem weakIPLim_continuousLinearMap {α H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (q : Ultrafilter α) {u : α → H₁}
    (hbdd : ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C) (A : H₁ →L[ℂ] H₂) :
    weakIPLim q (fun a ↦ A (u a)) = A (weakIPLim q u) := by
  obtain ⟨C, hC⟩ := hbdd
  have hbddA : ∃ C' : ℝ, ∀ a, ‖A (u a)‖ ≤ C' :=
    ⟨‖A‖ * C, fun a ↦ (A.le_opNorm (u a)).trans (mul_le_mul_of_nonneg_left (hC a) (norm_nonneg A))⟩
  refine ext_inner_right ℂ fun y ↦ ?_
  have htA := tendsto_inner_weakIPLim q hbddA y
  have ht_adj : Filter.Tendsto (fun a ↦ ⟪A (u a), y⟫_ℂ) q (𝓝 ⟪A (weakIPLim q u), y⟫_ℂ) := by
    simp only [← ContinuousLinearMap.adjoint_inner_right A]
    exact tendsto_inner_weakIPLim q ⟨C, hC⟩ ((ContinuousLinearMap.adjoint A) y)
  exact tendsto_nhds_unique htA ht_adj

end WeakIPLim

/-! ### 2. Weak Operator Topology (WOT) Ultrafilter Limits -/

section WOTIPLim

private noncomputable def wotIPLimLinear {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : Ultrafilter α) {V : α → H →L[ℂ] H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C) : H →ₗ[ℂ] H where
  toFun x := weakIPLim q (fun a ↦ V a x)
  map_add' x₁ x₂ := by
    obtain ⟨C, hC⟩ := hbdd
    have hb₁ : ∃ C₁ : ℝ, ∀ a, ‖V a x₁‖ ≤ C₁ :=
      ⟨C * ‖x₁‖, fun a ↦ ((V a).le_opNorm x₁).trans
        (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg x₁))⟩
    have hb₂ : ∃ C₂ : ℝ, ∀ a, ‖V a x₂‖ ≤ C₂ :=
      ⟨C * ‖x₂‖, fun a ↦ ((V a).le_opNorm x₂).trans
        (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg x₂))⟩
    simpa only [map_add] using weakIPLim_add q hb₁ hb₂
  map_smul' c x := by
    simpa only [map_smul, RingHom.id_apply] using weakIPLim_smul q c (fun a ↦ V a x)

private lemma norm_wotIPLimLinear_le {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : Ultrafilter α) {V : α → H →L[ℂ] H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C) (x : H) :
    ‖wotIPLimLinear q hbdd x‖ ≤ Classical.choose hbdd * ‖x‖ := by
  let C := Classical.choose hbdd
  have hC : ∀ a, ‖V a‖ ≤ C := Classical.choose_spec hbdd
  obtain ⟨a₀, _⟩ := Filter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ (q : Filter α))
  have hC0 : 0 ≤ C := (norm_nonneg (V a₀)).trans (hC a₀)
  refine norm_weakIPLim_le q (fun a ↦ ?_) (mul_nonneg hC0 (norm_nonneg x))
  exact ((V a).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg x))

/-- Weak operator topology (WOT) ultrafilter limit of a family `V : α → H →L[ℂ] H` along
`q : Ultrafilter α`, sending `x` to `weakIPLim q (fun a ↦ V a x)` when `V` is uniformly
operator-norm bounded and defaulting to `0` otherwise. -/
noncomputable def wotIPLim {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) (V : α → H →L[ℂ] H) : H →L[ℂ] H := by
  classical
  exact if hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C then
    (wotIPLimLinear q hbdd).mkContinuous (Classical.choose hbdd) (norm_wotIPLimLinear_le q hbdd)
  else 0

/-- `Dynamics.wotIPLim` vanishes when `V` is not uniformly norm-bounded. -/
theorem wotIPLim_of_not_bounded {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : Ultrafilter α) {V : α → H →L[ℂ] H}
    (hunbdd : ¬ ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C) : wotIPLim q V = 0 := by
  classical
  change (if hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C then
    (wotIPLimLinear q hbdd).mkContinuous (Classical.choose hbdd) (norm_wotIPLimLinear_le q hbdd)
  else 0) = 0
  simp [hunbdd]

/-- Pointwise evaluation of `Dynamics.wotIPLim` for a uniformly norm-bounded operator family. -/
theorem wotIPLim_apply {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {V : α → H →L[ℂ] H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C) (x : H) :
    wotIPLim q V x = weakIPLim q (fun a ↦ V a x) := by
  classical
  have hdef : wotIPLim q V =
      (wotIPLimLinear q hbdd).mkContinuous (Classical.choose hbdd)
        (norm_wotIPLimLinear_le q hbdd) := by
    change (if h : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C then
      (wotIPLimLinear q h).mkContinuous (Classical.choose h) (norm_wotIPLimLinear_le q h)
    else 0) = _
    simp [hbdd]
  rw [hdef]
  rfl

/-- Matrix-element evaluation of `Dynamics.wotIPLim`. -/
theorem wotIPLim_inner {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {V : α → H →L[ℂ] H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C) (x y : H) :
    ⟪wotIPLim q V x, y⟫_ℂ = Filter.limUnder (q : Filter α) (fun a ↦ ⟪V a x, y⟫_ℂ) := by
  obtain ⟨C, hC⟩ := hbdd
  have hx : ∃ C' : ℝ, ∀ a, ‖V a x‖ ≤ C' :=
    ⟨C * ‖x‖, fun a ↦ ((V a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg x))⟩
  rw [wotIPLim_apply q ⟨C, hC⟩ x, weakIPLim_inner q hx y]

/-- WOT convergence of `V a` along `q` to `wotIPLim q V`. -/
theorem tendsto_inner_wotIPLim {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {V : α → H →L[ℂ] H}
    (hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C) (x y : H) :
    Filter.Tendsto (fun a ↦ ⟪V a x, y⟫_ℂ) q (𝓝 ⟪wotIPLim q V x, y⟫_ℂ) := by
  obtain ⟨C, hC⟩ := hbdd
  have hx : ∃ C' : ℝ, ∀ a, ‖V a x‖ ≤ C' :=
    ⟨C * ‖x‖, fun a ↦ ((V a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg x))⟩
  rw [wotIPLim_apply q ⟨C, hC⟩ x]
  exact tendsto_inner_weakIPLim q hx y

/-- Operator-norm bound `‖wotIPLim q V‖ ≤ C` when `‖V a‖ ≤ C` uniformly (`0 ≤ C`). -/
theorem norm_wotIPLim_le {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) {V : α → H →L[ℂ] H} {C : ℝ}
    (hbdd : ∀ a, ‖V a‖ ≤ C) (hC : 0 ≤ C) :
    ‖wotIPLim q V‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rw [wotIPLim_apply q ⟨C, hbdd⟩ x]
  exact norm_weakIPLim_le q
    (fun a ↦ ((V a).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hbdd a) (norm_nonneg x)))
    (mul_nonneg hC (norm_nonneg x))

/-- Constant operator families evaluate to themselves under `Dynamics.wotIPLim`. -/
@[simp]
theorem wotIPLim_const {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) (A : H →L[ℂ] H) :
    wotIPLim q (fun _ ↦ A) = A := by
  ext x
  rw [wotIPLim_apply q ⟨‖A‖, fun _ ↦ le_rfl⟩ x, weakIPLim_const]

/-- Any bounded operator commuting pointwise with `V a` commutes with `wotIPLim q V`. -/
theorem wotIPLim_commute_clm {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) (A : H →L[ℂ] H) {V : α → H →L[ℂ] H}
    (hcomm : ∀ a, Commute A (V a)) :
    Commute A (wotIPLim q V) := by
  by_cases hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C
  · obtain ⟨C, hC⟩ := hbdd
    ext x
    have hx : ∃ C' : ℝ, ∀ a, ‖V a x‖ ≤ C' :=
      ⟨C * ‖x‖, fun a ↦ ((V a).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg x))⟩
    change A (wotIPLim q V x) = wotIPLim q V (A x)
    rw [wotIPLim_apply q ⟨C, hC⟩ x, wotIPLim_apply q ⟨C, hC⟩ (A x),
      ← weakIPLim_continuousLinearMap q hx A]
    congr 1
    funext a
    exact ContinuousLinearMap.ext_iff.mp (hcomm a).eq x
  · rw [wotIPLim_of_not_bounded q hbdd]
    exact Commute.zero_right A

/-- Pointwise commuting operator families have commuting WOT ultrafilter limits. -/
theorem wotIPLim_commute {α β H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q₁ : Ultrafilter α) (q₂ : Ultrafilter β)
    {V₁ : α → H →L[ℂ] H} {V₂ : β → H →L[ℂ] H}
    (hcomm : ∀ a b, Commute (V₁ a) (V₂ b)) :
    Commute (wotIPLim q₁ V₁) (wotIPLim q₂ V₂) := by
  have h1 : ∀ a, Commute (wotIPLim q₂ V₂) (V₁ a) :=
    fun a ↦ (wotIPLim_commute_clm q₂ (V₁ a) (hcomm a)).symm
  exact (wotIPLim_commute_clm q₁ (wotIPLim q₂ V₂) h1).symm

/-- Taking the Hilbert-space adjoint commutes with `Dynamics.wotIPLim`. -/
theorem wotIPLim_adjoint {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : Ultrafilter α) (V : α → H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (wotIPLim q V) =
      wotIPLim q (fun a ↦ ContinuousLinearMap.adjoint (V a)) := by
  by_cases hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C
  · have hbdd_adj : ∃ C : ℝ, ∀ a, ‖ContinuousLinearMap.adjoint (V a)‖ ≤ C := by
      simpa only [LinearIsometryEquiv.norm_map] using hbdd
    ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    have h₁ := tendsto_inner_wotIPLim q hbdd_adj x y
    have h₂ : Filter.Tendsto (fun a ↦ ⟪ContinuousLinearMap.adjoint (V a) x, y⟫_ℂ) q
        (𝓝 ⟪ContinuousLinearMap.adjoint (wotIPLim q V) x, y⟫_ℂ) := by
      have hconj := Complex.continuous_conj.continuousAt.tendsto.comp
        (tendsto_inner_wotIPLim q hbdd y x)
      simpa only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left,
        inner_conj_symm] using hconj
    exact tendsto_nhds_unique h₂ h₁
  · have hunbdd_adj : ¬ ∃ C : ℝ, ∀ a, ‖ContinuousLinearMap.adjoint (V a)‖ ≤ C := by
      simpa only [LinearIsometryEquiv.norm_map] using hbdd
    rw [wotIPLim_of_not_bounded q hbdd, wotIPLim_of_not_bounded q hunbdd_adj, map_zero]

end WOTIPLim

/-! ### 3. Contractive Idempotent Projections and Strong Convergence -/

section ContractionProjection

private lemma inner_eq_zero_of_fix_of_ker_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : H →L[ℂ] H} (hnorm : ‖P‖ ≤ 1)
    {x z : H} (hx : P x = x) (hz : P z = 0) :
    ⟪z, x⟫_ℂ = 0 := by
  by_cases hzn : z = 0
  · simp [hzn]
  · have hz2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzn)
    let t : ℂ := -⟪z, x⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ)
    have hPx : P (x + t • z) = x := by
      rw [map_add, map_smul, hx, hz, smul_zero, add_zero]
    have hle_norm : ‖x‖ ≤ ‖x + t • z‖ := by
      calc
        ‖x‖ = ‖P (x + t • z)‖ := by rw [hPx]
        _ ≤ ‖P‖ * ‖x + t • z‖ := P.le_opNorm (x + t • z)
        _ ≤ 1 * ‖x + t • z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖x + t • z‖ := one_mul _
    have hle_sq : ‖x‖ ^ 2 ≤ ‖x + t • z‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (x + t • z)]) hle_norm
    have hre_term : (⟪x, t • z⟫_ℂ).re = -‖⟪x, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
      rw [inner_smul_right]
      have hconj : ⟪z, x⟫_ℂ = conj ⟪x, z⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) z x).symm
      have hprod : t * ⟪x, z⟫_ℂ = -((‖⟪x, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [t]
        rw [hconj, neg_div, neg_mul, div_mul_eq_mul_div, Complex.conj_mul', neg_div]
        norm_cast
      rw [hprod]
      norm_cast
    have hnorm_tz : ‖t • z‖ ^ 2 = ‖⟪x, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
      rw [norm_smul, mul_pow]
      have htnorm : ‖t‖ ^ 2 = ‖⟪x, z⟫_ℂ‖ ^ 2 / (‖z‖ ^ 2) ^ 2 := by
        dsimp only [t]
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz2_pos.le,
          ← inner_conj_symm (𝕜 := ℂ) x z, Complex.norm_conj, div_pow]
      rw [htnorm]
      field_simp [hz2_pos.ne']
    have hexpand : ‖x + t • z‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪x, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, hre_term, hnorm_tz]
      ring
    rw [hexpand] at hle_sq
    have hdiv_le : ‖⟪x, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 ≤ 0 := by linarith
    have hsq_le : ‖⟪x, z⟫_ℂ‖ ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_right hdiv_le hz2_pos.le
      rwa [div_mul_cancel₀ _ hz2_pos.ne', zero_mul] at hmul
    have hzero : ‖⟪x, z⟫_ℂ‖ = 0 := by nlinarith [norm_nonneg ⟪x, z⟫_ℂ]
    have hxz : ⟪x, z⟫_ℂ = 0 := norm_eq_zero.mp hzero
    rw [← inner_conj_symm, hxz, map_zero]

/-- Any idempotent contraction `P : H →L[ℂ] H` (`P * P = P` and `‖P‖ ≤ 1`) on a complex Hilbert
space is self-adjoint. -/
theorem isSelfAdjoint_of_mul_self_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H}
    (hidem : P * P = P) (hnorm : ‖P‖ ≤ 1) :
    IsSelfAdjoint P := by
  have hidem_apply : ∀ u : H, P (P u) = P u :=
    fun u ↦ ContinuousLinearMap.ext_iff.mp hidem u
  refine LinearMap.IsSymmetric.isSelfAdjoint fun u v ↦ ?_
  have hker : ∀ w : H, P (w - P w) = 0 := fun w ↦ by rw [map_sub, hidem_apply w, sub_self]
  have h1 : ⟪v - P v, P u⟫_ℂ = 0 :=
    inner_eq_zero_of_fix_of_ker_of_norm_le_one hnorm (hidem_apply u) (hker v)
  have h2 : ⟪u - P u, P v⟫_ℂ = 0 :=
    inner_eq_zero_of_fix_of_ker_of_norm_le_one hnorm (hidem_apply v) (hker u)
  have h1' : ⟪P u, v - P v⟫_ℂ = 0 := by rw [← inner_conj_symm, h1, map_zero]
  have heq1 : ⟪P u, v⟫_ℂ = ⟪P u, P v⟫_ℂ := by
    have hsub : ⟪P u, v⟫_ℂ - ⟪P u, P v⟫_ℂ = 0 := by
      simpa only [inner_sub_right] using h1'
    exact sub_eq_zero.mp hsub
  have heq2 : ⟪u, P v⟫_ℂ = ⟪P u, P v⟫_ℂ := by
    have hsub : ⟪u, P v⟫_ℂ - ⟪P u, P v⟫_ℂ = 0 := by
      simpa only [inner_sub_left] using h2
    exact sub_eq_zero.mp hsub
  exact heq1.trans heq2.symm

/-- Any idempotent contraction `P : H →L[ℂ] H` (`P * P = P` and `‖P‖ ≤ 1`) on a complex Hilbert
space is a star projection (`IsStarProjection P`). -/
theorem isStarProjection_of_mul_self_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H}
    (hidem : P * P = P) (hnorm : ‖P‖ ≤ 1) :
    IsStarProjection P :=
  ⟨hidem, isSelfAdjoint_of_mul_self_of_norm_le_one hidem hnorm⟩

/-- If `V : α → H →L[ℂ] H` is a family of contractions with WOT ultrafilter limit
`P = wotIPLim q V`, then every fixed vector `P h = h` satisfies strong convergence
`‖V a h - h‖ → 0` along `q`. -/
theorem tendsto_norm_sub_self_of_wotIPLim_eq {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {q : Ultrafilter α}
    {V : α → H →L[ℂ] H} (hnorm : ∀ a, ‖V a‖ ≤ 1)
    {P : H →L[ℂ] H} (hP : P = wotIPLim q V) {h : H} (hPh : P h = h) :
    Filter.Tendsto (fun a ↦ ‖V a h - h‖) q (𝓝 0) := by
  have ht_inner : Filter.Tendsto (fun a ↦ ⟪V a h, h⟫_ℂ) q (𝓝 ⟪h, h⟫_ℂ) := by
    simpa only [← hP, hPh] using tendsto_inner_wotIPLim q ⟨1, hnorm⟩ h h
  have hre_val : (⟪h, h⟫_ℂ).re = ‖h‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
    simp [sq]
  have ht_re : Filter.Tendsto (fun a ↦ (⟪V a h, h⟫_ℂ).re) q (𝓝 (‖h‖ ^ 2)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp ht_inner
    simpa only [Function.comp_def, hre_val] using hre
  have ht_rhs : Filter.Tendsto (fun a ↦ 2 * ‖h‖ ^ 2 - 2 * (⟪V a h, h⟫_ℂ).re) q (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := 2 * ‖h‖ ^ 2)).sub (ht_re.const_mul 2)
    simpa only [sub_self] using hsub
  have hle_sq : ∀ a, ‖V a h - h‖ ^ 2 ≤ 2 * ‖h‖ ^ 2 - 2 * (⟪V a h, h⟫_ℂ).re := by
    intro a
    have hVa : ‖V a h‖ ≤ ‖h‖ := by
      have hmul := mul_le_mul_of_nonneg_right (hnorm a) (norm_nonneg h)
      rw [one_mul] at hmul
      exact ((V a).le_opNorm h).trans hmul
    have hVa_sq : ‖V a h‖ ^ 2 ≤ ‖h‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (V a h), norm_nonneg h]) hVa
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
    linarith
  have ht_sq : Filter.Tendsto (fun a ↦ ‖V a h - h‖ ^ 2) q (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
      (fun a ↦ sq_nonneg (‖V a h - h‖)) hle_sq
  have ht_sqrt := Real.continuous_sqrt.continuousAt.tendsto.comp ht_sq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht_sqrt

end ContractionProjection

/-! ### 4. Ordered `Finset ℕ` Idempotent Extraction and IP van der Corput Lemma -/

section IPVanDerCorput

open scoped Hindman.UltrafilterPartialSemigroup

/-- Union of a nonempty finite subcollection of nonempty finite sets in `β`, bundled as an
element of `PartialSemigroup.NonemptyFinset β`. -/
@[expose] def nonemptyFinsetBiUnion {ι β : Type*} [DecidableEq β]
    (α : ι → PartialSemigroup.NonemptyFinset β)
    (I : Finset ι) (hI : I.Nonempty) : PartialSemigroup.NonemptyFinset β :=
  ⟨I.biUnion (fun i ↦ (α i).finset),
    let ⟨i, hi⟩ := hI
    let ⟨x, hx⟩ := (α i).nonempty
    ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩⟩

/-- Definitional formula for `Dynamics.nonemptyFinsetBiUnion`. -/
theorem nonemptyFinsetBiUnion_def {ι β : Type*} [DecidableEq β]
    (α : ι → PartialSemigroup.NonemptyFinset β) (I : Finset ι) (hI : I.Nonempty) :
    nonemptyFinsetBiUnion α I hI =
      ⟨I.biUnion (fun i ↦ (α i).finset),
        let ⟨i, hi⟩ := hI
        let ⟨x, hx⟩ := (α i).nonempty
        ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩⟩ := rfl

/-- Underlying `Finset` of `Dynamics.nonemptyFinsetBiUnion`. -/
@[simp, grind =]
theorem nonemptyFinsetBiUnion_finset {ι β : Type*} [DecidableEq β]
    (α : ι → PartialSemigroup.NonemptyFinset β) (I : Finset ι) (hI : I.Nonempty) :
    (nonemptyFinsetBiUnion α I hI).finset = I.biUnion (fun i ↦ (α i).finset) := rfl

/-- Evaluating `Dynamics.nonemptyFinsetBiUnion` on a singleton `{i}` recovers `α i`. -/
@[simp]
theorem nonemptyFinsetBiUnion_singleton {ι β : Type*} [DecidableEq β]
    (α : ι → PartialSemigroup.NonemptyFinset β) (i : ι) :
    nonemptyFinsetBiUnion α {i} (Finset.singleton_nonempty i) = α i := by
  ext x
  simp only [nonemptyFinsetBiUnion_finset, Finset.singleton_biUnion]

/-- Minimum bound for `Dynamics.nonemptyFinsetBiUnion` along a strictly ordered family. -/
theorem lt_min'_nonemptyFinsetBiUnion {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    {α : ι → PartialSemigroup.NonemptyFinset β}
    (hord : ∀ i j : ι, i < j → α j ∈ PartialSemigroup.phi (α i))
    {i : ι} {J : Finset ι} (hJ : J.Nonempty) (hiJ : ∀ j ∈ J, i < j) :
    (α i).max' < (nonemptyFinsetBiUnion α J hJ).min' := by
  have hmin_mem : (nonemptyFinsetBiUnion α J hJ).min' ∈
      (nonemptyFinsetBiUnion α J hJ).finset :=
    Finset.min'_mem _ _
  rw [nonemptyFinsetBiUnion_finset, Finset.mem_biUnion] at hmin_mem
  rcases hmin_mem with ⟨j, hj, hxj⟩
  have hphi : α j ∈ PartialSemigroup.phi (α i) := hord i j (hiJ j hj)
  have hmax : (α i).max' < (α j).min' :=
    PartialSemigroup.NonemptyFinset.mem_phi_iff.mp hphi
  exact lt_of_lt_of_le hmax ((α j).min'_le hxj)

/-- Order compatibility of `Dynamics.nonemptyFinsetBiUnion`: if `I.max' hI < J.min' hJ`, then
`nonemptyFinsetBiUnion α J hJ ∈ PartialSemigroup.phi (nonemptyFinsetBiUnion α I hI)`. -/
theorem nonemptyFinsetBiUnion_mem_phi_of_lt {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    {α : ι → PartialSemigroup.NonemptyFinset β}
    (hord : ∀ i j : ι, i < j → α j ∈ PartialSemigroup.phi (α i))
    {I J : Finset ι} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hlt : I.max' hI < J.min' hJ) :
    nonemptyFinsetBiUnion α J hJ ∈ PartialSemigroup.phi (nonemptyFinsetBiUnion α I hI) := by
  rw [PartialSemigroup.NonemptyFinset.mem_phi_iff]
  have hmax_mem : (nonemptyFinsetBiUnion α I hI).max' ∈
      (nonemptyFinsetBiUnion α I hI).finset :=
    Finset.max'_mem _ _
  have hmin_mem : (nonemptyFinsetBiUnion α J hJ).min' ∈
      (nonemptyFinsetBiUnion α J hJ).finset :=
    Finset.min'_mem _ _
  rw [nonemptyFinsetBiUnion_finset, Finset.mem_biUnion] at hmax_mem hmin_mem
  rcases hmax_mem with ⟨i, hiI, hxi⟩
  rcases hmin_mem with ⟨j, hjJ, hyj⟩
  have hij : i < j := (Finset.le_max' I i hiI).trans_lt (hlt.trans_le (Finset.min'_le J j hjJ))
  have hphi : α j ∈ PartialSemigroup.phi (α i) := hord i j hij
  have hmax : (α i).max' < (α j).min' :=
    PartialSemigroup.NonemptyFinset.mem_phi_iff.mp hphi
  exact lt_of_le_of_lt ((α i).le_max' hxi) (lt_of_lt_of_le hmax ((α j).min'_le hyj))

/-- Partial product of disjoint ordered block unions equals the union over `I ∪ J`. -/
theorem nonemptyFinsetBiUnion_pmulOfMemPhi_of_lt {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    [DecidableEq ι] {α : ι → PartialSemigroup.NonemptyFinset β}
    (hord : ∀ i j : ι, i < j → α j ∈ PartialSemigroup.phi (α i))
    {I J : Finset ι} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hlt : I.max' hI < J.min' hJ) :
    PartialSemigroup.pmulOfMemPhi (nonemptyFinsetBiUnion_mem_phi_of_lt hord hI hJ hlt) =
      nonemptyFinsetBiUnion α (I ∪ J) (hI.mono Finset.subset_union_left) := by
  ext x
  rw [PartialSemigroup.NonemptyFinset.pmulOfMemPhi_finset]
  simp only [nonemptyFinsetBiUnion_finset, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨i, hi, hxi⟩ | ⟨j, hj, hxj⟩)
    · exact ⟨i, Or.inl hi, hxi⟩
    · exact ⟨j, Or.inr hj, hxj⟩
  · rintro ⟨k, hk | hk, hxk⟩
    · exact Or.inl ⟨k, hk, hxk⟩
    · exact Or.inr ⟨k, hk, hxk⟩

private lemma nonemptyFinsetBiUnion_erase_min' {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    [DecidableEq ι] {α : ι → PartialSemigroup.NonemptyFinset β}
    (hord : ∀ i j : ι, i < j → α j ∈ PartialSemigroup.phi (α i))
    {I : Finset ι} (hI : I.Nonempty)
    {I' : Finset ι} (hI'_eq : I' = I.erase (I.min' hI)) (hI' : I'.Nonempty) :
    ∃ hphi : nonemptyFinsetBiUnion α I' hI' ∈ PartialSemigroup.phi (α (I.min' hI)),
      PartialSemigroup.pmulOfMemPhi hphi = nonemptyFinsetBiUnion α I hI := by
  have hm_lt : ∀ j ∈ I', I.min' hI < j := fun j hj ↦ by
    rw [hI'_eq, Finset.mem_erase] at hj
    exact lt_of_le_of_ne (I.min'_le j hj.2) hj.1.symm
  have hphi : nonemptyFinsetBiUnion α I' hI' ∈ PartialSemigroup.phi (α (I.min' hI)) := by
    rw [PartialSemigroup.NonemptyFinset.mem_phi_iff]
    exact lt_min'_nonemptyFinsetBiUnion hord hI' hm_lt
  refine ⟨hphi, ?_⟩
  ext x
  rw [PartialSemigroup.NonemptyFinset.pmulOfMemPhi_finset, Finset.mem_union]
  simp only [nonemptyFinsetBiUnion_finset, Finset.mem_biUnion, hI'_eq, Finset.mem_erase]
  constructor
  · rintro (hx | ⟨j, ⟨_, hjI⟩, hxj⟩)
    · exact ⟨I.min' hI, I.min'_mem hI, hx⟩
    · exact ⟨j, hjI, hxj⟩
  · rintro ⟨j, hjI, hxj⟩
    rcases eq_or_ne j (I.min' hI) with rfl | hne
    · exact Or.inl hxj
    · exact Or.inr ⟨j, ⟨hne, hjI⟩, hxj⟩

private structure ChainState
    (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
    (S₁ S₂ : Set (PartialSemigroup.NonemptyFinset ℕ))
    (T : PartialSemigroup.NonemptyFinset ℕ → Set (PartialSemigroup.NonemptyFinset ℕ))
    (n : ℕ) where
  α : Fin n → PartialSemigroup.NonemptyFinset ℕ
  hord : ∀ i j : Fin n, i < j → α j ∈ PartialSemigroup.phi (α i)
  ℱ : Fin (n + 1) → Finset (Set (PartialSemigroup.NonemptyFinset ℕ))
  hℱ_mono : ∀ {k l : Fin (n + 1)}, k ≤ l → ℱ k ⊆ ℱ l
  hℱ_mem : ∀ k : Fin (n + 1), ∀ B ∈ ℱ k, B ∈ q
  hℱ_shift : ∀ (i : Fin n) (B : Set (PartialSemigroup.NonemptyFinset ℕ)),
    B ∈ ℱ i.castSucc → PartialSemigroup.leftPreimage (α i) B ∈ ℱ i.succ
  hS_mem : S₁ ∩ S₂ ∈ ℱ 0
  hblock : ∀ (k : Fin (n + 1)) (B : Set (PartialSemigroup.NonemptyFinset ℕ)), B ∈ ℱ k →
    ∀ (I : Finset (Fin n)) (hI : I.Nonempty), k.1 ≤ (I.min' hI).1 →
      nonemptyFinsetBiUnion α I hI ∈ B
  hT_mem : ∀ (I : Finset (Fin n)) (hI : I.Nonempty),
    T (nonemptyFinsetBiUnion α I hI) ∈ ℱ ⟨(I.max' hI).1 + 1, Nat.succ_lt_succ (I.max' hI).2⟩

private lemma chainState_zero
    {q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)}
    {S₁ S₂ : Set (PartialSemigroup.NonemptyFinset ℕ)}
    (hS₁ : S₁ ∈ q) (hS₂ : S₂ ∈ q)
    (T : PartialSemigroup.NonemptyFinset ℕ → Set (PartialSemigroup.NonemptyFinset ℕ)) :
    Nonempty (ChainState q S₁ S₂ T 0) :=
  ⟨{ α := Fin.elim0
     hord := fun i _ _ ↦ Fin.elim0 i
     ℱ := fun _ ↦ {S₁ ∩ S₂}
     hℱ_mono := fun _ ↦ Finset.Subset.refl _
     hℱ_mem := fun _ B hB ↦ by
       rw [Finset.mem_singleton] at hB
       rw [hB]
       exact Filter.inter_mem hS₁ hS₂
     hℱ_shift := fun i _ _ ↦ Fin.elim0 i
     hS_mem := Finset.mem_singleton_self _
     hblock := fun _ _ _ I hI _ ↦ let ⟨i, _⟩ := hI; Fin.elim0 i
     hT_mem := fun I hI ↦ let ⟨i, _⟩ := hI; Fin.elim0 i }⟩

private lemma chainState_step
    {q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)}
    (hq_delta : q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ))
    (hq_idem : PartialSemigroup.pmul q q = some q)
    {S₁ S₂ : Set (PartialSemigroup.NonemptyFinset ℕ)}
    (T : PartialSemigroup.NonemptyFinset ℕ → Set (PartialSemigroup.NonemptyFinset ℕ))
    (hT : ∀ δ ∈ S₂, T δ ∈ q) {n : ℕ}
    (st : ChainState q S₁ S₂ T n) :
    Nonempty (ChainState q S₁ S₂ T (n + 1)) := by
  classical
  let Ephi : Set (PartialSemigroup.NonemptyFinset ℕ) :=
    ⋂ i : Fin n, PartialSemigroup.phi (st.α i)
  have hEphi_mem : Ephi ∈ q :=
    (Filter.iInter_mem).mpr fun i ↦ (Hindman.mem_deltaSet_iff _).mp hq_delta (st.α i)
  let Ftop := st.ℱ (Fin.last n)
  let Eℱ : Set (PartialSemigroup.NonemptyFinset ℕ) :=
    ⋂ B ∈ Ftop, B ∩ {x : PartialSemigroup.NonemptyFinset ℕ | PartialSemigroup.leftPreimage x B ∈ q}
  have hEℱ_mem : Eℱ ∈ q := by
    refine (Filter.biInter_finset_mem Ftop).mpr fun B hBF ↦ ?_
    have hB : B ∈ q := st.hℱ_mem (Fin.last n) B hBF
    have hpre : {x : PartialSemigroup.NonemptyFinset ℕ |
        PartialSemigroup.leftPreimage x B ∈ q} ∈ q :=
      (Hindman.UltrafilterPartialSemigroup.mem_of_pmul_eq_some hq_idem).mp hB
    exact Filter.inter_mem hB hpre
  obtain ⟨an, han⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hEphi_mem hEℱ_mem)
  have han_phi : ∀ i : Fin n, an ∈ PartialSemigroup.phi (st.α i) := by
    simpa only [Ephi, Set.mem_inter_iff, Set.mem_iInter] using han.1
  have han_F : ∀ B ∈ Ftop,
      an ∈ B ∧ PartialSemigroup.leftPreimage an B ∈ q := fun B hB ↦
    Set.mem_iInter.mp (Set.mem_iInter.mp han.2 B) hB
  let α' : Fin (n + 1) → PartialSemigroup.NonemptyFinset ℕ :=
    Fin.snoc (α := fun _ ↦ PartialSemigroup.NonemptyFinset ℕ) st.α an
  have hα'_cast : ∀ i : Fin n, α' i.castSucc = st.α i := fun i ↦ by
    simp only [α', Fin.snoc_castSucc]
  have hα'_last : α' (Fin.last n) = an := by
    simp only [α', Fin.snoc_last]
  have hord' : ∀ i j : Fin (n + 1), i < j → α' j ∈ PartialSemigroup.phi (α' i) := by
    intro i j hij
    refine Fin.lastCases ?_ (fun j₀ hij₀ ↦ ?_) j hij
    · intro hij_last
      have hi_lt : i.1 < n := by simpa only [Fin.lt_def, Fin.val_last] using hij_last
      have hcast : (⟨i.1, hi_lt⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [hα'_last, ← hcast, hα'_cast]
      exact han_phi ⟨i.1, hi_lt⟩
    · have hi_lt : i.1 < n := lt_trans (Fin.lt_def.mp hij₀) j₀.2
      have hcast : (⟨i.1, hi_lt⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [← hcast, hα'_cast, hα'_cast]
      exact st.hord ⟨i.1, hi_lt⟩ j₀ (Fin.lt_def.mp hij₀)
  have hblock_card : ∀ (m : ℕ) (I : Finset (Fin (n + 1))) (hI : I.Nonempty), I.card = m →
      ∀ (k : Fin (n + 1)) (B : Set (PartialSemigroup.NonemptyFinset ℕ)),
        B ∈ st.ℱ k → k.1 ≤ (I.min' hI).1 →
        nonemptyFinsetBiUnion α' I hI ∈ B := by
    intro m
    induction m with
    | zero =>
      intro I hI hm
      exact False.elim (Finset.card_ne_zero_of_mem (Finset.min'_mem I hI) hm)
    | succ m ih =>
      intro I hI hcardI k B hkB hkI
      let r : Fin (n + 1) := I.min' hI
      have hr_mem_top : B ∈ Ftop := st.hℱ_mono (Fin.le_last k) hkB
      rcases (I.erase r).eq_empty_or_nonempty with hI'_empty | hI'_ne
      · have hI_sing : I = {r} := by
          ext x
          constructor
          · intro hx
            by_contra hxr
            have hx' : x ∈ I.erase r := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hxr, hx⟩
            rw [hI'_empty] at hx'
            exact Finset.notMem_empty x hx'
          · intro hx
            rw [Finset.mem_singleton.mp hx]
            exact I.min'_mem hI
        have hI_eq : nonemptyFinsetBiUnion α' I hI =
            nonemptyFinsetBiUnion α' {r} (Finset.singleton_nonempty r) := by
          ext x
          simp only [nonemptyFinsetBiUnion_finset, hI_sing]
        rw [hI_eq, nonemptyFinsetBiUnion_singleton]
        suffices hgoal : ∀ r' : Fin (n + 1), k.1 ≤ r'.1 → α' r' ∈ B from hgoal r hkI
        intro r' hkr'
        refine Fin.lastCases ?_ (fun r₀ hkr₀ ↦ ?_) r' hkr'
        · intro _
          rw [hα'_last]
          exact (han_F B hr_mem_top).1
        · have hr₀_eq : nonemptyFinsetBiUnion st.α {r₀} (Finset.singleton_nonempty r₀) =
              st.α r₀ := nonemptyFinsetBiUnion_singleton st.α r₀
          rw [hα'_cast, ← hr₀_eq]
          exact st.hblock k B hkB {r₀} (Finset.singleton_nonempty r₀)
            (by simpa only [Finset.min'_singleton, Fin.val_castSucc] using hkr₀)
      · have hr_lt_n : r.1 < n := by
          obtain ⟨j, hj⟩ := hI'_ne
          have hjI := Finset.erase_subset r I hj
          have hrj : r < j := lt_of_le_of_ne (I.min'_le j hjI)
            ((Finset.mem_erase.mp hj).1).symm
          exact lt_of_lt_of_le (Fin.lt_def.mp hrj) (Nat.le_of_lt_succ j.2)
        let r₀ : Fin n := ⟨r.1, hr_lt_n⟩
        have hr_eq : r = r₀.castSucc := Fin.ext rfl
        have hk_le_r : k ≤ r₀.castSucc := Fin.le_def.mpr hkI
        have hB_r : B ∈ st.ℱ r₀.castSucc := st.hℱ_mono hk_le_r hkB
        have hpre_mem : PartialSemigroup.leftPreimage (α' r) B ∈ st.ℱ r₀.succ := by
          rw [hr_eq, hα'_cast]
          exact st.hℱ_shift r₀ B hB_r
        have hcardI' : (I.erase r).card = m := by
          rw [Finset.card_erase_of_mem (I.min'_mem hI), hcardI]
          rfl
        have hr_lt_min' : r₀.succ.1 ≤ ((I.erase r).min' hI'_ne).1 := by
          have hmin_mem : (I.erase r).min' hI'_ne ∈ I.erase r := Finset.min'_mem _ hI'_ne
          have hne : (I.erase r).min' hI'_ne ≠ r := (Finset.mem_erase.mp hmin_mem).1
          have hle : r ≤ (I.erase r).min' hI'_ne :=
            I.min'_le _ (Finset.erase_subset r I hmin_mem)
          exact Fin.lt_def.mp (lt_of_le_of_ne hle hne.symm)
        have hrec := ih (I.erase r) hI'_ne hcardI' r₀.succ
          (PartialSemigroup.leftPreimage (α' r) B) hpre_mem hr_lt_min'
        obtain ⟨hphi, hpmul⟩ := nonemptyFinsetBiUnion_erase_min' hord' hI rfl hI'_ne
        rw [← hpmul]
        exact (PartialSemigroup.mem_leftPreimage_iff.mp hrec).2
  have hS_block : ∀ (I : Finset (Fin (n + 1))) (hI : I.Nonempty),
      nonemptyFinsetBiUnion α' I hI ∈ S₁ ∩ S₂ := fun I hI ↦
    hblock_card I.card I hI rfl 0 (S₁ ∩ S₂) st.hS_mem (Nat.zero_le _)
  let allNonempty : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.powerset.filter Finset.Nonempty
  let ℱT : Finset (Set (PartialSemigroup.NonemptyFinset ℕ)) :=
    allNonempty.attach.image fun I ↦
      T (nonemptyFinsetBiUnion α' I.1 (Finset.mem_filter.mp I.2).2)
  let ℱtop' : Finset (Set (PartialSemigroup.NonemptyFinset ℕ)) :=
    Ftop ∪ Ftop.image (fun B ↦ PartialSemigroup.leftPreimage an B) ∪ ℱT
  let ℱ' : Fin (n + 2) → Finset (Set (PartialSemigroup.NonemptyFinset ℕ)) :=
    Fin.snoc (α := fun _ ↦ Finset (Set (PartialSemigroup.NonemptyFinset ℕ))) st.ℱ ℱtop'
  have hℱ'_cast : ∀ k : Fin (n + 1), ℱ' k.castSucc = st.ℱ k := fun k ↦ by
    simp only [ℱ', Fin.snoc_castSucc]
  have hℱ'_last : ℱ' (Fin.last (n + 1)) = ℱtop' := by
    simp only [ℱ', Fin.snoc_last]
  have hℱ'_mono : ∀ {k l : Fin (n + 2)}, k ≤ l → ℱ' k ⊆ ℱ' l := by
    intro k l hkl
    refine Fin.lastCases ?_ (fun l₀ hl₀ ↦ ?_) l hkl
    · refine Fin.lastCases (fun _ ↦ Finset.Subset.refl _) (fun k₀ _ ↦ ?_) k
      rw [hℱ'_last, hℱ'_cast]
      exact (st.hℱ_mono (Fin.le_last k₀)).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
    · have hk_lt : k.1 < n + 1 := lt_of_le_of_lt (Fin.le_def.mp hl₀) l₀.2
      have hcast : (⟨k.1, hk_lt⟩ : Fin (n + 1)).castSucc = k := Fin.ext rfl
      rw [← hcast, hℱ'_cast, hℱ'_cast]
      exact st.hℱ_mono (Fin.le_def.mp hl₀)
  refine ⟨{
    α := α'
    hord := hord'
    ℱ := ℱ'
    hℱ_mono := hℱ'_mono
    hℱ_mem := fun k B hB ↦ by
      refine Fin.lastCases ?_ (fun k₀ hk₀ ↦ ?_) k hB
      · intro hBlast
        rw [hℱ'_last] at hBlast
        rcases Finset.mem_union.mp hBlast with hB12 | hBT
        · rcases Finset.mem_union.mp hB12 with hB1 | hB2
          · exact st.hℱ_mem (Fin.last n) B hB1
          · rcases Finset.mem_image.mp hB2 with ⟨B₀, hB₀, rfl⟩
            exact (han_F B₀ hB₀).2
        · rcases Finset.mem_image.mp hBT with ⟨I, _, rfl⟩
          exact hT _ (hS_block I.1 (Finset.mem_filter.mp I.2).2).2
      · rw [hℱ'_cast] at hk₀
        exact st.hℱ_mem k₀ B hk₀
    hℱ_shift := fun i B hB ↦ by
      refine Fin.lastCases ?_ (fun i₀ hi₀ ↦ ?_) i hB
      · intro hBlast
        have hBtop : B ∈ Ftop := by
          change B ∈ ℱ' (Fin.last n).castSucc at hBlast
          rwa [hℱ'_cast] at hBlast
        have hsucc_eq : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := rfl
        rw [hα'_last, hsucc_eq, hℱ'_last]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨B, hBtop, rfl⟩))
      · have hsucc_eq : i₀.castSucc.succ = i₀.succ.castSucc := rfl
        rw [hα'_cast, hsucc_eq, hℱ'_cast]
        change B ∈ ℱ' i₀.castSucc.castSucc at hi₀
        rw [hℱ'_cast] at hi₀
        exact st.hℱ_shift i₀ B hi₀
    hS_mem := by
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0, hℱ'_cast]
      exact st.hS_mem
    hblock := fun k B hB I hI hkI ↦ by
      refine Fin.lastCases ?_ (fun k₀ hk₀ ↦ ?_) k hB hkI
      · intro _ hlast
        have hmin_lt := (I.min' hI).2
        change n + 1 ≤ (I.min' hI).1 at hlast
        omega
      · intro hk₀I
        rw [hℱ'_cast] at hk₀
        exact hblock_card I.card I hI rfl k₀ B hk₀ hk₀I
    hT_mem := fun I hI ↦ by
      by_cases hmax_last : I.max' hI = Fin.last n
      · have hidx :
            (⟨(I.max' hI).1 + 1, Nat.succ_lt_succ (I.max' hI).2⟩ : Fin (n + 2)) =
              Fin.last (n + 1) := by
          ext
          simp only [hmax_last, Fin.val_last]
        rw [hidx, hℱ'_last]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        have hmemI : I ∈ allNonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), hI⟩
        exact ⟨⟨I, hmemI⟩, Finset.mem_attach _ _, rfl⟩
      · have hmax_lt : (I.max' hI).1 < n := by
          have hne : (I.max' hI).1 ≠ n := fun h ↦ hmax_last (Fin.ext h)
          have hle : (I.max' hI).1 ≤ n := Nat.le_of_lt_succ (I.max' hI).2
          omega
        let I₀ : Finset (Fin n) :=
          I.attach.image fun j ↦
            ⟨j.1.1, lt_of_le_of_lt (Fin.le_def.mp (I.le_max' j.1 j.2)) hmax_lt⟩
        have hI₀ : I₀.Nonempty := by
          obtain ⟨j, hj⟩ := hI
          exact ⟨⟨j.1, lt_of_le_of_lt (Fin.le_def.mp (I.le_max' j hj)) hmax_lt⟩,
            Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
        have hbiU : nonemptyFinsetBiUnion α' I hI = nonemptyFinsetBiUnion st.α I₀ hI₀ := by
          ext x
          simp only [nonemptyFinsetBiUnion_finset, Finset.mem_biUnion, I₀, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨j, hj, hxj⟩
            let j₀ : Fin n := ⟨j.1, lt_of_le_of_lt (Fin.le_def.mp (I.le_max' j hj)) hmax_lt⟩
            refine ⟨j₀, ⟨j, hj, rfl⟩, ?_⟩
            have hcast : j₀.castSucc = j := Fin.ext rfl
            rwa [← hcast, hα'_cast] at hxj
          · rintro ⟨j₀, ⟨j, hj, hjeq⟩, hxj⟩
            refine ⟨j, hj, ?_⟩
            have hcast : j₀.castSucc = j := by rw [← hjeq]; rfl
            rwa [← hcast, hα'_cast]
        have hmax_eq : (I₀.max' hI₀).1 = (I.max' hI).1 := by
          apply le_antisymm
          · have hmem_max := Finset.max'_mem I₀ hI₀
            rcases Finset.mem_image.mp hmem_max with ⟨⟨j, hj⟩, _, hjeq⟩
            rw [← hjeq]
            exact Fin.le_def.mp (I.le_max' j hj)
          · have hmem_max := I.max'_mem hI
            let j₀ : Fin n := ⟨(I.max' hI).1, hmax_lt⟩
            have hj₀ : j₀ ∈ I₀ :=
              Finset.mem_image.mpr ⟨⟨I.max' hI, hmem_max⟩, Finset.mem_attach _ _, rfl⟩
            exact Fin.le_def.mp (I₀.le_max' j₀ hj₀)
        have hidx_cast :
            (⟨(I.max' hI).1 + 1, Nat.succ_lt_succ (I.max' hI).2⟩ : Fin (n + 2)) =
              (⟨(I₀.max' hI₀).1 + 1, Nat.succ_lt_succ (I₀.max' hI₀).2⟩ : Fin (n + 1)).castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc, hmax_eq])
        rw [hbiU, hidx_cast, hℱ'_cast]
        exact st.hT_mem I₀ hI₀ }⟩

private lemma exists_chainState
    {q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)}
    (hq_delta : q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ))
    (hq_idem : PartialSemigroup.pmul q q = some q)
    {S₁ S₂ : Set (PartialSemigroup.NonemptyFinset ℕ)}
    (hS₁ : S₁ ∈ q) (hS₂ : S₂ ∈ q)
    (T : PartialSemigroup.NonemptyFinset ℕ → Set (PartialSemigroup.NonemptyFinset ℕ))
    (hT : ∀ δ ∈ S₂, T δ ∈ q) (K : ℕ) :
    Nonempty (ChainState q S₁ S₂ T K) := by
  induction K with
  | zero => exact chainState_zero hS₁ hS₂ T
  | succ K ih =>
    obtain ⟨st⟩ := ih
    exact chainState_step hq_delta hq_idem T hT st

/-- **Ordered `Finset ℕ` idempotent extraction**: for an idempotent ultrafilter
`q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ)`, any `S₁, S₂ ∈ q`, and any transition
family `T` with `∀ δ ∈ S₂, T δ ∈ q`, there exists a strictly ordered sequence
`α : Fin K → PartialSemigroup.NonemptyFinset ℕ` whose nonempty block unions stay in `S₁ ∩ S₂` and
satisfy `blockSum J ∈ phi (blockSum I) ∩ T (blockSum I)` whenever `I.max' < J.min'`. -/
theorem exists_orderedFinset_chain_of_idempotent
    {q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)}
    (hq_delta : q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ))
    (hq_idem : PartialSemigroup.pmul q q = some q)
    {S₁ S₂ : Set (PartialSemigroup.NonemptyFinset ℕ)}
    (hS₁ : S₁ ∈ q) (hS₂ : S₂ ∈ q)
    (T : PartialSemigroup.NonemptyFinset ℕ → Set (PartialSemigroup.NonemptyFinset ℕ))
    (hT : ∀ δ ∈ S₂, T δ ∈ q) (K : ℕ) :
    ∃ α : Fin K → PartialSemigroup.NonemptyFinset ℕ,
      (∀ i j : Fin K, i < j → α j ∈ PartialSemigroup.phi (α i)) ∧
      (∀ (I : Finset (Fin K)) (hI : I.Nonempty),
        nonemptyFinsetBiUnion α I hI ∈ S₁ ∧ nonemptyFinsetBiUnion α I hI ∈ S₂) ∧
      (∀ (I J : Finset (Fin K)) (hI : I.Nonempty) (hJ : J.Nonempty),
        I.max' hI < J.min' hJ →
          nonemptyFinsetBiUnion α J hJ ∈ PartialSemigroup.phi (nonemptyFinsetBiUnion α I hI) ∧
          nonemptyFinsetBiUnion α J hJ ∈ T (nonemptyFinsetBiUnion α I hI)) := by
  obtain ⟨st⟩ := exists_chainState hq_delta hq_idem hS₁ hS₂ T hT K
  refine ⟨st.α, st.hord, ?_, ?_⟩
  · intro I hI
    have hmem := st.hblock 0 (S₁ ∩ S₂) st.hS_mem I hI (Nat.zero_le _)
    exact ⟨hmem.1, hmem.2⟩
  · intro I J hI hJ hlt
    refine ⟨nonemptyFinsetBiUnion_mem_phi_of_lt st.hord hI hJ hlt, ?_⟩
    have hTm := st.hT_mem I hI
    exact st.hblock ⟨(I.max' hI).1 + 1, Nat.succ_lt_succ (I.max' hI).2⟩
      (T (nonemptyFinsetBiUnion st.α I hI)) hTm J hJ (Fin.lt_def.mp hlt)

/-- **Hilbert-space IP van der Corput lemma**: if `q ∈ Hindman.deltaSet (NonemptyFinset ℕ)` is
idempotent, `u : NonemptyFinset ℕ → H` is uniformly bounded, and for every `ε > 0` we have
`{δ | {τ ∈ phi δ | ‖⟪u (δ · τ), u τ⟫_ℂ‖ < ε} ∈ q} ∈ q`, then `weakIPLim q u = 0`. -/
theorem weakIPLim_eq_zero_of_ipVanDerCorput {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)}
    (hq_delta : q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ))
    (hq_idem : PartialSemigroup.pmul q q = some q)
    {u : PartialSemigroup.NonemptyFinset ℕ → H} {C : ℝ}
    (hbdd : ∀ α, ‖u α‖ ≤ C)
    (hcorr : ∀ ε > 0, {δ : PartialSemigroup.NonemptyFinset ℕ |
      {τ : PartialSemigroup.NonemptyFinset ℕ |
        ∃ h : τ ∈ PartialSemigroup.phi δ,
          ‖⟪u (PartialSemigroup.pmulOfMemPhi h), u τ⟫_ℂ‖ < ε} ∈ q} ∈ q) :
    weakIPLim q u = 0 := by
  let w : H := weakIPLim q u
  suffices hnorm_lt : ∀ δ : ℝ, 0 < δ → ‖w‖ ^ 2 < δ by
    by_contra hne
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact (hnorm_lt (‖w‖ ^ 2) hpos).false
  intro δ hδ
  let η : ℝ := δ / 4
  let ε : ℝ := δ / 4
  have hη : 0 < η := by dsimp only [η]; linarith
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 * C ^ 2 / δ)
  let K : ℕ := max K₀ 1
  have hK_ge1 : 1 ≤ K := le_max_right K₀ 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hK_ge1
  have hK_gt : 4 * C ^ 2 / δ < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 1)
  have hC_bound : C ^ 2 / (K : ℝ) < δ / 4 := by
    rw [div_lt_iff₀ hK_pos]
    have hmul : 4 * C ^ 2 < (K : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp hK_gt
      linarith
    linarith
  let S₁ : Set (PartialSemigroup.NonemptyFinset ℕ) :=
    {γ | ‖w‖ ^ 2 - η < (⟪u γ, w⟫_ℂ).re}
  let T : PartialSemigroup.NonemptyFinset ℕ → Set (PartialSemigroup.NonemptyFinset ℕ) :=
    fun δ' ↦ {τ : PartialSemigroup.NonemptyFinset ℕ |
      ∃ h : τ ∈ PartialSemigroup.phi δ',
        ‖⟪u (PartialSemigroup.pmulOfMemPhi h), u τ⟫_ℂ‖ < ε}
  let S₂ : Set (PartialSemigroup.NonemptyFinset ℕ) := {δ' | T δ' ∈ q}
  have hS₁ : S₁ ∈ q := by
    have hre_w : (⟪weakIPLim q u, w⟫_ℂ).re = ‖w‖ ^ 2 := by
      change (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
      simp [sq]
    have ht : Filter.Tendsto (fun γ ↦ (⟪u γ, w⟫_ℂ).re) q (𝓝 (‖w‖ ^ 2)) := by
      have hinner := tendsto_inner_weakIPLim q ⟨C, hbdd⟩ w
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hinner
      simpa only [Function.comp_def, hre_w] using hre
    exact ht (Ioi_mem_nhds (by linarith))
  have hS₂ : S₂ ∈ q := hcorr ε hε
  obtain ⟨α, hord, hmem, hstep⟩ :=
    exists_orderedFinset_chain_of_idempotent hq_delta hq_idem hS₁ hS₂ T (fun _ h ↦ h) K
  let J : Fin K → Finset (Fin K) := fun i ↦ Finset.univ.filter (fun t : Fin K ↦ i ≤ t)
  have hJ : ∀ i : Fin K, (J i).Nonempty := fun i ↦
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  let γ : Fin K → PartialSemigroup.NonemptyFinset ℕ :=
    fun i ↦ nonemptyFinsetBiUnion α (J i) (hJ i)
  have hγ_S₁ : ∀ i : Fin K, ‖w‖ ^ 2 - η < (⟪u (γ i), w⟫_ℂ).re :=
    fun i ↦ (hmem (J i) (hJ i)).1
  have hγ_off : ∀ {i j : Fin K}, i < j → ‖⟪u (γ i), u (γ j)⟫_ℂ‖ < ε := by
    intro i j hij
    let Iij : Finset (Fin K) := Finset.univ.filter (fun t : Fin K ↦ i ≤ t ∧ t < j)
    have hIij : Iij.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, hij⟩⟩
    have hlt_ij : Iij.max' hIij < (J j).min' (hJ j) := by
      have hmax : Iij.max' hIij < j := (Finset.max'_lt_iff Iij hIij).mpr fun t ht ↦
        (Finset.mem_filter.mp ht).2.2
      have hmin : j ≤ (J j).min' (hJ j) := Finset.le_min' (J j) (hJ j) j fun t ht ↦
        (Finset.mem_filter.mp ht).2
      exact lt_of_lt_of_le hmax hmin
    obtain ⟨hphi, hTmem⟩ := hstep Iij (J j) hIij (hJ j) hlt_ij
    have hU : Iij ∪ J j = J i := by
      ext t
      simp only [Iij, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hit, _⟩ | hjt)
        · exact hit
        · exact le_trans hij.le hjt
      · intro hit
        rcases lt_or_ge t j with htj | hjt
        · exact Or.inl ⟨hit, htj⟩
        · exact Or.inr hjt
    have hpmul_eq : PartialSemigroup.pmulOfMemPhi hphi = γ i := by
      have h1 := nonemptyFinsetBiUnion_pmulOfMemPhi_of_lt hord hIij (hJ j) hlt_ij
      ext x
      rw [h1]
      simp only [γ, nonemptyFinsetBiUnion_finset, hU]
    rcases hTmem with ⟨hphi', hnorm_lt'⟩
    simpa only [hpmul_eq] using hnorm_lt'
  have hγ_ne : ∀ {i j : Fin K}, i ≠ j → (⟪u (γ i), u (γ j)⟫_ℂ).re ≤ ε := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (Complex.re_le_norm _).trans (hγ_off hlt).le
    · have hnorm_symm : ‖⟪u (γ i), u (γ j)⟫_ℂ‖ = ‖⟪u (γ j), u (γ i)⟫_ℂ‖ := by
        rw [← inner_conj_symm, Complex.norm_conj]
      exact (Complex.re_le_norm _).trans (hnorm_symm ▸ (hγ_off hgt).le)
  let v : H := ((K : ℂ)⁻¹) • ∑ i : Fin K, u (γ i)
  have hv_lower : ‖w‖ ^ 2 - η < (⟪v, w⟫_ℂ).re := by
    have hinner_v : ⟪v, w⟫_ℂ = ((K : ℂ)⁻¹) * ∑ i : Fin K, ⟪u (γ i), w⟫_ℂ := by
      dsimp only [v]
      rw [inner_smul_left, sum_inner]
      have hconj_inv : conj ((K : ℂ)⁻¹) = (K : ℂ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.conj_ofReal]
      rw [hconj_inv]
    have hre_v : (⟪v, w⟫_ℂ).re = (K : ℝ)⁻¹ * ∑ i : Fin K, (⟪u (γ i), w⟫_ℂ).re := by
      rw [hinner_v]
      have hinv_re : ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv_re, Complex.re_ofReal_mul, Complex.re_sum]
    have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
      ⟨⟨0, Nat.succ_le_iff.mp hK_ge1⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ _i : Fin K, (‖w‖ ^ 2 - η) < ∑ i : Fin K, (⟪u (γ i), w⟫_ℂ).re :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hγ_S₁ i
    have hsum_const : ∑ _i : Fin K, (‖w‖ ^ 2 - η) = (K : ℝ) * (‖w‖ ^ 2 - η) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_const] at hsum_lt
    rw [hre_v]
    have hmul_lt := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hK_pos)
    simpa only [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul] using hmul_lt
  have hv_cs : ‖w‖ ^ 2 - η < ‖v‖ * ‖w‖ :=
    hv_lower.trans_le (by simpa only [RCLike.re_to_complex] using re_inner_le_norm (𝕜 := ℂ) v w)
  have hv_sq_upper : ‖v‖ ^ 2 < δ / 2 := by
    have hnorm_v : ‖v‖ ^ 2 = ((K : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin K, u (γ i)‖ ^ 2 := by
      dsimp only [v]
      rw [norm_smul, mul_pow, norm_inv, Complex.norm_natCast]
    have hsum_sq : ‖∑ i : Fin K, u (γ i)‖ ^ 2 =
        ∑ i : Fin K, ∑ j : Fin K, (⟪u (γ i), u (γ j)⟫_ℂ).re := by
      have hnorm_inner :
          (⟪∑ i : Fin K, u (γ i), ∑ i : Fin K, u (γ i)⟫_ℂ).re =
            ‖∑ i : Fin K, u (γ i)‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
        simp [sq]
      rw [← hnorm_inner]
      simp only [sum_inner, inner_sum, Complex.re_sum]
      exact Finset.sum_comm
    have hterm_le : ∀ i j : Fin K,
        (⟪u (γ i), u (γ j)⟫_ℂ).re ≤ (if i = j then C ^ 2 else 0) + ε := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hre_self : (⟪u (γ i), u (γ i)⟫_ℂ).re = ‖u (γ i)‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
          simp [sq]
        have h_ite : (if i = i then C ^ 2 else 0) = C ^ 2 := by simp
        rw [h_ite, hre_self]
        have hu_nn : 0 ≤ ‖u (γ i)‖ := norm_nonneg _
        have hC_nn : 0 ≤ C := hu_nn.trans (hbdd (γ i))
        have hsq : ‖u (γ i)‖ ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith) (hbdd (γ i))
        linarith
      · simp only [hij, ↓reduceIte, zero_add]
        exact hγ_ne hij
    have hinner_bound : ∀ i : Fin K,
        ∑ j : Fin K, (⟪u (γ i), u (γ j)⟫_ℂ).re ≤ C ^ 2 + (K : ℝ) * ε := by
      intro i
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le i j).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have htotal_bound : ∑ i : Fin K, ∑ j : Fin K, (⟪u (γ i), u (γ j)⟫_ℂ).re ≤
        (K : ℝ) * C ^ 2 + (K : ℝ) ^ 2 * ε := by
      refine (Finset.sum_le_sum fun i _ ↦ hinner_bound i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hnorm_v, hsum_sq]
    have hdiv_bound : ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * C ^ 2 + (K : ℝ) ^ 2 * ε) =
        C ^ 2 / (K : ℝ) + ε := by
      field_simp [hK_pos.ne']
    have hv_le : ((K : ℝ)⁻¹) ^ 2 * ∑ i : Fin K, ∑ j : Fin K, (⟪u (γ i), u (γ j)⟫_ℂ).re ≤
        C ^ 2 / (K : ℝ) + ε := by
      calc
        ((K : ℝ)⁻¹) ^ 2 * ∑ i : Fin K, ∑ j : Fin K, (⟪u (γ i), u (γ j)⟫_ℂ).re
          ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * C ^ 2 + (K : ℝ) ^ 2 * ε) :=
            mul_le_mul_of_nonneg_left htotal_bound (sq_nonneg _)
        _ = C ^ 2 / (K : ℝ) + ε := hdiv_bound
    dsimp only [ε] at hv_le
    linarith
  dsimp only [η] at hv_cs
  nlinarith [sq_nonneg (‖w‖ - ‖v‖)]

end IPVanDerCorput

/-! ### 5. Concrete Nontrivial and Sharpness Witnesses -/

section Witnesses

open scoped Hindman.UltrafilterPartialSemigroup

/-- Nontrivial orthogonal projection witness and negative sharpness witnesses on
`EuclideanSpace ℂ (Fin 2)` for `Dynamics.isSelfAdjoint_of_mul_self_of_norm_le_one`:
1. `P = rankOne ℂ e₀ e₀` satisfies `P ≠ 0`, `P ≠ 1`, `P * P = P`, `‖P‖ ≤ 1`, and `IsSelfAdjoint P`.
2. `N = rankOne ℂ e₀ e₁` satisfies `‖N‖ ≤ 1`, `N * N ≠ N`, and `¬ IsSelfAdjoint N`.
3. `Q = rankOne ℂ e₀ (e₀ + e₁)` satisfies `Q * Q = Q`, `¬ ‖Q‖ ≤ 1`, and `¬ IsSelfAdjoint Q`. -/
private theorem exists_isSelfAdjoint_projection_and_nonSelfAdjoint_witnesses :
    (∃ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      P ≠ 0 ∧ P ≠ 1 ∧ P * P = P ∧ ‖P‖ ≤ 1 ∧ IsSelfAdjoint P) ∧
    (∃ N : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖N‖ ≤ 1 ∧ N * N ≠ N ∧ ¬ IsSelfAdjoint N) ∧
    (∃ Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Q * Q = Q ∧ ¬ ‖Q‖ ≤ 1 ∧ ¬ IsSelfAdjoint Q) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have horth : Orthonormal ℂ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℂ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_norm : ‖e₀‖ = 1 := horth.norm_eq_one 0
  have he₁_norm : ‖e₁‖ = 1 := horth.norm_eq_one 1
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₀_norm]
    norm_num
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₁_norm]
    norm_num
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := horth.inner_eq_zero (by decide)
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, he₀₁, map_zero]
  let P := InnerProductSpace.rankOne ℂ e₀ e₀
  let N := InnerProductSpace.rankOne ℂ e₀ e₁
  let Q := InnerProductSpace.rankOne ℂ e₀ (e₀ + e₁)
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hPe₀ : P e₀ = 0 := by
      have h0e := congrFun (congrArg DFunLike.coe h0) e₀
      exact h0e
    have hval : P e₀ = e₀ := by
      simp only [P, InnerProductSpace.rankOne_apply, he₀₀, one_smul]
    have heq : e₀ = 0 := hval.symm.trans hPe₀
    have hn := congrArg norm heq
    rw [he₀_norm, norm_zero] at hn
    norm_num at hn
  have hP_ne1 : P ≠ 1 := by
    intro h1
    have hPe₁ : P e₁ = e₁ := by
      have h1e := congrFun (congrArg DFunLike.coe h1) e₁
      exact h1e
    have hval : P e₁ = 0 := by
      simp only [P, InnerProductSpace.rankOne_apply, he₀₁, zero_smul]
    have heq : (0 : EuclideanSpace ℂ (Fin 2)) = e₁ := hval.symm.trans hPe₁
    have hn := congrArg norm heq
    rw [he₁_norm, norm_zero] at hn
    norm_num at hn
  have hP_idem : P * P = P := by
    apply ContinuousLinearMap.ext
    intro x
    change P (P x) = P x
    dsimp only [P]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀, mul_one]
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    dsimp only [P]
    rw [InnerProductSpace.rankOne_apply, norm_smul, he₀_norm, mul_one]
    exact (norm_inner_le_norm e₀ x).trans (by rw [he₀_norm, one_mul])
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_of_mul_self_of_norm_le_one hP_idem hP_norm
  have hN_norm : ‖N‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    dsimp only [N]
    rw [InnerProductSpace.rankOne_apply, norm_smul, he₀_norm, mul_one]
    exact (norm_inner_le_norm e₁ x).trans (by rw [he₁_norm, one_mul])
  have hN_idem : N * N ≠ N := by
    intro hidem
    have h1 := ContinuousLinearMap.ext_iff.mp hidem e₁
    change N (N e₁) = N e₁ at h1
    dsimp only [N] at h1
    simp only [InnerProductSpace.rankOne_apply, he₁₁, one_smul, he₁₀, zero_smul] at h1
    have hn := congrArg norm h1
    rw [norm_zero, he₀_norm] at hn
    norm_num at hn
  have hN_sa : ¬ IsSelfAdjoint N := by
    intro hsa
    have hsymm := hsa.isSymmetric e₁ e₀
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, he₁₁, one_smul,
      he₀₀, he₁₀, zero_smul, inner_zero_right, N] at hsymm
    norm_num at hsymm
  have hQ_idem : Q * Q = Q := by
    apply ContinuousLinearMap.ext
    intro x
    change Q (Q x) = Q x
    dsimp only [Q]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, inner_add_left, he₀₀, he₁₀,
      add_zero, mul_one]
  have hQ_norm : ¬ ‖Q‖ ≤ 1 := by
    intro hle
    have h1 := (Q.le_opNorm (e₀ + e₁)).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    have hQval : Q (e₀ + e₁) = (2 : ℂ) • e₀ := by
      simp only [Q, InnerProductSpace.rankOne_apply, inner_add_left, inner_add_right, he₀₀, he₀₁,
        he₁₀, he₁₁, add_zero, zero_add]
      norm_num
    have hLHS : ‖Q (e₀ + e₁)‖ = 2 := by
      rw [hQval, norm_smul, he₀_norm, mul_one]
      norm_num
    have hRHS_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ), he₀_norm, he₁_norm, he₀₁, map_zero, mul_zero]
      norm_num
    have hsq : ‖Q (e₀ + e₁)‖ ^ 2 ≤ (1 * ‖e₀ + e₁‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (Q (e₀ + e₁)), norm_nonneg (e₀ + e₁)]) h1
    rw [hLHS, one_mul, hRHS_sq] at hsq
    norm_num at hsq
  have hQ_sa : ¬ IsSelfAdjoint Q := by
    intro hsa
    have hsymm := hsa.isSymmetric e₁ e₀
    simp only [ContinuousLinearMap.coe_coe, Q, InnerProductSpace.rankOne_apply, inner_add_left,
      he₀₁, he₁₁, zero_add, one_smul, he₀₀, he₁₀, add_zero] at hsymm
    norm_num at hsymm
  exact ⟨⟨P, hP_ne0, hP_ne1, hP_idem, hP_norm, hP_sa⟩,
    ⟨N, hN_norm, hN_idem, hN_sa⟩, ⟨Q, hQ_idem, hQ_norm, hQ_sa⟩⟩

/-- Nontrivial witness and sharpness witness for
`PaperLib.Dynamics.weakIPLim_eq_zero_of_ipVanDerCorput`:
for an idempotent ultrafilter `q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ)`,
1. the unit-norm orthogonal shift `α ↦ lp.single 2 α.finset.card (1 : ℂ)` in
   `lp (fun _ : ℕ ↦ ℂ) 2` has `‖u α‖ = 1` for all `α` yet `weakIPLim q u = 0`;
2. the constant unit-norm vector `α ↦ lp.single 2 0 (1 : ℂ)` fails the correlation hypothesis
   and has `weakIPLim q u₀ ≠ 0`. -/
private theorem exists_ipVanDerCorput_weakIPLim_eq_zero_witnesses :
    ∃ q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ),
      PartialSemigroup.pmul q q = some q ∧
      (∃ u : PartialSemigroup.NonemptyFinset ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ α, ‖u α‖ = 1) ∧
        (∀ δ (τ : PartialSemigroup.NonemptyFinset ℕ) (h : τ ∈ PartialSemigroup.phi δ),
          ⟪u (PartialSemigroup.pmulOfMemPhi h), u τ⟫_ℂ = 0) ∧
        weakIPLim q u = 0) ∧
      (∃ u₀ : PartialSemigroup.NonemptyFinset ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ α, ‖u₀ α‖ = 1) ∧
        ¬ (∀ ε > 0, {δ : PartialSemigroup.NonemptyFinset ℕ |
          {τ : PartialSemigroup.NonemptyFinset ℕ |
            ∃ h : τ ∈ PartialSemigroup.phi δ,
              ‖⟪u₀ (PartialSemigroup.pmulOfMemPhi h), u₀ τ⟫_ℂ‖ < ε} ∈ q} ∈ q) ∧
        weakIPLim q u₀ ≠ 0) := by
  obtain ⟨q, hq_delta, hq_idem⟩ :=
    Hindman.UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet
      (PartialSemigroup.NonemptyFinset ℕ)
  have hnorm_single : ∀ k : ℕ, ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)‖ = 1 := by
    intro k
    have hp : (0 : ENNReal) < 2 := by norm_num
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) hp k (1 : ℂ), norm_one]
  let u : PartialSemigroup.NonemptyFinset ℕ → lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun α ↦ lp.single 2 α.finset.card (1 : ℂ)
  have hu_norm : ∀ α, ‖u α‖ = 1 := fun α ↦ hnorm_single α.finset.card
  have hu_orth : ∀ δ (τ : PartialSemigroup.NonemptyFinset ℕ) (h : τ ∈ PartialSemigroup.phi δ),
      ⟪u (PartialSemigroup.pmulOfMemPhi h), u τ⟫_ℂ = 0 := by
    intro δ τ hτ
    have hcard_ne : (PartialSemigroup.pmulOfMemPhi hτ).finset.card ≠ τ.finset.card := by
      rw [PartialSemigroup.NonemptyFinset.card_pmulOfMemPhi hτ]
      have hpos : 0 < δ.finset.card := Finset.card_pos.mpr δ.nonempty
      omega
    have hcoord : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 τ.finset.card (1 : ℂ))
        (PartialSemigroup.pmulOfMemPhi hτ).finset.card = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 τ.finset.card (1 : ℂ) hcard_ne
    dsimp only [u]
    rw [lp.inner_single_left]
    change ⟪(1 : ℂ), (lp.single (E := fun _ : ℕ ↦ ℂ) 2 τ.finset.card (1 : ℂ))
      (PartialSemigroup.pmulOfMemPhi hτ).finset.card⟫_ℂ = 0
    rw [hcoord, inner_zero_right]
  have hu_corr : ∀ ε > 0, {δ : PartialSemigroup.NonemptyFinset ℕ |
      {τ : PartialSemigroup.NonemptyFinset ℕ |
        ∃ h : τ ∈ PartialSemigroup.phi δ,
          ‖⟪u (PartialSemigroup.pmulOfMemPhi h), u τ⟫_ℂ‖ < ε} ∈ q} ∈ q := by
    intro ε hε
    refine Filter.mem_of_superset Filter.univ_mem fun δ _ ↦ ?_
    refine Filter.mem_of_superset ((Hindman.mem_deltaSet_iff _).mp hq_delta δ) fun τ hτ ↦ ?_
    refine ⟨hτ, ?_⟩
    simpa only [hu_orth δ τ hτ, norm_zero] using hε
  have hu_lim : weakIPLim q u = 0 :=
    weakIPLim_eq_zero_of_ipVanDerCorput hq_delta hq_idem (fun α ↦ (hu_norm α).le) hu_corr
  let u₀ : PartialSemigroup.NonemptyFinset ℕ → lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun _ ↦ lp.single 2 0 (1 : ℂ)
  have hu₀_norm : ∀ α, ‖u₀ α‖ = 1 := fun _ ↦ hnorm_single 0
  have hu₀_ne : weakIPLim q u₀ ≠ 0 := by
    dsimp only [u₀]
    rw [weakIPLim_const]
    intro h0
    have hn := congrArg norm h0
    rw [hnorm_single 0, norm_zero] at hn
    norm_num at hn
  have hu₀_fail : ¬ (∀ ε > 0, {δ : PartialSemigroup.NonemptyFinset ℕ |
      {τ : PartialSemigroup.NonemptyFinset ℕ |
        ∃ h : τ ∈ PartialSemigroup.phi δ,
          ‖⟪u₀ (PartialSemigroup.pmulOfMemPhi h), u₀ τ⟫_ℂ‖ < ε} ∈ q} ∈ q) :=
    fun hcorr ↦ hu₀_ne (weakIPLim_eq_zero_of_ipVanDerCorput hq_delta hq_idem
      (fun α ↦ (hu₀_norm α).le) hcorr)
  exact ⟨q, hq_delta, hq_idem, ⟨u, hu_norm, hu_orth, hu_lim⟩, ⟨u₀, hu₀_norm, hu₀_fail, hu₀_ne⟩⟩

end Witnesses

end PaperLib.Dynamics
