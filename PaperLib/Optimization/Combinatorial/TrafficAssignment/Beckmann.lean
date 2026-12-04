module

public import PaperLib.Optimization.Combinatorial.TrafficAssignment.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Beckmann Potential Functions, Convexity, and Variational Derivative

Beckmann potential integration and first-order optimality theory for static multi-commodity
traffic assignment, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Link potentials**: `beckmannLinkPotential costFn e x = ∫ y in (0 : ℝ)..x, costFn e y`,
   continuity on `[0, ∞)` under `ContinuousOn (costFn e) (Set.Ici 0)`, the exact integral
   first-order monotonicity inequality `mul_sub_le_beckmannLinkPotential_sub` (and strict `<`
   counterpart `mul_sub_lt_beckmannLinkPotential_sub`), and convexity / strict convexity on
   `[0, ∞)`.
2. **Beckmann objective and directional variational derivative**: `beckmannObj`, continuity
   and convexity on nonnegative link flows and on `feasiblePathFlowSet`, summed first-order
   inequalities, the right-directional slope limit along feasible segments `h + ε • (h' - h)`, and
   variational inequality satisfied by every feasible Beckmann minimizer.

## Main definitions

* `PaperLib.TrafficAssignment.beckmannLinkPotential`,
  `PaperLib.TrafficAssignment.beckmannObj`.

## Main results

* `PaperLib.TrafficAssignment.beckmannLinkPotential_def`,
  `PaperLib.TrafficAssignment.beckmannLinkPotential_zero`,
  `PaperLib.TrafficAssignment.continuousOn_beckmannLinkPotential_Ici`,
  `PaperLib.TrafficAssignment.mul_sub_le_beckmannLinkPotential_sub`,
  `PaperLib.TrafficAssignment.mul_sub_lt_beckmannLinkPotential_sub`,
  `PaperLib.TrafficAssignment.convexOn_beckmannLinkPotential_Ici`,
  `PaperLib.TrafficAssignment.strictConvexOn_beckmannLinkPotential_Ici`,
  `PaperLib.TrafficAssignment.tendsto_beckmannLinkPotential_segment_slope`.
* `PaperLib.TrafficAssignment.beckmannObj_def`,
  `PaperLib.TrafficAssignment.beckmannObj_zero`,
  `PaperLib.TrafficAssignment.continuousOn_beckmannObj`,
  `PaperLib.TrafficAssignment.continuousOn_beckmannObj_inducedLinkFlow`,
  `PaperLib.TrafficAssignment.convexOn_beckmannObj`,
  `PaperLib.TrafficAssignment.convexOn_beckmannObj_inducedLinkFlow`,
  `PaperLib.TrafficAssignment.sum_cost_mul_sub_le_beckmannObj_sub`,
  `PaperLib.TrafficAssignment.sum_cost_mul_sub_lt_beckmannObj_sub`,
  `PaperLib.TrafficAssignment.tendsto_beckmannObj_segment_slope`,
  `PaperLib.TrafficAssignment.variationalInequality_of_isMinOn_beckmannObj`.

## References

* M. Beckmann, C. B. McGuire, and C. B. Winsten, *Studies in the Economics of Transportation*,
  Yale University Press, New Haven, CT, 1956.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, ISBN 978-0-521-83378-3.
* G. Carlier, C. Jimenez, and F. Santambrogio, "Optimal Transportation with Traffic Congestion
  and Wardrop Equilibria," *SIAM Journal on Control and Optimization* **47** (2008), 1330–1350,
  `doi:10.1137/060672832`.
* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, `doi:10.1007/b97544`, ISBN 9780387955810.
* D. Paccagnan, B. Gentile, F. Parise, M. Kamgarpour, and J. Lygeros, "Nash and Wardrop
  Equilibria in Aggregative Games With Coupling Constraints," *IEEE Transactions on Automatic
  Control* **64** (2018), 1373–1388, `doi:10.1109/tac.2018.2849946`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`, ISBN 0-691-08069-0.

## Tags

traffic assignment, Beckmann potential, convexity, variational inequality
-/

public section

namespace PaperLib.TrafficAssignment

open Filter Finset MeasureTheory TauCeti
open scoped Topology

/-! ### Link Beckmann potentials, continuity, monotonicity inequalities, and convexity -/

section LinkPotential

variable {V : Type*} {Q : V → V → Type*}

/-- Beckmann link potential `∫ y in (0 : ℝ)..x, costFn e y` of an arrow `e : Q u v`. -/
@[expose]
noncomputable def beckmannLinkPotential (costFn : Assignment Q (ℝ → ℝ)) {u v : V} (e : Q u v)
    (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, costFn e y

/-- Definitional unfolding of `PaperLib.TrafficAssignment.beckmannLinkPotential`. -/
theorem beckmannLinkPotential_def (costFn : Assignment Q (ℝ → ℝ)) {u v : V} (e : Q u v)
    (x : ℝ) :
    beckmannLinkPotential costFn e x = ∫ y in (0 : ℝ)..x, costFn e y := rfl

/-- The Beckmann link potential vanishes at zero flow. -/
@[simp, grind =]
theorem beckmannLinkPotential_zero (costFn : Assignment Q (ℝ → ℝ)) {u v : V} (e : Q u v) :
    beckmannLinkPotential costFn e 0 = 0 := by
  rw [beckmannLinkPotential_def, intervalIntegral.integral_same]

private lemma intervalIntegrable_of_continuousOn_Ici {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  refine (hf.mono fun y hy ↦ ?_).intervalIntegrable
  exact le_trans (le_min ha hb) hy.1

/-- Continuity of `beckmannLinkPotential costFn e` on `[0, ∞)` whenever `costFn e` is continuous
on `[0, ∞)`. -/
theorem continuousOn_beckmannLinkPotential_Ici {costFn : Assignment Q (ℝ → ℝ)} {u v : V}
    (e : Q u v) (hc : ContinuousOn (costFn e) (Set.Ici 0)) :
    ContinuousOn (beckmannLinkPotential costFn e) (Set.Ici 0) := by
  intro x hx
  have h0x1 : (0 : ℝ) ≤ x + 1 := by linarith [Set.mem_Ici.mp hx]
  have hcont : ContinuousOn (beckmannLinkPotential costFn e) (Set.uIcc 0 (x + 1)) := by
    have hfun : beckmannLinkPotential costFn e = fun t ↦ ∫ y in (0 : ℝ)..t, costFn e y :=
      funext fun t ↦ beckmannLinkPotential_def costFn e t
    rw [hfun]
    have hsub : Set.uIcc 0 (x + 1) ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le h0x1]
      exact fun y hy ↦ hy.1
    exact intervalIntegral.continuousOn_primitive_interval (hc.mono hsub).integrableOn_Icc
  have hmem : Set.uIcc 0 (x + 1) ∈ 𝓝[Set.Ici 0] x := by
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : x < x + 1))) fun y hy ↦ ?_
    rw [Set.uIcc_of_le h0x1]
    exact ⟨hy.1, hy.2.le⟩
  have hx_mem : x ∈ Set.uIcc 0 (x + 1) := by
    rw [Set.uIcc_of_le h0x1]
    exact ⟨hx, by linarith⟩
  exact (hcont x hx_mem).mono_of_mem_nhdsWithin hmem

/-- **Integral first-order monotonicity inequality for Beckmann link potentials.** When `costFn e`
is continuous and monotone nondecreasing on `[0, ∞)`, for all `a, b ≥ 0`,
`(b - a) * costFn e a ≤ beckmannLinkPotential costFn e b - beckmannLinkPotential costFn e a`. -/
theorem mul_sub_le_beckmannLinkPotential_sub {costFn : Assignment Q (ℝ → ℝ)} {u v : V}
    (e : Q u v) (hc : ContinuousOn (costFn e) (Set.Ici 0))
    (hm : MonotoneOn (costFn e) (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b - a) * costFn e a ≤
      beckmannLinkPotential costFn e b - beckmannLinkPotential costFn e a := by
  have h0a := intervalIntegrable_of_continuousOn_Ici hc le_rfl ha
  have h0b := intervalIntegrable_of_continuousOn_Ici hc le_rfl hb
  have hab := intervalIntegrable_of_continuousOn_Ici hc ha hb
  rw [beckmannLinkPotential_def, beckmannLinkPotential_def,
    intervalIntegral.integral_interval_sub_left h0b h0a]
  have hconst : (b - a) * costFn e a = ∫ _ in a..b, costFn e a := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  rcases le_total a b with h | h
  · refine intervalIntegral.integral_mono_on h intervalIntegrable_const hab fun y hy ↦ ?_
    exact hm ha (le_trans ha hy.1) hy.1
  · rw [intervalIntegral.integral_symm b a (f := fun _ ↦ costFn e a),
      intervalIntegral.integral_symm b a (f := costFn e), neg_le_neg_iff]
    refine intervalIntegral.integral_mono_on h hab.symm intervalIntegrable_const fun y hy ↦ ?_
    exact hm (le_trans hb hy.1) ha hy.2

/-- **Strict integral first-order monotonicity inequality.** Under strict monotonicity of
`costFn e` on `[0, ∞)`, `(b - a) * costFn e a < beckmannLinkPotential costFn e b -
beckmannLinkPotential costFn e a` whenever `0 ≤ a`, `0 ≤ b`, and `a ≠ b`. -/
theorem mul_sub_lt_beckmannLinkPotential_sub {costFn : Assignment Q (ℝ → ℝ)} {u v : V}
    (e : Q u v) (hc : ContinuousOn (costFn e) (Set.Ici 0))
    (hsm : StrictMonoOn (costFn e) (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : a ≠ b) :
    (b - a) * costFn e a <
      beckmannLinkPotential costFn e b - beckmannLinkPotential costFn e a := by
  have h0a := intervalIntegrable_of_continuousOn_Ici hc le_rfl ha
  have h0b := intervalIntegrable_of_continuousOn_Ici hc le_rfl hb
  rw [beckmannLinkPotential_def, beckmannLinkPotential_def,
    intervalIntegral.integral_interval_sub_left h0b h0a]
  have hconst : (b - a) * costFn e a = ∫ _ in a..b, costFn e a := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  rcases lt_or_gt_of_ne hne with h | h
  · refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h
      continuousOn_const (hc.mono fun y hy ↦ le_trans ha hy.1)
      (fun y hy ↦ hsm.monotoneOn ha (le_trans ha hy.1.le) hy.1.le)
      ⟨b, ⟨h.le, le_rfl⟩, hsm ha hb h⟩
  · rw [intervalIntegral.integral_symm b a (f := fun _ ↦ costFn e a),
      intervalIntegral.integral_symm b a (f := costFn e), neg_lt_neg_iff]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h
      (hc.mono fun y hy ↦ le_trans hb hy.1) continuousOn_const
      (fun y hy ↦ hsm.monotoneOn (le_trans hb hy.1.le) ha hy.2)
      ⟨b, ⟨le_rfl, h.le⟩, hsm hb ha h⟩

/-- Convexity of `beckmannLinkPotential costFn e` on `[0, ∞)` when `costFn e` is continuous and
monotone nondecreasing on `[0, ∞)`. -/
theorem convexOn_beckmannLinkPotential_Ici {costFn : Assignment Q (ℝ → ℝ)} {u v : V}
    (e : Q u v) (hc : ContinuousOn (costFn e) (Set.Ici 0))
    (hm : MonotoneOn (costFn e) (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) (beckmannLinkPotential costFn e) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have h1 := mul_sub_le_beckmannLinkPotential_sub e hc hm hz hx
  have h2 := mul_sub_le_beckmannLinkPotential_sub e hc hm hz hy
  have hlhs : a * ((x - z) * costFn e z) + b * ((y - z) * costFn e z) = 0 := by
    have hz' : a * x + b * y = z := rfl
    calc a * ((x - z) * costFn e z) + b * ((y - z) * costFn e z)
        = (a * x + b * y - (a + b) * z) * costFn e z := by ring
      _ = 0 := by rw [hz', hab]; ring
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  have hsum_F : a * beckmannLinkPotential costFn e z + b * beckmannLinkPotential costFn e z =
      beckmannLinkPotential costFn e z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of `beckmannLinkPotential costFn e` on `[0, ∞)` when `costFn e` is
continuous and strictly monotone on `[0, ∞)`. -/
theorem strictConvexOn_beckmannLinkPotential_Ici {costFn : Assignment Q (ℝ → ℝ)} {u v : V}
    (e : Q u v) (hc : ContinuousOn (costFn e) (Set.Ici 0))
    (hsm : StrictMonoOn (costFn e) (Set.Ici 0)) :
    StrictConvexOn ℝ (Set.Ici 0) (beckmannLinkPotential costFn e) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  have hzx : z ≠ x := fun h ↦ hxy <| mul_left_cancel₀ hb.ne' <| by
    have hz' : a * x + b * y = z := rfl
    linarith [show (a + b) * x = x by rw [hab, one_mul]]
  have hzy : z ≠ y := fun h ↦ hxy <| (mul_left_cancel₀ ha.ne' <| by
    have hz' : a * x + b * y = z := rfl
    linarith [show (a + b) * y = y by rw [hab, one_mul]]).symm
  have h1 := mul_lt_mul_of_pos_left (mul_sub_lt_beckmannLinkPotential_sub e hc hsm hz hx hzx) ha
  have h2 := mul_lt_mul_of_pos_left (mul_sub_lt_beckmannLinkPotential_sub e hc hsm hz hy hzy) hb
  have hlhs : a * ((x - z) * costFn e z) + b * ((y - z) * costFn e z) = 0 := by
    have hz' : a * x + b * y = z := rfl
    calc a * ((x - z) * costFn e z) + b * ((y - z) * costFn e z)
        = (a * x + b * y - (a + b) * z) * costFn e z := by ring
      _ = 0 := by rw [hz', hab]; ring
  have hsum_F : a * beckmannLinkPotential costFn e z + b * beckmannLinkPotential costFn e z =
      beckmannLinkPotential costFn e z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Right-directional difference quotient limit of a Beckmann link potential along a segment inside
`[0, ∞)`: `(F(a + ε(b - a)) - F(a)) / ε → costFn e a * (b - a)` as `ε → 0⁺`. -/
theorem tendsto_beckmannLinkPotential_segment_slope {costFn : Assignment Q (ℝ → ℝ)} {u v : V}
    (e : Q u v) (hc : ContinuousOn (costFn e) (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    Tendsto
      (fun ε : ℝ ↦ (beckmannLinkPotential costFn e (a + ε * (b - a)) -
        beckmannLinkPotential costFn e a) / ε)
      (𝓝[>] 0) (𝓝 (costFn e a * (b - a))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hδ' : 0 < δ / (|b - a| + 1) := div_pos hδ (by positivity)
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.mp (hc a ha) (δ / (|b - a| + 1)) hδ'
  refine ⟨min 1 (η / (|b - a| + 1)), lt_min zero_lt_one (div_pos hη (by positivity)),
    fun ε hε_pos hε_lt ↦ ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
  have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
  have hεη : ε * (|b - a| + 1) < η := by
    have h1 : ε < η / (|b - a| + 1) := lt_of_lt_of_le hε_lt (min_le_right _ _)
    exact (lt_div_iff₀ (by positivity)).mp h1
  have haε : 0 ≤ a + ε * (b - a) := by
    have heq : a + ε * (b - a) = (1 - ε) * a + ε * b := by ring
    rw [heq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) ha) (mul_nonneg hε_pos.le hb)
  have h0a := intervalIntegrable_of_continuousOn_Ici hc le_rfl ha
  have h0aε := intervalIntegrable_of_continuousOn_Ici hc le_rfl haε
  have haaε := intervalIntegrable_of_continuousOn_Ici hc ha haε
  have hsub : beckmannLinkPotential costFn e (a + ε * (b - a)) -
      beckmannLinkPotential costFn e a = ∫ y in a..(a + ε * (b - a)), costFn e y := by
    rw [beckmannLinkPotential_def, beckmannLinkPotential_def,
      intervalIntegral.integral_interval_sub_left h0aε h0a]
  have hconst : costFn e a * (b - a) = (∫ _ in a..(a + ε * (b - a)), costFn e a) / ε := by
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    field_simp [hε_pos.ne']
  rw [Real.dist_eq, hsub, hconst, ← sub_div,
    ← intervalIntegral.integral_sub haaε intervalIntegrable_const, abs_div, abs_of_pos hε_pos]
  have hbound : ∀ y ∈ Set.uIoc a (a + ε * (b - a)),
      ‖costFn e y - costFn e a‖ ≤ δ / (|b - a| + 1) := by
    intro y hy
    have hy_uIcc := Set.uIoc_subset_uIcc hy
    have hy0 : 0 ≤ y := le_trans (le_min ha haε) hy_uIcc.1
    have hya : dist y a < η := by
      rw [Real.dist_eq]
      have hle : |y - a| ≤ ε * |b - a| := by
        rw [abs_sub_le_iff]
        rcases le_total a (a + ε * (b - a)) with h | h
        · rw [Set.uIcc_of_le h] at hy_uIcc
          have hba : 0 ≤ b - a := nonneg_of_mul_nonneg_right (by linarith) hε_pos
          rw [abs_of_nonneg hba]
          exact ⟨by linarith [hy_uIcc.2], by linarith [hy_uIcc.1, mul_nonneg hε_pos.le hba]⟩
        · rw [Set.uIcc_of_ge h] at hy_uIcc
          have hba : b - a ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hε_pos
          rw [abs_of_nonpos hba]
          exact ⟨by linarith [hy_uIcc.2, mul_nonneg hε_pos.le (neg_nonneg.mpr hba)],
            by linarith [hy_uIcc.1]⟩
      exact lt_of_le_of_lt
        (hle.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε_pos.le))
        hεη
    exact (hcont hy0 hya).le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_mul, abs_of_pos hε_pos] at hint
  have hdiv : |∫ y in a..(a + ε * (b - a)), (costFn e y - costFn e a)| / ε ≤
      (δ / (|b - a| + 1)) * |b - a| := by
    rw [div_le_iff₀ hε_pos]
    exact hint.trans_eq (by ring)
  refine lt_of_le_of_lt hdiv ?_
  calc (δ / (|b - a| + 1)) * |b - a|
      = δ * (|b - a| / (|b - a| + 1)) := by ring
    _ < δ * 1 := by
        refine mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr ?_) hδ
        linarith
    _ = δ := mul_one δ

end LinkPotential

/-! ### Total Beckmann objective and directional variational inequality -/

section BeckmannObjective

variable {V ι : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Total Beckmann potential objective `∑ u v e, ∫ y in (0 : ℝ)..x e, costFn e y`. -/
@[expose]
noncomputable def beckmannObj (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ e : Q u v, beckmannLinkPotential costFn e (x e)

/-- Definitional unfolding of `PaperLib.TrafficAssignment.beckmannObj`. -/
theorem beckmannObj_def (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) :
    beckmannObj costFn x = ∑ u, ∑ v, ∑ e : Q u v, beckmannLinkPotential costFn e (x e) := rfl

/-- The Beckmann objective vanishes at zero link flow. -/
@[simp, grind =]
theorem beckmannObj_zero (costFn : Assignment Q (ℝ → ℝ)) :
    beckmannObj costFn 0 = 0 := by
  simp [beckmannObj_def]

/-- Continuity of `beckmannObj costFn` on nonnegative link assignments `{x | 0 ≤ x}`. -/
theorem continuousOn_beckmannObj {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0)) :
    ContinuousOn (beckmannObj costFn) {x : Assignment Q ℝ | 0 ≤ x} := by
  have hfun : beckmannObj costFn =
      fun x ↦ ∑ u, ∑ v, ∑ e : Q u v, beckmannLinkPotential costFn e (x e) :=
    funext fun x ↦ beckmannObj_def costFn x
  rw [hfun]
  refine continuousOn_finsetSum _ fun u _ ↦ continuousOn_finsetSum _ fun v _ ↦
    continuousOn_finsetSum _ fun e _ ↦ ?_
  have he : Continuous (fun x : Assignment Q ℝ ↦ x e) :=
    (continuous_apply e).comp
      ((@continuous_apply V (fun v ↦ Q u v → ℝ) _ v).comp
        (@continuous_apply V (fun u ↦ ∀ ⦃v : V⦄, Q u v → ℝ) _ u))
  exact (continuousOn_beckmannLinkPotential_Ici e (hc u v e)).comp he.continuousOn
    fun x hx ↦ hx u v e

/-- Continuity of `beckmannObj costFn ∘ inducedLinkFlow` on `feasiblePathFlowSet Q s t d`. -/
theorem continuousOn_beckmannObj_inducedLinkFlow [Fintype ι] {costFn : Assignment Q (ℝ → ℝ)}
    (s t : ι → V) (d : ι → ℝ)
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0)) :
    ContinuousOn (beckmannObj costFn ∘ inducedLinkFlow) (feasiblePathFlowSet Q s t d) :=
  (continuousOn_beckmannObj hc).comp continuous_inducedLinkFlow.continuousOn
    fun _ hh ↦ inducedLinkFlow_nonneg (mem_feasiblePathFlowSet_iff.mp hh).nonneg

/-- Convexity of `beckmannObj costFn` on nonnegative link assignments `{x | 0 ≤ x}` when each
link latency is continuous and monotone nondecreasing on `[0, ∞)`. -/
theorem convexOn_beckmannObj {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    (hm : ∀ u v (e : Q u v), MonotoneOn (costFn e) (Set.Ici 0)) :
    ConvexOn ℝ {x : Assignment Q ℝ | 0 ≤ x} (beckmannObj costFn) := by
  refine ⟨fun x hx y hy a b ha hb _ u v e ↦
    add_nonneg (mul_nonneg ha (hx u v e)) (mul_nonneg hb (hy u v e)), ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [beckmannObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    Finset.sum_le_sum fun e _ ↦ ?_
  exact (convexOn_beckmannLinkPotential_Ici e (hc u v e) (hm u v e)).2
    (hx u v e) (hy u v e) ha hb hab

/-- Convexity of `beckmannObj costFn ∘ inducedLinkFlow` on `feasiblePathFlowSet Q s t d`. -/
theorem convexOn_beckmannObj_inducedLinkFlow [Fintype ι] {costFn : Assignment Q (ℝ → ℝ)}
    (s t : ι → V) (d : ι → ℝ)
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    (hm : ∀ u v (e : Q u v), MonotoneOn (costFn e) (Set.Ici 0)) :
    ConvexOn ℝ (feasiblePathFlowSet Q s t d) (beckmannObj costFn ∘ inducedLinkFlow) := by
  refine ⟨convex_feasiblePathFlowSet s t d, fun h₁ hh₁ h₂ hh₂ a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, inducedLinkFlow_smul_add_smul]
  exact (convexOn_beckmannObj hc hm).2
    (inducedLinkFlow_nonneg (mem_feasiblePathFlowSet_iff.mp hh₁).nonneg)
    (inducedLinkFlow_nonneg (mem_feasiblePathFlowSet_iff.mp hh₂).nonneg) ha hb hab

/-- Summed first-order monotonicity inequality for `beckmannObj`: for nonnegative link flows `x`
and `y`, `∑ u v e, costFn e (x e) * (y e - x e) ≤ beckmannObj costFn y - beckmannObj costFn x`.
-/
theorem sum_cost_mul_sub_le_beckmannObj_sub {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    (hm : ∀ u v (e : Q u v), MonotoneOn (costFn e) (Set.Ici 0))
    {x y : Assignment Q ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ u, ∑ v, ∑ e : Q u v, costFn e (x e) * (y e - x e) ≤
      beckmannObj costFn y - beckmannObj costFn x := by
  rw [beckmannObj_def, beckmannObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [mul_comm]
  exact mul_sub_le_beckmannLinkPotential_sub e (hc u v e) (hm u v e) (hx u v e) (hy u v e)

/-- Strict summed first-order monotonicity inequality for `beckmannObj` when every link latency is
strictly monotone on `[0, ∞)` and `x ≠ y`. -/
theorem sum_cost_mul_sub_lt_beckmannObj_sub {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    (hsm : ∀ u v (e : Q u v), StrictMonoOn (costFn e) (Set.Ici 0))
    {x y : Assignment Q ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    ∑ u, ∑ v, ∑ e : Q u v, costFn e (x e) * (y e - x e) <
      beckmannObj costFn y - beckmannObj costFn x := by
  have hex : ∃ u₀ v₀, ∃ e₀ : Q u₀ v₀, x e₀ ≠ y e₀ := by
    by_contra h
    push Not at h
    exact hne (by funext u v e; exact h u v e)
  obtain ⟨u₀, v₀, e₀, hne₀⟩ := hex
  have hle_e : ∀ u v (e : Q u v),
      costFn e (x e) * (y e - x e) ≤
        beckmannLinkPotential costFn e (y e) - beckmannLinkPotential costFn e (x e) :=
    fun u v e ↦ by
      rw [mul_comm]
      exact mul_sub_le_beckmannLinkPotential_sub e (hc u v e) (hsm u v e).monotoneOn
        (hx u v e) (hy u v e)
  have hlt_e₀ : costFn e₀ (x e₀) * (y e₀ - x e₀) <
      beckmannLinkPotential costFn e₀ (y e₀) - beckmannLinkPotential costFn e₀ (x e₀) := by
    rw [mul_comm]
    exact mul_sub_lt_beckmannLinkPotential_sub e₀ (hc u₀ v₀ e₀) (hsm u₀ v₀ e₀)
      (hx u₀ v₀ e₀) (hy u₀ v₀ e₀) hne₀
  rw [beckmannObj_def, beckmannObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ ↦ hle_e u v e
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun e _ ↦ hle_e u₀ v e
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_lt_sum (fun e _ ↦ hle_e u₀ v₀ e) ⟨e₀, Finset.mem_univ e₀, hlt_e₀⟩

/-- Right-directional slope limit of `beckmannObj` along feasible segments `h + ε • (h' - h)`. -/
theorem tendsto_beckmannObj_segment_slope [Fintype ι] {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0)) {s t : ι → V} {d : ι → ℝ}
    {h h' : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hfeas : IsFeasiblePathFlow Q s t d h)
    (h'feas : IsFeasiblePathFlow Q s t d h') :
    Tendsto
      (fun ε : ℝ ↦ (beckmannObj costFn (inducedLinkFlow (h + ε • (h' - h))) -
        beckmannObj costFn (inducedLinkFlow h)) / ε)
      (𝓝[>] 0)
      (𝓝 (∑ u, ∑ v, ∑ e : Q u v,
        costFn e (inducedLinkFlow h e) * (inducedLinkFlow h' e - inducedLinkFlow h e))) := by
  have hfun : (fun ε : ℝ ↦ (beckmannObj costFn (inducedLinkFlow (h + ε • (h' - h))) -
      beckmannObj costFn (inducedLinkFlow h)) / ε) =
      fun ε ↦ ∑ u, ∑ v, ∑ e : Q u v,
        (beckmannLinkPotential costFn e
          (inducedLinkFlow h e + ε * (inducedLinkFlow h' e - inducedLinkFlow h e)) -
          beckmannLinkPotential costFn e (inducedLinkFlow h e)) / ε := by
    funext ε
    rw [inducedLinkFlow_add, inducedLinkFlow_smul, inducedLinkFlow_sub, beckmannObj_def,
      beckmannObj_def, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hfun]
  have hx := inducedLinkFlow_nonneg hfeas.nonneg
  have hx' := inducedLinkFlow_nonneg h'feas.nonneg
  refine tendsto_finsetSum _ fun u _ ↦ tendsto_finsetSum _ fun v _ ↦
    tendsto_finsetSum _ fun e _ ↦ ?_
  exact tendsto_beckmannLinkPotential_segment_slope e (hc u v e) (hx u v e) (hx' u v e)

/-- **First-order variational inequality for Beckmann minimizers.** Any feasible path flow `h`
minimizing `beckmannObj costFn ∘ inducedLinkFlow` over `feasiblePathFlowSet Q s t d` satisfies
`0 ≤ ∑ u v e, costFn e (inducedLinkFlow h e) * (inducedLinkFlow h' e - inducedLinkFlow h e)` for
all feasible `h'`. -/
theorem variationalInequality_of_isMinOn_beckmannObj [Fintype ι] {s t : ι → V} {d : ι → ℝ}
    {costFn : Assignment Q (ℝ → ℝ)}
    (hc : ∀ u v (e : Q u v), ContinuousOn (costFn e) (Set.Ici 0))
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hfeas : IsFeasiblePathFlow Q s t d h)
    (hmin : IsMinOn (beckmannObj costFn ∘ inducedLinkFlow) (feasiblePathFlowSet Q s t d) h) :
    ∀ h' ∈ feasiblePathFlowSet Q s t d,
      0 ≤ ∑ u, ∑ v, ∑ e : Q u v,
        costFn e (inducedLinkFlow h e) * (inducedLinkFlow h' e - inducedLinkFlow h e) := by
  intro h' hh'
  have h'feas := mem_feasiblePathFlowSet_iff.mp hh'
  have htend := tendsto_beckmannObj_segment_slope hc hfeas h'feas
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ (beckmannObj costFn (inducedLinkFlow (h + ε • (h' - h))) -
        beckmannObj costFn (inducedLinkFlow h)) / ε := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hmem : h + ε • (h' - h) ∈ feasiblePathFlowSet Q s t d := by
      have hconv : h + ε • (h' - h) = (1 - ε) • h + ε • h' := by
        ext k p
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hconv]
      exact convex_feasiblePathFlowSet s t d (mem_feasiblePathFlowSet_iff.mpr hfeas) hh'
        (sub_nonneg.mpr hε.2) hε.1.le (sub_add_cancel 1 ε)
    exact div_nonneg (sub_nonneg.mpr (hmin hmem)) hε.1.le
  exact ge_of_tendsto htend hev

end BeckmannObjective

end PaperLib.TrafficAssignment
