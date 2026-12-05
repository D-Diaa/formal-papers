module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Contractive Riccati–Möbius Gap Maps and Vanishing-Discount Periodic Expansions

This module develops two reusable components for threshold-switched interval dynamics and Abelian
vanishing-discount asymptotics:

1. **Scalar Riccati–Möbius maps and Cayley conjugacy**: `Dynamics.cayleyUnit` on $[0, \infty)$,
   `Dynamics.riccatiPassive`, `Dynamics.riccatiActive`, `Dynamics.riccatiBranch`,
   `Dynamics.riccatiWord`, Lipschitz bounds $(1 / (\theta + 1)^2)^{|w|_1}$, unique fixed points
   `Dynamics.riccatiFixedPt`, closed-form $y_1$, cyclic-shift periodic orbits, and uniform
   exponential contraction on compacts.
2. **Threshold-switched trajectories & vanishing-discount Laurent expansions**:
   `Dynamics.thresholdStep`, `Dynamics.thresholdOrbit`, `Dynamics.thresholdAction` (eventual
   all-active geometric convergence for $z < y_1$ and critical itineraries at $z = y_1$), Abelian
   limits as $\beta \to 1^-$ for zero-mean $n$-periodic sequences and summable perturbations,
   gain/bias Laurent expansions, uniform convergence on compacts, and concrete $\theta = 1$ /
   period-$2$ `[Nontrivial]` witnesses.

## Main declarations

- `Dynamics.cayleyUnit`, `Dynamics.cayleyUnitInv`, `Dynamics.cayleyUnit_bijOn`,
  `Dynamics.riccatiPassive`, `Dynamics.riccatiActive`, `Dynamics.riccatiBranch`,
  `Dynamics.riccatiWord`, `Dynamics.abs_riccatiActive_sub_le`, `Dynamics.abs_riccatiWord_sub_le`,
  `Dynamics.contractingWith_riccatiWord`, `Dynamics.riccatiFixedPt`,
  `Dynamics.riccatiWord_riccatiFixedPt`, `Dynamics.eq_riccatiFixedPt_of_isFixedPt`
- `Dynamics.riccatiFixedPt_active_eq`, `Dynamics.riccatiActive_lt_fixedPt_iff`,
  `Dynamics.riccatiBranch_riccatiFixedPt_cons`, `Dynamics.riccatiBranch_riccatiFixedPt_rotate`,
  `Dynamics.abs_sub_riccatiFixedPt_rotate_le`,
  `Dynamics.exists_uniform_exp_decay_riccatiFixedPt_rotate`,
  `Dynamics.thresholdStep`, `Dynamics.thresholdOrbit`, `Dynamics.thresholdAction`,
  `Dynamics.riccati_eventually_active_and_exp_decay_of_lt_fixedPt`,
  `Dynamics.riccati_thresholdAction_at_fixedPt_active`,
  `Dynamics.riccati_thresholdAction_at_fixedPt_passive`
- `Dynamics.tendsto_tsum_periodic_centered`, `Dynamics.tendsto_tsum_summable_pow`,
  `Dynamics.tendsto_vanishingDiscount_bias`, `Dynamics.tendsto_vanishingDiscount_gain`,
  `Dynamics.tendstoUniformlyOn_tsum_geom_pow`,
  `Dynamics.tendstoUniformlyOn_vanishingDiscount_bias_and_continuousOn`,
  `Dynamics.riccatiFixedPt_one_active`, `Dynamics.abs_riccatiActive_one_sub_le`,
  `Dynamics.tendsto_vanishingDiscount_periodTwo_witness`
-/

@[expose] public section

namespace Dynamics

open Filter Function Set
open scoped NNReal Topology

/-! ### Cayley conjugacy and scalar Riccati–Möbius maps -/

section CayleyAndRiccatiDefs

/-- Cayley order-preserving bijection $x \mapsto x / (x + 1)$ from $[0, \infty)$ to $[0, 1)$. -/
noncomputable def cayleyUnit (x : ℝ) : ℝ := x / (x + 1)

theorem cayleyUnit_def (x : ℝ) : cayleyUnit x = x / (x + 1) := rfl

@[simp, grind =] theorem cayleyUnit_apply (x : ℝ) : cayleyUnit x = x / (x + 1) := rfl

/-- Inverse Cayley map $u \mapsto u / (1 - u)$ from $[0, 1)$ to $[0, \infty)$. -/
noncomputable def cayleyUnitInv (u : ℝ) : ℝ := u / (1 - u)

theorem cayleyUnitInv_def (u : ℝ) : cayleyUnitInv u = u / (1 - u) := rfl

@[simp, grind =] theorem cayleyUnitInv_apply (u : ℝ) : cayleyUnitInv u = u / (1 - u) := rfl

/-- Passive scalar Riccati branch $\varphi_0(x) = x + 1$. -/
def riccatiPassive (x : ℝ) : ℝ := x + 1

theorem riccatiPassive_def (x : ℝ) : riccatiPassive x = x + 1 := rfl

@[simp, grind =] theorem riccatiPassive_apply (x : ℝ) : riccatiPassive x = x + 1 := rfl

/-- Active scalar Riccati–Möbius branch $\varphi_1(x) = (x + 1) / (\theta (x + 1) + 1)$. -/
noncomputable def riccatiActive (θ x : ℝ) : ℝ := (x + 1) / (θ * (x + 1) + 1)

theorem riccatiActive_def (θ x : ℝ) : riccatiActive θ x = (x + 1) / (θ * (x + 1) + 1) := rfl

@[simp, grind =] theorem riccatiActive_apply (θ x : ℝ) :
    riccatiActive θ x = (x + 1) / (θ * (x + 1) + 1) := rfl

/-- Boolean-indexed Riccati–Möbius branch map (`true` active, `false` passive). -/
noncomputable def riccatiBranch (θ : ℝ) (a : Bool) (x : ℝ) : ℝ :=
  if a then riccatiActive θ x else riccatiPassive x

theorem riccatiBranch_def (θ : ℝ) (a : Bool) (x : ℝ) :
    riccatiBranch θ a x = if a then riccatiActive θ x else riccatiPassive x := rfl

@[simp, grind =] theorem riccatiBranch_false (θ x : ℝ) :
    riccatiBranch θ false x = riccatiPassive x := rfl

@[simp, grind =] theorem riccatiBranch_true (θ x : ℝ) :
    riccatiBranch θ true x = riccatiActive θ x := rfl

/-- Left-to-right word composition
$\varphi_{w_1 \cdots w_n}(x) = \varphi_{w_n}(\cdots \varphi_{w_1}(x))$. -/
noncomputable def riccatiWord (θ : ℝ) (w : List Bool) (x : ℝ) : ℝ :=
  w.foldl (fun y a ↦ riccatiBranch θ a y) x

theorem riccatiWord_def (θ : ℝ) (w : List Bool) (x : ℝ) :
    riccatiWord θ w x = w.foldl (fun y a ↦ riccatiBranch θ a y) x := rfl

@[simp, grind =] theorem riccatiWord_nil (θ x : ℝ) : riccatiWord θ [] x = x := rfl

@[simp, grind =] theorem riccatiWord_cons (θ : ℝ) (a : Bool) (w : List Bool) (x : ℝ) :
    riccatiWord θ (a :: w) x = riccatiWord θ w (riccatiBranch θ a x) := rfl

@[simp, grind =] theorem riccatiWord_singleton (θ : ℝ) (a : Bool) (x : ℝ) :
    riccatiWord θ [a] x = riccatiBranch θ a x := rfl

@[simp, grind =] theorem riccatiWord_append (θ : ℝ) (w₁ w₂ : List Bool) (x : ℝ) :
    riccatiWord θ (w₁ ++ w₂) x = riccatiWord θ w₂ (riccatiWord θ w₁ x) := by
  simp [riccatiWord, List.foldl_append]

end CayleyAndRiccatiDefs

section CayleyProperties

/-- `Dynamics.cayleyUnit` maps $[0, \infty)$ into $[0, 1)$. -/
theorem mapsTo_cayleyUnit : MapsTo cayleyUnit (Ici (0 : ℝ)) (Ico 0 1) := fun x hx ↦
  ⟨div_nonneg hx (by linarith [show (0 : ℝ) ≤ x from hx]),
    (div_lt_one (by linarith [show (0 : ℝ) ≤ x from hx])).2 (by linarith)⟩

/-- `Dynamics.cayleyUnitInv` maps $[0, 1)$ into $[0, \infty)$. -/
theorem mapsTo_cayleyUnitInv : MapsTo cayleyUnitInv (Ico (0 : ℝ) 1) (Ici 0) :=
  fun _ hu ↦ div_nonneg hu.1 (by linarith [hu.2])

/-- Left inverse identity `cayleyUnitInv (cayleyUnit x) = x` for $x \ge 0$. -/
theorem cayleyUnitInv_cayleyUnit {x : ℝ} (hx : 0 ≤ x) : cayleyUnitInv (cayleyUnit x) = x := by
  simp only [cayleyUnitInv_apply, cayleyUnit_apply]; field_simp [show x + 1 ≠ 0 by linarith]; ring

/-- Right inverse identity `cayleyUnit (cayleyUnitInv u) = u` for $u \in [0, 1)$. -/
theorem cayleyUnit_cayleyUnitInv {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    cayleyUnit (cayleyUnitInv u) = u := by
  simp only [cayleyUnitInv_apply, cayleyUnit_apply]
  field_simp [show 1 - u ≠ 0 by linarith [hu.2]]; ring

/-- `Dynamics.cayleyUnit` is strictly increasing on $[0, \infty)$. -/
theorem cayleyUnit_strictMonoOn : StrictMonoOn cayleyUnit (Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
  have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy
  rw [cayleyUnit_apply, cayleyUnit_apply, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- `Dynamics.cayleyUnit` is a bijection from $[0, \infty)$ onto $[0, 1)$. -/
theorem cayleyUnit_bijOn : BijOn cayleyUnit (Ici (0 : ℝ)) (Ico 0 1) :=
  ⟨mapsTo_cayleyUnit, cayleyUnit_strictMonoOn.injOn, fun u hu ↦
    ⟨cayleyUnitInv u, mapsTo_cayleyUnitInv hu, cayleyUnit_cayleyUnitInv hu⟩⟩

end CayleyProperties

section RiccatiContraction

private lemma riccatiActive_denom_pos {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    0 < θ * (x + 1) + 1 := by nlinarith

/-- Any Boolean word with at least one `true` entry has positive length. -/
theorem length_pos_of_count_true_pos {w : List Bool} (hw : 1 ≤ w.count true) : 0 < w.length := by
  by_contra h; simp [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)] at hw

/-- `Dynamics.riccatiActive θ` maps $[0, \infty)$ into $(0, 1 / \theta)$ for $\theta > 0$. -/
theorem riccatiActive_mem_Ioo {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    riccatiActive θ x ∈ Ioo 0 (1 / θ) := by
  have hden := riccatiActive_denom_pos hθ hx
  exact ⟨div_pos (by linarith) hden, by
    rw [riccatiActive_apply, div_lt_div_iff₀ hden hθ]; nlinarith⟩

/-- Nonnegativity of `Dynamics.riccatiActive θ x` for $\theta > 0$ and $x \ge 0$. -/
theorem riccatiActive_nonneg {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) : 0 ≤ riccatiActive θ x :=
  (riccatiActive_mem_Ioo hθ hx).1.le

/-- Algebraic difference identity for `Dynamics.riccatiActive`. -/
theorem riccatiActive_sub {θ x y : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    riccatiActive θ x - riccatiActive θ y =
      (x - y) / ((θ * (x + 1) + 1) * (θ * (y + 1) + 1)) := by
  simp only [riccatiActive_apply]
  field_simp [(riccatiActive_denom_pos hθ hx).ne', (riccatiActive_denom_pos hθ hy).ne']; ring

/-- `Dynamics.riccatiActive θ` is strictly increasing on $[0, \infty)$ for $\theta > 0$. -/
theorem riccatiActive_strictMonoOn {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (riccatiActive θ) (Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
  have hprod := mul_pos (riccatiActive_denom_pos hθ hx) (riccatiActive_denom_pos hθ hy)
  linarith [show riccatiActive θ x - riccatiActive θ y < 0 by
    rw [riccatiActive_sub hθ hx hy]; exact div_neg_of_neg_of_pos (by linarith) hprod]

/-- Exact Lipschitz contraction estimate
$|\varphi_1(x) - \varphi_1(y)| \le \frac{1}{(\theta + 1)^2} |x - y|$ on $[0, \infty)$. -/
theorem abs_riccatiActive_sub_le {θ x y : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |riccatiActive θ x - riccatiActive θ y| ≤ (1 / (θ + 1) ^ 2) * |x - y| := by
  have hθ1 : 0 < θ + 1 := by linarith
  have hprod : (θ + 1) ^ 2 ≤ (θ * (x + 1) + 1) * (θ * (y + 1) + 1) := by
    rw [sq]; exact mul_le_mul (by nlinarith) (by nlinarith) hθ1.le (by nlinarith)
  rw [riccatiActive_sub hθ hx hy, abs_div,
    abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hθ1) hprod), one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hθ1) hprod

/-- Each branch `Dynamics.riccatiBranch θ a` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem riccatiBranch_nonneg {θ x : ℝ} (hθ : 0 < θ) (a : Bool) (hx : 0 ≤ x) :
    0 ≤ riccatiBranch θ a x := by
  cases a
  · simp only [riccatiBranch_false, riccatiPassive_apply]; linarith
  · exact riccatiActive_nonneg hθ hx

/-- Each branch `Dynamics.riccatiBranch θ a` is strictly increasing on $[0, \infty)$. -/
theorem riccatiBranch_strictMonoOn {θ : ℝ} (hθ : 0 < θ) (a : Bool) :
    StrictMonoOn (riccatiBranch θ a) (Ici (0 : ℝ)) := by
  cases a
  · intro x _ y _ hxy; simp only [riccatiBranch_false, riccatiPassive_apply]; linarith
  · exact riccatiActive_strictMonoOn hθ

/-- Each word map `Dynamics.riccatiWord θ w` preserves $[0, \infty)$. -/
theorem riccatiWord_nonneg {θ x : ℝ} (hθ : 0 < θ) (w : List Bool) (hx : 0 ≤ x) :
    0 ≤ riccatiWord θ w x := by
  induction w generalizing x with
  | nil => simpa using hx
  | cons a w ih => exact ih (riccatiBranch_nonneg hθ a hx)

/-- `Dynamics.riccatiWord θ w` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_riccatiWord {θ : ℝ} (hθ : 0 < θ) (w : List Bool) :
    MapsTo (riccatiWord θ w) (Ici (0 : ℝ)) (Ici 0) := fun _ hx ↦ riccatiWord_nonneg hθ w hx

/-- Every word map `Dynamics.riccatiWord θ w` is strictly increasing on $[0, \infty)$. -/
theorem riccatiWord_strictMonoOn {θ : ℝ} (hθ : 0 < θ) (w : List Bool) :
    StrictMonoOn (riccatiWord θ w) (Ici (0 : ℝ)) := by
  induction w with
  | nil => intro x _ y _ hxy; simpa using hxy
  | cons a w ih =>
    intro x hx y hy hxy
    exact ih (riccatiBranch_nonneg hθ a hx) (riccatiBranch_nonneg hθ a hy)
      (riccatiBranch_strictMonoOn hθ a hx hy hxy)

/-- Word-level Lipschitz contraction bound on $[0, \infty)$:
$|\varphi_w(x) - \varphi_w(y)| \le \bigl(1 / (\theta + 1)^2\bigr)^{|w|_1} |x - y|$. -/
theorem abs_riccatiWord_sub_le {θ x y : ℝ} (hθ : 0 < θ) (w : List Bool)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |riccatiWord θ w x - riccatiWord θ w y| ≤ (1 / (θ + 1) ^ 2) ^ (w.count true) * |x - y| := by
  induction w generalizing x y with
  | nil => simp
  | cons a w ih =>
    have hstep := ih (riccatiBranch_nonneg hθ a hx) (riccatiBranch_nonneg hθ a hy)
    cases a
    · simpa [riccatiBranch_false, riccatiPassive_apply] using hstep
    · rw [show (true :: w).count true = w.count true + 1 by simp,
        riccatiWord_cons, riccatiWord_cons, pow_succ, mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left (abs_riccatiActive_sub_le hθ hx hy)
        (by positivity))

/-- The contraction factor `(1 / (θ + 1)^2) ^ (w.count true)` as a `ℝ≥0` constant. -/
noncomputable def riccatiContractionConst (θ : ℝ) (w : List Bool) : ℝ≥0 :=
  ⟨(1 / (θ + 1) ^ 2) ^ (w.count true), by positivity⟩

theorem riccatiContractionConst_def (θ : ℝ) (w : List Bool) :
    riccatiContractionConst θ w = ⟨(1 / (θ + 1) ^ 2) ^ (w.count true), by positivity⟩ := rfl

@[simp, grind =] theorem coe_riccatiContractionConst (θ : ℝ) (w : List Bool) :
    (riccatiContractionConst θ w : ℝ) = (1 / (θ + 1) ^ 2) ^ (w.count true) := rfl

/-- Continuous dependence of `Dynamics.riccatiWord θ w` on $[0, \infty)$. -/
theorem continuousOn_riccatiWord {θ : ℝ} (hθ : 0 < θ) (w : List Bool) :
    ContinuousOn (riccatiWord θ w) (Ici (0 : ℝ)) :=
  (LipschitzOnWith.of_dist_le_mul (K := riccatiContractionConst θ w) fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.dist_eq, coe_riccatiContractionConst]
    exact abs_riccatiWord_sub_le hθ w hx hy).continuousOn

/-- When $\theta > 0$ and $|w|_1 \ge 1$, the restricted word map $\varphi_w|_{[0, \infty)}$ is
`ContractingWith` constant $(1 / (\theta + 1)^2)^{|w|_1} < 1$. -/
theorem contractingWith_riccatiWord {θ : ℝ} (hθ : 0 < θ) {w : List Bool}
    (hw : 1 ≤ w.count true) :
    ContractingWith (riccatiContractionConst θ w)
      ((mapsTo_riccatiWord hθ w).restrict (riccatiWord θ w) (Ici 0) (Ici 0)) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, coe_riccatiContractionConst, NNReal.coe_one]
    exact pow_lt_one₀ (by positivity) (by rw [div_lt_one (by nlinarith)]; nlinarith) (by omega)
  · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_riccatiContractionConst]
    exact abs_riccatiWord_sub_le hθ w x.2 y.2

/-- Unique nonnegative fixed point $y_w \in [0, \infty)$ of $\varphi_w$ for $\theta > 0$ and
$|w|_1 \ge 1$ via Banach's contraction theorem (with $0$ fallback otherwise). -/
noncomputable def riccatiFixedPt (θ : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if h : 0 < θ ∧ 1 ≤ w.count true then
    (contractingWith_riccatiWord h.1 h.2).efixedPoint' (riccatiWord θ w) isClosed_Ici.isComplete
      (mapsTo_riccatiWord h.1 w) 0 (le_rfl : (0 : ℝ) ∈ Ici 0) (edist_ne_top _ _)
  else 0

/-- Definitional equation for `Dynamics.riccatiFixedPt` on its active domain. -/
theorem riccatiFixedPt_eq_efixedPoint' {θ : ℝ} (hθ : 0 < θ) {w : List Bool}
    (hw : 1 ≤ w.count true) :
    riccatiFixedPt θ w = (contractingWith_riccatiWord hθ hw).efixedPoint' (riccatiWord θ w)
      isClosed_Ici.isComplete (mapsTo_riccatiWord hθ w) 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
      (edist_ne_top _ _) := by
  classical simp only [riccatiFixedPt, hθ, hw, and_self, dite_true]

/-- Nonnegativity of `Dynamics.riccatiFixedPt θ w` for all $\theta$ and $w$. -/
theorem riccatiFixedPt_nonneg (θ : ℝ) (w : List Bool) : 0 ≤ riccatiFixedPt θ w := by
  classical
  by_cases h : 0 < θ ∧ 1 ≤ w.count true
  · rw [riccatiFixedPt_eq_efixedPoint' h.1 h.2]
    exact (contractingWith_riccatiWord h.1 h.2).efixedPoint_mem' isClosed_Ici.isComplete
      (mapsTo_riccatiWord h.1 w) (le_rfl : (0 : ℝ) ∈ Ici 0) (edist_ne_top _ _)
  · simp only [riccatiFixedPt, h, dite_false, le_rfl]

/-- Fixed-point equation $\varphi_w(y_w) = y_w$ for $\theta > 0$ and $|w|_1 \ge 1$. -/
theorem riccatiWord_riccatiFixedPt {θ : ℝ} (hθ : 0 < θ) {w : List Bool}
    (hw : 1 ≤ w.count true) : riccatiWord θ w (riccatiFixedPt θ w) = riccatiFixedPt θ w := by
  rw [riccatiFixedPt_eq_efixedPoint' hθ hw]
  exact (contractingWith_riccatiWord hθ hw).efixedPoint_isFixedPt' isClosed_Ici.isComplete
    (mapsTo_riccatiWord hθ w) (le_rfl : (0 : ℝ) ∈ Ici 0) (edist_ne_top _ _)

/-- Uniqueness of the fixed point of `Dynamics.riccatiWord θ w` on $[0, \infty)$. -/
theorem eq_riccatiFixedPt_of_isFixedPt {θ x : ℝ} (hθ : 0 < θ) {w : List Bool}
    (hw : 1 ≤ w.count true) (hx : 0 ≤ x) (hfix : riccatiWord θ w x = x) :
    x = riccatiFixedPt θ w :=
  congrArg Subtype.val ((contractingWith_riccatiWord hθ hw).fixedPoint_unique'
    (x := ⟨x, hx⟩) (y := ⟨riccatiFixedPt θ w, riccatiFixedPt_nonneg θ w⟩)
    (Subtype.ext hfix) (Subtype.ext (riccatiWord_riccatiFixedPt hθ hw)))

private lemma lt_sqrt_sq_add_four_mul {θ : ℝ} (hθ : 0 < θ) : θ < Real.sqrt (θ ^ 2 + 4 * θ) :=
  calc θ = Real.sqrt (θ ^ 2) := (Real.sqrt_sq hθ.le).symm
    _ < Real.sqrt (θ ^ 2 + 4 * θ) := Real.sqrt_lt_sqrt (sq_nonneg θ) (by nlinarith)

private lemma riccatiActive_fixedPt {θ : ℝ} (hθ : 0 < θ) :
    riccatiActive θ (riccatiFixedPt θ [true]) = riccatiFixedPt θ [true] := by
  simpa using riccatiWord_riccatiFixedPt hθ (w := [true]) (by simp)

/-- Closed form of the all-active fixed point
$y_1 = (-\theta + \sqrt{\theta^2 + 4\theta})/(2\theta)$ for $\theta > 0$. -/
theorem riccatiFixedPt_active_eq {θ : ℝ} (hθ : 0 < θ) :
    riccatiFixedPt θ [true] = (-θ + Real.sqrt (θ ^ 2 + 4 * θ)) / (2 * θ) := by
  set r : ℝ := Real.sqrt (θ ^ 2 + 4 * θ); set y : ℝ := (-θ + r) / (2 * θ)
  have hy0 : 0 ≤ y := div_nonneg (by linarith [lt_sqrt_sq_add_four_mul hθ]) (by linarith)
  have hquad : θ * y ^ 2 + θ * y - 1 = 0 := by
    have hm : 2 * θ * y = -θ + r := by dsimp only [y]; field_simp [show (2 * θ) ≠ 0 by linarith]
    have h4 : 4 * θ * (θ * y ^ 2 + θ * y - 1) = (2 * θ * y + θ) ^ 2 - (θ ^ 2 + 4 * θ) := by ring
    nlinarith [h4, show (2 * θ * y + θ) ^ 2 - (θ ^ 2 + 4 * θ) = 0 by
      rw [hm, show -θ + r + θ = r by ring, Real.sq_sqrt (by nlinarith), sub_self]]
  refine (eq_riccatiFixedPt_of_isFixedPt hθ (by simp) hy0 ?_).symm
  simp only [riccatiWord_singleton, riccatiBranch_true, riccatiActive_apply]
  rw [div_eq_iff (riccatiActive_denom_pos hθ hy0).ne']; nlinarith [hquad]

/-- Strict positivity $0 < y_1$ of the all-active fixed point for $\theta > 0$. -/
theorem riccatiFixedPt_active_pos {θ : ℝ} (hθ : 0 < θ) : 0 < riccatiFixedPt θ [true] := by
  rw [riccatiFixedPt_active_eq hθ]
  exact div_pos (by linarith [lt_sqrt_sq_add_four_mul hθ]) (by linarith)

/-- Upper bound $y_1 < 1 / \theta$ on the all-active fixed point for $\theta > 0$. -/
theorem riccatiFixedPt_active_lt_inv {θ : ℝ} (hθ : 0 < θ) : riccatiFixedPt θ [true] < 1 / θ := by
  rw [← riccatiActive_fixedPt hθ]
  exact (riccatiActive_mem_Ioo hθ (riccatiFixedPt_nonneg θ [true])).2

/-- Order equivalence $\varphi_1(x) < y_1 \iff x < y_1$ for $\theta > 0$ and $x \ge 0$. -/
theorem riccatiActive_lt_fixedPt_iff {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    riccatiActive θ x < riccatiFixedPt θ [true] ↔ x < riccatiFixedPt θ [true] := by
  conv_lhs => rw [← riccatiActive_fixedPt hθ]
  exact (riccatiActive_strictMonoOn hθ).lt_iff_lt hx (riccatiFixedPt_nonneg θ [true])

/-- Single-step cyclic shift identity: $\varphi_a(y_{a :: w'}) = y_{w' ++ [a]}$. -/
theorem riccatiBranch_riccatiFixedPt_cons {θ : ℝ} (hθ : 0 < θ) (a : Bool) (w' : List Bool)
    (hw : 1 ≤ (a :: w').count true) :
    riccatiBranch θ a (riccatiFixedPt θ (a :: w')) = riccatiFixedPt θ (w' ++ [a]) := by
  have hc : (w' ++ [a]).count true = (a :: w').count true := by
    simp [List.count_append, List.count_cons]
  refine eq_riccatiFixedPt_of_isFixedPt hθ (hc.symm ▸ hw)
    (riccatiBranch_nonneg hθ a (riccatiFixedPt_nonneg θ (a :: w'))) ?_
  rw [riccatiWord_append, riccatiWord_singleton, ← riccatiWord_cons,
    riccatiWord_riccatiFixedPt hθ hw]

/-- General cyclic-shift periodic orbit identity along `w.rotate s`. -/
theorem riccatiBranch_riccatiFixedPt_rotate {θ : ℝ} (hθ : 0 < θ) {w : List Bool}
    (hw : 1 ≤ w.count true) (s : ℕ) :
    riccatiBranch θ (w[s % w.length]'(Nat.mod_lt s (length_pos_of_count_true_pos hw)))
      (riccatiFixedPt θ (w.rotate s)) = riccatiFixedPt θ (w.rotate (s + 1)) := by
  have hlen := length_pos_of_count_true_pos hw
  cases hcase : w.rotate s with
  | nil => have h := List.length_rotate w s; rw [hcase] at h; simp at h; omega
  | cons a w' =>
    have hhead : a = w[s % w.length]'(Nat.mod_lt s hlen) := by
      simpa [hcase] using List.getElem_rotate w s 0 (by rw [hcase]; simp)
    have hrot : w.rotate (s + 1) = w' ++ [a] := by rw [← List.rotate_rotate w s 1, hcase]; simp
    have hc : (a :: w').count true = w.count true := by
      rw [← hcase]; exact (List.rotate_perm w s).count_eq true
    rw [← hhead, hrot]; exact riccatiBranch_riccatiFixedPt_cons hθ a w' (hc.symm ▸ hw)

/-- Periodicity of $s \mapsto y_{w.\mathrm{rotate}\,s}$ with period $|w|$. -/
theorem riccatiFixedPt_rotate_add_length (θ : ℝ) (w : List Bool) (s : ℕ) :
    riccatiFixedPt θ (w.rotate (s + w.length)) = riccatiFixedPt θ (w.rotate s) := by
  rw [add_comm, ← List.rotate_rotate, List.rotate_length]

/-- Explicit step-by-step exponential contraction toward the cyclic-shift periodic orbit
$\xi_s = y_{w.\mathrm{rotate}\,s}$ for any trajectory following the periodic itinerary of $w$
from time $T$ onward. -/
theorem abs_sub_riccatiFixedPt_rotate_le {θ : ℝ} (hθ : 0 < θ) {w : List Bool}
    (hw : 1 ≤ w.count true) {X : ℕ → ℝ} {T : ℕ} (hX0 : 0 ≤ X T)
    (hstep : ∀ s : ℕ, X (T + s + 1) = riccatiBranch θ
      (w[s % w.length]'(Nat.mod_lt s (length_pos_of_count_true_pos hw))) (X (T + s))) :
    ∀ s : ℕ, |X (T + s) - riccatiFixedPt θ (w.rotate s)| ≤
      |X T - riccatiFixedPt θ w| * (1 / (θ + 1) ^ 2) ^ (s / w.length) := by
  have hlen := length_pos_of_count_true_pos hw
  have hXnn : ∀ s : ℕ, 0 ≤ X (T + s) := fun s ↦ by
    induction s with
    | zero => simpa using hX0
    | succ s ih =>
      rw [show T + (s + 1) = T + s + 1 by omega, hstep s]; exact riccatiBranch_nonneg hθ _ ih
  have hbase : 1 / (θ + 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
  have hnonexp : ∀ (a : Bool) (u v : ℝ), 0 ≤ u → 0 ≤ v →
      |riccatiBranch θ a u - riccatiBranch θ a v| ≤ |u - v| := by
    intro a u v hu hv; cases a
    · simp [riccatiBranch_false, riccatiPassive_apply]
    · exact (abs_riccatiActive_sub_le hθ hu hv).trans (mul_le_of_le_one_left (abs_nonneg _) hbase)
  have hcycle : ∀ k : ℕ, X (T + (k + 1) * w.length) = riccatiWord θ w (X (T + k * w.length)) := by
    intro k
    have hgen : ∀ m ≤ w.length, X (T + k * w.length + m) =
        riccatiWord θ (w.take m) (X (T + k * w.length)) := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt : m < w.length := by omega
        rw [show T + k * w.length + (m + 1) = T + (k * w.length + m) + 1 by omega,
          hstep (k * w.length + m)]
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
        rw [show T + (k * w.length + m) = T + k * w.length + m by omega, ih (by omega),
          List.take_succ_eq_append_getElem hlt, riccatiWord_append, riccatiWord_singleton]
    have hfull := hgen w.length le_rfl
    rw [List.take_length] at hfull; simpa [Nat.add_mul, add_assoc] using hfull
  have hpow : (1 / (θ + 1) ^ 2) ^ w.count true ≤ 1 / (θ + 1) ^ 2 := by
    rw [show w.count true = (w.count true - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hbase)
  have hcb : ∀ q : ℕ, |X (T + q * w.length) - riccatiFixedPt θ w| ≤
      |X T - riccatiFixedPt θ w| * (1 / (θ + 1) ^ 2) ^ q := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      calc |X (T + (q + 1) * w.length) - riccatiFixedPt θ w|
          = |riccatiWord θ w (X (T + q * w.length)) - riccatiWord θ w (riccatiFixedPt θ w)| := by
            rw [hcycle q, riccatiWord_riccatiFixedPt hθ hw]
        _ ≤ (1 / (θ + 1) ^ 2) ^ w.count true * |X (T + q * w.length) - riccatiFixedPt θ w| :=
            abs_riccatiWord_sub_le hθ w (hXnn _) (riccatiFixedPt_nonneg θ w)
        _ ≤ (1 / (θ + 1) ^ 2) * (|X T - riccatiFixedPt θ w| * (1 / (θ + 1) ^ 2) ^ q) :=
            mul_le_mul hpow ih (abs_nonneg _) (by positivity)
        _ = |X T - riccatiFixedPt θ w| * (1 / (θ + 1) ^ 2) ^ (q + 1) := by rw [pow_succ]; ring
  intro s
  have hrem : ∀ m : ℕ, |X (T + ((s / w.length) * w.length + m)) -
        riccatiFixedPt θ (w.rotate ((s / w.length) * w.length + m))| ≤
      |X (T + (s / w.length) * w.length) - riccatiFixedPt θ w| := fun m ↦ by
    induction m with
    | zero => simp only [add_zero]; rw [mul_comm, List.rotate_length_mul]
    | succ m ih =>
      rw [show T + ((s / w.length) * w.length + (m + 1)) =
            T + ((s / w.length) * w.length + m) + 1 by omega,
        show (s / w.length) * w.length + (m + 1) = ((s / w.length) * w.length + m) + 1 by omega,
        hstep _, ← riccatiBranch_riccatiFixedPt_rotate hθ hw _]
      exact (hnonexp _ _ _ (hXnn _) (riccatiFixedPt_nonneg _ _)).trans ih
  have hs : (s / w.length) * w.length + s % w.length = s := by
    have := Nat.div_add_mod s w.length; rwa [Nat.mul_comm] at this
  exact (hs ▸ hrem (s % w.length)).trans (hcb (s / w.length))

/-- Uniform exponential contraction toward the cyclic-shift periodic orbit on any compact subset
$K \subseteq [0, \infty)$. -/
theorem exists_uniform_exp_decay_riccatiFixedPt_rotate {θ : ℝ} (hθ : 0 < θ) {w : List Bool}
    (hw : 1 ≤ w.count true) {K : Set ℝ} (hK : IsCompact K) (hK_nonneg : K ⊆ Ici (0 : ℝ)) :
    ∃ (C η : ℝ), 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
      ∀ (X : ℕ → ℝ) (T : ℕ), X T ∈ K →
        (∀ s : ℕ, X (T + s + 1) = riccatiBranch θ
          (w[s % w.length]'(Nat.mod_lt s (length_pos_of_count_true_pos hw))) (X (T + s))) →
        ∀ s : ℕ, |X (T + s) - riccatiFixedPt θ (w.rotate s)| ≤ C * η ^ s := by
  have hlen := length_pos_of_count_true_pos hw
  let q : ℝ := 1 / (θ + 1) ^ 2; let η : ℝ := q ^ (1 / (w.length : ℝ))
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (by nlinarith)]; nlinarith
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (riccatiFixedPt θ w)
  refine ⟨max R 0 / q, η, div_nonneg (le_max_right _ _) hq0.le, Real.rpow_pos_of_pos hq0 _,
    Real.rpow_lt_one hq0.le hq1 (by positivity), fun X T hXT hstep s ↦ ?_⟩
  have hM : |X T - riccatiFixedPt θ w| ≤ max R 0 := by
    have h := Metric.mem_closedBall.mp (hR hXT)
    rw [Real.dist_eq] at h; exact h.trans (le_max_left _ _)
  have hqp : q ^ (s / w.length) ≤ (1 / q) * η ^ s := by
    have hηp : η ^ s = q ^ ((s : ℝ) / (w.length : ℝ)) := by
      dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring
    have hexp : (s : ℝ) / (w.length : ℝ) ≤ (s / w.length : ℕ) + 1 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hlen)]
      exact_mod_cast (by have := Nat.div_add_mod s w.length; have := Nat.mod_lt s hlen; nlinarith :
        s ≤ (s / w.length + 1) * w.length)
    have hle := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp
    rw [Real.rpow_add hq0, Real.rpow_natCast, Real.rpow_one, mul_comm, ← hηp] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hq0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul] at hmul; simpa [one_div] using hmul
  calc |X (T + s) - riccatiFixedPt θ (w.rotate s)|
      ≤ |X T - riccatiFixedPt θ w| * q ^ (s / w.length) :=
        abs_sub_riccatiFixedPt_rotate_le hθ hw (hK_nonneg hXT) hstep s
    _ ≤ max R 0 * ((1 / q) * η ^ s) := by gcongr
    _ = (max R 0 / q) * η ^ s := by ring

end RiccatiContraction

/-! ### Threshold-switched interval trajectories and itineraries -/

section ThresholdDynamics

/-- Threshold-switched step on $\mathbb{R}$: apply $\varphi_1$ if $x > z$ and $\varphi_0$ if
$x \le z$. -/
noncomputable def thresholdStep (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) : ℝ := if x > z then φ₁ x else φ₀ x

theorem thresholdStep_def (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) :
    thresholdStep φ₀ φ₁ z x = if x > z then φ₁ x else φ₀ x := rfl

@[simp, grind =] theorem thresholdStep_of_gt {φ₀ φ₁ : ℝ → ℝ} {z x : ℝ} (h : z < x) :
    thresholdStep φ₀ φ₁ z x = φ₁ x := by simp [thresholdStep, h]

@[simp, grind =] theorem thresholdStep_of_le {φ₀ φ₁ : ℝ → ℝ} {z x : ℝ} (h : x ≤ z) :
    thresholdStep φ₀ φ₁ z x = φ₀ x := by simp [thresholdStep, not_lt.mpr h]

/-- State trajectory $X_t = (\mathrm{thresholdStep}\,\varphi_0\,\varphi_1\,z)^{[t]}(x)$. -/
noncomputable def thresholdOrbit (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) (t : ℕ) : ℝ :=
  (thresholdStep φ₀ φ₁ z)^[t] x

theorem thresholdOrbit_def (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) (t : ℕ) :
    thresholdOrbit φ₀ φ₁ z x t = (thresholdStep φ₀ φ₁ z)^[t] x := rfl

@[simp, grind =] theorem thresholdOrbit_zero (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) :
    thresholdOrbit φ₀ φ₁ z x 0 = x := rfl

@[simp, grind =] theorem thresholdOrbit_succ (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) (t : ℕ) :
    thresholdOrbit φ₀ φ₁ z x (t + 1) =
      thresholdStep φ₀ φ₁ z (thresholdOrbit φ₀ φ₁ z x t) := Function.iterate_succ_apply' _ _ _

/-- Symbolic action itinerary $A_t = \mathbf{1}_{X_t > z}$ along the threshold-switched orbit. -/
noncomputable def thresholdAction (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) (t : ℕ) : Bool := by
  classical exact decide (thresholdOrbit φ₀ φ₁ z x t > z)

theorem thresholdAction_def (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) (t : ℕ) :
    thresholdAction φ₀ φ₁ z x t =
      (by classical exact decide (thresholdOrbit φ₀ φ₁ z x t > z)) := rfl

@[simp, grind =] theorem thresholdAction_eq_true_iff (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) (t : ℕ) :
    thresholdAction φ₀ φ₁ z x t = true ↔ z < thresholdOrbit φ₀ φ₁ z x t := by
  classical simp [thresholdAction]

@[simp, grind =] theorem thresholdAction_eq_false_iff (φ₀ φ₁ : ℝ → ℝ) (z x : ℝ) (t : ℕ) :
    thresholdAction φ₀ φ₁ z x t = false ↔ thresholdOrbit φ₀ φ₁ z x t ≤ z := by
  classical simp [thresholdAction]

/-- Nonnegativity invariance for the threshold-switched Riccati orbit on $[0, \infty)$. -/
theorem riccati_thresholdOrbit_nonneg {θ : ℝ} (hθ : 0 < θ) (z : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    0 ≤ thresholdOrbit riccatiPassive (riccatiActive θ) z x t := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [thresholdOrbit_succ]
    by_cases h : z < thresholdOrbit riccatiPassive (riccatiActive θ) z x t
    · rw [thresholdStep_of_gt h]; exact riccatiActive_nonneg hθ ih
    · rw [thresholdStep_of_le (not_lt.mp h), riccatiPassive_apply]; linarith

/-- For $z < y_1$ and $x \ge 0$, the threshold-switched Riccati–Möbius orbit is eventually
all-active and converges geometrically to $y_1$ with rate $1 / (\theta + 1)^2$. -/
theorem riccati_eventually_active_and_exp_decay_of_lt_fixedPt {θ z x : ℝ} (hθ : 0 < θ)
    (hz : z < riccatiFixedPt θ [true]) (hx : 0 ≤ x) :
    ∃ T : ℕ,
      (∀ t ≥ T, thresholdAction riccatiPassive (riccatiActive θ) z x t = true) ∧
      (∀ s : ℕ, thresholdOrbit riccatiPassive (riccatiActive θ) z x (T + s) =
        (riccatiActive θ)^[s] (thresholdOrbit riccatiPassive (riccatiActive θ) z x T)) ∧
      (∀ s : ℕ, |thresholdOrbit riccatiPassive (riccatiActive θ) z x (T + s) -
          riccatiFixedPt θ [true]| ≤
        |thresholdOrbit riccatiPassive (riccatiActive θ) z x T - riccatiFixedPt θ [true]| *
          (1 / (θ + 1) ^ 2) ^ s) := by
  set y₁ := riccatiFixedPt θ [true]
  have hy₁_fix : riccatiActive θ y₁ = y₁ := riccatiActive_fixedPt hθ
  have hy₁_pos : 0 < y₁ := riccatiFixedPt_active_pos hθ
  have hstay : ∀ u : ℝ, 0 ≤ u → z < u → z < riccatiActive θ u := fun u hu hzu ↦ by
    by_cases huy : u ≤ y₁
    · have heq := hy₁_fix
      rw [riccatiActive_apply, div_eq_iff (riccatiActive_denom_pos hθ hy₁_pos.le).ne'] at heq
      have hge : u ≤ riccatiActive θ u := by
        rw [riccatiActive_apply, le_div_iff₀ (riccatiActive_denom_pos hθ hu)]
        nlinarith [show u ^ 2 ≤ y₁ ^ 2 by nlinarith]
      linarith
    · linarith [show y₁ < riccatiActive θ u by
        rw [← hy₁_fix]; exact riccatiActive_strictMonoOn hθ hy₁_pos.le hu (not_le.mp huy)]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, z < thresholdOrbit riccatiPassive (riccatiActive θ) z x T := by
    by_contra hno; push Not at hno
    have hpass : ∀ t : ℕ, thresholdOrbit riccatiPassive (riccatiActive θ) z x t = x + t := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [thresholdOrbit_succ, thresholdStep_of_le (hno t), riccatiPassive_apply, ih]
        push_cast; ring
    obtain ⟨N, hN⟩ := exists_nat_gt (z - x); linarith [hno N, hpass N]
  have hgt_all : ∀ s : ℕ, z < thresholdOrbit riccatiPassive (riccatiActive θ) z x (T + s) := by
    intro s; induction s with
    | zero => simpa using hT
    | succ s ih =>
      rw [show T + (s + 1) = (T + s) + 1 by omega, thresholdOrbit_succ, thresholdStep_of_gt ih]
      exact hstay _ (riccati_thresholdOrbit_nonneg hθ z hx _) ih
  have hiter : ∀ s : ℕ, thresholdOrbit riccatiPassive (riccatiActive θ) z x (T + s) =
      (riccatiActive θ)^[s] (thresholdOrbit riccatiPassive (riccatiActive θ) z x T) := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show T + (s + 1) = (T + s) + 1 by omega, thresholdOrbit_succ,
        thresholdStep_of_gt (hgt_all s), ih, Function.iterate_succ_apply']
  have hdecay := abs_sub_riccatiFixedPt_rotate_le hθ (w := [true]) (by simp)
    (riccati_thresholdOrbit_nonneg hθ z hx T) fun s ↦ by
      rw [thresholdOrbit_succ, thresholdStep_of_gt (hgt_all s)]; simp
  refine ⟨T, fun t ht ↦ ?_, hiter, fun s ↦ by simpa [y₁] using hdecay s⟩
  rw [thresholdAction_eq_true_iff, show t = T + (t - T) by omega]; exact hgt_all (t - T)

/-- At $z = y_1$, starting from $\varphi_0(y_1) = y_1 + 1$ yields the all-active itinerary. -/
theorem riccati_thresholdAction_at_fixedPt_passive {θ : ℝ} (hθ : 0 < θ) (t : ℕ) :
    thresholdAction riccatiPassive (riccatiActive θ) (riccatiFixedPt θ [true])
      (riccatiPassive (riccatiFixedPt θ [true])) t = true := by
  set y₁ := riccatiFixedPt θ [true]
  have hgt : ∀ k : ℕ, y₁ < thresholdOrbit riccatiPassive (riccatiActive θ) y₁
      (riccatiPassive y₁) k := fun k ↦ by
    induction k with
    | zero => simp [riccatiPassive_apply]
    | succ k ih =>
      rw [thresholdOrbit_succ, thresholdStep_of_gt ih]
      have hmono := riccatiActive_strictMonoOn hθ (riccatiFixedPt_nonneg θ [true])
        (le_trans (riccatiFixedPt_nonneg θ [true]) ih.le) ih
      rwa [riccatiActive_fixedPt hθ] at hmono
  exact (thresholdAction_eq_true_iff _ _ _ _ _).mpr (hgt t)

/-- At $z = y_1$, starting from $\varphi_1(y_1) = y_1$ yields itinerary `false, true, true, ...`. -/
theorem riccati_thresholdAction_at_fixedPt_active {θ : ℝ} (hθ : 0 < θ) :
    thresholdAction riccatiPassive (riccatiActive θ) (riccatiFixedPt θ [true])
      (riccatiActive θ (riccatiFixedPt θ [true])) 0 = false ∧
    ∀ t : ℕ, thresholdAction riccatiPassive (riccatiActive θ) (riccatiFixedPt θ [true])
      (riccatiActive θ (riccatiFixedPt θ [true])) (t + 1) = true := by
  rw [riccatiActive_fixedPt hθ]; refine ⟨by simp [thresholdAction_eq_false_iff], fun t ↦ ?_⟩
  rw [thresholdAction_eq_true_iff, thresholdOrbit_def, Function.iterate_succ_apply,
    thresholdStep_of_le le_rfl, ← thresholdOrbit_def, ← thresholdAction_eq_true_iff]
  exact riccati_thresholdAction_at_fixedPt_passive hθ t

end ThresholdDynamics

/-! ### Vanishing-discount Laurent expansions for eventually periodic sequences -/

section VanishingDiscountLaurent

private lemma tendsto_nhdsLT_one {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) := (hf.tendsto 1).mono_left nhdsWithin_le_nhds

private lemma summable_pow_mul_of_le {e b : ℕ → ℝ} {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hb : Summable b) (hle : ∀ s : ℕ, |e s| ≤ b s) : Summable (fun s : ℕ ↦ β ^ s * e s) :=
  Summable.of_norm_bounded hb fun s ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hβ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hβ.1.le hβ.2.le)).trans (hle s)

private lemma tsum_periodic_eq_div {n : ℕ} (hn : 0 < n) {d : ℕ → ℝ}
    (hd : ∀ s, d (s + n) = d s) {β : ℝ} (hβ : |β| < 1) :
    Summable (fun s : ℕ ↦ β ^ s * d s) ∧
    ∑' s : ℕ, β ^ s * d s = (∑ s ∈ Finset.range n, β ^ s * d s) / (1 - β ^ n) := by
  have hd_mod : ∀ s, d s = d (s % n) := fun s ↦ by
    have hq : ∀ q r, d (r + q * n) = d r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [show r + (q + 1) * n = (r + q * n) + n by ring, hd, ih]
    simpa [show s % n + s / n * n = s by
      have := Nat.div_add_mod s n; linarith [Nat.mul_comm n (s / n)]] using hq (s / n) (s % n)
  have hsum : Summable (fun s : ℕ ↦ β ^ s * d s) := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg β) hβ).mul_left (∑ r ∈ Finset.range n, |d r|))
    fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm (∑ r ∈ Finset.range n, |d r|), hd_mod s]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun r ↦ |d r|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt s hn))) (by positivity)
  let e : ℕ × Fin n ≃ ℕ :=
    { toFun := fun p ↦ p.1 * n + p.2.1, invFun := fun s ↦ (s / n, ⟨s % n, Nat.mod_lt s hn⟩)
      left_inv := fun ⟨q, ⟨r, hr⟩⟩ ↦ by
        ext <;> dsimp only
        · rw [mul_comm q n, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, add_zero]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      right_inv := fun s ↦ by
        dsimp only; have := Nat.div_add_mod s n; rwa [Nat.mul_comm] at this }
  refine ⟨hsum, ?_⟩
  rw [(Equiv.tsum_eq e (fun s ↦ β ^ s * d s)).symm,
    show (∑' p : ℕ × Fin n, β ^ e p * d (e p)) = ∑' q : ℕ, ∑' r : Fin n,
      β ^ (e (q, r)) * d (e (q, r)) from (hsum.comp_injective e.injective).tsum_prod]
  have hinner : ∀ q : ℕ, (∑' r : Fin n, β ^ (e (q, r)) * d (e (q, r))) =
      (β ^ n) ^ q * ∑ s ∈ Finset.range n, β ^ s * d s := fun q ↦ by
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range (fun s ↦ β ^ s * d s) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change β ^ (q * n + r.1) * d (q * n + r.1) = (β ^ n) ^ q * (β ^ r.1 * d r.1)
    rw [hd_mod (q * n + r.1), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2, pow_add, pow_mul]
    ring
  simp_rw [hinner]; rw [tsum_mul_right, (hasSum_geometric_of_abs_lt_one
    (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg β) hβ hn.ne')).tsum_eq, div_eq_inv_mul]

private lemma vanishingDiscount_sub_eq {u : ℕ → ℝ} {T n : ℕ} (hn : 0 < n)
    {d : ℕ → ℝ} (hd : ∀ s, d (s + n) = d s) {μ : ℝ} {e : ℕ → ℝ} {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hsum_e : Summable (fun s : ℕ ↦ β ^ s * e s))
    (hu : ∀ s : ℕ, u (T + s) = μ + d s + e s) :
    (∑' t : ℕ, β ^ t * u t) - μ / (1 - β) = (∑ t ∈ Finset.range T, β ^ t * (u t - μ)) +
      β ^ T * (∑' s : ℕ, β ^ s * d s) + β ^ T * (∑' s : ℕ, β ^ s * e s) := by
  have habs : |β| < 1 := abs_lt.mpr ⟨by linarith [hβ.1], hβ.2⟩
  have hsum_d := (tsum_periodic_eq_div hn hd habs).1
  have hsum_μ := (summable_geometric_of_abs_lt_one habs).mul_right μ
  have hdecomp : (fun s : ℕ ↦ β ^ (s + T) * (u (s + T) - μ)) =
      fun s : ℕ ↦ β ^ T * (β ^ s * d s) + β ^ T * (β ^ s * e s) := by
    ext s; rw [add_comm s T, hu s, pow_add]; ring
  have hsum_sub : Summable (fun t : ℕ ↦ β ^ t * (u t - μ)) := (summable_nat_add_iff T).mp <|
    hdecomp ▸ (hsum_d.mul_left (β ^ T)).add (hsum_e.mul_left (β ^ T))
  have hsum_u : Summable (fun t : ℕ ↦ β ^ t * u t) :=
    (show (fun t : ℕ ↦ β ^ t * (u t - μ) + β ^ t * μ) = fun t ↦ β ^ t * u t by ext t; ring) ▸
      hsum_sub.add hsum_μ
  rw [show μ / (1 - β) = ∑' t : ℕ, β ^ t * μ by
        rw [tsum_mul_right, tsum_geometric_of_abs_lt_one habs, div_eq_inv_mul, mul_comm],
    ← hsum_u.tsum_sub hsum_μ,
    show (fun t : ℕ ↦ β ^ t * u t - β ^ t * μ) = fun t ↦ β ^ t * (u t - μ) by ext t; ring,
    ← hsum_sub.sum_add_tsum_nat_add T, hdecomp,
    (hsum_d.mul_left (β ^ T)).tsum_add (hsum_e.mul_left (β ^ T)),
    tsum_mul_left, tsum_mul_left, add_assoc]

/-- **Exact centered-periodic Abelian limit**: if $d : \mathbb{N} \to \mathbb{R}$ is $n$-periodic
($n \ge 1$) with zero period sum $\sum_{s < n} d_s = 0$, then
$\sum_{s = 0}^\infty \beta^s d_s \to -\frac{1}{n} \sum_{s < n} s\, d_s$ as $\beta \to 1^-$. -/
theorem tendsto_tsum_periodic_centered {n : ℕ} (hn : 0 < n) {d : ℕ → ℝ}
    (hd : ∀ s, d (s + n) = d s) (hmean : ∑ s ∈ Finset.range n, d s = 0) :
    Tendsto (fun β : ℝ ↦ ∑' s : ℕ, β ^ s * d s) (𝓝[<] (1 : ℝ))
      (𝓝 (-(1 / (n : ℝ)) * ∑ s ∈ Finset.range n, (s : ℝ) * d s)) := by
  have hnum : ∀ β : ℝ, ∑ s ∈ Finset.range n, β ^ s * d s =
      -(1 - β) * ∑ s ∈ Finset.range n, (∑ k ∈ Finset.range s, β ^ k) * d s := fun β ↦ by
    have hsub : ∑ s ∈ Finset.range n, β ^ s * d s = ∑ s ∈ Finset.range n, (β ^ s - 1) * d s := by
      simp_rw [sub_mul, one_mul]; rw [Finset.sum_sub_distrib, hmean, sub_zero]
    rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← show (β - 1) * ∑ k ∈ Finset.range s, β ^ k = β ^ s - 1 by
      simpa [mul_comm] using geom_sum_mul β s]; ring
  have hden : ∀ β : ℝ, 1 - β ^ n = (1 - β) * ∑ k ∈ Finset.range n, β ^ k := fun β ↦ by
    linarith [show (β - 1) * ∑ k ∈ Finset.range n, β ^ k = β ^ n - 1 by
      simpa [mul_comm] using geom_sum_mul β n]
  have hev : (fun β : ℝ ↦ ∑' s : ℕ, β ^ s * d s) =ᶠ[𝓝[<] (1 : ℝ)] fun β : ℝ ↦
      (-(∑ s ∈ Finset.range n, (∑ k ∈ Finset.range s, β ^ k) * d s)) /
        (∑ k ∈ Finset.range n, β ^ k) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β hβ
    rw [(tsum_periodic_eq_div hn hd (abs_lt.mpr ⟨by linarith [hβ.1], hβ.2⟩)).2,
      hnum β, hden β]; field_simp [show 1 - β ≠ 0 by linarith [hβ.2]]
  refine Tendsto.congr' hev.symm ?_
  convert (tendsto_nhdsLT_one
    (f := fun β : ℝ ↦ -(∑ s ∈ Finset.range n, (∑ k ∈ Finset.range s, β ^ k) * d s))
    (by fun_prop)).div (tendsto_nhdsLT_one (f := fun β : ℝ ↦ ∑ k ∈ Finset.range n, β ^ k)
      (by fun_prop)) (by simp [hn.ne']) using 2
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring

/-- **Abelian limit for absolutely summable sequences**: if $\sum_{s = 0}^\infty |e_s| < \infty$,
then $\sum_{s = 0}^\infty \beta^s e_s \to \sum_{s = 0}^\infty e_s$ as $\beta \to 1^-$. -/
theorem tendsto_tsum_summable_pow {e : ℕ → ℝ} (he : Summable (fun s ↦ |e s|)) :
    Tendsto (fun β : ℝ ↦ ∑' s : ℕ, β ^ s * e s) (𝓝[<] (1 : ℝ)) (𝓝 (∑' s : ℕ, e s)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun s ↦ |e s|) he
    (fun s ↦ by simpa using tendsto_nhdsLT_one (f := fun β : ℝ ↦ β ^ s * e s) (by fun_prop)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β hβ s
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hβ.1]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hβ.1.le hβ.2.le)

/-- **Vanishing-discount bias Laurent expansion**: for $u_{T + s} = \mu + d_s + e_s$ with $d$
$n$-periodic ($n \ge 1$) of zero period sum and $\sum_s |e_s| < \infty$,
$\sum_t \beta^t u_t - \mu / (1 - \beta) \to \sum_{t < T} (u_t - \mu) -
\frac{1}{n} \sum_{s < n} s\, d_s + \sum_s e_s$ as $\beta \to 1^-$. -/
theorem tendsto_vanishingDiscount_bias {u : ℕ → ℝ} {T n : ℕ} (hn : 0 < n)
    {d : ℕ → ℝ} (hd : ∀ s, d (s + n) = d s) (hmean : ∑ s ∈ Finset.range n, d s = 0)
    {μ : ℝ} {e : ℕ → ℝ} (he : Summable (fun s ↦ |e s|))
    (hu : ∀ s : ℕ, u (T + s) = μ + d s + e s) :
    Tendsto (fun β : ℝ ↦ (∑' t : ℕ, β ^ t * u t) - μ / (1 - β)) (𝓝[<] (1 : ℝ))
      (𝓝 ((∑ t ∈ Finset.range T, (u t - μ)) -
        (1 / (n : ℝ)) * (∑ s ∈ Finset.range n, (s : ℝ) * d s) + ∑' s : ℕ, e s)) := by
  have hev : (fun β : ℝ ↦ (∑' t : ℕ, β ^ t * u t) - μ / (1 - β)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun β : ℝ ↦ (∑ t ∈ Finset.range T, β ^ t * (u t - μ)) +
        β ^ T * (∑' s : ℕ, β ^ s * d s) + β ^ T * (∑' s : ℕ, β ^ s * e s) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β hβ
    exact vanishingDiscount_sub_eq hn hd hβ (summable_pow_mul_of_le hβ he fun _ ↦ le_rfl) hu
  refine Tendsto.congr' hev.symm ?_
  have hβT := tendsto_nhdsLT_one (f := fun β : ℝ ↦ β ^ T) (by fun_prop)
  convert ((tendsto_nhdsLT_one (f := fun β : ℝ ↦ ∑ t ∈ Finset.range T, β ^ t * (u t - μ))
      (by fun_prop)).add (hβT.mul (tendsto_tsum_periodic_centered hn hd hmean))).add
    (hβT.mul (tendsto_tsum_summable_pow he)) using 2
  simp only [one_pow, one_mul]; ring

/-- **Vanishing-discount gain Abelian limit**: $(1 - \beta) \sum_{t = 0}^\infty \beta^t u_t \to \mu$
as $\beta \to 1^-$ under the hypotheses of `Dynamics.tendsto_vanishingDiscount_bias`. -/
theorem tendsto_vanishingDiscount_gain {u : ℕ → ℝ} {T n : ℕ} (hn : 0 < n)
    {d : ℕ → ℝ} (hd : ∀ s, d (s + n) = d s) (hmean : ∑ s ∈ Finset.range n, d s = 0)
    {μ : ℝ} {e : ℕ → ℝ} (he : Summable (fun s ↦ |e s|))
    (hu : ∀ s : ℕ, u (T + s) = μ + d s + e s) :
    Tendsto (fun β : ℝ ↦ (1 - β) * ∑' t : ℕ, β ^ t * u t) (𝓝[<] (1 : ℝ)) (𝓝 μ) := by
  have hprod := ((tendsto_nhdsLT_one (f := fun β : ℝ ↦ 1 - β) (by fun_prop)).mul
    (tendsto_vanishingDiscount_bias hn hd hmean he hu)).add_const μ
  have hev : (fun β : ℝ ↦ (1 - β) * ((∑' t : ℕ, β ^ t * u t) - μ / (1 - β)) + μ) =ᶠ[𝓝[<] (1 : ℝ)]
      fun β : ℝ ↦ (1 - β) * ∑' t : ℕ, β ^ t * u t := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β hβ
    field_simp [show 1 - β ≠ 0 by linarith [hβ.2]]; ring
  simpa using hprod.congr' hev

private lemma abs_tsum_le_tsum_of_le {f b : ℕ → ℝ} (hb : Summable b)
    (hle : ∀ s : ℕ, |f s| ≤ b s) : |∑' s : ℕ, f s| ≤ ∑' s : ℕ, b s := by
  have hsa := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hb
  have hsn : Summable (fun s : ℕ ↦ ‖f s‖) := by simpa only [Real.norm_eq_abs] using hsa
  exact (show |∑' s : ℕ, f s| ≤ ∑' s : ℕ, |f s| by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsn).trans (hsa.tsum_le_tsum hle hb)

/-- Uniform Abelian limit on $K$ for uniformly geometrically bounded sequences:
$|e_x(s)| \le C \eta^s$ ($0 \le \eta < 1$) implies $\sum_s \beta^s e_x(s) \to \sum_s e_x(s)$
uniformly on $K$ as $\beta \to 1^-$. -/
theorem tendstoUniformlyOn_tsum_geom_pow {α : Type*} {K : Set α}
    {e : α → ℕ → ℝ} {C η : ℝ} (hC : 0 ≤ C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (he_le : ∀ x ∈ K, ∀ s : ℕ, |e x s| ≤ C * η ^ s) :
    TendstoUniformlyOn (fun β : ℝ ↦ fun x : α ↦ ∑' s : ℕ, β ^ s * e x s)
      (fun x : α ↦ ∑' s : ℕ, e x s) (𝓝[<] (1 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hsb := (summable_geometric_of_lt_one hη0 hη1).mul_left C
  have hmaj_le : ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
      ∀ s : ℕ, |(1 - β ^ s) * (C * η ^ s)| ≤ C * η ^ s := by
    intro β hβ s; have hc0 := mul_nonneg hC (pow_nonneg hη0 s)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hβ.1.le hβ.2.le)), abs_of_nonneg hc0]
    exact mul_le_of_le_one_left hc0 (by linarith [pow_nonneg hβ.1.le s])
  have hlim : Tendsto (fun β : ℝ ↦ ∑' s : ℕ, (1 - β ^ s) * (C * η ^ s)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (bound := fun s ↦ C * η ^ s) hsb
      (fun s ↦ tendsto_nhdsLT_one (f := fun β : ℝ ↦ (1 - β ^ s) * (C * η ^ s)) (by fun_prop))
      (by filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β hβ s
          rw [Real.norm_eq_abs]; exact hmaj_le hβ s)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
    (tendsto_order.1 hlim).2 ε hε] with β hβ hlt x hx
  have hse := Summable.of_norm_bounded hsb fun s ↦ by rw [Real.norm_eq_abs]; exact he_le x hx s
  have hmaj := Summable.of_norm_bounded hsb fun s ↦ by rw [Real.norm_eq_abs]; exact hmaj_le hβ s
  rw [Real.dist_eq, ← hse.tsum_sub (summable_pow_mul_of_le hβ hsb (he_le x hx)),
    show (fun s : ℕ ↦ e x s - β ^ s * e x s) = fun s ↦ (1 - β ^ s) * e x s by ext s; ring]
  refine (abs_tsum_le_tsum_of_le hmaj fun s ↦ ?_).trans_lt hlt
  have h0 : 0 ≤ 1 - β ^ s := sub_nonneg.mpr (pow_le_one₀ hβ.1.le hβ.2.le)
  rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left (he_le x hx s) h0

private lemma tendstoUniformlyOn_const_fn {α : Type*} {K : Set α} (g : α → ℝ) :
    TendstoUniformlyOn (fun _ : ℝ ↦ g) g (𝓝[<] (1 : ℝ)) K :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa

private lemma tendstoUniformlyOn_pow_mul_bounded {α : Type*} {K : Set α} {T : ℕ} {B : ℝ}
    {F : ℝ → α → ℝ} {L : α → ℝ} (hF : TendstoUniformlyOn F L (𝓝[<] (1 : ℝ)) K)
    (hB : ∀ x ∈ K, |L x| ≤ B) :
    TendstoUniformlyOn (fun β : ℝ ↦ fun x : α ↦ β ^ T * F β x) L (𝓝[<] (1 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢; intro ε hε
  have h1sub : Tendsto (fun β : ℝ ↦ (1 - β ^ T) * B) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using tendsto_nhdsLT_one (f := fun β : ℝ ↦ (1 - β ^ T) * B) (by fun_prop)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
    hF (ε / 2) (by positivity), (tendsto_order.1 h1sub).2 (ε / 2) (by positivity)] with
    β hβ hclose hβB x hx
  have h1β : 0 ≤ 1 - β ^ T := sub_nonneg.mpr (pow_le_one₀ hβ.1.le hβ.2.le)
  have hβT : |β ^ T| ≤ 1 := by rw [abs_pow, abs_of_pos hβ.1]; exact pow_le_one₀ hβ.1.le hβ.2.le
  rw [Real.dist_eq, show L x - β ^ T * F β x = (1 - β ^ T) * L x + β ^ T * (L x - F β x) by ring]
  have h1 : |(1 - β ^ T) * L x| ≤ (1 - β ^ T) * B := by
    rw [abs_mul, abs_of_nonneg h1β]; exact mul_le_mul_of_nonneg_left (hB x hx) h1β
  have h2 : |β ^ T * (L x - F β x)| ≤ |L x - F β x| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hβT
  linarith [abs_add_le ((1 - β ^ T) * L x) (β ^ T * (L x - F β x)),
    show |L x - F β x| < ε / 2 by simpa [Real.dist_eq] using hclose x hx]

/-- **Uniform vanishing-discount Laurent bias expansion on compact sets**:
if $u_x(T + s) = \mu + d_s + e_x(s)$ on a compact set $K$ with $d$ $n$-periodic of zero mean,
$|e_x(s)| \le C \eta^s$ ($0 \le \eta < 1$), and $x \mapsto u_x(t)$ continuous on $K$, then
$\sum_t \beta^t u_x(t) - \mu / (1 - \beta)$ converges uniformly on $K$ as $\beta \to 1^-$ to a
continuous limiting bias. -/
theorem tendstoUniformlyOn_vanishingDiscount_bias_and_continuousOn
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {u : X → ℕ → ℝ} {T n : ℕ} (hn : 0 < n)
    {d : ℕ → ℝ} (hd : ∀ s, d (s + n) = d s) (hmean : ∑ s ∈ Finset.range n, d s = 0)
    {μ : ℝ} {e : X → ℕ → ℝ} {C η : ℝ} (hC : 0 ≤ C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hu : ∀ x ∈ K, ∀ s : ℕ, u x (T + s) = μ + d s + e x s)
    (he_le : ∀ x ∈ K, ∀ s : ℕ, |e x s| ≤ C * η ^ s)
    (hu_cont : ∀ t : ℕ, ContinuousOn (fun x : X ↦ u x t) K) :
    TendstoUniformlyOn (fun β : ℝ ↦ fun x : X ↦ (∑' t : ℕ, β ^ t * u x t) - μ / (1 - β))
      (fun x : X ↦ (∑ t ∈ Finset.range T, (u x t - μ)) -
        (1 / (n : ℝ)) * (∑ s ∈ Finset.range n, (s : ℝ) * d s) + ∑' s : ℕ, e x s)
      (𝓝[<] (1 : ℝ)) K ∧
    ContinuousOn (fun x : X ↦ (∑ t ∈ Finset.range T, (u x t - μ)) -
      (1 / (n : ℝ)) * (∑ s ∈ Finset.range n, (s : ℝ) * d s) + ∑' s : ℕ, e x s) K := by
  have hsb := (summable_geometric_of_lt_one hη0 hη1).mul_left C
  have he_cont : ∀ s : ℕ, ContinuousOn (fun x : X ↦ e x s) K := fun s ↦
    ((hu_cont (T + s)).sub (continuousOn_const (c := μ + d s))).congr fun x hx ↦ by
      change e x s = u x (T + s) - (μ + d s); linarith [hu x hx s]
  have hlim_cont : ContinuousOn (fun x : X ↦ (∑ t ∈ Finset.range T, (u x t - μ)) -
      (1 / (n : ℝ)) * (∑ s ∈ Finset.range n, (s : ℝ) * d s) + ∑' s : ℕ, e x s) K :=
    ((continuousOn_finsetSum _ fun t _ ↦
      (hu_cont t).sub continuousOn_const).sub continuousOn_const).add
      (continuousOn_tsum he_cont hsb fun s x hx ↦ by rw [Real.norm_eq_abs]; exact he_le x hx s)
  have hterm_unif : ∀ t : ℕ, TendstoUniformlyOn
      (fun β : ℝ ↦ fun x : X ↦ β ^ t * (u x t - μ)) (fun x : X ↦ u x t - μ) (𝓝[<] (1 : ℝ)) K := by
    intro t; by_cases hne : K.Nonempty
    · obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne ((hu_cont t).sub continuousOn_const).abs
      exact tendstoUniformlyOn_pow_mul_bounded (tendstoUniformlyOn_const_fn _) fun x hx ↦ hmax hx
    · exact tendstoUniformlyOn_pow_mul_bounded (B := 0) (tendstoUniformlyOn_const_fn _)
        fun x hx ↦ (hne ⟨x, hx⟩).elim
  have hpart1 : ∀ k : ℕ, TendstoUniformlyOn
      (fun β : ℝ ↦ fun x : X ↦ ∑ t ∈ Finset.range k, β ^ t * (u x t - μ))
      (fun x : X ↦ ∑ t ∈ Finset.range k, (u x t - μ)) (𝓝[<] (1 : ℝ)) K := fun k ↦ by
    induction k with
    | zero => exact tendstoUniformlyOn_const_fn _
    | succ k ih =>
      convert ih.add (hterm_unif k) using 3 <;> simp only [Finset.sum_range_succ, Pi.add_apply]
  have hpart2 : TendstoUniformlyOn (fun β : ℝ ↦ fun _ : X ↦ β ^ T * (∑' s : ℕ, β ^ s * d s))
      (fun _ : X ↦ -(1 / (n : ℝ)) * ∑ s ∈ Finset.range n, (s : ℝ) * d s) (𝓝[<] (1 : ℝ)) K := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hlim := (tendsto_nhdsLT_one (f := fun β : ℝ ↦ β ^ T) (by fun_prop)).mul
      (tendsto_tsum_periodic_centered hn hd hmean)
    rw [one_pow, one_mul, Metric.tendsto_nhds] at hlim
    filter_upwards [hlim ε hε] with β hβ _ _; rwa [dist_comm]
  have hpart3 := tendstoUniformlyOn_pow_mul_bounded (T := T)
    (tendstoUniformlyOn_tsum_geom_pow hC hη0 hη1 he_le) fun x hx ↦
      abs_tsum_le_tsum_of_le hsb (he_le x hx)
  have hcomb : TendstoUniformlyOn
      (fun β : ℝ ↦ fun x : X ↦ (∑ t ∈ Finset.range T, β ^ t * (u x t - μ)) +
        β ^ T * (∑' s : ℕ, β ^ s * d s) + β ^ T * (∑' s : ℕ, β ^ s * e x s))
      (fun x : X ↦ (∑ t ∈ Finset.range T, (u x t - μ)) -
        (1 / (n : ℝ)) * (∑ s ∈ Finset.range n, (s : ℝ) * d s) + ∑' s : ℕ, e x s)
      (𝓝[<] (1 : ℝ)) K := by
    convert ((hpart1 T).add hpart2).add hpart3 using 2; simp only [Pi.add_apply]; ring
  refine ⟨?_, hlim_cont⟩
  rw [Metric.tendstoUniformlyOn_iff] at hcomb ⊢; intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num), hcomb ε hε] with β hβ hclose x hx
  rw [vanishingDiscount_sub_eq hn hd hβ (summable_pow_mul_of_le hβ hsb (he_le x hx)) (hu x hx)]
  exact hclose x hx

end VanishingDiscountLaurent

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- Golden-ratio fixed-point witness: at $\theta = 1$,
`Dynamics.riccatiFixedPt 1 [true] = (Real.sqrt 5 - 1) / 2`. -/
theorem riccatiFixedPt_one_active : riccatiFixedPt 1 [true] = (Real.sqrt 5 - 1) / 2 := by
  rw [riccatiFixedPt_active_eq (by norm_num)]; ring_nf

/-- Explicit $1 / 4$-contraction witness for `Dynamics.riccatiActive 1` on $[0, \infty)$. -/
theorem abs_riccatiActive_one_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |riccatiActive 1 x - riccatiActive 1 y| ≤ (1 / 4 : ℝ) * |x - y| := by
  simpa [show (1 + 1 : ℝ) ^ 2 = 4 by norm_num] using
    abs_riccatiActive_sub_le (θ := 1) (by norm_num) hx hy

/-- Explicit period-$2$ vanishing-discount Laurent witness: for $u_t = 1 + (-1)^t$,
$\sum_{t = 0}^\infty \beta^t u_t - 1 / (1 - \beta) \to 1 / 2$ as $\beta \to 1^-$. -/
theorem tendsto_vanishingDiscount_periodTwo_witness :
    Tendsto (fun β : ℝ ↦ (∑' t : ℕ, β ^ t * (1 + (-1 : ℝ) ^ t)) - 1 / (1 - β))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  convert tendsto_vanishingDiscount_bias (u := fun t ↦ 1 + (-1 : ℝ) ^ t) (T := 0) (n := 2)
    (d := fun s ↦ (-1 : ℝ) ^ s) (by norm_num) (fun s ↦ by rw [pow_add]; norm_num)
    (by simp [Finset.sum_range_succ]) (μ := 1) (e := fun _ ↦ 0) (by simp) (fun _ ↦ by simp) using 2
  simp [Finset.sum_range_succ]

end ConcreteWitnesses

end Dynamics
