module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slack-Variable Augmented Lagrangian Formulation and $C^1 \setminus C^2$ Elimination

This module develops the mathematical foundations of slack-variable Augmented Lagrangian
formulations for box- and inequality-constrained nonlinear programs on coordinate spaces
`ι → ℝ`:

1. **Box clamping projection**: `AugmentedLagrangian.clampBox` onto `Set.Icc l b`, its
   coordinatewise `clampBox_def` / `clampBox_apply` / `clampBox_mem_Icc` / `clampBox_eq_self`
   API, Euclidean variational inequality characterization `eq_clampBox_iff`, and minimum squared
   distance characterization `isMinOn_dotProduct_sub_sq_iff`.
2. **Slack-equality NLP reformulation**: exact feasibility, global optimality (`IsMinOn`), and
   local optimality (`IsLocalMinOn`) equivalence between two-sided inequality-constrained NLPs
   `u ∈ Set.Icc uMin uMax ∧ c u ∈ Set.Icc sMin sMax` and slack-equality NLPs
   `u ∈ Set.Icc uMin uMax ∧ s ∈ Set.Icc sMin sMax ∧ c u - s = 0`, together with the asymmetric
   upper-bound equivalence under `0 ≤ h u` on `Set.Icc uMin uMax` and a `Fin 2` witness showing
   strict inclusion when `h` takes negative values.
3. **Augmented Lagrangian and Rockafellar–Bertsekas $C^1 \setminus C^2$ elimination**:
   `AugmentedLagrangian.augLagObjective`, $C^n$ regularity, unique closed-form slack minimizer
   `AugmentedLagrangian.optimalSlack`, eliminated objective `AugmentedLagrangian.eliminatedAugLag`,
   and a concrete `Fin 1 → ℝ` $C^1 \setminus C^2$ sharpness witness.
4. **First- and second-order callbacks and positive diagonal scaling**: exact joint Fréchet
   derivative of `augLagObjective` in `(u, s)`, exact `2 × 2` block Hessian
   `AugmentedLagrangian.augLagBlockHessian` and Gauss–Newton approximation
   `AugmentedLagrangian.gaussNewtonBlockHessian`, symmetry and agreement lemmas, and positive
   diagonal scaling invariance of feasible sets and minimizers.

## Main declarations

- `AugmentedLagrangian.clampBox`, `AugmentedLagrangian.clampBox_def`,
  `AugmentedLagrangian.clampBox_apply`, `AugmentedLagrangian.clampBox_mem_Icc`,
  `AugmentedLagrangian.clampBox_eq_self`, `AugmentedLagrangian.eq_clampBox_iff`,
  `AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff`.
- `AugmentedLagrangian.twoSidedFeasibleSet`, `AugmentedLagrangian.slackFeasibleSet`,
  `AugmentedLagrangian.image_fst_slackFeasibleSet`,
  `AugmentedLagrangian.isMinOn_twoSidedFeasibleSet_iff`,
  `AugmentedLagrangian.isLocalMinOn_twoSidedFeasibleSet_iff`,
  `AugmentedLagrangian.mem_asymIneq_iff_exists_nonneg_slack`,
  `AugmentedLagrangian.exists_strict_ssubset_nonneg_slack_fin2`.
- `AugmentedLagrangian.augLagObjective`, `AugmentedLagrangian.augLagObjective_def`,
  `AugmentedLagrangian.augLagObjective_of_eq`, `AugmentedLagrangian.contDiff_augLagObjective`,
  `AugmentedLagrangian.optimalSlack`, `AugmentedLagrangian.isMinOn_augLagObjective_iff`,
  `AugmentedLagrangian.eliminatedAugLag`,
  `AugmentedLagrangian.exists_contDiff_one_not_differentiableAt_fderiv_eliminatedAugLag`.
- `AugmentedLagrangian.hasFDerivAt_augLagObjective`,
  `AugmentedLagrangian.augLagBlockHessian`, `AugmentedLagrangian.gaussNewtonBlockHessian`,
  `AugmentedLagrangian.isSymm_augLagBlockHessian`,
  `AugmentedLagrangian.augLagBlockHessian_eq_gaussNewtonBlockHessian`,
  `AugmentedLagrangian.scaledFeasibleSet_eq`,
  `AugmentedLagrangian.isMinOn_scaled_iff`,
  `AugmentedLagrangian.isLocalMinOn_scaled_iff`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace AugmentedLagrangian

/-! ### 1. Box Clamping Projection and Euclidean Variational Characterization -/

section BoxClamping

/-- Coordinatewise projection (clamping) of `x : ι → ℝ` onto the box `Set.Icc l b`. -/
def clampBox {ι : Type*} (l b x : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (l i) (min (b i) (x i))

lemma clampBox_def {ι : Type*} (l b x : ι → ℝ) :
    clampBox l b x = fun i ↦ max (l i) (min (b i) (x i)) :=
  rfl

@[simp, grind =] lemma clampBox_apply {ι : Type*} (l b x : ι → ℝ) (i : ι) :
    clampBox l b x i = max (l i) (min (b i) (x i)) :=
  rfl

/-- Whenever `l ≤ b`, `clampBox l b x` belongs to `Set.Icc l b`. -/
theorem clampBox_mem_Icc {ι : Type*} {l b : ι → ℝ} (hlb : l ≤ b) (x : ι → ℝ) :
    clampBox l b x ∈ Set.Icc l b :=
  ⟨fun i ↦ le_max_left (l i) _, fun i ↦ max_le (hlb i) (min_le_left (b i) _)⟩

/-- Every point `x ∈ Set.Icc l b` is fixed by `clampBox l b`. -/
@[simp] theorem clampBox_eq_self {ι : Type*} {l b x : ι → ℝ} (hx : x ∈ Set.Icc l b) :
    clampBox l b x = x := by
  ext i
  rw [clampBox_apply, min_eq_right (hx.2 i), max_eq_right (hx.1 i)]

/-- On a closed interval `l ≤ b`, `y = clampBox l b x` if and only if `y ∈ Set.Icc l b` and
`0 ≤ (y - x) ⬝ᵥ (q - y)` for all `q ∈ Set.Icc l b`. -/
theorem eq_clampBox_iff {ι : Type*} [Fintype ι] {l b : ι → ℝ} (hlb : l ≤ b)
    (x p : ι → ℝ) :
    p = clampBox l b x ↔ p ∈ Set.Icc l b ∧ ∀ q ∈ Set.Icc l b, 0 ≤ (p - x) ⬝ᵥ (q - p) := by
  classical
  constructor
  · rintro rfl
    refine ⟨clampBox_mem_Icc hlb x, fun q hq ↦ Finset.sum_nonneg fun i _ ↦ ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, clampBox_apply]
    rcases le_total (x i) (l i) with hxl | hxl
    · have hmin : min (b i) (x i) = x i := min_eq_right (hxl.trans (hlb i))
      rw [hmin, max_eq_left hxl]
      nlinarith [hq.1 i]
    · rcases le_total (b i) (x i) with hbx | hxb
      · rw [min_eq_left hbx, max_eq_right (hlb i)]
        nlinarith [hq.2 i]
      · rw [min_eq_right hxb, max_eq_right hxl, sub_self, zero_mul]
  · rintro ⟨hp, hvar⟩
    ext i
    rw [clampBox_apply]
    have htest : ∀ t : ℝ, l i ≤ t → t ≤ b i → 0 ≤ (p i - x i) * (t - p i) := by
      intro t ht1 ht2
      let q : ι → ℝ := Function.update p i t
      have hq : q ∈ Set.Icc l b :=
        ⟨fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa [q] using ht1
          · simpa [q, hj] using hp.1 j,
         fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa [q] using ht2
          · simpa [q, hj] using hp.2 j⟩
      have hdot := hvar q hq
      have hsum : (p - x) ⬝ᵥ (q - p) = (p i - x i) * (t - p i) := by
        rw [dotProduct, Finset.sum_eq_single i]
        · simp [q]
        · intro j _ hji
          simp [q, hji]
        · intro hi_abs
          exact (hi_abs (Finset.mem_univ i)).elim
      rwa [hsum] at hdot
    rcases lt_trichotomy (x i) (p i) with hxp | hxp | hxp
    · have hp_eq : p i = l i := by
        have hmul := htest (l i) le_rfl (hlb i)
        have : l i - p i ≥ 0 := nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hxp)
        exact le_antisymm (by linarith) (hp.1 i)
      rw [hp_eq] at hxp ⊢
      rw [min_eq_right (hxp.le.trans (hlb i)), max_eq_left hxp.le]
    · rw [hxp, min_eq_right (hp.2 i), max_eq_right (hp.1 i)]
    · have hp_eq : p i = b i := by
        have hmul := htest (b i) (hlb i) le_rfl
        have : p i - b i ≥ 0 := by nlinarith
        exact le_antisymm (hp.2 i) (by linarith)
      rw [hp_eq] at hxp ⊢
      rw [min_eq_left hxp.le, max_eq_right (hlb i)]

/-- `p = clampBox l b x` if and only if `p ∈ Set.Icc l b` and `p` minimizes squared Euclidean
distance `q ↦ (q - x) ⬝ᵥ (q - x)` over `Set.Icc l b`. -/
theorem isMinOn_dotProduct_sub_sq_iff {ι : Type*} [Fintype ι] {l b : ι → ℝ} (hlb : l ≤ b)
    (x p : ι → ℝ) :
    (p ∈ Set.Icc l b ∧ IsMinOn (fun q ↦ (q - x) ⬝ᵥ (q - x)) (Set.Icc l b) p) ↔
      p = clampBox l b x := by
  constructor
  · rintro ⟨hp, hmin⟩
    rw [eq_clampBox_iff hlb]
    refine ⟨hp, fun q hq ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    let t : ℝ := min 1 (-((p - x) ⬝ᵥ (q - p)) / ((q - p) ⬝ᵥ (q - p)))
    have hq_ne : 0 < (q - p) ⬝ᵥ (q - p) := by
      have hnonneg : 0 ≤ (q - p) ⬝ᵥ (q - p) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (q i - p i)
      refine lt_of_le_of_ne hnonneg ?_
      intro hzero
      have hqp : q - p = 0 := by
        ext i
        have hi : (q i - p i) * (q i - p i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (q j - p j))).mp
            hzero.symm i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
      rw [hqp, dotProduct_zero] at hlt
      exact hlt.false
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hq_ne)
    have ht_le : t ≤ 1 := min_le_left 1 _
    let r : ι → ℝ := (1 - t) • p + t • q
    have hr_mem : r ∈ Set.Icc l b := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (hp.1 i) (sub_nonneg.mpr ht_le)
        have h2 := mul_le_mul_of_nonneg_left (hq.1 i) ht_pos.le
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have h1 := mul_le_mul_of_nonneg_left (hp.2 i) (sub_nonneg.mpr ht_le)
        have h2 := mul_le_mul_of_nonneg_left (hq.2 i) ht_pos.le
        simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    have hdiff : r - x = (p - x) + t • (q - p) := by
      ext i
      simp only [r, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hexpand : (r - x) ⬝ᵥ (r - x) =
        (p - x) ⬝ᵥ (p - x) + 2 * t * ((p - x) ⬝ᵥ (q - p)) +
          t ^ 2 * ((q - p) ⬝ᵥ (q - p)) := by
      rw [hdiff, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm (q - p) (p - x)]
      ring
    have ht_bound : t * ((q - p) ⬝ᵥ (q - p)) ≤ -((p - x) ⬝ᵥ (q - p)) := by
      have hle : t ≤ -((p - x) ⬝ᵥ (q - p)) / ((q - p) ⬝ᵥ (q - p)) := min_le_right 1 _
      exact (le_div_iff₀ hq_ne).mp hle
    have hstrict : (r - x) ⬝ᵥ (r - x) < (p - x) ⬝ᵥ (p - x) := by
      rw [hexpand]
      nlinarith
    have hmin_r : (p - x) ⬝ᵥ (p - x) ≤ (r - x) ⬝ᵥ (r - x) := hmin hr_mem
    linarith
  · intro hp_eq
    obtain ⟨hp, hvar⟩ := (eq_clampBox_iff hlb x p).mp hp_eq
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hdiff : q - x = (p - x) + (q - p) := by ext i; simp
    have hexpand : (q - x) ⬝ᵥ (q - x) =
        (p - x) ⬝ᵥ (p - x) + 2 * ((p - x) ⬝ᵥ (q - p)) + (q - p) ⬝ᵥ (q - p) := by
      rw [hdiff, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (q - p) (p - x)]
      ring
    have h1 : 0 ≤ (p - x) ⬝ᵥ (q - p) := hvar q hq
    have h2 : 0 ≤ (q - p) ⬝ᵥ (q - p) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (q i - p i)
    have hle : (p - x) ⬝ᵥ (p - x) ≤ (q - x) ⬝ᵥ (q - x) := by
      rw [hexpand]
      linarith
    exact hle

end BoxClamping

/-! ### 2. Slack-Equality Reformulation of Inequality-Constrained NLPs -/

section SlackReformulation

/-- Feasible set for two-sided inequality constraints: `u ∈ [uMin, uMax]` and
`c u ∈ [sMin, sMax]`. -/
def twoSidedFeasibleSet {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) :
    Set (UIdx → ℝ) :=
  {u | u ∈ Set.Icc uMin uMax ∧ c u ∈ Set.Icc sMin sMax}

@[simp, grind =] lemma mem_twoSidedFeasibleSet_iff {UIdx MIdx : Type*}
    {c : (UIdx → ℝ) → (MIdx → ℝ)} {uMin uMax : UIdx → ℝ} {sMin sMax : MIdx → ℝ} {u : UIdx → ℝ} :
    u ∈ twoSidedFeasibleSet c uMin uMax sMin sMax ↔
      u ∈ Set.Icc uMin uMax ∧ c u ∈ Set.Icc sMin sMax :=
  Iff.rfl

/-- Feasible set for the slack-equality reformulation: `(u, s)` with `u ∈ [uMin, uMax]`,
`s ∈ [sMin, sMax]`, and `c u - s = 0`. -/
def slackFeasibleSet {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) :
    Set ((UIdx → ℝ) × (MIdx → ℝ)) :=
  {p | p.1 ∈ Set.Icc uMin uMax ∧ p.2 ∈ Set.Icc sMin sMax ∧ c p.1 - p.2 = 0}

@[simp, grind =] lemma mem_slackFeasibleSet_iff {UIdx MIdx : Type*}
    {c : (UIdx → ℝ) → (MIdx → ℝ)} {uMin uMax : UIdx → ℝ} {sMin sMax : MIdx → ℝ}
    {p : (UIdx → ℝ) × (MIdx → ℝ)} :
    p ∈ slackFeasibleSet c uMin uMax sMin sMax ↔
      p.1 ∈ Set.Icc uMin uMax ∧ p.2 ∈ Set.Icc sMin sMax ∧ c p.1 - p.2 = 0 :=
  Iff.rfl

/-- The first-coordinate projection of `slackFeasibleSet` equals `twoSidedFeasibleSet`. -/
@[simp] theorem image_fst_slackFeasibleSet {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) :
    Prod.fst '' slackFeasibleSet c uMin uMax sMin sMax =
      twoSidedFeasibleSet c uMin uMax sMin sMax := by
  ext u
  constructor
  · rintro ⟨⟨u', s⟩, ⟨hu', hs, hcs⟩, rfl⟩
    have hs_eq : s = c u' := (sub_eq_zero.mp hcs).symm
    exact ⟨hu', hs_eq ▸ hs⟩
  · rintro ⟨hu, hc⟩
    exact ⟨(u, c u), ⟨hu, hc, sub_self (c u)⟩, rfl⟩

/-- Global optimality equivalence between the two-sided inequality NLP and the slack-equality
NLP: `u` minimizes `f` on `twoSidedFeasibleSet` if and only if `(u, c u)` minimizes `(u, s) ↦ f u`
on `slackFeasibleSet`. -/
theorem isMinOn_twoSidedFeasibleSet_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) {u : UIdx → ℝ} :
    IsMinOn f (twoSidedFeasibleSet c uMin uMax sMin sMax) u ↔
      IsMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, c u) := by
  constructor
  · intro hmin ⟨v, s⟩ ⟨hv, hs, hcs⟩
    have hs_eq : s = c v := (sub_eq_zero.mp hcs).symm
    exact hmin ⟨hv, hs_eq ▸ hs⟩
  · intro hmin v ⟨hv, hcv⟩
    exact hmin (a := (v, c v)) ⟨hv, hcv, sub_self (c v)⟩

/-- Local optimality equivalence between the two-sided inequality NLP and the slack-equality NLP
when `c` is continuous at `u`. -/
theorem isLocalMinOn_twoSidedFeasibleSet_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ) {u : UIdx → ℝ} (hc : ContinuousAt c u) :
    IsLocalMinOn f (twoSidedFeasibleSet c uMin uMax sMin sMax) u ↔
      IsLocalMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, c u) := by
  constructor
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    rcases (Filter.eventually_iff_exists_mem).mp hloc with ⟨U, hU, hle⟩
    refine Filter.eventually_iff_exists_mem.mpr ⟨U ×ˢ Set.univ,
      prod_mem_nhds hU Filter.univ_mem, ?_⟩
    rintro ⟨v, s⟩ ⟨hvU, _⟩ ⟨hv, hs, hcs⟩
    have hs_eq : s = c v := (sub_eq_zero.mp hcs).symm
    exact hle v hvU ⟨hv, hs_eq ▸ hs⟩
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hcont : ContinuousAt (fun v ↦ (v, c v)) u := continuousAt_id.prodMk hc
    have hpull := hcont.tendsto.eventually hloc
    filter_upwards [hpull] with v hv ⟨hv_box, hcv_box⟩
    exact hv ⟨hv_box, hcv_box, sub_self (c v)⟩

/-- When `h u ≥ 0` on the control box `Set.Icc uMin uMax`, replacing the one-sided inequality
`h u ≤ hMax` by `∃ s ∈ Set.Icc 0 hMax, h u = s` is exact. -/
theorem mem_asymIneq_iff_exists_nonneg_slack {UIdx HIdx : Type*}
    {h : (UIdx → ℝ) → (HIdx → ℝ)} {uMin uMax : UIdx → ℝ} {hMax : HIdx → ℝ}
    (hh : ∀ u ∈ Set.Icc uMin uMax, 0 ≤ h u) {u : UIdx → ℝ} :
    (u ∈ Set.Icc uMin uMax ∧ h u ≤ hMax) ↔
      (u ∈ Set.Icc uMin uMax ∧ ∃ s ∈ Set.Icc (0 : HIdx → ℝ) hMax, h u = s) := by
  constructor
  · rintro ⟨hu, hle⟩
    exact ⟨hu, h u, ⟨hh u hu, hle⟩, rfl⟩
  · rintro ⟨hu, s, hs, rfl⟩
    exact ⟨hu, hs.2⟩

/-- Sharpness witness for asymmetric upper-bound slack reformulation: on `Fin 2`, when a
constraint `h` takes a strictly negative value on `Set.Icc uMin uMax`, imposing `0 ≤ s` makes
the slack-feasible projection a strict subset (`⊂`) of `{u ∈ Set.Icc uMin uMax | h u ≤ hMax}`. -/
theorem exists_strict_ssubset_nonneg_slack_fin2 :
    ∃ (h : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uMin uMax hMax : Fin 2 → ℝ),
      uMin ≤ uMax ∧ (0 : Fin 2 → ℝ) ≤ hMax ∧
      {u ∈ Set.Icc uMin uMax | ∃ s ∈ Set.Icc (0 : Fin 2 → ℝ) hMax, h u = s} ⊂
        {u ∈ Set.Icc uMin uMax | h u ≤ hMax} := by
  refine ⟨fun u ↦ u, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ by norm_num, fun _ ↦ zero_le_one, ?_⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rintro u ⟨hu, s, hs, rfl⟩
    exact ⟨hu, hs.2⟩
  · intro heq
    have hmem : (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈
        {u ∈ Set.Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1) | u ≤ fun _ ↦ 1} :=
      ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩, fun _ ↦ by norm_num⟩
    rw [← heq] at hmem
    rcases hmem with ⟨_, s, hs, hs_eq⟩
    have h0 := congr_fun hs_eq 0
    have hs0 : (0 : ℝ) ≤ s 0 := hs.1 0
    linarith

end SlackReformulation

/-! ### 3. Slack-Explicit Augmented Lagrangian and $C^1 \setminus C^2$ Elimination -/

section AugmentedLagrangianAndElimination

/-- Slack-explicit Augmented Lagrangian objective:
$L_\rho(u, s; y) = f(u) + y^\top (c(u) - s) + \frac{\rho}{2} (c(u) - s) \cdot (c(u) - s)$. -/
def augLagObjective {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) : ℝ :=
  f u + y ⬝ᵥ (c u - s) + (ρ / 2) * ((c u - s) ⬝ᵥ (c u - s))

lemma augLagObjective_def {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    augLagObjective f c y ρ u s =
      f u + y ⬝ᵥ (c u - s) + (ρ / 2) * ((c u - s) ⬝ᵥ (c u - s)) :=
  rfl

/-- On the constraint manifold `c u = s`, `augLagObjective` collapses to `f u`. -/
@[simp] theorem augLagObjective_of_eq {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} {s : MIdx → ℝ} (hcs : c u = s) :
    augLagObjective f c y ρ u s = f u := by
  simp [augLagObjective_def, hcs]

/-- Joint `C^n` smoothness of `(u, s) ↦ augLagObjective f c y ρ u s` when `f` and `c` are `C^n`
and `UIdx`, `MIdx` are finite. -/
theorem contDiff_augLagObjective {UIdx MIdx : Type*} [Fintype UIdx] [Fintype MIdx]
    {n : WithTop ℕ∞} {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    (hf : ContDiff ℝ n f) (hc : ContDiff ℝ n c) (y : MIdx → ℝ) (ρ : ℝ) :
    ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2) := by
  have hc_fst : ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1) := hc.comp contDiff_fst
  have hdiff : ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 - p.2) :=
    hc_fst.sub contDiff_snd
  have hcoord : ∀ i : MIdx, ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 i - p.2 i) :=
    fun i ↦ (contDiff_pi.mp hdiff i)
  have hlin : ContDiff ℝ n (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ y ⬝ᵥ (c p.1 - p.2)) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hcoord i)
  have hquad : ContDiff ℝ n
      (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ (ρ / 2) * ((c p.1 - p.2) ⬝ᵥ (c p.1 - p.2))) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ (hcoord i).mul (hcoord i))
  exact ((hf.comp contDiff_fst).add hlin).add hquad

/-- Closed-form Rockafellar–Bertsekas optimal bounded slack vector
`s*(u) = clampBox sMin sMax (c u + ρ⁻¹ • y)`. -/
def optimalSlack {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) : MIdx → ℝ :=
  clampBox sMin sMax (c u + ρ⁻¹ • y)

lemma optimalSlack_def {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) :
    optimalSlack c y ρ sMin sMax u = clampBox sMin sMax (c u + ρ⁻¹ • y) :=
  rfl

@[simp, grind =] lemma optimalSlack_apply {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) (i : MIdx) :
    optimalSlack c y ρ sMin sMax u i = max (sMin i) (min (sMax i) (c u i + ρ⁻¹ * y i)) :=
  rfl

private lemma augLagObjective_eq_sq_add {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (s : MIdx → ℝ) (u0 : UIdx → ℝ) :
    augLagObjective f c y ρ u0 s =
      (ρ / 2) * ((s - (c u0 + ρ⁻¹ • y)) ⬝ᵥ (s - (c u0 + ρ⁻¹ • y))) +
        (f u0 - (2 * ρ)⁻¹ * (y ⬝ᵥ y)) := by
  simp only [augLagObjective_def, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  have hsum :
      (∑ x : MIdx, y x * (c u0 x - s x)) +
        (∑ i : MIdx, ρ / 2 * ((c u0 i - s i) * (c u0 i - s i))) =
      (∑ i : MIdx, ρ / 2 * ((s i - (c u0 i + ρ⁻¹ * y i)) * (s i - (c u0 i + ρ⁻¹ * y i)))) -
        (∑ i : MIdx, (2 * ρ)⁻¹ * (y i * y i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hρ]
    ring
  linarith

/-- For `0 < ρ` and `sMin ≤ sMax`, `optimalSlack c y ρ sMin sMax u` is the unique minimizer of
`s ↦ augLagObjective f c y ρ u s` over `Set.Icc sMin sMax`. -/
theorem isMinOn_augLagObjective_iff {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {sMin sMax : MIdx → ℝ} (hs : sMin ≤ sMax) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    (s ∈ Set.Icc sMin sMax ∧
      IsMinOn (fun w ↦ augLagObjective f c y ρ u w) (Set.Icc sMin sMax) s) ↔
      s = optimalSlack c y ρ sMin sMax u := by
  rw [optimalSlack_def, ← isMinOn_dotProduct_sub_sq_iff hs (c u + ρ⁻¹ • y) s]
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  constructor <;> rintro ⟨hs_mem, hmin⟩ <;> refine ⟨hs_mem, fun w hw ↦ ?_⟩
  · have hle : augLagObjective f c y ρ u s ≤ augLagObjective f c y ρ u w := hmin hw
    rw [augLagObjective_eq_sq_add f c y hρ.ne' w u,
      augLagObjective_eq_sq_add f c y hρ.ne' s u] at hle
    exact (mul_le_mul_iff_right₀ hρ2).mp (by linarith)
  · have hle : (s - (c u + ρ⁻¹ • y)) ⬝ᵥ (s - (c u + ρ⁻¹ • y)) ≤
        (w - (c u + ρ⁻¹ • y)) ⬝ᵥ (w - (c u + ρ⁻¹ • y)) := hmin hw
    have hmul := mul_le_mul_of_nonneg_left hle hρ2.le
    change augLagObjective f c y ρ u s ≤ augLagObjective f c y ρ u w
    rw [augLagObjective_eq_sq_add f c y hρ.ne' w u,
      augLagObjective_eq_sq_add f c y hρ.ne' s u]
    linarith

/-- Rockafellar–Bertsekas slack-eliminated Augmented Lagrangian objective:
`eliminatedAugLag f c y ρ sMin sMax u :=
  augLagObjective f c y ρ u (optimalSlack c y ρ sMin sMax u)`. -/
def eliminatedAugLag {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) : ℝ :=
  augLagObjective f c y ρ u (optimalSlack c y ρ sMin sMax u)

lemma eliminatedAugLag_def {UIdx MIdx : Type*} [Fintype MIdx]
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ)) (y : MIdx → ℝ) (ρ : ℝ)
    (sMin sMax : MIdx → ℝ) (u : UIdx → ℝ) :
    eliminatedAugLag f c y ρ sMin sMax u =
      augLagObjective f c y ρ u (optimalSlack c y ρ sMin sMax u) :=
  rfl

private def scalarUpperZeroSq (t : ℝ) : ℝ :=
  if t ≤ -1 then (1 / 2 : ℝ) * (t + 1) ^ 2
  else if t ≤ 0 then 0
  else (1 / 2 : ℝ) * t ^ 2

private def scalarUpperZeroSqDeriv (t : ℝ) : ℝ :=
  if t ≤ -1 then t + 1 else if t ≤ 0 then 0 else t

private lemma hasDerivAt_scalarPiecewisePos (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2)
      (if t ≤ 0 then 0 else t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [eventually_le_nhds ht] with s hs
      simp [hs]
    simp only [ht.le, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0
  · simp only [le_rfl, ↓reduceIte, hasDerivAt_iff_tendsto_slope]
    have hslope :
        (fun s : ℝ ↦ slope (fun x ↦ if x ≤ 0 then (0 : ℝ) else (1 / 2) * x ^ 2) 0 s) =ᶠ[𝓝[≠] 0]
          fun s : ℝ ↦ if s ≤ 0 then 0 else (1 / 2 : ℝ) * s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      by_cases hle : s ≤ 0
      · simp [slope, hle]
      · simp only [slope, hle, ↓reduceIte, le_rfl, sub_zero, vsub_eq_sub, smul_eq_mul]
        field_simp [hs]
    refine Filter.Tendsto.congr' hslope.symm ?_
    have hlim : Filter.Tendsto (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s)
        (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      rw [Real.dist_eq, sub_zero]
      split_ifs
      · simpa using hε
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hpos : (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 / 2) * s ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp [not_le.mpr hs]
    simp only [not_le.mpr ht, ↓reduceIte]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hd.congr_of_eventuallyEq hpos

private lemma hasDerivAt_scalarUpperZeroSq (t : ℝ) :
    HasDerivAt scalarUpperZeroSq (scalarUpperZeroSqDeriv t) t := by
  by_cases ht : (-1 : ℝ) < t
  · have hev : (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) =ᶠ[𝓝 t]
        scalarUpperZeroSq := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp only [scalarUpperZeroSq, not_le.mpr hs, ↓reduceIte]
    simpa [scalarUpperZeroSqDeriv, not_le.mpr ht] using
      (hasDerivAt_scalarPiecewisePos t).congr_of_eventuallyEq hev.symm
  · have ht1 : t ≤ -1 := le_of_not_gt ht
    have hlt0 : t < 0 := lt_of_le_of_lt ht1 (by norm_num)
    have hev : (fun s : ℝ ↦ if -(s + 1) ≤ 0 then (0 : ℝ) else (1 / 2) * (-(s + 1)) ^ 2) =ᶠ[𝓝 t]
        scalarUpperZeroSq := by
      filter_upwards [eventually_lt_nhds hlt0] with s hs
      by_cases hs1 : s ≤ -1
      · rcases eq_or_lt_of_le hs1 with rfl | hlt1
        · norm_num [scalarUpperZeroSq]
        · have hpos : ¬ -(s + 1) ≤ 0 := by linarith
          simp only [scalarUpperZeroSq, hs1, ↓reduceIte, hpos]
          ring
      · have hle0 : -(s + 1) ≤ 0 := by linarith
        simp only [scalarUpperZeroSq, hs1, ↓reduceIte, hs.le, hle0]
    have hinner : HasDerivAt (fun s : ℝ ↦ -(s + 1)) (-1) t :=
      ((hasDerivAt_id t).add_const 1).neg
    have hcomp : HasDerivAt
        ((fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s ^ 2) ∘ fun s : ℝ ↦ -(s + 1))
        ((if -(t + 1) ≤ 0 then (0 : ℝ) else -(t + 1)) * -1) t :=
      (hasDerivAt_scalarPiecewisePos (-(t + 1))).comp t hinner
    have hd : HasDerivAt
        (fun s : ℝ ↦ if -(s + 1) ≤ 0 then (0 : ℝ) else (1 / 2) * (-(s + 1)) ^ 2)
        ((if -(t + 1) ≤ 0 then (0 : ℝ) else -(t + 1)) * -1) t := hcomp
    have hval : (if -(t + 1) ≤ 0 then (0 : ℝ) else -(t + 1)) * -1 = scalarUpperZeroSqDeriv t := by
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · norm_num [scalarUpperZeroSqDeriv]
      · have h1 : ¬ -(t + 1) ≤ 0 := by linarith
        simp only [scalarUpperZeroSqDeriv, hlt.le, ↓reduceIte, h1]
        ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev.symm

private lemma continuous_scalarUpperZeroSqDeriv : Continuous scalarUpperZeroSqDeriv := by
  have heq : scalarUpperZeroSqDeriv = fun t : ℝ ↦ min (t + 1) 0 + max t 0 := by
    ext t
    simp only [scalarUpperZeroSqDeriv]
    split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_right h2, zero_add]
    · rw [min_eq_right (by linarith), max_eq_left (le_of_not_ge h2), zero_add]
  rw [heq]
  exact ((continuous_id.add continuous_const).min continuous_const).add
    (continuous_id.max continuous_const)

/-- Rockafellar–Bertsekas $C^1 \setminus C^2$ regularity sharpness theorem: for `c u = u` on
`Fin 1 → ℝ`, `f = 0`, `y = 0`, `ρ = 1`, and slack box `[-1, 0]`, the slack-explicit
`augLagObjective` is `C^∞`, and `eliminatedAugLag` is `C^1` (`ContDiff ℝ 1`), yet its Fréchet
derivative `fderiv ℝ (eliminatedAugLag ...)` is not differentiable at `0`. -/
theorem exists_contDiff_one_not_differentiableAt_fderiv_eliminatedAugLag :
    let f : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u ↦ u
    let y : Fin 1 → ℝ := 0
    let sMin : Fin 1 → ℝ := fun _ ↦ -1
    let sMax : Fin 1 → ℝ := 0
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ augLagObjective f c y 1 p.1 p.2) ∧
    ContDiff ℝ 1 (eliminatedAugLag f c y 1 sMin sMax) ∧
    ¬ DifferentiableAt ℝ (fderiv ℝ (eliminatedAugLag f c y 1 sMin sMax)) 0 := by
  dsimp only
  have hCinf : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        augLagObjective (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 p.1 p.2) :=
    contDiff_augLagObjective contDiff_const contDiff_id 0 1
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have heq : eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0 =
      scalarUpperZeroSq ∘ p0 := by
    ext u
    simp only [eliminatedAugLag_def, augLagObjective_def, optimalSlack_apply, Function.comp_apply,
      p0, ContinuousLinearMap.proj_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.sub_apply, Pi.zero_apply, mul_zero, zero_add, add_zero,
      scalarUpperZeroSq]
    change (0 : ℝ) * (u 0 - max (-1 : ℝ) (min (0 : ℝ) (u 0))) +
        1 / 2 * ((u 0 - max (-1 : ℝ) (min (0 : ℝ) (u 0))) *
          (u 0 - max (-1 : ℝ) (min (0 : ℝ) (u 0)))) =
      if u 0 ≤ -1 then 1 / 2 * (u 0 + 1) ^ 2 else if u 0 ≤ 0 then 0 else 1 / 2 * u 0 ^ 2
    by_cases h1 : u 0 ≤ -1
    · rw [min_eq_right (by linarith : u 0 ≤ 0), max_eq_left h1]
      simp only [h1, ↓reduceIte]; ring
    · by_cases h0 : u 0 ≤ 0
      · rw [min_eq_right h0, max_eq_right (le_of_not_ge h1)]
        simp only [h1, ↓reduceIte, h0]; ring
      · rw [min_eq_left (le_of_not_ge h0), max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
        simp only [h1, ↓reduceIte, h0]; ring
  have hC1_scalar : ContDiff ℝ 1 scalarUpperZeroSq := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun t ↦ (hasDerivAt_scalarUpperZeroSq t).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ scalarUpperZeroSq =
        fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (scalarUpperZeroSqDeriv t) := by
      ext t
      rw [(hasDerivAt_scalarUpperZeroSq t).hasFDerivAt.fderiv]
    rw [hfderiv_eq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      continuous_scalarUpperZeroSqDeriv
  have hC1 : ContDiff ℝ 1
      (eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0) :=
    heq ▸ hC1_scalar.comp p0.contDiff
  refine ⟨hCinf, hC1, fun hdiff2 ↦ ?_⟩
  let e : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
  let g := eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (fderiv ℝ g (e t)) (e 1)) 0 := by
    have hdiff2' : DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x) (e 0) :=
      (map_zero e).symm ▸ hdiff2
    exact (ContinuousLinearMap.apply ℝ ℝ (e 1)).differentiableAt.comp _
      (hdiff2'.comp 0 e.differentiableAt)
  have hfun_eq : (fun t : ℝ ↦ (fderiv ℝ g (e t)) (e 1)) = scalarUpperZeroSqDeriv := by
    ext t
    change (fderiv ℝ (eliminatedAugLag (fun _ : Fin 1 → ℝ ↦ 0) (fun u ↦ u) 0 1 (fun _ ↦ -1) 0)
      (e t)) (e 1) = scalarUpperZeroSqDeriv t
    rw [heq]
    have hp0_et : p0 (e t) = t := by simp [p0, e]
    have hsc' : HasDerivAt scalarUpperZeroSq (scalarUpperZeroSqDeriv t) (p0 (e t)) := by
      simpa [hp0_et] using hasDerivAt_scalarUpperZeroSq t
    rw [(hsc'.hasFDerivAt.comp (e t) p0.hasFDerivAt).fderiv]
    simp [p0, e]
  rw [hfun_eq] at hcomp
  have hleft : HasDerivWithinAt scalarUpperZeroSqDeriv 0 (Set.Icc (-1 / 2 : ℝ) 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-1 / 2 : ℝ) 0) (0 : ℝ)).congr
      (fun x hx ↦ ?_) (by simp [scalarUpperZeroSqDeriv])
    have hx1 : ¬ x ≤ -1 := by linarith [hx.1]
    simp [scalarUpperZeroSqDeriv, hx1, hx.2]
  have hright : HasDerivWithinAt scalarUpperZeroSqDeriv 1 (Set.Ici (0 : ℝ)) 0 := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).congr (fun x hx ↦ ?_)
      (by simp [scalarUpperZeroSqDeriv])
    have hx1 : ¬ x ≤ -1 := by linarith [Set.mem_Ici.mp hx]
    by_cases hx0 : x ≤ 0
    · simp [le_antisymm hx0 hx, scalarUpperZeroSqDeriv]
    · simp [scalarUpperZeroSqDeriv, hx1, hx0]
  have huL : UniqueDiffWithinAt ℝ (Set.Icc (-1 / 2 : ℝ) 0) 0 :=
    (uniqueDiffOn_Icc (by norm_num : (-1 / 2 : ℝ) < 0)) 0 ⟨by norm_num, le_rfl⟩
  have huR : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  have hdL := (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin huL).symm.trans
    (hleft.derivWithin huL)
  have hdR := (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin huR).symm.trans
    (hright.derivWithin huR)
  linarith

end AugmentedLagrangianAndElimination

/-! ### 4. First- and Second-Order Callbacks and Positive Diagonal Scaling -/

section CallbacksAndScaling

/-- Exact joint Fréchet derivative of `(u, s) ↦ augLagObjective f c y ρ u s` in `(u, s)`. -/
theorem hasFDerivAt_augLagObjective {UIdx MIdx : Type*} [Finite UIdx] [Fintype MIdx]
    {f : (UIdx → ℝ) → ℝ} {c : (UIdx → ℝ) → (MIdx → ℝ)}
    {df : (UIdx → ℝ) →L[ℝ] ℝ} {dc : (UIdx → ℝ) →L[ℝ] (MIdx → ℝ)}
    (y : MIdx → ℝ) (ρ : ℝ) {u : UIdx → ℝ} (s : MIdx → ℝ)
    (hf : HasFDerivAt f df u) (hc : HasFDerivAt c dc u) :
    let _ : Fintype UIdx := Fintype.ofFinite UIdx
    HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ augLagObjective f c y ρ p.1 p.2)
      (df.comp (ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)) +
        ∑ i : MIdx, (y i + ρ * (c u i - s i)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) i).comp
            (dc.comp (ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)) -
              ContinuousLinearMap.snd ℝ (UIdx → ℝ) (MIdx → ℝ))))
      (u, s) := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  let fstL := ContinuousLinearMap.fst ℝ (UIdx → ℝ) (MIdx → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (UIdx → ℝ) (MIdx → ℝ)
  let projI (i : MIdx) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MIdx ↦ ℝ) i
  have hdiff : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 - p.2)
      (dc.comp fstL - sndL) (u, s) :=
    (hc.comp (u, s) fstL.hasFDerivAt).sub sndL.hasFDerivAt
  have hcoord : ∀ i : MIdx, HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ c p.1 i - p.2 i)
      ((projI i).comp (dc.comp fstL - sndL)) (u, s) :=
    fun i ↦ (projI i).hasFDerivAt.comp (u, s) hdiff
  have hlin : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ y ⬝ᵥ (c p.1 - p.2))
      (∑ i : MIdx, y i • ((projI i).comp (dc.comp fstL - sndL))) (u, s) :=
    HasFDerivAt.fun_sum fun i _ ↦ (hcoord i).const_smul (y i)
  have hsq : HasFDerivAt
      (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ (ρ / 2) * ((c p.1 - p.2) ⬝ᵥ (c p.1 - p.2)))
      (∑ i : MIdx, (ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL))) (u, s) := by
    have hsum : HasFDerivAt (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ (c p.1 - p.2) ⬝ᵥ (c p.1 - p.2))
        (∑ i : MIdx, (2 * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL))) (u, s) := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hmul :
          (c u i - s i) • ((projI i).comp (dc.comp fstL - sndL)) +
            (c u i - s i) • ((projI i).comp (dc.comp fstL - sndL)) =
            (2 * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) := by
        rw [← add_smul, two_mul]
      exact hmul ▸ (hcoord i).mul (hcoord i)
    have hsmul :
        (ρ / 2) • ∑ i : MIdx, (2 * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) =
          ∑ i : MIdx, (ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    exact hsmul ▸ hsum.const_smul (ρ / 2)
  have hcomb :
      (df.comp fstL + ∑ i : MIdx, y i • ((projI i).comp (dc.comp fstL - sndL))) +
        ∑ i : MIdx, (ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) =
      df.comp fstL +
        ∑ i : MIdx, (y i + ρ * (c u i - s i)) • ((projI i).comp (dc.comp fstL - sndL)) := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
  exact hcomb ▸ ((hf.comp (u, s) fstL.hasFDerivAt).add hlin).add hsq

/-- Exact `2 × 2` block Hessian of `augLagObjective` given the primal Lagrangian Hessian `H_lag`,
constraint Jacobian `J_c`, and penalty `ρ > 0`. -/
def augLagBlockHessian {UIdx MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    (H_lag : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ) :
    Matrix (UIdx ⊕ MIdx) (UIdx ⊕ MIdx) ℝ :=
  Matrix.fromBlocks (H_lag + ρ • (J_cᵀ * J_c)) (-(ρ • J_cᵀ)) (-(ρ • J_c)) (ρ • 1)

lemma augLagBlockHessian_def {UIdx MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    (H_lag : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ) :
    augLagBlockHessian H_lag J_c ρ =
      Matrix.fromBlocks (H_lag + ρ • (J_cᵀ * J_c)) (-(ρ • J_cᵀ)) (-(ρ • J_c)) (ρ • 1) :=
  rfl

@[simp, grind =] lemma augLagBlockHessian_inl_inl {UIdx MIdx : Type*} [Fintype MIdx]
    [DecidableEq MIdx] (H_lag : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ)
    (i j : UIdx) :
    augLagBlockHessian H_lag J_c ρ (.inl i) (.inl j) =
      (H_lag + ρ • (J_cᵀ * J_c)) i j :=
  rfl

@[simp, grind =] lemma augLagBlockHessian_inl_inr {UIdx MIdx : Type*} [Fintype MIdx]
    [DecidableEq MIdx] (H_lag : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ)
    (i : UIdx) (k : MIdx) :
    augLagBlockHessian H_lag J_c ρ (.inl i) (.inr k) = -(ρ * J_c k i) :=
  rfl

@[simp, grind =] lemma augLagBlockHessian_inr_inl {UIdx MIdx : Type*} [Fintype MIdx]
    [DecidableEq MIdx] (H_lag : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ)
    (k : MIdx) (j : UIdx) :
    augLagBlockHessian H_lag J_c ρ (.inr k) (.inl j) = -(ρ * J_c k j) :=
  rfl

@[simp, grind =] lemma augLagBlockHessian_inr_inr {UIdx MIdx : Type*} [Fintype MIdx]
    [DecidableEq MIdx] (H_lag : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ)
    (k l : MIdx) :
    augLagBlockHessian H_lag J_c ρ (.inr k) (.inr l) = (ρ • (1 : Matrix MIdx MIdx ℝ)) k l :=
  rfl

/-- Gauss–Newton `2 × 2` block Hessian replacing `H_lag` by the objective Hessian `H_f`. -/
def gaussNewtonBlockHessian {UIdx MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    (H_f : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ) :
    Matrix (UIdx ⊕ MIdx) (UIdx ⊕ MIdx) ℝ :=
  augLagBlockHessian H_f J_c ρ

lemma gaussNewtonBlockHessian_def {UIdx MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    (H_f : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ) :
    gaussNewtonBlockHessian H_f J_c ρ = augLagBlockHessian H_f J_c ρ :=
  rfl

/-- `augLagBlockHessian H_lag J_c ρ` is symmetric when `H_lagᵀ = H_lag`. -/
theorem isSymm_augLagBlockHessian {UIdx MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {H_lag : Matrix UIdx UIdx ℝ} (hH : H_lagᵀ = H_lag) (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ) :
    (augLagBlockHessian H_lag J_c ρ)ᵀ = augLagBlockHessian H_lag J_c ρ := by
  ext (i | k) (j | l)
  · simp only [Matrix.transpose_apply, augLagBlockHessian_inl_inl, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [show H_lag j i = H_lag i j from congr_fun (congr_fun hH i) j]
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · simp
  · simp
  · simp [Matrix.one_apply, eq_comm]

/-- `augLagBlockHessian` coincides with `gaussNewtonBlockHessian` when `H_lag = H_f`. -/
theorem augLagBlockHessian_eq_gaussNewtonBlockHessian {UIdx MIdx : Type*} [Fintype MIdx]
    [DecidableEq MIdx] {H_lag H_f : Matrix UIdx UIdx ℝ} (h : H_lag = H_f)
    (J_c : Matrix MIdx UIdx ℝ) (ρ : ℝ) :
    augLagBlockHessian H_lag J_c ρ = gaussNewtonBlockHessian H_f J_c ρ := by
  rw [h, gaussNewtonBlockHessian_def]

/-- Positive diagonal scaling preserves the slack-equality feasible set when the slack bounds are
scaled coordinatewise by `fun i ↦ β i * sMin i` and `fun i ↦ β i * sMax i`. -/
theorem scaledFeasibleSet_eq {UIdx MIdx : Type*}
    (c : (UIdx → ℝ) → (MIdx → ℝ)) (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ)
    {β : MIdx → ℝ} (hβ : ∀ i, 0 < β i) :
    slackFeasibleSet (fun u i ↦ β i * c u i) uMin uMax
        (fun i ↦ β i * sMin i) (fun i ↦ β i * sMax i) =
      Prod.map id (fun s i ↦ β i * s i) '' slackFeasibleSet c uMin uMax sMin sMax := by
  ext ⟨u, s'⟩
  constructor
  · rintro ⟨hu, hs', hcs⟩
    let s : MIdx → ℝ := fun i ↦ (β i)⁻¹ * s' i
    refine ⟨(u, s), ⟨hu, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩, ?_⟩
    · have hle := mul_le_mul_of_nonneg_left (hs'.1 i) (inv_pos.mpr (hβ i)).le
      simpa [s, (hβ i).ne'] using hle
    · have hle := mul_le_mul_of_nonneg_left (hs'.2 i) (inv_pos.mpr (hβ i)).le
      simpa [s, (hβ i).ne'] using hle
    · ext i
      have hi := congr_fun hcs i
      simp only [Pi.sub_apply, Pi.zero_apply] at hi ⊢
      have hmul : c u i - (β i)⁻¹ * s' i = (β i)⁻¹ * (β i * c u i - s' i) := by
        field_simp [(hβ i).ne']
      rw [hmul, hi, mul_zero]
    · ext <;> simp [s, (hβ _).ne']
  · rintro ⟨⟨u', s⟩, ⟨hu, hs, hcs⟩, hpair⟩
    have hu_eq : u' = u := congrArg Prod.fst hpair
    have hs_eq : (fun i ↦ β i * s i) = s' := congrArg Prod.snd hpair
    subst hu_eq
    subst hs_eq
    refine ⟨hu, ⟨fun i ↦ mul_le_mul_of_nonneg_left (hs.1 i) (hβ i).le,
      fun i ↦ mul_le_mul_of_nonneg_left (hs.2 i) (hβ i).le⟩, ?_⟩
    ext i
    have hi := sub_eq_zero.mp (congr_fun hcs i)
    simp [hi]

/-- Global minimizer invariance under positive objective scaling `α > 0` and positive diagonal
constraint scaling `∀ i, 0 < β i`. -/
theorem isMinOn_scaled_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ)
    {α : ℝ} (hα : 0 < α) {β : MIdx → ℝ} (hβ : ∀ i, 0 < β i) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    IsMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ α * f p.1)
        (slackFeasibleSet (fun v i ↦ β i * c v i) uMin uMax
          (fun i ↦ β i * sMin i) (fun i ↦ β i * sMax i))
        (u, fun i ↦ β i * s i) ↔
      IsMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, s) := by
  rw [scaledFeasibleSet_eq c uMin uMax sMin sMax hβ]
  constructor
  · intro hmin ⟨v, t⟩ hvt
    have hle := hmin ⟨(v, t), hvt, rfl⟩
    exact (mul_le_mul_iff_right₀ hα).mp hle
  · rintro hmin ⟨v, t'⟩ ⟨⟨v', t⟩, hvt, hpair⟩
    have hv : v' = v := congrArg Prod.fst hpair
    subst hv
    have hle := hmin (a := (v', t)) hvt
    exact mul_le_mul_of_nonneg_left hle hα.le

/-- Local minimizer invariance under positive objective scaling `α > 0` and positive diagonal
constraint scaling `∀ i, 0 < β i`. -/
theorem isLocalMinOn_scaled_iff {UIdx MIdx : Type*}
    (f : (UIdx → ℝ) → ℝ) (c : (UIdx → ℝ) → (MIdx → ℝ))
    (uMin uMax : UIdx → ℝ) (sMin sMax : MIdx → ℝ)
    {α : ℝ} (hα : 0 < α) {β : MIdx → ℝ} (hβ : ∀ i, 0 < β i) (u : UIdx → ℝ) (s : MIdx → ℝ) :
    IsLocalMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ α * f p.1)
        (slackFeasibleSet (fun v i ↦ β i * c v i) uMin uMax
          (fun i ↦ β i * sMin i) (fun i ↦ β i * sMax i))
        (u, fun i ↦ β i * s i) ↔
      IsLocalMinOn (fun p : (UIdx → ℝ) × (MIdx → ℝ) ↦ f p.1)
        (slackFeasibleSet c uMin uMax sMin sMax) (u, s) := by
  rw [scaledFeasibleSet_eq c uMin uMax sMin sMax hβ]
  let φ : (UIdx → ℝ) × (MIdx → ℝ) → (UIdx → ℝ) × (MIdx → ℝ) :=
    Prod.map id (fun t i ↦ β i * t i)
  let ψ : (UIdx → ℝ) × (MIdx → ℝ) → (UIdx → ℝ) × (MIdx → ℝ) :=
    Prod.map id (fun t i ↦ (β i)⁻¹ * t i)
  have hφ_cont : Continuous φ :=
    continuous_fst.prodMk
      (continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp continuous_snd))
  have hψ_cont : Continuous ψ :=
    continuous_fst.prodMk
      (continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp continuous_snd))
  have hψφ : ∀ p, ψ (φ p) = p := fun ⟨v, t⟩ ↦ by
    ext <;> simp [φ, ψ, (hβ _).ne']
  constructor
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hpull := (hφ_cont.continuousAt (x := (u, s))).tendsto.eventually hloc
    filter_upwards [hpull] with ⟨v, t⟩ hvt hmem
    have hle := hvt ⟨(v, t), hmem, rfl⟩
    exact (mul_le_mul_iff_right₀ hα).mp hle
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hten : Filter.Tendsto ψ (𝓝 (u, fun i ↦ β i * s i)) (𝓝 (u, s)) := by
      have hct := hψ_cont.continuousAt (x := (u, fun i ↦ β i * s i)).tendsto
      rwa [show ψ (u, fun i ↦ β i * s i) = (u, s) from hψφ (u, s)] at hct
    have hpull := hten.eventually hloc
    filter_upwards [hpull] with ⟨v, t'⟩ hvt' ⟨⟨v', t⟩, hmem, hpair⟩
    have hmem_ψ : ψ (v, t') ∈ slackFeasibleSet c uMin uMax sMin sMax := by
      have : φ (v', t) = (v, t') := hpair
      rw [← this, hψφ]
      exact hmem
    have hv' : v' = v := congrArg Prod.fst hpair
    subst hv'
    exact mul_le_mul_of_nonneg_left (hvt' hmem_ψ) hα.le

end CallbacksAndScaling

end AugmentedLagrangian
