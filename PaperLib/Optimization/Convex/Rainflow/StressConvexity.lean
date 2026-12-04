module

public import PaperLib.Optimization.Convex.Rainflow.CycleCounting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Rainflow Cycle-Stress Convexity and Weighted Aggregation

Quadratic Rainflow cycle-stress functional
`J(u) = (1 / 2) * ∑ t, (halfCycleDepths u t) ^ 2` on finite-horizon dispatch vectors
`u : Fin T → ℝ`, establishing the Shi–Xu–Tan–Kirschen–Zhang deadband integral representation
`J(u) = ∫ r in 0..M, playVariation r (List.ofFn (cumulativeProfile u))`, global convexity and
continuity of `J` on `Fin T → ℝ`, scalar quadratic homogeneity and definiteness, and the weighted
proportional aggregation inequality with strict equality characterization.

## Main definitions

- `PaperLib.Rainflow.quadCycleCost`: quadratic Rainflow cycle-stress functional
  `(1 / 2) * ∑ t, (halfCycleDepths u t) ^ 2`.

## Main results

- `PaperLib.Rainflow.quadCycleCost_eq_integral_playVariation`: Shi–Xu–Tan–Kirschen–Zhang integral
  identity expressing `quadCycleCost u` as
  `∫ r in 0..M, playVariation r (List.ofFn (cumulativeProfile u))`.
- `PaperLib.Rainflow.convexOn_quadCycleCost`, `PaperLib.Rainflow.continuous_quadCycleCost`: global
  convexity and continuity of `quadCycleCost` on `Fin T → ℝ`.
- `PaperLib.Rainflow.sum_quadCycleCost_div_smul_sub`,
  `PaperLib.Rainflow.quadCycleCost_div_le_sum_smul`,
  `PaperLib.Rainflow.quadCycleCost_div_eq_sum_smul_iff`,
  `PaperLib.Rainflow.quadCycleCost_sum_div_le`: weighted proportional dispatch deficit identity,
  strict uniqueness of proportional splitting, and subadditive aggregation inequality.

## References

* Y. Shi, B. Xu, Y. Tan, D. Kirschen, and B. Zhang, "A Convex Cycle-based Degradation Model for
  Battery Energy Storage Planning and Operation", *2018 Annual American Control Conference*, IEEE,
  doi:10.23919/acc.2018.8431814.
* P. Johannesson and J.-J. Thomas, "Extrapolation of Rainflow Matrices", *Extremes* **4** (2001),
  241–262, doi:10.1023/a:1015277305308.
* M. Brokate and J. Sprekels, *Hysteresis and Phase Transitions*, Applied Mathematical Sciences
  **121**, Springer, 1996, doi:10.1007/978-1-4612-4048-8.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
-/

public section

namespace PaperLib.Rainflow

open scoped BigOperators

/-! ### Quadratic Rainflow cycle-stress functional and basic properties -/

/-- Quadratic Rainflow cycle-stress functional `J(u) = (1 / 2) * ∑ t, ν_t(u)^2` on `Fin T → ℝ`,
where `ν(u) = halfCycleDepths u = rainflowMatrix u *ᵥ u`. -/
@[expose] noncomputable def quadCycleCost {T : ℕ} (u : Fin T → ℝ) : ℝ :=
  (1 / 2) * ∑ t : Fin T, (halfCycleDepths u t) ^ 2

theorem quadCycleCost_def {T : ℕ} (u : Fin T → ℝ) :
    quadCycleCost u = (1 / 2) * ∑ t : Fin T, (halfCycleDepths u t) ^ 2 :=
  rfl

@[simp, grind =]
theorem quadCycleCost_zero {T : ℕ} : quadCycleCost (0 : Fin T → ℝ) = 0 := by
  simp [quadCycleCost_def]

/-- Nonnegativity of `quadCycleCost u`. -/
theorem quadCycleCost_nonneg {T : ℕ} (u : Fin T → ℝ) : 0 ≤ quadCycleCost u := by
  rw [quadCycleCost_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)

@[simp, grind =]
theorem quadCycleCost_neg {T : ℕ} (u : Fin T → ℝ) : quadCycleCost (-u) = quadCycleCost u := by
  simp [quadCycleCost_def]

@[simp, grind =]
theorem quadCycleCost_smul {T : ℕ} (c : ℝ) (u : Fin T → ℝ) :
    quadCycleCost (c • u) = c ^ 2 * quadCycleCost u := by
  rw [quadCycleCost_def, sum_sq_halfCycleDepths_smul, quadCycleCost_def]
  ring

@[simp, grind =]
theorem quadCycleCost_eq_zero_iff {T : ℕ} (u : Fin T → ℝ) : quadCycleCost u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact quadCycleCost_zero⟩
  by_contra hu
  have hpos : 0 < ∑ t : Fin T, (halfCycleDepths u t) ^ 2 :=
    sum_sq_halfCycleDepths_pos_of_ne_zero hu
  rw [quadCycleCost_def] at h
  linarith

/-- Strict positivity of `quadCycleCost u` for every nonzero dispatch `u ≠ 0`. -/
theorem quadCycleCost_pos_of_ne_zero {T : ℕ} {u : Fin T → ℝ} (hu : u ≠ 0) :
    0 < quadCycleCost u := by
  rw [quadCycleCost_def]
  exact mul_pos (by norm_num) (sum_sq_halfCycleDepths_pos_of_ne_zero hu)

/-! ### Shi–Xu–Tan–Kirschen–Zhang integral identity and convexity -/

private lemma integral_finset_sum_interval {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ r in a..b, ∑ i ∈ s, f i r) = ∑ i ∈ s, ∫ r in a..b, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
    have hx_int : IntervalIntegrable (f x) MeasureTheory.volume a b :=
      hf x (Finset.mem_insert_self x s')
    have hs'_int : ∀ i ∈ s', IntervalIntegrable (f i) MeasureTheory.volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun r ↦ ∑ i ∈ s', f i r) = ∑ i ∈ s', f i := by
      ext r; simp
    have hsum_int : IntervalIntegrable (fun r ↦ ∑ i ∈ s', f i r) MeasureTheory.volume a b := by
      rw [hfun]; exact IntervalIntegrable.sum s' hs'_int
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add hx_int hsum_int, ih hs'_int]

private lemma integral_max_zero_sub_eq_half_sq {a M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M) :
    (∫ r in (0 : ℝ)..M, max 0 (a - r)) = (1 / 2) * a ^ 2 := by
  have hleft : (∫ r in (0 : ℝ)..a, max 0 (a - r)) = ∫ r in (0 : ℝ)..a, (a - r) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le ha0] at hr
      exact max_eq_right (sub_nonneg.mpr hr.2)
  have hright : (∫ r in a..M, max 0 (a - r)) = ∫ _ in a..M, (0 : ℝ) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le haM] at hr
      exact max_eq_left (sub_nonpos.mpr hr.1)
  have hint_left : IntervalIntegrable (fun r : ℝ ↦ max 0 (a - r)) MeasureTheory.volume 0 a :=
    (continuous_const.max (continuous_const.sub continuous_id)).intervalIntegrable 0 a
  have hint_right : IntervalIntegrable (fun r : ℝ ↦ max 0 (a - r)) MeasureTheory.volume a M :=
    (continuous_const.max (continuous_const.sub continuous_id)).intervalIntegrable a M
  have hid_int : IntervalIntegrable (fun r : ℝ ↦ r) MeasureTheory.volume 0 a :=
    (continuous_id (X := ℝ)).intervalIntegrable 0 a
  have hsub : (∫ r in (0 : ℝ)..a, a - r) = (∫ _ in (0 : ℝ)..a, a) - (∫ r in (0 : ℝ)..a, r) :=
    intervalIntegral.integral_sub intervalIntegrable_const hid_int
  have hid : (∫ r in (0 : ℝ)..a, r) = (1 / 2) * (a * a) - (1 / 2) * ((0 : ℝ) * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ by
        convert ((HasDerivAt.mul (hasDerivAt_id r) (hasDerivAt_id r)).const_mul (1 / 2 : ℝ))
          using 1
        simp
        ring)
      hid_int
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hleft, hright,
    intervalIntegral.integral_zero, add_zero, hsub,
    intervalIntegral.integral_const, hid]
  simp only [sub_zero, smul_eq_mul]
  ring

private lemma continuous_playVariation_profile {T : ℕ} (u : Fin T → ℝ) :
    Continuous fun r : ℝ ↦ playVariation r (List.ofFn (cumulativeProfile u)) :=
  (continuous_playVariation_ofFn (T + 1)).comp (Continuous.prodMk_right (cumulativeProfile u))

private lemma profile_range_bound_convexComb {T : ℕ} {u w : Fin T → ℝ} {M : ℝ}
    (hu : ∀ t : Fin T, halfCycleDepths u t ≤ M)
    (hw : ∀ t : Fin T, halfCycleDepths w t ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (t : Fin T) :
    halfCycleDepths (a • u + b • w) t ≤ M := by
  by_cases hT : T = 0
  · subst hT; exact Fin.elim0 t
  · have : NeZero T := ⟨hT⟩
    have hM0 : 0 ≤ M := (halfCycleDepths_nonneg u t).trans (hu t)
    have hMu : Finset.univ.sup' Finset.univ_nonempty (cumulativeProfile u) -
        Finset.univ.inf' Finset.univ_nonempty (cumulativeProfile u) ≤ M := by
      rw [← sup_halfCycleDepths_eq_sup_sub_inf u]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hu i
    have hMw : Finset.univ.sup' Finset.univ_nonempty (cumulativeProfile w) -
        Finset.univ.inf' Finset.univ_nonempty (cumulativeProfile w) ≤ M := by
      rw [← sup_halfCycleDepths_eq_sup_sub_inf w]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hw i
    refine halfCycleDepths_le_of_sub_le (a • u + b • w) hM0 (fun p q ↦ ?_) t
    have hlin : ∀ k : Fin (T + 1),
        cumulativeProfile (a • u + b • w) k =
          a * cumulativeProfile u k + b * cumulativeProfile w k := by
      intro k
      simp only [cumulativeProfile_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin p, hlin q]
    have hpu : cumulativeProfile u p - cumulativeProfile u q ≤ M := by
      have h1 := Finset.le_sup' (cumulativeProfile u) (Finset.mem_univ p)
      have h2 := Finset.inf'_le (cumulativeProfile u) (Finset.mem_univ q)
      linarith
    have hpw : cumulativeProfile w p - cumulativeProfile w q ≤ M := by
      have h1 := Finset.le_sup' (cumulativeProfile w) (Finset.mem_univ p)
      have h2 := Finset.inf'_le (cumulativeProfile w) (Finset.mem_univ q)
      linarith
    calc a * cumulativeProfile u p + b * cumulativeProfile w p -
          (a * cumulativeProfile u q + b * cumulativeProfile w q)
      _ = a * (cumulativeProfile u p - cumulativeProfile u q) +
            b * (cumulativeProfile w p - cumulativeProfile w q) := by ring
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hpu ha)
            (mul_le_mul_of_nonneg_left hpw hb)
      _ = M := by linear_combination M * hab

/-- **Shi–Xu–Tan–Kirschen–Zhang integral identity**: for every dispatch vector `u : Fin T → ℝ`
and every upper bound `M` on all half-cycle depths `halfCycleDepths u t`, the quadratic Rainflow
cycle-stress cost `quadCycleCost u` equals the integral of the play-hysteresis deadband
variation `∫ r in 0..M, playVariation r (List.ofFn (cumulativeProfile u))`. -/
theorem quadCycleCost_eq_integral_playVariation {T : ℕ} (u : Fin T → ℝ) {M : ℝ}
    (hM : ∀ t : Fin T, halfCycleDepths u t ≤ M) :
    quadCycleCost u =
      ∫ r in (0 : ℝ)..M, playVariation r (List.ofFn (cumulativeProfile u)) := by
  by_cases hT : T = 0
  · subst hT
    simp [quadCycleCost_def]
  · have : NeZero T := ⟨hT⟩
    have hM0 : 0 ≤ M := (halfCycleDepths_nonneg u ⟨0, Nat.pos_of_ne_zero hT⟩).trans
      (hM ⟨0, Nat.pos_of_ne_zero hT⟩)
    have hcongr :
        (∫ r in (0 : ℝ)..M, playVariation r (List.ofFn (cumulativeProfile u))) =
          ∫ r in (0 : ℝ)..M, ∑ t : Fin T, max 0 (halfCycleDepths u t - r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le hM0] at hr
        rw [← cyclePairs_clipped_sum_eq_playVariation u hr.1,
          ← sum_clipped_halfCycleDepths_eq_cyclePairs_sum u hr.1]
    have hsum_int :
        (∫ r in (0 : ℝ)..M, ∑ t : Fin T, max 0 (halfCycleDepths u t - r)) =
          ∑ t : Fin T, ∫ r in (0 : ℝ)..M, max 0 (halfCycleDepths u t - r) :=
      integral_finset_sum_interval Finset.univ
        (fun t r ↦ max 0 (halfCycleDepths u t - r)) 0 M
        (fun t _ ↦ (continuous_const.max (continuous_const.sub continuous_id)).intervalIntegrable
          0 M)
    rw [hcongr, hsum_int, quadCycleCost_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦
      (integral_max_zero_sub_eq_half_sq (halfCycleDepths_nonneg u t) (hM t)).symm

/-- **Global convexity of `quadCycleCost`**: for every horizon `T : ℕ`, the quadratic Rainflow
cycle-stress functional `u ↦ quadCycleCost u` is convex on `Set.univ : Set (Fin T → ℝ)`. -/
theorem convexOn_quadCycleCost (T : ℕ) :
    ConvexOn ℝ Set.univ (quadCycleCost (T := T)) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
  by_cases hT : T = 0
  · subst hT
    simp [quadCycleCost_def]
  · have : NeZero T := ⟨hT⟩
    let M : ℝ := max
      (Finset.univ.sup' Finset.univ_nonempty (halfCycleDepths u))
      (Finset.univ.sup' Finset.univ_nonempty (halfCycleDepths w))
    have hMu : ∀ t : Fin T, halfCycleDepths u t ≤ M := fun t ↦
      (Finset.le_sup' (halfCycleDepths u) (Finset.mem_univ t)).trans (le_max_left _ _)
    have hMw : ∀ t : Fin T, halfCycleDepths w t ≤ M := fun t ↦
      (Finset.le_sup' (halfCycleDepths w) (Finset.mem_univ t)).trans (le_max_right _ _)
    have hMcomb : ∀ t : Fin T, halfCycleDepths (a • u + b • w) t ≤ M :=
      profile_range_bound_convexComb hMu hMw ha hb hab
    have hM0 : 0 ≤ M := (halfCycleDepths_nonneg u ⟨0, Nat.pos_of_ne_zero hT⟩).trans
      (hMu ⟨0, Nat.pos_of_ne_zero hT⟩)
    rw [quadCycleCost_eq_integral_playVariation (a • u + b • w) hMcomb,
      quadCycleCost_eq_integral_playVariation u hMu,
      quadCycleCost_eq_integral_playVariation w hMw]
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) M,
        playVariation r (List.ofFn (cumulativeProfile (a • u + b • w))) ≤
          a * playVariation r (List.ofFn (cumulativeProfile u)) +
            b * playVariation r (List.ofFn (cumulativeProfile w)) := by
      intro r _
      have hlin : List.ofFn (cumulativeProfile (a • u + b • w)) =
          List.ofFn (a • cumulativeProfile u + b • cumulativeProfile w) :=
        List.ext_getElem (by simp) fun i h1 h2 ↦ by
          simp only [List.getElem_ofFn, cumulativeProfile_def, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      have hconv := (convexOn_playVariation_ofFn (T + 1) r).2
        (Set.mem_univ (cumulativeProfile u)) (Set.mem_univ (cumulativeProfile w)) ha hb hab
      simpa only [smul_eq_mul] using hconv
    have hint_comb : IntervalIntegrable
        (fun r : ℝ ↦ playVariation r (List.ofFn (cumulativeProfile (a • u + b • w))))
        MeasureTheory.volume 0 M :=
      (continuous_playVariation_profile (a • u + b • w)).intervalIntegrable 0 M
    have hint_rhs : IntervalIntegrable
        (fun r : ℝ ↦ a * playVariation r (List.ofFn (cumulativeProfile u)) +
          b * playVariation r (List.ofFn (cumulativeProfile w)))
        MeasureTheory.volume 0 M :=
      (((continuous_playVariation_profile u).const_mul a).add
        ((continuous_playVariation_profile w).const_mul b)).intervalIntegrable 0 M
    calc (∫ r in (0 : ℝ)..M, playVariation r (List.ofFn (cumulativeProfile (a • u + b • w))))
      _ ≤ ∫ r in (0 : ℝ)..M,
            (a * playVariation r (List.ofFn (cumulativeProfile u)) +
              b * playVariation r (List.ofFn (cumulativeProfile w))) :=
          intervalIntegral.integral_mono_on hM0 hint_comb hint_rhs hpt
      _ = a * (∫ r in (0 : ℝ)..M, playVariation r (List.ofFn (cumulativeProfile u))) +
            b * (∫ r in (0 : ℝ)..M, playVariation r (List.ofFn (cumulativeProfile w))) := by
          rw [intervalIntegral.integral_add
            (((continuous_playVariation_profile u).const_mul a).intervalIntegrable 0 M)
            (((continuous_playVariation_profile w).const_mul b).intervalIntegrable 0 M),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Global continuity of `quadCycleCost`**: for every horizon `T : ℕ`, `quadCycleCost` is
continuous on `Fin T → ℝ`. -/
theorem continuous_quadCycleCost (T : ℕ) :
    Continuous (quadCycleCost (T := T)) :=
  continuousOn_univ.mp (by
    rw [← interior_univ]
    exact (convexOn_quadCycleCost T).continuousOn_interior)

/-! ### Weighted proportional dispatch aggregation and strict uniqueness -/

/-- Exact quadratic deficit identity for weighted proportional dispatch splitting across a finite
index set `s` with positive weights `β i > 0` and shares `ε i` summing to `1`. -/
theorem sum_quadCycleCost_div_smul_sub {ι : Type*} (s : Finset ι) {β : ι → ℝ}
    (hβ : ∀ i ∈ s, 0 < β i) {ε : ι → ℝ} (hε : ∑ i ∈ s, ε i = 1) {T : ℕ} (u : Fin T → ℝ) :
    (∑ i ∈ s, quadCycleCost (ε i • u) / β i) - quadCycleCost u / (∑ i ∈ s, β i) =
      quadCycleCost u * ∑ i ∈ s, (ε i - β i / (∑ j ∈ s, β j)) ^ 2 / β i := by
  set B : ℝ := ∑ j ∈ s, β j
  have hsq : ∀ i ∈ s, (ε i - β i / B) ^ 2 / β i =
      ε i ^ 2 / β i - (2 / B) * ε i + β i / B ^ 2 := by
    intro i hi
    have hβi : β i ≠ 0 := (hβ i hi).ne'
    have hB : B ≠ 0 := (Finset.sum_pos hβ ⟨i, hi⟩).ne'
    field_simp
    ring
  have hsum_sq : (∑ i ∈ s, (ε i - β i / B) ^ 2 / β i) =
      (∑ i ∈ s, ε i ^ 2 / β i) - 1 / B := by
    rw [Finset.sum_congr rfl hsq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, hε]
    change (∑ i ∈ s, ε i ^ 2 / β i) - (2 / B) * 1 + B / B ^ 2 =
      (∑ i ∈ s, ε i ^ 2 / β i) - 1 / B
    by_cases hs : s.Nonempty
    · have hB : B ≠ 0 := (Finset.sum_pos hβ hs).ne'
      field_simp
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp at hε
  have hscale : (∑ i ∈ s, quadCycleCost (ε i • u) / β i) =
      quadCycleCost u * ∑ i ∈ s, ε i ^ 2 / β i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [quadCycleCost_smul]; ring
  rw [hscale, hsum_sq]
  ring

/-- Weighted proportional dispatch lower bound: for any shares `ε i` summing to `1` and positive
weights `β i > 0`, `quadCycleCost u / (∑ i ∈ s, β i) ≤ ∑ i ∈ s, quadCycleCost (ε i • u) / β i`. -/
theorem quadCycleCost_div_le_sum_smul {ι : Type*} (s : Finset ι) {β : ι → ℝ}
    (hβ : ∀ i ∈ s, 0 < β i) {ε : ι → ℝ} (hε : ∑ i ∈ s, ε i = 1) {T : ℕ} (u : Fin T → ℝ) :
    quadCycleCost u / (∑ i ∈ s, β i) ≤ ∑ i ∈ s, quadCycleCost (ε i • u) / β i := by
  have hdiff := sum_quadCycleCost_div_smul_sub s hβ hε u
  have hnonneg : 0 ≤ quadCycleCost u * ∑ i ∈ s, (ε i - β i / (∑ j ∈ s, β j)) ^ 2 / β i :=
    mul_nonneg (quadCycleCost_nonneg u)
      (Finset.sum_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (hβ i hi).le)
  linarith

/-- Strict uniqueness of proportional dispatch shares: when `u ≠ 0` and `β i > 0`, equality
`∑ i ∈ s, quadCycleCost (ε i • u) / β i = quadCycleCost u / (∑ i ∈ s, β i)` holds if and only if
`ε i = β i / (∑ j ∈ s, β j)` for every `i ∈ s`. -/
theorem quadCycleCost_div_eq_sum_smul_iff {ι : Type*} (s : Finset ι) {β : ι → ℝ}
    (hβ : ∀ i ∈ s, 0 < β i) {ε : ι → ℝ} (hε : ∑ i ∈ s, ε i = 1) {T : ℕ} {u : Fin T → ℝ}
    (hu : u ≠ 0) :
    (∑ i ∈ s, quadCycleCost (ε i • u) / β i = quadCycleCost u / (∑ i ∈ s, β i)) ↔
      ∀ i ∈ s, ε i = β i / (∑ j ∈ s, β j) := by
  rw [← sub_eq_zero, sum_quadCycleCost_div_smul_sub s hβ hε u,
    mul_eq_zero, or_iff_right (quadCycleCost_pos_of_ne_zero hu).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i hi ↦ div_nonneg (sq_nonneg _) (hβ i hi).le)]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ by rw [h i hi]; simp⟩
  have hdiv : (ε i - β i / (∑ j ∈ s, β j)) ^ 2 / β i = 0 := h i hi
  rw [div_eq_zero_iff, or_iff_left (hβ i hi).ne', sq_eq_zero_iff, sub_eq_zero] at hdiv
  exact hdiv

/-- Weighted aggregation inequality: for every nonempty finite family `(u i)_{i ∈ s}` in
`Fin T → ℝ` and positive weights `β i > 0`,
`quadCycleCost (∑ i ∈ s, u i) / (∑ i ∈ s, β i) ≤ ∑ i ∈ s, quadCycleCost (u i) / β i`. -/
theorem quadCycleCost_sum_div_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {β : ι → ℝ}
    (hβ : ∀ i ∈ s, 0 < β i) {T : ℕ} (u : ι → Fin T → ℝ) :
    quadCycleCost (∑ i ∈ s, u i) / (∑ i ∈ s, β i) ≤ ∑ i ∈ s, quadCycleCost (u i) / β i := by
  set B : ℝ := ∑ i ∈ s, β i
  have hB : 0 < B := Finset.sum_pos hβ hs
  let w : ι → ℝ := fun i ↦ β i / B
  let v : ι → Fin T → ℝ := fun i ↦ (B / β i) • u i
  have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ div_nonneg (hβ i hi).le hB.le
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hB.ne'
  have hsum_v : ∑ i ∈ s, w i • v i = ∑ i ∈ s, u i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hβi : β i ≠ 0 := (hβ i hi).ne'
    simp only [w, v, smul_smul]
    have h1 : (β i / B) * (B / β i) = 1 := by field_simp
    rw [h1, one_smul]
  have hconv := (convexOn_quadCycleCost T).map_sum_le hw_nonneg hw_sum
    (fun i _ ↦ Set.mem_univ (v i))
  rw [hsum_v] at hconv
  have hrhs : (∑ i ∈ s, w i • quadCycleCost (v i)) = B * ∑ i ∈ s, quadCycleCost (u i) / β i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hβi : β i ≠ 0 := (hβ i hi).ne'
    simp only [w, v, smul_eq_mul, quadCycleCost_smul]
    field_simp
  rw [div_le_iff₀ hB, mul_comm, ← hrhs]
  exact hconv

end PaperLib.Rainflow

end
