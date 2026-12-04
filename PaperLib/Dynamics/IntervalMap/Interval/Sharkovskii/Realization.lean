/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.Rotation.Defs
public import PaperLib.Dynamics.Interval.Sharkovskii.StefanCycle
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Dynamics.Interval.Covering

/-!
# Sharkovsky Realization Theorem and Converse Interval Constructions

Constructive realization of every nonzero Sharkovsky tail on $[0, 1] \subseteq \mathbb{R}$,
providing the converse to `PaperLib.Dynamics.Interval.Sharkovskii.FullForcing` and interval
building blocks for `PaperLib.Dynamics.ModifiedRotProng`:

1. **Endpoint pinning (`PaperLib.Dynamics.pinIntervalMap`)**: conjugates any self-map $g$ of
   $[0, 1]$ onto $[1/4, 3/4]$ and extends linearly to $(0, y_0)$ and $(1, y_0)$ for
   $y_0 \in [1/4, 3/4]$.
2. **Period doubling (`PaperLib.Dynamics.sharkovskiiDouble`,
   `PaperLib.Dynamics.sharkovskiiDoubleMap`) and Feigenbaum limit map
   (`PaperLib.Dynamics.sharkovskiiTwoPowInftyMap`)**: $(1/3)$-contractive doubling on
   $C([0, 1], \mathbb{R})$ shifting minimal-period sets by $S \mapsto \{1\} \cup 2S$, with Banach
   fixed point realizing $\{2^k \mid k \in \mathbb{N}\}$.
3. **Štefan odd-cycle realizations (`PaperLib.Dynamics.stefanRealizationMap`)**: piecewise-affine
   maps interpolating the canonical $(2r+1)$-cycle ($r \ge 1$) with no odd minimal periods in
   $[3, 2r + 1)$, realizing $\{n \ge 1 \mid 2r + 1 \preceq_S n\}$.
4. **Converse Sharkovsky Realization Theorem**: exact realization of finite tails
   `PaperLib.Dynamics.exists_continuousOn_minimalPeriodSet_eq_sharkovskiiLe` and nonzero
   `PaperLib.Dynamics.ModifiedRotProng` tails
   `PaperLib.Dynamics.exists_continuousOn_minimalPeriodSet_eq_memTail`
   (with pinned-endpoint variant and sharpness witness at `ModifiedRotProng.zero`).

## Main definitions

- `PaperLib.Dynamics.pinIntervalMap`: endpoint-pinning conjugation onto $[1/4, 3/4]$.
- `PaperLib.Dynamics.sharkovskiiDouble`, `PaperLib.Dynamics.sharkovskiiDoubleMap`:
  period-doubling operator on $\mathbb{R} \to \mathbb{R}$ and $C([0, 1], \mathbb{R})$.
- `PaperLib.Dynamics.sharkovskiiTwoPowInftyMap`: Feigenbaum $2^\infty$ Banach fixed point map.
- `PaperLib.Dynamics.stefanRealizationMap`: piecewise-affine Štefan odd-cycle realization map.

## Main results

- `PaperLib.Dynamics.continuousOn_pinIntervalMap`, `PaperLib.Dynamics.mapsTo_pinIntervalMap`,
  `PaperLib.Dynamics.minimalPeriodSet_pinIntervalMap`: regularity, invariance, and
  minimal-period preservation under endpoint pinning.
- `PaperLib.Dynamics.continuousOn_sharkovskiiDouble`, `PaperLib.Dynamics.mapsTo_sharkovskiiDouble`,
  `PaperLib.Dynamics.contractingWith_sharkovskiiDoubleMap`,
  `PaperLib.Dynamics.minimalPeriodSet_sharkovskiiDouble`: contraction and minimal-period doubling.
- `PaperLib.Dynamics.continuous_sharkovskiiTwoPowInftyMap`,
  `PaperLib.Dynamics.mapsTo_sharkovskiiTwoPowInftyMap`,
  `PaperLib.Dynamics.minimalPeriodSet_sharkovskiiTwoPowInftyMap`: spectrum
  $\{2^k \mid k \in \mathbb{N}\}$ of the Feigenbaum map.
- `PaperLib.Dynamics.continuous_stefanRealizationMap`,
  `PaperLib.Dynamics.mapsTo_stefanRealizationMap`,
  `PaperLib.Dynamics.exists_isStefanCycle_stefanRealizationMap`,
  `PaperLib.Dynamics.not_odd_minimalPeriod_lt_stefanRealizationMap`,
  `PaperLib.Dynamics.minimalPeriodSet_stefanRealizationMap`: minimal-period spectrum of the
  Štefan realization map.
- `PaperLib.Dynamics.exists_continuousOn_minimalPeriodSet_eq_sharkovskiiLe`,
  `PaperLib.Dynamics.exists_continuousOn_minimalPeriodSet_eq_memTail`,
  `PaperLib.Dynamics.exists_continuousOn_pinned_minimalPeriodSet_eq_memTail`,
  `PaperLib.Dynamics.not_exists_continuousOn_minimalPeriodSet_eq_memTail_zero`: converse
  Sharkovsky realization theorems and sharpness at `ModifiedRotProng.zero`.

## References

- L. S. Block and W. A. Coppel, *Dynamics in One Dimension*, Lecture Notes in Mathematics 1513,
  Springer-Verlag, Berlin, 1992, doi:10.1007/bfb0084762.
- L. Alsedà, J. Llibre, and M. Misiurewicz, *Combinatorial Dynamics and Entropy in Dimension One*,
  Advanced Series in Nonlinear Dynamics 5, World Scientific, Singapore, 2000, doi:10.1142/4205.
- S. Ruette, *Chaos on the Interval*, University Lecture Series 67, American Mathematical Society,
  Providence, RI, 2017, doi:10.1090/ulect/067.
- P. Štefan, *A theorem of Šarkovskii on the existence of periodic orbits of continuous
  endomorphisms of the real line*, Comm. Math. Phys. 54 (1977), 237–248, doi:10.1007/bf01614086.
- A. N. Sharkovsky, *Coexistence of cycles of a continuous map of the line into itself*, Internat.
  J. Bifur. Chaos Appl. Sci. Engrg. 5 (1995), 1263–1273, doi:10.1142/s0218127495000934.

## Tags

Sharkovsky theorem, realization, period doubling, Feigenbaum map, Stefan cycle, interval dynamics
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics Set Function Filter Metric
open scoped Topology NNReal

section PinIntervalMap

private lemma minimalPeriod_affine_conj {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (ha : a ≠ 0)
    (hmaps : MapsTo g s s) (hconj : ∀ t ∈ s, f (a * t + b) = a * g t + b)
    {t : ℝ} (ht : t ∈ s) : minimalPeriod f (a * t + b) = minimalPeriod g t := by
  have hiter : ∀ k : ℕ, f^[k] (a * t + b) = a * g^[k] t + b := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hconj _ (hmaps.iterate k ht)]
  refine minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ ?_
  simp only [IsPeriodicPt, IsFixedPt, hiter k]
  exact ⟨fun h ↦ mul_left_cancel₀ ha (add_right_cancel h), fun h ↦ by rw [h]⟩

private lemma continuousOn_three_pieces {f : ℝ → ℝ} (f₁ f₂ f₃ : ℝ → ℝ) {a b c d : ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc b c))
    (hf₃ : ContinuousOn f₃ (Icc c d))
    (heq₁ : EqOn f f₁ (Icc a b)) (heq₂ : EqOn f f₂ (Icc b c)) (heq₃ : EqOn f f₃ (Icc c d)) :
    ContinuousOn f (Icc a d) := by
  have hU : Icc a d ⊆ Icc a b ∪ (Icc b c ∪ Icc c d) := fun x ⟨h1, h2⟩ ↦ by
    rcases le_total x b with hxb | hbx; · exact Or.inl ⟨h1, hxb⟩
    · rcases le_total x c with hxc | hcx
      exacts [Or.inr (Or.inl ⟨hbx, hxc⟩), Or.inr (Or.inr ⟨hcx, h2⟩)]
  exact ((hf₁.congr heq₁).union_of_isClosed ((hf₂.congr heq₂).union_of_isClosed
    (hf₃.congr heq₃) isClosed_Icc isClosed_Icc) isClosed_Icc
    (isClosed_Icc.union isClosed_Icc)).mono hU

/-- Endpoint-pinning helper conjugating a self-map $g$ of $[0, 1]$ onto $[1/4, 3/4]$ and extending
linearly to $(0, y_0)$ and $(1, y_0)$. -/
noncomputable def pinIntervalMap (g : ℝ → ℝ) (y₀ x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then (1 - 4 * x) * y₀ + 4 * x * (1 / 4 + (1 / 2) * g 0)
  else if x ≤ 3 / 4 then 1 / 4 + (1 / 2) * g (2 * x - 1 / 2)
  else (4 - 4 * x) * (1 / 4 + (1 / 2) * g 1) + (4 * x - 3) * y₀

/-- Evaluation formula for `PaperLib.Dynamics.pinIntervalMap`. -/
@[grind =] lemma pinIntervalMap_apply (g : ℝ → ℝ) (y₀ x : ℝ) : pinIntervalMap g y₀ x =
    if x ≤ 1 / 4 then (1 - 4 * x) * y₀ + 4 * x * (1 / 4 + (1 / 2) * g 0)
    else if x ≤ 3 / 4 then 1 / 4 + (1 / 2) * g (2 * x - 1 / 2)
    else (4 - 4 * x) * (1 / 4 + (1 / 2) * g 1) + (4 * x - 3) * y₀ := by
  unfold pinIntervalMap; rfl

/-- Value of `PaperLib.Dynamics.pinIntervalMap` at the left endpoint $0$. -/
@[simp] lemma pinIntervalMap_zero (g : ℝ → ℝ) (y₀ : ℝ) : pinIntervalMap g y₀ 0 = y₀ := by
  rw [pinIntervalMap_apply]; split_ifs <;> [ring; linarith; linarith]

/-- Value of `PaperLib.Dynamics.pinIntervalMap` at the right endpoint $1$. -/
@[simp] lemma pinIntervalMap_one (g : ℝ → ℝ) (y₀ : ℝ) : pinIntervalMap g y₀ 1 = y₀ := by
  rw [pinIntervalMap_apply]; split_ifs <;> [linarith; linarith; ring]

/-- Value of `PaperLib.Dynamics.pinIntervalMap` on the central conjugated interval $[1/4, 3/4]$. -/
lemma pinIntervalMap_of_mem_Icc (g : ℝ → ℝ) (y₀ : ℝ) {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    pinIntervalMap g y₀ x = 1 / 4 + (1 / 2) * g (2 * x - 1 / 2) := by
  rw [pinIntervalMap_apply]; split_ifs with h1 h2
  · obtain rfl : x = 1 / 4 := le_antisymm h1 hx.1; norm_num
  · rfl
  · exact (h2 hx.2).elim

/-- `PaperLib.Dynamics.pinIntervalMap g y₀` is continuous on $[0, 1]$ whenever $g$ is continuous on
$[0, 1]$. -/
@[fun_prop] theorem continuousOn_pinIntervalMap {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (y₀ : ℝ) : ContinuousOn (pinIntervalMap g y₀) (Icc 0 1) :=
  continuousOn_three_pieces (fun x ↦ (1 - 4 * x) * y₀ + 4 * x * (1 / 4 + (1 / 2) * g 0))
    (fun x ↦ 1 / 4 + (1 / 2) * g (2 * x - 1 / 2))
    (fun x ↦ (4 - 4 * x) * (1 / 4 + (1 / 2) * g 1) + (4 * x - 3) * y₀)
    (Continuous.continuousOn (by fun_prop))
    (continuousOn_const.add (continuousOn_const.mul (hg.comp (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    (Continuous.continuousOn (by fun_prop))
    (fun x hx ↦ by rw [pinIntervalMap_apply]; exact ite_eq_left_iff.mpr fun h ↦ (h hx.2).elim)
    (fun x hx ↦ pinIntervalMap_of_mem_Icc g y₀ hx) (fun x hx ↦ by
      rw [pinIntervalMap_apply]; split_ifs with h1 h2
      · linarith [hx.1]
      · obtain rfl : x = 3 / 4 := le_antisymm h2 hx.1; norm_num
      · rfl)

/-- `PaperLib.Dynamics.pinIntervalMap g y₀` maps $[0, 1]$ into $[1/4, 3/4]$ whenever
$g([0, 1]) \subseteq [0, 1]$ and $y_0 \in [1/4, 3/4]$. -/
theorem mapsTo_pinIntervalMap_Icc_quarter_three_quarters {g : ℝ → ℝ}
    (hg : MapsTo g (Icc 0 1) (Icc 0 1)) {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    MapsTo (pinIntervalMap g y₀) (Icc 0 1) (Icc (1 / 4) (3 / 4)) := by
  intro x hx; rw [pinIntervalMap_apply]
  have hg0 : g 0 ∈ Icc (0 : ℝ) 1 := hg ⟨le_rfl, zero_le_one⟩
  have hg1 : g 1 ∈ Icc (0 : ℝ) 1 := hg ⟨zero_le_one, le_rfl⟩
  split_ifs with h1 h2
  · exact ⟨by nlinarith [hy₀.1, hg0.1, hx.1], by nlinarith [hy₀.2, hg0.2, hx.1]⟩
  · have hgx : g (2 * x - 1 / 2) ∈ Icc (0 : ℝ) 1 := hg ⟨by linarith, by linarith⟩
    exact ⟨by linarith [hgx.1], by linarith [hgx.2]⟩
  · exact ⟨by nlinarith [hy₀.1, hg1.1, hx.2], by nlinarith [hy₀.2, hg1.2, hx.2]⟩

/-- `PaperLib.Dynamics.pinIntervalMap g y₀` maps $[0, 1]$ into $[0, 1]$ whenever
$g([0, 1]) \subseteq [0, 1]$ and $y_0 \in [1/4, 3/4]$. -/
theorem mapsTo_pinIntervalMap {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1)) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (1 / 4 : ℝ) (3 / 4)) : MapsTo (pinIntervalMap g y₀) (Icc 0 1) (Icc 0 1) :=
  (mapsTo_pinIntervalMap_Icc_quarter_three_quarters hg hy₀).mono_right
    (Icc_subset_Icc (by norm_num) (by norm_num))

/-- `PaperLib.Dynamics.pinIntervalMap g y₀` preserves the exact minimal-period set of $g$ on
$[0, 1]$. -/
theorem minimalPeriodSet_pinIntervalMap {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1)) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (pinIntervalMap g y₀) x = n} =
      {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod g x = n} := by
  have hconj : ∀ t ∈ Icc (0 : ℝ) 1,
      pinIntervalMap g y₀ ((1 / 2) * t + 1 / 4) = (1 / 2) * g t + 1 / 4 := fun t ht ↦ by
    rw [pinIntervalMap_of_mem_Icc g y₀ ⟨by linarith [ht.1], by linarith [ht.2]⟩]; ring_nf
  ext n; refine ⟨?_, ?_⟩
  · rintro ⟨hn, x, hx, rfl⟩
    have hx_mid : x ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [← iterate_minimalPeriod (f := pinIntervalMap g y₀) (x := x),
        show minimalPeriod (pinIntervalMap g y₀) x =
          minimalPeriod (pinIntervalMap g y₀) x - 1 + 1 by omega, iterate_succ_apply']
      exact mapsTo_pinIntervalMap_Icc_quarter_three_quarters hg hy₀
        ((mapsTo_pinIntervalMap hg hy₀).iterate _ hx)
    have hmp := minimalPeriod_affine_conj (a := 1 / 2) (b := 1 / 4) (by norm_num) hg hconj
      (t := 2 * x - 1 / 2) ⟨by linarith [hx_mid.1], by linarith [hx_mid.2]⟩
    rw [show (1 / 2 : ℝ) * (2 * x - 1 / 2) + 1 / 4 = x by ring] at hmp
    exact ⟨hn, 2 * x - 1 / 2, ⟨by linarith [hx_mid.1], by linarith [hx_mid.2]⟩, hmp.symm⟩
  · rintro ⟨hn, t, ht, rfl⟩
    exact ⟨hn, (1 / 2) * t + 1 / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      minimalPeriod_affine_conj (a := 1 / 2) (b := 1 / 4) (by norm_num) hg hconj ht⟩

end PinIntervalMap

section DoublingAndFeigenbaum

/-- Period-doubling operator on $[0, 1]$: maps $[0, 1/3]$ into $[2/3, 1]$ via
$x \mapsto \frac{2}{3} + \frac{1}{3} g(3x)$, interpolates linearly on $[1/3, 2/3]$, and maps
$[2/3, 1]$ onto $[0, 1/3]$ via $x \mapsto x - \frac{2}{3}$. -/
noncomputable def sharkovskiiDouble (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then 2 / 3 + (1 / 3) * g (3 * x)
  else if x ≤ 2 / 3 then (2 + g 1) * (2 / 3 - x)
  else x - 2 / 3

/-- Evaluation formula for `PaperLib.Dynamics.sharkovskiiDouble`. -/
@[grind =] lemma sharkovskiiDouble_apply (g : ℝ → ℝ) (x : ℝ) : sharkovskiiDouble g x =
    if x ≤ 1 / 3 then 2 / 3 + (1 / 3) * g (3 * x)
    else if x ≤ 2 / 3 then (2 + g 1) * (2 / 3 - x)
    else x - 2 / 3 := by unfold sharkovskiiDouble; rfl

/-- Value of `PaperLib.Dynamics.sharkovskiiDouble` for $x \le 1/3$. -/
lemma sharkovskiiDouble_of_le_one_third (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1 / 3) :
    sharkovskiiDouble g x = 2 / 3 + (1 / 3) * g (3 * x) := by
  rw [sharkovskiiDouble_apply]; exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Value of `PaperLib.Dynamics.sharkovskiiDouble` on the middle interval $[1/3, 2/3]$. -/
lemma sharkovskiiDouble_of_mem_mid (g : ℝ → ℝ) {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    sharkovskiiDouble g x = (2 + g 1) * (2 / 3 - x) := by
  rw [sharkovskiiDouble_apply]; rcases eq_or_lt_of_le hx1 with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc le_rfl).elim]; norm_num; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hgt.not_ge hc).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc hx2).elim]

/-- Value of `PaperLib.Dynamics.sharkovskiiDouble` for $x \ge 2/3$. -/
lemma sharkovskiiDouble_of_ge_two_thirds (g : ℝ → ℝ) {x : ℝ} (hx : 2 / 3 ≤ x) :
    sharkovskiiDouble g x = x - 2 / 3 := by
  rw [sharkovskiiDouble_apply]; rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (by linarith),
      ite_eq_left_iff.mpr fun hc ↦ (hc le_rfl).elim]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (by linarith),
      ite_eq_right_iff.mpr fun hc ↦ (hgt.not_ge hc).elim]

/-- `PaperLib.Dynamics.sharkovskiiDouble g` preserves continuity on $[0, 1]$. -/
@[fun_prop] theorem continuousOn_sharkovskiiDouble {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (sharkovskiiDouble g) (Icc 0 1) :=
  continuousOn_three_pieces
    (fun x ↦ 2 / 3 + (1 / 3) * g (3 * x)) (fun x ↦ (2 + g 1) * (2 / 3 - x)) (fun x ↦ x - 2 / 3)
    (continuousOn_const.add (continuousOn_const.mul (hg.comp (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun x hx ↦ sharkovskiiDouble_of_le_one_third g hx.2)
    (fun x hx ↦ sharkovskiiDouble_of_mem_mid g hx.1 hx.2)
    (fun x hx ↦ sharkovskiiDouble_of_ge_two_thirds g hx.1)

/-- `PaperLib.Dynamics.sharkovskiiDouble g` preserves $[0, 1]$-invariance. -/
theorem mapsTo_sharkovskiiDouble {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1)) :
    MapsTo (sharkovskiiDouble g) (Icc 0 1) (Icc 0 1) := by
  intro x hx; rcases le_or_gt x (1 / 3) with h1 | h1
  · rw [sharkovskiiDouble_of_le_one_third g h1]
    have hgx : g (3 * x) ∈ Icc (0 : ℝ) 1 := hg ⟨by linarith [hx.1], by linarith⟩
    exact ⟨by linarith [hgx.1], by linarith [hgx.2]⟩
  · rcases le_or_gt x (2 / 3) with h2 | h2
    · rw [sharkovskiiDouble_of_mem_mid g h1.le h2]
      have hg1 : g 1 ∈ Icc (0 : ℝ) 1 := hg ⟨zero_le_one, le_rfl⟩
      exact ⟨by nlinarith [hg1.1], by nlinarith [hg1.2]⟩
    · rw [sharkovskiiDouble_of_ge_two_thirds g h2.le]; exact ⟨by linarith, by linarith [hx.2]⟩

/-- Uniform $(1/3)$-contraction bound for `PaperLib.Dynamics.sharkovskiiDouble` on $[0, 1]$. -/
theorem abs_sharkovskiiDouble_sub_le {g₁ g₂ : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g₁ t - g₂ t| ≤ C) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |sharkovskiiDouble g₁ x - sharkovskiiDouble g₂ x| ≤ (1 / 3) * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  rcases le_or_gt x (1 / 3) with h1 | h1
  · rw [sharkovskiiDouble_of_le_one_third g₁ h1, sharkovskiiDouble_of_le_one_third g₂ h1,
      show 2 / 3 + 1 / 3 * g₁ (3 * x) - (2 / 3 + 1 / 3 * g₂ (3 * x)) =
        (1 / 3) * (g₁ (3 * x) - g₂ (3 * x)) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hC (3 * x) ⟨by linarith [hx.1], by linarith⟩) (by norm_num)
  · rcases le_or_gt x (2 / 3) with h2 | h2
    · rw [sharkovskiiDouble_of_mem_mid g₁ h1.le h2, sharkovskiiDouble_of_mem_mid g₂ h1.le h2,
        show (2 + g₁ 1) * (2 / 3 - x) - (2 + g₂ 1) * (2 / 3 - x) =
          (2 / 3 - x) * (g₁ 1 - g₂ 1) by ring, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) (hC 1 ⟨zero_le_one, le_rfl⟩) (abs_nonneg _) (by norm_num)
    · rw [sharkovskiiDouble_of_ge_two_thirds g₁ h2.le,
        sharkovskiiDouble_of_ge_two_thirds g₂ h2.le, sub_self, abs_zero]; linarith

/-- Bundled doubling operator on $C([0, 1], \mathbb{R})$. -/
noncomputable def sharkovskiiDoubleMap
    (g : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun x := sharkovskiiDouble
    (fun t ↦ g ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) x
  continuous_toFun :=
    (continuousOn_sharkovskiiDouble (g.continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)).continuousOn).comp_continuous
      continuous_subtype_val (fun x ↦ x.2)

/-- Pointwise evaluation of `PaperLib.Dynamics.sharkovskiiDoubleMap`. -/
@[simp, grind =] lemma sharkovskiiDoubleMap_apply (g : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    sharkovskiiDoubleMap g x = sharkovskiiDouble
      (fun t ↦ g ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) x := by
  unfold sharkovskiiDoubleMap; rfl

/-- `PaperLib.Dynamics.sharkovskiiDoubleMap` is a $(1/3)$-contraction in the sup metric on
$C([0, 1], \mathbb{R})$. -/
theorem contractingWith_sharkovskiiDoubleMap :
    ContractingWith (1 / 3 : ℝ≥0) sharkovskiiDoubleMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro x; rw [Real.dist_eq, sharkovskiiDoubleMap_apply, sharkovskiiDoubleMap_apply]
  refine (abs_sharkovskiiDouble_sub_le (C := dist g₁ g₂) (fun t ht ↦ ?_) x.2).trans_eq (by norm_num)
  have hcl : max 0 (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
  simpa only [Real.dist_eq, hcl] using
    (ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₂) ⟨t, ht⟩)

private lemma sharkovskiiDouble_fixpt {g : ℝ → ℝ} (hg1 : g 1 ∈ Icc (0 : ℝ) 1) :
    let p := 2 * (2 + g 1) / (3 * (3 + g 1))
    1 / 3 < p ∧ p < 2 / 3 ∧ sharkovskiiDouble g p = p := by
  intro p
  have hp_lo : 1 / 3 < p := by
    dsimp only [p]; rw [div_lt_div_iff₀ (by norm_num) (by linarith [hg1.1])]; linarith [hg1.1]
  have hp_hi : p < 2 / 3 := by
    dsimp only [p]; rw [div_lt_div_iff₀ (by linarith [hg1.1]) (by norm_num)]; linarith [hg1.1]
  refine ⟨hp_lo, hp_hi, ?_⟩
  rw [sharkovskiiDouble_of_mem_mid g hp_lo.le hp_hi.le]
  have h3 : 3 + g 1 ≠ 0 := by linarith [hg1.1]
  dsimp only [p]; field_simp [h3]; ring

private lemma sharkovskiiDouble_iter_eo {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (sharkovskiiDouble g)^[2 * k] ((1 / 3 : ℝ) * t) = (1 / 3 : ℝ) * g^[k] t ∧
    (sharkovskiiDouble g)^[2 * k + 1] ((1 / 3 : ℝ) * t) = 2 / 3 + (1 / 3) * g^[k + 1] t := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, zero_add, iterate_zero, id_eq, iterate_one]
    exact ⟨rfl, by rw [sharkovskiiDouble_of_le_one_third g (by linarith [ht.2]),
      show 3 * (1 / 3 * t) = t by ring, iterate_one]⟩
  | succ k ih =>
    have h2k : (sharkovskiiDouble g)^[2 * (k + 1)] ((1 / 3 : ℝ) * t) =
        (1 / 3 : ℝ) * g^[k + 1] t := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, iterate_succ_apply', ih.2,
        sharkovskiiDouble_of_ge_two_thirds g (by linarith [(hg.iterate (k + 1) ht).1])]; ring
    refine ⟨h2k, ?_⟩; rw [iterate_succ_apply', h2k,
      sharkovskiiDouble_of_le_one_third g (by linarith [(hg.iterate (k + 1) ht).2]),
      show 3 * (1 / 3 * g^[k + 1] t) = g^[k + 1] t by ring, ← iterate_succ_apply' g (k + 1) t]

private lemma sharkovskiiDouble_third_mp {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t / 3 ∈ periodicPts (sharkovskiiDouble g) ↔ t ∈ periodicPts g) ∧
    (t ∈ periodicPts g → minimalPeriod (sharkovskiiDouble g) (t / 3) = 2 * minimalPeriod g t) := by
  have hthird : t / 3 = (1 / 3 : ℝ) * t := by ring
  refine ⟨⟨fun ⟨m, hm, hper⟩ ↦ ?_, fun ⟨k, hk, hper⟩ ↦ ⟨2 * k, by omega, ?_⟩⟩, fun hper_g ↦ ?_⟩
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [IsPeriodicPt, IsFixedPt, hthird, (sharkovskiiDouble_iter_eo hg ht k).1] at hper
      exact ⟨k, by omega, mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) hper⟩
    · exfalso; rw [IsPeriodicPt, IsFixedPt, hthird, (sharkovskiiDouble_iter_eo hg ht k).2] at hper
      have := (hg.iterate (k + 1) ht).1; linarith [ht.2]
  · rw [IsPeriodicPt, IsFixedPt, hthird, (sharkovskiiDouble_iter_eo hg ht k).1, hper.eq]
  · have hper2d : IsPeriodicPt (sharkovskiiDouble g) (2 * minimalPeriod g t) (t / 3) := by
      rw [IsPeriodicPt, IsFixedPt, hthird,
        (sharkovskiiDouble_iter_eo hg ht (minimalPeriod g t)).1, iterate_minimalPeriod]
    have hd_pos := minimalPeriod_pos_of_mem_periodicPts hper_g
    refine Nat.le_antisymm (hper2d.minimalPeriod_le (by omega)) ?_; by_contra! hlt
    have hm_pos := hper2d.minimalPeriod_pos (by omega)
    have hpm := iterate_minimalPeriod (f := sharkovskiiDouble g) (x := t / 3)
    rcases Nat.even_or_odd' (minimalPeriod (sharkovskiiDouble g) (t / 3)) with ⟨k, hkeq | hkeq⟩
    · rw [hkeq, hthird, (sharkovskiiDouble_iter_eo hg ht k).1] at hpm
      have := IsPeriodicPt.minimalPeriod_le (f := g) (n := k) (by omega)
        (mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) hpm); omega
    · rw [hkeq, hthird, (sharkovskiiDouble_iter_eo hg ht k).2] at hpm
      have := (hg.iterate (k + 1) ht).1; linarith [ht.2]

private lemma sharkovskiiDouble_mid_not_periodic {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (1 / 3 : ℝ) (2 / 3)) (hper : x ∈ periodicPts (sharkovskiiDouble g)) :
    x = 2 * (2 + g 1) / (3 * (3 + g 1)) := by
  let h := sharkovskiiDouble g; let p : ℝ := 2 * (2 + g 1) / (3 * (3 + g 1))
  have hg1 : g 1 ∈ Icc (0 : ℝ) 1 := hg ⟨zero_le_one, le_rfl⟩
  obtain ⟨hp_lo, hp_hi, hfix_p⟩ := sharkovskiiDouble_fixpt hg1
  obtain ⟨m, hm_pos, hm_per⟩ := hper; by_contra hx_ne
  let A : Set ℝ := Icc 0 (1 / 3) ∪ Icc (2 / 3) 1
  have hmaps_A : MapsTo h A A := by
    rintro y (⟨hy0, hy1⟩ | ⟨hy2, hy3⟩)
    · right; dsimp only [h]; rw [sharkovskiiDouble_of_le_one_third g hy1]
      have hgy : g (3 * y) ∈ Icc (0 : ℝ) 1 := hg ⟨by linarith, by linarith⟩
      exact ⟨by linarith [hgy.1], by linarith [hgy.2]⟩
    · left; dsimp only [h]; rw [sharkovskiiDouble_of_ge_two_thirds g hy2]
      exact ⟨by linarith, by linarith⟩
  by_cases hall : ∀ k < m, h^[k] x ∈ Ioo (1 / 3 : ℝ) (2 / 3)
  · have hlin : ∀ k ≤ m, h^[k] x - p = (-(2 + g 1)) ^ k * (x - p) := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hmem := hall k (Nat.lt_of_succ_le hk)
        have hfp : p = (2 + g 1) * (2 / 3 - p) :=
          hfix_p.symm.trans (sharkovskiiDouble_of_mem_mid g hp_lo.le hp_hi.le)
        calc h^[k + 1] x - p = (2 + g 1) * (2 / 3 - h^[k] x) - (2 + g 1) * (2 / 3 - p) := by
              rw [iterate_succ_apply']; dsimp only [h]
              rw [sharkovskiiDouble_of_mem_mid g hmem.1.le hmem.2.le]; conv_lhs => rhs; rw [hfp]
          _ = (-(2 + g 1)) ^ (k + 1) * (x - p) := by
              rw [show (2 + g 1) * (2 / 3 - h^[k] x) - (2 + g 1) * (2 / 3 - p) =
                -(2 + g 1) * (h^[k] x - p) by ring, ih (Nat.le_of_succ_le hk)]; ring
    have heq := hlin m le_rfl; rw [hm_per.eq] at heq
    have habs : |x - p| = (2 + g 1) ^ m * |x - p| := by
      calc |x - p| = |(-(2 + g 1)) ^ m * (x - p)| := congr_arg abs heq
        _ = (2 + g 1) ^ m * |x - p| := by
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by linarith [hg1.1])]
    have hdx : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hx_ne)
    have hpow : (2 : ℝ) ≤ (2 + g 1) ^ m := (pow_one 2).symm.trans_le
      ((pow_le_pow_right₀ (by norm_num) hm_pos).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [hg1.1]) m))
    nlinarith
  · push Not at hall; obtain ⟨k, hk_lt, hk_not⟩ := hall
    have hk_01 : h^[k] x ∈ Icc (0 : ℝ) 1 :=
      (mapsTo_sharkovskiiDouble hg).iterate k ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hk_A : h^[k] x ∈ A := by
      rcases le_or_gt (h^[k] x) (1 / 3) with h1 | h1
      · exact Or.inl ⟨hk_01.1, h1⟩
      · exact Or.inr ⟨by by_contra! h2; exact hk_not ⟨h1, h2⟩, hk_01.2⟩
    have hret := hmaps_A.iterate (m - k) hk_A
    rw [← iterate_add_apply, Nat.sub_add_cancel hk_lt.le, hm_per.eq] at hret
    rcases hret with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hx.1, hx.2]

/-- Exact minimal-period set transformation under `PaperLib.Dynamics.sharkovskiiDouble`: for any
self-map $g$ of $[0, 1]$,
$\mathrm{Per}_{\min}(D(g), [0, 1]) = \{1\} \cup 2 \cdot \mathrm{Per}_{\min}(g, [0, 1])$. -/
theorem minimalPeriodSet_sharkovskiiDouble {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1)) :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (sharkovskiiDouble g) x = n} =
      {1} ∪ (fun n ↦ 2 * n) '' {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod g x = n} := by
  let h := sharkovskiiDouble g; let p : ℝ := 2 * (2 + g 1) / (3 * (3 + g 1))
  obtain ⟨hp_lo, hp_hi, hfix_p⟩ := sharkovskiiDouble_fixpt (hg ⟨zero_le_one, le_rfl⟩)
  ext n; simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, mem_image]; refine ⟨?_, ?_⟩
  · -- Step 1: Forward inclusion via left/middle/right interval trichotomy
    rintro ⟨hn, x, hx, hmp⟩
    have hx_per : x ∈ periodicPts h := minimalPeriod_pos_iff_mem_periodicPts.mp (hmp ▸ hn)
    rcases le_or_gt x (1 / 3) with h1 | h1
    · right; have ht : 3 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      obtain ⟨hiff, hmeq⟩ := sharkovskiiDouble_third_mp hg ht
      rw [show 3 * x / 3 = x by ring] at hiff hmeq
      exact ⟨minimalPeriod g (3 * x), ⟨minimalPeriod_pos_of_mem_periodicPts (hiff.mp hx_per),
        3 * x, ht, rfl⟩, by rw [← hmp, hmeq (hiff.mp hx_per)]⟩
    · rcases lt_or_ge x (2 / 3) with h2 | h2
      · left; rw [← hmp, sharkovskiiDouble_mid_not_periodic hg ⟨h1, h2⟩ hx_per]
        exact minimalPeriod_eq_one_iff_isFixedPt.mpr hfix_p
      · right
        have hmp_y : minimalPeriod h (x - 2 / 3) = n := by
          have h1' : minimalPeriod h (h x) = n := by
            conv_lhs => arg 2; rw [← iterate_one h]
            rw [minimalPeriod_apply_iterate hx_per 1, hmp]
          rwa [show h x = x - 2 / 3 from sharkovskiiDouble_of_ge_two_thirds g h2] at h1'
        have hy_per := minimalPeriod_pos_iff_mem_periodicPts.mp (hmp_y ▸ hn)
        have ht : 3 * (x - 2 / 3) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
        obtain ⟨hiff, hmeq⟩ := sharkovskiiDouble_third_mp hg ht
        rw [show 3 * (x - 2 / 3) / 3 = x - 2 / 3 by ring] at hiff hmeq
        exact ⟨minimalPeriod g (3 * (x - 2 / 3)), ⟨minimalPeriod_pos_of_mem_periodicPts
          (hiff.mp hy_per), 3 * (x - 2 / 3), ht, rfl⟩, by rw [← hmp_y, hmeq (hiff.mp hy_per)]⟩
  · -- Step 2: Reverse inclusion via fixed point p and period-doubling on [0, 1/3]
    rintro (rfl | ⟨m, ⟨hm, t, ht, rfl⟩, rfl⟩)
    · exact ⟨le_rfl, p, ⟨by linarith, by linarith⟩, minimalPeriod_eq_one_iff_isFixedPt.mpr hfix_p⟩
    · exact ⟨by omega, t / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        (sharkovskiiDouble_third_mp hg ht).2 (minimalPeriod_pos_iff_mem_periodicPts.mp hm)⟩

private lemma contractingWith_sharkovskiiDoubleBounded :
    ContractingWith (1 / 3 : ℝ≥0)
      (fun f : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ ↦
        ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ
          (sharkovskiiDoubleMap
            ((ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ).symm f))) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩; rw [e.dist_eq]
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, e.symm.dist_eq] using
    contractingWith_sharkovskiiDoubleMap.dist_le_mul (e.symm f) (e.symm g)

/-- The Feigenbaum / $2^\infty$ limit map on $[0, 1]$, obtained as the Banach fixed point of
`PaperLib.Dynamics.sharkovskiiDoubleMap` on $C([0, 1], \mathbb{R})$ and clamped continuously to
$\mathbb{R}$. -/
noncomputable def sharkovskiiTwoPowInftyMap (x : ℝ) : ℝ :=
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ
  let F : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ →
      BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ := fun f ↦ e (sharkovskiiDoubleMap (e.symm f))
  have hF : ContractingWith (1 / 3 : ℝ≥0) F := contractingWith_sharkovskiiDoubleBounded
  (e.symm (hF.fixedPoint F))
    ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `PaperLib.Dynamics.sharkovskiiTwoPowInftyMap` is globally continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_sharkovskiiTwoPowInftyMap :
    Continuous sharkovskiiTwoPowInftyMap := by
  unfold sharkovskiiTwoPowInftyMap
  exact (ContinuousMap.continuous _).comp
    (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)

/-- Uniform convergence of `sharkovskiiDouble^[k] (fun _ ↦ 0)` to
`PaperLib.Dynamics.sharkovskiiTwoPowInftyMap` on $[0, 1]$. -/
theorem tendsto_sharkovskiiDouble_iterate_const_zero :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ Icc (0 : ℝ) 1,
      |(sharkovskiiDouble^[k] (fun _ ↦ 0)) x - sharkovskiiTwoPowInftyMap x| < ε := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ
  let F : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ →
      BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ := fun f ↦ e (sharkovskiiDoubleMap (e.symm f))
  have hF := contractingWith_sharkovskiiDoubleBounded
  have hiter_eq : ∀ k : ℕ, ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1),
      (sharkovskiiDouble^[k] (fun _ ↦ 0)) x =
        (F^[k] (0 : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ)) ⟨x, hx⟩ := fun k ↦ by
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx; rw [iterate_succ_apply', iterate_succ_apply']
      change sharkovskiiDouble (sharkovskiiDouble^[k] (fun _ ↦ 0)) x =
        sharkovskiiDouble (fun t ↦ (e.symm (F^[k] 0))
          ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) x
      rcases le_or_gt x (1 / 3) with h1 | h1
      · have h3 : 3 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
        rw [sharkovskiiDouble_of_le_one_third _ h1, sharkovskiiDouble_of_le_one_third _ h1,
          ih (3 * x) h3]
        exact congrArg (fun u ↦ 2 / 3 + 1 / 3 * u) (congrArg (e.symm (F^[k] 0))
          (Subtype.ext (by dsimp; rw [min_eq_right h3.2, max_eq_right h3.1])).symm)
      · rcases le_or_gt x (2 / 3) with h2 | h2
        · rw [sharkovskiiDouble_of_mem_mid _ h1.le h2, sharkovskiiDouble_of_mem_mid _ h1.le h2,
            ih 1 ⟨zero_le_one, le_rfl⟩]
          exact congrArg (fun u ↦ (2 + u) * (2 / 3 - x)) (congrArg (e.symm (F^[k] 0))
            (Subtype.ext (by dsimp; norm_num) : (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) = _))
        · rw [sharkovskiiDouble_of_ge_two_thirds _ h2.le,
            sharkovskiiDouble_of_ge_two_thirds _ h2.le]
  intro ε hε; obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hF.tendsto_iterate_fixedPoint 0) ε hε
  refine ⟨K, fun k hk x hx ↦ ?_⟩
  have hcl : max 0 (min 1 x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
  have hval : sharkovskiiTwoPowInftyMap x = (hF.fixedPoint F) ⟨x, hx⟩ := by
    simp only [sharkovskiiTwoPowInftyMap, hcl]; rfl
  rw [hiter_eq k x hx, hval]
  exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hK k hk)

/-- `PaperLib.Dynamics.sharkovskiiTwoPowInftyMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_sharkovskiiTwoPowInftyMap :
    MapsTo sharkovskiiTwoPowInftyMap (Icc 0 1) (Icc 0 1) := by
  intro x hx
  have hmaps_k : ∀ k : ℕ, MapsTo (sharkovskiiDouble^[k] (fun _ ↦ 0)) (Icc 0 1) (Icc 0 1) :=
    fun k ↦ by induction k with
    | zero => intro y _; exact ⟨le_rfl, zero_le_one⟩
    | succ k ih => rw [iterate_succ']; exact mapsTo_sharkovskiiDouble ih
  refine ⟨?_, ?_⟩ <;> by_contra! hbad
  · obtain ⟨K, hK⟩ := tendsto_sharkovskiiDouble_iterate_const_zero (-sharkovskiiTwoPowInftyMap x)
      (by linarith)
    have h1 := (abs_lt.mp (hK K le_rfl x hx)).2; have h0 := (hmaps_k K hx).1; linarith
  · obtain ⟨K, hK⟩ := tendsto_sharkovskiiDouble_iterate_const_zero (sharkovskiiTwoPowInftyMap x - 1)
      (by linarith)
    have h1 := (abs_lt.mp (hK K le_rfl x hx)).1; have h0 := (hmaps_k K hx).2; linarith

/-- `PaperLib.Dynamics.sharkovskiiTwoPowInftyMap` is a fixed point of
`PaperLib.Dynamics.sharkovskiiDouble` on $[0, 1]$. -/
theorem eqOn_sharkovskiiDouble_sharkovskiiTwoPowInftyMap :
    EqOn (sharkovskiiDouble sharkovskiiTwoPowInftyMap) sharkovskiiTwoPowInftyMap (Icc 0 1) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ
  let F : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ →
      BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ := fun f ↦ e (sharkovskiiDoubleMap (e.symm f))
  have hF := contractingWith_sharkovskiiDoubleBounded
  have hfix : sharkovskiiDoubleMap (e.symm (hF.fixedPoint F)) = e.symm (hF.fixedPoint F) := by
    have hfb := congrArg e.symm hF.fixedPoint_isFixedPt
    change e.symm (e (sharkovskiiDoubleMap (e.symm (hF.fixedPoint F)))) =
      e.symm (hF.fixedPoint F) at hfb
    rwa [e.symm_apply_apply] at hfb
  intro x hx; have hx' := ContinuousMap.congr_fun hfix ⟨x, hx⟩
  rw [sharkovskiiDoubleMap_apply] at hx'
  have hcl : max 0 (min 1 x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
  have heq : sharkovskiiDouble (fun t ↦ (e.symm (hF.fixedPoint F))
      ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) x =
      sharkovskiiDouble sharkovskiiTwoPowInftyMap x := rfl
  rw [← heq, hx']; simp only [sharkovskiiTwoPowInftyMap, hcl]; rfl

/-- On $[0, 1] \subseteq \mathbb{R}$, `PaperLib.Dynamics.sharkovskiiTwoPowInftyMap` has exact
minimal-period set $\{2^k \mid k \in \mathbb{N}\}$. -/
theorem minimalPeriodSet_sharkovskiiTwoPowInftyMap :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod sharkovskiiTwoPowInftyMap x = n} =
      {n : ℕ | ∃ k : ℕ, n = 2 ^ k} := by
  let P : Set ℕ :=
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod sharkovskiiTwoPowInftyMap x = n}
  have heq_iter : ∀ x ∈ Icc (0 : ℝ) 1, ∀ k : ℕ,
      (sharkovskiiDouble sharkovskiiTwoPowInftyMap)^[k] x = sharkovskiiTwoPowInftyMap^[k] x := by
    intro x hx k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih,
        eqOn_sharkovskiiDouble_sharkovskiiTwoPowInftyMap
          (mapsTo_sharkovskiiTwoPowInftyMap.iterate k hx)]
  have hP_eq : P = {1} ∪ (fun n ↦ 2 * n) '' P := by
    have hD := minimalPeriodSet_sharkovskiiDouble mapsTo_sharkovskiiTwoPowInftyMap
    have hP_same : P = {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1,
        minimalPeriod (sharkovskiiDouble sharkovskiiTwoPowInftyMap) x = n} := by
      ext n; simp only [P, mem_ofPred_eq]
      refine and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
      have hmp : minimalPeriod sharkovskiiTwoPowInftyMap x =
          minimalPeriod (sharkovskiiDouble sharkovskiiTwoPowInftyMap) x :=
        minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ by
          simp only [IsPeriodicPt, IsFixedPt, heq_iter x hx k]
      rw [hmp]
    rwa [← hP_same] at hD
  ext n; simp only [mem_ofPred_eq]; refine ⟨fun hn ↦ ?_, ?_⟩
  · have hlt : ∀ m : ℕ, m ∈ P → ∃ k : ℕ, m = 2 ^ k := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hmP; have hm1 : 1 ≤ m := hmP.1
        rcases hP_eq ▸ hmP with rfl | ⟨d, hdP, rfl⟩
        · exact ⟨0, rfl⟩
        · have hd1 : 1 ≤ d := hdP.1; dsimp only at *
          obtain ⟨k, rfl⟩ := ih d (by omega) hdP; exact ⟨k + 1, by ring⟩
    exact hlt n hn
  · rintro ⟨k, rfl⟩; change 2 ^ k ∈ P
    induction k with
    | zero => rw [pow_zero, hP_eq]; left; rfl
    | succ k ih => rw [pow_succ', hP_eq]; right; exact ⟨2 ^ k, ih, rfl⟩

end DoublingAndFeigenbaum

section StefanRealization

private noncomputable def stefanRaw (r : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 then (r : ℝ) + (r : ℝ) * x
  else if x ≤ (r : ℝ) then (2 * r + 1 : ℝ) - x
  else if x ≤ (r : ℝ) + 1 then (3 * r + 1 : ℝ) - 2 * x
  else (2 * r : ℝ) - x

private lemma stefanRaw_of_le_one (r : ℕ) {x : ℝ} (hx : x ≤ 1) :
    stefanRaw r x = (r : ℝ) + (r : ℝ) * x := ite_eq_left_iff.mpr fun hc ↦ (hc hx).elim

private lemma stefanRaw_of_one_lt_le_r (r : ℕ) {x : ℝ} (h1 : 1 < x) (hr : x ≤ (r : ℝ)) :
    stefanRaw r x = (2 * r + 1 : ℝ) - x := by
  rw [stefanRaw, ite_eq_right_iff.mpr fun hc ↦ (h1.not_ge hc).elim,
    ite_eq_left_iff.mpr fun hc ↦ (hc hr).elim]

private lemma stefanRaw_of_r_lt_le_r_add_one {r : ℕ} (hr1_pos : 1 ≤ r) {x : ℝ}
    (hr : (r : ℝ) < x) (hr1 : x ≤ (r : ℝ) + 1) : stefanRaw r x = (3 * r + 1 : ℝ) - 2 * x := by
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1_pos
  rw [stefanRaw, ite_eq_right_iff.mpr fun hc ↦ False.elim (by linarith),
    ite_eq_right_iff.mpr fun hc ↦ (hr.not_ge hc).elim, ite_eq_left_iff.mpr fun hc ↦ (hc hr1).elim]

private lemma stefanRaw_of_r_add_one_lt (r : ℕ) {x : ℝ} (hr1 : (r : ℝ) + 1 < x) :
    stefanRaw r x = (2 * r : ℝ) - x := by
  rw [stefanRaw, ite_eq_right_iff.mpr fun hc ↦ False.elim (by linarith),
    ite_eq_right_iff.mpr fun hc ↦ False.elim (by linarith),
    ite_eq_right_iff.mpr fun hc ↦ (hr1.not_ge hc).elim]

private lemma continuous_stefanRaw {r : ℕ} (hr : 1 ≤ r) : Continuous (stefanRaw r) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  unfold stefanRaw
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun x hx ↦ by change x = (r : ℝ) + 1 at hx; rw [hx]; ring)
    continuous_id continuous_const fun x hx ↦ by
      change x = (r : ℝ) at hx; rw [hx, ite_eq_left_iff.mpr fun hc ↦ (hc (by linarith)).elim]
      ring)
    continuous_id continuous_const fun x hx ↦ by
      change x = 1 at hx; rw [hx, ite_eq_left_iff.mpr fun hc ↦ (hc hr1).elim]; ring

private lemma mapsTo_stefanRaw {r : ℕ} (hr : 1 ≤ r) :
    MapsTo (stefanRaw r) (Icc 0 (2 * r)) (Icc 0 (2 * r)) := by
  intro x hx; have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rcases le_or_gt x 1 with h1 | h1
  · rw [stefanRaw_of_le_one r h1]; exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · rcases le_or_gt x (r : ℝ) with hr_le | hr_lt
    · rw [stefanRaw_of_one_lt_le_r r h1 hr_le]; exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt x ((r : ℝ) + 1) with hr1_le | hr1_lt
      · rw [stefanRaw_of_r_lt_le_r_add_one hr hr_lt hr1_le]; exact ⟨by linarith, by linarith⟩
      · rw [stefanRaw_of_r_add_one_lt r hr1_lt]; exact ⟨by linarith [hx.2], by linarith⟩

private def zRawNat (r m : ℕ) : ℕ :=
  if m = 0 then r else if m % 2 = 1 then r + (m + 1) / 2 else r - m / 2

private lemma zRawNat_even (r : ℕ) {k : ℕ} (hk : 1 ≤ k) : zRawNat r (2 * k) = r - k := by
  dsimp only [zRawNat]; rw [ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega, Nat.mul_div_right k (by omega)]

private lemma zRawNat_odd (r k : ℕ) : zRawNat r (2 * k + 1) = r + k + 1 := by
  dsimp only [zRawNat]; rw [ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_left_iff.mpr fun hc ↦ (hc (by omega)).elim,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.mul_div_right (k + 1) (by omega)]; omega

private lemma stefanRaw_zRawNat {r : ℕ} (hr : 1 ≤ r) :
    (∀ m < 2 * r, stefanRaw r (zRawNat r m : ℝ) = (zRawNat r (m + 1) : ℝ)) ∧
    stefanRaw r (zRawNat r (2 * r) : ℝ) = (zRawNat r 0 : ℝ) := by
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [show zRawNat r 0 = r from rfl, show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, zRawNat_odd, add_zero]
      rcases eq_or_lt_of_le hr with rfl | hr2
      · rw [Nat.cast_one, stefanRaw_of_le_one 1 le_rfl]; norm_num
      · rw [stefanRaw_of_one_lt_le_r r (by exact_mod_cast hr2) le_rfl]; push_cast; ring
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [zRawNat_even r (by omega), zRawNat_odd r k, Nat.cast_sub (by omega)]
        rcases eq_or_lt_of_le (by omega : 1 ≤ r - k) with heq1 | hgt1
        · have heq1' : (r : ℝ) - k = 1 := by
            have := congrArg (Nat.cast (R := ℝ)) heq1.symm
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
          rw [heq1', stefanRaw_of_le_one r le_rfl, show r + k + 1 = 2 * r by omega]; push_cast; ring
        · have hgt1' : (1 : ℝ) < r - k := by
            have := (Nat.cast_lt (α := ℝ)).mpr hgt1
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
          rw [stefanRaw_of_one_lt_le_r r hgt1' (by linarith)]; push_cast; ring
      · rw [zRawNat_odd r k, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
          zRawNat_even r (by omega), Nat.cast_sub (by omega)]; push_cast
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [Nat.cast_zero, add_zero, stefanRaw_of_r_lt_le_r_add_one hr (by linarith) le_rfl]; ring
        · rw [stefanRaw_of_r_add_one_lt r
            (by linarith [(by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0 : (1 : ℝ) ≤ k)])]; ring
  · rw [zRawNat_even r hr, Nat.sub_self, Nat.cast_zero, stefanRaw_of_le_one r zero_le_one,
      mul_zero, add_zero]; rfl

private lemma minimalPeriod_stefanRaw_nat {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : k ≤ 2 * r) :
    minimalPeriod (stefanRaw r) (k : ℝ) = 2 * r + 1 := by
  obtain ⟨hstep, hwrap⟩ := stefanRaw_zRawNat hr
  have hiter0 : ∀ t ≤ 2 * r, (stefanRaw r)^[t] (zRawNat r 0 : ℝ) = (zRawNat r t : ℝ) :=
    fun t ht ↦ by induction t with
    | zero => simp
    | succ t ih => rw [iterate_succ_apply', ih (by omega), hstep t (by omega)]
  have hper0 : IsPeriodicPt (stefanRaw r) (2 * r + 1) (zRawNat r 0 : ℝ) := by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply', hiter0 (2 * r) le_rfl, hwrap]
  have hmp0 : minimalPeriod (stefanRaw r) (zRawNat r 0 : ℝ) = 2 * r + 1 := by
    refine Nat.le_antisymm (hper0.minimalPeriod_le (by omega)) ?_; by_contra! hlt
    have hpos := hper0.minimalPeriod_pos (by omega)
    have heq := iterate_minimalPeriod (f := stefanRaw r) (x := (zRawNat r 0 : ℝ))
    rw [hiter0 _ (by omega)] at heq
    have hinj : zRawNat r (minimalPeriod (stefanRaw r) (zRawNat r 0 : ℝ)) = zRawNat r 0 :=
      Nat.cast_injective heq
    rcases Nat.even_or_odd' (minimalPeriod (stefanRaw r) (zRawNat r 0 : ℝ)) with ⟨u, hu | hu⟩
    · rw [hu, zRawNat_even r (by omega)] at hinj; change r - u = r at hinj; omega
    · rw [hu, zRawNat_odd] at hinj; change r + u + 1 = r at hinj; omega
  let m : ℕ := if k = r then 0 else if k < r then 2 * (r - k) else 2 * (k - r) - 1
  have hm_le : m ≤ 2 * r := by dsimp [m]; split_ifs <;> omega
  have hzm : zRawNat r m = k := by
    dsimp [m]; split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [zRawNat_even r (by omega)]; omega
    · rw [show 2 * (k - r) - 1 = 2 * (k - r - 1) + 1 by omega, zRawNat_odd]; omega
  rw [← hzm, ← hiter0 m hm_le, minimalPeriod_apply_iterate ⟨2 * r + 1, by omega, hper0⟩ m, hmp0]

private def stefanIntervalIdx (r i : ℕ) : ℕ :=
  if i = r then 1 else if i < r then 2 * (r - i) else 2 * (i - r) + 1

private lemma itinerary_climb {r : ℕ} {m : ℕ → ℕ}
    (hm_step : ∀ t, 2 ≤ m t → m t < 2 * r → m (t + 1) = m t + 1)
    (t₀ : ℕ) (ht₀ : 2 ≤ m t₀) : ∀ d ≤ 2 * r - m t₀, m (t₀ + d) = m t₀ + d := fun d hd ↦ by
  induction d with
  | zero => simp
  | succ d ihd =>
    rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega,
      hm_step _ (by rw [ihd (by omega)]; omega) (by rw [ihd (by omega)]; omega),
      ihd (by omega)]; omega

private lemma even_sub_of_itinerary {r : ℕ} (hr : 1 ≤ r) {m : ℕ → ℕ}
    (hm_range : ∀ t, 1 ≤ m t ∧ m t ≤ 2 * r)
    (hm_one : ∀ t, m t = 1 → m (t + 1) = 1 ∨ m (t + 1) = 2)
    (hm_step : ∀ t, 2 ≤ m t → m t < 2 * r → m (t + 1) = m t + 1)
    (hm_top : ∀ t, m t = 2 * r → Odd (m (t + 1)) ∧ m (t + 1) < 2 * r) :
    ∀ len < 2 * r + 1, ∀ a b : ℕ, b - a = len → a ≤ b →
      m a = 2 * r → m b = 2 * r → Even len := by
  intro len; induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro hlen a b hba hab hma hmb; rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [← hba, Nat.sub_self]; exact Even.zero
    · obtain ⟨hodd, htop⟩ := hm_top a hma
      rcases eq_or_lt_of_le (hm_range (a + 1)).1 with hm1_eq | hm1_gt
      · classical
        let S : ℕ → Prop := fun t ↦ a + 1 ≤ t ∧ t ≤ b ∧ m t ≠ 1
        have hS_ex : ∃ t, S t := ⟨b, by omega, le_rfl, by rw [hmb]; omega⟩
        let t₁ := Nat.find hS_ex; have ht₁ := Nat.find_spec hS_ex
        have ht₁_gt : a + 1 < t₁ := ht₁.1.lt_of_ne fun heq ↦ ht₁.2.2 (heq ▸ hm1_eq.symm)
        have hm_prev : m (t₁ - 1) = 1 := by
          by_contra hne; exact Nat.find_min hS_ex (by omega : t₁ - 1 < t₁) ⟨by omega, by omega, hne⟩
        have hm_t₁ : m t₁ = 2 := by
          have h12 := hm_one (t₁ - 1) hm_prev; rw [show t₁ - 1 + 1 = t₁ by omega] at h12
          exact h12.resolve_left ht₁.2.2
        have hb_ge : t₁ + (2 * r - 2) ≤ b := by
          by_contra! hblt
          have hm_b := itinerary_climb hm_step t₁ (by omega) (b - t₁) (by omega)
          rw [Nat.add_sub_cancel' ht₁.2.1, hmb] at hm_b; omega
        rw [show len = 2 * r by omega]; exact even_two_mul r
      · let c := a + 1 + (2 * r - m (a + 1))
        have hmc : m c = 2 * r := by
          dsimp only [c]
          rw [itinerary_climb (m := m) hm_step (a + 1) (by omega) _ le_rfl]; omega
        have hcb : c ≤ b := by
          by_contra! hblt
          have hm_b := itinerary_climb (m := m) hm_step (a + 1) (by omega) (b - (a + 1))
            (by omega)
          rw [Nat.add_sub_cancel' (by omega : a + 1 ≤ b), hmb] at hm_b; omega
        have hev_bc := ih (b - c) (by omega) (by omega) c b rfl hcb hmc hmb
        have hev_ca : Even (c - a) := by
          rcases hodd with ⟨u, hu⟩; exact ⟨r - u, by dsimp only [c]; omega⟩
        rw [← hba, show b - a = (c - a) + (b - c) by omega]; exact hev_ca.add hev_bc

private lemma stefanRaw_itinerary_step {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hfloor : ∀ t : ℕ, ⌊(stefanRaw r)^[t] x⌋₊ < 2 * r ∧
      (⌊(stefanRaw r)^[t] x⌋₊ : ℝ) < (stefanRaw r)^[t] x ∧
      (stefanRaw r)^[t] x < (⌊(stefanRaw r)^[t] x⌋₊ : ℝ) + 1) (t : ℕ) :
    let m : ℕ → ℕ := fun u ↦ stefanIntervalIdx r ⌊(stefanRaw r)^[u] x⌋₊
    (m t = 1 → m (t + 1) = 1 ∨ m (t + 1) = 2) ∧
    (2 ≤ m t → m t < 2 * r → m (t + 1) = m t + 1) ∧
    (m t = 2 * r → Odd (m (t + 1)) ∧ m (t + 1) < 2 * r) := by
  intro m; set i := ⌊(stefanRaw r)^[t] x⌋₊; set j := ⌊(stefanRaw r)^[t + 1] x⌋₊
  obtain ⟨hi2r, hiy1, hiy2⟩ := hfloor t; obtain ⟨hj2r, hjy1, hjy2⟩ := hfloor (t + 1)
  have hy_step : (stefanRaw r)^[t + 1] x = stefanRaw r ((stefanRaw r)^[t] x) :=
    iterate_succ_apply' _ _ _
  refine ⟨fun hm1 ↦ ?_, fun hm2 hm2r ↦ ?_, fun hm2r ↦ ?_⟩
  · have hir : i = r := by dsimp [m, stefanIntervalIdx] at hm1; split_ifs at hm1 <;> omega
    have hiy1' : (r : ℝ) < (stefanRaw r)^[t] x := by rwa [show (r : ℝ) = i by rw [hir]]
    have hiy2' : (stefanRaw r)^[t] x < (r : ℝ) + 1 := by rwa [show (r : ℝ) = i by rw [hir]]
    have hval : (stefanRaw r)^[t + 1] x = (3 * r + 1 : ℝ) - 2 * (stefanRaw r)^[t] x := by
      rw [hy_step, stefanRaw_of_r_lt_le_r_add_one hr hiy1' hiy2'.le]
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (j : ℝ) < r + 1))
    have hj_ge : r - 1 ≤ j := by
      by_contra! hlt; have := (Nat.cast_le (α := ℝ)).mpr (by omega : j + 1 ≤ r - 1)
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hr, Nat.cast_one] at this; linarith
    rcases eq_or_lt_of_le hj_le with hjr | hjlt
    · left; change stefanIntervalIdx r j = 1; rw [hjr, stefanIntervalIdx]; simp
    · right; change stefanIntervalIdx r j = 2; rw [stefanIntervalIdx]; split_ifs <;> omega
  · dsimp [m, stefanIntervalIdx] at hm2 hm2r ⊢; split_ifs at hm2 hm2r with h1 h2
    · omega
    · have hi1 : 1 ≤ i := by omega
      have hval : (stefanRaw r)^[t + 1] x = (2 * r + 1 : ℝ) - (stefanRaw r)^[t] x := by
        rw [hy_step, stefanRaw_of_one_lt_le_r r
          ((by exact_mod_cast hi1 : (1 : ℝ) ≤ _).trans_lt hiy1)
          (hiy2.le.trans (by exact_mod_cast h2))]
      have hfl : j = 2 * r - i := (Nat.floor_eq_iff (by linarith [hjy1])).mpr (by
        rw [Nat.cast_sub (by omega)]; push_cast; exact ⟨by linarith, by linarith⟩)
      change stefanIntervalIdx r j = _ + 1; rw [hfl, stefanIntervalIdx]; split_ifs <;> omega
    · have hir : r < i := by omega
      have hval : (stefanRaw r)^[t + 1] x = (2 * r : ℝ) - (stefanRaw r)^[t] x := by
        rw [hy_step, stefanRaw_of_r_add_one_lt r
          ((by exact_mod_cast hir : (r : ℝ) + 1 ≤ _).trans_lt hiy1)]
      have hfl : j = 2 * r - i - 1 := (Nat.floor_eq_iff (by linarith [hjy1])).mpr (by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
        exact ⟨by linarith, by linarith⟩)
      change stefanIntervalIdx r j = _ + 1; rw [hfl, stefanIntervalIdx]; split_ifs <;> omega
  · have hi0 : i = 0 := by dsimp [m, stefanIntervalIdx] at hm2r; split_ifs at hm2r <;> omega
    have hiy2' : (stefanRaw r)^[t] x < 1 := by
      have := hiy2; rwa [show (i : ℝ) = 0 by rw [hi0, Nat.cast_zero], zero_add] at this
    have hval : (stefanRaw r)^[t + 1] x = (r : ℝ) + (r : ℝ) * (stefanRaw r)^[t] x := by
      rw [hy_step, stefanRaw_of_le_one r hiy2'.le]
    have hj_ge : r ≤ j := by
      by_contra! hlt; have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hlt
      nlinarith [show (0 : ℝ) ≤ (stefanRaw r)^[t] x by linarith]
    change Odd (stefanIntervalIdx r j) ∧ stefanIntervalIdx r j < 2 * r
    rw [stefanIntervalIdx]; split_ifs <;> [exact ⟨⟨0, rfl⟩, by omega⟩; omega;
      exact ⟨⟨j - r, by omega⟩, by omega⟩]

private lemma not_odd_minimalPeriod_lt_stefanRaw {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Icc 0 (2 * r : ℝ)) {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hqr : q < 2 * r + 1) :
    minimalPeriod (stefanRaw r) x ≠ q := by
  intro hmp
  have hx_per : x ∈ periodicPts (stefanRaw r) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have hnot_nat : ∀ t : ℕ, ∀ k ≤ 2 * r, (stefanRaw r)^[t] x ≠ (k : ℝ) := fun t k hk heq ↦ by
    have h1 := minimalPeriod_apply_iterate hx_per t
    rw [heq, minimalPeriod_stefanRaw_nat hr hk, hmp] at h1; omega
  have hfloor : ∀ t : ℕ, ⌊(stefanRaw r)^[t] x⌋₊ < 2 * r ∧
      (⌊(stefanRaw r)^[t] x⌋₊ : ℝ) < (stefanRaw r)^[t] x ∧
      (stefanRaw r)^[t] x < (⌊(stefanRaw r)^[t] x⌋₊ : ℝ) + 1 := fun t ↦ by
    have hy := (mapsTo_stefanRaw hr).iterate t hx
    have hfl_lt : ⌊(stefanRaw r)^[t] x⌋₊ < 2 * r := (Nat.floor_lt' (n := 2 * r) (by omega)).mpr
      (by simpa using hy.2.lt_of_ne (by simpa using hnot_nat t (2 * r) le_rfl))
    exact ⟨hfl_lt, (Nat.floor_le hy.1).lt_of_ne (hnot_nat t _ hfl_lt.le).symm,
      Nat.lt_floor_add_one _⟩
  let m : ℕ → ℕ := fun t ↦ stefanIntervalIdx r ⌊(stefanRaw r)^[t] x⌋₊
  have hm_range : ∀ t, 1 ≤ m t ∧ m t ≤ 2 * r := fun t ↦ by
    have := (hfloor t).1; dsimp [m, stefanIntervalIdx]; split_ifs <;> omega
  by_cases hall1 : ∀ t : ℕ, m t = 1
  · have hlin : ∀ t : ℕ,
        (stefanRaw r)^[t] x - (r + 1 / 3) = (-2 : ℝ) ^ t * (x - (r + 1 / 3)) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have ht1 := hall1 t
        have hir : ⌊(stefanRaw r)^[t] x⌋₊ = r := by
          dsimp [m, stefanIntervalIdx] at ht1; split_ifs at ht1 <;> omega
        have hy := hfloor t; rw [hir] at hy
        rw [iterate_succ_apply', stefanRaw_of_r_lt_le_r_add_one hr hy.2.1 hy.2.2.le]
        calc (3 * r + 1 : ℝ) - 2 * (stefanRaw r)^[t] x - (r + 1 / 3)
            = (-2 : ℝ) * ((stefanRaw r)^[t] x - (r + 1 / 3)) := by ring
          _ = (-2 : ℝ) ^ (t + 1) * (x - (r + 1 / 3)) := by rw [ih]; ring
    have heq := hlin q
    rw [show (stefanRaw r)^[q] x = x by rw [← hmp]; exact iterate_minimalPeriod] at heq
    have habs : |x - (r + 1 / 3)| = 2 ^ q * |x - (r + 1 / 3)| := by
      calc |x - (r + 1 / 3)| = |(-2 : ℝ) ^ q * (x - (r + 1 / 3))| := congr_arg abs heq
        _ = 2 ^ q * |x - (r + 1 / 3)| := by rw [abs_mul, abs_pow, show |(-2 : ℝ)| = 2 by norm_num]
    have hpow : (2 : ℝ) ≤ 2 ^ q := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ q)
    have hx_eq : x = r + 1 / 3 := by
      by_contra hne
      have hdx : 0 < |x - (r + 1 / 3)| := abs_pos.mpr (sub_ne_zero.mpr hne); nlinarith
    have hfix : stefanRaw r x = x := by
      rw [hx_eq, stefanRaw_of_r_lt_le_r_add_one hr (by linarith) (by linarith)]; ring
    have hmp1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix; omega
  · push Not at hall1; obtain ⟨t₀, ht₀⟩ := hall1; have ht₀_bounds := hm_range t₀
    let t₁ := t₀ + (2 * r - m t₀)
    have hmt₁ : m t₁ = 2 * r := by
      dsimp only [t₁]
      rw [itinerary_climb (m := m) (fun t ↦ (stefanRaw_itinerary_step hr hfloor t).2.1)
        t₀ (by omega) _ le_rfl]; omega
    have heq : (stefanRaw r)^[t₁ + q] x = (stefanRaw r)^[t₁] x := by
      rw [iterate_add_apply,
        show (stefanRaw r)^[q] x = x by rw [← hmp]; exact iterate_minimalPeriod]
    have hmtq : m (t₁ + q) = 2 * r := by simpa only [m, heq] using hmt₁
    exact (Nat.not_odd_iff_even.mpr (even_sub_of_itinerary hr hm_range
      (fun t ↦ (stefanRaw_itinerary_step hr hfloor t).1)
      (fun t ↦ (stefanRaw_itinerary_step hr hfloor t).2.1)
      (fun t ↦ (stefanRaw_itinerary_step hr hfloor t).2.2) q hqr t₁ (t₁ + q)
      (by omega) (by omega) hmt₁ hmtq)) hq

/-- Explicit piecewise-linear Štefan realization map $S_{2r+1} : \mathbb{R} \to \mathbb{R}$ on
$[0, 1]$ ($r \ge 1$), interpolating the canonical Štefan odd cycle of period $2r + 1$. -/
noncomputable def stefanRealizationMap (r : ℕ) (_hr : 1 ≤ r) (x : ℝ) : ℝ :=
  (if (2 * r : ℝ) * x ≤ 1 then (r : ℝ) + (r : ℝ) * ((2 * r : ℝ) * x)
  else if (2 * r : ℝ) * x ≤ (r : ℝ) then (2 * r + 1 : ℝ) - (2 * r : ℝ) * x
  else if (2 * r : ℝ) * x ≤ (r : ℝ) + 1 then (3 * r + 1 : ℝ) - 2 * ((2 * r : ℝ) * x)
  else (2 * r : ℝ) - (2 * r : ℝ) * x) / (2 * r : ℝ)

/-- Evaluation formula for `PaperLib.Dynamics.stefanRealizationMap`. -/
@[grind =] lemma stefanRealizationMap_apply (r : ℕ) (hr : 1 ≤ r) (x : ℝ) :
    stefanRealizationMap r hr x =
      (if (2 * r : ℝ) * x ≤ 1 then (r : ℝ) + (r : ℝ) * ((2 * r : ℝ) * x)
      else if (2 * r : ℝ) * x ≤ (r : ℝ) then (2 * r + 1 : ℝ) - (2 * r : ℝ) * x
      else if (2 * r : ℝ) * x ≤ (r : ℝ) + 1 then (3 * r + 1 : ℝ) - 2 * ((2 * r : ℝ) * x)
      else (2 * r : ℝ) - (2 * r : ℝ) * x) / (2 * r : ℝ) := by
  unfold stefanRealizationMap; rfl

/-- `PaperLib.Dynamics.stefanRealizationMap r hr` is globally continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_stefanRealizationMap (r : ℕ) (hr : 1 ≤ r) :
    Continuous (stefanRealizationMap r hr) :=
  ((continuous_stefanRaw hr).comp (continuous_const.mul continuous_id)).div_const _

/-- `PaperLib.Dynamics.stefanRealizationMap r hr` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_stefanRealizationMap (r : ℕ) (hr : 1 ≤ r) :
    MapsTo (stefanRealizationMap r hr) (Icc 0 1) (Icc 0 1) := by
  intro x hx; have hrpos : (0 : ℝ) < 2 * r := by positivity
  have hy := mapsTo_stefanRaw hr ⟨mul_nonneg hrpos.le hx.1, by nlinarith [hx.2]⟩
  exact ⟨div_nonneg hy.1 hrpos.le, (div_le_one hrpos).mpr hy.2⟩

/-- `PaperLib.Dynamics.stefanRealizationMap r hr` admits an explicit Štefan cycle of odd period
$2r + 1$ inside $[0, 1]$. -/
theorem exists_isStefanCycle_stefanRealizationMap (r : ℕ) (hr : 1 ≤ r) :
    ∃ z : ℕ → ℝ, (∀ m ≤ 2 * r, z m ∈ Icc 0 1) ∧ IsStefanCycle (stefanRealizationMap r hr) r z := by
  let z : ℕ → ℝ := fun m ↦ (zRawNat r m : ℝ) / (2 * r : ℝ)
  have hrpos : (0 : ℝ) < 2 * r := by positivity
  obtain ⟨hstep, hwrap⟩ := stefanRaw_zRawNat hr
  have hz_mem : ∀ m ≤ 2 * r, z m ∈ Icc 0 1 := fun m hm ↦ by
    have hm_le : zRawNat r m ≤ 2 * r := by dsimp only [zRawNat]; split_ifs <;> omega
    exact ⟨div_nonneg (Nat.cast_nonneg _) hrpos.le,
      (div_le_one hrpos).mpr (by exact_mod_cast hm_le)⟩
  have hstep_z : ∀ m, (stefanRealizationMap r hr) (z m) =
      stefanRaw r (zRawNat r m : ℝ) / (2 * r : ℝ) := fun m ↦ by
    dsimp only [z]
    change stefanRaw r ((2 * r : ℝ) * ((zRawNat r m : ℝ) / (2 * r : ℝ))) / (2 * r : ℝ) = _
    rw [mul_div_cancel₀ _ hrpos.ne']
  refine ⟨z, hz_mem, hr, fun m hm ↦ ?_, ?_, fun k hk1 hkr ↦ ?_, ?_, ?_, fun k hk1 _ ↦ ?_⟩
  · rw [hstep_z, hstep m hm]
  · rw [hstep_z, hwrap]
  · exact div_lt_div_of_pos_right (by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, zRawNat_even r (by omega), zRawNat_even r hk1]
      exact_mod_cast (by omega : r - (k + 1) < r - k)) hrpos
  · exact div_lt_div_of_pos_right (by
      rw [show (2 : ℕ) = 2 * 1 by rfl, zRawNat_even r le_rfl]
      change ((r - 1 : ℕ) : ℝ) < r; exact_mod_cast (by omega : r - 1 < r)) hrpos
  · exact div_lt_div_of_pos_right (by
      rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, zRawNat_odd]
      change (r : ℝ) < ((r + 0 + 1 : ℕ) : ℝ); exact_mod_cast (by omega : r < r + 0 + 1)) hrpos
  · exact div_lt_div_of_pos_right (by
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, zRawNat_odd, zRawNat_odd]
      exact_mod_cast (by omega : r + (k - 1) + 1 < r + k + 1)) hrpos

/-- `PaperLib.Dynamics.stefanRealizationMap r hr` has no periodic point in $[0, 1]$ of odd minimal
period $q$ with $3 \le q < 2r + 1$. -/
theorem not_odd_minimalPeriod_lt_stefanRealizationMap (r : ℕ) (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hqr : q < 2 * r + 1) :
    minimalPeriod (stefanRealizationMap r hr) x ≠ q := by
  have hrpos : (0 : ℝ) < 2 * r := by positivity
  have hconj : ∀ t ∈ Icc (0 : ℝ) (2 * r),
      stefanRealizationMap r hr ((1 / (2 * r : ℝ)) * t + 0) =
        (1 / (2 * r : ℝ)) * stefanRaw r t + 0 := fun t _ ↦ by
    change stefanRaw r ((2 * r : ℝ) * (1 / (2 * r : ℝ) * t + 0)) / (2 * r : ℝ) = _
    rw [add_zero, add_zero, show (2 * r : ℝ) * (1 / (2 * r : ℝ) * t) = t by field_simp,
      div_eq_inv_mul, one_div]
  have ht : (2 * r : ℝ) * x ∈ Icc (0 : ℝ) (2 * r) :=
    ⟨mul_nonneg hrpos.le hx.1, by nlinarith [hx.2]⟩
  have hmp := minimalPeriod_affine_conj (a := 1 / (2 * r : ℝ)) (b := 0) (one_div_ne_zero hrpos.ne')
    (mapsTo_stefanRaw hr) hconj ht
  rw [add_zero, show (1 / (2 * r : ℝ)) * ((2 * r : ℝ) * x) = x by field_simp] at hmp
  rw [hmp]; exact not_odd_minimalPeriod_lt_stefanRaw hr ht hq hq3 hqr

/-- On $[0, 1] \subseteq \mathbb{R}$, `PaperLib.Dynamics.stefanRealizationMap r hr` has exact
minimal-period set $\{n \ge 1 \mid 2r + 1 \preceq_S n\}$. -/
theorem minimalPeriodSet_stefanRealizationMap (r : ℕ) (hr : 1 ≤ r) :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (stefanRealizationMap r hr) x = n} =
      {n : ℕ | 1 ≤ n ∧ SharkovskiiLe (2 * r + 1) n} := by
  ext n; simp only [mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · -- Step 1: Exclude smaller odd periods via not_odd_minimalPeriod_lt_stefanRealizationMap
    rintro ⟨hn, x, hx, hmp⟩; refine ⟨hn, ?_⟩; by_contra hnot
    have hlt : SharkovskiiLt n (2 * r + 1) :=
      (sharkovskiiLe_total (by omega : 0 < n) (by omega : 0 < 2 * r + 1)).resolve_right
        hnot |>.2.2.resolve_left (fun heq ↦ hnot (heq ▸ sharkovskiiLe_refl (by omega)))
    have hp_odd : Odd (2 * r + 1) := ⟨r, by ring⟩
    rw [sharkovskiiLt_iff, show oddPart (2 * r + 1) = 2 * r + 1 by
        simpa using oddPart_two_pow_mul_of_odd 0 hp_odd,
      show dyadicValuation (2 * r + 1) = 0 by
        simpa using dyadicValuation_two_pow_mul_of_odd 0 hp_odd] at hlt
    rcases hlt.2.2 with ⟨hn_op, _, hdv | ⟨hdv0, hlt_op⟩⟩ | ⟨_, hbad⟩ | ⟨_, hbad, _⟩
    · omega
    · have hn_eq : n = oddPart n := by
        have h := two_pow_dyadicValuation_mul_oddPart n; rw [hdv0, pow_zero, one_mul] at h
        exact h.symm
      have hn_odd : Odd n := hn_eq ▸ odd_oddPart (by omega)
      have hn3 : 3 ≤ n := by rcases hn_odd with ⟨u, rfl⟩; omega
      exact not_odd_minimalPeriod_lt_stefanRealizationMap r hr hx hn_odd hn3 (hn_eq ▸ hlt_op) hmp
    · omega
    · omega
  · -- Step 2: Realize every n ≥_S 2r + 1 via Štefan cycle forcing
    rintro ⟨hn, hle⟩
    obtain ⟨z, hz_mem, hstef⟩ := exists_isStefanCycle_stefanRealizationMap r hr
    have hsub := Icc_subset_Icc (hz_mem (2 * r) le_rfl).1 (hz_mem (2 * r - 1) (by omega)).2
    obtain ⟨x, hx, hmp⟩ := hstef.exists_minimalPeriod_of_sharkovskiiLe
      ((continuous_stefanRealizationMap r hr).continuousOn.mono hsub) hle
    exact ⟨hn, x, hsub hx, hmp⟩

end StefanRealization

section MasterRealization

private lemma minimalPeriodSet_const_zero :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (fun _ : ℝ ↦ (0 : ℝ)) x = n} = {1} := by
  ext n; simp only [mem_ofPred_eq, mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hn, x, _, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
    · exfalso
      have hiter : ((fun _ : ℝ ↦ (0 : ℝ))^[minimalPeriod (fun _ : ℝ ↦ (0 : ℝ)) x]) x = 0 := by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero
          (by omega : minimalPeriod (fun _ : ℝ ↦ (0 : ℝ)) x ≠ 0)
        rw [hk', iterate_succ_apply']
      exact hx0 ((iterate_minimalPeriod (f := fun _ : ℝ ↦ (0 : ℝ)) (x := x)).symm.trans hiter)
  · rintro rfl; exact ⟨le_rfl, 0, ⟨le_rfl, zero_le_one⟩, minimalPeriod_eq_one_iff_isFixedPt.mpr rfl⟩

private lemma two_mul_sharkovskiiLe_set {M : ℕ} (hM : 1 ≤ M) :
    {1} ∪ (fun n ↦ 2 * n) '' {n : ℕ | 1 ≤ n ∧ SharkovskiiLe M n} =
      {n : ℕ | 1 ≤ n ∧ SharkovskiiLe (2 * M) n} := by
  ext n; simp only [mem_union, mem_singleton_iff, mem_image, mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨d, ⟨hd1, hdle⟩, rfl⟩)
    · exact ⟨le_rfl, sharkovskiiLe_one (by omega)⟩
    · exact ⟨by omega, (sharkovskiiLe_two_mul_iff hM hd1).mp hdle⟩
  · rintro ⟨hn1, hle⟩; rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
    · left; rfl
    · right
      have heven : Even n := by
        by_contra hnot; have hodd : Odd n := Nat.not_even_iff_odd.mp hnot
        have hdv_n : dyadicValuation n = 0 := by
          simpa using dyadicValuation_two_pow_mul_of_odd 0 hodd
        have hop_n : oddPart n = n := by simpa using oddPart_two_pow_mul_of_odd 0 hodd
        have hdv_2M : 1 ≤ dyadicValuation (2 * M) := by rw [dyadicValuation_two_mul hM]; omega
        rw [sharkovskiiLe_iff, sharkovskiiLt_iff] at hle
        rcases hle.2.2 with heq | hlt
        · have := congrArg dyadicValuation heq; omega
        · rcases hlt.2.2 with ⟨_, _, hdv | ⟨hdv, _⟩⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      obtain ⟨d, rfl⟩ := even_iff_two_dvd.mp heven
      exact ⟨d, ⟨by omega, (sharkovskiiLe_two_mul_iff hM (by omega)).mpr hle⟩, rfl⟩

/-- Every Sharkovsky tail $\{n \ge 1 \mid m \preceq_S n\}$ ($m \ge 1$) is the exact minimal-period
set on $[0, 1]$ of an explicit continuous self-map of $[0, 1]$. -/
theorem exists_continuousOn_minimalPeriodSet_eq_sharkovskiiLe {m : ℕ} (hm : 1 ≤ m) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
      {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod f x = n} =
        {n : ℕ | 1 ≤ n ∧ SharkovskiiLe m n} := by
  let j := dyadicValuation m; let q := oddPart m
  have hq_odd : Odd q := odd_oddPart (by omega)
  have hm_eq : m = 2 ^ j * q := (two_pow_dyadicValuation_mul_oddPart m).symm
  -- Step 1: Inductive period-doubling invariance on any base Sharkovsky realization
  have hdouble_iter : ∀ (g₀ : ℝ → ℝ) (M₀ : ℕ), 1 ≤ M₀ →
      ContinuousOn g₀ (Icc 0 1) → MapsTo g₀ (Icc 0 1) (Icc 0 1) →
      {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod g₀ x = n} =
        {n : ℕ | 1 ≤ n ∧ SharkovskiiLe M₀ n} →
      ∀ k : ℕ, ContinuousOn (sharkovskiiDouble^[k] g₀) (Icc 0 1) ∧
        MapsTo (sharkovskiiDouble^[k] g₀) (Icc 0 1) (Icc 0 1) ∧
        {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (sharkovskiiDouble^[k] g₀) x = n} =
          {n : ℕ | 1 ≤ n ∧ SharkovskiiLe (2 ^ k * M₀) n} := by
    intro g₀ M₀ hM₀ hg₀_c hg₀_m hg₀_p k; induction k with
    | zero => exact ⟨hg₀_c, hg₀_m, by simpa using hg₀_p⟩
    | succ k ih =>
      obtain ⟨hc, hm_k, hp⟩ := ih; rw [iterate_succ_apply']
      refine ⟨continuousOn_sharkovskiiDouble hc, mapsTo_sharkovskiiDouble hm_k, ?_⟩
      rw [minimalPeriodSet_sharkovskiiDouble hm_k, hp,
        two_mul_sharkovskiiLe_set (Nat.mul_pos (Nat.pow_pos (by decide)) hM₀),
        show 2 * (2 ^ k * M₀) = 2 ^ (k + 1) * M₀ by ring]
  -- Step 2: Case split on whether the odd part q = 1 or q = 2r + 1 ≥ 3
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (oddPart_pos (by omega : m ≠ 0))) with hq1 | hq_gt1
  · have hq1' : q = 1 := hq1.symm
    have hbase : {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1,
        minimalPeriod (fun _ : ℝ ↦ (0 : ℝ)) x = n} = {n : ℕ | 1 ≤ n ∧ SharkovskiiLe 1 n} := by
      rw [minimalPeriodSet_const_zero]; ext n; simp only [mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ by subst h; exact ⟨le_rfl, sharkovskiiLe_refl Nat.one_pos⟩,
        fun ⟨_, hle⟩ ↦ one_sharkovskiiLe_iff.mp hle⟩
    obtain ⟨hc, hm_j, hp⟩ := hdouble_iter (fun _ ↦ 0) 1 le_rfl continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) hbase j
    refine ⟨sharkovskiiDouble^[j] (fun _ ↦ 0), hc, hm_j, ?_⟩
    rwa [show 2 ^ j * 1 = m by rw [hm_eq, hq1']] at hp
  · obtain ⟨r, hr_eq⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by rcases hq_odd with ⟨u, hu⟩; omega⟩
    have hr1 : 1 ≤ r := by omega
    obtain ⟨hc, hm_j, hp⟩ := hdouble_iter (stefanRealizationMap r hr1) (2 * r + 1) (by omega)
      (continuous_stefanRealizationMap r hr1).continuousOn (mapsTo_stefanRealizationMap r hr1)
      (minimalPeriodSet_stefanRealizationMap r hr1) j
    refine ⟨sharkovskiiDouble^[j] (stefanRealizationMap r hr1), hc, hm_j, ?_⟩
    rwa [show 2 ^ j * (2 * r + 1) = m by rw [hm_eq, hr_eq]] at hp

/-- **Converse Sharkovsky Realization Theorem** for `PaperLib.Dynamics.ModifiedRotProng`: for every
nonzero prong $p \ne 0$, there exists a continuous self-map $f$ of $[0, 1]$ whose minimal-period set
in $[0, 1]$ is precisely $\{n \ge 1 \mid \mathrm{fin}(n).\mathrm{MemTail}(p)\}$. -/
theorem exists_continuousOn_minimalPeriodSet_eq_memTail {p : ModifiedRotProng}
    (hp : p ≠ .zero) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
      {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod f x = n} =
        {n : ℕ | ∃ hn : 1 ≤ n, (ModifiedRotProng.fin n hn).MemTail p} := by
  cases p with
  | zero => exact (hp rfl).elim
  | fin m hm =>
    obtain ⟨f, hc, hmaps, hset⟩ := exists_continuousOn_minimalPeriodSet_eq_sharkovskiiLe hm
    refine ⟨f, hc, hmaps, ?_⟩
    rw [hset]; ext n; simp only [mem_ofPred_eq, ModifiedRotProng.fin_memTail_fin_iff]
    exact ⟨fun ⟨hn, hle⟩ ↦ ⟨hn, hle⟩, fun ⟨hn, hle⟩ ↦ ⟨hn, hle⟩⟩
  | twoPowInfty =>
    refine ⟨sharkovskiiTwoPowInftyMap, continuous_sharkovskiiTwoPowInftyMap.continuousOn,
      mapsTo_sharkovskiiTwoPowInftyMap, ?_⟩
    rw [minimalPeriodSet_sharkovskiiTwoPowInftyMap]
    ext n; simp only [mem_ofPred_eq, ModifiedRotProng.fin_memTail_twoPowInfty_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨hk ▸ Nat.one_le_two_pow, hk ▸ oddPart_two_pow k⟩,
      fun ⟨_, hodd⟩ ↦ ⟨dyadicValuation n, oddPart_eq_one_iff.mp hodd⟩⟩

/-- Endpoint-pinned variant of `PaperLib.Dynamics.exists_continuousOn_minimalPeriodSet_eq_memTail`
fixing $f(0) = f(1) = y_0$ for any $y_0 \in [1/4, 3/4]$. -/
theorem exists_continuousOn_pinned_minimalPeriodSet_eq_memTail {p : ModifiedRotProng}
    (hp : p ≠ .zero) {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
      f 0 = y₀ ∧ f 1 = y₀ ∧
      {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod f x = n} =
        {n : ℕ | ∃ hn : 1 ≤ n, (ModifiedRotProng.fin n hn).MemTail p} := by
  obtain ⟨g, hg_c, hg_m, hg_p⟩ := exists_continuousOn_minimalPeriodSet_eq_memTail hp
  exact ⟨pinIntervalMap g y₀, continuousOn_pinIntervalMap hg_c y₀, mapsTo_pinIntervalMap hg_m hy₀,
    pinIntervalMap_zero g y₀, pinIntervalMap_one g y₀,
    (minimalPeriodSet_pinIntervalMap hg_m hy₀).trans hg_p⟩

/-- Sharpness witness for `hp : p ≠ .zero`: no continuous self-map of $[0, 1]$ can realize the
empty tail of `ModifiedRotProng.zero`, since every continuous self-map of $[0, 1]$ has a fixed
point. -/
theorem not_exists_continuousOn_minimalPeriodSet_eq_memTail_zero :
    ¬ ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
      {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod f x = n} =
        {n : ℕ | ∃ hn : 1 ≤ n, (ModifiedRotProng.fin n hn).MemTail .zero} := by
  rintro ⟨f, hf_c, hf_m, hset⟩
  obtain ⟨x, hfix, hx⟩ := nonempty_fixedPoints_inter_Icc_of_mapsTo zero_le_one hf_c hf_m
  have h1 : 1 ∈ {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod f x = n} :=
    ⟨le_rfl, x, hx, minimalPeriod_eq_one_iff_isFixedPt.mpr hfix⟩
  rw [hset] at h1; simp at h1

end MasterRealization

end PaperLib.Dynamics
