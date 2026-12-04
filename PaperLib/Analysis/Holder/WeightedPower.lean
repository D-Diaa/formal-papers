module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singular Negative-Power Weights and Local Composition for Hölder Maps

This module establishes quantitative Hölder regularity for negative-power singular weights on
compact intervals, exponent reduction on bounded domains, and post-composition with locally Hölder
maps over compact images:

1. **Singular negative-power weights (`Metric.holderOnWith_sub_rpow_neg_smul`)**: if
   $f : \mathbb{R} \to E$ satisfies $f(a) = 0$ and is $(C, \beta)$-Hölder on $[a, b]$ with
   $0 < \alpha < \beta \le 1$, then $t \mapsto (t - a)^{-\alpha} \cdot f(t)$ is
   $\bigl(C(1 + \frac{\alpha}{\beta - \alpha}), \beta - \alpha\bigr)$-Hölder on $[a, b]$.
2. **Exponent reduction (`Metric.holderOnWith_of_le_exponent`)**: on any bounded set $s$ (with
   explicit factor $(b - a)^{\beta - \gamma}$ on $[a, b]$), $(C, \beta)$-Hölder maps are
   $\gamma$-Hölder for $\gamma \le \beta$.
3. **Local Hölder composition (`Metric.LocallyHolderWith`,
   `Metric.exists_holderOnWith_comp_of_locallyHolderWith`)**: local $\alpha$-Hölder maps
   uniformize on compact sets and preserve Hölder regularity under $b \circ g$ on compact domains.
4. **Sharpness**: $f(t) = t^\beta$ on $[0, 1]$ witnesses joint satisfiability, whereas $f \equiv 1$
   ($f(0) \ne 0$) makes $t \mapsto t^{-1/2} f(t)$ unbounded on $(0, 1]$ and non-Hölder on $[0, 1]$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Metric.holderOnWith_sub_rpow_neg_smul`, `Metric.holderOnWith_sub_rpow_neg_mul`,
  `Metric.holderOnWith_rpow_neg_smul`, `Metric.holderOnWith_rpow_neg_mul`: quantitative
  $(\beta - \alpha)$-Hölder bounds for $(t - a)^{-\alpha} \cdot f(t)$ on $[a, b]$ and $[0, T]$.
* `Metric.holderOnWith_of_le_exponent`, `Metric.exists_holderOnWith_of_le_exponent`,
  `Metric.holderOnWith_Icc_of_le_exponent`: Hölder exponent reduction on bounded sets and $[a, b]$.
* `Metric.LocallyHolderWith`, `Metric.locallyHolderWith_def`, `Metric.locallyHolderWith_iff`,
  `Metric.locallyHolderWith_iff_ball`, `Metric.LocallyHolderWith.of_le`,
  `Metric.LocallyHolderWith.continuous`, `HolderWith.locallyHolderWith`,
  `LocallyLipschitz.locallyHolderWith`, `LipschitzWith.locallyHolderWith`: local $\alpha$-Hölder
  API, ball equivalence, exponent monotonicity, continuity, and Lipschitz/Hölder constructors.
* `Metric.LocallyHolderWith.exists_holderOnWith_thickening_and_norm_le`,
  `Metric.LocallyHolderWith.exists_holderOnWith_and_norm_le_of_isCompact`,
  `Metric.LocallyHolderWith.exists_holderOnWith_of_isCompact`,
  `Metric.exists_holderOnWith_comp_of_locallyHolderWith`: compact uniformization and
  $(\alpha \beta)$-Hölder composition $b \circ g$ on compact domains.
* `Metric.holderOnWith_rpow_neg_mul_rpow_Icc_zero_one`,
  `Metric.not_holderOnWith_rpow_neg_half_mul_const_one`: power witness and boundary sharpness.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology

namespace Metric

/-! ### Singular negative-power weights on intervals -/

private lemma rpow_neg_mul_rpow_sub_le {α β u v : ℝ}
    (hα : 0 < α) (hu : 0 < u) (huv : u < v) :
    v ^ (-α) * (v - u) ^ β ≤ (v - u) ^ (β - α) := by
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hv : 0 < v := hu.trans huv
  have hsplit : (v - u) ^ β = (v - u) ^ (β - α) * (v - u) ^ α := by
    rw [← Real.rpow_add hvu, sub_add_cancel]
  have hle : (v - u) ^ α ≤ v ^ α :=
    Real.rpow_le_rpow hvu.le (sub_le_self v hu.le) hα.le
  calc
    v ^ (-α) * (v - u) ^ β
        = v ^ (-α) * ((v - u) ^ (β - α) * (v - u) ^ α) := by rw [hsplit]
    _ ≤ v ^ (-α) * ((v - u) ^ (β - α) * v ^ α) := by
          gcongr
    _ = (v ^ (-α) * v ^ α) * (v - u) ^ (β - α) := by ring
    _ = (v - u) ^ (β - α) := by
          rw [← Real.rpow_add hv, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma sub_rpow_neg_mul_rpow_le {α β u v : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1) (hu : 0 < u) (huv : u ≤ v) :
    (u ^ (-α) - v ^ (-α)) * u ^ β ≤ α / (β - α) * (v - u) ^ (β - α) := by
  have hβα : 0 < β - α := sub_pos.mpr hαβ
  have hβ : 0 < β := hα.trans hαβ
  let φ : ℝ → ℝ := fun x ↦ u ^ β * x ^ (-α) + α / (β - α) * x ^ (β - α)
  have hderiv : ∀ x > 0,
      HasDerivAt φ (α * x ^ (-α - 1) * (x ^ β - u ^ β)) x := by
    intro x hx
    have h1 : HasDerivAt (fun r : ℝ ↦ u ^ β * r ^ (-α))
        (u ^ β * ((-α) * x ^ (-α - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (u ^ β)
    have h2 : HasDerivAt (fun r : ℝ ↦ α / (β - α) * r ^ (β - α))
        (α / (β - α) * ((β - α) * x ^ (β - α - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (α / (β - α))
    convert h1.add h2 using 1
    have hcancel : α / (β - α) * ((β - α) * x ^ (β - α - 1)) = α * x ^ (β - α - 1) := by
      rw [← mul_assoc, div_mul_cancel₀ α hβα.ne']
    have hpow : x ^ (-α - 1) * x ^ β = x ^ (β - α - 1) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    rw [hcancel]
    calc
      α * x ^ (-α - 1) * (x ^ β - u ^ β)
          = α * (x ^ (-α - 1) * x ^ β) - u ^ β * (α * x ^ (-α - 1)) := by ring
      _ = α * x ^ (β - α - 1) - u ^ β * (α * x ^ (-α - 1)) := by rw [hpow]
      _ = u ^ β * (-α * x ^ (-α - 1)) + α * x ^ (β - α - 1) := by ring
  have hcont : ContinuousOn φ (Icc u v) := by
    intro x hx
    exact (hderiv x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Icc u v)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x (hu.trans hx.1)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Icc u v), 0 ≤ deriv φ x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := hu.trans hx.1
    rw [(hderiv x hxpos).deriv]
    have hsub : 0 ≤ x ^ β - u ^ β :=
      sub_nonneg.mpr (Real.rpow_le_rpow hu.le hx.1.le hβ.le)
    positivity
  have hmono : MonotoneOn φ (Icc u v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc u v) hcont hdiff hnonneg
  have hφle : φ u ≤ φ v :=
    hmono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  have hstep1 : (u ^ (-α) - v ^ (-α)) * u ^ β ≤ α / (β - α) * (v ^ (β - α) - u ^ (β - α)) := by
    dsimp only [φ] at hφle
    linarith
  have hβα1 : β - α ≤ 1 := by linarith
  have hsubadd : v ^ (β - α) - u ^ (β - α) ≤ (v - u) ^ (β - α) := by
    have hadd : (u + (v - u)) ^ (β - α) ≤ u ^ (β - α) + (v - u) ^ (β - α) :=
      Real.rpow_add_le_add_rpow hu.le (sub_nonneg.mpr huv) hβα.le hβα1
    rw [add_sub_cancel] at hadd
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_left hsubadd (by positivity))

private lemma rpow_neg_anti {α u v : ℝ} (hα : 0 < α) (hu : 0 < u) (huv : u ≤ v) :
    v ^ (-α) ≤ u ^ (-α) := by
  rw [Real.rpow_neg hv_le, Real.rpow_neg hu.le]
  · exact inv_anti₀ (Real.rpow_pos_of_pos hu α) (Real.rpow_le_rpow hu.le huv hα.le)
  where hv_le : 0 ≤ v := hu.le.trans huv

/-- **Singular negative-power weight preserves Hölder continuity with reduced exponent.**
If `f : ℝ → E` into a real seminormed space satisfies `f a = 0` and is `(C, β)`-Hölder on
`Set.Icc a b` with `0 < α < β ≤ 1`, then `t ↦ (t - a) ^ (-α) • f t` is `(β - α)`-Hölder on
`Set.Icc a b` with constant `C * (1 + α / (β - α))`. -/
theorem holderOnWith_sub_rpow_neg_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b α β : ℝ} {C : ℝ≥0} {f : ℝ → E}
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hf : HolderOnWith C (.mk β (lt_trans hα hαβ).le) f (Set.Icc a b))
    (hfa : f a = 0) :
    HolderOnWith (C * .mk (1 + α / (β - α)) (by positivity)) (.mk (β - α) (sub_pos.mpr hαβ).le)
      (fun t ↦ (t - a) ^ (-α) • f t) (Set.Icc a b) := by
  have hβα : 0 < β - α := sub_pos.mpr hαβ
  let g : ℝ → E := fun t ↦ (t - a) ^ (-α) • f t
  have hbound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      dist (g s) (g t) ≤ (C : ℝ) * (1 + α / (β - α)) * dist s t ^ (β - α) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp only [dist_self]
      positivity
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
    have hdist_st : dist s t = t - s := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hst_lt)]
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · have hga : g a = 0 := by dsimp only [g]; rw [hfa, smul_zero]
      have hat : 0 < t - a := sub_pos.mpr hst_lt
      have hft : ‖f t‖ ≤ (C : ℝ) * (t - a) ^ β := by
        have hdf := (holderOnWith_iff_dist_le.mp hf) t ht a ha_mem
        simpa only [dist_eq_norm, hfa, sub_zero, Real.norm_eq_abs, abs_of_pos hat,
          NNReal.coe_mk] using hdf
      rw [dist_comm, dist_eq_norm, hga, sub_zero, hdist_st]
      calc
        ‖g t‖ = |(t - a) ^ (-α)| * ‖f t‖ := by simp [g, norm_smul]
        _ = (t - a) ^ (-α) * ‖f t‖ := by
              rw [abs_of_pos (Real.rpow_pos_of_pos hat (-α))]
        _ ≤ (t - a) ^ (-α) * ((C : ℝ) * (t - a) ^ β) := by gcongr
        _ = (C : ℝ) * ((t - a) ^ (-α) * (t - a) ^ β) := by ring
        _ = (C : ℝ) * 1 * (t - a) ^ (β - α) := by
              rw [← Real.rpow_add hat, neg_add_eq_sub, mul_one]
        _ ≤ (C : ℝ) * (1 + α / (β - α)) * (t - a) ^ (β - α) := by
              gcongr
              linarith [div_pos hα hβα]
    · set u : ℝ := s - a
      set v : ℝ := t - a
      have hu : 0 < u := sub_pos.mpr has
      have huv : u < v := by dsimp only [u, v]; linarith
      have hv : 0 < v := hu.trans huv
      have hv_sub_u : v - u = t - s := by dsimp only [u, v]; ring
      have hfts : ‖f t - f s‖ ≤ (C : ℝ) * (v - u) ^ β := by
        have hdf := (holderOnWith_iff_dist_le.mp hf) t ht s hs
        rw [dist_eq_norm, dist_comm, hdist_st, ← hv_sub_u] at hdf
        exact hdf
      have hfs : ‖f s‖ ≤ (C : ℝ) * u ^ β := by
        have hdf := (holderOnWith_iff_dist_le.mp hf) s hs a ha_mem
        have habs_u : ‖s - a‖ = u := by
          dsimp only [u]
          rw [Real.norm_eq_abs, abs_of_pos hu]
        simpa only [dist_eq_norm, hfa, sub_zero, habs_u, NNReal.coe_mk] using hdf
      have hsplit : g t - g s = v ^ (-α) • (f t - f s) + (v ^ (-α) - u ^ (-α)) • f s := by
        dsimp only [g, u, v]
        rw [smul_sub, sub_smul]
        abel
      have habs_diff : |v ^ (-α) - u ^ (-α)| = u ^ (-α) - v ^ (-α) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (rpow_neg_anti hα hu huv.le))]
      have hterm1 : ‖v ^ (-α) • (f t - f s)‖ ≤ (C : ℝ) * (v - u) ^ (β - α) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv (-α))]
        calc
          v ^ (-α) * ‖f t - f s‖ ≤ v ^ (-α) * ((C : ℝ) * (v - u) ^ β) := by gcongr
          _ = (C : ℝ) * (v ^ (-α) * (v - u) ^ β) := by ring
          _ ≤ (C : ℝ) * (v - u) ^ (β - α) := by
                gcongr
                exact rpow_neg_mul_rpow_sub_le hα hu huv
      have hterm2 : ‖(v ^ (-α) - u ^ (-α)) • f s‖ ≤
          (C : ℝ) * (α / (β - α)) * (v - u) ^ (β - α) := by
        rw [norm_smul, Real.norm_eq_abs, habs_diff]
        have hnonneg : 0 ≤ u ^ (-α) - v ^ (-α) :=
          sub_nonneg.mpr (rpow_neg_anti hα hu huv.le)
        calc
          (u ^ (-α) - v ^ (-α)) * ‖f s‖
              ≤ (u ^ (-α) - v ^ (-α)) * ((C : ℝ) * u ^ β) := by gcongr
          _ = (C : ℝ) * ((u ^ (-α) - v ^ (-α)) * u ^ β) := by ring
          _ ≤ (C : ℝ) * (α / (β - α) * (v - u) ^ (β - α)) :=
                mul_le_mul_of_nonneg_left
                  (sub_rpow_neg_mul_rpow_le hα hαβ hβ1 hu huv.le) C.coe_nonneg
          _ = (C : ℝ) * (α / (β - α)) * (v - u) ^ (β - α) := by ring
      rw [dist_comm, dist_eq_norm, hdist_st, ← hv_sub_u, hsplit]
      calc
        ‖v ^ (-α) • (f t - f s) + (v ^ (-α) - u ^ (-α)) • f s‖
            ≤ ‖v ^ (-α) • (f t - f s)‖ + ‖(v ^ (-α) - u ^ (-α)) • f s‖ := norm_add_le _ _
        _ ≤ (C : ℝ) * (v - u) ^ (β - α) +
              (C : ℝ) * (α / (β - α)) * (v - u) ^ (β - α) := add_le_add hterm1 hterm2
        _ = (C : ℝ) * (1 + α / (β - α)) * (v - u) ^ (β - α) := by ring
  refine HolderOnWith.of_dist_le fun s hs t ht ↦ ?_
  change dist (g s) (g t) ≤ (C : ℝ) * (1 + α / (β - α)) * dist s t ^ (β - α)
  rcases le_total s t with hst | hts
  · exact hbound s hs t ht hst
  · rw [dist_comm (g s) (g t), dist_comm s t]
    exact hbound t ht s hs hts

/-- Scalar specialization of `Metric.holderOnWith_sub_rpow_neg_smul` for `f : ℝ → ℝ` on
`Set.Icc a b` vanishing at `a`. -/
theorem holderOnWith_sub_rpow_neg_mul {a b α β : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hf : HolderOnWith C (.mk β (lt_trans hα hαβ).le) f (Set.Icc a b))
    (hfa : f a = 0) :
    HolderOnWith (C * .mk (1 + α / (β - α)) (by positivity)) (.mk (β - α) (sub_pos.mpr hαβ).le)
      (fun t ↦ (t - a) ^ (-α) * f t) (Set.Icc a b) := by
  simpa only [smul_eq_mul] using holderOnWith_sub_rpow_neg_smul hα hαβ hβ1 hf hfa

/-- Zero-anchored specialization of `Metric.holderOnWith_sub_rpow_neg_smul`: if `f : ℝ → E`
satisfies `f 0 = 0` and is `(C, β)`-Hölder on `Set.Icc 0 T` with `0 < α < β ≤ 1`, then
`t ↦ t ^ (-α) • f t` is `(β - α)`-Hölder on `Set.Icc 0 T` with constant
`C * (1 + α / (β - α))`. -/
theorem holderOnWith_rpow_neg_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T α β : ℝ} {C : ℝ≥0} {f : ℝ → E}
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hf : HolderOnWith C (.mk β (lt_trans hα hαβ).le) f (Set.Icc 0 T))
    (hf0 : f 0 = 0) :
    HolderOnWith (C * .mk (1 + α / (β - α)) (by positivity)) (.mk (β - α) (sub_pos.mpr hαβ).le)
      (fun t ↦ t ^ (-α) • f t) (Set.Icc 0 T) := by
  simpa only [sub_zero] using holderOnWith_sub_rpow_neg_smul hα hαβ hβ1 hf hf0

/-- Scalar zero-anchored specialization of `Metric.holderOnWith_sub_rpow_neg_smul`: if `f : ℝ → ℝ`
satisfies `f 0 = 0` and is `(C, β)`-Hölder on `Set.Icc 0 T` with `0 < α < β ≤ 1`, then
`t ↦ t ^ (-α) * f t` is `(β - α)`-Hölder on `Set.Icc 0 T` with constant
`C * (1 + α / (β - α))`. -/
theorem holderOnWith_rpow_neg_mul {T α β : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hf : HolderOnWith C (.mk β (lt_trans hα hαβ).le) f (Set.Icc 0 T))
    (hf0 : f 0 = 0) :
    HolderOnWith (C * .mk (1 + α / (β - α)) (by positivity)) (.mk (β - α) (sub_pos.mpr hαβ).le)
      (fun t ↦ t ^ (-α) * f t) (Set.Icc 0 T) := by
  simpa only [smul_eq_mul] using holderOnWith_rpow_neg_smul hα hαβ hβ1 hf hf0

/-! ### Quantitative exponent reduction on bounded sets and compact intervals -/

/-- **Quantitative Hölder exponent reduction on a bounded set.**
If `s : Set X` is bounded in a pseudometric space, `f : X → Y` is `(C, β)`-Hölder on `s`, and
`γ ≤ β`, then `f` is `γ`-Hölder on `s` with explicit constant
`C * (Metric.diam s).toNNReal ^ ((β - γ : ℝ≥0) : ℝ)`. -/
theorem holderOnWith_of_le_exponent {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {C β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hs : Bornology.IsBounded s) (hf : HolderOnWith C β f s) (hγβ : γ ≤ β) :
    HolderOnWith (C * (Metric.diam s).toNNReal ^ ((β - γ : ℝ≥0) : ℝ)) γ f s := by
  have hdiam : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ ((Metric.diam s).toNNReal : ℝ≥0) := by
    intro x hx y hy
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
      Real.coe_toNNReal _ Metric.diam_nonneg]
    exact Metric.dist_le_diam_of_mem hs hx hy
  rw [NNReal.coe_sub hγβ]
  exact hf.of_le hdiam hγβ

/-- Existential Hölder exponent reduction on a bounded set: if `s : Set X` is bounded,
`HolderOnWith C β f s`, and `γ ≤ β`, then `∃ C' : ℝ≥0, HolderOnWith C' γ f s`. -/
theorem exists_holderOnWith_of_le_exponent {X Y : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {C β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hs : Bornology.IsBounded s) (hf : HolderOnWith C β f s) (hγβ : γ ≤ β) :
    ∃ C' : ℝ≥0, HolderOnWith C' γ f s :=
  ⟨_, holderOnWith_of_le_exponent hs hf hγβ⟩

/-- Quantitative Hölder exponent reduction on `Set.Icc a b`: if `HolderOnWith C β f (Set.Icc a b)`
and `γ ≤ β`, then `f` is `γ`-Hölder on `Set.Icc a b` with explicit constant
`C * (b - a).toNNReal ^ ((β - γ : ℝ≥0) : ℝ)`. -/
theorem holderOnWith_Icc_of_le_exponent {Y : Type*} [PseudoEMetricSpace Y]
    {a b : ℝ} {C β γ : ℝ≥0} {f : ℝ → Y}
    (hf : HolderOnWith C β f (Set.Icc a b)) (hγβ : γ ≤ β) :
    HolderOnWith (C * (b - a).toNNReal ^ ((β - γ : ℝ≥0) : ℝ)) γ f (Set.Icc a b) := by
  have hdiam : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      edist x y ≤ ((b - a).toNNReal : ℝ≥0) := by
    intro x hx y hy
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
      Real.coe_toNNReal _ (sub_nonneg.mpr (hx.1.trans hx.2)), Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  rw [NNReal.coe_sub hγβ]
  exact hf.of_le hdiam hγβ

/-! ### Local Hölder continuity and composition over compact images -/

/-- A map `b : X → Y` between pseudo-emetric spaces is **locally `α`-Hölder** if every point `x`
admits a neighborhood `U ∈ 𝓝 x` and a constant `C : ℝ≥0` such that `HolderOnWith C α b U`. -/
def LocallyHolderWith {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (α : ℝ≥0) (b : X → Y) : Prop :=
  ∀ x : X, ∃ U ∈ nhds x, ∃ C : ℝ≥0, HolderOnWith C α b U

/-- Definitional equality for `Metric.LocallyHolderWith`. -/
theorem locallyHolderWith_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (α : ℝ≥0) (b : X → Y) :
    LocallyHolderWith α b = ∀ x : X, ∃ U ∈ nhds x, ∃ C : ℝ≥0, HolderOnWith C α b U :=
  propext Iff.rfl

/-- Neighborhood characterization of `Metric.LocallyHolderWith`. -/
@[simp]
theorem locallyHolderWith_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {α : ℝ≥0} {b : X → Y} :
    LocallyHolderWith α b ↔ ∀ x : X, ∃ U ∈ nhds x, ∃ C : ℝ≥0, HolderOnWith C α b U :=
  Iff.rfl

/-- On a pseudometric space, `LocallyHolderWith α b` is equivalent to `b` being `α`-Hölder on a
positive-radius open metric ball around every point. -/
theorem locallyHolderWith_iff_ball {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {α : ℝ≥0} {b : X → Y} :
    LocallyHolderWith α b ↔
      ∀ x : X, ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α b (Metric.ball x r) := by
  rw [locallyHolderWith_iff]
  constructor
  · intro hb x
    obtain ⟨U, hU, C, hC⟩ := hb x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, C, hC.mono hball⟩
  · intro hb x
    obtain ⟨r, hr, C, hC⟩ := hb x
    exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, C, hC⟩

/-- Lowering the exponent preserves local Hölder continuity: if `LocallyHolderWith β b` and
`α ≤ β`, then `LocallyHolderWith α b`. -/
theorem LocallyHolderWith.of_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {α β : ℝ≥0} {b : X → Y} (hb : LocallyHolderWith β b) (hαβ : α ≤ β) :
    LocallyHolderWith α b := by
  rw [locallyHolderWith_iff] at hb ⊢
  intro x
  obtain ⟨U, hU, C, hC⟩ := hb x
  refine ⟨U ∩ Metric.eball x 1, Filter.inter_mem hU (Metric.eball_mem_nhds x zero_lt_one),
    C * (2 : ℝ≥0) ^ ((β : ℝ) - (α : ℝ)), ?_⟩
  refine (hC.mono Set.inter_subset_left).of_le (fun u hu v hv ↦ ?_) hαβ
  calc
    edist u v ≤ edist u x + edist x v := edist_triangle u x v
    _ ≤ 1 + 1 := add_le_add hu.2.le ((edist_comm x v).trans_lt hv.2).le
    _ = ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num

/-- Every locally `α`-Hölder map with `0 < α` is continuous. -/
theorem LocallyHolderWith.continuous {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {α : ℝ≥0} {b : X → Y} (hb : LocallyHolderWith α b) (hα : 0 < α) :
    Continuous b := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, C, hC⟩ := locallyHolderWith_iff.mp hb x
  exact (hC.continuousOn hα).continuousAt hU

/-- On a compact subset `K` of a pseudometric space, a locally `α`-Hölder map into a seminormed
group is uniformly `α`-Hölder and bounded in norm on an open metric thickening of `K`. -/
theorem LocallyHolderWith.exists_holderOnWith_thickening_and_norm_le {Y Z : Type*}
    [PseudoMetricSpace Y] [SeminormedAddCommGroup Z] {K : Set Y} (hK : IsCompact K)
    {α : ℝ≥0} {b : Y → Z} (hb : LocallyHolderWith α b) :
    ∃ δ > 0, ∃ L M : ℝ≥0, HolderOnWith L α b (Metric.thickening δ K) ∧
      ∀ y ∈ Metric.thickening δ K, ‖b y‖ ≤ M :=
  hK.exists_holderOnWith_thickening_and_norm_le fun y _ ↦
    locallyHolderWith_iff_ball.mp hb y

/-- On a compact subset `K` of a pseudometric space, a locally `α`-Hölder map into a seminormed
group is uniformly `α`-Hölder on `K` and bounded in norm on `K`. -/
theorem LocallyHolderWith.exists_holderOnWith_and_norm_le_of_isCompact {Y Z : Type*}
    [PseudoMetricSpace Y] [SeminormedAddCommGroup Z] {K : Set Y} (hK : IsCompact K)
    {α : ℝ≥0} {b : Y → Z} (hb : LocallyHolderWith α b) :
    (∃ L : ℝ≥0, HolderOnWith L α b K) ∧ ∃ M : ℝ, ∀ y ∈ K, ‖b y‖ ≤ M := by
  obtain ⟨δ, hδ, L, M, hL, hM⟩ := hb.exists_holderOnWith_thickening_and_norm_le hK
  have hsub : K ⊆ Metric.thickening δ K := Metric.self_subset_thickening hδ K
  exact ⟨⟨L, hL.mono hsub⟩, ⟨M, fun y hy ↦ hM y (hsub hy)⟩⟩

/-- On a compact subset `K` of a pseudometric space, any locally `α`-Hölder map into a
pseudometric space is uniformly `α`-Hölder on `K`. -/
theorem LocallyHolderWith.exists_holderOnWith_of_isCompact {Y Z : Type*}
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {K : Set Y} (hK : IsCompact K)
    {α : ℝ≥0} {b : Y → Z} (hb : LocallyHolderWith α b) :
    ∃ L : ℝ≥0, HolderOnWith L α b K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, holderOnWith_empty 0 α b⟩
  choose r hr L hL using locallyHolderWith_iff_ball.mp hb
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun y ↦ Metric.ball y (r y)) fun y _ ↦
    Metric.ball_mem_nhds y (hr y)
  obtain ⟨δ₀, hδ₀, hδ₀K⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun z : t ↦ Metric.ball (z : Y) (r z)) (fun _ ↦ Metric.isOpen_ball) fun y hy ↦ by
      obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (hcover hy)
      exact Set.mem_iUnion.mpr ⟨⟨z, hzt⟩, hyz⟩
  let M : ℝ≥0 := ∑ z ∈ t, (nndist (b z) (b y₀) + L z * (r z).toNNReal ^ (α : ℝ))
  have hM : ∀ y ∈ K, dist (b y) (b y₀) ≤ M := by
    intro y hy
    obtain ⟨⟨z, hzt⟩, hz⟩ := hδ₀K y hy
    have hyz : y ∈ Metric.ball z (r z) := hz (Metric.mem_ball_self hδ₀)
    calc
      dist (b y) (b y₀) ≤ dist (b y) (b z) + dist (b z) (b y₀) := dist_triangle _ _ _
      _ = dist (b z) (b y₀) + dist (b y) (b z) := add_comm _ _
      _ ≤ dist (b z) (b y₀) + L z * (r z) ^ (α : ℝ) := by
            gcongr
            exact (hL z).dist_le_mul_rpow_of_mem_ball hyz
      _ = ((nndist (b z) (b y₀) + L z * (r z).toNNReal ^ (α : ℝ) : ℝ≥0) : ℝ) := by
            rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow,
              Real.coe_toNNReal _ (hr z).le, coe_nndist]
      _ ≤ M := by
            exact_mod_cast Finset.single_le_sum
              (f := fun z ↦ nndist (b z) (b y₀) + L z * (r z).toNNReal ^ (α : ℝ))
              (fun _ _ ↦ zero_le) hzt
  let δ : ℝ≥0 := .mk δ₀ hδ₀.le
  have hδ : 0 < δ := by exact_mod_cast hδ₀
  refine ⟨∑ z ∈ t, L z + 2 * M * δ ^ (-(α : ℝ)),
    HolderOnWith.of_dist_lt_of_dist_le hδ (fun y hy y' hy' hyy' ↦ ?_) fun y hy y' hy' ↦ ?_⟩
  · obtain ⟨⟨z, hzt⟩, hz⟩ := hδ₀K y hy
    have hyz : y ∈ Metric.ball z (r z) := hz (Metric.mem_ball_self hδ₀)
    have hy'z : y' ∈ Metric.ball z (r z) := by
      refine hz (Metric.mem_ball.mpr ?_)
      rw [dist_comm]
      exact hyy'
    refine ((hL z).dist_le hyz hy'z).trans ?_
    gcongr
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ zero_le) hzt
  · push_cast
    linarith [dist_triangle_right (b y) (b y') (b y₀), hM y hy, hM y' hy']

/-- **Post-composition with a locally Hölder map on a compact domain.**
If `s : Set X` is compact, `g : X → Y` is `(C_g, β)`-Hölder on `s` with `0 < β`, and `b : Y → Z`
is locally `α`-Hölder, then `b ∘ g` is `(α * β)`-Hölder on `s` for some constant `C : ℝ≥0`. -/
theorem exists_holderOnWith_comp_of_locallyHolderWith {X Y Z : Type*}
    [PseudoEMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {s : Set X} (hs : IsCompact s) {C_g β α : ℝ≥0} {g : X → Y} {b : Y → Z}
    (hg : HolderOnWith C_g β g s) (hβ : 0 < β) (hb : LocallyHolderWith α b) :
    ∃ C : ℝ≥0, HolderOnWith C (α * β) (b ∘ g) s := by
  have hK : IsCompact (g '' s) := hs.image_of_continuousOn (hg.continuousOn hβ)
  obtain ⟨L, hLb⟩ := hb.exists_holderOnWith_of_isCompact hK
  exact ⟨L * C_g ^ (α : ℝ), hLb.comp hg (Set.mapsTo_image g s)⟩

end Metric

/-- Every globally `(C, α)`-Hölder map is locally `α`-Hölder. -/
theorem HolderWith.locallyHolderWith {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C α : ℝ≥0} {b : X → Y} (hb : HolderWith C α b) :
    Metric.LocallyHolderWith α b :=
  Metric.locallyHolderWith_iff.mpr fun _ ↦
    ⟨Set.univ, Filter.univ_mem, C, hb.holderOnWith Set.univ⟩

/-- Every locally Lipschitz map is locally `α`-Hölder for any exponent `α ≤ 1`. -/
theorem LocallyLipschitz.locallyHolderWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {α : ℝ≥0} {b : X → Y}
    (hb : LocallyLipschitz b) (hα : α ≤ 1) :
    Metric.LocallyHolderWith α b := by
  refine (Metric.locallyHolderWith_iff.mpr fun x ↦ ?_).of_le hα
  obtain ⟨K, U, hU, hKU⟩ := hb x
  exact ⟨U, hU, K, hKU.holderOnWith⟩

/-- Every globally Lipschitz map is locally `α`-Hölder for any exponent `α ≤ 1`. -/
theorem LipschitzWith.locallyHolderWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {K α : ℝ≥0} {b : X → Y}
    (hb : LipschitzWith K b) (hα : α ≤ 1) :
    Metric.LocallyHolderWith α b :=
  hb.locallyLipschitz.locallyHolderWith hα

namespace Metric

/-! ### Explicit power-profile witness and boundary-vanishing sharpness -/

/-- **Non-vacuity witness on `[0, 1]`.**
For `0 < α < β ≤ 1`, the power profile `f t = t ^ β` on `Set.Icc 0 1` satisfies `f 0 = 0` and
`HolderOnWith 1 β f (Set.Icc 0 1)`, and `t ↦ t ^ (-α) * t ^ β` is `(β - α)`-Hölder on
`Set.Icc 0 1` with constant `1 + α / (β - α)`. -/
theorem holderOnWith_rpow_neg_mul_rpow_Icc_zero_one {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    HolderOnWith 1 (.mk β (lt_trans hα hαβ).le) (fun t : ℝ ↦ t ^ β) (Set.Icc 0 1) ∧
      (0 : ℝ) ^ β = 0 ∧
      HolderOnWith (.mk (1 + α / (β - α)) (by positivity)) (.mk (β - α) (sub_pos.mpr hαβ).le)
        (fun t : ℝ ↦ t ^ (-α) * t ^ β) (Set.Icc 0 1) := by
  have hβ : 0 < β := hα.trans hαβ
  have hf : HolderOnWith 1 (.mk β hβ.le) (fun t : ℝ ↦ t ^ β) (Set.Icc 0 1) := by
    have hnorm : HolderOnWith 1 (.mk β hβ.le) (fun t : ℝ ↦ ‖t‖ ^ β) (Set.Icc 0 1) :=
      (TauCeti.holderWith_norm_rpow (E := ℝ) (α := .mk β hβ.le)
        (by exact_mod_cast hβ1)).holderOnWith (Set.Icc 0 1)
    intro x hx y hy
    have hx_eq : ‖x‖ ^ β = x ^ β := by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    have hy_eq : ‖y‖ ^ β = y ^ β := by rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    simpa only [hx_eq, hy_eq, NNReal.coe_mk] using hnorm x hx y hy
  have hf0 : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
  have hweighted := holderOnWith_rpow_neg_mul hα hαβ hβ1 hf hf0
  rw [one_mul] at hweighted
  exact ⟨hf, hf0, hweighted⟩

/-- **Sharpness of the boundary-vanishing hypothesis `f a = 0`.**
The constant function `f ≡ 1` on `Set.Icc 0 1` is `1`-Hölder with constant `0` (with `f 0 = 1`),
yet `t ↦ t ^ (-1 / 2) * f t` is unbounded above on `Set.Ioc 0 1` and fails to be `(C, r)`-Hölder
on `Set.Icc 0 1` for every `C : ℝ≥0` and `r : ℝ≥0`. -/
theorem not_holderOnWith_rpow_neg_half_mul_const_one :
    HolderOnWith 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) ∧
      ¬ BddAbove ((fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * (1 : ℝ)) '' Set.Ioc 0 1) ∧
      ∀ C r : ℝ≥0,
        ¬ HolderOnWith C r (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * (1 : ℝ)) (Set.Icc 0 1) := by
  have hconst : HolderOnWith 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) := by
    intro x _ y _
    simp
  have eval_pt : ∀ B : ℝ, 0 ≤ B →
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ)) * (1 : ℝ) = B + 2 := by
    intro B hB
    let M : ℝ := B + 2
    have hM : 0 < M := by linarith
    have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM
    have hMinv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨(M⁻¹) ^ (2 : ℕ), ⟨by positivity, pow_le_one₀ hMinv_pos.le hMinv_le⟩, ?_⟩
    rw [mul_one, ← Real.rpow_natCast (M⁻¹) 2, ← Real.rpow_mul hMinv_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_inv]
  refine ⟨hconst, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨t, ht, hval⟩ := eval_pt (max B 0) (le_max_right B 0)
    have hle : B + 2 ≤ B := by
      have h1 : max B 0 + 2 ≤ B := hval ▸ hB ⟨t, ht, rfl⟩
      linarith [le_max_left B 0]
    linarith
  · intro C r hhol
    obtain ⟨t, ⟨ht0, ht1⟩, hval⟩ := eval_pt C C.coe_nonneg
    have hdf := (holderOnWith_iff_dist_le.mp hhol) t ⟨ht0.le, ht1⟩ 0 ⟨le_rfl, zero_le_one⟩
    have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 : ℝ) = 0 := by
      rw [Real.zero_rpow (by norm_num), zero_mul]
    rw [hval, h0, Real.dist_eq, sub_zero, abs_of_pos (by positivity),
      Real.dist_eq, sub_zero, abs_of_pos ht0] at hdf
    have hpow_le : t ^ (r : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 r.coe_nonneg
    have hCle : (C : ℝ) * t ^ (r : ℝ) ≤ C := by
      calc
        (C : ℝ) * t ^ (r : ℝ) ≤ (C : ℝ) * 1 := by gcongr
        _ = C := mul_one _
    linarith

end Metric

end
