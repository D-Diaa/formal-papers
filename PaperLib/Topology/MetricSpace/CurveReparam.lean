/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Pseudometric on Finite-Duration Curves Modulo Increasing Reparametrization

Following Fréchet, Aizenman–Burchard, and Burago–Burago–Ivanov, this module develops the
pseudometric geometry of finite-duration continuous curves $\varphi : [0, T] \to X$ ($T > 0$) in a
pseudometric space $X$ viewed modulo strictly increasing homeomorphic time reparametrizations
$\psi : [0, T_1] \simeq_o [0, T_2]$. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.CurveParam`: positive-duration continuous curve $\varphi : C([0, T], X)$ with $T > 0$,
  together with endpoints `zeroTime`/`endTime`, constant curves `const`, pushforward `map`, linear
  rescaling `linearOrderIso`, reparametrization `reparam`, and unit-interval bridges
  `toUnitContinuousMap` and `ofUnitContinuousMap`.
- `Metric.CurveParam.partitionRamp`, `Metric.CurveParam.partitionOrderIso`: piecewise-linear order
  isomorphism $[0, T_1] \simeq_o [0, T_2]$ mapping $0 = s_0 < \dots < s_K = T_1$ affinely onto
  $0 = t_0 < \dots < t_K = T_2$.
- `Metric.CurveParam.piecewiseLinear`, `Metric.CurveParam.natTime`,
  `Metric.CurveParam.piecewiseLinearSucc`: integer-grid piecewise-linear curves on $[0, n]$
  ($0 < n$) and $[0, n + 1]$ in real seminormed spaces.
- `Metric.curveReparamDist`: the Fréchet–Aizenman–Burchard curve pseudometric
  $\inf_{\psi} \sup_{t} d(\varphi_1(t), \varphi_2(\psi(t)))$.
- `Metric.idUnitCurveParam`, `Metric.sqUnitCurveParam`, `Metric.revUnitCurveParam`,
  `Metric.sqUnitOrderIso`: unit-duration real curves and squaring automorphism on $[0, 1]$.

## Main results

- `Metric.CurveParam.orderIsoToHomeomorph`, `Metric.CurveParam.continuous_orderIso`,
  `Metric.CurveParam.orderIso_apply_zero`, `Metric.CurveParam.orderIso_apply_right`,
  `Metric.CurveParam.partitionOrderIso_apply_node`: homeomorphism, boundary-fixing, and node
  interpolation properties of interval order isomorphisms.
- `Metric.CurveParam.piecewiseLinear_natTime`, `Metric.CurveParam.piecewiseLinear_eq_on_Icc`,
  `Metric.CurveParam.dist_piecewiseLinear_apply_le`,
  `Metric.CurveParam.dist_piecewiseLinear_le_of_oscillation`: node interpolation, $1$-Lipschitz
  stability, and subinterval oscillation bounds for integer-grid piecewise-linear curves.
- `Metric.CurveParam.instPseudoMetricSpace`, `Metric.CurveParam.instSeparableSpace`,
  `Metric.CurveParam.instBorelSpace`, `Metric.curveReparamDist_le_of_orderIso`,
  `Metric.curveReparamDist_reparam_left`, `Metric.curveReparamDist_reparam_right`,
  `Metric.curveReparamDist_reparam_eq_zero`: pseudometric, separability, Borel measurability, and
  reparametrization invariance.
- `Metric.dist_zero_le_curveReparamDist`, `Metric.dist_duration_le_curveReparamDist`,
  `Metric.curveReparamDist_le_of_partition`, `Metric.curveReparamDist_piecewiseLinear_le`: endpoint
  lower bounds, matched-partition upper bound, and piecewise-linear stability.
- `Metric.exists_curveReparamDist_eq_zero_of_ne_real`,
  `Metric.exists_curveReparamDist_pos_real`: separation witnesses on $\mathbb{R}$ showing
  non-injectivity on parametrized curves and orientation sensitivity.

## Implementation notes

- Closed intervals `Set.Icc (0 : ℝ) T` carry their subspace Euclidean topology, which agrees with
  the order topology by `orderTopology_of_ordConnected`; hence every order isomorphism
  `Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` promotes directly to a homeomorphism fixing both endpoints.
- Positive duration `0 < φ.duration` ensures nonemptiness of the reparametrization index type
  via linear rescaling `Metric.CurveParam.linearOrderIso`, keeping `Metric.curveReparamDist` finite
  and nonnegative without degenerate empty-infimum branches.

## References

- M. Fréchet, *Sur quelques points du calcul fonctionnel*, Rend. Circ. Mat. Palermo **22** (1906),
  1–72, `doi:10.1007/bf03018603`.
- M. Aizenman and A. Burchard, *Hölder regularity and dimension bounds for random curves*, Duke
  Math. J. **99** (1999), 419–453, `doi:10.1215/s0012-7094-99-09914-3`.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/033`.

## Tags

curve space, Fréchet distance, reparametrization, order isomorphism, piecewise-linear curve,
pseudometric space, separable space
-/

public section

open Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

namespace Metric

private lemma fin_telescope_full {M : Type*} [AddCommGroup M] :
    ∀ {m : ℕ} (f : Fin (m + 1) → M), f 0 + ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m)
  | 0, f => by simp
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      have ih := fin_telescope_full (fun j : Fin (n + 1) ↦ f j.castSucc)
      change f 0 + ∑ k : Fin n, (f k.castSucc.succ - f k.castSucc.castSucc) =
        f (Fin.last n).castSucc at ih
      rw [ih, add_sub_cancel, Fin.succ_last]

private lemma fin_telescope_prefix {M : Type*} [AddCommGroup M] [Module ℝ M] :
    ∀ {m : ℕ} (f : Fin (m + 1) → M) (w : Fin m → ℝ) (j : Fin (m + 1)),
      (∀ k : Fin m, k.val < j.val → w k = 1) → (∀ k : Fin m, j.val ≤ k.val → w k = 0) →
      f 0 + ∑ k : Fin m, w k • (f k.succ - f k.castSucc) = f j
  | 0, f, _, j, _, _ => by rw [Fin.eq_zero j]; simp
  | n + 1, f, w, j, hw1, hw0 => by
      by_cases hj : j = Fin.last (n + 1)
      · subst hj; simp_rw [fun k ↦ hw1 k k.isLt, one_smul]; exact fin_telescope_full f
      · let j₀ : Fin (n + 1) :=
          ⟨j.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h ↦ hj (Fin.ext h)⟩
        have hj_eq : j = j₀.castSucc := Fin.ext rfl
        rw [hj_eq, Fin.sum_univ_castSucc, ← add_assoc,
          hw0 (Fin.last n) (hj_eq ▸ Nat.le_of_lt_succ j₀.isLt), zero_smul, add_zero]
        exact fin_telescope_prefix (fun r : Fin (n + 1) ↦ f r.castSucc)
          (fun r : Fin n ↦ w r.castSucc) j₀
          (fun r hr ↦ hw1 r.castSucc (by simpa [hj_eq] using hr))
          (fun r hr ↦ hw0 r.castSucc (by simpa [hj_eq] using hr))

private lemma fin_telescope_subinterval {M : Type*} [AddCommGroup M] [Module ℝ M] {m : ℕ}
    (f : Fin (m + 1) → M) (w : Fin m → ℝ) (k₀ : Fin m) (θ : ℝ)
    (hw_lt : ∀ k : Fin m, k.val < k₀.val → w k = 1) (hw_eq : w k₀ = θ)
    (hw_gt : ∀ k : Fin m, k₀.val < k.val → w k = 0) :
    f 0 + ∑ k : Fin m, w k • (f k.succ - f k.castSucc) =
      f k₀.castSucc + θ • (f k₀.succ - f k₀.castSucc) := by
  let w₀ : Fin m → ℝ := fun k ↦ if k < k₀ then 1 else 0
  have hw_split : ∀ k : Fin m, w k = w₀ k + (if k = k₀ then θ else 0) := fun k ↦ by
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · simp [w₀, hlt, hlt.ne, hw_lt k hlt]
    · simp [w₀, hw_eq]
    · simp [w₀, not_lt.mpr hgt.le, hgt.ne', hw_gt k hgt]
  simp_rw [hw_split, add_smul, Finset.sum_add_distrib, ← add_assoc]
  rw [fin_telescope_prefix f w₀ k₀.castSucc (fun k hk ↦ by simp [w₀, Fin.lt_def.mpr hk])
    (fun k hk ↦ by simp [w₀, not_lt.mpr (Fin.le_iff_val_le_val.mpr (by simpa using hk))])]
  congr 1; simp [ite_smul]

private lemma exists_fin_mem_Icc_of_monotone {α : Type*} [LinearOrder α] {m : ℕ}
    (hm : 0 < m) (s : Fin (m + 1) → α) (hs : Monotone s) (u : α)
    (hu0 : s 0 ≤ u) (hu1 : u ≤ s (Fin.last m)) :
    ∃ k : Fin m, u ∈ Icc (s k.castSucc) (s k.succ) := by
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, hu0, hu1⟩
      · rcases le_total u (s (Fin.last n).castSucc) with hle | hge
        · obtain ⟨k, hk⟩ := ih hn (fun j : Fin (n + 1) ↦ s j.castSucc)
            (fun _ _ h ↦ hs (Fin.castSucc_le_castSucc_iff.mpr h)) hu0 hle
          exact ⟨k.castSucc, hk⟩
        · exact ⟨Fin.last n, hge, by simpa [Fin.succ_last] using hu1⟩

/-! ### 1. Finite-Duration Parametrized Curves (`Metric.CurveParam`) -/

/-- A positive-duration continuous curve in a topological space `X`, bundling `duration > 0` with
`toFun : C(Set.Icc 0 duration, X)`. -/
structure CurveParam (X : Type*) [TopologicalSpace X] where
  /-- Time horizon $T > 0$ of the curve. -/
  duration : ℝ
  /-- Strict positivity $0 < T$ of the curve duration. -/
  duration_pos : 0 < duration
  /-- Underlying continuous curve on $[0, T]$. -/
  toFun : C(Icc (0 : ℝ) duration, X)

namespace CurveParam

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Dependent function coercion evaluating `φ : CurveParam X` on `Icc 0 φ.duration`. -/
instance instCoeFun : CoeFun (CurveParam X) (fun φ ↦ Icc (0 : ℝ) φ.duration → X) := ⟨(⇑·.toFun)⟩

/-- Coercion to function of a `CurveParam.mk` value equals `f`. -/
@[simp, grind =] theorem coe_mk (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T, X)) :
    ((⟨T, hT, f⟩ : CurveParam X) : Icc (0 : ℝ) T → X) = f := rfl

/-- Pointwise application of a `CurveParam.mk` value equals `f t`. -/
@[simp, grind =] theorem mk_apply (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T, X))
    (t : Icc (0 : ℝ) T) : (⟨T, hT, f⟩ : CurveParam X) t = f t := rfl

/-- Nonnegativity `0 ≤ φ.duration` of the duration of `φ`. -/
theorem duration_nonneg (φ : CurveParam X) : 0 ≤ φ.duration := φ.duration_pos.le

/-- Nonvanishing `φ.duration ≠ 0` of the duration of `φ`. -/
theorem duration_ne_zero (φ : CurveParam X) : φ.duration ≠ 0 := φ.duration_pos.ne'

/-- Continuity of `φ : CurveParam X` on `Set.Icc 0 φ.duration`. -/
@[continuity, fun_prop] protected theorem continuous (φ : CurveParam X) : Continuous φ :=
  φ.toFun.continuous

/-- The left endpoint `0 ∈ Set.Icc 0 φ.duration`. -/
@[expose] def zeroTime (φ : CurveParam X) : Icc (0 : ℝ) φ.duration :=
  ⟨0, left_mem_Icc.mpr φ.duration_nonneg⟩

/-- Definitional formula for `CurveParam.zeroTime`. -/
theorem zeroTime_def (φ : CurveParam X) :
    φ.zeroTime = ⟨0, left_mem_Icc.mpr φ.duration_nonneg⟩ := rfl

/-- Real value of `φ.zeroTime` is `0`. -/
@[simp, grind =] theorem coe_zeroTime (φ : CurveParam X) : (φ.zeroTime : ℝ) = 0 := rfl

/-- The right endpoint `φ.duration ∈ Set.Icc 0 φ.duration`. -/
@[expose] def endTime (φ : CurveParam X) : Icc (0 : ℝ) φ.duration :=
  ⟨φ.duration, right_mem_Icc.mpr φ.duration_nonneg⟩

/-- Definitional formula for `CurveParam.endTime`. -/
theorem endTime_def (φ : CurveParam X) :
    φ.endTime = ⟨φ.duration, right_mem_Icc.mpr φ.duration_nonneg⟩ := rfl

/-- Real value of `φ.endTime` is `φ.duration`. -/
@[simp, grind =] theorem coe_endTime (φ : CurveParam X) : (φ.endTime : ℝ) = φ.duration := rfl

/-- Extensionality for `CurveParam X`: equal duration and pointwise agreement on `[0, duration]`. -/
@[ext (iff := false)]
theorem ext {φ₁ φ₂ : CurveParam X} (hT : φ₁.duration = φ₂.duration)
    (hfun : ∀ (t : ℝ) (ht₁ : t ∈ Icc (0 : ℝ) φ₁.duration), φ₁ ⟨t, ht₁⟩ = φ₂ ⟨t, hT ▸ ht₁⟩) :
    φ₁ = φ₂ := by
  obtain ⟨T₁, hT₁, f₁⟩ := φ₁; obtain ⟨T₂, hT₂, f₂⟩ := φ₂
  dsimp at hT hfun; subst hT; congr 1; ext ⟨t, ht⟩; exact hfun t ht

/-- Extensionality characterization `φ₁ = φ₂ ↔ ...` for `CurveParam X`. -/
theorem ext_iff {φ₁ φ₂ : CurveParam X} :
    φ₁ = φ₂ ↔ ∃ hT : φ₁.duration = φ₂.duration,
      ∀ (t : ℝ) (ht₁ : t ∈ Icc (0 : ℝ) φ₁.duration), φ₁ ⟨t, ht₁⟩ = φ₂ ⟨t, hT ▸ ht₁⟩ :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hT, hfun⟩ ↦ ext hT hfun⟩

/-- Constant curve on `[0, T]` (`0 < T`) taking the value `x : X`. -/
@[expose] def const {T : ℝ} (hT : 0 < T) (x : X) : CurveParam X :=
  ⟨T, hT, ContinuousMap.const _ x⟩

/-- Definitional formula for `CurveParam.const`. -/
theorem const_def {T : ℝ} (hT : 0 < T) (x : X) :
    const hT x = ⟨T, hT, ContinuousMap.const (Icc (0 : ℝ) T) x⟩ := rfl

/-- Duration of `const hT x` is `T`. -/
@[simp, grind =] theorem const_duration {T : ℝ} (hT : 0 < T) (x : X) :
    (const hT x).duration = T := rfl

/-- Underlying continuous map of `const hT x` is `ContinuousMap.const (Icc 0 T) x`. -/
@[simp, grind =] theorem const_toFun {T : ℝ} (hT : 0 < T) (x : X) :
    (const hT x).toFun = ContinuousMap.const (Icc (0 : ℝ) T) x := rfl

/-- Evaluation of `const hT x` at `t ∈ [0, T]` equals `x`. -/
@[grind =] theorem const_apply {T : ℝ} (hT : 0 < T) (x : X) (t : Icc (0 : ℝ) T) :
    const hT x t = x := rfl

/-- Push `φ : CurveParam X` forward along `f : C(X, Y)`. -/
@[expose] def map (f : C(X, Y)) (φ : CurveParam X) : CurveParam Y :=
  ⟨φ.duration, φ.duration_pos, f.comp φ.toFun⟩

/-- Definitional formula for `CurveParam.map`. -/
theorem map_def (f : C(X, Y)) (φ : CurveParam X) :
    φ.map f = ⟨φ.duration, φ.duration_pos, f.comp φ.toFun⟩ := rfl

/-- Pushforward preserves curve duration. -/
@[simp, grind =] theorem map_duration (f : C(X, Y)) (φ : CurveParam X) :
    (φ.map f).duration = φ.duration := rfl

/-- Underlying continuous map of `φ.map f` is `f.comp φ.toFun`. -/
@[simp, grind =] theorem map_toFun (f : C(X, Y)) (φ : CurveParam X) :
    (φ.map f).toFun = f.comp φ.toFun := rfl

/-- Evaluation of `φ.map f` at `t` equals `f (φ t)`. -/
@[grind =] theorem map_apply (f : C(X, Y)) (φ : CurveParam X) (t : Icc (0 : ℝ) φ.duration) :
    φ.map f t = f (φ t) := rfl

/-- Default curve `const zero_lt_one default` when `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (CurveParam X) := ⟨const zero_lt_one default⟩

/-- `CurveParam X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (CurveParam X) :=
  Nonempty.map (const zero_lt_one) ‹Nonempty X›

/-- `CurveParam X` is nontrivial whenever `X` is nonempty (durations `1` and `2` differ). -/
instance instNontrivial [Nonempty X] : Nontrivial (CurveParam X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨const zero_lt_one x, const zero_lt_two x, fun h ↦ ?_⟩
  have hd : (1 : ℝ) = 2 := congrArg duration h; norm_num at hd

end Topological

/-! ### 2. Interval Order Isomorphisms, Homeomorphisms, and Reparametrizations -/

section IntervalOrderIso

/-- Every order isomorphism `ψ : Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` is a homeomorphism. -/
@[expose] def orderIsoToHomeomorph {T₁ T₂ : ℝ} (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) :
    Icc (0 : ℝ) T₁ ≃ₜ Icc (0 : ℝ) T₂ :=
  let _ : OrderTopology (Icc (0 : ℝ) T₁) := orderTopology_of_ordConnected (t := Icc 0 T₁)
  let _ : OrderTopology (Icc (0 : ℝ) T₂) := orderTopology_of_ordConnected (t := Icc 0 T₂)
  ψ.toHomeomorph

/-- Definitional underlying map of `CurveParam.orderIsoToHomeomorph`. -/
theorem coe_orderIsoToHomeomorph {T₁ T₂ : ℝ} (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) :
    (orderIsoToHomeomorph ψ : Icc (0 : ℝ) T₁ → Icc (0 : ℝ) T₂) = ψ := rfl

/-- Evaluation of `orderIsoToHomeomorph ψ` coincides with `ψ`. -/
@[simp, grind =] theorem orderIsoToHomeomorph_apply {T₁ T₂ : ℝ}
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) (t : Icc (0 : ℝ) T₁) :
    orderIsoToHomeomorph ψ t = ψ t := rfl

/-- Symmetry of `orderIsoToHomeomorph` corresponds to `ψ.symm`. -/
@[simp, grind =] theorem orderIsoToHomeomorph_symm {T₁ T₂ : ℝ}
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) :
    (orderIsoToHomeomorph ψ).symm = orderIsoToHomeomorph ψ.symm := by ext; rfl

/-- Every order isomorphism `ψ : Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` is continuous. -/
@[continuity, fun_prop] theorem continuous_orderIso {T₁ T₂ : ℝ}
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) : Continuous ψ := (orderIsoToHomeomorph ψ).continuous

/-- Every `ψ : Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` (`0 ≤ T₁`, `0 ≤ T₂`) maps `0` to `0`. -/
@[simp, grind =] theorem orderIso_apply_zero {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) :
    ψ ⟨0, left_mem_Icc.mpr hT₁⟩ = ⟨0, left_mem_Icc.mpr hT₂⟩ := by
  let z₁ : Icc (0 : ℝ) T₁ := ⟨0, left_mem_Icc.mpr hT₁⟩
  let z₂ : Icc (0 : ℝ) T₂ := ⟨0, left_mem_Icc.mpr hT₂⟩
  change ψ z₁ = z₂; refine le_antisymm ?_ (Subtype.coe_le_coe.mp (ψ z₁).2.1)
  simpa [ψ.apply_symm_apply] using ψ.monotone (Subtype.coe_le_coe.mp (ψ.symm z₂).2.1 : z₁ ≤ _)

/-- Real-valued left-endpoint identity `(ψ ⟨0, _⟩ : ℝ) = 0`. -/
theorem coe_orderIso_apply_zero {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) : (ψ ⟨0, left_mem_Icc.mpr hT₁⟩ : ℝ) = 0 :=
  congrArg Subtype.val (orderIso_apply_zero hT₁ hT₂ ψ)

/-- Every `ψ : Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` (`0 ≤ T₁`, `0 ≤ T₂`) maps `T₁` to `T₂`. -/
@[simp, grind =] theorem orderIso_apply_right {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) :
    ψ ⟨T₁, right_mem_Icc.mpr hT₁⟩ = ⟨T₂, right_mem_Icc.mpr hT₂⟩ := by
  let e₁ : Icc (0 : ℝ) T₁ := ⟨T₁, right_mem_Icc.mpr hT₁⟩
  let e₂ : Icc (0 : ℝ) T₂ := ⟨T₂, right_mem_Icc.mpr hT₂⟩
  change ψ e₁ = e₂; refine le_antisymm (Subtype.coe_le_coe.mp (ψ e₁).2.2) ?_
  simpa [ψ.apply_symm_apply] using ψ.monotone (Subtype.coe_le_coe.mp (ψ.symm e₂).2.2 : _ ≤ e₁)

/-- Real-valued right-endpoint identity `(ψ ⟨T₁, _⟩ : ℝ) = T₂`. -/
theorem coe_orderIso_apply_right {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) : (ψ ⟨T₁, right_mem_Icc.mpr hT₁⟩ : ℝ) = T₂ :=
  congrArg Subtype.val (orderIso_apply_right hT₁ hT₂ ψ)

/-- Linear rescaling `Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` (`t ↦ (T₂ / T₁) * t`) for `0 < T₁`, `0 < T₂`. -/
@[expose] noncomputable def linearOrderIso {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂ where
  toFun t := ⟨T₂ / T₁ * (t : ℝ), mul_nonneg (div_nonneg hT₂.le hT₁.le) t.2.1, by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT₁]; exact mul_le_mul_of_nonneg_left t.2.2 hT₂.le⟩
  invFun s := ⟨T₁ / T₂ * (s : ℝ), mul_nonneg (div_nonneg hT₁.le hT₂.le) s.2.1, by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT₂]; exact mul_le_mul_of_nonneg_left s.2.2 hT₁.le⟩
  left_inv t := by ext; field_simp [hT₁.ne', hT₂.ne']
  right_inv s := by ext; field_simp [hT₁.ne', hT₂.ne']
  map_rel_iff' {t₁ t₂} := by
    change T₂ / T₁ * (t₁ : ℝ) ≤ T₂ / T₁ * (t₂ : ℝ) ↔ (t₁ : ℝ) ≤ (t₂ : ℝ)
    exact mul_le_mul_iff_right₀ (div_pos hT₂ hT₁)

/-- Definitional formula `(linearOrderIso hT₁ hT₂ t : ℝ) = T₂ / T₁ * t`. -/
theorem coe_linearOrderIso_def {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (t : Icc (0 : ℝ) T₁) : (linearOrderIso hT₁ hT₂ t : ℝ) = T₂ / T₁ * (t : ℝ) := rfl

/-- Inverse of `linearOrderIso hT₁ hT₂` is `linearOrderIso hT₂ hT₁`. -/
@[simp, grind =] theorem linearOrderIso_symm {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    (linearOrderIso hT₁ hT₂).symm = linearOrderIso hT₂ hT₁ := by ext; rfl

/-- Linear rescaling with equal endpoints reduces to `OrderIso.refl`. -/
@[simp, grind =] theorem linearOrderIso_self {T : ℝ} (hT : 0 < T) :
    linearOrderIso hT hT = OrderIso.refl (Icc (0 : ℝ) T) := by
  ext; simp [coe_linearOrderIso_def, div_self hT.ne']

/-- Nonempty witness for `Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` when `0 < T₁` and `0 < T₂`. -/
theorem nonempty_orderIso {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    Nonempty (Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) := ⟨linearOrderIso hT₁ hT₂⟩

/-- Reparametrize `φ : CurveParam X` along `ψ : Set.Icc 0 T₁ ≃o Set.Icc 0 φ.duration` (`0 < T₁`). -/
@[expose] def reparam {X : Type*} [TopologicalSpace X] (φ : CurveParam X) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) φ.duration) : CurveParam X :=
  ⟨T₁, hT₁, φ.toFun.comp ⟨ψ, continuous_orderIso ψ⟩⟩

/-- Definitional formula for `CurveParam.reparam`. -/
theorem reparam_def {X : Type*} [TopologicalSpace X] (φ : CurveParam X) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) φ.duration) :
    φ.reparam hT₁ ψ = ⟨T₁, hT₁, φ.toFun.comp ⟨ψ, continuous_orderIso ψ⟩⟩ := rfl

/-- Duration of `φ.reparam hT₁ ψ` is `T₁`. -/
@[simp, grind =] theorem reparam_duration {X : Type*} [TopologicalSpace X] (φ : CurveParam X)
    {T₁ : ℝ} (hT₁ : 0 < T₁) (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) φ.duration) :
    (φ.reparam hT₁ ψ).duration = T₁ := rfl

/-- Underlying continuous map of `φ.reparam hT₁ ψ`. -/
@[simp, grind =] theorem reparam_toFun {X : Type*} [TopologicalSpace X] (φ : CurveParam X)
    {T₁ : ℝ} (hT₁ : 0 < T₁) (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) φ.duration) :
    (φ.reparam hT₁ ψ).toFun = φ.toFun.comp ⟨ψ, continuous_orderIso ψ⟩ := rfl

/-- Evaluation `(φ.reparam hT₁ ψ) t = φ (ψ t)`. -/
@[grind =] theorem reparam_apply {X : Type*} [TopologicalSpace X] (φ : CurveParam X)
    {T₁ : ℝ} (hT₁ : 0 < T₁) (ψ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) φ.duration) (t : Icc (0 : ℝ) T₁) :
    φ.reparam hT₁ ψ t = φ (ψ t) := rfl

/-- Reparametrizing along the identity order isomorphism leaves `φ` unchanged. -/
@[simp, grind =] theorem reparam_refl {X : Type*} [TopologicalSpace X] (φ : CurveParam X) :
    φ.reparam φ.duration_pos (OrderIso.refl (Icc (0 : ℝ) φ.duration)) = φ :=
  ext rfl fun _ _ ↦ rfl

/-- Iterated reparametrizations compose via `OrderIso.trans`. -/
@[simp, grind =] theorem reparam_reparam {X : Type*} [TopologicalSpace X] (φ : CurveParam X)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (ψ₁ : Icc (0 : ℝ) T₂ ≃o Icc (0 : ℝ) φ.duration) (ψ₂ : Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂) :
    (φ.reparam hT₂ ψ₁).reparam hT₁ ψ₂ = φ.reparam hT₁ (ψ₂.trans ψ₁) := ext rfl fun _ _ ↦ rfl

/-- Rescale `φ : CurveParam X` linearly onto `I = [0, 1]`, producing `C(I, X)`. -/
@[expose] noncomputable def toUnitContinuousMap {X : Type*} [TopologicalSpace X]
    (φ : CurveParam X) : C(I, X) :=
  φ.toFun.comp ⟨linearOrderIso zero_lt_one φ.duration_pos,
    continuous_orderIso (linearOrderIso zero_lt_one φ.duration_pos)⟩

/-- Definitional formula for `CurveParam.toUnitContinuousMap`. -/
theorem toUnitContinuousMap_def {X : Type*} [TopologicalSpace X] (φ : CurveParam X) :
    φ.toUnitContinuousMap = φ.toFun.comp ⟨linearOrderIso zero_lt_one φ.duration_pos,
      continuous_orderIso (linearOrderIso zero_lt_one φ.duration_pos)⟩ := rfl

/-- Pointwise evaluation of `φ.toUnitContinuousMap` at `t ∈ I`. -/
@[simp, grind =] theorem toUnitContinuousMap_apply {X : Type*} [TopologicalSpace X]
    (φ : CurveParam X) (t : I) :
    φ.toUnitContinuousMap t = φ (linearOrderIso zero_lt_one φ.duration_pos t) := rfl

/-- Package `f : C(I, X)` as a `CurveParam X` of duration `1`. -/
@[expose] def ofUnitContinuousMap {X : Type*} [TopologicalSpace X] (f : C(I, X)) :
    CurveParam X :=
  ⟨1, zero_lt_one, f⟩

/-- Definitional formula for `CurveParam.ofUnitContinuousMap`. -/
theorem ofUnitContinuousMap_def {X : Type*} [TopologicalSpace X] (f : C(I, X)) :
    ofUnitContinuousMap f = ⟨1, zero_lt_one, f⟩ := rfl

/-- Duration of `ofUnitContinuousMap f` is `1`. -/
@[simp, grind =] theorem ofUnitContinuousMap_duration {X : Type*} [TopologicalSpace X]
    (f : C(I, X)) : (ofUnitContinuousMap f).duration = 1 := rfl

/-- Underlying continuous map of `ofUnitContinuousMap f` is `f`. -/
@[simp, grind =] theorem ofUnitContinuousMap_toFun {X : Type*} [TopologicalSpace X]
    (f : C(I, X)) : (ofUnitContinuousMap f).toFun = f := rfl

/-- Evaluation of `ofUnitContinuousMap f` at `t ∈ I` equals `f t`. -/
@[grind =] theorem ofUnitContinuousMap_apply {X : Type*} [TopologicalSpace X] (f : C(I, X))
    (t : I) : ofUnitContinuousMap f t = f t := rfl

/-- Converting `ofUnitContinuousMap f` back to `C(I, X)` yields `f`. -/
@[simp, grind =] theorem toUnitContinuousMap_ofUnitContinuousMap {X : Type*} [TopologicalSpace X]
    (f : C(I, X)) : (ofUnitContinuousMap f).toUnitContinuousMap = f := by
  ext t; change f (linearOrderIso zero_lt_one zero_lt_one t) = f t; rw [linearOrderIso_self]; rfl

end IntervalOrderIso

/-! ### 3. Piecewise-Linear Partition Order Isomorphisms (`partitionOrderIso`) -/

section PartitionOrderIso

/-- Clamped piecewise-linear interpolation mapping partition `s` to partition `t`. -/
@[expose] noncomputable def partitionRamp {K : ℕ} (s t : Fin (K + 1) → ℝ) (u : ℝ) : ℝ :=
  t 0 + ∑ k : Fin K,
    min 1 (max 0 ((u - s k.castSucc) / (s k.succ - s k.castSucc))) * (t k.succ - t k.castSucc)

/-- Definitional formula for `CurveParam.partitionRamp`. -/
theorem partitionRamp_def {K : ℕ} (s t : Fin (K + 1) → ℝ) (u : ℝ) :
    partitionRamp s t u = t 0 + ∑ k : Fin K,
      min 1 (max 0 ((u - s k.castSucc) / (s k.succ - s k.castSucc))) *
        (t k.succ - t k.castSucc) := rfl

/-- `partitionRamp s t` maps `ℝ` into `[0, T₂]` when `t` is monotone with `t 0 = 0`, `t K = T₂`. -/
theorem partitionRamp_mem_Icc {K : ℕ} {T₂ : ℝ} {s t : Fin (K + 1) → ℝ}
    (ht : Monotone t) (ht₀ : t 0 = 0) (htK : t (Fin.last K) = T₂) (u : ℝ) :
    partitionRamp s t u ∈ Icc (0 : ℝ) T₂ := by
  refine ⟨?_, ?_⟩
  · rw [partitionRamp, ht₀, zero_add]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (le_min zero_le_one (le_max_left 0 _))
      (sub_nonneg.mpr (ht k.castSucc_le_succ))
  · calc partitionRamp s t u
      _ ≤ t 0 + ∑ k : Fin K, 1 * (t k.succ - t k.castSucc) :=
          add_le_add_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (min_le_left 1 _) (sub_nonneg.mpr (ht k.castSucc_le_succ))) _
      _ = T₂ := by simp_rw [one_mul]; rw [fin_telescope_full t, htK]

/-- `partitionRamp s t` is monotone when `s` is strictly increasing and `t` is monotone. -/
theorem partitionRamp_monotone {K : ℕ} {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (ht : Monotone t) : Monotone (partitionRamp s t) := fun _ _ huv ↦
  add_le_add_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (min_le_min_left 1 (max_le_max_left 0
      ((div_le_div_iff_of_pos_right (sub_pos.mpr (hs k.castSucc_lt_succ))).mpr
        (sub_le_sub_right huv _))))
    (sub_nonneg.mpr (ht k.castSucc_le_succ))) _

/-- On `[s k₀.castSucc, s k₀.succ]`, `partitionRamp s t` is affine between `t k₀.castSucc` and
`t k₀.succ`. -/
theorem partitionRamp_eq_on_Icc {K : ℕ} {s : Fin (K + 1) → ℝ} (t : Fin (K + 1) → ℝ)
    (hs : StrictMono s) (k₀ : Fin K) {u : ℝ} (hu : u ∈ Icc (s k₀.castSucc) (s k₀.succ)) :
    partitionRamp s t u = t k₀.castSucc +
      (u - s k₀.castSucc) / (s k₀.succ - s k₀.castSucc) * (t k₀.succ - t k₀.castSucc) := by
  let w : Fin K → ℝ := fun k ↦ min 1 (max 0 ((u - s k.castSucc) / (s k.succ - s k.castSucc)))
  have htel := fin_telescope_subinterval t w k₀
    ((u - s k₀.castSucc) / (s k₀.succ - s k₀.castSucc)) ?_ ?_ ?_
  · simpa [partitionRamp, w, smul_eq_mul] using htel
  · intro k hk; have hsucc_le := hs.monotone (Fin.succ_le_castSucc_iff.mpr hk)
    exact min_eq_left (((one_le_div (sub_pos.mpr (hs k.castSucc_lt_succ))).mpr
      (by linarith [hu.1])).trans (le_max_right 0 _))
  · have hpos := sub_pos.mpr (hs k₀.castSucc_lt_succ)
    simp [w, max_eq_right (div_nonneg (sub_nonneg.mpr hu.1) hpos.le),
      min_eq_right ((div_le_one hpos).mpr (sub_le_sub_right hu.2 _))]
  · intro k hk; have hle_cast := hs.monotone (Fin.succ_le_castSucc_iff.mpr hk)
    have hle0 : (u - s k.castSucc) / (s k.succ - s k.castSucc) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (sub_pos.mpr (hs k.castSucc_lt_succ)).le
    simp [w, max_eq_left hle0]

private lemma partitionRamp_subinterval_mem {K : ℕ} {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) (k : Fin K) {u : ℝ}
    (hu : u ∈ Icc (s k.castSucc) (s k.succ)) :
    partitionRamp s t u ∈ Icc (t k.castSucc) (t k.succ) := by
  rw [partitionRamp_eq_on_Icc t hs k hu]
  have hds := sub_pos.mpr (hs k.castSucc_lt_succ); have hdt := sub_pos.mpr (ht k.castSucc_lt_succ)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hu.1) hds.le) hdt.le), ?_⟩
  linarith [mul_le_mul_of_nonneg_right ((div_le_one hds).mpr (sub_le_sub_right hu.2 _)) hdt.le]

/-- `partitionRamp t s` is left-inverse to `partitionRamp s t` on `[0, T₁]`. -/
theorem partitionRamp_left_inv {K : ℕ} {T₁ : ℝ} {s t : Fin (K + 1) → ℝ}
    (hK : 0 < K) (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T₁)
    (ht : StrictMono t) (u : Icc (0 : ℝ) T₁) :
    partitionRamp t s (partitionRamp s t (u : ℝ)) = (u : ℝ) := by
  obtain ⟨k, hk⟩ := exists_fin_mem_Icc_of_monotone hK s hs.monotone (u : ℝ)
    (hs₀.symm ▸ u.2.1) (hsK.symm ▸ u.2.2)
  rw [partitionRamp_eq_on_Icc s ht k (partitionRamp_subinterval_mem hs ht k hk),
    partitionRamp_eq_on_Icc t hs k hk]
  field_simp [(sub_pos.mpr (hs k.castSucc_lt_succ)).ne', (sub_pos.mpr (ht k.castSucc_lt_succ)).ne']
  ring

/-- Piecewise-linear order isomorphism `Set.Icc 0 T₁ ≃o Set.Icc 0 T₂` mapping strictly increasing
partition `0 = s 0 < ... < s K = T₁` (`0 < K`) affinely onto `0 = t 0 < ... < t K = T₂`. -/
@[expose] noncomputable def partitionOrderIso {K : ℕ} {T₁ T₂ : ℝ} (hK : 0 < K)
    {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T₁)
    (ht : StrictMono t) (ht₀ : t 0 = 0) (htK : t (Fin.last K) = T₂) :
    Icc (0 : ℝ) T₁ ≃o Icc (0 : ℝ) T₂ where
  toFun u := ⟨partitionRamp s t (u : ℝ), partitionRamp_mem_Icc ht.monotone ht₀ htK (u : ℝ)⟩
  invFun v := ⟨partitionRamp t s (v : ℝ), partitionRamp_mem_Icc hs.monotone hs₀ hsK (v : ℝ)⟩
  left_inv u := Subtype.ext (partitionRamp_left_inv hK hs hs₀ hsK ht u)
  right_inv v := Subtype.ext (partitionRamp_left_inv hK ht ht₀ htK hs v)
  map_rel_iff' {u₁ u₂} := by
    change partitionRamp s t (u₁ : ℝ) ≤ partitionRamp s t (u₂ : ℝ) ↔ (u₁ : ℝ) ≤ (u₂ : ℝ)
    refine ⟨fun h ↦ ?_, fun h ↦ partitionRamp_monotone hs ht.monotone h⟩
    have hinv := partitionRamp_monotone ht hs.monotone h
    rwa [partitionRamp_left_inv hK hs hs₀ hsK ht u₁,
      partitionRamp_left_inv hK hs hs₀ hsK ht u₂] at hinv

/-- Definitional formula for `CurveParam.partitionOrderIso`. -/
theorem coe_partitionOrderIso_def {K : ℕ} {T₁ T₂ : ℝ} (hK : 0 < K) {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T₁)
    (ht : StrictMono t) (ht₀ : t 0 = 0) (htK : t (Fin.last K) = T₂)
    (u : Icc (0 : ℝ) T₁) :
    (partitionOrderIso hK hs hs₀ hsK ht ht₀ htK u : ℝ) = partitionRamp s t (u : ℝ) := rfl

/-- Symmetry swaps partitions `s` and `t` in `partitionOrderIso`. -/
@[simp, grind =] theorem partitionOrderIso_symm {K : ℕ} {T₁ T₂ : ℝ} (hK : 0 < K)
    {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T₁)
    (ht : StrictMono t) (ht₀ : t 0 = 0) (htK : t (Fin.last K) = T₂) :
    (partitionOrderIso hK hs hs₀ hsK ht ht₀ htK).symm =
      partitionOrderIso hK ht ht₀ htK hs hs₀ hsK := by ext; rfl

/-- On `[s k.castSucc, s k.succ]`, `partitionOrderIso` is affine between `t k.castSucc` and
`t k.succ`. -/
theorem coe_partitionOrderIso_eq_on_Icc {K : ℕ} {T₁ T₂ : ℝ} (hK : 0 < K) {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T₁)
    (ht : StrictMono t) (ht₀ : t 0 = 0) (htK : t (Fin.last K) = T₂)
    (k : Fin K) {u : Icc (0 : ℝ) T₁} (hu : (u : ℝ) ∈ Icc (s k.castSucc) (s k.succ)) :
    (partitionOrderIso hK hs hs₀ hsK ht ht₀ htK u : ℝ) = t k.castSucc +
      ((u : ℝ) - s k.castSucc) / (s k.succ - s k.castSucc) * (t k.succ - t k.castSucc) :=
  partitionRamp_eq_on_Icc t hs k hu

/-- `partitionOrderIso` maps `[s k.castSucc, s k.succ]` into `[t k.castSucc, t k.succ]`. -/
theorem partitionOrderIso_mem_Icc {K : ℕ} {T₁ T₂ : ℝ} (hK : 0 < K) {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T₁)
    (ht : StrictMono t) (ht₀ : t 0 = 0) (htK : t (Fin.last K) = T₂)
    (k : Fin K) {u : Icc (0 : ℝ) T₁} (hu : (u : ℝ) ∈ Icc (s k.castSucc) (s k.succ)) :
    (partitionOrderIso hK hs hs₀ hsK ht ht₀ htK u : ℝ) ∈ Icc (t k.castSucc) (t k.succ) :=
  partitionRamp_subinterval_mem hs ht k hu

/-- Every partition node `s j` lies in `[0, T]`. -/
theorem partition_node_mem_Icc {K : ℕ} {T : ℝ} {s : Fin (K + 1) → ℝ}
    (hs : Monotone s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T)
    (j : Fin (K + 1)) : s j ∈ Icc (0 : ℝ) T :=
  ⟨hs₀ ▸ hs (Fin.zero_le j), hsK ▸ hs (Fin.le_last j)⟩

/-- `partitionOrderIso` maps every partition node `s j` to `t j`. -/
theorem partitionOrderIso_apply_node {K : ℕ} {T₁ T₂ : ℝ} (hK : 0 < K) {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s (Fin.last K) = T₁)
    (ht : StrictMono t) (ht₀ : t 0 = 0) (htK : t (Fin.last K) = T₂)
    (j : Fin (K + 1)) :
    (partitionOrderIso hK hs hs₀ hsK ht ht₀ htK
      ⟨s j, partition_node_mem_Icc hs.monotone hs₀ hsK j⟩ : ℝ) = t j := by
  by_cases hj : j = Fin.last K
  · have hT₁ : 0 ≤ T₁ := hs₀ ▸ hsK ▸ hs.monotone (Fin.zero_le (Fin.last K))
    have hT₂ : 0 ≤ T₂ := ht₀ ▸ htK ▸ ht.monotone (Fin.zero_le (Fin.last K))
    have hlast : (⟨s j, partition_node_mem_Icc hs.monotone hs₀ hsK j⟩ : Icc (0 : ℝ) T₁) =
        ⟨T₁, right_mem_Icc.mpr hT₁⟩ := by ext; simpa [hj] using hsK
    rw [hlast, coe_orderIso_apply_right hT₁ hT₂, hj, htK]
  · let k : Fin K :=
      ⟨j.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h ↦ hj (Fin.ext h)⟩
    have hj_eq : j = k.castSucc := Fin.ext rfl
    rw [coe_partitionOrderIso_eq_on_Icc hK hs hs₀ hsK ht ht₀ htK k
      (hj_eq ▸ ⟨le_rfl, hs.monotone k.castSucc_le_succ⟩)]
    simp [hj_eq]

end PartitionOrderIso

/-! ### 4. Integer-Grid Piecewise-Linear Curves (`piecewiseLinear`, `piecewiseLinearSucc`) -/

section PiecewiseLinear

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous piecewise-linear curve of duration `n` (`0 < n`) in `E`, interpolating
`γ : Fin (n + 1) → E` at integer times `k ∈ [0, n]` and affine on `[k, k + 1]`. -/
@[expose] def piecewiseLinear {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E) : CurveParam E :=
  ⟨(n : ℝ), Nat.cast_pos.mpr hn,
    ⟨fun t ↦ γ 0 + ∑ k : Fin n, min 1 (max 0 ((t : ℝ) - (k : ℝ))) • (γ k.succ - γ k.castSucc),
      by fun_prop⟩⟩

/-- Definitional formula for `CurveParam.piecewiseLinear`. -/
theorem piecewiseLinear_def {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E) (t : Icc (0 : ℝ) (n : ℝ)) :
    piecewiseLinear hn γ t =
      γ 0 + ∑ k : Fin n, min 1 (max 0 ((t : ℝ) - (k : ℝ))) • (γ k.succ - γ k.castSucc) := rfl

/-- Duration of `piecewiseLinear hn γ` is `(n : ℝ)`. -/
@[simp, grind =] theorem piecewiseLinear_duration {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E) :
    (piecewiseLinear hn γ).duration = (n : ℝ) := rfl

/-- Integer time `(k : ℝ) ∈ [0, n]` as an element of `Set.Icc 0 (n : ℝ)`. -/
@[expose] def natTime {n : ℕ} (k : Fin (n + 1)) : Icc (0 : ℝ) (n : ℝ) :=
  ⟨(k : ℝ), Nat.cast_nonneg k, Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)⟩

/-- Definitional formula for `CurveParam.natTime`. -/
theorem natTime_def {n : ℕ} (k : Fin (n + 1)) :
    natTime k = ⟨(k : ℝ), Nat.cast_nonneg k, Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)⟩ := rfl

/-- Real value of `natTime k` is `(k : ℝ)`. -/
@[simp, grind =] theorem coe_natTime {n : ℕ} (k : Fin (n + 1)) : (natTime k : ℝ) = (k : ℝ) := rfl

/-- `natTime 0` is the left endpoint `0` of `[0, n]`. -/
@[simp, grind =] theorem natTime_zero {n : ℕ} :
    natTime (0 : Fin (n + 1)) = ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg n)⟩ := by ext; simp

/-- `natTime (Fin.last n)` is the right endpoint `n` of `[0, n]`. -/
@[simp, grind =] theorem natTime_last {n : ℕ} :
    natTime (Fin.last n) = ⟨(n : ℝ), right_mem_Icc.mpr (Nat.cast_nonneg n)⟩ := by ext; simp

/-- `natTime` is strictly increasing on `Fin (n + 1)`. -/
theorem strictMono_natTime {n : ℕ} : StrictMono (natTime (n := n)) :=
  fun _ _ hij ↦ Subtype.coe_lt_coe.mp (Nat.cast_lt.mpr hij)

/-- Evaluation of `piecewiseLinear hn γ` at integer time `k : Fin (n + 1)` equals `γ k`. -/
@[grind =] theorem piecewiseLinear_apply_nat {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E)
    (k : Fin (n + 1)) (hk : (k : ℝ) ∈ Icc (0 : ℝ) (n : ℝ)) :
    piecewiseLinear hn γ ⟨(k : ℝ), hk⟩ = γ k := by
  change γ 0 + ∑ r : Fin n,
      min 1 (max 0 ((k : ℝ) - (r : ℝ))) • (γ r.succ - γ r.castSucc) = γ k
  refine fin_telescope_prefix γ (fun r : Fin n ↦ min 1 (max 0 ((k : ℝ) - (r : ℝ)))) k ?_ ?_
  · intro r hr
    have hr1 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    have hge1 : 1 ≤ (k : ℝ) - (r : ℝ) := by linarith
    rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
  · intro r hr
    rw [max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hr)), min_eq_right zero_le_one]

/-- Evaluation of `piecewiseLinear hn γ` at `natTime k` equals `γ k`. -/
@[grind =] theorem piecewiseLinear_natTime {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E)
    (k : Fin (n + 1)) : piecewiseLinear hn γ (natTime k) = γ k :=
  piecewiseLinear_apply_nat hn γ k (natTime k).2

/-- Evaluation of `piecewiseLinear hn γ` at `0` equals `γ 0`. -/
@[grind =] theorem piecewiseLinear_zero {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E) :
    piecewiseLinear hn γ ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg n)⟩ = γ 0 := by
  simpa using piecewiseLinear_natTime hn γ 0

/-- Evaluation of `piecewiseLinear hn γ` at `n` equals `γ (Fin.last n)`. -/
@[grind =] theorem piecewiseLinear_last {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E) :
    piecewiseLinear hn γ ⟨(n : ℝ), right_mem_Icc.mpr (Nat.cast_nonneg n)⟩ = γ (Fin.last n) := by
  simpa using piecewiseLinear_natTime hn γ (Fin.last n)

/-- On `[k, k + 1]`, `piecewiseLinear hn γ t` equals `(1 - (t - k)) • γ k.castSucc + (t - k) •
γ k.succ`. -/
theorem piecewiseLinear_eq_on_Icc {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E) (k : Fin n)
    {t : Icc (0 : ℝ) (n : ℝ)} (ht : (t : ℝ) ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    piecewiseLinear hn γ t =
      (1 - ((t : ℝ) - (k : ℝ))) • γ k.castSucc + ((t : ℝ) - (k : ℝ)) • γ k.succ := by
  let w : Fin n → ℝ := fun r ↦ min 1 (max 0 ((t : ℝ) - (r : ℝ)))
  have htel := fin_telescope_subinterval γ w k ((t : ℝ) - (k : ℝ)) ?_ ?_ ?_
  · change γ 0 + ∑ r : Fin n, w r • (γ r.succ - γ r.castSucc) =
      (1 - ((t : ℝ) - (k : ℝ))) • γ k.castSucc + ((t : ℝ) - (k : ℝ)) • γ k.succ
    have halg : ∀ (a : ℝ) (x y : E), x + a • (y - x) = (1 - a) • x + a • y := fun a x y ↦ by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [htel]; exact halg _ _ _
  · intro r hr
    have hr1 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    exact min_eq_left ((by linarith [ht.1] : 1 ≤ (t : ℝ) - (r : ℝ)).trans (le_max_right 0 _))
  · simp [w, max_eq_right (sub_nonneg.mpr ht.1),
      min_eq_right (by linarith [ht.2] : (t : ℝ) - (k : ℝ) ≤ 1)]
  · intro r hr
    have hkr : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    simp [w, max_eq_left (by linarith [ht.2] : (t : ℝ) - (r : ℝ) ≤ 0)]

private lemma dist_convex_le {θ D : ℝ} (hθ0 : 0 ≤ θ) (h1θ : 0 ≤ 1 - θ)
    {u₁ u₂ z : E} (h₁ : dist u₁ z ≤ D) (h₂ : dist u₂ z ≤ D) :
    dist ((1 - θ) • u₁ + θ • u₂) z ≤ D := by
  rw [dist_eq_norm]
  have hrew : ((1 - θ) • u₁ + θ • u₂) - z = (1 - θ) • (u₁ - z) + θ • (u₂ - z) := by
    calc ((1 - θ) • u₁ + θ • u₂) - z
      _ = ((1 - θ) • u₁ + θ • u₂) - ((1 - θ) • z + θ • z) := by
          rw [← add_smul, sub_add_cancel, one_smul]
      _ = (1 - θ) • (u₁ - z) + θ • (u₂ - z) := by rw [smul_sub, smul_sub]; abel
  rw [hrew]
  calc ‖(1 - θ) • (u₁ - z) + θ • (u₂ - z)‖
    _ ≤ ‖(1 - θ) • (u₁ - z)‖ + ‖θ • (u₂ - z)‖ := norm_add_le _ _
    _ = (1 - θ) * dist u₁ z + θ * dist u₂ z := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ0,
          dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - θ) * D + θ * D :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ h1θ) (mul_le_mul_of_nonneg_left h₂ hθ0)
    _ = D := by ring

/-- Pointwise `1`-Lipschitz stability of `piecewiseLinear`:
`dist (piecewiseLinear hn γ₁ t) (piecewiseLinear hn γ₂ t) ≤ dist γ₁ γ₂`. -/
theorem dist_piecewiseLinear_apply_le {n : ℕ} (hn : 0 < n) (γ₁ γ₂ : Fin (n + 1) → E)
    (t : Icc (0 : ℝ) (n : ℝ)) :
    dist (piecewiseLinear hn γ₁ t) (piecewiseLinear hn γ₂ t) ≤ dist γ₁ γ₂ := by
  have ht0 : natTime (0 : Fin (n + 1)) ≤ t := by
    rw [natTime_zero]; exact Subtype.coe_le_coe.mp t.2.1
  have htn : t ≤ natTime (Fin.last n) := by rw [natTime_last]; exact Subtype.coe_le_coe.mp t.2.2
  obtain ⟨k, hk⟩ := exists_fin_mem_Icc_of_monotone hn natTime strictMono_natTime.monotone t ht0 htn
  have hkR : (t : ℝ) ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨by simpa [coe_natTime, Fin.val_castSucc] using Subtype.coe_le_coe.mpr hk.1,
      by simpa [coe_natTime, Fin.val_succ, Nat.cast_add] using Subtype.coe_le_coe.mpr hk.2⟩
  rw [piecewiseLinear_eq_on_Icc hn γ₁ k hkR, piecewiseLinear_eq_on_Icc hn γ₂ k hkR, dist_eq_norm]
  set θ : ℝ := (t : ℝ) - (k : ℝ)
  have h1θ : 0 ≤ 1 - θ := by change 0 ≤ 1 - ((t : ℝ) - (k : ℝ)); linarith [hkR.2]
  have hsub : ((1 - θ) • γ₁ k.castSucc + θ • γ₁ k.succ) -
      ((1 - θ) • γ₂ k.castSucc + θ • γ₂ k.succ) =
      ((1 - θ) • (γ₁ k.castSucc - γ₂ k.castSucc) + θ • (γ₁ k.succ - γ₂ k.succ)) - 0 := by
    simp [smul_sub]; abel
  rw [hsub, ← dist_eq_norm]
  exact dist_convex_le (sub_nonneg.mpr hkR.1) h1θ
    (by simpa [dist_eq_norm] using dist_le_pi_dist γ₁ γ₂ k.castSucc)
    (by simpa [dist_eq_norm] using dist_le_pi_dist γ₁ γ₂ k.succ)

private lemma exists_fin_mem_Icc_subinterval {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    {s : Icc (0 : ℝ) (n : ℝ)} (hs : (s : ℝ) ∈ Icc (i : ℝ) (j : ℝ)) :
    ∃ k : Fin n, i ≤ k.castSucc ∧ k.succ ≤ j ∧ (s : ℝ) ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
  let d : ℕ := j.val - i.val
  let subGrid : Fin (d + 1) → ℝ := fun r ↦ ((i.val + r.val : ℕ) : ℝ)
  have hsub_mono : Monotone subGrid := fun _ _ hab ↦
    Nat.cast_le.mpr (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp hab) i.val)
  have hsubLast : subGrid (Fin.last d) = (j : ℝ) := by
    change ((i.val + d : ℕ) : ℝ) = (j.val : ℝ)
    rw [Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp hij.le)]
  obtain ⟨r, hr⟩ := exists_fin_mem_Icc_of_monotone (Nat.sub_pos_of_lt hij) subGrid
    hsub_mono (s : ℝ) (by simpa [subGrid] using hs.1) (hsubLast ▸ hs.2)
  let k : Fin n := ⟨i.val + r.val, by have := j.isLt; have := r.isLt; omega⟩
  have hsucc : subGrid r.succ = (k : ℝ) + 1 := by
    change ((i.val + (r.val + 1) : ℕ) : ℝ) = ((i.val + r.val : ℕ) : ℝ) + 1; push_cast; ring
  exact ⟨k, Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _),
    Fin.le_iff_val_le_val.mpr (by dsimp [k]; have := r.isLt; omega),
    by simpa [subGrid, k, Fin.val_castSucc] using hr.1, hsucc ▸ hr.2⟩

/-- Integer-subinterval oscillation bound: if `dist (γ p) (γ q) ≤ D` for `p, q ∈ [i, j]`, then
`dist (piecewiseLinear hn γ s₁) (piecewiseLinear hn γ s₂) ≤ D` for `s₁, s₂ ∈ [i, j]`. -/
theorem dist_piecewiseLinear_le_of_oscillation {n : ℕ} (hn : 0 < n) (γ : Fin (n + 1) → E)
    {i j : Fin (n + 1)} (hij : i ≤ j) {D : ℝ}
    (hosc : ∀ p ∈ Icc i j, ∀ q ∈ Icc i j, dist (γ p) (γ q) ≤ D)
    {s₁ s₂ : Icc (0 : ℝ) (n : ℝ)}
    (hs₁ : (s₁ : ℝ) ∈ Icc (i : ℝ) (j : ℝ)) (hs₂ : (s₂ : ℝ) ∈ Icc (i : ℝ) (j : ℝ)) :
    dist (piecewiseLinear hn γ s₁) (piecewiseLinear hn γ s₂) ≤ D := by
  have hD_nonneg : 0 ≤ D := (dist_self (γ i)).symm.le.trans (hosc i ⟨le_rfl, hij⟩ i ⟨le_rfl, hij⟩)
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · -- Step 1: degenerate `i = j` forces `s₁ = s₂`.
    simpa [Subtype.ext (by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2] : (s₁ : ℝ) = (s₂ : ℝ))]
      using hD_nonneg
  · -- Step 2: locate unit subintervals `[a, a + 1]` and `[b, b + 1]` inside `[i, j]`.
    obtain ⟨a, hai, haj, hsa⟩ := exists_fin_mem_Icc_subinterval hij_lt hs₁
    obtain ⟨b, hbi, hbj, hsb⟩ := exists_fin_mem_Icc_subinterval hij_lt hs₂
    -- Step 3: interpolate twice by convexity of seminorm balls.
    have hp_bound : ∀ p ∈ Icc i j, dist (γ p) (piecewiseLinear hn γ s₂) ≤ D := fun p hp ↦ by
      rw [dist_comm, piecewiseLinear_eq_on_Icc hn γ b hsb]
      exact dist_convex_le (sub_nonneg.mpr hsb.1) (by linarith [hsb.2])
        (by rw [dist_comm]; exact hosc p hp b.castSucc ⟨hbi, b.castSucc_le_succ.trans hbj⟩)
        (by rw [dist_comm]; exact hosc p hp b.succ ⟨hbi.trans b.castSucc_le_succ, hbj⟩)
    rw [piecewiseLinear_eq_on_Icc hn γ a hsa]
    exact dist_convex_le (sub_nonneg.mpr hsa.1) (by linarith [hsa.2])
      (hp_bound a.castSucc ⟨hai, a.castSucc_le_succ.trans haj⟩)
      (hp_bound a.succ ⟨hai.trans a.castSucc_le_succ, haj⟩)

/-- Unconditional variant of `piecewiseLinear` on `[0, n + 1]` for `γ : Fin (n + 2) → E`. -/
@[expose] def piecewiseLinearSucc (n : ℕ) (γ : Fin (n + 2) → E) : CurveParam E :=
  piecewiseLinear (Nat.succ_pos n) γ

/-- Definitional formula for `CurveParam.piecewiseLinearSucc`. -/
theorem piecewiseLinearSucc_def (n : ℕ) (γ : Fin (n + 2) → E) :
    piecewiseLinearSucc n γ = piecewiseLinear (Nat.succ_pos n) γ := rfl

/-- Duration of `piecewiseLinearSucc n γ` is `n + 1`. -/
@[simp, grind =] theorem piecewiseLinearSucc_duration (n : ℕ) (γ : Fin (n + 2) → E) :
    (piecewiseLinearSucc n γ).duration = ((n + 1 : ℕ) : ℝ) := rfl

/-- Underlying continuous map of `piecewiseLinearSucc n γ`. -/
@[simp, grind =] theorem piecewiseLinearSucc_toFun (n : ℕ) (γ : Fin (n + 2) → E) :
    (piecewiseLinearSucc n γ).toFun = (piecewiseLinear (Nat.succ_pos n) γ).toFun := rfl

/-- Evaluation of `piecewiseLinearSucc n γ` at `natTime k` equals `γ k`. -/
@[grind =] theorem piecewiseLinearSucc_natTime (n : ℕ) (γ : Fin (n + 2) → E)
    (k : Fin (n + 2)) : piecewiseLinearSucc n γ (natTime k) = γ k :=
  piecewiseLinear_natTime (Nat.succ_pos n) γ k

end PiecewiseLinear

end CurveParam

/-! ### 5. Fréchet–Aizenman–Burchard Curve Pseudometric (`Metric.curveReparamDist`) -/

section CurveReparamDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise distance `t ↦ dist (φ₁ t) (φ₂ (ψ t))` on `[0, φ₁.duration]` is bounded above. -/
theorem bddAbove_range_dist_orderIso (φ₁ φ₂ : CurveParam X)
    (ψ : Icc (0 : ℝ) φ₁.duration ≃o Icc (0 : ℝ) φ₂.duration) :
    BddAbove (range fun t : Icc (0 : ℝ) φ₁.duration ↦ dist (φ₁ t) (φ₂ (ψ t))) :=
  (isCompact_range (φ₁.continuous.dist
    (φ₂.continuous.comp (CurveParam.continuous_orderIso ψ)))).bddAbove

private lemma zero_le_iSup_dist_orderIso (φ₁ φ₂ : CurveParam X)
    (ψ : Icc (0 : ℝ) φ₁.duration ≃o Icc (0 : ℝ) φ₂.duration) :
    0 ≤ ⨆ t : Icc (0 : ℝ) φ₁.duration, dist (φ₁ t) (φ₂ (ψ t)) :=
  dist_nonneg.trans (le_ciSup (bddAbove_range_dist_orderIso φ₁ φ₂ ψ) φ₁.zeroTime)

/-- Uniform supremum distances `⨆ t, dist (φ₁ t) (φ₂ (ψ t))` are bounded below by `0`. -/
theorem bddBelow_range_iSup_dist_orderIso (φ₁ φ₂ : CurveParam X) :
    BddBelow (range fun ψ : Icc (0 : ℝ) φ₁.duration ≃o Icc (0 : ℝ) φ₂.duration ↦
      ⨆ t : Icc (0 : ℝ) φ₁.duration, dist (φ₁ t) (φ₂ (ψ t))) := by
  refine ⟨0, ?_⟩; rintro _ ⟨ψ, rfl⟩
  exact zero_le_iSup_dist_orderIso φ₁ φ₂ ψ

/-- The Fréchet–Aizenman–Burchard pseudometric on finite-duration continuous curves modulo strictly
increasing homeomorphic time reparametrizations: `⨅ ψ, ⨆ t, dist (φ₁ t) (φ₂ (ψ t))`. -/
@[expose] noncomputable def curveReparamDist (φ₁ φ₂ : CurveParam X) : ℝ :=
  ⨅ ψ : Icc (0 : ℝ) φ₁.duration ≃o Icc (0 : ℝ) φ₂.duration,
    ⨆ t : Icc (0 : ℝ) φ₁.duration, dist (φ₁ t) (φ₂ (ψ t))

/-- Definitional formula for `Metric.curveReparamDist`. -/
theorem curveReparamDist_def (φ₁ φ₂ : CurveParam X) :
    curveReparamDist φ₁ φ₂ = ⨅ ψ : Icc (0 : ℝ) φ₁.duration ≃o Icc (0 : ℝ) φ₂.duration,
      ⨆ t : Icc (0 : ℝ) φ₁.duration, dist (φ₁ t) (φ₂ (ψ t)) := rfl

/-- Upper bound on `curveReparamDist φ₁ φ₂` from any `ψ : [0, T₁] ≃o [0, T₂]` and `0 ≤ C`. -/
theorem curveReparamDist_le_of_orderIso {φ₁ φ₂ : CurveParam X}
    (ψ : Icc (0 : ℝ) φ₁.duration ≃o Icc (0 : ℝ) φ₂.duration) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : Icc (0 : ℝ) φ₁.duration, dist (φ₁ t) (φ₂ (ψ t)) ≤ C) :
    curveReparamDist φ₁ φ₂ ≤ C := by
  have _ : Nonempty (Icc (0 : ℝ) φ₁.duration) := ⟨φ₁.zeroTime⟩
  have hsup : (⨆ t : Icc (0 : ℝ) φ₁.duration, dist (φ₁ t) (φ₂ (ψ t))) ≤ max C 0 :=
    ciSup_le fun t ↦ (h t).trans (le_max_left C 0)
  rw [max_eq_left hC] at hsup
  exact (ciInf_le (bddBelow_range_iSup_dist_orderIso φ₁ φ₂) ψ).trans hsup

/-- `curveReparamDist φ₁ φ₂` is nonnegative for all `φ₁, φ₂ : CurveParam X`. -/
theorem curveReparamDist_nonneg (φ₁ φ₂ : CurveParam X) : 0 ≤ curveReparamDist φ₁ φ₂ := by
  have _ := CurveParam.nonempty_orderIso φ₁.duration_pos φ₂.duration_pos
  exact le_ciInf fun ψ ↦ zero_le_iSup_dist_orderIso φ₁ φ₂ ψ

/-- Reflexivity `curveReparamDist φ φ = 0`. -/
@[simp, grind =] theorem curveReparamDist_self (φ : CurveParam X) : curveReparamDist φ φ = 0 :=
  le_antisymm
    (curveReparamDist_le_of_orderIso (OrderIso.refl _) le_rfl fun t ↦ (dist_self (φ t)).le)
    (curveReparamDist_nonneg φ φ)

/-- Left endpoint lower bound: `dist (φ₁ ⟨0, _⟩) (φ₂ ⟨0, _⟩) ≤ curveReparamDist φ₁ φ₂`. -/
theorem dist_zero_le_curveReparamDist (φ₁ φ₂ : CurveParam X) :
    dist (φ₁ ⟨0, left_mem_Icc.mpr φ₁.duration_nonneg⟩)
      (φ₂ ⟨0, left_mem_Icc.mpr φ₂.duration_nonneg⟩) ≤ curveReparamDist φ₁ φ₂ := by
  have _ := CurveParam.nonempty_orderIso φ₁.duration_pos φ₂.duration_pos
  refine le_ciInf fun ψ ↦ ?_
  rw [← CurveParam.orderIso_apply_zero φ₁.duration_nonneg φ₂.duration_nonneg ψ]
  exact le_ciSup (bddAbove_range_dist_orderIso φ₁ φ₂ ψ) ⟨0, left_mem_Icc.mpr φ₁.duration_nonneg⟩

/-- Right endpoint lower bound:
`dist (φ₁ ⟨φ₁.duration, _⟩) (φ₂ ⟨φ₂.duration, _⟩) ≤ curveReparamDist φ₁ φ₂`. -/
theorem dist_duration_le_curveReparamDist (φ₁ φ₂ : CurveParam X) :
    dist (φ₁ ⟨φ₁.duration, right_mem_Icc.mpr φ₁.duration_nonneg⟩)
      (φ₂ ⟨φ₂.duration, right_mem_Icc.mpr φ₂.duration_nonneg⟩) ≤ curveReparamDist φ₁ φ₂ := by
  have _ := CurveParam.nonempty_orderIso φ₁.duration_pos φ₂.duration_pos
  refine le_ciInf fun ψ ↦ ?_
  rw [← CurveParam.orderIso_apply_right φ₁.duration_nonneg φ₂.duration_nonneg ψ]
  exact le_ciSup (bddAbove_range_dist_orderIso φ₁ φ₂ ψ)
    ⟨φ₁.duration, right_mem_Icc.mpr φ₁.duration_nonneg⟩

/-- Symmetry of `curveReparamDist`. -/
theorem curveReparamDist_comm (φ₁ φ₂ : CurveParam X) :
    curveReparamDist φ₁ φ₂ = curveReparamDist φ₂ φ₁ := by
  have hle : ∀ c₁ c₂ : CurveParam X, curveReparamDist c₁ c₂ ≤ curveReparamDist c₂ c₁ :=
    fun c₁ c₂ ↦ by
      have _ := CurveParam.nonempty_orderIso c₂.duration_pos c₁.duration_pos
      refine le_ciInf fun ψ ↦ curveReparamDist_le_of_orderIso ψ.symm
        (zero_le_iSup_dist_orderIso c₂ c₁ ψ) fun t ↦ ?_
      rw [dist_comm]
      simpa [ψ.apply_symm_apply] using le_ciSup (bddAbove_range_dist_orderIso c₂ c₁ ψ) (ψ.symm t)
  exact le_antisymm (hle φ₁ φ₂) (hle φ₂ φ₁)

/-- Triangle inequality for `curveReparamDist`. -/
theorem curveReparamDist_triangle (φ₁ φ₂ φ₃ : CurveParam X) :
    curveReparamDist φ₁ φ₃ ≤ curveReparamDist φ₁ φ₂ + curveReparamDist φ₂ φ₃ := by
  have _ := CurveParam.nonempty_orderIso φ₁.duration_pos φ₂.duration_pos
  have _ := CurveParam.nonempty_orderIso φ₂.duration_pos φ₃.duration_pos
  -- Step 1: reduce to `≤ curveReparamDist φ₁ φ₂ + curveReparamDist φ₂ φ₃ + ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ψ₁, hψ₁⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (curveReparamDist φ₁ φ₂) (half_pos hε))
  obtain ⟨ψ₂, hψ₂⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (curveReparamDist φ₂ φ₃) (half_pos hε))
  -- Step 2: witness the composite order isomorphism `ψ₁.trans ψ₂`.
  have hC₁ := zero_le_iSup_dist_orderIso φ₁ φ₂ ψ₁
  have hC₂ := zero_le_iSup_dist_orderIso φ₂ φ₃ ψ₂
  refine (curveReparamDist_le_of_orderIso (ψ₁.trans ψ₂) (add_nonneg hC₁ hC₂) fun t ↦ ?_).trans
    (by linarith)
  exact (dist_triangle (φ₁ t) (φ₂ (ψ₁ t)) (φ₃ (ψ₂ (ψ₁ t)))).trans
    (add_le_add (le_ciSup (bddAbove_range_dist_orderIso φ₁ φ₂ ψ₁) t)
      (le_ciSup (bddAbove_range_dist_orderIso φ₂ φ₃ ψ₂) (ψ₁ t)))

/-- Right invariance of `curveReparamDist` under increasing reparametrization. -/
@[simp, grind =] theorem curveReparamDist_reparam_right (φ₁ φ₂ : CurveParam X) {T : ℝ} (hT : 0 < T)
    (ψ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) φ₂.duration) :
    curveReparamDist φ₁ (φ₂.reparam hT ψ) = curveReparamDist φ₁ φ₂ := by
  have _ : Nonempty (Icc (0 : ℝ) φ₁.duration ≃o Icc (0 : ℝ) (φ₂.reparam hT ψ).duration) :=
    CurveParam.nonempty_orderIso φ₁.duration_pos hT
  have _ := CurveParam.nonempty_orderIso φ₁.duration_pos φ₂.duration_pos
  refine le_antisymm (le_ciInf fun β ↦ ?_) (le_ciInf fun α ↦ ?_)
  · refine curveReparamDist_le_of_orderIso (φ₂ := φ₂.reparam hT ψ) (β.trans ψ.symm)
      (zero_le_iSup_dist_orderIso φ₁ φ₂ β) fun t ↦ ?_
    change dist (φ₁ t) (φ₂ (ψ (ψ.symm (β t)))) ≤ _; rw [ψ.apply_symm_apply]
    exact le_ciSup (bddAbove_range_dist_orderIso φ₁ φ₂ β) t
  · exact curveReparamDist_le_of_orderIso (α.trans ψ)
      (zero_le_iSup_dist_orderIso φ₁ (φ₂.reparam hT ψ) α)
      fun t ↦ le_ciSup (bddAbove_range_dist_orderIso φ₁ (φ₂.reparam hT ψ) α) t

/-- Left invariance of `curveReparamDist` under increasing reparametrization. -/
@[simp, grind =] theorem curveReparamDist_reparam_left (φ₁ φ₂ : CurveParam X) {T : ℝ} (hT : 0 < T)
    (ψ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) φ₁.duration) :
    curveReparamDist (φ₁.reparam hT ψ) φ₂ = curveReparamDist φ₁ φ₂ := by
  rw [curveReparamDist_comm, curveReparamDist_reparam_right, curveReparamDist_comm]

/-- Any curve has zero `curveReparamDist` from any increasing reparametrization of itself. -/
theorem curveReparamDist_reparam_eq_zero (φ : CurveParam X) {T : ℝ} (hT : 0 < T)
    (ψ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) φ.duration) :
    curveReparamDist φ (φ.reparam hT ψ) = 0 := by
  rw [curveReparamDist_reparam_right, curveReparamDist_self]

/-- Matched-partition bound on `curveReparamDist`: given `0 < K`, strictly increasing partitions
`s : Fin (K + 1) → ℝ` of `[0, φ₁.duration]` and `t : Fin (K + 1) → ℝ` of `[0, φ₂.duration]`, and
`0 ≤ η`, if every `u ∈ [s k.castSucc, s k.succ]` and `v ∈ [t k.castSucc, t k.succ]` satisfy
`dist (φ₁ ⟨u, _⟩) (φ₂ ⟨v, _⟩) ≤ η`, then `curveReparamDist φ₁ φ₂ ≤ η`. -/
theorem curveReparamDist_le_of_partition {φ₁ φ₂ : CurveParam X} {K : ℕ} (hK : 0 < K)
    {s t : Fin (K + 1) → ℝ}
    (hs : StrictMono s) (hs₀ : s 0 = 0) (hsK : s ⟨K, Nat.lt_succ_self K⟩ = φ₁.duration)
    (ht : StrictMono t) (ht₀ : t 0 = 0) (htK : t ⟨K, Nat.lt_succ_self K⟩ = φ₂.duration)
    {η : ℝ} (hη : 0 ≤ η)
    (hpart : ∀ (k : Fin K) (u : ℝ) (hu : u ∈ Icc (s k.castSucc) (s k.succ))
      (v : ℝ) (hv : v ∈ Icc (t k.castSucc) (t k.succ)),
      dist (φ₁ ⟨u, (CurveParam.partition_node_mem_Icc hs.monotone hs₀ hsK k.castSucc).1.trans hu.1,
          hu.2.trans (CurveParam.partition_node_mem_Icc hs.monotone hs₀ hsK k.succ).2⟩)
        (φ₂ ⟨v, (CurveParam.partition_node_mem_Icc ht.monotone ht₀ htK k.castSucc).1.trans hv.1,
          hv.2.trans (CurveParam.partition_node_mem_Icc ht.monotone ht₀ htK k.succ).2⟩) ≤ η) :
    curveReparamDist φ₁ φ₂ ≤ η := by
  let ψ := CurveParam.partitionOrderIso hK hs hs₀ hsK ht ht₀ htK
  refine curveReparamDist_le_of_orderIso ψ hη fun u ↦ ?_
  have hsLast : s (Fin.last K) = φ₁.duration := hsK
  obtain ⟨k, hk⟩ := exists_fin_mem_Icc_of_monotone hK s hs.monotone (u : ℝ)
    (hs₀.symm ▸ u.2.1) (hsLast.symm ▸ u.2.2)
  exact hpart k (u : ℝ) hk (ψ u : ℝ)
    (CurveParam.partitionOrderIso_mem_Icc hK hs hs₀ hsK ht ht₀ htK k hk)

namespace CurveParam

/-- `CurveParam X` is a pseudometric space under `Metric.curveReparamDist`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (CurveParam X) where
  dist := curveReparamDist
  dist_self := curveReparamDist_self
  dist_comm := curveReparamDist_comm
  dist_triangle := curveReparamDist_triangle

/-- Definitional formula for `dist` on `CurveParam X`. -/
theorem dist_def (φ₁ φ₂ : CurveParam X) : dist φ₁ φ₂ = curveReparamDist φ₁ φ₂ := rfl

/-- `ofUnitContinuousMap : C(I, X) → CurveParam X` is distance-nonincreasing. -/
theorem dist_ofUnitContinuousMap_le (f g : C(I, X)) :
    dist (ofUnitContinuousMap f) (ofUnitContinuousMap g) ≤ dist f g :=
  curveReparamDist_le_of_orderIso (OrderIso.refl I) dist_nonneg fun t ↦
    ContinuousMap.dist_apply_le_dist t

/-- `ofUnitContinuousMap` is `1`-Lipschitz. -/
theorem lipschitzWith_ofUnitContinuousMap : LipschitzWith 1 (ofUnitContinuousMap (X := X)) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by simpa using dist_ofUnitContinuousMap_le f g

/-- `ofUnitContinuousMap` is continuous from `C(I, X)` to `CurveParam X`. -/
@[continuity, fun_prop] theorem continuous_ofUnitContinuousMap :
    Continuous (ofUnitContinuousMap (X := X)) := lipschitzWith_ofUnitContinuousMap.continuous

/-- Every curve has distance `0` to the unit-duration rescaling of its `toUnitContinuousMap`. -/
@[simp, grind =] theorem curveReparamDist_ofUnitContinuousMap_toUnitContinuousMap
    (φ : CurveParam X) : curveReparamDist φ (ofUnitContinuousMap φ.toUnitContinuousMap) = 0 := by
  have heq : ofUnitContinuousMap φ.toUnitContinuousMap =
      φ.reparam zero_lt_one (linearOrderIso zero_lt_one φ.duration_pos) := ext rfl fun _ _ ↦ rfl
  rw [heq, curveReparamDist_reparam_eq_zero]

/-- `CurveParam X` is separable whenever `X` is separable. -/
instance instSeparableSpace [SeparableSpace X] : SeparableSpace (CurveParam X) := by
  have hdense : DenseRange (ofUnitContinuousMap (X := X)) := fun φ ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    refine ⟨ofUnitContinuousMap φ.toUnitContinuousMap, ⟨φ.toUnitContinuousMap, rfl⟩, ?_⟩
    rwa [dist_def, curveReparamDist_ofUnitContinuousMap_toUnitContinuousMap]
  exact hdense.separableSpace continuous_ofUnitContinuousMap

/-- Canonical Borel measurable space on `CurveParam X` induced by `curveReparamDist`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (CurveParam X) := borel (CurveParam X)

/-- `CurveParam X` is a `BorelSpace` with respect to its pseudometric topology. -/
noncomputable instance instBorelSpace : BorelSpace (CurveParam X) := ⟨rfl⟩

end CurveParam

/-- `curveReparamDist` between two `piecewiseLinear` curves is at most `dist γ₁ γ₂`. -/
theorem curveReparamDist_piecewiseLinear_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n) (γ₁ γ₂ : Fin (n + 1) → E) :
    curveReparamDist (CurveParam.piecewiseLinear hn γ₁) (CurveParam.piecewiseLinear hn γ₂) ≤
      dist γ₁ γ₂ :=
  curveReparamDist_le_of_orderIso (φ₁ := CurveParam.piecewiseLinear hn γ₁)
    (φ₂ := CurveParam.piecewiseLinear hn γ₂) (OrderIso.refl (Icc (0 : ℝ) (n : ℝ))) dist_nonneg
    fun t ↦ CurveParam.dist_piecewiseLinear_apply_le hn γ₁ γ₂ t

end CurveReparamDist

/-! ### 6. Separating Non-Vacuity and Sharpness Witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- Unit-duration identity curve `t ↦ t` on `[0, 1]` in `ℝ`. -/
@[expose] def idUnitCurveParam : CurveParam ℝ :=
  ⟨1, zero_lt_one, ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩⟩

/-- Unit-duration quadratic curve `t ↦ t ^ 2` on `[0, 1]` in `ℝ`. -/
@[expose] def sqUnitCurveParam : CurveParam ℝ :=
  ⟨1, zero_lt_one, ⟨fun t ↦ (t : ℝ) ^ 2, continuous_subtype_val.pow 2⟩⟩

/-- Unit-duration reversed curve `t ↦ 1 - t` on `[0, 1]` in `ℝ`. -/
@[expose] def revUnitCurveParam : CurveParam ℝ :=
  ⟨1, zero_lt_one, ⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtype_val⟩⟩

/-- Definitional formula for `Metric.idUnitCurveParam`. -/
theorem idUnitCurveParam_def :
    idUnitCurveParam = ⟨1, zero_lt_one, ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩⟩ := rfl

/-- Definitional formula for `Metric.sqUnitCurveParam`. -/
theorem sqUnitCurveParam_def :
    sqUnitCurveParam = ⟨1, zero_lt_one, ⟨fun t ↦ (t : ℝ) ^ 2, continuous_subtype_val.pow 2⟩⟩ := rfl

/-- Definitional formula for `Metric.revUnitCurveParam`. -/
theorem revUnitCurveParam_def : revUnitCurveParam =
    ⟨1, zero_lt_one, ⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtype_val⟩⟩ := rfl

/-- Duration of `idUnitCurveParam` is `1`. -/
@[simp, grind =] theorem idUnitCurveParam_duration : idUnitCurveParam.duration = 1 := rfl

/-- Duration of `sqUnitCurveParam` is `1`. -/
@[simp, grind =] theorem sqUnitCurveParam_duration : sqUnitCurveParam.duration = 1 := rfl

/-- Duration of `revUnitCurveParam` is `1`. -/
@[simp, grind =] theorem revUnitCurveParam_duration : revUnitCurveParam.duration = 1 := rfl

/-- Pointwise evaluation of `idUnitCurveParam`. -/
@[grind =] theorem idUnitCurveParam_apply (t : Icc (0 : ℝ) 1) :
    idUnitCurveParam t = (t : ℝ) := rfl

/-- Pointwise evaluation of `sqUnitCurveParam`. -/
@[grind =] theorem sqUnitCurveParam_apply (t : Icc (0 : ℝ) 1) :
    sqUnitCurveParam t = (t : ℝ) ^ 2 := rfl

/-- Pointwise evaluation of `revUnitCurveParam`. -/
@[grind =] theorem revUnitCurveParam_apply (t : Icc (0 : ℝ) 1) :
    revUnitCurveParam t = 1 - (t : ℝ) := rfl

/-- The squaring order automorphism `t ↦ t ^ 2` on `Set.Icc (0 : ℝ) 1`, with inverse `s ↦ √s`. -/
@[expose] noncomputable def sqUnitOrderIso : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1 where
  toFun t := ⟨(t : ℝ) ^ 2, sq_nonneg (t : ℝ), by nlinarith [t.2.1, t.2.2]⟩
  invFun s := ⟨Real.sqrt (s : ℝ), Real.sqrt_nonneg (s : ℝ), Real.sqrt_le_one.mpr s.2.2⟩
  left_inv t := by ext; exact Real.sqrt_sq t.2.1
  right_inv s := by ext; exact Real.sq_sqrt s.2.1
  map_rel_iff' {t₁ t₂} := by
    change (t₁ : ℝ) ^ 2 ≤ (t₂ : ℝ) ^ 2 ↔ (t₁ : ℝ) ≤ (t₂ : ℝ)
    exact ⟨fun h ↦ by nlinarith [t₁.2.1, t₂.2.1], fun h ↦ by nlinarith [t₁.2.1, t₂.2.1]⟩

/-- Definitional formula `(sqUnitOrderIso t : ℝ) = t ^ 2`. -/
@[simp, grind =] theorem coe_sqUnitOrderIso_def (t : Icc (0 : ℝ) 1) :
    (sqUnitOrderIso t : ℝ) = (t : ℝ) ^ 2 := rfl

/-- `idUnitCurveParam` (`t ↦ t`) and `sqUnitCurveParam` (`t ↦ t ^ 2`) are distinct curves. -/
theorem idUnitCurveParam_ne_sqUnitCurveParam : idUnitCurveParam ≠ sqUnitCurveParam := fun h ↦ by
  have heval := (CurveParam.ext_iff.mp h).2 (1 / 2) ⟨by norm_num, by norm_num⟩
  change (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 at heval; norm_num at heval

/-- `idUnitCurveParam` and `sqUnitCurveParam` have zero `curveReparamDist`. -/
@[simp, grind =] theorem curveReparamDist_idUnitCurveParam_sqUnitCurveParam :
    curveReparamDist idUnitCurveParam sqUnitCurveParam = 0 := by
  have hre : idUnitCurveParam =
      CurveParam.reparam sqUnitCurveParam zero_lt_one sqUnitOrderIso.symm :=
    CurveParam.ext rfl fun t ht ↦ (Real.sq_sqrt ht.1).symm
  rw [hre]
  exact (curveReparamDist_reparam_left sqUnitCurveParam sqUnitCurveParam zero_lt_one
    sqUnitOrderIso.symm).trans (curveReparamDist_self sqUnitCurveParam)

/-- `idUnitCurveParam` and `revUnitCurveParam` have `curveReparamDist` equal to `1`. -/
@[simp, grind =] theorem curveReparamDist_idUnitCurveParam_revUnitCurveParam :
    curveReparamDist idUnitCurveParam revUnitCurveParam = 1 := by
  refine le_antisymm ?_ ?_
  · refine curveReparamDist_le_of_orderIso (φ₁ := idUnitCurveParam) (φ₂ := revUnitCurveParam)
      (OrderIso.refl (Icc (0 : ℝ) 1)) zero_le_one fun t ↦ ?_
    have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
    change dist (t : ℝ) (1 - (t : ℝ)) ≤ 1; rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have h0 := dist_zero_le_curveReparamDist idUnitCurveParam revUnitCurveParam
    have hval : dist (idUnitCurveParam ⟨0, left_mem_Icc.mpr idUnitCurveParam.duration_nonneg⟩)
        (revUnitCurveParam ⟨0, left_mem_Icc.mpr revUnitCurveParam.duration_nonneg⟩) = 1 := by
      change dist (0 : ℝ) (1 - (0 : ℝ)) = 1; rw [Real.dist_eq]; norm_num
    rwa [hval] at h0

/-- `idUnitCurveParam` and `revUnitCurveParam` have strictly positive `curveReparamDist`. -/
theorem curveReparamDist_idUnitCurveParam_revUnitCurveParam_pos :
    0 < curveReparamDist idUnitCurveParam revUnitCurveParam := by
  rw [curveReparamDist_idUnitCurveParam_revUnitCurveParam]; exact zero_lt_one

/-- Non-vacuity witness on `ℝ`: two distinct parametrized curves (`t ↦ t` and `t ↦ t ^ 2` on
`[0, 1]`) with `curveReparamDist = 0`. -/
theorem exists_curveReparamDist_eq_zero_of_ne_real :
    ∃ φ₁ φ₂ : CurveParam ℝ, φ₁ ≠ φ₂ ∧ curveReparamDist φ₁ φ₂ = 0 :=
  ⟨idUnitCurveParam, sqUnitCurveParam, idUnitCurveParam_ne_sqUnitCurveParam,
    curveReparamDist_idUnitCurveParam_sqUnitCurveParam⟩

/-- Sharpness / orientation witness on `ℝ`: two curves on `[0, 1]` with identical range `[0, 1]`
yet strictly positive `curveReparamDist` (`t ↦ t` vs `t ↦ 1 - t`). -/
theorem exists_curveReparamDist_pos_real :
    ∃ φ₁ φ₂ : CurveParam ℝ, range φ₁ = range φ₂ ∧ 0 < curveReparamDist φ₁ φ₂ := by
  refine ⟨idUnitCurveParam, revUnitCurveParam, ?_,
    curveReparamDist_idUnitCurveParam_revUnitCurveParam_pos⟩
  ext x; simp only [mem_range]; refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
    exact ⟨⟨1 - (t : ℝ), by linarith, by change 1 - (t : ℝ) ≤ 1; linarith⟩,
      by have htx : (t : ℝ) = x := ht; change 1 - (1 - (t : ℝ)) = x; linarith⟩
  · have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
    exact ⟨⟨1 - (t : ℝ), by linarith, by change 1 - (t : ℝ) ≤ 1; linarith⟩,
      by have htx : 1 - (t : ℝ) = x := ht; exact htx⟩

end RealWitnesses

end Metric
