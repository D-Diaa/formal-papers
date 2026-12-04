/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.UniformSpace.Premetric

/-!
# Sequence Product Distance and Premetric Product Topology

Given a real-valued binary function $d : X \to X \to \mathbb{R}$, this module constructs the
dyadic first-discrepancy distance on sequences $x, y : \mathbb{N} \to X$,
`Metric.sequenceMinDist d x y`, defined to be $2^{-t}$ at the least coordinate $t \in \mathbb{N}$
with $d(x_t, y_t) > 0$, and $0$ if $d(x_t, y_t) \le 0$ for all $t \in \mathbb{N}$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.sequenceMinDist`: dyadic first-discrepancy distance on $\mathbb{N} \to X$, with
  definitional and pointwise unfolding lemmas (`Metric.sequenceMinDist_def`,
  `Metric.sequenceMinDist_apply`), level-set characterizations
  (`Metric.sequenceMinDist_eq_zero_iff`, `Metric.sequenceMinDist_pos_iff`), and dyadic ball
  bounds (`Metric.sequenceMinDist_le_one`, `Metric.sequenceMinDist_lt_inv_two_pow_iff`).

## Main results

- `Metric.isPremetric_sequenceMinDist`, `Metric.sequenceMinDist_symm`,
  `Metric.sequenceMinDist_ultrametric`, `Metric.sequenceMinDist_triangle_of_zero_trans`,
  `Metric.isQuasiPseudometric_sequenceMinDist`, `Metric.isPseudometric_sequenceMinDist`,
  `Metric.isMetricDist_sequenceMinDist`: inheritance of premetric, symmetry, ultrametric,
  quasi-pseudometric, pseudometric, and metric properties.
- `Metric.weakMetricTopology_sequenceMinDist_le_pi`,
  `Metric.pi_le_weakMetricTopology_sequenceMinDist`,
  `Metric.weakMetricTopology_sequenceMinDist_eq_pi`: for any $\{0, 1\}$-valued function $d$
  vanishing on the diagonal (without symmetry or the triangle inequality), the forward open-ball
  topology `Metric.weakMetricTopology (Metric.sequenceMinDist d)` coincides with the countable
  product topology `Pi.topologicalSpace` of `Metric.weakMetricTopology d`.
- `Metric.isMetricDist_sequenceMinDist_bool`,
  `Metric.weakMetricTopology_sequenceMinDist_bool_eq_pi`,
  `Metric.exists_zero_one_not_triangle_sequenceMinDist_fin3`: non-vacuity and sharpness witnesses
  on `Bool` and `Fin 3`.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-4190-4`, §4.A.
* R. Engelking, *General Topology*, Sigma Series in Pure Mathematics **6**, Heldermann Verlag,
  Berlin, 1989, `ISBN 3-88538-006-4`.

## Tags

metric space, ultrametric, product topology, premetric, sequence space
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Dyadic First-Discrepancy Sequence Distance and Ultrametric Properties -/

section SequenceMinDist

variable {X : Type*}

/-- The dyadic first-discrepancy distance on sequences `x y : ℕ → X` induced by
`d : X → X → ℝ`: equal to `2 ^ (-(t : ℤ))` at the least index `t` where `0 < d (x t) (y t)`,
and `0` if `d (x t) (y t) ≤ 0` for all `t : ℕ`. -/
noncomputable def sequenceMinDist (d : X → X → ℝ) (x y : ℕ → X) : ℝ :=
  by classical exact
    if h : ∃ t : ℕ, 0 < d (x t) (y t) then (2 : ℝ) ^ (-(Nat.find h : ℤ)) else 0

/-- Function-level definitional identity for `Metric.sequenceMinDist`. -/
theorem sequenceMinDist_def (d : X → X → ℝ) :
    sequenceMinDist d = fun x y ↦
      by classical exact
        if h : ∃ t : ℕ, 0 < d (x t) (y t) then (2 : ℝ) ^ (-(Nat.find h : ℤ)) else 0 := by rfl

/-- Pointwise definitional identity for `Metric.sequenceMinDist`. -/
theorem sequenceMinDist_apply (d : X → X → ℝ) (x y : ℕ → X) :
    sequenceMinDist d x y =
      by classical exact
        if h : ∃ t : ℕ, 0 < d (x t) (y t) then (2 : ℝ) ^ (-(Nat.find h : ℤ)) else 0 := by rfl

/-- If `d (x t) (y t) ≤ 0` for all `t : ℕ`, then `sequenceMinDist d x y = 0`. -/
theorem sequenceMinDist_eq_zero_of_forall_le {d : X → X → ℝ} {x y : ℕ → X}
    (h : ∀ t : ℕ, d (x t) (y t) ≤ 0) : sequenceMinDist d x y = 0 := by
  classical
  rw [sequenceMinDist_apply]
  split_ifs with hex
  · exact False.elim (let ⟨t, ht⟩ := hex; (h t).not_gt ht)
  · rfl

/-- `sequenceMinDist d x y` vanishes iff `d (x t) (y t) ≤ 0` for every coordinate `t`. -/
theorem sequenceMinDist_eq_zero_iff {d : X → X → ℝ} {x y : ℕ → X} :
    sequenceMinDist d x y = 0 ↔ ∀ t : ℕ, d (x t) (y t) ≤ 0 := by
  classical
  refine ⟨fun h0 t ↦ ?_, sequenceMinDist_eq_zero_of_forall_le⟩
  by_contra hgt
  rw [not_le] at hgt
  have hex : ∃ s : ℕ, 0 < d (x s) (y s) := ⟨t, hgt⟩
  rw [sequenceMinDist_apply] at h0
  split_ifs at h0
  exact (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(Nat.find hex : ℤ))).ne' h0

/-- Nonnegativity `0 ≤ sequenceMinDist d x y` for any binary function `d`. -/
theorem sequenceMinDist_nonneg {d : X → X → ℝ} {x y : ℕ → X} : 0 ≤ sequenceMinDist d x y := by
  classical
  rw [sequenceMinDist_apply]
  split_ifs
  · exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  · exact le_rfl

/-- Strict positivity of `sequenceMinDist d x y` iff some coordinate has `0 < d (x t) (y t)`. -/
theorem sequenceMinDist_pos_iff {d : X → X → ℝ} {x y : ℕ → X} :
    0 < sequenceMinDist d x y ↔ ∃ t : ℕ, 0 < d (x t) (y t) := by
  rw [lt_iff_le_and_ne, and_iff_right sequenceMinDist_nonneg, ne_comm,
    ne_eq, sequenceMinDist_eq_zero_iff]
  push Not
  rfl

/-- Diagonal vanishing of `sequenceMinDist d` whenever `d` vanishes on the diagonal. -/
theorem sequenceMinDist_self {d : X → X → ℝ} (hd : ∀ a : X, d a a = 0) (x : ℕ → X) :
    sequenceMinDist d x x = 0 :=
  sequenceMinDist_eq_zero_of_forall_le fun t ↦ (hd (x t)).le

/-- `sequenceMinDist d x y` is bounded above by `1`. -/
theorem sequenceMinDist_le_one (d : X → X → ℝ) (x y : ℕ → X) : sequenceMinDist d x y ≤ 1 := by
  classical
  rw [sequenceMinDist_apply]
  split_ifs with h
  · exact (zpow_le_zpow_right₀ (by norm_num) (by omega : -(Nat.find h : ℤ) ≤ 0)).trans_eq
      (zpow_zero 2)
  · exact zero_le_one

/-- Range inclusion `sequenceMinDist d x y ∈ [0, 1]`. -/
theorem sequenceMinDist_mem_Icc (d : X → X → ℝ) (x y : ℕ → X) :
    sequenceMinDist d x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sequenceMinDist_nonneg, sequenceMinDist_le_one d x y⟩

/-- Any coordinate `t` with `0 < d (x t) (y t)` yields `2 ^ (-t) ≤ sequenceMinDist d x y`. -/
theorem inv_two_pow_le_sequenceMinDist_of_pos {d : X → X → ℝ} {x y : ℕ → X} {t : ℕ}
    (ht : 0 < d (x t) (y t)) : (2 : ℝ) ^ (-(t : ℤ)) ≤ sequenceMinDist d x y := by
  classical
  have hex : ∃ s : ℕ, 0 < d (x s) (y s) := ⟨t, ht⟩
  rw [sequenceMinDist_apply]
  split_ifs
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ht
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Strict dyadic-ball characterization: `sequenceMinDist d x y < 2 ^ (-k)` iff
`d (x t) (y t) ≤ 0` for all coordinates `t ≤ k`. -/
theorem sequenceMinDist_lt_inv_two_pow_iff {d : X → X → ℝ} {x y : ℕ → X} {k : ℕ} :
    sequenceMinDist d x y < (2 : ℝ) ^ (-(k : ℤ)) ↔ ∀ t ≤ k, d (x t) (y t) ≤ 0 := by
  classical
  rw [sequenceMinDist_apply]
  split_ifs with h
  · rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_lt_neg_iff, Int.ofNat_lt]
    refine ⟨fun hk t ht ↦ le_of_not_gt (Nat.find_min h (lt_of_le_of_lt ht hk)), fun hle ↦ ?_⟩
    by_contra hnot
    rw [not_lt] at hnot
    exact (hle (Nat.find h) hnot).not_gt (Nat.find_spec h)
  · exact ⟨fun _ t _ ↦ le_of_not_gt fun ht ↦ h ⟨t, ht⟩, fun _ ↦ zpow_pos (by norm_num) _⟩

/-- `sequenceMinDist` preserves `QuasiUniformity.IsPremetric`. -/
theorem isPremetric_sequenceMinDist {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d) :
    QuasiUniformity.IsPremetric (sequenceMinDist d) :=
  ⟨fun _ _ ↦ sequenceMinDist_nonneg, sequenceMinDist_self hd.self⟩

/-- `sequenceMinDist` preserves symmetry. -/
theorem sequenceMinDist_symm {d : X → X → ℝ} (hsymm : ∀ a b : X, d a b = d b a) (x y : ℕ → X) :
    sequenceMinDist d x y = sequenceMinDist d y x := by
  classical
  rw [sequenceMinDist_apply, sequenceMinDist_apply]
  have heqv : ∀ t : ℕ, 0 < d (x t) (y t) ↔ 0 < d (y t) (x t) :=
    fun t ↦ by rw [hsymm (x t) (y t)]
  split_ifs with hxy hyx hyx
  · rw [Nat.find_congr' (fun {t} ↦ heqv t)]
  · obtain ⟨t, ht⟩ := hxy
    exact False.elim (hyx ⟨t, (heqv t).mp ht⟩)
  · obtain ⟨t, ht⟩ := hyx
    exact False.elim (hxy ⟨t, (heqv t).mpr ht⟩)
  · rfl

/-- Ultrametric inequality for `sequenceMinDist d` whenever strict positivity propagates:
`0 < d a c → 0 < d a b ∨ 0 < d b c`. -/
theorem sequenceMinDist_ultrametric {d : X → X → ℝ}
    (hpos : ∀ a b c : X, 0 < d a c → 0 < d a b ∨ 0 < d b c) (x y z : ℕ → X) :
    sequenceMinDist d x z ≤ max (sequenceMinDist d x y) (sequenceMinDist d y z) := by
  classical
  rw [sequenceMinDist_apply]
  split_ifs with hxz
  · set t := Nat.find hxz
    rcases hpos (x t) (y t) (z t) (Nat.find_spec hxz) with hxy | hyz
    · exact (inv_two_pow_le_sequenceMinDist_of_pos hxy).trans (le_max_left _ _)
    · exact (inv_two_pow_le_sequenceMinDist_of_pos hyz).trans (le_max_right _ _)
  · exact le_max_of_le_left sequenceMinDist_nonneg

/-- Ultrametric inequality for `sequenceMinDist d` when `d` is nonnegative and zero-transitive
(`d a b = 0 → d b c = 0 → d a c = 0`). -/
theorem sequenceMinDist_ultrametric_of_zero_trans {d : X → X → ℝ} (hnn : ∀ a b : X, 0 ≤ d a b)
    (htrans : ∀ a b c : X, d a b = 0 → d b c = 0 → d a c = 0) (x y z : ℕ → X) :
    sequenceMinDist d x z ≤ max (sequenceMinDist d x y) (sequenceMinDist d y z) := by
  refine sequenceMinDist_ultrametric (fun a b c hac ↦ ?_) x y z
  by_contra hnot
  rw [not_or, not_lt, not_lt] at hnot
  exact hac.ne' (htrans a b c (le_antisymm hnot.1 (hnn a b)) (le_antisymm hnot.2 (hnn b c)))

/-- Triangle inequality for `sequenceMinDist d` when `d` is nonnegative and zero-transitive. -/
theorem sequenceMinDist_triangle_of_zero_trans {d : X → X → ℝ} (hnn : ∀ a b : X, 0 ≤ d a b)
    (htrans : ∀ a b c : X, d a b = 0 → d b c = 0 → d a c = 0) (x y z : ℕ → X) :
    sequenceMinDist d x z ≤ sequenceMinDist d x y + sequenceMinDist d y z :=
  (sequenceMinDist_ultrametric_of_zero_trans hnn htrans x y z).trans
    (max_le (le_add_of_nonneg_right sequenceMinDist_nonneg)
      (le_add_of_nonneg_left sequenceMinDist_nonneg))

/-- `sequenceMinDist` preserves `QuasiUniformity.IsQuasiPseudometric`. -/
theorem isQuasiPseudometric_sequenceMinDist {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) :
    QuasiUniformity.IsQuasiPseudometric (sequenceMinDist d) := by
  refine ⟨isPremetric_sequenceMinDist hd.isPremetric, fun x y z ↦ ?_⟩
  refine (sequenceMinDist_ultrametric (fun a b c hac ↦ ?_) x y z).trans
    (max_le (le_add_of_nonneg_right sequenceMinDist_nonneg)
      (le_add_of_nonneg_left sequenceMinDist_nonneg))
  by_contra hnot
  rw [not_or, not_lt, not_lt] at hnot
  linarith [hd.triangle a b c]

/-- A symmetric premetric that is zero-transitive yields a pseudometric `sequenceMinDist d`. -/
theorem isPseudometric_sequenceMinDist_of_zero_trans {d : X → X → ℝ}
    (hd : QuasiUniformity.IsPremetric d) (hsymm : ∀ a b : X, d a b = d b a)
    (htrans : ∀ a b c : X, d a b = 0 → d b c = 0 → d a c = 0) :
    QuasiUniformity.IsPseudometric (sequenceMinDist d) :=
  ⟨⟨isPremetric_sequenceMinDist hd, sequenceMinDist_triangle_of_zero_trans hd.nonneg htrans⟩,
    sequenceMinDist_symm hsymm⟩

/-- `sequenceMinDist` preserves `QuasiUniformity.IsPseudometric`. -/
theorem isPseudometric_sequenceMinDist {d : X → X → ℝ}
    (hd : QuasiUniformity.IsPseudometric d) :
    QuasiUniformity.IsPseudometric (sequenceMinDist d) :=
  ⟨isQuasiPseudometric_sequenceMinDist hd.isQuasiPseudometric, sequenceMinDist_symm hd.symm⟩

/-- `sequenceMinDist` preserves `QuasiUniformity.IsMetricDist`. -/
theorem isMetricDist_sequenceMinDist {d : X → X → ℝ}
    (hd : QuasiUniformity.IsMetricDist d) :
    QuasiUniformity.IsMetricDist (sequenceMinDist d) := by
  refine ⟨isPseudometric_sequenceMinDist hd.isPseudometric, fun x y hxy ↦ ?_⟩
  ext t
  have hle : d (x t) (y t) ≤ 0 := sequenceMinDist_eq_zero_iff.mp hxy t
  have hnn := hd.isPseudometric.isQuasiPseudometric.isPremetric.nonneg (x t) (y t)
  exact hd.eq_of_eq_zero (le_antisymm hle hnn)

end SequenceMinDist

/-! ### Comparison with the Countable Product Topology -/

section ProductTopology

variable {X : Type*}

private def zeroReach (d : X → X → ℝ) (z : X) : Set X :=
  {w : X | Relation.ReflTransGen (fun a b ↦ d a b = 0) z w}

private lemma mem_zeroReach_self (d : X → X → ℝ) (z : X) : z ∈ zeroReach d z :=
  Relation.ReflTransGen.refl

private lemma isOpen_zeroReach {d : X → X → ℝ}
    (hd01 : ∀ a b : X, d a b = 0 ∨ d a b = 1) (z : X) :
    @IsOpen X (weakMetricTopology d) (zeroReach d z) := by
  refine isOpen_weakMetricTopology_iff.mpr fun w hw ↦ ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
  have hlt : d w v < 1 := QuasiUniformity.mem_forwardOpenBall.mp hv
  exact Relation.ReflTransGen.tail hw ((hd01 w v).resolve_right fun h1 ↦ by linarith)

private lemma update_mem_of_zero_step {d : X → X → ℝ} (hd0 : ∀ a : X, d a a = 0)
    {U : Set (ℕ → X)} (hU : @IsOpen (ℕ → X) (weakMetricTopology (sequenceMinDist d)) U)
    {z : ℕ → X} (hz : z ∈ U) {t₀ : ℕ} {b : X} (hb : d (z t₀) b = 0) :
    Function.update z t₀ b ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isOpen_weakMetricTopology_iff.mp hU) z hz
  refine hsub (QuasiUniformity.mem_forwardOpenBall.mpr ?_)
  have h0 : sequenceMinDist d z (Function.update z t₀ b) = 0 := by
    refine sequenceMinDist_eq_zero_of_forall_le fun t ↦ ?_
    by_cases ht : t = t₀
    · subst ht
      simpa [Function.update_self] using hb.le
    · rw [Function.update_of_ne ht, hd0 (z t)]
  rwa [h0]

private lemma update_mem_of_zeroReach {d : X → X → ℝ} (hd0 : ∀ a : X, d a a = 0)
    {U : Set (ℕ → X)} (hU : @IsOpen (ℕ → X) (weakMetricTopology (sequenceMinDist d)) U)
    {z : ℕ → X} (hz : z ∈ U) {t₀ : ℕ} {v : X} (hv : v ∈ zeroReach d (z t₀)) :
    Function.update z t₀ v ∈ U := by
  change Relation.ReflTransGen (fun a b ↦ d a b = 0) (z t₀) v at hv
  induction hv with
  | refl => simpa [Function.update_eq_self] using hz
  | @tail b c _ hbc ih =>
    have hstep := update_mem_of_zero_step hd0 hU ih (t₀ := t₀) (b := c)
      (by simpa [Function.update_self] using hbc)
    simpa [Function.update_idem] using hstep

private lemma exists_inv_two_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (2 : ℝ) ^ (-(N : ℤ)) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  rw [zpow_neg, zpow_natCast, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N))

/-- The product topology of `weakMetricTopology d` on `ℕ → X` is always at least as coarse as
`weakMetricTopology (sequenceMinDist d)`, without any assumptions on `d`. -/
theorem weakMetricTopology_sequenceMinDist_le_pi (d : X → X → ℝ) :
    weakMetricTopology (sequenceMinDist d) ≤
      @Pi.topologicalSpace ℕ (fun _ ↦ X) (fun _ ↦ weakMetricTopology d) := by
  intro U hU
  refine isOpen_weakMetricTopology_iff.mpr fun x hx ↦ ?_
  obtain ⟨I, u, hu, hpi⟩ :=
    (@isOpen_pi_iff ℕ (fun _ ↦ X) (fun _ ↦ weakMetricTopology d) U).mp hU x hx
  let K : ℕ := I.sup id
  refine ⟨(2 : ℝ) ^ (-(K : ℤ)), zpow_pos (by norm_num) _, fun y hy ↦ hpi ?_⟩
  have hle : ∀ t ≤ K, d (x t) (y t) ≤ 0 :=
    sequenceMinDist_lt_inv_two_pow_iff.mp (QuasiUniformity.mem_forwardOpenBall.mp hy)
  intro t htI
  obtain ⟨r, hr, hrsub⟩ := (isOpen_weakMetricTopology_iff.mp (hu t htI).1) (x t) (hu t htI).2
  exact hrsub (QuasiUniformity.mem_forwardOpenBall.mpr
    ((hle t (Finset.le_sup (f := id) htI)).trans_lt hr))

/-- Every `weakMetricTopology (sequenceMinDist d)`-open set is open in the product topology of
`weakMetricTopology d` whenever `d` is `{0, 1}`-valued and vanishes on the diagonal. -/
theorem pi_le_weakMetricTopology_sequenceMinDist {d : X → X → ℝ}
    (hd0 : ∀ a : X, d a a = 0) (hd01 : ∀ a b : X, d a b = 0 ∨ d a b = 1) :
    @Pi.topologicalSpace ℕ (fun _ ↦ X) (fun _ ↦ weakMetricTopology d) ≤
      weakMetricTopology (sequenceMinDist d) := by
  intro U hU
  rw [@isOpen_pi_iff ℕ (fun _ ↦ X) (fun _ ↦ weakMetricTopology d)]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := (isOpen_weakMetricTopology_iff.mp hU) x hx
  obtain ⟨N, hN⟩ := exists_inv_two_pow_lt hε
  refine ⟨Finset.range (N + 1), fun t ↦ zeroReach d (x t),
    fun t _ ↦ ⟨isOpen_zeroReach hd01 (x t), mem_zeroReach_self d (x t)⟩, fun y hy ↦ ?_⟩
  -- Step 1: Blend prefixes of `y` with the tail of `x` on coordinates `k ≤ t ≤ N`.
  let blend : ℕ → ℕ → X := fun k t ↦ if k ≤ t ∧ t ≤ N then x t else y t
  have h0 : blend 0 ∈ U := by
    refine hball (QuasiUniformity.mem_forwardOpenBall.mpr (lt_trans ?_ hN))
    refine sequenceMinDist_lt_inv_two_pow_iff.mpr fun t ht ↦ ?_
    have hbt : blend 0 t = x t := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨Nat.zero_le t, ht⟩)
    rw [hbt, hd0 (x t)]
  -- Step 2: Advance one coordinate at a time along finite zero-steps into `U`.
  have hstep : ∀ k ≤ N + 1, blend k ∈ U := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hkN : k ≤ N := Nat.le_of_lt_succ hk
      have hupd : blend (k + 1) = Function.update (blend k) k (y k) := by
        ext t
        by_cases htk : t = k
        · subst htk
          simp [blend, Function.update_self]
        · rw [Function.update_of_ne htk]
          dsimp [blend]
          split_ifs <;> first | rfl | omega
      have hbk : blend k k = x k := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨le_rfl, hkN⟩)
      have hreach : y k ∈ zeroReach d (blend k k) :=
        hbk ▸ hy k (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)))
      rw [hupd]
      exact update_mem_of_zeroReach hd0 hU (ih (Nat.le_succ_of_le hkN)) hreach
  have hN1 : blend (N + 1) = y := by
    ext t
    exact ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦ by omega
  simpa [hN1] using hstep (N + 1) le_rfl

/-- For any `{0, 1}`-valued function `d : X → X → ℝ` vanishing on the diagonal (with no symmetry
or triangle inequality assumed), `weakMetricTopology (sequenceMinDist d)` coincides with the
countable product topology of `weakMetricTopology d`. -/
theorem weakMetricTopology_sequenceMinDist_eq_pi {d : X → X → ℝ}
    (hd0 : ∀ a : X, d a a = 0) (hd01 : ∀ a b : X, d a b = 0 ∨ d a b = 1) :
    weakMetricTopology (sequenceMinDist d) =
      @Pi.topologicalSpace ℕ (fun _ ↦ X) (fun _ ↦ weakMetricTopology d) :=
  le_antisymm (weakMetricTopology_sequenceMinDist_le_pi d)
    (pi_le_weakMetricTopology_sequenceMinDist hd0 hd01)

end ProductTopology

/-! ### Non-Vacuity and Sharpness Witnesses -/

section NonVacuity

private def boolDiscreteDist (a b : Bool) : ℝ := if a = b then 0 else 1

private lemma boolDiscreteDist_isMetricDist : QuasiUniformity.IsMetricDist boolDiscreteDist := by
  refine ⟨⟨⟨⟨fun a b ↦ by dsimp [boolDiscreteDist]; split_ifs <;> norm_num,
    fun a ↦ by simp [boolDiscreteDist]⟩, fun a b c ↦ ?_⟩, fun a b ↦ ?_⟩, fun a b h ↦ ?_⟩
  · dsimp [boolDiscreteDist]
    by_cases hab : a = b <;> by_cases hbc : b = c <;> split_ifs <;> simp_all
  · dsimp [boolDiscreteDist]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  · dsimp [boolDiscreteDist] at h
    split_ifs at h with hab <;> [exact hab; norm_num at h]

/-- On `ℕ → Bool`, `sequenceMinDist` induced by the discrete `{0, 1}` metric is a genuine
metric distance function (`QuasiUniformity.IsMetricDist`). -/
theorem isMetricDist_sequenceMinDist_bool :
    QuasiUniformity.IsMetricDist (sequenceMinDist fun a b : Bool ↦ if a = b then 0 else 1) :=
  isMetricDist_sequenceMinDist boolDiscreteDist_isMetricDist

/-- On `ℕ → Bool`, `weakMetricTopology (sequenceMinDist ...)` for the discrete `{0, 1}` metric
coincides with the product topology of `weakMetricTopology`. -/
theorem weakMetricTopology_sequenceMinDist_bool_eq_pi :
    weakMetricTopology (sequenceMinDist fun a b : Bool ↦ if a = b then 0 else 1) =
      @Pi.topologicalSpace ℕ (fun _ ↦ Bool)
        (fun _ ↦ weakMetricTopology fun a b : Bool ↦ if a = b then 0 else 1) :=
  weakMetricTopology_sequenceMinDist_eq_pi (fun a ↦ by simp) fun a b ↦ by
    by_cases h : a = b <;> simp [h]

/-- Sharpness witness: on `Fin 3`, there exists a `{0, 1}`-valued premetric `d` whose
`sequenceMinDist d` induces the product topology yet violates the triangle inequality. -/
theorem exists_zero_one_not_triangle_sequenceMinDist_fin3 :
    ∃ d : Fin 3 → Fin 3 → ℝ, (∀ a, d a a = 0) ∧ (∀ a b, d a b = 0 ∨ d a b = 1) ∧
      weakMetricTopology (sequenceMinDist d) =
        @Pi.topologicalSpace ℕ (fun _ ↦ Fin 3) (fun _ ↦ weakMetricTopology d) ∧
      ∃ x y z : ℕ → Fin 3,
        sequenceMinDist d x y + sequenceMinDist d y z < sequenceMinDist d x z := by
  let d : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = 0 ∧ b = 2 then 1 else 0
  have hd0 : ∀ a, d a a = 0 := fun a ↦ by
    dsimp [d]
    split_ifs with h
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) (h.1.symm.trans h.2))
    · rfl
  have hd01 : ∀ a b, d a b = 0 ∨ d a b = 1 := fun a b ↦ by
    dsimp [d]
    split_ifs <;> simp
  refine ⟨d, hd0, hd01, weakMetricTopology_sequenceMinDist_eq_pi hd0 hd01,
    fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, ?_⟩
  have hxy : sequenceMinDist d (fun _ ↦ 0) (fun _ ↦ 1) = 0 :=
    sequenceMinDist_eq_zero_of_forall_le fun _ ↦ by simp [d]
  have hyz : sequenceMinDist d (fun _ ↦ 1) (fun _ ↦ 2) = 0 :=
    sequenceMinDist_eq_zero_of_forall_le fun _ ↦ by simp [d]
  have hxz : (1 : ℝ) ≤ sequenceMinDist d (fun _ ↦ 0) (fun _ ↦ 2) := by
    simpa using inv_two_pow_le_sequenceMinDist_of_pos (d := d) (x := fun _ ↦ 0) (y := fun _ ↦ 2)
      (t := 0) (by simp [d])
  linarith

end NonVacuity

end Metric
