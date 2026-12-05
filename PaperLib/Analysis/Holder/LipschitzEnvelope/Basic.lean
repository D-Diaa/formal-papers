/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Positivity

/-!
# Uniform Norms, Lipschitz Seminorms, and Pasch–Hausdorff Envelopes

General metric-space and real-line infrastructure for best uniform $L_\infty$-approximation by
Lipschitz functions:

1. **Uniform norms and Lipschitz seminorms (`namespace PaperLib.Metric`)**:
   `PaperLib.Metric.uniformNormOn`, `PaperLib.Metric.uniformNorm`,
   `PaperLib.Metric.lipQuotientSetOn`, `PaperLib.Metric.lipSeminormOn`, and
   `PaperLib.Metric.lipSeminorm` on any `PseudoMetricSpace`, bridged to
   `LipschitzOnWith`/`LipschitzWith`, with pointwise lattice closure.
2. **Rockafellar's Pasch–Hausdorff envelopes (`namespace PaperLib.Metric`)**: lower, upper, and
   average $L$-Lipschitz envelopes (`PaperLib.Metric.paschHausdorffLowerOn`,
   `PaperLib.Metric.paschHausdorffUpperOn`, `PaperLib.Metric.paschHausdorffAvgOn`, plus global
   versions), $L$-Lipschitz regularity, extremality, and best uniform $L_\infty$-approximation with
   exact half-gap formula.
3. **Monotone real functions and Ubhaya transformed envelopes (`namespace PaperLib.Real`)**: for
   any `S : Set ℝ` and `MonotoneOn f S`, `PaperLib.Real.ubhayaTransformedLower`,
   `PaperLib.Real.ubhayaTransformedUpper`, and `PaperLib.Real.ubhayaTransformedAvg`, identity with
   the Pasch–Hausdorff envelopes, monotonicity preservation, and the sharp pairwise supremum formula
   for the envelope gap.

## Main declarations

* `PaperLib.Metric.uniformNormOn`, `PaperLib.Metric.uniformNorm`,
  `PaperLib.Metric.lipQuotientSetOn`, `PaperLib.Metric.lipSeminormOn`,
  `PaperLib.Metric.lipSeminorm`, `PaperLib.Metric.uniformNormOn_le_iff`,
  `PaperLib.Metric.uniformNormOn_triangle`, `PaperLib.Metric.abs_uniformNormOn_sub_le`,
  `PaperLib.Metric.lipSeminormOn_le_iff_real`,
  `PaperLib.Metric.lipschitzOnWith_iff_lipSeminormOn_le`,
  `PaperLib.Metric.lipschitzWith_iff_lipSeminorm_le`, `PaperLib.LipschitzOnWith.inf`,
  `PaperLib.LipschitzOnWith.sup`, `PaperLib.Metric.lipSeminormOn_inf_le`,
  `PaperLib.Metric.lipSeminormOn_sup_le`, `PaperLib.Metric.lipSeminorm_inf_le`,
  `PaperLib.Metric.lipSeminorm_sup_le`.
* `PaperLib.Metric.paschHausdorffLowerOn`, `PaperLib.Metric.paschHausdorffUpperOn`,
  `PaperLib.Metric.paschHausdorffAvgOn`, `PaperLib.Metric.paschHausdorffLower`,
  `PaperLib.Metric.paschHausdorffUpper`, `PaperLib.Metric.paschHausdorffAvg`,
  `PaperLib.Metric.lipschitzWith_paschHausdorffLowerOn`,
  `PaperLib.Metric.lipschitzWith_paschHausdorffUpperOn`,
  `PaperLib.Metric.lipschitzWith_paschHausdorffAvgOn`,
  `PaperLib.Metric.le_paschHausdorffLowerOn_of_lipschitzOnWith`,
  `PaperLib.Metric.paschHausdorffUpperOn_le_of_lipschitzOnWith`,
  `PaperLib.Metric.uniformNormOn_paschHausdorffAvgOn_sub_le`,
  `PaperLib.Metric.uniformNormOn_paschHausdorffAvgOn_sub_eq`,
  `PaperLib.Metric.uniformNorm_paschHausdorffAvg_sub_le`,
  `PaperLib.Metric.uniformNorm_paschHausdorffAvg_sub_eq`.
* `PaperLib.Real.ubhayaTransformedLower`, `PaperLib.Real.ubhayaTransformedUpper`,
  `PaperLib.Real.ubhayaTransformedAvg`,
  `PaperLib.Real.paschHausdorffLowerOn_eq_ubhayaTransformedLower_add`,
  `PaperLib.Real.paschHausdorffUpperOn_eq_ubhayaTransformedUpper_add`,
  `PaperLib.Real.paschHausdorffAvgOn_eq_ubhayaTransformedAvg_add`,
  `PaperLib.Real.monotoneOn_paschHausdorffLowerOn`,
  `PaperLib.Real.monotoneOn_paschHausdorffUpperOn`,
  `PaperLib.Real.monotoneOn_paschHausdorffAvgOn`,
  `PaperLib.Real.uniformNormOn_paschHausdorffUpperOn_sub_lowerOn_eq_transformed`,
  `PaperLib.Real.uniformNormOn_paschHausdorffUpperOn_sub_lowerOn_eq_sSup`.

## References

* E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. (1934),
  doi:10.1090/s0002-9904-1934-05978-0.
* V. A. Ubhaya, *Isotone optimization, I*, J. Approx. Theory **12** (1974), no. 2, 146–159,
  doi:10.1016/0021-9045(74)90044-6.
* J.-B. Hiriart-Urruty, *Extension of Lipschitz functions*, J. Math. Anal. Appl. (1980),
  doi:10.1016/0022-247x(80)90246-2.
* N. Weaver, *Lipschitz Algebras*, World Scientific, 1999, doi:10.1142/4100.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  doi:10.1007/978-1-4613-0131-8.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer, 2019,
  doi:10.1007/978-3-030-16489-8.
-/

public section

open Set
open scoped NNReal

namespace PaperLib

/-! ### Pointwise lattice closure for `LipschitzOnWith` -/

section LatticeLipschitz
variable {α : Type*} [PseudoEMetricSpace α]

/-- Pointwise infimum of two `LipschitzOnWith` real-valued functions is Lipschitz with constant
`max Kf Kg`. -/
protected theorem LipschitzOnWith.inf {Kf Kg : ℝ≥0} {f g : α → ℝ} {s : Set α}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (max Kf Kg) (fun x ↦ f x ⊓ g x) s :=
  lipschitzOnWith_iff_restrict.mpr
    ((lipschitzOnWith_iff_restrict.mp hf).min (lipschitzOnWith_iff_restrict.mp hg))

/-- Pointwise supremum of two `LipschitzOnWith` real-valued functions is Lipschitz with constant
`max Kf Kg`. -/
protected theorem LipschitzOnWith.sup {Kf Kg : ℝ≥0} {f g : α → ℝ} {s : Set α}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (max Kf Kg) (fun x ↦ f x ⊔ g x) s :=
  lipschitzOnWith_iff_restrict.mpr
    ((lipschitzOnWith_iff_restrict.mp hf).max (lipschitzOnWith_iff_restrict.mp hg))

end LatticeLipschitz

namespace Metric

/-! ### Uniform norm on a subset and globally -/

section UniformNorm
variable {α : Type*}

/-- The uniform ($L_\infty$) norm of a real-valued function `f` restricted to a subset `S`. -/
noncomputable def uniformNormOn (S : Set α) (f : α → ℝ) : ℝ := sSup ((fun x ↦ |f x|) '' S)

/-- The global uniform ($L_\infty$) norm of a real-valued function `f`. -/
noncomputable def uniformNorm (f : α → ℝ) : ℝ := uniformNormOn Set.univ f

theorem uniformNormOn_def (S : Set α) (f : α → ℝ) :
    uniformNormOn S f = sSup ((fun x ↦ |f x|) '' S) := by rfl

theorem uniformNorm_def (f : α → ℝ) : uniformNorm f = uniformNormOn Set.univ f := by rfl

@[simp, grind =]
theorem uniformNormOn_univ (f : α → ℝ) : uniformNormOn Set.univ f = uniformNorm f := by rfl

/-- Boundedness above of `|f x|` on `S` from an interval bound `a ≤ f x ≤ b`. -/
theorem bddAbove_abs_image_of_mem_Icc {S : Set α} {f : α → ℝ} {a b : ℝ}
    (h : ∀ x ∈ S, f x ∈ Set.Icc a b) : BddAbove ((fun x ↦ |f x|) '' S) :=
  ⟨max |a| |b|, by
    rintro _ ⟨x, hx, rfl⟩
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, (h x hx).1],
      by linarith [le_abs_self b, le_max_right |a| |b|, (h x hx).2]⟩⟩

/-- Boundedness above of `|f x - g x|` on `S` from boundedness above of `|f|` and `|g|`. -/
theorem bddAbove_abs_sub_of_bdd {S : Set α} {f g : α → ℝ}
    (hf : BddAbove ((fun x ↦ |f x|) '' S)) (hg : BddAbove ((fun x ↦ |g x|) '' S)) :
    BddAbove ((fun x ↦ |f x - g x|) '' S) := by
  rcases hf with ⟨Mf, hMf⟩; rcases hg with ⟨Mg, hMg⟩
  exact ⟨Mf + Mg, by
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_sub (f x) (g x)).trans (add_le_add (hMf ⟨x, hx, rfl⟩) (hMg ⟨x, hx, rfl⟩))⟩

theorem uniformNormOn_nonneg (S : Set α) (f : α → ℝ) : 0 ≤ uniformNormOn S f :=
  Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ abs_nonneg (f x)

theorem uniformNorm_nonneg (f : α → ℝ) : 0 ≤ uniformNorm f := uniformNormOn_nonneg Set.univ f

theorem abs_le_uniformNormOn {S : Set α} {f : α → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' S)) {x : α} (hx : x ∈ S) : |f x| ≤ uniformNormOn S f :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Characterization of `uniformNormOn S f ≤ c` when `S` is nonempty and `|f|` is bounded above. -/
theorem uniformNormOn_le_iff {S : Set α} {f : α → ℝ} {c : ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove ((fun x ↦ |f x|) '' S)) :
    uniformNormOn S f ≤ c ↔ ∀ x ∈ S, |f x| ≤ c := by
  rw [uniformNormOn_def, csSup_le_iff hbdd (hS.image _)]
  exact ⟨fun h x hx ↦ h |f x| ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hr⟩ ↦ hr ▸ h x hx⟩

theorem uniformNormOn_sub_comm (S : Set α) (f g : α → ℝ) :
    uniformNormOn S (fun x ↦ f x - g x) = uniformNormOn S (fun x ↦ g x - f x) := by
  simp only [uniformNormOn_def, abs_sub_comm]

/-- Triangle inequality for `uniformNormOn`. -/
theorem uniformNormOn_triangle {S : Set α} {f g h : α → ℝ} (hS : S.Nonempty)
    (hfg : BddAbove ((fun x ↦ |f x - g x|) '' S))
    (hgh : BddAbove ((fun x ↦ |g x - h x|) '' S)) :
    uniformNormOn S (fun x ↦ f x - h x) ≤
      uniformNormOn S (fun x ↦ f x - g x) + uniformNormOn S (fun x ↦ g x - h x) := by
  have hpt : ∀ x ∈ S, |f x - h x| ≤
      uniformNormOn S (fun y ↦ f y - g y) + uniformNormOn S (fun y ↦ g y - h y) := fun x hx ↦
    (abs_sub_le (f x) (g x) (h x)).trans
      (add_le_add (abs_le_uniformNormOn hfg hx) (abs_le_uniformNormOn hgh hx))
  have hfh : BddAbove ((fun x ↦ |f x - h x|) '' S) :=
    ⟨uniformNormOn S (fun y ↦ f y - g y) + uniformNormOn S (fun y ↦ g y - h y),
      by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx⟩
  exact (uniformNormOn_le_iff hS hfh).mpr hpt

/-- Reverse triangle inequality for `uniformNormOn`: `|‖f‖_S - ‖g‖_S| ≤ ‖f - g‖_S`. -/
theorem abs_uniformNormOn_sub_le {S : Set α} {f g : α → ℝ} (hS : S.Nonempty)
    (hf : BddAbove ((fun x ↦ |f x|) '' S)) (hg : BddAbove ((fun x ↦ |g x|) '' S)) :
    |uniformNormOn S f - uniformNormOn S g| ≤ uniformNormOn S (fun x ↦ f x - g x) := by
  have hfg := bddAbove_abs_sub_of_bdd hf hg
  have h1 : uniformNormOn S f ≤ uniformNormOn S g + uniformNormOn S (fun x ↦ f x - g x) :=
    (uniformNormOn_le_iff hS hf).mpr fun x hx ↦ by
      calc |f x| = |g x + (f x - g x)| := by ring_nf
        _ ≤ |g x| + |f x - g x| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_le_uniformNormOn hg hx) (abs_le_uniformNormOn hfg hx)
  have h2 : uniformNormOn S g ≤ uniformNormOn S f + uniformNormOn S (fun x ↦ f x - g x) :=
    (uniformNormOn_le_iff hS hg).mpr fun x hx ↦ by
      calc |g x| = |f x - (f x - g x)| := by ring_nf
        _ ≤ |f x| + |f x - g x| := abs_sub _ _
        _ ≤ _ := add_le_add (abs_le_uniformNormOn hf hx) (abs_le_uniformNormOn hfg hx)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem uniformNormOn_add_const_sub_add_const (S : Set α) (f g h : α → ℝ) :
    uniformNormOn S (fun x ↦ (f x + h x) - (g x + h x)) = uniformNormOn S (fun x ↦ f x - g x) := by
  simp only [add_sub_add_right_eq_sub]

@[simp]
theorem uniformNormOn_neg (S : Set α) (f : α → ℝ) :
    uniformNormOn S (fun x ↦ -f x) = uniformNormOn S f := by
  simp only [uniformNormOn_def, abs_neg]

/-- Positive homogeneity of `uniformNormOn`: `‖c · f‖_S = |c| · ‖f‖_S` for bounded `f` on `S`. -/
theorem uniformNormOn_smul {S : Set α} (c : ℝ) {f : α → ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove ((fun x ↦ |f x|) '' S)) :
    uniformNormOn S (fun x ↦ c * f x) = |c| * uniformNormOn S f := by
  have hcf : BddAbove ((fun x ↦ |c * f x|) '' S) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨|c| * M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) (abs_nonneg c)
  apply le_antisymm
  · refine (uniformNormOn_le_iff hS hcf).mpr fun x hx ↦ ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_uniformNormOn hbdd hx) (abs_nonneg c)
  · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
    · rw [← hc0, zero_mul]; exact uniformNormOn_nonneg S _
    · rw [← le_div_iff₀' hcpos, uniformNormOn_le_iff hS hbdd]
      intro x hx; rw [le_div_iff₀' hcpos, ← abs_mul]; exact abs_le_uniformNormOn hcf hx

end UniformNorm

/-! ### Lipschitz seminorm and bridge to `LipschitzOnWith` / `LipschitzWith` -/

section LipSeminorm
variable {α : Type*} [PseudoMetricSpace α]

/-- The set of difference quotients `|f x - f y| / dist x y` over distinct-distance pairs in `S`. -/
noncomputable def lipQuotientSetOn (S : Set α) (f : α → ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, dist x y ≠ 0 ∧ r = |f x - f y| / dist x y}

/-- The Lipschitz seminorm of a real-valued function `f` restricted to `S`. -/
noncomputable def lipSeminormOn (S : Set α) (f : α → ℝ) : ℝ :=
  sSup (insert 0 (lipQuotientSetOn S f))

/-- The global Lipschitz seminorm of a real-valued function `f`. -/
noncomputable def lipSeminorm (f : α → ℝ) : ℝ := lipSeminormOn Set.univ f

theorem lipQuotientSetOn_def (S : Set α) (f : α → ℝ) :
    lipQuotientSetOn S f =
      {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, dist x y ≠ 0 ∧ r = |f x - f y| / dist x y} := by rfl

theorem lipSeminormOn_def (S : Set α) (f : α → ℝ) :
    lipSeminormOn S f = sSup (insert 0 (lipQuotientSetOn S f)) := by rfl

theorem lipSeminorm_def (f : α → ℝ) : lipSeminorm f = lipSeminormOn Set.univ f := by rfl

@[simp, grind =]
theorem lipSeminormOn_univ (f : α → ℝ) : lipSeminormOn Set.univ f = lipSeminorm f := by rfl

theorem lipSeminormOn_nonneg (S : Set α) (f : α → ℝ) : 0 ≤ lipSeminormOn S f :=
  Real.sSup_nonneg <| by rintro r (rfl | ⟨_, _, _, _, _, rfl⟩); exacts [le_rfl, by positivity]

theorem lipSeminorm_nonneg (f : α → ℝ) : 0 ≤ lipSeminorm f := lipSeminormOn_nonneg Set.univ f

/-- Real-parameter characterization of `lipSeminormOn S f ≤ L` for `0 ≤ L` when `f` has bounded
difference quotients and respects zero-distance pairs in `S`. -/
theorem lipSeminormOn_le_iff_real {S : Set α} {f : α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hbdd : BddAbove (lipQuotientSetOn S f))
    (hzero : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0 → f x = f y) :
    lipSeminormOn S f ≤ L ↔ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y := by
  rw [lipSeminormOn_def, csSup_le_iff (hbdd.insert 0) (Set.insert_nonempty 0 _)]
  constructor
  · intro h x hx y hy
    by_cases hd : dist x y = 0
    · rw [hzero x hx y hy hd, sub_self, abs_zero, hd, mul_zero]
    · exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mp
        (h _ (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hd, rfl⟩))
  · rintro h r (rfl | ⟨x, hx, y, hy, hd, rfl⟩)
    · exact hL
    · exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mpr (h x hx y hy)

theorem lipSeminormOn_le_of_abs_sub_le {S : Set α} {f : α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y) : lipSeminormOn S f ≤ L := by
  have hbdd : BddAbove (lipQuotientSetOn S f) :=
    ⟨L, by rintro _ ⟨x, hx, y, hy, hd, rfl⟩
           exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mpr (h x hx y hy)⟩
  have hzero : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0 → f x = f y := fun x hx y hy hd ↦ by
    have hle := h x hx y hy; rw [hd, mul_zero] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  exact (lipSeminormOn_le_iff_real hL hbdd hzero).mpr h

/-- Bridge between Mathlib's `LipschitzOnWith` and `PaperLib.Metric.lipSeminormOn`. -/
theorem lipschitzOnWith_iff_lipSeminormOn_le {S : Set α} {f : α → ℝ} {K : ℝ≥0} :
    LipschitzOnWith K f S ↔
      BddAbove (lipQuotientSetOn S f) ∧
        (∀ x ∈ S, ∀ y ∈ S, dist x y = 0 → f x = f y) ∧ lipSeminormOn S f ≤ K := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  constructor
  · intro h
    have h' : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ (K : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using h
    have hbdd : BddAbove (lipQuotientSetOn S f) :=
      ⟨K, by rintro _ ⟨x, hx, y, hy, hd, rfl⟩
             exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mpr (h' x hx y hy)⟩
    have hzero : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0 → f x = f y := fun x hx y hy hd ↦ by
      have hle := h' x hx y hy; rw [hd, mul_zero] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    exact ⟨hbdd, hzero, (lipSeminormOn_le_iff_real K.coe_nonneg hbdd hzero).mpr h'⟩
  · rintro ⟨hbdd, hzero, hle⟩ x hx y hy
    rw [Real.dist_eq]
    exact (lipSeminormOn_le_iff_real K.coe_nonneg hbdd hzero).mp hle x hx y hy

/-- Bridge between Mathlib's `LipschitzWith` and `PaperLib.Metric.lipSeminorm`. -/
theorem lipschitzWith_iff_lipSeminorm_le {f : α → ℝ} {K : ℝ≥0} :
    LipschitzWith K f ↔
      BddAbove (lipQuotientSetOn Set.univ f) ∧
        (∀ x y : α, dist x y = 0 → f x = f y) ∧ lipSeminorm f ≤ K := by
  rw [← lipschitzOnWith_univ, lipschitzOnWith_iff_lipSeminormOn_le, lipSeminormOn_univ]
  simp only [Set.mem_univ, forall_const]

theorem lipSeminormOn_le_of_lipschitzOnWith {S : Set α} {f : α → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f S) : lipSeminormOn S f ≤ K :=
  (lipschitzOnWith_iff_lipSeminormOn_le.mp hf).2.2

theorem lipSeminorm_le_of_lipschitzWith {f : α → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : lipSeminorm f ≤ K :=
  (lipschitzWith_iff_lipSeminorm_le.mp hf).2.2

private theorem abs_sub_le_lipSeminormOn_mul_dist {S : Set α} {f : α → ℝ}
    (hf : BddAbove (lipQuotientSetOn S f)) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hd : dist x y ≠ 0) : |f x - f y| ≤ lipSeminormOn S f * dist x y :=
  (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mp
    (le_csSup (hf.insert 0) (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hd, rfl⟩))

/-- Lattice bound for `lipSeminormOn` under pointwise infimum. -/
theorem lipSeminormOn_inf_le {S : Set α} {f g : α → ℝ}
    (hf : BddAbove (lipQuotientSetOn S f)) (hg : BddAbove (lipQuotientSetOn S g)) :
    lipSeminormOn S (fun x ↦ f x ⊓ g x) ≤ max (lipSeminormOn S f) (lipSeminormOn S g) := by
  rw [lipSeminormOn_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, hx, y, hy, hd, rfl⟩)
  · exact le_trans (lipSeminormOn_nonneg S f) (le_max_left _ _)
  · refine (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mpr ?_
    exact (abs_min_sub_min_le_max (f x) (g x) (f y) (g y)).trans <| max_le
      ((abs_sub_le_lipSeminormOn_mul_dist hf hx hy hd).trans
        (mul_le_mul_of_nonneg_right
          (le_max_left (lipSeminormOn S f) (lipSeminormOn S g)) dist_nonneg))
      ((abs_sub_le_lipSeminormOn_mul_dist hg hx hy hd).trans
        (mul_le_mul_of_nonneg_right
          (le_max_right (lipSeminormOn S f) (lipSeminormOn S g)) dist_nonneg))

/-- Lattice bound for `lipSeminormOn` under pointwise supremum. -/
theorem lipSeminormOn_sup_le {S : Set α} {f g : α → ℝ}
    (hf : BddAbove (lipQuotientSetOn S f)) (hg : BddAbove (lipQuotientSetOn S g)) :
    lipSeminormOn S (fun x ↦ f x ⊔ g x) ≤ max (lipSeminormOn S f) (lipSeminormOn S g) := by
  rw [lipSeminormOn_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, hx, y, hy, hd, rfl⟩)
  · exact le_trans (lipSeminormOn_nonneg S f) (le_max_left _ _)
  · refine (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mpr ?_
    exact (abs_max_sub_max_le_max (f x) (g x) (f y) (g y)).trans <| max_le
      ((abs_sub_le_lipSeminormOn_mul_dist hf hx hy hd).trans
        (mul_le_mul_of_nonneg_right
          (le_max_left (lipSeminormOn S f) (lipSeminormOn S g)) dist_nonneg))
      ((abs_sub_le_lipSeminormOn_mul_dist hg hx hy hd).trans
        (mul_le_mul_of_nonneg_right
          (le_max_right (lipSeminormOn S f) (lipSeminormOn S g)) dist_nonneg))

theorem lipSeminorm_inf_le {f g : α → ℝ}
    (hf : BddAbove (lipQuotientSetOn Set.univ f)) (hg : BddAbove (lipQuotientSetOn Set.univ g)) :
    lipSeminorm (fun x ↦ f x ⊓ g x) ≤ max (lipSeminorm f) (lipSeminorm g) :=
  lipSeminormOn_inf_le hf hg

theorem lipSeminorm_sup_le {f g : α → ℝ}
    (hf : BddAbove (lipQuotientSetOn Set.univ f)) (hg : BddAbove (lipQuotientSetOn Set.univ g)) :
    lipSeminorm (fun x ↦ f x ⊔ g x) ≤ max (lipSeminorm f) (lipSeminorm g) :=
  lipSeminormOn_sup_le hf hg

end LipSeminorm

/-! ### Rockafellar's Pasch–Hausdorff Envelopes -/

section PaschHausdorff
variable {α : Type*} [PseudoMetricSpace α]

/-- Rockafellar's lower Pasch–Hausdorff $L$-Lipschitz envelope of `f` relative to `S`:
`f_{L,S,1}(x) = inf_{y ∈ S} (f(y) + L · dist(x, y))`. -/
noncomputable def paschHausdorffLowerOn (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) : ℝ :=
  sInf ((fun y ↦ f y + L * dist x y) '' S)

/-- Rockafellar's upper Pasch–Hausdorff $L$-Lipschitz envelope of `f` relative to `S`:
`f_{L,S,2}(x) = sup_{y ∈ S} (f(y) - L · dist(x, y))`. -/
noncomputable def paschHausdorffUpperOn (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) : ℝ :=
  sSup ((fun y ↦ f y - L * dist x y) '' S)

/-- The average Pasch–Hausdorff $L$-Lipschitz envelope of `f` relative to `S`:
`f_{L,S}(x) = (f_{L,S,1}(x) + f_{L,S,2}(x)) / 2`. -/
noncomputable def paschHausdorffAvgOn (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) : ℝ :=
  (paschHausdorffLowerOn L S f x + paschHausdorffUpperOn L S f x) / 2

/-- Global lower Pasch–Hausdorff $L$-Lipschitz envelope of `f`. -/
noncomputable def paschHausdorffLower (L : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  paschHausdorffLowerOn L Set.univ f x

/-- Global upper Pasch–Hausdorff $L$-Lipschitz envelope of `f`. -/
noncomputable def paschHausdorffUpper (L : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  paschHausdorffUpperOn L Set.univ f x

/-- Global average Pasch–Hausdorff $L$-Lipschitz envelope of `f`. -/
noncomputable def paschHausdorffAvg (L : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  paschHausdorffAvgOn L Set.univ f x

theorem paschHausdorffLowerOn_def (L : ℝ) (S : Set α) (f : α → ℝ) :
    paschHausdorffLowerOn L S f = fun x ↦ sInf ((fun y ↦ f y + L * dist x y) '' S) := by rfl

theorem paschHausdorffLowerOn_apply (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) :
    paschHausdorffLowerOn L S f x = sInf ((fun y ↦ f y + L * dist x y) '' S) := by rfl

theorem paschHausdorffUpperOn_def (L : ℝ) (S : Set α) (f : α → ℝ) :
    paschHausdorffUpperOn L S f = fun x ↦ sSup ((fun y ↦ f y - L * dist x y) '' S) := by rfl

theorem paschHausdorffUpperOn_apply (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) :
    paschHausdorffUpperOn L S f x = sSup ((fun y ↦ f y - L * dist x y) '' S) := by rfl

theorem paschHausdorffAvgOn_def (L : ℝ) (S : Set α) (f : α → ℝ) :
    paschHausdorffAvgOn L S f =
      fun x ↦ (paschHausdorffLowerOn L S f x + paschHausdorffUpperOn L S f x) / 2 := by rfl

@[grind =]
theorem paschHausdorffAvgOn_apply (L : ℝ) (S : Set α) (f : α → ℝ) (x : α) :
    paschHausdorffAvgOn L S f x =
      (paschHausdorffLowerOn L S f x + paschHausdorffUpperOn L S f x) / 2 := by rfl

theorem paschHausdorffLower_def (L : ℝ) (f : α → ℝ) :
    paschHausdorffLower L f = paschHausdorffLowerOn L Set.univ f := by rfl

theorem paschHausdorffUpper_def (L : ℝ) (f : α → ℝ) :
    paschHausdorffUpper L f = paschHausdorffUpperOn L Set.univ f := by rfl

theorem paschHausdorffAvg_def (L : ℝ) (f : α → ℝ) :
    paschHausdorffAvg L f = paschHausdorffAvgOn L Set.univ f := by rfl

@[simp, grind =]
theorem paschHausdorffLowerOn_univ (L : ℝ) (f : α → ℝ) (x : α) :
    paschHausdorffLowerOn L Set.univ f x = paschHausdorffLower L f x := by rfl

@[simp, grind =]
theorem paschHausdorffUpperOn_univ (L : ℝ) (f : α → ℝ) (x : α) :
    paschHausdorffUpperOn L Set.univ f x = paschHausdorffUpper L f x := by rfl

theorem paschHausdorffAvgOn_univ (L : ℝ) (f : α → ℝ) (x : α) :
    paschHausdorffAvgOn L Set.univ f x = paschHausdorffAvg L f x := by rfl

private theorem bddBelow_paschHausdorffLower_image {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) (x : α) :
    BddBelow ((fun y ↦ f y + L * dist x y) '' S) :=
  ⟨a, by rintro _ ⟨y, hy, rfl⟩; linarith [ha y hy, mul_nonneg hL (dist_nonneg (x := x) (y := y))]⟩

private theorem bddAbove_paschHausdorffUpper_image {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) (x : α) :
    BddAbove ((fun y ↦ f y - L * dist x y) '' S) :=
  ⟨b, by rintro _ ⟨y, hy, rfl⟩; linarith [hb y hy, mul_nonneg hL (dist_nonneg (x := x) (y := y))]⟩

theorem le_paschHausdorffLowerOn {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (x : α) :
    a ≤ paschHausdorffLowerOn L S f x :=
  le_csInf (hS.image _) <| by
    rintro _ ⟨y, hy, rfl⟩; linarith [ha y hy, mul_nonneg hL (dist_nonneg (x := x) (y := y))]

theorem paschHausdorffLowerOn_le_add_mul_dist {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) (x : α) {y : α} (hy : y ∈ S) :
    paschHausdorffLowerOn L S f x ≤ f y + L * dist x y :=
  csInf_le (bddBelow_paschHausdorffLower_image hL ha x) ⟨y, hy, rfl⟩

theorem paschHausdorffLowerOn_le_self {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) {x : α} (hx : x ∈ S) :
    paschHausdorffLowerOn L S f x ≤ f x := by
  simpa only [dist_self, mul_zero, add_zero] using paschHausdorffLowerOn_le_add_mul_dist hL ha x hx

theorem paschHausdorffUpperOn_le {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hb : ∀ y ∈ S, f y ≤ b) (x : α) :
    paschHausdorffUpperOn L S f x ≤ b :=
  csSup_le (hS.image _) <| by
    rintro _ ⟨y, hy, rfl⟩; linarith [hb y hy, mul_nonneg hL (dist_nonneg (x := x) (y := y))]

theorem sub_mul_dist_le_paschHausdorffUpperOn {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) (x : α) {y : α} (hy : y ∈ S) :
    f y - L * dist x y ≤ paschHausdorffUpperOn L S f x :=
  le_csSup (bddAbove_paschHausdorffUpper_image hL hb x) ⟨y, hy, rfl⟩

theorem self_le_paschHausdorffUpperOn {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) {x : α} (hx : x ∈ S) :
    f x ≤ paschHausdorffUpperOn L S f x := by
  simpa only [dist_self, mul_zero, sub_zero] using sub_mul_dist_le_paschHausdorffUpperOn hL hb x hx

theorem paschHausdorffLowerOn_le_upperOn {L a b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) {x : α} (hx : x ∈ S) :
    paschHausdorffLowerOn L S f x ≤ paschHausdorffUpperOn L S f x :=
  (paschHausdorffLowerOn_le_self hL ha hx).trans (self_le_paschHausdorffUpperOn hL hb hx)

theorem paschHausdorffAvgOn_mem_Icc_of_mem_Icc {L a b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hf : ∀ y ∈ S, f y ∈ Set.Icc a b) {x : α} (hx : x ∈ S) :
    paschHausdorffAvgOn L S f x ∈ Set.Icc a b := by
  have h1 := le_paschHausdorffLowerOn hL hS (fun y hy ↦ (hf y hy).1) x
  have h2 := paschHausdorffLowerOn_le_self hL (fun y hy ↦ (hf y hy).1) hx
  have h3 := self_le_paschHausdorffUpperOn hL (fun y hy ↦ (hf y hy).2) hx
  have h4 := paschHausdorffUpperOn_le hL hS (fun y hy ↦ (hf y hy).2) x
  rw [paschHausdorffAvgOn_apply]; exact ⟨by linarith, by linarith⟩

/-- Global $L$-Lipschitz regularity of `paschHausdorffLowerOn L S f`. -/
theorem lipschitzWith_paschHausdorffLowerOn {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) :
    LipschitzWith L.toNNReal (paschHausdorffLowerOn L S f) :=
  _root_.LipschitzWith.of_le_add_mul' L fun x₁ x₂ ↦ by
    rw [← sub_le_iff_le_add, paschHausdorffLowerOn_apply L S f x₂]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [sub_le_iff_le_add]
    calc paschHausdorffLowerOn L S f x₁ ≤ f y + L * dist x₁ y :=
        paschHausdorffLowerOn_le_add_mul_dist hL ha x₁ hy
      _ ≤ f y + L * (dist x₁ x₂ + dist x₂ y) := by gcongr; exact dist_triangle x₁ x₂ y
      _ = f y + L * dist x₂ y + L * dist x₁ x₂ := by ring

/-- Global $L$-Lipschitz regularity of `paschHausdorffUpperOn L S f`. -/
theorem lipschitzWith_paschHausdorffUpperOn {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hb : ∀ y ∈ S, f y ≤ b) :
    LipschitzWith L.toNNReal (paschHausdorffUpperOn L S f) :=
  _root_.LipschitzWith.of_le_add_mul' L fun x₁ x₂ ↦ by
    rw [paschHausdorffUpperOn_apply L S f x₁]
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle := sub_mul_dist_le_paschHausdorffUpperOn hL hb x₂ hy
    have hmul : L * dist x₂ y ≤ L * (dist x₁ x₂ + dist x₁ y) := by
      gcongr; rw [dist_comm x₁ x₂]; exact dist_triangle x₂ x₁ y
    linarith

/-- Global $L$-Lipschitz regularity of `paschHausdorffAvgOn L S f`. -/
theorem lipschitzWith_paschHausdorffAvgOn {L a b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    LipschitzWith L.toNNReal (paschHausdorffAvgOn L S f) :=
  _root_.LipschitzWith.of_le_add_mul' L fun x₁ x₂ ↦ by
    have h1 := (lipschitzWith_paschHausdorffLowerOn hL hS ha).le_add_mul x₁ x₂
    have h2 := (lipschitzWith_paschHausdorffUpperOn hL hS hb).le_add_mul x₁ x₂
    rw [Real.coe_toNNReal L hL] at h1 h2; simp only [paschHausdorffAvgOn_apply]; linarith

theorem lipschitzOnWith_paschHausdorffLowerOn {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) :
    LipschitzOnWith L.toNNReal (paschHausdorffLowerOn L S f) S :=
  (lipschitzWith_paschHausdorffLowerOn hL hS ha).lipschitzOnWith

theorem lipschitzOnWith_paschHausdorffUpperOn {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hb : ∀ y ∈ S, f y ≤ b) :
    LipschitzOnWith L.toNNReal (paschHausdorffUpperOn L S f) S :=
  (lipschitzWith_paschHausdorffUpperOn hL hS hb).lipschitzOnWith

theorem lipschitzOnWith_paschHausdorffAvgOn {L a b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    LipschitzOnWith L.toNNReal (paschHausdorffAvgOn L S f) S :=
  (lipschitzWith_paschHausdorffAvgOn hL hS ha hb).lipschitzOnWith

theorem lipSeminormOn_paschHausdorffLowerOn_le {L a : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) :
    lipSeminormOn S (paschHausdorffLowerOn L S f) ≤ L := by
  simpa only [Real.coe_toNNReal L hL] using
    lipSeminormOn_le_of_lipschitzOnWith (lipschitzOnWith_paschHausdorffLowerOn hL hS ha)

theorem lipSeminormOn_paschHausdorffUpperOn_le {L b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hb : ∀ y ∈ S, f y ≤ b) :
    lipSeminormOn S (paschHausdorffUpperOn L S f) ≤ L := by
  simpa only [Real.coe_toNNReal L hL] using
    lipSeminormOn_le_of_lipschitzOnWith (lipschitzOnWith_paschHausdorffUpperOn hL hS hb)

theorem lipSeminormOn_paschHausdorffAvgOn_le {L a b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    lipSeminormOn S (paschHausdorffAvgOn L S f) ≤ L := by
  simpa only [Real.coe_toNNReal L hL] using
    lipSeminormOn_le_of_lipschitzOnWith (lipschitzOnWith_paschHausdorffAvgOn hL hS ha hb)

/-- Extremality of the lower Pasch–Hausdorff envelope (real-`L` form). -/
theorem le_paschHausdorffLowerOn_of_le {L : ℝ} {S : Set α} {f g : α → ℝ} (hS : S.Nonempty)
    (hg_lip : ∀ x ∈ S, ∀ y ∈ S, g x - g y ≤ L * dist x y)
    (hg_le : ∀ y ∈ S, g y ≤ f y) {x : α} (hx : x ∈ S) : g x ≤ paschHausdorffLowerOn L S f x :=
  le_csInf (hS.image _) <| by rintro _ ⟨y, hy, rfl⟩; linarith [hg_lip x hx y hy, hg_le y hy]

/-- Extremality of the upper Pasch–Hausdorff envelope (real-`L` form). -/
theorem paschHausdorffUpperOn_le_of_le {L : ℝ} {S : Set α} {f g : α → ℝ} (hS : S.Nonempty)
    (hg_lip : ∀ x ∈ S, ∀ y ∈ S, g y - g x ≤ L * dist x y)
    (h_le_g : ∀ y ∈ S, f y ≤ g y) {x : α} (hx : x ∈ S) : paschHausdorffUpperOn L S f x ≤ g x :=
  csSup_le (hS.image _) <| by rintro _ ⟨y, hy, rfl⟩; linarith [hg_lip x hx y hy, h_le_g y hy]

/-- Extremality of the lower Pasch–Hausdorff envelope among `LipschitzOnWith` minorants. -/
theorem le_paschHausdorffLowerOn_of_lipschitzOnWith {L : ℝ} {S : Set α} {f g : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hg_lip : LipschitzOnWith L.toNNReal g S)
    (hg_le : ∀ y ∈ S, g y ≤ f y) {x : α} (hx : x ∈ S) : g x ≤ paschHausdorffLowerOn L S f x :=
  le_paschHausdorffLowerOn_of_le hS (fun u hu v hv ↦ by
    have hle := hg_lip.le_add_mul hu hv; rw [Real.coe_toNNReal L hL] at hle; linarith) hg_le hx

/-- Extremality of the upper Pasch–Hausdorff envelope among `LipschitzOnWith` majorants. -/
theorem paschHausdorffUpperOn_le_of_lipschitzOnWith {L : ℝ} {S : Set α} {f g : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hg_lip : LipschitzOnWith L.toNNReal g S)
    (h_le_g : ∀ y ∈ S, f y ≤ g y) {x : α} (hx : x ∈ S) : paschHausdorffUpperOn L S f x ≤ g x :=
  paschHausdorffUpperOn_le_of_le hS (fun u hu v hv ↦ by
    have hle := hg_lip.le_add_mul hv hu; rw [Real.coe_toNNReal L hL, dist_comm] at hle; linarith)
    h_le_g hx

private theorem bddAbove_paschHausdorff_gap {L a b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    BddAbove ((fun x ↦
      |paschHausdorffUpperOn L S f x - paschHausdorffLowerOn L S f x|) '' S) :=
  bddAbove_abs_sub_of_bdd
    (bddAbove_abs_image_of_mem_Icc fun x hx ↦
      ⟨(ha x hx).trans (self_le_paschHausdorffUpperOn hL hb hx),
        paschHausdorffUpperOn_le hL hS hb x⟩)
    (bddAbove_abs_image_of_mem_Icc fun x hx ↦
      ⟨le_paschHausdorffLowerOn hL hS ha x,
        (paschHausdorffLowerOn_le_self hL ha hx).trans (hb x hx)⟩)

private theorem paschHausdorff_gap_le_two_mul {L a b : ℝ} {S : Set α} {f g : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b)
    (hg_lip : LipschitzOnWith L.toNNReal g S)
    (hg_bdd : BddAbove ((fun x ↦ |g x - f x|) '' S)) :
    uniformNormOn S (fun x ↦ paschHausdorffUpperOn L S f x - paschHausdorffLowerOn L S f x) ≤
      2 * uniformNormOn S (fun x ↦ g x - f x) := by
  set M := uniformNormOn S (fun x ↦ g x - f x)
  rw [uniformNormOn_le_iff hS (bddAbove_paschHausdorff_gap hL hS ha hb)]
  intro x hx
  have hM : ∀ y ∈ S, |g y - f y| ≤ M := fun y hy ↦ abs_le_uniformNormOn hg_bdd hy
  have hlow_lip : LipschitzOnWith L.toNNReal (fun y ↦ g y - M) S :=
    _root_.LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hg_lip.dist_le_mul u hu v hv
  have hupp_lip : LipschitzOnWith L.toNNReal (fun y ↦ g y + M) S :=
    _root_.LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hg_lip.dist_le_mul u hu v hv
  have hlow : g x - M ≤ paschHausdorffLowerOn L S f x :=
    le_paschHausdorffLowerOn_of_lipschitzOnWith hL hS hlow_lip
      (fun y hy ↦ by linarith [(abs_le.mp (hM y hy)).2]) hx
  have hupp : paschHausdorffUpperOn L S f x ≤ g x + M :=
    paschHausdorffUpperOn_le_of_lipschitzOnWith hL hS hupp_lip
      (fun y hy ↦ by linarith [(abs_le.mp (hM y hy)).1]) hx
  rw [abs_of_nonneg (sub_nonneg.mpr (paschHausdorffLowerOn_le_upperOn hL ha hb hx))]; linarith

/-- Exact half-gap formula: `‖f_{L,S} - f‖_S = ‖f_{L,S,2} - f_{L,S,1}‖_S / 2`. -/
theorem uniformNormOn_paschHausdorffAvgOn_sub_eq {L a b : ℝ} {S : Set α} {f : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    uniformNormOn S (fun x ↦ paschHausdorffAvgOn L S f x - f x) =
      uniformNormOn S
        (fun x ↦ paschHausdorffUpperOn L S f x - paschHausdorffLowerOn L S f x) / 2 := by
  have herr_bdd : BddAbove ((fun x ↦ |paschHausdorffAvgOn L S f x - f x|) '' S) :=
    bddAbove_abs_sub_of_bdd
      (bddAbove_abs_image_of_mem_Icc fun x hx ↦
        paschHausdorffAvgOn_mem_Icc_of_mem_Icc hL hS (fun y hy ↦ ⟨ha y hy, hb y hy⟩) hx)
      (bddAbove_abs_image_of_mem_Icc fun x hx ↦ ⟨ha x hx, hb x hx⟩)
  have hgap_bdd := bddAbove_paschHausdorff_gap hL hS ha hb
  apply le_antisymm
  · refine (uniformNormOn_le_iff hS herr_bdd).mpr fun x hx ↦ ?_
    have h1 := paschHausdorffLowerOn_le_self hL ha hx
    have h2 := self_le_paschHausdorffUpperOn hL hb hx
    have hpt : |paschHausdorffAvgOn L S f x - f x| ≤
        (paschHausdorffUpperOn L S f x - paschHausdorffLowerOn L S f x) / 2 := by
      rw [paschHausdorffAvgOn_apply, abs_le]; exact ⟨by linarith, by linarith⟩
    have hgap : paschHausdorffUpperOn L S f x - paschHausdorffLowerOn L S f x ≤
        uniformNormOn S
          (fun y ↦ paschHausdorffUpperOn L S f y - paschHausdorffLowerOn L S f y) :=
      (le_abs_self _).trans (abs_le_uniformNormOn hgap_bdd hx)
    linarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [paschHausdorff_gap_le_two_mul hL hS ha hb
      (lipschitzOnWith_paschHausdorffAvgOn hL hS ha hb) herr_bdd]

/-- Best uniform $L_\infty$-approximation theorem on `S` by `L`-Lipschitz functions. -/
theorem uniformNormOn_paschHausdorffAvgOn_sub_le {L a b : ℝ} {S : Set α} {f g : α → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b)
    (hg_lip : LipschitzOnWith L.toNNReal g S)
    (hg_bdd : BddAbove ((fun x ↦ |g x - f x|) '' S)) :
    uniformNormOn S (fun x ↦ paschHausdorffAvgOn L S f x - f x) ≤
      uniformNormOn S (fun x ↦ g x - f x) := by
  rw [uniformNormOn_paschHausdorffAvgOn_sub_eq hL hS ha hb,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [paschHausdorff_gap_le_two_mul hL hS ha hb hg_lip hg_bdd]

/-- Global half-gap error formula for the average Pasch–Hausdorff envelope on `Set.univ`. -/
theorem uniformNorm_paschHausdorffAvg_sub_eq {L a b : ℝ} {f : α → ℝ}
    [Nonempty α] (hL : 0 ≤ L) (ha : ∀ y, a ≤ f y) (hb : ∀ y, f y ≤ b) :
    uniformNorm (fun x ↦ paschHausdorffAvg L f x - f x) =
      uniformNorm (fun x ↦ paschHausdorffUpper L f x - paschHausdorffLower L f x) / 2 :=
  uniformNormOn_paschHausdorffAvgOn_sub_eq hL Set.univ_nonempty (fun y _ ↦ ha y) (fun y _ ↦ hb y)

/-- Global best uniform $L_\infty$-approximation theorem on `Set.univ`. -/
theorem uniformNorm_paschHausdorffAvg_sub_le {L a b : ℝ} {f g : α → ℝ}
    [Nonempty α] (hL : 0 ≤ L) (ha : ∀ y, a ≤ f y) (hb : ∀ y, f y ≤ b)
    (hg_lip : LipschitzWith L.toNNReal g)
    (hg_bdd : BddAbove ((fun x ↦ |g x - f x|) '' Set.univ)) :
    uniformNorm (fun x ↦ paschHausdorffAvg L f x - f x) ≤
      uniformNorm (fun x ↦ g x - f x) :=
  uniformNormOn_paschHausdorffAvgOn_sub_le hL Set.univ_nonempty
    (fun y _ ↦ ha y) (fun y _ ↦ hb y) hg_lip.lipschitzOnWith hg_bdd

end PaschHausdorff

/-! ### Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: `id` has uniform norm `1` and Lipschitz seminorm `1`. -/
private theorem exists_lipSeminormOn_eq_one_real :
    ∃ f : ℝ → ℝ, uniformNormOn (Set.Icc 0 1) f = 1 ∧ lipSeminormOn (Set.Icc 0 1) f = 1 := by
  have hid_lip : LipschitzOnWith 1 (id : ℝ → ℝ) (Set.Icc 0 1) :=
    _root_.LipschitzWith.id.lipschitzOnWith
  have hI : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  refine ⟨id, le_antisymm ?_ ?_, le_antisymm (lipSeminormOn_le_of_lipschitzOnWith hid_lip) ?_⟩
  · exact (uniformNormOn_le_iff hI (bddAbove_abs_image_of_mem_Icc fun _ hx ↦ hx)).mpr fun x hx ↦ by
      rw [abs_of_nonneg hx.1]; exact hx.2
  · simpa using abs_le_uniformNormOn (bddAbove_abs_image_of_mem_Icc (S := Set.Icc (0 : ℝ) 1)
      (f := id) (a := 0) (b := 1) fun _ hx ↦ hx) (x := (1 : ℝ)) ⟨by norm_num, by norm_num⟩
  · have hbdd := (lipschitzOnWith_iff_lipSeminormOn_le.mp hid_lip).1
    exact le_csSup (hbdd.insert 0) <| Set.mem_insert_of_mem 0
      ⟨1, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩,
        by simp, by simp [Real.dist_eq]⟩

/-- Negative witness on `ℝ`: the indicator of `(0, 1]` is not `1`-Lipschitz. -/
private theorem exists_not_lipschitzOnWith_real :
    ∃ f : ℝ → ℝ, ¬ LipschitzOnWith 1 f (Set.Icc 0 1) := by
  classical
  refine ⟨fun x ↦ if x = 0 then 0 else 1, fun h ↦ ?_⟩
  have hle := h.dist_le_mul (0 : ℝ) ⟨by norm_num, by norm_num⟩
    ((1 : ℝ) / 2) ⟨by norm_num, by norm_num⟩
  simp [Real.dist_eq] at hle; norm_num at hle

end Witnesses

end Metric

/-! ### Monotone real functions and Ubhaya transformed envelopes -/

namespace Real

section TransformedEnvelopes

/-- Lower one-sided transformed envelope of `f` on `S ⊆ ℝ`:
`g_{L,S,1}(x) = inf_{y ∈ S, y ≤ x} (f(y) - L y)`. -/
noncomputable def ubhayaTransformedLower (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun y ↦ f y - L * y) '' (S ∩ Set.Iic x))

/-- Upper one-sided transformed envelope of `f` on `S ⊆ ℝ`:
`g_{L,S,2}(x) = sup_{y ∈ S, y ≥ x} (f(y) - L y)`. -/
noncomputable def ubhayaTransformedUpper (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun y ↦ f y - L * y) '' (S ∩ Set.Ici x))

/-- Average one-sided transformed envelope of `f` on `S ⊆ ℝ`:
`g_{L,S}(x) = (g_{L,S,1}(x) + g_{L,S,2}(x)) / 2`. -/
noncomputable def ubhayaTransformedAvg (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ubhayaTransformedLower L S f x + ubhayaTransformedUpper L S f x) / 2

theorem ubhayaTransformedLower_def (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) :
    ubhayaTransformedLower L S f =
      fun x ↦ sInf ((fun y ↦ f y - L * y) '' (S ∩ Set.Iic x)) := by rfl

theorem ubhayaTransformedLower_apply (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ubhayaTransformedLower L S f x =
      sInf ((fun y ↦ f y - L * y) '' (S ∩ Set.Iic x)) := by rfl

theorem ubhayaTransformedUpper_def (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) :
    ubhayaTransformedUpper L S f =
      fun x ↦ sSup ((fun y ↦ f y - L * y) '' (S ∩ Set.Ici x)) := by rfl

theorem ubhayaTransformedUpper_apply (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ubhayaTransformedUpper L S f x =
      sSup ((fun y ↦ f y - L * y) '' (S ∩ Set.Ici x)) := by rfl

theorem ubhayaTransformedAvg_def (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) :
    ubhayaTransformedAvg L S f =
      fun x ↦ (ubhayaTransformedLower L S f x + ubhayaTransformedUpper L S f x) / 2 := by rfl

@[grind =]
theorem ubhayaTransformedAvg_apply (L : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ubhayaTransformedAvg L S f x =
      (ubhayaTransformedLower L S f x + ubhayaTransformedUpper L S f x) / 2 := by rfl

private theorem bddBelow_transformedLower_image {L a : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) (x : ℝ) :
    BddBelow ((fun y ↦ f y - L * y) '' (S ∩ Set.Iic x)) :=
  ⟨a - L * x, by rintro _ ⟨y, ⟨hyS, hyx⟩, rfl⟩
                 linarith [ha y hyS, mul_le_mul_of_nonneg_left hyx hL]⟩

private theorem bddAbove_transformedUpper_image {L b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) (x : ℝ) :
    BddAbove ((fun y ↦ f y - L * y) '' (S ∩ Set.Ici x)) :=
  ⟨b - L * x, by rintro _ ⟨y, ⟨hyS, hyx⟩, rfl⟩
                 linarith [hb y hyS, mul_le_mul_of_nonneg_left hyx hL]⟩

/-- For a monotone function `f` on `S ⊆ ℝ` bounded below by `a`, the lower Pasch–Hausdorff envelope
satisfies `f_{L,S,1}(x) = g_{L,S,1}(x) + L x` for every `x ∈ S`. -/
theorem paschHausdorffLowerOn_eq_ubhayaTransformedLower_add {L a : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf_mono : MonotoneOn f S) (ha : ∀ y ∈ S, a ≤ f y) {x : ℝ} (hx : x ∈ S) :
    Metric.paschHausdorffLowerOn L S f x = ubhayaTransformedLower L S f x + L * x := by
  have hneS : S.Nonempty := ⟨x, hx⟩
  have hne_sub : (S ∩ Set.Iic x).Nonempty := ⟨x, hx, le_rfl⟩
  have hbdd_sub := bddBelow_transformedLower_image hL ha x
  apply le_antisymm
  · rw [← sub_le_iff_le_add, ubhayaTransformedLower_apply]
    refine le_csInf (hne_sub.image _) ?_
    rintro _ ⟨y, ⟨hyS, hyx⟩, rfl⟩; rw [sub_le_iff_le_add]
    have hle := Metric.paschHausdorffLowerOn_le_add_mul_dist hL ha x hyS
    rw [_root_.Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)] at hle; linarith
  · refine le_csInf (hneS.image _) ?_
    rintro _ ⟨y, hyS, rfl⟩; dsimp only
    by_cases hyx : y ≤ x
    · have h1 : ubhayaTransformedLower L S f x ≤ f y - L * y :=
        csInf_le hbdd_sub ⟨y, ⟨hyS, hyx⟩, rfl⟩
      rw [_root_.Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith
    · have h1 : ubhayaTransformedLower L S f x ≤ f x - L * x :=
        csInf_le hbdd_sub ⟨x, ⟨hx, le_rfl⟩, rfl⟩
      linarith [hf_mono hx hyS (le_of_not_ge hyx), mul_nonneg hL (dist_nonneg (x := x) (y := y))]

/-- For a monotone function `f` on `S ⊆ ℝ` bounded above by `b`, the upper Pasch–Hausdorff envelope
satisfies `f_{L,S,2}(x) = g_{L,S,2}(x) + L x` for every `x ∈ S`. -/
theorem paschHausdorffUpperOn_eq_ubhayaTransformedUpper_add {L b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf_mono : MonotoneOn f S) (hb : ∀ y ∈ S, f y ≤ b) {x : ℝ} (hx : x ∈ S) :
    Metric.paschHausdorffUpperOn L S f x = ubhayaTransformedUpper L S f x + L * x := by
  have hneS : S.Nonempty := ⟨x, hx⟩
  have hne_sub : (S ∩ Set.Ici x).Nonempty := ⟨x, hx, le_rfl⟩
  have hbdd_sub := bddAbove_transformedUpper_image hL hb x
  apply le_antisymm
  · refine csSup_le (hneS.image _) ?_
    rintro _ ⟨y, hyS, rfl⟩; dsimp only
    by_cases hxy : x ≤ y
    · have h1 : f y - L * y ≤ ubhayaTransformedUpper L S f x :=
        le_csSup hbdd_sub ⟨y, ⟨hyS, hxy⟩, rfl⟩
      rw [_root_.Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
    · have h1 : f x - L * x ≤ ubhayaTransformedUpper L S f x :=
        le_csSup hbdd_sub ⟨x, ⟨hx, le_rfl⟩, rfl⟩
      linarith [hf_mono hyS hx (le_of_not_ge hxy), mul_nonneg hL (dist_nonneg (x := x) (y := y))]
  · rw [← le_sub_iff_add_le, ubhayaTransformedUpper_apply]
    refine csSup_le (hne_sub.image _) ?_
    rintro _ ⟨y, ⟨hyS, hxy⟩, rfl⟩; rw [le_sub_iff_add_le]
    have hle := Metric.sub_mul_dist_le_paschHausdorffUpperOn hL hb x hyS
    rw [_root_.Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at hle; linarith

/-- For a monotone function `f` on `S ⊆ ℝ` bounded in `[a, b]`, the average Pasch–Hausdorff
envelope satisfies `f_{L,S}(x) = g_{L,S}(x) + L x` for every `x ∈ S`. -/
theorem paschHausdorffAvgOn_eq_ubhayaTransformedAvg_add {L a b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf_mono : MonotoneOn f S) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b)
    {x : ℝ} (hx : x ∈ S) :
    Metric.paschHausdorffAvgOn L S f x = ubhayaTransformedAvg L S f x + L * x := by
  rw [Metric.paschHausdorffAvgOn_apply, ubhayaTransformedAvg_apply,
    paschHausdorffLowerOn_eq_ubhayaTransformedLower_add hL hf_mono ha hx,
    paschHausdorffUpperOn_eq_ubhayaTransformedUpper_add hL hf_mono hb hx]; ring

theorem antitoneOn_ubhayaTransformedLower {L a : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) : AntitoneOn (ubhayaTransformedLower L S f) S := by
  intro x₁ hx₁ x₂ _ hle
  have hne : (S ∩ Set.Iic x₁).Nonempty := ⟨x₁, hx₁, le_rfl⟩
  exact csInf_le_csInf (bddBelow_transformedLower_image hL ha x₂) (hne.image _)
    (Set.image_mono (Set.inter_subset_inter_right S (Set.Iic_subset_Iic.mpr hle)))

theorem antitoneOn_ubhayaTransformedUpper {L b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hb : ∀ y ∈ S, f y ≤ b) : AntitoneOn (ubhayaTransformedUpper L S f) S := by
  intro x₁ _ x₂ hx₂ hle
  have hne : (S ∩ Set.Ici x₂).Nonempty := ⟨x₂, hx₂, le_rfl⟩
  exact csSup_le_csSup (bddAbove_transformedUpper_image hL hb x₁) (hne.image _)
    (Set.image_mono (Set.inter_subset_inter_right S (Set.Ici_subset_Ici.mpr hle)))

theorem antitoneOn_ubhayaTransformedAvg {L a b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    AntitoneOn (ubhayaTransformedAvg L S f) S := fun _ hx₁ _ hx₂ hle ↦ by
  simp only [ubhayaTransformedAvg_apply]
  linarith [antitoneOn_ubhayaTransformedLower hL ha hx₁ hx₂ hle,
    antitoneOn_ubhayaTransformedUpper hL hb hx₁ hx₂ hle]

/-- Monotonicity preservation for `paschHausdorffLowerOn`. -/
theorem monotoneOn_paschHausdorffLowerOn {L a : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf_mono : MonotoneOn f S) (ha : ∀ y ∈ S, a ≤ f y) :
    MonotoneOn (Metric.paschHausdorffLowerOn L S f) S := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hneS : S.Nonempty := ⟨x₂, hx₂⟩
  refine le_csInf (hneS.image _) ?_
  rintro _ ⟨y, hyS, rfl⟩; dsimp only
  by_cases hyx : y ≤ x₁
  · have h1 := Metric.paschHausdorffLowerOn_le_add_mul_dist hL ha x₁ hyS
    rw [_root_.Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)] at h1
    rw [_root_.Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hyx.trans hle))]
    linarith [mul_le_mul_of_nonneg_left hle hL]
  · linarith [Metric.paschHausdorffLowerOn_le_self hL ha hx₁,
      hf_mono hx₁ hyS (le_of_not_ge hyx), mul_nonneg hL (dist_nonneg (x := x₂) (y := y))]

/-- Monotonicity preservation for `paschHausdorffUpperOn`. -/
theorem monotoneOn_paschHausdorffUpperOn {L b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf_mono : MonotoneOn f S) (hb : ∀ y ∈ S, f y ≤ b) :
    MonotoneOn (Metric.paschHausdorffUpperOn L S f) S := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hneS : S.Nonempty := ⟨x₁, hx₁⟩
  refine csSup_le (hneS.image _) ?_
  rintro _ ⟨y, hyS, rfl⟩; dsimp only
  by_cases hxy : x₂ ≤ y
  · have h1 := Metric.sub_mul_dist_le_paschHausdorffUpperOn hL hb x₂ hyS
    rw [_root_.Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
    rw [_root_.Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle.trans hxy))]
    linarith [mul_le_mul_of_nonneg_left hle hL]
  · linarith [Metric.self_le_paschHausdorffUpperOn hL hb hx₂,
      hf_mono hyS hx₂ (le_of_not_ge hxy), mul_nonneg hL (dist_nonneg (x := x₁) (y := y))]

/-- Monotonicity preservation for `paschHausdorffAvgOn`. -/
theorem monotoneOn_paschHausdorffAvgOn {L a b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf_mono : MonotoneOn f S) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    MonotoneOn (Metric.paschHausdorffAvgOn L S f) S := fun _ hx₁ _ hx₂ hle ↦ by
  simp only [Metric.paschHausdorffAvgOn_apply]
  linarith [monotoneOn_paschHausdorffLowerOn hL hf_mono ha hx₁ hx₂ hle,
    monotoneOn_paschHausdorffUpperOn hL hf_mono hb hx₁ hx₂ hle]

/-- On `S`, the uniform envelope gap equals the uniform gap of the Ubhaya transformed envelopes. -/
theorem uniformNormOn_paschHausdorffUpperOn_sub_lowerOn_eq_transformed
    {L a b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf_mono : MonotoneOn f S) (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    Metric.uniformNormOn S
        (fun x ↦ Metric.paschHausdorffUpperOn L S f x - Metric.paschHausdorffLowerOn L S f x) =
      Metric.uniformNormOn S
        (fun x ↦ ubhayaTransformedUpper L S f x - ubhayaTransformedLower L S f x) := by
  simp only [Metric.uniformNormOn_def]
  congr 1; ext r; simp only [Set.mem_image]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    rw [paschHausdorffUpperOn_eq_ubhayaTransformedUpper_add hL hf_mono hb hx,
      paschHausdorffLowerOn_eq_ubhayaTransformedLower_add hL hf_mono ha hx] <;> ring_nf

/-- Sharp pairwise supremum formula for the Pasch–Hausdorff envelope gap of a bounded monotone
function on `S ⊆ ℝ`:
`‖f_{L,S,2} - f_{L,S,1}‖_S = sup {(f(z) - f(y)) - L(z - y) : y, z ∈ S, y ≤ z}`. -/
theorem uniformNormOn_paschHausdorffUpperOn_sub_lowerOn_eq_sSup
    {L a b : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hS : S.Nonempty) (hf_mono : MonotoneOn f S)
    (ha : ∀ y ∈ S, a ≤ f y) (hb : ∀ y ∈ S, f y ≤ b) :
    Metric.uniformNormOn S
        (fun x ↦ Metric.paschHausdorffUpperOn L S f x - Metric.paschHausdorffLowerOn L S f x) =
      sSup {r : ℝ | ∃ y ∈ S, ∃ z ∈ S, y ≤ z ∧ r = (f z - f y) - L * (z - y)} := by
  set D : Set ℝ := {r : ℝ | ∃ y ∈ S, ∃ z ∈ S, y ≤ z ∧ r = (f z - f y) - L * (z - y)}
  have hD_ne : D.Nonempty := by rcases hS with ⟨x, hx⟩; exact ⟨0, x, hx, x, hx, le_rfl, by ring⟩
  have hD_bdd : BddAbove D :=
    ⟨b - a, by rintro _ ⟨y, hy, z, hz, hyz, rfl⟩
               linarith [ha y hy, hb z hz, mul_nonneg hL (sub_nonneg.mpr hyz)]⟩
  have hgap_bdd :
      BddAbove ((fun x ↦
        |Metric.paschHausdorffUpperOn L S f x - Metric.paschHausdorffLowerOn L S f x|) '' S) :=
    Metric.bddAbove_abs_sub_of_bdd
      (Metric.bddAbove_abs_image_of_mem_Icc fun x hx ↦
        ⟨(ha x hx).trans (Metric.self_le_paschHausdorffUpperOn hL hb hx),
          Metric.paschHausdorffUpperOn_le hL hS hb x⟩)
      (Metric.bddAbove_abs_image_of_mem_Icc fun x hx ↦
        ⟨Metric.le_paschHausdorffLowerOn hL hS ha x,
          (Metric.paschHausdorffLowerOn_le_self hL ha hx).trans (hb x hx)⟩)
  apply le_antisymm
  · refine (Metric.uniformNormOn_le_iff hS hgap_bdd).mpr fun x hx ↦ ?_
    have hne_r : (S ∩ Set.Ici x).Nonempty := ⟨x, hx, le_rfl⟩
    have hne_l : (S ∩ Set.Iic x).Nonempty := ⟨x, hx, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Metric.paschHausdorffLowerOn_le_upperOn hL ha hb hx)),
      paschHausdorffUpperOn_eq_ubhayaTransformedUpper_add hL hf_mono hb hx,
      paschHausdorffLowerOn_eq_ubhayaTransformedLower_add hL hf_mono ha hx,
      add_sub_add_right_eq_sub, sub_le_iff_le_add, ubhayaTransformedUpper_apply]
    refine csSup_le (hne_r.image _) ?_
    rintro _ ⟨z, ⟨hzS, hxz⟩, rfl⟩; rw [← sub_le_iff_le_add', ubhayaTransformedLower_apply]
    refine le_csInf (hne_l.image _) ?_
    rintro _ ⟨y, ⟨hyS, hyx⟩, rfl⟩
    linarith [le_csSup hD_bdd ⟨y, hyS, z, hzS, hyx.trans hxz, rfl⟩]
  · refine csSup_le hD_ne ?_
    rintro _ ⟨y, hyS, z, hzS, hyz, rfl⟩
    have h1 : ubhayaTransformedLower L S f y ≤ f y - L * y :=
      csInf_le (bddBelow_transformedLower_image hL ha y) ⟨y, ⟨hyS, le_rfl⟩, rfl⟩
    have h2 : f z - L * z ≤ ubhayaTransformedUpper L S f y :=
      le_csSup (bddAbove_transformedUpper_image hL hb y) ⟨z, ⟨hzS, hyz⟩, rfl⟩
    have hgap_y : (f z - f y) - L * (z - y) ≤
        Metric.paschHausdorffUpperOn L S f y - Metric.paschHausdorffLowerOn L S f y := by
      rw [paschHausdorffUpperOn_eq_ubhayaTransformedUpper_add hL hf_mono hb hyS,
        paschHausdorffLowerOn_eq_ubhayaTransformedLower_add hL hf_mono ha hyS,
        add_sub_add_right_eq_sub]; linarith
    exact hgap_y.trans ((le_abs_self _).trans (Metric.abs_le_uniformNormOn hgap_bdd hyS))

end TransformedEnvelopes

end Real

end PaperLib
