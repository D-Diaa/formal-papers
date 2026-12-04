/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least Concave and Star-Shaped Majorants on the Nonnegative Half-Line

Foundational theory of extended-real star-shaped functions and least concave / least star-shaped
majorants of real-valued functions on `[0, ∞)`:

1. **Star-shaped majorants (`PaperLib.Real.IsStarShapedOn`)**: invariance of `s : Set ℝ` under
   inward scaling by `η ∈ [0, 1]` together with `ENNReal.ofReal η * H x ≤ H (η * x)`, hypograph
   equivalence `PaperLib.Real.isStarShapedOn_iff_starConvex_hypograph` with
   `StarConvex ℝ (0 : ℝ × ℝ)`, and generation from nonnegative concave functions
   (`PaperLib.ConcaveOn.isStarShapedOn_ofReal`).
2. **Least concave and least star-shaped majorants**: `PaperLib.Real.leastConcaveMajorant` and
   `PaperLib.Real.leastStarMajorant`, infimum/majorization API, affine upper bounds
   (`PaperLib.Real.leastConcaveMajorant_le_affine`), order comparison
   (`PaperLib.Real.leastStarMajorant_le_leastConcaveMajorant`), pointwise scaling and subadditivity,
   and the explicit supremum representation `PaperLib.Real.leastStarMajorant_eq_iSup` for `t > 0`.
3. **Monotonicity, three-slope argument, finiteness dichotomy, and concavity**: monotonicity of
   nonnegative concave functions on `[0, ∞)` via `ConcaveOn.slope_anti_adjacent`
   (`PaperLib.Real.monotoneOn_of_concaveOn_nonneg`), monotonicity of
   `PaperLib.Real.leastConcaveMajorant` and `PaperLib.Real.leastStarMajorant`, finiteness
   propagation (`PaperLib.Real.leastConcaveMajorant_ne_top_of_ne_top`), concavity and majorization
   of the finite `.toReal` envelope (`PaperLib.Real.concaveOn_toReal_leastConcaveMajorant`),
   interior continuity on `(0, ∞)` (`PaperLib.Real.continuousOn_toReal_leastConcaveMajorant_Ioi`),
   subadditivity in `t` (`PaperLib.Real.leastConcaveMajorant_add_le_of_nonneg`), and fixed-point
   recovery (`PaperLib.Real.leastConcaveMajorant_eq_of_concaveOn`).
4. **Sharpness and non-vacuity witnesses**: quadratic blowup to `⊤`
   (`PaperLib.Real.leastStarMajorant_sq_eq_top` and `PaperLib.Real.leastConcaveMajorant_sq_eq_top`),
   failure of monotonicity for `PaperLib.Real.leastStarMajorant` without monotonicity of `f`
   (`PaperLib.Real.not_monotoneOn_leastStarMajorant_of_nonmonotone`), failure of `.toReal` concavity
   without nonnegativity (`PaperLib.Real.not_concaveOn_toReal_leastConcaveMajorant_of_neg`), and a
   nontrivial finite concave evaluation (`PaperLib.Real.leastConcaveMajorant_min_one_eq`).

## Main definitions

* `PaperLib.Real.IsStarShapedOn`: star-shaped extended-real functions on a subset `s : Set ℝ`.
* `PaperLib.Real.leastConcaveMajorant`: the least concave majorant of `f : ℝ → ℝ` on `[0, ∞)`.
* `PaperLib.Real.leastStarMajorant`: the least star-shaped majorant of `f : ℝ → ℝ` on `[0, ∞)`.

## Main results

* `PaperLib.Real.isStarShapedOn_def`, `PaperLib.Real.isStarShapedOn_iff`,
  `PaperLib.Real.IsStarShapedOn.smul_mem`, `PaperLib.Real.IsStarShapedOn.le_mul`,
  `PaperLib.Real.IsStarShapedOn.starConvex_domain`,
  `PaperLib.Real.isStarShapedOn_iff_starConvex_hypograph`, `PaperLib.Real.isStarShapedOn_const`,
  `PaperLib.Real.IsStarShapedOn.add`, `PaperLib.Real.IsStarShapedOn.smul`,
  `PaperLib.Real.IsStarShapedOn.iSup`, `PaperLib.ConcaveOn.isStarShapedOn_ofReal`.
* `PaperLib.Real.leastConcaveMajorant_def`, `PaperLib.Real.leastStarMajorant_def`,
  `PaperLib.Real.leastConcaveMajorant_le`, `PaperLib.Real.le_leastConcaveMajorant_iff`,
  `PaperLib.Real.le_leastConcaveMajorant`, `PaperLib.Real.leastStarMajorant_le`,
  `PaperLib.Real.le_leastStarMajorant_iff`, `PaperLib.Real.le_leastStarMajorant`,
  `PaperLib.Real.leastConcaveMajorant_zero_fun`, `PaperLib.Real.leastStarMajorant_zero_fun`,
  `PaperLib.Real.leastStarMajorant_zero`, `PaperLib.Real.toReal_leastStarMajorant_zero`,
  `PaperLib.Real.leastStarMajorant_le_leastConcaveMajorant_of_zero_nonneg`,
  `PaperLib.Real.leastStarMajorant_le_leastConcaveMajorant`,
  `PaperLib.Real.leastConcaveMajorant_le_affine`, `PaperLib.Real.leastStarMajorant_eq_iSup`,
  `PaperLib.Real.leastStarMajorant_eq_ofReal_mul_iSup`, `PaperLib.Real.leastStarMajorant_mono`,
  `PaperLib.Real.leastConcaveMajorant_mono`, `PaperLib.Real.leastStarMajorant_congr`,
  `PaperLib.Real.leastConcaveMajorant_congr`, `PaperLib.Real.isStarShapedOn_leastStarMajorant`.
* `PaperLib.Real.monotoneOn_of_concaveOn_nonneg`,
  `PaperLib.Real.monotoneOn_leastConcaveMajorant`, `PaperLib.Real.monotoneOn_leastStarMajorant`,
  `PaperLib.Real.leastConcaveMajorant_ne_top_iff_exists`,
  `PaperLib.Real.leastConcaveMajorant_ne_top_of_ne_top`,
  `PaperLib.Real.le_toReal_leastConcaveMajorant`, `PaperLib.Real.toReal_leastConcaveMajorant_le`,
  `PaperLib.Real.concaveOn_toReal_leastConcaveMajorant`,
  `PaperLib.Real.isLeast_toReal_leastConcaveMajorant`,
  `PaperLib.Real.continuousOn_toReal_leastConcaveMajorant_Ioi`,
  `PaperLib.Real.concaveOn_add_le_of_nonneg`,
  `PaperLib.Real.leastConcaveMajorant_add_le_of_nonneg`,
  `PaperLib.Real.leastConcaveMajorant_smul`, `PaperLib.Real.leastStarMajorant_smul`,
  `PaperLib.Real.leastConcaveMajorant_add_le_add`, `PaperLib.Real.leastStarMajorant_add_le_add`,
  `PaperLib.Real.leastConcaveMajorant_eq_of_concaveOn`,
  `PaperLib.Real.toReal_leastConcaveMajorant_eq_of_concaveOn`.
* `PaperLib.Real.leastStarMajorant_sq_eq_top`, `PaperLib.Real.leastConcaveMajorant_sq_eq_top`,
  `PaperLib.Real.not_monotoneOn_leastStarMajorant_of_nonmonotone`,
  `PaperLib.Real.not_concaveOn_toReal_leastConcaveMajorant_of_neg`,
  `PaperLib.Real.leastConcaveMajorant_min_one_eq`.

## References

* J. Peetre, *Concave majorants of positive functions*,
  Acta Math. Acad. Sci. Hungar. 21 (1970), 327–333. doi:10.1007/bf01894779
* J. Bergh and J. Löfström, *Interpolation Spaces*,
  Springer, 1976. doi:10.1007/978-3-642-66451-9
* P. Groeneboom, *The Concave Majorant of Brownian Motion*,
  Ann. Probab. 11 (1983), 1016–1027. doi:10.1214/aop/1176993450
* M. Cwikel, *K-divisibility of the K-functional and Calderón couples*,
  Ark. Mat. 22 (1984), 39–62. doi:10.1007/bf02384370
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace PaperLib

namespace Real

/-! ### 1. Star-Shaped Extended-Real Functions and Hypograph Equivalence -/

section StarShaped

/-- A function `H : ℝ → ℝ≥0∞` is *star-shaped* on `s : Set ℝ` if `s` is closed under scaling by
`η ∈ [0, 1]` and `ENNReal.ofReal η * H x ≤ H (η * x)` for all `x ∈ s` and `η ∈ [0, 1]`. -/
@[expose] def IsStarShapedOn (s : Set ℝ) (H : ℝ → ℝ≥0∞) : Prop :=
  (∀ x ∈ s, ∀ η ∈ Set.Icc (0 : ℝ) 1, η * x ∈ s) ∧
    (∀ x ∈ s, ∀ η ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal η * H x ≤ H (η * x))

/-- Definitional expansion of `PaperLib.Real.IsStarShapedOn`. -/
theorem isStarShapedOn_def (s : Set ℝ) (H : ℝ → ℝ≥0∞) :
    IsStarShapedOn s H ↔
      (∀ x ∈ s, ∀ η ∈ Set.Icc (0 : ℝ) 1, η * x ∈ s) ∧
        (∀ x ∈ s, ∀ η ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal η * H x ≤ H (η * x)) := Iff.rfl

/-- Parameterized inequality characterization of `PaperLib.Real.IsStarShapedOn`. -/
theorem isStarShapedOn_iff (s : Set ℝ) (H : ℝ → ℝ≥0∞) :
    IsStarShapedOn s H ↔
      (∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃η : ℝ⦄, 0 ≤ η → η ≤ 1 → η * x ∈ s) ∧
        (∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃η : ℝ⦄, 0 ≤ η → η ≤ 1 → ENNReal.ofReal η * H x ≤ H (η * x)) := by
  simp only [isStarShapedOn_def, Set.mem_Icc, and_imp]

/-- Inward scaling of the domain of a star-shaped function. -/
theorem IsStarShapedOn.smul_mem {s : Set ℝ} {H : ℝ → ℝ≥0∞} (h : IsStarShapedOn s H) {x : ℝ}
    (hx : x ∈ s) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) : η * x ∈ s :=
  h.1 x hx η ⟨hη₀, hη₁⟩

/-- Star-shaped scaling inequality `ENNReal.ofReal η * H x ≤ H (η * x)`. -/
theorem IsStarShapedOn.le_mul {s : Set ℝ} {H : ℝ → ℝ≥0∞} (h : IsStarShapedOn s H) {x : ℝ}
    (hx : x ∈ s) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    ENNReal.ofReal η * H x ≤ H (η * x) :=
  h.2 x hx η ⟨hη₀, hη₁⟩

/-- The domain of a star-shaped function is star-convex at `0`. -/
theorem IsStarShapedOn.starConvex_domain {s : Set ℝ} {H : ℝ → ℝ≥0∞} (h : IsStarShapedOn s H) :
    StarConvex ℝ (0 : ℝ) s :=
  starConvex_zero_iff.mpr fun _ hx _ hη₀ hη₁ ↦ h.smul_mem hx hη₀ hη₁

/-- **Hypograph equivalence**: `H : ℝ → ℝ≥0∞` is star-shaped on `s` if and only if its real
hypograph `{p : ℝ × ℝ | p.1 ∈ s ∧ (p.2 ≤ 0 ∨ ENNReal.ofReal p.2 ≤ H p.1)}` is star-convex at
`(0, 0)` in `ℝ × ℝ`. -/
theorem isStarShapedOn_iff_starConvex_hypograph {s : Set ℝ} {H : ℝ → ℝ≥0∞} :
    IsStarShapedOn s H ↔
      StarConvex ℝ (0 : ℝ × ℝ) {p : ℝ × ℝ | p.1 ∈ s ∧ (p.2 ≤ 0 ∨ ENNReal.ofReal p.2 ≤ H p.1)} := by
  rw [starConvex_zero_iff]
  constructor
  · intro h p hp η hη₀ hη₁
    refine ⟨h.smul_mem hp.1 hη₀ hη₁, ?_⟩
    rcases hp.2 with hp2 | hp2
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hη₀ hp2)
    · refine Or.inr ?_
      change ENNReal.ofReal (η * p.2) ≤ H (η * p.1)
      rw [ENNReal.ofReal_mul hη₀]
      exact (mul_le_mul_of_nonneg_left hp2 bot_le).trans (h.le_mul hp.1 hη₀ hη₁)
  · intro hstar
    refine ⟨fun x hx η hη ↦ ?_, fun x hx η hη ↦ ?_⟩
    · have h0 : (x, (0 : ℝ)) ∈
          {p : ℝ × ℝ | p.1 ∈ s ∧ (p.2 ≤ 0 ∨ ENNReal.ofReal p.2 ≤ H p.1)} :=
        ⟨hx, Or.inl le_rfl⟩
      exact (hstar h0 hη.1 hη.2).1
    · rcases eq_or_lt_of_le hη.1 with rfl | hηpos
      · simp
      rcases eq_or_ne (H x) ⊤ with htop | hne
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hηpos)]
        refine top_le_iff.mpr (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_)
        let M : ℝ := (r : ℝ) / η + 1
        have hM_pos : 0 < M := by positivity
        have hM_mem : (x, M) ∈
            {p : ℝ × ℝ | p.1 ∈ s ∧ (p.2 ≤ 0 ∨ ENNReal.ofReal p.2 ≤ H p.1)} :=
          ⟨hx, Or.inr (by simp [htop])⟩
        have hηM := (hstar hM_mem hη.1 hη.2).2
        change η * M ≤ 0 ∨ ENNReal.ofReal (η * M) ≤ H (η * x) at hηM
        have hηM_pos : 0 < η * M := mul_pos hηpos hM_pos
        rcases hηM with hle0 | hleH
        · exact absurd hle0 (not_le_of_gt hηM_pos)
        · have hr_le : (r : ℝ) ≤ η * M := by
            dsimp [M]; field_simp [hηpos.ne']; linarith [hηpos]
          exact le_trans (by simpa only [ENNReal.ofReal_coe_nnreal] using
            ENNReal.ofReal_le_ofReal hr_le) hleH
      · have hy_mem : (x, (H x).toReal) ∈
            {p : ℝ × ℝ | p.1 ∈ s ∧ (p.2 ≤ 0 ∨ ENNReal.ofReal p.2 ≤ H p.1)} :=
          ⟨hx, Or.inr (by rw [ENNReal.ofReal_toReal hne])⟩
        have hηy := (hstar hy_mem hη.1 hη.2).2
        change η * (H x).toReal ≤ 0 ∨ ENNReal.ofReal (η * (H x).toReal) ≤ H (η * x) at hηy
        rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul hη.1]
        rcases hηy with hle0 | hleH
        · rw [ENNReal.ofReal_of_nonpos hle0]; exact bot_le
        · exact hleH

/-- Constant functions on a domain star-convex at `0` are star-shaped. -/
theorem isStarShapedOn_const {s : Set ℝ} (hs : StarConvex ℝ (0 : ℝ) s) (c : ℝ≥0∞) :
    IsStarShapedOn s (fun _ ↦ c) := by
  refine ⟨fun x hx η hη ↦ starConvex_zero_iff.mp hs hx hη.1 hη.2, fun x _ η hη ↦ ?_⟩
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hη.2)

/-- Pointwise sum of star-shaped functions on `s` is star-shaped on `s`. -/
theorem IsStarShapedOn.add {s : Set ℝ} {H₁ H₂ : ℝ → ℝ≥0∞} (h₁ : IsStarShapedOn s H₁)
    (h₂ : IsStarShapedOn s H₂) : IsStarShapedOn s (H₁ + H₂) := by
  refine ⟨h₁.1, fun x hx η hη ↦ ?_⟩
  simp only [Pi.add_apply, mul_add]
  exact add_le_add (h₁.le_mul hx hη.1 hη.2) (h₂.le_mul hx hη.1 hη.2)

/-- Scaling a star-shaped function by `c : ℝ≥0∞` preserves `IsStarShapedOn`. -/
theorem IsStarShapedOn.smul {s : Set ℝ} {H : ℝ → ℝ≥0∞} (c : ℝ≥0∞) (h : IsStarShapedOn s H) :
    IsStarShapedOn s (fun x ↦ c * H x) := by
  refine ⟨h.1, fun x hx η hη ↦ ?_⟩
  calc
    ENNReal.ofReal η * (c * H x) = c * (ENNReal.ofReal η * H x) := by ring
    _ ≤ c * H (η * x) := mul_le_mul_of_nonneg_left (h.le_mul hx hη.1 hη.2) bot_le

/-- Pointwise supremum of a family of star-shaped functions on `s` is star-shaped on `s`. -/
theorem IsStarShapedOn.iSup {ι : Sort*} {s : Set ℝ} {H : ι → ℝ → ℝ≥0∞}
    (hs : StarConvex ℝ (0 : ℝ) s) (h : ∀ i, IsStarShapedOn s (H i)) :
    IsStarShapedOn s (fun x ↦ ⨆ i, H i x) := by
  refine ⟨fun x hx η hη ↦ starConvex_zero_iff.mp hs hx hη.1 hη.2, fun x hx η hη ↦ ?_⟩
  rw [ENNReal.mul_iSup]
  exact iSup_le fun i ↦ ((h i).le_mul hx hη.1 hη.2).trans (le_iSup (fun j ↦ H j (η * x)) i)

end StarShaped

end Real

namespace ConcaveOn

/-- Any function `H : ℝ → ℝ` concave on `s` with `0 ∈ s` and `0 ≤ H 0` induces a star-shaped
function `fun x ↦ ENNReal.ofReal (H x)` on `s`. -/
theorem isStarShapedOn_ofReal {s : Set ℝ} {H : ℝ → ℝ}
    (hH : ConcaveOn ℝ s H) (h0 : 0 ∈ s) (hH0 : 0 ≤ H 0) :
    Real.IsStarShapedOn s (fun x ↦ ENNReal.ofReal (H x)) := by
  refine ⟨fun x hx η hη ↦ ?_, fun x hx η hη ↦ ?_⟩
  · exact starConvex_zero_iff.mp (hH.1.starConvex h0) hx hη.1 hη.2
  · rw [← ENNReal.ofReal_mul hη.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hconc := hH.2 h0 hx (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel 1 η)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconc
    have hnonneg : 0 ≤ (1 - η) * H 0 := mul_nonneg (sub_nonneg.mpr hη.2) hH0
    linarith

end ConcaveOn

namespace Real

/-! ### 2. Least Concave Majorant and Least Star-Shaped Majorant -/

section MajorantDefs

/-- The *least concave majorant* of `f : ℝ → ℝ` on `[0, ∞)`, taking values in `ℝ≥0∞`: the
infimum of `ENNReal.ofReal (H t)` over all `H : ℝ → ℝ` concave on `Set.Ici 0` with `f u ≤ H u` for
all `u ∈ Set.Ici (0 : ℝ)`. -/
@[expose] def leastConcaveMajorant (f : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (H : ℝ → ℝ) (_ : ConcaveOn ℝ (Set.Ici 0) H) (_ : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u),
    ENNReal.ofReal (H t)

/-- Definitional expansion of `PaperLib.Real.leastConcaveMajorant`. -/
theorem leastConcaveMajorant_def (f : ℝ → ℝ) (t : ℝ) :
    leastConcaveMajorant f t =
      ⨅ (H : ℝ → ℝ) (_ : ConcaveOn ℝ (Set.Ici 0) H) (_ : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u),
        ENNReal.ofReal (H t) := rfl

/-- The *least star-shaped majorant* of `f : ℝ → ℝ` on `[0, ∞)`, taking values in `ℝ≥0∞`: the
infimum of `H t` over all `H : ℝ → ℝ≥0∞` star-shaped on `Set.Ici 0` with
`ENNReal.ofReal (f u) ≤ H u` for all `u ∈ Set.Ici (0 : ℝ)`. -/
@[expose] def leastStarMajorant (f : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (H : ℝ → ℝ≥0∞) (_ : IsStarShapedOn (Set.Ici 0) H)
    (_ : ∀ u ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (f u) ≤ H u), H t

/-- Definitional expansion of `PaperLib.Real.leastStarMajorant`. -/
theorem leastStarMajorant_def (f : ℝ → ℝ) (t : ℝ) :
    leastStarMajorant f t =
      ⨅ (H : ℝ → ℝ≥0∞) (_ : IsStarShapedOn (Set.Ici 0) H)
        (_ : ∀ u ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (f u) ≤ H u), H t := rfl

/-- Every concave majorant `H` of `f` on `Set.Ici 0` bounds `leastConcaveMajorant f` above. -/
theorem leastConcaveMajorant_le {f H : ℝ → ℝ} (hH : ConcaveOn ℝ (Set.Ici 0) H)
    (hfH : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u) (t : ℝ) :
    leastConcaveMajorant f t ≤ ENNReal.ofReal (H t) :=
  iInf₂_le_of_le H hH (iInf_le _ hfH)

/-- Universal lower bound characterization for `leastConcaveMajorant`. -/
theorem le_leastConcaveMajorant_iff {f : ℝ → ℝ} {t : ℝ} {c : ℝ≥0∞} :
    c ≤ leastConcaveMajorant f t ↔
      ∀ H : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) H → (∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u) →
        c ≤ ENNReal.ofReal (H t) := by
  simp only [leastConcaveMajorant_def, le_iInf_iff]

/-- `leastConcaveMajorant f` majorizes `ENNReal.ofReal ∘ f` on `Set.Ici 0`. -/
theorem le_leastConcaveMajorant {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (f t) ≤ leastConcaveMajorant f t :=
  le_leastConcaveMajorant_iff.mpr fun _ _ hfH ↦ ENNReal.ofReal_le_ofReal (hfH t ht)

/-- Every star-shaped majorant `H` of `ENNReal.ofReal ∘ f` on `Set.Ici 0` bounds
`leastStarMajorant f` above. -/
theorem leastStarMajorant_le {f : ℝ → ℝ} {H : ℝ → ℝ≥0∞} (hH : IsStarShapedOn (Set.Ici 0) H)
    (hfH : ∀ u ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (f u) ≤ H u) (t : ℝ) :
    leastStarMajorant f t ≤ H t :=
  iInf₂_le_of_le H hH (iInf_le _ hfH)

/-- Universal lower bound characterization for `leastStarMajorant`. -/
theorem le_leastStarMajorant_iff {f : ℝ → ℝ} {t : ℝ} {c : ℝ≥0∞} :
    c ≤ leastStarMajorant f t ↔
      ∀ H : ℝ → ℝ≥0∞, IsStarShapedOn (Set.Ici 0) H →
        (∀ u ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (f u) ≤ H u) → c ≤ H t := by
  simp only [leastStarMajorant_def, le_iInf_iff]

/-- `leastStarMajorant f` majorizes `ENNReal.ofReal ∘ f` on `Set.Ici 0`. -/
theorem le_leastStarMajorant {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (f t) ≤ leastStarMajorant f t :=
  le_leastStarMajorant_iff.mpr fun _ _ hfH ↦ hfH t ht

@[simp, grind =]
theorem leastConcaveMajorant_zero_fun (t : ℝ) :
    leastConcaveMajorant (0 : ℝ → ℝ) t = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using leastConcaveMajorant_le (f := (0 : ℝ → ℝ)) (H := (0 : ℝ → ℝ))
    (concaveOn_const 0 (convex_Ici 0)) (fun _ _ ↦ le_rfl) t

@[simp, grind =]
theorem leastStarMajorant_zero_fun (t : ℝ) :
    leastStarMajorant (0 : ℝ → ℝ) t = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using leastStarMajorant_le (f := (0 : ℝ → ℝ)) (H := (0 : ℝ → ℝ≥0∞))
    (isStarShapedOn_const ((convex_Ici (0 : ℝ)).starConvex (Set.mem_Ici.mpr le_rfl)) 0)
    (fun _ _ ↦ by simp) t

/-- Evaluation of `leastStarMajorant f` at `0`: `leastStarMajorant f 0 = ENNReal.ofReal (f 0)`. -/
@[simp, grind =]
theorem leastStarMajorant_zero (f : ℝ → ℝ) :
    leastStarMajorant f 0 = ENNReal.ofReal (f 0) := by
  classical
  refine le_antisymm ?_ (le_leastStarMajorant le_rfl)
  let H₀ : ℝ → ℝ≥0∞ := fun u ↦ if u = 0 then ENNReal.ofReal (f 0) else ⊤
  have hH₀_star : IsStarShapedOn (Set.Ici 0) H₀ := by
    refine ⟨fun x hx η hη ↦ mul_nonneg hη.1 hx, fun x _ η hη ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      simpa [H₀] using mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hη.2)
    · by_cases hη0 : η = 0
      · subst hη0; simp [H₀]
      · have hmul : η * x ≠ 0 := mul_ne_zero hη0 hx0
        simp [H₀, hx0, hmul]
  have hH₀_maj : ∀ u ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (f u) ≤ H₀ u := fun u _ ↦ by
    by_cases hu : u = 0
    · simp [H₀, hu]
    · simp [H₀, hu]
  simpa [H₀] using leastStarMajorant_le hH₀_star hH₀_maj 0

/-- Real-valued evaluation of `leastStarMajorant f 0` when `0 ≤ f 0`. -/
theorem toReal_leastStarMajorant_zero {f : ℝ → ℝ} (hf0 : 0 ≤ f 0) :
    (leastStarMajorant f 0).toReal = f 0 := by
  rw [leastStarMajorant_zero, ENNReal.toReal_ofReal hf0]

/-- Sharper comparison: `leastStarMajorant f t ≤ leastConcaveMajorant f t` whenever `0 ≤ f 0`. -/
theorem leastStarMajorant_le_leastConcaveMajorant_of_zero_nonneg {f : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (t : ℝ) : leastStarMajorant f t ≤ leastConcaveMajorant f t := by
  refine le_leastConcaveMajorant_iff.mpr fun H hH hfH ↦ ?_
  have hH0 : 0 ≤ H 0 := hf0.trans (hfH 0 (Set.mem_Ici.mpr le_rfl))
  exact leastStarMajorant_le (ConcaveOn.isStarShapedOn_ofReal hH (Set.mem_Ici.mpr le_rfl) hH0)
    (fun u hu ↦ ENNReal.ofReal_le_ofReal (hfH u hu)) t

/-- Order comparison: for any `f` nonnegative on `Set.Ici 0`,
`leastStarMajorant f t ≤ leastConcaveMajorant f t` for all `t : ℝ`. -/
theorem leastStarMajorant_le_leastConcaveMajorant {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u) (t : ℝ) :
    leastStarMajorant f t ≤ leastConcaveMajorant f t :=
  leastStarMajorant_le_leastConcaveMajorant_of_zero_nonneg (hf 0 (Set.mem_Ici.mpr le_rfl)) t

private lemma concaveOn_Ici_affine (a b : ℝ) : ConcaveOn ℝ (Set.Ici 0) (fun u ↦ a * u + b) := by
  refine ⟨convex_Ici 0, fun x _ y _ θ₁ θ₂ _ _ hθ ↦ ?_⟩
  simp only [smul_eq_mul]
  have heq : θ₁ * (a * x + b) + θ₂ * (a * y + b) = a * (θ₁ * x + θ₂ * y) + (θ₁ + θ₂) * b := by
    ring
  rw [heq, hθ, one_mul]

/-- Affine majorant bound: if `f u ≤ a * u + b` for all `u ∈ Set.Ici (0 : ℝ)`, then
`leastConcaveMajorant f t ≤ ENNReal.ofReal (a * t + b)` for all `t : ℝ`. -/
theorem leastConcaveMajorant_le_affine {f : ℝ → ℝ} {a b : ℝ}
    (hle : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ a * u + b) (t : ℝ) :
    leastConcaveMajorant f t ≤ ENNReal.ofReal (a * t + b) :=
  leastConcaveMajorant_le (concaveOn_Ici_affine a b) hle t

/-- **Explicit supremum formula for `leastStarMajorant`**: for every `f : ℝ → ℝ` and `t > 0`,
`leastStarMajorant f t = ⨆ u ∈ Set.Ici t, ENNReal.ofReal (t * f u / u)`. -/
theorem leastStarMajorant_eq_iSup {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    leastStarMajorant f t = ⨆ u ∈ Set.Ici t, ENNReal.ofReal (t * f u / u) := by
  classical
  refine le_antisymm ?_ ?_
  · let G : ℝ → ℝ≥0∞ := fun x ↦
      if x ≤ 0 then ENNReal.ofReal (f 0) else ⨆ u ∈ Set.Ici x, ENNReal.ofReal (x * f u / u)
    have hG_star : IsStarShapedOn (Set.Ici 0) G := by
      refine ⟨fun x hx η hη ↦ mul_nonneg hη.1 hx, fun x hx η hη ↦ ?_⟩
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp only [mul_zero, le_refl, ↓reduceIte, G]
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hη.2)
      · have hnotx : ¬ x ≤ 0 := not_le.mpr hxpos
        rcases eq_or_lt_of_le hη.1 with rfl | hηpos
        · simp [G, hnotx]
        · have hηxpos : 0 < η * x := mul_pos hηpos hxpos
          simp only [G, hnotx, not_le.mpr hηxpos, ↓reduceIte, ENNReal.mul_iSup]
          refine iSup₂_le fun u hu ↦ ?_
          have hux : η * x ≤ u :=
            (mul_le_of_le_one_left hxpos.le hη.2).trans (Set.mem_Ici.mp hu)
          have hmul : ENNReal.ofReal η * ENNReal.ofReal (x * f u / u) =
              ENNReal.ofReal ((η * x) * f u / u) := by
            rw [← ENNReal.ofReal_mul hη.1]
            congr 1; ring
          rw [hmul]
          exact le_iSup₂ (f := fun v (_ : v ∈ Set.Ici (η * x)) ↦
            ENNReal.ofReal ((η * x) * f v / v)) u hux
    have hG_maj : ∀ u ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (f u) ≤ G u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hupos
      · simp [G]
      · simp only [G, not_le.mpr hupos, ↓reduceIte]
        refine le_iSup₂_of_le u (Set.mem_Ici.mpr le_rfl) ?_
        rw [mul_comm u, mul_div_cancel_right₀ _ hupos.ne']
    have hle := leastStarMajorant_le hG_star hG_maj t
    simpa [G, not_le.mpr ht] using hle
  · refine iSup₂_le fun u hu ↦ le_leastStarMajorant_iff.mpr fun H hH hfH ↦ ?_
    have hupos : 0 < u := lt_of_lt_of_le ht hu
    have hη₀ : 0 ≤ t / u := div_nonneg ht.le hupos.le
    have hη₁ : t / u ≤ 1 := (div_le_one hupos).mpr hu
    have hdiv : ENNReal.ofReal (t * f u / u) = ENNReal.ofReal (t / u) * ENNReal.ofReal (f u) := by
      rw [← ENNReal.ofReal_mul hη₀, div_mul_eq_mul_div]
    calc
      ENNReal.ofReal (t * f u / u) = ENNReal.ofReal (t / u) * ENNReal.ofReal (f u) := hdiv
      _ ≤ ENNReal.ofReal (t / u) * H u :=
          mul_le_mul_of_nonneg_left (hfH u hupos.le) bot_le
      _ ≤ H (t / u * u) := hH.le_mul hupos.le hη₀ hη₁
      _ = H t := by rw [div_mul_cancel₀ t hupos.ne']

/-- Factored supremum formula for `leastStarMajorant` at `t > 0`. -/
theorem leastStarMajorant_eq_ofReal_mul_iSup {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    leastStarMajorant f t = ENNReal.ofReal t * ⨆ u ∈ Set.Ici t, ENNReal.ofReal (f u / u) := by
  rw [leastStarMajorant_eq_iSup ht, ENNReal.mul_iSup]
  refine iSup_congr fun u ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul ht.le, mul_div_assoc']

/-- Pointwise monotonicity of `leastStarMajorant` in `f` on `Set.Ici 0`. -/
theorem leastStarMajorant_mono {f g : ℝ → ℝ} (hle : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ g u) (t : ℝ) :
    leastStarMajorant f t ≤ leastStarMajorant g t :=
  le_leastStarMajorant_iff.mpr fun _ hH hgH ↦
    leastStarMajorant_le hH (fun u hu ↦ (ENNReal.ofReal_le_ofReal (hle u hu)).trans (hgH u hu)) t

/-- Pointwise monotonicity of `leastConcaveMajorant` in `f` on `Set.Ici 0`. -/
theorem leastConcaveMajorant_mono {f g : ℝ → ℝ} (hle : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ g u) (t : ℝ) :
    leastConcaveMajorant f t ≤ leastConcaveMajorant g t :=
  le_leastConcaveMajorant_iff.mpr fun _ hH hgH ↦
    leastConcaveMajorant_le hH (fun u hu ↦ (hle u hu).trans (hgH u hu)) t

/-- Congruence of `leastStarMajorant` under pointwise equality on `Set.Ici 0`. -/
theorem leastStarMajorant_congr {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) (t : ℝ) :
    leastStarMajorant f t = leastStarMajorant g t :=
  le_antisymm (leastStarMajorant_mono (fun _ hu ↦ (hfg hu).le) t)
    (leastStarMajorant_mono (fun _ hu ↦ (hfg hu).ge) t)

/-- Congruence of `leastConcaveMajorant` under pointwise equality on `Set.Ici 0`. -/
theorem leastConcaveMajorant_congr {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) (t : ℝ) :
    leastConcaveMajorant f t = leastConcaveMajorant g t :=
  le_antisymm (leastConcaveMajorant_mono (fun _ hu ↦ (hfg hu).le) t)
    (leastConcaveMajorant_mono (fun _ hu ↦ (hfg hu).ge) t)

/-- The least star-shaped majorant `leastStarMajorant f` is itself star-shaped on `Set.Ici 0`. -/
theorem isStarShapedOn_leastStarMajorant (f : ℝ → ℝ) :
    IsStarShapedOn (Set.Ici 0) (leastStarMajorant f) :=
  ⟨fun _ hx _ hη ↦ mul_nonneg hη.1 hx, fun x hx _ hη ↦ le_leastStarMajorant_iff.mpr fun _ hH hfH ↦
    (mul_le_mul_of_nonneg_left (leastStarMajorant_le hH hfH x) bot_le).trans
      (hH.le_mul hx hη.1 hη.2)⟩

end MajorantDefs

/-! ### 3. Monotonicity, Three-Slope Argument, Finiteness, and Concavity -/

section MonotonicityAndConcavity

/-- **Three-slope monotonicity**: any nonnegative concave function `H : ℝ → ℝ` on `Set.Ici 0` is
monotone nondecreasing on `Set.Ici 0`. -/
theorem monotoneOn_of_concaveOn_nonneg {H : ℝ → ℝ} (hH : ConcaveOn ℝ (Set.Ici 0) H)
    (hnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u) : MonotoneOn H (Set.Ici 0) := by
  intro x hx y hy hxy
  by_contra hlt
  push Not at hlt
  have hx_lt_y : x < y := lt_of_le_of_ne hxy fun hEq ↦ hlt.ne (congrArg H hEq.symm)
  let m : ℝ := (H y - H x) / (y - x)
  have hm_neg : m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hx_lt_y)
  have hm_pos : 0 < -m := neg_pos.mpr hm_neg
  have hHy : 0 ≤ H y := hnn y hy
  let z : ℝ := y + (H y + 1) / (-m)
  have hy_lt_z : y < z := lt_add_of_pos_right y (by positivity)
  have hz : z ∈ Set.Ici (0 : ℝ) := le_trans hy hy_lt_z.le
  have hslope := hH.slope_anti_adjacent hx hz hx_lt_y hy_lt_z
  have hzy : 0 < z - y := sub_pos.mpr hy_lt_z
  have hHz_le : H z - H y ≤ m * (z - y) := (div_le_iff₀ hzy).mp hslope
  have hmul : m * (z - y) = -(H y + 1) := by
    dsimp [z]
    rw [add_sub_cancel_left]
    field_simp [hm_neg.ne]
  have hHz_lt : H z < 0 := by linarith [hHz_le, hmul]
  exact absurd (hnn z hz) (not_le.mpr hHz_lt)

/-- For any `f : ℝ → ℝ` nonnegative on `Set.Ici 0`, `leastConcaveMajorant f` is monotone
nondecreasing on `Set.Ici 0`. -/
theorem monotoneOn_leastConcaveMajorant {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u) :
    MonotoneOn (leastConcaveMajorant f) (Set.Ici 0) := by
  intro x hx y hy hxy
  refine le_leastConcaveMajorant_iff.mpr fun H hH hfH ↦ ?_
  have hH_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u := fun u hu ↦ (hf u hu).trans (hfH u hu)
  have hH_mono := monotoneOn_of_concaveOn_nonneg hH hH_nn
  exact (leastConcaveMajorant_le hH hfH x).trans (ENNReal.ofReal_le_ofReal (hH_mono hx hy hxy))

/-- If `f : ℝ → ℝ` is monotone nondecreasing on `Set.Ici 0`, then `leastStarMajorant f` is
monotone nondecreasing on `Set.Ici 0`. -/
theorem monotoneOn_leastStarMajorant {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (leastStarMajorant f) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [leastStarMajorant_zero]
    exact (ENNReal.ofReal_le_ofReal (hf hx hy hxy)).trans (le_leastStarMajorant hy)
  · have hypos : 0 < y := hxpos.trans hlt
    rw [leastStarMajorant_eq_iSup hxpos, leastStarMajorant_eq_iSup hypos]
    refine iSup₂_le fun u hu ↦ ?_
    have hux : x ≤ u := hu
    have hupos : 0 < u := hxpos.trans_le hux
    rcases le_or_gt (f u) 0 with hfu | hfu
    · have hneg : x * f u / u ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxpos.le hfu) hupos.le
      rw [ENNReal.ofReal_of_nonpos hneg]
      exact bot_le
    · rcases le_or_gt y u with hyu | huy
      · refine le_iSup₂_of_le u hyu (ENNReal.ofReal_le_ofReal ?_)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hfu.le) hupos.le
      · refine le_iSup₂_of_le y (Set.mem_Ici.mpr le_rfl) (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_comm y, mul_div_cancel_right₀ _ hypos.ne']
        have hxu : x / u ≤ 1 := (div_le_one hupos).mpr hux
        have h1 : x * f u / u ≤ f u := by
          rw [← div_mul_eq_mul_div]
          exact mul_le_of_le_one_left hfu.le hxu
        exact h1.trans (hf (hxpos.le.trans hux) hy huy.le)

/-- Finiteness of `leastConcaveMajorant f t` is equivalent to the existence of at least one
concave majorant of `f` on `Set.Ici 0`. -/
theorem leastConcaveMajorant_ne_top_iff_exists {f : ℝ → ℝ} {t : ℝ} :
    leastConcaveMajorant f t ≠ ⊤ ↔
      ∃ H : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) H ∧ ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u := by
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    have htop : leastConcaveMajorant f t = ⊤ := by
      rw [leastConcaveMajorant_def]
      refine iInf_eq_top.mpr fun H ↦ iInf_eq_top.mpr fun hH ↦ iInf_eq_top.mpr fun hfH ↦ ?_
      obtain ⟨u, hu, hlt⟩ := hno H hH
      exact absurd (hfH u hu) (not_le.mpr hlt)
    exact hne htop
  · rintro ⟨H, hH, hfH⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (leastConcaveMajorant_le hH hfH t)

/-- **Finiteness dichotomy**: if `leastConcaveMajorant f t₀ ≠ ⊤` at some `t₀ : ℝ`, then
`leastConcaveMajorant f t ≠ ⊤` for all `t : ℝ`. -/
theorem leastConcaveMajorant_ne_top_of_ne_top {f : ℝ → ℝ} {t₀ : ℝ}
    (h : leastConcaveMajorant f t₀ ≠ ⊤) (t : ℝ) :
    leastConcaveMajorant f t ≠ ⊤ :=
  leastConcaveMajorant_ne_top_iff_exists.mpr (leastConcaveMajorant_ne_top_iff_exists.mp h)

/-- Lower bound for the real-valued envelope: whenever `leastConcaveMajorant f t ≠ ⊤` and `0 ≤ t`,
`f t ≤ (leastConcaveMajorant f t).toReal`. -/
theorem le_toReal_leastConcaveMajorant {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hne : leastConcaveMajorant f t ≠ ⊤) :
    f t ≤ (leastConcaveMajorant f t).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hne).mp (le_leastConcaveMajorant ht)

/-- Upper bound for the real-valued envelope against any concave majorant `H` with `0 ≤ H t`. -/
theorem toReal_leastConcaveMajorant_le {f H : ℝ → ℝ} (hH : ConcaveOn ℝ (Set.Ici 0) H)
    (hfH : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u) {t : ℝ} (hHt : 0 ≤ H t) :
    (leastConcaveMajorant f t).toReal ≤ H t :=
  ENNReal.toReal_le_of_le_ofReal hHt (leastConcaveMajorant_le hH hfH t)

/-- **Concavity of the real-valued least concave majorant**: when `f` is nonnegative on
`Set.Ici 0` and finite at some `t₀ ∈ Set.Ici 0`, `fun t ↦ (leastConcaveMajorant f t).toReal`
is concave on `Set.Ici 0`. -/
theorem concaveOn_toReal_leastConcaveMajorant {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u)
    (ht₀ : ∃ t₀ ∈ Set.Ici (0 : ℝ), leastConcaveMajorant f t₀ ≠ ⊤) :
    ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (leastConcaveMajorant f t).toReal) := by
  obtain ⟨t₀, -, hne₀⟩ := ht₀
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let C : ℝ → ℝ := fun t ↦ (leastConcaveMajorant f t).toReal
  have hne_z : leastConcaveMajorant f (a * x + b * y) ≠ ⊤ :=
    leastConcaveMajorant_ne_top_of_ne_top hne₀ (a * x + b * y)
  refine (ENNReal.ofReal_le_iff_le_toReal hne_z).mp
    (le_leastConcaveMajorant_iff.mpr fun H hH hfH ↦ ?_)
  have hCx : C x ≤ H x := toReal_leastConcaveMajorant_le hH hfH ((hf x hx).trans (hfH x hx))
  have hCy : C y ≤ H y := toReal_leastConcaveMajorant_le hH hfH ((hf y hy).trans (hfH y hy))
  have hHconc := hH.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hHconc
  exact ENNReal.ofReal_le_ofReal ((add_le_add (mul_le_mul_of_nonneg_left hCx ha)
    (mul_le_mul_of_nonneg_left hCy hb)).trans hHconc)

/-- Combined characterization: for `f` nonnegative on `Set.Ici 0` with `leastConcaveMajorant f`
finite at some `t₀ ∈ Set.Ici 0`, `fun t ↦ (leastConcaveMajorant f t).toReal` is the pointwise
least concave majorant of `f` on `Set.Ici 0`. -/
theorem isLeast_toReal_leastConcaveMajorant {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u)
    (ht₀ : ∃ t₀ ∈ Set.Ici (0 : ℝ), leastConcaveMajorant f t₀ ≠ ⊤) :
    ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (leastConcaveMajorant f t).toReal) ∧
      (∀ u ∈ Set.Ici (0 : ℝ), f u ≤ (leastConcaveMajorant f u).toReal) ∧
      (∀ H : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) H → (∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u) →
        ∀ u ∈ Set.Ici (0 : ℝ), (leastConcaveMajorant f u).toReal ≤ H u) := by
  obtain ⟨t₀, ht₀, hne₀⟩ := ht₀
  refine ⟨concaveOn_toReal_leastConcaveMajorant hf ⟨t₀, ht₀, hne₀⟩, fun u hu ↦ ?_,
    fun H hH hfH u hu ↦ ?_⟩
  · exact le_toReal_leastConcaveMajorant hu (leastConcaveMajorant_ne_top_of_ne_top hne₀ u)
  · exact toReal_leastConcaveMajorant_le hH hfH ((hf u hu).trans (hfH u hu))

/-- Interior continuity: for `f` nonnegative on `Set.Ici 0` with `leastConcaveMajorant f` finite
at some `t₀ ∈ Set.Ici 0`, `fun t ↦ (leastConcaveMajorant f t).toReal` is continuous on
`Set.Ioi 0`. -/
theorem continuousOn_toReal_leastConcaveMajorant_Ioi {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u)
    (ht₀ : ∃ t₀ ∈ Set.Ici (0 : ℝ), leastConcaveMajorant f t₀ ≠ ⊤) :
    ContinuousOn (fun t ↦ (leastConcaveMajorant f t).toReal) (Set.Ioi 0) :=
  ((concaveOn_toReal_leastConcaveMajorant hf ht₀).subset
    Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi

/-- Any nonnegative concave function `H : ℝ → ℝ` on `Set.Ici 0` is subadditive on `Set.Ici 0`. -/
theorem concaveOn_add_le_of_nonneg {H : ℝ → ℝ} (hH : ConcaveOn ℝ (Set.Ici 0) H)
    (hnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    H (x + y) ≤ H x + H y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hsum0 | hsum_pos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; rw [add_zero]
    linarith [hnn 0 (Set.mem_Ici.mpr le_rfl)]
  · have hx_conc := hH.2 (add_nonneg hx hy) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg hx hsum_pos.le) (div_nonneg hy hsum_pos.le)
      (by rw [← add_div, div_self hsum_pos.ne'])
    have hy_conc := hH.2 (add_nonneg hx hy) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg hy hsum_pos.le) (div_nonneg hx hsum_pos.le)
      (by rw [← add_div, add_comm, div_self hsum_pos.ne'])
    simp only [smul_eq_mul] at hx_conc hy_conc
    have hax : x / (x + y) * (x + y) + y / (x + y) * 0 = x := by
      rw [mul_zero, add_zero, div_mul_cancel₀ _ hsum_pos.ne']
    have hay : y / (x + y) * (x + y) + x / (x + y) * 0 = y := by
      rw [mul_zero, add_zero, div_mul_cancel₀ _ hsum_pos.ne']
    rw [hax] at hx_conc
    rw [hay] at hy_conc
    have hcoeff : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hsum_pos.ne']
    have hsum := add_le_add hx_conc hy_conc
    have hring : (x / (x + y) * H (x + y) + y / (x + y) * H 0) +
        (y / (x + y) * H (x + y) + x / (x + y) * H 0) =
        (x / (x + y) + y / (x + y)) * (H (x + y) + H 0) := by ring
    rw [hring, hcoeff, one_mul] at hsum
    linarith [hnn 0 (Set.mem_Ici.mpr le_rfl)]

/-- Subadditivity in `t`: for `f` nonnegative on `Set.Ici 0` and `0 ≤ x`, `0 ≤ y`,
`leastConcaveMajorant f (x + y) ≤ leastConcaveMajorant f x + leastConcaveMajorant f y`. -/
theorem leastConcaveMajorant_add_le_of_nonneg {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    leastConcaveMajorant f (x + y) ≤ leastConcaveMajorant f x + leastConcaveMajorant f y := by
  rcases eq_or_ne (leastConcaveMajorant f x) ⊤ with htopx | hnex
  · simp [htopx]
  rcases eq_or_ne (leastConcaveMajorant f y) ⊤ with htopy | hney
  · simp [htopy]
  have hne_sum : leastConcaveMajorant f (x + y) ≠ ⊤ :=
    leastConcaveMajorant_ne_top_of_ne_top hnex (x + y)
  have hconc := concaveOn_toReal_leastConcaveMajorant hf ⟨x, hx, hnex⟩
  have hsub := concaveOn_add_le_of_nonneg hconc (fun _ _ ↦ ENNReal.toReal_nonneg) hx hy
  rw [← ENNReal.ofReal_toReal hne_sum, ← ENNReal.ofReal_toReal hnex, ← ENNReal.ofReal_toReal hney,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hsub

private lemma leastConcaveMajorant_smul_le {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (t : ℝ) :
    leastConcaveMajorant (c • f) t ≤ ENNReal.ofReal c * leastConcaveMajorant f t := by
  have hc0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  rw [← inv_inv (ENNReal.ofReal c), ← ENNReal.mul_le_iff_le_inv
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hc0)]
  refine le_leastConcaveMajorant_iff.mpr fun H hH hfH ↦ ?_
  refine (ENNReal.mul_le_iff_le_inv (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr hc0)).mpr ?_
  rw [inv_inv, ← ENNReal.ofReal_mul hc.le]
  exact leastConcaveMajorant_le (hH.smul hc.le)
    (fun u hu ↦ mul_le_mul_of_nonneg_left (hfH u hu) hc.le) t

/-- Nonnegative homogeneity of `leastConcaveMajorant` in `f`: for `0 ≤ c`,
`leastConcaveMajorant (c • f) t = ENNReal.ofReal c * leastConcaveMajorant f t`. -/
theorem leastConcaveMajorant_smul {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) (t : ℝ) :
    leastConcaveMajorant (c • f) t = ENNReal.ofReal c * leastConcaveMajorant f t := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul, leastConcaveMajorant_zero_fun, ENNReal.ofReal_zero, zero_mul]
  · refine le_antisymm (leastConcaveMajorant_smul_le hcpos f t) ?_
    have hback := leastConcaveMajorant_smul_le (inv_pos.mpr hcpos) (c • f) t
    rw [inv_smul_smul₀ hcpos.ne', ENNReal.ofReal_inv_of_pos hcpos] at hback
    exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_ne_zero_iff.mpr hcpos)
      ENNReal.ofReal_ne_top).mpr hback

private lemma leastStarMajorant_smul_le {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (t : ℝ) :
    leastStarMajorant (c • f) t ≤ ENNReal.ofReal c * leastStarMajorant f t := by
  have hc0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  rw [← inv_inv (ENNReal.ofReal c), ← ENNReal.mul_le_iff_le_inv
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hc0)]
  refine le_leastStarMajorant_iff.mpr fun H hH hfH ↦ ?_
  refine (ENNReal.mul_le_iff_le_inv (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr hc0)).mpr ?_
  rw [inv_inv]
  refine leastStarMajorant_le (hH.smul _) (fun u hu ↦ ?_) t
  change ENNReal.ofReal (c * f u) ≤ ENNReal.ofReal c * H u
  rw [ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_of_nonneg_left (hfH u hu) bot_le

/-- Nonnegative homogeneity of `leastStarMajorant` in `f`: for `0 ≤ c`,
`leastStarMajorant (c • f) t = ENNReal.ofReal c * leastStarMajorant f t`. -/
theorem leastStarMajorant_smul {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) (t : ℝ) :
    leastStarMajorant (c • f) t = ENNReal.ofReal c * leastStarMajorant f t := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul, leastStarMajorant_zero_fun, ENNReal.ofReal_zero, zero_mul]
  · refine le_antisymm (leastStarMajorant_smul_le hcpos f t) ?_
    have hback := leastStarMajorant_smul_le (inv_pos.mpr hcpos) (c • f) t
    rw [inv_smul_smul₀ hcpos.ne', ENNReal.ofReal_inv_of_pos hcpos] at hback
    exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_ne_zero_iff.mpr hcpos)
      ENNReal.ofReal_ne_top).mpr hback

/-- Subadditivity of `leastConcaveMajorant` in the function:
`leastConcaveMajorant (f + g) t ≤ leastConcaveMajorant f t + leastConcaveMajorant g t`. -/
theorem leastConcaveMajorant_add_le_add (f g : ℝ → ℝ) (t : ℝ) :
    leastConcaveMajorant (f + g) t ≤ leastConcaveMajorant f t + leastConcaveMajorant g t := by
  rw [leastConcaveMajorant_def, leastConcaveMajorant_def]
  refine ENNReal.le_iInf_add_iInf fun H₁ H₂ ↦ ?_
  refine ENNReal.le_iInf₂_add_iInf₂ fun hH₁ hfH₁ hH₂ hfH₂ ↦ ?_
  exact (leastConcaveMajorant_le (hH₁.add hH₂)
    (fun u hu ↦ add_le_add (hfH₁ u hu) (hfH₂ u hu)) t).trans ENNReal.ofReal_add_le

/-- Subadditivity of `leastStarMajorant` in the function:
`leastStarMajorant (f + g) t ≤ leastStarMajorant f t + leastStarMajorant g t`. -/
theorem leastStarMajorant_add_le_add (f g : ℝ → ℝ) (t : ℝ) :
    leastStarMajorant (f + g) t ≤ leastStarMajorant f t + leastStarMajorant g t := by
  rw [leastStarMajorant_def, leastStarMajorant_def]
  refine ENNReal.le_iInf_add_iInf fun H₁ H₂ ↦ ?_
  refine ENNReal.le_iInf₂_add_iInf₂ fun hH₁ hfH₁ hH₂ hfH₂ ↦ ?_
  exact leastStarMajorant_le (hH₁.add hH₂)
    (fun u hu ↦ ENNReal.ofReal_add_le.trans (add_le_add (hfH₁ u hu) (hfH₂ u hu))) t

/-- Fixed-point property: if `f` is concave on `Set.Ici 0`, then
`leastConcaveMajorant f t = ENNReal.ofReal (f t)` for every `t ≥ 0`. -/
theorem leastConcaveMajorant_eq_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {t : ℝ} (ht : 0 ≤ t) : leastConcaveMajorant f t = ENNReal.ofReal (f t) :=
  le_antisymm (leastConcaveMajorant_le hf (fun _ _ ↦ le_rfl) t) (le_leastConcaveMajorant ht)

/-- Real-valued fixed-point property: if `f` is concave on `Set.Ici 0`, `0 ≤ t`, and `0 ≤ f t`,
then `(leastConcaveMajorant f t).toReal = f t`. -/
theorem toReal_leastConcaveMajorant_eq_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {t : ℝ} (ht : 0 ≤ t) (hft : 0 ≤ f t) :
    (leastConcaveMajorant f t).toReal = f t := by
  rw [leastConcaveMajorant_eq_of_concaveOn hf ht, ENNReal.toReal_ofReal hft]

end MonotonicityAndConcavity

/-! ### 4. Concrete Blowup, Separation, and Sharpness Witnesses -/

section Witnesses

/-- Superlinear blowup witness for star-shaped majorants: for `f(u) = u ^ 2` and any `t > 0`,
`leastStarMajorant (fun u ↦ u ^ 2) t = ⊤`. -/
theorem leastStarMajorant_sq_eq_top {t : ℝ} (ht : 0 < t) :
    leastStarMajorant (fun u : ℝ ↦ u ^ 2) t = ⊤ := by
  rw [leastStarMajorant_eq_iSup ht]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let u : ℝ := max t ((r : ℝ) / t + 1)
  have hut : t ≤ u := le_max_left _ _
  have hu_pos : 0 < u := lt_of_lt_of_le ht hut
  have hu_ge : (r : ℝ) / t + 1 ≤ u := le_max_right _ _
  have hmul : (r : ℝ) ≤ t * u ^ 2 / u := by
    have heq : t * u ^ 2 / u = t * u := by field_simp [hu_pos.ne']
    rw [heq]
    have hr_le : (r : ℝ) ≤ t * ((r : ℝ) / t + 1) := by
      have : t * ((r : ℝ) / t + 1) = (r : ℝ) + t := by field_simp [ht.ne']
      linarith
    exact hr_le.trans (mul_le_mul_of_nonneg_left hu_ge ht.le)
  have hle_ofReal : (r : ℝ≥0∞) ≤ ENNReal.ofReal (t * u ^ 2 / u) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hmul
  exact hle_ofReal.trans (le_iSup₂ (f := fun v (_ : v ∈ Set.Ici t) ↦
    ENNReal.ofReal (t * v ^ 2 / v)) u hut)

/-- Superlinear blowup witness for concave majorants: `leastConcaveMajorant (fun u ↦ u ^ 2) t = ⊤`
for every `t : ℝ` (including `t = 0`). -/
theorem leastConcaveMajorant_sq_eq_top (t : ℝ) :
    leastConcaveMajorant (fun u : ℝ ↦ u ^ 2) t = ⊤ := by
  by_contra hne
  have h1 : leastConcaveMajorant (fun u : ℝ ↦ u ^ 2) 1 ≠ ⊤ :=
    leastConcaveMajorant_ne_top_of_ne_top hne 1
  have hle := leastStarMajorant_le_leastConcaveMajorant (f := fun u : ℝ ↦ u ^ 2)
    (fun u _ ↦ sq_nonneg u) 1
  rw [leastStarMajorant_sq_eq_top zero_lt_one, top_le_iff] at hle
  exact h1 hle

private theorem leastStarMajorant_lt_leastConcaveMajorant_witness :
    let f : ℝ → ℝ := fun t ↦ if t < 1 then 0 else if t < 3 then 1 else 2
    (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u) ∧
      MonotoneOn f (Set.Ici 0) ∧
      f 0 = 0 ∧
      leastStarMajorant f 2 = ENNReal.ofReal (4 / 3) ∧
      leastConcaveMajorant f 2 = ENNReal.ofReal (3 / 2) ∧
      leastStarMajorant f 2 < leastConcaveMajorant f 2 := by
  intro f
  have hf_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u := fun u _ ↦ by
    dsimp [f]; split_ifs <;> norm_num
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    intro x _ y _ hxy
    dsimp [f]; split_ifs <;> linarith
  have hf0 : f 0 = 0 := by norm_num [f]
  have hS : leastStarMajorant f 2 = ENNReal.ofReal (4 / 3) := by
    rw [leastStarMajorant_eq_iSup (by norm_num)]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      have hu2 : 2 ≤ u := hu
      dsimp [f]
      split_ifs with h1
      · linarith
      · have hle : 2 * (1 : ℝ) / u ≤ 1 := by
          rw [mul_one, div_le_one (by linarith)]; exact hu2
        linarith
      · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · have hf3 : f 3 = 2 := by norm_num [f]
      have hle := le_iSup₂ (f := fun u (_ : u ∈ Set.Ici (2 : ℝ)) ↦
        ENNReal.ofReal (2 * f u / u)) 3 (by norm_num)
      rw [hf3] at hle
      simpa only [show (2 : ℝ) * 2 / 3 = 4 / 3 by norm_num] using hle
  have hC : leastConcaveMajorant f 2 = ENNReal.ofReal (3 / 2) := by
    refine le_antisymm ?_ ?_
    · let H₀ : ℝ → ℝ := fun t ↦ min t (min ((t + 1) / 2) 2)
      have haff2 : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (1 / 2 : ℝ) * t + (1 / 2)) :=
        concaveOn_Ici_affine (1 / 2) (1 / 2)
      have hH₀_conc : ConcaveOn ℝ (Set.Ici 0) H₀ := by
        refine (concaveOn_id (convex_Ici 0)).inf ((haff2.congr fun t _ ↦ by ring).inf
          (concaveOn_const 2 (convex_Ici 0)))
      have hH₀_maj : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H₀ u := fun u hu ↦ by
        have hu0 : 0 ≤ u := hu
        dsimp [f, H₀]
        split_ifs with h1
        · exact le_min hu0 (le_min (by linarith) (by norm_num))
        · have hu1 : 1 ≤ u := not_lt.mp h1
          exact le_min hu1 (le_min (by linarith) (by norm_num))
        · exact le_min (by linarith) (le_min (by linarith) le_rfl)
      have hle := leastConcaveMajorant_le hH₀_conc hH₀_maj 2
      have hval : H₀ 2 = 3 / 2 := by dsimp [H₀]; norm_num
      rwa [hval] at hle
    · refine le_leastConcaveMajorant_iff.mpr fun H hH hfH ↦ ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ H 1 := by simpa [f] using hfH 1 (by norm_num)
      have h3 : 2 ≤ H 3 := by simpa [f] using hfH 3 (by norm_num)
      have hmid := hH.2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (3 : ℝ) ∈ Set.Ici 0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hmid
      rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num] at hmid
      linarith
  have hlt : leastStarMajorant f 2 < leastConcaveMajorant f 2 := by
    rw [hS, hC]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ⟨hf_nn, hf_mono, hf0, hS, hC, hlt⟩

/-- Sharpness witness for `monotoneOn_leastStarMajorant`: the nonnegative non-monotone indicator
`f t = if t = 0 then 1 else 0` satisfies `leastStarMajorant f 0 = 1 > 0 = leastStarMajorant f 1`,
so `leastStarMajorant f` is not monotone on `Set.Ici 0`. -/
theorem not_monotoneOn_leastStarMajorant_of_nonmonotone :
    let f : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
    (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u) ∧
      leastStarMajorant f 0 = 1 ∧
      leastStarMajorant f 1 = 0 ∧
      leastStarMajorant f 1 < leastStarMajorant f 0 ∧
      ¬ MonotoneOn (leastStarMajorant f) (Set.Ici 0) := by
  intro f
  have hf_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f u := fun u _ ↦ by
    dsimp [f]; split_ifs <;> norm_num
  have h0 : leastStarMajorant f 0 = 1 := by
    rw [leastStarMajorant_zero]
    norm_num [f]
  have h1 : leastStarMajorant f 1 = 0 := by
    rw [leastStarMajorant_eq_iSup zero_lt_one]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun u hu ↦ ?_
    have hu0 : u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
    simp [f, hu0]
  have hlt : leastStarMajorant f 1 < leastStarMajorant f 0 := by
    rw [h0, h1]; exact zero_lt_one
  have hnot : ¬ MonotoneOn (leastStarMajorant f) (Set.Ici 0) := fun hm ↦
    not_le_of_gt hlt (hm (Set.mem_Ici.mpr le_rfl) (by norm_num) (by norm_num))
  exact ⟨hf_nn, h0, h1, hlt, hnot⟩

/-- Sharpness witness for `concaveOn_toReal_leastConcaveMajorant`: nonnegativity of `f` on
`Set.Ici 0` cannot be dropped, because `f t = if t < 1 then -4 else 2` has a finite concave
majorant yet `(fun t ↦ (leastConcaveMajorant f t).toReal)` fails concavity at `(0, 1)`. -/
theorem not_concaveOn_toReal_leastConcaveMajorant_of_neg :
    let f : ℝ → ℝ := fun t ↦ if t < 1 then -4 else 2
    (∃ t₀ ∈ Set.Ici (0 : ℝ), leastConcaveMajorant f t₀ ≠ ⊤) ∧
      (leastConcaveMajorant f 0).toReal = 0 ∧
      (leastConcaveMajorant f (1 / 2)).toReal = 0 ∧
      (leastConcaveMajorant f 1).toReal = 2 ∧
      ¬ ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (leastConcaveMajorant f t).toReal) := by
  intro f
  let H : ℝ → ℝ := fun t ↦ min (-4 + 6 * t) 2
  have hH_conc : ConcaveOn ℝ (Set.Ici 0) H :=
    ((concaveOn_Ici_affine 6 (-4)).congr fun t _ ↦ by ring).inf (concaveOn_const 2 (convex_Ici 0))
  have hH_maj : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u := fun u hu ↦ by
    have hu0 : 0 ≤ u := hu
    dsimp [f, H]
    split_ifs
    · exact le_min (by linarith) (by norm_num)
    · exact le_min (by linarith) le_rfl
  have h0_eq : leastConcaveMajorant f 0 = 0 := by
    have hle := leastConcaveMajorant_le hH_conc hH_maj 0
    rw [show H 0 = -4 by dsimp [H]; norm_num] at hle
    exact le_antisymm (hle.trans (by norm_num)) bot_le
  have hhalf_eq : leastConcaveMajorant f (1 / 2) = 0 := by
    have hle := leastConcaveMajorant_le hH_conc hH_maj (1 / 2)
    rw [show H (1 / 2) = -1 by dsimp [H]; norm_num] at hle
    exact le_antisymm (hle.trans (by norm_num)) bot_le
  have h1_eq : leastConcaveMajorant f 1 = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := leastConcaveMajorant_le hH_conc hH_maj 1
      rw [show H 1 = 2 by dsimp [H]; norm_num] at hle
      simpa using hle
    · simpa [show f 1 = 2 by norm_num [f]] using
        le_leastConcaveMajorant (f := f) (by norm_num : (0 : ℝ) ≤ 1)
  have h0_toReal : (leastConcaveMajorant f 0).toReal = 0 := by simp [h0_eq]
  have hhalf_toReal : (leastConcaveMajorant f (1 / 2)).toReal = 0 := by rw [hhalf_eq]; simp
  have h1_toReal : (leastConcaveMajorant f 1).toReal = 2 := by simp [h1_eq]
  have hnot : ¬ ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (leastConcaveMajorant f t).toReal) := by
    intro hconc
    have hmid := hconc.2 (Set.mem_Ici.mpr le_rfl) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, h0_toReal, h1_toReal] at hmid
    rw [hhalf_toReal] at hmid; norm_num at hmid
  exact ⟨⟨0, Set.mem_Ici.mpr le_rfl, by simp [h0_eq]⟩, h0_toReal, hhalf_toReal, h1_toReal, hnot⟩

/-- Non-vacuity witness for finite non-affine concave evaluation: `f t = min t 1` is concave on
`Set.Ici 0`, so `leastConcaveMajorant f t = ENNReal.ofReal (min t 1)` and its `.toReal` value
recovers `min t 1` for all `t ≥ 0`. -/
theorem leastConcaveMajorant_min_one_eq :
    let f : ℝ → ℝ := fun t ↦ min t 1
    ConcaveOn ℝ (Set.Ici 0) f ∧
      (∀ t ∈ Set.Ici (0 : ℝ), leastConcaveMajorant f t = ENNReal.ofReal (min t 1)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), (leastConcaveMajorant f t).toReal = min t 1) := by
  intro f
  have hconc : ConcaveOn ℝ (Set.Ici 0) f :=
    (concaveOn_id (convex_Ici 0)).inf (concaveOn_const 1 (convex_Ici 0))
  refine ⟨hconc, fun t ht ↦ leastConcaveMajorant_eq_of_concaveOn hconc ht, fun t ht ↦ ?_⟩
  exact toReal_leastConcaveMajorant_eq_of_concaveOn hconc ht (le_min ht zero_le_one)

end Witnesses

end Real

end PaperLib
