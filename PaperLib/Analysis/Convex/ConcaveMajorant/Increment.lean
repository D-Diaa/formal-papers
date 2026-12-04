/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConcaveMajorant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended-Nonnegative Concave Majorants, Slope Calculus, and Increment Moduli

Extensions of `PaperLib.Analysis.Convex.ConcaveMajorant.Basic` to extended-nonnegative (`ℝ≥0∞`)
profiles, three-slope concavity criteria, concavity-preserving shift/composition/power operations,
and univariate increment moduli:

1. **Extended-nonnegative majorants (`PaperLib.Real.leastConcaveMajorantENN`,
   `PaperLib.Real.leastStarMajorantENN`)**: infima over nonnegative concave real majorants (`H ≥ 0`
   on `[0, ∞)` with `f ≤ ENNReal.ofReal ∘ H`) and star-shaped `ℝ≥0∞` majorants without
   `ENNReal.toReal ⊤ = 0` truncation; majorization, boundary evaluation at `0`, explicit supremum
   formula `PaperLib.Real.leastStarMajorantENN_eq_iSup`, coincidence with
   `PaperLib.Real.leastConcaveMajorant` and `PaperLib.Real.leastStarMajorant` on `[0, ∞)`-finite
   profiles, monotonicity, finiteness dichotomy, concavity and interior continuity of the `.toReal`
   envelope, and `⊤` blowup propagation.
2. **Three-slope characterization (`PaperLib.Real.concaveOn_iff_three_slopes`)**: equivalence
   between `ConcaveOn ℝ I Γ` on a convex subset `I ⊆ ℝ` and the ordered secant slope inequalities
   for `t₁ < t₂ < t₃` in `I`.
3. **Concavity-preserving operations and fractional-power rescaling**: composition
   `PaperLib.ConcaveOn.comp_nonneg_mono`, supremum-shift envelope `PaperLib.Real.supShiftEnvelope`
   (bounds, nonnegativity, monotonicity, and concavity for arbitrary shift rates `c : ℝ`),
   fractional-power composition `PaperLib.Real.concaveOn_comp_rpow_of_concaveOn_nonneg`, and
   power-rescaling monotonicity `PaperLib.Real.leastConcaveMajorantENN_rpow_le` for `0 < p ≤ p₂`.
4. **Univariate increment modulus (`PaperLib.Real.incModulus`)**:
   `⨆ (s : ℝ) (_ : 0 ≤ s), ENNReal.ofReal (γ (s + t) - γ s)`, monotonicity, Lipschitz linear
   bounds on `incModulus` and its least concave majorant, exact reduction
   `ENNReal.ofReal (γ t - γ 0)` for concave profiles, and fixed-point recovery.
5. **Concrete witnesses**: quadratic increment blowup `PaperLib.Real.incModulus_sq_eq_top` and
   `PaperLib.Real.leastConcaveMajorantENN_incModulus_sq_eq_top`, and square-root exactness
   `PaperLib.Real.incModulus_sqrt_eq`.

## Main definitions

* `PaperLib.Real.leastConcaveMajorantENN`: the extended-nonnegative least concave majorant of
  `f : ℝ → ℝ≥0∞` on `[0, ∞)`.
* `PaperLib.Real.leastStarMajorantENN`: the extended-nonnegative least star-shaped majorant of
  `f : ℝ → ℝ≥0∞` on `[0, ∞)`.
* `PaperLib.Real.supShiftEnvelope`: the supremum-shift envelope of `φ : ℝ → ℝ` at rate `c : ℝ`.
* `PaperLib.Real.incModulus`: the extended-nonnegative univariate increment modulus of
  `γ : ℝ → ℝ`.

## Main results

* `PaperLib.Real.leastConcaveMajorantENN_def`, `PaperLib.Real.leastStarMajorantENN_def`,
  `PaperLib.Real.leastConcaveMajorantENN_le`, `PaperLib.Real.le_leastConcaveMajorantENN_iff`,
  `PaperLib.Real.le_leastConcaveMajorantENN`, `PaperLib.Real.leastStarMajorantENN_le`,
  `PaperLib.Real.le_leastStarMajorantENN_iff`, `PaperLib.Real.le_leastStarMajorantENN`,
  `PaperLib.Real.leastConcaveMajorantENN_zero_fun`,
  `PaperLib.Real.leastStarMajorantENN_zero_fun`, `PaperLib.Real.leastStarMajorantENN_zero`,
  `PaperLib.Real.leastStarMajorantENN_le_leastConcaveMajorantENN`,
  `PaperLib.Real.leastConcaveMajorantENN_le_affine`, `PaperLib.Real.leastStarMajorantENN_eq_iSup`,
  `PaperLib.Real.leastConcaveMajorantENN_mono`, `PaperLib.Real.leastStarMajorantENN_mono`,
  `PaperLib.Real.leastConcaveMajorantENN_congr`, `PaperLib.Real.leastStarMajorantENN_congr`,
  `PaperLib.Real.isStarShapedOn_leastStarMajorantENN`,
  `PaperLib.Real.leastConcaveMajorantENN_eq_leastConcaveMajorant`,
  `PaperLib.Real.leastStarMajorantENN_eq_leastStarMajorant`,
  `PaperLib.Real.monotoneOn_leastConcaveMajorantENN`,
  `PaperLib.Real.monotoneOn_leastStarMajorantENN`,
  `PaperLib.Real.leastConcaveMajorantENN_ne_top_iff_exists`,
  `PaperLib.Real.leastConcaveMajorantENN_ne_top_of_ne_top`,
  `PaperLib.Real.le_toReal_leastConcaveMajorantENN`,
  `PaperLib.Real.toReal_leastConcaveMajorantENN_le`,
  `PaperLib.Real.concaveOn_toReal_leastConcaveMajorantENN`,
  `PaperLib.Real.continuousOn_toReal_leastConcaveMajorantENN_Ioi`,
  `PaperLib.Real.leastConcaveMajorantENN_eq_top_of_eq_top`,
  `PaperLib.Real.leastStarMajorantENN_eq_top_of_eq_top`,
  `PaperLib.Real.leastConcaveMajorantENN_eq_ofReal_of_concaveOn`,
  `PaperLib.Real.leastConcaveMajorantENN_eq_self_of_concaveOn_toReal`.
* `PaperLib.ConcaveOn.three_slopes`, `PaperLib.Real.concaveOn_iff_three_slopes`.
* `PaperLib.ConcaveOn.comp_nonneg_mono`, `PaperLib.ConcaveOn.comp_nonneg_mono_and_monotoneOn`,
  `PaperLib.Real.supShiftEnvelope_def`, `PaperLib.Real.supShiftEnvelope_zero`,
  `PaperLib.Real.supShiftEnvelope_of_neg`,
  `PaperLib.Real.bddAbove_supShiftEnvelope_image_of_monotoneOn`,
  `PaperLib.Real.bddAbove_supShiftEnvelope_image_of_concaveOn`, `PaperLib.Real.le_supShiftEnvelope`,
  `PaperLib.Real.le_supShiftEnvelope_of_monotoneOn`,
  `PaperLib.Real.le_supShiftEnvelope_of_concaveOn`, `PaperLib.Real.supShiftEnvelope_le`,
  `PaperLib.Real.supShiftEnvelope_nonneg`, `PaperLib.Real.supShiftEnvelope_nonneg_of_nonneg`,
  `PaperLib.Real.monotoneOn_supShiftEnvelope`, `PaperLib.Real.concaveOn_supShiftEnvelope`,
  `PaperLib.Real.concaveOn_comp_rpow_of_concaveOn_nonneg`,
  `PaperLib.Real.leastConcaveMajorantENN_rpow_le`.
* `PaperLib.Real.incModulus_def`, `PaperLib.Real.le_incModulus`, `PaperLib.Real.incModulus_le`,
  `PaperLib.Real.incModulus_zero`, `PaperLib.Real.sub_zero_le_incModulus`,
  `PaperLib.Real.monotoneOn_incModulus`, `PaperLib.Real.incModulus_le_mul_of_sub_le`,
  `PaperLib.Real.incModulus_le_mul_of_lipschitz`,
  `PaperLib.Real.leastConcaveMajorantENN_incModulus_le_mul_of_sub_le`,
  `PaperLib.Real.leastConcaveMajorantENN_incModulus_le_mul_of_lipschitz`,
  `PaperLib.Real.concaveOn_sub_le_sub_zero`, `PaperLib.Real.incModulus_eq_of_concaveOn`,
  `PaperLib.Real.leastConcaveMajorantENN_incModulus_eq_of_concaveOn`,
  `PaperLib.Real.leastConcaveMajorantENN_incModulus_eq_self`.
* `PaperLib.Real.incModulus_sq_eq_top`,
  `PaperLib.Real.leastConcaveMajorantENN_incModulus_sq_eq_top`,
  `PaperLib.Real.incModulus_sqrt_eq`.

## References

* M. Cwikel, *K-divisibility of the K-functional and Calderón couples*,
  Ark. Mat. 22 (1984), 39–62. doi:10.1007/bf02384370
* K. G. Ivanov, *A characterization of weighted Peetre K-functionals*,
  J. Approx. Theory 56 (1989), 185–211. doi:10.1016/0021-9045(89)90109-3
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*,
  Springer, 1993. doi:10.1007/978-3-662-02888-9
* F. Dai, *Some equivalence theorems with K-functionals*,
  J. Approx. Theory 121 (2003), 143–157. doi:10.1016/s0021-9045(02)00059-x
-/

public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace PaperLib

namespace Real

private lemma concaveOn_Ici_affine' (a b : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun u ↦ a * u + b) := by
  refine ⟨convex_Ici 0, fun x _ y _ θ₁ θ₂ _ _ hθ ↦ ?_⟩
  simp only [smul_eq_mul]
  have heq : θ₁ * (a * x + b) + θ₂ * (a * y + b) = a * (θ₁ * x + θ₂ * y) + (θ₁ + θ₂) * b := by
    ring
  rw [heq, hθ, one_mul]

/-! ### 1. Extended-Nonnegative (`ℝ≥0∞`) Majorant Wrappers -/

section ENNMajorants

/-- The *extended-nonnegative least concave majorant* of `f : ℝ → ℝ≥0∞` on `[0, ∞)`: the infimum
of `ENNReal.ofReal (H t)` over all `H : ℝ → ℝ` that are concave and nonnegative on `Set.Ici 0` with
`f u ≤ ENNReal.ofReal (H u)` for all `u ∈ Set.Ici (0 : ℝ)`. Requiring `0 ≤ H u` on `Set.Ici 0`
prevents `ENNReal.ofReal` from clamping negative values of `H` at zeros of `f`. -/
@[expose] def leastConcaveMajorantENN (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (H : ℝ → ℝ) (_ : ConcaveOn ℝ (Set.Ici 0) H) (_ : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u)
    (_ : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (H u)), ENNReal.ofReal (H t)

/-- Definitional expansion of `PaperLib.Real.leastConcaveMajorantENN`. -/
theorem leastConcaveMajorantENN_def (f : ℝ → ℝ≥0∞) (t : ℝ) :
    leastConcaveMajorantENN f t =
      ⨅ (H : ℝ → ℝ) (_ : ConcaveOn ℝ (Set.Ici 0) H) (_ : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u)
        (_ : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (H u)), ENNReal.ofReal (H t) := rfl

/-- The *extended-nonnegative least star-shaped majorant* of `f : ℝ → ℝ≥0∞` on `[0, ∞)`: the
infimum of `H t` over all `H : ℝ → ℝ≥0∞` star-shaped on `Set.Ici 0` with `f u ≤ H u` for all
`u ∈ Set.Ici (0 : ℝ)`. -/
@[expose] def leastStarMajorantENN (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (H : ℝ → ℝ≥0∞) (_ : IsStarShapedOn (Set.Ici 0) H)
    (_ : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u), H t

/-- Definitional expansion of `PaperLib.Real.leastStarMajorantENN`. -/
theorem leastStarMajorantENN_def (f : ℝ → ℝ≥0∞) (t : ℝ) :
    leastStarMajorantENN f t =
      ⨅ (H : ℝ → ℝ≥0∞) (_ : IsStarShapedOn (Set.Ici 0) H)
        (_ : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u), H t := rfl

/-- Every nonnegative concave majorant `H` of `f` on `Set.Ici 0` bounds
`leastConcaveMajorantENN f` above. -/
theorem leastConcaveMajorantENN_le {f : ℝ → ℝ≥0∞} {H : ℝ → ℝ}
    (hH : ConcaveOn ℝ (Set.Ici 0) H) (hHnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u)
    (hfH : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (H u)) (t : ℝ) :
    leastConcaveMajorantENN f t ≤ ENNReal.ofReal (H t) :=
  iInf_le_of_le H (iInf_le_of_le hH (iInf_le_of_le hHnn (iInf_le _ hfH)))

/-- Universal lower bound characterization for `leastConcaveMajorantENN`. -/
theorem le_leastConcaveMajorantENN_iff {f : ℝ → ℝ≥0∞} {t : ℝ} {c : ℝ≥0∞} :
    c ≤ leastConcaveMajorantENN f t ↔
      ∀ H : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) H → (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u) →
        (∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (H u)) → c ≤ ENNReal.ofReal (H t) := by
  simp only [leastConcaveMajorantENN_def, le_iInf_iff]

/-- `leastConcaveMajorantENN f` majorizes `f` on `Set.Ici 0`. -/
theorem le_leastConcaveMajorantENN {f : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ leastConcaveMajorantENN f t :=
  le_leastConcaveMajorantENN_iff.mpr fun _ _ _ hfH ↦ hfH t ht

/-- Every star-shaped majorant `H` of `f` on `Set.Ici 0` bounds
`leastStarMajorantENN f` above. -/
theorem leastStarMajorantENN_le {f H : ℝ → ℝ≥0∞} (hH : IsStarShapedOn (Set.Ici 0) H)
    (hfH : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u) (t : ℝ) :
    leastStarMajorantENN f t ≤ H t :=
  iInf₂_le_of_le H hH (iInf_le _ hfH)

/-- Universal lower bound characterization for `leastStarMajorantENN`. -/
theorem le_leastStarMajorantENN_iff {f : ℝ → ℝ≥0∞} {t : ℝ} {c : ℝ≥0∞} :
    c ≤ leastStarMajorantENN f t ↔
      ∀ H : ℝ → ℝ≥0∞, IsStarShapedOn (Set.Ici 0) H →
        (∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H u) → c ≤ H t := by
  simp only [leastStarMajorantENN_def, le_iInf_iff]

/-- `leastStarMajorantENN f` majorizes `f` on `Set.Ici 0`. -/
theorem le_leastStarMajorantENN {f : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ leastStarMajorantENN f t :=
  le_leastStarMajorantENN_iff.mpr fun _ _ hfH ↦ hfH t ht

@[simp, grind =]
theorem leastConcaveMajorantENN_zero_fun (t : ℝ) :
    leastConcaveMajorantENN (0 : ℝ → ℝ≥0∞) t = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using leastConcaveMajorantENN_le (f := (0 : ℝ → ℝ≥0∞)) (H := (0 : ℝ → ℝ))
    (concaveOn_const 0 (convex_Ici 0)) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) t

@[simp, grind =]
theorem leastStarMajorantENN_zero_fun (t : ℝ) :
    leastStarMajorantENN (0 : ℝ → ℝ≥0∞) t = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using leastStarMajorantENN_le (f := (0 : ℝ → ℝ≥0∞)) (H := (0 : ℝ → ℝ≥0∞))
    (isStarShapedOn_const ((convex_Ici (0 : ℝ)).starConvex (Set.mem_Ici.mpr le_rfl)) 0)
    (fun _ _ ↦ by simp) t

/-- Evaluation of `leastStarMajorantENN f` at `0`: `leastStarMajorantENN f 0 = f 0`. -/
@[simp, grind =]
theorem leastStarMajorantENN_zero (f : ℝ → ℝ≥0∞) :
    leastStarMajorantENN f 0 = f 0 := by
  classical
  refine le_antisymm ?_ (le_leastStarMajorantENN le_rfl)
  let H₀ : ℝ → ℝ≥0∞ := fun u ↦ if u = 0 then f 0 else ⊤
  have hH₀_star : IsStarShapedOn (Set.Ici 0) H₀ := by
    refine (isStarShapedOn_iff _ _).mpr ⟨fun _ hx _ hη₀ _ ↦ mul_nonneg hη₀ hx,
      fun x _ η hη₀ hη₁ ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      simpa [H₀] using mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hη₁)
    · by_cases hη0 : η = 0
      · subst hη0; simp [H₀]
      · have hmul : η * x ≠ 0 := mul_ne_zero hη0 hx0
        simp [H₀, hx0, hmul]
  have hH₀_maj : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ H₀ u := fun u _ ↦ by
    by_cases hu : u = 0 <;> simp [H₀, hu]
  simpa [H₀] using leastStarMajorantENN_le hH₀_star hH₀_maj 0

/-- Order comparison: `leastStarMajorantENN f t ≤ leastConcaveMajorantENN f t` for every
`f : ℝ → ℝ≥0∞` and `t : ℝ`. -/
theorem leastStarMajorantENN_le_leastConcaveMajorantENN (f : ℝ → ℝ≥0∞) (t : ℝ) :
    leastStarMajorantENN f t ≤ leastConcaveMajorantENN f t :=
  le_leastConcaveMajorantENN_iff.mpr fun _ hH hHnn hfH ↦
    leastStarMajorantENN_le (ConcaveOn.isStarShapedOn_ofReal hH (Set.mem_Ici.mpr le_rfl)
      (hHnn 0 (Set.mem_Ici.mpr le_rfl))) hfH t

/-- Affine majorant bound: if `0 ≤ a`, `0 ≤ b`, and `f u ≤ ENNReal.ofReal (a * u + b)` for all
`u ∈ Set.Ici (0 : ℝ)`, then `leastConcaveMajorantENN f t ≤ ENNReal.ofReal (a * t + b)`. -/
theorem leastConcaveMajorantENN_le_affine {f : ℝ → ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (a * u + b)) (t : ℝ) :
    leastConcaveMajorantENN f t ≤ ENNReal.ofReal (a * t + b) :=
  leastConcaveMajorantENN_le (concaveOn_Ici_affine' a b)
    (fun _ hu ↦ add_nonneg (mul_nonneg ha hu) hb) hle t

/-- **Explicit supremum formula for `leastStarMajorantENN`**: for every `f : ℝ → ℝ≥0∞` and `t > 0`,
`leastStarMajorantENN f t = ⨆ (u : ℝ) (_ : t ≤ u), ENNReal.ofReal (t / u) * f u`. -/
theorem leastStarMajorantENN_eq_iSup {f : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) :
    leastStarMajorantENN f t = ⨆ (u : ℝ) (_ : t ≤ u), ENNReal.ofReal (t / u) * f u := by
  classical
  refine le_antisymm ?_ ?_
  · let G : ℝ → ℝ≥0∞ := fun x ↦
      if x ≤ 0 then f 0 else ⨆ (u : ℝ) (_ : x ≤ u), ENNReal.ofReal (x / u) * f u
    have hG_star : IsStarShapedOn (Set.Ici 0) G := by
      refine (isStarShapedOn_iff _ _).mpr ⟨fun _ hx _ hη₀ _ ↦ mul_nonneg hη₀ hx,
        fun x hx η hη₀ hη₁ ↦ ?_⟩
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp only [mul_zero, le_refl, ↓reduceIte, G]
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hη₁)
      · have hnotx : ¬ x ≤ 0 := not_le.mpr hxpos
        rcases eq_or_lt_of_le hη₀ with rfl | hηpos
        · simp [G, hnotx]
        · have hηxpos : 0 < η * x := mul_pos hηpos hxpos
          simp only [G, hnotx, not_le.mpr hηxpos, ↓reduceIte, ENNReal.mul_iSup]
          refine iSup₂_le fun u hu ↦ ?_
          have hux : η * x ≤ u := (mul_le_of_le_one_left hxpos.le hη₁).trans hu
          have hmul : ENNReal.ofReal η * (ENNReal.ofReal (x / u) * f u) =
              ENNReal.ofReal (η * x / u) * f u := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hη₀, mul_div_assoc']
          rw [hmul]
          exact le_iSup₂ (f := fun v (_ : η * x ≤ v) ↦ ENNReal.ofReal (η * x / v) * f v) u hux
    have hG_maj : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ G u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hupos
      · simp [G]
      · simp only [G, not_le.mpr hupos, ↓reduceIte]
        refine le_iSup₂_of_le u le_rfl ?_
        rw [div_self hupos.ne', ENNReal.ofReal_one, one_mul]
    simpa [G, not_le.mpr ht] using leastStarMajorantENN_le hG_star hG_maj t
  · refine iSup₂_le fun u hu ↦ le_leastStarMajorantENN_iff.mpr fun H hH hfH ↦ ?_
    have hupos : 0 < u := lt_of_lt_of_le ht hu
    have hη₀ : 0 ≤ t / u := div_nonneg ht.le hupos.le
    have hη₁ : t / u ≤ 1 := (div_le_one hupos).mpr hu
    calc
      ENNReal.ofReal (t / u) * f u ≤ ENNReal.ofReal (t / u) * H u :=
        mul_le_mul_of_nonneg_left (hfH u hupos.le) bot_le
      _ ≤ H (t / u * u) := hH.le_mul hupos.le hη₀ hη₁
      _ = H t := by rw [div_mul_cancel₀ t hupos.ne']

/-- Pointwise monotonicity of `leastConcaveMajorantENN` in `f` on `Set.Ici 0`. -/
theorem leastConcaveMajorantENN_mono {f g : ℝ → ℝ≥0∞}
    (hle : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ g u) (t : ℝ) :
    leastConcaveMajorantENN f t ≤ leastConcaveMajorantENN g t :=
  le_leastConcaveMajorantENN_iff.mpr fun _ hH hHnn hgH ↦
    leastConcaveMajorantENN_le hH hHnn (fun u hu ↦ (hle u hu).trans (hgH u hu)) t

/-- Pointwise monotonicity of `leastStarMajorantENN` in `f` on `Set.Ici 0`. -/
theorem leastStarMajorantENN_mono {f g : ℝ → ℝ≥0∞}
    (hle : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ g u) (t : ℝ) :
    leastStarMajorantENN f t ≤ leastStarMajorantENN g t :=
  le_leastStarMajorantENN_iff.mpr fun _ hH hgH ↦
    leastStarMajorantENN_le hH (fun u hu ↦ (hle u hu).trans (hgH u hu)) t

/-- Congruence of `leastConcaveMajorantENN` under pointwise equality on `Set.Ici 0`. -/
theorem leastConcaveMajorantENN_congr {f g : ℝ → ℝ≥0∞} (hfg : Set.EqOn f g (Set.Ici 0)) (t : ℝ) :
    leastConcaveMajorantENN f t = leastConcaveMajorantENN g t :=
  le_antisymm (leastConcaveMajorantENN_mono (fun _ hu ↦ (hfg hu).le) t)
    (leastConcaveMajorantENN_mono (fun _ hu ↦ (hfg hu).ge) t)

/-- Congruence of `leastStarMajorantENN` under pointwise equality on `Set.Ici 0`. -/
theorem leastStarMajorantENN_congr {f g : ℝ → ℝ≥0∞} (hfg : Set.EqOn f g (Set.Ici 0)) (t : ℝ) :
    leastStarMajorantENN f t = leastStarMajorantENN g t :=
  le_antisymm (leastStarMajorantENN_mono (fun _ hu ↦ (hfg hu).le) t)
    (leastStarMajorantENN_mono (fun _ hu ↦ (hfg hu).ge) t)

/-- The least star-shaped majorant `leastStarMajorantENN f` is itself star-shaped on
`Set.Ici 0`. -/
theorem isStarShapedOn_leastStarMajorantENN (f : ℝ → ℝ≥0∞) :
    IsStarShapedOn (Set.Ici 0) (leastStarMajorantENN f) :=
  (isStarShapedOn_iff _ _).mpr ⟨fun _ hx _ hη₀ _ ↦ mul_nonneg hη₀ hx,
    fun x hx _ hη₀ hη₁ ↦ le_leastStarMajorantENN_iff.mpr fun _ hH hfH ↦
      (mul_le_mul_of_nonneg_left (leastStarMajorantENN_le hH hfH x) bot_le).trans
        (hH.le_mul hx hη₀ hη₁)⟩

/-- Coincidence of `leastConcaveMajorantENN f` with `leastConcaveMajorant (fun u ↦ (f u).toReal)`
when `f` is finite on `Set.Ici 0`. -/
theorem leastConcaveMajorantENN_eq_leastConcaveMajorant {f : ℝ → ℝ≥0∞}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), f u ≠ ⊤) (t : ℝ) :
    leastConcaveMajorantENN f t = leastConcaveMajorant (fun u ↦ (f u).toReal) t := by
  refine le_antisymm ?_ ?_
  · refine le_leastConcaveMajorant_iff.mpr fun H hH hfH ↦ ?_
    have hHnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u := fun u hu ↦ ENNReal.toReal_nonneg.trans (hfH u hu)
    have hfH' : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (H u) := fun u hu ↦ by
      rw [← ENNReal.ofReal_toReal (hf u hu)]
      exact ENNReal.ofReal_le_ofReal (hfH u hu)
    exact leastConcaveMajorantENN_le hH hHnn hfH' t
  · refine le_leastConcaveMajorantENN_iff.mpr fun H hH hHnn hfH ↦ ?_
    refine leastConcaveMajorant_le hH (fun u hu ↦ ?_) t
    exact (ENNReal.le_ofReal_iff_toReal_le (hf u hu) (hHnn u hu)).mp (hfH u hu)

/-- Coincidence of `leastStarMajorantENN f` with `leastStarMajorant (fun u ↦ (f u).toReal)` when
`f` is finite on `Set.Ici 0`. -/
theorem leastStarMajorantENN_eq_leastStarMajorant {f : ℝ → ℝ≥0∞}
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), f u ≠ ⊤) (t : ℝ) :
    leastStarMajorantENN f t = leastStarMajorant (fun u ↦ (f u).toReal) t := by
  refine le_antisymm ?_ ?_
  · refine le_leastStarMajorant_iff.mpr fun H hH hfH ↦ ?_
    refine leastStarMajorantENN_le hH (fun u hu ↦ ?_) t
    simpa only [ENNReal.ofReal_toReal (hf u hu)] using hfH u hu
  · refine le_leastStarMajorantENN_iff.mpr fun H hH hfH ↦ ?_
    refine leastStarMajorant_le hH (fun u hu ↦ ?_) t
    simpa only [ENNReal.ofReal_toReal (hf u hu)] using hfH u hu

/-- `leastConcaveMajorantENN f` is monotone nondecreasing on `Set.Ici 0` for every
`f : ℝ → ℝ≥0∞`. -/
theorem monotoneOn_leastConcaveMajorantENN (f : ℝ → ℝ≥0∞) :
    MonotoneOn (leastConcaveMajorantENN f) (Set.Ici 0) := by
  intro x hx y hy hxy
  refine le_leastConcaveMajorantENN_iff.mpr fun H hH hHnn hfH ↦ ?_
  have hH_mono := monotoneOn_of_concaveOn_nonneg hH hHnn
  exact (leastConcaveMajorantENN_le hH hHnn hfH x).trans
    (ENNReal.ofReal_le_ofReal (hH_mono hx hy hxy))

/-- If `f : ℝ → ℝ≥0∞` is monotone nondecreasing on `Set.Ici 0`, then `leastStarMajorantENN f` is
monotone nondecreasing on `Set.Ici 0`. -/
theorem monotoneOn_leastStarMajorantENN {f : ℝ → ℝ≥0∞} (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (leastStarMajorantENN f) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [leastStarMajorantENN_zero]
    exact (hf hx hy hxy).trans (le_leastStarMajorantENN hy)
  · have hypos : 0 < y := hxpos.trans hlt
    rw [leastStarMajorantENN_eq_iSup hxpos, leastStarMajorantENN_eq_iSup hypos]
    refine iSup₂_le fun u hu ↦ ?_
    have hupos : 0 < u := hxpos.trans_le hu
    rcases le_or_gt y u with hyu | huy
    · refine le_iSup₂_of_le u hyu ?_
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hxy hupos.le)) bot_le
    · refine le_iSup₂_of_le y le_rfl ?_
      rw [div_self hypos.ne', ENNReal.ofReal_one, one_mul]
      have hxu : ENNReal.ofReal (x / u) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr ((div_le_one hupos).mpr hu)
      exact (mul_le_of_le_one_left' hxu).trans (hf (hxpos.le.trans hu) hy huy.le)

/-- Finiteness of `leastConcaveMajorantENN f t` is equivalent to the existence of a nonnegative
concave real majorant of `f` on `Set.Ici 0`. -/
theorem leastConcaveMajorantENN_ne_top_iff_exists {f : ℝ → ℝ≥0∞} {t : ℝ} :
    leastConcaveMajorantENN f t ≠ ⊤ ↔
      ∃ H : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) H ∧ (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u) ∧
        (∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (H u)) := by
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    have htop : leastConcaveMajorantENN f t = ⊤ := by
      rw [leastConcaveMajorantENN_def]
      refine iInf_eq_top.mpr fun H ↦ iInf_eq_top.mpr fun hH ↦
        iInf_eq_top.mpr fun hHnn ↦ iInf_eq_top.mpr fun hfH ↦ ?_
      obtain ⟨u, hu, hlt⟩ := hno H hH hHnn
      exact absurd (hfH u hu) (not_le.mpr hlt)
    exact hne htop
  · rintro ⟨H, hH, hHnn, hfH⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (leastConcaveMajorantENN_le hH hHnn hfH t)

/-- **Finiteness dichotomy**: if `leastConcaveMajorantENN f t₀ ≠ ⊤` at some `t₀ : ℝ`, then
`leastConcaveMajorantENN f t ≠ ⊤` for all `t : ℝ`. -/
theorem leastConcaveMajorantENN_ne_top_of_ne_top {f : ℝ → ℝ≥0∞} {t₀ : ℝ}
    (h : leastConcaveMajorantENN f t₀ ≠ ⊤) (t : ℝ) :
    leastConcaveMajorantENN f t ≠ ⊤ :=
  leastConcaveMajorantENN_ne_top_iff_exists.mpr
    (leastConcaveMajorantENN_ne_top_iff_exists.mp h)

/-- Lower bound for the real-valued envelope: whenever `leastConcaveMajorantENN f t ≠ ⊤` and
`0 ≤ t`, `(f t).toReal ≤ (leastConcaveMajorantENN f t).toReal`. -/
theorem le_toReal_leastConcaveMajorantENN {f : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    (hne : leastConcaveMajorantENN f t ≠ ⊤) :
    (f t).toReal ≤ (leastConcaveMajorantENN f t).toReal :=
  ENNReal.toReal_mono hne (le_leastConcaveMajorantENN ht)

/-- Upper bound for the real-valued envelope against any nonnegative concave majorant `H`. -/
theorem toReal_leastConcaveMajorantENN_le {f : ℝ → ℝ≥0∞} {H : ℝ → ℝ}
    (hH : ConcaveOn ℝ (Set.Ici 0) H) (hHnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u)
    (hfH : ∀ u ∈ Set.Ici (0 : ℝ), f u ≤ ENNReal.ofReal (H u)) {t : ℝ} (hHt : 0 ≤ H t) :
    (leastConcaveMajorantENN f t).toReal ≤ H t :=
  ENNReal.toReal_le_of_le_ofReal hHt (leastConcaveMajorantENN_le hH hHnn hfH t)

/-- **Concavity of the real-valued envelope**: whenever `leastConcaveMajorantENN f t₀ ≠ ⊤` at some
`t₀ ∈ Set.Ici (0 : ℝ)`, `fun t ↦ (leastConcaveMajorantENN f t).toReal` is concave on
`Set.Ici 0`. -/
theorem concaveOn_toReal_leastConcaveMajorantENN {f : ℝ → ℝ≥0∞}
    (ht₀ : ∃ t₀ ∈ Set.Ici (0 : ℝ), leastConcaveMajorantENN f t₀ ≠ ⊤) :
    ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (leastConcaveMajorantENN f t).toReal) := by
  obtain ⟨t₀, ht₀_mem, hne₀⟩ := ht₀
  obtain ⟨H, -, -, hfH⟩ := leastConcaveMajorantENN_ne_top_iff_exists.mp hne₀
  have hfin : ∀ u ∈ Set.Ici (0 : ℝ), f u ≠ ⊤ := fun u hu ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfH u hu)
  have hconc := concaveOn_toReal_leastConcaveMajorant (f := fun u ↦ (f u).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    ⟨t₀, ht₀_mem, by rwa [← leastConcaveMajorantENN_eq_leastConcaveMajorant hfin]⟩
  exact hconc.congr fun t _ ↦ by
    rw [leastConcaveMajorantENN_eq_leastConcaveMajorant hfin]

/-- **Interior continuity**: whenever `leastConcaveMajorantENN f t₀ ≠ ⊤` at some
`t₀ ∈ Set.Ici (0 : ℝ)`, `fun t ↦ (leastConcaveMajorantENN f t).toReal` is continuous on
`Set.Ioi 0`. -/
theorem continuousOn_toReal_leastConcaveMajorantENN_Ioi {f : ℝ → ℝ≥0∞}
    (ht₀ : ∃ t₀ ∈ Set.Ici (0 : ℝ), leastConcaveMajorantENN f t₀ ≠ ⊤) :
    ContinuousOn (fun t ↦ (leastConcaveMajorantENN f t).toReal) (Set.Ioi 0) :=
  ((concaveOn_toReal_leastConcaveMajorantENN ht₀).subset
    Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi

/-- **Blowup propagation for `leastConcaveMajorantENN`**: if `f u₀ = ⊤` at some
`u₀ ∈ Set.Ici (0 : ℝ)`, then `leastConcaveMajorantENN f t = ⊤` for every `t : ℝ`. -/
theorem leastConcaveMajorantENN_eq_top_of_eq_top {f : ℝ → ℝ≥0∞} {u₀ : ℝ}
    (hu₀ : 0 ≤ u₀) (htop : f u₀ = ⊤) (t : ℝ) :
    leastConcaveMajorantENN f t = ⊤ := by
  by_contra hne
  obtain ⟨H, -, -, hfH⟩ := leastConcaveMajorantENN_ne_top_iff_exists.mp hne
  have hle := hfH u₀ hu₀
  rw [htop, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- **Blowup propagation for `leastStarMajorantENN`**: if `f u₀ = ⊤` and `0 < t ≤ u₀`, then
`leastStarMajorantENN f t = ⊤`. -/
theorem leastStarMajorantENN_eq_top_of_eq_top {f : ℝ → ℝ≥0∞} {u₀ t : ℝ}
    (ht : 0 < t) (htu : t ≤ u₀) (htop : f u₀ = ⊤) :
    leastStarMajorantENN f t = ⊤ := by
  rw [leastStarMajorantENN_eq_iSup ht]
  refine top_le_iff.mp ?_
  have hpos : 0 < t / u₀ := div_pos ht (lt_of_lt_of_le ht htu)
  calc
    (⊤ : ℝ≥0∞) = ENNReal.ofReal (t / u₀) * f u₀ := by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hpos)]
    _ ≤ ⨆ (u : ℝ) (_ : t ≤ u), ENNReal.ofReal (t / u) * f u :=
      le_iSup₂ (f := fun u (_ : t ≤ u) ↦ ENNReal.ofReal (t / u) * f u) u₀ htu

/-- Fixed-point property for nonnegative concave real functions wrapped in `ENNReal.ofReal`. -/
theorem leastConcaveMajorantENN_eq_ofReal_of_concaveOn {H : ℝ → ℝ}
    (hH : ConcaveOn ℝ (Set.Ici 0) H) (hHnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u)
    {t : ℝ} (ht : 0 ≤ t) :
    leastConcaveMajorantENN (fun u ↦ ENNReal.ofReal (H u)) t = ENNReal.ofReal (H t) :=
  le_antisymm (leastConcaveMajorantENN_le hH hHnn (fun _ _ ↦ le_rfl) t)
    (le_leastConcaveMajorantENN (f := fun u ↦ ENNReal.ofReal (H u)) ht)

/-- Fixed-point recovery: if `f : ℝ → ℝ≥0∞` is finite on `Set.Ici 0` and
`fun u ↦ (f u).toReal` is concave on `Set.Ici 0`, then `leastConcaveMajorantENN f t = f t` for
all `t ≥ 0`. -/
theorem leastConcaveMajorantENN_eq_self_of_concaveOn_toReal {f : ℝ → ℝ≥0∞}
    (hfin : ∀ u ∈ Set.Ici (0 : ℝ), f u ≠ ⊤)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (fun u ↦ (f u).toReal)) {t : ℝ} (ht : 0 ≤ t) :
    leastConcaveMajorantENN f t = f t := by
  refine le_antisymm ?_ (le_leastConcaveMajorantENN ht)
  have hle := leastConcaveMajorantENN_le hconc (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun u hu ↦ by rw [ENNReal.ofReal_toReal (hfin u hu)]) t
  rwa [ENNReal.ofReal_toReal (hfin t ht)] at hle

end ENNMajorants

end Real

/-! ### 2. Three-Slope Characterization of Concavity -/

section ThreeSlopes

namespace ConcaveOn

/-- Forward three-slope inequality for any `ConcaveOn ℝ I Γ` and ordered triple
`t₁ < t₂ < t₃` in `I`. -/
theorem three_slopes {I : Set ℝ} {Γ : ℝ → ℝ} (hΓ : ConcaveOn ℝ I Γ)
    {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ I) (ht₃ : t₃ ∈ I) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃) :
    (Γ t₃ - Γ t₂) / (t₃ - t₂) ≤ (Γ t₃ - Γ t₁) / (t₃ - t₁) ∧
      (Γ t₃ - Γ t₁) / (t₃ - t₁) ≤ (Γ t₂ - Γ t₁) / (t₂ - t₁) := by
  have hconv : ConvexOn ℝ I (-Γ) := hΓ.neg
  have hleft := hconv.secant_mono_aux2 ht₁ ht₃ h₁₂ h₂₃
  have hright := hconv.secant_mono_aux3 ht₁ ht₃ h₁₂ h₂₃
  simp only [Pi.neg_apply] at hleft hright
  have h₁₂_pos : 0 < t₂ - t₁ := sub_pos.mpr h₁₂
  have h₂₃_pos : 0 < t₃ - t₂ := sub_pos.mpr h₂₃
  have h₁₃_pos : 0 < t₃ - t₁ := sub_pos.mpr (h₁₂.trans h₂₃)
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ h₂₃_pos h₁₃_pos]
    rw [div_le_div_iff₀ h₁₃_pos h₂₃_pos] at hright
    linarith
  · rw [div_le_div_iff₀ h₁₃_pos h₁₂_pos]
    rw [div_le_div_iff₀ h₁₂_pos h₁₃_pos] at hleft
    linarith

end ConcaveOn

namespace Real

/-- **Three-slope characterization of concavity**: on any convex subset `I : Set ℝ`,
`ConcaveOn ℝ I Γ` holds if and only if for every `t₁, t₂, t₃ ∈ I` with `t₁ < t₂ < t₃`,
`(Γ t₃ - Γ t₂) / (t₃ - t₂) ≤ (Γ t₃ - Γ t₁) / (t₃ - t₁) ≤ (Γ t₂ - Γ t₁) / (t₂ - t₁)`. -/
theorem concaveOn_iff_three_slopes {I : Set ℝ} (hI : Convex ℝ I) {Γ : ℝ → ℝ} :
    ConcaveOn ℝ I Γ ↔
      ∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ I → t₂ ∈ I → t₃ ∈ I → t₁ < t₂ → t₂ < t₃ →
        (Γ t₃ - Γ t₂) / (t₃ - t₂) ≤ (Γ t₃ - Γ t₁) / (t₃ - t₁) ∧
          (Γ t₃ - Γ t₁) / (t₃ - t₁) ≤ (Γ t₂ - Γ t₁) / (t₂ - t₁) := by
  constructor
  · intro hΓ t₁ t₂ t₃ ht₁ _ ht₃ h₁₂ h₂₃
    exact ConcaveOn.three_slopes hΓ ht₁ ht₃ h₁₂ h₂₃
  · intro hslopes
    refine concaveOn_of_slope_anti_adjacent hI fun {t₁ t₂ t₃} ht₁ ht₃ h₁₂ h₂₃ ↦ ?_
    have ht₂ : t₂ ∈ I := hI.ordConnected.out ht₁ ht₃ ⟨h₁₂.le, h₂₃.le⟩
    have hpair := hslopes ht₁ ht₂ ht₃ h₁₂ h₂₃
    exact hpair.1.trans hpair.2

end Real

end ThreeSlopes

/-! ### 3. Concavity-Preserving Operations and Fractional-Power Rescaling -/

section ConcaveOperations

namespace ConcaveOn

/-- Composition of a concave nondecreasing function `φ` on `[0, ∞)` with a concave nonnegative
function `φ₂` on `[0, ∞)` is concave on `[0, ∞)`. -/
theorem comp_nonneg_mono {φ φ₂ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ₂ : ConcaveOn ℝ (Set.Ici 0) φ₂) (hφ₂_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ φ₂ t) :
    ConcaveOn ℝ (Set.Ici 0) (φ ∘ φ₂) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, smul_eq_mul]
  have hcomb_mem : a * φ₂ x + b * φ₂ y ∈ Set.Ici (0 : ℝ) :=
    (convex_Ici 0) (hφ₂_nn x hx) (hφ₂_nn y hy) ha hb hab
  have hxy_mem : a * x + b * y ∈ Set.Ici (0 : ℝ) := (convex_Ici 0) hx hy ha hb hab
  have hφ₂_le : a * φ₂ x + b * φ₂ y ≤ φ₂ (a * x + b * y) := by
    simpa only [smul_eq_mul] using hφ₂.2 hx hy ha hb hab
  have hφ_le : a * φ (φ₂ x) + b * φ (φ₂ y) ≤ φ (a * φ₂ x + b * φ₂ y) := by
    simpa only [smul_eq_mul] using hφ.2 (hφ₂_nn x hx) (hφ₂_nn y hy) ha hb hab
  exact hφ_le.trans (hφ_mono hcomb_mem (hφ₂_nn _ hxy_mem) hφ₂_le)

/-- Joint concavity and monotonicity for composition `φ ∘ φ₂` on `[0, ∞)` when both `φ` and `φ₂`
are concave and monotone nondecreasing on `[0, ∞)` and `φ₂` is nonnegative on `[0, ∞)`. -/
theorem comp_nonneg_mono_and_monotoneOn {φ φ₂ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ₂ : ConcaveOn ℝ (Set.Ici 0) φ₂) (hφ₂_mono : MonotoneOn φ₂ (Set.Ici 0))
    (hφ₂_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ φ₂ t) :
    ConcaveOn ℝ (Set.Ici 0) (φ ∘ φ₂) ∧ MonotoneOn (φ ∘ φ₂) (Set.Ici 0) :=
  ⟨comp_nonneg_mono hφ hφ_mono hφ₂ hφ₂_nn, hφ_mono.comp hφ₂_mono hφ₂_nn⟩

end ConcaveOn

namespace Real

/-- The *supremum-shift envelope* of `φ : ℝ → ℝ` with shift rate `c : ℝ` at `t : ℝ`:
`sSup ((fun τ ↦ φ (t - τ) + c * τ) '' Set.Icc 0 t)`. -/
@[expose] def supShiftEnvelope (φ : ℝ → ℝ) (c t : ℝ) : ℝ :=
  sSup ((fun τ ↦ φ (t - τ) + c * τ) '' Set.Icc 0 t)

/-- Definitional expansion of `PaperLib.Real.supShiftEnvelope`. -/
theorem supShiftEnvelope_def (φ : ℝ → ℝ) (c t : ℝ) :
    supShiftEnvelope φ c t = sSup ((fun τ ↦ φ (t - τ) + c * τ) '' Set.Icc 0 t) := rfl

/-- Evaluation of `PaperLib.Real.supShiftEnvelope` at `0`: `supShiftEnvelope φ c 0 = φ 0`. -/
@[simp, grind =]
theorem supShiftEnvelope_zero (φ : ℝ → ℝ) (c : ℝ) :
    supShiftEnvelope φ c 0 = φ 0 := by
  simp [supShiftEnvelope_def]

/-- For `t < 0`, `Set.Icc 0 t` is empty, so `supShiftEnvelope φ c t = 0`. -/
theorem supShiftEnvelope_of_neg (φ : ℝ → ℝ) (c : ℝ) {t : ℝ} (ht : t < 0) :
    supShiftEnvelope φ c t = 0 := by
  simp [supShiftEnvelope_def, Set.Icc_eq_empty_of_lt ht]

/-- Boundedness above of the supremum-shift image when `φ` is monotone on `Set.Ici 0`. -/
theorem bddAbove_supShiftEnvelope_image_of_monotoneOn {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove ((fun τ ↦ φ (t - τ) + c * τ) '' Set.Icc 0 t) := by
  refine ⟨φ t + max c 0 * t, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hsub : t - τ ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hτ.2
  have h1 : φ (t - τ) ≤ φ t := hφ_mono hsub ht (sub_le_self t hτ.1)
  have h2 : c * τ ≤ max c 0 * t :=
    (mul_le_mul_of_nonneg_right (le_max_left c 0) hτ.1).trans
      (mul_le_mul_of_nonneg_left hτ.2 (le_max_right c 0))
  exact add_le_add h1 h2

private lemma bddAbove_image_Icc_of_concaveOn {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ)
    {z : ℝ} (hz : 0 ≤ z) : BddAbove (φ '' Set.Icc 0 z) := by
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · simp
  refine ⟨max 0 (2 * (φ (z / 2) + max |φ 0| |φ z|)), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rcases le_or_gt (φ w) 0 with hneg | hpos
  · exact hneg.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rcases le_or_gt w (z / 2) with hw_le | hw_gt
  · have hzw_pos : 0 < z - w := by linarith
    have hθ₁_ge : (1 / 2 : ℝ) ≤ (z / 2) / (z - w) := by
      rw [le_div_iff₀ hzw_pos]; linarith [hw.1]
    have hθ₂_nn : 0 ≤ (z / 2 - w) / (z - w) := div_nonneg (sub_nonneg.mpr hw_le) hzw_pos.le
    have hθ₂_le : (z / 2 - w) / (z - w) ≤ 1 := by
      rw [div_le_one hzw_pos]; linarith [hw.1, hzpos]
    have hcomb : (z / 2) / (z - w) * w + (z / 2 - w) / (z - w) * z = z / 2 := by
      field_simp [hzw_pos.ne']; ring
    have hsum : (z / 2) / (z - w) + (z / 2 - w) / (z - w) = 1 := by
      field_simp [hzw_pos.ne']; ring
    have hconc := hφ.2 (hw.1) hz (by positivity) hθ₂_nn hsum
    simp only [smul_eq_mul, hcomb] at hconc
    have hhalf : 1 / 2 * φ w ≤ (z / 2) / (z - w) * φ w :=
      mul_le_mul_of_nonneg_right hθ₁_ge hpos.le
    have hneg_z : -|φ z| ≤ (z / 2 - w) / (z - w) * φ z := by
      have h1 : (z / 2 - w) / (z - w) * (-|φ z|) ≤ (z / 2 - w) / (z - w) * φ z :=
        mul_le_mul_of_nonneg_left (neg_abs_le (φ z)) hθ₂_nn
      have h2 : -|φ z| ≤ (z / 2 - w) / (z - w) * (-|φ z|) := by nlinarith [abs_nonneg (φ z)]
      exact h2.trans h1
    have hmax : -max |φ 0| |φ z| ≤ (z / 2 - w) / (z - w) * φ z :=
      (neg_le_neg (le_max_right _ _)).trans hneg_z
    linarith
  · have hw_pos : 0 < w := lt_trans (half_pos hzpos) hw_gt
    have hθ₁_nn : 0 ≤ (w - z / 2) / w := div_nonneg (sub_nonneg.mpr hw_gt.le) hw_pos.le
    have hθ₁_le : (w - z / 2) / w ≤ 1 := by
      rw [div_le_one hw_pos]; linarith [hzpos]
    have hθ₂_ge : (1 / 2 : ℝ) ≤ (z / 2) / w := by
      rw [le_div_iff₀ hw_pos]; linarith [hw.2]
    have hcomb : (w - z / 2) / w * 0 + (z / 2) / w * w = z / 2 := by
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hw_pos.ne']
    have hsum : (w - z / 2) / w + (z / 2) / w = 1 := by
      field_simp [hw_pos.ne']; ring
    have hconc := hφ.2 (Set.mem_Ici.mpr le_rfl) (hw.1) hθ₁_nn (by positivity) hsum
    simp only [smul_eq_mul, hcomb] at hconc
    have hhalf : 1 / 2 * φ w ≤ (z / 2) / w * φ w :=
      mul_le_mul_of_nonneg_right hθ₂_ge hpos.le
    have hneg_0 : -|φ 0| ≤ (w - z / 2) / w * φ 0 := by
      have h1 : (w - z / 2) / w * (-|φ 0|) ≤ (w - z / 2) / w * φ 0 :=
        mul_le_mul_of_nonneg_left (neg_abs_le (φ 0)) hθ₁_nn
      have h2 : -|φ 0| ≤ (w - z / 2) / w * (-|φ 0|) := by nlinarith [abs_nonneg (φ 0)]
      exact h2.trans h1
    have hmax : -max |φ 0| |φ z| ≤ (w - z / 2) / w * φ 0 :=
      (neg_le_neg (le_max_left _ _)).trans hneg_0
    linarith

/-- Boundedness above of the supremum-shift image when `φ` is concave on `Set.Ici 0`. -/
theorem bddAbove_supShiftEnvelope_image_of_concaveOn {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove ((fun τ ↦ φ (t - τ) + c * τ) '' Set.Icc 0 t) := by
  obtain ⟨M, hM⟩ := bddAbove_image_Icc_of_concaveOn hφ ht
  refine ⟨M + |c| * t, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have h1 : φ (t - τ) ≤ M := hM ⟨t - τ, ⟨sub_nonneg.mpr hτ.2, sub_le_self t hτ.1⟩, rfl⟩
  have h2 : c * τ ≤ |c| * t :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) hτ.1).trans
      (mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg c))
  exact add_le_add h1 h2

/-- Pointwise lower bound on `PaperLib.Real.supShiftEnvelope` given `BddAbove`. -/
theorem le_supShiftEnvelope {φ : ℝ → ℝ} {c t τ : ℝ}
    (hbdd : BddAbove ((fun s ↦ φ (t - s) + c * s) '' Set.Icc 0 t))
    (hτ : τ ∈ Set.Icc 0 t) :
    φ (t - τ) + c * τ ≤ supShiftEnvelope φ c t :=
  le_csSup hbdd (Set.mem_image_of_mem _ hτ)

/-- Pointwise lower bound on `PaperLib.Real.supShiftEnvelope` when `φ` is monotone on
`Set.Ici 0`. -/
theorem le_supShiftEnvelope_of_monotoneOn {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (c : ℝ) {t τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    φ (t - τ) + c * τ ≤ supShiftEnvelope φ c t :=
  le_supShiftEnvelope (bddAbove_supShiftEnvelope_image_of_monotoneOn hφ_mono c (hτ.1.trans hτ.2)) hτ

/-- Pointwise lower bound on `PaperLib.Real.supShiftEnvelope` when `φ` is concave on
`Set.Ici 0`. -/
theorem le_supShiftEnvelope_of_concaveOn {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (c : ℝ) {t τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    φ (t - τ) + c * τ ≤ supShiftEnvelope φ c t :=
  le_supShiftEnvelope (bddAbove_supShiftEnvelope_image_of_concaveOn hφ c (hτ.1.trans hτ.2)) hτ

/-- Pointwise upper bound on `PaperLib.Real.supShiftEnvelope` for `0 ≤ t`. -/
theorem supShiftEnvelope_le {φ : ℝ → ℝ} {c t M : ℝ} (ht : 0 ≤ t)
    (hle : ∀ τ ∈ Set.Icc 0 t, φ (t - τ) + c * τ ≤ M) :
    supShiftEnvelope φ c t ≤ M := by
  refine csSup_le ⟨φ t + c * 0, 0, ⟨le_rfl, ht⟩, by simp⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact hle τ hτ

/-- Nonnegativity of `PaperLib.Real.supShiftEnvelope` when `φ` is monotone on `Set.Ici 0`,
`0 ≤ φ 0`, and `0 ≤ c`. -/
theorem supShiftEnvelope_nonneg {φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ0 : 0 ≤ φ 0) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ supShiftEnvelope φ c t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [supShiftEnvelope_of_neg φ c ht]
  · have hle := le_supShiftEnvelope_of_monotoneOn hφ_mono c (τ := t) ⟨ht, le_rfl⟩
    rw [sub_self] at hle
    exact (add_nonneg hφ0 (mul_nonneg hc ht)).trans hle

/-- Nonnegativity of `PaperLib.Real.supShiftEnvelope` when `φ` is monotone and nonnegative on
`Set.Ici 0`, for any `c : ℝ`. -/
theorem supShiftEnvelope_nonneg_of_nonneg {φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ φ u) (c t : ℝ) :
    0 ≤ supShiftEnvelope φ c t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [supShiftEnvelope_of_neg φ c ht]
  · have hle := le_supShiftEnvelope_of_monotoneOn hφ_mono c (τ := 0) ⟨le_rfl, ht⟩
    simp only [sub_zero, mul_zero, add_zero] at hle
    exact (hφ_nn t ht).trans hle

/-- If `φ` is monotone nondecreasing on `Set.Ici 0`, then `supShiftEnvelope φ c` is monotone
nondecreasing on `Set.Ici 0` for any `c : ℝ`. -/
theorem monotoneOn_supShiftEnvelope {φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Set.Ici 0)) (c : ℝ) :
    MonotoneOn (supShiftEnvelope φ c) (Set.Ici 0) := by
  intro s hs t _ hst
  refine supShiftEnvelope_le hs fun τ hτ ↦ ?_
  have hτ_t : τ ∈ Set.Icc 0 t := ⟨hτ.1, hτ.2.trans hst⟩
  have hφ_le : φ (s - τ) ≤ φ (t - τ) :=
    hφ_mono (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hτ_t.2) (sub_le_sub_right hst τ)
  exact (add_le_add_left hφ_le (c * τ)).trans (le_supShiftEnvelope_of_monotoneOn hφ_mono c hτ_t)

/-- If `φ` is concave on `Set.Ici 0`, then `supShiftEnvelope φ c` is concave on `Set.Ici 0` for
every `c : ℝ`. -/
theorem concaveOn_supShiftEnvelope {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (c : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (supShiftEnvelope φ c) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · rw [add_zero] at hab; subst hab; simp
  let z : ℝ := a * x + b * y
  have hstep : ∀ τ₁ ∈ Set.Icc 0 x, ∀ τ₂ ∈ Set.Icc 0 y,
      a * (φ (x - τ₁) + c * τ₁) + b * (φ (y - τ₂) + c * τ₂) ≤ supShiftEnvelope φ c z := by
    intro τ₁ hτ₁ τ₂ hτ₂
    let τ : ℝ := a * τ₁ + b * τ₂
    have hτ_mem : τ ∈ Set.Icc 0 z :=
      ⟨add_nonneg (mul_nonneg ha hτ₁.1) (mul_nonneg hb hτ₂.1),
        add_le_add (mul_le_mul_of_nonneg_left hτ₁.2 ha) (mul_le_mul_of_nonneg_left hτ₂.2 hb)⟩
    have hsub_eq : z - τ = a * (x - τ₁) + b * (y - τ₂) := by dsimp [z, τ]; ring
    have hc_eq : c * τ = a * (c * τ₁) + b * (c * τ₂) := by dsimp [τ]; ring
    have hconc := hφ.2 (sub_nonneg.mpr hτ₁.2) (sub_nonneg.mpr hτ₂.2) ha hb hab
    simp only [smul_eq_mul, ← hsub_eq] at hconc
    calc
      a * (φ (x - τ₁) + c * τ₁) + b * (φ (y - τ₂) + c * τ₂) =
          (a * φ (x - τ₁) + b * φ (y - τ₂)) + c * τ := by rw [hc_eq]; ring
      _ ≤ φ (z - τ) + c * τ := add_le_add_left hconc _
      _ ≤ supShiftEnvelope φ c z := le_supShiftEnvelope_of_concaveOn hφ c hτ_mem
  have h1 : ∀ τ₁ ∈ Set.Icc 0 x,
      a * (φ (x - τ₁) + c * τ₁) + b * supShiftEnvelope φ c y ≤ supShiftEnvelope φ c z := by
    intro τ₁ hτ₁
    have hsup_y : supShiftEnvelope φ c y ≤
        (supShiftEnvelope φ c z - a * (φ (x - τ₁) + c * τ₁)) / b := by
      refine supShiftEnvelope_le hy fun τ₂ hτ₂ ↦ (le_div_iff₀ hbpos).mpr ?_
      linarith [hstep τ₁ hτ₁ τ₂ hτ₂]
    have := (le_div_iff₀ hbpos).mp hsup_y
    linarith
  have hsup_x : supShiftEnvelope φ c x ≤
      (supShiftEnvelope φ c z - b * supShiftEnvelope φ c y) / a := by
    refine supShiftEnvelope_le hx fun τ₁ hτ₁ ↦ (le_div_iff₀ hapos).mpr ?_
    linarith [h1 τ₁ hτ₁]
  have := (le_div_iff₀ hapos).mp hsup_x
  linarith

/-- Fractional-power composition: if `H : ℝ → ℝ` is concave and nonnegative on `Set.Ici 0` and
`r ∈ [0, 1]`, then `fun t ↦ H (t ^ r)` is concave on `Set.Ici 0`. -/
theorem concaveOn_comp_rpow_of_concaveOn_nonneg {H : ℝ → ℝ}
    (hH : ConcaveOn ℝ (Set.Ici 0) H) (hHnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ConcaveOn ℝ (Set.Ici 0) (fun t ↦ H (t ^ r)) :=
  ConcaveOn.comp_nonneg_mono hH (monotoneOn_of_concaveOn_nonneg hH hHnn)
    (Real.concaveOn_rpow hr₀ hr₁) (fun _ ht ↦ Real.rpow_nonneg ht r)

/-- **Fractional-power rescaling monotonicity**: if `0 < p ≤ p₂` (in particular `1 ≤ p ≤ p₂`),
then for every `f : ℝ → ℝ≥0∞` and `ε ≥ 0`,
`leastConcaveMajorantENN (fun t ↦ f (t ^ (1 / p₂))) (ε ^ p₂) ≤
  leastConcaveMajorantENN (fun t ↦ f (t ^ (1 / p))) (ε ^ p)`. -/
theorem leastConcaveMajorantENN_rpow_le (f : ℝ → ℝ≥0∞) {p p₂ : ℝ} (hp : 0 < p)
    (hpp₂ : p ≤ p₂) {ε : ℝ} (hε : 0 ≤ ε) :
    leastConcaveMajorantENN (fun t ↦ f (t ^ (1 / p₂))) (ε ^ p₂) ≤
      leastConcaveMajorantENN (fun t ↦ f (t ^ (1 / p))) (ε ^ p) := by
  have hp₂ : 0 < p₂ := hp.trans_le hpp₂
  have hr₀ : 0 ≤ p / p₂ := div_nonneg hp.le hp₂.le
  have hr₁ : p / p₂ ≤ 1 := (div_le_one hp₂).mpr hpp₂
  refine le_leastConcaveMajorantENN_iff.mpr fun H hH hHnn hfH ↦ ?_
  let G : ℝ → ℝ := fun t ↦ H (t ^ (p / p₂))
  have hG : ConcaveOn ℝ (Set.Ici 0) G :=
    concaveOn_comp_rpow_of_concaveOn_nonneg hH hHnn hr₀ hr₁
  have hGnn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ G u :=
    fun u hu ↦ hHnn _ (Real.rpow_nonneg hu _)
  have hfG : ∀ u ∈ Set.Ici (0 : ℝ), f (u ^ (1 / p₂)) ≤ ENNReal.ofReal (G u) := fun u hu ↦ by
    have hpow : (u ^ (p / p₂)) ^ (1 / p) = u ^ (1 / p₂) := by
      rw [← Real.rpow_mul hu, show p / p₂ * (1 / p) = 1 / p₂ by field_simp [hp.ne']]
    rw [← hpow]
    exact hfH (u ^ (p / p₂)) (Real.rpow_nonneg hu _)
  have hle := leastConcaveMajorantENN_le hG hGnn hfG (ε ^ p₂)
  have hε_pow : (ε ^ p₂) ^ (p / p₂) = ε ^ p := by
    rw [← Real.rpow_mul hε, show p₂ * (p / p₂) = p by field_simp [hp₂.ne']]
  simpa [G, hε_pow] using hle

end Real

end ConcaveOperations

/-! ### 4. Univariate Increment Modulus and Least Concave Majorant -/

namespace Real

section IncrementModulus

/-- The *univariate increment modulus* of `γ : ℝ → ℝ` at lag `t : ℝ`, taking values in `ℝ≥0∞`:
`⨆ (s : ℝ) (_ : 0 ≤ s), ENNReal.ofReal (γ (s + t) - γ s)`. -/
@[expose] def incModulus (γ : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s), ENNReal.ofReal (γ (s + t) - γ s)

/-- Definitional expansion of `PaperLib.Real.incModulus`. -/
theorem incModulus_def (γ : ℝ → ℝ) (t : ℝ) :
    incModulus γ t = ⨆ (s : ℝ) (_ : 0 ≤ s), ENNReal.ofReal (γ (s + t) - γ s) := rfl

/-- Each nonnegative basepoint `0 ≤ s` bounds `incModulus γ t` from below. -/
theorem le_incModulus {γ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ENNReal.ofReal (γ (s + t) - γ s) ≤ incModulus γ t :=
  le_iSup₂ (f := fun s (_ : 0 ≤ s) ↦ ENNReal.ofReal (γ (s + t) - γ s)) s hs

/-- Universal upper bound characterization for `incModulus`. -/
theorem incModulus_le {γ : ℝ → ℝ} {t : ℝ} {c : ℝ≥0∞}
    (hle : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal (γ (s + t) - γ s) ≤ c) :
    incModulus γ t ≤ c :=
  iSup₂_le hle

/-- Evaluation of `incModulus γ` at `0`: `incModulus γ 0 = 0`. -/
@[simp, grind =]
theorem incModulus_zero (γ : ℝ → ℝ) : incModulus γ 0 = 0 := by
  simp [incModulus_def]

/-- Anchored-at-zero lower bound: `ENNReal.ofReal (γ t - γ 0) ≤ incModulus γ t`. -/
theorem sub_zero_le_incModulus (γ : ℝ → ℝ) (t : ℝ) :
    ENNReal.ofReal (γ t - γ 0) ≤ incModulus γ t := by
  simpa only [zero_add] using le_incModulus (γ := γ) le_rfl t

/-- If `γ : ℝ → ℝ` is monotone nondecreasing on `Set.Ici 0`, then `incModulus γ` is monotone
nondecreasing on `Set.Ici 0`. -/
theorem monotoneOn_incModulus {γ : ℝ → ℝ} (hγ : MonotoneOn γ (Set.Ici 0)) :
    MonotoneOn (incModulus γ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  refine incModulus_le fun s hs ↦ ?_
  have hγ_le : γ (s + t₁) ≤ γ (s + t₂) :=
    hγ (add_nonneg hs ht₁) (add_nonneg hs (ht₁.trans ht₁₂)) (add_le_add_right ht₁₂ s)
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right hγ_le (γ s))).trans (le_incModulus hs t₂)

/-- Linear bound on `incModulus γ t` from one-sided Lipschitz growth on `Set.Ici 0`. -/
theorem incModulus_le_mul_of_sub_le {γ : ℝ → ℝ} {L : ℝ}
    (hγ : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → γ y - γ x ≤ L * (y - x)) {t : ℝ} (ht : 0 ≤ t) :
    incModulus γ t ≤ ENNReal.ofReal (L * t) := by
  refine incModulus_le fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
  simpa only [add_sub_cancel_left] using hγ hs (le_add_of_nonneg_right ht)

/-- Linear bound on `incModulus γ t` when `γ` is `L`-Lipschitz on `Set.Ici 0`. -/
theorem incModulus_le_mul_of_lipschitz {γ : ℝ → ℝ} {L : ℝ≥0}
    (hγ : LipschitzOnWith L γ (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    incModulus γ t ≤ ENNReal.ofReal (L * t) := by
  refine incModulus_le_mul_of_sub_le (fun {x y} hx hxy ↦ ?_) ht
  have hdist := hγ.dist_le_mul y (hx.trans hxy) x hx
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
  exact (le_abs_self _).trans hdist

/-- Linear upper bound on `leastConcaveMajorantENN (incModulus γ)` from one-sided nonnegative
Lipschitz growth on `Set.Ici 0`. -/
theorem leastConcaveMajorantENN_incModulus_le_mul_of_sub_le {γ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hγ : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → γ y - γ x ≤ L * (y - x)) (t : ℝ) :
    leastConcaveMajorantENN (incModulus γ) t ≤ ENNReal.ofReal (L * t) := by
  simpa only [add_zero] using leastConcaveMajorantENN_le_affine hL le_rfl
    (fun u hu ↦ by simpa only [add_zero] using incModulus_le_mul_of_sub_le hγ hu) t

/-- Linear upper bound on `leastConcaveMajorantENN (incModulus γ)` when `γ` is `L`-Lipschitz on
`Set.Ici 0`. -/
theorem leastConcaveMajorantENN_incModulus_le_mul_of_lipschitz {γ : ℝ → ℝ} {L : ℝ≥0}
    (hγ : LipschitzOnWith L γ (Set.Ici 0)) (t : ℝ) :
    leastConcaveMajorantENN (incModulus γ) t ≤ ENNReal.ofReal (L * t) := by
  simpa only [add_zero] using leastConcaveMajorantENN_le_affine L.coe_nonneg le_rfl
    (fun u hu ↦ by simpa only [add_zero] using incModulus_le_mul_of_lipschitz hγ hu) t

/-- Subadditivity of increments for any concave function `γ` on `Set.Ici 0`:
`γ (s + t) - γ s ≤ γ t - γ 0` for all `0 ≤ s` and `0 ≤ t`. -/
theorem concaveOn_sub_le_sub_zero {γ : ℝ → ℝ} (hγ : ConcaveOn ℝ (Set.Ici 0) γ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    γ (s + t) - γ s ≤ γ t - γ 0 := by
  rcases eq_or_lt_of_le (add_nonneg hs ht) with hsum0 | hsum_pos
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    subst hs0; subst ht0; simp
  · have hs_conc := hγ.2 (add_nonneg hs ht) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg hs hsum_pos.le) (div_nonneg ht hsum_pos.le)
      (by rw [← add_div, div_self hsum_pos.ne'])
    have ht_conc := hγ.2 (add_nonneg hs ht) (Set.mem_Ici.mpr le_rfl)
      (div_nonneg ht hsum_pos.le) (div_nonneg hs hsum_pos.le)
      (by rw [← add_div, add_comm, div_self hsum_pos.ne'])
    simp only [smul_eq_mul] at hs_conc ht_conc
    have hax : s / (s + t) * (s + t) + t / (s + t) * 0 = s := by
      rw [mul_zero, add_zero, div_mul_cancel₀ _ hsum_pos.ne']
    have hay : t / (s + t) * (s + t) + s / (s + t) * 0 = t := by
      rw [mul_zero, add_zero, div_mul_cancel₀ _ hsum_pos.ne']
    rw [hax] at hs_conc
    rw [hay] at ht_conc
    have hcoeff : s / (s + t) + t / (s + t) = 1 := by rw [← add_div, div_self hsum_pos.ne']
    have hsum := add_le_add hs_conc ht_conc
    have hring : (s / (s + t) * γ (s + t) + t / (s + t) * γ 0) +
        (t / (s + t) * γ (s + t) + s / (s + t) * γ 0) =
        (s / (s + t) + t / (s + t)) * (γ (s + t) + γ 0) := by ring
    rw [hring, hcoeff, one_mul] at hsum
    linarith

/-- For any concave `γ` on `Set.Ici 0`, the increment modulus at `t ≥ 0` collapses to
`ENNReal.ofReal (γ t - γ 0)`. -/
theorem incModulus_eq_of_concaveOn {γ : ℝ → ℝ} (hγ : ConcaveOn ℝ (Set.Ici 0) γ)
    {t : ℝ} (ht : 0 ≤ t) :
    incModulus γ t = ENNReal.ofReal (γ t - γ 0) := by
  refine le_antisymm ?_ (sub_zero_le_incModulus γ t)
  exact incModulus_le fun s hs ↦ ENNReal.ofReal_le_ofReal (concaveOn_sub_le_sub_zero hγ hs ht)

/-- For any concave, monotone nondecreasing `γ` on `Set.Ici 0`, the least concave majorant of
`incModulus γ` at `t ≥ 0` equals `ENNReal.ofReal (γ t - γ 0)`. -/
theorem leastConcaveMajorantENN_incModulus_eq_of_concaveOn {γ : ℝ → ℝ}
    (hγ : ConcaveOn ℝ (Set.Ici 0) γ) (hγ_mono : MonotoneOn γ (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    leastConcaveMajorantENN (incModulus γ) t = ENNReal.ofReal (γ t - γ 0) := by
  let H : ℝ → ℝ := fun u ↦ γ u - γ 0
  have hH_conc : ConcaveOn ℝ (Set.Ici 0) H :=
    (hγ.add_const (-γ 0)).congr fun _ _ ↦ by simp [H, sub_eq_add_neg]
  have hH_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ H u := fun u hu ↦
    sub_nonneg.mpr (hγ_mono (Set.mem_Ici.mpr le_rfl) hu hu)
  have hle : leastConcaveMajorantENN (incModulus γ) t ≤ ENNReal.ofReal (H t) :=
    leastConcaveMajorantENN_le hH_conc hH_nn
      (fun u hu ↦ (incModulus_eq_of_concaveOn hγ hu).le) t
  have hge : ENNReal.ofReal (H t) ≤ leastConcaveMajorantENN (incModulus γ) t := by
    rw [← incModulus_eq_of_concaveOn hγ ht]
    exact le_leastConcaveMajorantENN ht
  exact le_antisymm hle hge

/-- Fixed-point recovery for `incModulus γ`: when `incModulus γ` is finite on `Set.Ici 0` and
`fun t ↦ (incModulus γ t).toReal` is concave on `Set.Ici 0`, `leastConcaveMajorantENN
(incModulus γ) t = incModulus γ t` for every `t ≥ 0`. -/
theorem leastConcaveMajorantENN_incModulus_eq_self {γ : ℝ → ℝ}
    (hfin : ∀ u ∈ Set.Ici (0 : ℝ), incModulus γ u ≠ ⊤)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (fun t ↦ (incModulus γ t).toReal))
    {t : ℝ} (ht : 0 ≤ t) :
    leastConcaveMajorantENN (incModulus γ) t = incModulus γ t :=
  leastConcaveMajorantENN_eq_self_of_concaveOn_toReal hfin hconc ht

end IncrementModulus

/-! ### 5. Concrete Shift-Envelope and Increment-Modulus Witnesses -/

section Witnesses

/-- **Linear shift-envelope witness**: for `φ u = min u 1` and shift rate `c = 2`,
`supShiftEnvelope φ 2 t = 2 * t` for all `t ≥ 0`, preserving concavity and monotonicity on
`Set.Ici 0`. -/
private theorem supShiftEnvelope_min_witness :
    let φ : ℝ → ℝ := fun u ↦ min u 1
    ConcaveOn ℝ (Set.Ici 0) φ ∧
      MonotoneOn φ (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), supShiftEnvelope φ 2 t = 2 * t) ∧
      ConcaveOn ℝ (Set.Ici 0) (supShiftEnvelope φ 2) ∧
      MonotoneOn (supShiftEnvelope φ 2) (Set.Ici 0) := by
  intro φ
  have hconc : ConcaveOn ℝ (Set.Ici 0) φ :=
    (concaveOn_id (convex_Ici 0)).inf (concaveOn_const 1 (convex_Ici 0))
  have hmono : MonotoneOn φ (Set.Ici 0) := fun _ _ _ _ hxy ↦ min_le_min hxy le_rfl
  have heval : ∀ t ∈ Set.Ici (0 : ℝ), supShiftEnvelope φ 2 t = 2 * t := by
    intro t ht
    refine le_antisymm ?_ ?_
    · refine supShiftEnvelope_le ht fun τ hτ ↦ ?_
      have h1 : min (t - τ) 1 ≤ t - τ := min_le_left _ _
      linarith [hτ.2]
    · have hle := le_supShiftEnvelope_of_monotoneOn hmono 2 (τ := t) ⟨ht, le_rfl⟩
      simpa [φ] using hle
  exact ⟨hconc, hmono, heval, concaveOn_supShiftEnvelope hconc 2,
    monotoneOn_supShiftEnvelope hmono 2⟩

/-- **Piecewise non-affine shift-envelope witness**: for `φ u = min u 1` and `c = 1 / 2`,
`supShiftEnvelope φ (1 / 2) t = min t ((t + 1) / 2)` for all `t ≥ 0`, with interior attainment at
`τ = t - 1` for `t > 1`. -/
private theorem supShiftEnvelope_min_half_witness :
    let φ : ℝ → ℝ := fun u ↦ min u 1
    (∀ t ∈ Set.Ici (0 : ℝ), supShiftEnvelope φ (1 / 2) t = min t ((t + 1) / 2)) ∧
      supShiftEnvelope φ (1 / 2) 2 = 3 / 2 := by
  intro φ
  have hmono : MonotoneOn φ (Set.Ici 0) := fun _ _ _ _ hxy ↦ min_le_min hxy le_rfl
  have heval : ∀ t ∈ Set.Ici (0 : ℝ), supShiftEnvelope φ (1 / 2) t = min t ((t + 1) / 2) := by
    intro t ht
    refine le_antisymm ?_ ?_
    · refine supShiftEnvelope_le ht fun τ hτ ↦ ?_
      refine le_min ?_ ?_
      · have h1 : min (t - τ) 1 ≤ t - τ := min_le_left _ _
        dsimp [φ]; linarith [hτ.1]
      · dsimp [φ]
        rcases le_or_gt τ (t - 1) with hle | hgt
        · have h2 : min (t - τ) 1 ≤ 1 := min_le_right _ _
          linarith
        · have h1 : min (t - τ) 1 ≤ t - τ := min_le_left _ _
          linarith
    · rcases le_or_gt t 1 with ht1 | ht1
      · rw [min_eq_left (by linarith)]
        have hle := le_supShiftEnvelope_of_monotoneOn hmono (1 / 2) (τ := 0) ⟨le_rfl, ht⟩
        simpa [φ, min_eq_left ht1] using hle
      · rw [min_eq_right (by linarith)]
        have hmem : t - 1 ∈ Set.Icc 0 t := ⟨by linarith, by linarith⟩
        have hle := le_supShiftEnvelope_of_monotoneOn hmono (1 / 2) hmem
        have hmin : min (t - (t - 1)) 1 = 1 := by norm_num
        dsimp [φ] at hle
        rw [hmin] at hle
        linarith
  refine ⟨heval, ?_⟩
  rw [heval 2 (by norm_num)]
  norm_num

/-- **Quadratic increment blowup**: for `γ u = u ^ 2`, `incModulus γ t = ⊤` for all `t > 0`. -/
theorem incModulus_sq_eq_top {t : ℝ} (ht : 0 < t) :
    incModulus (fun u : ℝ ↦ u ^ 2) t = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let s : ℝ := max 0 ((r : ℝ) / (2 * t))
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs_ge : (r : ℝ) / (2 * t) ≤ s := le_max_right _ _
  have hmul : (r : ℝ) ≤ (s + t) ^ 2 - s ^ 2 := by
    have h2 : (r : ℝ) ≤ 2 * s * t := by
      have hr : (r : ℝ) = 2 * ((r : ℝ) / (2 * t)) * t := by field_simp [ht.ne']
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs_ge (by norm_num : (0 : ℝ) ≤ 2)) ht.le]
    nlinarith [sq_nonneg t]
  have hle : (r : ℝ≥0∞) ≤ ENNReal.ofReal ((s + t) ^ 2 - s ^ 2) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hmul
  exact hle.trans (le_incModulus (γ := fun u : ℝ ↦ u ^ 2) hs0 t)

/-- Corollary: the least concave majorant of the increment modulus of `u ↦ u ^ 2` is identically
`⊤` on `ℝ` (including at `0`). -/
theorem leastConcaveMajorantENN_incModulus_sq_eq_top (t : ℝ) :
    leastConcaveMajorantENN (incModulus (fun u : ℝ ↦ u ^ 2)) t = ⊤ :=
  leastConcaveMajorantENN_eq_top_of_eq_top zero_le_one (incModulus_sq_eq_top zero_lt_one) t

/-- **Square-root increment exactness**: for `γ u = √u` and any `t ≥ 0`,
`incModulus Real.sqrt t = ENNReal.ofReal (√t)` and
`leastConcaveMajorantENN (incModulus Real.sqrt) t = ENNReal.ofReal (√t)`. -/
theorem incModulus_sqrt_eq {t : ℝ} (ht : 0 ≤ t) :
    incModulus Real.sqrt t = ENNReal.ofReal (√t) ∧
      leastConcaveMajorantENN (incModulus Real.sqrt) t = ENNReal.ofReal (√t) := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := Real.strictConcaveOn_sqrt.concaveOn
  have hmono : MonotoneOn Real.sqrt (Set.Ici 0) := fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy
  refine ⟨?_, ?_⟩
  · simpa only [Real.sqrt_zero, sub_zero] using incModulus_eq_of_concaveOn hconc ht
  · simpa only [Real.sqrt_zero, sub_zero] using
      leastConcaveMajorantENN_incModulus_eq_of_concaveOn hconc hmono ht

end Witnesses

end Real

end PaperLib
