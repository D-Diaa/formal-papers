module

public import PaperLib.Analysis.SpecificLimits.NestedRadical
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Analysis.Convex.ConcaveExpMoments
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concave Continued Compositions and Herschfeld's Convergence Theorem

This module develops one-dimensional convex analysis and dynamical convergence theory for finite
and infinite continued compositions of the form
$$h\bigl(a_0 + h\bigl(a_1 + \dots + h(a_{n-1} + x)\dots\bigr)\bigr)$$
on `[0, ∞)`:

1. **Four-point concave difference inequalities and monotone composition**: shifted increment
   monotonicity `h (b + u) - h (b + l) ≤ h (s + u) - h (s + l)` for concave functions on `[0, ∞)`
   and on `ℝ` (`ConcaveOn.add_sub_le_add_sub`, `ConcaveOn.add_sub_le_add_sub_univ`), strict
   inequality under strict concavity (`StrictConcaveOn.add_sub_lt_sub_zero`,
   `StrictConcaveOn.add_sub_lt_add_sub`), sharpness of strict concavity witnessed by `id`
   (`ConcaveOn.exists_concaveOn_Ici_add_sub_eq`), and composition preservation
   `ConcaveOn.comp_monotoneOn` / `ConcaveOn.comp_monotoneOn_Ici` without assuming convexity of the
   image `g '' s`.
2. **Finite continued compositions**: recursive operator `Real.continuedComp`, concatenation and
   congruence identities (`Real.continuedComp_add`, `Real.continuedComp_succ_right`,
   `Real.continuedComp_congr`, `Real.continuedComp_const_zero`), preservation of nonnegativity,
   monotonicity, strict right-monotonicity, and concavity on `[0, ∞)`
   (`Real.continuedComp_nonneg`, `Real.continuedComp_mono`, `Real.continuedComp_mono_right`,
   `Real.continuedComp_strictMono_right`, `Real.concaveOn_continuedComp`), and the nested concave
   difference inequality `Real.continuedComp_sub_le_continuedComp_sub`.
3. **Contractive iteration to zero and continued arctangents**: global convergence to `0` of
   iterates `f^[n] x` for continuous maps satisfying `∀ x ≠ 0, |f x| < |x|`
   (`Real.tendsto_iterate_zero_of_abs_lt`), necessity of continuity
   (`Real.exists_not_tendsto_iterate_zero_of_not_continuous`), strict concavity and vanishing
   iterates of `Real.arctan` (`Real.strictConcaveOn_arctan_Ici`, `Real.concaveOn_arctan_Ici`,
   `Real.tendsto_iterate_arctan_zero`), and unconditional convergence of continued arctangents for
   every nonnegative sequence with uniform error bound `Real.arctan^[n] (Real.pi / 2)`
   (`Real.exists_tendsto_continuedComp_arctan`).
4. **Nested square-root radicals and Herschfeld's convergence theorem**: identification of
   `Real.continuedComp Real.sqrt` with the unit-multiplier specialization of `Real.nestedSqrt`
   (`Real.continuedComp_sqrt_eq_nestedSqrt`, `Real.monotone_nestedSqrt`), exponential contraction
   of constant-`1` nested radicals to `Real.goldenRatio` from any initial seed `x ≥ 0`
   (`Real.sqrt_one_add_goldenRatio`, `Real.continuedComp_sqrt_const_one_goldenRatio`,
   `Real.abs_continuedComp_sqrt_const_one_sub_goldenRatio_le`,
   `Real.tendsto_continuedComp_sqrt_const_one`, `Real.tendsto_nestedSqrt_const_one`), dyadic-power
   homogeneity `Real.continuedComp_sqrt_mul`, the two-term swap inequality
   `Real.sqrt_sq_add_sqrt_pow_four_le`, two-sided Herschfeld radical estimates
   (`Real.rpow_le_nestedSqrt`, `Real.nestedSqrt_le_mul_goldenRatio`), and Herschfeld's necessary
   and sufficient dyadic-root boundedness criterion `Real.herschfeld_tendsto_nestedSqrt_iff`.

## Main declarations

* `ConcaveOn.add_sub_le_add_sub`, `ConcaveOn.add_sub_le_add_sub_univ`
* `StrictConcaveOn.add_sub_lt_sub_zero`, `StrictConcaveOn.add_sub_lt_add_sub`
* `ConcaveOn.exists_concaveOn_Ici_add_sub_eq`
* `ConcaveOn.comp_monotoneOn`, `ConcaveOn.comp_monotoneOn_Ici`
* `Real.continuedComp`, `Real.continuedComp_add`, `Real.continuedComp_succ_right`,
  `Real.continuedComp_congr`, `Real.continuedComp_const_zero`
* `Real.continuedComp_nonneg`, `Real.continuedComp_mono`, `Real.continuedComp_mono_right`,
  `Real.continuedComp_strictMono_right`, `Real.concaveOn_continuedComp`
* `Real.continuedComp_sub_le_continuedComp_sub`
* `Real.tendsto_iterate_zero_of_abs_lt`,
  `Real.exists_not_tendsto_iterate_zero_of_not_continuous`
* `Real.strictConcaveOn_arctan_Ici`, `Real.concaveOn_arctan_Ici`,
  `Real.tendsto_iterate_arctan_zero`, `Real.exists_tendsto_continuedComp_arctan`
* `Real.continuedComp_sqrt_eq_nestedSqrt`, `Real.monotone_nestedSqrt`,
  `Real.sqrt_one_add_goldenRatio`, `Real.continuedComp_sqrt_const_one_goldenRatio`,
  `Real.abs_continuedComp_sqrt_const_one_sub_goldenRatio_le`,
  `Real.tendsto_continuedComp_sqrt_const_one`, `Real.tendsto_nestedSqrt_const_one`
* `Real.continuedComp_sqrt_mul`, `Real.sqrt_sq_add_sqrt_pow_four_le`,
  `Real.rpow_le_nestedSqrt`, `Real.nestedSqrt_le_mul_goldenRatio`,
  `Real.herschfeld_tendsto_nestedSqrt_iff`
-/

open Filter Set Topology

/-! ### 1. Four-point concave difference inequalities and monotone composition -/

private lemma four_point_shift_sub_sub (h : ℝ → ℝ) (s b l u : ℝ) :
    (h (s + l + (b - s + (u - l))) - h (s + l + (b - s))) -
      (h (s + l + (u - l)) - h (s + l + 0)) =
      (h (b + u) - h (b + l)) - (h (s + u) - h (s + l)) := by
  have h1 : s + l + (b - s + (u - l)) = b + u := by ring
  have h2 : s + l + (b - s) = b + l := by ring
  have h3 : s + l + (u - l) = s + u := by ring
  have h4 : s + l + 0 = s + l := by ring
  rw [h1, h2, h3, h4]

namespace ConcaveOn

/-- Four-point concave increment inequality on `[0, ∞)`: if `h : ℝ → ℝ` is concave on `[0, ∞)`,
`0 ≤ s ≤ b`, and `0 ≤ l ≤ u`, then `h (b + u) - h (b + l) ≤ h (s + u) - h (s + l)`. -/
public theorem add_sub_le_add_sub {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h)
    {s b l u : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (hl : 0 ≤ l) (hlu : l ≤ u) :
    h (b + u) - h (b + l) ≤ h (s + u) - h (s + l) := by
  have hg : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ h (s + l + t)) :=
    (hh.translate_right (s + l)).subset
      (fun t (ht : 0 ≤ t) ↦ show 0 ≤ s + l + t by linarith) (convex_Ici 0)
  have hsub := hg.add_sub_le_sub_zero (sub_nonneg.mpr hsb) (sub_nonneg.mpr hlu)
  linarith [four_point_shift_sub_sub h s b l u]

/-- Four-point concave increment inequality on `ℝ`: if `h : ℝ → ℝ` is concave on `Set.univ`,
`s ≤ b`, and `l ≤ u`, then `h (b + u) - h (b + l) ≤ h (s + u) - h (s + l)`. -/
public theorem add_sub_le_add_sub_univ {h : ℝ → ℝ} (hh : ConcaveOn ℝ Set.univ h)
    {s b l u : ℝ} (hsb : s ≤ b) (hlu : l ≤ u) :
    h (b + u) - h (b + l) ≤ h (s + u) - h (s + l) := by
  have hg : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ h (s + l + t)) :=
    (hh.translate_right (s + l)).subset (Set.subset_univ _) (convex_Ici 0)
  have hsub := hg.add_sub_le_sub_zero (sub_nonneg.mpr hsb) (sub_nonneg.mpr hlu)
  linarith [four_point_shift_sub_sub h s b l u]

/-- Sharpness of strict concavity in the four-point increment inequality: there exists a function
`h : ℝ → ℝ` (witnessed by `id`) that is concave and nondecreasing on `[0, ∞)` and maps `[0, ∞)`
into `[0, ∞)`, together with points `0 ≤ s < b` and `0 ≤ l < u`, such that equality
`h (b + u) - h (b + l) = h (s + u) - h (s + l)` holds. -/
public theorem exists_concaveOn_Ici_add_sub_eq :
    ∃ (h : ℝ → ℝ) (s b l u : ℝ),
      ConcaveOn ℝ (Set.Ici (0 : ℝ)) h ∧
      MonotoneOn h (Set.Ici (0 : ℝ)) ∧
      Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) ∧
      0 ≤ s ∧ s < b ∧ 0 ≤ l ∧ l < u ∧
      h (b + u) - h (b + l) = h (s + u) - h (s + l) :=
  ⟨id, 1, 2, 1, 2, concaveOn_id (convex_Ici 0), monotone_id.monotoneOn _, fun _ hx ↦ hx,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- If `f : α → β` is concave and nondecreasing on a `𝕜`-convex set `t`, `g : E → α` is `𝕜`-concave
on `s`, and `g` maps `s` into `t`, then `f ∘ g` is `𝕜`-concave on `s` (without assuming `g '' s`
is convex). -/
public theorem comp_monotoneOn {𝕜 E α β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β] [PartialOrder β]
    [SMul 𝕜 E] [SMul 𝕜 α] [SMul 𝕜 β] {s : Set E} {t : Set α} {f : α → β} {g : E → α}
    (hf : ConcaveOn 𝕜 t f) (hg : ConcaveOn 𝕜 s g) (hfm : MonotoneOn f t)
    (hst : Set.MapsTo g s t) :
    ConcaveOn 𝕜 s (f ∘ g) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hgx : g x ∈ t := hst hx
  have hgy : g y ∈ t := hst hy
  have hcomb_s : a • x + b • y ∈ s := hg.1 hx hy ha hb hab
  have hcomb_t : a • g x + b • g y ∈ t := hf.1 hgx hgy ha hb hab
  calc a • (f ∘ g) x + b • (f ∘ g) y
      ≤ f (a • g x + b • g y) := hf.2 hgx hgy ha hb hab
    _ ≤ f (g (a • x + b • y)) := hfm hcomb_t (hst hcomb_s) (hg.2 hx hy ha hb hab)

/-- Specialization of `ConcaveOn.comp_monotoneOn` to `[0, ∞)` in `ℝ`. -/
public theorem comp_monotoneOn_Ici {f g : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hg : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) (hfm : MonotoneOn f (Set.Ici (0 : ℝ)))
    (hst : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ))) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (f ∘ g) :=
  hf.comp_monotoneOn hg hfm hst

end ConcaveOn

namespace StrictConcaveOn

/-- Strict increment subadditivity on `[0, ∞)`: if `h : ℝ → ℝ` is strictly concave on `[0, ∞)`,
then `h (u + d) - h u < h d - h 0` for all `u > 0` and `d > 0`. -/
public theorem add_sub_lt_sub_zero {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) h)
    {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    h (u + d) - h u < h d - h 0 := by
  have hs : 0 < u + d := add_pos hu hd
  have ha : 0 < u / (u + d) := div_pos hu hs
  have hb : 0 < d / (u + d) := div_pos hd hs
  have hab : u / (u + d) + d / (u + d) = 1 := by rw [← add_div, div_self hs.ne']
  have h1 := hh.2 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
    (show u + d ∈ Set.Ici (0 : ℝ) from hs.le) hs.ne hb ha (by linarith)
  have h2 := hh.2 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
    (show u + d ∈ Set.Ici (0 : ℝ) from hs.le) hs.ne ha hb hab
  have harg1 : (d / (u + d)) • (0 : ℝ) + (u / (u + d)) • (u + d) = u := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs.ne']
  have harg2 : (u / (u + d)) • (0 : ℝ) + (d / (u + d)) • (u + d) = d := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs.ne']
  rw [harg1] at h1
  rw [harg2] at h2
  simp only [smul_eq_mul] at h1 h2
  have hsum : h 0 + h (u + d) < h u + h d := by
    have hlt : (d / (u + d) + u / (u + d)) * h 0 +
        (u / (u + d) + d / (u + d)) * h (u + d) < h u + h d := by linarith
    rw [add_comm (d / (u + d)) (u / (u + d)), hab, one_mul, one_mul] at hlt
    exact hlt
  linarith

/-- Strict four-point concave increment inequality on `[0, ∞)`: if `h : ℝ → ℝ` is strictly concave
on `[0, ∞)`, `0 ≤ s < b`, and `0 ≤ l < u`, then `h (b + u) - h (b + l) < h (s + u) - h (s + l)`. -/
public theorem add_sub_lt_add_sub {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) h)
    {s b l u : ℝ} (hs : 0 ≤ s) (hsb : s < b) (hl : 0 ≤ l) (hlu : l < u) :
    h (b + u) - h (b + l) < h (s + u) - h (s + l) := by
  have hg : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ h (s + l + t)) := by
    refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy p q hp hq hpq ↦ ?_⟩
    have hcomb : p • (s + l + x) + q • (s + l + y) = s + l + (p • x + q • y) := by
      simp only [smul_eq_mul]
      calc p * (s + l + x) + q * (s + l + y)
          = (p + q) * (s + l) + (p * x + q * y) := by ring
        _ = s + l + (p * x + q * y) := by rw [hpq, one_mul]
    have hstrict := hh.2 (show 0 ≤ s + l + x by linarith) (show 0 ≤ s + l + y by linarith)
      (fun heq ↦ hxy (by linarith)) hp hq hpq
    rwa [hcomb] at hstrict
  have hsub := hg.add_sub_lt_sub_zero (sub_pos.mpr hsb) (sub_pos.mpr hlu)
  linarith [four_point_shift_sub_sub h s b l u]

end StrictConcaveOn

namespace Real

/-! ### 2. Finite continued compositions and the nested concave difference inequality -/

/-- Finite depth-`n` continued additive composition
`h (a 0 + h (a 1 + ... + h (a (n - 1) + x) ...))` evaluated at terminal seed `x`. -/
@[expose] public def continuedComp (h : ℝ → ℝ) (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => h (a 0 + continuedComp h (fun k ↦ a (k + 1)) n x)

/-- Unfolding characterization of `Real.continuedComp`. -/
public theorem continuedComp_def (h : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    continuedComp h a n x =
      match n with
      | 0 => x
      | m + 1 => h (a 0 + continuedComp h (fun k ↦ a (k + 1)) m x) := by
  cases n <;> rfl

@[simp, grind =]
public theorem continuedComp_zero (h : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) :
    continuedComp h a 0 x = x :=
  rfl

@[simp, grind =]
public theorem continuedComp_succ (h : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    continuedComp h a (n + 1) x = h (a 0 + continuedComp h (fun k ↦ a (k + 1)) n x) :=
  rfl

/-- Depth-one evaluation `continuedComp h a 1 x = h (a 0 + x)`. -/
public theorem continuedComp_one (h : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) :
    continuedComp h a 1 x = h (a 0 + x) :=
  rfl

/-- `continuedComp h a n x` depends only on the first `n` terms `a 0, ..., a (n - 1)`. -/
public theorem continuedComp_congr {h : ℝ → ℝ} {a b : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hab : ∀ k < n, a k = b k) :
    continuedComp h a n x = continuedComp h b n x := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [continuedComp_succ]
    rw [hab 0 (Nat.zero_lt_succ n), ih (fun k hk ↦ hab (k + 1) (Nat.succ_lt_succ hk))]

/-- Cocycle / concatenation identity splitting a depth-`(m + n)` continued composition at depth
`m`. -/
public theorem continuedComp_add (h : ℝ → ℝ) (a : ℕ → ℝ) (m n : ℕ) (x : ℝ) :
    continuedComp h a (m + n) x =
      continuedComp h a m (continuedComp h (fun k ↦ a (m + k)) n x) := by
  induction m generalizing a with
  | zero =>
    rw [Nat.zero_add, continuedComp_zero]
    exact continuedComp_congr fun k _ ↦ by rw [Nat.zero_add]
  | succ m ih =>
    rw [Nat.succ_add, continuedComp_succ, continuedComp_succ, ih]
    congr 3
    exact continuedComp_congr fun k _ ↦ congrArg a (by omega)

/-- Right-step expansion `continuedComp h a (n + 1) x = continuedComp h a n (h (a n + x))`. -/
public theorem continuedComp_succ_right (h : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    continuedComp h a (n + 1) x = continuedComp h a n (h (a n + x)) := by
  rw [continuedComp_add h a n 1 x, continuedComp_one, Nat.add_zero]

/-- When all additive shifts vanish, `continuedComp h (fun _ ↦ 0) n` reduces to `n`-fold iteration
`h^[n]`. -/
@[simp, grind =]
public theorem continuedComp_const_zero (h : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    continuedComp h (fun _ ↦ 0) n x = h^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [continuedComp_succ, zero_add, ih, Function.iterate_succ_apply']

/-- If `h` maps `[0, ∞)` into `[0, ∞)`, `a k ≥ 0` for `k < n`, and `x ≥ 0`, then
`continuedComp h a n x ≥ 0`. -/
public theorem continuedComp_nonneg {h : ℝ → ℝ}
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, 0 ≤ a k) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ continuedComp h a n x := by
  induction n generalizing a with
  | zero => exact hx
  | succ n ih =>
    rw [continuedComp_succ]
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_lt_succ n)
    have hrec : 0 ≤ continuedComp h (fun k ↦ a (k + 1)) n x :=
      ih (fun k hk ↦ ha (k + 1) (Nat.succ_lt_succ hk))
    exact hh_maps (add_nonneg ha0 hrec)

/-- Joint monotonicity of `continuedComp h a n x` in the coefficient sequence `a` and terminal
argument `x` on `[0, ∞)`. -/
public theorem continuedComp_mono {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a b : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, 0 ≤ a k) (hab : ∀ k < n, a k ≤ b k)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    continuedComp h a n x ≤ continuedComp h b n y := by
  induction n generalizing a b with
  | zero => exact hxy
  | succ n ih =>
    rw [continuedComp_succ, continuedComp_succ]
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_lt_succ n)
    have hab0 : a 0 ≤ b 0 := hab 0 (Nat.zero_lt_succ n)
    have ha' : ∀ k < n, 0 ≤ a (k + 1) := fun k hk ↦ ha (k + 1) (Nat.succ_lt_succ hk)
    have hab' : ∀ k < n, a (k + 1) ≤ b (k + 1) := fun k hk ↦ hab (k + 1) (Nat.succ_lt_succ hk)
    have hb' : ∀ k < n, 0 ≤ b (k + 1) := fun k hk ↦ (ha' k hk).trans (hab' k hk)
    have hA : 0 ≤ continuedComp h (fun k ↦ a (k + 1)) n x :=
      continuedComp_nonneg hh_maps ha' hx
    have hB : 0 ≤ continuedComp h (fun k ↦ b (k + 1)) n y :=
      continuedComp_nonneg hh_maps hb' (hx.trans hxy)
    exact hh_mono (add_nonneg ha0 hA) (add_nonneg (ha0.trans hab0) hB)
      (add_le_add hab0 (ih ha' hab'))

/-- Monotonicity of `continuedComp h a n` in its terminal argument on `[0, ∞)`. -/
public theorem continuedComp_mono_right {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, 0 ≤ a k) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    continuedComp h a n x ≤ continuedComp h a n y :=
  continuedComp_mono hh_mono hh_maps ha (fun _ _ ↦ le_rfl) hx hxy

/-- Strict monotonicity of `continuedComp h a n` in its terminal argument on `[0, ∞)` when `h` is
strictly increasing on `[0, ∞)`. -/
public theorem continuedComp_strictMono_right {h : ℝ → ℝ}
    (hh_smono : StrictMonoOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, 0 ≤ a k) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    continuedComp h a n x < continuedComp h a n y := by
  induction n generalizing a with
  | zero => exact hxy
  | succ n ih =>
    rw [continuedComp_succ, continuedComp_succ]
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_lt_succ n)
    have ha' : ∀ k < n, 0 ≤ a (k + 1) := fun k hk ↦ ha (k + 1) (Nat.succ_lt_succ hk)
    have hAx : 0 ≤ continuedComp h (fun k ↦ a (k + 1)) n x :=
      continuedComp_nonneg hh_maps ha' hx
    have hAy : 0 ≤ continuedComp h (fun k ↦ a (k + 1)) n y :=
      continuedComp_nonneg hh_maps ha' (hx.trans hxy.le)
    exact hh_smono (add_nonneg ha0 hAx) (add_nonneg ha0 hAy) (add_lt_add_right (ih ha') (a 0))

/-- If `h` is concave and nondecreasing on `[0, ∞)` and maps `[0, ∞)` into `[0, ∞)`, and `a k ≥ 0`
for all `k < n`, then `x ↦ continuedComp h a n x` is concave on `[0, ∞)`. -/
public theorem concaveOn_continuedComp {h : ℝ → ℝ}
    (hh_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h)
    (hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, 0 ≤ a k) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (continuedComp h a n) := by
  induction n generalizing a with
  | zero => exact concaveOn_id (convex_Ici 0)
  | succ n ih =>
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_lt_succ n)
    have ha' : ∀ k < n, 0 ≤ a (k + 1) := fun k hk ↦ ha (k + 1) (Nat.succ_lt_succ hk)
    have hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ))
        (fun x ↦ a 0 + continuedComp h (fun k ↦ a (k + 1)) n x) :=
      (concaveOn_const (a 0) (convex_Ici 0)).add (ih ha')
    have hg_maps : Set.MapsTo (fun x ↦ a 0 + continuedComp h (fun k ↦ a (k + 1)) n x)
        (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
      fun _ hx ↦ add_nonneg ha0 (continuedComp_nonneg hh_maps ha' hx)
    exact hh_conc.comp_monotoneOn_Ici hg_conc hh_mono hg_maps

/-- Inductive engine for the nested concave difference inequality with an arbitrary concave,
nondecreasing outer function `C : ℝ → ℝ` on `[0, ∞)`. -/
private lemma outer_continuedComp_sub_le {h : ℝ → ℝ}
    (hh_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h) (hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ))) :
    ∀ (n : ℕ) {a b : ℕ → ℝ} (_ : ∀ k < n, 0 ≤ a k) (_ : ∀ k < n, a k ≤ b k)
      {l u : ℝ} (_ : 0 ≤ l) (_ : l ≤ u) {C : ℝ → ℝ}
      (_ : ConcaveOn ℝ (Set.Ici (0 : ℝ)) C) (_ : MonotoneOn C (Set.Ici (0 : ℝ))),
      C (continuedComp h b n u) - C (continuedComp h b n l) ≤
        C (continuedComp h a n u) - C (continuedComp h a n l)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => le_rfl
  | n + 1, a, b, ha, hab, l, u, hl, hlu, C, hC_conc, hC_mono => by
    simp only [continuedComp_succ]
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_lt_succ n)
    have hab0 : a 0 ≤ b 0 := hab 0 (Nat.zero_lt_succ n)
    have ha' : ∀ k < n, 0 ≤ a (k + 1) := fun k hk ↦ ha (k + 1) (Nat.succ_lt_succ hk)
    have hab' : ∀ k < n, a (k + 1) ≤ b (k + 1) := fun k hk ↦ hab (k + 1) (Nat.succ_lt_succ hk)
    have hb' : ∀ k < n, 0 ≤ b (k + 1) := fun k hk ↦ (ha' k hk).trans (hab' k hk)
    let F : ℝ → ℝ := C ∘ h
    have hF_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) F :=
      hC_conc.comp_monotoneOn_Ici hh_conc hC_mono hh_maps
    have hF_mono : MonotoneOn F (Set.Ici (0 : ℝ)) := hC_mono.comp hh_mono hh_maps
    have hBl : 0 ≤ continuedComp h (fun k ↦ b (k + 1)) n l :=
      continuedComp_nonneg hh_maps hb' hl
    have hBlu : continuedComp h (fun k ↦ b (k + 1)) n l ≤
        continuedComp h (fun k ↦ b (k + 1)) n u :=
      continuedComp_mono_right hh_mono hh_maps hb' hl hlu
    have hstep1 : F (b 0 + continuedComp h (fun k ↦ b (k + 1)) n u) -
        F (b 0 + continuedComp h (fun k ↦ b (k + 1)) n l) ≤
        F (a 0 + continuedComp h (fun k ↦ b (k + 1)) n u) -
          F (a 0 + continuedComp h (fun k ↦ b (k + 1)) n l) :=
      hF_conc.add_sub_le_add_sub ha0 hab0 hBl hBlu
    let C' : ℝ → ℝ := fun t ↦ F (a 0 + t)
    have hC'_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) C' :=
      (hF_conc.translate_right (a 0)).subset
        (fun t (ht : 0 ≤ t) ↦ add_nonneg ha0 ht) (convex_Ici 0)
    have hC'_mono : MonotoneOn C' (Set.Ici (0 : ℝ)) :=
      fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦
        hF_mono (add_nonneg ha0 hx) (add_nonneg ha0 hy) (add_le_add_right hxy (a 0))
    have hstep2 : C' (continuedComp h (fun k ↦ b (k + 1)) n u) -
        C' (continuedComp h (fun k ↦ b (k + 1)) n l) ≤
        C' (continuedComp h (fun k ↦ a (k + 1)) n u) -
          C' (continuedComp h (fun k ↦ a (k + 1)) n l) :=
      outer_continuedComp_sub_le hh_conc hh_mono hh_maps n ha' hab' hl hlu hC'_conc hC'_mono
    exact hstep1.trans hstep2

/-- Nested concave difference inequality: if `h : ℝ → ℝ` is concave and nondecreasing on `[0, ∞)`
and maps `[0, ∞)` into `[0, ∞)`, `0 ≤ a k ≤ b k` for all `k < n`, and `0 ≤ l ≤ u`, then
`continuedComp h b n u - continuedComp h b n l ≤ continuedComp h a n u - continuedComp h a n l`. -/
public theorem continuedComp_sub_le_continuedComp_sub {h : ℝ → ℝ}
    (hh_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h) (hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a b : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, 0 ≤ a k) (hab : ∀ k < n, a k ≤ b k)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    continuedComp h b n u - continuedComp h b n l ≤
      continuedComp h a n u - continuedComp h a n l :=
  outer_continuedComp_sub_le hh_conc hh_mono hh_maps n ha hab hl hlu
    (concaveOn_id (convex_Ici 0)) (monotone_id.monotoneOn _)

/-! ### 3. Contractive iteration to zero and continued arctangent -/

/-- If `f : ℝ → ℝ` is continuous and satisfies `|f x| < |x|` for every `x ≠ 0`, then for every
initial point `x : ℝ` the iterates `f^[n] x` converge to `0` as `n → ∞`. -/
public theorem tendsto_iterate_zero_of_abs_lt {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lt : ∀ x ≠ 0, |f x| < |x|) (x : ℝ) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0) := by
  have hf0 : f 0 = 0 := by
    have hseq : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
    have hlim1 : Tendsto (fun n : ℕ ↦ |f (n + 1 : ℝ)⁻¹|) atTop (𝓝 |f 0|) :=
      ((continuous_abs.comp hf_cont).continuousAt).tendsto.comp hseq
    have hlim2 : Tendsto (fun n : ℕ ↦ |(n + 1 : ℝ)⁻¹|) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hseq
    have hle : |f 0| ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim2 <|
      Eventually.of_forall fun n ↦ (hf_lt _ (by positivity)).le
    exact abs_nonpos_iff.mp hle
  have hf_le : ∀ y : ℝ, |f y| ≤ |y| := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hf0]
    · exact (hf_lt y hy).le
  let u : ℕ → ℝ := fun n ↦ |f^[n] x|
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [u]
    rw [Function.iterate_succ_apply']
    exact hf_le _
  have hu_bdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
  let L : ℝ := ⨅ n, u n
  have hu_lim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hL_eq : L = 0 := by
    by_contra hL_ne
    have hmem : ∀ n, f^[n] x ∈ Set.Icc (-|x|) |x| := fun n ↦
      abs_le.mp (hu_anti (Nat.zero_le n))
    obtain ⟨z, _, φ, hφ_mono, hz_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hz_abs : |z| = L :=
      tendsto_nhds_unique (continuous_abs.continuousAt.tendsto.comp hz_lim)
        (hu_lim.comp hφ_mono.tendsto_atTop)
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hL_ne
      rw [← hz_abs, hz0, abs_zero]
    have h_step1 : Tendsto (fun k ↦ |f (f^[φ k] x)|) atTop (𝓝 |f z|) :=
      ((continuous_abs.comp hf_cont).continuousAt).tendsto.comp hz_lim
    have hφ_succ : StrictMono (fun k ↦ φ k + 1) :=
      fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1
    have h_step2 : Tendsto (fun k ↦ |f (f^[φ k] x)|) atTop (𝓝 L) := by
      have heq : (fun k ↦ |f (f^[φ k] x)|) = u ∘ (fun k ↦ φ k + 1) := by
        ext k
        dsimp only [u, Function.comp_apply]
        rw [Function.iterate_succ_apply']
      rw [heq]
      exact hu_lim.comp hφ_succ.tendsto_atTop
    have hfz_eq : |f z| = |z| := (tendsto_nhds_unique h_step1 h_step2).trans hz_abs.symm
    exact (hf_lt z hz_ne).ne hfz_eq
  rw [hL_eq] at hu_lim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hu_lim

/-- Continuity is essential in `Real.tendsto_iterate_zero_of_abs_lt`: there exists a discontinuous
function `f : ℝ → ℝ` satisfying `|f x| < |x|` for every `x ≠ 0` whose iterates `f^[n] 2` do not
converge to `0`. -/
public theorem exists_not_tendsto_iterate_zero_of_not_continuous :
    ∃ f : ℝ → ℝ, ¬ Continuous f ∧ (∀ x ≠ 0, |f x| < |x|) ∧
      ¬ Tendsto (fun n ↦ f^[n] 2) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x ↦ if 1 < x then (x + 1) / 2 else x / 2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hcont
    have hinv0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
    have hseq : Tendsto (fun n : ℕ ↦ 1 + (n + 1 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv0
    have hlim1 : Tendsto (fun n : ℕ ↦ f (1 + (n + 1 : ℝ)⁻¹)) atTop (𝓝 (f 1)) :=
      hcont.continuousAt.tendsto.comp hseq
    have hf_seq : ∀ n : ℕ, f (1 + (n + 1 : ℝ)⁻¹) = 1 + (n + 1 : ℝ)⁻¹ / 2 := fun n ↦ by
      have hgt : 1 < 1 + (n + 1 : ℝ)⁻¹ := by
        have hpos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
        linarith
      simp only [f, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
      ring
    have hlim2 : Tendsto (fun n : ℕ ↦ f (1 + (n + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
      rw [funext hf_seq]
      simpa only [add_zero, zero_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hinv0.div_const 2)
    have heq : f 1 = 1 := tendsto_nhds_unique hlim1 hlim2
    simp only [f, lt_irrefl, ↓reduceIte] at heq
    norm_num at heq
  · intro x hx
    dsimp only [f]
    split_ifs with h1
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_div, abs_two]
      exact half_lt_self (abs_pos.mpr hx)
  · have h_gt_one : ∀ n : ℕ, 1 < f^[n] 2 := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simp only [f, ite_eq_left_iff.mpr fun h ↦ (h ih).elim]
        linarith
    intro hlim
    have hle : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto' hlim fun n ↦ (h_gt_one n).le
    norm_num at hle

/-- `Real.arctan` is strictly concave on `[0, ∞)`. -/
public theorem strictConcaveOn_arctan_Ici : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.arctan := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    Real.continuous_arctan.continuousOn ?_
  rw [interior_Ici, Real.deriv_arctan]
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith) hxy
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- `Real.arctan` is concave on `[0, ∞)`. -/
public theorem concaveOn_arctan_Ici : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.arctan :=
  strictConcaveOn_arctan_Ici.concaveOn

/-- Iterates `Real.arctan^[n] x` converge to `0` as `n → ∞` for every `x : ℝ`. -/
public theorem tendsto_iterate_arctan_zero (x : ℝ) :
    Tendsto (fun n ↦ Real.arctan^[n] x) atTop (𝓝 0) :=
  tendsto_iterate_zero_of_abs_lt Real.continuous_arctan (fun _ hx ↦ Real.abs_arctan_lt_abs hx) x

/-- Every continued arctangent with nonnegative shifts `a k ≥ 0` converges to a limit
`L ∈ [0, π / 2]`, with uniform truncation error `0 ≤ L - s_n ≤ Real.arctan^[n] (π / 2)` at every
depth `n`. -/
public theorem exists_tendsto_continuedComp_arctan {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ∃ L ∈ Set.Icc 0 (Real.pi / 2),
      Tendsto (fun n ↦ continuedComp Real.arctan a n 0) atTop (𝓝 L) ∧
        ∀ n, 0 ≤ L - continuedComp Real.arctan a n 0 ∧
          L - continuedComp Real.arctan a n 0 ≤ Real.arctan^[n] (Real.pi / 2) := by
  have hmaps : Set.MapsTo Real.arctan (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
    fun x (hx : 0 ≤ x) ↦ by rw [Set.mem_Ici, ← Real.arctan_zero]; exact Real.arctan_mono hx
  have hmono_atan : MonotoneOn Real.arctan (Set.Ici (0 : ℝ)) := Real.arctan_mono.monotoneOn _
  let s : ℕ → ℝ := fun n ↦ continuedComp Real.arctan a n 0
  have hs_le_pi : ∀ (b : ℕ → ℝ) (n : ℕ), continuedComp Real.arctan b n 0 ≤ Real.pi / 2 := by
    intro b n
    cases n with
    | zero => exact div_nonneg Real.pi_pos.le zero_le_two
    | succ m => exact (Real.arctan_lt_pi_div_two _).le
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [s]
    rw [continuedComp_succ_right, add_zero]
    exact continuedComp_mono_right hmono_atan hmaps (fun k _ ↦ ha k) le_rfl (hmaps (ha n))
  have hs_bdd : BddAbove (Set.range s) := ⟨Real.pi / 2, by rintro _ ⟨n, rfl⟩; exact hs_le_pi a n⟩
  let L : ℝ := ⨆ n, s n
  have hs_lim : Tendsto s atTop (𝓝 L) := tendsto_atTop_ciSup hs_mono hs_bdd
  have h0_le_L : 0 ≤ L := by
    have hle : s 0 ≤ L := le_ciSup hs_bdd 0
    simpa only [s, continuedComp_zero] using hle
  have hL_le_pi : L ≤ Real.pi / 2 := le_of_tendsto' hs_lim (hs_le_pi a)
  refine ⟨L, ⟨h0_le_L, hL_le_pi⟩, hs_lim, fun n ↦ ⟨sub_nonneg.mpr (le_ciSup hs_bdd n), ?_⟩⟩
  have hpi_nn : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le zero_le_two
  have h_upper_diff : ∀ k : ℕ, s (n + k) - s n ≤ Real.arctan^[n] (Real.pi / 2) := fun k ↦ by
    have hsplit : s (n + k) ≤ continuedComp Real.arctan a n (Real.pi / 2) := by
      dsimp only [s]
      rw [continuedComp_add]
      exact continuedComp_mono_right hmono_atan hmaps (fun j _ ↦ ha j)
        (continuedComp_nonneg hmaps (fun j _ ↦ ha (n + j)) le_rfl)
        (hs_le_pi (fun j ↦ a (n + j)) k)
    have hconc_diff := continuedComp_sub_le_continuedComp_sub concaveOn_arctan_Ici hmono_atan
      hmaps (a := fun _ ↦ 0) (b := a) (n := n) (fun _ _ ↦ le_rfl) (fun j _ ↦ ha j)
      le_rfl hpi_nn
    rw [continuedComp_const_zero, continuedComp_const_zero] at hconc_diff
    have hatan_iter_zero : ∀ m : ℕ, Real.arctan^[m] 0 = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, Real.arctan_zero]
    rw [hatan_iter_zero n, sub_zero] at hconc_diff
    dsimp only [s] at hsplit ⊢
    linarith
  have hshift_lim : Tendsto (fun k ↦ s (n + k) - s n) atTop (𝓝 (L - s n)) := by
    have hsubseq : Tendsto (fun k ↦ s (k + n)) atTop (𝓝 L) :=
      hs_lim.comp (tendsto_add_atTop_nat n)
    have hsubseq' : Tendsto (fun k ↦ s (n + k)) atTop (𝓝 L) :=
      hsubseq.congr fun k ↦ congrArg s (Nat.add_comm k n)
    exact hsubseq'.sub_const (s n)
  exact le_of_tendsto' hshift_lim h_upper_diff

/-! ### 4. Nested square-root radicals and Herschfeld's convergence theorem -/

private lemma mapsTo_sqrt_Ici : Set.MapsTo Real.sqrt (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  fun _ _ ↦ Real.sqrt_nonneg _

private lemma monotoneOn_sqrt_Ici : MonotoneOn Real.sqrt (Set.Ici (0 : ℝ)) :=
  fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy

/-- Bridge identifying `Real.continuedComp Real.sqrt a n t` with the unit-multiplier
affine nested square root `Real.nestedSqrt a (fun _ ↦ 1) n t`. -/
public theorem continuedComp_sqrt_eq_nestedSqrt (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    continuedComp Real.sqrt a n t = nestedSqrt a (fun _ ↦ 1) n t := by
  induction n generalizing a with
  | zero => rw [continuedComp_zero, nestedSqrt_zero]
  | succ n ih =>
    rw [continuedComp_succ, nestedSqrt_succ, one_mul, ih]

/-- For any nonnegative sequence `a`, `n ↦ Real.nestedSqrt a (fun _ ↦ 1) n 0` is nondecreasing.
-/
public theorem monotone_nestedSqrt {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    Monotone (fun n ↦ nestedSqrt a (fun _ ↦ 1) n 0) :=
  nestedSqrt_mono_depth ha fun _ ↦ zero_le_one

/-- Fixed-point identity `√(1 + φ) = φ` for the golden ratio `φ = Real.goldenRatio`. -/
public theorem sqrt_one_add_goldenRatio : √(1 + Real.goldenRatio) = Real.goldenRatio := by
  rw [add_comm, ← Real.goldenRatio_sq, Real.sqrt_sq Real.goldenRatio_pos.le]

/-- At terminal seed `Real.goldenRatio`, the constant-`1` continued square root is stationary at
every depth `n`. -/
public theorem continuedComp_sqrt_const_one_goldenRatio (n : ℕ) :
    continuedComp Real.sqrt (fun _ ↦ 1) n Real.goldenRatio = Real.goldenRatio := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, sqrt_one_add_goldenRatio]

/-- Geometric contraction of the constant-`1` continued square root toward `Real.goldenRatio` with
factor `Real.goldenRatio⁻¹` at every initial point `x ≥ 0`. -/
public theorem abs_continuedComp_sqrt_const_one_sub_goldenRatio_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |continuedComp Real.sqrt (fun _ ↦ 1) n x - Real.goldenRatio| ≤
      (Real.goldenRatio⁻¹) ^ n * |x - Real.goldenRatio| := by
  have hstep : ∀ y : ℝ, 0 ≤ y →
      |√(1 + y) - Real.goldenRatio| ≤ Real.goldenRatio⁻¹ * |y - Real.goldenRatio| := by
    intro y hy
    have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hsum_ge : Real.goldenRatio ≤ √(1 + y) + Real.goldenRatio :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hprod : (√(1 + y) + Real.goldenRatio) * (√(1 + y) - Real.goldenRatio) =
        y - Real.goldenRatio := by
      calc (√(1 + y) + Real.goldenRatio) * (√(1 + y) - Real.goldenRatio)
          = (√(1 + y)) ^ 2 - Real.goldenRatio ^ 2 := by ring
        _ = (1 + y) - (Real.goldenRatio + 1) := by
          rw [Real.sq_sqrt (by linarith), Real.goldenRatio_sq]
        _ = y - Real.goldenRatio := by ring
    have hmul_le : Real.goldenRatio * |√(1 + y) - Real.goldenRatio| ≤ |y - Real.goldenRatio| := by
      have hpos_sum : 0 < √(1 + y) + Real.goldenRatio := by
        linarith [Real.sqrt_nonneg (1 + y)]
      calc Real.goldenRatio * |√(1 + y) - Real.goldenRatio|
          ≤ (√(1 + y) + Real.goldenRatio) * |√(1 + y) - Real.goldenRatio| :=
            mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)
        _ = |(√(1 + y) + Real.goldenRatio) * (√(1 + y) - Real.goldenRatio)| := by
            rw [abs_mul, abs_of_pos hpos_sum]
        _ = |y - Real.goldenRatio| := by rw [hprod]
    exact (le_inv_mul_iff₀ hφ_pos).mpr hmul_le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [continuedComp_succ]
    have hyn : 0 ≤ continuedComp Real.sqrt (fun _ ↦ 1) n x :=
      continuedComp_nonneg mapsTo_sqrt_Ici (fun _ _ ↦ zero_le_one) hx
    calc |√(1 + continuedComp Real.sqrt (fun _ ↦ 1) n x) - Real.goldenRatio|
        ≤ Real.goldenRatio⁻¹ * |continuedComp Real.sqrt (fun _ ↦ 1) n x - Real.goldenRatio| :=
          hstep _ hyn
      _ ≤ Real.goldenRatio⁻¹ * ((Real.goldenRatio⁻¹) ^ n * |x - Real.goldenRatio|) :=
          mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr Real.goldenRatio_pos.le)
      _ = (Real.goldenRatio⁻¹) ^ (n + 1) * |x - Real.goldenRatio| := by rw [pow_succ', mul_assoc]

/-- For every `x ≥ 0`, `continuedComp Real.sqrt (fun _ ↦ 1) n x` converges to `Real.goldenRatio`
as `n → ∞`. -/
public theorem tendsto_continuedComp_sqrt_const_one {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ continuedComp Real.sqrt (fun _ ↦ 1) n x) atTop (𝓝 Real.goldenRatio) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ (Real.goldenRatio⁻¹) ^ n * |x - Real.goldenRatio|)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_continuedComp_sqrt_const_one_sub_goldenRatio_le hx n
  · have hlt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    have hnn : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).mul_const |x - Real.goldenRatio|

/-- The classical constant-`1` nested radical `√(1 + √(1 + ...))` converges to
`Real.goldenRatio`. -/
public theorem tendsto_nestedSqrt_const_one :
    Tendsto (fun n ↦ nestedSqrt (fun _ ↦ 1) (fun _ ↦ 1) n 0) atTop (𝓝 Real.goldenRatio) := by
  simpa only [← continuedComp_sqrt_eq_nestedSqrt] using
    tendsto_continuedComp_sqrt_const_one le_rfl

/-- Dyadic-power scaling homogeneity of nested square roots: scaling `a k` by `c ^ (2 ^ (k + 1))`
and the terminal argument `x` by `c ^ (2 ^ n)` multiplies `continuedComp Real.sqrt a n x` by `c`
for all `c ≥ 0`, `a k ≥ 0`, and `x ≥ 0`. -/
public theorem continuedComp_sqrt_mul {c : ℝ} (hc : 0 ≤ c) {a : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k < n, 0 ≤ a k) {x : ℝ} (hx : 0 ≤ x) :
    continuedComp Real.sqrt (fun k ↦ c ^ (2 ^ (k + 1)) * a k) n (c ^ (2 ^ n) * x) =
      c * continuedComp Real.sqrt a n x := by
  induction n generalizing c a with
  | zero => simp
  | succ n ih =>
    rw [continuedComp_succ, continuedComp_succ]
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_lt_succ n)
    have ha' : ∀ k < n, 0 ≤ a (k + 1) := fun k hk ↦ ha (k + 1) (Nat.succ_lt_succ hk)
    have hcongr : continuedComp Real.sqrt (fun k ↦ c ^ (2 ^ (k + 2)) * a (k + 1)) n
        (c ^ (2 ^ (n + 1)) * x) =
        continuedComp Real.sqrt (fun k ↦ (c ^ 2) ^ (2 ^ (k + 1)) * a (k + 1)) n
          ((c ^ 2) ^ (2 ^ n) * x) := by
      have hterm : c ^ (2 ^ (n + 1)) = (c ^ 2) ^ (2 ^ n) := by
        rw [pow_succ', pow_mul]
      rw [hterm]
      exact continuedComp_congr fun k _ ↦ by rw [pow_succ' 2 (k + 1), pow_mul]
    rw [hcongr, ih (pow_nonneg hc 2) ha']
    have hrad : 0 ≤ a 0 + continuedComp Real.sqrt (fun k ↦ a (k + 1)) n x :=
      add_nonneg ha0 (continuedComp_nonneg mapsTo_sqrt_Ici ha' hx)
    have hpow1 : c ^ (2 ^ 1) = c ^ 2 := by norm_num
    rw [hpow1, ← mul_add, Real.sqrt_mul' _ hrad, Real.sqrt_sq hc]

/-- Adjacent-swap inequality for nested square roots: for `0 ≤ A ≤ B` and `x ≥ 0`, placing the
larger weight at the outer radical produces a larger value than placing it at the inner radical,
`√(A ^ 2 + √(B ^ 4 + x)) ≤ √(B ^ 2 + √(A ^ 4 + x))`. -/
public theorem sqrt_sq_add_sqrt_pow_four_le {A B x : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hx : 0 ≤ x) :
    √(A ^ 2 + √(B ^ 4 + x)) ≤ √(B ^ 2 + √(A ^ 4 + x)) := by
  have hAB4 : A ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hA hAB 4
  have hdiff := strictConcaveOn_sqrt.concaveOn.add_sub_le_add_sub
    (pow_nonneg hA 4) hAB4 le_rfl hx
  have hB4 : √(B ^ 4 + 0) = B ^ 2 := by
    rw [add_zero, show B ^ 4 = (B ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg B)]
  have hA4 : √(A ^ 4 + 0) = A ^ 2 := by
    rw [add_zero, show A ^ 4 = (A ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg A)]
  rw [hB4, hA4] at hdiff
  exact Real.sqrt_le_sqrt (by linarith)

/-- Lower Herschfeld estimate: for every `k : ℕ`,
`(a k) ^ (2 ^ -(k + 1)) ≤ Real.nestedSqrt a (fun _ ↦ 1) (k + 1) 0` whenever
`a 0, ..., a k ≥ 0`. -/
public theorem rpow_le_nestedSqrt {a : ℕ → ℝ} {k : ℕ} (ha : ∀ j ≤ k, 0 ≤ a j) :
    (a k) ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) ≤ nestedSqrt a (fun _ ↦ 1) (k + 1) 0 := by
  induction k generalizing a with
  | zero =>
    rw [nestedSqrt_succ, nestedSqrt_zero, mul_zero, add_zero, Real.sqrt_eq_rpow]
    norm_num
  | succ k ih =>
    rw [nestedSqrt_succ, one_mul]
    have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_le _)
    have ha' : ∀ j ≤ k, 0 ≤ a (j + 1) := fun j hj ↦ ha (j + 1) (Nat.succ_le_succ hj)
    have hak1 : 0 ≤ a (k + 1) := ha (k + 1) le_rfl
    have hrec : (a (k + 1)) ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) ≤
        a 0 + nestedSqrt (fun j ↦ a (j + 1)) (fun _ ↦ 1) (k + 1) 0 :=
      (ih ha').trans (le_add_of_nonneg_left ha0)
    have hsqrt := Real.sqrt_le_sqrt hrec
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hak1] at hsqrt
    have hexp : (2 : ℝ) ^ (-(k + 1 : ℤ)) * (1 / 2 : ℝ) = (2 : ℝ) ^ (-(↑(k + 1) + 1 : ℤ)) := by
      have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
      rw [hhalf, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
    rwa [hexp] at hsqrt

/-- Upper Herschfeld estimate: if `0 ≤ a k` and `(a k) ^ (2 ^ -(k + 1)) ≤ c` for all `k < n` with
`0 ≤ c`, then `Real.nestedSqrt a (fun _ ↦ 1) n 0 ≤ c * Real.goldenRatio`. -/
public theorem nestedSqrt_le_mul_goldenRatio {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (ha : ∀ k < n, 0 ≤ a k)
    (hbound : ∀ k < n, (a k) ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) ≤ c) :
    nestedSqrt a (fun _ ↦ 1) n 0 ≤ c * Real.goldenRatio := by
  have ha_le : ∀ k < n, a k ≤ c ^ (2 ^ (k + 1)) * 1 := fun k hk ↦ by
    rw [mul_one]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (ha k hk) _) (hbound k hk) (2 ^ (k + 1))
    rw [← Real.rpow_natCast _ (2 ^ (k + 1)), ← Real.rpow_mul (ha k hk)] at hpow
    have hexp : (2 : ℝ) ^ (-(k + 1 : ℤ)) * ((2 ^ (k + 1) : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) (k + 1),
        ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      have hsum : -(k + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
      rw [hsum, zpow_zero]
    rwa [hexp, Real.rpow_one] at hpow
  calc nestedSqrt a (fun _ ↦ 1) n 0
      = continuedComp Real.sqrt a n 0 := (continuedComp_sqrt_eq_nestedSqrt a n 0).symm
    _ ≤ continuedComp Real.sqrt (fun k ↦ c ^ (2 ^ (k + 1)) * 1) n (c ^ (2 ^ n) * 0) := by
        rw [mul_zero]
        exact continuedComp_mono monotoneOn_sqrt_Ici mapsTo_sqrt_Ici ha ha_le le_rfl le_rfl
    _ = c * continuedComp Real.sqrt (fun _ ↦ 1) n 0 :=
        continuedComp_sqrt_mul hc (fun _ _ ↦ zero_le_one) le_rfl
    _ ≤ c * continuedComp Real.sqrt (fun _ ↦ 1) n Real.goldenRatio :=
        mul_le_mul_of_nonneg_left
          (continuedComp_mono_right monotoneOn_sqrt_Ici mapsTo_sqrt_Ici
            (fun _ _ ↦ zero_le_one) le_rfl Real.goldenRatio_pos.le) hc
    _ = c * Real.goldenRatio := by rw [continuedComp_sqrt_const_one_goldenRatio]

/-- Herschfeld's convergence theorem (1935): for a sequence of nonnegative real numbers `a k ≥ 0`,
the nested square-root sequence
`Real.nestedSqrt a (fun _ ↦ 1) n 0 = √(a 0 + √(a 1 + ... + √(a (n - 1))))` converges to a finite
real limit as `n → ∞` if and only if the dyadic roots `(a k) ^ (2 ^ -(k + 1))` are bounded
above. -/
public theorem herschfeld_tendsto_nestedSqrt_iff {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    (∃ L : ℝ, Tendsto (fun n ↦ nestedSqrt a (fun _ ↦ 1) n 0) atTop (𝓝 L)) ↔
      BddAbove (Set.range (fun k : ℕ ↦ (a k) ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))))) := by
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨B, hB⟩ := hL.bddAbove_range
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (rpow_le_nestedSqrt fun j _ ↦ ha j).trans (hB ⟨k + 1, rfl⟩)
  · rintro ⟨M, hM⟩
    let c : ℝ := max M 0
    have hc : 0 ≤ c := le_max_right M 0
    have hbdd_nested :
        BddAbove (Set.range (fun n ↦ nestedSqrt a (fun _ ↦ 1) n 0)) := by
      refine ⟨c * Real.goldenRatio, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact nestedSqrt_le_mul_goldenRatio hc (fun k _ ↦ ha k) fun k _ ↦
        (hM ⟨k, rfl⟩).trans (le_max_left M 0)
    exact ⟨⨆ n, nestedSqrt a (fun _ ↦ 1) n 0,
      tendsto_atTop_ciSup (monotone_nestedSqrt ha) hbdd_nested⟩

end Real
