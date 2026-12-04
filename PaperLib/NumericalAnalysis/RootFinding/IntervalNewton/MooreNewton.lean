module

public import PaperLib.NumericalAnalysis.RootFinding.IntervalNewton.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Moore–Newton Interval Operator and Certified Zero Enclosure

This module develops the one-dimensional Moore–Newton interval root-finding operator and proves its
all-step zero-enclosure, nestedness, and quadratic semi-width convergence theorems on
`NonemptyInterval ℝ` and `Interval ℝ`:

1. **Isolated simple zeros under strict derivative sign**
   (`PaperLib.NonemptyInterval.fst_lt_snd_of_mul_neg`,
   `PaperLib.NonemptyInterval.notMem_zero_image_of_deriv_sign`,
   `PaperLib.NonemptyInterval.strictMonoOn_or_strictAntiOn_of_deriv_sign`,
   `PaperLib.NonemptyInterval.exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign`,
   `PaperLib.NonemptyInterval.existsUnique_zero_of_mul_neg_of_deriv_sign`): if `f` has derivative
   `f'` within `X = [a, b]` at every point of `X`, `f a * f b < 0`, and `f'` has strict constant
   sign on `X`, then `a < b`, `0 ∉ f' '' X`, `f` is strictly monotone or strictly antitone on `X`,
   and `f` admits a unique root `xStar ∈ X`, which moreover lies in the open interval `(a, b)`.
   Specializations to `DifferentiableOn ℝ f X` (via `derivWithin`) and `Differentiable ℝ f`
   (via `deriv`) are provided alongside the general `HasDerivWithinAt` formulation.
2. **Point-centered Newton enclosure and the Moore–Newton operator**
   (`PaperLib.NonemptyInterval.newtonPointOp`, `PaperLib.NonemptyInterval.mooreNewtonOp`,
   `PaperLib.Interval.mooreNewtonStep`): the point-centered enclosure
   `pure x - scalarDivInterval (f x) (F' X)`, the midpoint-centered Moore–Newton operator, and the
   extended-lattice step `X ↦ (mooreNewtonOp f F' X : Interval ℝ) ⊓ (X : Interval ℝ)` sending `⊥`
   to `⊥`, together with exact set-range, endpoint, midpoint, and semi-width formulas when
   `0 ∉ F' X`.
3. **Mean-value inclusion and Moore–Newton zero enclosure**
   (`PaperLib.NonemptyInterval.exists_mvt_chord`,
   `PaperLib.NonemptyInterval.exists_mvt_newton_step`,
   `PaperLib.NonemptyInterval.mem_newtonPointOp_of_hasDerivAt`,
   `PaperLib.NonemptyInterval.mem_newtonPointOp_of_hasDerivWithinAt`,
   `PaperLib.NonemptyInterval.mem_mooreNewtonOp_of_hasDerivWithinAt`,
   `PaperLib.NonemptyInterval.mooreNewtonOp_inter_nonempty`,
   `PaperLib.Interval.mem_mooreNewtonStep_coe`,
   `PaperLib.Interval.mooreNewtonStep_coe_ne_bot`): Lagrange's mean value theorem around a zero
   `f xStar = 0` yields `xStar = x - f x / f' ξ` for an intermediate point `ξ`, certifying
   unconditional root membership `xStar ∈ newtonPointOp f F' x X` and
   `xStar ∈ mooreNewtonOp f F' X`, hence nonempty intersection with `X` at every step.
4. **All-step nestedness and quadratic semi-width convergence**
   (`PaperLib.NonemptyInterval.mooreNewtonSeq`,
   `PaperLib.NonemptyInterval.coe_mooreNewtonSeq_eq_iterate`,
   `PaperLib.NonemptyInterval.mem_mooreNewtonSeq`,
   `PaperLib.NonemptyInterval.mooreNewtonSeq_succ_le`,
   `PaperLib.NonemptyInterval.mooreNewtonSeq_antitone`,
   `PaperLib.NonemptyInterval.mooreNewtonSeq_le_init`,
   `PaperLib.NonemptyInterval.notMem_zero_mooreNewtonSeq`,
   `PaperLib.NonemptyInterval.abs_apply_midpoint_le_mul_radius`,
   `PaperLib.NonemptyInterval.radius_mooreNewtonOp_le_sq`,
   `PaperLib.NonemptyInterval.radius_inter_mooreNewtonOp_le_sq`,
   `PaperLib.NonemptyInterval.radius_mooreNewtonSeq_succ_le_sq`,
   `PaperLib.NonemptyInterval.mul_radius_mooreNewtonSeq_le_pow_two_pow`): certified recursive
   Moore–Newton iterates in `NonemptyInterval ℝ`, exact agreement with
   `(PaperLib.Interval.mooreNewtonStep f F')^[k] X₀`, the quadratic semi-width contraction
   `rad(X_{k+1}) ≤ (M₁ * L / m₀ ^ 2) * rad(X_k) ^ 2`, and the global doubly-exponential bound
   `C * rad(X_k) ≤ (C * rad(X₀)) ^ (2 ^ k)`.

## Main definitions

* `PaperLib.NonemptyInterval.newtonPointOp`: point-centered interval Newton enclosure
  `pure x - scalarDivInterval (f x) (F' X)`.
* `PaperLib.NonemptyInterval.mooreNewtonOp`: midpoint-centered Moore–Newton interval operator.
* `PaperLib.Interval.mooreNewtonStep`: one Moore–Newton intersection step on the extended interval
  lattice `Interval ℝ`.
* `PaperLib.NonemptyInterval.mooreNewtonSeq`: certified recursive nested sequence of Moore–Newton
  iterates in `NonemptyInterval ℝ`.

## Main results

* `PaperLib.NonemptyInterval.fst_lt_snd_of_mul_neg`,
  `PaperLib.NonemptyInterval.notMem_zero_image_of_deriv_sign`,
  `PaperLib.NonemptyInterval.strictMonoOn_or_strictAntiOn_of_deriv_sign`,
  `PaperLib.NonemptyInterval.exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign`,
  `PaperLib.NonemptyInterval.existsUnique_zero_of_mul_neg_of_deriv_sign`,
  `PaperLib.NonemptyInterval.exists_zero_mem_Ioo_of_differentiableOn`,
  `PaperLib.NonemptyInterval.existsUnique_zero_of_differentiableOn`,
  `PaperLib.NonemptyInterval.exists_zero_mem_Ioo_of_differentiable`,
  `PaperLib.NonemptyInterval.existsUnique_zero_of_differentiable`: isolated simple root existence
  and uniqueness under strict derivative sign.
* `PaperLib.NonemptyInterval.newtonPointOp_of_eq_zero`,
  `PaperLib.NonemptyInterval.mooreNewtonOp_of_midpoint_eq_zero`,
  `PaperLib.NonemptyInterval.coe_newtonPointOp_of_notMem_zero`,
  `PaperLib.NonemptyInterval.coe_mooreNewtonOp_of_notMem_zero`,
  `PaperLib.NonemptyInterval.radius_newtonPointOp`,
  `PaperLib.NonemptyInterval.radius_mooreNewtonOp`,
  `PaperLib.NonemptyInterval.midpoint_newtonPointOp_of_notMem_zero`,
  `PaperLib.NonemptyInterval.radius_newtonPointOp_of_notMem_zero`,
  `PaperLib.NonemptyInterval.midpoint_mooreNewtonOp_of_notMem_zero`,
  `PaperLib.NonemptyInterval.radius_mooreNewtonOp_of_notMem_zero`,
  `PaperLib.Interval.mooreNewtonStep_le_self`,
  `PaperLib.Interval.coe_mooreNewtonStep_coe`: exact set-valued range, midpoint/semi-width
  formulas, and lattice contraction step.
* `PaperLib.NonemptyInterval.exists_mvt_chord`,
  `PaperLib.NonemptyInterval.exists_mvt_newton_step`,
  `PaperLib.NonemptyInterval.mem_newtonPointOp_of_hasDerivAt`,
  `PaperLib.NonemptyInterval.mem_newtonPointOp_of_hasDerivWithinAt`,
  `PaperLib.NonemptyInterval.mem_mooreNewtonOp_of_hasDerivWithinAt`,
  `PaperLib.NonemptyInterval.mooreNewtonOp_inter_nonempty`,
  `PaperLib.Interval.mem_mooreNewtonStep_coe`,
  `PaperLib.Interval.mooreNewtonStep_coe_ne_bot`: mean-value root enclosure and nonemptiness at
  every step.
* `PaperLib.NonemptyInterval.coe_mooreNewtonSeq_eq_iterate`,
  `PaperLib.NonemptyInterval.mem_mooreNewtonSeq`,
  `PaperLib.NonemptyInterval.mooreNewtonSeq_succ_le`,
  `PaperLib.NonemptyInterval.mooreNewtonSeq_antitone`,
  `PaperLib.NonemptyInterval.mooreNewtonSeq_le_init`,
  `PaperLib.NonemptyInterval.notMem_zero_mooreNewtonSeq`,
  `PaperLib.NonemptyInterval.mooreNewtonSeq_inter_nonempty`,
  `PaperLib.NonemptyInterval.abs_apply_midpoint_le_mul_radius`,
  `PaperLib.NonemptyInterval.radius_mooreNewtonOp_le_sq`,
  `PaperLib.NonemptyInterval.radius_inter_mooreNewtonOp_le_sq`,
  `PaperLib.NonemptyInterval.radius_mooreNewtonSeq_succ_le_sq`,
  `PaperLib.NonemptyInterval.mul_radius_mooreNewtonSeq_le_pow_two_pow`: all-step nestedness,
  lattice iteration compatibility, and quadratic / doubly-exponential semi-width convergence.

## References

* R. E. Moore, *Methods and Applications of Interval Analysis*, SIAM, 1979,
  DOI `10.1137/1.9781611970906`.
* R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, SIAM, 2009,
  DOI `10.1137/1.9780898717716`.

## Tags

interval arithmetic, interval Newton method, Moore-Newton operator, root enclosure,
quadratic convergence
-/

public section

open Set _root_.NonemptyInterval

namespace PaperLib.NonemptyInterval

/-! ### Private helpers -/

private lemma fst_mem_self (X : NonemptyInterval ℝ) : X.fst ∈ X :=
  ⟨le_rfl, X.fst_le_snd⟩

private lemma snd_mem_self (X : NonemptyInterval ℝ) : X.snd ∈ X :=
  ⟨X.fst_le_snd, le_rfl⟩

/-! ### Isolated simple zero under strict derivative sign -/

/-- If `f` takes values of strictly opposite signs at the endpoints of a compact interval `X`,
then `X` is nondegenerate (`X.fst < X.snd`). -/
theorem fst_lt_snd_of_mul_neg {X : NonemptyInterval ℝ} {f : ℝ → ℝ}
    (hsign : f X.fst * f X.snd < 0) : X.fst < X.snd := by
  refine lt_of_le_of_ne X.fst_le_snd fun heq ↦ ?_
  rw [heq] at hsign
  exact (mul_self_nonneg (f X.snd)).not_gt hsign

/-- If `f'` is either strictly positive throughout `X` or strictly negative throughout `X`, then
`0` does not lie in the image `f' '' X`. -/
theorem notMem_zero_image_of_deriv_sign {X : NonemptyInterval ℝ} {f' : ℝ → ℝ}
    (hmono : (∀ x ∈ X, 0 < f' x) ∨ (∀ x ∈ X, f' x < 0)) :
    (0 : ℝ) ∉ f' '' (X : Set ℝ) := by
  rintro ⟨x, hx, hx0⟩
  rcases hmono with hpos | hneg
  · exact (hpos x hx).ne' hx0
  · exact (hneg x hx).ne hx0

/-- If `f` has derivative `f' x` within `X` at every `x ∈ X` and `f'` has strict constant sign on
`X`, then `f` is either strictly increasing on `X` or strictly decreasing on `X`. -/
theorem strictMonoOn_or_strictAntiOn_of_deriv_sign {X : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ X, HasDerivWithinAt f (f' x) (X : Set ℝ) x)
    (hmono : (∀ x ∈ X, 0 < f' x) ∨ (∀ x ∈ X, f' x < 0)) :
    StrictMonoOn f (X : Set ℝ) ∨ StrictAntiOn f (X : Set ℝ) := by
  have hconv : Convex ℝ (X : Set ℝ) := convex_Icc X.fst X.snd
  have hcont : ContinuousOn f (X : Set ℝ) := fun x hx ↦ (hderiv x hx).continuousWithinAt
  have hderiv_int : ∀ x ∈ interior (X : Set ℝ),
      HasDerivWithinAt f (f' x) (interior (X : Set ℝ)) x :=
    fun x hx ↦ (hderiv x (interior_subset hx)).mono interior_subset
  rcases hmono with hpos | hneg
  · exact .inl (strictMonoOn_of_hasDerivWithinAt_pos hconv hcont hderiv_int
      fun x hx ↦ hpos x (interior_subset hx))
  · exact .inr (strictAntiOn_of_hasDerivWithinAt_neg hconv hcont hderiv_int
      fun x hx ↦ hneg x (interior_subset hx))

/-- If `f` has derivative `f'` within `X = [a, b]` at every point of `X`, satisfies
`f a * f b < 0`, and `f'` has strict constant sign on `X`, then there exists an interior point
`xStar ∈ (a, b)` with `f xStar = 0`, and `xStar` is the unique zero of `f` in `X`. -/
theorem exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign {X : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ X, HasDerivWithinAt f (f' x) (X : Set ℝ) x)
    (hsign : f X.fst * f X.snd < 0)
    (hmono : (∀ x ∈ X, 0 < f' x) ∨ (∀ x ∈ X, f' x < 0)) :
    ∃ xStar ∈ Set.Ioo X.fst X.snd, f xStar = 0 ∧ ∀ y ∈ X, f y = 0 → y = xStar := by
  have hcont : ContinuousOn f (Icc X.fst X.snd) :=
    fun x hx ↦ (hderiv x hx).continuousWithinAt
  have hinj : InjOn f (X : Set ℝ) :=
    (strictMonoOn_or_strictAntiOn_of_deriv_sign hderiv hmono).elim
      StrictMonoOn.injOn StrictAntiOn.injOn
  have hex : (0 : ℝ) ∈ f '' Ioo X.fst X.snd := by
    rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Ioo' X.fst_le_snd hcont ⟨hb, ha⟩
    · exact intermediate_value_Ioo X.fst_le_snd hcont ⟨ha, hb⟩
  rcases hex with ⟨xStar, hxStar, hfx⟩
  exact ⟨xStar, hxStar, hfx,
    fun y hy hfy ↦ hinj hy (Ioo_subset_Icc_self hxStar) (hfy.trans hfx.symm)⟩

/-- Existence and uniqueness of an isolated simple zero on `X`: if `f` has derivative `f'` within
`X` at every point of `X`, `f X.fst * f X.snd < 0`, and `f'` has strict constant sign on `X`, then
there exists a unique `xStar ∈ X` with `f xStar = 0`. -/
theorem existsUnique_zero_of_mul_neg_of_deriv_sign {X : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ X, HasDerivWithinAt f (f' x) (X : Set ℝ) x)
    (hsign : f X.fst * f X.snd < 0)
    (hmono : (∀ x ∈ X, 0 < f' x) ∨ (∀ x ∈ X, f' x < 0)) :
    ∃! xStar, xStar ∈ X ∧ f xStar = 0 := by
  obtain ⟨xStar, hxStar, hfx, huniq⟩ :=
    exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign hderiv hsign hmono
  exact ⟨xStar, ⟨Ioo_subset_Icc_self hxStar, hfx⟩, fun y ⟨hy, hfy⟩ ↦ huniq y hy hfy⟩

/-- Specialization of `exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign` to functions differentiable on
`X` with strict sign on `derivWithin f X`. -/
theorem exists_zero_mem_Ioo_of_differentiableOn {X : NonemptyInterval ℝ} {f : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ f (X : Set ℝ)) (hsign : f X.fst * f X.snd < 0)
    (hmono : (∀ x ∈ X, 0 < derivWithin f (X : Set ℝ) x) ∨
      (∀ x ∈ X, derivWithin f (X : Set ℝ) x < 0)) :
    ∃ xStar ∈ Set.Ioo X.fst X.snd, f xStar = 0 ∧ ∀ y ∈ X, f y = 0 → y = xStar :=
  exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign
    (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) hsign hmono

/-- Specialization of `existsUnique_zero_of_mul_neg_of_deriv_sign` to functions differentiable on
`X` with strict sign on `derivWithin f X`. -/
theorem existsUnique_zero_of_differentiableOn {X : NonemptyInterval ℝ} {f : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ f (X : Set ℝ)) (hsign : f X.fst * f X.snd < 0)
    (hmono : (∀ x ∈ X, 0 < derivWithin f (X : Set ℝ) x) ∨
      (∀ x ∈ X, derivWithin f (X : Set ℝ) x < 0)) :
    ∃! xStar, xStar ∈ X ∧ f xStar = 0 :=
  existsUnique_zero_of_mul_neg_of_deriv_sign
    (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) hsign hmono

/-- Specialization of `exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign` to everywhere-differentiable
functions `f : ℝ → ℝ` with strict sign on `deriv f` over `X`. -/
theorem exists_zero_mem_Ioo_of_differentiable {X : NonemptyInterval ℝ} {f : ℝ → ℝ}
    (hdiff : Differentiable ℝ f) (hsign : f X.fst * f X.snd < 0)
    (hmono : (∀ x ∈ X, 0 < deriv f x) ∨ (∀ x ∈ X, deriv f x < 0)) :
    ∃ xStar ∈ Set.Ioo X.fst X.snd, f xStar = 0 ∧ ∀ y ∈ X, f y = 0 → y = xStar :=
  exists_zero_mem_Ioo_of_mul_neg_of_deriv_sign
    (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt) hsign hmono

/-- Specialization of `existsUnique_zero_of_mul_neg_of_deriv_sign` to everywhere-differentiable
functions `f : ℝ → ℝ` with strict sign on `deriv f` over `X`. -/
theorem existsUnique_zero_of_differentiable {X : NonemptyInterval ℝ} {f : ℝ → ℝ}
    (hdiff : Differentiable ℝ f) (hsign : f X.fst * f X.snd < 0)
    (hmono : (∀ x ∈ X, 0 < deriv f x) ∨ (∀ x ∈ X, deriv f x < 0)) :
    ∃! xStar, xStar ∈ X ∧ f xStar = 0 :=
  existsUnique_zero_of_mul_neg_of_deriv_sign
    (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt) hsign hmono

/-! ### Point-centered Newton enclosure and the Moore–Newton operator -/

/-- The point-centered interval Newton enclosure `pure x - scalarDivInterval (f x) (F' X)` around a
base point `x : ℝ` over a compact interval `X`. -/
@[expose]
noncomputable def newtonPointOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (x : ℝ) (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  pure x - scalarDivInterval (f x) (F' X)

/-- The Moore–Newton interval operator `newtonPointOp f F' (midpoint X) X`, centered at the
midpoint of `X`. -/
@[expose]
noncomputable def mooreNewtonOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  newtonPointOp f F' (midpoint X) X

/-- Definitional expansion of `PaperLib.NonemptyInterval.newtonPointOp`. -/
theorem newtonPointOp_def (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (x : ℝ) (X : NonemptyInterval ℝ) :
    newtonPointOp f F' x X = pure x - scalarDivInterval (f x) (F' X) := rfl

/-- Definitional expansion of `PaperLib.NonemptyInterval.mooreNewtonOp`. -/
theorem mooreNewtonOp_def (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X : NonemptyInterval ℝ) :
    mooreNewtonOp f F' X = newtonPointOp f F' (midpoint X) X := rfl

/-- Direct Minkowski-subtraction expansion of `PaperLib.NonemptyInterval.mooreNewtonOp` around
`midpoint X`. -/
theorem mooreNewtonOp_eq_pure_midpoint_sub (f : ℝ → ℝ)
    (F' : NonemptyInterval ℝ → NonemptyInterval ℝ) (X : NonemptyInterval ℝ) :
    mooreNewtonOp f F' X =
      pure (midpoint X) - scalarDivInterval (f (midpoint X)) (F' X) := rfl

@[simp, grind =]
theorem newtonPointOp_of_eq_zero {f : ℝ → ℝ} (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    {x : ℝ} (X : NonemptyInterval ℝ) (hx : f x = 0) :
    newtonPointOp f F' x X = pure x := by
  rw [newtonPointOp_def, hx, zero_scalarDivInterval, ← pure_zero, pure_sub_pure, sub_zero]

/-- If the midpoint of `X` is already a zero of `f`, `mooreNewtonOp f F' X` collapses to
`pure (midpoint X)`. -/
theorem mooreNewtonOp_of_midpoint_eq_zero {f : ℝ → ℝ}
    (F' : NonemptyInterval ℝ → NonemptyInterval ℝ) {X : NonemptyInterval ℝ}
    (hm : f (midpoint X) = 0) :
    mooreNewtonOp f F' X = pure (midpoint X) :=
  newtonPointOp_of_eq_zero F' X hm

@[simp, grind =]
theorem fst_newtonPointOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (x : ℝ) (X : NonemptyInterval ℝ) :
    (newtonPointOp f F' x X).fst = x - (scalarDivInterval (f x) (F' X)).snd := rfl

@[simp, grind =]
theorem snd_newtonPointOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (x : ℝ) (X : NonemptyInterval ℝ) :
    (newtonPointOp f F' x X).snd = x - (scalarDivInterval (f x) (F' X)).fst := rfl

@[simp, grind =]
theorem fst_mooreNewtonOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X : NonemptyInterval ℝ) :
    (mooreNewtonOp f F' X).fst =
      midpoint X - (scalarDivInterval (f (midpoint X)) (F' X)).snd := rfl

@[simp, grind =]
theorem snd_mooreNewtonOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X : NonemptyInterval ℝ) :
    (mooreNewtonOp f F' X).snd =
      midpoint X - (scalarDivInterval (f (midpoint X)) (F' X)).fst := rfl

/-- Exact set-valued range of `newtonPointOp f F' x X` when `(0 : ℝ) ∉ F' X`. -/
theorem coe_newtonPointOp_of_notMem_zero (f : ℝ → ℝ)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} (x : ℝ) {X : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ F' X) :
    ((newtonPointOp f F' x X : NonemptyInterval ℝ) : Set ℝ) =
      (fun b ↦ x - f x / b) '' (F' X : Set ℝ) := by
  apply Subset.antisymm
  · intro y hy
    have hxy : x - y ∈ scalarDivInterval (f x) (F' X) := by
      rw [SetLike.mem_coe, mem_def, fst_newtonPointOp, snd_newtonPointOp] at hy
      rw [mem_def]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← SetLike.mem_coe, coe_scalarDivInterval_of_notMem_zero (f x) h0] at hxy
    rcases hxy with ⟨b, hb, hbeq⟩
    exact ⟨b, hb, by linarith⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [newtonPointOp_def]
    exact sub_mem_sub _ _ (mem_pure_self x) (div_mem_scalarDivInterval (f x) h0 hb)

/-- Exact set-valued range of `mooreNewtonOp f F' X` when `(0 : ℝ) ∉ F' X`. -/
theorem coe_mooreNewtonOp_of_notMem_zero (f : ℝ → ℝ)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {X : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ F' X) :
    ((mooreNewtonOp f F' X : NonemptyInterval ℝ) : Set ℝ) =
      (fun b ↦ midpoint X - f (midpoint X) / b) '' (F' X : Set ℝ) :=
  coe_newtonPointOp_of_notMem_zero f (midpoint X) h0

/-- The semi-width of `newtonPointOp f F' x X` equals the semi-width of
`scalarDivInterval (f x) (F' X)`. -/
theorem radius_newtonPointOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (x : ℝ) (X : NonemptyInterval ℝ) :
    radius (newtonPointOp f F' x X) = radius (scalarDivInterval (f x) (F' X)) := by
  rw [newtonPointOp_def, radius_sub, radius_pure, zero_add]

/-- The semi-width of `mooreNewtonOp f F' X` equals the semi-width of
`scalarDivInterval (f (midpoint X)) (F' X)`. -/
theorem radius_mooreNewtonOp (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X : NonemptyInterval ℝ) :
    radius (mooreNewtonOp f F' X) = radius (scalarDivInterval (f (midpoint X)) (F' X)) :=
  radius_newtonPointOp f F' (midpoint X) X

/-- Sign-uniform midpoint formula for `newtonPointOp f F' x X` when `(0 : ℝ) ∉ F' X`. -/
theorem midpoint_newtonPointOp_of_notMem_zero (f : ℝ → ℝ)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} (x : ℝ) {X : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ F' X) :
    midpoint (newtonPointOp f F' x X) =
      x - f x * midpoint (F' X) / ((F' X).fst * (F' X).snd) := by
  rw [newtonPointOp_def, midpoint_sub, midpoint_pure,
    midpoint_scalarDivInterval_of_notMem_zero (f x) h0]

/-- Sign-uniform semi-width formula for `newtonPointOp f F' x X` when `(0 : ℝ) ∉ F' X`. -/
theorem radius_newtonPointOp_of_notMem_zero (f : ℝ → ℝ)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} (x : ℝ) {X : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ F' X) :
    radius (newtonPointOp f F' x X) =
      |f x| * radius (F' X) / ((F' X).fst * (F' X).snd) := by
  rw [radius_newtonPointOp, radius_scalarDivInterval_of_notMem_zero (f x) h0]

/-- Sign-uniform midpoint formula for `mooreNewtonOp f F' X` when `(0 : ℝ) ∉ F' X`. -/
theorem midpoint_mooreNewtonOp_of_notMem_zero (f : ℝ → ℝ)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {X : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ F' X) :
    midpoint (mooreNewtonOp f F' X) =
      midpoint X - f (midpoint X) * midpoint (F' X) / ((F' X).fst * (F' X).snd) :=
  midpoint_newtonPointOp_of_notMem_zero f (midpoint X) h0

/-- Sign-uniform semi-width formula for `mooreNewtonOp f F' X` when `(0 : ℝ) ∉ F' X`. -/
theorem radius_mooreNewtonOp_of_notMem_zero (f : ℝ → ℝ)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {X : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ F' X) :
    radius (mooreNewtonOp f F' X) =
      |f (midpoint X)| * radius (F' X) / ((F' X).fst * (F' X).snd) :=
  radius_newtonPointOp_of_notMem_zero f (midpoint X) h0

end PaperLib.NonemptyInterval

namespace PaperLib.Interval
open _root_.Interval PaperLib.NonemptyInterval

/-- One Moore–Newton lattice step on the extended interval lattice `Interval ℝ`, mapping `⊥ ↦ ⊥`
and `X ↦ (PaperLib.NonemptyInterval.mooreNewtonOp f F' X : Interval ℝ) ⊓ (X : Interval ℝ)`. -/
@[expose]
noncomputable def mooreNewtonStep (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    Interval ℝ → Interval ℝ
  | ⊥ => ⊥
  | (X : NonemptyInterval ℝ) =>
      (mooreNewtonOp f F' X : Interval ℝ) ⊓ (X : Interval ℝ)

/-- Definitional expansion of `PaperLib.Interval.mooreNewtonStep` via `Interval.recBotCoe`. -/
theorem mooreNewtonStep_def (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (I : Interval ℝ) :
    mooreNewtonStep f F' I =
      recBotCoe ⊥ (fun X ↦ (mooreNewtonOp f F' X : Interval ℝ) ⊓ (X : Interval ℝ)) I := by
  cases I <;> rfl

@[simp, grind =]
theorem mooreNewtonStep_bot (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    mooreNewtonStep f F' ⊥ = ⊥ := rfl

@[simp, grind =]
theorem mooreNewtonStep_coe (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X : NonemptyInterval ℝ) :
    mooreNewtonStep f F' (X : Interval ℝ) =
      (mooreNewtonOp f F' X : Interval ℝ) ⊓ (X : Interval ℝ) := rfl

/-- One Moore–Newton step on `Interval ℝ` always produces a subinterval of its input. -/
theorem mooreNewtonStep_le_self (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (I : Interval ℝ) :
    mooreNewtonStep f F' I ≤ I := by
  cases I with
  | bot => exact le_rfl
  | coe X =>
    rw [mooreNewtonStep_coe]
    exact inf_le_right

/-- Underlying set of `PaperLib.Interval.mooreNewtonStep f F' (X : Interval ℝ)`. -/
theorem coe_mooreNewtonStep_coe (f : ℝ → ℝ) (F' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X : NonemptyInterval ℝ) :
    ((mooreNewtonStep f F' (X : Interval ℝ) : Interval ℝ) : Set ℝ) =
      (mooreNewtonOp f F' X : Set ℝ) ∩ (X : Set ℝ) := by
  rw [mooreNewtonStep_coe, coe_inf, coe_coe, coe_coe]

end PaperLib.Interval

namespace PaperLib.NonemptyInterval

/-! ### Mean-value inclusion and Moore–Newton zero enclosure -/

/-- Mean-value chord identity around a zero `f xStar = 0`: for `x ≠ xStar`, if `f` is continuous
on `Set.uIcc x xStar` and has derivative `f' t` at every point `t` of the open interval strictly
between `x` and `xStar`, then there exists `ξ` strictly between `x` and `xStar` such that
`f x = f xStar + (x - xStar) * f' ξ`, `f' ξ = f x / (x - xStar)`, and whenever `f' ξ ≠ 0` one has
`xStar = x - f x / f' ξ`. -/
theorem exists_mvt_chord {x xStar : ℝ} (hne : x ≠ xStar) {f f' : ℝ → ℝ}
    (hroot : f xStar = 0) (hcont : ContinuousOn f (Set.uIcc x xStar))
    (hderiv : ∀ t ∈ Set.Ioo (min x xStar) (max x xStar), HasDerivAt f (f' t) t) :
    ∃ ξ ∈ Set.Ioo (min x xStar) (max x xStar),
      f x = f xStar + (x - xStar) * f' ξ ∧
      f' ξ = f x / (x - xStar) ∧
      (f' ξ ≠ 0 → xStar = x - f x / f' ξ) := by
  have hpq : min x xStar < max x xStar := min_lt_max.mpr hne
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hpq hcont hderiv
  have hsub_ne : x - xStar ≠ 0 := sub_ne_zero.mpr hne
  have hslope' : f' ξ = (f x - f xStar) / (x - xStar) := by
    rw [hslope]
    rcases le_total x xStar with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have hsub_ne' : xStar - x ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp
      ring
    · rw [min_eq_right hle, max_eq_left hle]
  have hlin : f x = f xStar + (x - xStar) * f' ξ := by
    rw [hslope']
    field_simp
    ring
  have hquot : f' ξ = f x / (x - xStar) := by
    rw [hslope', hroot, sub_zero]
  refine ⟨ξ, hξ, hlin, hquot, fun hξ_ne ↦ ?_⟩
  rw [hquot]
  have hfx_ne : f x ≠ 0 := fun hfx0 ↦ hξ_ne (by rw [hquot, hfx0, zero_div])
  field_simp
  ring

/-- Mean-value exact Newton representation under a zero-avoiding derivative enclosure: when
`x ≠ xStar`, `f xStar = 0`, `0 ∉ F' X`, and `f' t ∈ F' X` on the open segment between `x` and
`xStar`, there exists `ξ` strictly between `x` and `xStar` with `f' ξ ≠ 0` and
`xStar = x - f x / f' ξ`. -/
theorem exists_mvt_newton_step {X : NonemptyInterval ℝ} {x xStar : ℝ} (hne : x ≠ xStar)
    {f f' : ℝ → ℝ} {F' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hroot : f xStar = 0) (hcont : ContinuousOn f (Set.uIcc x xStar))
    (hderiv : ∀ t ∈ Set.Ioo (min x xStar) (max x xStar), HasDerivAt f (f' t) t)
    (h0 : (0 : ℝ) ∉ F' X)
    (hF' : ∀ t ∈ Set.Ioo (min x xStar) (max x xStar), f' t ∈ F' X) :
    ∃ ξ ∈ Set.Ioo (min x xStar) (max x xStar),
      f x = f xStar + (x - xStar) * f' ξ ∧
      f' ξ = f x / (x - xStar) ∧
      f' ξ ≠ 0 ∧
      xStar = x - f x / f' ξ := by
  obtain ⟨ξ, hξ, hlin, hquot, himp⟩ := exists_mvt_chord hne hroot hcont hderiv
  have hξ_ne : f' ξ ≠ 0 := ne_zero_of_mem_of_notMem_zero h0 (hF' ξ hξ)
  exact ⟨ξ, hξ, hlin, hquot, hξ_ne, himp hξ_ne⟩

/-- Unconditional zero enclosure for `newtonPointOp` (`HasDerivAt` on the open segment): whether
`x = xStar` or `x ≠ xStar`, if `f xStar = 0`, `f` is continuous on `Set.uIcc x xStar`, `f` has
derivative `f'` on the open segment between `x` and `xStar`, `0 ∉ F' X`, and `f'` maps that open
segment into `F' X`, then `xStar ∈ newtonPointOp f F' x X`. -/
theorem mem_newtonPointOp_of_hasDerivAt {X : NonemptyInterval ℝ} {x xStar : ℝ}
    {f f' : ℝ → ℝ} {F' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hroot : f xStar = 0) (hcont : ContinuousOn f (Set.uIcc x xStar))
    (hderiv : ∀ t ∈ Set.Ioo (min x xStar) (max x xStar), HasDerivAt f (f' t) t)
    (h0 : (0 : ℝ) ∉ F' X)
    (hF' : ∀ t ∈ Set.Ioo (min x xStar) (max x xStar), f' t ∈ F' X) :
    xStar ∈ newtonPointOp f F' x X := by
  rcases eq_or_ne x xStar with rfl | hne
  · rw [newtonPointOp_of_eq_zero F' X hroot]
    exact mem_pure_self x
  · obtain ⟨ξ, hξ, _, _, _, hxStar_eq⟩ :=
      exists_mvt_newton_step hne hroot hcont hderiv h0 hF'
    rw [hxStar_eq, newtonPointOp_def]
    exact sub_mem_sub _ _ (mem_pure_self x) (div_mem_scalarDivInterval (f x) h0 (hF' ξ hξ))

/-- Zero enclosure for `newtonPointOp` from `HasDerivWithinAt` on `X`: if `f` has derivative `f'`
within `X` at every point of `X`, `0 ∉ F' X`, `f' t ∈ F' X` for all `t ∈ X`, `x ∈ X`, and
`xStar ∈ X` satisfies `f xStar = 0`, then `xStar ∈ newtonPointOp f F' x X`. -/
theorem mem_newtonPointOp_of_hasDerivWithinAt {X : NonemptyInterval ℝ} {x xStar : ℝ}
    {f f' : ℝ → ℝ} {F' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hderiv : ∀ t ∈ X, HasDerivWithinAt f (f' t) (X : Set ℝ) t)
    (h0 : (0 : ℝ) ∉ F' X) (hF' : ∀ t ∈ X, f' t ∈ F' X)
    (hx : x ∈ X) (hxStar : xStar ∈ X) (hroot : f xStar = 0) :
    xStar ∈ newtonPointOp f F' x X := by
  have huIcc : Set.uIcc x xStar ⊆ (X : Set ℝ) :=
    Icc_subset_Icc (le_min hx.1 hxStar.1) (max_le hx.2 hxStar.2)
  have hIoo : Set.Ioo (min x xStar) (max x xStar) ⊆ Set.Ioo X.fst X.snd :=
    Ioo_subset_Ioo (le_min hx.1 hxStar.1) (max_le hx.2 hxStar.2)
  have hcontX : ContinuousOn f (X : Set ℝ) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hcont : ContinuousOn f (Set.uIcc x xStar) := hcontX.mono huIcc
  refine mem_newtonPointOp_of_hasDerivAt hroot hcont (fun t ht ↦ ?_) h0
    (fun t ht ↦ hF' t (Ioo_subset_Icc_self (hIoo ht)))
  have htIoo : t ∈ Set.Ioo X.fst X.snd := hIoo ht
  exact (hderiv t (Ioo_subset_Icc_self htIoo)).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)

/-- Zero enclosure for the Moore–Newton operator `mooreNewtonOp`: if `f` has derivative `f'` within
`X` at every point of `X`, `0 ∉ F' X`, `f' t ∈ F' X` for all `t ∈ X`, and `xStar ∈ X` satisfies
`f xStar = 0`, then `xStar ∈ mooreNewtonOp f F' X`. -/
theorem mem_mooreNewtonOp_of_hasDerivWithinAt {X : NonemptyInterval ℝ} {xStar : ℝ}
    {f f' : ℝ → ℝ} {F' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hderiv : ∀ t ∈ X, HasDerivWithinAt f (f' t) (X : Set ℝ) t)
    (h0 : (0 : ℝ) ∉ F' X) (hF' : ∀ t ∈ X, f' t ∈ F' X)
    (hxStar : xStar ∈ X) (hroot : f xStar = 0) :
    xStar ∈ mooreNewtonOp f F' X :=
  mem_newtonPointOp_of_hasDerivWithinAt hderiv h0 hF' (midpoint_mem X) hxStar hroot

/-- Whenever `X` contains a zero `xStar` of `f` and `F' X` is a zero-avoiding enclosure of `f'` on
`X`, `mooreNewtonOp f F' X` has nonempty intersection with `X`. -/
theorem mooreNewtonOp_inter_nonempty {X : NonemptyInterval ℝ} {xStar : ℝ}
    {f f' : ℝ → ℝ} {F' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hderiv : ∀ t ∈ X, HasDerivWithinAt f (f' t) (X : Set ℝ) t)
    (h0 : (0 : ℝ) ∉ F' X) (hF' : ∀ t ∈ X, f' t ∈ F' X)
    (hxStar : xStar ∈ X) (hroot : f xStar = 0) :
    ((mooreNewtonOp f F' X : Set ℝ) ∩ (X : Set ℝ)).Nonempty :=
  ⟨xStar, mem_mooreNewtonOp_of_hasDerivWithinAt hderiv h0 hF' hxStar hroot, hxStar⟩

end PaperLib.NonemptyInterval

namespace PaperLib.Interval
open _root_.Interval PaperLib.NonemptyInterval

/-- Root retention across one `PaperLib.Interval.mooreNewtonStep` on `Interval ℝ`: any zero
`xStar ∈ X` of `f` remains in `mooreNewtonStep f F' (X : Interval ℝ)` when `0 ∉ F' X` and `F' X`
encloses `f'` on `X`. -/
theorem mem_mooreNewtonStep_coe {X : NonemptyInterval ℝ} {xStar : ℝ}
    {f f' : ℝ → ℝ} {F' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hderiv : ∀ t ∈ X, HasDerivWithinAt f (f' t) (X : Set ℝ) t)
    (h0 : (0 : ℝ) ∉ F' X) (hF' : ∀ t ∈ X, f' t ∈ F' X)
    (hxStar : xStar ∈ X) (hroot : f xStar = 0) :
    xStar ∈ mooreNewtonStep f F' (X : Interval ℝ) := by
  rw [← SetLike.mem_coe, coe_mooreNewtonStep_coe]
  exact ⟨mem_mooreNewtonOp_of_hasDerivWithinAt hderiv h0 hF' hxStar hroot, hxStar⟩

/-- If `X` contains a zero of `f` and `F' X` is a zero-avoiding enclosure of `f'` on `X`, then
`mooreNewtonStep f F' (X : Interval ℝ)` is not `⊥`. -/
theorem mooreNewtonStep_coe_ne_bot {X : NonemptyInterval ℝ} {xStar : ℝ}
    {f f' : ℝ → ℝ} {F' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hderiv : ∀ t ∈ X, HasDerivWithinAt f (f' t) (X : Set ℝ) t)
    (h0 : (0 : ℝ) ∉ F' X) (hF' : ∀ t ∈ X, f' t ∈ F' X)
    (hxStar : xStar ∈ X) (hroot : f xStar = 0) :
    mooreNewtonStep f F' (X : Interval ℝ) ≠ ⊥ := by
  intro hbot
  have hmem := mem_mooreNewtonStep_coe hderiv h0 hF' hxStar hroot
  rw [← SetLike.mem_coe, hbot, coe_bot] at hmem
  exact hmem

end PaperLib.Interval

namespace PaperLib.NonemptyInterval

/-! ### All-step nestedness and quadratic semi-width convergence of Moore–Newton -/

/-- Certified recursive Moore–Newton sequence in `NonemptyInterval ℝ`: starting from `X₀` at
`k = 0`, step `k + 1` intersects `mooreNewtonOp f F' X_k` with `X_k` using the inductively
certified nonempty overlap containing `xStar`. -/
@[expose]
noncomputable def mooreNewtonSeq {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) : NonemptyInterval ℝ :=
  (Nat.rec (motive := fun _ ↦ { X : NonemptyInterval ℝ // X ≤ X₀ ∧ xStar ∈ X })
    ⟨X₀, le_rfl, hxStar⟩
    (fun _ ih ↦
      let X := ih.1
      have hX₀ : X ≤ X₀ := ih.2.1
      have hxX : xStar ∈ X := ih.2.2
      have hderivX : ∀ t ∈ X, HasDerivWithinAt f (f' t) (X : Set ℝ) t :=
        fun t ht ↦ (hderiv t (coe_subset_coe.mpr hX₀ ht)).mono (coe_subset_coe.mpr hX₀)
      have h0X : (0 : ℝ) ∉ F' X :=
        fun h ↦ h0 (coe_subset_coe.mpr (hsub X hX₀) h)
      have hF'X : ∀ t ∈ X, f' t ∈ F' X := fun _ ht ↦ hext.mem_map hX₀ ht
      have hne : ((mooreNewtonOp f F' X : Set ℝ) ∩ (X : Set ℝ)).Nonempty :=
        mooreNewtonOp_inter_nonempty hderivX h0X hF'X hxX hroot
      ⟨inter (mooreNewtonOp f F' X) X hne,
        (inter_le_right _ _ hne).trans hX₀,
        mem_inter_iff.mpr
          ⟨mem_mooreNewtonOp_of_hasDerivWithinAt hderivX h0X hF'X hxX hroot, hxX⟩⟩)
    k).1

@[simp, grind =]
theorem mooreNewtonSeq_zero {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0) :
    mooreNewtonSeq hderiv hext hsub h0 hxStar hroot 0 = X₀ := rfl

private lemma mooreNewtonSeq_spec {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k ≤ X₀ ∧
      xStar ∈ mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k :=
  (Nat.rec (motive := fun _ ↦ { X : NonemptyInterval ℝ // X ≤ X₀ ∧ xStar ∈ X })
    ⟨X₀, le_rfl, hxStar⟩
    (fun _ ih ↦
      let X := ih.1
      have hX₀ : X ≤ X₀ := ih.2.1
      have hxX : xStar ∈ X := ih.2.2
      have hderivX : ∀ t ∈ X, HasDerivWithinAt f (f' t) (X : Set ℝ) t :=
        fun t ht ↦ (hderiv t (coe_subset_coe.mpr hX₀ ht)).mono (coe_subset_coe.mpr hX₀)
      have h0X : (0 : ℝ) ∉ F' X :=
        fun h ↦ h0 (coe_subset_coe.mpr (hsub X hX₀) h)
      have hF'X : ∀ t ∈ X, f' t ∈ F' X := fun _ ht ↦ hext.mem_map hX₀ ht
      have hne : ((mooreNewtonOp f F' X : Set ℝ) ∩ (X : Set ℝ)).Nonempty :=
        mooreNewtonOp_inter_nonempty hderivX h0X hF'X hxX hroot
      ⟨inter (mooreNewtonOp f F' X) X hne,
        (inter_le_right _ _ hne).trans hX₀,
        mem_inter_iff.mpr
          ⟨mem_mooreNewtonOp_of_hasDerivWithinAt hderivX h0X hF'X hxX hroot, hxX⟩⟩)
    k).2

/-- Every iterate of `mooreNewtonSeq` is contained in the initial interval `X₀`. -/
theorem mooreNewtonSeq_le_init {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k ≤ X₀ :=
  (mooreNewtonSeq_spec hderiv hext hsub h0 hxStar hroot k).1

/-- All-step zero enclosure: the zero `xStar` belongs to `mooreNewtonSeq ... k` for every
`k : ℕ`. -/
theorem mem_mooreNewtonSeq {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    xStar ∈ mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k :=
  (mooreNewtonSeq_spec hderiv hext hsub h0 hxStar hroot k).2

/-- All-step zero avoidance: `0 ∉ F' (mooreNewtonSeq ... k)` for every `k : ℕ`. -/
theorem notMem_zero_mooreNewtonSeq {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    (0 : ℝ) ∉ F' (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k) :=
  fun h ↦ h0 (coe_subset_coe.mpr
    (hsub _ (mooreNewtonSeq_le_init hderiv hext hsub h0 hxStar hroot k)) h)

/-- Nonempty overlap of `mooreNewtonOp f F' (mooreNewtonSeq ... k)` with `mooreNewtonSeq ... k` at
every step `k : ℕ`. -/
theorem mooreNewtonSeq_inter_nonempty {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    ((mooreNewtonOp f F' (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k) : Set ℝ) ∩
      (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k : Set ℝ)).Nonempty := by
  have hXk : mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k ≤ X₀ :=
    mooreNewtonSeq_le_init hderiv hext hsub h0 hxStar hroot k
  exact mooreNewtonOp_inter_nonempty
    (fun t ht ↦ (hderiv t (coe_subset_coe.mpr hXk ht)).mono (coe_subset_coe.mpr hXk))
    (notMem_zero_mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k)
    (fun _ ht ↦ hext.mem_map hXk ht)
    (mem_mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k)
    hroot

@[simp, grind =]
theorem mooreNewtonSeq_succ {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    mooreNewtonSeq hderiv hext hsub h0 hxStar hroot (k + 1) =
      inter (mooreNewtonOp f F' (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k))
        (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k)
        (mooreNewtonSeq_inter_nonempty hderiv hext hsub h0 hxStar hroot k) := by
  ext <;> rfl

/-- Recursive characterization of `PaperLib.NonemptyInterval.mooreNewtonSeq`. -/
theorem mooreNewtonSeq_def {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0) :
    mooreNewtonSeq hderiv hext hsub h0 hxStar hroot 0 = X₀ ∧
      ∀ k : ℕ,
        mooreNewtonSeq hderiv hext hsub h0 hxStar hroot (k + 1) =
          inter (mooreNewtonOp f F' (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k))
            (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k)
            (mooreNewtonSeq_inter_nonempty hderiv hext hsub h0 hxStar hroot k) :=
  ⟨rfl, mooreNewtonSeq_succ hderiv hext hsub h0 hxStar hroot⟩

/-- One-step nestedness of `mooreNewtonSeq`: `X_{k+1} ≤ X_k` for every `k : ℕ`. -/
theorem mooreNewtonSeq_succ_le {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    mooreNewtonSeq hderiv hext hsub h0 hxStar hroot (k + 1) ≤
      mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k := by
  rw [mooreNewtonSeq_succ]
  exact inter_le_right _ _ _

/-- The Moore–Newton sequence is antitone (nested) with respect to interval inclusion. -/
theorem mooreNewtonSeq_antitone {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0) :
    Antitone (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot) :=
  antitone_nat_of_succ_le (mooreNewtonSeq_succ_le hderiv hext hsub h0 hxStar hroot)

/-- Exact compatibility of `mooreNewtonSeq` with iteration of `PaperLib.Interval.mooreNewtonStep`
on the extended interval lattice `Interval ℝ`. -/
theorem coe_mooreNewtonSeq_eq_iterate {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    (k : ℕ) :
    (↑(mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k) : Interval ℝ) =
      (PaperLib.Interval.mooreNewtonStep f F')^[k] (X₀ : Interval ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mooreNewtonSeq_succ, coe_inter_interval, Function.iterate_succ_apply', ← ih,
      PaperLib.Interval.mooreNewtonStep_coe]

/-- Mean-value midpoint residual bound: if `X ≤ X₀` contains a zero `xStar` of `f` and
`|f' t| ≤ M₁` for all `t ∈ X₀`, then `|f (midpoint X)| ≤ M₁ * radius X`. -/
theorem abs_apply_midpoint_le_mul_radius {X₀ X : NonemptyInterval ℝ} (hX : X ≤ X₀)
    {xStar : ℝ} (hxStar : xStar ∈ X) {f f' : ℝ → ℝ} (hroot : f xStar = 0)
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    {M₁ : ℝ} (hM₁ : ∀ t ∈ X₀, |f' t| ≤ M₁) :
    |f (midpoint X)| ≤ M₁ * radius X := by
  have hsub : (X : Set ℝ) ⊆ X₀ := coe_subset_coe.mpr hX
  have hxStar₀ : xStar ∈ X₀ := hsub hxStar
  have hmid₀ : midpoint X ∈ X₀ := hsub (midpoint_mem X)
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg (f' xStar)).trans (hM₁ xStar hxStar₀)
  have hnorm : ‖f (midpoint X) - f xStar‖ ≤ M₁ * ‖midpoint X - xStar‖ :=
    (convex_Icc X₀.fst X₀.snd).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hM₁ t ht) hxStar₀ hmid₀
  rw [hroot, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left (abs_midpoint_sub_le_radius hxStar) hM₁_nonneg)

/-- Quadratic semi-width bound for `mooreNewtonOp`: if `X ≤ X₀` contains a root `xStar` of `f`,
`|f'| ≤ M₁` on `X₀`, `F' X ≤ F' X₀`, `|u| ≥ m₀ > 0` on `F' X₀`, and
`radius (F' X) ≤ L * radius X`, then
`radius (mooreNewtonOp f F' X) ≤ (M₁ * L / m₀ ^ 2) * radius X ^ 2`. -/
theorem radius_mooreNewtonOp_le_sq {X₀ X : NonemptyInterval ℝ} (hX : X ≤ X₀)
    {xStar : ℝ} (hxStar : xStar ∈ X) {f f' : ℝ → ℝ} (hroot : f xStar = 0)
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    {M₁ : ℝ} (hM₁ : ∀ t ∈ X₀, |f' t| ≤ M₁)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hF'X : F' X ≤ F' X₀)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (hm₀ : ∀ u ∈ F' X₀, m₀ ≤ |u|)
    {L : ℝ} (hLip : radius (F' X) ≤ L * radius X) :
    radius (mooreNewtonOp f F' X) ≤ M₁ * L / m₀ ^ 2 * radius X ^ 2 := by
  set B := F' X
  have hBsub : (B : Set ℝ) ⊆ F' X₀ := coe_subset_coe.mpr hF'X
  have h0B : (0 : ℝ) ∉ B := by
    intro h0mem
    have hle : m₀ ≤ |(0 : ℝ)| := hm₀ 0 (hBsub h0mem)
    rw [abs_zero] at hle
    exact hm₀_pos.not_ge hle
  have hfc : |f (midpoint X)| ≤ M₁ * radius X :=
    abs_apply_midpoint_le_mul_radius hX hxStar hroot hderiv hM₁
  have hM₁_nonneg : 0 ≤ M₁ :=
    (abs_nonneg (f' xStar)).trans (hM₁ xStar (coe_subset_coe.mpr hX hxStar))
  have hm₀_sq : m₀ ^ 2 ≤ B.fst * B.snd := by
    rw [sq, fst_mul_snd_eq_abs_fst_mul_abs_snd_of_notMem_zero h0B]
    exact mul_le_mul (hm₀ B.fst (hBsub (fst_mem_self B)))
      (hm₀ B.snd (hBsub (snd_mem_self B))) hm₀_pos.le (abs_nonneg B.fst)
  have hnum : |f (midpoint X)| * radius B ≤ (M₁ * radius X) * (L * radius X) :=
    (mul_le_mul_of_nonneg_right hfc (radius_nonneg B)).trans
      (mul_le_mul_of_nonneg_left hLip (mul_nonneg hM₁_nonneg (radius_nonneg X)))
  rw [radius_mooreNewtonOp_of_notMem_zero f h0B]
  calc
    |f (midpoint X)| * radius B / (B.fst * B.snd)
      ≤ |f (midpoint X)| * radius B / m₀ ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (radius_nonneg B))
          (sq_pos_of_pos hm₀_pos) hm₀_sq
    _ ≤ (M₁ * radius X) * (L * radius X) / m₀ ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg m₀)
    _ = M₁ * L / m₀ ^ 2 * radius X ^ 2 := by ring

/-- Quadratic semi-width bound for the intersected Moore–Newton step
`inter (mooreNewtonOp f F' X) X hne`. -/
theorem radius_inter_mooreNewtonOp_le_sq {X₀ X : NonemptyInterval ℝ} (hX : X ≤ X₀)
    {xStar : ℝ} (hxStar : xStar ∈ X) {f f' : ℝ → ℝ} (hroot : f xStar = 0)
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    {M₁ : ℝ} (hM₁ : ∀ t ∈ X₀, |f' t| ≤ M₁)
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hF'X : F' X ≤ F' X₀)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (hm₀ : ∀ u ∈ F' X₀, m₀ ≤ |u|)
    {L : ℝ} (hLip : radius (F' X) ≤ L * radius X)
    (hne : ((mooreNewtonOp f F' X : Set ℝ) ∩ (X : Set ℝ)).Nonempty) :
    radius (inter (mooreNewtonOp f F' X) X hne) ≤ M₁ * L / m₀ ^ 2 * radius X ^ 2 :=
  (radius_inter_le_left _ _ hne).trans
    (radius_mooreNewtonOp_le_sq hX hxStar hroot hderiv hM₁ hF'X hm₀_pos hm₀ hLip)

/-- Quadratic semi-width contraction along `mooreNewtonSeq`: at every step `k : ℕ`,
`rad(X_{k+1}) ≤ (M₁ * L / m₀ ^ 2) * rad(X_k) ^ 2`. -/
theorem radius_mooreNewtonSeq_succ_le_sq {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    {M₁ : ℝ} (hM₁ : ∀ t ∈ X₀, |f' t| ≤ M₁)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (hm₀ : ∀ u ∈ F' X₀, m₀ ≤ |u|)
    {L : ℝ} (hLip : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → radius (F' X) ≤ L * radius X)
    (k : ℕ) :
    radius (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot (k + 1)) ≤
      M₁ * L / m₀ ^ 2 * radius (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k) ^ 2 := by
  have hXk : mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k ≤ X₀ :=
    mooreNewtonSeq_le_init hderiv hext hsub h0 hxStar hroot k
  rw [mooreNewtonSeq_succ]
  exact radius_inter_mooreNewtonOp_le_sq hXk
    (mem_mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k) hroot hderiv hM₁
    (hsub _ hXk) hm₀_pos hm₀ (hLip _ hXk)
    (mooreNewtonSeq_inter_nonempty hderiv hext hsub h0 hxStar hroot k)

/-- Global doubly-exponential semi-width bound along `mooreNewtonSeq`: setting
`C = M₁ * L / m₀ ^ 2` with `0 ≤ L`, every iterate satisfies
`C * rad(X_k) ≤ (C * rad(X₀)) ^ (2 ^ k)`. -/
theorem mul_radius_mooreNewtonSeq_le_pow_two_pow {X₀ : NonemptyInterval ℝ} {f f' : ℝ → ℝ}
    {F' : NonemptyInterval ℝ → NonemptyInterval ℝ} {xStar : ℝ}
    (hderiv : ∀ t ∈ X₀, HasDerivWithinAt f (f' t) (X₀ : Set ℝ) t)
    (hext : IsIntervalExtensionOn f' F' X₀)
    (hsub : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → F' X ≤ F' X₀)
    (h0 : (0 : ℝ) ∉ F' X₀) (hxStar : xStar ∈ X₀) (hroot : f xStar = 0)
    {M₁ : ℝ} (hM₁ : ∀ t ∈ X₀, |f' t| ≤ M₁)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (hm₀ : ∀ u ∈ F' X₀, m₀ ≤ |u|)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hLip : ∀ X : NonemptyInterval ℝ, X ≤ X₀ → radius (F' X) ≤ L * radius X)
    (k : ℕ) :
    (M₁ * L / m₀ ^ 2) * radius (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k) ≤
      ((M₁ * L / m₀ ^ 2) * radius X₀) ^ (2 ^ k) := by
  set C := M₁ * L / m₀ ^ 2
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg (f' xStar)).trans (hM₁ xStar hxStar)
  have hC_nonneg : 0 ≤ C := div_nonneg (mul_nonneg hM₁_nonneg hL_nonneg) (sq_nonneg m₀)
  induction k with
  | zero => simp [C]
  | succ k ih =>
    have hstep :=
      radius_mooreNewtonSeq_succ_le_sq hderiv hext hsub h0 hxStar hroot hM₁ hm₀_pos hm₀ hLip k
    set rk := radius (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot k)
    calc
      C * radius (mooreNewtonSeq hderiv hext hsub h0 hxStar hroot (k + 1))
        ≤ C * (C * rk ^ 2) := mul_le_mul_of_nonneg_left hstep hC_nonneg
      _ = (C * rk) ^ 2 := by ring
      _ ≤ ((C * radius X₀) ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC_nonneg (radius_nonneg _)) ih 2
      _ = (C * radius X₀) ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ]

/-! ### Concrete benchmark evaluation -/

-- Explicit evaluation of one Moore–Newton step for `f(x) = x ^ 2 - 4` with monotone derivative
-- enclosure `endpointExtension (fun x ↦ 2 * x)` on `[1, 4]`, producing `[11 / 8, 71 / 32]`.
private lemma mooreNewtonOp_sq_sub_four :
    mooreNewtonOp (fun x ↦ x ^ 2 - 4) (endpointExtension (fun x ↦ 2 * x))
      ⟨(1, 4), by norm_num⟩ = ⟨(11 / 8, 71 / 32), by norm_num⟩ := by
  set X : NonemptyInterval ℝ := ⟨(1, 4), by norm_num⟩
  set g : ℝ → ℝ := fun x ↦ 2 * x
  have hm : midpoint X = 5 / 2 := by
    rw [midpoint_def]
    change (1 + 4 : ℝ) / 2 = 5 / 2
    norm_num
  have hF' : endpointExtension g X = ⟨(2, 8), by norm_num⟩ := by
    rw [endpointExtension_def]
    ext
    · rw [fst_unordered]
      change min (2 * (1 : ℝ)) (2 * 4) = 2
      norm_num
    · rw [snd_unordered]
      change max (2 * (1 : ℝ)) (2 * 4) = 8
      norm_num
  have hinv : invInterval ⟨(2, 8), by norm_num⟩ = ⟨(1 / 8, 1 / 2), by norm_num⟩ := by
    rw [invInterval_def]
    ext
    · rw [fst_unordered]
      change min (8 : ℝ)⁻¹ 2⁻¹ = 1 / 8
      norm_num
    · rw [snd_unordered]
      change max (8 : ℝ)⁻¹ 2⁻¹ = 1 / 2
      norm_num
  rw [mooreNewtonOp_eq_pure_midpoint_sub, hm, hF', scalarDivInterval_def, hinv]
  ext
  · rw [fst_sub, pure_fst, snd_smul]
    change (5 / 2 : ℝ) - max (((5 / 2 : ℝ) ^ 2 - 4) * (1 / 8))
      (((5 / 2 : ℝ) ^ 2 - 4) * (1 / 2)) = 11 / 8
    norm_num
  · rw [snd_sub, pure_snd, fst_smul]
    change (5 / 2 : ℝ) - min (((5 / 2 : ℝ) ^ 2 - 4) * (1 / 8))
      (((5 / 2 : ℝ) ^ 2 - 4) * (1 / 2)) = 71 / 32
    norm_num

-- The positive root `2` of `x ^ 2 - 4 = 0` belongs to the benchmark Moore–Newton enclosure on
-- `[1, 4]`.
example :
    mooreNewtonOp (fun x ↦ x ^ 2 - 4) (endpointExtension (fun x ↦ 2 * x))
        ⟨(1, 4), by norm_num⟩ = ⟨(11 / 8, 71 / 32), by norm_num⟩ ∧
      (2 : ℝ) ∈ mooreNewtonOp (fun x ↦ x ^ 2 - 4) (endpointExtension (fun x ↦ 2 * x))
        ⟨(1, 4), by norm_num⟩ := by
  refine ⟨mooreNewtonOp_sq_sub_four, ?_⟩
  rw [mooreNewtonOp_sq_sub_four, mem_def]
  change (11 / 8 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 71 / 32
  norm_num

end PaperLib.NonemptyInterval
