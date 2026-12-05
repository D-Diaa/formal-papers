module

public import PaperLib.Geometry.Riemannian.WarpedSurface
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Smooth Positive Periodic Cantor-Complement Bump Function

Smooth positive `1`-periodic Cantor-complement bump function on `ℝ` and `AddCircle (1 : ℝ)`,
critical-point classification, sidewise non-monotonicity at non-isolated critical points,
Riemannian gradient characterization on `WithMetric (TauCeti.Manifold.flatAddCircleMetric 1)`,
and Brouwer homeomorphism between its non-isolated critical locus and `cantorSet` (proved under
standard Lean axioms).

## Main definitions

- `PaperLib.Geometry.Riemannian.IsStrictLocalMin`,
  `PaperLib.Geometry.Riemannian.unitExpBump`: strict local minimum and standard unit exponential
  bump.
- `PaperLib.Geometry.Riemannian.cantorBranchLeft`,
  `PaperLib.Geometry.Riemannian.cantorGapMidpoint`,
  `PaperLib.Geometry.Riemannian.cantorGapRadius`,
  `PaperLib.Geometry.Riemannian.cantorGapInterval`: middle-third open gap intervals of the ternary
  Cantor set.
- `PaperLib.Geometry.Riemannian.cantorGapWeight`,
  `PaperLib.Geometry.Riemannian.cantorUnitDefect`,
  `PaperLib.Geometry.Riemannian.cantorPeriodicDefect`,
  `PaperLib.Geometry.Riemannian.cantorPeriodicBump`: smooth defect and positive `1`-periodic
  Cantor-complement bump function on `ℝ`.
- `PaperLib.Geometry.Riemannian.cantorCircleBump`,
  `PaperLib.Geometry.Riemannian.cantorCircleNonIsolatedCrit`,
  `PaperLib.Geometry.Riemannian.cantorCircleNonIsolatedCritHomeomorphCantorSet`: descent to
  `AddCircle (1 : ℝ)`, non-isolated critical locus, and Cantor homeomorphism.

## Main results

- `PaperLib.Geometry.Riemannian.preCantorSet_eq_iUnion_Icc`,
  `PaperLib.Geometry.Riemannian.Icc_sub_cantorSet_eq_iUnion_cantorGapInterval`,
  `PaperLib.Geometry.Riemannian.exists_cantorGapInterval_subset_Ioo_of_mem_cantorSet`:
  middle-third gap decomposition and accumulation on `cantorSet`.
- `PaperLib.Geometry.Riemannian.contDiff_cantorPeriodicBump`,
  `PaperLib.Geometry.Riemannian.periodic_cantorPeriodicBump`,
  `PaperLib.Geometry.Riemannian.cantorPeriodicBump_pos`: smoothness, `1`-periodicity, and strict
  positivity of `cantorPeriodicBump`.
- `PaperLib.Geometry.Riemannian.deriv_cantorPeriodicBump_eq_zero_iff`,
  `PaperLib.Geometry.Riemannian.cantorPeriodicBump_crit_classification`,
  `PaperLib.Geometry.Riemannian.cantorPeriodicBump_not_monotoneOn_side`: critical-point
  classification and sidewise non-monotonicity at non-isolated critical points.
- `PaperLib.Geometry.Riemannian.contMDiff_cantorCircleBump`,
  `PaperLib.Geometry.Riemannian.mgradient_cantorCircleBump_eq_zero_iff`,
  `PaperLib.Geometry.Riemannian.cantorCircleNonIsolatedCrit_eq_image_cantorSet`,
  `PaperLib.Geometry.Riemannian.cantorCircleNonIsolatedCritHomeomorphCantorSet`: circle descent,
  Riemannian gradient vanishing criterion, and homeomorphism onto `cantorSet`.

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012.
  DOI: `10.1007/978-1-4419-9982-5`.
- M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992.
  DOI: `10.1007/978-1-4757-2201-7`.
- R. L. Bishop and B. O'Neill, *Manifolds of Negative Curvature*, Trans. Amer. Math. Soc. (1969).
  DOI: `10.1090/s0002-9947-1969-0251664-4`.
- J. Cheeger and T. H. Colding, *Lower Bounds on Ricci Curvature and the Almost Rigidity of Warped
  Products*, Ann. of Math. (1996). DOI: `10.2307/2118589`.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology
open Filter Function Set TauCeti

namespace PaperLib.Geometry.Riemannian

/-- `IsStrictLocalMin f a` means `f a < f x` for all `x ≠ a` in a neighborhood of `a`. -/
@[expose] def IsStrictLocalMin {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) :
    Prop := ∀ᶠ x in 𝓝[≠] a, f a < f x

lemma isStrictLocalMin_def {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) :
    IsStrictLocalMin f a = (∀ᶠ x in 𝓝[≠] a, f a < f x) := rfl

theorem isStrictLocalMin_iff {α β : Type*} [TopologicalSpace α] [LT β] {f : α → β} {a : α} :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x := by
  simp [isStrictLocalMin_def, eventually_nhdsWithin_iff]

/-- Every strict local minimum is a local minimum (`IsLocalMin`). -/
theorem IsStrictLocalMin.isLocalMin {α β : Type*} [TopologicalSpace α] [PartialOrder β]
    {f : α → β} {a : α} (h : IsStrictLocalMin f a) : IsLocalMin f a :=
  (isStrictLocalMin_iff.mp h).mono fun _ hx ↦
    (eq_or_ne _ a).elim (fun h' ↦ h' ▸ le_rfl) fun h' ↦ (hx h').le

/-! ### 1. Standard unit exponential bump -/

/-- The standard unit exponential bump `Ψ(x) = expNegInvGlue (1 - x ^ 2)`. -/
@[expose] def unitExpBump (x : ℝ) : ℝ := expNegInvGlue (1 - x ^ 2)

lemma unitExpBump_def (x : ℝ) : unitExpBump x = expNegInvGlue (1 - x ^ 2) := rfl

/-- `unitExpBump` is `C^∞` on `ℝ`. -/
@[fun_prop] theorem contDiff_unitExpBump : ContDiff ℝ (⊤ : ℕ∞) unitExpBump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

@[simp] theorem unitExpBump_neg (x : ℝ) : unitExpBump (-x) = unitExpBump x := by
  simp [unitExpBump_def]

@[simp] theorem unitExpBump_zero : unitExpBump 0 = Real.exp (-1) := by
  simp [unitExpBump_def, expNegInvGlue]

/-- `unitExpBump` is nonnegative everywhere. -/
theorem unitExpBump_nonneg (x : ℝ) : 0 ≤ unitExpBump x := expNegInvGlue.nonneg _

/-- `unitExpBump` is bounded above by `exp (-1)`. -/
theorem unitExpBump_le_exp_neg_one (x : ℝ) : unitExpBump x ≤ Real.exp (-1) :=
  unitExpBump_zero ▸ expNegInvGlue.monotone (by nlinarith [sq_nonneg x])

@[simp] theorem unitExpBump_pos_iff {x : ℝ} : 0 < unitExpBump x ↔ |x| < 1 := by
  rw [unitExpBump_def]; refine ⟨fun h ↦ by_contra fun hle ↦ ?_,
    fun h ↦ expNegInvGlue.pos_of_pos (by nlinarith [abs_lt.mp h])⟩
  rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs x, not_lt.mp hle])] at h
  exact lt_irrefl 0 h

@[simp] theorem unitExpBump_eq_zero_iff {x : ℝ} : unitExpBump x = 0 ↔ 1 ≤ |x| := by
  rw [← not_lt, ← unitExpBump_pos_iff]
  exact ⟨fun h hp ↦ hp.ne' h, fun h ↦ le_antisymm (not_lt.mp h) (unitExpBump_nonneg x)⟩

/-- `unitExpBump` achieves its strict global maximum at `0`. -/
theorem unitExpBump_lt_zero_of_ne {x : ℝ} (hx : x ≠ 0) : unitExpBump x < unitExpBump 0 := by
  by_cases hlt : |x| < 1
  · have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hlt]
    rw [unitExpBump_zero, unitExpBump_def, expNegInvGlue,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpos)), Real.exp_lt_exp]
    linarith [(one_lt_inv₀ hpos).mpr (by nlinarith [sq_pos_iff.mpr hx] : 1 - x ^ 2 < 1)]
  · rw [unitExpBump_eq_zero_iff.mpr (not_lt.mp hlt), unitExpBump_zero]; exact Real.exp_pos _

/-- Formula for `deriv unitExpBump` on `(-1, 1)`. -/
theorem deriv_unitExpBump_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    deriv unitExpBump x = -(2 * x) / (1 - x ^ 2) ^ 2 * Real.exp (-(1 - x ^ 2)⁻¹) := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hp := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - x ^ 2)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_X_pow] at hp
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    simpa only [zero_sub] using
      (hasDerivAt_const x (1 : ℝ)).fun_sub (by simpa using hasDerivAt_pow 2 x)
  have hcomp : HasDerivAt unitExpBump
      (((1 - x ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - x ^ 2)) * -(2 * x)) x := hp.comp x hg
  rw [hcomp.deriv, expNegInvGlue,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos), inv_pow]; ring

/-- `deriv unitExpBump` is strictly positive on `(-1, 0)`. -/
theorem deriv_unitExpBump_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1) 0) :
    0 < deriv unitExpBump x := by
  rw [deriv_unitExpBump_of_abs_lt_one (abs_lt.mpr ⟨hx.1, hx.2.trans zero_lt_one⟩)]
  exact mul_pos (div_pos (by linarith [hx.2]) (sq_pos_of_pos (by nlinarith [hx.1, hx.2])))
    (Real.exp_pos _)

@[simp] theorem deriv_unitExpBump_zero : deriv unitExpBump 0 = 0 := by
  rw [deriv_unitExpBump_of_abs_lt_one (by norm_num)]; simp

private lemma deriv_unitExpBump_neg_symm (x : ℝ) :
    deriv unitExpBump (-x) = -deriv unitExpBump x := by
  have hd := (((contDiff_unitExpBump.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable
    one_ne_zero (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)).deriv
  change deriv (fun t : ℝ ↦ unitExpBump (-t)) x = _ at hd
  rw [show (fun t : ℝ ↦ unitExpBump (-t)) = unitExpBump from funext unitExpBump_neg] at hd
  linarith

/-- `deriv unitExpBump` is strictly negative on `(0, 1)`. -/
theorem deriv_unitExpBump_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv unitExpBump x < 0 := by
  have h := deriv_unitExpBump_pos_of_mem_Ioo (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [deriv_unitExpBump_neg_symm] at h; linarith

/-- `deriv unitExpBump` vanishes whenever `1 ≤ |x|`. -/
theorem deriv_unitExpBump_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : deriv unitExpBump x = 0 := by
  have hev : ∀ y : ℝ, 1 < |y| → deriv unitExpBump y = 0 := fun y hy ↦ by
    rw [(Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hy)
      fun _ hz ↦ unitExpBump_eq_zero_iff.mpr hz.le).deriv_eq]; simp
  rcases eq_or_lt_of_le hx with heq | hgt
  · have h1 : deriv unitExpBump 1 = 0 := by
      have hc := ((contDiff_unitExpBump.of_le (by norm_num : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuous_deriv
        (by norm_num)).continuousAt (x := 1)
      exact tendsto_nhds_unique (l := 𝓝[>] (1 : ℝ)) hc.continuousWithinAt
        (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦
          (hev y ((hy : 1 < y).trans_le (le_abs_self y))).symm))
    rcases le_or_gt 0 x with hx0 | hx0
    · obtain rfl : x = 1 := (abs_of_nonneg hx0 ▸ heq).symm; exact h1
    · obtain rfl : x = -1 := by rw [abs_of_neg hx0] at heq; linarith
      rw [← neg_eq_zero, ← deriv_unitExpBump_neg_symm, neg_neg, h1]
  · exact hev x hgt

@[simp] theorem deriv_unitExpBump_eq_zero_iff {x : ℝ} :
    deriv unitExpBump x = 0 ↔ 1 ≤ |x| ∨ x = 0 := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_,
    fun h ↦ h.elim deriv_unitExpBump_of_one_le_abs fun h0 ↦ h0 ▸ deriv_unitExpBump_zero⟩
  push Not at hnot; rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (deriv_unitExpBump_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hnot.1], hx⟩).ne' h
  · exact hnot.2 rfl
  · exact (deriv_unitExpBump_neg_of_mem_Ioo ⟨hx, by linarith [abs_lt.mp hnot.1]⟩).ne h

/-! ### 2. Middle-third open intervals of `cantorSet` -/

/-- Left endpoint of the closed subinterval of `preCantorSet n` indexed by `w : Fin n → Bool`. -/
@[expose] def cantorBranchLeft : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w => let a := cantorBranchLeft n (Fin.tail w); if w 0 then (2 + a) / 3 else a / 3

/-- Midpoint of the middle-third open gap removed from the `w`-th interval of `preCantorSet n`. -/
@[expose] def cantorGapMidpoint (n : ℕ) (w : Fin n → Bool) : ℝ :=
  cantorBranchLeft n w + 1 / (2 * (3 : ℝ) ^ n)

/-- Half-width of each middle-third open gap removed at level `n`. -/
@[expose] def cantorGapRadius (n : ℕ) : ℝ := 1 / (2 * (3 : ℝ) ^ (n + 1))

/-- Open middle-third interval removed from the `w`-th closed interval of `preCantorSet n`. -/
@[expose] def cantorGapInterval (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Set.Ioo (cantorGapMidpoint n w - cantorGapRadius n) (cantorGapMidpoint n w + cantorGapRadius n)

@[simp] lemma cantorBranchLeft_zero (w : Fin 0 → Bool) : cantorBranchLeft 0 w = 0 := rfl

lemma cantorBranchLeft_succ (n : ℕ) (w : Fin (n + 1) → Bool) : cantorBranchLeft (n + 1) w =
    if w 0 then (2 + cantorBranchLeft n (Fin.tail w)) / 3
    else cantorBranchLeft n (Fin.tail w) / 3 := rfl

lemma cantorGapMidpoint_def (n : ℕ) (w : Fin n → Bool) :
    cantorGapMidpoint n w = cantorBranchLeft n w + 1 / (2 * (3 : ℝ) ^ n) := rfl

lemma cantorGapRadius_def (n : ℕ) : cantorGapRadius n = 1 / (2 * (3 : ℝ) ^ (n + 1)) := rfl

lemma cantorGapInterval_def (n : ℕ) (w : Fin n → Bool) : cantorGapInterval n w =
    Set.Ioo (cantorGapMidpoint n w - cantorGapRadius n)
      (cantorGapMidpoint n w + cantorGapRadius n) := rfl

@[simp] theorem mem_cantorGapInterval_iff {n : ℕ} {w : Fin n → Bool} {x : ℝ} :
    x ∈ cantorGapInterval n w ↔ cantorGapMidpoint n w - cantorGapRadius n < x ∧
      x < cantorGapMidpoint n w + cantorGapRadius n := Iff.rfl

/-- `cantorGapRadius n` is strictly positive for all `n`. -/
theorem cantorGapRadius_pos (n : ℕ) : 0 < cantorGapRadius n := by
  rw [cantorGapRadius_def]; positivity

/-- `cantorBranchLeft n w` is nonnegative. -/
theorem cantorBranchLeft_nonneg {n : ℕ} (w : Fin n → Bool) : 0 ≤ cantorBranchLeft n w := by
  induction n with
  | zero => simp
  | succ n ih => rw [cantorBranchLeft_succ]; split_ifs <;> linarith [ih (Fin.tail w)]

/-- Every branch subinterval `[a_{n, w}, a_{n, w} + 3 ^ (-n)]` lies in `(-∞, 1]`. -/
theorem cantorBranchLeft_add_le_one {n : ℕ} (w : Fin n → Bool) :
    cantorBranchLeft n w + 1 / (3 : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cantorBranchLeft_succ, show 1 / (3 : ℝ) ^ (n + 1) = (1 / (3 : ℝ) ^ n) / 3 by
      rw [pow_succ']; ring]; split_ifs <;> linarith [ih (Fin.tail w)]

private theorem cantorBranchLeft_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    cantorBranchLeft (n + 1) (Fin.snoc w b) =
      cantorBranchLeft n w + if b then 2 / (3 : ℝ) ^ (n + 1) else 0 := by
  induction n with
  | zero =>
    rw [cantorBranchLeft_succ, show Fin.snoc (α := fun _ ↦ Bool) w b 0 = b by
      simpa using Fin.snoc_last (α := fun _ ↦ Bool) b w, cantorBranchLeft_zero,
      cantorBranchLeft_zero]; cases b <;> norm_num
  | succ n ih =>
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Bool) w b) =
        Fin.snoc (α := fun _ ↦ Bool) (Fin.tail w) b := by
      ext i; refine Fin.lastCases (by simp [Fin.tail, Fin.snoc_last]) (fun j ↦ ?_) i
      simp only [Fin.tail, Fin.snoc_castSucc]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
    rw [cantorBranchLeft_succ (n + 1) (Fin.snoc w b), cantorBranchLeft_succ n w,
      show Fin.snoc (α := fun _ ↦ Bool) w b 0 = w 0 by simp, htail, ih (Fin.tail w)]
    cases w 0 <;> cases b <;> simp [pow_succ'] <;> ring

private theorem cantorGapInterval_endpoints (n : ℕ) (w : Fin n → Bool) :
    cantorGapMidpoint n w - cantorGapRadius n = cantorBranchLeft n w + 1 / (3 : ℝ) ^ (n + 1) ∧
    cantorGapMidpoint n w + cantorGapRadius n = cantorBranchLeft n w + 2 / (3 : ℝ) ^ (n + 1) := by
  rw [cantorGapMidpoint_def, cantorGapRadius_def]; have hp : (3 : ℝ) ^ n ≠ 0 := by positivity
  constructor <;> field_simp [pow_succ'] <;> ring

private lemma one_div_three_pow (n : ℕ) :
    1 / (3 : ℝ) ^ n = 3 * (1 / (3 : ℝ) ^ (n + 1)) := by rw [pow_succ']; ring

/-- Exact interval decomposition of `preCantorSet n` into `2 ^ n` closed intervals of length
`3 ^ (-n)`. -/
theorem preCantorSet_eq_iUnion_Icc (n : ℕ) :
    preCantorSet n = ⋃ w : Fin n → Bool,
      Set.Icc (cantorBranchLeft n w) (cantorBranchLeft n w + 1 / (3 : ℝ) ^ n) := by
  have him : ∀ c a r : ℝ, (fun x ↦ (c + x) / 3) '' Set.Icc a (a + r) =
      Set.Icc ((c + a) / 3) ((c + a) / 3 + r / 3) := fun c a r ↦ Set.ext fun x ↦
    ⟨fun ⟨y, ⟨h1, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨3 * x - c, ⟨by linarith, by linarith⟩, by ring⟩⟩
  induction n with
  | zero => ext x; simp [preCantorSet_zero]
  | succ n ih =>
    rw [preCantorSet_succ, ih, Set.image_iUnion, Set.image_iUnion]
    have hpow : 1 / (3 : ℝ) ^ (n + 1) = (1 / (3 : ℝ) ^ n) / 3 := by rw [pow_succ']; ring
    have h0_im : ∀ a r : ℝ, (· / 3) '' Set.Icc a (a + r) = Set.Icc (a / 3) (a / 3 + r / 3) :=
      fun a r ↦ by simpa [zero_add] using him 0 a r
    ext x; simp only [Set.mem_union, Set.mem_iUnion]; constructor
    · rintro (⟨w, hx⟩ | ⟨w, hx⟩)
      · refine ⟨Fin.cons false w, ?_⟩
        rw [cantorBranchLeft_succ, Fin.cons_zero, Fin.tail_cons, hpow]
        simp only [Bool.false_eq_true, ↓reduceIte]; rwa [h0_im] at hx
      · refine ⟨Fin.cons true w, ?_⟩
        rw [cantorBranchLeft_succ, Fin.cons_zero, Fin.tail_cons, hpow]
        simp only [↓reduceIte]; rwa [him 2] at hx
    · rintro ⟨w, hx⟩; rw [cantorBranchLeft_succ, hpow] at hx; cases hw : w 0
      · refine Or.inl ⟨Fin.tail w, ?_⟩; rw [hw] at hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hx; rwa [h0_im]
      · refine Or.inr ⟨Fin.tail w, ?_⟩; rw [hw] at hx; simp only [↓reduceIte] at hx; rwa [him 2]

private theorem cantorBranch_Icc_disjoint {n : ℕ} {w₁ w₂ : Fin n → Bool} (hw : w₁ ≠ w₂) :
    Disjoint (Set.Icc (cantorBranchLeft n w₁) (cantorBranchLeft n w₁ + 1 / (3 : ℝ) ^ n))
      (Set.Icc (cantorBranchLeft n w₂) (cantorBranchLeft n w₂ + 1 / (3 : ℝ) ^ n)) := by
  induction n with
  | zero => exact (hw (Subsingleton.elim w₁ w₂)).elim
  | succ n ih =>
    rw [Set.disjoint_iff]; intro x ⟨hx₁, hx₂⟩
    rw [cantorBranchLeft_succ, show 1 / (3 : ℝ) ^ (n + 1) = (1 / (3 : ℝ) ^ n) / 3 by
      rw [pow_succ']; ring] at hx₁ hx₂
    by_cases h0 : w₁ 0 = w₂ 0
    · have hdisj := ih (w₁ := Fin.tail w₁) (w₂ := Fin.tail w₂)
        fun ht ↦ hw (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun ht j) i)
      cases h1 : w₁ 0 <;> rw [h1] at hx₁ <;> rw [h0.symm.trans h1] at hx₂ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hx₁ hx₂
      · exact hdisj.notMem_of_mem_left (a := 3 * x)
          ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩ ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
      · exact hdisj.notMem_of_mem_left (a := 3 * x - 2)
          ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩ ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
    · cases h1 : w₁ 0 <;> rw [h1] at hx₁
      · rw [Bool.eq_true_of_not_eq_false fun b ↦ h0 (h1.trans b.symm)] at hx₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hx₁ hx₂
        linarith [hx₁.2, hx₂.1, cantorBranchLeft_add_le_one (Fin.tail w₁),
          cantorBranchLeft_nonneg (Fin.tail w₂)]
      · rw [Bool.eq_false_iff.mpr fun b ↦ h0 (h1.trans b.symm)] at hx₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hx₁ hx₂
        linarith [hx₁.1, hx₂.2, cantorBranchLeft_add_le_one (Fin.tail w₂),
          cantorBranchLeft_nonneg (Fin.tail w₁)]

private theorem gap_Icc_subset_branch_Icc (n : ℕ) (w : Fin n → Bool) :
    Set.Icc (cantorGapMidpoint n w - cantorGapRadius n)
      (cantorGapMidpoint n w + cantorGapRadius n) ⊆
      Set.Icc (cantorBranchLeft n w) (cantorBranchLeft n w + 1 / (3 : ℝ) ^ n) := by
  obtain ⟨hl, hr⟩ := cantorGapInterval_endpoints n w
  have h2 : 2 / (3 : ℝ) ^ (n + 1) = 2 * (1 / (3 : ℝ) ^ (n + 1)) := by ring
  set d : ℝ := 1 / (3 : ℝ) ^ (n + 1); have hd : 0 < d := by positivity
  intro x hx; rw [hl, hr, h2] at hx; rw [one_div_three_pow]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Every closed gap interval `[m_{n, w} - r_n, m_{n, w} + r_n]` lies strictly inside `(0, 1)`. -/
theorem closure_cantorGapInterval_subset_Ioo (n : ℕ) (w : Fin n → Bool) :
    Set.Icc (cantorGapMidpoint n w - cantorGapRadius n)
      (cantorGapMidpoint n w + cantorGapRadius n) ⊆ Set.Ioo 0 1 := by
  obtain ⟨hl, hr⟩ := cantorGapInterval_endpoints n w; intro x hx; rw [hl, hr] at hx
  have h2 : 2 / (3 : ℝ) ^ (n + 1) = 2 * (1 / (3 : ℝ) ^ (n + 1)) := by ring
  set d : ℝ := 1 / (3 : ℝ) ^ (n + 1); have hd : 0 < d := by positivity
  have h1 := cantorBranchLeft_add_le_one w; rw [h2] at hx; rw [one_div_three_pow] at h1
  exact ⟨by linarith [hx.1, cantorBranchLeft_nonneg w], by linarith [hx.2]⟩

/-- Every middle-third midpoint lies in `(0, 1)`. -/
theorem cantorGapMidpoint_mem_Ioo (n : ℕ) (w : Fin n → Bool) :
    cantorGapMidpoint n w ∈ Set.Ioo (0 : ℝ) 1 :=
  closure_cantorGapInterval_subset_Ioo n w
    ⟨sub_le_self _ (cantorGapRadius_pos n).le, le_add_of_nonneg_right (cantorGapRadius_pos n).le⟩

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  Set.mem_iInter.mpr fun n ↦ Nat.recOn n (by simp [preCantorSet_zero])
    fun _ ih ↦ Or.inr ⟨1, ih, by norm_num⟩

/-- Both endpoints of every branch subinterval of `preCantorSet n` belong to `cantorSet`. -/
theorem cantorBranchLeft_mem_cantorSet (n : ℕ) (w : Fin n → Bool) :
    cantorBranchLeft n w ∈ cantorSet ∧ cantorBranchLeft n w + 1 / (3 : ℝ) ^ n ∈ cantorSet := by
  induction n with
  | zero => simp [zero_mem_cantorSet, one_mem_cantorSet]
  | succ n ih =>
    obtain ⟨hl, hr⟩ := ih (Fin.tail w); rw [cantorBranchLeft_succ]
    cases hw : w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨?_, ?_⟩ <;> rw [cantorSet_eq_union_halves]
    · exact Or.inl ⟨_, hl, rfl⟩
    · exact Or.inl ⟨_, hr, by rw [pow_succ']; ring⟩
    · exact Or.inr ⟨_, hl, rfl⟩
    · exact Or.inr ⟨_, hr, by rw [pow_succ']; ring⟩

/-- The left endpoint of `cantorGapInterval n w` belongs to `cantorSet`. -/
theorem cantorGapInterval_left_mem_cantorSet (n : ℕ) (w : Fin n → Bool) :
    cantorGapMidpoint n w - cantorGapRadius n ∈ cantorSet := by
  have hs := cantorBranchLeft_snoc w false
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hs
  rw [(cantorGapInterval_endpoints n w).1, ← hs]
  exact (cantorBranchLeft_mem_cantorSet (n + 1) (Fin.snoc w false)).2

/-- The right endpoint of `cantorGapInterval n w` belongs to `cantorSet`. -/
theorem cantorGapInterval_right_mem_cantorSet (n : ℕ) (w : Fin n → Bool) :
    cantorGapMidpoint n w + cantorGapRadius n ∈ cantorSet := by
  have hs := cantorBranchLeft_snoc w true; simp only [↓reduceIte] at hs
  rw [(cantorGapInterval_endpoints n w).2, ← hs]
  exact (cantorBranchLeft_mem_cantorSet (n + 1) (Fin.snoc w true)).1

private theorem preCantorSet_diff_succ (n : ℕ) :
    preCantorSet n \ preCantorSet (n + 1) = ⋃ w : Fin n → Bool, cantorGapInterval n w := by
  rw [preCantorSet_eq_iUnion_Icc n, preCantorSet_eq_iUnion_Icc (n + 1)]
  have h2 : 2 / (3 : ℝ) ^ (n + 1) = 2 * (1 / (3 : ℝ) ^ (n + 1)) := by ring
  set d : ℝ := 1 / (3 : ℝ) ^ (n + 1); have hd : 0 < d := by positivity
  ext x; simp only [Set.mem_sdiff, Set.mem_iUnion]; constructor
  · rintro ⟨⟨w, hxw⟩, hnot⟩; refine ⟨w, ?_⟩
    rw [cantorGapInterval_def]; obtain ⟨hl, hr⟩ := cantorGapInterval_endpoints n w; rw [hl, hr]
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
    · have hs := cantorBranchLeft_snoc w false
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hs
      exact hnot ⟨Fin.snoc w false, by rw [hs]; exact ⟨hxw.1, not_lt.mp hle⟩⟩
    · have hs := cantorBranchLeft_snoc w true; simp only [↓reduceIte] at hs
      rw [one_div_three_pow] at hxw
      exact hnot ⟨Fin.snoc w true, by rw [hs, h2]; exact ⟨by linarith, by linarith [hxw.2]⟩⟩
  · rintro ⟨w, hxw⟩; have hmem_n := gap_Icc_subset_branch_Icc n w (Set.Ioo_subset_Icc_self hxw)
    rw [cantorGapInterval_def] at hxw; obtain ⟨hl, hr⟩ := cantorGapInterval_endpoints n w
    rw [hl, hr, h2] at hxw; refine ⟨⟨w, hmem_n⟩, fun ⟨u, hxu⟩ ↦ ?_⟩
    have hinit : cantorBranchLeft (n + 1) u = cantorBranchLeft n (Fin.init u) +
        if u (Fin.last n) then 2 / (3 : ℝ) ^ (n + 1) else 0 := by
      conv_lhs => rw [← Fin.snoc_init_self u]; exact cantorBranchLeft_snoc _ _
    have hxu_p : x ∈ Set.Icc (cantorBranchLeft n (Fin.init u))
        (cantorBranchLeft n (Fin.init u) + 1 / (3 : ℝ) ^ n) := by
      rw [hinit] at hxu; rw [one_div_three_pow]; cases hlast : u (Fin.last n) <;> rw [hlast] at hxu
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hxu
        exact ⟨hxu.1, by linarith [hxu.2]⟩
      · simp only [↓reduceIte, h2] at hxu; exact ⟨by linarith [hxu.1], by linarith [hxu.2]⟩
    have huw : Fin.init u = w := by_contra fun hne ↦
      (cantorBranch_Icc_disjoint hne).notMem_of_mem_left hxu_p hmem_n
    rw [hinit, huw] at hxu; cases hlast : u (Fin.last n) <;> rw [hlast] at hxu
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hxu; linarith [hxw.1, hxu.2]
    · simp only [↓reduceIte, h2] at hxu; linarith [hxw.2, hxu.1]

/-- Every middle-third gap interval is disjoint from `cantorSet`. -/
theorem cantorGapInterval_subset_compl_cantorSet (n : ℕ) (w : Fin n → Bool) :
    cantorGapInterval n w ⊆ cantorSetᶜ := fun x hx hmem ↦
  (preCantorSet_diff_succ n ▸ Set.mem_iUnion.mpr ⟨w, hx⟩ :
    x ∈ preCantorSet n \ preCantorSet (n + 1)).2 (Set.mem_iInter.mp hmem (n + 1))

/-- No gap midpoint belongs to `cantorSet`. -/
theorem cantorGapMidpoint_notMem_cantorSet (n : ℕ) (w : Fin n → Bool) :
    cantorGapMidpoint n w ∉ cantorSet :=
  cantorGapInterval_subset_compl_cantorSet n w
    ⟨sub_lt_self _ (cantorGapRadius_pos n), lt_add_of_pos_right _ (cantorGapRadius_pos n)⟩

/-- Pairwise disjointness of all middle-third open intervals across all levels and branches. -/
theorem pairwise_disjoint_cantorGapInterval :
    Pairwise fun p q : Σ n : ℕ, Fin n → Bool ↦
      Disjoint (cantorGapInterval p.1 p.2) (cantorGapInterval q.1 q.2) := by
  have hlt_disj : ∀ {n₁ n₂ : ℕ} {w₁ : Fin n₁ → Bool} {w₂ : Fin n₂ → Bool},
      n₁ < n₂ → Disjoint (cantorGapInterval n₁ w₁) (cantorGapInterval n₂ w₂) := by
    intro n₁ n₂ w₁ w₂ hlt; rw [Set.disjoint_iff]; intro x ⟨hx₁, hx₂⟩
    exact (preCantorSet_diff_succ n₁ ▸ Set.mem_iUnion.mpr ⟨w₁, hx₁⟩).2
      (preCantorSet_antitone (Nat.succ_le_of_lt hlt)
        (preCantorSet_diff_succ n₂ ▸ Set.mem_iUnion.mpr ⟨w₂, hx₂⟩).1)
  rintro ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ hne; rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact hlt_disj hlt
  · exact (cantorBranch_Icc_disjoint (fun h ↦ hne (Sigma.ext rfl (heq_of_eq h)))).mono
      (fun _ hx ↦ gap_Icc_subset_branch_Icc n₁ w₁ (Set.Ioo_subset_Icc_self hx))
      (fun _ hx ↦ gap_Icc_subset_branch_Icc n₁ w₂ (Set.Ioo_subset_Icc_self hx))
  · exact (hlt_disj hgt).symm

/-- Distinct gap intervals have `cantorGapInterval p.1 p.2` disjoint from the closure of `q`. -/
theorem disjoint_cantorGapInterval_Icc {p q : Σ n : ℕ, Fin n → Bool} (hne : p ≠ q) :
    Disjoint (cantorGapInterval p.1 p.2)
      (Set.Icc (cantorGapMidpoint q.1 q.2 - cantorGapRadius q.1)
        (cantorGapMidpoint q.1 q.2 + cantorGapRadius q.1)) := by
  have hlt : cantorGapMidpoint q.1 q.2 - cantorGapRadius q.1 <
      cantorGapMidpoint q.1 q.2 + cantorGapRadius q.1 := by linarith [cantorGapRadius_pos q.1]
  rw [← closure_Ioo hlt.ne]
  exact (pairwise_disjoint_cantorGapInterval hne).closure_right isOpen_Ioo

/-- Exact complement decomposition `[0, 1] \ cantorSet = ⋃ (n : ℕ) (w : Fin n → Bool), I_{n, w}`. -/
theorem Icc_sub_cantorSet_eq_iUnion_cantorGapInterval :
    Set.Icc 0 1 \ cantorSet = ⋃ (n : ℕ) (w : Fin n → Bool), cantorGapInterval n w := by
  classical
  ext x; simp only [Set.mem_sdiff, Set.mem_iUnion]; constructor
  · rintro ⟨hx0, hxnot⟩; rw [cantorSet, Set.mem_iInter, not_forall] at hxnot
    have hm_spec : x ∉ preCantorSet (Nat.find hxnot) := Nat.find_spec hxnot
    have hm_pos : 0 < Nat.find hxnot := by_contra fun hm0 ↦
      hm_spec (Nat.eq_zero_of_not_pos hm0 ▸ by simpa [preCantorSet_zero] using hx0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hxn : x ∈ preCantorSet n := by_contra fun hnot ↦ Nat.find_min hxnot (by omega) hnot
    have hmn : Nat.find hxnot = n + 1 := hn
    exact ⟨n, Set.mem_iUnion.mp (preCantorSet_diff_succ n ▸ ⟨hxn, hmn ▸ hm_spec⟩)⟩
  · rintro ⟨n, w, hx⟩
    exact ⟨Set.Ioo_subset_Icc_self (closure_cantorGapInterval_subset_Ioo n w
      (Set.Ioo_subset_Icc_self hx)), cantorGapInterval_subset_compl_cantorSet n w hx⟩

/-- Accumulation of middle-third gap midpoints on `cantorSet`. -/
theorem exists_cantorGapInterval_subset_Ioo_of_mem_cantorSet {p : ℝ} (hp : p ∈ cantorSet)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (w : Fin n → Bool),
      0 < |p - cantorGapMidpoint n w| ∧ |p - cantorGapMidpoint n w| < ε ∧
      Set.Icc (cantorGapMidpoint n w - cantorGapRadius n)
        (cantorGapMidpoint n w + cantorGapRadius n) ⊆ Set.Ioo (p - ε) (p + ε) := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)).eventually (gt_mem_nhds hε)).exists
  have hpow_lt : 1 / (3 : ℝ) ^ n < ε := by simpa [one_div_pow] using hn
  obtain ⟨w, hpw⟩ := Set.mem_iUnion.mp (preCantorSet_eq_iUnion_Icc n ▸ Set.mem_iInter.mp hp n)
  have hsub := (gap_Icc_subset_branch_Icc n w).trans fun x hx ↦ (show x ∈ Set.Ioo (p - ε) (p + ε)
    from ⟨by linarith [hpw.1, hpw.2, hx.1, hx.2], by linarith [hpw.1, hpw.2, hx.1, hx.2]⟩)
  have hr := (cantorGapRadius_pos n).le
  have hmid := hsub ⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩
  exact ⟨n, w, abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ cantorGapMidpoint_notMem_cantorSet n w
      (heq ▸ hp)), abs_lt.mpr ⟨by linarith [hmid.1, hmid.2], by linarith [hmid.1, hmid.2]⟩, hsub⟩

/-! ### 3. Smooth positive `1`-periodic Cantor-complement bump function -/

private def unitExpBumpDerivSup (j : ℕ) : ℝ :=
  sSup ((fun y : ℝ ↦ |iteratedDeriv j unitExpBump y|) '' Set.Icc (-1) 1)

private theorem bddAbove_unitExpBumpDeriv_image (j : ℕ) :
    BddAbove ((fun y : ℝ ↦ |iteratedDeriv j unitExpBump y|) '' Set.Icc (-1) 1) :=
  (isCompact_Icc.image
    (continuous_abs.comp (contDiff_unitExpBump.continuous_iteratedDeriv j (by simp)))).bddAbove

private theorem unitExpBumpDerivSup_nonneg (j : ℕ) : 0 ≤ unitExpBumpDerivSup j :=
  (abs_nonneg _).trans
    (le_csSup (bddAbove_unitExpBumpDeriv_image j) ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)

private theorem abs_iteratedDeriv_unitExpBump_le (j : ℕ) (y : ℝ) :
    |iteratedDeriv j unitExpBump y| ≤ unitExpBumpDerivSup j := by
  by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
  · exact le_csSup (bddAbove_unitExpBumpDeriv_image j) ⟨y, hy, rfl⟩
  · have hgt : 1 < |y| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h1 | h2 <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    have hev : unitExpBump =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
      fun _ hz ↦ unitExpBump_eq_zero_iff.mpr hz.le
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_zero, abs_zero]
    exact unitExpBumpDerivSup_nonneg j

private def cantorLevelBound (n : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (n + 1), unitExpBumpDerivSup j

/-- Positive decaying weight attached to the `2 ^ n` middle-third bumps at level `n`. -/
def cantorGapWeight (n : ℕ) : ℝ :=
  (4 ^ (n + 1) * 2 ^ n * (cantorGapRadius n)⁻¹ ^ n * cantorLevelBound n)⁻¹

/-- `cantorGapWeight n` is strictly positive for all `n`. -/
theorem cantorGapWeight_pos (n : ℕ) : 0 < cantorGapWeight n := by
  have h1 : (1 : ℝ) ≤ cantorLevelBound n :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ unitExpBumpDerivSup_nonneg j)
  have h2 := cantorGapRadius_pos n; rw [cantorGapWeight]; positivity

@[simp] theorem cantorGapWeight_ne_zero (n : ℕ) : cantorGapWeight n ≠ 0 :=
  (cantorGapWeight_pos n).ne'

private def cantorGapBump (n : ℕ) (w : Fin n → Bool) (x : ℝ) : ℝ :=
  unitExpBump ((x - cantorGapMidpoint n w) / cantorGapRadius n)

private def cantorLevelTerm (n : ℕ) (x : ℝ) : ℝ :=
  cantorGapWeight n * ∑ w : Fin n → Bool, cantorGapBump n w x

/-- Smooth defect function supported in `[0, 1]`, vanishing on `(-∞, 0] ∪ cantorSet ∪ [1, ∞)` and
strictly positive on every middle-third gap `cantorGapInterval n w`. -/
@[expose] def cantorUnitDefect (x : ℝ) : ℝ :=
  ∑' n : ℕ, cantorGapWeight n *
    ∑ w : Fin n → Bool, unitExpBump ((x - cantorGapMidpoint n w) / cantorGapRadius n)

lemma cantorUnitDefect_def (x : ℝ) :
    cantorUnitDefect x = ∑' n : ℕ, cantorGapWeight n *
      ∑ w : Fin n → Bool, unitExpBump ((x - cantorGapMidpoint n w) / cantorGapRadius n) := rfl

private theorem contDiff_cantorGapBump {m : ℕ∞} (n : ℕ) (w : Fin n → Bool) :
    ContDiff ℝ m (cantorGapBump n w) :=
  (contDiff_unitExpBump.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    ((contDiff_id.sub contDiff_const).div_const _)

private theorem abs_iteratedDeriv_cantorGapBump_le (j n : ℕ) (w : Fin n → Bool) (x : ℝ) :
    |iteratedDeriv j (cantorGapBump n w) x| ≤
      (cantorGapRadius n)⁻¹ ^ j * unitExpBumpDerivSup j := by
  let g : ℝ → ℝ := fun z ↦ unitExpBump ((cantorGapRadius n)⁻¹ * z)
  have hrewrite : cantorGapBump n w = fun y : ℝ ↦ g (y - cantorGapMidpoint n w) :=
    funext fun y ↦ by simp [cantorGapBump, g, div_eq_inv_mul]
  have hmul : iteratedDeriv j g (x - cantorGapMidpoint n w) = (cantorGapRadius n)⁻¹ ^ j *
      iteratedDeriv j unitExpBump ((cantorGapRadius n)⁻¹ * (x - cantorGapMidpoint n w)) :=
    congrFun (iteratedDeriv_comp_const_mul (contDiff_unitExpBump.of_le (by simp))
      (cantorGapRadius n)⁻¹) (x - cantorGapMidpoint n w)
  rw [hrewrite, congrFun (iteratedDeriv_comp_sub_const j g (cantorGapMidpoint n w)) x, hmul,
    abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (cantorGapRadius_pos n))]
  exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_unitExpBump_le j _)
    (pow_nonneg (inv_pos.mpr (cantorGapRadius_pos n)).le _)

private theorem norm_iteratedFDeriv_cantorLevelTerm_le_mul (j n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (cantorLevelTerm n) x‖ ≤
      cantorGapWeight n * (2 ^ n * ((cantorGapRadius n)⁻¹ ^ j * unitExpBumpDerivSup j)) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; unfold cantorLevelTerm
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum fun w _ ↦ (contDiff_cantorGapBump (m := j) n w).contDiffAt,
    abs_mul, abs_of_pos (cantorGapWeight_pos n)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun w _ ↦ abs_iteratedDeriv_cantorGapBump_le j n w x).trans (by simp)))
    (cantorGapWeight_pos n).le

private theorem norm_iteratedFDeriv_cantorLevelTerm_le {j n : ℕ} (hjn : j ≤ n) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (cantorLevelTerm n) x‖ ≤ (1 / 4 : ℝ) ^ (n + 1) := by
  have h1le : 1 ≤ (cantorGapRadius n)⁻¹ := by
    rw [cantorGapRadius_def, one_div, inv_inv]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n + 1)]
  have hbnd : unitExpBumpDerivSup j ≤ cantorLevelBound n :=
    (Finset.single_le_sum (fun i _ ↦ unitExpBumpDerivSup_nonneg i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))).trans (le_add_of_nonneg_left zero_le_one)
  have hprod : 2 ^ n * ((cantorGapRadius n)⁻¹ ^ j * unitExpBumpDerivSup j) ≤
      2 ^ n * (cantorGapRadius n)⁻¹ ^ n * cantorLevelBound n :=
    (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ h1le hjn) hbnd
      (unitExpBumpDerivSup_nonneg j) (pow_nonneg (inv_pos.mpr (cantorGapRadius_pos n)).le _))
      (by positivity)).trans_eq (by ring)
  refine ((norm_iteratedFDeriv_cantorLevelTerm_le_mul j n x).trans
    (mul_le_mul_of_nonneg_left hprod (cantorGapWeight_pos n).le)).trans_eq ?_
  rw [cantorGapWeight]; set A : ℝ := 2 ^ n * (cantorGapRadius n)⁻¹ ^ n * cantorLevelBound n
  have h1 : (1 : ℝ) ≤ cantorLevelBound n :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ unitExpBumpDerivSup_nonneg j)
  have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity)
    (pow_ne_zero n (inv_ne_zero (cantorGapRadius_pos n).ne'))) (zero_lt_one.trans_le h1).ne'
  rw [show 4 ^ (n + 1) * 2 ^ n * (cantorGapRadius n)⁻¹ ^ n * cantorLevelBound n =
      4 ^ (n + 1) * A by ring, mul_inv, inv_mul_cancel_right₀ hA, inv_eq_one_div, one_div_pow]

private def cantorDerivDom (j n : ℕ) : ℝ :=
  if n < j then cantorGapWeight n *
    (2 ^ n * ((cantorGapRadius n)⁻¹ ^ j * unitExpBumpDerivSup j))
  else (1 / 4 : ℝ) ^ (n + 1)

private theorem norm_iteratedFDeriv_cantorLevelTerm_le_dom (j n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (cantorLevelTerm n) x‖ ≤ cantorDerivDom j n := by
  by_cases hlt : n < j
  · simp only [cantorDerivDom, hlt, ↓reduceIte]
    exact norm_iteratedFDeriv_cantorLevelTerm_le_mul j n x
  · simp only [cantorDerivDom, hlt, ↓reduceIte]
    exact norm_iteratedFDeriv_cantorLevelTerm_le (not_lt.mp hlt) x

private theorem summable_quarter_pow_succ : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective

private theorem summable_cantorDerivDom (j : ℕ) : Summable (cantorDerivDom j) := by
  refine summable_quarter_pow_succ.congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  exact (Set.finite_lt_nat j).subset fun n hn ↦ by_contra fun hge ↦
    hn (by simp only [Set.mem_ofPred_eq] at hge; simp [cantorDerivDom, hge])

/-- `cantorUnitDefect` is smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_cantorUnitDefect : ContDiff ℝ (⊤ : ℕ∞) cantorUnitDefect :=
  contDiff_tsum (fun n ↦ contDiff_const.mul (ContDiff.sum fun w _ ↦ contDiff_cantorGapBump n w))
    (fun k _ ↦ summable_cantorDerivDom k)
    fun k n x _ ↦ norm_iteratedFDeriv_cantorLevelTerm_le_dom k n x

private theorem cantorGapBump_mem_Ioo_iff {n : ℕ} {w : Fin n → Bool} {x : ℝ} :
    |(x - cantorGapMidpoint n w) / cantorGapRadius n| < 1 ↔ x ∈ cantorGapInterval n w := by
  have hr := cantorGapRadius_pos n
  rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_sub_lt_iff, cantorGapInterval_def, Set.mem_Ioo]
  exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩

private theorem cantorUnitDefect_eq_zero_of_forall_notMem {x : ℝ}
    (h : ∀ (n : ℕ) (w : Fin n → Bool), x ∉ cantorGapInterval n w) : cantorUnitDefect x = 0 :=
  (tsum_congr fun n ↦ by
    change cantorLevelTerm n x = 0
    simp [cantorLevelTerm, Finset.sum_eq_zero fun w _ ↦ unitExpBump_eq_zero_iff.mpr
      (le_of_not_gt (mt cantorGapBump_mem_Ioo_iff.mp (h n w))), cantorGapBump]).trans tsum_zero

/-- `cantorUnitDefect` vanishes on `(-∞, 0]`. -/
theorem cantorUnitDefect_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : cantorUnitDefect x = 0 :=
  cantorUnitDefect_eq_zero_of_forall_notMem fun n w hmem ↦
    by linarith [(closure_cantorGapInterval_subset_Ioo n w (Set.Ioo_subset_Icc_self hmem)).1]

/-- `cantorUnitDefect` vanishes on `[1, ∞)`. -/
theorem cantorUnitDefect_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : cantorUnitDefect x = 0 :=
  cantorUnitDefect_eq_zero_of_forall_notMem fun n w hmem ↦
    by linarith [(closure_cantorGapInterval_subset_Ioo n w (Set.Ioo_subset_Icc_self hmem)).2]

@[simp] theorem cantorUnitDefect_eq_zero_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    cantorUnitDefect x = 0 :=
  cantorUnitDefect_eq_zero_of_forall_notMem fun n w hmem ↦
    cantorGapInterval_subset_compl_cantorSet n w hmem hx

/-- `cantorUnitDefect` is nonnegative everywhere. -/
theorem cantorUnitDefect_nonneg (x : ℝ) : 0 ≤ cantorUnitDefect x :=
  tsum_nonneg fun n ↦ mul_nonneg (cantorGapWeight_pos n).le
    (Finset.sum_nonneg fun _ _ ↦ unitExpBump_nonneg _)

/-- `cantorUnitDefect` is bounded above by `1 / 3`. -/
theorem cantorUnitDefect_le_one_third (x : ℝ) : cantorUnitDefect x ≤ 1 / 3 := by
  have hsum : Summable (fun n : ℕ ↦ cantorLevelTerm n x) :=
    Summable.of_norm_bounded summable_quarter_pow_succ fun n ↦ by
      simpa [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_cantorLevelTerm_le (Nat.zero_le n) x
  have hle : ∀ n : ℕ, cantorLevelTerm n x ≤ (1 / 4 : ℝ) ^ (n + 1) := fun n ↦ by
    have h := norm_iteratedFDeriv_cantorLevelTerm_le (Nat.zero_le n) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h; exact (le_abs_self _).trans h
  refine (Summable.tsum_le_tsum hle hsum summable_quarter_pow_succ).trans ?_
  rw [show (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n from
    funext fun n ↦ pow_succ' _ _, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- On each middle-third open interval `cantorGapInterval n w`, `cantorUnitDefect` equals
`y ↦ cantorGapWeight n * unitExpBump ((y - cantorGapMidpoint n w) / cantorGapRadius n)`. -/
theorem eqOn_cantorUnitDefect_cantorGapInterval (n : ℕ) (w : Fin n → Bool) :
    Set.EqOn cantorUnitDefect
      (fun y : ℝ ↦ cantorGapWeight n *
        unitExpBump ((y - cantorGapMidpoint n w) / cantorGapRadius n))
      (cantorGapInterval n w) := by
  have hzero : ∀ {m : ℕ} {w' : Fin m → Bool} {y : ℝ}, y ∉ cantorGapInterval m w' →
      cantorGapBump m w' y = 0 := fun hnot ↦
    unitExpBump_eq_zero_iff.mpr (le_of_not_gt (mt cantorGapBump_mem_Ioo_iff.mp hnot))
  intro y hy; change ∑' k : ℕ, cantorLevelTerm k y = _; rw [tsum_eq_single n]
  · unfold cantorLevelTerm; congr 1; rw [Finset.sum_eq_single w]
    · rfl
    · exact fun w' _ hw' ↦ hzero fun hy' ↦
        (@pairwise_disjoint_cantorGapInterval ⟨n, w⟩ ⟨n, w'⟩
          (fun h ↦ hw' (eq_of_heq (Sigma.mk.inj h).2).symm)).notMem_of_mem_left hy hy'
    · exact fun hw ↦ (hw (Finset.mem_univ w)).elim
  · exact fun m hm ↦ by
      unfold cantorLevelTerm
      rw [Finset.sum_eq_zero fun w' _ ↦ hzero fun hy' ↦
        (@pairwise_disjoint_cantorGapInterval ⟨n, w⟩ ⟨m, w'⟩
          (fun h ↦ hm (Sigma.mk.inj h).1.symm)).notMem_of_mem_left hy hy', mul_zero]

private lemma deriv_cantorGapBump (n : ℕ) (w : Fin n → Bool) (y : ℝ) :
    deriv (cantorGapBump n w) y = (cantorGapRadius n)⁻¹ *
      deriv unitExpBump ((y - cantorGapMidpoint n w) / cantorGapRadius n) := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (z - cantorGapMidpoint n w) / cantorGapRadius n)
      ((cantorGapRadius n)⁻¹) y := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id y).sub_const (cantorGapMidpoint n w)).div_const (cantorGapRadius n)
  have hc := ((contDiff_unitExpBump.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable
    one_ne_zero _).hasDerivAt.comp y h1
  change deriv (unitExpBump ∘ fun z ↦ (z - cantorGapMidpoint n w) / cantorGapRadius n) y = _
  rw [hc.deriv, mul_comm]

/-- `deriv cantorUnitDefect` vanishes at every point of `cantorSet`. -/
theorem deriv_cantorUnitDefect_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    deriv cantorUnitDefect x = 0 := by
  have hs0 : Summable (fun n : ℕ ↦ cantorLevelTerm n 0) :=
    Summable.of_norm_bounded summable_quarter_pow_succ fun n ↦ by
      simpa [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_cantorLevelTerm_le (Nat.zero_le n) 0
  have hdiff : ∀ n : ℕ, Differentiable ℝ (cantorLevelTerm n) := fun n ↦
    (contDiff_const.mul (ContDiff.sum fun w _ ↦
      contDiff_cantorGapBump (m := (1 : ℕ∞)) n w)).differentiable one_ne_zero
  have htsum := deriv_tsum_apply (summable_cantorDerivDom 1) hdiff
    (fun n y ↦ by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one,
      Real.norm_eq_abs] using norm_iteratedFDeriv_cantorLevelTerm_le_dom 1 n y) hs0 x
  change deriv (fun y ↦ ∑' n : ℕ, cantorLevelTerm n y) x = 0; rw [htsum]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  change deriv (cantorLevelTerm n) x = 0; unfold cantorLevelTerm
  rw [← iteratedDeriv_one, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum fun w _ ↦ (contDiff_cantorGapBump (m := 1) n w).contDiffAt]
  simp only [iteratedDeriv_one]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  rw [deriv_cantorGapBump, deriv_unitExpBump_of_one_le_abs
    (le_of_not_gt (mt cantorGapBump_mem_Ioo_iff.mp
      (fun hmem ↦ cantorGapInterval_subset_compl_cantorSet n w hmem hx))), mul_zero]

/-- Periodization of `cantorUnitDefect` along `ℤ`. -/
@[expose] def cantorPeriodicDefect (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 1), cantorUnitDefect (x - m)

/-- The smooth positive `1`-periodic Cantor-complement bump function `f(x) = 1 - h(x)`. -/
@[expose] def cantorPeriodicBump (x : ℝ) : ℝ := 1 - cantorPeriodicDefect x

lemma cantorPeriodicDefect_def (x : ℝ) : cantorPeriodicDefect x =
    ∑ m ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 1), cantorUnitDefect (x - m) := rfl

lemma cantorPeriodicBump_def (x : ℝ) : cantorPeriodicBump x = 1 - cantorPeriodicDefect x := rfl

private theorem cantorUnitDefect_sub_int_eq_zero_of_ne_floor {x : ℝ} {m : ℤ} (hm : m ≠ ⌊x⌋) :
    cantorUnitDefect (x - m) = 0 := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    exact cantorUnitDefect_eq_zero_of_one_le (by linarith [Int.floor_le x])
  · have hge : (⌊x⌋ : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    exact cantorUnitDefect_eq_zero_of_nonpos (by linarith [Int.lt_floor_add_one x])

@[simp] theorem cantorPeriodicDefect_eq_fract (x : ℝ) :
    cantorPeriodicDefect x = cantorUnitDefect (x - ⌊x⌋) :=
  Finset.sum_eq_single ⌊x⌋ (fun _ _ hm ↦ cantorUnitDefect_sub_int_eq_zero_of_ne_floor hm)
    fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim

@[simp] theorem cantorPeriodicBump_eq_fract (x : ℝ) :
    cantorPeriodicBump x = 1 - cantorUnitDefect (x - ⌊x⌋) := by
  rw [cantorPeriodicBump_def, cantorPeriodicDefect_eq_fract]

private theorem cantorPeriodicDefect_eq_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cantorPeriodicDefect x = cantorUnitDefect x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp [cantorUnitDefect_eq_zero_of_nonpos, cantorUnitDefect_eq_zero_of_one_le]
  · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hx.1, by norm_num; exact hlt⟩
    simp [hfl]

/-- `cantorPeriodicDefect` is smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_cantorPeriodicDefect : ContDiff ℝ (⊤ : ℕ∞) cantorPeriodicDefect := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  have hev : cantorPeriodicDefect =ᶠ[𝓝 x₀]
      fun x : ℝ ↦ ∑ m ∈ Finset.Icc (⌊x₀⌋ - 2) (⌊x₀⌋ + 2), cantorUnitDefect (x - m) := by
    filter_upwards [Ioo_mem_nhds (by linarith : x₀ - 1 / 2 < x₀)
        (by linarith : x₀ < x₀ + 1 / 2)] with x hx
    have h1 := Int.lt_floor_add_one x₀; have h2 := Int.floor_le x₀
    have hlo : ⌊x₀⌋ - 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; linarith [hx.1])
    have hhi : ⌊x⌋ ≤ ⌊x₀⌋ + 1 :=
      Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [hx.2]))
    exact (cantorPeriodicDefect_eq_fract x).trans (Finset.sum_eq_single ⌊x⌋
      (fun _ _ hm ↦ cantorUnitDefect_sub_int_eq_zero_of_ne_floor hm)
      fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim).symm
  exact (ContDiff.sum fun k _ ↦ contDiff_cantorUnitDefect.comp
    (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev

/-- `cantorPeriodicBump` is smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_cantorPeriodicBump : ContDiff ℝ (⊤ : ℕ∞) cantorPeriodicBump :=
  contDiff_const.sub contDiff_cantorPeriodicDefect

/-- `cantorPeriodicDefect` is `1`-periodic. -/
theorem periodic_cantorPeriodicDefect : Function.Periodic cantorPeriodicDefect 1 := fun x ↦ by
  rw [cantorPeriodicDefect_eq_fract, cantorPeriodicDefect_eq_fract, Int.floor_add_one]
  push_cast; ring_nf

/-- `cantorPeriodicBump` is `1`-periodic. -/
theorem periodic_cantorPeriodicBump : Function.Periodic cantorPeriodicBump 1 := fun x ↦ by
  rw [cantorPeriodicBump_def, cantorPeriodicBump_def, periodic_cantorPeriodicDefect x]

/-- Periodicity of the derivative of `cantorPeriodicDefect` via fractional parts. -/
theorem deriv_cantorPeriodicDefect_eq_fract (x : ℝ) :
    deriv cantorPeriodicDefect x = deriv cantorUnitDefect (x - ⌊x⌋) := by
  have hper : (fun y : ℝ ↦ cantorPeriodicDefect (y + ⌊x⌋)) = cantorPeriodicDefect :=
    funext fun y ↦ by simpa only [mul_one] using periodic_cantorPeriodicDefect.int_mul ⌊x⌋ y
  have hshift : deriv cantorPeriodicDefect (x - ⌊x⌋) = deriv cantorPeriodicDefect x := by
    simpa only [deriv_comp_add_const, sub_add_cancel] using
      (congrArg (fun g ↦ deriv g (x - ⌊x⌋)) hper).symm
  rw [← hshift]
  rcases eq_or_lt_of_le (sub_nonneg.mpr (Int.floor_le x)) with h0 | hpos
  · rw [← h0]
    have hc := ((contDiff_cantorPeriodicDefect.of_le
      (by norm_num : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuous_deriv (by norm_num)).continuousAt (x := 0)
    have hcu := ((contDiff_cantorUnitDefect.of_le
      (by norm_num : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuous_deriv (by norm_num)).continuousAt (x := 0)
    refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) hc.continuousWithinAt
      (hcu.continuousWithinAt.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
    exact ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2)
      fun _ hw ↦ cantorPeriodicDefect_eq_on_Icc (Set.Ioo_subset_Icc_self hw)).deriv_eq).symm
  · exact (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds hpos (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)))
      fun _ hw ↦ cantorPeriodicDefect_eq_on_Icc (Set.Ioo_subset_Icc_self hw)).deriv_eq

/-- Periodicity of the derivative of `cantorPeriodicBump` via fractional parts. -/
theorem deriv_cantorPeriodicBump_eq_fract (x : ℝ) :
    deriv cantorPeriodicBump x = -deriv cantorUnitDefect (x - ⌊x⌋) := by
  change deriv (fun y ↦ 1 - cantorPeriodicDefect y) x = _
  rw [deriv_const_sub, deriv_cantorPeriodicDefect_eq_fract]

/-- `cantorPeriodicBump` is strictly positive everywhere on `ℝ`. -/
theorem cantorPeriodicBump_pos (x : ℝ) : 0 < cantorPeriodicBump x := by
  rw [cantorPeriodicBump_eq_fract]; linarith [cantorUnitDefect_le_one_third (x - ⌊x⌋)]

theorem cantorPeriodicBump_eq_one_iff {x : ℝ} :
    cantorPeriodicBump x = 1 ↔ x - ⌊x⌋ ∈ cantorSet := by
  rw [cantorPeriodicBump_eq_fract]
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_,
    fun h ↦ by rw [cantorUnitDefect_eq_zero_of_mem_cantorSet h, sub_zero]⟩
  have hmem : x - ⌊x⌋ ∈ Set.Icc 0 1 \ cantorSet :=
    ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hnot⟩
  rw [Icc_sub_cantorSet_eq_iUnion_cantorGapInterval] at hmem
  obtain ⟨n, w, hgap⟩ := Set.mem_iUnion₂.mp hmem
  have h0 : cantorUnitDefect (x - ⌊x⌋) = 0 := by linarith
  rw [eqOn_cantorUnitDefect_cantorGapInterval n w hgap] at h0
  exact (mul_pos (cantorGapWeight_pos n)
    (unitExpBump_pos_iff.mpr (cantorGapBump_mem_Ioo_iff.mpr hgap))).ne' h0

private theorem eqOn_cantorPeriodicBump_shift_cantorGapInterval (m : ℤ) (n : ℕ)
    (w : Fin n → Bool) :
    Set.EqOn cantorPeriodicBump
      (fun y : ℝ ↦ 1 - cantorGapWeight n *
        unitExpBump ((y - (cantorGapMidpoint n w + m)) / cantorGapRadius n))
      (Set.Ioo (cantorGapMidpoint n w + m - cantorGapRadius n)
        (cantorGapMidpoint n w + m + cantorGapRadius n)) := fun y hy ↦ by
  have hy_sub : y - m ∈ cantorGapInterval n w := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hy_Ioo := closure_cantorGapInterval_subset_Ioo n w (Set.Ioo_subset_Icc_self hy_sub)
  have hfl : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩
  rw [cantorPeriodicBump_eq_fract, hfl, eqOn_cantorUnitDefect_cantorGapInterval n w hy_sub]
  dsimp only; congr 3; ring

private theorem deriv_cantorUnitDefect_on_gap {n : ℕ} {w : Fin n → Bool} {y : ℝ}
    (hy : y ∈ cantorGapInterval n w) :
    deriv cantorUnitDefect y = cantorGapWeight n * (cantorGapRadius n)⁻¹ *
      deriv unitExpBump ((y - cantorGapMidpoint n w) / cantorGapRadius n) := by
  have hev : cantorUnitDefect =ᶠ[𝓝 y] fun z : ℝ ↦ cantorGapWeight n * cantorGapBump n w z :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨cantorGapInterval n w, isOpen_Ioo.mem_nhds hy, eqOn_cantorUnitDefect_cantorGapInterval n w⟩
  rw [hev.deriv_eq, deriv_const_mul _ ((contDiff_cantorGapBump (m := 1) n w).differentiable
    one_ne_zero _), deriv_cantorGapBump, mul_assoc]

/-- Exact characterization of critical points of `cantorPeriodicBump`. -/
theorem deriv_cantorPeriodicBump_eq_zero_iff {x : ℝ} :
    deriv cantorPeriodicBump x = 0 ↔
      x - ⌊x⌋ ∈ cantorSet ∨ ∃ (n : ℕ) (w : Fin n → Bool), x - ⌊x⌋ = cantorGapMidpoint n w := by
  rw [deriv_cantorPeriodicBump_eq_fract, neg_eq_zero]
  by_cases hmem : x - ⌊x⌋ ∈ cantorSet
  · exact ⟨fun _ ↦ Or.inl hmem, fun _ ↦ deriv_cantorUnitDefect_of_mem_cantorSet hmem⟩
  · have hdiff : x - ⌊x⌋ ∈ Set.Icc 0 1 \ cantorSet :=
      ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hmem⟩
    rw [Icc_sub_cantorSet_eq_iUnion_cantorGapInterval] at hdiff
    obtain ⟨n, w, hgap⟩ := Set.mem_iUnion₂.mp hdiff
    rw [deriv_cantorUnitDefect_on_gap hgap, mul_eq_zero, or_iff_right
      (mul_ne_zero (cantorGapWeight_pos n).ne' (inv_ne_zero (cantorGapRadius_pos n).ne')),
      deriv_unitExpBump_eq_zero_iff, or_iff_right (not_le.mpr (cantorGapBump_mem_Ioo_iff.mpr hgap)),
      div_eq_zero_iff, or_iff_left (cantorGapRadius_pos n).ne', sub_eq_zero]
    refine ⟨fun heq ↦ Or.inr ⟨n, w, heq⟩, ?_⟩; rintro (hc | ⟨n', w', heq⟩)
    · exact (hmem hc).elim
    · by_cases hpair : (⟨n, w⟩ : Σ k, Fin k → Bool) = ⟨n', w'⟩
      · obtain ⟨rfl, hw⟩ := Sigma.mk.inj hpair; cases eq_of_heq hw; exact heq
      · exact ((@pairwise_disjoint_cantorGapInterval ⟨n, w⟩ ⟨n', w'⟩ hpair).notMem_of_mem_left hgap
          (heq ▸ ⟨sub_lt_self _ (cantorGapRadius_pos n'),
            lt_add_of_pos_right _ (cantorGapRadius_pos n')⟩)).elim

/-- Every translated middle-third midpoint is a strict local minimum of `cantorPeriodicBump`. -/
theorem isStrictLocalMin_cantorPeriodicBump_midpoint (m : ℤ) (n : ℕ) (w : Fin n → Bool) :
    IsStrictLocalMin cantorPeriodicBump (cantorGapMidpoint n w + m) := by
  rw [isStrictLocalMin_iff]; set p := cantorGapMidpoint n w + (m : ℝ)
  have hp_mem : p ∈ Set.Ioo (p - cantorGapRadius n) (p + cantorGapRadius n) :=
    ⟨sub_lt_self _ (cantorGapRadius_pos n), lt_add_of_pos_right _ (cantorGapRadius_pos n)⟩
  filter_upwards [isOpen_Ioo.mem_nhds hp_mem] with y hy hne
  have heq := eqOn_cantorPeriodicBump_shift_cantorGapInterval m n w
  rw [heq hp_mem, heq hy]; dsimp only; rw [show (p - p) / cantorGapRadius n = 0 by simp]
  linarith [mul_lt_mul_of_pos_left (unitExpBump_lt_zero_of_ne
    (div_ne_zero (sub_ne_zero.mpr hne) (cantorGapRadius_pos n).ne')) (cantorGapWeight_pos n)]

/-- Every `p : ℝ` with `p - ⌊p⌋ ∈ cantorSet` is a non-isolated critical point of
`cantorPeriodicBump`. -/
theorem mem_closure_crit_diff_singleton_of_fract_mem_cantorSet {p : ℝ}
    (hp : p - ⌊p⌋ ∈ cantorSet) :
    p ∈ closure ({x : ℝ | deriv cantorPeriodicBump x = 0} \ {p}) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨n, w, hpos, hlt, _⟩ :=
    exists_cantorGapInterval_subset_Ioo_of_mem_cantorSet hp (lt_min hε zero_lt_one)
  set q : ℝ := cantorGapMidpoint n w + ⌊p⌋; have hmid := cantorGapMidpoint_mem_Ioo n w
  have hfl : ⌊q⌋ = ⌊p⌋ := Int.floor_eq_iff.mpr ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
  refine ⟨q, ⟨deriv_cantorPeriodicBump_eq_zero_iff.mpr (Or.inr ⟨n, w, by simp [q, hfl]⟩),
    fun hqp ↦ ?_⟩, ?_⟩
  · have hqp' : cantorGapMidpoint n w + (⌊p⌋ : ℝ) = p := hqp
    rw [show p - ⌊p⌋ - cantorGapMidpoint n w = 0 by linarith, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [Real.dist_eq, show p - q = p - ⌊p⌋ - cantorGapMidpoint n w by ring]
    exact hlt.trans_le (min_le_left _ _)

/-- Exact characterization of non-isolated critical points of `cantorPeriodicBump`. -/
theorem nonIsolatedCrit_cantorPeriodicBump_iff {p : ℝ} :
    (deriv cantorPeriodicBump p = 0 ∧
      p ∈ closure ({x : ℝ | deriv cantorPeriodicBump x = 0} \ {p})) ↔
      p - ⌊p⌋ ∈ cantorSet := by
  refine ⟨fun ⟨hcrit, hcl⟩ ↦ ?_, fun hp ↦ ⟨deriv_cantorPeriodicBump_eq_zero_iff.mpr (Or.inl hp),
    mem_closure_crit_diff_singleton_of_fract_mem_cantorSet hp⟩⟩
  rcases deriv_cantorPeriodicBump_eq_zero_iff.mp hcrit with hc | ⟨n, w, hmid⟩
  · exact hc
  · exfalso
    obtain ⟨y, ⟨hy_I, hy_crit, hy_ne⟩⟩ := mem_closure_iff.mp hcl
      (Set.Ioo (p - cantorGapRadius n) (p + cantorGapRadius n)) isOpen_Ioo
      ⟨sub_lt_self _ (cantorGapRadius_pos n), lt_add_of_pos_right _ (cantorGapRadius_pos n)⟩
    have hy_sub : y - ⌊p⌋ ∈ cantorGapInterval n w := ⟨by linarith [hy_I.1], by linarith [hy_I.2]⟩
    have hy_Ioo := closure_cantorGapInterval_subset_Ioo n w (Set.Ioo_subset_Icc_self hy_sub)
    have hfl : ⌊y⌋ = ⌊p⌋ := Int.floor_eq_iff.mpr ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩
    have hy_d0 : deriv cantorUnitDefect (y - ⌊p⌋) = 0 := by
      have h1 : deriv cantorPeriodicBump y = 0 := hy_crit
      rwa [deriv_cantorPeriodicBump_eq_fract, hfl, neg_eq_zero] at h1
    rw [deriv_cantorUnitDefect_on_gap hy_sub, mul_eq_zero, or_iff_right
      (mul_ne_zero (cantorGapWeight_pos n).ne' (inv_ne_zero (cantorGapRadius_pos n).ne')),
      deriv_unitExpBump_eq_zero_iff] at hy_d0
    rcases hy_d0 with hge | h0
    · exact not_le.mpr (cantorGapBump_mem_Ioo_iff.mpr hy_sub) hge
    · rw [div_eq_zero_iff, or_iff_left (cantorGapRadius_pos n).ne', sub_eq_zero] at h0
      exact Set.mem_singleton_iff.not.mp hy_ne (by linarith)

private theorem cantorPeriodicBump_eq_one_of_mem_cantorSet_Ioo {u : ℝ} (hu : u ∈ cantorSet)
    (hu1 : u < 1) (m : ℤ) : cantorPeriodicBump (u + m) = 1 := by
  have hper := periodic_cantorPeriodicBump.int_mul m u
  rw [show u + m * 1 = u + m by ring] at hper; rw [hper, cantorPeriodicBump_eq_one_iff]
  have hfl : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by norm_num; exact (cantorSet_subset_unitInterval hu).1, by norm_num; exact hu1⟩
  simpa [hfl] using hu

/-- Exact characterization of strict local minima of `cantorPeriodicBump`. -/
theorem isStrictLocalMin_cantorPeriodicBump_iff {p : ℝ} :
    IsStrictLocalMin cantorPeriodicBump p ↔
      ∃ (n : ℕ) (w : Fin n → Bool), p - ⌊p⌋ = cantorGapMidpoint n w := by
  refine ⟨fun hmin ↦ ?_, fun ⟨n, w, hmid⟩ ↦
    (show p = cantorGapMidpoint n w + ⌊p⌋ by linarith) ▸
      isStrictLocalMin_cantorPeriodicBump_midpoint ⌊p⌋ n w⟩
  rcases deriv_cantorPeriodicBump_eq_zero_iff.mp hmin.isLocalMin.deriv_eq_zero with hc | hmid
  · exfalso; obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (isStrictLocalMin_iff.mp hmin)
    obtain ⟨n, w, _, _, hsub⟩ := exists_cantorGapInterval_subset_Ioo_of_mem_cantorSet hc hr
    set uL := cantorGapMidpoint n w - cantorGapRadius n
    set uR := cantorGapMidpoint n w + cantorGapRadius n; have hrad := cantorGapRadius_pos n
    obtain ⟨u, hu_mem, hu1, hu_Ioo, hu_ne⟩ :
        ∃ u ∈ cantorSet, u < 1 ∧ u ∈ Set.Ioo (p - ⌊p⌋ - r) (p - ⌊p⌋ + r) ∧ u + ⌊p⌋ ≠ p := by
      by_cases hL : uL + ⌊p⌋ = p
      · exact ⟨uR, cantorGapInterval_right_mem_cantorSet n w,
          (closure_cantorGapInterval_subset_Ioo n w ⟨by linarith, le_rfl⟩).2,
          hsub ⟨by linarith, le_rfl⟩, fun _ ↦ by linarith⟩
      · exact ⟨uL, cantorGapInterval_left_mem_cantorSet n w,
          (closure_cantorGapInterval_subset_Ioo n w ⟨le_rfl, by linarith⟩).2,
          hsub ⟨le_rfl, by linarith⟩, hL⟩
    have hlt := hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu_Ioo.1],
      by linarith [hu_Ioo.2]⟩) hu_ne
    rw [cantorPeriodicBump_eq_one_iff.mpr hc,
      cantorPeriodicBump_eq_one_of_mem_cantorSet_Ioo hu_mem hu1 ⌊p⌋] at hlt
    exact lt_irrefl 1 hlt
  · exact hmid

/-- Every critical point `p` of `cantorPeriodicBump` is either a non-isolated critical point or a
strict local minimum. -/
theorem cantorPeriodicBump_crit_classification {p : ℝ} (hp : deriv cantorPeriodicBump p = 0) :
    p ∈ closure ({x : ℝ | deriv cantorPeriodicBump x = 0} \ {p}) ∨
      IsStrictLocalMin cantorPeriodicBump p :=
  (deriv_cantorPeriodicBump_eq_zero_iff.mp hp).imp
    mem_closure_crit_diff_singleton_of_fract_mem_cantorSet
    isStrictLocalMin_cantorPeriodicBump_iff.mpr

private theorem not_monotoneOn_and_not_antitoneOn_of_interior_dip {a b xL xM xR : ℝ}
    (haL : a ≤ xL) (hLM : xL < xM) (hMR : xM < xR) (hRb : xR ≤ b)
    (hfL : cantorPeriodicBump xM < cantorPeriodicBump xL)
    (hfR : cantorPeriodicBump xM < cantorPeriodicBump xR) :
    ¬ MonotoneOn cantorPeriodicBump (Set.Icc a b) ∧
      ¬ AntitoneOn cantorPeriodicBump (Set.Icc a b) :=
  ⟨fun hm ↦ not_le_of_gt hfL (hm ⟨haL, by linarith⟩ ⟨by linarith, by linarith⟩ hLM.le),
   fun ha ↦ not_le_of_gt hfR (ha ⟨by linarith, by linarith⟩ ⟨by linarith, hRb⟩ hMR.le)⟩

private theorem not_monotoneOn_and_not_antitoneOn_of_gap_subset {a b : ℝ} {m : ℤ} {n : ℕ}
    {w : Fin n → Bool}
    (hsub : Set.Icc (cantorGapMidpoint n w + m - cantorGapRadius n)
      (cantorGapMidpoint n w + m + cantorGapRadius n) ⊆ Set.Icc a b) :
    ¬ MonotoneOn cantorPeriodicBump (Set.Icc a b) ∧
      ¬ AntitoneOn cantorPeriodicBump (Set.Icc a b) := by
  set xL := cantorGapMidpoint n w + (m : ℝ) - cantorGapRadius n
  set xM := cantorGapMidpoint n w + (m : ℝ)
  set xR := cantorGapMidpoint n w + (m : ℝ) + cantorGapRadius n; have hr := cantorGapRadius_pos n
  have hfL : cantorPeriodicBump xL = 1 := by
    rw [show xL = (cantorGapMidpoint n w - cantorGapRadius n) + m by ring]
    exact cantorPeriodicBump_eq_one_of_mem_cantorSet_Ioo (cantorGapInterval_left_mem_cantorSet n w)
      (closure_cantorGapInterval_subset_Ioo n w ⟨le_rfl, by linarith⟩).2 m
  have hfR : cantorPeriodicBump xR = 1 := by
    rw [show xR = (cantorGapMidpoint n w + cantorGapRadius n) + m by ring]
    exact cantorPeriodicBump_eq_one_of_mem_cantorSet_Ioo (cantorGapInterval_right_mem_cantorSet n w)
      (closure_cantorGapInterval_subset_Ioo n w ⟨by linarith, le_rfl⟩).2 m
  have hfM : cantorPeriodicBump xM < 1 := by
    rw [eqOn_cantorPeriodicBump_shift_cantorGapInterval m n w ⟨by linarith, by linarith⟩]
    dsimp only; rw [sub_self, zero_div, unitExpBump_zero]
    linarith [mul_pos (cantorGapWeight_pos n) (Real.exp_pos (-1))]
  exact not_monotoneOn_and_not_antitoneOn_of_interior_dip (hsub ⟨le_rfl, by linarith⟩).1
    (by linarith) (by linarith) (hsub ⟨by linarith, le_rfl⟩).2 (hfL ▸ hfM) (hfR ▸ hfM)

/-- When `(p - ε, p)` contains a critical point, `cantorPeriodicBump` is neither `MonotoneOn`
nor `AntitoneOn` on `[p - ε, p]`. -/
theorem cantorPeriodicBump_not_monotoneOn_of_exists_crit_in_Ioo_left {p ε : ℝ}
    (hex : ∃ q ∈ Set.Ioo (p - ε) p, deriv cantorPeriodicBump q = 0) :
    ¬ MonotoneOn cantorPeriodicBump (Set.Icc (p - ε) p) ∧
      ¬ AntitoneOn cantorPeriodicBump (Set.Icc (p - ε) p) := by
  obtain ⟨q, hq_Ioo, hq_crit⟩ := hex
  rcases deriv_cantorPeriodicBump_eq_zero_iff.mp hq_crit with hqC | ⟨n, w, hq_mid⟩
  · set δ := min (q - (p - ε)) (p - q)
    have hδ : 0 < δ := lt_min (by linarith [hq_Ioo.1]) (by linarith [hq_Ioo.2])
    obtain ⟨n, w, _, _, hsub⟩ := exists_cantorGapInterval_subset_Ioo_of_mem_cantorSet hqC hδ
    refine not_monotoneOn_and_not_antitoneOn_of_gap_subset (m := ⌊q⌋) (n := n) (w := w)
      fun x hx ↦ ?_
    have hx_Ioo : x - ⌊q⌋ ∈ Set.Ioo (q - ⌊q⌋ - δ) (q - ⌊q⌋ + δ) :=
      hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨by linarith [hx_Ioo.1, min_le_left (q - (p - ε)) (p - q)],
      by linarith [hx_Ioo.2, min_le_right (q - (p - ε)) (p - q)]⟩
  · obtain ⟨t, ht, hmin⟩ := Metric.eventually_nhds_iff.mp
      (isStrictLocalMin_iff.mp (isStrictLocalMin_cantorPeriodicBump_iff.mpr ⟨n, w, hq_mid⟩))
    set r := min (t / 2) (min (q - (p - ε)) (p - q))
    have hr : 0 < r :=
      lt_min (half_pos ht) (lt_min (by linarith [hq_Ioo.1]) (by linarith [hq_Ioo.2]))
    have hrt : r < t := (min_le_left _ _).trans_lt (half_lt_self ht)
    have hrL : r ≤ q - (p - ε) := (min_le_right _ _).trans (min_le_left _ _)
    have hrR : r ≤ p - q := (min_le_right _ _).trans (min_le_right _ _)
    exact not_monotoneOn_and_not_antitoneOn_of_interior_dip (xL := q - r) (xM := q) (xR := q + r)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (hmin (by rw [Real.dist_eq, show q - r - q = -r by ring, abs_neg, abs_of_pos hr]; exact hrt)
        (by linarith))
      (hmin (by rw [Real.dist_eq, show q + r - q = r by ring, abs_of_pos hr]; exact hrt)
        (by linarith))

/-- When `(p, p + ε)` contains a critical point, `cantorPeriodicBump` is neither `MonotoneOn`
nor `AntitoneOn` on `[p, p + ε]`. -/
theorem cantorPeriodicBump_not_monotoneOn_of_exists_crit_in_Ioo_right {p ε : ℝ}
    (hex : ∃ q ∈ Set.Ioo p (p + ε), deriv cantorPeriodicBump q = 0) :
    ¬ MonotoneOn cantorPeriodicBump (Set.Icc p (p + ε)) ∧
      ¬ AntitoneOn cantorPeriodicBump (Set.Icc p (p + ε)) := by
  obtain ⟨q, hq_Ioo, hq_crit⟩ := hex
  simpa only [add_sub_cancel_right] using
    cantorPeriodicBump_not_monotoneOn_of_exists_crit_in_Ioo_left
      (p := p + ε) (ε := ε) ⟨q, ⟨by linarith [hq_Ioo.1], hq_Ioo.2⟩, hq_crit⟩

/-- For every non-isolated critical point `p` of `cantorPeriodicBump` and every `ε > 0`,
`cantorPeriodicBump` fails to be weakly monotone on at least one of `[p - ε, p]` or `[p, p + ε]`. -/
theorem cantorPeriodicBump_not_monotoneOn_side {p : ℝ}
    (hcrit : deriv cantorPeriodicBump p = 0)
    (hcl : p ∈ closure ({x : ℝ | deriv cantorPeriodicBump x = 0} \ {p}))
    {ε : ℝ} (hε : 0 < ε) :
    (¬ MonotoneOn cantorPeriodicBump (Set.Icc (p - ε) p) ∧
      ¬ AntitoneOn cantorPeriodicBump (Set.Icc (p - ε) p)) ∨
    (¬ MonotoneOn cantorPeriodicBump (Set.Icc p (p + ε)) ∧
      ¬ AntitoneOn cantorPeriodicBump (Set.Icc p (p + ε))) := by
  have hpC : p - ⌊p⌋ ∈ cantorSet := nonIsolatedCrit_cantorPeriodicBump_iff.mp ⟨hcrit, hcl⟩
  obtain ⟨n, w, _, _, hsub⟩ := exists_cantorGapInterval_subset_Ioo_of_mem_cantorSet hpC hε
  have hp_notMem : p - ⌊p⌋ ∉ cantorGapInterval n w :=
    fun h ↦ cantorGapInterval_subset_compl_cantorSet n w h hpC
  rw [cantorGapInterval_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp_notMem
  rcases hp_notMem with hle | hge
  · refine Or.inr (not_monotoneOn_and_not_antitoneOn_of_gap_subset (m := ⌊p⌋) (n := n) (w := w)
      fun x hx ↦ ?_)
    have hx_Ioo : x - ⌊p⌋ ∈ Set.Ioo (p - ⌊p⌋ - ε) (p - ⌊p⌋ + ε) :=
      hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨by linarith [hx.1], by linarith [hx_Ioo.2]⟩
  · refine Or.inl (not_monotoneOn_and_not_antitoneOn_of_gap_subset (m := ⌊p⌋) (n := n) (w := w)
      fun x hx ↦ ?_)
    have hx_Ioo : x - ⌊p⌋ ∈ Set.Ioo (p - ⌊p⌋ - ε) (p - ⌊p⌋ + ε) :=
      hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨by linarith [hx_Ioo.1], by linarith [hx.2]⟩

/-! ### 4. Descent to `AddCircle (1 : ℝ)` and Cantor homeomorphism -/

private local instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Smooth positive bump function on `AddCircle (1 : ℝ)` descended from `cantorPeriodicBump`. -/
@[expose] def cantorCircleBump : AddCircle (1 : ℝ) → ℝ := periodic_cantorPeriodicBump.lift

lemma cantorCircleBump_def : cantorCircleBump = periodic_cantorPeriodicBump.lift := rfl

@[simp] theorem cantorCircleBump_coe (t : ℝ) :
    cantorCircleBump (t : AddCircle (1 : ℝ)) = cantorPeriodicBump t :=
  periodic_cantorPeriodicBump.lift_coe t

/-- `cantorCircleBump` is smooth (`C^∞`) on `AddCircle (1 : ℝ)`. -/
theorem contMDiff_cantorCircleBump : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ cantorCircleBump := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl, show cantorCircleBump ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) =
      cantorPeriodicBump from funext cantorCircleBump_coe]
  exact contDiff_cantorPeriodicBump.contMDiff

/-- `cantorCircleBump` is strictly positive everywhere on `AddCircle (1 : ℝ)`. -/
theorem cantorCircleBump_pos (θ : AddCircle (1 : ℝ)) : 0 < cantorCircleBump θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ; simpa using cantorPeriodicBump_pos t

@[simp] theorem mfderiv_cantorCircleBump_coe_eq_zero_iff {t : ℝ} :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump (t : AddCircle (1 : ℝ)) = 0 ↔
      deriv cantorPeriodicBump t = 0 := by
  rw [← AddCircle.mfderiv_comp_coe, show cantorCircleBump ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) =
    cantorPeriodicBump from funext cantorCircleBump_coe, mfderiv_eq_fderiv]
  change (fderiv ℝ cantorPeriodicBump t : ℝ →L[ℝ] ℝ) = 0 ↔ deriv cantorPeriodicBump t = 0
  exact ⟨fun h ↦ by simpa [fderiv_apply_one_eq_deriv] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h,
    fun h ↦ by ext; simpa [fderiv_apply_one_eq_deriv] using h⟩

/-- Characterization of critical points of `cantorCircleBump` on `AddCircle (1 : ℝ)`. -/
theorem mfderiv_cantorCircleBump_eq_zero_iff {θ : AddCircle (1 : ℝ)} :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump θ = 0 ↔
      ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = θ ∧ deriv cantorPeriodicBump t = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht, hd⟩ ↦ ht ▸ mfderiv_cantorCircleBump_coe_eq_zero_iff.mpr hd⟩
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨t₀, rfl, mfderiv_cantorCircleBump_coe_eq_zero_iff.mp h⟩

/-- Characterization of vanishing Riemannian gradient of `cantorCircleBump` on
`WithMetric (TauCeti.Manifold.flatAddCircleMetric 1)`. -/
theorem mgradient_cantorCircleBump_eq_zero_iff
    {q : WithMetric (TauCeti.Manifold.flatAddCircleMetric 1)} :
    TauCeti.Manifold.mgradient 𝓘(ℝ)
        (fun z : WithMetric (TauCeti.Manifold.flatAddCircleMetric 1) ↦
          cantorCircleBump z.ofWithMetric) q = 0 ↔
      mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump q.ofWithMetric = 0 := by
  let g₁ := TauCeti.Manifold.flatAddCircleMetric 1
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective q.ofWithMetric
  rw [show q = WithMetric.toWithMetric g₁ (t : AddCircle (1 : ℝ)) by
    rw [← WithMetric.toWithMetric_ofWithMetric (g := g₁) q, ht]]
  set u : WithMetric g₁ → ℝ := fun z ↦ cantorCircleBump z.ofWithMetric
  have hu : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) u (WithMetric.toWithMetric g₁ (t : AddCircle (1 : ℝ))) :=
    (contMDiff_cantorCircleBump.comp
      WithMetric.contMDiff_ofWithMetric).contMDiffAt.mdifferentiableAt (by simp)
  have hcast := TauCeti.Manifold.mgradient_flatAddCircleMetric 1 hu
  rw [show (fun s : ℝ ↦ u (WithMetric.toWithMetric g₁ (s : AddCircle (1 : ℝ)))) =
      cantorPeriodicBump from funext fun s ↦ by simp [u]] at hcast
  rw [WithMetric.ofWithMetric_toWithMetric, mfderiv_cantorCircleBump_coe_eq_zero_iff, ← hcast]
  exact (ContinuousLinearEquiv.map_eq_zero_iff _).symm

/-- The non-isolated critical locus of `cantorCircleBump` on `AddCircle (1 : ℝ)`. -/
@[expose] def cantorCircleNonIsolatedCrit : Set (AddCircle (1 : ℝ)) :=
  {θ | mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump θ = 0 ∧
    θ ∈ closure ({ζ | mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump ζ = 0} \ {θ})}

lemma cantorCircleNonIsolatedCrit_def : cantorCircleNonIsolatedCrit =
    {θ | mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump θ = 0 ∧
      θ ∈ closure ({ζ | mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump ζ = 0} \ {θ})} := rfl

@[simp] theorem mem_cantorCircleNonIsolatedCrit_iff {θ : AddCircle (1 : ℝ)} :
    θ ∈ cantorCircleNonIsolatedCrit ↔ mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump θ = 0 ∧
      θ ∈ closure ({ζ | mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump ζ = 0} \ {θ}) := Iff.rfl

private theorem coe_eq_coe_iff_exists_int {x y : ℝ} :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, x = y + k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]; simp only [zsmul_one]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

private theorem fract_mem_cantorSet_of_eq_add_int {x c : ℝ} (hc : c ∈ cantorSet) (k : ℤ)
    (hxc : x = c + k) : x - ⌊x⌋ ∈ cantorSet := by
  rcases eq_or_lt_of_le (cantorSet_subset_unitInterval hc).2 with rfl | hlt
  · have hfl : ⌊x⌋ = 1 + k := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl, hxc]; push_cast; simpa only [sub_self] using zero_mem_cantorSet
  · have hfl : ⌊x⌋ = k :=
      Int.floor_eq_iff.mpr ⟨by linarith [(cantorSet_subset_unitInterval hc).1], by linarith⟩
    rw [hfl, hxc, add_sub_cancel_right]; exact hc

private theorem coe_mem_closure_diff_singleton_iff {S : Set (AddCircle (1 : ℝ))} {t : ℝ} :
    (t : AddCircle (1 : ℝ)) ∈ closure (S \ {(t : AddCircle (1 : ℝ))}) ↔
      t ∈ closure (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S \ {t}) := by
  set π : ℝ → AddCircle (1 : ℝ) := (↑)
  obtain ⟨e, ht_mem, he_eq⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) t
  have he_pi : ∀ x : ℝ, e x = π x := fun x ↦ (congrFun he_eq x).symm
  rw [mem_closure_iff, mem_closure_iff]; constructor
  · intro h U hU htU
    obtain ⟨ζ, ⟨⟨s, ⟨hsU, _⟩, rfl⟩, hζS, hζ_ne⟩⟩ :=
      h _ (e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right)
        ⟨t, ⟨htU, ht_mem⟩, he_pi t⟩
    exact ⟨s, ⟨hsU, by change π s ∈ S; rwa [← he_pi s], fun hst ↦ hζ_ne (by
      rw [Set.mem_singleton_iff] at hst ⊢; rw [he_pi s, hst])⟩⟩
  · intro h W hW htW
    obtain ⟨s, ⟨⟨hs_src, hsW⟩, hsS, hs_ne⟩⟩ := h _
      (e.open_source.inter (hW.preimage (AddCircle.continuous_mk' 1))) ⟨ht_mem, htW⟩
    exact ⟨π s, ⟨hsW, hsS, fun hse ↦ hs_ne (Set.mem_singleton_iff.mpr
      (e.injOn hs_src ht_mem (by rw [he_pi s, he_pi t, Set.mem_singleton_iff.mp hse])))⟩⟩

/-- The non-isolated critical locus of `cantorCircleBump` equals the quotient image of
`cantorSet` in `AddCircle (1 : ℝ)`. -/
theorem cantorCircleNonIsolatedCrit_eq_image_cantorSet :
    cantorCircleNonIsolatedCrit = ((↑) : ℝ → AddCircle (1 : ℝ)) '' cantorSet := by
  ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [mem_cantorCircleNonIsolatedCrit_iff, mfderiv_cantorCircleBump_coe_eq_zero_iff,
    coe_mem_closure_diff_singleton_iff]
  have hpre : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹'
      {ζ | mfderiv 𝓘(ℝ) 𝓘(ℝ) cantorCircleBump ζ = 0} =
      {x : ℝ | deriv cantorPeriodicBump x = 0} := by
    ext x; simp [mfderiv_cantorCircleBump_coe_eq_zero_iff]
  rw [hpre, nonIsolatedCrit_cantorPeriodicBump_iff]
  refine ⟨fun ht ↦ ⟨t - ⌊t⌋, ht, coe_eq_coe_iff_exists_int.mpr ⟨-⌊t⌋, by push_cast; ring⟩⟩,
    fun ⟨c, hc, hct⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists_int.mp hct.symm
  exact fract_mem_cantorSet_of_eq_add_int hc k hk

private theorem isTotallyDisconnected_fract_mem_cantorSet :
    IsTotallyDisconnected {z : ℝ | z - ⌊z⌋ ∈ cantorSet} := by
  rw [isTotallyDisconnected_iff_lt]; intro a _ b _ hab
  set M := min b (⌊a⌋ + 1); have hb_gt : a < M := lt_min hab (Int.lt_floor_add_one a)
  set y := (a + M) / 2; have hy_eq : 2 * y = a + M := by dsimp [y]; ring
  have hy_Ioo : y ∈ Set.Ioo a M := ⟨by linarith, by linarith⟩
  by_cases hyC : y - ⌊y⌋ ∈ cantorSet
  · set δ := min (y - a) (M - y)
    have hδ : 0 < δ := lt_min (by linarith [hy_Ioo.1]) (by linarith [hy_Ioo.2])
    obtain ⟨n, w, _, _, hsub⟩ := exists_cantorGapInterval_subset_Ioo_of_mem_cantorSet hyC hδ
    set m := cantorGapMidpoint n w; have hr := (cantorGapRadius_pos n).le
    have hm_Ioo := hsub ⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩
    have hy_fl : ⌊y⌋ = ⌊a⌋ := Int.floor_eq_iff.mpr
      ⟨(Int.floor_le a).trans hy_Ioo.1.le, hy_Ioo.2.trans_le (min_le_right _ _)⟩
    have hm01 := cantorGapMidpoint_mem_Ioo n w
    have hm_fl : ⌊m + ⌊a⌋⌋ = ⌊a⌋ :=
      Int.floor_eq_iff.mpr ⟨by linarith [hm01.1], by linarith [hm01.2]⟩
    refine ⟨m + ⌊a⌋, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, hm_fl, add_sub_cancel_right]
      exact cantorGapMidpoint_notMem_cantorSet n w
    · rw [hy_fl] at hm_Ioo
      exact ⟨by linarith [hm_Ioo.1, min_le_left (y - a) (M - y)],
        by linarith [hm_Ioo.2, min_le_right (y - a) (M - y), min_le_left b ((⌊a⌋ : ℝ) + 1)]⟩
  · exact ⟨y, hyC, ⟨hy_Ioo.1, hy_Ioo.2.trans_le (min_le_left _ _)⟩⟩

private theorem isTotallyDisconnected_cantorCircleNonIsolatedCrit :
    IsTotallyDisconnected cantorCircleNonIsolatedCrit := by
  let φ : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (AddCircle.equivIco (1 : ℝ) (1 / 2) θ : ℝ)
  have hhalf : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∉ cantorCircleNonIsolatedCrit := by
    rw [cantorCircleNonIsolatedCrit_eq_image_cantorSet]; rintro ⟨c, hc, hce⟩
    obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists_int.mp hce
    have hc_unit := cantorSet_subset_unitInterval hc
    have h1 : -1 < k := by exact_mod_cast (by linarith [hc_unit.1] : (-1 : ℝ) < k)
    have h2 : k < 1 := by exact_mod_cast (by linarith [hc_unit.2] : (k : ℝ) < 1)
    obtain rfl : k = 0 := by omega
    have hc_eq : c = cantorGapMidpoint 0 default := by
      rw [cantorGapMidpoint_def, cantorBranchLeft_zero]; push_cast at hk; norm_num; linarith
    exact cantorGapMidpoint_notMem_cantorSet 0 default (hc_eq ▸ hc)
  have hφ_cont : ContinuousOn φ cantorCircleNonIsolatedCrit := fun θ hθ ↦
    continuous_subtype_val.continuousAt.comp_continuousWithinAt
      (AddCircle.continuousAt_equivIco (1 : ℝ) (1 / 2) (fun h ↦ hhalf (h ▸ hθ))).continuousWithinAt
  have hφ_im : φ '' cantorCircleNonIsolatedCrit ⊆ {z : ℝ | z - ⌊z⌋ ∈ cantorSet} := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [cantorCircleNonIsolatedCrit_eq_image_cantorSet] at hθ; obtain ⟨c, hc, hce⟩ := hθ
    obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists_int.mp (show ((φ θ : ℝ) : AddCircle (1 : ℝ)) = c by
      simpa [φ] using hce.symm)
    exact fract_mem_cantorSet_of_eq_add_int hc k hk
  exact isTotallyDisconnected_of_image hφ_cont
    (Subtype.val_injective.comp (AddCircle.equivIco 1 (1 / 2)).injective)
    (fun t ht ↦ isTotallyDisconnected_fract_mem_cantorSet t (ht.trans hφ_im))

private theorem not_isOpen_singleton_cantorCircleNonIsolatedCrit
    (x : cantorCircleNonIsolatedCrit) : ¬ IsOpen ({x} : Set cantorCircleNonIsolatedCrit) := by
  intro hopen
  have hx_im : (x : AddCircle (1 : ℝ)) ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' cantorSet :=
    cantorCircleNonIsolatedCrit_eq_image_cantorSet ▸ x.2
  obtain ⟨c, hc, hcx⟩ := hx_im
  let πC : cantorSet → cantorCircleNonIsolatedCrit := fun y ↦
    ⟨(y.1 : AddCircle (1 : ℝ)),
      cantorCircleNonIsolatedCrit_eq_image_cantorSet.symm ▸ ⟨y.1, y.2, rfl⟩⟩
  set F : Set cantorSet := πC ⁻¹' {x}
  have hF_open : IsOpen F :=
    hopen.preimage (((AddCircle.continuous_mk' 1).comp continuous_subtype_val).subtype_mk _)
  have hc_mem : (⟨c, hc⟩ : cantorSet) ∈ F := Subtype.ext hcx
  have hF_sub : F ⊆ {(⟨0, zero_mem_cantorSet⟩ : cantorSet), ⟨1, one_mem_cantorSet⟩, ⟨c, hc⟩} := by
    intro y hy
    obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists_int.mp
      ((congrArg Subtype.val (Set.mem_singleton_iff.mp hy)).trans hcx.symm)
    have hy01 := cantorSet_subset_unitInterval y.2; have hc01 := cantorSet_subset_unitInterval hc
    have hk_lo : -1 ≤ k := by exact_mod_cast (by linarith [hy01.1, hc01.2] : (-1 : ℝ) ≤ k)
    have hk_hi : k ≤ 1 := by exact_mod_cast (by linarith [hy01.2, hc01.1] : (k : ℝ) ≤ 1)
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
    · exact Or.inl (Subtype.ext (by push_cast at hk; linarith [hy01.1, hc01.2]))
    · exact Or.inr (Or.inr (Subtype.ext (by push_cast at hk; linarith)))
    · exact Or.inr (Or.inl (Subtype.ext (by push_cast at hk; linarith [hy01.2, hc01.1])))
  have hF_fin : F.Finite := ((Set.finite_singleton _).insert _ |>.insert _).subset hF_sub
  have heq : ({(⟨c, hc⟩ : cantorSet)} : Set cantorSet) = F \ (F \ {⟨c, hc⟩}) := by
    ext z; simp only [Set.mem_singleton_iff, Set.mem_sdiff]
    exact ⟨fun h ↦ ⟨h ▸ hc_mem, fun h2 ↦ h2.2 h⟩, fun h ↦ by_contra fun hne ↦ h.2 ⟨h.1, hne⟩⟩
  exact TopologicalSpace.not_isOpen_singleton_cantorSet ⟨c, hc⟩
    (heq ▸ hF_open.sdiff hF_fin.sdiff.isClosed)

/-- Homeomorphism between the non-isolated critical locus `cantorCircleNonIsolatedCrit` of
`cantorCircleBump` on `AddCircle (1 : ℝ)` and the ternary Cantor set `cantorSet`. -/
def cantorCircleNonIsolatedCritHomeomorphCantorSet :
    cantorCircleNonIsolatedCrit ≃ₜ cantorSet := by
  have hcomp : CompactSpace cantorCircleNonIsolatedCrit := isCompact_iff_compactSpace.mp
    (cantorCircleNonIsolatedCrit_eq_image_cantorSet ▸
      isCompact_cantorSet.image (AddCircle.continuous_mk' 1))
  have htd : TotallyDisconnectedSpace cantorCircleNonIsolatedCrit :=
    totallyDisconnectedSpace_subtype_iff.mpr isTotallyDisconnected_cantorCircleNonIsolatedCrit
  have hne : Nonempty cantorCircleNonIsolatedCrit := ⟨⟨0,
    cantorCircleNonIsolatedCrit_eq_image_cantorSet.symm ▸
      ⟨0, zero_mem_cantorSet, AddCircle.coe_zero 1⟩⟩⟩
  exact Classical.choice (TopologicalSpace.nonempty_homeomorph_cantorSet_of_metrizable_no_isolated
    cantorCircleNonIsolatedCrit not_isOpen_singleton_cantorCircleNonIsolatedCrit)

end PaperLib.Geometry.Riemannian
