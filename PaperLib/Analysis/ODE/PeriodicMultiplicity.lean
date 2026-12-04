module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Periodic Multiplicity Bounds for Scalar Differential Equations

Multiplicity bounds for closed and periodic solutions of scalar ordinary differential equations
`x'(t) = f(t, x(t))` on convex subsets `U ⊆ ℝ` and on `ℝ`, following the Pliss, Sandqvist–Andersen,
and Korman–Ouyang framework:

1. **Predicates & reciprocal quadratic differential**: `ODE.IsClosedScalarODESolOn`,
   `ODE.IsClosedScalarODESol`, `ODE.IsPeriodicScalarODESolOn`, `ODE.IsPeriodicScalarODESol`,
   `ODE.reciprocalQuadDiff`.
2. **Convex-domain local-Lipschitz non-intersection, strict ordering, and periodic uniqueness** via
   compact-range clamping and `PaperLib.Analysis.ODE.NonlinearComparison`.
3. **Strict-convexity / strict-concavity and second-derivative `≤ 2` multiplicity bounds** on any
   convex domain `U ⊆ ℝ` (both closed and periodic solutions).
4. **Reciprocal transformation, third-derivative multiplicity bounds (`≤ 2` on `(0, ∞)`, `≤ 3` on
   `ℝ`), and Pliss's cubic Abel equation corollary**.
5. **Exact saturation witnesses (`encard = 2` on `(0, ∞)`, `encard = 3` on `ℝ`) and sharpness
   counterexample (`f ≡ 0`, `encard = ⊤`)**.

## Main declarations

- `ODE.IsClosedScalarODESolOn`, `ODE.IsClosedScalarODESol`, `ODE.IsPeriodicScalarODESolOn`,
  `ODE.IsPeriodicScalarODESol`, `ODE.reciprocalQuadDiff`.
- `ODE.eqOn_Icc_of_eq_at_of_isClosedScalarODESolOn`,
  `ODE.lt_on_Icc_of_init_lt_of_isClosedScalarODESolOn`,
  `ODE.init_eq_iff_eqOn_Icc_of_isClosedScalarODESolOn`,
  `ODE.eq_of_init_eq_of_isPeriodicScalarODESolOn`, `ODE.encard_isPeriodicScalarODESolOn_le_init`.
- `ODE.encard_init_isClosedScalarODESolOn_le_two_of_strictConvexOn`,
  `ODE.encard_init_isClosedScalarODESolOn_le_two_of_strictConcaveOn`,
  `ODE.encard_isPeriodicScalarODESolOn_le_two_of_strictConvexOn`,
  `ODE.encard_isPeriodicScalarODESolOn_le_two_of_strictConcaveOn`,
  `ODE.encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_pos`,
  `ODE.encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_neg`,
  `ODE.encard_isPeriodicScalarODESolOn_le_two_of_secondDeriv_pos`,
  `ODE.encard_isPeriodicScalarODESolOn_le_two_of_secondDeriv_neg`.
- `ODE.hasDerivAt_reciprocalQuadDiff`, `ODE.reciprocalQuadDiff_pos_of_thirdDeriv_pos`,
  `ODE.reciprocalQuadDiff_neg_of_thirdDeriv_neg`,
  `ODE.encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_pos`,
  `ODE.encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_neg`,
  `ODE.encard_isPeriodicScalarODESolOn_Ioi_le_two_of_thirdDeriv_pos`,
  `ODE.encard_isPeriodicScalarODESolOn_Ioi_le_two_of_thirdDeriv_neg`,
  `ODE.encard_init_isClosedScalarODESol_le_three_of_thirdDeriv_pos`,
  `ODE.encard_init_isClosedScalarODESol_le_three_of_thirdDeriv_neg`,
  `ODE.encard_isPeriodicScalarODESol_le_three_of_thirdDeriv_pos`,
  `ODE.encard_isPeriodicScalarODESol_le_three_of_thirdDeriv_neg`,
  `ODE.encard_isPeriodicScalarODESol_abel_le_three_of_pos`,
  `ODE.encard_isPeriodicScalarODESol_abel_le_three_of_neg`.
- `ODE.encard_isPeriodicScalarODESolOn_Ioi_quad_eq_two`,
  `ODE.encard_isPeriodicScalarODESol_cubic_eq_three`,
  `ODE.encard_isPeriodicScalarODESol_zero_eq_top`.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace ODE

/-! ### Solution Predicates and Reciprocal Quadratic Differential -/

section Predicates

variable {f g : ℝ → ℝ → ℝ} {p : ℝ} {U V : Set ℝ} {x : ℝ → ℝ}

/-- A function `x : ℝ → ℝ` is a *closed scalar ODE solution on `U`* of period `p` for
`x'(t) = f(t, x(t))` if `x` is continuous on `[0, p]`, takes values in `U` on `[0, p]`, satisfies
`HasDerivAt x (f t (x t)) t` on `(0, p)`, and obeys `x p = x 0`. -/
def IsClosedScalarODESolOn (f : ℝ → ℝ → ℝ) (p : ℝ) (U : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 p) ∧ (∀ t ∈ Icc 0 p, x t ∈ U) ∧
    (∀ t ∈ Ioo 0 p, HasDerivAt x (f t (x t)) t) ∧ x p = x 0

theorem isClosedScalarODESolOn_def :
    IsClosedScalarODESolOn f p U x ↔
      ContinuousOn x (Icc 0 p) ∧ (∀ t ∈ Icc 0 p, x t ∈ U) ∧
        (∀ t ∈ Ioo 0 p, HasDerivAt x (f t (x t)) t) ∧ x p = x 0 := Iff.rfl

theorem IsClosedScalarODESolOn.continuousOn (hx : IsClosedScalarODESolOn f p U x) :
    ContinuousOn x (Icc 0 p) := hx.1

theorem IsClosedScalarODESolOn.mem (hx : IsClosedScalarODESolOn f p U x)
    {t : ℝ} (ht : t ∈ Icc 0 p) : x t ∈ U := hx.2.1 t ht

theorem IsClosedScalarODESolOn.hasDerivAt (hx : IsClosedScalarODESolOn f p U x)
    {t : ℝ} (ht : t ∈ Ioo 0 p) : HasDerivAt x (f t (x t)) t := hx.2.2.1 t ht

theorem IsClosedScalarODESolOn.endpoint_eq (hx : IsClosedScalarODESolOn f p U x) :
    x p = x 0 := hx.2.2.2

theorem IsClosedScalarODESolOn.mono (hx : IsClosedScalarODESolOn f p U x) (hUV : U ⊆ V) :
    IsClosedScalarODESolOn f p V x :=
  ⟨hx.continuousOn, fun _ ht ↦ hUV (hx.mem ht), fun _ ht ↦ hx.hasDerivAt ht, hx.endpoint_eq⟩

theorem IsClosedScalarODESolOn.congr_rhs (hx : IsClosedScalarODESolOn f p U x)
    (hfg : ∀ t ∈ Ioo 0 p, ∀ u ∈ U, f t u = g t u) : IsClosedScalarODESolOn g p U x :=
  ⟨hx.continuousOn, fun _ ht ↦ hx.mem ht, fun t ht ↦
    (hx.hasDerivAt ht).congr_deriv (hfg t ht (x t) (hx.mem (Ioo_subset_Icc_self ht))),
    hx.endpoint_eq⟩

/-- A function `x : ℝ → ℝ` is a *closed scalar ODE solution* of period `p` for `x'(t) = f(t, x(t))`
if it is a closed solution on `Set.univ`. -/
def IsClosedScalarODESol (f : ℝ → ℝ → ℝ) (p : ℝ) (x : ℝ → ℝ) : Prop :=
  IsClosedScalarODESolOn f p univ x

theorem isClosedScalarODESol_def :
    IsClosedScalarODESol f p x ↔ IsClosedScalarODESolOn f p univ x := Iff.rfl

@[simp, grind =]
theorem isClosedScalarODESol_iff :
    IsClosedScalarODESol f p x ↔
      ContinuousOn x (Icc 0 p) ∧ (∀ t ∈ Ioo 0 p, HasDerivAt x (f t (x t)) t) ∧ x p = x 0 := by
  simp [isClosedScalarODESol_def, isClosedScalarODESolOn_def]

theorem IsClosedScalarODESol.isClosedScalarODESolOn (hx : IsClosedScalarODESol f p x) :
    IsClosedScalarODESolOn f p univ x := hx

theorem IsClosedScalarODESol.continuousOn (hx : IsClosedScalarODESol f p x) :
    ContinuousOn x (Icc 0 p) := hx.1

theorem IsClosedScalarODESol.hasDerivAt (hx : IsClosedScalarODESol f p x)
    {t : ℝ} (ht : t ∈ Ioo 0 p) : HasDerivAt x (f t (x t)) t := hx.2.2.1 t ht

theorem IsClosedScalarODESol.endpoint_eq (hx : IsClosedScalarODESol f p x) :
    x p = x 0 := hx.2.2.2

/-- A function `x : ℝ → ℝ` is a *periodic scalar ODE solution on `U`* of period `p` for
`x'(t) = f(t, x(t))` if `x` stays in `U`, satisfies `HasDerivAt x (f t (x t)) t` everywhere on `ℝ`,
and is `p`-periodic (`Function.Periodic x p`). -/
def IsPeriodicScalarODESolOn (f : ℝ → ℝ → ℝ) (p : ℝ) (U : Set ℝ) (x : ℝ → ℝ) : Prop :=
  (∀ t, x t ∈ U) ∧ (∀ t, HasDerivAt x (f t (x t)) t) ∧ Function.Periodic x p

theorem isPeriodicScalarODESolOn_def :
    IsPeriodicScalarODESolOn f p U x ↔
      (∀ t, x t ∈ U) ∧ (∀ t, HasDerivAt x (f t (x t)) t) ∧ Function.Periodic x p := Iff.rfl

theorem IsPeriodicScalarODESolOn.mem (hx : IsPeriodicScalarODESolOn f p U x) (t : ℝ) :
    x t ∈ U := hx.1 t

theorem IsPeriodicScalarODESolOn.hasDerivAt (hx : IsPeriodicScalarODESolOn f p U x) (t : ℝ) :
    HasDerivAt x (f t (x t)) t := hx.2.1 t

theorem IsPeriodicScalarODESolOn.periodic (hx : IsPeriodicScalarODESolOn f p U x) :
    Function.Periodic x p := hx.2.2

theorem IsPeriodicScalarODESolOn.continuous (hx : IsPeriodicScalarODESolOn f p U x) :
    Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx.hasDerivAt t).continuousAt

theorem IsPeriodicScalarODESolOn.isClosedScalarODESolOn (hx : IsPeriodicScalarODESolOn f p U x) :
    IsClosedScalarODESolOn f p U x :=
  ⟨hx.continuous.continuousOn, fun t _ ↦ hx.mem t, fun t _ ↦ hx.hasDerivAt t,
    by simpa only [zero_add] using hx.periodic 0⟩

theorem IsPeriodicScalarODESolOn.mono (hx : IsPeriodicScalarODESolOn f p U x) (hUV : U ⊆ V) :
    IsPeriodicScalarODESolOn f p V x := ⟨fun t ↦ hUV (hx.mem t), hx.hasDerivAt, hx.periodic⟩

/-- A function `x : ℝ → ℝ` is a *periodic scalar ODE solution* of period `p` for
`x'(t) = f(t, x(t))` if it is a periodic solution on `Set.univ`. -/
def IsPeriodicScalarODESol (f : ℝ → ℝ → ℝ) (p : ℝ) (x : ℝ → ℝ) : Prop :=
  IsPeriodicScalarODESolOn f p univ x

theorem isPeriodicScalarODESol_def :
    IsPeriodicScalarODESol f p x ↔ IsPeriodicScalarODESolOn f p univ x := Iff.rfl

@[simp, grind =]
theorem isPeriodicScalarODESol_iff :
    IsPeriodicScalarODESol f p x ↔
      (∀ t, HasDerivAt x (f t (x t)) t) ∧ Function.Periodic x p := by
  simp [isPeriodicScalarODESol_def, isPeriodicScalarODESolOn_def]

theorem IsPeriodicScalarODESol.isPeriodicScalarODESolOn (hx : IsPeriodicScalarODESol f p x) :
    IsPeriodicScalarODESolOn f p univ x := hx

theorem IsPeriodicScalarODESol.isClosedScalarODESol (hx : IsPeriodicScalarODESol f p x) :
    IsClosedScalarODESol f p x := hx.isPeriodicScalarODESolOn.isClosedScalarODESolOn

end Predicates

/-- The reciprocal quadratic differential combination
`Q(t, x) = 2 f(t, x) - 2 x f_x(t, x) + x² f_xx(t, x)`, which equals `-g_yy(t, x⁻¹)` for the
reciprocal vector field `g(t, y) = -y² f(t, y⁻¹)` and has spatial derivative `x² f_xxx(t, x)`. -/
def reciprocalQuadDiff (f fx fxx : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  2 * f t x - 2 * x * fx t x + x ^ 2 * fxx t x

theorem reciprocalQuadDiff_def {f fx fxx : ℝ → ℝ → ℝ} {t x : ℝ} :
    reciprocalQuadDiff f fx fxx t x = 2 * f t x - 2 * x * fx t x + x ^ 2 * fxx t x := by rfl

@[simp, grind =]
theorem reciprocalQuadDiff_apply (f fx fxx : ℝ → ℝ → ℝ) (t x : ℝ) :
    reciprocalQuadDiff f fx fxx t x = 2 * f t x - 2 * x * fx t x + x ^ 2 * fxx t x := by rfl

theorem reciprocalQuadDiff_zero (f fx fxx : ℝ → ℝ → ℝ) (t : ℝ) :
    reciprocalQuadDiff f fx fxx t 0 = 2 * f t 0 := by simp

/-! ### Convex-Domain Local-Lipschitz Non-Intersection and Strict Ordering -/

private lemma abs_max_sub_max_le (m a b : ℝ) : |max m a - max m b| ≤ |a - b| := by
  rcases le_total m a with hma | ham <;> rcases le_total m b with hmb | hbm
  · simp [max_eq_right hma, max_eq_right hmb]
  · rw [max_eq_right hma, max_eq_left hbm, abs_of_nonneg (sub_nonneg.mpr hma),
      abs_of_nonneg (sub_nonneg.mpr (hbm.trans hma))]; linarith
  · rw [max_eq_left ham, max_eq_right hmb, abs_of_nonpos (sub_nonpos.mpr hmb),
      abs_of_nonpos (sub_nonpos.mpr (ham.trans hmb))]; linarith
  · simp [max_eq_left ham, max_eq_left hbm]

private lemma abs_clamp_sub_clamp_le (m M u v : ℝ) :
    |max m (min M u) - max m (min M v)| ≤ |u - v| :=
  (abs_max_sub_max_le m _ _).trans <| by
    simpa only [max_neg_neg, neg_sub_neg, abs_sub_comm] using abs_max_sub_max_le (-M) (-u) (-v)

private lemma encard_le_of_not_exists_strictMono {S : Set ℝ} {n : ℕ}
    (h : ¬ ∃ u : Fin (n + 1) → ℝ, StrictMono u ∧ ∀ i, u i ∈ S) : S.encard ≤ n := by
  by_contra hlt
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨u, huS, hu_inj⟩ := (Set.le_encard_iff_exists_fin_injective S (n + 1)).mp hle
  let T : Finset ℝ := Finset.univ.image u
  have hT : T.card = n + 1 := by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
  refine h ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono, fun i ↦ ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hT i)
  exact hj ▸ huS j

private lemma strictConvexOn_of_hasDerivAt_pos {U : Set ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hUc : Convex ℝ U) (hφ' : ∀ y ∈ U, HasDerivAt φ (φ' y) y)
    (hφ'' : ∀ y ∈ U, HasDerivAt φ' (φ'' y) y) (hpos : ∀ y ∈ U, 0 < φ'' y) :
    StrictConvexOn ℝ U φ := by
  refine strictConvexOn_of_deriv2_pos hUc (fun y hy ↦ (hφ' y hy).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  have hd2 : HasDerivAt (deriv φ) (φ'' y) y := (hφ'' y (interior_subset hy)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)
      fun z hz ↦ (hφ' z hz).deriv)
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd2.deriv]
    using hpos y (interior_subset hy)

private lemma strictConcaveOn_of_hasDerivAt_neg {U : Set ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hUc : Convex ℝ U) (hφ' : ∀ y ∈ U, HasDerivAt φ (φ' y) y)
    (hφ'' : ∀ y ∈ U, HasDerivAt φ' (φ'' y) y) (hneg : ∀ y ∈ U, φ'' y < 0) :
    StrictConcaveOn ℝ U φ := by
  have hconc := (strictConvexOn_of_hasDerivAt_pos hUc (fun y hy ↦ (hφ' y hy).fun_neg)
    (fun y hy ↦ (hφ'' y hy).fun_neg) (fun y hy ↦ neg_pos.mpr (hneg y hy))).neg
  rwa [show (-(fun y ↦ -φ y)) = φ from funext fun _ ↦ neg_neg _] at hconc

section ConvexLip

variable {g gy : ℝ → ℝ → ℝ} {p : ℝ} {U : Set ℝ}
variable (hp : 0 < p) (hUc : Convex ℝ U)
variable (hgy_cont : ContinuousOn (fun q : ℝ × ℝ ↦ gy q.1 q.2) (Icc 0 p ×ˢ U))
variable (hgy : ∀ t ∈ Ioo 0 p, ∀ y ∈ U, HasDerivAt (g t) (gy t y) y)
include hp hUc hgy_cont hgy

/-- Compact-range clamping: construct a globally Lipschitz modification `G` of `g` agreeing with
`g` along two closed solutions `y₁, y₂` on `[0, p]`. -/
private lemma exists_clamped_lipschitz_rhs {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsClosedScalarODESolOn g p U y₁) (hy₂ : IsClosedScalarODESolOn g p U y₂) :
    ∃ (K : ℝ) (G : ℝ → ℝ → ℝ), 0 ≤ K ∧
      (∀ t ∈ Ioo 0 p, ∀ u v, |G t u - G t v| ≤ K * |u - v|) ∧
      (∀ t ∈ Icc 0 p, G t (y₁ t) = g t (y₁ t)) ∧
      (∀ t ∈ Icc 0 p, G t (y₂ t) = g t (y₂ t)) := by
  have hne : (Icc (0 : ℝ) p).Nonempty := ⟨0, left_mem_Icc.mpr hp.le⟩
  obtain ⟨t₁min, ht₁min, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne hy₁.continuousOn
  obtain ⟨t₁max, ht₁max, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne hy₁.continuousOn
  obtain ⟨t₂min, ht₂min, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne hy₂.continuousOn
  obtain ⟨t₂max, ht₂max, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne hy₂.continuousOn
  let m : ℝ := min (y₁ t₁min) (y₂ t₂min); let M : ℝ := max (y₁ t₁max) (y₂ t₂max)
  have hy₁_mem : ∀ t ∈ Icc 0 p, y₁ t ∈ Icc m M := fun t ht ↦
    ⟨(min_le_left _ _).trans (hmin₁ ht), (hmax₁ ht).trans (le_max_left _ _)⟩
  have hy₂_mem : ∀ t ∈ Icc 0 p, y₂ t ∈ Icc m M := fun t ht ↦
    ⟨(min_le_right _ _).trans (hmin₂ ht), (hmax₂ ht).trans (le_max_right _ _)⟩
  have hmU : m ∈ U := by
    dsimp only [m]; rcases min_choice (y₁ t₁min) (y₂ t₂min) with h | h <;> rw [h]
    exacts [hy₁.mem ht₁min, hy₂.mem ht₂min]
  have hMU : M ∈ U := by
    dsimp only [M]; rcases max_choice (y₁ t₁max) (y₂ t₂max) with h | h <;> rw [h]
    exacts [hy₁.mem ht₁max, hy₂.mem ht₂max]
  have hmM : m ≤ M :=
    (hy₁_mem 0 (left_mem_Icc.mpr hp.le)).1.trans (hy₁_mem 0 (left_mem_Icc.mpr hp.le)).2
  have hIccU : Icc m M ⊆ U := hUc.ordConnected.out hmU hMU
  obtain ⟨q₀, _, hq₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, m), ⟨left_mem_Icc.mpr hp.le, left_mem_Icc.mpr hmM⟩⟩
    ((continuous_abs.comp_continuousOn hgy_cont).mono (prod_mono Subset.rfl hIccU))
  let K : ℝ := |gy q₀.1 q₀.2|; let clamp : ℝ → ℝ := fun u ↦ max m (min M u)
  let G : ℝ → ℝ → ℝ := fun t u ↦ g t (clamp u)
  have hclamp_mem : ∀ u, clamp u ∈ Icc m M := fun u ↦
    ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Icc m M, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  have hlip_Icc : ∀ t ∈ Ioo 0 p, ∀ a ∈ Icc m M, ∀ b ∈ Icc m M, |g t a - g t b| ≤ K * |a - b| := by
    intro t ht a ha b hb
    have hlt : ∀ x ∈ Icc m M, ∀ y ∈ Icc m M, x < y → |g t y - g t x| ≤ K * (y - x) := by
      intro x hx y hy hxy
      have hsub : Icc x y ⊆ Icc m M := Icc_subset_Icc hx.1 hy.2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (g t) (gy t) hxy
        (fun z hz ↦ (hgy t ht z (hIccU (hsub hz))).continuousAt.continuousWithinAt)
        (fun z hz ↦ hgy t ht z (hIccU (hsub (Ioo_subset_Icc_self hz))))
      have hdiff : g t y - g t x = gy t c * (y - x) := by
        have hpos : y - x ≠ 0 := (sub_pos.mpr hxy).ne'; rw [hslope]; field_simp
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
      exact mul_le_mul_of_nonneg_right
        (hq₀_max (a := (t, c)) ⟨Ioo_subset_Icc_self ht, hsub (Ioo_subset_Icc_self hc)⟩)
        (sub_pos.mpr hxy).le
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [abs_sub_comm (g t a), abs_sub_comm a, abs_of_pos (sub_pos.mpr hab)]
      exact hlt a ha b hb hab
    · simp
    · rw [abs_of_pos (sub_pos.mpr hba)]; exact hlt b hb a ha hba
  refine ⟨K, G, abs_nonneg _, fun t ht u v ↦ ?_,
    fun t ht ↦ by simp [G, hclamp_eq _ (hy₁_mem t ht)],
    fun t ht ↦ by simp [G, hclamp_eq _ (hy₂_mem t ht)]⟩
  exact (hlip_Icc t ht (clamp u) (hclamp_mem u) (clamp v) (hclamp_mem v)).trans
    (mul_le_mul_of_nonneg_left (abs_clamp_sub_clamp_le m M u v) (abs_nonneg _))

/-- **Non-intersection of closed scalar ODE solutions on a convex domain `U ⊆ ℝ`.**
If `g_y` is continuous on `[0, p] × U` and two closed solutions on `U` agree at some `t₀ ∈ [0, p]`,
then they coincide everywhere on `[0, p]`. -/
theorem eqOn_Icc_of_eq_at_of_isClosedScalarODESolOn {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsClosedScalarODESolOn g p U y₁) (hy₂ : IsClosedScalarODESolOn g p U y₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 p) (heq : y₁ t₀ = y₂ t₀) :
    EqOn y₁ y₂ (Icc 0 p) := by
  have hle_side : ∀ {u v : ℝ → ℝ}, IsClosedScalarODESolOn g p U u →
      IsClosedScalarODESolOn g p U v → u t₀ = v t₀ → ∀ t ∈ Icc 0 p, u t ≤ v t := by
    intro u v hu hv huv t ht
    obtain ⟨K, G, hK, hGlip, hGu, hGv⟩ := exists_clamped_lipschitz_rhs hp hUc hgy_cont hgy hu hv
    rcases le_total t₀ t with hle | hle
    · have hIcc : Icc t₀ p ⊆ Icc 0 p := Icc_subset_Icc_left ht₀.1
      have hIoo : Ioo t₀ p ⊆ Ioo 0 p := Ioo_subset_Ioo_left ht₀.1
      exact ode_comparison_le_of_le (a := t₀) (b := p) (K := K) (F := G)
        (φ₁' := fun s ↦ g s (u s)) (φ₂' := fun s ↦ g s (v s))
        hK (hu.continuousOn.mono hIcc) (hv.continuousOn.mono hIcc)
        (fun s hs ↦ hu.hasDerivAt (hIoo hs)) (fun s hs ↦ hv.hasDerivAt (hIoo hs))
        (fun s hs a b hba ↦ (le_abs_self _).trans <| by
          simpa only [abs_of_nonneg (sub_nonneg.mpr hba)] using hGlip s (hIoo hs) a b)
        (fun s hs ↦ (hGu s (Ioo_subset_Icc_self (hIoo hs))).ge)
        (fun s hs ↦ (hGv s (Ioo_subset_Icc_self (hIoo hs))).le) huv.le t ⟨hle, ht.2⟩
    · have hIcc : Icc 0 t₀ ⊆ Icc 0 p := Icc_subset_Icc_right ht₀.2
      have hIoo : Ioo 0 t₀ ⊆ Ioo 0 p := Ioo_subset_Ioo_right ht₀.2
      exact ode_comparison_ge_of_backward (a := 0) (b := t₀) (K := K) (F := G)
        (φ₁ := v) (φ₂ := u) (φ₁' := fun s ↦ g s (v s)) (φ₂' := fun s ↦ g s (u s))
        hK (hv.continuousOn.mono hIcc) (hu.continuousOn.mono hIcc)
        (fun s hs ↦ hv.hasDerivAt (hIoo hs)) (fun s hs ↦ hu.hasDerivAt (hIoo hs))
        (fun s hs ↦ hGlip s (hIoo hs))
        (fun s hs ↦ (hGv s (Ioo_subset_Icc_self (hIoo hs))).ge)
        (fun s hs ↦ (hGu s (Ioo_subset_Icc_self (hIoo hs))).le) huv.le t ⟨ht.1, hle⟩
  exact fun t ht ↦ le_antisymm (hle_side hy₁ hy₂ heq t ht) (hle_side hy₂ hy₁ heq.symm t ht)

/-- **Strict ordering of closed scalar ODE solutions on a convex domain `U ⊆ ℝ`.**
If `g_y` is continuous on `[0, p] × U` and two closed solutions on `U` satisfy `y₁ 0 < y₂ 0`, then
`y₁ t < y₂ t` for every `t ∈ [0, p]`. -/
theorem lt_on_Icc_of_init_lt_of_isClosedScalarODESolOn {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsClosedScalarODESolOn g p U y₁) (hy₂ : IsClosedScalarODESolOn g p U y₂)
    (hinit : y₁ 0 < y₂ 0) : ∀ t ∈ Icc 0 p, y₁ t < y₂ t := by
  obtain ⟨K, G, hK, hGlip, hG₁, hG₂⟩ := exists_clamped_lipschitz_rhs hp hUc hgy_cont hgy hy₁ hy₂
  exact ode_comparison_lt_of_lt (a := 0) (b := p) (K := K) (F := G)
    (φ₁' := fun s ↦ g s (y₁ s)) (φ₂' := fun s ↦ g s (y₂ s))
    hK hy₁.continuousOn hy₂.continuousOn (fun _ hs ↦ hy₁.hasDerivAt hs)
    (fun _ hs ↦ hy₂.hasDerivAt hs) hGlip
    (fun s hs ↦ (hG₁ s (Ioo_subset_Icc_self hs)).ge)
    (fun s hs ↦ (hG₂ s (Ioo_subset_Icc_self hs)).le) hinit

/-- Two closed scalar ODE solutions on a convex domain `U ⊆ ℝ` with continuous `g_y` on
`[0, p] × U` agree at `0` if and only if they coincide on `[0, p]`. -/
theorem init_eq_iff_eqOn_Icc_of_isClosedScalarODESolOn {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsClosedScalarODESolOn g p U y₁) (hy₂ : IsClosedScalarODESolOn g p U y₂) :
    y₁ 0 = y₂ 0 ↔ EqOn y₁ y₂ (Icc 0 p) :=
  ⟨fun h0 ↦ eqOn_Icc_of_eq_at_of_isClosedScalarODESolOn hp hUc hgy_cont hgy hy₁ hy₂
      (left_mem_Icc.mpr hp.le) h0,
   fun heq ↦ heq (left_mem_Icc.mpr hp.le)⟩

/-- **Global uniqueness of periodic scalar ODE solutions from initial values on a convex domain.**
If `g_y` is continuous on `[0, p] × U` and two `p`-periodic solutions on `U` share the same initial
value `y₁ 0 = y₂ 0`, then `y₁ = y₂` on all of `ℝ`. -/
theorem eq_of_init_eq_of_isPeriodicScalarODESolOn {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsPeriodicScalarODESolOn g p U y₁) (hy₂ : IsPeriodicScalarODESolOn g p U y₂)
    (h0 : y₁ 0 = y₂ 0) : y₁ = y₂ := by
  have heqOn := eqOn_Icc_of_eq_at_of_isClosedScalarODESolOn hp hUc hgy_cont hgy
    hy₁.isClosedScalarODESolOn hy₂.isClosedScalarODESolOn (left_mem_Icc.mpr hp.le) h0
  funext t
  let k : ℤ := ⌊t / p⌋; let s : ℝ := t - k * p
  have hs0 : 0 ≤ s := by
    have := (le_div_iff₀ hp).mp (Int.floor_le (t / p)); linarith [show s = t - k * p from rfl]
  have hsp : s ≤ p := by
    have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / p))
    linarith [show s = t - k * p from rfl]
  rw [show t = s + k * p by ring, hy₁.periodic.int_mul k s, hy₂.periodic.int_mul k s]
  exact heqOn ⟨hs0, hsp⟩

/-- Evaluation at `0` injects the set of `p`-periodic scalar ODE solutions on a convex domain `U`
into the set of initial values of closed solutions on `U`. -/
theorem encard_isPeriodicScalarODESolOn_le_init :
    {y | IsPeriodicScalarODESolOn g p U y}.encard ≤
      {y₀ : ℝ | ∃ y, IsClosedScalarODESolOn g p U y ∧ y 0 = y₀}.encard :=
  Set.encard_le_encard_of_injOn (f := fun y : ℝ → ℝ ↦ y 0)
    (fun y hy ↦ ⟨y, hy.isClosedScalarODESolOn, rfl⟩)
    (fun _ hy₁ _ hy₂ h0 ↦
      eq_of_init_eq_of_isPeriodicScalarODESolOn hp hUc hgy_cont hgy hy₁ hy₂ h0)

/-! ### Strict-Convexity and Strict-Concavity Multiplicity Bounds (`≤ 2`) -/

/-- Given three strictly ordered closed solutions `y₁ < y₂ < y₃` on `[0, p]`, Rolle's theorem
applied to `log (y₃ - y₂) - log (y₂ - y₁)` yields `c ∈ (0, p)` where the adjacent secant slopes of
`g(c, ·)` at `y₁(c) < y₂(c) < y₃(c)` coincide. -/
private lemma exists_mem_Ioo_secant_eq_of_three_ordered {y₁ y₂ y₃ : ℝ → ℝ}
    (hy₁ : IsClosedScalarODESolOn g p U y₁) (hy₂ : IsClosedScalarODESolOn g p U y₂)
    (hy₃ : IsClosedScalarODESolOn g p U y₃) (h12 : y₁ 0 < y₂ 0) (h23 : y₂ 0 < y₃ 0) :
    ∃ c ∈ Ioo 0 p, y₁ c < y₂ c ∧ y₂ c < y₃ c ∧
      (g c (y₃ c) - g c (y₂ c)) / (y₃ c - y₂ c) =
      (g c (y₂ c) - g c (y₁ c)) / (y₂ c - y₁ c) := by
  have hlt12 := lt_on_Icc_of_init_lt_of_isClosedScalarODESolOn hp hUc hgy_cont hgy hy₁ hy₂ h12
  have hlt23 := lt_on_Icc_of_init_lt_of_isClosedScalarODESolOn hp hUc hgy_cont hgy hy₂ hy₃ h23
  let φ : ℝ → ℝ := fun t ↦ Real.log (y₃ t - y₂ t) - Real.log (y₂ t - y₁ t)
  let φ' : ℝ → ℝ := fun t ↦
    (g t (y₃ t) - g t (y₂ t)) / (y₃ t - y₂ t) - (g t (y₂ t) - g t (y₁ t)) / (y₂ t - y₁ t)
  have hφ_cont : ContinuousOn φ (Icc 0 p) :=
    ((hy₃.continuousOn.sub hy₂.continuousOn).log fun t ht ↦ (sub_pos.mpr (hlt23 t ht)).ne').sub
      ((hy₂.continuousOn.sub hy₁.continuousOn).log fun t ht ↦ (sub_pos.mpr (hlt12 t ht)).ne')
  have hφ_deriv : ∀ t ∈ Ioo 0 p, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have htIcc := Ioo_subset_Icc_self ht
    exact (((hy₃.hasDerivAt ht).sub (hy₂.hasDerivAt ht)).log (sub_pos.mpr (hlt23 t htIcc)).ne').sub
      (((hy₂.hasDerivAt ht).sub (hy₁.hasDerivAt ht)).log (sub_pos.mpr (hlt12 t htIcc)).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hp hφ_cont hφ_deriv
  have hφ_eq : φ p = φ 0 := by simp only [φ, hy₁.endpoint_eq, hy₂.endpoint_eq, hy₃.endpoint_eq]
  rw [hφ_eq, sub_self, zero_div] at hslope
  exact ⟨c, hc, hlt12 c (Ioo_subset_Icc_self hc), hlt23 c (Ioo_subset_Icc_self hc),
    sub_eq_zero.mp hslope⟩

/-- **Multiplicity bound `≤ 2` for closed solutions under strict convexity on a convex domain.** -/
theorem encard_init_isClosedScalarODESolOn_le_two_of_strictConvexOn
    (hconv : ∀ t ∈ Ioo 0 p, StrictConvexOn ℝ U (g t)) :
    {y₀ : ℝ | ∃ y, IsClosedScalarODESolOn g p U y ∧ y 0 = y₀}.encard ≤ 2 := by
  refine encard_le_of_not_exists_strictMono fun ⟨u, hu_mono, hu_mem⟩ ↦ ?_
  obtain ⟨y₁, hy₁, h0₁⟩ := hu_mem 0; obtain ⟨y₂, hy₂, h0₂⟩ := hu_mem 1
  obtain ⟨y₃, hy₃, h0₃⟩ := hu_mem 2
  obtain ⟨c, hc, h12, h23, heq⟩ := exists_mem_Ioo_secant_eq_of_three_ordered hp hUc hgy_cont hgy
    hy₁ hy₂ hy₃ (h0₁.symm ▸ h0₂.symm ▸ hu_mono (by decide : (0 : Fin 3) < 1))
    (h0₂.symm ▸ h0₃.symm ▸ hu_mono (by decide : (1 : Fin 3) < 2))
  exact ((hconv c hc).slope_strict_mono_adjacent (hy₁.mem (Ioo_subset_Icc_self hc))
    (hy₃.mem (Ioo_subset_Icc_self hc)) h12 h23).ne' heq

/-- **Multiplicity bound `≤ 2` for closed solutions under strict concavity on a convex domain.** -/
theorem encard_init_isClosedScalarODESolOn_le_two_of_strictConcaveOn
    (hconc : ∀ t ∈ Ioo 0 p, StrictConcaveOn ℝ U (g t)) :
    {y₀ : ℝ | ∃ y, IsClosedScalarODESolOn g p U y ∧ y 0 = y₀}.encard ≤ 2 := by
  refine encard_le_of_not_exists_strictMono fun ⟨u, hu_mono, hu_mem⟩ ↦ ?_
  obtain ⟨y₁, hy₁, h0₁⟩ := hu_mem 0; obtain ⟨y₂, hy₂, h0₂⟩ := hu_mem 1
  obtain ⟨y₃, hy₃, h0₃⟩ := hu_mem 2
  obtain ⟨c, hc, h12, h23, heq⟩ := exists_mem_Ioo_secant_eq_of_three_ordered hp hUc hgy_cont hgy
    hy₁ hy₂ hy₃ (h0₁.symm ▸ h0₂.symm ▸ hu_mono (by decide : (0 : Fin 3) < 1))
    (h0₂.symm ▸ h0₃.symm ▸ hu_mono (by decide : (1 : Fin 3) < 2))
  exact ((hconc c hc).slope_anti_adjacent (hy₁.mem (Ioo_subset_Icc_self hc))
    (hy₃.mem (Ioo_subset_Icc_self hc)) h12 h23).ne heq

/-- **Multiplicity bound `≤ 2` for periodic solutions under strict convexity on a convex
domain.** -/
theorem encard_isPeriodicScalarODESolOn_le_two_of_strictConvexOn
    (hconv : ∀ t ∈ Ioo 0 p, StrictConvexOn ℝ U (g t)) :
    {y | IsPeriodicScalarODESolOn g p U y}.encard ≤ 2 :=
  (encard_isPeriodicScalarODESolOn_le_init hp hUc hgy_cont hgy).trans
    (encard_init_isClosedScalarODESolOn_le_two_of_strictConvexOn hp hUc hgy_cont hgy hconv)

/-- **Multiplicity bound `≤ 2` for periodic solutions under strict concavity on a convex
domain.** -/
theorem encard_isPeriodicScalarODESolOn_le_two_of_strictConcaveOn
    (hconc : ∀ t ∈ Ioo 0 p, StrictConcaveOn ℝ U (g t)) :
    {y | IsPeriodicScalarODESolOn g p U y}.encard ≤ 2 :=
  (encard_isPeriodicScalarODESolOn_le_init hp hUc hgy_cont hgy).trans
    (encard_init_isClosedScalarODESolOn_le_two_of_strictConcaveOn hp hUc hgy_cont hgy hconc)

variable {gyy : ℝ → ℝ → ℝ} (hgyy : ∀ t ∈ Ioo 0 p, ∀ y ∈ U, HasDerivAt (gy t) (gyy t y) y)
include hgyy

/-- **Second-derivative multiplicity bound `≤ 2` for closed solutions (`g_yy > 0`).** -/
theorem encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_pos
    (hpos : ∀ t ∈ Ioo 0 p, ∀ y ∈ U, 0 < gyy t y) :
    {y₀ : ℝ | ∃ y, IsClosedScalarODESolOn g p U y ∧ y 0 = y₀}.encard ≤ 2 :=
  encard_init_isClosedScalarODESolOn_le_two_of_strictConvexOn hp hUc hgy_cont hgy fun t ht ↦
    strictConvexOn_of_hasDerivAt_pos hUc (hgy t ht) (hgyy t ht) (hpos t ht)

/-- **Second-derivative multiplicity bound `≤ 2` for closed solutions (`g_yy < 0`).** -/
theorem encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_neg
    (hneg : ∀ t ∈ Ioo 0 p, ∀ y ∈ U, gyy t y < 0) :
    {y₀ : ℝ | ∃ y, IsClosedScalarODESolOn g p U y ∧ y 0 = y₀}.encard ≤ 2 :=
  encard_init_isClosedScalarODESolOn_le_two_of_strictConcaveOn hp hUc hgy_cont hgy fun t ht ↦
    strictConcaveOn_of_hasDerivAt_neg hUc (hgy t ht) (hgyy t ht) (hneg t ht)

/-- **Second-derivative multiplicity bound `≤ 2` for periodic solutions (`g_yy > 0`).** -/
theorem encard_isPeriodicScalarODESolOn_le_two_of_secondDeriv_pos
    (hpos : ∀ t ∈ Ioo 0 p, ∀ y ∈ U, 0 < gyy t y) :
    {y | IsPeriodicScalarODESolOn g p U y}.encard ≤ 2 :=
  (encard_isPeriodicScalarODESolOn_le_init hp hUc hgy_cont hgy).trans
    (encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_pos hp hUc hgy_cont hgy hgyy hpos)

/-- **Second-derivative multiplicity bound `≤ 2` for periodic solutions (`g_yy < 0`).** -/
theorem encard_isPeriodicScalarODESolOn_le_two_of_secondDeriv_neg
    (hneg : ∀ t ∈ Ioo 0 p, ∀ y ∈ U, gyy t y < 0) :
    {y | IsPeriodicScalarODESolOn g p U y}.encard ≤ 2 :=
  (encard_isPeriodicScalarODESolOn_le_init hp hUc hgy_cont hgy).trans
    (encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_neg hp hUc hgy_cont hgy hgyy hneg)

end ConvexLip

/-! ### Reciprocal Transformation and Third-Derivative Multiplicity (`≤ 3`) -/

section ThirdDerivBasic

variable {f fx fxx fxxx : ℝ → ℝ → ℝ}

/-- The spatial derivative of `reciprocalQuadDiff f fx fxx t x` is `x ^ 2 * fxxx t x`. -/
theorem hasDerivAt_reciprocalQuadDiff {t x : ℝ}
    (hfx : HasDerivAt (f t) (fx t x) x) (hfxx : HasDerivAt (fx t) (fxx t x) x)
    (hfxxx : HasDerivAt (fxx t) (fxxx t x) x) :
    HasDerivAt (fun u ↦ reciprocalQuadDiff f fx fxx t u) (x ^ 2 * fxxx t x) x :=
  (((hfx.const_mul 2).sub (((hasDerivAt_id' x).const_mul (2 : ℝ)).mul hfxx)).add
    ((hasDerivAt_pow 2 x).mul hfxxx)).congr_deriv (by ring)

/-- If `f(t, 0) = 0` and `f_xxx(t, x) > 0` for `x > 0`, then
`reciprocalQuadDiff f fx fxx t x > 0` for all `x > 0`. -/
theorem reciprocalQuadDiff_pos_of_thirdDeriv_pos {t : ℝ} (hf0 : f t 0 = 0)
    (hfx : ∀ x ∈ Ici 0, HasDerivAt (f t) (fx t x) x)
    (hfxx : ∀ x ∈ Ici 0, HasDerivAt (fx t) (fxx t x) x)
    (hfxxx : ∀ x ∈ Ici 0, HasDerivAt (fxx t) (fxxx t x) x)
    (hpos : ∀ x ∈ Ioi 0, 0 < fxxx t x) :
    ∀ x ∈ Ioi 0, 0 < reciprocalQuadDiff f fx fxx t x := by
  intro x hx
  have hcont : ContinuousOn (fun u ↦ reciprocalQuadDiff f fx fxx t u) (Icc 0 x) := fun u hu ↦
    (hasDerivAt_reciprocalQuadDiff (hfx u hu.1) (hfxx u hu.1) (hfxxx u hu.1))
      |>.continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hx hcont fun u hu ↦
    hasDerivAt_reciprocalQuadDiff (hfx u hu.1.le) (hfxx u hu.1.le) (hfxxx u hu.1.le)
  have hQ0 : reciprocalQuadDiff f fx fxx t 0 = 0 := by simp [hf0]
  rw [hQ0, sub_zero, sub_zero] at hslope
  exact (div_pos_iff_of_pos_right hx).mp (hslope ▸ mul_pos (sq_pos_of_pos hc.1) (hpos c hc.1))

/-- If `f(t, 0) = 0` and `f_xxx(t, x) < 0` for `x > 0`, then
`reciprocalQuadDiff f fx fxx t x < 0` for all `x > 0`. -/
theorem reciprocalQuadDiff_neg_of_thirdDeriv_neg {t : ℝ} (hf0 : f t 0 = 0)
    (hfx : ∀ x ∈ Ici 0, HasDerivAt (f t) (fx t x) x)
    (hfxx : ∀ x ∈ Ici 0, HasDerivAt (fx t) (fxx t x) x)
    (hfxxx : ∀ x ∈ Ici 0, HasDerivAt (fxx t) (fxxx t x) x)
    (hneg : ∀ x ∈ Ioi 0, fxxx t x < 0) :
    ∀ x ∈ Ioi 0, reciprocalQuadDiff f fx fxx t x < 0 := by
  intro x hx
  have hpos := reciprocalQuadDiff_pos_of_thirdDeriv_pos
    (f := fun s u ↦ -f s u) (fx := fun s u ↦ -fx s u)
    (fxx := fun s u ↦ -fxx s u) (fxxx := fun s u ↦ -fxxx s u)
    (by simp [hf0]) (fun u hu ↦ (hfx u hu).fun_neg) (fun u hu ↦ (hfxx u hu).fun_neg)
    (fun u hu ↦ (hfxxx u hu).fun_neg) (fun u hu ↦ neg_pos.mpr (hneg u hu)) x hx
  simp only [reciprocalQuadDiff_apply] at hpos ⊢; linarith

end ThirdDerivBasic

section PositiveThirdDeriv

variable {f fx fxx fxxx : ℝ → ℝ → ℝ} {p : ℝ}

/-- Reciprocal transformation `y(t) = x(t)⁻¹` on `Ioi 0`: maps positive closed solutions of
`x' = f(t, x)` injectively into positive closed solutions of `y' = -y² f(t, y⁻¹)` and computes its
first two `y`-derivatives. -/
private lemma reciprocal_transform_setup
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Icc 0 p ×ˢ Ioi 0))
    (hfx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ fx q.1 q.2) (Icc 0 p ×ˢ Ioi 0))
    (hfx : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ioi 0, HasDerivAt (f t) (fx t x) x)
    (hfxx : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ioi 0, HasDerivAt (fx t) (fxx t x) x) :
    let g : ℝ → ℝ → ℝ := fun t y ↦ -y ^ 2 * f t y⁻¹
    let gy : ℝ → ℝ → ℝ := fun t y ↦ -2 * y * f t y⁻¹ + fx t y⁻¹
    let gyy : ℝ → ℝ → ℝ := fun t y ↦ -reciprocalQuadDiff f fx fxx t y⁻¹
    ContinuousOn (fun q : ℝ × ℝ ↦ gy q.1 q.2) (Icc 0 p ×ˢ Ioi 0) ∧
    (∀ t ∈ Ioo 0 p, ∀ y ∈ Ioi 0, HasDerivAt (g t) (gy t y) y) ∧
    (∀ t ∈ Ioo 0 p, ∀ y ∈ Ioi 0, HasDerivAt (gy t) (gyy t y) y) ∧
    {x₀ : ℝ | ∃ x, IsClosedScalarODESolOn f p (Ioi 0) x ∧ x 0 = x₀}.encard ≤
      {y₀ : ℝ | ∃ y, IsClosedScalarODESolOn g p (Ioi 0) y ∧ y 0 = y₀}.encard := by
  intro g gy gyy
  have hinv_map : MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2⁻¹)) (Icc 0 p ×ˢ Ioi 0) (Icc 0 p ×ˢ Ioi 0) :=
    fun _ hq ↦ ⟨hq.1, inv_pos.mpr hq.2⟩
  have hinv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2⁻¹)) (Icc 0 p ×ˢ Ioi 0) :=
    continuousOn_fst.prodMk (continuousOn_snd.inv₀ fun _ hq ↦ hq.2.ne')
  refine ⟨((continuousOn_const.mul continuousOn_snd).mul
      (hf_cont.comp hinv_cont hinv_map)).add (hfx_cont.comp hinv_cont hinv_map),
    fun t ht y hy ↦ ?_, fun t ht y hy ↦ ?_, ?_⟩
  · have hy0 : y ≠ 0 := hy.ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ f t u⁻¹) (fx t y⁻¹ * (-(y ^ 2)⁻¹)) y :=
      (hfx t ht y⁻¹ (inv_pos.mpr hy)).comp y (hasDerivAt_inv hy0)
    exact ((hasDerivAt_pow 2 y).fun_neg.mul h2).congr_deriv
      (by dsimp only [gy]; field_simp [hy0]; norm_num; ring)
  · have hy0 : y ≠ 0 := hy.ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ f t u⁻¹) (fx t y⁻¹ * (-(y ^ 2)⁻¹)) y :=
      (hfx t ht y⁻¹ (inv_pos.mpr hy)).comp y (hasDerivAt_inv hy0)
    have h3 : HasDerivAt (fun u : ℝ ↦ fx t u⁻¹) (fxx t y⁻¹ * (-(y ^ 2)⁻¹)) y :=
      (hfxx t ht y⁻¹ (inv_pos.mpr hy)).comp y (hasDerivAt_inv hy0)
    exact ((((hasDerivAt_id' y).const_mul (-2 : ℝ)).mul h2).add h3).congr_deriv
      (by dsimp only [gyy]; rw [reciprocalQuadDiff_apply]; field_simp [hy0]; ring)
  · refine Set.encard_le_encard_of_injOn (f := fun x₀ : ℝ ↦ x₀⁻¹) ?_ inv_injective.injOn
    rintro x₀ ⟨x, hx, rfl⟩
    refine ⟨fun t ↦ (x t)⁻¹, ⟨hx.continuousOn.inv₀ fun _ ht ↦ (hx.mem ht).ne',
      fun _ ht ↦ inv_pos.mpr (hx.mem ht), fun t ht ↦ ?_, congrArg Inv.inv hx.endpoint_eq⟩, rfl⟩
    have hxt : x t ≠ 0 := (hx.mem (Ioo_subset_Icc_self ht)).ne'
    exact ((hx.hasDerivAt ht).inv hxt).congr_deriv
      (by dsimp only [g]; rw [inv_inv]; field_simp [hxt])

variable (hp : 0 < p) (hf0 : ∀ t ∈ Ioo 0 p, f t 0 = 0)
variable (hf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Icc 0 p ×ˢ Ioi 0))
variable (hfx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ fx q.1 q.2) (Icc 0 p ×ˢ Ioi 0))
variable (hfx : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ici 0, HasDerivAt (f t) (fx t x) x)
variable (hfxx : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ici 0, HasDerivAt (fx t) (fxx t x) x)
variable (hfxxx : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ici 0, HasDerivAt (fxx t) (fxxx t x) x)
include hp hf0 hf_cont hfx_cont hfx hfxx hfxxx

/-- **Positive closed-solution multiplicity bound `≤ 2` (`f_xxx > 0`, `f(t, 0) = 0`).** -/
theorem encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_pos
    (hpos : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ioi 0, 0 < fxxx t x) :
    {x₀ : ℝ | ∃ x, IsClosedScalarODESolOn f p (Ioi 0) x ∧ x 0 = x₀}.encard ≤ 2 := by
  obtain ⟨hgy_cont, hgy, hgyy, hcard⟩ := reciprocal_transform_setup hf_cont hfx_cont
    (fun t ht x hx ↦ hfx t ht x hx.le) (fun t ht x hx ↦ hfxx t ht x hx.le)
  exact hcard.trans (encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_neg
    hp (convex_Ioi 0) hgy_cont hgy hgyy fun t ht y hy ↦ neg_lt_zero.mpr
      (reciprocalQuadDiff_pos_of_thirdDeriv_pos (hf0 t ht) (hfx t ht) (hfxx t ht) (hfxxx t ht)
        (hpos t ht) y⁻¹ (inv_pos.mpr hy)))

/-- **Positive closed-solution multiplicity bound `≤ 2` (`f_xxx < 0`, `f(t, 0) = 0`).** -/
theorem encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_neg
    (hneg : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ioi 0, fxxx t x < 0) :
    {x₀ : ℝ | ∃ x, IsClosedScalarODESolOn f p (Ioi 0) x ∧ x 0 = x₀}.encard ≤ 2 := by
  obtain ⟨hgy_cont, hgy, hgyy, hcard⟩ := reciprocal_transform_setup hf_cont hfx_cont
    (fun t ht x hx ↦ hfx t ht x hx.le) (fun t ht x hx ↦ hfxx t ht x hx.le)
  exact hcard.trans (encard_init_isClosedScalarODESolOn_le_two_of_secondDeriv_pos
    hp (convex_Ioi 0) hgy_cont hgy hgyy fun t ht y hy ↦ neg_pos.mpr
      (reciprocalQuadDiff_neg_of_thirdDeriv_neg (hf0 t ht) (hfx t ht) (hfxx t ht) (hfxxx t ht)
        (hneg t ht) y⁻¹ (inv_pos.mpr hy)))

/-- **Positive periodic-solution multiplicity bound `≤ 2` (`f_xxx > 0`, `f(t, 0) = 0`).** -/
theorem encard_isPeriodicScalarODESolOn_Ioi_le_two_of_thirdDeriv_pos
    (hpos : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ioi 0, 0 < fxxx t x) :
    {x | IsPeriodicScalarODESolOn f p (Ioi 0) x}.encard ≤ 2 :=
  (encard_isPeriodicScalarODESolOn_le_init hp (convex_Ioi 0) hfx_cont
    (fun t ht x hx ↦ hfx t ht x hx.le)).trans
    (encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_pos
      hp hf0 hf_cont hfx_cont hfx hfxx hfxxx hpos)

/-- **Positive periodic-solution multiplicity bound `≤ 2` (`f_xxx < 0`, `f(t, 0) = 0`).** -/
theorem encard_isPeriodicScalarODESolOn_Ioi_le_two_of_thirdDeriv_neg
    (hneg : ∀ t ∈ Ioo 0 p, ∀ x ∈ Ioi 0, fxxx t x < 0) :
    {x | IsPeriodicScalarODESolOn f p (Ioi 0) x}.encard ≤ 2 :=
  (encard_isPeriodicScalarODESolOn_le_init hp (convex_Ioi 0) hfx_cont
    (fun t ht x hx ↦ hfx t ht x hx.le)).trans
    (encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_neg
      hp hf0 hf_cont hfx_cont hfx hfxx hfxxx hneg)

end PositiveThirdDeriv

section FullThirdDeriv

variable {f fx fxx fxxx : ℝ → ℝ → ℝ} {p : ℝ}
variable (hp : 0 < p)
variable (hf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Icc 0 p ×ˢ univ))
variable (hfx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ fx q.1 q.2) (Icc 0 p ×ˢ univ))
variable (hfx : ∀ t ∈ Ioo 0 p, ∀ x, HasDerivAt (f t) (fx t x) x)
variable (hfxx : ∀ t ∈ Ioo 0 p, ∀ x, HasDerivAt (fx t) (fxx t x) x)
variable (hfxxx : ∀ t ∈ Ioo 0 p, ∀ x, HasDerivAt (fxx t) (fxxx t x) x)
include hp hf_cont hfx_cont hfx hfxx hfxxx

/-- Shift reduction: given four strictly ordered closed solutions `x₁ < x₂ < x₃ < x₄`, shifting by
`x₁` produces three distinct positive closed solutions of `z' = f(t, z + x₁(t)) - f(t, x₁(t))`. -/
private lemma shift_three_positive_of_four_ordered {x₁ x₂ x₃ x₄ : ℝ → ℝ}
    (hx₁ : IsClosedScalarODESol f p x₁) (hx₂ : IsClosedScalarODESol f p x₂)
    (hx₃ : IsClosedScalarODESol f p x₃) (hx₄ : IsClosedScalarODESol f p x₄)
    (h12 : x₁ 0 < x₂ 0) (h23 : x₂ 0 < x₃ 0) (h34 : x₃ 0 < x₄ 0) :
    let F : ℝ → ℝ → ℝ := fun t z ↦ f t (z + x₁ t) - f t (x₁ t)
    let Fx : ℝ → ℝ → ℝ := fun t z ↦ fx t (z + x₁ t)
    let Fxx : ℝ → ℝ → ℝ := fun t z ↦ fxx t (z + x₁ t)
    let Fxxx : ℝ → ℝ → ℝ := fun t z ↦ fxxx t (z + x₁ t)
    (∀ t ∈ Ioo 0 p, F t 0 = 0) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Icc 0 p ×ˢ Ioi 0) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ Fx q.1 q.2) (Icc 0 p ×ˢ Ioi 0) ∧
    (∀ t ∈ Ioo 0 p, ∀ z ∈ Ici 0, HasDerivAt (F t) (Fx t z) z) ∧
    (∀ t ∈ Ioo 0 p, ∀ z ∈ Ici 0, HasDerivAt (Fx t) (Fxx t z) z) ∧
    (∀ t ∈ Ioo 0 p, ∀ z ∈ Ici 0, HasDerivAt (Fxx t) (Fxxx t z) z) ∧
    (3 : ℕ∞) ≤ {z₀ : ℝ | ∃ z, IsClosedScalarODESolOn F p (Ioi 0) z ∧ z 0 = z₀}.encard := by
  intro F Fx Fxx Fxxx
  have hx₁_fst : ContinuousOn (fun q : ℝ × ℝ ↦ x₁ q.1) (Icc 0 p ×ˢ Ioi 0) :=
    hx₁.continuousOn.comp continuousOn_fst fun _ hq ↦ hq.1
  have hshift_cont := continuousOn_fst.prodMk (continuousOn_snd.add hx₁_fst)
  have hmk : ∀ x, IsClosedScalarODESol f p x → x₁ 0 < x 0 →
      IsClosedScalarODESolOn F p (Ioi 0) (fun t ↦ x t - x₁ t) := fun x hx hlt ↦
    ⟨hx.continuousOn.sub hx₁.continuousOn, fun t ht ↦ sub_pos.mpr
      (lt_on_Icc_of_init_lt_of_isClosedScalarODESolOn hp convex_univ hfx_cont
        (fun t ht y _ ↦ hfx t ht y) hx₁.isClosedScalarODESolOn hx.isClosedScalarODESolOn hlt t ht),
      fun t ht ↦ ((hx.hasDerivAt ht).sub (hx₁.hasDerivAt ht)).congr_deriv
        (by dsimp only [F]; rw [sub_add_cancel]),
      by simp only [hx.endpoint_eq, hx₁.endpoint_eq]⟩
  have hcard : (3 : ℕ∞) ≤
      {z₀ : ℝ | ∃ z, IsClosedScalarODESolOn F p (Ioi 0) z ∧ z 0 = z₀}.encard := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) by rfl, Set.le_encard_iff_exists_fin_injective]
    let vals : Fin 3 → ℝ := fun | 0 => x₂ 0 - x₁ 0 | 1 => x₃ 0 - x₁ 0 | 2 => x₄ 0 - x₁ 0
    refine ⟨vals, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact ⟨fun t ↦ x₂ t - x₁ t, hmk x₂ hx₂ h12, rfl⟩
      · exact ⟨fun t ↦ x₃ t - x₁ t, hmk x₃ hx₃ (h12.trans h23), rfl⟩
      · exact ⟨fun t ↦ x₄ t - x₁ t, hmk x₄ hx₄ ((h12.trans h23).trans h34), rfl⟩
    · fin_cases i <;> fin_cases j <;> dsimp only [vals] at hij <;> first | rfl | linarith
  refine ⟨fun t _ ↦ by simp [F],
    (hf_cont.comp hshift_cont fun _ hq ↦ ⟨hq.1, trivial⟩).sub
      (hf_cont.comp (continuousOn_fst.prodMk hx₁_fst) fun _ hq ↦ ⟨hq.1, trivial⟩),
    hfx_cont.comp hshift_cont fun _ hq ↦ ⟨hq.1, trivial⟩,
    fun t ht z _ ↦ ?_, fun t ht z _ ↦ ?_, fun t ht z _ ↦ ?_, hcard⟩
  · have hd : HasDerivAt (fun u ↦ f t (u + x₁ t)) (fx t (z + x₁ t) * 1) z :=
      (hfx t ht (z + x₁ t)).comp z ((hasDerivAt_id' z).add_const (x₁ t))
    exact (hd.sub_const (f t (x₁ t))).congr_deriv (by dsimp only [Fx]; ring)
  · have hd : HasDerivAt (fun u ↦ fx t (u + x₁ t)) (fxx t (z + x₁ t) * 1) z :=
      (hfxx t ht (z + x₁ t)).comp z ((hasDerivAt_id' z).add_const (x₁ t))
    exact hd.congr_deriv (by dsimp only [Fxx]; ring)
  · have hd : HasDerivAt (fun u ↦ fxx t (u + x₁ t)) (fxxx t (z + x₁ t) * 1) z :=
      (hfxxx t ht (z + x₁ t)).comp z ((hasDerivAt_id' z).add_const (x₁ t))
    exact hd.congr_deriv (by dsimp only [Fxxx]; ring)

/-- **Sandqvist–Andersen–Korman–Ouyang multiplicity bound `≤ 3` for closed solutions
(`f_xxx > 0`).** -/
theorem encard_init_isClosedScalarODESol_le_three_of_thirdDeriv_pos
    (hpos : ∀ t ∈ Ioo 0 p, ∀ x, 0 < fxxx t x) :
    {x₀ : ℝ | ∃ x, IsClosedScalarODESol f p x ∧ x 0 = x₀}.encard ≤ 3 := by
  refine encard_le_of_not_exists_strictMono fun ⟨u, hu_mono, hu_mem⟩ ↦ ?_
  obtain ⟨x₁, hx₁, h0₁⟩ := hu_mem 0; obtain ⟨x₂, hx₂, h0₂⟩ := hu_mem 1
  obtain ⟨x₃, hx₃, h0₃⟩ := hu_mem 2; obtain ⟨x₄, hx₄, h0₄⟩ := hu_mem 3
  obtain ⟨hF0, hF_cont, hFx_cont, hFx, hFxx, hFxxx, hge3⟩ :=
    shift_three_positive_of_four_ordered hp hf_cont hfx_cont hfx hfxx hfxxx hx₁ hx₂ hx₃ hx₄
      (h0₁.symm ▸ h0₂.symm ▸ hu_mono (by decide : (0 : Fin 4) < 1))
      (h0₂.symm ▸ h0₃.symm ▸ hu_mono (by decide : (1 : Fin 4) < 2))
      (h0₃.symm ▸ h0₄.symm ▸ hu_mono (by decide : (2 : Fin 4) < 3))
  exact absurd (hge3.trans (encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_pos
    hp hF0 hF_cont hFx_cont hFx hFxx hFxxx fun t ht z _ ↦ hpos t ht (z + x₁ t))) (by decide)

/-- **Sandqvist–Andersen–Korman–Ouyang multiplicity bound `≤ 3` for closed solutions
(`f_xxx < 0`).** -/
theorem encard_init_isClosedScalarODESol_le_three_of_thirdDeriv_neg
    (hneg : ∀ t ∈ Ioo 0 p, ∀ x, fxxx t x < 0) :
    {x₀ : ℝ | ∃ x, IsClosedScalarODESol f p x ∧ x 0 = x₀}.encard ≤ 3 := by
  refine encard_le_of_not_exists_strictMono fun ⟨u, hu_mono, hu_mem⟩ ↦ ?_
  obtain ⟨x₁, hx₁, h0₁⟩ := hu_mem 0; obtain ⟨x₂, hx₂, h0₂⟩ := hu_mem 1
  obtain ⟨x₃, hx₃, h0₃⟩ := hu_mem 2; obtain ⟨x₄, hx₄, h0₄⟩ := hu_mem 3
  obtain ⟨hF0, hF_cont, hFx_cont, hFx, hFxx, hFxxx, hge3⟩ :=
    shift_three_positive_of_four_ordered hp hf_cont hfx_cont hfx hfxx hfxxx hx₁ hx₂ hx₃ hx₄
      (h0₁.symm ▸ h0₂.symm ▸ hu_mono (by decide : (0 : Fin 4) < 1))
      (h0₂.symm ▸ h0₃.symm ▸ hu_mono (by decide : (1 : Fin 4) < 2))
      (h0₃.symm ▸ h0₄.symm ▸ hu_mono (by decide : (2 : Fin 4) < 3))
  exact absurd (hge3.trans (encard_init_isClosedScalarODESolOn_Ioi_le_two_of_thirdDeriv_neg
    hp hF0 hF_cont hFx_cont hFx hFxx hFxxx fun t ht z _ ↦ hneg t ht (z + x₁ t))) (by decide)

/-- **Third-derivative multiplicity bound `≤ 3` for periodic solutions (`f_xxx > 0`).** -/
theorem encard_isPeriodicScalarODESol_le_three_of_thirdDeriv_pos
    (hpos : ∀ t ∈ Ioo 0 p, ∀ x, 0 < fxxx t x) :
    {x | IsPeriodicScalarODESol f p x}.encard ≤ 3 :=
  (encard_isPeriodicScalarODESolOn_le_init hp convex_univ hfx_cont
    (fun t ht x _ ↦ hfx t ht x)).trans
    (encard_init_isClosedScalarODESol_le_three_of_thirdDeriv_pos
      hp hf_cont hfx_cont hfx hfxx hfxxx hpos)

/-- **Third-derivative multiplicity bound `≤ 3` for periodic solutions (`f_xxx < 0`).** -/
theorem encard_isPeriodicScalarODESol_le_three_of_thirdDeriv_neg
    (hneg : ∀ t ∈ Ioo 0 p, ∀ x, fxxx t x < 0) :
    {x | IsPeriodicScalarODESol f p x}.encard ≤ 3 :=
  (encard_isPeriodicScalarODESolOn_le_init hp convex_univ hfx_cont
    (fun t ht x _ ↦ hfx t ht x)).trans
    (encard_init_isClosedScalarODESol_le_three_of_thirdDeriv_neg
      hp hf_cont hfx_cont hfx hfxx hfxxx hneg)

end FullThirdDeriv

private lemma abel_derivs_and_cont {a₀ a₁ a₂ a₃ : ℝ → ℝ} {p : ℝ}
    (ha₀ : ContinuousOn a₀ (Icc 0 p)) (ha₁ : ContinuousOn a₁ (Icc 0 p))
    (ha₂ : ContinuousOn a₂ (Icc 0 p)) (ha₃ : ContinuousOn a₃ (Icc 0 p)) :
    let f : ℝ → ℝ → ℝ := fun t x ↦ a₀ t * x ^ 3 + a₁ t * x ^ 2 + a₂ t * x + a₃ t
    let fx : ℝ → ℝ → ℝ := fun t x ↦ 3 * a₀ t * x ^ 2 + 2 * a₁ t * x + a₂ t
    let fxx : ℝ → ℝ → ℝ := fun t x ↦ 6 * a₀ t * x + 2 * a₁ t
    let fxxx : ℝ → ℝ → ℝ := fun t _ ↦ 6 * a₀ t
    ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Icc 0 p ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ fx q.1 q.2) (Icc 0 p ×ˢ univ) ∧
    (∀ t x, HasDerivAt (f t) (fx t x) x) ∧
    (∀ t x, HasDerivAt (fx t) (fxx t x) x) ∧
    (∀ t x, HasDerivAt (fxx t) (fxxx t x) x) := by
  intro f fx fxx fxxx
  have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc 0 p ×ˢ univ) (Icc 0 p) := fun _ hq ↦ hq.1
  have hc₀ := ha₀.comp continuousOn_fst hfst; have hc₁ := ha₁.comp continuousOn_fst hfst
  have hc₂ := ha₂.comp continuousOn_fst hfst; have hc₃ := ha₃.comp continuousOn_fst hfst
  refine ⟨(((hc₀.mul (continuousOn_snd.pow 3)).add (hc₁.mul (continuousOn_snd.pow 2))).add
      (hc₂.mul continuousOn_snd)).add hc₃,
    (((continuousOn_const.mul hc₀).mul (continuousOn_snd.pow 2)).add
      ((continuousOn_const.mul hc₁).mul continuousOn_snd)).add hc₂,
    fun t x ↦ (((((hasDerivAt_pow 3 x).const_mul (a₀ t)).add
      ((hasDerivAt_pow 2 x).const_mul (a₁ t))).add
      ((hasDerivAt_id' x).const_mul (a₂ t))).add_const (a₃ t)).congr_deriv (by dsimp [fx]; ring),
    fun t x ↦ ((((hasDerivAt_pow 2 x).const_mul (3 * a₀ t)).add
      ((hasDerivAt_id' x).const_mul (2 * a₁ t))).add_const (a₂ t)).congr_deriv
      (by dsimp [fxx]; ring),
    fun t x ↦ (((hasDerivAt_id' x).const_mul (6 * a₀ t)).add_const (2 * a₁ t)).congr_deriv
      (by dsimp [fxxx]; ring)⟩

section PlissAbel

variable {a₀ a₁ a₂ a₃ : ℝ → ℝ} {p : ℝ}
variable (hp : 0 < p) (ha₀ : ContinuousOn a₀ (Icc 0 p)) (ha₁ : ContinuousOn a₁ (Icc 0 p))
variable (ha₂ : ContinuousOn a₂ (Icc 0 p)) (ha₃ : ContinuousOn a₃ (Icc 0 p))
include hp ha₀ ha₁ ha₂ ha₃

/-- **Pliss's cubic Abel equation theorem (`a₀ > 0`).**
The scalar cubic Abel equation `x'(t) = a₀(t) x³ + a₁(t) x² + a₂(t) x + a₃(t)` with continuous
coefficients on `[0, p]` and `a₀(t) > 0` on `(0, p)` has at most three `p`-periodic solutions. -/
theorem encard_isPeriodicScalarODESol_abel_le_three_of_pos (hpos : ∀ t ∈ Ioo 0 p, 0 < a₀ t) :
    {x | IsPeriodicScalarODESol
      (fun t x ↦ a₀ t * x ^ 3 + a₁ t * x ^ 2 + a₂ t * x + a₃ t) p x}.encard ≤ 3 := by
  obtain ⟨hf_cont, hfx_cont, hfx, hfxx, hfxxx⟩ := abel_derivs_and_cont ha₀ ha₁ ha₂ ha₃
  exact encard_isPeriodicScalarODESol_le_three_of_thirdDeriv_pos hp hf_cont hfx_cont
    (fun t _ x ↦ hfx t x) (fun t _ x ↦ hfxx t x) (fun t _ x ↦ hfxxx t x)
    (fun t ht _ ↦ by linarith [hpos t ht])

/-- **Pliss's cubic Abel equation theorem (`a₀ < 0`).**
The scalar cubic Abel equation `x'(t) = a₀(t) x³ + a₁(t) x² + a₂(t) x + a₃(t)` with continuous
coefficients on `[0, p]` and `a₀(t) < 0` on `(0, p)` has at most three `p`-periodic solutions. -/
theorem encard_isPeriodicScalarODESol_abel_le_three_of_neg (hneg : ∀ t ∈ Ioo 0 p, a₀ t < 0) :
    {x | IsPeriodicScalarODESol
      (fun t x ↦ a₀ t * x ^ 3 + a₁ t * x ^ 2 + a₂ t * x + a₃ t) p x}.encard ≤ 3 := by
  obtain ⟨hf_cont, hfx_cont, hfx, hfxx, hfxxx⟩ := abel_derivs_and_cont ha₀ ha₁ ha₂ ha₃
  exact encard_isPeriodicScalarODESol_le_three_of_thirdDeriv_neg hp hf_cont hfx_cont
    (fun t _ x ↦ hfx t x) (fun t _ x ↦ hfxx t x) (fun t _ x ↦ hfxxx t x)
    (fun t ht _ ↦ by linarith [hneg t ht])

end PlissAbel

/-! ### Nontrivial Saturation Witnesses and Sharpness Counterexample -/

/-- Exact saturation witness for the `≤ 2` bound on `(0, ∞)`: `y'(t) = (y - 1)(y - 2)` has
`g_yy ≡ 2 > 0` and admits exactly two positive `1`-periodic solutions (`y ≡ 1` and `y ≡ 2`),
while `y ≡ 3` is a negative witness. -/
theorem encard_isPeriodicScalarODESolOn_Ioi_quad_eq_two :
    let g : ℝ → ℝ → ℝ := fun _ y ↦ (y - 1) * (y - 2)
    {y | IsPeriodicScalarODESolOn g 1 (Ioi 0) y}.encard = 2 ∧
      ¬ IsPeriodicScalarODESolOn g 1 (Ioi 0) (fun _ ↦ 3) := by
  intro g
  have hle : {y | IsPeriodicScalarODESolOn g 1 (Ioi 0) y}.encard ≤ 2 :=
    encard_isPeriodicScalarODESolOn_le_two_of_secondDeriv_pos
      (gy := fun _ y ↦ 2 * y - 3) (gyy := fun _ _ ↦ 2) zero_lt_one (convex_Ioi 0)
      ((continuousOn_const.mul continuousOn_snd).sub continuousOn_const)
      (fun _ _ y _ ↦ (((hasDerivAt_id' y).sub_const 1).mul
        ((hasDerivAt_id' y).sub_const 2)).congr_deriv (by ring))
      (fun _ _ y _ ↦ (((hasDerivAt_id' y).const_mul (2 : ℝ)).sub_const 3).congr_deriv (by ring))
      (fun _ _ _ _ ↦ two_pos)
  have hge : (2 : ℕ∞) ≤ {y | IsPeriodicScalarODESolOn g 1 (Ioi 0) y}.encard := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl, Set.le_encard_iff_exists_fin_injective]
    let sols : Fin 2 → (ℝ → ℝ) := fun | 0 => fun _ ↦ (1 : ℝ) | 1 => fun _ ↦ (2 : ℝ)
    refine ⟨sols, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact ⟨fun _ ↦ zero_lt_one, fun t ↦ by
            simpa only [sols, g, sub_self, zero_mul] using hasDerivAt_const t (1 : ℝ), fun _ ↦ rfl⟩
      · exact ⟨fun _ ↦ two_pos, fun t ↦ by
            simpa only [sols, g, sub_self, mul_zero] using hasDerivAt_const t (2 : ℝ), fun _ ↦ rfl⟩
    · have h0 := congrFun hij 0
      fin_cases i <;> fin_cases j <;> dsimp only [sols] at h0 <;> first | rfl | norm_num at h0
  refine ⟨le_antisymm hle hge, fun h3 ↦ ?_⟩
  have hd := (h3.hasDerivAt 0).unique (hasDerivAt_const (0 : ℝ) (3 : ℝ))
  norm_num [g] at hd

/-- Exact saturation witness for the `≤ 3` bound on `ℝ`: `x'(t) = x (x - 1) (x - 2)` has
`f_xxx ≡ 6 > 0` and admits exactly three `1`-periodic solutions (`0`, `1`, `2`), while `x(t) = t`
fails closure. -/
theorem encard_isPeriodicScalarODESol_cubic_eq_three :
    let f : ℝ → ℝ → ℝ := fun _ x ↦ x * (x - 1) * (x - 2)
    {x | IsPeriodicScalarODESol f 1 x}.encard = 3 ∧
      ¬ IsClosedScalarODESol f 1 (fun t ↦ t) := by
  intro f
  have hle : {x | IsPeriodicScalarODESol f 1 x}.encard ≤ 3 := by
    rw [show f = fun _ x ↦ 1 * x ^ 3 + (-3) * x ^ 2 + 2 * x + 0 from
      funext fun _ ↦ funext fun x ↦ by dsimp only [f]; ring]
    exact encard_isPeriodicScalarODESol_abel_le_three_of_pos zero_lt_one
      continuousOn_const continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ ↦ zero_lt_one)
  have hge : (3 : ℕ∞) ≤ {x | IsPeriodicScalarODESol f 1 x}.encard := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) by rfl, Set.le_encard_iff_exists_fin_injective]
    let sols : Fin 3 → (ℝ → ℝ) := fun
      | 0 => fun _ ↦ (0 : ℝ) | 1 => fun _ ↦ (1 : ℝ) | 2 => fun _ ↦ (2 : ℝ)
    refine ⟨sols, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hconst : ∀ c : ℝ, c * (c - 1) * (c - 2) = 0 →
          IsPeriodicScalarODESol f 1 (fun _ ↦ c) := fun c hc ↦
        isPeriodicScalarODESol_iff.mpr
          ⟨fun t ↦ by simpa only [f, hc] using hasDerivAt_const t c, fun _ ↦ rfl⟩
      fin_cases i <;> exact hconst _ (by norm_num)
    · have h0 := congrFun hij 0
      fin_cases i <;> fin_cases j <;> dsimp only [sols] at h0 <;> first | rfl | norm_num at h0
  exact ⟨le_antisymm hle hge, fun hcl ↦ by have h10 := hcl.endpoint_eq; norm_num at h10⟩

/-- Sharpness counterexample: dropping the strict sign hypothesis on `g_yy` or `f_xxx` allows
`x'(t) = 0` to admit uncountably many `1`-periodic solutions (every constant function `t ↦ c`), so
its periodic solution set has infinite cardinality `⊤`. -/
theorem encard_isPeriodicScalarODESol_zero_eq_top :
    {x | IsPeriodicScalarODESol (fun _ _ ↦ (0 : ℝ)) 1 x}.encard = ⊤ :=
  (Set.infinite_of_injective_forall_mem (f := fun c : ℝ ↦ fun _ : ℝ ↦ c)
    (fun _ _ hab ↦ congrFun hab 0) fun c ↦
      show IsPeriodicScalarODESol (fun _ _ ↦ (0 : ℝ)) 1 (fun _ ↦ c) from
        isPeriodicScalarODESol_iff.mpr ⟨fun t ↦ hasDerivAt_const t c, fun _ ↦ rfl⟩).encard_eq

end ODE

end
