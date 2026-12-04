module

public import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hestenes–Powell and Rockafellar Augmented Lagrangian Duality

Foundational non-differentiable duality theory for the Hestenes–Powell equality augmented
Lagrangian and Rockafellar's quadratic-slack inequality augmented Lagrangian over an arbitrary
domain `S : Set X` and real-valued objective and constraint maps `f h g : X → ℝ`:

1. **Hestenes–Powell equality augmented Lagrangian and dual**:
   `Optimization.hestenesAugLag`, `Optimization.hestenesDual`, quadratic penalty equivalence on the
   feasible set (`Optimization.isMinOn_feasible_iff_isMinOn_quadPenalty`), weak duality
   (`Optimization.hestenesDual_le_of_feasible`), concavity in `lam` and `rho` and monotonicity in
   `rho` (`Optimization.concaveOn_hestenesDual_left`, `Optimization.concaveOn_hestenesDual_right`,
   `Optimization.monotoneOn_hestenesDual_right`), supergradient characterization
   (`Optimization.isSupergradient_hestenesDual_of_isMinOn`), exact penalization under quadratic or
   linear-quadratic growth and on finite sets (`Optimization.hestenesDual_eq_of_quadGrowth`,
   `Optimization.hestenesDual_eq_of_nonneg_linQuadGrowth`,
   `Optimization.exists_hestenesDual_exact_of_finite`), and nonnegative-constraint dual
   monotonicity, supremum equality, interior CQ failure, and conditional multiplier sign
   (`Optimization.monotone_hestenesDual_of_nonneg`, `Optimization.sSup_hestenesDual_Ici_eq_range`,
   `Optimization.fderiv_eq_zero_of_eventually_nonneg`,
   `Optimization.nonneg_of_feasible_le_hestenesDual`,
   `Optimization.pos_of_feasible_le_hestenesDual`).
2. **Rockafellar inequality augmented Lagrangian and dual**:
   `Optimization.rockafellarAugLag`, `Optimization.rockafellarDual`, closed-form max-square
   representation (`Optimization.rockafellarAugLag_eq_max`), exact quadratic slack minimization
   (`Optimization.rockafellarAugLag_le_hestenesAugLag_slack`,
   `Optimization.hestenesAugLag_slack_eq_rockafellarAugLag_iff`,
   `Optimization.sInf_hestenesAugLag_slack_eq_rockafellarAugLag`,
   `Optimization.rockafellarDual_eq_hestenesDual_slack`), weak duality
   (`Optimization.rockafellarDual_le_of_feasible`), concavity in `lam` and monotonicity in `rho > 0`
   (`Optimization.concaveOn_rockafellarDual_left`,
   `Optimization.monotoneOn_rockafellarDual_right`), supergradient and multiplier update identities
   (`Optimization.isSupergradient_rockafellarDual_of_isMinOn`,
   `Optimization.rockafellarMultiplierUpdate_eq_max`), and finite-set exact penalization and
   calmness theorems (`Optimization.exists_rockafellarDual_eq_of_finite`,
   `Optimization.exists_rockafellarDual_pos_mul_of_finite`,
   `Optimization.rockafellarDual_eq_of_calmness`).
3. **Unconditional sharpness and counterexample witnesses**:
   `Optimization.exists_hestenesDual_strict_gap_compact_Icc`,
   `Optimization.exists_hestenesDual_neg_multiplier_optimal_fin_two`, and
   `Optimization.exists_rockafellarDual_gap_small_rho_exact_large_rho_fin_three`.

## Main declarations

- `Optimization.hestenesAugLag`, `Optimization.hestenesDual`,
  `Optimization.isMinOn_feasible_iff_isMinOn_quadPenalty`,
  `Optimization.isMinOn_hestenesAugLag_feasible_iff`,
  `Optimization.isMinOn_feasible_of_isMinOn_hestenesAugLag`,
  `Optimization.hestenesDual_le_of_feasible`, `Optimization.concaveOn_hestenesDual`,
  `Optimization.concaveOn_hestenesDual_left`, `Optimization.concaveOn_hestenesDual_right`,
  `Optimization.monotoneOn_hestenesDual_right`,
  `Optimization.isSupergradient_hestenesDual_of_isMinOn`,
  `Optimization.hestenesDual_eq_of_quadGrowth`,
  `Optimization.hestenesDual_eq_of_nonneg_linQuadGrowth`,
  `Optimization.exists_quadGrowth_of_finite`,
  `Optimization.exists_hestenesDual_exact_of_finite`,
  `Optimization.monotone_hestenesDual_of_nonneg`, `Optimization.sSup_hestenesDual_Ici_eq_range`,
  `Optimization.fderiv_eq_zero_of_eventually_nonneg`,
  `Optimization.nonneg_of_feasible_le_hestenesDual`,
  `Optimization.pos_of_feasible_le_hestenesDual`.
- `Optimization.rockafellarAugLag`, `Optimization.rockafellarAugLag_eq_max`,
  `Optimization.rockafellarAugLag_le_hestenesAugLag_slack`,
  `Optimization.hestenesAugLag_slack_eq_rockafellarAugLag_iff`,
  `Optimization.isMinOn_hestenesAugLag_slack_iff`, `Optimization.hestenesAugLag_slack_sqrt_eq`,
  `Optimization.sInf_hestenesAugLag_slack_eq_rockafellarAugLag`,
  `Optimization.rockafellarDual`, `Optimization.rockafellarDual_eq_hestenesDual_slack`,
  `Optimization.rockafellarDual_le_of_feasible`, `Optimization.concaveOn_rockafellarDual_left`,
  `Optimization.monotoneOn_rockafellarDual_right`,
  `Optimization.isSupergradient_rockafellarDual_of_isMinOn`,
  `Optimization.isSupergradient_rockafellarDual_max_of_isMinOn`,
  `Optimization.rockafellarMultiplierUpdate_eq_max`,
  `Optimization.rockafellarMultiplierUpdate_nonneg`,
  `Optimization.exists_rockafellarDual_eq_of_finite`,
  `Optimization.exists_rockafellarDual_pos_mul_of_finite`,
  `Optimization.rockafellarDual_eq_of_quadGrowth`, `Optimization.rockafellarDual_eq_of_calmness`,
  `Optimization.rockafellarDual_eq_of_nonneg_calmness`,
  `Optimization.rockafellarDual_eq_of_interior_gap`.
- `Optimization.exists_hestenesDual_strict_gap_compact_Icc`,
  `Optimization.exists_hestenesDual_neg_multiplier_optimal_fin_two`,
  `Optimization.exists_rockafellarDual_gap_small_rho_exact_large_rho_fin_three`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### 1. Hestenes–Powell Equality Augmented Lagrangian and Dual -/

section HestenesPowell

section Definitions

variable {X : Type*}

/-- Hestenes–Powell equality augmented Lagrangian `f x + lam * h x + (rho / 2) * h x ^ 2`. -/
noncomputable def hestenesAugLag (f h : X → ℝ) (lam rho : ℝ) (x : X) : ℝ :=
  f x + lam * h x + (rho / 2) * h x ^ 2

lemma hestenesAugLag_def (f h : X → ℝ) (lam rho : ℝ) (x : X) :
    hestenesAugLag f h lam rho x = f x + lam * h x + (rho / 2) * h x ^ 2 := rfl

@[simp, grind =] lemma hestenesAugLag_apply (f h : X → ℝ) (lam rho : ℝ) (x : X) :
    hestenesAugLag f h lam rho x = f x + lam * h x + (rho / 2) * h x ^ 2 := rfl

/-- On any feasible point `x` satisfying `h x = 0`, `hestenesAugLag` collapses to `f x`. -/
theorem hestenesAugLag_feasible_eq (f h : X → ℝ) (lam rho : ℝ) {x : X}
    (hx : h x = 0) :
    hestenesAugLag f h lam rho x = f x := by
  simp [hestenesAugLag_apply, hx]

/-- Hestenes–Powell augmented Lagrangian dual function
`sInf ((fun x ↦ hestenesAugLag f h lam rho x) '' S)`. -/
noncomputable def hestenesDual (f h : X → ℝ) (S : Set X) (lam rho : ℝ) : ℝ :=
  sInf ((fun x ↦ hestenesAugLag f h lam rho x) '' S)

lemma hestenesDual_def (f h : X → ℝ) (S : Set X) (lam rho : ℝ) :
    hestenesDual f h S lam rho = sInf ((fun x ↦ hestenesAugLag f h lam rho x) '' S) := rfl

@[simp, grind =] lemma hestenesDual_apply (f h : X → ℝ) (S : Set X) (lam rho : ℝ) :
    hestenesDual f h S lam rho = sInf ((fun x ↦ hestenesAugLag f h lam rho x) '' S) := rfl

/-- Upper bound on `hestenesDual` from any `x ∈ S` when bounded below on `S`. -/
theorem hestenesDual_le_of_mem {f h : X → ℝ} {S : Set X} {lam rho : ℝ}
    (hBdd : BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S))
    {x : X} (hx : x ∈ S) :
    hestenesDual f h S lam rho ≤ hestenesAugLag f h lam rho x :=
  csInf_le hBdd ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `hestenesDual` when `S` is nonempty and bounded below. -/
theorem le_hestenesDual_iff (f h : X → ℝ) {S : Set X} (hS : S.Nonempty) (lam rho c : ℝ)
    (hBdd : BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    c ≤ hestenesDual f h S lam rho ↔ ∀ x ∈ S, c ≤ hestenesAugLag f h lam rho x := by
  rw [hestenesDual_apply, le_csInf_iff hBdd (hS.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end Definitions

section DualityAndConcavity

variable {X : Type*}

/-- Quadratic penalty equivalence on `{x ∈ S | h x = 0}`: minimizing `f` is equivalent to
minimizing `f x + (rho / 2) * h x ^ 2`. -/
theorem isMinOn_feasible_iff_isMinOn_quadPenalty (f h : X → ℝ) (S : Set X) (rho : ℝ)
    {xStar : X} (hxStar : h xStar = 0) :
    IsMinOn f {x ∈ S | h x = 0} xStar ↔
      IsMinOn (fun x ↦ f x + (rho / 2) * h x ^ 2) {x ∈ S | h x = 0} xStar := by
  refine ⟨fun hMin x hx ↦ ?_, fun hMin x hx ↦ ?_⟩
  · change f xStar + (rho / 2) * h xStar ^ 2 ≤ f x + (rho / 2) * h x ^ 2
    rw [hxStar, hx.2]
    simpa using hMin hx
  · have hLe : f xStar + (rho / 2) * h xStar ^ 2 ≤ f x + (rho / 2) * h x ^ 2 := hMin hx
    rw [hxStar, hx.2] at hLe
    simpa using hLe

/-- Generalized penalty equivalence on `{x ∈ S | h x = 0}` for any `lam` and `rho`. -/
theorem isMinOn_hestenesAugLag_feasible_iff (f h : X → ℝ) (S : Set X) (lam rho : ℝ)
    {xStar : X} (hxStar : h xStar = 0) :
    IsMinOn f {x ∈ S | h x = 0} xStar ↔
      IsMinOn (hestenesAugLag f h lam rho) {x ∈ S | h x = 0} xStar := by
  refine ⟨fun hMin x hx ↦ ?_, fun hMin x hx ↦ ?_⟩
  · change hestenesAugLag f h lam rho xStar ≤ hestenesAugLag f h lam rho x
    rw [hestenesAugLag_feasible_eq f h lam rho hxStar,
      hestenesAugLag_feasible_eq f h lam rho hx.2]
    exact hMin hx
  · have hLe : hestenesAugLag f h lam rho xStar ≤ hestenesAugLag f h lam rho x := hMin hx
    rwa [hestenesAugLag_feasible_eq f h lam rho hxStar,
      hestenesAugLag_feasible_eq f h lam rho hx.2] at hLe

/-- Any minimizer of `hestenesAugLag f h lam rho` over `S` that is feasible (`h xStar = 0`)
minimizes `f` on `{x ∈ S | h x = 0}`. -/
theorem isMinOn_feasible_of_isMinOn_hestenesAugLag {f h : X → ℝ} {S : Set X} {lam rho : ℝ}
    {xStar : X} (hMin : IsMinOn (hestenesAugLag f h lam rho) S xStar) (hxStar : h xStar = 0) :
    IsMinOn f {x ∈ S | h x = 0} xStar := by
  intro x hx
  have hLe : hestenesAugLag f h lam rho xStar ≤ hestenesAugLag f h lam rho x := hMin hx.1
  rwa [hestenesAugLag_feasible_eq f h lam rho hx.2,
    hestenesAugLag_feasible_eq f h lam rho hxStar] at hLe

/-- Weak duality for the Hestenes–Powell dual at any feasible point `x ∈ S` with `h x = 0`. -/
theorem hestenesDual_le_of_feasible {f h : X → ℝ} {S : Set X} {lam rho : ℝ}
    (hBdd : BddBelow ((fun y ↦ hestenesAugLag f h lam rho y) '' S))
    {x : X} (hxS : x ∈ S) (hxEq : h x = 0) :
    hestenesDual f h S lam rho ≤ f x :=
  (hestenesDual_le_of_mem hBdd hxS).trans_eq (hestenesAugLag_feasible_eq f h lam rho hxEq)

/-- Weak duality against the primal infimum over `{x ∈ S | h x = 0}` when nonempty. -/
theorem hestenesDual_le_sInf_feasible {f h : X → ℝ} {S : Set X} {lam rho : ℝ}
    (hBdd : BddBelow ((fun y ↦ hestenesAugLag f h lam rho y) '' S))
    (hFeas : {x ∈ S | h x = 0}.Nonempty) :
    hestenesDual f h S lam rho ≤ sInf (f '' {x ∈ S | h x = 0}) := by
  refine le_csInf (hFeas.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hestenesDual_le_of_feasible hBdd hx.1 hx.2

/-- Joint concavity of `(lam, rho) ↦ hestenesDual f h S lam rho` on any convex set `Ω` where
the augmented Lagrangian is bounded below on `S`, provided `S` is nonempty. -/
theorem concaveOn_hestenesDual {f h : X → ℝ} {S : Set X} (hS : S.Nonempty)
    {Ω : Set (ℝ × ℝ)} (hΩ : Convex ℝ Ω)
    (hBdd : ∀ p ∈ Ω, BddBelow ((fun x ↦ hestenesAugLag f h p.1 p.2 x) '' S)) :
    ConcaveOn ℝ Ω (fun p : ℝ × ℝ ↦ hestenesDual f h S p.1 p.2) := by
  refine ⟨hΩ, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp : (a * p₁.1 + b * p₂.1, a * p₁.2 + b * p₂.2) ∈ Ω := by
    have hMem := hΩ hp₁ hp₂ ha hb hab
    rwa [show a • p₁ + b • p₂ = (a * p₁.1 + b * p₂.1, a * p₁.2 + b * p₂.2) by
      ext <;> simp [smul_eq_mul]] at hMem
  change a * hestenesDual f h S p₁.1 p₁.2 + b * hestenesDual f h S p₂.1 p₂.2 ≤
    sInf ((fun x ↦ hestenesAugLag f h (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) x) '' S)
  rw [le_csInf_iff (hBdd _ hp) (hS.image _)]
  rintro _ ⟨x, hxS, rfl⟩
  have h1 := hestenesDual_le_of_mem (hBdd p₁ hp₁) hxS
  have h2 := hestenesDual_le_of_mem (hBdd p₂ hp₂) hxS
  have hAff :
      hestenesAugLag f h (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) x =
        a * hestenesAugLag f h p₁.1 p₁.2 x + b * hestenesAugLag f h p₂.1 p₂.2 x := by
    simp only [hestenesAugLag_apply]
    have hF : f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
    calc
      f x + (a * p₁.1 + b * p₂.1) * h x + (a * p₁.2 + b * p₂.2) / 2 * h x ^ 2
          = (a * f x + b * f x) + (a * p₁.1 + b * p₂.1) * h x +
              (a * p₁.2 + b * p₂.2) / 2 * h x ^ 2 := by rw [← hF]
      _ = a * (f x + p₁.1 * h x + p₁.2 / 2 * h x ^ 2) +
            b * (f x + p₂.1 * h x + p₂.2 / 2 * h x ^ 2) := by ring
  dsimp only
  rw [hAff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Concavity of `lam ↦ hestenesDual f h S lam rho` on any convex set `Ω ⊆ ℝ`. -/
theorem concaveOn_hestenesDual_left_on {f h : X → ℝ} {S : Set X} (hS : S.Nonempty) (rho : ℝ)
    {Ω : Set ℝ} (hΩ : Convex ℝ Ω)
    (hBdd : ∀ lam ∈ Ω, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    ConcaveOn ℝ Ω (fun lam ↦ hestenesDual f h S lam rho) := by
  have hJoint := concaveOn_hestenesDual hS (hΩ.prod (convex_singleton rho))
    (fun p hp ↦ by rw [hp.2]; exact hBdd p.1 hp.1)
  refine ⟨hΩ, fun lam₁ h₁ lam₂ h₂ a b ha hb hab ↦ ?_⟩
  have hStep := hJoint.2 (x := (lam₁, rho)) ⟨h₁, rfl⟩ (y := (lam₂, rho)) ⟨h₂, rfl⟩ ha hb hab
  simpa [smul_eq_mul, ← add_mul, hab, one_mul] using hStep

/-- Global concavity of `lam ↦ hestenesDual f h S lam rho` on `Set.univ`. -/
theorem concaveOn_hestenesDual_left {f h : X → ℝ} {S : Set X} (hS : S.Nonempty) (rho : ℝ)
    (hBdd : ∀ lam : ℝ, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    ConcaveOn ℝ Set.univ (fun lam ↦ hestenesDual f h S lam rho) :=
  concaveOn_hestenesDual_left_on hS rho convex_univ (fun lam _ ↦ hBdd lam)

/-- Concavity of `rho ↦ hestenesDual f h S lam rho` on any convex set `Ω ⊆ ℝ`. -/
theorem concaveOn_hestenesDual_right {f h : X → ℝ} {S : Set X} (hS : S.Nonempty) (lam : ℝ)
    {Ω : Set ℝ} (hΩ : Convex ℝ Ω)
    (hBdd : ∀ rho ∈ Ω, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    ConcaveOn ℝ Ω (fun rho ↦ hestenesDual f h S lam rho) := by
  have hJoint := concaveOn_hestenesDual hS ((convex_singleton lam).prod hΩ)
    (fun p hp ↦ by rw [hp.1]; exact hBdd p.2 hp.2)
  refine ⟨hΩ, fun rho₁ h₁ rho₂ h₂ a b ha hb hab ↦ ?_⟩
  have hStep := hJoint.2 (x := (lam, rho₁)) ⟨rfl, h₁⟩ (y := (lam, rho₂)) ⟨rfl, h₂⟩ ha hb hab
  simpa [smul_eq_mul, ← add_mul, hab, one_mul] using hStep

/-- Pairwise monotonicity of `hestenesDual` in `rho` when bounded below at `rho₁`. -/
theorem hestenesDual_le_hestenesDual_of_le {f h : X → ℝ} {S : Set X} (hS : S.Nonempty)
    (lam : ℝ) {rho₁ rho₂ : ℝ}
    (hBdd : BddBelow ((fun x ↦ hestenesAugLag f h lam rho₁ x) '' S))
    (hle : rho₁ ≤ rho₂) :
    hestenesDual f h S lam rho₁ ≤ hestenesDual f h S lam rho₂ := by
  rw [hestenesDual_apply, hestenesDual_apply]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨x, hxS, rfl⟩
  have hPt : hestenesAugLag f h lam rho₁ x ≤ hestenesAugLag f h lam rho₂ x := by
    simp only [hestenesAugLag_apply]
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle zero_le_two)
      (sq_nonneg (h x))]
  exact (csInf_le hBdd ⟨x, hxS, rfl⟩).trans hPt

/-- Monotonicity of `rho ↦ hestenesDual f h S lam rho` on any set `Ω ⊆ ℝ` where bounded below. -/
theorem monotoneOn_hestenesDual_right {f h : X → ℝ} {S : Set X} (hS : S.Nonempty) (lam : ℝ)
    (Ω : Set ℝ) (hBdd : ∀ rho ∈ Ω, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    MonotoneOn (fun rho ↦ hestenesDual f h S lam rho) Ω :=
  fun rho₁ h₁ _ _ hle ↦ hestenesDual_le_hestenesDual_of_le hS lam (hBdd rho₁ h₁) hle

/-- Evaluation of `hestenesDual` from a minimizer `x0 ∈ S` of `hestenesAugLag f h lam0 rho`. -/
theorem hestenesDual_eq_of_isMinOn {f h : X → ℝ} {S : Set X} {lam0 rho : ℝ} {x0 : X}
    (hx0 : x0 ∈ S) (hMin : IsMinOn (hestenesAugLag f h lam0 rho) S x0) :
    hestenesDual f h S lam0 rho = hestenesAugLag f h lam0 rho x0 := by
  have hBdd : BddBelow ((fun x ↦ hestenesAugLag f h lam0 rho x) '' S) :=
    ⟨hestenesAugLag f h lam0 rho x0, by rintro _ ⟨x, hx, rfl⟩; exact hMin hx⟩
  refine le_antisymm (hestenesDual_le_of_mem hBdd hx0) ?_
  rw [hestenesDual_apply]
  refine le_csInf ⟨hestenesAugLag f h lam0 rho x0, x0, hx0, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hMin hx

/-- Supergradient characterization of the Hestenes–Powell dual function: if `x0 ∈ S` minimizes
`hestenesAugLag f h lam0 rho` over `S` and `hestenesAugLag` is bounded below on `S` for all
`lam : ℝ`, then `h x0` is a concave supergradient of `lam ↦ hestenesDual f h S lam rho` at
`lam0`. -/
theorem isSupergradient_hestenesDual_of_isMinOn {f h : X → ℝ} {S : Set X} {lam0 rho : ℝ}
    {x0 : X} (hx0 : x0 ∈ S) (hMin : IsMinOn (hestenesAugLag f h lam0 rho) S x0)
    (hBdd : ∀ lam : ℝ, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    PaperLib.Optimization.IsSupergradient (fun lam ↦ hestenesDual f h S lam rho) lam0 (h x0) := by
  rw [PaperLib.Optimization.isSupergradient_iff]
  intro lam
  have hLe := hestenesDual_le_of_mem (hBdd lam) hx0
  have hEq := hestenesDual_eq_of_isMinOn hx0 hMin
  have hIn : ⟪h x0, lam - lam0⟫_ℝ = h x0 * (lam - lam0) := by
    simp [RCLike.inner_apply, mul_comm]
  rw [hEq, hIn]
  simp only [hestenesAugLag_apply] at hLe ⊢
  linarith

/-- Finite-set version of `isSupergradient_hestenesDual_of_isMinOn`. -/
theorem isSupergradient_hestenesDual_of_isMinOn_of_finite {f h : X → ℝ} {S : Set X}
    (hFin : S.Finite) {lam0 rho : ℝ} {x0 : X} (hx0 : x0 ∈ S)
    (hMin : IsMinOn (hestenesAugLag f h lam0 rho) S x0) :
    PaperLib.Optimization.IsSupergradient (fun lam ↦ hestenesDual f h S lam rho) lam0 (h x0) :=
  isSupergradient_hestenesDual_of_isMinOn hx0 hMin fun lam ↦
    (hFin.image (fun x ↦ hestenesAugLag f h lam rho x)).bddBelow

end DualityAndConcavity

section ExactPenalization

variable {X : Type*}

/-- Zero duality gap and exact penalization under quadratic growth `f xStar - f x ≤ M * h x ^ 2`
on `S`: for `lam = 0` and every `rho ≥ 2 * M`, `xStar` minimizes `hestenesAugLag f h 0 rho` on
`S` and `hestenesDual f h S 0 rho = f xStar`. -/
theorem hestenesDual_eq_of_quadGrowth {f h : X → ℝ} {S : Set X} {xStar : X} {M rho : ℝ}
    (hxStar : xStar ∈ S) (hhStar : h xStar = 0)
    (hGrowth : ∀ x ∈ S, f xStar - f x ≤ M * h x ^ 2) (hRho : 2 * M ≤ rho) :
    IsMinOn (hestenesAugLag f h 0 rho) S xStar ∧ hestenesDual f h S 0 rho = f xStar := by
  have hMin : IsMinOn (hestenesAugLag f h 0 rho) S xStar := by
    intro x hx
    change hestenesAugLag f h 0 rho xStar ≤ hestenesAugLag f h 0 rho x
    rw [hestenesAugLag_feasible_eq f h 0 rho hhStar, hestenesAugLag_apply, zero_mul, add_zero]
    have h1 := hGrowth x hx
    have h2 : M * h x ^ 2 ≤ (rho / 2) * h x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (h x))
    linarith
  exact ⟨hMin, by
    rw [hestenesDual_eq_of_isMinOn hxStar hMin, hestenesAugLag_feasible_eq f h 0 rho hhStar]⟩

/-- Zero duality gap and exact penalization under a nonnegative constraint `0 ≤ h x` on `S` and
linear-quadratic growth `f xStar - f x ≤ C * h x + M * h x ^ 2`. -/
theorem hestenesDual_eq_of_nonneg_linQuadGrowth {f h : X → ℝ} {S : Set X} {xStar : X}
    {C M lam rho : ℝ} (hxStar : xStar ∈ S) (hhStar : h xStar = 0)
    (hNonneg : ∀ x ∈ S, 0 ≤ h x)
    (hGrowth : ∀ x ∈ S, f xStar - f x ≤ C * h x + M * h x ^ 2)
    (hLam : C ≤ lam) (hRho : 2 * M ≤ rho) :
    IsMinOn (hestenesAugLag f h lam rho) S xStar ∧ hestenesDual f h S lam rho = f xStar := by
  have hMin : IsMinOn (hestenesAugLag f h lam rho) S xStar := by
    intro x hx
    change hestenesAugLag f h lam rho xStar ≤ hestenesAugLag f h lam rho x
    rw [hestenesAugLag_feasible_eq f h lam rho hhStar, hestenesAugLag_apply]
    have h1 := hGrowth x hx
    have h2 : C * h x ≤ lam * h x := mul_le_mul_of_nonneg_right hLam (hNonneg x hx)
    have h3 : M * h x ^ 2 ≤ (rho / 2) * h x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (h x))
    linarith
  exact ⟨hMin, by
    rw [hestenesDual_eq_of_isMinOn hxStar hMin, hestenesAugLag_feasible_eq f h lam rho hhStar]⟩

/-- On any finite set `S`, any constrained minimizer `xStar` of `f` on `{x ∈ S | h x = 0}`
automatically satisfies a global quadratic growth bound `f xStar - f x ≤ M * h x ^ 2` (`0 ≤ M`). -/
theorem exists_quadGrowth_of_finite {f h : X → ℝ} {S : Set X} (hFin : S.Finite) {xStar : X}
    (hMin : IsMinOn f {x ∈ S | h x = 0} xStar) :
    ∃ M ≥ 0, ∀ x ∈ S, f xStar - f x ≤ M * h x ^ 2 := by
  classical
  let M : ℝ := ∑ x ∈ hFin.toFinset, if h x = 0 then 0 else max 0 ((f xStar - f x) / h x ^ 2)
  have hTermNonneg : ∀ x : X,
      0 ≤ (if h x = 0 then (0 : ℝ) else max 0 ((f xStar - f x) / h x ^ 2)) := by
    intro x
    split_ifs
    · exact le_rfl
    · exact le_max_left 0 _
  refine ⟨M, Finset.sum_nonneg fun x _ ↦ hTermNonneg x, fun x hxS ↦ ?_⟩
  by_cases hh : h x = 0
  · have hLe : f xStar ≤ f x := hMin ⟨hxS, hh⟩
    simp [hh]
    linarith
  · have hSingle :
        (if h x = 0 then (0 : ℝ) else max 0 ((f xStar - f x) / h x ^ 2)) ≤ M :=
      Finset.single_le_sum (fun y _ ↦ hTermNonneg y) (hFin.mem_toFinset.mpr hxS)
    split_ifs at hSingle
    exact (div_le_iff₀ (sq_pos_of_ne_zero hh)).mp ((le_max_right 0 _).trans hSingle)

/-- Exact penalization on a finite set `S`: if `xStar ∈ S`, `h xStar = 0`, and `xStar` minimizes
`f` on `{x ∈ S | h x = 0}`, then there exists `rhoStar ≥ 0` such that for all `rho ≥ rhoStar`,
`xStar` minimizes `hestenesAugLag f h 0 rho` on `S` and `hestenesDual f h S 0 rho = f xStar`. -/
theorem exists_hestenesDual_exact_of_finite {f h : X → ℝ} {S : Set X} (hFin : S.Finite)
    {xStar : X} (hxStar : xStar ∈ S) (hhStar : h xStar = 0)
    (hMin : IsMinOn f {x ∈ S | h x = 0} xStar) :
    ∃ rhoStar ≥ 0, ∀ rho ≥ rhoStar,
      IsMinOn (hestenesAugLag f h 0 rho) S xStar ∧ hestenesDual f h S 0 rho = f xStar := by
  obtain ⟨M, hM, hGrowth⟩ := exists_quadGrowth_of_finite hFin hMin
  exact ⟨2 * M, by linarith,
    fun rho hRho ↦ hestenesDual_eq_of_quadGrowth hxStar hhStar hGrowth hRho⟩

end ExactPenalization

section NonnegativeConstraint

variable {X : Type*}

/-- Monotonicity of `lam ↦ hestenesDual f h S lam rho` on `Ω` when `0 ≤ h` on `S`. -/
theorem monotoneOn_hestenesDual_of_nonneg {f h : X → ℝ} {S : Set X} (hS : S.Nonempty) (rho : ℝ)
    (hNonneg : ∀ x ∈ S, 0 ≤ h x) (Ω : Set ℝ)
    (hBdd : ∀ lam ∈ Ω, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    MonotoneOn (fun lam ↦ hestenesDual f h S lam rho) Ω := by
  intro lam₁ h₁ lam₂ _ hle
  dsimp only
  rw [hestenesDual_apply, hestenesDual_apply]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨x, hxS, rfl⟩
  have hPt : hestenesAugLag f h lam₁ rho x ≤ hestenesAugLag f h lam₂ rho x := by
    simp only [hestenesAugLag_apply]
    linarith [mul_le_mul_of_nonneg_right hle (hNonneg x hxS)]
  exact (csInf_le (hBdd lam₁ h₁) ⟨x, hxS, rfl⟩).trans hPt

/-- Global monotonicity of `lam ↦ hestenesDual f h S lam rho` when `0 ≤ h` on `S`. -/
theorem monotone_hestenesDual_of_nonneg {f h : X → ℝ} {S : Set X} (hS : S.Nonempty) (rho : ℝ)
    (hNonneg : ∀ x ∈ S, 0 ≤ h x)
    (hBdd : ∀ lam : ℝ, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    Monotone (fun lam ↦ hestenesDual f h S lam rho) :=
  monotoneOn_univ.mp (monotoneOn_hestenesDual_of_nonneg hS rho hNonneg Set.univ fun l _ ↦ hBdd l)

/-- For nonnegative constraints `0 ≤ h x` on `S`, restricting the dual supremum to `lam ≥ 0`
does not change its value whenever a feasible point `xStar ∈ S` exists and `hestenesAugLag` is
bounded below on `S` for all `lam`. -/
theorem sSup_hestenesDual_Ici_eq_range {f h : X → ℝ} {S : Set X} {rho : ℝ} {xStar : X}
    (hxStar : xStar ∈ S) (hhStar : h xStar = 0) (hNonneg : ∀ x ∈ S, 0 ≤ h x)
    (hBdd : ∀ lam : ℝ, BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S)) :
    sSup ((fun lam ↦ hestenesDual f h S lam rho) '' Set.Ici 0) =
      sSup (Set.range (fun lam ↦ hestenesDual f h S lam rho)) := by
  have hMono := monotone_hestenesDual_of_nonneg ⟨xStar, hxStar⟩ rho hNonneg hBdd
  have hBddRange : BddAbove (Set.range (fun lam ↦ hestenesDual f h S lam rho)) :=
    ⟨f xStar, by rintro _ ⟨lam, rfl⟩; exact hestenesDual_le_of_feasible (hBdd lam) hxStar hhStar⟩
  refine le_antisymm (csSup_le_csSup hBddRange (Set.nonempty_Ici.image _)
    (Set.image_subset_range _ _)) (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨lam, rfl⟩
  have hIciBdd : BddAbove ((fun l ↦ hestenesDual f h S l rho) '' Set.Ici 0) :=
    hBddRange.mono (Set.image_subset_range _ _)
  exact (hMono (le_max_left lam 0)).trans (le_csSup hIciBdd ⟨max lam 0, le_max_right lam 0, rfl⟩)

/-- Finite-set version of `sSup_hestenesDual_Ici_eq_range`. -/
theorem sSup_hestenesDual_Ici_eq_range_of_finite {f h : X → ℝ} {S : Set X} (hFin : S.Finite)
    {rho : ℝ} {xStar : X} (hxStar : xStar ∈ S) (hhStar : h xStar = 0)
    (hNonneg : ∀ x ∈ S, 0 ≤ h x) :
    sSup ((fun lam ↦ hestenesDual f h S lam rho) '' Set.Ici 0) =
      sSup (Set.range (fun lam ↦ hestenesDual f h S lam rho)) :=
  sSup_hestenesDual_Ici_eq_range hxStar hhStar hNonneg fun lam ↦
    (hFin.image (fun x ↦ hestenesAugLag f h lam rho x)).bddBelow

/-- Constraint qualification failure at an interior local minimum of a nonnegative constraint: if
`h : E → ℝ` satisfies `0 ≤ h x` in a neighborhood of `xStar`, `h xStar = 0`, and `h` is
differentiable at `xStar`, then `fderiv ℝ h xStar = 0`. -/
theorem fderiv_eq_zero_of_eventually_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} {xStar : E}
    (hNonneg : ∀ᶠ x in 𝓝 xStar, 0 ≤ h x) (hxStar : h xStar = 0)
    (hDiff : DifferentiableAt ℝ h xStar) :
    fderiv ℝ h xStar = 0 := by
  have hMin : IsLocalMin h xStar := by
    rw [IsLocalMin, IsMinFilter, hxStar]
    exact hNonneg
  exact hMin.hasFDerivAt_eq_zero hDiff.hasFDerivAt

/-- Conditional nonnegativity of an optimal multiplier when a point `xI ∈ S` with `0 < h xI`
beats the reference level `c` under the quadratic penalty `f xI + (rho / 2) * h xI ^ 2 ≤ c`
(in particular for a nonnegative constraint with `c = f xStar` at a feasible `xStar`). -/
theorem nonneg_of_feasible_le_hestenesDual {f h : X → ℝ} {S : Set X} {lam rho c : ℝ}
    {xI : X} (hxI : xI ∈ S) (hhI : 0 < h xI) (hQuad : f xI + (rho / 2) * h xI ^ 2 ≤ c)
    (hBdd : BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S))
    (hDual : c ≤ hestenesDual f h S lam rho) :
    0 ≤ lam := by
  have hLe := hDual.trans (hestenesDual_le_of_mem hBdd hxI)
  rw [hestenesAugLag_apply] at hLe
  exact nonneg_of_mul_nonneg_left (by linarith) hhI

/-- Strict conditional positivity of an optimal multiplier when a point `xI ∈ S` with `0 < h xI`
strictly beats `c` under the quadratic penalty `f xI + (rho / 2) * h xI ^ 2 < c`. -/
theorem pos_of_feasible_le_hestenesDual {f h : X → ℝ} {S : Set X} {lam rho c : ℝ}
    {xI : X} (hxI : xI ∈ S) (hhI : 0 < h xI) (hQuad : f xI + (rho / 2) * h xI ^ 2 < c)
    (hBdd : BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S))
    (hDual : c ≤ hestenesDual f h S lam rho) :
    0 < lam := by
  have hLe := hDual.trans (hestenesDual_le_of_mem hBdd hxI)
  rw [hestenesAugLag_apply] at hLe
  exact pos_of_mul_pos_left (by linarith) hhI.le

end NonnegativeConstraint

end HestenesPowell

/-! ### 2. Rockafellar Inequality Augmented Lagrangian and Dual -/

section RockafellarInequality

section Definitions

variable {X : Type*}

/-- Rockafellar inequality augmented Lagrangian for `g x ≤ 0` with multiplier `lam` and penalty
`rho`: equals `f x - lam ^ 2 / (2 * rho)` when `g x ≤ -(lam / rho)` and
`f x + lam * g x + (rho / 2) * g x ^ 2` otherwise. -/
noncomputable def rockafellarAugLag (f g : X → ℝ) (lam rho : ℝ) (x : X) : ℝ :=
  if g x ≤ -(lam / rho) then f x - lam ^ 2 / (2 * rho)
  else f x + lam * g x + (rho / 2) * g x ^ 2

lemma rockafellarAugLag_def (f g : X → ℝ) (lam rho : ℝ) (x : X) :
    rockafellarAugLag f g lam rho x =
      if g x ≤ -(lam / rho) then f x - lam ^ 2 / (2 * rho)
      else f x + lam * g x + (rho / 2) * g x ^ 2 := rfl

@[simp, grind =] lemma rockafellarAugLag_apply (f g : X → ℝ) (lam rho : ℝ) (x : X) :
    rockafellarAugLag f g lam rho x =
      if g x ≤ -(lam / rho) then f x - lam ^ 2 / (2 * rho)
      else f x + lam * g x + (rho / 2) * g x ^ 2 := rfl

/-- Inactive-branch evaluation of `rockafellarAugLag` when `g x ≤ -(lam / rho)`. -/
theorem rockafellarAugLag_of_le {f g : X → ℝ} {lam rho : ℝ} {x : X}
    (hx : g x ≤ -(lam / rho)) :
    rockafellarAugLag f g lam rho x = f x - lam ^ 2 / (2 * rho) := by
  rw [rockafellarAugLag_apply]
  split_ifs
  rfl

/-- Active/violated-branch evaluation of `rockafellarAugLag` when `-(lam / rho) < g x`. -/
theorem rockafellarAugLag_of_gt {f g : X → ℝ} {lam rho : ℝ} {x : X}
    (hx : -(lam / rho) < g x) :
    rockafellarAugLag f g lam rho x = f x + lam * g x + (rho / 2) * g x ^ 2 := by
  rw [rockafellarAugLag_apply]
  split_ifs with hle
  · exact absurd hx (not_lt.mpr hle)
  · rfl

/-- Exact max-square formula for `rockafellarAugLag` when `0 < rho`. -/
theorem rockafellarAugLag_eq_max {f g : X → ℝ} {lam rho : ℝ} (hrho : 0 < rho) (x : X) :
    rockafellarAugLag f g lam rho x =
      f x + ((max 0 (lam + rho * g x)) ^ 2 - lam ^ 2) / (2 * rho) := by
  have hrhoNe : rho ≠ 0 := hrho.ne'
  by_cases hle : g x ≤ -(lam / rho)
  · have hNonpos : lam + rho * g x ≤ 0 := by
      have hMul := mul_le_mul_of_nonneg_left hle hrho.le
      rw [mul_neg, mul_div_cancel₀ _ hrhoNe] at hMul
      linarith
    rw [rockafellarAugLag_of_le hle, max_eq_left hNonpos]
    ring
  · have hPos : 0 < lam + rho * g x := by
      have hMul := mul_lt_mul_of_pos_left (lt_of_not_ge hle) hrho
      rw [mul_neg, mul_div_cancel₀ _ hrhoNe] at hMul
      linarith
    rw [rockafellarAugLag_of_gt (lt_of_not_ge hle), max_eq_right hPos.le]
    field_simp [hrhoNe]
    ring

/-- Equivalent shifted-argument form `f x + lam * u + (rho / 2) * u ^ 2` with
`u = max (g x) (-(lam / rho))`. -/
theorem rockafellarAugLag_eq_max_shift (f g : X → ℝ) (lam rho : ℝ) (x : X) :
    rockafellarAugLag f g lam rho x =
      f x + lam * max (g x) (-(lam / rho)) + (rho / 2) * (max (g x) (-(lam / rho))) ^ 2 := by
  by_cases hle : g x ≤ -(lam / rho)
  · rw [rockafellarAugLag_of_le hle, max_eq_right hle]
    by_cases hrho : rho = 0
    · simp [hrho]
    · field_simp [hrho]
      ring
  · rw [rockafellarAugLag_of_gt (lt_of_not_ge hle), max_eq_left (lt_of_not_ge hle).le]

/-- At any feasible point `g x ≤ 0`, when `0 ≤ lam` and `0 < rho`, `rockafellarAugLag ≤ f x`. -/
theorem rockafellarAugLag_le_of_feasible {f g : X → ℝ} {lam rho : ℝ} (hlam : 0 ≤ lam)
    (hrho : 0 < rho) {x : X} (hx : g x ≤ 0) :
    rockafellarAugLag f g lam rho x ≤ f x := by
  rw [rockafellarAugLag_eq_max hrho]
  have h1 : lam + rho * g x ≤ lam := by nlinarith [hrho.le, hx]
  have hSqLe : (max 0 (lam + rho * g x)) ^ 2 ≤ lam ^ 2 :=
    sq_le_sq' (by linarith [le_max_left (0 : ℝ) (lam + rho * g x), hlam]) (max_le hlam h1)
  have hDivNonpos : ((max 0 (lam + rho * g x)) ^ 2 - lam ^ 2) / (2 * rho) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hSqLe) (by positivity)
  linarith

/-- Rockafellar inequality augmented Lagrangian dual function. -/
noncomputable def rockafellarDual (f g : X → ℝ) (S : Set X) (lam rho : ℝ) : ℝ :=
  sInf ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)

lemma rockafellarDual_def (f g : X → ℝ) (S : Set X) (lam rho : ℝ) :
    rockafellarDual f g S lam rho = sInf ((fun x ↦ rockafellarAugLag f g lam rho x) '' S) := rfl

@[simp, grind =] lemma rockafellarDual_apply (f g : X → ℝ) (S : Set X) (lam rho : ℝ) :
    rockafellarDual f g S lam rho = sInf ((fun x ↦ rockafellarAugLag f g lam rho x) '' S) := rfl

/-- Upper bound on `rockafellarDual` from any `x ∈ S` when bounded below on `S`. -/
theorem rockafellarDual_le_of_mem {f g : X → ℝ} {S : Set X} {lam rho : ℝ}
    (hBdd : BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S))
    {x : X} (hx : x ∈ S) :
    rockafellarDual f g S lam rho ≤ rockafellarAugLag f g lam rho x :=
  csInf_le hBdd ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `rockafellarDual` when `S` is nonempty and bounded below. -/
theorem le_rockafellarDual_iff (f g : X → ℝ) {S : Set X} (hS : S.Nonempty) (lam rho c : ℝ)
    (hBdd : BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)) :
    c ≤ rockafellarDual f g S lam rho ↔ ∀ x ∈ S, c ≤ rockafellarAugLag f g lam rho x := by
  rw [rockafellarDual_apply, le_csInf_iff hBdd (hS.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end Definitions

section SlackMinimization

variable {X : Type*}

private lemma hestenesAugLag_slack_sub_rockafellar (f g : X → ℝ) (lam : ℝ) {rho : ℝ}
    (hrho : 0 < rho) (x : X) (s : ℝ) :
    hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, s) -
      rockafellarAugLag f g lam rho x =
      (rho / 2) * (s ^ 2 - max 0 (-(lam / rho) - g x)) ^ 2 +
        rho * (max 0 (-(lam / rho) - g x) - (-(lam / rho) - g x)) *
          (s ^ 2 - max 0 (-(lam / rho) - g x)) := by
  have hrhoNe : rho ≠ 0 := hrho.ne'
  rw [hestenesAugLag_apply, rockafellarAugLag_eq_max hrho x]
  let a : ℝ := -(lam / rho) - g x
  let m : ℝ := max 0 a
  have hMaxSq : ((max 0 (lam + rho * g x)) ^ 2 - lam ^ 2) / (2 * rho) =
      (rho / 2) * (m - a) ^ 2 - lam ^ 2 / (2 * rho) := by
    by_cases ha : 0 ≤ a
    · have hm : m = a := max_eq_right ha
      have hNonpos : lam + rho * g x ≤ 0 := by
        have hMul := mul_le_mul_of_nonneg_left ha hrho.le
        simp only [a, mul_sub, mul_neg, mul_div_cancel₀ _ hrhoNe, mul_zero] at hMul
        linarith
      rw [max_eq_left hNonpos, hm, sub_self]
      ring
    · have haNeg : a < 0 := lt_of_not_ge ha
      have hm : m = 0 := max_eq_left haNeg.le
      have hPos : 0 < lam + rho * g x := by
        have hMul := mul_lt_mul_of_pos_left haNeg hrho
        simp only [a, mul_sub, mul_neg, mul_div_cancel₀ _ hrhoNe, mul_zero] at hMul
        linarith
      rw [max_eq_right hPos.le, hm, zero_sub]
      have hEq : lam + rho * g x = -rho * a := by
        simp only [a]
        field_simp [hrhoNe]
        ring
      rw [hEq]
      field_simp [hrhoNe]
  have hSlack : lam * (g x + s ^ 2) + (rho / 2) * (g x + s ^ 2) ^ 2 =
      (rho / 2) * (s ^ 2 - a) ^ 2 - lam ^ 2 / (2 * rho) := by
    have hGx : g x = -a - lam / rho := by simp only [a]; ring
    rw [hGx]
    field_simp [hrhoNe]
    ring
  change (f x + lam * (g x + s ^ 2) + (rho / 2) * (g x + s ^ 2) ^ 2) -
      (f x + ((max 0 (lam + rho * g x)) ^ 2 - lam ^ 2) / (2 * rho)) =
    (rho / 2) * (s ^ 2 - m) ^ 2 + rho * (m - a) * (s ^ 2 - m)
  rw [add_assoc (f x), hSlack, hMaxSq]
  ring

private lemma slack_cross_term_nonneg (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (gx s : ℝ) :
    0 ≤ rho * (max 0 (-(lam / rho) - gx) - (-(lam / rho) - gx)) *
      (s ^ 2 - max 0 (-(lam / rho) - gx)) := by
  by_cases ha : 0 ≤ -(lam / rho) - gx
  · rw [max_eq_right ha, sub_self, mul_zero, zero_mul]
  · have haNeg : -(lam / rho) - gx < 0 := lt_of_not_ge ha
    rw [max_eq_left haNeg.le, sub_zero]
    exact mul_nonneg (by nlinarith [hrho.le, haNeg]) (sq_nonneg s)

/-- Quadratic slack lower bound for `0 < rho`: Rockafellar's inequality augmented Lagrangian is
everywhere bounded above by the Hestenes–Powell augmented Lagrangian of the quadratic-slack
equality reformulation `g x + s ^ 2 = 0`. -/
theorem rockafellarAugLag_le_hestenesAugLag_slack (f g : X → ℝ) {lam rho : ℝ} (hrho : 0 < rho)
    (x : X) (s : ℝ) :
    rockafellarAugLag f g lam rho x ≤
      hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, s) := by
  have hDiff := hestenesAugLag_slack_sub_rockafellar f g lam hrho x s
  have hT1 : 0 ≤ (rho / 2) * (s ^ 2 - max 0 (-(lam / rho) - g x)) ^ 2 := by positivity
  have hT2 := slack_cross_term_nonneg lam hrho (g x) s
  linarith

/-- Characterization of exact slack equality: for `0 < rho`, `hestenesAugLag` for `g x + s ^ 2`
equals `rockafellarAugLag f g lam rho x` if and only if `s ^ 2 = max 0 (-(lam / rho) - g x)`. -/
theorem hestenesAugLag_slack_eq_rockafellarAugLag_iff (f g : X → ℝ) {lam rho : ℝ}
    (hrho : 0 < rho) (x : X) (s : ℝ) :
    hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, s) =
        rockafellarAugLag f g lam rho x ↔
      s ^ 2 = max 0 (-(lam / rho) - g x) := by
  constructor
  · intro hEq
    have hDiff := hestenesAugLag_slack_sub_rockafellar f g lam hrho x s
    have hT2 := slack_cross_term_nonneg lam hrho (g x) s
    have hSqZero : (rho / 2) * (s ^ 2 - max 0 (-(lam / rho) - g x)) ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hSqZero).resolve_left (half_pos hrho).ne'))
  · intro hs
    have hDiff := hestenesAugLag_slack_sub_rockafellar f g lam hrho x s
    rw [hs, sub_self] at hDiff
    linarith

/-- Explicit square-root slack witness achieving `rockafellarAugLag f g lam rho x` for `0 < rho`. -/
theorem hestenesAugLag_slack_sqrt_eq (f g : X → ℝ) {lam rho : ℝ} (hrho : 0 < rho) (x : X) :
    hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho
        (x, Real.sqrt (max 0 (-(lam / rho) - g x))) =
      rockafellarAugLag f g lam rho x :=
  (hestenesAugLag_slack_eq_rockafellarAugLag_iff f g hrho x _).mpr
    (Real.sq_sqrt (le_max_left 0 _))

/-- Global slack minimization characterization for `0 < rho`. -/
theorem isMinOn_hestenesAugLag_slack_iff (f g : X → ℝ) {lam rho : ℝ} (hrho : 0 < rho) (x : X)
    (s : ℝ) :
    IsMinOn (fun t : ℝ ↦
        hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, t))
        Set.univ s ↔
      s ^ 2 = max 0 (-(lam / rho) - g x) := by
  constructor
  · intro hMin
    have hLe : hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, s) ≤
        hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho
          (x, Real.sqrt (max 0 (-(lam / rho) - g x))) := hMin (Set.mem_univ _)
    rw [hestenesAugLag_slack_sqrt_eq f g hrho x] at hLe
    exact (hestenesAugLag_slack_eq_rockafellarAugLag_iff f g hrho x s).mp
      (le_antisymm hLe (rockafellarAugLag_le_hestenesAugLag_slack f g hrho x s))
  · intro hs t _
    change hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, s) ≤
      hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, t)
    rw [(hestenesAugLag_slack_eq_rockafellarAugLag_iff f g hrho x s).mpr hs]
    exact rockafellarAugLag_le_hestenesAugLag_slack f g hrho x t

/-- Pointwise infimum over the slack variable `s : ℝ` recovers `rockafellarAugLag f g lam rho x`
whenever `0 < rho`. -/
theorem sInf_hestenesAugLag_slack_eq_rockafellarAugLag (f g : X → ℝ) {lam rho : ℝ}
    (hrho : 0 < rho) (x : X) :
    sInf (Set.range (fun s : ℝ ↦
        hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, s))) =
      rockafellarAugLag f g lam rho x := by
  refine le_antisymm ?_ ?_
  · rw [← hestenesAugLag_slack_sqrt_eq f g hrho x]
    have hBdd : BddBelow (Set.range (fun s : ℝ ↦
        hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho (x, s))) :=
      ⟨rockafellarAugLag f g lam rho x, by
        rintro _ ⟨s, rfl⟩; exact rockafellarAugLag_le_hestenesAugLag_slack f g hrho x s⟩
    exact csInf_le hBdd ⟨Real.sqrt (max 0 (-(lam / rho) - g x)), rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    exact rockafellarAugLag_le_hestenesAugLag_slack f g hrho x s

/-- Exact transfer of `BddBelow` between `rockafellarAugLag` on `S` and the quadratic-slack
Hestenes–Powell augmented Lagrangian on `S ×ˢ Set.univ` when `0 < rho`. -/
theorem bddBelow_rockafellarAugLag_iff_slack (f g : X → ℝ) (S : Set X) {lam rho : ℝ}
    (hrho : 0 < rho) :
    BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S) ↔
      BddBelow ((fun p : X × ℝ ↦
        hestenesAugLag (fun q : X × ℝ ↦ f q.1) (fun q ↦ g q.1 + q.2 ^ 2) lam rho p) ''
        (S ×ˢ Set.univ)) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨⟨x, s⟩, ⟨hxS, _⟩, rfl⟩
    exact (hm ⟨x, hxS, rfl⟩).trans (rockafellarAugLag_le_hestenesAugLag_slack f g hrho x s)
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hxS, rfl⟩
    dsimp only
    rw [← hestenesAugLag_slack_sqrt_eq f g hrho x]
    exact hm ⟨(x, Real.sqrt (max 0 (-(lam / rho) - g x))), ⟨hxS, Set.mem_univ _⟩, rfl⟩

/-- Dual equivalence for `0 < rho`: `rockafellarDual` on `S` equals the Hestenes–Powell dual
of the quadratic-slack equality reformulation on `S ×ˢ Set.univ`. -/
theorem rockafellarDual_eq_hestenesDual_slack (f g : X → ℝ) (S : Set X) {lam rho : ℝ}
    (hrho : 0 < rho) :
    rockafellarDual f g S lam rho =
      hestenesDual (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2)
        (S ×ˢ Set.univ) lam rho := by
  by_cases hS : S.Nonempty
  · by_cases hBdd : BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)
    · have hBddSlack := (bddBelow_rockafellarAugLag_iff_slack f g S hrho).mp hBdd
      have hSlackNe : (S ×ˢ (Set.univ : Set ℝ)).Nonempty :=
        ⟨(hS.some, 0), hS.some_mem, Set.mem_univ _⟩
      refine le_antisymm ?_ ?_
      · rw [hestenesDual_apply]
        refine le_csInf (hSlackNe.image _) ?_
        rintro _ ⟨⟨x, s⟩, ⟨hxS, _⟩, rfl⟩
        exact (rockafellarDual_le_of_mem hBdd hxS).trans
          (rockafellarAugLag_le_hestenesAugLag_slack f g hrho x s)
      · rw [rockafellarDual_apply]
        refine le_csInf (hS.image _) ?_
        rintro _ ⟨x, hxS, rfl⟩
        dsimp only
        rw [← hestenesAugLag_slack_sqrt_eq f g hrho x]
        exact hestenesDual_le_of_mem hBddSlack ⟨hxS, Set.mem_univ _⟩
    · have hNotSlack : ¬ BddBelow ((fun p : X × ℝ ↦
          hestenesAugLag (fun q : X × ℝ ↦ f q.1) (fun q ↦ g q.1 + q.2 ^ 2) lam rho p) ''
          (S ×ˢ Set.univ)) := by
        rwa [← bddBelow_rockafellarAugLag_iff_slack f g S hrho]
      rw [rockafellarDual_apply, hestenesDual_apply,
        csInf_of_not_bddBelow hBdd, csInf_of_not_bddBelow hNotSlack]
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [rockafellarDual_apply, hestenesDual_apply]

end SlackMinimization

section DualityAndConcavity

variable {X : Type*}

/-- Weak duality for Rockafellar's augmented Lagrangian dual at any feasible point `x ∈ S` with
`g x ≤ 0`, when `0 ≤ lam` and `0 < rho`. -/
theorem rockafellarDual_le_of_feasible {f g : X → ℝ} {S : Set X} {lam rho : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 < rho)
    (hBdd : BddBelow ((fun y ↦ rockafellarAugLag f g lam rho y) '' S))
    {x : X} (hxS : x ∈ S) (hgx : g x ≤ 0) :
    rockafellarDual f g S lam rho ≤ f x :=
  (rockafellarDual_le_of_mem hBdd hxS).trans (rockafellarAugLag_le_of_feasible hlam hrho hgx)

/-- Weak duality against the primal infimum over `{x ∈ S | g x ≤ 0}` when nonempty. -/
theorem rockafellarDual_le_sInf_feasible {f g : X → ℝ} {S : Set X} {lam rho : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 < rho)
    (hBdd : BddBelow ((fun y ↦ rockafellarAugLag f g lam rho y) '' S))
    (hFeas : {x ∈ S | g x ≤ 0}.Nonempty) :
    rockafellarDual f g S lam rho ≤ sInf (f '' {x ∈ S | g x ≤ 0}) := by
  refine le_csInf (hFeas.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact rockafellarDual_le_of_feasible hlam hrho hBdd hx.1 hx.2

/-- Concavity of `lam ↦ rockafellarDual f g S lam rho` on any convex set `Ω ⊆ ℝ` for `0 < rho`. -/
theorem concaveOn_rockafellarDual_left_on {f g : X → ℝ} {S : Set X} (hS : S.Nonempty)
    {rho : ℝ} (hrho : 0 < rho) {Ω : Set ℝ} (hΩ : Convex ℝ Ω)
    (hBdd : ∀ lam ∈ Ω, BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)) :
    ConcaveOn ℝ Ω (fun lam ↦ rockafellarDual f g S lam rho) := by
  have hSlackNe : (S ×ˢ (Set.univ : Set ℝ)).Nonempty :=
    ⟨(hS.some, 0), hS.some_mem, Set.mem_univ _⟩
  have hBddSlack : ∀ lam ∈ Ω, BddBelow ((fun p : X × ℝ ↦
      hestenesAugLag (fun q : X × ℝ ↦ f q.1) (fun q ↦ g q.1 + q.2 ^ 2) lam rho p) ''
      (S ×ˢ Set.univ)) :=
    fun lam hlam ↦ (bddBelow_rockafellarAugLag_iff_slack f g S hrho).mp (hBdd lam hlam)
  have hConc := concaveOn_hestenesDual_left_on hSlackNe rho hΩ hBddSlack
  refine ⟨hΩ, fun lam₁ h₁ lam₂ h₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [rockafellarDual_eq_hestenesDual_slack f g S hrho,
    rockafellarDual_eq_hestenesDual_slack f g S hrho,
    rockafellarDual_eq_hestenesDual_slack f g S hrho]
  exact hConc.2 h₁ h₂ ha hb hab

/-- Global concavity of `lam ↦ rockafellarDual f g S lam rho` on `Set.univ` when `0 < rho`. -/
theorem concaveOn_rockafellarDual_left {f g : X → ℝ} {S : Set X} (hS : S.Nonempty)
    {rho : ℝ} (hrho : 0 < rho)
    (hBdd : ∀ lam : ℝ, BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)) :
    ConcaveOn ℝ Set.univ (fun lam ↦ rockafellarDual f g S lam rho) :=
  concaveOn_rockafellarDual_left_on hS hrho convex_univ fun lam _ ↦ hBdd lam

/-- Pointwise monotonicity of `rho ↦ rockafellarAugLag f g lam rho x` on `(0, ∞)`. -/
theorem rockafellarAugLag_le_rockafellarAugLag_of_le (f g : X → ℝ) (lam : ℝ)
    {rho₁ rho₂ : ℝ} (hrho₁ : 0 < rho₁) (hle : rho₁ ≤ rho₂) (x : X) :
    rockafellarAugLag f g lam rho₁ x ≤ rockafellarAugLag f g lam rho₂ x := by
  have hrho₂ : 0 < rho₂ := lt_of_lt_of_le hrho₁ hle
  let s₂ : ℝ := Real.sqrt (max 0 (-(lam / rho₂) - g x))
  have h1 := rockafellarAugLag_le_hestenesAugLag_slack (lam := lam) f g hrho₁ x s₂
  have h2 :
      hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho₁ (x, s₂) ≤
        hestenesAugLag (fun p : X × ℝ ↦ f p.1) (fun p ↦ g p.1 + p.2 ^ 2) lam rho₂ (x, s₂) := by
    simp only [hestenesAugLag_apply]
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle zero_le_two)
      (sq_nonneg (g x + s₂ ^ 2))]
  have h3 := hestenesAugLag_slack_sqrt_eq (lam := lam) f g hrho₂ x
  change _ = rockafellarAugLag f g lam rho₂ x at h3
  linarith

/-- Pairwise monotonicity of `rockafellarDual` in `rho` on `(0, ∞)` when bounded below at
`rho₁`. -/
theorem rockafellarDual_le_rockafellarDual_of_le {f g : X → ℝ} {S : Set X} (hS : S.Nonempty)
    (lam : ℝ) {rho₁ rho₂ : ℝ} (hrho₁ : 0 < rho₁)
    (hBdd : BddBelow ((fun x ↦ rockafellarAugLag f g lam rho₁ x) '' S))
    (hle : rho₁ ≤ rho₂) :
    rockafellarDual f g S lam rho₁ ≤ rockafellarDual f g S lam rho₂ := by
  rw [rockafellarDual_apply, rockafellarDual_apply]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨x, hxS, rfl⟩
  exact (csInf_le hBdd ⟨x, hxS, rfl⟩).trans
    (rockafellarAugLag_le_rockafellarAugLag_of_le f g lam hrho₁ hle x)

/-- Monotonicity of `rho ↦ rockafellarDual f g S lam rho` on `Set.Ioi 0`. -/
theorem monotoneOn_rockafellarDual_right {f g : X → ℝ} {S : Set X} (hS : S.Nonempty) (lam : ℝ)
    (hBdd : ∀ rho ∈ Set.Ioi (0 : ℝ),
      BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)) :
    MonotoneOn (fun rho ↦ rockafellarDual f g S lam rho) (Set.Ioi 0) :=
  fun rho₁ h₁ _ _ hle ↦ rockafellarDual_le_rockafellarDual_of_le hS lam h₁ (hBdd rho₁ h₁) hle

/-- Evaluation of `rockafellarDual` from a minimizer `x0 ∈ S`. -/
theorem rockafellarDual_eq_of_isMinOn {f g : X → ℝ} {S : Set X} {lam0 rho : ℝ} {x0 : X}
    (hx0 : x0 ∈ S) (hMin : IsMinOn (rockafellarAugLag f g lam0 rho) S x0) :
    rockafellarDual f g S lam0 rho = rockafellarAugLag f g lam0 rho x0 := by
  have hBdd : BddBelow ((fun x ↦ rockafellarAugLag f g lam0 rho x) '' S) :=
    ⟨rockafellarAugLag f g lam0 rho x0, by rintro _ ⟨x, hx, rfl⟩; exact hMin hx⟩
  refine le_antisymm (rockafellarDual_le_of_mem hBdd hx0) ?_
  rw [rockafellarDual_apply]
  refine le_csInf ⟨rockafellarAugLag f g lam0 rho x0, x0, hx0, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hMin hx

/-- Supergradient characterization of Rockafellar's dual function: for `0 < rho`, if `x0 ∈ S`
minimizes `rockafellarAugLag f g lam0 rho` on `S` and `rockafellarAugLag` is bounded below on `S`
for all `lam : ℝ`, then `g x0 + max 0 (-(lam0 / rho) - g x0)` is a supergradient of
`lam ↦ rockafellarDual f g S lam rho` at `lam0`. -/
theorem isSupergradient_rockafellarDual_of_isMinOn {f g : X → ℝ} {S : Set X} {lam0 rho : ℝ}
    (hrho : 0 < rho) {x0 : X} (hx0 : x0 ∈ S) (hMin : IsMinOn (rockafellarAugLag f g lam0 rho) S x0)
    (hBdd : ∀ lam : ℝ, BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)) :
    PaperLib.Optimization.IsSupergradient (fun lam ↦ rockafellarDual f g S lam rho) lam0
      (g x0 + max 0 (-(lam0 / rho) - g x0)) := by
  let s0 : ℝ := Real.sqrt (max 0 (-(lam0 / rho) - g x0))
  let fS : X × ℝ → ℝ := fun p ↦ f p.1
  let hS : X × ℝ → ℝ := fun p ↦ g p.1 + p.2 ^ 2
  have hMinSlack : IsMinOn (hestenesAugLag fS hS lam0 rho) (S ×ˢ Set.univ) (x0, s0) := by
    rintro ⟨x, s⟩ ⟨hxS, _⟩
    change hestenesAugLag fS hS lam0 rho (x0, s0) ≤ hestenesAugLag fS hS lam0 rho (x, s)
    rw [show hestenesAugLag fS hS lam0 rho (x0, s0) = rockafellarAugLag f g lam0 rho x0 from
      hestenesAugLag_slack_sqrt_eq f g hrho x0]
    exact (hMin hxS).trans (rockafellarAugLag_le_hestenesAugLag_slack f g hrho x s)
  have hBddSlack : ∀ lam : ℝ,
      BddBelow ((fun p : X × ℝ ↦ hestenesAugLag fS hS lam rho p) '' (S ×ˢ Set.univ)) :=
    fun lam ↦ (bddBelow_rockafellarAugLag_iff_slack f g S hrho).mp (hBdd lam)
  have hSup := isSupergradient_hestenesDual_of_isMinOn (f := fS) (h := hS)
    (S := S ×ˢ Set.univ) (x0 := (x0, s0)) ⟨hx0, Set.mem_univ _⟩ hMinSlack hBddSlack
  have hEqFun : (fun lam ↦ rockafellarDual f g S lam rho) =
      (fun lam ↦ hestenesDual fS hS (S ×ˢ Set.univ) lam rho) := by
    ext lam
    exact rockafellarDual_eq_hestenesDual_slack f g S hrho
  have hVal : hS (x0, s0) = g x0 + max 0 (-(lam0 / rho) - g x0) := by
    simp [hS, s0, Real.sq_sqrt (le_max_left 0 _)]
  rw [hEqFun, ← hVal]
  exact hSup

/-- Equivalent `max (g x0) (-(lam0 / rho))` supergradient form of
`isSupergradient_rockafellarDual_of_isMinOn`. -/
theorem isSupergradient_rockafellarDual_max_of_isMinOn {f g : X → ℝ} {S : Set X} {lam0 rho : ℝ}
    (hrho : 0 < rho) {x0 : X} (hx0 : x0 ∈ S) (hMin : IsMinOn (rockafellarAugLag f g lam0 rho) S x0)
    (hBdd : ∀ lam : ℝ, BddBelow ((fun x ↦ rockafellarAugLag f g lam rho x) '' S)) :
    PaperLib.Optimization.IsSupergradient (fun lam ↦ rockafellarDual f g S lam rho) lam0
      (max (g x0) (-(lam0 / rho))) := by
  have hEq : g x0 + max 0 (-(lam0 / rho) - g x0) = max (g x0) (-(lam0 / rho)) := by
    rw [add_max, add_zero, add_sub_cancel]
  rw [← hEq]
  exact isSupergradient_rockafellarDual_of_isMinOn hrho hx0 hMin hBdd

/-- Finite-set version of `isSupergradient_rockafellarDual_of_isMinOn`. -/
theorem isSupergradient_rockafellarDual_of_isMinOn_of_finite {f g : X → ℝ} {S : Set X}
    (hFin : S.Finite) {lam0 rho : ℝ} (hrho : 0 < rho) {x0 : X} (hx0 : x0 ∈ S)
    (hMin : IsMinOn (rockafellarAugLag f g lam0 rho) S x0) :
    PaperLib.Optimization.IsSupergradient (fun lam ↦ rockafellarDual f g S lam rho) lam0
      (g x0 + max 0 (-(lam0 / rho) - g x0)) :=
  isSupergradient_rockafellarDual_of_isMinOn hrho hx0 hMin fun lam ↦
    (hFin.image (fun x ↦ rockafellarAugLag f g lam rho x)).bddBelow

/-- Local multiplier update identity for `0 < rho`:
`lam + rho * (g x + max 0 (-(lam / rho) - g x)) = max 0 (lam + rho * g x)`. -/
theorem rockafellarMultiplierUpdate_eq_max {g : X → ℝ} {lam rho : ℝ} (hrho : 0 < rho) (x : X) :
    lam + rho * (g x + max 0 (-(lam / rho) - g x)) = max 0 (lam + rho * g x) := by
  have hrhoNe : rho ≠ 0 := hrho.ne'
  by_cases ha : 0 ≤ -(lam / rho) - g x
  · have hNonpos : lam + rho * g x ≤ 0 := by
      have hMul := mul_le_mul_of_nonneg_left ha hrho.le
      simp only [mul_sub, mul_neg, mul_div_cancel₀ _ hrhoNe, mul_zero] at hMul
      linarith
    rw [max_eq_right ha, max_eq_left hNonpos]
    field_simp [hrhoNe]
    ring
  · have hPos : 0 < lam + rho * g x := by
      have hMul := mul_lt_mul_of_pos_left (lt_of_not_ge ha) hrho
      simp only [mul_sub, mul_neg, mul_div_cancel₀ _ hrhoNe, mul_zero] at hMul
      linarith
    rw [max_eq_left (le_of_not_ge ha), max_eq_right hPos.le, add_zero]

/-- Nonnegativity of the local Rockafellar multiplier update for `0 < rho`. -/
theorem rockafellarMultiplierUpdate_nonneg {g : X → ℝ} {lam rho : ℝ} (hrho : 0 < rho) (x : X) :
    0 ≤ lam + rho * (g x + max 0 (-(lam / rho) - g x)) := by
  rw [rockafellarMultiplierUpdate_eq_max hrho]
  exact le_max_left 0 _

end DualityAndConcavity

section CalmnessAndFiniteExactPenalization

variable {X : Type*}

private lemma rockafellarAugLag_eq_of_complementary {f g : X → ℝ} {xStar : X} {lam rho : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 < rho) (hgStar : g xStar ≤ 0) (hComp : lam * g xStar = 0) :
    rockafellarAugLag f g lam rho xStar = f xStar := by
  rcases mul_eq_zero.mp hComp with rfl | hg0
  · rw [rockafellarAugLag_eq_max hrho, zero_add, zero_pow two_ne_zero, sub_zero]
    have hNonpos : rho * g xStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrho.le hgStar
    simp [max_eq_left hNonpos]
  · rw [rockafellarAugLag_eq_max hrho, hg0, mul_zero, add_zero, max_eq_right hlam]
    ring

private lemma rockafellarAugLag_ge_of_nonneg_branch {f g : X → ℝ} {S : Set X} {xStar : X}
    {C M lam rho : ℝ} (hlam : 0 ≤ lam) (hMin : IsMinOn f {x ∈ S | g x ≤ 0} xStar)
    (hPos : ∀ x ∈ S, 0 < g x → f xStar - f x ≤ C * g x + M * g x ^ 2)
    (hLam : C ≤ lam) (hRho : 2 * M ≤ rho) (hrho : 0 < rho)
    {x : X} (hxS : x ∈ S) (hx : 0 ≤ g x) :
    f xStar ≤ rockafellarAugLag f g lam rho x := by
  rcases eq_or_lt_of_le hx with hZero | hgt0
  · rw [rockafellarAugLag_eq_max hrho, ← hZero, mul_zero, add_zero, max_eq_right hlam,
      sub_self, zero_div, add_zero]
    exact hMin ⟨hxS, hZero.ge⟩
  · have hgt : -(lam / rho) < g x :=
      (neg_nonpos.mpr (div_nonneg hlam hrho.le)).trans_lt hgt0
    rw [rockafellarAugLag_of_gt hgt]
    have h1 := hPos x hxS hgt0
    have h2 : C * g x ≤ lam * g x := mul_le_mul_of_nonneg_right hLam hgt0.le
    have h3 : M * g x ^ 2 ≤ (rho / 2) * g x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith

/-- Exact penalization for `lam = 0` under quadratic growth on `{x ∈ S | 0 < g x}`. -/
theorem rockafellarDual_eq_of_quadGrowth {f g : X → ℝ} {S : Set X} {xStar : X} {M rho : ℝ}
    (hxStar : xStar ∈ S) (hgStar : g xStar ≤ 0) (hMin : IsMinOn f {x ∈ S | g x ≤ 0} xStar)
    (hGrowth : ∀ x ∈ S, 0 < g x → f xStar - f x ≤ M * g x ^ 2)
    (hRho : 2 * M ≤ rho) (hrho : 0 < rho) :
    IsMinOn (rockafellarAugLag f g 0 rho) S xStar ∧ rockafellarDual f g S 0 rho = f xStar := by
  have hStarVal := rockafellarAugLag_eq_of_complementary (f := f) le_rfl hrho hgStar (zero_mul _)
  have hOpt : IsMinOn (rockafellarAugLag f g 0 rho) S xStar := by
    intro x hxS
    change rockafellarAugLag f g 0 rho xStar ≤ rockafellarAugLag f g 0 rho x
    rw [hStarVal]
    by_cases hgx : g x ≤ 0
    · rw [rockafellarAugLag_eq_max hrho, zero_add, zero_pow two_ne_zero, sub_zero,
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos hrho.le hgx)]
      simpa using hMin ⟨hxS, hgx⟩
    · exact rockafellarAugLag_ge_of_nonneg_branch le_rfl hMin
        (fun y hy hyPos ↦ by simpa using hGrowth y hy hyPos) le_rfl hRho hrho hxS (not_le.mp hgx).le
  exact ⟨hOpt, by rw [rockafellarDual_eq_of_isMinOn hxStar hOpt, hStarVal]⟩

/-- Calmness exact penalization theorem for Rockafellar's augmented Lagrangian: if `lam ≥ 0`
satisfies `lam * g xStar = 0`, `f xStar - f x ≤ C * g x + M * g x ^ 2` holds on `0 < g x` with
`C ≤ lam` and `2 * M ≤ rho`, and `lam * (-g x) ≤ f x - f xStar` on `g x < 0`, then
`xStar` minimizes `rockafellarAugLag f g lam rho` on `S` and `rockafellarDual f g S lam rho =
f xStar`. -/
theorem rockafellarDual_eq_of_calmness {f g : X → ℝ} {S : Set X} {xStar : X}
    {C M lam rho : ℝ} (hxStar : xStar ∈ S) (hgStar : g xStar ≤ 0)
    (hlam : 0 ≤ lam) (hComp : lam * g xStar = 0)
    (hMin : IsMinOn f {x ∈ S | g x ≤ 0} xStar)
    (hPos : ∀ x ∈ S, 0 < g x → f xStar - f x ≤ C * g x + M * g x ^ 2)
    (hNeg : ∀ x ∈ S, g x < 0 → lam * (-g x) ≤ f x - f xStar)
    (hLam : C ≤ lam) (hRho : 2 * M ≤ rho) (hrho : 0 < rho) :
    IsMinOn (rockafellarAugLag f g lam rho) S xStar ∧ rockafellarDual f g S lam rho = f xStar := by
  have hStarVal := rockafellarAugLag_eq_of_complementary (f := f) hlam hrho hgStar hComp
  have hOpt : IsMinOn (rockafellarAugLag f g lam rho) S xStar := by
    intro x hxS
    change rockafellarAugLag f g lam rho xStar ≤ rockafellarAugLag f g lam rho x
    rw [hStarVal]
    rcases le_or_gt 0 (g x) with hxNonneg | hgxNeg
    · exact rockafellarAugLag_ge_of_nonneg_branch hlam hMin hPos hLam hRho hrho hxS hxNonneg
    · have hSlope := hNeg x hxS hgxNeg
      by_cases hBranch : g x ≤ -(lam / rho)
      · rw [rockafellarAugLag_of_le hBranch]
        have hMul1 : lam * (lam / rho) ≤ lam * (-g x) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam
        have hHalf : lam ^ 2 / (2 * rho) ≤ lam * (lam / rho) := by
          have hSqNonneg : 0 ≤ lam ^ 2 / (2 * rho) := by positivity
          have hId : lam * (lam / rho) = 2 * (lam ^ 2 / (2 * rho)) := by
            field_simp [hrho.ne']
          linarith
        linarith
      · rw [rockafellarAugLag_of_gt (lt_of_not_ge hBranch)]
        have hQuadNonneg : 0 ≤ (rho / 2) * g x ^ 2 := by positivity
        linarith
  exact ⟨hOpt, by rw [rockafellarDual_eq_of_isMinOn hxStar hOpt, hStarVal]⟩

/-- Calmness exact penalization for nonnegative inequality constraints `0 ≤ g x` on `S`. -/
theorem rockafellarDual_eq_of_nonneg_calmness {f g : X → ℝ} {S : Set X} {xStar : X}
    {C M lam rho : ℝ} (hxStar : xStar ∈ S) (hgStar : g xStar ≤ 0)
    (hNonneg : ∀ x ∈ S, 0 ≤ g x) (hMin : IsMinOn f {x ∈ S | g x ≤ 0} xStar)
    (hlam : 0 ≤ lam)
    (hPos : ∀ x ∈ S, 0 < g x → f xStar - f x ≤ C * g x + M * g x ^ 2)
    (hLam : C ≤ lam) (hRho : 2 * M ≤ rho) (hrho : 0 < rho) :
    IsMinOn (rockafellarAugLag f g lam rho) S xStar ∧ rockafellarDual f g S lam rho = f xStar := by
  have hg0 : g xStar = 0 := le_antisymm hgStar (hNonneg xStar hxStar)
  exact rockafellarDual_eq_of_calmness hxStar hgStar hlam (by simp [hg0]) hMin
    hPos (fun x hxS hlt ↦ (not_le_of_gt hlt (hNonneg x hxS)).elim) hLam hRho hrho

/-- Exact penalization under an interior objective-gap margin
`f xStar + lam ^ 2 / (2 * rho) ≤ f x` on `{x ∈ S | g x < 0}`. -/
theorem rockafellarDual_eq_of_interior_gap {f g : X → ℝ} {S : Set X} {xStar : X}
    {C M lam rho : ℝ} (hxStar : xStar ∈ S) (hgStar : g xStar ≤ 0)
    (hlam : 0 ≤ lam) (hComp : lam * g xStar = 0)
    (hMin : IsMinOn f {x ∈ S | g x ≤ 0} xStar)
    (hPos : ∀ x ∈ S, 0 < g x → f xStar - f x ≤ C * g x + M * g x ^ 2)
    (hGap : ∀ x ∈ S, g x < 0 → f xStar + lam ^ 2 / (2 * rho) ≤ f x)
    (hLam : C ≤ lam) (hRho : 2 * M ≤ rho) (hrho : 0 < rho) :
    IsMinOn (rockafellarAugLag f g lam rho) S xStar ∧ rockafellarDual f g S lam rho = f xStar := by
  have hStarVal := rockafellarAugLag_eq_of_complementary (f := f) hlam hrho hgStar hComp
  have hOpt : IsMinOn (rockafellarAugLag f g lam rho) S xStar := by
    intro x hxS
    change rockafellarAugLag f g lam rho xStar ≤ rockafellarAugLag f g lam rho x
    rw [hStarVal]
    rcases le_or_gt 0 (g x) with hxNonneg | hgxNeg
    · exact rockafellarAugLag_ge_of_nonneg_branch hlam hMin hPos hLam hRho hrho hxS hxNonneg
    · have hMarg := hGap x hxS hgxNeg
      rw [rockafellarAugLag_eq_max hrho]
      have hNonneg : 0 ≤ (max 0 (lam + rho * g x)) ^ 2 / (2 * rho) := by positivity
      have hEq : ((max 0 (lam + rho * g x)) ^ 2 - lam ^ 2) / (2 * rho) =
          (max 0 (lam + rho * g x)) ^ 2 / (2 * rho) - lam ^ 2 / (2 * rho) := by ring
      rw [hEq]
      linarith
  exact ⟨hOpt, by rw [rockafellarDual_eq_of_isMinOn hxStar hOpt, hStarVal]⟩

private lemma exists_quadGrowth_ineq_of_finite {f g : X → ℝ} {S : Set X} (hFin : S.Finite)
    {xStar : X} :
    ∃ M ≥ 0, ∀ x ∈ S, 0 < g x → f xStar - f x ≤ M * g x ^ 2 := by
  classical
  let M : ℝ := ∑ x ∈ hFin.toFinset, if g x ≤ 0 then 0 else max 0 ((f xStar - f x) / g x ^ 2)
  have hTermNonneg : ∀ x : X,
      0 ≤ (if g x ≤ 0 then (0 : ℝ) else max 0 ((f xStar - f x) / g x ^ 2)) := by
    intro x
    split_ifs
    · exact le_rfl
    · exact le_max_left 0 _
  refine ⟨M, Finset.sum_nonneg fun x _ ↦ hTermNonneg x, fun x hxS hgx ↦ ?_⟩
  have hSingle := Finset.single_le_sum (fun y _ ↦ hTermNonneg y) (hFin.mem_toFinset.mpr hxS)
  split_ifs at hSingle with hle
  · exact absurd hgx (not_lt.mpr hle)
  · exact (div_le_iff₀ (sq_pos_of_pos hgx)).mp ((le_max_right 0 _).trans hSingle)

/-- Exact penalization on a finite set `S` for Rockafellar's inequality augmented Lagrangian:
if `xStar ∈ S`, `g xStar ≤ 0`, and `xStar` minimizes `f` on `{x ∈ S | g x ≤ 0}`, then there
exists `rhoStar > 0` such that for all `rho ≥ rhoStar`, some `lam ≥ 0` achieves
`rockafellarDual f g S lam rho = f xStar` and `IsMinOn (rockafellarAugLag f g lam rho) S xStar`. -/
theorem exists_rockafellarDual_eq_of_finite {f g : X → ℝ} {S : Set X} (hFin : S.Finite)
    {xStar : X} (hxStar : xStar ∈ S) (hgStar : g xStar ≤ 0)
    (hMin : IsMinOn f {x ∈ S | g x ≤ 0} xStar) :
    ∃ rhoStar > 0, ∀ rho ≥ rhoStar, ∃ lam ≥ 0,
      rockafellarDual f g S lam rho = f xStar ∧
        IsMinOn (rockafellarAugLag f g lam rho) S xStar := by
  obtain ⟨M, _, hGrowth⟩ :=
    exists_quadGrowth_ineq_of_finite (f := f) (g := g) (xStar := xStar) hFin
  refine ⟨max 1 (2 * M), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun rho hRho ↦ ?_⟩
  have hRhoPos : 0 < rho := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hRho
  have h2M : 2 * M ≤ rho := (le_max_right 1 (2 * M)).trans hRho
  obtain ⟨hOpt, hEq⟩ :=
    rockafellarDual_eq_of_quadGrowth hxStar hgStar hMin hGrowth h2M hRhoPos
  exact ⟨0, le_rfl, hEq, hOpt⟩

/-- Positive-multiplier exact penalization on a finite set `S`: when `g xStar = 0` and every
strictly interior feasible point `x ∈ S` (`g x < 0`) satisfies `f xStar < f x`, for every
`lam > 0` there exists `rhoStar > 0` such that for all `rho ≥ rhoStar`,
`rockafellarDual f g S lam rho = f xStar` and `IsMinOn (rockafellarAugLag f g lam rho) S xStar`. -/
theorem exists_rockafellarDual_pos_mul_of_finite {f g : X → ℝ} {S : Set X} (hFin : S.Finite)
    {xStar : X} (hxStar : xStar ∈ S) (hgStar : g xStar = 0)
    (hMin : IsMinOn f {x ∈ S | g x ≤ 0} xStar)
    (hStrict : ∀ x ∈ S, g x < 0 → f xStar < f x) :
    ∀ lam > 0, ∃ rhoStar > 0, ∀ rho ≥ rhoStar,
      rockafellarDual f g S lam rho = f xStar ∧
        IsMinOn (rockafellarAugLag f g lam rho) S xStar := by
  classical
  intro lam hlam
  obtain ⟨M, _, hGrowth⟩ :=
    exists_quadGrowth_ineq_of_finite (f := f) (g := g) (xStar := xStar) hFin
  let R : ℝ := ∑ x ∈ hFin.toFinset,
    if g x < 0 then max 0 (lam ^ 2 / (2 * (f x - f xStar))) else 0
  have hTermNonneg : ∀ x : X,
      0 ≤ (if g x < 0 then max 0 (lam ^ 2 / (2 * (f x - f xStar))) else 0) := by
    intro x
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  refine ⟨max 1 (max (2 * M) R), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun rho hRho ↦ ?_⟩
  have hRhoPos : 0 < rho := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hRho
  have h2M : 2 * M ≤ rho := ((le_max_left _ _).trans (le_max_right _ _)).trans hRho
  have hR : R ≤ rho := ((le_max_right _ _).trans (le_max_right _ _)).trans hRho
  have hPos : ∀ x ∈ S, 0 < g x → f xStar - f x ≤ 0 * g x + M * g x ^ 2 := fun x hxS hgx ↦ by
    simpa [zero_mul, zero_add] using hGrowth x hxS hgx
  have hGap : ∀ x ∈ S, g x < 0 → f xStar + lam ^ 2 / (2 * rho) ≤ f x := by
    intro x hxS hgx
    have hSingle := Finset.single_le_sum (fun y _ ↦ hTermNonneg y) (hFin.mem_toFinset.mpr hxS)
    split_ifs at hSingle
    have hQuot : lam ^ 2 / (2 * (f x - f xStar)) ≤ rho :=
      ((le_max_right 0 _).trans hSingle).trans hR
    have hDiffPos : 0 < f x - f xStar := sub_pos.mpr (hStrict x hxS hgx)
    have hMul := (div_le_iff₀ (by positivity : 0 < 2 * (f x - f xStar))).mp hQuot
    have hDiv : lam ^ 2 / (2 * rho) ≤ f x - f xStar :=
      (div_le_iff₀ (by positivity : 0 < 2 * rho)).mpr (by linarith)
    linarith
  obtain ⟨hOpt, hEq⟩ := rockafellarDual_eq_of_interior_gap hxStar hgStar.le hlam.le
    (by simp [hgStar]) hMin hPos hGap hlam.le h2M hRhoPos
  exact ⟨hEq, hOpt⟩

end CalmnessAndFiniteExactPenalization

end RockafellarInequality

/-! ### 3. Unconditional Sharpness and Counterexample Witnesses -/

section Witnesses

/-- Compact continuous strict duality gap witness for Hestenes–Powell without quadratic growth:
on `S = Set.Icc (0 : ℝ) 1` with `f x = -Real.sqrt x` and `h x = x`, `x* = 0` uniquely minimizes
`f` on `{x ∈ S | h x = 0}` with value `0`, `f` and `h` are continuous and bounded on `S`, yet
`hestenesDual f h S lam rho < f 0` for all `lam : ℝ` and `0 ≤ rho`. -/
theorem exists_hestenesDual_strict_gap_compact_Icc :
    let S : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ := fun x ↦ -Real.sqrt x
    let h : ℝ → ℝ := fun x ↦ x
    {x ∈ S | h x = 0} = {0} ∧
      IsMinOn f {x ∈ S | h x = 0} 0 ∧
      ContinuousOn f S ∧ ContinuousOn h S ∧
      (∀ x ∈ S, -1 ≤ f x ∧ f x ≤ 0) ∧
      (∀ lam rho : ℝ, 0 ≤ rho →
        BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S) ∧
          hestenesDual f h S lam rho < f 0) := by
  intro S f h
  have hFeas : {x ∈ S | h x = 0} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, S, h, Set.mem_Icc]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; norm_num
  have hMin : IsMinOn f {x ∈ S | h x = 0} 0 := by
    intro x hx
    rw [hFeas, Set.mem_singleton_iff] at hx
    subst hx
    exact le_rfl
  have hBddF : ∀ x ∈ S, -1 ≤ f x ∧ f x ≤ 0 := by
    intro x hx
    have hSqrtNonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hSqrtLe : Real.sqrt x ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hx.2
    simp only [f]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hFeas, hMin, (Real.continuous_sqrt.neg).continuousOn, continuous_id.continuousOn,
    hBddF, fun lam rho hrho ↦ ?_⟩
  have hBdd : BddBelow ((fun x ↦ hestenesAugLag f h lam rho x) '' S) := by
    refine ⟨-1 - |lam|, ?_⟩
    rintro _ ⟨x, hxS, rfl⟩
    have hxB := hBddF x hxS
    have hAbs : -|lam| ≤ lam * x := by
      have h1 : -|lam * x| ≤ lam * x := neg_abs_le (lam * x)
      have h2 : |lam * x| ≤ |lam| := by
        rw [abs_mul, abs_of_nonneg hxS.1]
        exact mul_le_of_le_one_right (abs_nonneg lam) hxS.2
      linarith
    have hQuad : 0 ≤ (rho / 2) * h x ^ 2 := by positivity
    simp only [hestenesAugLag_apply, h]
    linarith
  refine ⟨hBdd, ?_⟩
  let t : ℝ := min 1 (1 / (2 * (|lam| + rho / 2 + 1)))
  have htPos : 0 < t := lt_min zero_lt_one (by positivity)
  have htLe1 : t ≤ 1 := min_le_left 1 _
  have hxMem : t ^ 2 ∈ S := ⟨sq_nonneg t, by nlinarith [htPos.le, htLe1]⟩
  have htBound : t ≤ 1 / (2 * (|lam| + rho / 2 + 1)) := min_le_right 1 _
  have hCoeff : (|lam| + rho / 2) * t < 1 / 2 := by
    have hDenPos : 0 < 2 * (|lam| + rho / 2 + 1) := by positivity
    have hMul := mul_le_mul_of_nonneg_left htBound (by positivity : 0 ≤ |lam| + rho / 2)
    have hLt : (|lam| + rho / 2) * (1 / (2 * (|lam| + rho / 2 + 1))) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ hDenPos two_pos]
      linarith
    exact hMul.trans_lt hLt
  have hLamTerm : lam * t ^ 2 ≤ |lam| * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self lam) (sq_nonneg t)
  have hPow4 : t ^ 4 ≤ t ^ 2 := by
    have hSqLe1 : t ^ 2 ≤ 1 := by nlinarith [htPos.le, htLe1]
    nlinarith [sq_nonneg t]
  have hRhoTerm : (rho / 2) * t ^ 4 ≤ (rho / 2) * t ^ 2 :=
    mul_le_mul_of_nonneg_left hPow4 (by linarith)
  have hVal : hestenesAugLag f h lam rho (t ^ 2) < 0 := by
    simp only [hestenesAugLag_apply, f, h, Real.sqrt_sq htPos.le]
    have hProd : (|lam| + rho / 2) * t ^ 2 < (1 / 2) * t := by
      rw [show (|lam| + rho / 2) * t ^ 2 = ((|lam| + rho / 2) * t) * t by ring]
      exact mul_lt_mul_of_pos_right hCoeff htPos
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring]
    linarith [hLamTerm, hRhoTerm, hProd]
  rw [show f 0 = 0 by simp [f]]
  exact (hestenesDual_le_of_mem hBdd hxMem).trans_lt hVal

/-- Negative optimal multiplier witness for a nonnegative constraint: on `S = ({0, 1} : Set ℝ)`
with `f x = if x = 0 then 1 else 0` and `h x = x` (`0 ≤ h` on `S` and `f 1 < f 0`), at
`rho = 10` the strictly negative multiplier `lam = -1 < 0` achieves `hestenesDual f h S (-1) 10 =
f 0` and `IsMinOn (hestenesAugLag f h (-1) 10) S 0`. -/
theorem exists_hestenesDual_neg_multiplier_optimal_fin_two :
    let S : Set ℝ := {0, 1}
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    let h : ℝ → ℝ := fun x ↦ x
    (∀ x ∈ S, 0 ≤ h x) ∧
      (0 : ℝ) ∈ S ∧ h 0 = 0 ∧ (1 : ℝ) ∈ S ∧ f 1 < f 0 ∧
      (-1 : ℝ) < 0 ∧
      IsMinOn (hestenesAugLag f h (-1) 10) S 0 ∧
      hestenesDual f h S (-1) 10 = f 0 := by
  classical
  intro S f h
  have hNonneg : ∀ x ∈ S, 0 ≤ h x := by rintro x (rfl | rfl) <;> norm_num [h]
  have hf1 : f 1 = 0 := by simp [f]
  have hf0 : f 0 = 1 := by simp [f]
  have hMin : IsMinOn (hestenesAugLag f h (-1) 10) S 0 := by
    rintro x (rfl | rfl)
    · exact le_rfl
    · change hestenesAugLag f h (-1) 10 0 ≤ hestenesAugLag f h (-1) 10 1
      simp [hestenesAugLag_apply, f, h]
      norm_num
  have hDual : hestenesDual f h S (-1) 10 = f 0 := by
    rw [hestenesDual_eq_of_isMinOn (by simp [S]) hMin]
    simp [hestenesAugLag_apply, f, h]
  exact ⟨hNonneg, by simp [S], rfl, by simp [S], by linarith, by norm_num, hMin, hDual⟩

/-- Three-point witness illustrating small-penalty duality gap versus large-penalty unique primal
recovery on an interior multiplier interval: on `S = ({0, 1, 2} : Set ℝ)` with
`f = [1, 0, -3]` and `g x = x - 1`, `x* = 1` is the unique feasible minimizer (`f 1 = 0`), at
`rho = 1` every `lam : ℝ` suffers a strict duality gap `rockafellarDual f g S lam 1 < f 1`, while
at `rho = 8` every `lam ∈ Set.Ioo (0 : ℝ) 4` achieves `rockafellarDual f g S lam 8 = f 1` and
uniquely recovers `x* = 1`. -/
theorem exists_rockafellarDual_gap_small_rho_exact_large_rho_fin_three :
    let S : Set ℝ := {0, 1, 2}
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else if x = 1 then 0 else -3
    let g : ℝ → ℝ := fun x ↦ x - 1
    {x ∈ S | g x ≤ 0} = {0, 1} ∧
      IsMinOn f {x ∈ S | g x ≤ 0} 1 ∧ f 1 = 0 ∧
      (∀ lam : ℝ, rockafellarDual f g S lam 1 < f 1) ∧
      (∀ lam ∈ Set.Ioo (0 : ℝ) 4,
        rockafellarDual f g S lam 8 = f 1 ∧
          IsMinOn (rockafellarAugLag f g lam 8) S 1 ∧
          ∀ x ∈ S, rockafellarAugLag f g lam 8 x ≤ rockafellarAugLag f g lam 8 1 → x = 1) := by
  classical
  intro S f g
  have hFin : S.Finite := (Set.finite_singleton 2).insert 1 |>.insert 0
  have hFeas : {x ∈ S | g x ≤ 0} = {0, 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, S, g]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at hx
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = 0 := by norm_num [f]
  have hf2 : f 2 = -3 := by norm_num [f]
  have hMinFeas : IsMinOn f {x ∈ S | g x ≤ 0} 1 := by
    intro x hx
    change f 1 ≤ f x
    rw [hFeas, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> linarith [hf0, hf1]
  have hSmall : ∀ lam : ℝ, rockafellarDual f g S lam 1 < f 1 := by
    intro lam
    have hBdd : BddBelow ((fun x ↦ rockafellarAugLag f g lam 1 x) '' S) :=
      (hFin.image _).bddBelow
    rw [hf1]
    by_cases hlam : lam ≤ 3 / 2
    · have h2Val : rockafellarAugLag f g lam 1 2 < 0 := by
        rw [rockafellarAugLag_eq_max zero_lt_one, hf2]
        have hg2 : g 2 = 1 := by norm_num [g]
        rw [hg2, mul_one, mul_one]
        by_cases hneg : lam + 1 ≤ 0
        · rw [max_eq_left hneg]
          linarith [sq_nonneg lam]
        · rw [max_eq_right (le_of_not_ge hneg)]
          rw [show -3 + ((lam + 1) ^ 2 - lam ^ 2) / 2 = lam - 5 / 2 by ring]
          linarith
      exact (rockafellarDual_le_of_mem hBdd (by simp [S])).trans_lt h2Val
    · have hGt : 3 / 2 < lam := lt_of_not_ge hlam
      have h0Val : rockafellarAugLag f g lam 1 0 < 0 := by
        have hg0 : g 0 = -1 := by norm_num [g]
        rw [rockafellarAugLag_of_gt (by rw [hg0]; linarith [hGt]), hf0, hg0]
        linarith [hGt]
      exact (rockafellarDual_le_of_mem hBdd (by simp [S])).trans_lt h0Val
  have hLarge : ∀ lam ∈ Set.Ioo (0 : ℝ) 4,
      rockafellarDual f g S lam 8 = f 1 ∧
        IsMinOn (rockafellarAugLag f g lam 8) S 1 ∧
        ∀ x ∈ S, rockafellarAugLag f g lam 8 x ≤ rockafellarAugLag f g lam 8 1 → x = 1 := by
    intro lam hlam
    have h0 : 0 < rockafellarAugLag f g lam 8 0 := by
      have hg0 : g 0 = -1 := by norm_num [g]
      rw [rockafellarAugLag_of_le (by rw [hg0]; linarith [hlam.2]), hf0]
      nlinarith [hlam.1, hlam.2]
    have h1 : rockafellarAugLag f g lam 8 1 = 0 := by
      have hg1 : g 1 = 0 := by norm_num [g]
      rw [rockafellarAugLag_of_gt (by rw [hg1]; linarith [hlam.1]), hf1, hg1]
      ring
    have h2 : 0 < rockafellarAugLag f g lam 8 2 := by
      have hg2 : g 2 = 1 := by norm_num [g]
      rw [rockafellarAugLag_of_gt (by rw [hg2]; linarith [hlam.1]), hf2, hg2]
      linarith [hlam.1]
    have hMin8 : IsMinOn (rockafellarAugLag f g lam 8) S 1 := by
      rintro x (rfl | rfl | rfl) <;> change rockafellarAugLag f g lam 8 1 ≤ _ <;> linarith
    have hDual8 : rockafellarDual f g S lam 8 = f 1 := by
      rw [rockafellarDual_eq_of_isMinOn (by simp [S]) hMin8, h1, hf1]
    refine ⟨hDual8, hMin8, ?_⟩
    rintro x (rfl | rfl | rfl) hle
    · linarith
    · rfl
    · linarith
  exact ⟨hFeas, hMinFeas, hf1, hSmall, hLarge⟩

end Witnesses

end Optimization
