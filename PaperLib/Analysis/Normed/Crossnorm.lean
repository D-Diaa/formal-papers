module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.Dual.Helly

/-!
# Reasonable Crossnorms, Tensor Duality, and the Injective–Projective Sandwich

On the algebraic tensor product `E ⊗[𝕜] F` of two seminormed vector spaces over `𝕜`,
Grothendieck (1953, 1956) and Ryan (2002, §6.1) isolated the class of *reasonable crossnorms*
whose primal bound on elementary tensors `x ⊗ₜ y` and dual bound against elementary dual
tensors `f ⊗ₜ g` automatically sandwich them between the injective tensor seminorm
`TensorProduct.injectiveSeminorm` and the projective tensor seminorm
`TensorProduct.projectiveSeminorm`.

This module constructs the canonical bilinear pairing `TensorProduct.dualPairing` between
`StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F` and `E ⊗[𝕜] F`, defines subcross seminorms
(`TensorProduct.IsSubcrossSeminorm`), cross seminorms (`TensorProduct.IsCrossSeminorm`),
reasonable crossnorms (`TensorProduct.IsReasonableCrossnorm`), and the dual tensor seminorm
(`TensorProduct.dualSeminorm`) on `StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F` for any seminorm
dominating `TensorProduct.injectiveSeminorm`. It then proves the Grothendieck–Ryan sandwich
characterization, stability of reasonable crossnorms under finite suprema, convex combinations,
and tensor duality (via Goldstine's weak-star density theorem with zero finite-dimensionality
hypothesis), infinite-dimensional projective–injective duality `π* = ε`, and the strict gap
`ε(u₀) = 1 < 2 = π(u₀)` for the maximally entangled tensor on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TensorProduct.dualPairing`: canonical bilinear pairing
  `(StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) →ₗ[𝕜] (E ⊗[𝕜] F) →ₗ[𝕜] 𝕜` sending `(f ⊗ₜ g, x ⊗ₜ y)`
  to `f x * g y`.
- `TensorProduct.IsSubcrossSeminorm`, `TensorProduct.IsCrossSeminorm`,
  `TensorProduct.IsReasonableCrossnorm`: subcross, cross, and reasonable crossnorm predicates on
  `Seminorm 𝕜 (E ⊗[𝕜] F)`.
- `TensorProduct.dualSeminorm`: dual tensor seminorm `α*` on
  `StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F` for any `α : Seminorm 𝕜 (E ⊗[𝕜] F)` satisfying
  `injectiveSeminorm 𝕜 E F ≤ α`.
- `TensorProduct.isSubcrossSeminorm_iff_le_projectiveSeminorm`,
  `TensorProduct.injectiveSeminorm_le_iff_forall_dualPairing`,
  `TensorProduct.isReasonableCrossnorm_iff`: Grothendieck–Ryan sandwich characterizations of
  subcross, injective-dominating, and reasonable crossnorms.
- `TensorProduct.IsReasonableCrossnorm.isCrossSeminorm`,
  `TensorProduct.IsReasonableCrossnorm.eq_zero_iff`,
  `TensorProduct.isReasonableCrossnorm_injectiveSeminorm`,
  `TensorProduct.isReasonableCrossnorm_projectiveSeminorm`,
  `TensorProduct.IsReasonableCrossnorm.sup`,
  `TensorProduct.IsReasonableCrossnorm.convex_combo`: exact cross identity, definiteness on
  normed spaces, endpoint witnesses `ε` and `π`, and closure under finite suprema and convex
  combinations.
- `TensorProduct.dualSeminorm_le_projectiveSeminorm`,
  `TensorProduct.norm_dualPairing_le_dualSeminorm_mul`,
  `TensorProduct.dualSeminorm_anti`,
  `TensorProduct.IsReasonableCrossnorm.dualSeminorm`: projective upper bound, duality
  inequality, order reversal, and Goldstine dual stability of reasonable crossnorms.
- `TensorProduct.dualSeminorm_projectiveSeminorm`: infinite-dimensional projective–injective
  duality `(projectiveSeminorm 𝕜 E F)* = injectiveSeminorm 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)`.
- `TensorProduct.maxEntangledFinTwo`,
  `TensorProduct.injectiveSeminorm_maxEntangledFinTwo`,
  `TensorProduct.projectiveSeminorm_maxEntangledFinTwo`,
  `TensorProduct.injectiveSeminorm_ne_projectiveSeminorm_finTwo`: strict gap `1 < 2` on
  `EuclideanSpace ℝ (Fin 2)` together with positive and negative `[Nontrivial]` witnesses for
  `IsSubcrossSeminorm`, `IsCrossSeminorm`, and `IsReasonableCrossnorm`.
-/

public section

open Metric Set
open scoped NNReal TensorProduct

namespace TensorProduct

/-! ### Canonical Dual Tensor Pairing -/

section DualPairingNormedField

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The canonical `𝕜`-bilinear pairing between `StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F` and
`E ⊗[𝕜] F`, uniquely determined on pure tensors by `(f ⊗ₜ g, x ⊗ₜ y) ↦ f x * g y`. -/
noncomputable def dualPairing :
    (StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) →ₗ[𝕜] (E ⊗[𝕜] F) →ₗ[𝕜] 𝕜 :=
  TensorProduct.dualDistrib 𝕜 E F ∘ₗ
    TensorProduct.map (ContinuousLinearMap.coeLM 𝕜) (ContinuousLinearMap.coeLM 𝕜)

variable {𝕜 E F}

/-- Explicit definition of `TensorProduct.dualPairing` via `TensorProduct.dualDistrib`. -/
theorem dualPairing_def :
    dualPairing 𝕜 E F =
      TensorProduct.dualDistrib 𝕜 E F ∘ₗ
        TensorProduct.map (ContinuousLinearMap.coeLM 𝕜) (ContinuousLinearMap.coeLM 𝕜) :=
  (rfl)

/-- Evaluation of `TensorProduct.dualPairing` on pure tensors `f ⊗ₜ g` and `x ⊗ₜ y`. -/
@[simp, grind =]
theorem dualPairing_tmul (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (x : E) (y : F) :
    dualPairing 𝕜 E F (f ⊗ₜ g) (x ⊗ₜ y) = f x * g y :=
  (rfl)

/-- Swapping both factors preserves `TensorProduct.dualPairing`. -/
@[simp, grind =]
theorem dualPairing_comm (w : StrongDual 𝕜 F ⊗[𝕜] StrongDual 𝕜 E) (u : E ⊗[𝕜] F) :
    dualPairing 𝕜 F E w (TensorProduct.comm 𝕜 E F u) =
      dualPairing 𝕜 E F (TensorProduct.comm 𝕜 (StrongDual 𝕜 F) (StrongDual 𝕜 E) w) u := by
  induction w with
  | tmul g f =>
    induction u with
    | tmul x y => simp [mul_comm]
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
  | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]

end DualPairingNormedField

section DualPairingNontrivial

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Evaluating `dualPairing` on a pure dual tensor `f ⊗ₜ g` and an arbitrary primal tensor `u`
agrees with applying `g` to `contractStrongDual 𝕜 E F u f`. -/
theorem dualPairing_tmul_left (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : E ⊗[𝕜] F) :
    dualPairing 𝕜 E F (f ⊗ₜ g) u = g (contractStrongDual 𝕜 E F u f) := by
  induction u with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Evaluating `dualPairing` on an arbitrary dual tensor `w` and a pure primal tensor `x ⊗ₜ y`
equals the bidual pairing of `J_E(x) ⊗ₜ J_F(y)` against `w`. -/
theorem dualPairing_tmul_right (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) (x : E) (y : F) :
    dualPairing 𝕜 E F w (x ⊗ₜ y) =
      dualPairing 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)
        (NormedSpace.inclusionInDoubleDual 𝕜 E x ⊗ₜ
          NormedSpace.inclusionInDoubleDual 𝕜 F y) w := by
  induction w with
  | tmul f g => simp
  | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]

/-- Norm bound for `dualPairing` on a pure dual tensor `f ⊗ₜ g` against the injective seminorm. -/
theorem norm_dualPairing_tmul_left_le (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F)
    (u : E ⊗[𝕜] F) :
    ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * injectiveSeminorm 𝕜 E F u := by
  rw [dualPairing_tmul_left]
  calc ‖g (contractStrongDual 𝕜 E F u f)‖
      ≤ ‖g‖ * ‖contractStrongDual 𝕜 E F u f‖ := g.le_opNorm _
    _ ≤ ‖g‖ * (injectiveSeminorm 𝕜 E F u * ‖f‖) := by
        gcongr
        exact norm_contractStrongDual_apply_le u f
    _ = ‖f‖ * ‖g‖ * injectiveSeminorm 𝕜 E F u := by ring

end DualPairingNontrivial

/-! ### Subcross and Cross Seminorm Predicates -/

section SubcrossAndCross

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A `𝕜`-seminorm `α` on `E ⊗[𝕜] F` is a *subcross seminorm* if `α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖` for
all `x : E` and `y : F`. -/
def IsSubcrossSeminorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) : Prop :=
  ∀ (x : E) (y : F), α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖

/-- Defining equation for `TensorProduct.IsSubcrossSeminorm`. -/
theorem isSubcrossSeminorm_def (α : Seminorm 𝕜 (E ⊗[𝕜] F)) :
    IsSubcrossSeminorm α = ∀ (x : E) (y : F), α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖ :=
  (rfl)

/-- Unfolding characterization of `TensorProduct.IsSubcrossSeminorm`. -/
@[grind =]
theorem isSubcrossSeminorm_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsSubcrossSeminorm α ↔ ∀ (x : E) (y : F), α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖ :=
  Iff.rfl

/-- A `𝕜`-seminorm `α` on `E ⊗[𝕜] F` is a *cross seminorm* if `α (x ⊗ₜ y) = ‖x‖ * ‖y‖` for
all `x : E` and `y : F`. -/
def IsCrossSeminorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) : Prop :=
  ∀ (x : E) (y : F), α (x ⊗ₜ y) = ‖x‖ * ‖y‖

/-- Defining equation for `TensorProduct.IsCrossSeminorm`. -/
theorem isCrossSeminorm_def (α : Seminorm 𝕜 (E ⊗[𝕜] F)) :
    IsCrossSeminorm α = ∀ (x : E) (y : F), α (x ⊗ₜ y) = ‖x‖ * ‖y‖ :=
  (rfl)

/-- Unfolding characterization of `TensorProduct.IsCrossSeminorm`. -/
@[grind =]
theorem isCrossSeminorm_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsCrossSeminorm α ↔ ∀ (x : E) (y : F), α (x ⊗ₜ y) = ‖x‖ * ‖y‖ :=
  Iff.rfl

/-- Every cross seminorm is a subcross seminorm. -/
theorem IsCrossSeminorm.isSubcrossSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsCrossSeminorm α) : IsSubcrossSeminorm α :=
  fun x y ↦ (hα x y).le

/-- A seminorm `α` on `E ⊗[𝕜] F` is a subcross seminorm if and only if it is bounded above by
the projective seminorm `projectiveSeminorm 𝕜 E F`. -/
theorem isSubcrossSeminorm_iff_le_projectiveSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsSubcrossSeminorm α ↔ α ≤ projectiveSeminorm 𝕜 E F :=
  ⟨le_projectiveSeminorm, fun h x y ↦ (h (x ⊗ₜ y)).trans (projectiveSeminorm_tmul_le x y)⟩

/-- The zero seminorm is always a subcross seminorm. -/
theorem isSubcrossSeminorm_zero : IsSubcrossSeminorm (0 : Seminorm 𝕜 (E ⊗[𝕜] F)) :=
  fun x y ↦ by simp [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- Subcross seminorms are closed under binary suprema. -/
theorem IsSubcrossSeminorm.sup {α β : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsSubcrossSeminorm α) (hβ : IsSubcrossSeminorm β) :
    IsSubcrossSeminorm (α ⊔ β) :=
  isSubcrossSeminorm_iff_le_projectiveSeminorm.2 <|
    sup_le (isSubcrossSeminorm_iff_le_projectiveSeminorm.1 hα)
      (isSubcrossSeminorm_iff_le_projectiveSeminorm.1 hβ)

/-- Cross seminorms are closed under binary suprema. -/
theorem IsCrossSeminorm.sup {α β : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsCrossSeminorm α) (hβ : IsCrossSeminorm β) :
    IsCrossSeminorm (α ⊔ β) := fun x y ↦ by
  simp [Seminorm.sup_apply, hα x y, hβ x y]

/-- Cross seminorms are closed under convex combinations `a • α + b • β` with `a, b : ℝ≥0` and
`a + b = 1`. -/
theorem IsCrossSeminorm.convex_combo {α β : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsCrossSeminorm α) (hβ : IsCrossSeminorm β) {a b : ℝ≥0} (hab : a + b = 1) :
    IsCrossSeminorm (a • α + b • β) := fun x y ↦ by
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  simp only [add_apply, smul_apply, NNReal.smul_def, smul_eq_mul, hα x y, hβ x y]
  calc (a : ℝ) * (‖x‖ * ‖y‖) + (b : ℝ) * (‖x‖ * ‖y‖)
      = ((a : ℝ) + (b : ℝ)) * (‖x‖ * ‖y‖) := by ring
    _ = ‖x‖ * ‖y‖ := by rw [hab_real, one_mul]

end SubcrossAndCross

/-! ### Reasonable Crossnorms and Closure Properties -/

section ReasonableCrossnorm

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A `𝕜`-seminorm `α` on `E ⊗[𝕜] F` is a *reasonable crossnorm* if it is subcross on pure
tensors (`α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖`) and every pure dual tensor `f ⊗ₜ g` is bounded with respect
to `α` with constant `‖f‖ * ‖g‖` (`‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u`). -/
def IsReasonableCrossnorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) : Prop :=
  (∀ (x : E) (y : F), α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖) ∧
    ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : E ⊗[𝕜] F),
      ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u

/-- Defining equation for `TensorProduct.IsReasonableCrossnorm`. -/
theorem isReasonableCrossnorm_def (α : Seminorm 𝕜 (E ⊗[𝕜] F)) :
    IsReasonableCrossnorm α =
      ((∀ (x : E) (y : F), α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖) ∧
        ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : E ⊗[𝕜] F),
          ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u) :=
  (rfl)

/-- Unfolding characterization of `TensorProduct.IsReasonableCrossnorm`. -/
@[grind =]
theorem isReasonableCrossnorm_iff_def {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsReasonableCrossnorm α ↔
      (∀ (x : E) (y : F), α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖) ∧
        ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : E ⊗[𝕜] F),
          ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u :=
  Iff.rfl

/-- Every reasonable crossnorm is a subcross seminorm. -/
theorem IsReasonableCrossnorm.isSubcrossSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : IsSubcrossSeminorm α :=
  hα.1

/-- Dual pairing bound for a reasonable crossnorm on pure dual tensors. -/
theorem IsReasonableCrossnorm.norm_dualPairing_tmul_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : E ⊗[𝕜] F) :
    ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u :=
  hα.2 f g u

/-- If `injectiveSeminorm 𝕜 E F ≤ α`, then `α` satisfies the dual bound
`‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u` for all `f`, `g`, and `u`. -/
theorem norm_dualPairing_tmul_le_of_injectiveSeminorm_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F)
    (u : E ⊗[𝕜] F) :
    ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u :=
  (norm_dualPairing_tmul_left_le f g u).trans <|
    mul_le_mul_of_nonneg_left (hα u) (mul_nonneg (norm_nonneg f) (norm_nonneg g))

/-- Over any nontrivially normed field, any seminorm sandwiched between `injectiveSeminorm` and
`projectiveSeminorm` is a reasonable crossnorm. -/
theorem isReasonableCrossnorm_of_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hlo : injectiveSeminorm 𝕜 E F ≤ α) (hhi : α ≤ projectiveSeminorm 𝕜 E F) :
    IsReasonableCrossnorm α :=
  ⟨isSubcrossSeminorm_iff_le_projectiveSeminorm.2 hhi,
    norm_dualPairing_tmul_le_of_injectiveSeminorm_le hlo⟩

/-- The injective seminorm is a reasonable crossnorm over any nontrivially normed field. -/
theorem isReasonableCrossnorm_injectiveSeminorm :
    IsReasonableCrossnorm (injectiveSeminorm 𝕜 E F) :=
  isReasonableCrossnorm_of_le le_rfl injectiveSeminorm_le_projectiveSeminorm

/-- The projective seminorm is a reasonable crossnorm over any nontrivially normed field. -/
theorem isReasonableCrossnorm_projectiveSeminorm :
    IsReasonableCrossnorm (projectiveSeminorm 𝕜 E F) :=
  isReasonableCrossnorm_of_le injectiveSeminorm_le_projectiveSeminorm le_rfl

/-- Reasonable crossnorms are closed under binary suprema over any nontrivially normed field. -/
theorem IsReasonableCrossnorm.sup {α β : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (hβ : IsReasonableCrossnorm β) :
    IsReasonableCrossnorm (α ⊔ β) := by
  refine ⟨hα.isSubcrossSeminorm.sup hβ.isSubcrossSeminorm, fun f g u ↦ ?_⟩
  exact (hα.2 f g u).trans <|
    mul_le_mul_of_nonneg_left (le_max_left (α u) (β u))
      (mul_nonneg (norm_nonneg f) (norm_nonneg g))

/-- Reasonable crossnorms are closed under convex combinations `a • α + b • β` with `a, b : ℝ≥0`
and `a + b = 1`. -/
theorem IsReasonableCrossnorm.convex_combo {α β : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (hβ : IsReasonableCrossnorm β)
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsReasonableCrossnorm (a • α + b • β) := by
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  refine ⟨fun x y ↦ ?_, fun f g u ↦ ?_⟩
  · simp only [add_apply, smul_apply, NNReal.smul_def, smul_eq_mul]
    calc (a : ℝ) * α (x ⊗ₜ y) + (b : ℝ) * β (x ⊗ₜ y)
        ≤ (a : ℝ) * (‖x‖ * ‖y‖) + (b : ℝ) * (‖x‖ * ‖y‖) := by
          gcongr
          · exact hα.1 x y
          · exact hβ.1 x y
      _ = ((a : ℝ) + (b : ℝ)) * (‖x‖ * ‖y‖) := by ring
      _ = ‖x‖ * ‖y‖ := by rw [hab_real, one_mul]
  · simp only [add_apply, smul_apply, NNReal.smul_def, smul_eq_mul]
    calc ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖
        = ((a : ℝ) + (b : ℝ)) * ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ := by rw [hab_real, one_mul]
      _ = (a : ℝ) * ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ +
            (b : ℝ) * ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ := by ring
      _ ≤ (a : ℝ) * (‖f‖ * ‖g‖ * α u) + (b : ℝ) * (‖f‖ * ‖g‖ * β u) := by
          gcongr
          · exact hα.2 f g u
          · exact hβ.2 f g u
      _ = ‖f‖ * ‖g‖ * ((a : ℝ) * α u + (b : ℝ) * β u) := by ring

end ReasonableCrossnorm

/-! ### Grothendieck–Ryan Sandwich Theorem over `RCLike` -/

section SandwichRCLikeSeminormed

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `ℝ` or `ℂ`, a seminorm `α` dominates `injectiveSeminorm 𝕜 E F` if and only if every
pure dual tensor `f ⊗ₜ g` satisfies `‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u`. -/
theorem injectiveSeminorm_le_iff_forall_dualPairing {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    injectiveSeminorm 𝕜 E F ≤ α ↔
      ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : E ⊗[𝕜] F),
        ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * α u := by
  refine ⟨norm_dualPairing_tmul_le_of_injectiveSeminorm_le, fun h u ↦ ?_⟩
  rw [injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg α u)]
  intro f g hf hg
  rw [← dualPairing_tmul_left]
  calc ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖
      ≤ ‖f‖ * ‖g‖ * α u := h f g u
    _ ≤ 1 * 1 * α u := by
        have hnn : 0 ≤ α u := apply_nonneg α u
        gcongr
    _ = α u := by ring

/-- **Grothendieck–Ryan sandwich characterization**: over `ℝ` or `ℂ`, a seminorm `α` on
`E ⊗[𝕜] F` is a reasonable crossnorm if and only if
`injectiveSeminorm 𝕜 E F ≤ α ∧ α ≤ projectiveSeminorm 𝕜 E F`. -/
theorem isReasonableCrossnorm_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsReasonableCrossnorm α ↔
      injectiveSeminorm 𝕜 E F ≤ α ∧ α ≤ projectiveSeminorm 𝕜 E F := by
  rw [isReasonableCrossnorm_iff_def, ← isSubcrossSeminorm_iff,
    isSubcrossSeminorm_iff_le_projectiveSeminorm,
    ← injectiveSeminorm_le_iff_forall_dualPairing, and_comm]

/-- Pointwise sandwich lower bound `ε(u) ≤ α(u)` for any reasonable crossnorm over `RCLike`. -/
theorem IsReasonableCrossnorm.injectiveSeminorm_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : injectiveSeminorm 𝕜 E F ≤ α :=
  (isReasonableCrossnorm_iff.1 hα).1

/-- Pointwise sandwich upper bound `α(u) ≤ π(u)` for any reasonable crossnorm. -/
theorem IsReasonableCrossnorm.le_projectiveSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : α ≤ projectiveSeminorm 𝕜 E F :=
  (isReasonableCrossnorm_iff.1 hα).2

/-- Over `ℝ` or `ℂ`, every reasonable crossnorm satisfies the exact cross identity
`α (x ⊗ₜ y) = ‖x‖ * ‖y‖` on pure tensors. -/
theorem IsReasonableCrossnorm.tmul {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (x : E) (y : F) :
    α (x ⊗ₜ y) = ‖x‖ * ‖y‖ :=
  le_antisymm (hα.1 x y) <| by
    simpa [injectiveSeminorm_tmul] using hα.injectiveSeminorm_le (x ⊗ₜ y)

/-- Over `ℝ` or `ℂ`, every reasonable crossnorm is a cross seminorm. -/
theorem IsReasonableCrossnorm.isCrossSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : IsCrossSeminorm α :=
  hα.tmul

/-- `injectiveSeminorm` is a cross seminorm over `RCLike`. -/
theorem isCrossSeminorm_injectiveSeminorm : IsCrossSeminorm (injectiveSeminorm 𝕜 E F) :=
  isReasonableCrossnorm_injectiveSeminorm.isCrossSeminorm

/-- `projectiveSeminorm` is a cross seminorm over `RCLike`. -/
theorem isCrossSeminorm_projectiveSeminorm : IsCrossSeminorm (projectiveSeminorm 𝕜 E F) :=
  isReasonableCrossnorm_projectiveSeminorm.isCrossSeminorm

end SandwichRCLikeSeminormed

section SandwichRCLikeNormed

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `ℝ` or `ℂ`, when `E` and `F` are normed spaces, every reasonable crossnorm `α` on
`E ⊗[𝕜] F` is definite (`α u = 0 ↔ u = 0`). -/
theorem IsReasonableCrossnorm.eq_zero_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) {u : E ⊗[𝕜] F} :
    α u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ injectiveSeminorm_eq_zero_iff.1 ?_, fun hu ↦ hu ▸ map_zero α⟩
  exact le_antisymm ((hα.injectiveSeminorm_le u).trans_eq hu) (apply_nonneg _ u)

end SandwichRCLikeNormed

/-! ### Dual Tensor Seminorm -/

section DualSeminorm

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private def dualSeminormSet (α : Seminorm 𝕜 (E ⊗[𝕜] F))
    (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) : Set ℝ :=
  {r : ℝ | ∃ u : E ⊗[𝕜] F, α u ≤ 1 ∧ r = ‖dualPairing 𝕜 E F w u‖}

private lemma dualSeminormSet_nonempty (α : Seminorm 𝕜 (E ⊗[𝕜] F))
    (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :
    (dualSeminormSet α w).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

private lemma norm_dualPairing_le_sum_of_injectiveSeminorm_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) {n : ℕ}
    (f : Fin n → StrongDual 𝕜 E) (g : Fin n → StrongDual 𝕜 F) (u : E ⊗[𝕜] F) :
    ‖dualPairing 𝕜 E F (∑ i, f i ⊗ₜ g i) u‖ ≤ (∑ i, ‖f i‖ * ‖g i‖) * α u := by
  calc ‖dualPairing 𝕜 E F (∑ i, f i ⊗ₜ g i) u‖
      = ‖∑ i, dualPairing 𝕜 E F (f i ⊗ₜ g i) u‖ := by simp [map_sum, LinearMap.sum_apply]
    _ ≤ ∑ i, ‖dualPairing 𝕜 E F (f i ⊗ₜ g i) u‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖f i‖ * ‖g i‖ * α u := Finset.sum_le_sum fun i _ ↦
        norm_dualPairing_tmul_le_of_injectiveSeminorm_le hα (f i) (g i) u
    _ = (∑ i, ‖f i‖ * ‖g i‖) * α u := (Finset.sum_mul _ _ _).symm

/-- Whenever `injectiveSeminorm 𝕜 E F ≤ α`, every dual tensor `w` is bounded on the `α`-unit
ball `{u | α u ≤ 1}`. -/
theorem bddAbove_dualSeminorm_set {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :
    BddAbove {r : ℝ | ∃ u : E ⊗[𝕜] F, α u ≤ 1 ∧ r = ‖dualPairing 𝕜 E F w u‖} := by
  obtain ⟨n, f, g, rfl⟩ := exists_sum_tmul_eq w
  refine ⟨∑ i, ‖f i‖ * ‖g i‖, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  calc ‖dualPairing 𝕜 E F (∑ i, f i ⊗ₜ g i) u‖
      ≤ (∑ i, ‖f i‖ * ‖g i‖) * α u := norm_dualPairing_le_sum_of_injectiveSeminorm_le hα f g u
    _ ≤ (∑ i, ‖f i‖ * ‖g i‖) * 1 := mul_le_mul_of_nonneg_left hu <|
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg (f i)) (norm_nonneg (g i))
    _ = ∑ i, ‖f i‖ * ‖g i‖ := mul_one _

private lemma sSup_dualSeminormSet_zero {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    sSup (dualSeminormSet α 0) = 0 := by
  refine le_antisymm (csSup_le (dualSeminormSet_nonempty α 0) ?_) ?_
  · rintro r ⟨u, -, rfl⟩; simp
  · exact le_csSup ⟨0, by rintro r ⟨u, -, rfl⟩; simp⟩ ⟨0, by simp, by simp⟩

private lemma sSup_dualSeminormSet_add_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α)
    (w₁ w₂ : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :
    sSup (dualSeminormSet α (w₁ + w₂)) ≤
      sSup (dualSeminormSet α w₁) + sSup (dualSeminormSet α w₂) := by
  refine csSup_le (dualSeminormSet_nonempty α (w₁ + w₂)) ?_
  rintro r ⟨u, hu, rfl⟩
  calc ‖dualPairing 𝕜 E F (w₁ + w₂) u‖
      = ‖dualPairing 𝕜 E F w₁ u + dualPairing 𝕜 E F w₂ u‖ := by simp
    _ ≤ ‖dualPairing 𝕜 E F w₁ u‖ + ‖dualPairing 𝕜 E F w₂ u‖ := norm_add_le _ _
    _ ≤ sSup (dualSeminormSet α w₁) + sSup (dualSeminormSet α w₂) :=
        add_le_add
          (le_csSup (bddAbove_dualSeminorm_set hα w₁) ⟨u, hu, rfl⟩)
          (le_csSup (bddAbove_dualSeminorm_set hα w₂) ⟨u, hu, rfl⟩)

private lemma sSup_dualSeminormSet_smul_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (c : 𝕜)
    (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :
    sSup (dualSeminormSet α (c • w)) ≤ ‖c‖ * sSup (dualSeminormSet α w) := by
  refine csSup_le (dualSeminormSet_nonempty α (c • w)) ?_
  rintro r ⟨u, hu, rfl⟩
  calc ‖dualPairing 𝕜 E F (c • w) u‖
      = ‖c‖ * ‖dualPairing 𝕜 E F w u‖ := by simp [norm_mul]
    _ ≤ ‖c‖ * sSup (dualSeminormSet α w) :=
        mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_dualSeminorm_set hα w) ⟨u, hu, rfl⟩) (norm_nonneg c)

/-- The **dual tensor seminorm** `α*` on `StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F` associated to any
`𝕜`-seminorm `α` on `E ⊗[𝕜] F` satisfying `injectiveSeminorm 𝕜 E F ≤ α`, given on each dual
tensor `w` by `sup {‖dualPairing 𝕜 E F w u‖ : α u ≤ 1}`. -/
noncomputable def dualSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) :
    Seminorm 𝕜 (StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :=
  Seminorm.ofSMulLE (fun w ↦ sSup (dualSeminormSet α w))
    sSup_dualSeminormSet_zero
    (sSup_dualSeminormSet_add_le hα)
    (sSup_dualSeminormSet_smul_le hα)

/-- Explicit function-level supremum formula for `TensorProduct.dualSeminorm`. -/
theorem dualSeminorm_def {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) :
    ⇑(dualSeminorm hα) =
      fun w ↦ sSup {r : ℝ | ∃ u : E ⊗[𝕜] F, α u ≤ 1 ∧ r = ‖dualPairing 𝕜 E F w u‖} :=
  (rfl)

/-- Pointwise supremum formula for `TensorProduct.dualSeminorm`. -/
@[grind =]
theorem dualSeminorm_apply {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :
    dualSeminorm hα w =
      sSup {r : ℝ | ∃ u : E ⊗[𝕜] F, α u ≤ 1 ∧ r = ‖dualPairing 𝕜 E F w u‖} :=
  (rfl)

/-- Characterization `dualSeminorm hα w ≤ C` by testing all `u` with `α u ≤ 1` (because
`0` satisfies `α 0 = 0 ≤ 1` with pairing norm `0`, any upper bound `C` is automatically `≥ 0`). -/
theorem dualSeminorm_le_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) {w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F} {C : ℝ} :
    dualSeminorm hα w ≤ C ↔ ∀ u : E ⊗[𝕜] F, α u ≤ 1 → ‖dualPairing 𝕜 E F w u‖ ≤ C := by
  rw [dualSeminorm_apply]
  refine ⟨fun h u hu ↦ (le_csSup (bddAbove_dualSeminorm_set hα w) ⟨u, hu, rfl⟩).trans h,
    fun h ↦ csSup_le (dualSeminormSet_nonempty α w) ?_⟩
  rintro r ⟨u, hu, rfl⟩
  exact h u hu

/-- Evaluation on any `u` with `α u ≤ 1` is bounded by `dualSeminorm hα w`. -/
theorem norm_dualPairing_le_dualSeminorm_of_le_one {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F)
    {u : E ⊗[𝕜] F} (hu : α u ≤ 1) :
    ‖dualPairing 𝕜 E F w u‖ ≤ dualSeminorm hα w :=
  le_csSup (bddAbove_dualSeminorm_set hα w) ⟨u, hu, rfl⟩

/-- The dual tensor seminorm is a subcross seminorm on `StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F`. -/
theorem isSubcrossSeminorm_dualSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) :
    IsSubcrossSeminorm (dualSeminorm hα) := by
  intro f g
  rw [dualSeminorm_le_iff hα]
  intro u hu
  calc ‖dualPairing 𝕜 E F (f ⊗ₜ g) u‖
      ≤ ‖f‖ * ‖g‖ * α u := norm_dualPairing_tmul_le_of_injectiveSeminorm_le hα f g u
    _ ≤ ‖f‖ * ‖g‖ * 1 :=
        mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg f) (norm_nonneg g))
    _ = ‖f‖ * ‖g‖ := mul_one _

/-- Every dual tensor seminorm `α*` is bounded above by the projective seminorm on
`StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F`. -/
theorem dualSeminorm_le_projectiveSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) :
    dualSeminorm hα ≤ projectiveSeminorm 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) :=
  isSubcrossSeminorm_iff_le_projectiveSeminorm.1 (isSubcrossSeminorm_dualSeminorm hα)

/-- Order-reversing property of the dual tensor seminorm: if `ε ≤ α ≤ β`, then `β* ≤ α*`. -/
theorem dualSeminorm_anti {α β : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (hβ : injectiveSeminorm 𝕜 E F ≤ β)
    (hαβ : α ≤ β) :
    dualSeminorm hβ ≤ dualSeminorm hα := by
  intro w
  rw [dualSeminorm_le_iff hβ]
  intro u hu
  exact norm_dualPairing_le_dualSeminorm_of_le_one hα w ((hαβ u).trans hu)

end DualSeminorm

section DualSeminormDenselyNormed

variable {𝕜 E F : Type*} [DenselyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Duality inequality `‖dualPairing 𝕜 E F w u‖ ≤ dualSeminorm hα w * α u` over any densely
normed field `𝕜` (including `ℝ` and `ℂ`), using `ε ≤ α` to handle zero-seminorm tensors and
dense scalar rescaling when `α u > 0`. -/
theorem norm_dualPairing_le_dualSeminorm_mul {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F)
    (u : E ⊗[𝕜] F) :
    ‖dualPairing 𝕜 E F w u‖ ≤ dualSeminorm hα w * α u := by
  rcases (apply_nonneg α u).eq_or_lt with hu0 | hupos
  · obtain ⟨n, f, g, rfl⟩ := exists_sum_tmul_eq w
    have hle := norm_dualPairing_le_sum_of_injectiveSeminorm_le hα f g u
    rw [← hu0, mul_zero] at hle
    exact hle.trans (by rw [← hu0, mul_zero])
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    by_cases hdw : dualSeminorm hα w = 0
    · rw [hdw, zero_mul, zero_add]
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (α u)
      have hc_pos : 0 < ‖c‖ := hupos.trans hc
      have hu_scaled : α (c⁻¹ • u) ≤ 1 := by
        rw [map_smul_eq_mul, norm_inv]
        exact (inv_mul_le_iff₀ hc_pos).2 (by simpa using hc.le)
      have hpair := norm_dualPairing_le_dualSeminorm_of_le_one hα w hu_scaled
      rw [hdw, map_smul, norm_smul, norm_inv] at hpair
      have hz : ‖dualPairing 𝕜 E F w u‖ ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hpair hc_pos.le
        simpa [mul_inv_cancel_left₀ hc_pos.ne'] using hmul
      exact hz.trans hδ.le
    · have hdw_pos : 0 < dualSeminorm hα w :=
        (apply_nonneg (dualSeminorm hα) w).lt_of_ne' hdw
      have hlt : α u < α u + δ / dualSeminorm hα w :=
        lt_add_of_pos_right _ (div_pos hδ hdw_pos)
      obtain ⟨c, hc_lo, hc_hi⟩ := DenselyNormedField.lt_norm_lt (α := 𝕜) (α u) _ hupos.le hlt
      have hc_pos : 0 < ‖c‖ := hupos.trans hc_lo
      have hu_scaled : α (c⁻¹ • u) ≤ 1 := by
        rw [map_smul_eq_mul, norm_inv]
        exact (inv_mul_le_iff₀ hc_pos).2 (by simpa using hc_lo.le)
      have hpair := norm_dualPairing_le_dualSeminorm_of_le_one hα w hu_scaled
      rw [map_smul, norm_smul, norm_inv] at hpair
      have hmul : ‖dualPairing 𝕜 E F w u‖ ≤ dualSeminorm hα w * ‖c‖ := by
        have hm := mul_le_mul_of_nonneg_left hpair hc_pos.le
        rwa [mul_inv_cancel_left₀ hc_pos.ne', mul_comm] at hm
      calc ‖dualPairing 𝕜 E F w u‖
          ≤ dualSeminorm hα w * ‖c‖ := hmul
        _ ≤ dualSeminorm hα w * (α u + δ / dualSeminorm hα w) :=
            mul_le_mul_of_nonneg_left hc_hi.le hdw_pos.le
        _ = dualSeminorm hα w * α u + δ := by
            rw [mul_add, mul_div_cancel₀ _ hdw_pos.ne']

end DualSeminormDenselyNormed

/-! ### Goldstine Stability and Infinite-Dimensional Projective–Injective Duality -/

section GoldstineAndProjectiveDual

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Whenever `α` is a subcross seminorm satisfying `injectiveSeminorm 𝕜 E F ≤ α`, its dual tensor
seminorm `dualSeminorm hα` dominates `injectiveSeminorm 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)`
(with zero finite-dimensionality or reflexivity assumption, via Helly's lemma / Goldstine). -/
theorem injectiveSeminorm_le_dualSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : injectiveSeminorm 𝕜 E F ≤ α) (hsub : IsSubcrossSeminorm α) :
    injectiveSeminorm 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) ≤ dualSeminorm hα := by
  intro w
  rw [injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg (dualSeminorm hα) w)]
  intro Φ Ψ hΦ hΨ
  rw [← dualPairing_tmul_left]
  obtain ⟨n, φ, ψ, rfl⟩ := exists_sum_tmul_eq w
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε_pos : 0 < δ / (3 * dualSeminorm hα (∑ i, φ i ⊗ₜ ψ i) + 1) := by
    have hnn := apply_nonneg (dualSeminorm hα) (∑ i, φ i ⊗ₜ ψ i)
    positivity
  set ε := min 1 (δ / (3 * dualSeminorm hα (∑ i, φ i ⊗ₜ ψ i) + 1))
  have hε : 0 < ε := lt_min zero_lt_one hε_pos
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  obtain ⟨x, hx, hφx⟩ := StrongDual.exists_norm_lt_and_forall_apply_eq Φ φ hε
  obtain ⟨y, hy, hψy⟩ := StrongDual.exists_norm_lt_and_forall_apply_eq Ψ ψ hε
  have hx' : ‖x‖ ≤ 1 + ε := hx.le.trans (add_le_add_left hΦ ε)
  have hy' : ‖y‖ ≤ 1 + ε := hy.le.trans (add_le_add_left hΨ ε)
  have hpair_eq :
      dualPairing 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) (Φ ⊗ₜ Ψ) (∑ i, φ i ⊗ₜ ψ i) =
        dualPairing 𝕜 E F (∑ i, φ i ⊗ₜ ψ i) (x ⊗ₜ y) := by
    simp [map_sum, LinearMap.sum_apply, hφx, hψy]
  have hα_xy : α (x ⊗ₜ y) ≤ (1 + ε) ^ 2 := by
    calc α (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖ := hsub x y
      _ ≤ (1 + ε) * (1 + ε) := mul_le_mul hx' hy' (norm_nonneg y) (by positivity)
      _ = (1 + ε) ^ 2 := (sq _).symm
  have hbound : ‖dualPairing 𝕜 E F (∑ i, φ i ⊗ₜ ψ i) (x ⊗ₜ y)‖ ≤
      dualSeminorm hα (∑ i, φ i ⊗ₜ ψ i) * (1 + ε) ^ 2 :=
    (norm_dualPairing_le_dualSeminorm_mul hα _ _).trans <|
      mul_le_mul_of_nonneg_left hα_xy (apply_nonneg _ _)
  have hsq : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
  have h3ε : 3 * ε * dualSeminorm hα (∑ i, φ i ⊗ₜ ψ i) ≤ δ := by
    have hε_le : ε ≤ δ / (3 * dualSeminorm hα (∑ i, φ i ⊗ₜ ψ i) + 1) := min_le_right _ _
    have hnn := apply_nonneg (dualSeminorm hα) (∑ i, φ i ⊗ₜ ψ i)
    have hdiv : ε * (3 * dualSeminorm hα (∑ i, φ i ⊗ₜ ψ i) + 1) ≤ δ :=
      (le_div_iff₀ (by positivity)).1 hε_le
    nlinarith
  rw [hpair_eq]
  have hnn := apply_nonneg (dualSeminorm hα) (∑ i, φ i ⊗ₜ ψ i)
  nlinarith

/-- **Goldstine dual stability of reasonable crossnorms**: if `α` is a reasonable crossnorm on
`E ⊗[𝕜] F` (over `ℝ` or `ℂ`, for arbitrary seminormed spaces `E` and `F`), then its dual tensor
seminorm `dualSeminorm hα.injectiveSeminorm_le` is a reasonable crossnorm on
`StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F`. -/
theorem IsReasonableCrossnorm.dualSeminorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) :
    IsReasonableCrossnorm (TensorProduct.dualSeminorm hα.injectiveSeminorm_le) :=
  isReasonableCrossnorm_iff.2
    ⟨injectiveSeminorm_le_dualSeminorm hα.injectiveSeminorm_le hα.isSubcrossSeminorm,
      dualSeminorm_le_projectiveSeminorm hα.injectiveSeminorm_le⟩

/-- **Infinite-dimensional projective–injective duality**: for arbitrary seminormed `𝕜`-spaces
`E` and `F` (`[RCLike 𝕜]`), the dual tensor seminorm of `projectiveSeminorm 𝕜 E F` equals the
injective seminorm on `StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F`. -/
@[simp]
theorem dualSeminorm_projectiveSeminorm :
    dualSeminorm (injectiveSeminorm_le_projectiveSeminorm (𝕜 := 𝕜) (E := E) (F := F)) =
      injectiveSeminorm 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) := by
  refine le_antisymm ?_
    (injectiveSeminorm_le_dualSeminorm injectiveSeminorm_le_projectiveSeminorm
      isReasonableCrossnorm_projectiveSeminorm.isSubcrossSeminorm)
  intro w
  rw [dualSeminorm_le_iff injectiveSeminorm_le_projectiveSeminorm]
  intro u hu
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε_w := injectiveSeminorm 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) w
  have hε_nonneg : 0 ≤ ε_w := apply_nonneg _ w
  let η : ℝ := δ / (ε_w + 1)
  have hη : 0 < η := div_pos hδ (by linarith)
  have hlt : projectiveSeminorm 𝕜 E F u < 1 + η := by linarith
  obtain ⟨m, x, y, rfl, hcost⟩ := exists_sum_tmul_eq_of_projectiveSeminorm_lt hlt
  have hterm : ∀ j : Fin m,
      ‖dualPairing 𝕜 E F w (x j ⊗ₜ y j)‖ ≤ ‖x j‖ * ‖y j‖ * ε_w := fun j ↦ by
    rw [dualPairing_tmul_right]
    calc ‖dualPairing 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)
            (NormedSpace.inclusionInDoubleDual 𝕜 E (x j) ⊗ₜ
              NormedSpace.inclusionInDoubleDual 𝕜 F (y j)) w‖
        ≤ ‖NormedSpace.inclusionInDoubleDual 𝕜 E (x j)‖ *
            ‖NormedSpace.inclusionInDoubleDual 𝕜 F (y j)‖ * ε_w :=
          norm_dualPairing_tmul_left_le _ _ w
      _ ≤ ‖x j‖ * ‖y j‖ * ε_w := by
          gcongr
          · exact NormedSpace.double_dual_bound 𝕜 E (x j)
          · exact NormedSpace.double_dual_bound 𝕜 F (y j)
  calc ‖dualPairing 𝕜 E F w (∑ j, x j ⊗ₜ y j)‖
      = ‖∑ j, dualPairing 𝕜 E F w (x j ⊗ₜ y j)‖ := by rw [map_sum]
    _ ≤ ∑ j, ‖dualPairing 𝕜 E F w (x j ⊗ₜ y j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖x j‖ * ‖y j‖ * ε_w := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j, ‖x j‖ * ‖y j‖) * ε_w := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + η) * ε_w := mul_le_mul_of_nonneg_right hcost.le hε_nonneg
    _ = ε_w + η * ε_w := by ring
    _ ≤ ε_w + δ := by
        have hηε : η * ε_w ≤ δ := by
          dsimp [η]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith

/-- Pointwise evaluation form of `TensorProduct.dualSeminorm_projectiveSeminorm`. -/
@[grind =]
theorem dualSeminorm_projectiveSeminorm_apply (w : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :
    dualSeminorm (injectiveSeminorm_le_projectiveSeminorm (𝕜 := 𝕜) (E := E) (F := F)) w =
      injectiveSeminorm 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) w :=
  DFunLike.congr_fun dualSeminorm_projectiveSeminorm w

end GoldstineAndProjectiveDual

/-! ### Strict Gap on `EuclideanSpace ℝ (Fin 2)` and Separating Witnesses -/

section FinTwoGapAndWitnesses

/-- The maximally entangled tensor `e₀ ⊗ₜ e₀ + e₁ ⊗ₜ e₁` in `H ⊗[ℝ] H` for
`H = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def maxEntangledFinTwo :
    EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ⊗ₜ[ℝ] EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ⊗ₜ[ℝ] EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Defining formula for `TensorProduct.maxEntangledFinTwo`. -/
theorem maxEntangledFinTwo_def :
    maxEntangledFinTwo =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ⊗ₜ[ℝ]
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ⊗ₜ[ℝ]
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
  (rfl)

/-- On `H = EuclideanSpace ℝ (Fin 2)`, the maximally entangled tensor `e₀ ⊗ₜ e₀ + e₁ ⊗ₜ e₁` has
injective seminorm `1`. -/
@[simp, grind =]
theorem injectiveSeminorm_maxEntangledFinTwo :
    injectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      maxEntangledFinTwo = 1 := by
  let H := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by simp [b]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by simp [b]
  have hnorm_b0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  refine le_antisymm ?_ ?_
  · rw [injectiveSeminorm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    have heq : contractStrongDual ℝ H H maxEntangledFinTwo f =
        (InnerProductSpace.toDual ℝ H).symm f := by
      apply ext_inner_right ℝ
      intro v
      rw [InnerProductSpace.toDual_symm_apply]
      have hv := b.sum_repr' v
      conv_rhs => rw [← hv]
      simp [maxEntangledFinTwo, ← hb0, ← hb1, Fin.sum_univ_two, inner_add_left, inner_smul_left,
        real_inner_comm]
      ring
    rw [heq, LinearIsometryEquiv.norm_map, one_mul]
  · rw [injectiveSeminorm_apply]
    let f0 : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (b 0)
    have hf0 : ‖f0‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hnorm_b0]
    have happ : contractStrongDual ℝ H H maxEntangledFinTwo f0 = b 0 := by
      have h01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
      simp [maxEntangledFinTwo, ← hb0, ← hb1, f0, InnerProductSpace.toDual_apply_apply, h01]
    have hle := (contractStrongDual ℝ H H maxEntangledFinTwo).le_opNorm f0
    rw [happ, hf0, mul_one, hnorm_b0] at hle
    exact hle

/-- On `H = EuclideanSpace ℝ (Fin 2)`, the maximally entangled tensor `e₀ ⊗ₜ e₀ + e₁ ⊗ₜ e₁` has
projective seminorm `2`. -/
@[simp, grind =]
theorem projectiveSeminorm_maxEntangledFinTwo :
    projectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      maxEntangledFinTwo = 2 := by
  let H := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by simp [b]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by simp [b]
  have hnorm_b0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hnorm_b1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  refine le_antisymm ?_ ?_
  · have hsum : maxEntangledFinTwo = ∑ i : Fin 2, b i ⊗ₜ[ℝ] b i := by
      simp [maxEntangledFinTwo, ← hb0, ← hb1, Fin.sum_univ_two]
    rw [hsum]
    refine (projectiveSeminorm_sum_tmul_le Finset.univ b b).trans ?_
    simp [b]
  · let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
    have hB : ‖B‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, innerSL_apply_norm]
    have h00 : inner ℝ (b 0) (b 0) = 1 :=
      (real_inner_self_eq_norm_sq (b 0)).trans (by rw [hnorm_b0]; norm_num)
    have h11 : inner ℝ (b 1) (b 1) = 1 :=
      (real_inner_self_eq_norm_sq (b 1)).trans (by rw [hnorm_b1]; norm_num)
    have hval : _root_.TensorProduct.lift B.toLinearMap₁₂ maxEntangledFinTwo = (2 : ℝ) := by
      change B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = 2
      rw [← hb0, ← hb1, innerSL_apply_apply, innerSL_apply_apply, h00, h11]
      norm_num
    have hle := norm_lift_le_projectiveSeminorm B maxEntangledFinTwo
    rw [hval, Real.norm_ofNat] at hle
    have hnn : 0 ≤ projectiveSeminorm ℝ H H maxEntangledFinTwo := apply_nonneg _ _
    nlinarith

/-- Strict inequality `ε(u₀) < π(u₀)` on `H = EuclideanSpace ℝ (Fin 2)`. -/
theorem injectiveSeminorm_lt_projectiveSeminorm_maxEntangledFinTwo :
    injectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        maxEntangledFinTwo <
      projectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        maxEntangledFinTwo := by
  rw [injectiveSeminorm_maxEntangledFinTwo, projectiveSeminorm_maxEntangledFinTwo]
  norm_num

/-- On `H = EuclideanSpace ℝ (Fin 2)`, the injective and projective tensor seminorms are
distinct. -/
theorem injectiveSeminorm_ne_projectiveSeminorm_finTwo :
    injectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ≠
      projectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ injectiveSeminorm_lt_projectiveSeminorm_maxEntangledFinTwo.ne
    (DFunLike.congr_fun h maxEntangledFinTwo)

/-- The zero seminorm on `ℝ ⊗[ℝ] ℝ` is subcross, but not a cross seminorm. -/
theorem not_isCrossSeminorm_zero_real :
    ¬ IsCrossSeminorm (0 : Seminorm ℝ (ℝ ⊗[ℝ] ℝ)) := by
  intro h; have h1 := h 1 1; simp at h1

/-- The zero seminorm on `ℝ ⊗[ℝ] ℝ` is not a reasonable crossnorm. -/
theorem not_isReasonableCrossnorm_zero_real :
    ¬ IsReasonableCrossnorm (0 : Seminorm ℝ (ℝ ⊗[ℝ] ℝ)) :=
  fun h ↦ not_isCrossSeminorm_zero_real h.isCrossSeminorm

/-- Scaling `projectiveSeminorm ℝ ℝ ℝ` by `2 : ℝ≥0` destroys subcrossness. -/
theorem not_isSubcrossSeminorm_two_smul_projectiveSeminorm_real :
    ¬ IsSubcrossSeminorm ((2 : ℝ≥0) • projectiveSeminorm ℝ ℝ ℝ) := by
  intro h; have h1 := h 1 1; simp [NNReal.smul_def] at h1

/-- Scaling `projectiveSeminorm ℝ ℝ ℝ` by `2 : ℝ≥0` gives a seminorm that is not a reasonable
crossnorm. -/
theorem not_isReasonableCrossnorm_two_smul_projectiveSeminorm_real :
    ¬ IsReasonableCrossnorm ((2 : ℝ≥0) • projectiveSeminorm ℝ ℝ ℝ) :=
  fun h ↦ not_isSubcrossSeminorm_two_smul_projectiveSeminorm_real h.isSubcrossSeminorm

/-- Nontrivial witness on `H = EuclideanSpace ℝ (Fin 2)` separating `0`, `ε`, `π`, and `2 • π`
across `IsSubcrossSeminorm`, `IsCrossSeminorm`, and `IsReasonableCrossnorm`. -/
theorem exists_nontrivial_crossnorm_witnesses :
    ∃ (α_sub α_eps α_pi α_bad :
        Seminorm ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2))),
      Nontrivial (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      IsSubcrossSeminorm α_sub ∧ ¬ IsCrossSeminorm α_sub ∧ ¬ IsReasonableCrossnorm α_sub ∧
      IsReasonableCrossnorm α_eps ∧ IsReasonableCrossnorm α_pi ∧ α_eps ≠ α_pi ∧
      ¬ IsSubcrossSeminorm α_bad ∧ ¬ IsReasonableCrossnorm α_bad := by
  let H := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e0 : H := b 0
  have he0 : ‖e0‖ = 1 := b.orthonormal.1 0
  have hnt : Nontrivial (H ⊗[ℝ] H) := by
    refine ⟨e0 ⊗ₜ[ℝ] e0, 0, fun h ↦ ?_⟩
    have hnorm : injectiveSeminorm ℝ H H (e0 ⊗ₜ[ℝ] e0) = 0 := by rw [h, map_zero]
    rw [injectiveSeminorm_tmul, he0, mul_one] at hnorm
    norm_num at hnorm
  refine ⟨0, injectiveSeminorm ℝ H H, projectiveSeminorm ℝ H H,
    (2 : ℝ≥0) • projectiveSeminorm ℝ H H, hnt, isSubcrossSeminorm_zero, ?_, ?_,
    isReasonableCrossnorm_injectiveSeminorm, isReasonableCrossnorm_projectiveSeminorm,
    injectiveSeminorm_ne_projectiveSeminorm_finTwo, ?_, ?_⟩
  · intro h; have h1 := h e0 e0; simp [he0] at h1
  · intro h; have h1 := h.isCrossSeminorm e0 e0; simp [he0] at h1
  · intro h; have h1 := h e0 e0; simp [NNReal.smul_def, he0] at h1
  · intro h; have h1 := h.1 e0 e0; simp [NNReal.smul_def, he0] at h1

end FinTwoGapAndWitnesses

end TensorProduct
