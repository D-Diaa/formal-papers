module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Involutive Trace Duals and the Inverse Different in Arbitrary Characteristic

Involutive trace-dual submodules and inverse-different fractional ideals $\mathfrak{D}_{E/F}^{-1}$
in arbitrary characteristic, including characteristic-$2$ Artin--Schreier and dyadic wild $2$-adic
extensions (Jacobowitz 1962, *Amer. J. Math.* 84, §§2, 8, 10; Shimura 2010, Ch. 5).

## Main declarations

* `starTraceDual`, `invDifferentSubmodule`, `starSubmodule`, `baseRingSubgroup`, `relTraceDual`,
  `relInvDifferent`: involutive trace duals, conjugate submodules, and inverse differents.
* `rootDiff`, `mul_rootDiff_eq_starTrace`, `starTrace_inv_rootDiff`, `starTrace_mul_inv_rootDiff`,
  `existsUnique_isSelfAdjoint_coords`: root difference $\delta(\theta)$, trace identities, and
  self-adjoint Cramer coordinates.
* `QuadraticStarOrder`, `QuadraticStarOrder.relInvDifferent_eq_inv_rootDiff_smul_one`,
  `QuadraticStarOrder.image_starTrace_relInvDifferent`,
  `QuadraticStarOrder.relTraceDual_relTraceDual_smul_one`: exact generator $\delta(\theta)^{-1}$,
  trace surjectivity onto $R_0$, and double-dual involution $(J^\sharp)^\sharp = J$.
* `quadraticOrderSubring`, `isUnit_rootDiff_quadraticAlgebra_omega_iff`,
  `inv_uniformizer_pow_smul_one_strictMono`, `artinSchreierF4Order`, `tameThreeSubring`,
  `unramifiedThreeGaussianOrder`, `tameThreeSqrtThreeOrder`, `dyadicSubring`,
  `dyadicGaussianOrder`, `dyadicSqrtTwoOrder`: discriminant unit criterion, uniformizer-power
  filtrations, and concrete characteristic-$2$, tame, and dyadic wild ($t = 2, 3$) models.
-/

@[expose] public section

open scoped Pointwise QuadraticAlgebra

namespace HermitianLattices.InverseDifferent

/-! ### Section 1: Involutive Trace-Dual Submodules and the Inverse Different -/

section TraceDualSubmodule

variable {R E : Type*} [CommRing R] [CommRing E] [StarRing E] [Algebra R E]

/-- Involutive trace-dual `R`-submodule (`\label{def:invdiff-star-trace-dual}`). -/
def starTraceDual (I₀ : AddSubgroup E) (J : Submodule R E) : Submodule R E where
  carrier := {x : E | ∀ y ∈ J, StarAlgebra.starTrace (x * y) ∈ I₀}
  zero_mem' y _ := by
    rw [zero_mul, map_zero]
    exact I₀.zero_mem
  add_mem' {x₁ x₂} hx₁ hx₂ y hy := by
    rw [add_mul, map_add]
    exact I₀.add_mem (hx₁ y hy) (hx₂ y hy)
  smul_mem' r {x} hx y hy := by
    have hmul : (r • x) * y = x * (r • y) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hmul]
    exact hx (r • y) (J.smul_mem r hy)

/-- Membership in `starTraceDual I₀ J` (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[scoped simp, grind =]
theorem mem_starTraceDual_iff {I₀ : AddSubgroup E} {J : Submodule R E} {x : E} :
    x ∈ starTraceDual I₀ J ↔ ∀ y ∈ J, StarAlgebra.starTrace (x * y) ∈ I₀ := Iff.rfl

variable (R) in
/-- Inverse different `starTraceDual I₀ 1` (`\label{def:invdiff-star-trace-dual}`). -/
def invDifferentSubmodule (I₀ : AddSubgroup E) : Submodule R E :=
  starTraceDual I₀ (1 : Submodule R E)

/-- Characterization of `invDifferentSubmodule` (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[scoped simp]
theorem mem_invDifferentSubmodule_iff {I₀ : AddSubgroup E} {x : E} :
    x ∈ invDifferentSubmodule R I₀ ↔
      ∀ r : R, StarAlgebra.starTrace (algebraMap R E r * x) ∈ I₀ := by
  rw [invDifferentSubmodule, mem_starTraceDual_iff]
  refine ⟨fun hx r ↦ mul_comm x (algebraMap R E r) ▸ hx _ (Submodule.mem_one.mpr ⟨r, rfl⟩), ?_⟩
  rintro hx y hy
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
  exact mul_comm (algebraMap R E r) x ▸ hx r

/-- `starTraceDual I₀` reverses inclusions (`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem starTraceDual_antitone (I₀ : AddSubgroup E) :
    Antitone (starTraceDual I₀ : Submodule R E → Submodule R E) :=
  fun _ _ hle _ hx y hy ↦ hx y (hle hy)

/-- `starTraceDual` is monotone in `I₀` (`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem starTraceDual_mono_target {I₀ I₁ : AddSubgroup E} (hI : I₀ ≤ I₁) (J : Submodule R E) :
    starTraceDual I₀ J ≤ starTraceDual I₁ J := fun _ hx y hy ↦ hI (hx y hy)

/-- Monotonicity of `invDifferentSubmodule R` (`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem invDifferentSubmodule_mono {I₀ I₁ : AddSubgroup E} (hI : I₀ ≤ I₁) :
    invDifferentSubmodule R I₀ ≤ invDifferentSubmodule R I₁ :=
  starTraceDual_mono_target hI (1 : Submodule R E)

/-- The trace dual of `⊥` is `⊤` (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[simp]
theorem starTraceDual_bot (I₀ : AddSubgroup E) : starTraceDual I₀ (⊥ : Submodule R E) = ⊤ := by
  ext x
  simp only [mem_starTraceDual_iff, Submodule.mem_bot, Submodule.mem_top, iff_true]
  rintro y rfl
  rw [mul_zero, map_zero]
  exact I₀.zero_mem

/-- Trace dual of `J₁ ⊔ J₂` (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[simp]
theorem starTraceDual_sup (I₀ : AddSubgroup E) (J₁ J₂ : Submodule R E) :
    starTraceDual I₀ (J₁ ⊔ J₂) = starTraceDual I₀ J₁ ⊓ starTraceDual I₀ J₂ := by
  refine le_antisymm
    (le_inf (starTraceDual_antitone I₀ le_sup_left) (starTraceDual_antitone I₀ le_sup_right)) ?_
  intro x hx y hy
  rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [mul_add, map_add]
  exact I₀.add_mem (hx.1 y₁ hy₁) (hx.2 y₂ hy₂)

/-- Evaluation `J ≤ (J♯)♯` (`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem le_starTraceDual_starTraceDual (I₀ : AddSubgroup E) (J : Submodule R E) :
    J ≤ starTraceDual I₀ (starTraceDual I₀ J) := fun x hx y hy ↦ mul_comm x y ▸ hy x hx

/-- `starTrace (star z) = starTrace z` (`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem starTrace_star (z : E) : StarAlgebra.starTrace (star z) = StarAlgebra.starTrace z := by
  rw [StarAlgebra.starTrace_apply, StarAlgebra.starTrace_apply, star_star, add_comm]

/-- `star`-invariance of `invDifferentSubmodule` (`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem star_mem_invDifferentSubmodule_iff
    (hR : ∀ r : R, ∃ r' : R, algebraMap R E r' = star (algebraMap R E r))
    {I₀ : AddSubgroup E} {x : E} :
    star x ∈ invDifferentSubmodule R I₀ ↔ x ∈ invDifferentSubmodule R I₀ := by
  have step : ∀ z : E, z ∈ invDifferentSubmodule R I₀ → star z ∈ invDifferentSubmodule R I₀ := by
    intro z hz
    rw [mem_invDifferentSubmodule_iff] at hz ⊢
    intro r
    obtain ⟨r', hr'⟩ := hR r
    have htr : StarAlgebra.starTrace (algebraMap R E r * star z) =
        StarAlgebra.starTrace (algebraMap R E r' * z) := by
      rw [← starTrace_star (algebraMap R E r' * z), star_mul, hr', star_star, mul_comm]
    exact htr ▸ hz r'
  exact ⟨fun hx ↦ star_star x ▸ step (star x) hx, step x⟩

end TraceDualSubmodule

section StarSubmodule

variable {R E : Type*} [CommRing R] [StarRing R] [CommRing E] [StarRing E]
  [Algebra R E] [StarModule R E]

/-- The conjugate `R`-submodule `{x : E | star x ∈ J}` (`\label{def:invdiff-star-trace-dual}`). -/
def starSubmodule (J : Submodule R E) : Submodule R E where
  carrier := {x : E | star x ∈ J}
  zero_mem' := by
    change star (0 : E) ∈ J
    rw [star_zero]
    exact J.zero_mem
  add_mem' {x₁ x₂} hx₁ hx₂ := by
    change star (x₁ + x₂) ∈ J
    rw [star_add]
    exact J.add_mem hx₁ hx₂
  smul_mem' r {x} hx := by
    change star (r • x) ∈ J
    rw [star_smul]
    exact J.smul_mem (star r) hx

/-- Membership in `starSubmodule J` (`\label{def:invdiff-star-trace-dual}`). -/
@[scoped simp, grind =]
theorem mem_starSubmodule_iff {J : Submodule R E} {x : E} :
    x ∈ starSubmodule J ↔ star x ∈ J := Iff.rfl

/-- `starSubmodule` is involutive (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[simp]
theorem starSubmodule_starSubmodule (J : Submodule R E) : starSubmodule (starSubmodule J) = J := by
  ext x
  simp only [mem_starSubmodule_iff, star_star]

/-- The conjugate of `(⊥ : Submodule R E)` is `⊥` (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[simp]
theorem starSubmodule_bot : starSubmodule (⊥ : Submodule R E) = ⊥ := by
  ext x
  simp only [mem_starSubmodule_iff, Submodule.mem_bot, star_eq_zero]

/-- `(1 : Submodule R E)` is self-conjugate (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[simp]
theorem starSubmodule_one : starSubmodule (1 : Submodule R E) = 1 := by
  ext x
  simp only [mem_starSubmodule_iff, Submodule.mem_one]
  have hmap : ∀ r : R, star (algebraMap R E r) = algebraMap R E (star r) := fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    exact ⟨star r, by rw [← hmap r, hr, star_star]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨star r, (hmap r).symm⟩

/-- Scaling commutes with `starSubmodule` (`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem starSubmodule_smul (c : E) (J : Submodule R E) :
    starSubmodule (c • J) = star c • starSubmodule J := by
  ext x
  simp only [mem_starSubmodule_iff, Submodule.mem_smul_pointwise_iff_exists, smul_eq_mul]
  refine ⟨?_, fun ⟨y, hy, hx⟩ ↦ ⟨star y, hy, hx ▸ by rw [star_mul, star_star, mul_comm]⟩⟩
  rintro ⟨y, hy, hyx⟩
  refine ⟨star y, by simpa only [mem_starSubmodule_iff, star_star] using hy, ?_⟩
  calc
    star c * star y = star (c * y) := by rw [star_mul, mul_comm]
    _ = star (star x) := congrArg star hyx
    _ = x := star_star x

/-- Conjugation commutes with `starTraceDual I₀` (`\label{prop:invdiff-trace-dual-functorial}`). -/
@[simp]
theorem starTraceDual_starSubmodule (I₀ : AddSubgroup E) (J : Submodule R E) :
    starTraceDual I₀ (starSubmodule J) = starSubmodule (starTraceDual I₀ J) := by
  ext x
  simp only [mem_starTraceDual_iff, mem_starSubmodule_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hy' : star y ∈ starSubmodule J := by simpa only [mem_starSubmodule_iff, star_star] using hy
    have htr : StarAlgebra.starTrace (star x * y) = StarAlgebra.starTrace (x * star y) := by
      rw [← starTrace_star (x * star y), star_mul, star_star, mul_comm]
    exact htr ▸ hx (star y) hy'
  · have htr : StarAlgebra.starTrace (x * y) = StarAlgebra.starTrace (star x * star y) := by
      rw [← starTrace_star (x * y), star_mul, mul_comm]
    exact htr ▸ hx (star y) hy

end StarSubmodule

section RelativeTraceDual

/-- Additive subgroup `im(R₀ → E)` (`\label{def:invdiff-star-trace-dual}`). -/
def baseRingSubgroup (R₀ E : Type*) [CommRing R₀] [CommRing E] [Algebra R₀ E] : AddSubgroup E :=
  (algebraMap R₀ E).range.toAddSubgroup

/-- Membership in `baseRingSubgroup R₀ E` (`\label{def:invdiff-star-trace-dual}`). -/
@[scoped simp, grind =]
theorem mem_baseRingSubgroup_iff {R₀ E : Type*} [CommRing R₀] [CommRing E] [Algebra R₀ E]
    {x : E} : x ∈ baseRingSubgroup R₀ E ↔ ∃ r₀ : R₀, algebraMap R₀ E r₀ = x := Iff.rfl

/-- `algebraMap R₀ E r₀ ∈ baseRingSubgroup R₀ E` (`\label{def:invdiff-star-trace-dual}`). -/
theorem algebraMap_mem_baseRingSubgroup {R₀ E : Type*} [CommRing R₀] [CommRing E] [Algebra R₀ E]
    (r₀ : R₀) : algebraMap R₀ E r₀ ∈ baseRingSubgroup R₀ E := ⟨r₀, rfl⟩

/-- `1 ∈ baseRingSubgroup R₀ E` (`\label{def:invdiff-star-trace-dual}`). -/
theorem one_mem_baseRingSubgroup (R₀ E : Type*) [CommRing R₀] [CommRing E] [Algebra R₀ E] :
    (1 : E) ∈ baseRingSubgroup R₀ E := ⟨1, map_one (algebraMap R₀ E)⟩

/-- Relative trace dual over `R₀` (`\label{def:invdiff-star-trace-dual}`). -/
def relTraceDual (R₀ : Type*) {R E : Type*} [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] (J : Submodule R E) : Submodule R E :=
  starTraceDual (baseRingSubgroup R₀ E) J

/-- Membership in `relTraceDual R₀ J` (`\label{def:invdiff-star-trace-dual}`). -/
@[scoped simp, grind =]
theorem mem_relTraceDual_iff {R₀ R E : Type*} [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] {J : Submodule R E} {x : E} :
    x ∈ relTraceDual R₀ J ↔
      ∀ y ∈ J, ∃ r₀ : R₀, algebraMap R₀ E r₀ = StarAlgebra.starTrace (x * y) := Iff.rfl

/-- Relative inverse different (`\label{def:invdiff-star-trace-dual}`). -/
def relInvDifferent (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] : Submodule R E :=
  invDifferentSubmodule R (baseRingSubgroup R₀ E)

/-- `relTraceDual R₀ 1 = relInvDifferent R₀ R E` (`\label{def:invdiff-star-trace-dual}`). -/
@[simp]
theorem relTraceDual_one (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] :
    relTraceDual R₀ (1 : Submodule R E) = relInvDifferent R₀ R E := rfl

/-- Membership in `relInvDifferent R₀ R E` (`\label{def:invdiff-star-trace-dual}`). -/
theorem mem_relInvDifferent_iff_forall {R₀ R E : Type*} [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] {x : E} :
    x ∈ relInvDifferent R₀ R E ↔
      ∀ r : R, StarAlgebra.starTrace (algebraMap R E r * x) ∈ baseRingSubgroup R₀ E :=
  mem_invDifferentSubmodule_iff

end RelativeTraceDual

section ScalarShiftOverField

variable {R₀ R E : Type*} [CommRing R₀] [CommRing R] [Field E] [StarRing E]
  [Algebra R₀ E] [Algebra R E]

/-- Scalar-shift law `starTraceDual I₀ (c • J) = c⁻¹ • starTraceDual I₀ J` for `c ≠ 0`
(`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem starTraceDual_smul_of_ne_zero (I₀ : AddSubgroup E) (J : Submodule R E) {c : E}
    (hc : c ≠ 0) : starTraceDual I₀ (c • J) = c⁻¹ • starTraceDual I₀ J := by
  ext x
  simp only [mem_starTraceDual_iff, Submodule.mem_smul_pointwise_iff_exists, smul_eq_mul]
  refine ⟨fun hx ↦ ⟨c * x, fun y hy ↦ ?_, inv_mul_cancel_left₀ hc x⟩, ?_⟩
  · have hmul : (c * x) * y = x * (c * y) := by ring
    exact hmul ▸ hx (c * y) ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
    have hmul : c⁻¹ * z * (c * y) = z * y := by linear_combination z * y * mul_inv_cancel₀ hc
    exact hmul ▸ hz y hy

/-- `starTraceDual I₀ (c • 1) = c⁻¹ • invDifferentSubmodule R I₀`
(`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem starTraceDual_smul_one (I₀ : AddSubgroup E) {c : E} (hc : c ≠ 0) :
    starTraceDual I₀ (c • (1 : Submodule R E)) = c⁻¹ • invDifferentSubmodule R I₀ :=
  starTraceDual_smul_of_ne_zero I₀ (1 : Submodule R E) hc

/-- `relTraceDual R₀ (c • J) = c⁻¹ • relTraceDual R₀ J`
(`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem relTraceDual_smul_of_ne_zero (J : Submodule R E) {c : E} (hc : c ≠ 0) :
    relTraceDual R₀ (c • J) = c⁻¹ • relTraceDual R₀ J :=
  starTraceDual_smul_of_ne_zero (baseRingSubgroup R₀ E) J hc

/-- `relTraceDual R₀ (c • 1) = c⁻¹ • relInvDifferent R₀ R E`
(`\label{prop:invdiff-trace-dual-functorial}`). -/
theorem relTraceDual_smul_one {c : E} (hc : c ≠ 0) :
    relTraceDual R₀ (c • (1 : Submodule R E)) = c⁻¹ • relInvDifferent R₀ R E :=
  starTraceDual_smul_one (baseRingSubgroup R₀ E) hc

end ScalarShiftOverField

/-! ### Section 2: Characteristic-Free Root-Difference Identities and Cramer Coordinates -/

section RootDiffRing

variable {E : Type*} [CommRing E] [StarRing E]

/-- Root difference `δ(θ) = θ - star θ` (`\label{def:invdiff-root-diff-order}`). -/
def rootDiff (θ : E) : E := θ - star θ

/-- Definitional formula for `rootDiff θ` (`\label{def:invdiff-root-diff-order}`). -/
theorem rootDiff_def (θ : E) : rootDiff θ = θ - star θ := rfl

/-- `rootDiff θ ∈ skewAdjoint E` (`\label{lem:invdiff-root-diff-trace}`). -/
@[scoped simp]
theorem rootDiff_mem_skewAdjoint (θ : E) : rootDiff θ ∈ skewAdjoint E :=
  sub_star_self_mem_skewAdjoint θ

/-- `star (rootDiff θ) = -rootDiff θ` (`\label{lem:invdiff-root-diff-trace}`). -/
@[scoped simp]
theorem star_rootDiff (θ : E) : star (rootDiff θ) = -rootDiff θ :=
  skewAdjoint.mem_iff.mp (rootDiff_mem_skewAdjoint θ)

/-- `rootDiff θ ≠ 0 ↔ star θ ≠ θ` (`\label{lem:invdiff-root-diff-trace}`). -/
@[scoped simp]
theorem rootDiff_ne_zero_iff {θ : E} : rootDiff θ ≠ 0 ↔ star θ ≠ θ := by
  rw [rootDiff_def, ne_eq, sub_eq_zero, eq_comm]

/-- Self-adjoint times skew-adjoint has `starTrace = 0` (`\label{lem:invdiff-root-diff-trace}`). -/
theorem starTrace_mul_eq_zero_of_isSelfAdjoint_of_mem_skewAdjoint {s k : E}
    (hs : IsSelfAdjoint s) (hk : k ∈ skewAdjoint E) : StarAlgebra.starTrace (s * k) = 0 := by
  apply StarAlgebra.starTrace_eq_zero_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_mul, hs.star_eq, skewAdjoint.mem_iff.mp hk, neg_mul, mul_comm]

/-- Cramer identity `x * rootDiff θ = starTrace (-star θ * x) + starTrace x * θ`
(`\label{lem:invdiff-root-diff-trace}`). -/
theorem mul_rootDiff_eq_starTrace (θ x : E) :
    x * rootDiff θ = StarAlgebra.starTrace (-star θ * x) + StarAlgebra.starTrace x * θ := by
  rw [rootDiff_def, StarAlgebra.starTrace_apply, StarAlgebra.starTrace_apply, star_mul, star_neg,
    star_star]
  ring

end RootDiffRing

section RootDiffField

variable {E : Type*} [Field E] [StarRing E]

/-- `(rootDiff θ)⁻¹ ∈ skewAdjoint E` (`\label{lem:invdiff-root-diff-trace}`). -/
@[scoped simp]
theorem inv_rootDiff_mem_skewAdjoint (θ : E) : (rootDiff θ)⁻¹ ∈ skewAdjoint E := by
  rw [skewAdjoint.mem_iff, star_inv₀, star_rootDiff, inv_neg]

/-- `star ((rootDiff θ)⁻¹) = -(rootDiff θ)⁻¹` (`\label{lem:invdiff-root-diff-trace}`). -/
theorem star_inv_rootDiff (θ : E) : star (rootDiff θ)⁻¹ = -(rootDiff θ)⁻¹ :=
  skewAdjoint.mem_iff.mp (inv_rootDiff_mem_skewAdjoint θ)

/-- `starTrace ((rootDiff θ)⁻¹) = 0` (`\label{lem:invdiff-root-diff-trace}`). -/
theorem starTrace_inv_rootDiff (θ : E) : StarAlgebra.starTrace (rootDiff θ)⁻¹ = 0 :=
  StarAlgebra.starTrace_eq_zero_of_mem_skewAdjoint (inv_rootDiff_mem_skewAdjoint θ)

/-- `starTrace (θ * (rootDiff θ)⁻¹) = 1` (`\label{lem:invdiff-root-diff-trace}`). -/
theorem starTrace_mul_inv_rootDiff {θ : E} (hθ : star θ ≠ θ) :
    StarAlgebra.starTrace (θ * (rootDiff θ)⁻¹) = 1 := by
  have hinv : (θ - star θ) * (rootDiff θ)⁻¹ = 1 := mul_inv_cancel₀ (rootDiff_ne_zero_iff.mpr hθ)
  rw [StarAlgebra.starTrace_apply, star_mul, star_inv_rootDiff]
  linear_combination hinv

/-- `starTrace (star θ * (rootDiff θ)⁻¹) = -1` (`\label{lem:invdiff-root-diff-trace}`). -/
theorem starTrace_star_mul_inv_rootDiff {θ : E} (hθ : star θ ≠ θ) :
    StarAlgebra.starTrace (star θ * (rootDiff θ)⁻¹) = -1 := by
  have hinv : (θ - star θ) * (rootDiff θ)⁻¹ = 1 := mul_inv_cancel₀ (rootDiff_ne_zero_iff.mpr hθ)
  rw [StarAlgebra.starTrace_apply, star_mul, star_star, star_inv_rootDiff]
  linear_combination -hinv

/-- `starTrace (θ ^ 2 * (rootDiff θ)⁻¹) = starTrace θ` (`\label{lem:invdiff-root-diff-trace}`). -/
theorem starTrace_sq_mul_inv_rootDiff {θ : E} (hθ : star θ ≠ θ) :
    StarAlgebra.starTrace (θ ^ 2 * (rootDiff θ)⁻¹) = StarAlgebra.starTrace θ := by
  have hinv : (θ - star θ) * (rootDiff θ)⁻¹ = 1 := mul_inv_cancel₀ (rootDiff_ne_zero_iff.mpr hθ)
  rw [StarAlgebra.starTrace_apply, StarAlgebra.starTrace_apply, star_mul, star_pow,
    star_inv_rootDiff]
  linear_combination (θ + star θ) * hinv

/-- `starTrace ((α + β * θ) * (rootDiff θ)⁻¹) = β` (`\label{lem:invdiff-root-diff-trace}`). -/
theorem starTrace_linear_mul_inv_rootDiff {θ α β : E} (hθ : star θ ≠ θ)
    (hα : IsSelfAdjoint α) (hβ : IsSelfAdjoint β) :
    StarAlgebra.starTrace ((α + β * θ) * (rootDiff θ)⁻¹) = β := by
  rw [add_mul, map_add]
  have h₁ := starTrace_mul_eq_zero_of_isSelfAdjoint_of_mem_skewAdjoint hα
    (inv_rootDiff_mem_skewAdjoint θ)
  have htr := starTrace_mul_inv_rootDiff hθ
  rw [StarAlgebra.starTrace_apply, star_mul] at htr
  have h₂ : StarAlgebra.starTrace (β * θ * (rootDiff θ)⁻¹) = β := by
    rw [StarAlgebra.starTrace_apply, star_mul, star_mul, hβ.star_eq]
    linear_combination β * htr
  rw [h₁, h₂, zero_add]

/-- `starTrace (-star θ * ((α + β * θ) * (rootDiff θ)⁻¹)) = α`
(`\label{lem:invdiff-root-diff-trace}`). -/
theorem starTrace_neg_star_mul_linear_inv_rootDiff {θ α β : E} (hθ : star θ ≠ θ)
    (hα : IsSelfAdjoint α) (hβ : IsSelfAdjoint β) :
    StarAlgebra.starTrace (-star θ * ((α + β * θ) * (rootDiff θ)⁻¹)) = α := by
  have hsplit : -star θ * ((α + β * θ) * (rootDiff θ)⁻¹) =
      -(α * (star θ * (rootDiff θ)⁻¹)) - (β * StarAlgebra.starNorm θ) * (rootDiff θ)⁻¹ := by
    rw [StarAlgebra.starNorm_apply]
    ring
  rw [hsplit, map_sub, map_neg]
  have hβN : IsSelfAdjoint (β * StarAlgebra.starNorm θ) := by
    rw [isSelfAdjoint_iff, star_mul, hβ.star_eq, (StarAlgebra.isSelfAdjoint_starNorm θ).star_eq,
      mul_comm]
  have h₂ := starTrace_mul_eq_zero_of_isSelfAdjoint_of_mem_skewAdjoint hβN
    (inv_rootDiff_mem_skewAdjoint θ)
  have htr := starTrace_star_mul_inv_rootDiff hθ
  rw [StarAlgebra.starTrace_apply] at htr
  have h₁ : StarAlgebra.starTrace (α * (star θ * (rootDiff θ)⁻¹)) = -α := by
    rw [StarAlgebra.starTrace_apply, star_mul, hα.star_eq]
    linear_combination α * htr
  rw [h₁, h₂, neg_neg, sub_zero]

/-- Unique self-adjoint Cramer coordinates `w = α + β * θ`
(`\label{lem:invdiff-root-diff-trace}`). -/
theorem existsUnique_isSelfAdjoint_coords {θ : E} (hθ : star θ ≠ θ) (w : E) :
    ∃! p : E × E, IsSelfAdjoint p.1 ∧ IsSelfAdjoint p.2 ∧ w = p.1 + p.2 * θ := by
  have hδ : rootDiff θ ≠ 0 := rootDiff_ne_zero_iff.mpr hθ
  let z : E := w * (rootDiff θ)⁻¹
  refine ⟨(StarAlgebra.starTrace (-star θ * z), StarAlgebra.starTrace z),
    ⟨StarAlgebra.isSelfAdjoint_starTrace _, StarAlgebra.isSelfAdjoint_starTrace _,
      (inv_mul_cancel_right₀ hδ w).symm.trans (mul_rootDiff_eq_starTrace θ z)⟩, ?_⟩
  rintro ⟨α, β⟩ ⟨hα, hβ, hw⟩
  have hz_eq : z = (α + β * θ) * (rootDiff θ)⁻¹ := by rw [← hw]
  refine Prod.ext ?_ ?_
  · rw [hz_eq, starTrace_neg_star_mul_linear_inv_rootDiff hθ hα hβ]
  · rw [hz_eq, starTrace_linear_mul_inv_rootDiff hθ hα hβ]

end RootDiffField

/-! ### Section 3: Monogenic Quadratic Star Orders, Dual Basis, and Double-Dual Involution -/

/-- Monogenic quadratic star order structure on `(R₀, R, E)` generated over `R₀` by `gen : R` with
`star θ ≠ θ` in `E` (`\label{def:invdiff-root-diff-order}`). -/
structure QuadraticStarOrder (R₀ R E : Type*) [CommRing R₀] [CommRing R] [Field E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] where
  /-- Distinguished integral generator `θ₀ ∈ R`. -/
  gen : R
  /-- Separable involutive condition `star θ ≠ θ` in `E`. -/
  star_gen_ne : star (algebraMap R E gen) ≠ algebraMap R E gen
  /-- Every scalar from `R₀` maps to a self-adjoint element of `E`. -/
  isSelfAdjoint_algebraMap : ∀ r₀ : R₀, IsSelfAdjoint (algebraMap R₀ E r₀)
  /-- The image of `R₀` in `E` is contained in `(1 : Submodule R E)`. -/
  algebraMap_mem_one : ∀ r₀ : R₀, algebraMap R₀ E r₀ ∈ (1 : Submodule R E)
  /-- The conjugate `star (algebraMap R E gen)` lies in `(1 : Submodule R E)`. -/
  star_gen_mem_one : star (algebraMap R E gen) ∈ (1 : Submodule R E)
  /-- Every element of `R` maps to `c₀ + c₁ * θ` in `E` for some `c₀, c₁ : R₀`. -/
  exists_coords : ∀ r : R, ∃ c₀ c₁ : R₀,
    algebraMap R E r = algebraMap R₀ E c₀ + algebraMap R₀ E c₁ * algebraMap R E gen

namespace QuadraticStarOrder

section GeneralOrder

variable {R₀ R E : Type*} [CommRing R₀] [CommRing R] [Field E] [StarRing E]
  [Algebra R₀ E] [Algebra R E]

/-- Constructs a `QuadraticStarOrder R₀ R E` from any `R₀`-basis `b : Module.Basis (Fin 2) R₀ R`
with `b 0 = 1` (`\label{def:invdiff-root-diff-order}`). -/
noncomputable def ofBasis [Algebra R₀ R] [IsScalarTower R₀ R E] (b : Module.Basis (Fin 2) R₀ R)
    (hb0 : b 0 = 1) (hθ : star (algebraMap R E (b 1)) ≠ algebraMap R E (b 1))
    (hR₀ : ∀ r₀ : R₀, IsSelfAdjoint (algebraMap R₀ E r₀))
    (hstar : star (algebraMap R E (b 1)) ∈ (1 : Submodule R E)) :
    QuadraticStarOrder R₀ R E where
  gen := b 1
  star_gen_ne := hθ
  isSelfAdjoint_algebraMap := hR₀
  algebraMap_mem_one r₀ := Submodule.mem_one.mpr ⟨algebraMap R₀ R r₀,
    (IsScalarTower.algebraMap_apply R₀ R E r₀).symm⟩
  star_gen_mem_one := hstar
  exists_coords r := by
    refine ⟨b.repr r 0, b.repr r 1, ?_⟩
    have hr := (b.sum_repr r).symm
    rw [Fin.sum_univ_two, hb0, Algebra.smul_def, mul_one, Algebra.smul_def] at hr
    calc
      algebraMap R E r = algebraMap R E
          (algebraMap R₀ R (b.repr r 0) + algebraMap R₀ R (b.repr r 1) * b 1) :=
        congrArg (algebraMap R E) hr
      _ = algebraMap R₀ E (b.repr r 0) + algebraMap R₀ E (b.repr r 1) * algebraMap R E (b 1) := by
        rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply R₀ R E,
          ← IsScalarTower.algebraMap_apply R₀ R E]

/-- `rootDiff (algebraMap R E Q.gen) ≠ 0` (`\label{thm:invdiff-dual-basis}`). -/
theorem rootDiff_gen_ne_zero (Q : QuadraticStarOrder R₀ R E) :
    rootDiff (algebraMap R E Q.gen) ≠ 0 :=
  rootDiff_ne_zero_iff.mpr Q.star_gen_ne

/-- Exact Dual-Basis Theorem: `relInvDifferent R₀ R E = (rootDiff θ)⁻¹ • (1 : Submodule R E)`
(`\label{thm:invdiff-dual-basis}`). -/
theorem relInvDifferent_eq_inv_rootDiff_smul_one (Q : QuadraticStarOrder R₀ R E) :
    relInvDifferent R₀ R E = (rootDiff (algebraMap R E Q.gen))⁻¹ • (1 : Submodule R E) := by
  let θ : E := algebraMap R E Q.gen
  have hδ : rootDiff θ ≠ 0 := Q.rootDiff_gen_ne_zero
  ext x
  rw [mem_relInvDifferent_iff_forall, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := hx 1
    rw [map_one, one_mul] at hb
    obtain ⟨r_conj, hr_conj⟩ := Submodule.mem_one.mp Q.star_gen_mem_one
    obtain ⟨a, ha⟩ := hx (-r_conj)
    rw [map_neg, hr_conj] at ha
    have hxδ : x * rootDiff θ = algebraMap R₀ E a + algebraMap R₀ E b * θ := by
      rw [mul_rootDiff_eq_starTrace θ x, ← ha, ← hb]
    obtain ⟨ra, hra⟩ := Submodule.mem_one.mp (Q.algebraMap_mem_one a)
    obtain ⟨rb, hrb⟩ := Submodule.mem_one.mp (Q.algebraMap_mem_one b)
    refine ⟨algebraMap R E (ra + rb * Q.gen), Submodule.mem_one.mpr ⟨ra + rb * Q.gen, rfl⟩, ?_⟩
    rw [smul_eq_mul, map_add, map_mul, hra, hrb, ← hxδ]
    change (rootDiff θ)⁻¹ * (x * rootDiff θ) = x
    rw [mul_comm x (rootDiff θ), inv_mul_cancel_left₀ hδ x]
  · rintro ⟨y, hy, rfl⟩ r
    obtain ⟨r₁, rfl⟩ := Submodule.mem_one.mp hy
    rw [smul_eq_mul]
    obtain ⟨c₀, c₁, hc⟩ := Q.exists_coords (r * r₁)
    have hmul : algebraMap R E r * ((rootDiff θ)⁻¹ * algebraMap R E r₁) =
        (algebraMap R₀ E c₀ + algebraMap R₀ E c₁ * θ) * (rootDiff θ)⁻¹ := by
      rw [← hc, map_mul]
      ring
    change StarAlgebra.starTrace (algebraMap R E r * ((rootDiff θ)⁻¹ * algebraMap R E r₁)) ∈ _
    rw [hmul, starTrace_linear_mul_inv_rootDiff Q.star_gen_ne (Q.isSelfAdjoint_algebraMap c₀)
      (Q.isSelfAdjoint_algebraMap c₁)]
    exact algebraMap_mem_baseRingSubgroup c₁

/-- Pointwise membership criterion for `relInvDifferent R₀ R E`
(`\label{thm:invdiff-dual-basis}`). -/
theorem mem_relInvDifferent_iff (Q : QuadraticStarOrder R₀ R E) {x : E} :
    x ∈ relInvDifferent R₀ R E ↔
      rootDiff (algebraMap R E Q.gen) * x ∈ (1 : Submodule R E) := by
  have hδ : rootDiff (algebraMap R E Q.gen) ≠ 0 := Q.rootDiff_gen_ne_zero
  rw [Q.relInvDifferent_eq_inv_rootDiff_smul_one, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨?_, fun hx ↦ ⟨rootDiff (algebraMap R E Q.gen) * x, hx, inv_mul_cancel_left₀ hδ x⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [smul_eq_mul, mul_inv_cancel_left₀ hδ]

/-- The dual generator `θ * (rootDiff θ)⁻¹` lies in `relInvDifferent R₀ R E`
(`\label{thm:invdiff-dual-basis}`). -/
theorem gen_mul_inv_rootDiff_mem_relInvDifferent (Q : QuadraticStarOrder R₀ R E) :
    algebraMap R E Q.gen * (rootDiff (algebraMap R E Q.gen))⁻¹ ∈ relInvDifferent R₀ R E := by
  rw [Q.mem_relInvDifferent_iff]
  have hmul : rootDiff (algebraMap R E Q.gen) *
      (algebraMap R E Q.gen * (rootDiff (algebraMap R E Q.gen))⁻¹) = algebraMap R E Q.gen := by
    linear_combination algebraMap R E Q.gen * mul_inv_cancel₀ Q.rootDiff_gen_ne_zero
  rw [hmul]
  exact Submodule.mem_one.mpr ⟨Q.gen, rfl⟩

/-- `1 ∈ StarAlgebra.starTrace '' relInvDifferent R₀ R E` without division by `2`
(`\label{thm:invdiff-dual-basis}`). -/
theorem one_mem_image_starTrace_relInvDifferent (Q : QuadraticStarOrder R₀ R E) :
    (1 : E) ∈ StarAlgebra.starTrace '' (relInvDifferent R₀ R E : Set E) :=
  ⟨algebraMap R E Q.gen * (rootDiff (algebraMap R E Q.gen))⁻¹,
    Q.gen_mul_inv_rootDiff_mem_relInvDifferent, starTrace_mul_inv_rootDiff Q.star_gen_ne⟩

/-- Exact surjectivity `StarAlgebra.starTrace '' relInvDifferent R₀ R E = baseRingSubgroup R₀ E`
(`\label{thm:invdiff-dual-basis}`). -/
theorem image_starTrace_relInvDifferent (Q : QuadraticStarOrder R₀ R E) :
    StarAlgebra.starTrace '' (relInvDifferent R₀ R E : Set E) =
      (baseRingSubgroup R₀ E : Set E) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 := (mem_relInvDifferent_iff_forall.mp hx) 1
    rwa [map_one, one_mul] at hx1
  · rintro ⟨c, rfl⟩
    let θ : E := algebraMap R E Q.gen
    refine ⟨algebraMap R₀ E c * θ * (rootDiff θ)⁻¹, ?_, ?_⟩
    · rw [Q.mem_relInvDifferent_iff]
      obtain ⟨rc, hrc⟩ := Submodule.mem_one.mp (Q.algebraMap_mem_one c)
      have hmul : rootDiff θ * (algebraMap R₀ E c * θ * (rootDiff θ)⁻¹) =
          algebraMap R E (rc * Q.gen) := by
        rw [map_mul, hrc]
        linear_combination algebraMap R₀ E c * θ * mul_inv_cancel₀ Q.rootDiff_gen_ne_zero
      rw [hmul]
      exact Submodule.mem_one.mpr ⟨rc * Q.gen, rfl⟩
    · have hlin : algebraMap R₀ E c * θ * (rootDiff θ)⁻¹ =
          (0 + algebraMap R₀ E c * θ) * (rootDiff θ)⁻¹ := by ring
      rw [hlin]
      exact starTrace_linear_mul_inv_rootDiff Q.star_gen_ne (IsSelfAdjoint.zero E)
        (Q.isSelfAdjoint_algebraMap c)

/-- Explicit generator of `relInvDifferent` for a rank-2 basis order `ofBasis`
(`\label{thm:invdiff-dual-basis}`). -/
theorem relInvDifferent_ofBasis [Algebra R₀ R] [IsScalarTower R₀ R E]
    (b : Module.Basis (Fin 2) R₀ R) (hb0 : b 0 = 1)
    (hθ : star (algebraMap R E (b 1)) ≠ algebraMap R E (b 1))
    (hR₀ : ∀ r₀ : R₀, IsSelfAdjoint (algebraMap R₀ E r₀))
    (hstar : star (algebraMap R E (b 1)) ∈ (1 : Submodule R E)) :
    relInvDifferent R₀ R E =
      (rootDiff (algebraMap R E (ofBasis b hb0 hθ hR₀ hstar).gen))⁻¹ • (1 : Submodule R E) :=
  (ofBasis b hb0 hθ hR₀ hstar).relInvDifferent_eq_inv_rootDiff_smul_one

/-- Dual-basis trace-`1` witness in `relInvDifferent` for `ofBasis`
(`\label{thm:invdiff-dual-basis}`). -/
theorem gen_mul_inv_rootDiff_ofBasis_mem [Algebra R₀ R] [IsScalarTower R₀ R E]
    (b : Module.Basis (Fin 2) R₀ R) (hb0 : b 0 = 1)
    (hθ : star (algebraMap R E (b 1)) ≠ algebraMap R E (b 1))
    (hR₀ : ∀ r₀ : R₀, IsSelfAdjoint (algebraMap R₀ E r₀))
    (hstar : star (algebraMap R E (b 1)) ∈ (1 : Submodule R E)) :
    let θ := algebraMap R E (ofBasis b hb0 hθ hR₀ hstar).gen
    θ * (rootDiff θ)⁻¹ ∈ relInvDifferent R₀ R E ∧
      StarAlgebra.starTrace (θ * (rootDiff θ)⁻¹) = 1 :=
  ⟨(ofBasis b hb0 hθ hR₀ hstar).gen_mul_inv_rootDiff_mem_relInvDifferent,
    starTrace_mul_inv_rootDiff (ofBasis b hb0 hθ hR₀ hstar).star_gen_ne⟩

/-- Relative trace dual of a nonzero principal fractional submodule `c • 1`
(`\label{thm:invdiff-double-dual}`). -/
theorem relTraceDual_smul_one_eq (Q : QuadraticStarOrder R₀ R E) {c : E} (hc : c ≠ 0) :
    relTraceDual R₀ (c • (1 : Submodule R E)) =
      (c⁻¹ * (rootDiff (algebraMap R E Q.gen))⁻¹) • (1 : Submodule R E) := by
  rw [relTraceDual_smul_one hc, Q.relInvDifferent_eq_inv_rootDiff_smul_one, smul_smul]

/-- Fractional product `(c • 1) * relTraceDual R₀ (c • 1) = relInvDifferent R₀ R E` for `c ≠ 0`
(`\label{thm:invdiff-double-dual}`). -/
theorem smul_one_mul_relTraceDual_eq_relInvDifferent (Q : QuadraticStarOrder R₀ R E) {c : E}
    (hc : c ≠ 0) :
    (c • (1 : Submodule R E)) * relTraceDual R₀ (c • (1 : Submodule R E)) =
      relInvDifferent R₀ R E := by
  let δ : E := rootDiff (algebraMap R E Q.gen)
  rw [Q.relTraceDual_smul_one_eq hc, Q.relInvDifferent_eq_inv_rootDiff_smul_one]
  refine le_antisymm ?_ ?_
  · rw [Submodule.mul_le]
    intro u hu v hv
    obtain ⟨y₁, hy₁, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists u c 1).mp hu
    obtain ⟨r₁, rfl⟩ := Submodule.mem_one.mp hy₁
    obtain ⟨y₂, hy₂, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists v (c⁻¹ * δ⁻¹) 1).mp hv
    obtain ⟨r₂, rfl⟩ := Submodule.mem_one.mp hy₂
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨algebraMap R E (r₁ * r₂), Submodule.mem_one.mpr ⟨r₁ * r₂, rfl⟩, ?_⟩
    simp only [smul_eq_mul, map_mul]
    linear_combination -(δ⁻¹ * algebraMap R E r₁ * algebraMap R E r₂) * mul_inv_cancel₀ hc
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x δ⁻¹ 1).mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    have hc1 : c ∈ c • (1 : Submodule R E) :=
      (Submodule.mem_smul_pointwise_iff_exists c c 1).mpr
        ⟨1, Submodule.mem_one.mpr ⟨1, map_one (algebraMap R E)⟩, mul_one c⟩
    have hr2 : c⁻¹ * δ⁻¹ * algebraMap R E r ∈ (c⁻¹ * δ⁻¹) • (1 : Submodule R E) :=
      (Submodule.mem_smul_pointwise_iff_exists _ (c⁻¹ * δ⁻¹) 1).mpr
        ⟨algebraMap R E r, Submodule.mem_one.mpr ⟨r, rfl⟩, rfl⟩
    have hprod := Submodule.mul_mem_mul hc1 hr2
    have heq : c * (c⁻¹ * δ⁻¹ * algebraMap R E r) = δ⁻¹ • algebraMap R E r := by
      rw [smul_eq_mul]
      linear_combination (δ⁻¹ * algebraMap R E r) * mul_inv_cancel₀ hc
    rwa [heq] at hprod

/-- Trace surjectivity on `(c • 1) * relTraceDual R₀ (c • 1)`
(`\label{thm:invdiff-double-dual}`). -/
theorem image_starTrace_mul_relTraceDual (Q : QuadraticStarOrder R₀ R E) {c : E} (hc : c ≠ 0) :
    StarAlgebra.starTrace ''
        (((c • (1 : Submodule R E)) * relTraceDual R₀ (c • (1 : Submodule R E)) :
          Submodule R E) : Set E) =
      (baseRingSubgroup R₀ E : Set E) := by
  rw [Q.smul_one_mul_relTraceDual_eq_relInvDifferent hc, Q.image_starTrace_relInvDifferent]

/-- Surjectivity of `x ↦ starTrace (c * x)` on `J♯` (`\label{thm:invdiff-double-dual}`). -/
theorem image_starTrace_smul_relTraceDual (Q : QuadraticStarOrder R₀ R E) {c : E} (hc : c ≠ 0) :
    (fun x ↦ StarAlgebra.starTrace (c * x)) ''
        (relTraceDual R₀ (c • (1 : Submodule R E)) : Set E) =
      (baseRingSubgroup R₀ E : Set E) := by
  rw [← Q.image_starTrace_relInvDifferent, relTraceDual_smul_one hc]
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists, smul_eq_mul]
  refine ⟨?_, fun ⟨z, hz, hy⟩ ↦ ⟨c⁻¹ * z, ⟨z, hz, rfl⟩, hy ▸ by rw [mul_inv_cancel_left₀ hc]⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz, by rw [mul_inv_cancel_left₀ hc]⟩

/-- Double-Dual Involution `(J♯)♯ = J` for `J = c • 1` (`\label{thm:invdiff-double-dual}`). -/
theorem relTraceDual_relTraceDual_smul_one (Q : QuadraticStarOrder R₀ R E) {c : E} (hc : c ≠ 0) :
    relTraceDual R₀ (relTraceDual R₀ (c • (1 : Submodule R E))) = c • (1 : Submodule R E) := by
  let δ : E := rootDiff (algebraMap R E Q.gen)
  have hδ : δ ≠ 0 := Q.rootDiff_gen_ne_zero
  rw [Q.relTraceDual_smul_one_eq hc,
    Q.relTraceDual_smul_one_eq (mul_ne_zero (inv_ne_zero hc) (inv_ne_zero hδ))]
  have hinv : (c⁻¹ * δ⁻¹)⁻¹ * δ⁻¹ = c := by
    rw [mul_inv_rev, inv_inv, inv_inv, mul_comm δ c, mul_assoc, mul_inv_cancel₀ hδ, mul_one]
  rw [hinv]

end GeneralOrder

end QuadraticStarOrder

/-! ### Section 4: Canonical Quadratic-Algebra Orders and Discriminant Unit Criterion -/

section QuadraticAlgebraOrders

/-- `rootDiff ω ^ 2 = algebraMap (discr a b)` (`\label{prop:invdiff-quadratic-algebra-order}`). -/
theorem rootDiff_quadraticAlgebra_omega_sq {R₀ : Type*} [CommRing R₀] (a b : R₀) :
    rootDiff (ω : QuadraticAlgebra R₀ a b) ^ 2 =
      algebraMap R₀ (QuadraticAlgebra R₀ a b) (QuadraticAlgebra.discr a b) := by
  ext
  · simp only [rootDiff_def, sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.discr_def]
    ring
  · simp only [rootDiff_def, sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_im]
    ring

/-- `norm (rootDiff ω) = -discr a b` (`\label{prop:invdiff-quadratic-algebra-order}`). -/
@[scoped simp]
theorem norm_rootDiff_quadraticAlgebra_omega {R₀ : Type*} [CommRing R₀] (a b : R₀) :
    QuadraticAlgebra.norm (rootDiff (ω : QuadraticAlgebra R₀ a b)) =
      -QuadraticAlgebra.discr a b := by
  simp only [rootDiff_def, QuadraticAlgebra.norm_def, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.discr_def]
  ring

/-- `IsUnit (rootDiff ω) ↔ IsUnit (discr a b)` (`\label{prop:invdiff-quadratic-algebra-order}`). -/
theorem isUnit_rootDiff_quadraticAlgebra_omega_iff {R₀ : Type*} [CommRing R₀] (a b : R₀) :
    IsUnit (rootDiff (ω : QuadraticAlgebra R₀ a b)) ↔ IsUnit (QuadraticAlgebra.discr a b) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, norm_rootDiff_quadraticAlgebra_omega]
  exact ⟨fun h ↦ neg_neg (QuadraticAlgebra.discr a b) ▸ h.neg, IsUnit.neg⟩

/-- Integral quadratic order subring (`\label{prop:invdiff-quadratic-algebra-order}`). -/
def quadraticOrderSubring (R₀ F : Type*) [CommRing R₀] [CommRing F] [Algebra R₀ F] (a b : R₀) :
    Subring (QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)) :=
  (QuadraticAlgebra.mapRingHom (algebraMap R₀ F) a b).range

/-- Membership in `quadraticOrderSubring` (`\label{prop:invdiff-quadratic-algebra-order}`). -/
@[scoped simp]
theorem mem_quadraticOrderSubring_iff {R₀ F : Type*} [CommRing R₀] [CommRing F] [Algebra R₀ F]
    {a b : R₀} {z : QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)} :
    z ∈ quadraticOrderSubring R₀ F a b ↔
      ∃ w : QuadraticAlgebra R₀ a b, QuadraticAlgebra.mapRingHom (algebraMap R₀ F) a b w = z :=
  Iff.rfl

/-- `ω ∈ quadraticOrderSubring R₀ F a b` (`\label{prop:invdiff-quadratic-algebra-order}`). -/
theorem omega_mem_quadraticOrderSubring (R₀ F : Type*) [CommRing R₀] [CommRing F] [Algebra R₀ F]
    (a b : R₀) :
    (ω : QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)) ∈
      quadraticOrderSubring R₀ F a b :=
  ⟨ω, QuadraticAlgebra.mapRingHom_omega (algebraMap R₀ F) a b⟩

/-- `star ω ∈ quadraticOrderSubring R₀ F a b` (`\label{prop:invdiff-quadratic-algebra-order}`). -/
theorem star_omega_mem_quadraticOrderSubring (R₀ F : Type*) [CommRing R₀] [CommRing F]
    [Algebra R₀ F] (a b : R₀) :
    star (ω : QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)) ∈
      quadraticOrderSubring R₀ F a b :=
  ⟨star ω, by rw [QuadraticAlgebra.mapRingHom_star, QuadraticAlgebra.mapRingHom_omega]⟩

/-- Canonical `QuadraticStarOrder` for `QuadraticAlgebra`
(`\label{prop:invdiff-quadratic-algebra-order}`). -/
def QuadraticStarOrder.ofQuadraticAlgebra (R₀ F : Type*) [CommRing R₀] [Field F] [Algebra R₀ F]
    (a b : R₀) [Fact (∀ r : F, r ^ 2 ≠ algebraMap R₀ F a + algebraMap R₀ F b * r)]
    (hsep : algebraMap R₀ F b ≠ 0 ∨ (2 : F) ≠ 0) :
    QuadraticStarOrder R₀ (quadraticOrderSubring R₀ F a b)
      (QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)) where
  gen := ⟨ω, omega_mem_quadraticOrderSubring R₀ F a b⟩
  star_gen_ne heq := by
    have heq' : star (ω : QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)) = ω := heq
    have hre := congrArg QuadraticAlgebra.re heq'
    have him := congrArg QuadraticAlgebra.im heq'
    simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega, zero_add, mul_one] at hre him
    exact hsep.elim (fun hb ↦ hb hre) (fun h2 ↦ h2 (by linear_combination -him))
  isSelfAdjoint_algebraMap r₀ := by
    rw [isSelfAdjoint_iff]
    ext
    · change algebraMap R₀ F r₀ + algebraMap R₀ F b * 0 = algebraMap R₀ F r₀
      ring
    · change -(0 : F) = 0
      ring
  algebraMap_mem_one r₀ := by
    refine Submodule.mem_one.mpr ⟨⟨algebraMap R₀ _ r₀, ⟨algebraMap R₀ _ r₀, ?_⟩⟩, rfl⟩
    ext
    · rfl
    · exact map_zero (algebraMap R₀ F)
  star_gen_mem_one := Submodule.mem_one.mpr
    ⟨⟨star ω, star_omega_mem_quadraticOrderSubring R₀ F a b⟩, rfl⟩
  exists_coords := by
    rintro ⟨_, ⟨w, rfl⟩⟩
    refine ⟨w.re, w.im, ?_⟩
    ext
    · change algebraMap R₀ F w.re =
        algebraMap R₀ F w.re + (algebraMap R₀ F w.im * 0 + algebraMap R₀ F a * 0 * 1)
      ring
    · change algebraMap R₀ F w.im =
        0 + (algebraMap R₀ F w.im * 1 + 0 * 0 + algebraMap R₀ F b * 0 * 1)
      ring

/-- Explicit relative inverse different of `quadraticOrderSubring R₀ F a b`
(`\label{prop:invdiff-quadratic-algebra-order}`). -/
theorem relInvDifferent_quadraticOrderSubring (R₀ F : Type*) [CommRing R₀] [Field F] [Algebra R₀ F]
    (a b : R₀) [Fact (∀ r : F, r ^ 2 ≠ algebraMap R₀ F a + algebraMap R₀ F b * r)]
    (hsep : algebraMap R₀ F b ≠ 0 ∨ (2 : F) ≠ 0) :
    relInvDifferent R₀ (quadraticOrderSubring R₀ F a b)
        (QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)) =
      (rootDiff (QuadraticStarOrder.ofQuadraticAlgebra R₀ F a b hsep).gen.1)⁻¹ •
        (1 : Submodule (quadraticOrderSubring R₀ F a b)
          (QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b))) :=
  (QuadraticStarOrder.ofQuadraticAlgebra R₀ F a b hsep).relInvDifferent_eq_inv_rootDiff_smul_one

/-- Dual-basis trace-`1` witness for `QuadraticStarOrder.ofQuadraticAlgebra`
(`\label{prop:invdiff-quadratic-algebra-order}`). -/
theorem gen_mul_inv_rootDiff_ofQuadraticAlgebra_mem (R₀ F : Type*) [CommRing R₀] [Field F]
    [Algebra R₀ F] (a b : R₀) [Fact (∀ r : F, r ^ 2 ≠ algebraMap R₀ F a + algebraMap R₀ F b * r)]
    (hsep : algebraMap R₀ F b ≠ 0 ∨ (2 : F) ≠ 0) :
    let θ := (QuadraticStarOrder.ofQuadraticAlgebra R₀ F a b hsep).gen.1
    θ * (rootDiff θ)⁻¹ ∈ relInvDifferent R₀ (quadraticOrderSubring R₀ F a b)
        (QuadraticAlgebra F (algebraMap R₀ F a) (algebraMap R₀ F b)) ∧
      StarAlgebra.starTrace (θ * (rootDiff θ)⁻¹) = 1 :=
  ⟨(QuadraticStarOrder.ofQuadraticAlgebra R₀ F a b hsep).gen_mul_inv_rootDiff_mem_relInvDifferent,
    starTrace_mul_inv_rootDiff (QuadraticStarOrder.ofQuadraticAlgebra R₀ F a b hsep).star_gen_ne⟩

end QuadraticAlgebraOrders

/-! ### Section 5: Uniformizer-Power Exponents — Unramified, Tame, and Wild Filtrations -/

section ValuationFiltration

/-- Unit scaling fixes `1` (`\label{thm:invdiff-valuation-filtration}`). -/
theorem algebraMap_unit_smul_one {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] (u : Rˣ) :
    algebraMap R E u • (1 : Submodule R E) = (1 : Submodule R E) := by
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_one, smul_eq_mul]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ ⟨algebraMap R E (↑u⁻¹ * r), ⟨↑u⁻¹ * r, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨↑u * r, map_mul (algebraMap R E) (↑u) r⟩
  · rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul, hr]

/-- Inverse-unit scaling fixes `1` (`\label{thm:invdiff-valuation-filtration}`). -/
theorem inv_algebraMap_unit_smul_one {R E : Type*} [CommRing R] [Field E] [Algebra R E] (u : Rˣ) :
    (algebraMap R E u)⁻¹ • (1 : Submodule R E) = (1 : Submodule R E) := by
  have hinv : (algebraMap R E u)⁻¹ = algebraMap R E (↑u⁻¹ : R) :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
  exact hinv ▸ algebraMap_unit_smul_one u⁻¹

/-- Step strict containment for `ϖ⁻¹ ^ k` (`\label{thm:invdiff-valuation-filtration}`). -/
theorem inv_uniformizer_pow_smul_one_lt_succ {R E : Type*} [CommRing R] [Field E] [Algebra R E]
    (hinj : Function.Injective (algebraMap R E)) {ϖ : R} (hϖ0 : algebraMap R E ϖ ≠ 0)
    (hϖu : ¬ IsUnit ϖ) (k : ℕ) :
    ((algebraMap R E ϖ)⁻¹ ^ k) • (1 : Submodule R E) <
      ((algebraMap R E ϖ)⁻¹ ^ (k + 1)) • (1 : Submodule R E) := by
  let π : E := algebraMap R E ϖ
  refine lt_of_le_not_ge ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (π⁻¹ ^ k) 1).mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    refine (Submodule.mem_smul_pointwise_iff_exists _ (π⁻¹ ^ (k + 1)) 1).mpr
      ⟨algebraMap R E (ϖ * r), Submodule.mem_one.mpr ⟨ϖ * r, rfl⟩, ?_⟩
    change π⁻¹ ^ (k + 1) * algebraMap R E (ϖ * r) = π⁻¹ ^ k * algebraMap R E r
    rw [map_mul, pow_succ]
    change π⁻¹ ^ k * π⁻¹ * (π * algebraMap R E r) = π⁻¹ ^ k * algebraMap R E r
    linear_combination (π⁻¹ ^ k * algebraMap R E r) * inv_mul_cancel₀ hϖ0
  · intro hge
    have hmem : π⁻¹ ^ (k + 1) ∈ (π⁻¹ ^ (k + 1)) • (1 : Submodule R E) :=
      (Submodule.mem_smul_pointwise_iff_exists _ (π⁻¹ ^ (k + 1)) 1).mpr
        ⟨1, Submodule.mem_one.mpr ⟨1, map_one (algebraMap R E)⟩, mul_one _⟩
    obtain ⟨y, hy, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ (π⁻¹ ^ k) 1).mp (hge hmem)
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    rw [smul_eq_mul] at heq
    have hmul := congrArg (fun z ↦ π ^ (k + 1) * z) heq
    have hlhs : π ^ (k + 1) * (π ^ k)⁻¹ = π := by
      rw [pow_succ, mul_comm (π ^ k) π, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hϖ0), mul_one]
    change π ^ (k + 1) * (π⁻¹ ^ k * algebraMap R E r) = π ^ (k + 1) * π⁻¹ ^ (k + 1) at hmul
    rw [inv_pow, inv_pow, ← mul_assoc, hlhs, mul_inv_cancel₀ (pow_ne_zero (k + 1) hϖ0)] at hmul
    exact hϖu (IsUnit.of_mul_eq_one r (hinj (by rw [map_mul, hmul, map_one])))

/-- Strict monotonicity of `(ϖ⁻¹ ^ k) • 1` (`\label{thm:invdiff-valuation-filtration}`). -/
theorem inv_uniformizer_pow_smul_one_strictMono {R E : Type*} [CommRing R] [Field E] [Algebra R E]
    (hinj : Function.Injective (algebraMap R E)) {ϖ : R} (hϖ0 : algebraMap R E ϖ ≠ 0)
    (hϖu : ¬ IsUnit ϖ) :
    StrictMono (fun k : ℕ ↦ ((algebraMap R E ϖ)⁻¹ ^ k) • (1 : Submodule R E)) :=
  strictMono_nat_of_lt_succ (inv_uniformizer_pow_smul_one_lt_succ hinj hϖ0 hϖu)

namespace QuadraticStarOrder

variable {R₀ R E : Type*} [CommRing R₀] [CommRing R] [Field E] [StarRing E]
  [Algebra R₀ E] [Algebra R E]

/-- Uniformizer-power formula (`\label{thm:invdiff-valuation-filtration}`). -/
theorem relInvDifferent_eq_inv_pow_smul_one (Q : QuadraticStarOrder R₀ R E) (u : Rˣ) {ϖ : R}
    (t : ℕ) (hδ : rootDiff (algebraMap R E Q.gen) = algebraMap R E u * (algebraMap R E ϖ) ^ t) :
    relInvDifferent R₀ R E = ((algebraMap R E ϖ)⁻¹ ^ t) • (1 : Submodule R E) := by
  rw [Q.relInvDifferent_eq_inv_rootDiff_smul_one, hδ, mul_inv_rev, inv_pow, ← smul_smul,
    inv_algebraMap_unit_smul_one u]

/-- Unramified case (`t = 0`) (`\label{thm:invdiff-valuation-filtration}`). -/
theorem relInvDifferent_eq_one_of_isUnit_rootDiff (Q : QuadraticStarOrder R₀ R E) (u : Rˣ)
    (hδ : rootDiff (algebraMap R E Q.gen) = algebraMap R E u) :
    relInvDifferent R₀ R E = (1 : Submodule R E) := by
  have h0 := Q.relInvDifferent_eq_inv_pow_smul_one (ϖ := 1) u 0 (by rw [pow_zero, mul_one, hδ])
  simpa only [pow_zero, one_smul] using h0

/-- Tamely ramified case (`t = 1`) (`\label{thm:invdiff-valuation-filtration}`). -/
theorem relInvDifferent_tame_of_mem_skewAdjoint (Q : QuadraticStarOrder R₀ R E)
    (hinj : Function.Injective (algebraMap R E)) (hnu : ¬ IsUnit Q.gen)
    (hskew : algebraMap R E Q.gen ∈ skewAdjoint E) (h2 : IsUnit (2 : R)) :
    relInvDifferent R₀ R E = (algebraMap R E Q.gen)⁻¹ • (1 : Submodule R E) ∧
      (1 : Submodule R E) < relInvDifferent R₀ R E := by
  obtain ⟨u₂, hu₂⟩ := h2
  have hθ0 : algebraMap R E Q.gen ≠ 0 := fun h0 ↦ Q.star_gen_ne (by rw [h0, star_zero])
  have hδ : rootDiff (algebraMap R E Q.gen) = algebraMap R E u₂ * (algebraMap R E Q.gen) ^ 1 := by
    rw [rootDiff_def, skewAdjoint.mem_iff.mp hskew, sub_neg_eq_add, ← two_mul, pow_one, hu₂,
      map_ofNat]
  have heq : relInvDifferent R₀ R E = (algebraMap R E Q.gen)⁻¹ • (1 : Submodule R E) := by
    simpa only [pow_one] using Q.relInvDifferent_eq_inv_pow_smul_one u₂ 1 hδ
  refine ⟨heq, heq ▸ ?_⟩
  simpa only [Nat.zero_add, pow_zero, one_smul, pow_one] using
    inv_uniformizer_pow_smul_one_lt_succ hinj hθ0 hnu 0

/-- Wildly ramified strict jump (`t ≥ 2`) (`\label{thm:invdiff-valuation-filtration}`). -/
theorem strict_lt_relInvDifferent_of_two_le_exp (Q : QuadraticStarOrder R₀ R E)
    (hinj : Function.Injective (algebraMap R E)) (u : Rˣ) {ϖ : R}
    (hϖ0 : algebraMap R E ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) {t : ℕ} (ht : 2 ≤ t)
    (hδ : rootDiff (algebraMap R E Q.gen) = algebraMap R E u * (algebraMap R E ϖ) ^ t) :
    (1 : Submodule R E) < (algebraMap R E ϖ)⁻¹ • (1 : Submodule R E) ∧
      (algebraMap R E ϖ)⁻¹ • (1 : Submodule R E) < relInvDifferent R₀ R E := by
  have hmono := inv_uniformizer_pow_smul_one_strictMono hinj hϖ0 hϖu
  rw [Q.relInvDifferent_eq_inv_pow_smul_one u t hδ]
  exact ⟨by simpa only [pow_zero, one_smul, pow_one] using hmono (by omega : 0 < 1),
    by simpa only [pow_one] using hmono (by omega : 1 < t)⟩

end QuadraticStarOrder

end ValuationFiltration

/-! ### Section 6: Concrete Characteristic-Two, Tame Odd-Prime, and Dyadic Wild Models -/

section ConcreteModels

private theorem not_isSquare_natCast_rat_of_prime {p : ℕ} (hp : Nat.Prime p) :
    ¬ IsSquare (p : ℚ) := by
  rintro ⟨q, hq⟩
  have hmul : (p : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
    calc
      (p : ℚ) * (q.den : ℚ) ^ 2 = (q * q.den) * (q * q.den) := by
        rw [hq]
        ring
      _ = (q.num : ℚ) ^ 2 := by rw [Rat.mul_den_eq_num, sq]
  have hint : (p : ℤ) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by exact_mod_cast hmul
  have hnat : p * q.den ^ 2 = q.num.natAbs ^ 2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hint
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm).pow 2 2
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨p, by rw [mul_comm, hnat]⟩
  have hden1 : q.den ^ 2 = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1, mul_one, sq] at hnat
  exact hp.prime.not_isSquare ⟨q.num.natAbs, hnat⟩

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactArtinSchreierZMod2 :
    Fact (∀ r : ZMod 2, r ^ 2 ≠
      algebraMap (ZMod 2) (ZMod 2) 1 + algebraMap (ZMod 2) (ZMod 2) 1 * r) := ⟨by decide⟩

local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num : (-1 : ℚ) < 0)⟩

local instance instFactNotIsSquareTwoRat : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨by simpa using not_isSquare_natCast_rat_of_prime Nat.prime_two⟩

local instance instFactNotIsSquareThreeRat : Fact (¬ IsSquare (3 : ℚ)) :=
  ⟨by simpa using not_isSquare_natCast_rat_of_prime Nat.prime_three⟩

/-- Characteristic-2 Artin--Schreier order for `𝔽₄ / 𝔽₂`
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
def artinSchreierF4Order :
    QuadraticStarOrder (ZMod 2) (quadraticOrderSubring (ZMod 2) (ZMod 2) 1 1)
      (QuadraticAlgebra (ZMod 2) (algebraMap (ZMod 2) (ZMod 2) 1)
        (algebraMap (ZMod 2) (ZMod 2) 1)) :=
  QuadraticStarOrder.ofQuadraticAlgebra (ZMod 2) (ZMod 2) 1 1 (Or.inl (by decide))

/-- In `𝔽₄ / 𝔽₂`, `rootDiff ω = 1` and `relInvDifferent = 1`
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
theorem relInvDifferent_artinSchreierF4 :
    rootDiff (QuadraticStarOrder.gen artinSchreierF4Order).1 = 1 ∧
      relInvDifferent (ZMod 2) (quadraticOrderSubring (ZMod 2) (ZMod 2) 1 1)
        (QuadraticAlgebra (ZMod 2) (algebraMap (ZMod 2) (ZMod 2) 1)
          (algebraMap (ZMod 2) (ZMod 2) 1)) = 1 := by
  have hδ : rootDiff artinSchreierF4Order.gen.1 = 1 := by
    ext
    · decide
    · decide
  refine ⟨hδ, ?_⟩
  rw [artinSchreierF4Order.relInvDifferent_eq_inv_rootDiff_smul_one]
  change (rootDiff artinSchreierF4Order.gen.1)⁻¹ • _ = 1
  rw [hδ, inv_one, one_smul]

/-- Surjectivity of `starTrace` on `relInvDifferent` in `𝔽₄ / 𝔽₂`
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
theorem image_starTrace_artinSchreierF4 :
    let E := QuadraticAlgebra (ZMod 2) (algebraMap (ZMod 2) (ZMod 2) 1)
      (algebraMap (ZMod 2) (ZMod 2) 1)
    StarAlgebra.starTrace (QuadraticStarOrder.gen artinSchreierF4Order).1 = 1 ∧
      StarAlgebra.starTrace ''
        (relInvDifferent (ZMod 2) (quadraticOrderSubring (ZMod 2) (ZMod 2) 1 1) E : Set E) =
        (baseRingSubgroup (ZMod 2) E : Set E) := by
  refine ⟨?_, artinSchreierF4Order.image_starTrace_relInvDifferent⟩
  ext
  · decide
  · decide

private theorem den_inv_prime_rat {p : ℕ} (hp : Nat.Prime p) : (1 / (p : ℚ)).den = p := by
  have hq : (p : ℚ) * (1 / (p : ℚ)) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hm : ((1 / (p : ℚ)).den : ℚ) = (p : ℚ) * ((1 / (p : ℚ)).num : ℚ) := by
    linear_combination (p : ℚ) * Rat.mul_den_eq_num (1 / (p : ℚ)) - ((1 / (p : ℚ)).den : ℚ) * hq
  have hz : ((1 / (p : ℚ)).den : ℤ) = (p : ℤ) * (1 / (p : ℚ)).num := by exact_mod_cast hm
  have hnat : (1 / (p : ℚ)).den = p * (1 / (p : ℚ)).num.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz
  have hdvd : (1 / (p : ℚ)).num.natAbs ∣ (1 / (p : ℚ)).den := ⟨p, by rw [mul_comm, ← hnat]⟩
  have hnum1 : (1 / (p : ℚ)).num.natAbs = 1 :=
    Nat.eq_one_of_dvd_one ((1 / (p : ℚ)).reduced.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hnat, hnum1, mul_one]

/-- Valuation subring `ℤ_(3) = {q : ℚ | ¬ 3 ∣ q.den} ⊆ ℚ`
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
def tameThreeSubring : Subring ℚ where
  carrier := {q : ℚ | ¬ 3 ∣ q.den}
  one_mem' := by decide
  mul_mem' {a b} ha hb h3 :=
    (Nat.Prime.dvd_mul Nat.prime_three |>.mp (dvd_trans h3 (Rat.mul_den_dvd a b))).elim ha hb
  zero_mem' := by decide
  add_mem' {a b} ha hb h3 :=
    (Nat.Prime.dvd_mul Nat.prime_three |>.mp (dvd_trans h3 (Rat.add_den_dvd a b))).elim ha hb
  neg_mem' {a} ha := by
    change ¬ 3 ∣ (-a).den
    rwa [Rat.neg_den]

/-- `2` is a unit in `tameThreeSubring` (`\label{thm:invdiff-char-two-and-tame-models}`). -/
theorem isUnit_two_tameThreeSubring : IsUnit (2 : tameThreeSubring) := by
  have hmem : (1 / 2 : ℚ) ∈ tameThreeSubring := by
    have h2 : (1 / 2 : ℚ) = 1 / ((2 : ℕ) : ℚ) := by norm_num
    change ¬ 3 ∣ (1 / 2 : ℚ).den
    rw [h2, den_inv_prime_rat Nat.prime_two]
    decide
  refine IsUnit.of_mul_eq_one ⟨1 / 2, hmem⟩ (Subtype.ext ?_)
  change (2 : ℚ) * (1 / 2 : ℚ) = 1
  norm_num

/-- `3` is not a unit in `tameThreeSubring` (`\label{thm:invdiff-char-two-and-tame-models}`). -/
theorem not_isUnit_three_tameThreeSubring : ¬ IsUnit (3 : tameThreeSubring) := by
  rintro ⟨u, hu⟩
  let v : ℚ := ((↑u⁻¹ : tameThreeSubring) : ℚ)
  have hval : (3 : ℚ) * v = 1 := by
    have h1 := congrArg (fun x : tameThreeSubring ↦ (x : ℚ)) u.mul_inv
    rwa [Subring.coe_mul, hu, OneMemClass.coe_one] at h1
  have hm : (v.den : ℚ) = ((3 : ℕ) : ℚ) * (v.num : ℚ) := by
    change (v.den : ℚ) = 3 * (v.num : ℚ)
    linear_combination 3 * Rat.mul_den_eq_num v - (v.den : ℚ) * hval
  have hz : (v.den : ℤ) = (3 : ℕ) * v.num := by exact_mod_cast hm
  have hnat : v.den = 3 * v.num.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz
  exact (↑u⁻¹ : tameThreeSubring).2 ⟨v.num.natAbs, hnat⟩

local instance instFactNoRootUnramifiedThreeGaussian :
    Fact (∀ r : ℚ, r ^ 2 ≠
      algebraMap tameThreeSubring ℚ (-1) + algebraMap tameThreeSubring ℚ 0 * r) :=
  ⟨fun r hr ↦ instFactNotIsSquareNegOneRat.out ⟨r, by
    have hr' : r ^ 2 = -1 + 0 * r := hr
    linarith [sq r]⟩⟩

local instance instFactNoRootTameThreeSqrtThree :
    Fact (∀ r : ℚ, r ^ 2 ≠
      algebraMap tameThreeSubring ℚ 3 + algebraMap tameThreeSubring ℚ 0 * r) :=
  ⟨fun r hr ↦ instFactNotIsSquareThreeRat.out ⟨r, by
    have hr' : r ^ 2 = 3 + 0 * r := hr
    linarith [sq r]⟩⟩

/-- Unramified order for `ℤ_(3)[i] ⊂ ℚ(i)` (`\label{thm:invdiff-char-two-and-tame-models}`). -/
def unramifiedThreeGaussianOrder :
    QuadraticStarOrder tameThreeSubring (quadraticOrderSubring tameThreeSubring ℚ (-1) 0)
      (QuadraticAlgebra ℚ (algebraMap tameThreeSubring ℚ (-1))
        (algebraMap tameThreeSubring ℚ 0)) :=
  QuadraticStarOrder.ofQuadraticAlgebra tameThreeSubring ℚ (-1) 0 (Or.inr two_ne_zero)

/-- In `ℤ_(3)[i] / ℤ_(3)`, `rootDiff i` is a unit and `relInvDifferent = 1`
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
theorem relInvDifferent_unramifiedThreeGaussian :
    (∃ u : (quadraticOrderSubring tameThreeSubring ℚ (-1) 0)ˣ,
      rootDiff (QuadraticStarOrder.gen unramifiedThreeGaussianOrder).1 = u.1.1) ∧
    relInvDifferent tameThreeSubring (quadraticOrderSubring tameThreeSubring ℚ (-1) 0)
      (QuadraticAlgebra ℚ (algebraMap tameThreeSubring ℚ (-1))
        (algebraMap tameThreeSubring ℚ 0)) = 1 := by
  have hdisc : IsUnit (QuadraticAlgebra.discr (-1 : tameThreeSubring) 0) := by
    have heq : QuadraticAlgebra.discr (-1 : tameThreeSubring) 0 = -(2 * 2) := by
      rw [QuadraticAlgebra.discr_def]
      ring
    exact heq ▸ (isUnit_two_tameThreeSubring.mul isUnit_two_tameThreeSubring).neg
  obtain ⟨u₀, hu₀⟩ :=
    (isUnit_rootDiff_quadraticAlgebra_omega_iff (-1 : tameThreeSubring) 0).mpr hdisc
  let φ := (QuadraticAlgebra.mapRingHom (algebraMap tameThreeSubring ℚ) (-1) 0).rangeRestrict
  let u : (quadraticOrderSubring tameThreeSubring ℚ (-1) 0)ˣ := Units.map φ.toMonoidHom u₀
  have hδ : rootDiff unramifiedThreeGaussianOrder.gen.1 = u.1.1 := by
    change rootDiff ω = QuadraticAlgebra.mapRingHom (algebraMap tameThreeSubring ℚ) (-1) 0 ↑u₀
    simp only [hu₀, rootDiff_def, map_sub, QuadraticAlgebra.mapRingHom_star,
      QuadraticAlgebra.mapRingHom_omega]
  exact ⟨⟨u, hδ⟩, unramifiedThreeGaussianOrder.relInvDifferent_eq_one_of_isUnit_rootDiff u hδ⟩

/-- Tamely ramified order for `ℤ_(3)[√3] ⊂ ℚ(√3)`
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
def tameThreeSqrtThreeOrder :
    QuadraticStarOrder tameThreeSubring (quadraticOrderSubring tameThreeSubring ℚ 3 0)
      (QuadraticAlgebra ℚ (algebraMap tameThreeSubring ℚ 3)
        (algebraMap tameThreeSubring ℚ 0)) :=
  QuadraticStarOrder.ofQuadraticAlgebra tameThreeSubring ℚ 3 0 (Or.inr two_ne_zero)

/-- In `ℤ_(3)[√3] / ℤ_(3)`, `relInvDifferent = (√3)⁻¹ • 1 > 1` strictly
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
theorem relInvDifferent_tameThreeSqrtThree :
    let E := QuadraticAlgebra ℚ (algebraMap tameThreeSubring ℚ 3) (algebraMap tameThreeSubring ℚ 0)
    let R := quadraticOrderSubring tameThreeSubring ℚ 3 0
    relInvDifferent tameThreeSubring R E =
      (QuadraticStarOrder.gen tameThreeSqrtThreeOrder).1⁻¹ • 1 ∧
      (1 : Submodule R E) < relInvDifferent tameThreeSubring R E := by
  apply tameThreeSqrtThreeOrder.relInvDifferent_tame_of_mem_skewAdjoint Subtype.val_injective
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw⟩ := (↑u⁻¹ : quadraticOrderSubring tameThreeSubring ℚ 3 0).2
    have hmul : (ω : QuadraticAlgebra ℚ (algebraMap tameThreeSubring ℚ 3)
        (algebraMap tameThreeSubring ℚ 0)) *
          QuadraticAlgebra.mapRingHom (algebraMap tameThreeSubring ℚ) 3 0 w = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rwa [Subring.coe_mul, hu, ← hw] at h1
    have hre := congrArg QuadraticAlgebra.re hmul
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      zero_mul, zero_add, QuadraticAlgebra.re_one, mul_one] at hre
    exact not_isUnit_three_tameThreeSubring (IsUnit.of_mul_eq_one w.im (Subtype.ext hre))
  · rw [skewAdjoint.mem_iff]
    ext
    · change (0 : ℚ) + 0 * 1 = -0
      ring
    · rfl
  · let ψ : tameThreeSubring →+* quadraticOrderSubring tameThreeSubring ℚ 3 0 :=
      (QuadraticAlgebra.mapRingHom (algebraMap tameThreeSubring ℚ) 3 0).rangeRestrict.comp
        (algebraMap tameThreeSubring (QuadraticAlgebra tameThreeSubring 3 0))
    simpa only [map_ofNat] using isUnit_two_tameThreeSubring.map ψ

/-- Trace surjectivity on `ℤ_(3)[i]` and `ℤ_(3)[√3]`
(`\label{thm:invdiff-char-two-and-tame-models}`). -/
theorem image_starTrace_tameThreeModels :
    let E₁ := QuadraticAlgebra ℚ (algebraMap tameThreeSubring ℚ (-1))
      (algebraMap tameThreeSubring ℚ 0)
    let E₃ := QuadraticAlgebra ℚ (algebraMap tameThreeSubring ℚ 3)
      (algebraMap tameThreeSubring ℚ 0)
    StarAlgebra.starTrace ((QuadraticStarOrder.gen unramifiedThreeGaussianOrder).1 *
        (rootDiff (QuadraticStarOrder.gen unramifiedThreeGaussianOrder).1)⁻¹) = 1 ∧
      StarAlgebra.starTrace ((QuadraticStarOrder.gen tameThreeSqrtThreeOrder).1 *
        (rootDiff (QuadraticStarOrder.gen tameThreeSqrtThreeOrder).1)⁻¹) = 1 ∧
      StarAlgebra.starTrace ''
        (relInvDifferent tameThreeSubring (quadraticOrderSubring tameThreeSubring ℚ (-1) 0) E₁ :
          Set E₁) = (baseRingSubgroup tameThreeSubring E₁ : Set E₁) ∧
      StarAlgebra.starTrace ''
        (relInvDifferent tameThreeSubring (quadraticOrderSubring tameThreeSubring ℚ 3 0) E₃ :
          Set E₃) = (baseRingSubgroup tameThreeSubring E₃ : Set E₃) :=
  ⟨starTrace_mul_inv_rootDiff unramifiedThreeGaussianOrder.star_gen_ne,
    starTrace_mul_inv_rootDiff tameThreeSqrtThreeOrder.star_gen_ne,
    unramifiedThreeGaussianOrder.image_starTrace_relInvDifferent,
    tameThreeSqrtThreeOrder.image_starTrace_relInvDifferent⟩

/-- Dyadic subring `ℤ_(2) = {q : ℚ | Odd q.den}` (`\label{thm:invdiff-dyadic-wild-models}`). -/
def dyadicSubring : Subring ℚ where
  carrier := {q : ℚ | Odd q.den}
  one_mem' := odd_one
  mul_mem' {a b} ha hb := Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)
  zero_mem' := odd_one
  add_mem' {a b} ha hb := Odd.of_dvd_nat (ha.mul hb) (Rat.add_den_dvd a b)
  neg_mem' {a} ha := by
    change Odd (-a).den
    rwa [Rat.neg_den]

/-- `3` is a unit in `dyadicSubring` (`ℤ_(2)`) (`\label{thm:invdiff-dyadic-wild-models}`). -/
theorem isUnit_three_dyadicSubring : IsUnit (3 : dyadicSubring) := by
  have hmem : (1 / 3 : ℚ) ∈ dyadicSubring := by
    have h3 : (1 / 3 : ℚ) = 1 / ((3 : ℕ) : ℚ) := by norm_num
    change Odd (1 / 3 : ℚ).den
    rw [h3, den_inv_prime_rat Nat.prime_three]
    decide
  refine IsUnit.of_mul_eq_one ⟨1 / 3, hmem⟩ (Subtype.ext ?_)
  change (3 : ℚ) * (1 / 3 : ℚ) = 1
  norm_num

/-- `2` is not a unit in `dyadicSubring` (`ℤ_(2)`) (`\label{thm:invdiff-dyadic-wild-models}`). -/
theorem not_isUnit_two_dyadicSubring : ¬ IsUnit (2 : dyadicSubring) := by
  rintro ⟨u, hu⟩
  let v : ℚ := ((↑u⁻¹ : dyadicSubring) : ℚ)
  have hval : (2 : ℚ) * v = 1 := by
    have h1 := congrArg (fun x : dyadicSubring ↦ (x : ℚ)) u.mul_inv
    rwa [Subring.coe_mul, hu, OneMemClass.coe_one] at h1
  have hm : (v.den : ℚ) = 2 * (v.num : ℚ) := by
    linear_combination 2 * Rat.mul_den_eq_num v - (v.den : ℚ) * hval
  have hz : (v.den : ℤ) = 2 * v.num := by exact_mod_cast hm
  rcases (↑u⁻¹ : dyadicSubring).2 with ⟨k, hk⟩
  have hk' : (v.den : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  omega

local instance instFactNoRootDyadicGaussian :
    Fact (∀ r : ℚ, r ^ 2 ≠
      algebraMap dyadicSubring ℚ (-1) + algebraMap dyadicSubring ℚ 0 * r) :=
  ⟨fun r hr ↦ instFactNotIsSquareNegOneRat.out ⟨r, by
    have hr' : r ^ 2 = -1 + 0 * r := hr
    linarith [sq r]⟩⟩

local instance instFactNoRootDyadicSqrtTwo :
    Fact (∀ r : ℚ, r ^ 2 ≠
      algebraMap dyadicSubring ℚ 2 + algebraMap dyadicSubring ℚ 0 * r) :=
  ⟨fun r hr ↦ instFactNotIsSquareTwoRat.out ⟨r, by
    have hr' : r ^ 2 = 2 + 0 * r := hr
    linarith [sq r]⟩⟩

/-- Dyadic wild order (`t = 2`) for `ℤ_(2)[i]` (`\label{thm:invdiff-dyadic-wild-models}`). -/
def dyadicGaussianOrder :
    QuadraticStarOrder dyadicSubring (quadraticOrderSubring dyadicSubring ℚ (-1) 0)
      (QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ (-1))
        (algebraMap dyadicSubring ℚ 0)) :=
  QuadraticStarOrder.ofQuadraticAlgebra dyadicSubring ℚ (-1) 0 (Or.inr two_ne_zero)

private theorem not_isUnit_one_add_gen_dyadicGaussian :
    ¬ IsUnit (1 + dyadicGaussianOrder.gen) := by
  rintro ⟨u, hu⟩
  obtain ⟨w, hw⟩ := (↑u⁻¹ : quadraticOrderSubring dyadicSubring ℚ (-1) 0).2
  have hmul : (1 + (ω : QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ (-1))
      (algebraMap dyadicSubring ℚ 0))) *
        QuadraticAlgebra.mapRingHom (algebraMap dyadicSubring ℚ) (-1) 0 w = 1 := by
    have h1 := congrArg Subtype.val u.mul_inv
    rwa [Subring.coe_mul, hu, ← hw] at h1
  have hre := congrArg QuadraticAlgebra.re hmul
  have him := congrArg QuadraticAlgebra.im hmul
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, map_neg, map_one, map_zero] at hre him
  change (1 + 0) * algebraMap dyadicSubring ℚ w.re +
    -1 * (0 + 1) * algebraMap dyadicSubring ℚ w.im = 1 at hre
  change (1 + 0) * algebraMap dyadicSubring ℚ w.im +
    (0 + 1) * algebraMap dyadicSubring ℚ w.re +
      0 * (0 + 1) * algebraMap dyadicSubring ℚ w.im = 0 at him
  refine not_isUnit_two_dyadicSubring (IsUnit.of_mul_eq_one w.re (Subtype.ext ?_))
  change (2 : ℚ) * algebraMap dyadicSubring ℚ w.re = 1
  linarith

/-- In `ℤ_(2)[i] / ℤ_(2)`, `ϖ = 1 + i` gives `rootDiff i = ϖ ^ 2` and `relInvDifferent = ϖ⁻² • 1`
(`\label{thm:invdiff-dyadic-wild-models}`). -/
theorem relInvDifferent_dyadicGaussian :
    rootDiff (QuadraticStarOrder.gen dyadicGaussianOrder).1 =
        (1 + QuadraticStarOrder.gen dyadicGaussianOrder).1 ^ 2 ∧
      relInvDifferent dyadicSubring (quadraticOrderSubring dyadicSubring ℚ (-1) 0)
        (QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ (-1))
          (algebraMap dyadicSubring ℚ 0)) =
        ((1 + QuadraticStarOrder.gen dyadicGaussianOrder).1⁻¹ ^ 2) • 1 := by
  have hδ : rootDiff dyadicGaussianOrder.gen.1 = (1 + dyadicGaussianOrder.gen).1 ^ 2 := by
    ext
    · simp [rootDiff_def, sq, dyadicGaussianOrder, QuadraticStarOrder.ofQuadraticAlgebra]
    · simp [rootDiff_def, sq, dyadicGaussianOrder, QuadraticStarOrder.ofQuadraticAlgebra]
  refine ⟨hδ, dyadicGaussianOrder.relInvDifferent_eq_inv_pow_smul_one
    (ϖ := 1 + dyadicGaussianOrder.gen) 1 2 ?_⟩
  rwa [Units.val_one, map_one, one_mul]

/-- Dyadic wild jump (`t = 2 > 1`) in `ℤ_(2)[i] ⊂ ℚ(i)` with witness `ϖ⁻² ∉ ϖ⁻¹ • 1`
(`\label{thm:invdiff-dyadic-wild-models}`). -/
theorem strict_filtration_dyadicGaussian :
    let E := QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ (-1)) (algebraMap dyadicSubring ℚ 0)
    let R := quadraticOrderSubring dyadicSubring ℚ (-1) 0
    let π := (1 + QuadraticStarOrder.gen dyadicGaussianOrder).1
    (1 : Submodule R E) < π⁻¹ • (1 : Submodule R E) ∧
      π⁻¹ • (1 : Submodule R E) < relInvDifferent dyadicSubring R E ∧
      π⁻¹ ^ 2 ∈ relInvDifferent dyadicSubring R E ∧
      π⁻¹ ^ 2 ∉ π⁻¹ • (1 : Submodule R E) := by
  intro E R π
  have hinj : Function.Injective (algebraMap R E) := Subtype.val_injective
  have hcoe : algebraMap R E (1 + dyadicGaussianOrder.gen) = π := rfl
  have hcoe_gen : algebraMap R E dyadicGaussianOrder.gen = dyadicGaussianOrder.gen.1 := rfl
  have hπ0 : algebraMap R E (1 + dyadicGaussianOrder.gen) ≠ 0 := by
    intro h0
    have h0' : (1 + dyadicGaussianOrder.gen).1 = 0 := h0
    have hδ0 := relInvDifferent_dyadicGaussian.1
    rw [h0', zero_pow two_ne_zero, ← hcoe_gen] at hδ0
    exact dyadicGaussianOrder.rootDiff_gen_ne_zero hδ0
  have hδ : rootDiff (algebraMap R E dyadicGaussianOrder.gen) =
      algebraMap R E ((1 : Rˣ) : R) * (algebraMap R E (1 + dyadicGaussianOrder.gen)) ^ 2 := by
    rw [Units.val_one, map_one, one_mul, hcoe, hcoe_gen]
    exact relInvDifferent_dyadicGaussian.1
  obtain ⟨hlt1, hlt2⟩ := dyadicGaussianOrder.strict_lt_relInvDifferent_of_two_le_exp
    hinj 1 hπ0 not_isUnit_one_add_gen_dyadicGaussian (le_refl 2) hδ
  rw [hcoe] at hlt1 hlt2 hπ0
  refine ⟨hlt1, hlt2, ?_, ?_⟩
  · rw [relInvDifferent_dyadicGaussian.2]
    exact (Submodule.mem_smul_pointwise_iff_exists _ (π⁻¹ ^ 2) 1).mpr
      ⟨1, Submodule.mem_one.mpr ⟨1, rfl⟩, mul_one _⟩
  · intro hmem
    obtain ⟨y, hy, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ π⁻¹ 1).mp hmem
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    rw [smul_eq_mul] at heq
    have hmul := congrArg (fun z ↦ π ^ 2 * z) heq
    have hlhs : π ^ 2 * π⁻¹ = π := by rw [sq, mul_assoc, mul_inv_cancel₀ hπ0, mul_one]
    change π ^ 2 * (π⁻¹ * algebraMap R E r) = π ^ 2 * π⁻¹ ^ 2 at hmul
    rw [inv_pow, ← mul_assoc, hlhs, mul_inv_cancel₀ (pow_ne_zero 2 hπ0)] at hmul
    exact not_isUnit_one_add_gen_dyadicGaussian (IsUnit.of_mul_eq_one r (hinj hmul))

/-- Dyadic wild order (`t = 3`) for `ℤ_(2)[√2]` (`\label{thm:invdiff-dyadic-wild-models}`). -/
def dyadicSqrtTwoOrder :
    QuadraticStarOrder dyadicSubring (quadraticOrderSubring dyadicSubring ℚ 2 0)
      (QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ 2)
        (algebraMap dyadicSubring ℚ 0)) :=
  QuadraticStarOrder.ofQuadraticAlgebra dyadicSubring ℚ 2 0 (Or.inr two_ne_zero)

private theorem not_isUnit_gen_dyadicSqrtTwo : ¬ IsUnit dyadicSqrtTwoOrder.gen := by
  rintro ⟨u, hu⟩
  obtain ⟨w, hw⟩ := (↑u⁻¹ : quadraticOrderSubring dyadicSubring ℚ 2 0).2
  have hmul : (ω : QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ 2)
      (algebraMap dyadicSubring ℚ 0)) *
        QuadraticAlgebra.mapRingHom (algebraMap dyadicSubring ℚ) 2 0 w = 1 := by
    have h1 := congrArg Subtype.val u.mul_inv
    rwa [Subring.coe_mul, hu, ← hw] at h1
  have hre := congrArg QuadraticAlgebra.re hmul
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
    zero_mul, zero_add, QuadraticAlgebra.re_one, mul_one] at hre
  exact not_isUnit_two_dyadicSubring (IsUnit.of_mul_eq_one w.im (Subtype.ext hre))

/-- In `ℤ_(2)[√2] / ℤ_(2)`, `ϖ = √2` gives `rootDiff (√2) = ϖ ^ 3` and `relInvDifferent = ϖ⁻³ • 1`
(`\label{thm:invdiff-dyadic-wild-models}`). -/
theorem relInvDifferent_dyadicSqrtTwo :
    rootDiff (QuadraticStarOrder.gen dyadicSqrtTwoOrder).1 =
        (QuadraticStarOrder.gen dyadicSqrtTwoOrder).1 ^ 3 ∧
      relInvDifferent dyadicSubring (quadraticOrderSubring dyadicSubring ℚ 2 0)
        (QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ 2)
          (algebraMap dyadicSubring ℚ 0)) =
        ((QuadraticStarOrder.gen dyadicSqrtTwoOrder).1⁻¹ ^ 3) • 1 := by
  have hδ : rootDiff dyadicSqrtTwoOrder.gen.1 = dyadicSqrtTwoOrder.gen.1 ^ 3 := by
    ext
    · simp [rootDiff_def, pow_succ, dyadicSqrtTwoOrder, QuadraticStarOrder.ofQuadraticAlgebra]
    · simp only [rootDiff_def, pow_succ, pow_zero, one_mul, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.im_star, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul,
        dyadicSqrtTwoOrder, QuadraticStarOrder.ofQuadraticAlgebra, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, map_ofNat, map_zero]
      norm_num
  refine ⟨hδ, dyadicSqrtTwoOrder.relInvDifferent_eq_inv_pow_smul_one
    (ϖ := dyadicSqrtTwoOrder.gen) 1 3 ?_⟩
  rwa [Units.val_one, map_one, one_mul]

/-- Three-step dyadic wild filtration (`t = 3`) in `ℤ_(2)[√2] ⊂ ℚ(√2)`
(`\label{thm:invdiff-dyadic-wild-models}`). -/
theorem strict_filtration_dyadicSqrtTwo :
    let E := QuadraticAlgebra ℚ (algebraMap dyadicSubring ℚ 2) (algebraMap dyadicSubring ℚ 0)
    let R := quadraticOrderSubring dyadicSubring ℚ 2 0
    let π := (QuadraticStarOrder.gen dyadicSqrtTwoOrder).1
    (1 : Submodule R E) < π⁻¹ • (1 : Submodule R E) ∧
      π⁻¹ • (1 : Submodule R E) < (π⁻¹ ^ 2) • (1 : Submodule R E) ∧
      (π⁻¹ ^ 2) • (1 : Submodule R E) < relInvDifferent dyadicSubring R E := by
  intro E R π
  have hinj : Function.Injective (algebraMap R E) := Subtype.val_injective
  have hπ0 : algebraMap R E dyadicSqrtTwoOrder.gen ≠ 0 :=
    fun h0 ↦ dyadicSqrtTwoOrder.star_gen_ne (by rw [h0, star_zero])
  have h01 := inv_uniformizer_pow_smul_one_lt_succ hinj hπ0 not_isUnit_gen_dyadicSqrtTwo 0
  have h12 := inv_uniformizer_pow_smul_one_lt_succ hinj hπ0 not_isUnit_gen_dyadicSqrtTwo 1
  have h23 := inv_uniformizer_pow_smul_one_lt_succ hinj hπ0 not_isUnit_gen_dyadicSqrtTwo 2
  have e0 : (π⁻¹ ^ 0) • (1 : Submodule R E) = 1 :=
    (congrArg (· • (1 : Submodule R E)) (pow_zero π⁻¹)).trans (one_smul E (1 : Submodule R E))
  have e1 : (π⁻¹ ^ 1) • (1 : Submodule R E) = π⁻¹ • (1 : Submodule R E) :=
    congrArg (· • (1 : Submodule R E)) (pow_one π⁻¹)
  exact ⟨lt_of_eq_of_lt e0.symm (lt_of_lt_of_eq h01 e1),
    lt_of_eq_of_lt e1.symm h12,
    lt_of_lt_of_eq h23 relInvDifferent_dyadicSqrtTwo.2.symm⟩

end ConcreteModels

end HermitianLattices.InverseDifferent
