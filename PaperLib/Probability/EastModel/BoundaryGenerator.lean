module

public import PaperLib.Probability.EastModel.GraphicalProcess
public import PaperLib.Probability.EastModel.SpectralGap
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Finite-Volume Boundary East Generators and Feynman–Kac Semigroups

Develops the finite-volume East-model Markov generator and Feynman–Kac semigroup on a finite
lattice region `Λ : Finset (Fin d → ℤ)` coupled to a fixed external boundary configuration,
establishes `bernoulliHomMeasure ↥Λ p`-reversibility, the exact Dirichlet form identity, and
elementary $L^2(\mu_p^\Lambda)$ exponential contraction from spectral-gap lower bounds.

## Main declarations

* `ProbabilityTheory.eastPatchConfig`: patching an interior configuration `σ : ↥Λ → Bool` into a
  background configuration `η : (Fin d → ℤ) → Bool`.
* `ProbabilityTheory.eastBoundaryFac`, `ProbabilityTheory.eastBoundaryRate`,
  `ProbabilityTheory.eastBoundaryGenerator`, `ProbabilityTheory.eastBoundarySemigroup`:
  boundary-coupled East facilitation indicator, jump rate kernel, generator, and Markov semigroup
  on `↥Λ → Bool`.
* `ProbabilityTheory.hasNonnegOffDiag_eastBoundaryRate`,
  `ProbabilityTheory.isJumpReversible_eastBoundaryRate`,
  `ProbabilityTheory.isJumpInvariant_eastBoundaryRate`,
  `ProbabilityTheory.integral_mul_neg_eastBoundaryGenerator_eq`: detailed balance and exact
  Dirichlet form identity under `bernoulliHomMeasure ↥Λ p`.
* `ProbabilityTheory.eastDiagMulCLM`, `ProbabilityTheory.eastBoundaryFKCLM`,
  `ProbabilityTheory.eastBoundaryFKSemigroup`,
  `ProbabilityTheory.integral_sq_eastBoundaryFKSemigroup_le`,
  `ProbabilityTheory.integral_sq_eastBoundarySemigroup_le_of_mean_zero`: Feynman–Kac semigroups
  and $L^2(\mu_p^\Lambda)$ exponential contraction on constant-boundary intervals.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Patching, boundary-coupled East generator, reversibility, and Dirichlet form -/

section BoundaryGenerator

variable {d : ℕ}

/-- Patch an interior configuration `σ : ↥Λ → Bool` into a background configuration
`η : (Fin d → ℤ) → Bool`, agreeing with `σ` on `Λ` and with `η` outside `Λ`. -/
def eastPatchConfig (Λ : Finset (Fin d → ℤ)) (σ : ↥Λ → Bool) (η : (Fin d → ℤ) → Bool) :
    (Fin d → ℤ) → Bool :=
  patchBlockConfig Λ η σ

theorem eastPatchConfig_def (Λ : Finset (Fin d → ℤ)) (σ : ↥Λ → Bool) (η : (Fin d → ℤ) → Bool) :
    eastPatchConfig Λ σ η = patchBlockConfig Λ η σ := rfl

@[simp, grind =] theorem eastPatchConfig_of_mem (Λ : Finset (Fin d → ℤ)) (σ : ↥Λ → Bool)
    (η : (Fin d → ℤ) → Bool) {x : Fin d → ℤ} (hx : x ∈ Λ) :
    eastPatchConfig Λ σ η x = σ ⟨x, hx⟩ :=
  patchBlockConfig_of_mem Λ η σ hx

@[simp, grind =] theorem eastPatchConfig_of_notMem (Λ : Finset (Fin d → ℤ)) (σ : ↥Λ → Bool)
    (η : (Fin d → ℤ) → Bool) {x : Fin d → ℤ} (hx : x ∉ Λ) :
    eastPatchConfig Λ σ η x = η x :=
  patchBlockConfig_of_notMem Λ η σ hx

@[simp, grind =] theorem restrict_eastPatchConfig (Λ : Finset (Fin d → ℤ)) (σ : ↥Λ → Bool)
    (η : (Fin d → ℤ) → Bool) : Λ.restrict (eastPatchConfig Λ σ η) = σ :=
  restrict_patchBlockConfig Λ η σ

@[simp, grind =] theorem eastPatchConfig_restrict_self (Λ : Finset (Fin d → ℤ))
    (η : (Fin d → ℤ) → Bool) : eastPatchConfig Λ (Λ.restrict η) η = η :=
  patchBlockConfig_restrict_self Λ η

/-- Boundary-coupled East facilitation indicator at site `x : ↥Λ` for constant external boundary
`ext₀ : (Fin d → ℤ) → Bool`: equals `1` if some East predecessor of `x.1` is `false` in
`eastPatchConfig Λ σ ext₀`, and `0` otherwise. -/
def eastBoundaryFac (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (x : ↥Λ) (σ : ↥Λ → Bool) : ℝ :=
  @ite ℝ (∃ y ∈ eastPredecessors x.1, eastPatchConfig Λ σ ext₀ y = false)
    (Classical.propDecidable _) 1 0

theorem eastBoundaryFac_def (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (x : ↥Λ) (σ : ↥Λ → Bool) :
    eastBoundaryFac Λ ext₀ x σ =
      @ite ℝ (∃ y ∈ eastPredecessors x.1, eastPatchConfig Λ σ ext₀ y = false)
        (Classical.propDecidable _) 1 0 := rfl

theorem eastBoundaryFac_nonneg (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (x : ↥Λ) (σ : ↥Λ → Bool) : 0 ≤ eastBoundaryFac Λ ext₀ x σ := by
  classical rw [eastBoundaryFac_def]; split_ifs <;> norm_num

theorem eastBoundaryFac_le_one (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (x : ↥Λ) (σ : ↥Λ → Bool) : eastBoundaryFac Λ ext₀ x σ ≤ 1 := by
  classical rw [eastBoundaryFac_def]; split_ifs <;> norm_num

/-- `eastBoundaryFac` at `x` does not depend on the spin at `x` itself. -/
@[simp, grind =] theorem eastBoundaryFac_setCoord_same (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (x : ↥Λ) (σ : ↥Λ → Bool) (b : Bool) :
    eastBoundaryFac Λ ext₀ x (setCoord σ x b) = eastBoundaryFac Λ ext₀ x σ := by
  classical
  have hiff : (∃ y ∈ eastPredecessors x.1, eastPatchConfig Λ (setCoord σ x b) ext₀ y = false) ↔
      ∃ y ∈ eastPredecessors x.1, eastPatchConfig Λ σ ext₀ y = false :=
    exists_congr fun y ↦ and_congr_right fun hy ↦ by
      by_cases hyΛ : y ∈ Λ
      · have hne : (⟨y, hyΛ⟩ : ↥Λ) ≠ x := fun h ↦
          self_notMem_eastPredecessors x.1 (congrArg Subtype.val h ▸ hy)
        simp [hyΛ, setCoord_of_ne _ _ hne]
      · simp [hyΛ]
  by_cases h : ∃ y ∈ eastPredecessors x.1, eastPatchConfig Λ σ ext₀ y = false
  · rw [eastBoundaryFac_def, eastBoundaryFac_def, ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [eastBoundaryFac_def, eastBoundaryFac_def, ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Single-site boundary-coupled East jump rate kernel on `↥Λ → Bool`. -/
def eastBoundaryRate (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (σ τ : ↥Λ → Bool) : ℝ :=
  ∑ x : ↥Λ, @ite ℝ (τ = setCoord σ x (!σ x)) (Classical.dec _)
    (eastBoundaryFac Λ ext₀ x σ * if σ x then 1 - (p : ℝ) else (p : ℝ)) 0

theorem eastBoundaryRate_def (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (σ τ : ↥Λ → Bool) :
    eastBoundaryRate Λ ext₀ p σ τ =
      ∑ x : ↥Λ, @ite ℝ (τ = setCoord σ x (!σ x)) (Classical.dec _)
        (eastBoundaryFac Λ ext₀ x σ * if σ x then 1 - (p : ℝ) else (p : ℝ)) 0 := rfl

/-- `eastBoundaryRate` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_eastBoundaryRate (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) : HasNonnegOffDiag (eastBoundaryRate Λ ext₀ p) :=
  hasNonnegOffDiag_of_nonneg fun σ τ ↦ Finset.sum_nonneg fun x _ ↦ by
    classical
    by_cases h : τ = setCoord σ x (!σ x)
    · rw [ite_eq_left h]
      refine mul_nonneg (eastBoundaryFac_nonneg Λ ext₀ x σ) ?_
      cases σ x
      · simpa using p.2.1
      · simpa using sub_nonneg.mpr p.2.2
    · rw [ite_eq_right h]

/-- Finite-volume boundary-coupled East generator `jumpGenerator (eastBoundaryRate Λ ext₀ p)`. -/
def eastBoundaryGenerator (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (g : (↥Λ → Bool) → ℝ) : (↥Λ → Bool) → ℝ :=
  jumpGenerator (eastBoundaryRate Λ ext₀ p) g

theorem eastBoundaryGenerator_def (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (g : (↥Λ → Bool) → ℝ) :
    eastBoundaryGenerator Λ ext₀ p g = jumpGenerator (eastBoundaryRate Λ ext₀ p) g := rfl

/-- Explicit single-site refreshment formula for `eastBoundaryGenerator`. -/
theorem eastBoundaryGenerator_apply (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (g : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool) :
    eastBoundaryGenerator Λ ext₀ p g σ =
      ∑ x : ↥Λ, eastBoundaryFac Λ ext₀ x σ *
        ((p : ℝ) * g (setCoord σ x true) + (1 - (p : ℝ)) * g (setCoord σ x false) - g σ) := by
  classical
  rw [eastBoundaryGenerator_def, jumpGenerator_apply]
  simp_rw [eastBoundaryRate_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (setCoord σ x (!σ x))]
  · rw [ite_eq_left rfl]
    cases hx : σ x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        show setCoord σ x false = σ from by rw [← hx, setCoord_self]]; ring
    · simp only [↓reduceIte, Bool.not_true,
        show setCoord σ x true = σ from by rw [← hx, setCoord_self]]; ring
  · intro τ _ hne; rw [ite_eq_right hne, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Finite-volume boundary-coupled East Markov semigroup
`jumpSemigroup (eastBoundaryRate Λ ext₀ p)`. -/
def eastBoundarySemigroup (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (t : ℝ) : ((↥Λ → Bool) → ℝ) →L[ℝ] ((↥Λ → Bool) → ℝ) :=
  jumpSemigroup (eastBoundaryRate Λ ext₀ p) t

theorem eastBoundarySemigroup_def (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (t : ℝ) :
    eastBoundarySemigroup Λ ext₀ p t = jumpSemigroup (eastBoundaryRate Λ ext₀ p) t := rfl

private theorem bernoulliHomMeasure_real_singleton_fintype {V : Type*} [Fintype V]
    (p : unitInterval) (σ : V → Bool) :
    (bernoulliHomMeasure V p).real {σ} = ∏ x : V, if σ x then (p : ℝ) else 1 - (p : ℝ) := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]

private theorem bernoulliHomMeasure_real_mul_flip {V : Type*} [Finite V]
    (p : unitInterval) (σ : V → Bool) (x : V) :
    (bernoulliHomMeasure V p).real {σ} * (if σ x then 1 - (p : ℝ) else (p : ℝ)) =
      (bernoulliHomMeasure V p).real {setCoord σ x (!σ x)} *
        (if setCoord σ x (!σ x) x then 1 - (p : ℝ) else (p : ℝ)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  simp_rw [bernoulliHomMeasure_real_singleton_fintype]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  have hrest :
      ∏ y ∈ Finset.univ.erase x, (if setCoord σ x (!σ x) y then (p : ℝ) else 1 - (p : ℝ)) =
      ∏ y ∈ Finset.univ.erase x, (if σ y then (p : ℝ) else 1 - (p : ℝ)) :=
    Finset.prod_congr rfl fun y hy ↦ by rw [setCoord_of_ne _ _ (Finset.ne_of_mem_erase hy)]
  rw [hrest, setCoord_same]; cases σ x <;> simp <;> ring

private theorem setCoord_flip_eq_iff {V : Type*} (σ τ : V → Bool) (x : V) :
    τ = setCoord σ x (!σ x) ↔ σ = setCoord τ x (!τ x) := by
  constructor <;> rintro rfl <;> simp

/-- `eastBoundaryRate Λ ext₀ p` is reversible with respect to `bernoulliHomMeasure ↥Λ p`. -/
theorem isJumpReversible_eastBoundaryRate (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) :
    IsJumpReversible (bernoulliHomMeasure ↥Λ p) (eastBoundaryRate Λ ext₀ p) := by
  classical
  intro σ τ _
  rw [eastBoundaryRate_def, eastBoundaryRate_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : τ = setCoord σ x (!σ x)
  · have h' : σ = setCoord τ x (!τ x) := (setCoord_flip_eq_iff σ τ x).mp h
    rw [ite_eq_left h, ite_eq_left h']
    have hfac : eastBoundaryFac Λ ext₀ x τ = eastBoundaryFac Λ ext₀ x σ := by
      rw [h, eastBoundaryFac_setCoord_same]
    have hbal := bernoulliHomMeasure_real_mul_flip p σ x
    rw [← h] at hbal
    rw [hfac]
    calc (bernoulliHomMeasure ↥Λ p).real {σ} *
            (eastBoundaryFac Λ ext₀ x σ * if σ x then 1 - (p : ℝ) else (p : ℝ))
        = eastBoundaryFac Λ ext₀ x σ *
            ((bernoulliHomMeasure ↥Λ p).real {σ} * if σ x then 1 - (p : ℝ) else (p : ℝ)) := by ring
      _ = eastBoundaryFac Λ ext₀ x σ *
            ((bernoulliHomMeasure ↥Λ p).real {τ} * if τ x then 1 - (p : ℝ) else (p : ℝ)) := by
          rw [hbal]
      _ = (bernoulliHomMeasure ↥Λ p).real {τ} *
            (eastBoundaryFac Λ ext₀ x σ * if τ x then 1 - (p : ℝ) else (p : ℝ)) := by ring
  · have h' : σ ≠ setCoord τ x (!τ x) := fun hc ↦ h ((setCoord_flip_eq_iff σ τ x).mpr hc)
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

/-- `bernoulliHomMeasure ↥Λ p` is invariant for `eastBoundaryRate Λ ext₀ p`. -/
theorem isJumpInvariant_eastBoundaryRate (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) :
    IsJumpInvariant (bernoulliHomMeasure ↥Λ p) (eastBoundaryRate Λ ext₀ p) :=
  (isJumpReversible_eastBoundaryRate Λ ext₀ p).isJumpInvariant

private theorem integral_bernoulliHom_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (f : (V → Bool) → ℝ) :
    ∫ σ, f σ ∂bernoulliHomMeasure V p =
      ∑ σ : V → Bool, (bernoulliHomMeasure V p).real {σ} * f σ := by
  simpa only [smul_eq_mul] using integral_fintype (f := f) Integrable.of_finite

/-- Exact Dirichlet form identity for `eastBoundaryGenerator` under `bernoulliHomMeasure ↥Λ p`:
`⟨f, -L f⟩ = ∑ x ∈ Λ, ∫ c_x(σ) * boolSiteVar p x f σ dμ_p^Λ`. -/
theorem integral_mul_neg_eastBoundaryGenerator_eq (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (f : (↥Λ → Bool) → ℝ) :
    ∫ σ, f σ * (-eastBoundaryGenerator Λ ext₀ p f σ) ∂bernoulliHomMeasure ↥Λ p =
      ∑ x : ↥Λ, ∫ σ, eastBoundaryFac Λ ext₀ x σ * boolSiteVar p x f σ
        ∂bernoulliHomMeasure ↥Λ p := by
  classical
  simp_rw [integral_bernoulliHom_eq_sum, eastBoundaryGenerator_apply]
  set μ := bernoulliHomMeasure ↥Λ p
  simp_rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let flip : (↥Λ → Bool) ≃ (↥Λ → Bool) :=
    { toFun := fun σ ↦ setCoord σ x (!σ x)
      invFun := fun σ ↦ setCoord σ x (!σ x)
      left_inv := fun σ ↦ by
        ext y; dsimp only; by_cases hy : y = x
        · subst hy; simp
        · rw [setCoord_of_ne _ _ hy, setCoord_of_ne _ _ hy]
      right_inv := fun σ ↦ by
        ext y; dsimp only; by_cases hy : y = x
        · subst hy; simp
        · rw [setCoord_of_ne _ _ hy, setCoord_of_ne _ _ hy] }
  have hterm (σ : ↥Λ → Bool) :
      -(μ.real {σ} * (f σ * (eastBoundaryFac Λ ext₀ x σ *
        ((p : ℝ) * f (setCoord σ x true) + (1 - (p : ℝ)) * f (setCoord σ x false) - f σ)))) =
      μ.real {σ} * (if σ x then 1 - (p : ℝ) else (p : ℝ)) * eastBoundaryFac Λ ext₀ x σ *
        (f σ * (f σ - f (flip σ))) := by
    cases hx : σ x
    · simp only [flip, Equiv.coe_fn_mk, hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        show setCoord σ x false = σ from by rw [← hx, setCoord_self]]; ring
    · simp only [flip, Equiv.coe_fn_mk, hx, ↓reduceIte, Bool.not_true,
        show setCoord σ x true = σ from by rw [← hx, setCoord_self]]; ring
  have hsum_eq :
      ∑ σ : ↥Λ → Bool, μ.real {σ} * (if σ x then 1 - (p : ℝ) else (p : ℝ)) *
        eastBoundaryFac Λ ext₀ x σ * (f σ * (f σ - f (flip σ))) =
      ∑ σ : ↥Λ → Bool, μ.real {σ} * (if σ x then 1 - (p : ℝ) else (p : ℝ)) *
        eastBoundaryFac Λ ext₀ x σ * (f (flip σ) * (f (flip σ) - f σ)) := by
    refine Fintype.sum_equiv flip _ _ fun σ ↦ ?_
    have hbal := bernoulliHomMeasure_real_mul_flip p σ x
    have hfac : eastBoundaryFac Λ ext₀ x (flip σ) = eastBoundaryFac Λ ext₀ x σ :=
      eastBoundaryFac_setCoord_same Λ ext₀ x σ (!σ x)
    have hff : flip (flip σ) = σ := flip.left_inv σ
    change _ = μ.real {flip σ} * (if flip σ x then 1 - (p : ℝ) else (p : ℝ)) *
      eastBoundaryFac Λ ext₀ x (flip σ) * (f (flip (flip σ)) * (f (flip (flip σ)) - f (flip σ)))
    rw [hfac, hff]
    change (μ.real {σ} * if σ x then 1 - (p : ℝ) else (p : ℝ)) * _ * _ =
      (μ.real {setCoord σ x (!σ x)} * if setCoord σ x (!σ x) x then 1 - (p : ℝ) else (p : ℝ)) *
        _ * _
    rw [← hbal]
  have hhalf :
      ∑ σ : ↥Λ → Bool, -(μ.real {σ} * (f σ * (eastBoundaryFac Λ ext₀ x σ *
        ((p : ℝ) * f (setCoord σ x true) + (1 - (p : ℝ)) * f (setCoord σ x false) - f σ)))) =
      (1 / 2 : ℝ) * ∑ σ : ↥Λ → Bool, μ.real {σ} * (if σ x then 1 - (p : ℝ) else (p : ℝ)) *
        eastBoundaryFac Λ ext₀ x σ * (f (setCoord σ x true) - f (setCoord σ x false)) ^ 2 := by
    simp_rw [hterm]
    have havg : ∀ a b : ℝ, a = b → a = (1 / 2 : ℝ) * (a + b) := fun a b hab ↦ by linarith
    rw [havg _ _ hsum_eq, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsq : (f σ - f (flip σ)) ^ 2 = (f (setCoord σ x true) - f (setCoord σ x false)) ^ 2 := by
      cases hx : σ x
      · simp only [flip, Equiv.coe_fn_mk, hx, Bool.not_false,
          show setCoord σ x false = σ from by rw [← hx, setCoord_self]]; ring
      · simp only [flip, Equiv.coe_fn_mk, hx, Bool.not_true,
          show setCoord σ x true = σ from by rw [← hx, setCoord_self]]
    rw [← hsq]; ring
  rw [hhalf]
  have hweight (σ : ↥Λ → Bool) :
      μ.real {σ} * (if σ x then 1 - (p : ℝ) else (p : ℝ)) =
        (μ.real {σ} + μ.real {flip σ}) * ((p : ℝ) * (1 - (p : ℝ))) := by
    simp_rw [μ, bernoulliHomMeasure_real_singleton_fintype]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    have hrest : ∏ y ∈ Finset.univ.erase x,
        (if flip σ y then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ y ∈ Finset.univ.erase x, (if σ y then (p : ℝ) else 1 - (p : ℝ)) :=
      Finset.prod_congr rfl fun y hy ↦ by
        simp only [flip, Equiv.coe_fn_mk, setCoord_of_ne _ _ (Finset.ne_of_mem_erase hy)]
    rw [hrest]; simp only [flip, Equiv.coe_fn_mk, setCoord_same]
    cases σ x <;> simp <;> ring
  have hsplit :
      ∑ σ : ↥Λ → Bool, μ.real {σ} * (if σ x then 1 - (p : ℝ) else (p : ℝ)) *
        eastBoundaryFac Λ ext₀ x σ * (f (setCoord σ x true) - f (setCoord σ x false)) ^ 2 =
      (∑ σ : ↥Λ → Bool, μ.real {σ} * (eastBoundaryFac Λ ext₀ x σ * boolSiteVar p x f σ)) +
      (∑ σ : ↥Λ → Bool, μ.real {flip σ} * (eastBoundaryFac Λ ext₀ x σ * boolSiteVar p x f σ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hweight σ, boolSiteVar_def]; ring
  have hflip_sum :
      ∑ σ : ↥Λ → Bool, μ.real {flip σ} * (eastBoundaryFac Λ ext₀ x σ * boolSiteVar p x f σ) =
      ∑ σ : ↥Λ → Bool, μ.real {σ} * (eastBoundaryFac Λ ext₀ x σ * boolSiteVar p x f σ) := by
    refine Fintype.sum_equiv flip _ _ fun σ ↦ ?_
    simp only [flip, Equiv.coe_fn_mk, eastBoundaryFac_setCoord_same, boolSiteVar_setCoord_same]
  rw [hsplit, hflip_sum]; ring

/-- Nonnegativity of the boundary East Dirichlet form `⟨f, -L f⟩ ≥ 0`. -/
theorem integral_mul_neg_eastBoundaryGenerator_nonneg (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (f : (↥Λ → Bool) → ℝ) :
    0 ≤ ∫ σ, f σ * (-eastBoundaryGenerator Λ ext₀ p f σ) ∂bernoulliHomMeasure ↥Λ p := by
  rw [integral_mul_neg_eastBoundaryGenerator_eq]
  exact Finset.sum_nonneg fun x _ ↦ integral_nonneg fun σ ↦
    mul_nonneg (eastBoundaryFac_nonneg Λ ext₀ x σ) (boolSiteVar_nonneg p x f σ)

end BoundaryGenerator

/-! ### Feynman–Kac semigroups and elementary $L^2(\mu_p^\Lambda)$ exponential contraction -/

section FKSemigroup

variable {d : ℕ}

/-- Pointwise multiplication by a potential `V : S → ℝ` as a continuous linear operator on
`S → ℝ`. -/
def eastDiagMulCLM {S : Type*} (V : S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun x ↦ V x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x

theorem eastDiagMulCLM_def {S : Type*} (V : S → ℝ) :
    eastDiagMulCLM V =
      ContinuousLinearMap.pi fun x ↦
        V x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x := rfl

@[simp, grind =] theorem eastDiagMulCLM_apply {S : Type*} (V g : S → ℝ) (x : S) :
    eastDiagMulCLM V g x = V x * g x := rfl

@[simp] theorem eastDiagMulCLM_zero {S : Type*} :
    eastDiagMulCLM (0 : S → ℝ) = 0 := by ext g x; simp

/-- Feynman–Kac generator `L_{Λ, ext₀} - V` as a continuous linear endomorphism of
`(↥Λ → Bool) → ℝ`. -/
def eastBoundaryFKCLM (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (V : (↥Λ → Bool) → ℝ) :
    ((↥Λ → Bool) → ℝ) →L[ℝ] ((↥Λ → Bool) → ℝ) :=
  jumpGeneratorCLM (eastBoundaryRate Λ ext₀ p) - eastDiagMulCLM V

theorem eastBoundaryFKCLM_def (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (V : (↥Λ → Bool) → ℝ) :
    eastBoundaryFKCLM Λ ext₀ p V =
      jumpGeneratorCLM (eastBoundaryRate Λ ext₀ p) - eastDiagMulCLM V := rfl

@[simp, grind =] theorem eastBoundaryFKCLM_apply (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V g : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool) :
    eastBoundaryFKCLM Λ ext₀ p V g σ = eastBoundaryGenerator Λ ext₀ p g σ - V σ * g σ := by
  simp [eastBoundaryFKCLM_def, eastBoundaryGenerator_def]

/-- Finite-volume boundary Feynman–Kac semigroup `exp(t • (L_{Λ, ext₀} - V))`. -/
def eastBoundaryFKSemigroup (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (V : (↥Λ → Bool) → ℝ) (t : ℝ) :
    ((↥Λ → Bool) → ℝ) →L[ℝ] ((↥Λ → Bool) → ℝ) :=
  NormedSpace.exp (t • eastBoundaryFKCLM Λ ext₀ p V)

theorem eastBoundaryFKSemigroup_def (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (V : (↥Λ → Bool) → ℝ) (t : ℝ) :
    eastBoundaryFKSemigroup Λ ext₀ p V t = NormedSpace.exp (t • eastBoundaryFKCLM Λ ext₀ p V) := rfl

@[simp] theorem eastBoundaryFKSemigroup_zero_time (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V : (↥Λ → Bool) → ℝ) :
    eastBoundaryFKSemigroup Λ ext₀ p V 0 = ContinuousLinearMap.id ℝ ((↥Λ → Bool) → ℝ) := by
  rw [eastBoundaryFKSemigroup_def, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]

@[simp] theorem eastBoundaryFKSemigroup_zero_potential (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (t : ℝ) :
    eastBoundaryFKSemigroup Λ ext₀ p 0 t = eastBoundarySemigroup Λ ext₀ p t := by
  rw [eastBoundaryFKSemigroup_def, eastBoundaryFKCLM_def, eastDiagMulCLM_zero, sub_zero,
    eastBoundarySemigroup_def, jumpSemigroup_def]

theorem eastBoundaryFKSemigroup_add (Λ : Finset (Fin d → ℤ)) (ext₀ : (Fin d → ℤ) → Bool)
    (p : unitInterval) (V : (↥Λ → Bool) → ℝ) (s t : ℝ) :
    eastBoundaryFKSemigroup Λ ext₀ p V (s + t) =
      (eastBoundaryFKSemigroup Λ ext₀ p V s).comp (eastBoundaryFKSemigroup Λ ext₀ p V t) :=
  ContinuousLinearMap.exp_add_smul (eastBoundaryFKCLM Λ ext₀ p V) s t

theorem hasDerivAt_eastBoundaryFKSemigroup_eval (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V g : (↥Λ → Bool) → ℝ)
    (σ : ↥Λ → Bool) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ eastBoundaryFKSemigroup Λ ext₀ p V t g σ)
      (eastBoundaryFKCLM Λ ext₀ p V (eastBoundaryFKSemigroup Λ ext₀ p V t₀ g) σ) t₀ := by
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (eastBoundaryFKCLM Λ ext₀ p V) t₀).clm_apply
    (hasDerivAt_const t₀ g)
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥Λ → Bool ↦ ℝ) σ).hasFDerivAt
    |>.comp_hasDerivAt t₀ h1
  simpa only [eastBoundaryFKSemigroup_def, Function.comp_def, ContinuousLinearMap.proj_apply,
    mul_apply_eq_comp, map_zero, add_zero] using h2

private theorem l2_decay_of_hasDerivAt_sq (Λ : Finset (Fin d → ℤ)) (p : unitInterval)
    (A : ((↥Λ → Bool) → ℝ) →L[ℝ] ((↥Λ → Bool) → ℝ))
    (γ : ℝ) (u : (↥Λ → Bool) → ℝ)
    (hspec : ∀ s : ℝ, 0 ≤ s →
      γ * ∫ σ, (NormedSpace.exp (s • A) u σ) ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
        ∫ σ, (NormedSpace.exp (s • A) u σ) * (-A (NormedSpace.exp (s • A) u) σ)
          ∂bernoulliHomMeasure ↥Λ p)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ σ, (NormedSpace.exp (t • A) u σ) ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
      Real.exp (-2 * γ * t) * ∫ σ, u σ ^ 2 ∂bernoulliHomMeasure ↥Λ p := by
  set μ := bernoulliHomMeasure ↥Λ p
  let E (s : ℝ) : ℝ := ∫ σ, (NormedSpace.exp (s • A) u σ) ^ 2 ∂μ
  let φ (s : ℝ) : ℝ := Real.exp (2 * γ * s) * E s
  have hE_eq (s : ℝ) : E s = ∑ σ : ↥Λ → Bool, μ.real {σ} * (NormedSpace.exp (s • A) u σ) ^ 2 := by
    dsimp only [E]; rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
  have hE_deriv (s : ℝ) :
      HasDerivAt E (2 * ∫ σ, (NormedSpace.exp (s • A) u σ) * (A (NormedSpace.exp (s • A) u) σ) ∂μ)
        s := by
    have hfun : E = fun r ↦ ∑ σ : ↥Λ → Bool, μ.real {σ} * (NormedSpace.exp (r • A) u σ) ^ 2 :=
      funext hE_eq
    have hterm (σ : ↥Λ → Bool) :
        HasDerivAt (fun r ↦ μ.real {σ} * (NormedSpace.exp (r • A) u σ) ^ 2)
          (μ.real {σ} * (2 * (NormedSpace.exp (s • A) u σ) * (A (NormedSpace.exp (s • A) u) σ)))
          s := by
      have h1 : HasDerivAt (fun r ↦ NormedSpace.exp (r • A) u σ)
          (A (NormedSpace.exp (s • A) u) σ) s := by
        have h' := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s u)
        have h'' := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥Λ → Bool ↦ ℝ) σ).hasFDerivAt
          |>.comp_hasDerivAt s h'
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply,
          mul_apply_eq_comp, map_zero, add_zero] using h''
      simpa [mul_assoc] using (h1.pow 2).const_mul (μ.real {σ})
    rw [hfun]
    refine (HasDerivAt.fun_sum fun σ _ ↦ hterm σ).congr_deriv ?_
    have hint : ∫ σ, (NormedSpace.exp (s • A) u σ) * (A (NormedSpace.exp (s • A) u) σ) ∂μ =
        ∑ σ : ↥Λ → Bool, μ.real {σ} *
          ((NormedSpace.exp (s • A) u σ) * (A (NormedSpace.exp (s • A) u) σ)) := by
      rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
    rw [hint, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hφ_deriv (s : ℝ) : HasDerivAt φ
      (Real.exp (2 * γ * s) * (2 * γ * E s +
        2 * ∫ σ, (NormedSpace.exp (s • A) u σ) * (A (NormedSpace.exp (s • A) u) σ) ∂μ)) s := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * γ * r)) (Real.exp (2 * γ * s) * (2 * γ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * γ)).exp
    exact (hexp.mul (hE_deriv s)).congr_deriv (by ring)
  have hanti : AntitoneOn φ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hφ_deriv s).deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have hsp := hspec s hs0
        have hneg : ∫ σ, (NormedSpace.exp (s • A) u σ) * (-A (NormedSpace.exp (s • A) u) σ) ∂μ =
            -∫ σ, (NormedSpace.exp (s • A) u σ) * (A (NormedSpace.exp (s • A) u) σ) ∂μ := by
          simp_rw [mul_neg, integral_neg]
        rw [hneg] at hsp
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hle : φ t ≤ φ 0 := hanti Set.self_mem_Ici ht ht
  have hφ0 : φ 0 = ∫ σ, u σ ^ 2 ∂μ := by simp [φ, E]
  rw [hφ0] at hle
  calc E t = Real.exp (-2 * γ * t) * φ t := by
        dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-2 * γ * t) * ∫ σ, u σ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)

/-- $L^2(\mu_p^\Lambda)$ exponential contraction of `eastBoundaryFKSemigroup` from a spectral
lower bound `γ * ∫ v^2 ≤ ⟨v, (-L + V) v⟩` for all observables `v`. -/
theorem integral_sq_eastBoundaryFKSemigroup_le (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V : (↥Λ → Bool) → ℝ) {γ : ℝ}
    (hspec : ∀ v : (↥Λ → Bool) → ℝ,
      γ * ∫ σ, v σ ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
        ∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ + V σ * v σ)
          ∂bernoulliHomMeasure ↥Λ p)
    {t : ℝ} (ht : 0 ≤ t) (u : (↥Λ → Bool) → ℝ) :
    ∫ σ, (eastBoundaryFKSemigroup Λ ext₀ p V t u σ) ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
      Real.exp (-2 * γ * t) * ∫ σ, u σ ^ 2 ∂bernoulliHomMeasure ↥Λ p := by
  refine l2_decay_of_hasDerivAt_sq Λ p (eastBoundaryFKCLM Λ ext₀ p V) γ u (fun s _ ↦ ?_) ht
  refine (hspec (NormedSpace.exp (s • eastBoundaryFKCLM Λ ext₀ p V) u)).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  dsimp only; rw [eastBoundaryFKCLM_apply]; ring

/-- $L^2(\mu_p^\Lambda)$ exponential contraction of `eastBoundarySemigroup` on mean-zero
observables from a Poincaré lower bound `γ * ∫ v^2 ≤ ⟨v, -L v⟩` for mean-zero `v`. -/
theorem integral_sq_eastBoundarySemigroup_le_of_mean_zero (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) {γ : ℝ}
    (hspec : ∀ v : (↥Λ → Bool) → ℝ,
      ∫ σ, v σ ∂bernoulliHomMeasure ↥Λ p = 0 →
      γ * ∫ σ, v σ ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
        ∫ σ, v σ * (-eastBoundaryGenerator Λ ext₀ p v σ) ∂bernoulliHomMeasure ↥Λ p)
    {t : ℝ} (ht : 0 ≤ t) {u : (↥Λ → Bool) → ℝ}
    (hu : ∫ σ, u σ ∂bernoulliHomMeasure ↥Λ p = 0) :
    ∫ σ, (eastBoundarySemigroup Λ ext₀ p t u σ) ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
      Real.exp (-2 * γ * t) * ∫ σ, u σ ^ 2 ∂bernoulliHomMeasure ↥Λ p := by
  refine l2_decay_of_hasDerivAt_sq Λ p (jumpGeneratorCLM (eastBoundaryRate Λ ext₀ p)) γ u
    (fun s _ ↦ ?_) ht
  have hmean :
      ∫ σ, jumpSemigroup (eastBoundaryRate Λ ext₀ p) s u σ ∂bernoulliHomMeasure ↥Λ p = 0 := by
    rw [(isJumpInvariant_eastBoundaryRate Λ ext₀ p).integral_jumpSemigroup s u, hu]
  simpa only [jumpSemigroup_def, jumpGeneratorCLM_apply, eastBoundaryGenerator_def] using
    hspec (jumpSemigroup (eastBoundaryRate Λ ext₀ p) s u) hmean

end FKSemigroup

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness: on the one-site 1D region `{(-1)}` with vacant origin boundary
and `p = 1 / 2`, the boundary East generator is reversible under `bernoulliHomMeasure`, has
nonnegative Dirichlet form, and satisfies the exact $L^2$ contraction bound. -/
theorem exists_nontrivial_eastBoundaryGenerator :
    ∃ (Λ : Finset (Fin 1 → ℤ)) (p : unitInterval) (ext₀ : (Fin 1 → ℤ) → Bool)
      (u : (↥Λ → Bool) → ℝ),
      Nonempty ↥Λ ∧
      Nontrivial (↥Λ → Bool) ∧
      IsJumpReversible (bernoulliHomMeasure ↥Λ p) (eastBoundaryRate Λ ext₀ p) ∧
      ∫ σ, u σ ∂bernoulliHomMeasure ↥Λ p = 0 ∧
      0 < ∫ σ, u σ ^ 2 ∂bernoulliHomMeasure ↥Λ p ∧
      ∫ σ, eastBoundarySemigroup Λ ext₀ p 1 u σ ^ 2 ∂bernoulliHomMeasure ↥Λ p ≤
        ∫ σ, u σ ^ 2 ∂bernoulliHomMeasure ↥Λ p := by
  let x : Fin 1 → ℤ := fun _ ↦ -1
  let Λ : Finset (Fin 1 → ℤ) := {x}
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let ext₀ : (Fin 1 → ℤ) → Bool := fun _ ↦ false
  let xΛ : ↥Λ := ⟨x, Finset.mem_singleton_self x⟩
  let u : (↥Λ → Bool) → ℝ := fun σ ↦ if σ xΛ then 1 else -1
  have hmean : ∫ σ, u σ ∂bernoulliHomMeasure ↥Λ p = 0 := by
    rw [integral_bernoulliHom_eq_sum]
    have hcard : (Finset.univ : Finset (↥Λ → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hσ : σ xΛ
      · exact Or.inr (funext fun ⟨y, hy⟩ ↦ by
          have hyx : y = x := Finset.mem_singleton.mp hy; subst hyx; exact hσ)
      · exact Or.inl (funext fun ⟨y, hy⟩ ↦ by
          have hyx : y = x := Finset.mem_singleton.mp hy; subst hyx; exact hσ)
    have hne : (fun _ : ↥Λ ↦ true) ≠ (fun _ : ↥Λ ↦ false) := fun h ↦ by
      have := congrFun h xΛ; simp at this
    rw [hcard, Finset.sum_pair hne, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton,
      bernoulliProdMeasure_real_singleton]
    have hcardΛ : (Finset.univ : Finset ↥Λ) = {xΛ} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun ⟨y, hy⟩ _ ↦
        Subtype.ext (Finset.mem_singleton.mp hy)⟩
    rw [hcardΛ]
    simp only [Finset.prod_singleton, u, ↓reduceIte, Bool.false_eq_true, p]
    norm_num
  have hsq : ∫ σ, u σ ^ 2 ∂bernoulliHomMeasure ↥Λ p = 1 := by
    have h1 : ∀ σ : ↥Λ → Bool, u σ ^ 2 = 1 := fun σ ↦ by
      cases hσ : σ xΛ <;> simp [u, hσ]
    simp [h1]
  refine ⟨Λ, p, ext₀, u, ⟨xΛ⟩, ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by
      have := congrFun h xΛ; simp at this⟩,
    isJumpReversible_eastBoundaryRate Λ ext₀ p, hmean, by linarith, ?_⟩
  have hdec := integral_sq_eastBoundarySemigroup_le_of_mean_zero Λ ext₀ p (γ := 0)
    (fun h _ ↦ by
      simpa only [zero_mul] using integral_mul_neg_eastBoundaryGenerator_nonneg Λ ext₀ p h)
    (by norm_num : (0 : ℝ) ≤ 1) hmean
  simpa using hdec

end NonVacuity

end ProbabilityTheory
