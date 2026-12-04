module

public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.GrowthGroup
public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.TimeRescale
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform Noncriticality, Expansiveness, and Palmer's Dichotomy Theorem

This module develops uniform $h$-noncriticality, $h$-expansiveness, time-rescaling and
time-reversal dualities, and Palmer's finite-dimensional half-line dichotomy theorem for
two-sided evolution families `T : ℝ → ℝ → E →L[ℝ] E` on an open ray `openRay a₀`.

## Main declarations

- `PaperLib.Dynamics.IsUniformlyHNoncriticalWith`, `PaperLib.Dynamics.IsUniformlyHNoncriticalOn`,
  `PaperLib.Dynamics.IsUniformlyNoncriticalWith`, `PaperLib.Dynamics.IsUniformlyNoncriticalOn`:
  uniform $h$-noncriticality and exponential uniform noncriticality on `I : Set ℝ`, with `_def`,
  `@[simp, grind =] _iff`, `.mono`, and `.of_le` APIs.
- `PaperLib.Dynamics.IsHExpansiveWith`, `PaperLib.Dynamics.IsHExpansiveOn`,
  `PaperLib.Dynamics.IsExpansiveWith`, `PaperLib.Dynamics.IsExpansiveOn`: $h$-expansiveness and
  exponential expansiveness on `I : Set ℝ`, with `_def`, `@[simp, grind =] _iff`, `.mono`, and
  `.of_le` APIs.
- `PaperLib.Dynamics.HasDichotomyWith.isHExpansiveWith`,
  `PaperLib.Dynamics.HasHDichotomy.isHExpansiveOn`,
  `PaperLib.Dynamics.IsHExpansiveWith.isUniformlyHNoncriticalWith`,
  `PaperLib.Dynamics.IsHExpansiveOn.isUniformlyHNoncriticalOn`: normed-space implications from
  $h$-dichotomy to $h$-expansiveness and from $h$-expansiveness to uniform $h$-noncriticality.
- `PaperLib.Dynamics.isUniformlyHNoncriticalWith_timeRescale_iff`,
  `PaperLib.Dynamics.isUniformlyHNoncriticalOn_timeRescale_iff`,
  `PaperLib.Dynamics.isHExpansiveWith_timeRescale_iff`,
  `PaperLib.Dynamics.isHExpansiveOn_timeRescale_iff`, `PaperLib.Dynamics.timeReverse`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.timeReverse`,
  `PaperLib.Dynamics.hasExpBoundedGrowthOn_timeReverse_Ici_iff`,
  `PaperLib.Dynamics.isUniformlyNoncriticalOn_timeReverse_Ici_iff`,
  `PaperLib.Dynamics.hasExpDichotomy_timeReverse_Ici_iff`: time-rescaling and time-reversal
  equivalences.
- `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasExpDichotomy_Ici_of_noncritical`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasExpDichotomy_Ici_tfae`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasHDichotomy_Ici_of_noncritical`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasHDichotomy_Iic_of_noncritical`,
  `PaperLib.Dynamics.IsTwoSidedEvolutionFamily.hasHDichotomy_Ici_tfae`: Palmer's finite-dimensional
  dichotomy theorem on `[0, ∞)` and half-line $h$-dichotomy characterizations.
- `PaperLib.Dynamics.isUniformlyNoncriticalOn_expNeg`,
  `PaperLib.Dynamics.not_isUniformlyNoncriticalOn_id`,
  `PaperLib.Dynamics.isUniformlyHNoncriticalOn_sq_inv`,
  `PaperLib.Dynamics.not_isUniformlyHNoncriticalOn_id_sq`: positive and negative non-vacuity
  witnesses.
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Uniform $h$-noncriticality and $h$-expansiveness -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-parameter operator family `T` is uniformly `h`-noncritical on `I` with window `τ` and
contraction factor `θ` if `growthOne hh < τ`, `θ ∈ (0, 1)`, and every orbit with
`t, s₀ ∈ openRay a₀` and `[growthDiv hh t τ, growthMul hh t τ] ⊆ I` satisfies
`‖T t s₀ v‖ ≤ θ * sSup ((fun u ↦ ‖T u s₀ v‖) '' Set.Icc (growthDiv hh t τ) (growthMul hh t τ))`. -/
def IsUniformlyHNoncriticalWith (T : ℝ → ℝ → E →L[ℝ] E) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (I : Set ℝ) (τ θ : ℝ) : Prop :=
  growthOne hh < τ ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧
  ∀ ⦃t s₀ : ℝ⦄, t ∈ openRay a₀ → s₀ ∈ openRay a₀ →
    Set.Icc (growthDiv hh t τ) (growthMul hh t τ) ⊆ I →
    ∀ v : E, ‖T t s₀ v‖ ≤
      θ * sSup ((fun u ↦ ‖T u s₀ v‖) '' Set.Icc (growthDiv hh t τ) (growthMul hh t τ))

/-- Definitional characterization of `IsUniformlyHNoncriticalWith`. -/
theorem isUniformlyHNoncriticalWith_def (T : ℝ → ℝ → E →L[ℝ] E) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (I : Set ℝ) (τ θ : ℝ) :
    IsUniformlyHNoncriticalWith T hh I τ θ ↔
      growthOne hh < τ ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ ⦃t s₀ : ℝ⦄, t ∈ openRay a₀ → s₀ ∈ openRay a₀ →
        Set.Icc (growthDiv hh t τ) (growthMul hh t τ) ⊆ I →
        ∀ v : E, ‖T t s₀ v‖ ≤
          θ * sSup ((fun u ↦ ‖T u s₀ v‖) '' Set.Icc (growthDiv hh t τ) (growthMul hh t τ)) :=
  Iff.rfl

/-- Existence of uniform `h`-noncriticality parameters `(τ, θ)` for `T` on `I`. -/
def IsUniformlyHNoncriticalOn (T : ℝ → ℝ → E →L[ℝ] E) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (I : Set ℝ) : Prop :=
  ∃ τ θ, IsUniformlyHNoncriticalWith T hh I τ θ

/-- Definitional characterization of `IsUniformlyHNoncriticalOn`. -/
theorem isUniformlyHNoncriticalOn_def (T : ℝ → ℝ → E →L[ℝ] E) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (I : Set ℝ) :
    IsUniformlyHNoncriticalOn T hh I ↔ ∃ τ θ, IsUniformlyHNoncriticalWith T hh I τ θ := Iff.rfl

/-- Exponential uniform noncriticality on `I` with additive window `τ > 0` and contraction factor
`θ ∈ (0, 1)`, defined as `IsUniformlyHNoncriticalWith` for `isGrowthRate_exp`. -/
def IsUniformlyNoncriticalWith (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) (τ θ : ℝ) : Prop :=
  IsUniformlyHNoncriticalWith T isGrowthRate_exp I τ θ

/-- Definitional characterization of `IsUniformlyNoncriticalWith`. -/
theorem isUniformlyNoncriticalWith_def (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) (τ θ : ℝ) :
    IsUniformlyNoncriticalWith T I τ θ ↔ IsUniformlyHNoncriticalWith T isGrowthRate_exp I τ θ :=
  Iff.rfl

/-- Exponential uniform noncriticality on `I`, defined as `IsUniformlyHNoncriticalOn` for
`isGrowthRate_exp`. -/
def IsUniformlyNoncriticalOn (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) : Prop :=
  IsUniformlyHNoncriticalOn T isGrowthRate_exp I

/-- Definitional characterization of `IsUniformlyNoncriticalOn`. -/
theorem isUniformlyNoncriticalOn_def (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) :
    IsUniformlyNoncriticalOn T I ↔ IsUniformlyHNoncriticalOn T isGrowthRate_exp I := Iff.rfl

/-- A two-parameter operator family `T` on `openRay a₀` is `h`-expansive on `I` with constants
`L > 0` and `β > 0` if on every closed interval `[a, b] ⊆ I`, every `t ∈ [a, b]`, `s₀ ∈ openRay a₀`,
and `v : E` satisfies
`‖T t s₀ v‖ ≤ L * ((h t / h a) ^ (-β) * ‖T a s₀ v‖ + (h b / h t) ^ (-β) * ‖T b s₀ v‖)`. -/
def IsHExpansiveWith (T : ℝ → ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (h : ℝ → ℝ)
    (I : Set ℝ) (L β : ℝ) : Prop :=
  0 < L ∧ 0 < β ∧ ∀ ⦃a b t s₀ : ℝ⦄, s₀ ∈ openRay a₀ → Set.Icc a b ⊆ I → t ∈ Set.Icc a b →
    ∀ v : E, ‖T t s₀ v‖ ≤ L * ((h t / h a) ^ (-β) * ‖T a s₀ v‖ + (h b / h t) ^ (-β) * ‖T b s₀ v‖)

/-- Definitional characterization of `IsHExpansiveWith`. -/
theorem isHExpansiveWith_def (T : ℝ → ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (h : ℝ → ℝ)
    (I : Set ℝ) (L β : ℝ) :
    IsHExpansiveWith T a₀ h I L β ↔ 0 < L ∧ 0 < β ∧
      ∀ ⦃a b t s₀ : ℝ⦄, s₀ ∈ openRay a₀ → Set.Icc a b ⊆ I → t ∈ Set.Icc a b → ∀ v : E,
        ‖T t s₀ v‖ ≤ L * ((h t / h a) ^ (-β) * ‖T a s₀ v‖ + (h b / h t) ^ (-β) * ‖T b s₀ v‖) :=
  Iff.rfl

/-- Existence of `h`-expansiveness constants `(L, β)` for `T` on `I`. -/
def IsHExpansiveOn (T : ℝ → ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (h : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ L β, IsHExpansiveWith T a₀ h I L β

/-- Definitional characterization of `IsHExpansiveOn`. -/
theorem isHExpansiveOn_def (T : ℝ → ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (h : ℝ → ℝ) (I : Set ℝ) :
    IsHExpansiveOn T a₀ h I ↔ ∃ L β, IsHExpansiveWith T a₀ h I L β := Iff.rfl

/-- Exponential expansiveness on `I` with constants `(L, β)`. -/
def IsExpansiveWith (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) (L β : ℝ) : Prop :=
  IsHExpansiveWith T ⊥ Real.exp I L β

/-- Definitional characterization of `IsExpansiveWith`. -/
theorem isExpansiveWith_def (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) (L β : ℝ) :
    IsExpansiveWith T I L β ↔ IsHExpansiveWith T ⊥ Real.exp I L β := Iff.rfl

/-- Exponential expansiveness on `I`. -/
def IsExpansiveOn (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) : Prop :=
  IsHExpansiveOn T ⊥ Real.exp I

/-- Definitional characterization of `IsExpansiveOn`. -/
theorem isExpansiveOn_def (T : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) :
    IsExpansiveOn T I ↔ IsHExpansiveOn T ⊥ Real.exp I := Iff.rfl

private lemma exp_div_rpow (a b c : ℝ) :
    (Real.exp a / Real.exp b) ^ c = Real.exp (c * (a - b)) := by
  rw [← Real.exp_sub, ← Real.exp_mul, mul_comm]

section API

variable {T : ℝ → ℝ → E →L[ℝ] E} {a₀ b₀ : WithBot ℝ} {h : ℝ → ℝ}
  {hh : IsGrowthRate a₀ h} {I I' : Set ℝ} {τ θ θ' L β : ℝ}

@[grind =]
theorem isUniformlyHNoncriticalWith_iff :
    IsUniformlyHNoncriticalWith T hh I τ θ ↔ growthOne hh < τ ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ ⦃t s₀ : ℝ⦄, t ∈ openRay a₀ → s₀ ∈ openRay a₀ →
        Set.Icc (growthDiv hh t τ) (growthMul hh t τ) ⊆ I → ∀ v : E, ‖T t s₀ v‖ ≤
          θ * sSup ((fun u ↦ ‖T u s₀ v‖) '' Set.Icc (growthDiv hh t τ) (growthMul hh t τ)) :=
  Iff.rfl

@[grind =]
theorem isUniformlyHNoncriticalOn_iff :
    IsUniformlyHNoncriticalOn T hh I ↔ ∃ τ θ, IsUniformlyHNoncriticalWith T hh I τ θ := Iff.rfl

@[grind =]
theorem isUniformlyNoncriticalWith_iff :
    IsUniformlyNoncriticalWith T I τ θ ↔ 0 < τ ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ ⦃t s₀ : ℝ⦄, Set.Icc (t - τ) (t + τ) ⊆ I → ∀ v : E,
        ‖T t s₀ v‖ ≤ θ * sSup ((fun u ↦ ‖T u s₀ v‖) '' Set.Icc (t - τ) (t + τ)) := by
  simp only [isUniformlyNoncriticalWith_def, isUniformlyHNoncriticalWith_iff, growthOne_exp,
    openRay_bot, Set.mem_univ, forall_const, growthDiv_exp, growthMul_exp]

@[grind =]
theorem isUniformlyNoncriticalOn_iff :
    IsUniformlyNoncriticalOn T I ↔ ∃ τ θ, IsUniformlyNoncriticalWith T I τ θ := Iff.rfl

/-- Monotonicity of `IsUniformlyHNoncriticalWith` under subset inclusion `I' ⊆ I`. -/
theorem IsUniformlyHNoncriticalWith.mono (hsub : I' ⊆ I)
    (hnc : IsUniformlyHNoncriticalWith T hh I τ θ) : IsUniformlyHNoncriticalWith T hh I' τ θ :=
  ⟨hnc.1, hnc.2.1, fun _ _ ht hs₀ hIcc ↦ hnc.2.2 ht hs₀ (hIcc.trans hsub)⟩

/-- Relaxing the contraction factor `θ ≤ θ' < 1` preserves `IsUniformlyHNoncriticalWith`. -/
theorem IsUniformlyHNoncriticalWith.of_le (hnc : IsUniformlyHNoncriticalWith T hh I τ θ)
    (hθ : θ ≤ θ') (hθ' : θ' < 1) : IsUniformlyHNoncriticalWith T hh I τ θ' :=
  ⟨hnc.1, ⟨hnc.2.1.1.trans_le hθ, hθ'⟩, fun _ _ ht hs₀ hIcc v ↦ (hnc.2.2 ht hs₀ hIcc v).trans <|
    mul_le_mul_of_nonneg_right hθ (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)⟩

/-- Monotonicity of `IsUniformlyHNoncriticalOn` under subset inclusion `I' ⊆ I`. -/
theorem IsUniformlyHNoncriticalOn.mono (hsub : I' ⊆ I) (hnc : IsUniformlyHNoncriticalOn T hh I) :
    IsUniformlyHNoncriticalOn T hh I' := let ⟨τ, θ, h⟩ := hnc; ⟨τ, θ, h.mono hsub⟩

/-- Monotonicity of `IsUniformlyNoncriticalWith` under subset inclusion `I' ⊆ I`. -/
theorem IsUniformlyNoncriticalWith.mono (hsub : I' ⊆ I) (hnc : IsUniformlyNoncriticalWith T I τ θ) :
    IsUniformlyNoncriticalWith T I' τ θ := IsUniformlyHNoncriticalWith.mono hsub hnc

/-- Relaxing the contraction factor `θ ≤ θ' < 1` preserves `IsUniformlyNoncriticalWith`. -/
theorem IsUniformlyNoncriticalWith.of_le (hnc : IsUniformlyNoncriticalWith T I τ θ)
    (hθ : θ ≤ θ') (hθ' : θ' < 1) : IsUniformlyNoncriticalWith T I τ θ' :=
  IsUniformlyHNoncriticalWith.of_le hnc hθ hθ'

/-- Monotonicity of `IsUniformlyNoncriticalOn` under subset inclusion `I' ⊆ I`. -/
theorem IsUniformlyNoncriticalOn.mono (hsub : I' ⊆ I) (hnc : IsUniformlyNoncriticalOn T I) :
    IsUniformlyNoncriticalOn T I' := IsUniformlyHNoncriticalOn.mono hsub hnc

@[grind =]
theorem isHExpansiveWith_iff :
    IsHExpansiveWith T a₀ h I L β ↔ 0 < L ∧ 0 < β ∧
      ∀ ⦃a b t s₀ : ℝ⦄, s₀ ∈ openRay a₀ → Set.Icc a b ⊆ I → t ∈ Set.Icc a b → ∀ v : E,
        ‖T t s₀ v‖ ≤ L * ((h t / h a) ^ (-β) * ‖T a s₀ v‖ + (h b / h t) ^ (-β) * ‖T b s₀ v‖) :=
  Iff.rfl

@[grind =]
theorem isHExpansiveOn_iff :
    IsHExpansiveOn T a₀ h I ↔ ∃ L β, IsHExpansiveWith T a₀ h I L β := Iff.rfl

@[grind =]
theorem isExpansiveWith_iff :
    IsExpansiveWith T I L β ↔ 0 < L ∧ 0 < β ∧ ∀ ⦃a b t s₀ : ℝ⦄, Set.Icc a b ⊆ I →
      t ∈ Set.Icc a b → ∀ v : E, ‖T t s₀ v‖ ≤ L * (Real.exp (-β * (t - a)) * ‖T a s₀ v‖ +
        Real.exp (-β * (b - t)) * ‖T b s₀ v‖) := by
  simp only [isExpansiveWith_def, isHExpansiveWith_iff, openRay_bot, Set.mem_univ, forall_const,
    exp_div_rpow]

@[grind =]
theorem isExpansiveOn_iff : IsExpansiveOn T I ↔ ∃ L β, IsExpansiveWith T I L β := Iff.rfl

/-- Monotonicity of `IsHExpansiveWith` under subset inclusion `I' ⊆ I`. -/
theorem IsHExpansiveWith.mono (hsub : I' ⊆ I) (hexp : IsHExpansiveWith T a₀ h I L β) :
    IsHExpansiveWith T a₀ h I' L β :=
  ⟨hexp.1, hexp.2.1, fun _ _ _ _ hs₀ hIcc ht ↦ hexp.2.2 hs₀ (hIcc.trans hsub) ht⟩

/-- Restricting `IsHExpansiveWith` from `openRay b₀` to a smaller ray `openRay a₀` (`b₀ ≤ a₀`). -/
theorem IsHExpansiveWith.of_le (hexp : IsHExpansiveWith T b₀ h I L β) (hba : b₀ ≤ a₀) :
    IsHExpansiveWith T a₀ h I L β :=
  ⟨hexp.1, hexp.2.1,
    fun _ _ _ _ hs₀ hIcc ht ↦ hexp.2.2 (openRay_subset_openRay_of_le hba hs₀) hIcc ht⟩

/-- Monotonicity of `IsHExpansiveOn` under subset inclusion `I' ⊆ I`. -/
theorem IsHExpansiveOn.mono (hsub : I' ⊆ I) (hexp : IsHExpansiveOn T a₀ h I) :
    IsHExpansiveOn T a₀ h I' := let ⟨L, β, h⟩ := hexp; ⟨L, β, h.mono hsub⟩

/-- Restricting `IsHExpansiveOn` from `openRay b₀` to a smaller ray `openRay a₀` (`b₀ ≤ a₀`). -/
theorem IsHExpansiveOn.of_le (hexp : IsHExpansiveOn T b₀ h I) (hba : b₀ ≤ a₀) :
    IsHExpansiveOn T a₀ h I := let ⟨L, β, h⟩ := hexp; ⟨L, β, h.of_le hba⟩

/-- Monotonicity of `IsExpansiveWith` under subset inclusion `I' ⊆ I`. -/
theorem IsExpansiveWith.mono (hsub : I' ⊆ I) (hexp : IsExpansiveWith T I L β) :
    IsExpansiveWith T I' L β := IsHExpansiveWith.mono hsub hexp

/-- Monotonicity of `IsExpansiveOn` under subset inclusion `I' ⊆ I`. -/
theorem IsExpansiveOn.mono (hsub : I' ⊆ I) (hexp : IsExpansiveOn T I) :
    IsExpansiveOn T I' := IsHExpansiveOn.mono hsub hexp

end API

/-! ### Forward implications: dichotomy → expansiveness → uniform noncriticality -/

private lemma comm_inv_of_comm {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) {A B : E →L[ℝ] E} {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hc : A.comp (T t s) = (T t s).comp B) :
    B.comp (T s t) = (T s t).comp A := by
  calc
    B.comp (T s t) = ((T s t).comp (T t s)).comp (B.comp (T s t)) := by
      rw [hT.comp_inv hs ht, ContinuousLinearMap.id_comp]
    _ = (T s t).comp (((T t s).comp B).comp (T s t)) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = (T s t).comp ((A.comp (T t s)).comp (T s t)) := by rw [← hc]
    _ = (T s t).comp (A.comp ((T t s).comp (T s t))) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = (T s t).comp A := by rw [hT.comp_inv ht hs, ContinuousLinearMap.comp_id]

private lemma one_sub_comm_iff {G A B : E →L[ℝ] E} :
    (1 - A).comp G = G.comp (1 - B) ↔ A.comp G = G.comp B := by
  change (1 - A) * G = G * (1 - B) ↔ A * G = G * B
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_right_inj]

/-- Any two-sided evolution family admitting an `h`-dichotomy with `(P, D, lam)` on
`I ⊆ openRay a₀` is `h`-expansive on `I` with constants `(D, lam)`. -/
theorem HasDichotomyWith.isHExpansiveWith {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} {I : Set ℝ} {P : ℝ → E →L[ℝ] E} {D lam : ℝ}
    (hd : HasDichotomyWith T h I P D lam)
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) (hI : I ⊆ openRay a₀) :
    IsHExpansiveWith T a₀ h I D lam := by
  rcases (hT.hasDichotomyWith_iff hI).mp hd with ⟨hD, hlam, _, hcomm, hstab, hunstab⟩
  refine ⟨hD, hlam, fun a b t s₀ hs₀ hIcc ht_mem v ↦ ?_⟩
  have hab : a ≤ b := ht_mem.1.trans ht_mem.2
  have ha : a ∈ I := hIcc ⟨le_rfl, hab⟩
  have hb : b ∈ I := hIcc ⟨hab, le_rfl⟩
  have ht : t ∈ I := hIcc ht_mem
  have hPt : P t (T t s₀ v) = (T t a).comp (P a) (T a s₀ v) := by
    rw [hT.comp_apply (hI ht) (hI ha) hs₀ v, ← ContinuousLinearMap.comp_apply,
      hcomm ht ha ht_mem.1]
  have hQt : (1 - P t) (T t s₀ v) = (T t b).comp (1 - P b) (T b s₀ v) := by
    have h1 := one_sub_comm_iff.mpr (comm_inv_of_comm hT (hI hb) (hI ht) (hcomm hb ht ht_mem.2))
    rw [hT.comp_apply (hI ht) (hI hb) hs₀ v, ← ContinuousLinearMap.comp_apply, h1]
  have hsplit : T t s₀ v = P t (T t s₀ v) + (1 - P t) (T t s₀ v) := by
    simp only [sub_apply, one_apply_eq_self, add_sub_cancel]
  have hb1 : ‖P t (T t s₀ v)‖ ≤ D * (h t / h a) ^ (-lam) * ‖T a s₀ v‖ := by
    rw [hPt]
    exact ((T t a).comp (P a)).le_opNorm (T a s₀ v) |>.trans
      (mul_le_mul_of_nonneg_right (hstab ht ha ht_mem.1) (norm_nonneg _))
  have hb2 : ‖(1 - P t) (T t s₀ v)‖ ≤ D * (h b / h t) ^ (-lam) * ‖T b s₀ v‖ := by
    rw [hQt]
    exact ((T t b).comp (1 - P b)).le_opNorm (T b s₀ v) |>.trans
      (mul_le_mul_of_nonneg_right (hunstab ht hb ht_mem.2) (norm_nonneg _))
  calc
    ‖T t s₀ v‖ = ‖P t (T t s₀ v) + (1 - P t) (T t s₀ v)‖ := congrArg norm hsplit
    _ ≤ ‖P t (T t s₀ v)‖ + ‖(1 - P t) (T t s₀ v)‖ := norm_add_le _ _
    _ ≤ D * (h t / h a) ^ (-lam) * ‖T a s₀ v‖ + D * (h b / h t) ^ (-lam) * ‖T b s₀ v‖ :=
        add_le_add hb1 hb2
    _ = D * ((h t / h a) ^ (-lam) * ‖T a s₀ v‖ + (h b / h t) ^ (-lam) * ‖T b s₀ v‖) := by ring

/-- Any two-sided evolution family admitting an `h`-dichotomy on `I ⊆ openRay a₀` is
`h`-expansive on `I`. -/
theorem HasHDichotomy.isHExpansiveOn {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} {I : Set ℝ} (hd : HasHDichotomy T h I)
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) (hI : I ⊆ openRay a₀) :
    IsHExpansiveOn T a₀ h I :=
  let ⟨_, D, lam, hP⟩ := hasHDichotomy_iff.mp hd; ⟨D, lam, hP.isHExpansiveWith hT hI⟩

/-- Exponential dichotomy with `(P, D, lam)` implies exponential expansiveness with `(D, lam)`. -/
theorem HasExpDichotomyWith.isExpansiveWith {T : ℝ → ℝ → E →L[ℝ] E}
    {I : Set ℝ} {P : ℝ → E →L[ℝ] E} {D lam : ℝ}
    (hd : HasExpDichotomyWith T I P D lam) (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) :
    IsExpansiveWith T I D lam :=
  HasDichotomyWith.isHExpansiveWith ((hasExpDichotomyWith_def _ _ _ _ _).mp hd) hT (by simp)

/-- Exponential dichotomy implies exponential expansiveness on any `I : Set ℝ`. -/
theorem HasExpDichotomy.isExpansiveOn {T : ℝ → ℝ → E →L[ℝ] E}
    {I : Set ℝ} (hd : HasExpDichotomy T I) (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) :
    IsExpansiveOn T I :=
  HasHDichotomy.isHExpansiveOn ((hasExpDichotomy_def _ _).mp hd) hT (by simp)

private lemma mem_Icc_growthDiv_growthMul {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {t τ : ℝ} (ht : t ∈ openRay a₀) (hτ : growthOne hh < τ) :
    t ∈ Set.Icc (growthDiv hh t τ) (growthMul hh t τ) := by
  have hτ_ray : τ ∈ openRay a₀ := mem_openRay_of_le (growthOne_mem hh) hτ.le
  constructor
  · rw [growthDiv_def]
    conv_rhs => rw [← growthMul_growthOne hh ht, ← growthInv_growthOne hh]
    exact (growthMul_le_growthMul_iff_right hh t (growthInv_mem hh τ)
      (growthInv_mem hh (growthOne hh))).mpr
      (growthInv_le_growthInv hh hτ_ray (growthOne_mem hh) hτ.le)
  · conv_lhs => rw [← growthMul_growthOne hh ht]
    exact (growthMul_le_growthMul_iff_right hh t (growthOne_mem hh) hτ_ray).mpr hτ.le

/-- Quantitative reduction from `IsHExpansiveWith` to `IsUniformlyHNoncriticalWith` for any
window `τ > growthOne hh` and factor `θ ∈ (0, 1)` satisfying `2 * L * (h τ) ^ (-β) ≤ θ`. -/
theorem IsHExpansiveWith.isUniformlyHNoncriticalWith_of_le {T : ℝ → ℝ → E →L[ℝ] E}
    {a₀ : WithBot ℝ} {h : ℝ → ℝ} {I : Set ℝ} {L β τ θ : ℝ}
    (hexp : IsHExpansiveWith T a₀ h I L β) (hh : IsGrowthRate a₀ h)
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T)
    (hτ : growthOne hh < τ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hbound_θ : 2 * L * (h τ) ^ (-β) ≤ θ) :
    IsUniformlyHNoncriticalWith T hh I τ θ := by
  rcases hexp with ⟨hL, _, hexp_bound⟩
  have hτ_ray : τ ∈ openRay a₀ := mem_openRay_of_le (growthOne_mem hh) hτ.le
  have hhτ_pos : 0 < h τ := hh.pos_of_mem hτ_ray
  refine ⟨hτ, hθ, fun t s₀ ht hs₀ hIcc v ↦ ?_⟩
  let a := growthDiv hh t τ
  let b := growthMul hh t τ
  have ht_Icc : t ∈ Set.Icc a b := mem_Icc_growthDiv_growthMul hh ht hτ
  have hab : a ≤ b := ht_Icc.1.trans ht_Icc.2
  have hb_exp := hexp_bound hs₀ hIcc ht_Icc v
  have hht_pos : 0 < h t := hh.pos_of_mem ht
  rw [show h t / h a = h τ by rw [apply_growthDiv hh ht hτ_ray, div_div_cancel₀ hht_pos.ne'],
    show h b / h t = h τ by rw [apply_growthMul hh ht hτ_ray, mul_div_cancel_left₀ _ hht_pos.ne']]
    at hb_exp
  let S := (fun u ↦ ‖T u s₀ v‖) '' Set.Icc a b
  have hbdd : BddAbove S := hT.bddAbove_norm_Icc hs₀ (growthDiv_mem hh t τ) v
  have ha_le : ‖T a s₀ v‖ ≤ sSup S := le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hb_le : ‖T b s₀ v‖ ≤ sSup S := le_csSup hbdd ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  have hcoef_nn : 0 ≤ L * (h τ) ^ (-β) := mul_nonneg hL.le (Real.rpow_nonneg hhτ_pos.le _)
  calc
    ‖T t s₀ v‖ ≤ L * ((h τ) ^ (-β) * ‖T a s₀ v‖ + (h τ) ^ (-β) * ‖T b s₀ v‖) := hb_exp
    _ = L * (h τ) ^ (-β) * (‖T a s₀ v‖ + ‖T b s₀ v‖) := by ring
    _ ≤ L * (h τ) ^ (-β) * (sSup S + sSup S) :=
        mul_le_mul_of_nonneg_left (add_le_add ha_le hb_le) hcoef_nn
    _ = (2 * L * (h τ) ^ (-β)) * sSup S := by ring
    _ ≤ θ * sSup S := mul_le_mul_of_nonneg_right hbound_θ ((norm_nonneg _).trans ha_le)

/-- Any `h`-expansive two-sided evolution family on `openRay a₀` is uniformly `h`-noncritical on
`I`. -/
theorem IsHExpansiveWith.isUniformlyHNoncriticalWith {T : ℝ → ℝ → E →L[ℝ] E}
    {a₀ : WithBot ℝ} {h : ℝ → ℝ} {I : Set ℝ} {L β : ℝ}
    (hexp : IsHExpansiveWith T a₀ h I L β) (hh : IsGrowthRate a₀ h)
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) :
    IsUniformlyHNoncriticalWith T hh I
      (hh.invExp (max 1 (Real.log (4 * L) / β))) (1 / 2) := by
  rcases hexp with ⟨hL, hβ, hbound⟩
  let u := max 1 (Real.log (4 * L) / β)
  have hτ : growthOne hh < hh.invExp u := by
    rw [growthOne_def]
    exact hh.invExp_lt_invExp.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine IsHExpansiveWith.isUniformlyHNoncriticalWith_of_le ⟨hL, hβ, hbound⟩ hh hT hτ
    ⟨by norm_num, by norm_num⟩ ?_
  rw [hh.apply_invExp, ← Real.exp_mul]
  have hlog : Real.log (4 * L) ≤ β * u := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1 (Real.log (4 * L) / β)) hβ.le
    rwa [mul_div_cancel₀ _ hβ.ne'] at this
  have hexp_le : Real.exp (u * -β) ≤ (4 * L)⁻¹ := by
    rw [show u * -β = -(β * u) by ring, Real.exp_neg,
      inv_le_inv₀ (Real.exp_pos _) (by positivity), ← Real.exp_log (by positivity : 0 < 4 * L)]
    exact Real.exp_le_exp.mpr hlog
  calc
    2 * L * Real.exp (u * -β) ≤ 2 * L * (4 * L)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 1 / 2 := by field_simp [hL.ne']; ring

/-- `IsHExpansiveOn` implies `IsUniformlyHNoncriticalOn` for any two-sided evolution family on
`openRay a₀`. -/
theorem IsHExpansiveOn.isUniformlyHNoncriticalOn {T : ℝ → ℝ → E →L[ℝ] E}
    {a₀ : WithBot ℝ} {h : ℝ → ℝ} {I : Set ℝ}
    (hexp : IsHExpansiveOn T a₀ h I) (hh : IsGrowthRate a₀ h)
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) :
    IsUniformlyHNoncriticalOn T hh I :=
  let ⟨_, _, hLβ⟩ := hexp; ⟨_, _, hLβ.isUniformlyHNoncriticalWith hh hT⟩

/-- Exponential expansiveness with `(L, β)` implies exponential uniform noncriticality. -/
theorem IsExpansiveWith.isUniformlyNoncriticalWith {T : ℝ → ℝ → E →L[ℝ] E}
    {I : Set ℝ} {L β : ℝ}
    (hexp : IsExpansiveWith T I L β) (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) :
    IsUniformlyNoncriticalWith T I (max 1 (Real.log (4 * L) / β)) (1 / 2) := by
  simpa only [isUniformlyNoncriticalWith_def, invExp_exp] using
    IsHExpansiveWith.isUniformlyHNoncriticalWith hexp isGrowthRate_exp hT

/-- Exponential expansiveness implies exponential uniform noncriticality on any `I : Set ℝ`. -/
theorem IsExpansiveOn.isUniformlyNoncriticalOn {T : ℝ → ℝ → E →L[ℝ] E}
    {I : Set ℝ} (hexp : IsExpansiveOn T I) (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) :
    IsUniformlyNoncriticalOn T I :=
  IsHExpansiveOn.isUniformlyHNoncriticalOn hexp isGrowthRate_exp hT

end Predicates

/-! ### 2. Time-rescaling and time-reversal equivalences -/

section TimeRescaleAndReverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma Icc_invExp_subset_iff {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {I : Set ℝ} (hI : I ⊆ openRay a₀) {u v : ℝ} :
    Set.Icc (hh.invExp u) (hh.invExp v) ⊆ I ↔
      Set.Icc u v ⊆ (fun t ↦ Real.log (h t)) '' I := by
  constructor
  · intro hsub w hw
    exact ⟨hh.invExp w, hsub ⟨hh.invExp_le_invExp.mpr hw.1, hh.invExp_le_invExp.mpr hw.2⟩,
      hh.log_apply_invExp w⟩
  · intro hsub t ht
    have ht_ray : t ∈ openRay a₀ := mem_openRay_of_le (hh.invExp_mem u) ht.1
    have hlog_mem : Real.log (h t) ∈ Set.Icc u v := by
      refine ⟨?_, ?_⟩
      · rw [← hh.log_apply_invExp u]
        exact (hh.log_strictMonoOn.le_iff_le (hh.invExp_mem u) ht_ray).mpr ht.1
      · rw [← hh.log_apply_invExp v]
        exact (hh.log_strictMonoOn.le_iff_le ht_ray (hh.invExp_mem v)).mpr ht.2
    rcases hsub hlog_mem with ⟨s, hs, hlog_eq⟩
    dsimp only at hlog_eq
    have hst : s = t := by rw [← hh.invExp_log (hI hs), ← hh.invExp_log ht_ray, hlog_eq]
    exact hst ▸ hs

private lemma image_norm_Icc_invExp (T : ℝ → ℝ → E →L[ℝ] E) {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hh : IsGrowthRate a₀ h) (a b v₀ : ℝ) (v : E) :
    (fun x ↦ ‖T x (hh.invExp v₀) v‖) '' Set.Icc (hh.invExp a) (hh.invExp b) =
      (fun w ↦ ‖timeRescale T hh w v₀ v‖) '' Set.Icc a b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_ray : x ∈ openRay a₀ := mem_openRay_of_le (hh.invExp_mem a) hx.1
    refine ⟨Real.log (h x), ⟨?_, ?_⟩, ?_⟩
    · rw [← hh.log_apply_invExp a]
      exact (hh.log_strictMonoOn.le_iff_le (hh.invExp_mem a) hx_ray).mpr hx.1
    · rw [← hh.log_apply_invExp b]
      exact (hh.log_strictMonoOn.le_iff_le hx_ray (hh.invExp_mem b)).mpr hx.2
    · dsimp only; rw [timeRescale_apply, hh.invExp_log hx_ray]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hh.invExp w, ⟨hh.invExp_le_invExp.mpr hw.1, hh.invExp_le_invExp.mpr hw.2⟩, by simp⟩

private lemma rpow_log_ratio {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h)
    {t s : ℝ} (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (c : ℝ) :
    Real.exp (c * (Real.log (h t) - Real.log (h s))) = (h t / h s) ^ c := by
  have hht : 0 < h t := hh.pos_of_mem ht
  have hhs : 0 < h s := hh.pos_of_mem hs
  rw [← Real.log_div hht.ne' hhs.ne', mul_comm, Real.exp_mul, Real.exp_log (div_pos hht hhs)]

/-- For `I ⊆ openRay a₀` and `τ ∈ openRay a₀`, `T` is uniformly `h`-noncritical on `I` with
`(τ, θ)` iff `timeRescale T hh` is exponentially uniformly noncritical on
`(fun t ↦ Real.log (h t)) '' I` with `(Real.log (h τ), θ)`. -/
theorem isUniformlyHNoncriticalWith_timeRescale_iff {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {I : Set ℝ} (hI : I ⊆ openRay a₀)
    {τ θ : ℝ} (hτ : τ ∈ openRay a₀) :
    IsUniformlyHNoncriticalWith T hh I τ θ ↔
      IsUniformlyNoncriticalWith (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' I)
        (Real.log (h τ)) θ := by
  rw [isUniformlyHNoncriticalWith_iff, isUniformlyNoncriticalWith_iff]
  have hτ_iff : growthOne hh < τ ↔ 0 < Real.log (h τ) := by
    rw [growthOne_lt_iff_one_lt hh hτ, Real.log_pos_iff (hh.pos_of_mem hτ).le]
  refine and_congr hτ_iff (and_congr_right fun _ ↦ ?_)
  constructor
  · intro hbound u v₀ hIcc v
    have hdiv : growthDiv hh (hh.invExp u) τ = hh.invExp (u - Real.log (h τ)) := by
      rw [growthDiv_eq_invExp, hh.log_apply_invExp]
    have hmul : growthMul hh (hh.invExp u) τ = hh.invExp (u + Real.log (h τ)) := by
      rw [growthMul_def, hh.log_apply_invExp]
    have hIcc' : Set.Icc (growthDiv hh (hh.invExp u) τ) (growthMul hh (hh.invExp u) τ) ⊆ I := by
      rw [hdiv, hmul]; exact (Icc_invExp_subset_iff hh hI).mpr hIcc
    have hres := hbound (hh.invExp_mem u) (hh.invExp_mem v₀) hIcc' v
    rwa [hdiv, hmul, image_norm_Icc_invExp T hh _ _ v₀ v, ← timeRescale_apply] at hres
  · intro hbound t s₀ ht hs₀ hIcc v
    let u := Real.log (h t)
    let v₀ := Real.log (h s₀)
    have hdiv : growthDiv hh t τ = hh.invExp (u - Real.log (h τ)) := growthDiv_eq_invExp hh t τ
    have hmul : growthMul hh t τ = hh.invExp (u + Real.log (h τ)) := growthMul_def hh t τ
    have hIcc' : Set.Icc (u - Real.log (h τ)) (u + Real.log (h τ)) ⊆
        (fun x ↦ Real.log (h x)) '' I := by
      rw [hdiv, hmul] at hIcc; exact (Icc_invExp_subset_iff hh hI).mp hIcc
    have hres := hbound (s₀ := v₀) hIcc' v
    rw [← image_norm_Icc_invExp T hh _ _ v₀ v, ← hdiv, ← hmul, timeRescale_apply,
      hh.invExp_log ht, hh.invExp_log hs₀] at hres
    exact hres

/-- For `I ⊆ openRay a₀`, `T` is uniformly `h`-noncritical on `I` if and only if
`timeRescale T hh` is exponentially uniformly noncritical on `(fun t ↦ Real.log (h t)) '' I`. -/
theorem isUniformlyHNoncriticalOn_timeRescale_iff {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {I : Set ℝ} (hI : I ⊆ openRay a₀) :
    IsUniformlyHNoncriticalOn T hh I ↔
      IsUniformlyNoncriticalOn (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' I) := by
  constructor
  · rintro ⟨τ, θ, hnc⟩
    have hτ : τ ∈ openRay a₀ := mem_openRay_of_le (growthOne_mem hh) hnc.1.le
    exact ⟨Real.log (h τ), θ, (isUniformlyHNoncriticalWith_timeRescale_iff hh hI hτ).mp hnc⟩
  · rintro ⟨δ, θ, hnc⟩
    have hnc' : IsUniformlyNoncriticalWith (timeRescale T hh)
        ((fun t ↦ Real.log (h t)) '' I) (Real.log (h (hh.invExp δ))) θ := by
      rwa [hh.log_apply_invExp]
    exact ⟨hh.invExp δ, θ,
      (isUniformlyHNoncriticalWith_timeRescale_iff hh hI (hh.invExp_mem δ)).mpr hnc'⟩

/-- For `I ⊆ openRay a₀`, `T` is `h`-expansive on `I` with `(L, β)` if and only if
`timeRescale T hh` is exponentially expansive on `(fun t ↦ Real.log (h t)) '' I` with `(L, β)`. -/
theorem isHExpansiveWith_timeRescale_iff {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {I : Set ℝ} (hI : I ⊆ openRay a₀) {L β : ℝ} :
    IsHExpansiveWith T a₀ h I L β ↔
      IsExpansiveWith (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' I) L β := by
  rw [isHExpansiveWith_iff, isExpansiveWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hbound u_a u_b u v₀ hIcc hu v
    have hIcc' : Set.Icc (hh.invExp u_a) (hh.invExp u_b) ⊆ I :=
      (Icc_invExp_subset_iff hh hI).mpr hIcc
    have ht_mem : hh.invExp u ∈ Set.Icc (hh.invExp u_a) (hh.invExp u_b) :=
      ⟨hh.invExp_le_invExp.mpr hu.1, hh.invExp_le_invExp.mpr hu.2⟩
    have hres := hbound (hh.invExp_mem v₀) hIcc' ht_mem v
    rw [show (h (hh.invExp u) / h (hh.invExp u_a)) ^ (-β) = Real.exp (-β * (u - u_a)) by
        rw [← rpow_log_ratio hh (hh.invExp_mem u) (hh.invExp_mem u_a),
          hh.log_apply_invExp, hh.log_apply_invExp],
      show (h (hh.invExp u_b) / h (hh.invExp u)) ^ (-β) = Real.exp (-β * (u_b - u)) by
        rw [← rpow_log_ratio hh (hh.invExp_mem u_b) (hh.invExp_mem u),
          hh.log_apply_invExp, hh.log_apply_invExp]] at hres
    simpa only [timeRescale_apply] using hres
  · intro hbound a b t s₀ hs₀ hIcc ht_mem v
    have hab : a ≤ b := ht_mem.1.trans ht_mem.2
    have ha : a ∈ openRay a₀ := hI (hIcc ⟨le_rfl, hab⟩)
    have hb : b ∈ openRay a₀ := hI (hIcc ⟨hab, le_rfl⟩)
    have ht : t ∈ openRay a₀ := hI (hIcc ht_mem)
    have hIcc' : Set.Icc (Real.log (h a)) (Real.log (h b)) ⊆ (fun x ↦ Real.log (h x)) '' I := by
      refine (Icc_invExp_subset_iff hh hI).mp ?_
      simpa only [hh.invExp_log ha, hh.invExp_log hb] using hIcc
    have hu : Real.log (h t) ∈ Set.Icc (Real.log (h a)) (Real.log (h b)) :=
      ⟨(hh.log_strictMonoOn.le_iff_le ha ht).mpr ht_mem.1,
       (hh.log_strictMonoOn.le_iff_le ht hb).mpr ht_mem.2⟩
    have hres := hbound (s₀ := Real.log (h s₀)) hIcc' hu v
    rw [rpow_log_ratio hh ht ha, rpow_log_ratio hh hb ht, timeRescale_apply, timeRescale_apply,
      timeRescale_apply, hh.invExp_log ha, hh.invExp_log hb, hh.invExp_log ht,
      hh.invExp_log hs₀] at hres
    exact hres

/-- For `I ⊆ openRay a₀`, `T` is `h`-expansive on `I` if and only if `timeRescale T hh` is
exponentially expansive on `(fun t ↦ Real.log (h t)) '' I`. -/
theorem isHExpansiveOn_timeRescale_iff {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) {I : Set ℝ} (hI : I ⊆ openRay a₀) :
    IsHExpansiveOn T a₀ h I ↔
      IsExpansiveOn (timeRescale T hh) ((fun t ↦ Real.log (h t)) '' I) := by
  simp only [isHExpansiveOn_iff, isExpansiveOn_iff, isHExpansiveWith_timeRescale_iff hh hI]

/-! ### Time reversal -/

/-- Time reversal of a two-parameter operator family, `timeReverse T u v := T (-u) (-v)`. -/
def timeReverse (T : ℝ → ℝ → E →L[ℝ] E) (u v : ℝ) : E →L[ℝ] E := T (-u) (-v)

/-- Definitional characterization of `timeReverse`. -/
theorem timeReverse_def (T : ℝ → ℝ → E →L[ℝ] E) (u v : ℝ) :
    timeReverse T u v = T (-u) (-v) := by rfl

@[simp, grind =]
theorem timeReverse_apply (T : ℝ → ℝ → E →L[ℝ] E) (u v : ℝ) (x : E) :
    timeReverse T u v x = T (-u) (-v) x := by rfl

@[simp]
theorem timeReverse_timeReverse (T : ℝ → ℝ → E →L[ℝ] E) : timeReverse (timeReverse T) = T := by
  funext u v; simp [timeReverse_def]

/-- Time reversal of a two-sided evolution family on `ℝ` is a two-sided evolution family on `ℝ`. -/
theorem IsTwoSidedEvolutionFamily.timeReverse {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) :
    IsTwoSidedEvolutionFamily ℝ ⊥ (PaperLib.Dynamics.timeReverse T) := by
  rw [isTwoSidedEvolutionFamily_iff, isEvolutionFamily_iff]
  refine ⟨⟨fun u _ ↦ hT.id_of_mem (by simp), fun _ _ _ _ _ _ ↦ hT.comp (by simp) (by simp)
    (by simp), ?_⟩, fun _ _ _ _ _ _ ↦ hT.comp (by simp) (by simp) (by simp)⟩
  intro v _ x
  have hcont : Continuous (fun t ↦ T t (-v) x) := by
    rw [← continuousOn_univ, ← openRay_bot]
    exact hT.continuousOn_apply (by simp) x
  exact (hcont.comp continuous_neg).continuousOn

/-- `timeReverse T` is a two-sided evolution family on `ℝ` iff `T` is. -/
theorem isTwoSidedEvolutionFamily_timeReverse_iff {T : ℝ → ℝ → E →L[ℝ] E} :
    IsTwoSidedEvolutionFamily ℝ ⊥ (timeReverse T) ↔ IsTwoSidedEvolutionFamily ℝ ⊥ T :=
  ⟨fun h ↦ by simpa using h.timeReverse, fun h ↦ h.timeReverse⟩

/-- Exponential bounded growth of `timeReverse T` on `[0, ∞)` is equivalent to exponential bounded
decay of `T` on `(-∞, 0]`. -/
theorem hasExpBoundedGrowthOn_timeReverse_Ici_iff {T : ℝ → ℝ → E →L[ℝ] E} :
    HasExpBoundedGrowthOn (timeReverse T) (Set.Ici 0) ↔
      HasExpBoundedDecayOn T (Set.Iic 0) := by
  rw [hasExpBoundedGrowthOn_iff, hasExpBoundedDecayOn_iff]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦
    exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hbound t s ht hs hts
    have hres := hbound (neg_nonneg.mpr ht) (neg_nonneg.mpr hs) (neg_le_neg hts)
    rwa [timeReverse_def, neg_neg, neg_neg, show -t - -s = s - t by ring] at hres
  · intro hbound u v hu hv hvu
    have hres := hbound (neg_nonpos.mpr hu) (neg_nonpos.mpr hv) (neg_le_neg hvu)
    simpa only [timeReverse_def, show -v - -u = u - v by ring] using hres

/-- Uniform noncriticality of `timeReverse T` on `[0, ∞)` with `(τ, θ)` is equivalent to uniform
noncriticality of `T` on `(-∞, 0]` with `(τ, θ)`. -/
theorem isUniformlyNoncriticalWith_timeReverse_Ici_iff {T : ℝ → ℝ → E →L[ℝ] E} {τ θ : ℝ} :
    IsUniformlyNoncriticalWith (timeReverse T) (Set.Ici 0) τ θ ↔
      IsUniformlyNoncriticalWith T (Set.Iic 0) τ θ := by
  rw [isUniformlyNoncriticalWith_iff, isUniformlyNoncriticalWith_iff]
  refine and_congr_right fun hτ ↦ and_congr_right fun _ ↦ ?_
  have himg_eq : ∀ (a b : ℝ) (v : E),
      (fun u ↦ ‖timeReverse T u b v‖) '' Set.Icc (a - τ) (a + τ) =
        (fun w ↦ ‖T w (-b) v‖) '' Set.Icc (-a - τ) (-a + τ) := by
    intro a b v; ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, ?_⟩
      simp only [timeReverse_apply, neg_neg]
  constructor
  · intro hbound t s₀ hIcc v
    have hIcc' : Set.Icc (-t - τ) (-t + τ) ⊆ Set.Ici 0 := fun u hu ↦
      Set.mem_Ici.mpr (by linarith [hu.1, Set.mem_Iic.mp (hIcc ⟨by linarith, le_rfl⟩)])
    have hres := hbound (t := -t) (s₀ := -s₀) hIcc' v
    rw [himg_eq (-t) (-s₀) v, timeReverse_apply, neg_neg, neg_neg] at hres
    simpa only [neg_neg] using hres
  · intro hbound t s₀ hIcc v
    have hIcc' : Set.Icc (-t - τ) (-t + τ) ⊆ Set.Iic 0 := fun u hu ↦
      Set.mem_Iic.mpr (by linarith [hu.2, Set.mem_Ici.mp (hIcc ⟨le_rfl, by linarith⟩)])
    have hres := hbound (t := -t) (s₀ := -s₀) hIcc' v
    rw [← himg_eq t s₀ v, ← timeReverse_apply] at hres
    exact hres

/-- Uniform noncriticality of `timeReverse T` on `[0, ∞)` is equivalent to uniform noncriticality
of `T` on `(-∞, 0]`. -/
theorem isUniformlyNoncriticalOn_timeReverse_Ici_iff {T : ℝ → ℝ → E →L[ℝ] E} :
    IsUniformlyNoncriticalOn (timeReverse T) (Set.Ici 0) ↔
      IsUniformlyNoncriticalOn T (Set.Iic 0) := by
  simp only [isUniformlyNoncriticalOn_iff, isUniformlyNoncriticalWith_timeReverse_Ici_iff]

/-- For a two-sided evolution family `T` on `ℝ`, `timeReverse T` admits an exponential dichotomy
on `[0, ∞)` with `(P, D, lam)` iff `T` admits an exponential dichotomy on `(-∞, 0]` with
`(fun t ↦ 1 - P (-t), D, lam)`. -/
theorem hasExpDichotomyWith_timeReverse_Ici_iff {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) {P : ℝ → E →L[ℝ] E} {D lam : ℝ} :
    HasExpDichotomyWith (timeReverse T) (Set.Ici 0) P D lam ↔
      HasExpDichotomyWith T (Set.Iic 0) (fun t ↦ 1 - P (-t)) D lam := by
  rw [hT.timeReverse.hasExpDichotomyWith_iff (by simp : Set.Ici (0 : ℝ) ⊆ openRay ⊥),
    hT.hasExpDichotomyWith_iff (by simp : Set.Iic (0 : ℝ) ⊆ openRay ⊥)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hP, hcomm, hstab, hunstab⟩
    refine ⟨fun _ ht ↦ (hP (neg_nonneg.mpr ht)).one_sub, ?_, ?_, ?_⟩
    · intro t s ht hs hst
      have hc := hcomm (neg_nonneg.mpr hs) (neg_nonneg.mpr ht) (neg_le_neg hst)
      rw [timeReverse_def, neg_neg, neg_neg] at hc
      exact one_sub_comm_iff.mpr (comm_inv_of_comm hT (by simp) (by simp) hc)
    · intro t s ht hs hst
      simpa only [timeReverse_def, neg_neg, show -s - -t = t - s by ring] using
        hunstab (neg_nonneg.mpr ht) (neg_nonneg.mpr hs) (neg_le_neg hst)
    · intro t s ht hs hts
      simpa only [timeReverse_def, neg_neg, sub_sub_cancel, show -t - -s = s - t by ring] using
        hstab (neg_nonneg.mpr ht) (neg_nonneg.mpr hs) (neg_le_neg hts)
  · rintro ⟨hQ, hcomm, hstab, hunstab⟩
    refine ⟨fun _ hu ↦ by
        simpa only [neg_neg, sub_sub_cancel] using (hQ (neg_nonpos.mpr hu)).one_sub, ?_, ?_, ?_⟩
    · intro u v hu hv hvu
      have hc :=
        one_sub_comm_iff.mp (hcomm (neg_nonpos.mpr hv) (neg_nonpos.mpr hu) (neg_le_neg hvu))
      rw [neg_neg, neg_neg] at hc
      rw [timeReverse_def]
      exact comm_inv_of_comm hT (by simp) (by simp) hc
    · intro u v hu hv hvu
      simpa only [timeReverse_def, neg_neg, sub_sub_cancel, show -v - -u = u - v by ring] using
        hunstab (neg_nonpos.mpr hu) (neg_nonpos.mpr hv) (neg_le_neg hvu)
    · intro u v hu hv huv
      simpa only [timeReverse_def, neg_neg, show -u - -v = v - u by ring] using
        hstab (neg_nonpos.mpr hu) (neg_nonpos.mpr hv) (neg_le_neg huv)

/-- For a two-sided evolution family `T` on `ℝ`, `timeReverse T` admits an exponential dichotomy
on `[0, ∞)` if and only if `T` admits an exponential dichotomy on `(-∞, 0]`. -/
theorem hasExpDichotomy_timeReverse_Ici_iff {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) :
    HasExpDichotomy (timeReverse T) (Set.Ici 0) ↔ HasExpDichotomy T (Set.Iic 0) := by
  rw [hasExpDichotomy_def, hasHDichotomy_iff, hasExpDichotomy_def, hasHDichotomy_iff]
  simp only [← hasExpDichotomyWith_def]
  constructor
  · rintro ⟨P, D, lam, hP⟩
    exact ⟨fun t ↦ 1 - P (-t), D, lam, (hasExpDichotomyWith_timeReverse_Ici_iff hT).mp hP⟩
  · rintro ⟨Q, D, lam, hQ⟩
    refine ⟨fun u ↦ 1 - Q (-u), D, lam, (hasExpDichotomyWith_timeReverse_Ici_iff hT).mpr ?_⟩
    simpa only [neg_neg, sub_sub_cancel] using hQ

end TimeRescaleAndReverse

/-! ### 3. Palmer's theorem on `[0, ∞)` and half-line $h$-dichotomies -/

section PalmerHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma palmer_stable_contraction {T : ℝ → ℝ → E →L[ℝ] E}
    (hbg : HasExpBoundedGrowthOn T (Set.Ici 0))
    {τ θ : ℝ} (hnc : IsUniformlyNoncriticalWith T (Set.Ici 0) τ θ) :
    ∃ C₁ > (0 : ℝ), ∃ α₁ > (0 : ℝ),
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ v ∈ boundedOrbitSubspace T s,
        ‖T t s v‖ ≤ C₁ * Real.exp (-α₁ * (t - s)) * ‖v‖ := by
  rcases hasExpBoundedGrowthOn_iff.mp hbg with ⟨K_bg, hK_bg, μ_bg, hμ_bg, hbg_bound⟩
  rcases isUniformlyNoncriticalWith_iff.mp hnc with ⟨hτ, ⟨hθ0, hθ1⟩, hnc_bound⟩
  let α₁ : ℝ := -Real.log θ / τ
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hα₁ : 0 < α₁ := div_pos (neg_pos.mpr hlogθ) hτ
  let C₁ : ℝ := θ⁻¹ * K_bg * Real.exp (μ_bg * τ)
  refine ⟨C₁, by positivity, α₁, hα₁, fun s t hs hst v hv ↦ ?_⟩
  rcases mem_boundedOrbitSubspace_iff.mp hv with ⟨B, hB⟩
  let S : ℝ → Set ℝ := fun r ↦ (fun u ↦ ‖T u s v‖) '' Set.Ici r
  let M : ℝ → ℝ := fun r ↦ sSup (S r)
  have hbdd : ∀ r ≥ s, BddAbove (S r) := fun r hrs ↦
    ⟨B, by rintro _ ⟨u, hu, rfl⟩; exact hB (hrs.trans hu)⟩
  have hM_nn : ∀ r ≥ s, 0 ≤ M r := fun r hrs ↦
    (norm_nonneg _).trans (le_csSup (hbdd r hrs) ⟨r, Set.mem_Ici.mpr le_rfl, rfl⟩)
  have hM_step : ∀ r ≥ s, M (r + τ) ≤ θ * M r := by
    intro r hrs
    refine csSup_le ⟨‖T (r + τ) s v‖, r + τ, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.mem_Ici] at hu
    have hIcc : Set.Icc (u - τ) (u + τ) ⊆ Set.Ici 0 := fun w hw ↦
      Set.mem_Ici.mpr (by linarith [hs, hrs, hu, hw.1])
    have hsub : (fun w ↦ ‖T w s v‖) '' Set.Icc (u - τ) (u + τ) ⊆ S r := by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨w, Set.mem_Ici.mpr (by linarith [hu, hw.1]), rfl⟩
    have hne : ((fun w ↦ ‖T w s v‖) '' Set.Icc (u - τ) (u + τ)).Nonempty :=
      ⟨‖T u s v‖, u, ⟨by linarith, by linarith⟩, rfl⟩
    exact (hnc_bound hIcc v).trans
      (mul_le_mul_of_nonneg_left (csSup_le_csSup (hbdd r hrs) hne hsub) hθ0.le)
  have hMs_le : M s ≤ K_bg * Real.exp (μ_bg * τ) * ‖v‖ := by
    let A := K_bg * Real.exp (μ_bg * τ) * ‖v‖
    have hmax : M s ≤ max A (θ * M s) := by
      refine csSup_le ⟨‖T s s v‖, s, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [Set.mem_Ici] at hu
      rcases le_or_gt u (s + τ) with hle | hgt
      · have hexp_le : Real.exp (μ_bg * (u - s)) ≤ Real.exp (μ_bg * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hμ_bg.le)
        exact (((T u s).le_opNorm v).trans <|
          mul_le_mul_of_nonneg_right
            ((hbg_bound (hs.trans hu) hs hu).trans (mul_le_mul_of_nonneg_left hexp_le hK_bg.le))
            (norm_nonneg v)).trans (le_max_left _ _)
      · exact ((le_csSup (hbdd (s + τ) (by linarith)) ⟨u, hgt.le, rfl⟩).trans
          (hM_step s le_rfl)).trans (le_max_right _ _)
    rcases le_max_iff.mp hmax with h1 | h2
    · exact h1
    · exact (by nlinarith [hM_nn s le_rfl] : M s ≤ 0).trans (by positivity)
  have hM_ind : ∀ k : ℕ, M (s + (k : ℝ) * τ) ≤ θ ^ k * M s := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hrs : s ≤ s + (k : ℝ) * τ := le_add_of_nonneg_right (by positivity)
      rw [show s + ((k + 1 : ℕ) : ℝ) * τ = s + (k : ℝ) * τ + τ by push_cast; ring,
        pow_succ', mul_assoc]
      exact (hM_step _ hrs).trans (mul_le_mul_of_nonneg_left ih hθ0.le)
  let k : ℕ := Nat.floor ((t - s) / τ)
  have hk_le : (k : ℝ) * τ ≤ t - s :=
    (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hst) hτ.le))
  have hlt_k1 : t - s < ((k : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
  have hnorm_le : ‖T t s v‖ ≤ θ ^ k * M s :=
    (le_csSup (hbdd _ (le_add_of_nonneg_right (by positivity)))
      ⟨t, Set.mem_Ici.mpr (by linarith), rfl⟩).trans (hM_ind k)
  have hpow_le : θ ^ k ≤ θ⁻¹ * Real.exp (-α₁ * (t - s)) := by
    rw [show θ ^ k = Real.exp ((k : ℝ) * Real.log θ) by
      rw [mul_comm, Real.exp_mul, Real.exp_log hθ0, Real.rpow_natCast],
      show θ⁻¹ = Real.exp (-Real.log θ) by rw [Real.exp_neg, Real.exp_log hθ0], ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h3 : (t - s) / τ - 1 < (k : ℝ) := by linarith [(div_lt_iff₀ hτ).mpr hlt_k1]
    have h4 := mul_le_mul_of_nonpos_right h3.le hlogθ.le
    dsimp only [α₁]
    linarith [show ((t - s) / τ - 1) * Real.log θ =
      -Real.log θ + -(-Real.log θ / τ) * (t - s) by ring]
  calc
    ‖T t s v‖ ≤ θ ^ k * M s := hnorm_le
    _ ≤ (θ⁻¹ * Real.exp (-α₁ * (t - s))) * (K_bg * Real.exp (μ_bg * τ) * ‖v‖) :=
        mul_le_mul hpow_le hMs_le (hM_nn s le_rfl) (by positivity)
    _ = C₁ * Real.exp (-α₁ * (t - s)) * ‖v‖ := by dsimp only [C₁]; ring

private noncomputable def blockSup (T : ℝ → ℝ → E →L[ℝ] E) (τ : ℝ) (w : E) (k : ℕ) : ℝ :=
  sSup ((fun u ↦ ‖T u 0 w‖) '' Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ))

private lemma le_blockSup {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    {τ u : ℝ} (w : E) {k : ℕ} (hu : u ∈ Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    ‖T u 0 w‖ ≤ blockSup T τ w k :=
  le_csSup (hT.bddAbove_norm_Icc (by simp) (by simp) w) ⟨u, hu, rfl⟩

private lemma blockSup_nonneg {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    {τ : ℝ} (hτ : 0 < τ) (w : E) (k : ℕ) : 0 ≤ blockSup T τ w k :=
  (norm_nonneg _).trans (le_blockSup hT w ⟨le_rfl, by push_cast; linarith⟩)

private lemma blockSup_smul {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    {τ : ℝ} (hτ : 0 < τ) {c : ℝ} (hc : 0 ≤ c) (w : E) (k : ℕ) :
    blockSup T τ (c • w) k = c * blockSup T τ w k := by
  have hne : Set.Nonempty (Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :=
    ⟨(k : ℝ) * τ, le_rfl, by push_cast; linarith⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul, blockSup]
    refine le_antisymm (csSup_le (hne.image _) ?_)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)
    rintro _ ⟨u, _, rfl⟩; simp
  · apply le_antisymm
    · refine csSup_le (hne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_
      dsimp only
      rw [map_smul, norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (le_blockSup hT w hu) hc
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (hne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ (le_div_iff₀' hc_pos).mpr ?_
      simpa only [map_smul, norm_smul, Real.norm_of_nonneg hc] using le_blockSup hT (c • w) hu

private lemma continuous_blockSup {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) (hbg : HasExpBoundedGrowthOn T (Set.Ici 0))
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    Continuous (fun w : E ↦ blockSup T τ w k) := by
  rcases hasExpBoundedGrowthOn_iff.mp hbg with ⟨K_bg, hK_bg, μ_bg, hμ_bg, hbg_bound⟩
  let L_k : ℝ := K_bg * Real.exp (μ_bg * (((k + 1 : ℕ) : ℝ) * τ))
  have hL_nn : 0 ≤ L_k := by positivity
  have hne : Set.Nonempty (Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :=
    ⟨(k : ℝ) * τ, le_rfl, by push_cast; linarith⟩
  have hdiff : ∀ w₁ w₂ : E, blockSup T τ w₁ k - blockSup T τ w₂ k ≤ L_k * ‖w₁ - w₂‖ := by
    intro w₁ w₂; rw [sub_le_iff_le_add]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : (0 : ℝ) ≤ u := (by positivity : (0 : ℝ) ≤ (k : ℝ) * τ).trans hu.1
    have hop : ‖T u 0‖ ≤ L_k := by
      refine (hbg_bound hu0 le_rfl hu0).trans (mul_le_mul_of_nonneg_left ?_ hK_bg.le)
      rw [sub_zero]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hμ_bg.le)
    calc
      ‖T u 0 w₁‖ = ‖T u 0 (w₁ - w₂) + T u 0 w₂‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖T u 0 (w₁ - w₂)‖ + ‖T u 0 w₂‖ := norm_add_le _ _
      _ ≤ L_k * ‖w₁ - w₂‖ + blockSup T τ w₂ k :=
          add_le_add (((T u 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))
            (le_blockSup hT w₂ hu)
  refine (LipschitzWith.of_dist_le_mul (K := L_k.toNNReal) fun w₁ w₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal L_k hL_nn, Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨hdiff w₁ w₂, by simpa only [norm_sub_rev] using hdiff w₂ w₁⟩

private lemma blockSup_three_term {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    {τ θ : ℝ} (hnc : IsUniformlyNoncriticalWith T (Set.Ici 0) τ θ)
    (w : E) {k : ℕ} (hk : 1 ≤ k) :
    blockSup T τ w k ≤ θ * max (blockSup T τ w (k - 1)) (blockSup T τ w (k + 1)) := by
  rcases isUniformlyNoncriticalWith_iff.mp hnc with ⟨hτ, ⟨hθ0, hθ1⟩, hnc_bound⟩
  let B := max (blockSup T τ w (k - 1)) (blockSup T τ w (k + 1))
  have hB_nn : 0 ≤ B := (blockSup_nonneg hT hτ w (k - 1)).trans (le_max_left _ _)
  have hne : Set.Nonempty (Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :=
    ⟨(k : ℝ) * τ, le_rfl, by push_cast; linarith⟩
  have hself : blockSup T τ w k ≤ θ * max (blockSup T τ w k) B := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hIcc : Set.Icc (u - τ) (u + τ) ⊆ Set.Ici 0 := fun r hr ↦
      Set.mem_Ici.mpr (by nlinarith [hu.1, hr.1])
    have hwin : sSup ((fun r ↦ ‖T r 0 w‖) '' Set.Icc (u - τ) (u + τ)) ≤
        max (blockSup T τ w k) B := by
      refine csSup_le ⟨‖T u 0 w‖, u, ⟨by linarith, by linarith⟩, rfl⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      rcases lt_or_ge r ((k : ℝ) * τ) with hlt | hge
      · have hr_mem : r ∈ Set.Icc (((k - 1 : ℕ) : ℝ) * τ) (((k - 1 + 1 : ℕ) : ℝ) * τ) := by
          rw [Nat.sub_add_cancel hk, Nat.cast_sub hk]; push_cast
          exact ⟨by linarith [hu.1, hr.1], hlt.le⟩
        exact (le_blockSup hT w hr_mem).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rcases le_or_gt r (((k + 1 : ℕ) : ℝ) * τ) with hle | hgt
        · exact (le_blockSup hT w ⟨hge, hle⟩).trans (le_max_left _ _)
        · have hr_mem : r ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * τ) (((k + 1 + 1 : ℕ) : ℝ) * τ) := by
            refine ⟨hgt.le, ?_⟩; push_cast at hu ⊢; linarith [hu.2, hr.2]
          exact (le_blockSup hT w hr_mem).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (hnc_bound hIcc w).trans (mul_le_mul_of_nonneg_left hwin hθ0.le)
  rcases le_or_gt (blockSup T τ w k) B with hle | hgt
  · rwa [max_eq_right hle] at hself
  · rw [max_eq_left hgt.le] at hself
    exact absurd ((by nlinarith [blockSup_nonneg hT hτ w k] : blockSup T τ w k ≤ 0).trans hB_nn)
      (not_le_of_gt hgt)

private lemma blockSup_propagate {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    {τ θ : ℝ} (hnc : IsUniformlyNoncriticalWith T (Set.Ici 0) τ θ)
    (w : E) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hinc : blockSup T τ w (k₀ - 1) < blockSup T τ w k₀) :
    ∀ ⦃j m : ℕ⦄, k₀ ≤ j → j ≤ m → blockSup T τ w j ≤ θ ^ (m - j) * blockSup T τ w m := by
  rcases isUniformlyNoncriticalWith_iff.mp hnc with ⟨hτ, ⟨hθ0, hθ1⟩, _⟩
  have hstep : ∀ d : ℕ, 0 < blockSup T τ w (k₀ + d) ∧
      blockSup T τ w (k₀ + d) ≤ θ * blockSup T τ w (k₀ + d + 1) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]
      refine ⟨lt_of_le_of_lt (blockSup_nonneg hT hτ w (k₀ - 1)) hinc, ?_⟩
      have h3 := blockSup_three_term hT hnc w hk₀
      rcases le_total (blockSup T τ w (k₀ + 1)) (blockSup T τ w (k₀ - 1)) with hle | hge
      · rw [max_eq_left hle] at h3
        linarith [mul_le_of_le_one_left (blockSup_nonneg hT hτ w (k₀ - 1)) hθ1.le, hinc]
      · rwa [max_eq_right hge] at h3
    | succ d ih =>
      rcases ih with ⟨hpos_d, hle_d⟩
      have hpos_d1 : 0 < blockSup T τ w (k₀ + d + 1) := by
        by_contra hnp
        linarith [hle_d, mul_nonpos_of_nonneg_of_nonpos hθ0.le (le_of_not_gt hnp)]
      have hlt_d := lt_of_le_of_lt hle_d (mul_lt_of_lt_one_left hpos_d1 hθ1)
      refine ⟨hpos_d1, ?_⟩
      have h3 := blockSup_three_term hT hnc w (by omega : 1 ≤ k₀ + d + 1)
      simp only [Nat.add_sub_cancel] at h3
      rcases le_total (blockSup T τ w (k₀ + d + 1 + 1)) (blockSup T τ w (k₀ + d)) with hle | hge
      · rw [max_eq_left hle] at h3; linarith [mul_lt_of_lt_one_left hpos_d hθ1, hlt_d]
      · rw [max_eq_right hge] at h3; simpa only [Nat.add_assoc] using h3
  intro j m hkj hjm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjm
  clear hjm; rw [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : k₀ ≤ j + r)
    have h1 := (hstep d).2; rw [← hd] at h1
    calc
      blockSup T τ w j ≤ θ ^ r * blockSup T τ w (j + r) := ih
      _ ≤ θ ^ r * (θ * blockSup T τ w (j + r + 1)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hθ0.le r)
      _ = θ ^ (r + 1) * blockSup T τ w (j + (r + 1)) := by rw [pow_succ, mul_assoc, Nat.add_assoc]

private lemma palmer_unstable_tail {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    {K_bg μ_bg τ θ : ℝ} (hK_bg : 0 < K_bg) (hμ_bg : 0 < μ_bg)
    (hbg_bound : ∀ ⦃t s : ℝ⦄, t ∈ Set.Ici (0 : ℝ) → s ∈ Set.Ici (0 : ℝ) → s ≤ t →
      ‖T t s‖ ≤ K_bg * Real.exp (μ_bg * (t - s)))
    (hτ : 0 < τ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {W₀ : Submodule ℝ E} {K₀ : ℕ} (hK₀_pos : 1 ≤ K₀)
    (hprop_W : ∀ w ∈ W₀, ∀ ⦃j m : ℕ⦄, K₀ ≤ j → j ≤ m →
      blockSup T τ w j ≤ θ ^ (m - j) * blockSup T τ w m)
    {s t : ℝ} (hs : (K₀ : ℝ) * τ ≤ s) (hst : s ≤ t) {w : E} (hw : w ∈ W₀) :
    ‖T s 0 w‖ ≤ (K_bg * Real.exp (2 * μ_bg * τ)) * Real.exp (-(-Real.log θ / τ) * (t - s)) *
      ‖T t 0 w‖ := by
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hs0 : 0 ≤ s := (mul_pos (Nat.cast_pos.mpr hK₀_pos) hτ).le.trans hs
  have ht0 : 0 ≤ t := hs0.trans hst
  let j : ℕ := Nat.floor (s / τ)
  let m : ℕ := Nat.floor (t / τ)
  have hKj : K₀ ≤ j := (Nat.le_floor_iff (div_nonneg hs0 hτ.le)).mpr ((le_div_iff₀ hτ).mpr hs)
  have hs_mem : s ∈ Set.Icc ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) := by
    refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hs0 hτ.le)), ?_⟩
    push_cast; exact ((div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)).le
  have ht_lo : (m : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht0 hτ.le))
  have ht_hi : t < ((m : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
  have hjm : j ≤ m := Nat.floor_mono (div_le_div_of_nonneg_right hst hτ.le)
  have hNm1_le : blockSup T τ w (m + 1) ≤ (K_bg * Real.exp (2 * μ_bg * τ)) * ‖T t 0 w‖ := by
    have hne_m1 : Set.Nonempty (Set.Icc (((m + 1 : ℕ) : ℝ) * τ) (((m + 1 + 1 : ℕ) : ℝ) * τ)) :=
      ⟨((m + 1 : ℕ) : ℝ) * τ, le_rfl, by push_cast; linarith⟩
    refine csSup_le (hne_m1.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have htu : t ≤ u := ht_hi.le.trans (by push_cast at hu; exact hu.1)
    have hut_diff : u - t ≤ 2 * τ := by push_cast at hu; linarith [ht_lo, hu.2]
    have hop : ‖T u t‖ ≤ K_bg * Real.exp (2 * μ_bg * τ) :=
      (hbg_bound (ht0.trans htu) ht0 htu).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK_bg.le
    dsimp only; rw [hT.comp_apply (s := t) (by simp) (by simp) (by simp) w]
    exact ((T u t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have hpow_le : θ ^ (m + 1 - j) ≤ Real.exp (-(-Real.log θ / τ) * (t - s)) := by
    rw [show θ ^ (m + 1 - j) = Real.exp (((m + 1 - j : ℕ) : ℝ) * Real.log θ) by
      rw [mul_comm, Real.exp_mul, Real.exp_log hθ0, Real.rpow_natCast]]
    refine Real.exp_le_exp.mpr ?_
    have hdiff_lt : (t - s) / τ < ((m + 1 - j : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hτ, Nat.cast_sub (by omega : j ≤ m + 1)]
      push_cast; linarith [hs_mem.1, ht_hi]
    linarith [mul_le_mul_of_nonpos_right hdiff_lt.le hlogθ.le,
      show (t - s) / τ * Real.log θ = -(-Real.log θ / τ) * (t - s) by ring]
  calc
    ‖T s 0 w‖ ≤ blockSup T τ w j := le_blockSup hT w hs_mem
    _ ≤ θ ^ (m + 1 - j) * blockSup T τ w (m + 1) := hprop_W w hw hKj (by omega)
    _ ≤ Real.exp (-(-Real.log θ / τ) * (t - s)) *
          ((K_bg * Real.exp (2 * μ_bg * τ)) * ‖T t 0 w‖) :=
        mul_le_mul hpow_le hNm1_le (blockSup_nonneg hT hτ w (m + 1)) (Real.exp_nonneg _)
    _ = (K_bg * Real.exp (2 * μ_bg * τ)) * Real.exp (-(-Real.log θ / τ) * (t - s)) *
          ‖T t 0 w‖ := by ring

private lemma palmer_proj_uniform_bound {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) (hbg : HasExpBoundedGrowthOn T (Set.Ici 0))
    {P : ℝ → E →L[ℝ] E} (hcomm : ∀ s t : ℝ, (P t).comp (T t s) = (T t s).comp (P s))
    {C₁ α₁ C₂ α₂ : ℝ} (hC₁ : 0 < C₁) (hα₁ : 0 < α₁) (hC₂ : 0 < C₂) (hα₂ : 0 < α₂)
    (hfwd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ v : E,
      ‖T t s (P s v)‖ ≤ C₁ * Real.exp (-α₁ * (t - s)) * ‖P s v‖)
    (hbwd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ v : E,
      ‖T s t ((1 - P t) v)‖ ≤ C₂ * Real.exp (-α₂ * (t - s)) * ‖(1 - P t) v‖) :
    ∃ C₃ > (0 : ℝ), ∀ ⦃s : ℝ⦄, 0 ≤ s → ‖P s‖ ≤ C₃ ∧ ‖1 - P s‖ ≤ C₃ := by
  rcases hasExpBoundedGrowthOn_iff.mp hbg with ⟨K_bg, hK_bg, μ_bg, _, hbg_bound⟩
  let L : ℝ := max 1 (Real.log (C₂ * (C₁ + 1)) / α₂)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlarge : C₁ * Real.exp (-α₁ * L) + 1 ≤ C₂⁻¹ * Real.exp (α₂ * L) := by
    have hexp_le1 : Real.exp (-α₁ * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hlog : Real.log (C₂ * (C₁ + 1)) ≤ α₂ * L := by
      have h2 := mul_le_mul_of_nonneg_left (le_max_right 1 (Real.log (C₂ * (C₁ + 1)) / α₂)) hα₂.le
      rwa [mul_div_cancel₀ _ hα₂.ne'] at h2
    have hexp_ge : C₂ * (C₁ + 1) ≤ Real.exp (α₂ * L) := by
      rw [← Real.exp_log (by positivity : 0 < C₂ * (C₁ + 1))]; exact Real.exp_le_exp.mpr hlog
    have hdiv : C₁ + 1 ≤ C₂⁻¹ * Real.exp (α₂ * L) := by
      rwa [← inv_mul_le_iff₀ (inv_pos.mpr hC₂), inv_inv]
    nlinarith
  let K_L : ℝ := K_bg * Real.exp (μ_bg * L) + C₁ * Real.exp (-α₁ * L)
  let C₃ : ℝ := 1 + K_L
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨C₃, hC₃, fun s hs ↦ ?_⟩
  have hvec : ∀ v : E, ‖(1 - P s) v‖ ≤ K_L * ‖v‖ := by
    intro v
    let t := s + L
    have hst : s ≤ t := by linarith
    have hts : t - s = L := by ring
    have hQt_eq : (1 - P t) (T t s v) = T t s ((1 - P s) v) :=
      congrArg (fun f : E →L[ℝ] E ↦ f v) (one_sub_comm_iff.mpr (hcomm s t))
    have hb := hbwd hs hst (T t s v)
    rw [hQt_eq, hT.comp_inv_apply (by simp) (by simp), hts] at hb
    have hlo : C₂⁻¹ * Real.exp (α₂ * L) * ‖(1 - P s) v‖ ≤ ‖T t s ((1 - P s) v)‖ := by
      have h1 : (C₂ * Real.exp (-α₂ * L))⁻¹ * ‖(1 - P s) v‖ ≤ ‖T t s ((1 - P s) v)‖ := by
        rwa [inv_mul_le_iff₀ (by positivity)]
      have hcoef : (C₂ * Real.exp (-α₂ * L))⁻¹ = C₂⁻¹ * Real.exp (α₂ * L) := by
        rw [mul_inv_rev, ← Real.exp_neg, show -(-α₂ * L) = α₂ * L by ring, mul_comm]
      rwa [hcoef] at h1
    have hTts_v : ‖T t s v‖ ≤ K_bg * Real.exp (μ_bg * L) * ‖v‖ := by
      have hop := hbg_bound (hs.trans hst) hs hst; rw [hts] at hop
      exact ((T t s).le_opNorm v).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
    have hP_le : ‖P s v‖ ≤ ‖v‖ + ‖(1 - P s) v‖ := by
      calc ‖P s v‖ = ‖v - (1 - P s) v‖ := by congr 1; simp
        _ ≤ ‖v‖ + ‖(1 - P s) v‖ := norm_sub_le _ _
    have hTts_P : ‖T t s (P s v)‖ ≤ C₁ * Real.exp (-α₁ * L) * (‖v‖ + ‖(1 - P s) v‖) := by
      have hf := hfwd hs hst v; rw [hts] at hf
      exact hf.trans (mul_le_mul_of_nonneg_left hP_le (by positivity))
    have hhi : ‖T t s ((1 - P s) v)‖ ≤ K_L * ‖v‖ + C₁ * Real.exp (-α₁ * L) * ‖(1 - P s) v‖ := by
      calc
        ‖T t s ((1 - P s) v)‖ = ‖T t s v - T t s (P s v)‖ := by simp [map_sub]
        _ ≤ ‖T t s v‖ + ‖T t s (P s v)‖ := norm_sub_le _ _
        _ ≤ K_bg * Real.exp (μ_bg * L) * ‖v‖ +
            C₁ * Real.exp (-α₁ * L) * (‖v‖ + ‖(1 - P s) v‖) := add_le_add hTts_v hTts_P
        _ = K_L * ‖v‖ + C₁ * Real.exp (-α₁ * L) * ‖(1 - P s) v‖ := by dsimp only [K_L]; ring
    nlinarith [norm_nonneg ((1 - P s) v), hlo, hhi, hlarge]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hC₃.le fun v ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ hC₃.le fun v ↦
      (hvec v).trans (by dsimp only [C₃]; nlinarith [norm_nonneg v])⟩
  calc
    ‖P s v‖ = ‖v - (1 - P s) v‖ := by congr 1; simp
    _ ≤ ‖v‖ + ‖(1 - P s) v‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + K_L * ‖v‖ := add_le_add le_rfl (hvec v)
    _ = C₃ * ‖v‖ := by dsimp only [C₃]; ring

end PalmerHelpers

section FiniteDimensionalPalmer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma palmer_unstable_block_growth {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) (hbg : HasExpBoundedGrowthOn T (Set.Ici 0))
    {τ θ : ℝ} (hnc : IsUniformlyNoncriticalWith T (Set.Ici 0) τ θ)
    {W₀ : Submodule ℝ E} (hcompl : IsCompl (boundedOrbitSubspace T 0) W₀) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ w ∈ W₀, ∀ ⦃j m : ℕ⦄, K₀ ≤ j → j ≤ m →
      blockSup T τ w j ≤ θ ^ (m - j) * blockSup T τ w m := by
  rcases isUniformlyNoncriticalWith_iff.mp hnc with ⟨hτ, ⟨hθ0, _⟩, _⟩
  let S_W : Set W₀ := Metric.sphere (0 : W₀) 1
  have hcover : S_W ⊆ ⋃ k : {k : ℕ // 1 ≤ k},
      {u : W₀ | blockSup T τ u.1 0 < blockSup T τ u.1 k.1} := by
    intro u hu
    have hu_norm : ‖(u : E)‖ = 1 := by simpa [S_W] using hu
    have hu_ne : (u : E) ≠ 0 := by intro h0; simp [h0] at hu_norm
    have hu_not_V : (u : E) ∉ boundedOrbitSubspace T 0 := fun hv ↦ hu_ne <| by
      have hbot : (u : E) ∈ boundedOrbitSubspace T 0 ⊓ W₀ := ⟨hv, u.2⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    rw [mem_boundedOrbitSubspace_iff] at hu_not_V; push Not at hu_not_V
    rcases hu_not_V (blockSup T τ u.1 0) with ⟨t, ht0, hgt⟩
    let k : ℕ := Nat.floor (t / τ)
    have ht_mem : t ∈ Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
      refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht0 hτ.le)), ?_⟩
      push_cast; exact ((div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)).le
    have hlt_k : blockSup T τ u.1 0 < blockSup T τ u.1 k := hgt.trans_le (le_blockSup hT u.1 ht_mem)
    have hk1 : 1 ≤ k := by by_contra hk0; exact lt_irrefl _ ((by omega : k = 0) ▸ hlt_k)
    exact Set.mem_iUnion.mpr ⟨⟨k, hk1⟩, hlt_k⟩
  have hopen : ∀ k : {k : ℕ // 1 ≤ k},
      IsOpen {u : W₀ | blockSup T τ u.1 0 < blockSup T τ u.1 k.1} := fun k ↦
    isOpen_lt ((continuous_blockSup hT hbg hτ 0).comp continuous_subtype_val)
      ((continuous_blockSup hT hbg hτ k.1).comp continuous_subtype_val)
  rcases (isCompact_sphere (0 : W₀) 1).elim_finite_subcover _ hopen hcover with ⟨fin, hfin⟩
  refine ⟨fin.sup Subtype.val + 1, Nat.succ_le_succ (Nat.zero_le _), fun w hw j m hKj hjm ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    rw [show blockSup T τ (0 : E) j = 0 by simpa using blockSup_smul hT hτ le_rfl (0 : E) j]
    exact mul_nonneg (pow_nonneg hθ0.le _) (blockSup_nonneg hT hτ 0 m)
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : W₀ := ⟨‖w‖⁻¹ • w, W₀.smul_mem ‖w‖⁻¹ hw⟩
    have hu_mem : u ∈ S_W := by simp [S_W, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    rcases Set.mem_iUnion₂.mp (hfin hu_mem) with ⟨i, hi_mem, hlt_i⟩
    have hi_le : i.1 ≤ fin.sup Subtype.val + 1 :=
      Nat.le_succ_of_le (Finset.le_sup (f := Subtype.val) hi_mem)
    have hexists_inc : ∃ k₁ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ i.1 ∧
        blockSup T τ u.1 (k₁ - 1) < blockSup T τ u.1 k₁ := by
      by_contra hno; push Not at hno
      have hmon : ∀ r ≤ i.1, blockSup T τ u.1 r ≤ blockSup T τ u.1 0 := by
        intro r hr; induction r with
        | zero => exact le_rfl
        | succ r ih => exact (hno (r + 1) (by omega) hr).trans (ih (by omega))
      exact lt_irrefl _ (hlt_i.trans_le (hmon i.1 le_rfl))
    rcases hexists_inc with ⟨k₁, hk₁, hk₁_le, hinc⟩
    have hu_bound := blockSup_propagate hT hnc u.1 hk₁ hinc (hk₁_le.trans (hi_le.trans hKj)) hjm
    have hw_eq : w = ‖w‖ • u.1 := by simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    rw [hw_eq, blockSup_smul hT hτ hnorm_pos.le, blockSup_smul hT hτ hnorm_pos.le, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu_bound hnorm_pos.le

private lemma palmer_unstable_contraction {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T) (hbg : HasExpBoundedGrowthOn T (Set.Ici 0))
    {τ θ : ℝ} (hnc : IsUniformlyNoncriticalWith T (Set.Ici 0) τ θ)
    {W₀ : Submodule ℝ E} (hcompl : IsCompl (boundedOrbitSubspace T 0) W₀) :
    ∃ C₂ > (0 : ℝ), ∃ α₂ > (0 : ℝ),
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ w ∈ W₀,
        ‖T s 0 w‖ ≤ C₂ * Real.exp (-α₂ * (t - s)) * ‖T t 0 w‖ := by
  by_cases hW : Nontrivial W₀
  · rcases palmer_unstable_block_growth hT hbg hnc hcompl with ⟨K₀, hK₀_pos, hprop_W⟩
    rcases hasExpBoundedGrowthOn_iff.mp hbg with ⟨K_bg, hK_bg, μ_bg, hμ_bg, hbg_bound⟩
    rcases isUniformlyNoncriticalWith_iff.mp hnc with ⟨hτ, ⟨hθ0, hθ1⟩, _⟩
    let α₂ : ℝ := -Real.log θ / τ
    have hα₂ : 0 < α₂ := div_pos (neg_pos.mpr (Real.log_neg hθ0 hθ1)) hτ
    let C_tail : ℝ := K_bg * Real.exp (2 * μ_bg * τ)
    let T₀ : ℝ := (K₀ : ℝ) * τ
    have hT₀_pos : 0 < T₀ := mul_pos (Nat.cast_pos.mpr hK₀_pos) hτ
    let S_W : Set W₀ := Metric.sphere (0 : W₀) 1
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W₀)
    have hx₀_pos : 0 < ‖(x₀ : E)‖ := norm_pos_iff.mpr fun h0 ↦ hx₀ (Subtype.ext h0)
    let u₀ : W₀ := ‖(x₀ : E)‖⁻¹ • x₀
    have hu₀ : u₀ ∈ S_W := by simp [S_W, u₀, norm_smul, inv_mul_cancel₀ hx₀_pos.ne']
    have hcont_SW : ContinuousOn (fun u : W₀ ↦ ‖T T₀ 0 u.1‖) S_W :=
      (((T T₀ 0).continuous.comp continuous_subtype_val).norm).continuousOn
    rcases (isCompact_sphere (0 : W₀) 1).exists_isMinOn ⟨u₀, hu₀⟩ hcont_SW with
      ⟨u_min, hu_min, hmin⟩
    let c₁ : ℝ := ‖T T₀ 0 u_min.1‖
    have hc₁ : 0 < c₁ := (hT.norm_pos_or_eq_zero (by simp) (by simp) (u_min : E)).resolve_right
      fun h0 ↦ by
        have h1 : ‖(u_min : E)‖ = 1 := by simpa [S_W] using hu_min
        rw [h0, norm_zero] at h1
        norm_num at h1
    let M₀ : ℝ := K_bg * Real.exp (μ_bg * T₀)
    have hM₀_pos : 0 < M₀ := by positivity
    let c₀ : ℝ := c₁ / M₀
    have hc₀ : 0 < c₀ := div_pos hc₁ hM₀_pos
    let C_init : ℝ := M₀ / c₀ * Real.exp (α₂ * T₀)
    have hC_init : 0 < C_init := by positivity
    have hinit : ∀ ⦃s r : ℝ⦄, s ∈ Set.Icc 0 T₀ → r ∈ Set.Icc 0 T₀ → s ≤ r → ∀ w ∈ W₀,
        ‖T s 0 w‖ ≤ C_init * Real.exp (-α₂ * (r - s)) * ‖T r 0 w‖ := by
      intro s r hs_I hr_I _ w hw
      have hop_le : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b - a ≤ T₀ → ‖T b a‖ ≤ M₀ := fun a b ha hab hd ↦
        (hbg_bound (ha.trans hab) ha hab).trans <| mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hμ_bg.le)) hK_bg.le
      have hhi : ‖T s 0 w‖ ≤ M₀ * ‖w‖ := ((T s 0).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hop_le le_rfl hs_I.1 (by linarith [hs_I.2])) (norm_nonneg w))
      have hlo_T₀ : c₁ * ‖w‖ ≤ ‖T T₀ 0 w‖ := by
        by_cases hw0 : w = 0
        · simp [hw0]
        · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          let u : W₀ := ⟨‖w‖⁻¹ • w, W₀.smul_mem ‖w‖⁻¹ hw⟩
          have h1 : c₁ ≤ ‖T T₀ 0 u.1‖ := isMinOn_iff.mp hmin u (by
            simp [u, norm_smul, inv_mul_cancel₀ hn.ne'])
          conv_rhs => rw [show w = ‖w‖ • u.1 by simp [u, smul_smul, mul_inv_cancel₀ hn.ne'],
            map_smul, norm_smul, Real.norm_of_nonneg hn.le]
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hn.le
      have hlo : c₀ * ‖w‖ ≤ ‖T r 0 w‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀' hM₀_pos]
        rw [hT.comp_apply (s := r) (by simp) (by simp) (by simp) w] at hlo_T₀
        exact hlo_T₀.trans <| ((T T₀ r).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (hop_le hr_I.1 hr_I.2 (by linarith [hr_I.1])) (norm_nonneg _))
      have hdiv : ‖T s 0 w‖ ≤ (M₀ / c₀) * ‖T r 0 w‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
        calc ‖T s 0 w‖ * c₀ ≤ (M₀ * ‖w‖) * c₀ := mul_le_mul_of_nonneg_right hhi hc₀.le
          _ = M₀ * (c₀ * ‖w‖) := by ring
          _ ≤ M₀ * ‖T r 0 w‖ := mul_le_mul_of_nonneg_left hlo hM₀_pos.le
      have hexp_ge : 1 ≤ Real.exp (α₂ * T₀) * Real.exp (-α₂ * (r - s)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hα₂.le, hs_I.1, hr_I.2])
      calc
        ‖T s 0 w‖ ≤ (M₀ / c₀) * 1 * ‖T r 0 w‖ := by linarith
        _ ≤ (M₀ / c₀) * (Real.exp (α₂ * T₀) * Real.exp (-α₂ * (r - s))) * ‖T r 0 w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (norm_nonneg _)
        _ = C_init * Real.exp (-α₂ * (r - s)) * ‖T r 0 w‖ := by dsimp only [C_init]; ring
    let C₂ : ℝ := max C_tail (C_init * max 1 C_tail)
    refine ⟨C₂, lt_of_lt_of_le (by positivity : 0 < C_tail) (le_max_left _ _),
      α₂, hα₂, fun s t hs hst w hw ↦ ?_⟩
    rcases le_or_gt T₀ s with hs_ge | hs_lt
    · exact (palmer_unstable_tail hT hK_bg hμ_bg hbg_bound hτ hθ0 hθ1 hK₀_pos hprop_W
        hs_ge hst hw).trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) (norm_nonneg _)
    · rcases le_or_gt t T₀ with ht_le | ht_gt
      · have hinit_le : C_init ≤ C₂ :=
          (le_mul_of_one_le_right hC_init.le (le_max_left 1 C_tail)).trans (le_max_right _ _)
        exact (hinit ⟨hs, hs_lt.le⟩ ⟨hs.trans hst, ht_le⟩ hst w hw).trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinit_le (Real.exp_nonneg _)) (norm_nonneg _)
      · have hs_b := hinit ⟨hs, hs_lt.le⟩ ⟨hT₀_pos.le, le_rfl⟩ hs_lt.le w hw
        have ht_b := palmer_unstable_tail hT hK_bg hμ_bg hbg_bound hτ hθ0 hθ1 hK₀_pos hprop_W
          le_rfl ht_gt.le hw
        have hprod_le : C_init * C_tail ≤ C₂ :=
          (mul_le_mul_of_nonneg_left (le_max_right 1 C_tail) hC_init.le).trans (le_max_right _ _)
        calc
          ‖T s 0 w‖ ≤ C_init * Real.exp (-α₂ * (T₀ - s)) *
              (C_tail * Real.exp (-α₂ * (t - T₀)) * ‖T t 0 w‖) :=
              hs_b.trans (mul_le_mul_of_nonneg_left ht_b (by positivity))
          _ = (C_init * C_tail) * Real.exp (-α₂ * (t - s)) * ‖T t 0 w‖ := by
              rw [show Real.exp (-α₂ * (t - s)) =
                  Real.exp (-α₂ * (T₀ - s)) * Real.exp (-α₂ * (t - T₀)) by
                rw [← Real.exp_add, show -α₂ * (T₀ - s) + -α₂ * (t - T₀) = -α₂ * (t - s) by ring]]
              ring
          _ ≤ C₂ * Real.exp (-α₂ * (t - s)) * ‖T t 0 w‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprod_le (Real.exp_nonneg _)) (norm_nonneg _)
  · have hsub : Subsingleton W₀ := not_nontrivial_iff_subsingleton.mp hW
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ w hw ↦ ?_⟩
    have hw0 : w = 0 := congrArg Subtype.val (hsub.elim ⟨w, hw⟩ 0)
    simp [hw0]

/-- **Palmer's theorem on `[0, ∞)`**: in finite dimensions, every two-sided evolution family `T`
on `ℝ` with exponential bounded growth and uniform noncriticality on `[0, ∞)` admits an
exponential dichotomy on `[0, ∞)`. -/
theorem IsTwoSidedEvolutionFamily.hasExpDichotomy_Ici_of_noncritical
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    (hbg : HasExpBoundedGrowthOn T (Set.Ici 0))
    (hnc : IsUniformlyNoncriticalOn T (Set.Ici 0)) :
    HasExpDichotomy T (Set.Ici 0) := by
  rcases hnc with ⟨τ, θ, hnc_w⟩
  let V₀ : Submodule ℝ E := boundedOrbitSubspace T 0
  obtain ⟨W₀, hcompl⟩ := Submodule.exists_isCompl V₀
  let P₀ : E →L[ℝ] E := (V₀.subtype.comp (V₀.projectionOnto W₀ hcompl)).toContinuousLinearMap
  let P : ℝ → E →L[ℝ] E := fun s ↦ (T s 0).comp (P₀.comp (T 0 s))
  have hP₀_mem : ∀ x : E, P₀ x ∈ V₀ := fun x ↦ (V₀.projectionOnto W₀ hcompl x).2
  have hP₀_idem : ∀ x : E, P₀ (P₀ x) = P₀ x := fun x ↦
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨P₀ x, hP₀_mem x⟩)
  have hQ₀_mem : ∀ x : E, x - P₀ x ∈ W₀ := fun x ↦ by
    rw [← Submodule.ker_projectionOnto hcompl, LinearMap.mem_ker, map_sub]
    exact Subtype.ext (sub_eq_zero.mpr (hP₀_idem x).symm)
  have hP_idem : ∀ ⦃s : ℝ⦄, s ∈ Set.Ici (0 : ℝ) → IsIdempotentElem (P s) := fun s _ ↦ by
    ext x
    simp only [P, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hT.comp_inv_apply (by simp) (by simp), hP₀_idem]
  have hcomm_all : ∀ s t : ℝ, (P t).comp (T t s) = (T t s).comp (P s) := fun s t ↦ by
    ext x
    simp only [P, ContinuousLinearMap.comp_apply, ← hT.comp_apply (by simp) (by simp) (by simp)]
  have hPs_mem : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ v : E, P s v ∈ boundedOrbitSubspace T s := fun s hs v ↦ by
    rw [← hT.map_boundedOrbitSubspace (r := 0) (by simp) hs]
    exact ⟨P₀ (T 0 s v), hP₀_mem _, rfl⟩
  obtain ⟨C₁, hC₁, α₁, hα₁, hstab_V⟩ := palmer_stable_contraction hbg hnc_w
  obtain ⟨C₂, hC₂, α₂, hα₂, hunstab_W⟩ := palmer_unstable_contraction hT hbg hnc_w hcompl
  have hfwd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ v : E,
      ‖T t s (P s v)‖ ≤ C₁ * Real.exp (-α₁ * (t - s)) * ‖P s v‖ :=
    fun _ _ hs hst v ↦ hstab_V hs hst (P _ v) (hPs_mem hs v)
  have hbwd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ v : E,
      ‖T s t ((1 - P t) v)‖ ≤ C₂ * Real.exp (-α₂ * (t - s)) * ‖(1 - P t) v‖ := by
    intro s t hs hst v
    let w := T 0 t v - P₀ (T 0 t v)
    have hQt_w : (1 - P t) v = T t 0 w := by
      simp only [w, P, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub,
        hT.comp_inv_apply (by simp) (by simp)]
    rw [hQt_w, ← hT.comp_apply (by simp) (by simp) (by simp)]
    exact hunstab_W hs hst w (hQ₀_mem (T 0 t v))
  obtain ⟨C₃, hC₃, hP_bound⟩ :=
    palmer_proj_uniform_bound hT hbg hcomm_all hC₁ hα₁ hC₂ hα₂ hfwd hbwd
  let D : ℝ := max (C₁ * C₃) (C₂ * C₃)
  let lam : ℝ := min α₁ α₂
  rw [hasExpDichotomy_def, hasHDichotomy_iff]
  refine ⟨P, D, lam, (hasExpDichotomyWith_def _ _ _ _ _).mp
    ((hT.hasExpDichotomyWith_iff (by simp : Set.Ici (0 : ℝ) ⊆ openRay ⊥)).mpr
      ⟨lt_of_lt_of_le (mul_pos hC₁ hC₃) (le_max_left _ _), lt_min hα₁ hα₂,
        hP_idem, fun t s _ _ _ ↦ hcomm_all s t, ?_, ?_⟩)⟩
  · intro t s _ hs hst
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hexp : Real.exp (-α₁ * (t - s)) ≤ Real.exp (-lam * (t - s)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left α₁ α₂])
    calc
      ‖(T t s).comp (P s) v‖ ≤ C₁ * Real.exp (-α₁ * (t - s)) * ‖P s v‖ := hfwd hs hst v
      _ ≤ C₁ * Real.exp (-lam * (t - s)) * (C₃ * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₁.le)
            (((P s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hP_bound hs).1 (norm_nonneg v)))
            (norm_nonneg _) (by positivity)
      _ = (C₁ * C₃) * Real.exp (-lam * (t - s)) * ‖v‖ := by ring
      _ ≤ D * Real.exp (-lam * (t - s)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) (norm_nonneg v)
  · intro t s ht hs hts
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hexp : Real.exp (-α₂ * (s - t)) ≤ Real.exp (-lam * (s - t)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right α₁ α₂])
    calc
      ‖(T t s).comp (1 - P s) v‖ ≤ C₂ * Real.exp (-α₂ * (s - t)) * ‖(1 - P s) v‖ := hbwd ht hts v
      _ ≤ C₂ * Real.exp (-lam * (s - t)) * (C₃ * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₂.le)
            (((1 - P s).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hP_bound hs).2 (norm_nonneg v)))
            (norm_nonneg _) (by positivity)
      _ = (C₂ * C₃) * Real.exp (-lam * (s - t)) * ‖v‖ := by ring
      _ ≤ D * Real.exp (-lam * (s - t)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)) (norm_nonneg v)

/-- Three-way equivalence on `[0, ∞)` in finite dimensions: under `HasExpBoundedGrowthOn T [0, ∞)`,
exponential dichotomy, exponential expansiveness, and uniform noncriticality are equivalent. -/
theorem IsTwoSidedEvolutionFamily.hasExpDichotomy_Ici_tfae
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    (hbg : HasExpBoundedGrowthOn T (Set.Ici 0)) :
    List.TFAE
      [HasExpDichotomy T (Set.Ici 0),
       IsExpansiveOn T (Set.Ici 0),
       IsUniformlyNoncriticalOn T (Set.Ici 0)] := by
  tfae_have 1 → 2 := fun hd ↦ hd.isExpansiveOn hT
  tfae_have 2 → 3 := fun hexp ↦ hexp.isUniformlyNoncriticalOn hT
  tfae_have 3 → 1 := fun hnc ↦ hT.hasExpDichotomy_Ici_of_noncritical hbg hnc
  tfae_finish

/-- Palmer's theorem on `(-∞, 0]`: in finite dimensions, exponential bounded decay and uniform
noncriticality on `(-∞, 0]` imply exponential dichotomy on `(-∞, 0]`. -/
theorem IsTwoSidedEvolutionFamily.hasExpDichotomy_Iic_of_noncritical
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsTwoSidedEvolutionFamily ℝ ⊥ T)
    (hbd : HasExpBoundedDecayOn T (Set.Iic 0))
    (hnc : IsUniformlyNoncriticalOn T (Set.Iic 0)) :
    HasExpDichotomy T (Set.Iic 0) :=
  (hasExpDichotomy_timeReverse_Ici_iff hT).mp <|
    hT.timeReverse.hasExpDichotomy_Ici_of_noncritical
      (hasExpBoundedGrowthOn_timeReverse_Ici_iff.mpr hbd)
      (isUniformlyNoncriticalOn_timeReverse_Ici_iff.mpr hnc)

private lemma image_log_openRay_inter_Iic {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) :
    (fun t ↦ Real.log (h t)) '' (openRay a₀ ∩ Set.Iic (growthOne hh)) = Set.Iic 0 := by
  ext u; constructor
  · rintro ⟨t, ⟨ht, hle⟩, rfl⟩
    exact Set.mem_Iic.mpr <|
      Real.log_nonpos (hh.pos_of_mem ht).le ((le_growthOne_iff_le_one hh ht).mp hle)
  · intro hu
    refine ⟨hh.invExp u, ⟨hh.invExp_mem u, ?_⟩, hh.log_apply_invExp u⟩
    rw [growthOne_def]; exact hh.invExp_le_invExp.mpr hu

/-- Generalized Palmer theorem on `[growthOne hh, ∞)`: in finite dimensions, `h`-bounded growth and
uniform `h`-noncriticality on `[growthOne hh, ∞)` imply `h`-dichotomy on `[growthOne hh, ∞)`. -/
theorem IsTwoSidedEvolutionFamily.hasHDichotomy_Ici_of_noncritical
    {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) (hh : IsGrowthRate a₀ h)
    (hbg : HasBoundedGrowthOn T h (Set.Ici (growthOne hh)))
    (hnc : IsUniformlyHNoncriticalOn T hh (Set.Ici (growthOne hh))) :
    HasHDichotomy T h (Set.Ici (growthOne hh)) := by
  have he : growthOne hh ∈ openRay a₀ := growthOne_mem hh
  have himg : (fun t ↦ Real.log (h t)) '' Set.Ici (growthOne hh) = Set.Ici 0 := by
    rw [hh.image_log_Ici he, log_growthOne hh]
  have hbg' : HasExpBoundedGrowthOn (PaperLib.Dynamics.timeRescale T hh) (Set.Ici 0) := by
    have h1 := (hasBoundedGrowthOn_timeRescale_iff hh (Ici_subset_openRay he)).mp hbg
    rwa [himg] at h1
  have hnc' : IsUniformlyNoncriticalOn (PaperLib.Dynamics.timeRescale T hh) (Set.Ici 0) := by
    have h1 := (isUniformlyHNoncriticalOn_timeRescale_iff hh (Ici_subset_openRay he)).mp hnc
    rwa [himg] at h1
  have hd' := (hT.timeRescale hh).hasExpDichotomy_Ici_of_noncritical hbg' hnc'
  refine (hasHDichotomy_timeRescale_iff hh (Ici_subset_openRay he)).mpr ?_
  rwa [himg]

/-- Generalized Palmer theorem on `(a₀, growthOne hh]`: in finite dimensions, `h`-bounded decay and
uniform `h`-noncriticality on `openRay a₀ ∩ (-∞, growthOne hh]` imply `h`-dichotomy on
`openRay a₀ ∩ (-∞, growthOne hh]`. -/
theorem IsTwoSidedEvolutionFamily.hasHDichotomy_Iic_of_noncritical
    {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) (hh : IsGrowthRate a₀ h)
    (hbd : HasBoundedDecayOn T h (openRay a₀ ∩ Set.Iic (growthOne hh)))
    (hnc : IsUniformlyHNoncriticalOn T hh (openRay a₀ ∩ Set.Iic (growthOne hh))) :
    HasHDichotomy T h (openRay a₀ ∩ Set.Iic (growthOne hh)) := by
  have hsub : openRay a₀ ∩ Set.Iic (growthOne hh) ⊆ openRay a₀ := Set.inter_subset_left
  have himg := image_log_openRay_inter_Iic hh
  have hbd' : HasExpBoundedDecayOn (PaperLib.Dynamics.timeRescale T hh) (Set.Iic 0) := by
    have h1 := (hasBoundedDecayOn_timeRescale_iff hh hsub).mp hbd
    rwa [himg] at h1
  have hnc' : IsUniformlyNoncriticalOn (PaperLib.Dynamics.timeRescale T hh) (Set.Iic 0) := by
    have h1 := (isUniformlyHNoncriticalOn_timeRescale_iff hh hsub).mp hnc
    rwa [himg] at h1
  have hd' := (hT.timeRescale hh).hasExpDichotomy_Iic_of_noncritical hbd' hnc'
  refine (hasHDichotomy_timeRescale_iff hh hsub).mpr ?_
  rwa [himg]

/-- Three-way equivalence on `[growthOne hh, ∞)` in finite dimensions: under `h`-bounded growth on
`[growthOne hh, ∞)`, `h`-dichotomy, `h`-expansiveness, and uniform `h`-noncriticality are
equivalent. -/
theorem IsTwoSidedEvolutionFamily.hasHDichotomy_Ici_tfae
    {T : ℝ → ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (hT : IsTwoSidedEvolutionFamily ℝ a₀ T) (hh : IsGrowthRate a₀ h)
    (hbg : HasBoundedGrowthOn T h (Set.Ici (growthOne hh))) :
    List.TFAE
      [HasHDichotomy T h (Set.Ici (growthOne hh)),
       IsHExpansiveOn T a₀ h (Set.Ici (growthOne hh)),
       IsUniformlyHNoncriticalOn T hh (Set.Ici (growthOne hh))] := by
  have hsub : Set.Ici (growthOne hh) ⊆ openRay a₀ := Ici_subset_openRay (growthOne_mem hh)
  tfae_have 1 → 2 := fun hd ↦ hd.isHExpansiveOn hT hsub
  tfae_have 2 → 3 := fun hexp ↦ hexp.isUniformlyHNoncriticalOn hh hT
  tfae_have 3 → 1 := fun hnc ↦ hT.hasHDichotomy_Ici_of_noncritical hh hbg hnc
  tfae_finish

end FiniteDimensionalPalmer

/-! ### 4. Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Positive witness: the contracting scalar evolution family `t, s ↦ exp(-(t - s)) • id` on `ℝ`
is uniformly noncritical on `[0, ∞)`. -/
theorem isUniformlyNoncriticalOn_expNeg :
    IsUniformlyNoncriticalOn
      (fun t s ↦ Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ) (Set.Ici 0) :=
  (hasExpDichotomy_expNeg.isExpansiveOn isTwoSidedEvolutionFamily_expNeg).isUniformlyNoncriticalOn
    isTwoSidedEvolutionFamily_expNeg

/-- Negative witness: the constant identity evolution family on `ℝ` fails uniform noncriticality
on `[0, ∞)`. -/
theorem not_isUniformlyNoncriticalOn_id :
    ¬ IsUniformlyNoncriticalOn (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) (Set.Ici 0) := by
  rintro ⟨τ, θ, hnc⟩
  rcases isUniformlyNoncriticalWith_iff.mp hnc with ⟨hτ, ⟨hθ0, hθ1⟩, hbound⟩
  have hIcc : Set.Icc (τ - τ) (τ + τ) ⊆ Set.Ici 0 := fun u hu ↦
    Set.mem_Ici.mpr (by linarith [hu.1])
  have hb := hbound (t := τ) (s₀ := 0) hIcc (1 : ℝ)
  have hsup_le : sSup ((fun _ : ℝ ↦ ‖ContinuousLinearMap.id ℝ ℝ (1 : ℝ)‖) ''
      Set.Icc (τ - τ) (τ + τ)) ≤ 1 := by
    refine csSup_le ⟨‖ContinuousLinearMap.id ℝ ℝ (1 : ℝ)‖, τ, ⟨by linarith, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨_, _, rfl⟩; simp
  simp only [ContinuousLinearMap.id_apply, norm_one] at hb hsup_le
  linarith [mul_le_mul_of_nonneg_left hsup_le hθ0.le]

/-- Positive witness for generalized `h`-noncriticality: `(t, s) ↦ (s^2 / t^2) • id` is uniformly
`t^2`-noncritical on `[1, ∞)`. -/
theorem isUniformlyHNoncriticalOn_sq_inv :
    IsUniformlyHNoncriticalOn
      (fun t s ↦ (s ^ 2 / t ^ 2) • ContinuousLinearMap.id ℝ ℝ)
      isGrowthRate_sq_zero (Set.Ici 1) := by
  have h1 : (1 : ℝ) ∈ openRay (0 : WithBot ℝ) := by simp
  rw [isUniformlyHNoncriticalOn_timeRescale_iff isGrowthRate_sq_zero (Ici_subset_openRay h1),
    isGrowthRate_sq_zero.image_log_Ici h1, timeRescale_sqInv,
    show Real.log ((1 : ℝ) ^ 2) = 0 by simp]
  exact isUniformlyNoncriticalOn_expNeg

/-- Negative witness for generalized `h`-noncriticality: the constant identity family on `ℝ` fails
uniform `t^2`-noncriticality on `[1, ∞)`. -/
theorem not_isUniformlyHNoncriticalOn_id_sq :
    ¬ IsUniformlyHNoncriticalOn
      (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) isGrowthRate_sq_zero (Set.Ici 1) := by
  have h1 : (1 : ℝ) ∈ openRay (0 : WithBot ℝ) := by simp
  rw [isUniformlyHNoncriticalOn_timeRescale_iff isGrowthRate_sq_zero (Ici_subset_openRay h1),
    isGrowthRate_sq_zero.image_log_Ici h1, show Real.log ((1 : ℝ) ^ 2) = 0 by simp,
    show timeRescale (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) isGrowthRate_sq_zero =
      (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) by funext u v; rw [timeRescale_def]]
  exact not_isUniformlyNoncriticalOn_id

end Witnesses

end PaperLib.Dynamics
