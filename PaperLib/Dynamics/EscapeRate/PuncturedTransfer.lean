module

public import PaperLib.Dynamics.EscapeRate.GibbsTransfer

/-!
# Punctured Transfer Operators and Scale-`n` Lasota–Yorke Bounds

Building on `PaperLib.Dynamics.EscapeRate.GibbsTransfer`, this module establishes the
punctured normalized transfer operator `L_H f = L (Hᶜ.indicator f)`, its `L^1` survival and
perturbation inequalities, the scale-`n` Hölder norm `scaleNorm ρ n f = ‖f‖_∞ + ρ^n |f|_ρ`,
the uniform scale-`n` Lasota–Yorke inequality, and `(n + m)`-step `L^1 → L^∞` cylinder smoothing
over primitive finite-alphabet one-sided Markov shifts:

1. **Punctured transfer operators and `L^1` survival / perturbation identities**:
   - `Dynamics.puncturedTransferOp`, `Dynamics.puncturedTransferOp_iterate_eq`,
     `Dynamics.IsRuelleGibbsEquilibrium.integral_puncturedTransferOp_iterate_one`, and
     `Dynamics.IsRuelleGibbsEquilibrium.integral_abs_sub_puncturedTransferOp_iterate_le`.
2. **Scale-`n` Hölder norm `scaleNorm ρ n f = ‖f‖_∞ + ρ^n |f|_ρ` and Lasota–Yorke smoothing**:
   - `Dynamics.scaleNorm`,
     `Dynamics.IsRuelleGibbsEquilibrium.exists_ruelleNormalizedWeight_branch_diff_bound`,
     `Dynamics.IsRuelleGibbsEquilibrium.lasota_yorke_and_var_punctured`, and
     `Dynamics.IsRuelleGibbsEquilibrium.sup_smoothing_punctured`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Punctured Normalized Transfer Operator and Survival Integral Identities -/

section PuncturedOperator

variable {β : Type*} [Fintype β]

/-- Punctured normalized transfer operator `L_H f = normalizedTransferOp T ψ lam h (Hᶜ.indicator f)`
corresponding to killing trajectories upon entry into the hole `H`. -/
noncomputable def puncturedTransferOp (T : β → β → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ)
    (H_set : Set (OneSidedMarkovSpace T)) (f : OneSidedMarkovSpace T → ℝ) :
    OneSidedMarkovSpace T → ℝ :=
  normalizedTransferOp T ψ lam h (H_setᶜ.indicator f)

lemma puncturedTransferOp_def (T : β → β → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (H_set : Set (OneSidedMarkovSpace T))
    (f : OneSidedMarkovSpace T → ℝ) :
    puncturedTransferOp T ψ lam h H_set f =
      normalizedTransferOp T ψ lam h (H_setᶜ.indicator f) := rfl

lemma puncturedTransferOp_add {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hh_ne : ∀ x, h x ≠ 0) (H_set : Set (OneSidedMarkovSpace T))
    (f₁ f₂ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    puncturedTransferOp T ψ lam h H_set (f₁ + f₂) x =
      puncturedTransferOp T ψ lam h H_set f₁ x + puncturedTransferOp T ψ lam h H_set f₂ x := by
  rw [puncturedTransferOp_def,
    show H_setᶜ.indicator (f₁ + f₂) = H_setᶜ.indicator f₁ + H_setᶜ.indicator f₂ from
      funext fun a ↦ by by_cases ha : a ∈ H_setᶜ <;> simp [ha],
    normalizedTransferOp_add hh_ne]; rfl

lemma puncturedTransferOp_smul {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hh_ne : ∀ x, h x ≠ 0) (H_set : Set (OneSidedMarkovSpace T)) (c : ℝ)
    (f : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    puncturedTransferOp T ψ lam h H_set (c • f) x =
      c * puncturedTransferOp T ψ lam h H_set f x := by
  rw [puncturedTransferOp_def,
    show H_setᶜ.indicator (c • f) = c • H_setᶜ.indicator f from
      funext fun a ↦ by by_cases ha : a ∈ H_setᶜ <;> simp [ha],
    normalizedTransferOp_smul hh_ne]; rfl

lemma puncturedTransferOp_sub {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    (hh_ne : ∀ x, h x ≠ 0) (H_set : Set (OneSidedMarkovSpace T))
    (f₁ f₂ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    puncturedTransferOp T ψ lam h H_set (f₁ - f₂) x =
      puncturedTransferOp T ψ lam h H_set f₁ x - puncturedTransferOp T ψ lam h H_set f₂ x := by
  rw [puncturedTransferOp_def,
    show H_setᶜ.indicator (f₁ - f₂) = H_setᶜ.indicator f₁ - H_setᶜ.indicator f₂ from
      funext fun a ↦ by by_cases ha : a ∈ H_setᶜ <;> simp [ha],
    normalizedTransferOp_sub hh_ne]; rfl

lemma puncturedTransferOp_iterate_add {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ}
    {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0) (H_set : Set (OneSidedMarkovSpace T))
    (f₁ f₂ : OneSidedMarkovSpace T → ℝ) (M : ℕ) (x : OneSidedMarkovSpace T) :
    (puncturedTransferOp T ψ lam h H_set)^[M] (f₁ + f₂) x =
      (puncturedTransferOp T ψ lam h H_set)^[M] f₁ x +
        (puncturedTransferOp T ψ lam h H_set)^[M] f₂ x := by
  induction M generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (puncturedTransferOp T ψ lam h H_set)^[k] (f₁ + f₂) =
        (puncturedTransferOp T ψ lam h H_set)^[k] f₁ +
          (puncturedTransferOp T ψ lam h H_set)^[k] f₂ from funext ih,
      puncturedTransferOp_add hh_ne]

lemma puncturedTransferOp_iterate_smul {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ}
    {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0) (H_set : Set (OneSidedMarkovSpace T)) (c : ℝ)
    (f : OneSidedMarkovSpace T → ℝ) (M : ℕ) (x : OneSidedMarkovSpace T) :
    (puncturedTransferOp T ψ lam h H_set)^[M] (c • f) x =
      c * (puncturedTransferOp T ψ lam h H_set)^[M] f x := by
  induction M generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (puncturedTransferOp T ψ lam h H_set)^[k] (c • f) =
        c • (puncturedTransferOp T ψ lam h H_set)^[k] f from funext ih,
      puncturedTransferOp_smul hh_ne]

lemma puncturedTransferOp_iterate_sub {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ}
    {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0) (H_set : Set (OneSidedMarkovSpace T))
    (f₁ f₂ : OneSidedMarkovSpace T → ℝ) (M : ℕ) (x : OneSidedMarkovSpace T) :
    (puncturedTransferOp T ψ lam h H_set)^[M] (f₁ - f₂) x =
      (puncturedTransferOp T ψ lam h H_set)^[M] f₁ x -
        (puncturedTransferOp T ψ lam h H_set)^[M] f₂ x := by
  induction M generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (puncturedTransferOp T ψ lam h H_set)^[k] (f₁ - f₂) =
        (puncturedTransferOp T ψ lam h H_set)^[k] f₁ -
          (puncturedTransferOp T ψ lam h H_set)^[k] f₂ from funext ih,
      puncturedTransferOp_sub hh_ne]

/-- Exact survival-indicator representation of `M`-th iterates of `Dynamics.puncturedTransferOp`. -/
theorem puncturedTransferOp_iterate_eq {T : β → β → Prop} {ψ h : OneSidedMarkovSpace T → ℝ}
    {lam : ℝ} (hh_ne : ∀ x, h x ≠ 0) (H_set : Set (OneSidedMarkovSpace T))
    (f : OneSidedMarkovSpace T → ℝ) (M : ℕ) (y : OneSidedMarkovSpace T) :
    (puncturedTransferOp T ψ lam h H_set)^[M] f y =
      (normalizedTransferOp T ψ lam h)^[M]
        ((discreteSurvivalSet (oneSidedMarkovShift T) H_set M).indicator f) y := by
  induction M generalizing y with
  | zero => simp [discreteSurvivalSet_zero]
  | succ k ih =>
    have harg : H_setᶜ.indicator ((puncturedTransferOp T ψ lam h H_set)^[k] f) =
        (normalizedTransferOp T ψ lam h)^[k]
          ((discreteSurvivalSet (oneSidedMarkovShift T) H_set (k + 1)).indicator f) := by
      ext z
      have hind : H_setᶜ.indicator ((puncturedTransferOp T ψ lam h H_set)^[k] f) z =
          H_setᶜ.indicator (fun _ ↦ (1 : ℝ)) z *
            (normalizedTransferOp T ψ lam h)^[k]
              ((discreteSurvivalSet (oneSidedMarkovShift T) H_set k).indicator f) z := by
        rw [← ih z]
        by_cases hz : z ∈ H_setᶜ <;> simp [hz]
      rw [hind, ← normalizedTransferOp_iterate_mul_comp_shift hh_ne]
      refine congrArg (fun φ ↦ (normalizedTransferOp T ψ lam h)^[k] φ z) (funext fun x ↦ ?_)
      have hmem : (x ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set (k + 1)) ↔
          x ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set k ∧
            (oneSidedMarkovShift T)^[k] x ∈ H_setᶜ := by
        simp only [mem_discreteSurvivalSet_iff, mem_compl_iff]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩,
          fun ⟨h1, h2⟩ i hi ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact h1 i hlt
            · exact h2⟩
      by_cases hx : x ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set (k + 1)
      · obtain ⟨hx1, hx2⟩ := hmem.mp hx
        simp [hx, hx1, hx2]
      · rw [indicator_of_notMem hx]
        by_cases hx1 : x ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set k
        · have hx2 : (oneSidedMarkovShift T)^[k] x ∉ H_setᶜ := fun hc ↦
            hx (hmem.mpr ⟨hx1, hc⟩)
          simp [hx1, hx2]
        · simp [hx1]
    rw [Function.iterate_succ_apply', puncturedTransferOp_def, harg]
    exact (congrFun (Function.iterate_succ_apply' (normalizedTransferOp T ψ lam h) k
      ((discreteSurvivalSet (oneSidedMarkovShift T) H_set (k + 1)).indicator f)) y).symm

namespace IsRuelleGibbsEquilibrium

variable [MeasurableSpace β] [TopologicalSpace β]
  {T : β → β → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

lemma abs_puncturedTransferOp_iterate_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (H_set : Set (OneSidedMarkovSpace T)) {f : OneSidedMarkovSpace T → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) (M : ℕ) (x : OneSidedMarkovSpace T) :
    |(puncturedTransferOp T ψ lam h H_set)^[M] f x| ≤ B := by
  rw [puncturedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne')]
  refine H.abs_normalizedTransferOp_iterate_le (fun y ↦ ?_) M x
  by_cases hy : y ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set M
  · rw [indicator_of_mem hy]; exact hB y
  · rw [indicator_of_notMem hy, abs_zero]; exact hB0

lemma abs_puncturedTransferOp_iterate_le_normalized
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (H_set : Set (OneSidedMarkovSpace T)) (f : OneSidedMarkovSpace T → ℝ) (M : ℕ)
    (x : OneSidedMarkovSpace T) :
    |(puncturedTransferOp T ψ lam h H_set)^[M] f x| ≤
      (normalizedTransferOp T ψ lam h)^[M] (fun y ↦ |f y|) x := by
  have hh_ne : ∀ y, h y ≠ 0 := fun y ↦ (H.eigenfunc_pos y).ne'
  rw [puncturedTransferOp_iterate_eq hh_ne, abs_le]
  set S := discreteSurvivalSet (oneSidedMarkovShift T) H_set M
  constructor
  · have hlo := H.normalizedTransferOp_iterate_mono
      (φ₁ := fun y ↦ -|f y|) (φ₂ := S.indicator f)
      (fun y ↦ by
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy]; exact neg_abs_le (f y)
        · rw [indicator_of_notMem hy]; exact neg_nonpos.mpr (abs_nonneg _)) M x
    have hneg : (normalizedTransferOp T ψ lam h)^[M] (fun y ↦ -|f y|) x =
        -(normalizedTransferOp T ψ lam h)^[M] (fun y ↦ |f y|) x := by
      rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        show (fun y ↦ -|f y|) = (-1 : ℝ) • (fun y ↦ |f y|) from funext fun _ ↦ by simp,
        sftBranchTransferOp_iterate_smul,
        ← normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne, neg_one_mul]
    linarith
  · exact H.normalizedTransferOp_iterate_mono
      (fun y ↦ by
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy]; exact le_abs_self (f y)
        · rw [indicator_of_notMem hy]; exact abs_nonneg _) M x

variable [MeasurableSingletonClass β]

lemma measurable_puncturedTransferOp_iterate
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {H_set : Set (OneSidedMarkovSpace T)} (hH : MeasurableSet H_set)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f) (M : ℕ) :
    Measurable ((puncturedTransferOp T ψ lam h H_set)^[M] f) := by
  rw [show (puncturedTransferOp T ψ lam h H_set)^[M] f =
      (normalizedTransferOp T ψ lam h)^[M]
        ((discreteSurvivalSet (oneSidedMarkovShift T) H_set M).indicator f) from
    funext (puncturedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne') H_set f M)]
  exact H.measurable_normalizedTransferOp_iterate
    (hf.indicator (hH.discreteSurvivalSet (measurable_oneSidedMarkovShift T) M)) M

/-- Integral of `(puncturedTransferOp T ψ lam h H_set)^[M] 1` equals the `M`-step survival
probability `ν.real (discreteSurvivalSet (oneSidedMarkovShift T) H_set M)`. -/
theorem integral_puncturedTransferOp_iterate_one
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {H_set : Set (OneSidedMarkovSpace T)} (hH : MeasurableSet H_set) (M : ℕ) :
    ∫ y, (puncturedTransferOp T ψ lam h H_set)^[M] (fun _ ↦ 1) y ∂ν =
      ν.real (discreteSurvivalSet (oneSidedMarkovShift T) H_set M) := by
  have hS : MeasurableSet (discreteSurvivalSet (oneSidedMarkovShift T) H_set M) :=
    hH.discreteSurvivalSet (measurable_oneSidedMarkovShift T) M
  have h1 := H.integral_normalizedTransferOp_iterate_eq
    (φ := (discreteSurvivalSet (oneSidedMarkovShift T) H_set M).indicator (fun _ ↦ (1 : ℝ)))
    (measurable_const.indicator hS)
    ⟨1, fun x ↦ by
      by_cases hx : x ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set M <;> simp [hx]⟩ M
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one] at h1
  rw [← h1]
  exact integral_congr_ae (.of_forall fun y ↦
    puncturedTransferOp_iterate_eq (fun z ↦ (H.eigenfunc_pos z).ne') H_set (fun _ ↦ 1) M y)

/-- `L^1(ν)` contraction `∫ |L_H^[M] f| dν ≤ ∫ |f| dν` for bounded measurable `f`. -/
theorem integral_abs_puncturedTransferOp_iterate_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {H_set : Set (OneSidedMarkovSpace T)} (hH : MeasurableSet H_set)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |f x| ≤ B) (M : ℕ) :
    ∫ y, |(puncturedTransferOp T ψ lam h H_set)^[M] f y| ∂ν ≤ ∫ y, |f y| ∂ν := by
  have := H.isProbabilityMeasure_nu
  have hint_lhs : Integrable (fun y ↦ |(puncturedTransferOp T ψ lam h H_set)^[M] f y|) ν :=
    .of_bound (continuous_abs.measurable.comp
        (H.measurable_puncturedTransferOp_iterate hH hf M)).aestronglyMeasurable
      B (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact H.abs_puncturedTransferOp_iterate_le H_set hB0 hB M y)
  have hint_rhs : Integrable ((normalizedTransferOp T ψ lam h)^[M] (fun y ↦ |f y|)) ν :=
    .of_bound (H.measurable_normalizedTransferOp_iterate
        (continuous_abs.measurable.comp hf) M).aestronglyMeasurable
      B (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
        (H.abs_normalizedTransferOp_iterate_le (fun x ↦ by rw [abs_abs]; exact hB x) M y))
  calc ∫ y, |(puncturedTransferOp T ψ lam h H_set)^[M] f y| ∂ν
      ≤ ∫ y, (normalizedTransferOp T ψ lam h)^[M] (fun x ↦ |f x|) y ∂ν :=
        integral_mono hint_lhs hint_rhs (H.abs_puncturedTransferOp_iterate_le_normalized H_set f M)
    _ = ∫ y, |f y| ∂ν :=
        H.integral_normalizedTransferOp_iterate_eq (continuous_abs.measurable.comp hf)
          ⟨B, fun x ↦ by dsimp only [Function.comp_apply]; rw [abs_abs]; exact hB x⟩ M

/-- `L^1(ν)` perturbation bound `∫ |L^[M] f - L_H^[M] f| dν ≤ M * ν.real H_set * B`. -/
theorem integral_abs_sub_puncturedTransferOp_iterate_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {H_set : Set (OneSidedMarkovSpace T)} (hH : MeasurableSet H_set)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |f x| ≤ B) (M : ℕ) :
    ∫ y, |(normalizedTransferOp T ψ lam h)^[M] f y -
        (puncturedTransferOp T ψ lam h H_set)^[M] f y| ∂ν ≤
      (M : ℝ) * ν.real H_set * B := by
  have := H.isProbabilityMeasure_nu
  have hmp := H.measurePreserving_oneSidedMarkovShift_nu
  have hh_ne : ∀ y, h y ≠ 0 := fun y ↦ (H.eigenfunc_pos y).ne'
  set S := discreteSurvivalSet (oneSidedMarkovShift T) H_set M
  have hS : MeasurableSet S := hH.discreteSurvivalSet (measurable_oneSidedMarkovShift T) M
  have hpt (y : OneSidedMarkovSpace T) :
      |(normalizedTransferOp T ψ lam h)^[M] f y -
          (puncturedTransferOp T ψ lam h H_set)^[M] f y| ≤
        B * (normalizedTransferOp T ψ lam h)^[M] (Sᶜ.indicator (fun _ ↦ 1)) y := by
    rw [puncturedTransferOp_iterate_eq hh_ne]
    have hdiff : (normalizedTransferOp T ψ lam h)^[M] f y -
        (normalizedTransferOp T ψ lam h)^[M] (S.indicator f) y =
        (normalizedTransferOp T ψ lam h)^[M] (Sᶜ.indicator f) y := by
      rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        ← sftBranchTransferOp_iterate_sub]
      refine congrArg
        (fun φ ↦ (sftBranchTransferOp T (ruelleNormalizedWeight T ψ lam h))^[M] φ y)
        (funext fun x ↦ ?_)
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hdiff, abs_le]
    have hsmul (c : ℝ) : (normalizedTransferOp T ψ lam h)^[M]
        (Sᶜ.indicator (fun _ ↦ c)) y =
        c * (normalizedTransferOp T ψ lam h)^[M] (Sᶜ.indicator (fun _ ↦ 1)) y := by
      rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
        show Sᶜ.indicator (fun _ : OneSidedMarkovSpace T ↦ c) =
          c • Sᶜ.indicator (fun _ ↦ (1 : ℝ)) from
          funext fun x ↦ by by_cases hx : x ∈ Sᶜ <;> simp [hx],
        sftBranchTransferOp_iterate_smul]
    constructor
    · have hlo := H.normalizedTransferOp_iterate_mono
        (φ₁ := Sᶜ.indicator (fun _ ↦ -B)) (φ₂ := Sᶜ.indicator f)
        (fun x ↦ by
          by_cases hx : x ∈ Sᶜ
          · simp [hx, neg_le_of_abs_le (hB x)]
          · simp [hx]) M y
      rw [hsmul (-B), neg_mul] at hlo; exact hlo
    · have hhi := H.normalizedTransferOp_iterate_mono
        (φ₁ := Sᶜ.indicator f) (φ₂ := Sᶜ.indicator (fun _ ↦ B))
        (fun x ↦ by
          by_cases hx : x ∈ Sᶜ
          · simp [hx, (le_abs_self _).trans (hB x)]
          · simp [hx]) M y
      rwa [hsmul B] at hhi
  have hint_lhs : Integrable (fun y ↦
      |(normalizedTransferOp T ψ lam h)^[M] f y -
        (puncturedTransferOp T ψ lam h H_set)^[M] f y|) ν :=
    .of_bound (continuous_abs.measurable.comp
        ((H.measurable_normalizedTransferOp_iterate hf M).sub
          (H.measurable_puncturedTransferOp_iterate hH hf M))).aestronglyMeasurable
      (2 * B) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub ((normalizedTransferOp T ψ lam h)^[M] f y)
            ((puncturedTransferOp T ψ lam h H_set)^[M] f y),
          H.abs_normalizedTransferOp_iterate_le hB M y,
          H.abs_puncturedTransferOp_iterate_le H_set hB0 hB M y])
  have hm_Sc : Measurable (Sᶜ.indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))) :=
    measurable_const.indicator hS.compl
  have hb_Sc : ∀ x, |Sᶜ.indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) x| ≤ 1 :=
    fun x ↦ by by_cases hx : x ∈ Sᶜ <;> simp [hx]
  have hint_rhs : Integrable (fun y ↦
      B * (normalizedTransferOp T ψ lam h)^[M] (Sᶜ.indicator (fun _ ↦ 1)) y) ν :=
    (Integrable.of_bound (H.measurable_normalizedTransferOp_iterate hm_Sc M).aestronglyMeasurable 1
      (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
        (H.abs_normalizedTransferOp_iterate_le hb_Sc M y))).const_mul B
  have h1 := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, H.integral_normalizedTransferOp_iterate_eq hm_Sc ⟨1, hb_Sc⟩ M,
    integral_indicator_const _ hS.compl, smul_eq_mul, mul_one] at h1
  have hSc_le : ν.real Sᶜ ≤ (M : ℝ) * ν.real H_set := by
    have hcov : Sᶜ = ⋃ i ∈ Finset.range M, (oneSidedMarkovShift T)^[i] ⁻¹' H_set := by
      ext x; simp [S, mem_discreteSurvivalSet_iff]
    rw [hcov]
    have hle_enn : ν (⋃ i ∈ Finset.range M, (oneSidedMarkovShift T)^[i] ⁻¹' H_set) ≤
        ∑ i ∈ Finset.range M, ν ((oneSidedMarkovShift T)^[i] ⁻¹' H_set) :=
      measure_biUnion_finset_le _ _
    have hpre (i : ℕ) : ν ((oneSidedMarkovShift T)^[i] ⁻¹' H_set) = ν H_set :=
      (hmp.iterate i).measure_preimage hH.nullMeasurableSet
    simp_rw [hpre, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_enn
    have htop : (M : ℝ≥0∞) * ν H_set ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (measure_ne_top ν H_set)
    have hreal := (ENNReal.toReal_le_toReal (measure_ne_top ν _) htop).mpr hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  calc ∫ y, |(normalizedTransferOp T ψ lam h)^[M] f y -
          (puncturedTransferOp T ψ lam h H_set)^[M] f y| ∂ν
      ≤ B * ν.real Sᶜ := h1
    _ ≤ B * ((M : ℝ) * ν.real H_set) := mul_le_mul_of_nonneg_left hSc_le hB0
    _ = (M : ℝ) * ν.real H_set * B := by ring

end IsRuelleGibbsEquilibrium

end PuncturedOperator

/-! ### Scale-`n` Hölder Norm and Lasota–Yorke Bounds -/

section ScaleNormAndLasotaYorke

variable {β : Type*}

/-- Scale-`n` symbolic Hölder norm `scaleNorm ρ n f = ‖f‖_∞ + ρ^n |f|_ρ`. -/
noncomputable def scaleNorm {T : β → β → Prop} (ρ : ℝ) (n : ℕ)
    (f : OneSidedMarkovSpace T → ℝ) : ℝ :=
  oneSidedSupNorm f + ρ ^ n * oneSidedHolderSeminorm ρ f

lemma scaleNorm_def {T : β → β → Prop} (ρ : ℝ) (n : ℕ) (f : OneSidedMarkovSpace T → ℝ) :
    scaleNorm ρ n f = oneSidedSupNorm f + ρ ^ n * oneSidedHolderSeminorm ρ f := rfl

lemma scaleNorm_nonneg {T : β → β → Prop} {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (f : OneSidedMarkovSpace T → ℝ) : 0 ≤ scaleNorm ρ n f :=
  add_nonneg (oneSidedSupNorm_nonneg f)
    (mul_nonneg (pow_nonneg hρ.le n) (oneSidedHolderSeminorm_nonneg hρ f))

lemma oneSidedSupNorm_le_scaleNorm {T : β → β → Prop} {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (f : OneSidedMarkovSpace T → ℝ) : oneSidedSupNorm f ≤ scaleNorm ρ n f :=
  le_add_of_nonneg_right (mul_nonneg (pow_nonneg hρ.le n) (oneSidedHolderSeminorm_nonneg hρ f))

lemma mul_oneSidedHolderSeminorm_le_scaleNorm {T : β → β → Prop} (ρ : ℝ) (n : ℕ)
    (f : OneSidedMarkovSpace T → ℝ) :
    ρ ^ n * oneSidedHolderSeminorm ρ f ≤ scaleNorm ρ n f :=
  le_add_of_nonneg_left (oneSidedSupNorm_nonneg f)

lemma oneSidedHolderNorm_le_inv_pow_mul_scaleNorm {T : β → β → Prop} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (n : ℕ) (f : OneSidedMarkovSpace T → ℝ) :
    oneSidedHolderNorm ρ f ≤ (ρ⁻¹) ^ n * scaleNorm ρ n f := by
  have hge1 : 1 ≤ (ρ⁻¹) ^ n := one_le_pow₀ (one_le_inv₀ hρ0 |>.mpr hρ1.le)
  rw [oneSidedHolderNorm_def, scaleNorm_def, mul_add, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hρ0.ne', one_pow, one_mul]
  gcongr
  exact le_mul_of_one_le_left (oneSidedSupNorm_nonneg f) hge1

@[simp] lemma scaleNorm_zero {T : β → β → Prop} (ρ : ℝ) (n : ℕ) :
    scaleNorm ρ n (0 : OneSidedMarkovSpace T → ℝ) = 0 := by simp [scaleNorm_def]

lemma scaleNorm_const_le {T : β → β → Prop} {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (c : ℝ) :
    scaleNorm ρ n (fun _ : OneSidedMarkovSpace T ↦ c) ≤ |c| := by
  have hb := isOneSidedHolder_of_bounds (T := T) hρ (abs_nonneg c) le_rfl
    (fun _ ↦ le_rfl) (fun m _ _ _ ↦ by simp)
  rw [scaleNorm_def, oneSidedHolderSeminorm_const, mul_zero, add_zero]
  exact hb.2.1

lemma scaleNorm_add_le {T : β → β → Prop} {ρ : ℝ} {f g : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) (n : ℕ) :
    scaleNorm ρ n (f + g) ≤ scaleNorm ρ n f + scaleNorm ρ n g := by
  have hρ := hf.1
  have hb := isOneSidedHolder_of_bounds (f := f + g) hρ
    (add_nonneg (oneSidedSupNorm_nonneg f) (oneSidedSupNorm_nonneg g))
    (add_nonneg (oneSidedHolderSeminorm_nonneg hρ f) (oneSidedHolderSeminorm_nonneg hρ g))
    (fun x ↦ (abs_add_le (f x) (g x)).trans
      (add_le_add (abs_apply_le_oneSidedSupNorm hf x) (abs_apply_le_oneSidedSupNorm hg x)))
    (fun m x y hxy ↦ by
      simp only [Pi.add_apply, add_sub_add_comm]
      exact (abs_add_le _ _).trans
        ((add_le_add (abs_sub_le_oneSidedHolderSeminorm_mul_pow hf hxy)
          (abs_sub_le_oneSidedHolderSeminorm_mul_pow hg hxy)).trans_eq (by ring)))
  rw [scaleNorm_def, scaleNorm_def, scaleNorm_def]
  have hmul := mul_le_mul_of_nonneg_left hb.2.2.1 (pow_nonneg hρ.le n)
  linarith [hb.2.1]

lemma scaleNorm_smul_le {T : β → β → Prop} {ρ : ℝ} (c : ℝ) {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) (n : ℕ) :
    scaleNorm ρ n (c • f) ≤ |c| * scaleNorm ρ n f := by
  have hρ := hf.1
  have hb := isOneSidedHolder_of_bounds (f := c • f) hρ
    (mul_nonneg (abs_nonneg c) (oneSidedSupNorm_nonneg f))
    (mul_nonneg (abs_nonneg c) (oneSidedHolderSeminorm_nonneg hρ f))
    (fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_oneSidedSupNorm hf x) (abs_nonneg c))
    (fun m x y hxy ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (abs_sub_le_oneSidedHolderSeminorm_mul_pow hf hxy) (abs_nonneg c)).trans_eq (by ring))
  rw [scaleNorm_def, scaleNorm_def, mul_add]
  have hmul := mul_le_mul_of_nonneg_left hb.2.2.1 (pow_nonneg hρ.le n)
  linarith [hb.2.1, show ρ ^ n * (|c| * oneSidedHolderSeminorm ρ f) =
    |c| * (ρ ^ n * oneSidedHolderSeminorm ρ f) by ring]

lemma scaleNorm_sub_le {T : β → β → Prop} {ρ : ℝ} {f g : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) (n : ℕ) :
    scaleNorm ρ n (f - g) ≤ scaleNorm ρ n f + scaleNorm ρ n g := by
  rw [show f - g = f + (-1 : ℝ) • g by ext x; simp [sub_eq_add_neg]]
  refine (scaleNorm_add_le hf (hg.smul (-1)) n).trans ?_
  have hs := scaleNorm_smul_le (-1 : ℝ) hg n
  rw [abs_neg, abs_one, one_mul] at hs
  linarith

lemma scaleNorm_sub_const_le {T : β → β → Prop} {ρ : ℝ} {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) (c : ℝ) (n : ℕ) :
    scaleNorm ρ n (fun x ↦ f x - c) ≤ scaleNorm ρ n f + |c| := by
  have hc : IsOneSidedHolder ρ (fun _ : OneSidedMarkovSpace T ↦ c) :=
    isOneSidedHolder_const hf.1 c
  exact (scaleNorm_sub_le hf hc n).trans (add_le_add le_rfl (scaleNorm_const_le hf.1 n c))

namespace IsRuelleGibbsEquilibrium

variable [Fintype β] [MeasurableSpace β] [TopologicalSpace β]
  {T : β → β → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

/-- Uniform geometric Hölder difference bound on the branch weights of
`ruelleNormalizedWeight`. -/
lemma exists_ruelleNormalizedWeight_branch_diff_bound
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) :
    ∃ C_wt : ℝ, 0 ≤ C_wt ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : OneSidedMarkovSpace T},
      OneSidedAgreesUpTo k x y →
        ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
          branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ C_wt * ρ ^ k := by
  obtain ⟨c_h, hc_h, hlo_h⟩ :=
    exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc H.rho_lt_one H.eigenfunc_pos
  have hexp_hol : IsOneSidedHolder ρ (fun z ↦ Real.exp (ψ z)) :=
    (isOneSidedHolder_of_bounds H.rho_pos (Real.exp_pos (oneSidedSupNorm ψ)).le
      (mul_nonneg (Real.exp_pos _).le (oneSidedHolderSeminorm_nonneg H.rho_pos ψ))
      (fun z ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans
          (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential z)))
      (fun n x y hxy ↦ (abs_exp_sub_exp_le
        (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential x)
        (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential y)).trans
          ((mul_le_mul_of_nonneg_left
            (abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_potential hxy)
            (Real.exp_pos _).le).trans_eq (by ring)))).1
  let φ : OneSidedMarkovSpace T → ℝ := fun z ↦ lam⁻¹ * h z * Real.exp (ψ z)
  have hφ_hol : IsOneSidedHolder ρ φ := by
    have hφ_eq : φ = (lam⁻¹ • h) * fun z ↦ Real.exp (ψ z) :=
      funext fun z ↦ by dsimp [φ, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hφ_eq]
    exact (H.isOneSidedHolder_eigenfunc.smul lam⁻¹).mul hexp_hol
  let K_term := oneSidedHolderSeminorm ρ φ * c_h⁻¹ +
    oneSidedSupNorm φ * (c_h⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h)
  have hK_nn : 0 ≤ K_term := by
    have := oneSidedHolderSeminorm_nonneg H.rho_pos φ
    have := oneSidedSupNorm_nonneg φ
    have := oneSidedHolderSeminorm_nonneg H.rho_pos h
    positivity
  refine ⟨(Fintype.card β : ℝ) * K_term, by positivity, fun {k} hk {x y} hxy ↦ ?_⟩
  have hterm (a : β) :
      |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
          branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ K_term * ρ ^ k := by
    by_cases hx : x ∈ oneSidedBranchDomain T a
    · obtain ⟨hy, hxy'⟩ := oneSidedAgreesUpTo_oneSidedInverseBranch hk hxy hx
      rw [branchWeight_of_mem hx, branchWeight_of_mem hy]
      set x' := oneSidedInverseBranch T a x
      set y' := oneSidedInverseBranch T a y
      have hgx : ruelleNormalizedWeight T ψ lam h x' = φ x' * (h x)⁻¹ := by
        rw [ruelleNormalizedWeight_def, oneSidedMarkovShift_oneSidedInverseBranch hx,
          div_eq_mul_inv]
        dsimp [φ]; ring
      have hgy : ruelleNormalizedWeight T ψ lam h y' = φ y' * (h y)⁻¹ := by
        rw [ruelleNormalizedWeight_def, oneSidedMarkovShift_oneSidedInverseBranch hy,
          div_eq_mul_inv]
        dsimp [φ]; ring
      rw [hgx, hgy, show φ x' * (h x)⁻¹ - φ y' * (h y)⁻¹ =
          (φ x' - φ y') * (h x)⁻¹ + φ y' * ((h x)⁻¹ - (h y)⁻¹) by ring]
      refine (abs_add_le _ _).trans ?_
      have hpow : ρ ^ (k + 1) ≤ ρ ^ k := by
        rw [pow_succ]; nlinarith [pow_nonneg H.rho_pos.le k, H.rho_lt_one]
      have h1 : |(φ x' - φ y') * (h x)⁻¹| ≤
          oneSidedHolderSeminorm ρ φ * c_h⁻¹ * ρ ^ k := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (H.eigenfunc_pos x))]
        calc |φ x' - φ y'| * (h x)⁻¹
            ≤ (oneSidedHolderSeminorm ρ φ * ρ ^ (k + 1)) * c_h⁻¹ :=
              mul_le_mul (abs_sub_le_oneSidedHolderSeminorm_mul_pow hφ_hol hxy')
                (inv_anti₀ hc_h (hlo_h x)) (inv_nonneg.mpr (H.eigenfunc_pos x).le)
                (mul_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos φ)
                  (pow_nonneg H.rho_pos.le _))
          _ ≤ (oneSidedHolderSeminorm ρ φ * ρ ^ k) * c_h⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (oneSidedHolderSeminorm_nonneg H.rho_pos φ))
                (inv_nonneg.mpr hc_h.le)
          _ = oneSidedHolderSeminorm ρ φ * c_h⁻¹ * ρ ^ k := by ring
      have hinv_diff : |(h x)⁻¹ - (h y)⁻¹| ≤ c_h⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h * ρ ^ k := by
        have hx0 := (H.eigenfunc_pos x).ne'
        have hy0 := (H.eigenfunc_pos y).ne'
        rw [show (h x)⁻¹ - (h y)⁻¹ = (h y - h x) * ((h x)⁻¹ * (h y)⁻¹) by field_simp [hx0, hy0],
          abs_mul, abs_sub_comm, abs_mul, abs_of_pos (inv_pos.mpr (H.eigenfunc_pos x)),
          abs_of_pos (inv_pos.mpr (H.eigenfunc_pos y))]
        calc |h x - h y| * ((h x)⁻¹ * (h y)⁻¹)
            ≤ (oneSidedHolderSeminorm ρ h * ρ ^ k) * (c_h⁻¹ * c_h⁻¹) :=
              mul_le_mul
                (abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_eigenfunc hxy)
                (mul_le_mul (inv_anti₀ hc_h (hlo_h x)) (inv_anti₀ hc_h (hlo_h y))
                  (inv_nonneg.mpr (H.eigenfunc_pos y).le) (inv_nonneg.mpr hc_h.le))
                (by positivity [H.eigenfunc_pos x, H.eigenfunc_pos y])
                (mul_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos h)
                  (pow_nonneg H.rho_pos.le k))
          _ = c_h⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h * ρ ^ k := by ring
      have h2 : |φ y' * ((h x)⁻¹ - (h y)⁻¹)| ≤
          oneSidedSupNorm φ * (c_h⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h) * ρ ^ k := by
        rw [abs_mul]
        calc |φ y'| * |(h x)⁻¹ - (h y)⁻¹|
            ≤ oneSidedSupNorm φ * (c_h⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h * ρ ^ k) :=
              mul_le_mul (abs_apply_le_oneSidedSupNorm hφ_hol y') hinv_diff (abs_nonneg _)
                (oneSidedSupNorm_nonneg φ)
          _ = oneSidedSupNorm φ * (c_h⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h) * ρ ^ k := by ring
      dsimp [K_term]; linarith
    · have hy : y ∉ oneSidedBranchDomain T a := fun hy ↦
        hx ((oneSidedAgreesUpTo_oneSidedInverseBranch hk
          (fun j hj ↦ (hxy j hj).symm) hy).1)
      rw [branchWeight_of_notMem hx, branchWeight_of_notMem hy, sub_self, abs_zero]
      exact mul_nonneg hK_nn (pow_nonneg H.rho_pos.le k)
  calc ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
          branchWeight T (ruelleNormalizedWeight T ψ lam h) a y|
      ≤ ∑ _ : β, K_term * ρ ^ k := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (Fintype.card β : ℝ) * K_term * ρ ^ k := by simp [mul_assoc]

private lemma sum_branchWeight_ruelleNormalizedWeight
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) (x : OneSidedMarkovSpace T) :
    ∑ a : β, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x = 1 := by
  have h1 := sftBranchTransferOp_ruelleNormalizedWeight_eq (T := T) (ψ := ψ) (lam := lam)
    (fun y ↦ (H.eigenfunc_pos y).ne') (fun _ ↦ 1) x
  rw [normalizedTransferOp_one H.eigval_pos.ne' (fun y ↦ (H.eigenfunc_pos y).ne')
    H.sftTransferOp_eigenfunc x] at h1
  simpa [sftBranchTransferOp_def] using h1

private lemma abs_puncturedTransferOp_sub_le_of_ge
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) {C_wt : ℝ}
    (hwt : ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : OneSidedMarkovSpace T}, OneSidedAgreesUpTo k x y →
      ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
        branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ C_wt * ρ ^ k)
    {n : ℕ} (hn : 1 ≤ n) {H_set : Set (OneSidedMarkovSpace T)}
    (hH_inv : ∀ u v : OneSidedMarkovSpace T, OneSidedAgreesUpTo n u v → (u ∈ H_set ↔ v ∈ H_set))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    {k : ℕ} (hkn : n ≤ k) {x y : OneSidedMarkovSpace T} (hxy : OneSidedAgreesUpTo k x y) :
    |puncturedTransferOp T ψ lam h H_set f x - puncturedTransferOp T ψ lam h H_set f y| ≤
      oneSidedVar (k + 1) f + C_wt * ρ ^ k * oneSidedSupNorm f := by
  have hh_ne : ∀ z, h z ≠ 0 := fun z ↦ (H.eigenfunc_pos z).ne'
  have hk1 : 1 ≤ k := hn.trans hkn
  set g := ruelleNormalizedWeight T ψ lam h
  simp_rw [puncturedTransferOp_def]
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne,
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq hh_ne,
    sftBranchTransferOp_def, sftBranchTransferOp_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbdd_var : BddAbove {r : ℝ | ∃ u v : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo (k + 1) u v ∧ r = |f u - f v|} :=
    ⟨2 * oneSidedSupNorm f, by
      rintro _ ⟨u, v, _, rfl⟩
      linarith [abs_sub (f u) (f v), abs_apply_le_oneSidedSupNorm hf u,
        abs_apply_le_oneSidedSupNorm hf v]⟩
  have hterm (a : β) :
      |branchWeight T g a x * H_setᶜ.indicator f (oneSidedInverseBranch T a x) -
          branchWeight T g a y * H_setᶜ.indicator f (oneSidedInverseBranch T a y)| ≤
        |branchWeight T g a x - branchWeight T g a y| * oneSidedSupNorm f +
          branchWeight T g a y * oneSidedVar (k + 1) f := by
    have hgy_nn : 0 ≤ branchWeight T g a y := branchWeight_nonneg (T := T)
      (fun z ↦ (ruelleNormalizedWeight_pos (ψ := ψ) H.eigval_pos H.eigenfunc_pos z).le) a y
    by_cases hx : x ∈ oneSidedBranchDomain T a
    · obtain ⟨hy, hxy'⟩ := oneSidedAgreesUpTo_oneSidedInverseBranch hk1 hxy hx
      set x' := oneSidedInverseBranch T a x
      set y' := oneSidedInverseBranch T a y
      have hmem_iff : x' ∈ H_setᶜ ↔ y' ∈ H_setᶜ :=
        not_congr (hH_inv x' y' fun j hj ↦ hxy' j (by omega))
      by_cases hxH : x' ∈ H_setᶜ
      · have hyH : y' ∈ H_setᶜ := hmem_iff.mp hxH
        rw [indicator_of_mem hxH, indicator_of_mem hyH,
          show branchWeight T g a x * f x' - branchWeight T g a y * f y' =
            (branchWeight T g a x - branchWeight T g a y) * f x' +
              branchWeight T g a y * (f x' - f y') by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_apply_le_oneSidedSupNorm hf x') (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg hgy_nn]
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd_var ⟨x', y', hxy', rfl⟩) hgy_nn
      · have hyH : y' ∉ H_setᶜ := fun hyH ↦ hxH (hmem_iff.mpr hyH)
        rw [indicator_of_notMem hxH, indicator_of_notMem hyH, mul_zero, mul_zero, sub_self,
          abs_zero]
        exact add_nonneg (mul_nonneg (abs_nonneg _) (oneSidedSupNorm_nonneg f))
          (mul_nonneg hgy_nn (oneSidedVar_nonneg (k + 1) f))
    · have hy : y ∉ oneSidedBranchDomain T a := fun hy ↦
        hx ((oneSidedAgreesUpTo_oneSidedInverseBranch hk1 (fun j hj ↦ (hxy j hj).symm) hy).1)
      rw [branchWeight_of_notMem hx, branchWeight_of_notMem hy, zero_mul, zero_mul, sub_self,
        abs_zero]
      exact add_nonneg (mul_nonneg le_rfl (oneSidedSupNorm_nonneg f))
        (mul_nonneg le_rfl (oneSidedVar_nonneg (k + 1) f))
  calc ∑ a : β,
          |branchWeight T g a x * H_setᶜ.indicator f (oneSidedInverseBranch T a x) -
            branchWeight T g a y * H_setᶜ.indicator f (oneSidedInverseBranch T a y)|
      ≤ ∑ a : β, (|branchWeight T g a x - branchWeight T g a y| * oneSidedSupNorm f +
          branchWeight T g a y * oneSidedVar (k + 1) f) := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : β, |branchWeight T g a x - branchWeight T g a y|) * oneSidedSupNorm f +
          (∑ a : β, branchWeight T g a y) * oneSidedVar (k + 1) f := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (C_wt * ρ ^ k) * oneSidedSupNorm f + 1 * oneSidedVar (k + 1) f := by
        rw [H.sum_branchWeight_ruelleNormalizedWeight y]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hwt hk1 hxy) (oneSidedSupNorm_nonneg f)) le_rfl
    _ = oneSidedVar (k + 1) f + C_wt * ρ ^ k * oneSidedSupNorm f := by ring

/-- Uniform scale-`n` Lasota–Yorke inequality and variation contraction for
`Dynamics.puncturedTransferOp`. -/
theorem lasota_yorke_and_var_punctured
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) {C_wt : ℝ} (hC_wt : 0 ≤ C_wt)
    (hwt : ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : OneSidedMarkovSpace T}, OneSidedAgreesUpTo k x y →
      ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
        branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ C_wt * ρ ^ k)
    {n : ℕ} (hn : 1 ≤ n) {H_set : Set (OneSidedMarkovSpace T)}
    (hH_inv : ∀ u v : OneSidedMarkovSpace T, OneSidedAgreesUpTo n u v → (u ∈ H_set ↔ v ∈ H_set)) :
    (∀ {f : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ f → ∀ M : ℕ,
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[M] f) ∧
        oneSidedSupNorm ((puncturedTransferOp T ψ lam h H_set)^[M] f) ≤ oneSidedSupNorm f ∧
        ρ ^ n * oneSidedHolderSeminorm ρ ((puncturedTransferOp T ψ lam h H_set)^[M] f) ≤
          ρ ^ M * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
            ((C_wt + 2) / (1 - ρ)) * oneSidedSupNorm f) ∧
    (∀ {f : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ f → ∀ m : ℕ,
      oneSidedVar n ((puncturedTransferOp T ψ lam h H_set)^[m] f) ≤
        ρ ^ m * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
          (C_wt / (1 - ρ)) * ρ ^ n * oneSidedSupNorm f) := by
  set L_H := puncturedTransferOp T ψ lam h H_set
  have hstep1 {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
      IsOneSidedHolder ρ (L_H f) ∧
        oneSidedSupNorm (L_H f) ≤ oneSidedSupNorm f ∧
        ρ ^ n * oneSidedHolderSeminorm ρ (L_H f) ≤
          ρ * (ρ ^ n * oneSidedHolderSeminorm ρ f) + (C_wt + 2) * oneSidedSupNorm f ∧
        ∀ k ≥ n, oneSidedVar k (L_H f) ≤
          oneSidedVar (k + 1) f + C_wt * ρ ^ k * oneSidedSupNorm f := by
    have hsup_pt (x : OneSidedMarkovSpace T) : |L_H f x| ≤ oneSidedSupNorm f :=
      H.abs_puncturedTransferOp_iterate_le H_set (oneSidedSupNorm_nonneg f)
        (abs_apply_le_oneSidedSupNorm hf) 1 x
    have hvar_ge (k : ℕ) (hkn : n ≤ k) :
        oneSidedVar k (L_H f) ≤ oneSidedVar (k + 1) f + C_wt * ρ ^ k * oneSidedSupNorm f := by
      refine Real.sSup_le ?_ (add_nonneg (oneSidedVar_nonneg _ f)
        (mul_nonneg (mul_nonneg hC_wt (pow_nonneg H.rho_pos.le k)) (oneSidedSupNorm_nonneg f)))
      rintro _ ⟨x, y, hxy, rfl⟩
      exact H.abs_puncturedTransferOp_sub_le_of_ge hwt hn hH_inv hf hkn hxy
    let H_bound := (ρ ^ n)⁻¹ *
      (ρ * (ρ ^ n * oneSidedHolderSeminorm ρ f) + (C_wt + 2) * oneSidedSupNorm f)
    have hH_nn : 0 ≤ H_bound := by
      have := oneSidedHolderSeminorm_nonneg H.rho_pos f
      have := oneSidedSupNorm_nonneg f
      have := H.rho_pos
      positivity
    have hquot (k : ℕ) (x y : OneSidedMarkovSpace T) (hxy : OneSidedAgreesUpTo k x y) :
        |L_H f x - L_H f y| ≤ H_bound * ρ ^ k := by
      by_cases hkn : k < n
      · have hdiff : |L_H f x - L_H f y| ≤ 2 * oneSidedSupNorm f := by
          linarith [abs_sub (L_H f x) (L_H f y), hsup_pt x, hsup_pt y]
        have hpow_le : ρ ^ n ≤ ρ ^ k :=
          pow_le_pow_of_le_one H.rho_pos.le H.rho_lt_one.le hkn.le
        have h1 : (ρ ^ n)⁻¹ * ρ ^ k ≥ 1 :=
          (one_le_inv_mul₀ (pow_pos H.rho_pos n)).mpr hpow_le
        calc |L_H f x - L_H f y| ≤ 2 * oneSidedSupNorm f := hdiff
          _ ≤ 2 * oneSidedSupNorm f * ((ρ ^ n)⁻¹ * ρ ^ k) :=
              le_mul_of_one_le_right (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg f)) h1
          _ ≤ (ρ * (ρ ^ n * oneSidedHolderSeminorm ρ f) + (C_wt + 2) * oneSidedSupNorm f) *
                ((ρ ^ n)⁻¹ * ρ ^ k) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity [H.rho_pos])
              have := mul_nonneg H.rho_pos.le (mul_nonneg (pow_nonneg H.rho_pos.le n)
                (oneSidedHolderSeminorm_nonneg H.rho_pos f))
              have := mul_nonneg hC_wt (oneSidedSupNorm_nonneg f)
              linarith
          _ = H_bound * ρ ^ k := by dsimp [H_bound]; ring
      · have hge : n ≤ k := Nat.le_of_not_lt hkn
        have hpt := H.abs_puncturedTransferOp_sub_le_of_ge hwt hn hH_inv hf hge hxy
        have hvar_le : oneSidedVar (k + 1) f ≤ oneSidedHolderSeminorm ρ f * ρ ^ (k + 1) := by
          have h1 : oneSidedVar (k + 1) f / ρ ^ (k + 1) ≤ oneSidedHolderSeminorm ρ f := by
            rw [oneSidedHolderSeminorm_def]; exact le_csSup hf.2.2 ⟨k + 1, rfl⟩
          exact (div_le_iff₀ (pow_pos H.rho_pos (k + 1))).mp h1
        have hpow_n_le_1 : ρ ^ n ≤ 1 := pow_le_one₀ H.rho_pos.le H.rho_lt_one.le
        calc |L_H f x - L_H f y|
            ≤ oneSidedHolderSeminorm ρ f * ρ ^ (k + 1) + C_wt * ρ ^ k * oneSidedSupNorm f :=
              by linarith
          _ = (ρ * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
                C_wt * ρ ^ n * oneSidedSupNorm f) * ((ρ ^ n)⁻¹ * ρ ^ k) := by
              have hne : ρ ^ n ≠ 0 := (pow_pos H.rho_pos n).ne'
              rw [pow_succ]; field_simp [hne]
          _ ≤ (ρ * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
                (C_wt + 2) * oneSidedSupNorm f) * ((ρ ^ n)⁻¹ * ρ ^ k) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity [H.rho_pos])
              have hle_wt : C_wt * ρ ^ n * oneSidedSupNorm f ≤
                  C_wt * 1 * oneSidedSupNorm f :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_n_le_1 hC_wt)
                  (oneSidedSupNorm_nonneg f)
              have := oneSidedSupNorm_nonneg f
              linarith
          _ = H_bound * ρ ^ k := by dsimp [H_bound]; ring
    obtain ⟨hhol, hsup, hsemi, _⟩ :=
      isOneSidedHolder_of_bounds H.rho_pos (oneSidedSupNorm_nonneg f) hH_nn hsup_pt hquot
    refine ⟨hhol, hsup, ?_, hvar_ge⟩
    calc ρ ^ n * oneSidedHolderSeminorm ρ (L_H f)
        ≤ ρ ^ n * H_bound := mul_le_mul_of_nonneg_left hsemi (pow_nonneg H.rho_pos.le n)
      _ = ρ * (ρ ^ n * oneSidedHolderSeminorm ρ f) + (C_wt + 2) * oneSidedSupNorm f := by
          dsimp [H_bound]; rw [← mul_assoc, mul_inv_cancel₀ (pow_pos H.rho_pos n).ne', one_mul]
  have hpart1 : ∀ {f : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ f → ∀ M : ℕ,
      IsOneSidedHolder ρ (L_H^[M] f) ∧
        oneSidedSupNorm (L_H^[M] f) ≤ oneSidedSupNorm f ∧
        ρ ^ n * oneSidedHolderSeminorm ρ (L_H^[M] f) ≤
          ρ ^ M * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
            ((C_wt + 2) / (1 - ρ)) * oneSidedSupNorm f := by
    intro f hf M
    induction M with
    | zero =>
      refine ⟨hf, le_rfl, ?_⟩
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg
        (div_nonneg (by linarith) (sub_nonneg.mpr H.rho_lt_one.le)) (oneSidedSupNorm_nonneg f))
    | succ M ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hhol1, hsup1, hsemi1, _⟩ := hstep1 ih.1
      refine ⟨hhol1, hsup1.trans ih.2.1, ?_⟩
      calc ρ ^ n * oneSidedHolderSeminorm ρ (L_H (L_H^[M] f))
          ≤ ρ * (ρ ^ n * oneSidedHolderSeminorm ρ (L_H^[M] f)) +
              (C_wt + 2) * oneSidedSupNorm (L_H^[M] f) := hsemi1
        _ ≤ ρ * (ρ ^ M * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
              ((C_wt + 2) / (1 - ρ)) * oneSidedSupNorm f) +
              (C_wt + 2) * oneSidedSupNorm f :=
            add_le_add (mul_le_mul_of_nonneg_left ih.2.2 H.rho_pos.le)
              (mul_le_mul_of_nonneg_left ih.2.1 (by linarith))
        _ = ρ ^ (M + 1) * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
              ((C_wt + 2) / (1 - ρ)) * oneSidedSupNorm f := by
            have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr H.rho_lt_one.ne'
            rw [pow_succ']; field_simp [h1]; ring
  refine ⟨hpart1, fun {f} hf m ↦ ?_⟩
  have hvar_iter : ∀ (j : ℕ) (k : ℕ), n ≤ k →
      oneSidedVar k (L_H^[j] f) ≤
        oneSidedVar (k + j) f +
          C_wt * (∑ i ∈ Finset.range j, ρ ^ (k + i)) * oneSidedSupNorm f := by
    intro j
    induction j with
    | zero => intro k _; simp
    | succ j ih =>
      intro k hk
      rw [Function.iterate_succ_apply']
      obtain ⟨_, _, _, hvar_ge⟩ := hstep1 (hpart1 hf j).1
      calc oneSidedVar k (L_H (L_H^[j] f))
          ≤ oneSidedVar (k + 1) (L_H^[j] f) + C_wt * ρ ^ k * oneSidedSupNorm (L_H^[j] f) :=
            hvar_ge k hk
        _ ≤ (oneSidedVar (k + 1 + j) f +
              C_wt * (∑ i ∈ Finset.range j, ρ ^ (k + 1 + i)) * oneSidedSupNorm f) +
              C_wt * ρ ^ k * oneSidedSupNorm f :=
            add_le_add (ih (k + 1) (by omega))
              (mul_le_mul_of_nonneg_left (hpart1 hf j).2.1
                (mul_nonneg hC_wt (pow_nonneg H.rho_pos.le k)))
        _ = oneSidedVar (k + (j + 1)) f +
              C_wt * (∑ i ∈ Finset.range (j + 1), ρ ^ (k + i)) * oneSidedSupNorm f := by
            rw [Finset.sum_range_succ', add_zero, show k + 1 + j = k + (j + 1) by omega]
            simp_rw [show ∀ i, k + 1 + i = k + (i + 1) by intro i; omega, pow_add]
            ring
  have hv := hvar_iter m n le_rfl
  have hvar_nm : oneSidedVar (n + m) f ≤ ρ ^ m * (ρ ^ n * oneSidedHolderSeminorm ρ f) := by
    have h1 : oneSidedVar (n + m) f / ρ ^ (n + m) ≤ oneSidedHolderSeminorm ρ f := by
      rw [oneSidedHolderSeminorm_def]; exact le_csSup hf.2.2 ⟨n + m, rfl⟩
    have h2 := (div_le_iff₀ (pow_pos H.rho_pos (n + m))).mp h1
    rw [pow_add] at h2; linarith
  have hgeom : ∑ i ∈ Finset.range m, ρ ^ (n + i) ≤ (1 / (1 - ρ)) * ρ ^ n := by
    simp_rw [pow_add, ← Finset.mul_sum]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg H.rho_pos.le n)
    rw [geom_sum_eq H.rho_lt_one.ne,
      show (ρ ^ m - 1) / (ρ - 1) = (1 - ρ ^ m) / (1 - ρ) by
        have h1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr H.rho_lt_one.ne
        have h2 : 1 - ρ ≠ 0 := sub_ne_zero.mpr H.rho_lt_one.ne'
        field_simp [h1, h2]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg H.rho_pos.le m])
      (sub_nonneg.mpr H.rho_lt_one.le)
  calc oneSidedVar n (L_H^[m] f)
      ≤ oneSidedVar (n + m) f +
          C_wt * (∑ i ∈ Finset.range m, ρ ^ (n + i)) * oneSidedSupNorm f := hv
    _ ≤ ρ ^ m * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
          C_wt * ((1 / (1 - ρ)) * ρ ^ n) * oneSidedSupNorm f :=
        add_le_add hvar_nm (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgeom hC_wt) (oneSidedSupNorm_nonneg f))
    _ = ρ ^ m * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
          (C_wt / (1 - ρ)) * ρ ^ n * oneSidedSupNorm f := by ring

variable [MeasurableSingletonClass β]

/-- `(n + m)`-step `L^1(ν) → L^∞` cylinder smoothing estimate for
`Dynamics.puncturedTransferOp`. -/
theorem sup_smoothing_punctured [DecidableEq β]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {C_kern : ℝ} (hC_kern : 0 < C_kern)
    (hkern : ∀ (k : ℕ) (w : Fin k → β) (y : OneSidedMarkovSpace T),
      (normalizedTransferOp T ψ lam h)^[k]
          ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y ≤
        C_kern * ν.real (oneSidedCylinder T w))
    {C_wt : ℝ} (hC_wt : 0 ≤ C_wt)
    (hwt : ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : OneSidedMarkovSpace T}, OneSidedAgreesUpTo k x y →
      ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
        branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ C_wt * ρ ^ k)
    {n : ℕ} (hn : 1 ≤ n) {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    (hH_inv : ∀ u v : OneSidedMarkovSpace T, OneSidedAgreesUpTo n u v → (u ∈ H_set ↔ v ∈ H_set))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) (m : ℕ) :
    oneSidedSupNorm ((puncturedTransferOp T ψ lam h H_set)^[n + m] f) ≤
      C_kern * (∫ x, |f x| ∂ν) +
        (ρ ^ m + (C_wt / (1 - ρ)) * ρ ^ n) * scaleNorm ρ n f := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  have hh_ne : ∀ z, h z ≠ 0 := fun z ↦ (H.eigenfunc_pos z).ne'
  obtain ⟨hLY, hvar_m⟩ := H.lasota_yorke_and_var_punctured hC_wt hwt hn hH_inv
  set L_H := puncturedTransferOp T ψ lam h H_set
  set g := L_H^[m] f
  have hg_hol : IsOneSidedHolder ρ g := (hLY hf m).1
  have hg_abs_int : Integrable (fun x ↦ |g x|) ν :=
    (hg_hol.integrable H.rho_lt_one ν).norm
  have hbdd_varg : BddAbove {r : ℝ | ∃ u v : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo n u v ∧ r = |g u - g v|} :=
    ⟨2 * oneSidedSupNorm g, by
      rintro _ ⟨u, v, _, rfl⟩
      linarith [abs_sub (g u) (g v), abs_apply_le_oneSidedSupNorm hg_hol u,
        abs_apply_le_oneSidedSupNorm hg_hol v]⟩
  have hpt_cyl (z : OneSidedMarkovSpace T) :
      |g z| ≤
        (∑ w : Fin n → β,
          ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
            (oneSidedCylinder T w).indicator (fun _ ↦ 1) z) + oneSidedVar n g := by
    let w₀ : Fin n → β := fun j ↦ z.1 j.1
    have hzw₀ : z ∈ oneSidedCylinder T w₀ := fun _ ↦ rfl
    have hsum_eq :
        (∑ w : Fin n → β,
          ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
            (oneSidedCylinder T w).indicator (fun _ ↦ 1) z) =
          (∫ x in oneSidedCylinder T w₀, |g x| ∂ν) / ν.real (oneSidedCylinder T w₀) := by
      rw [Finset.sum_eq_single w₀]
      · rw [indicator_of_mem hzw₀, mul_one]
      · intro w _ hw
        have hnot : z ∉ oneSidedCylinder T w := fun hzw ↦
          hw (funext fun j ↦ (hzw j).symm)
        rw [indicator_of_notMem hnot, mul_zero]
      · simp
    rw [hsum_eq]
    have hpos_w₀ : 0 < ν.real (oneSidedCylinder T w₀) :=
      hν_gibbs.cylinder_measureReal_pos z n
    have hpt_on : ∀ x ∈ oneSidedCylinder T w₀, |g z| - oneSidedVar n g ≤ |g x| := fun x hx ↦ by
      have hagr : OneSidedAgreesUpTo n z x := fun i hi ↦ (hx ⟨i, hi⟩).symm
      have h1 : |g z - g x| ≤ oneSidedVar n g := le_csSup hbdd_varg ⟨z, x, hagr, rfl⟩
      linarith [abs_sub_abs_le_abs_sub (g z) (g x)]
    have hint := setIntegral_mono_on (integrable_const _).integrableOn hg_abs_int.integrableOn
      (measurableSet_oneSidedCylinder T w₀) hpt_on
    rw [setIntegral_const, smul_eq_mul] at hint
    have hdiv : |g z| - oneSidedVar n g ≤
        (∫ x in oneSidedCylinder T w₀, |g x| ∂ν) / ν.real (oneSidedCylinder T w₀) :=
      (le_div_iff₀ hpos_w₀).mpr (by rw [mul_comm]; exact hint)
    linarith
  have hdisj : ((Finset.univ : Finset (Fin n → β)) : Set (Fin n → β)).PairwiseDisjoint
      (oneSidedCylinder T) := by
    intro w₁ _ w₂ _ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    ext j; exact (hx₁ j).symm.trans (hx₂ j)
  have huniv : (⋃ w ∈ (Finset.univ : Finset (Fin n → β)), oneSidedCylinder T w) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
      exact ⟨fun j ↦ x.1 j.1, fun _ ↦ rfl⟩
  have hsum_int_g : ∑ w : Fin n → β, ∫ x in oneSidedCylinder T w, |g x| ∂ν = ∫ x, |g x| ∂ν := by
    rw [← MeasureTheory.integral_biUnion_finset Finset.univ
        (fun w _ ↦ measurableSet_oneSidedCylinder T w) hdisj
        (fun _ _ ↦ hg_abs_int.integrableOn), huniv, Measure.restrict_univ]
  have hpt_y (y : OneSidedMarkovSpace T) :
      |(L_H^[n + m] f) y| ≤
        C_kern * (∫ x, |f x| ∂ν) +
          (ρ ^ m + (C_wt / (1 - ρ)) * ρ ^ n) * scaleNorm ρ n f := by
    rw [Function.iterate_add_apply]
    have h1 : |(L_H^[n] g) y| ≤ (normalizedTransferOp T ψ lam h)^[n] (fun z ↦ |g z|) y :=
      H.abs_puncturedTransferOp_iterate_le_normalized H_set g n y
    have h2 := H.normalizedTransferOp_iterate_mono hpt_cyl n y
    have hlin :
        (normalizedTransferOp T ψ lam h)^[n]
          (fun z ↦ (∑ w : Fin n → β,
            ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
              (oneSidedCylinder T w).indicator (fun _ ↦ 1) z) + oneSidedVar n g) y =
          (∑ w : Fin n → β,
            ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
              (normalizedTransferOp T ψ lam h)^[n]
                ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y) + oneSidedVar n g := by
      rw [normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne]
      have hsum_op : ∀ (s : Finset (Fin n → β)) (z : OneSidedMarkovSpace T),
          (sftBranchTransferOp T (ruelleNormalizedWeight T ψ lam h))^[n]
            (fun u ↦ ∑ w ∈ s,
              ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
                (oneSidedCylinder T w).indicator (fun _ ↦ 1) u) z =
            ∑ w ∈ s,
              ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
                (sftBranchTransferOp T (ruelleNormalizedWeight T ψ lam h))^[n]
                  ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) z := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro z
          simp only [Finset.sum_empty]
          rw [show (fun _ : OneSidedMarkovSpace T ↦ (0 : ℝ)) =
              (0 : ℝ) • fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp,
            sftBranchTransferOp_iterate_smul, zero_mul]
        | insert a s ha ih =>
          intro z
          simp_rw [Finset.sum_insert ha]
          have hsplit := sftBranchTransferOp_iterate_add T (ruelleNormalizedWeight T ψ lam h)
            (fun u ↦ ((∫ x in oneSidedCylinder T a, |g x| ∂ν) / ν.real (oneSidedCylinder T a)) *
              (oneSidedCylinder T a).indicator (fun _ ↦ 1) u)
            (fun u ↦ ∑ w ∈ s, ((∫ x in oneSidedCylinder T w, |g x| ∂ν) /
              ν.real (oneSidedCylinder T w)) * (oneSidedCylinder T w).indicator (fun _ ↦ 1) u) n z
          have hsmul_a := sftBranchTransferOp_iterate_smul T (ruelleNormalizedWeight T ψ lam h)
            ((∫ x in oneSidedCylinder T a, |g x| ∂ν) / ν.real (oneSidedCylinder T a))
            ((oneSidedCylinder T a).indicator (fun _ ↦ 1)) n z
          change _ = _
          rw [show (fun u ↦
              ((∫ x in oneSidedCylinder T a, |g x| ∂ν) / ν.real (oneSidedCylinder T a)) *
                (oneSidedCylinder T a).indicator (fun _ ↦ 1) u +
              ∑ w ∈ s, ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
                (oneSidedCylinder T w).indicator (fun _ ↦ 1) u) =
            (fun u ↦ ((∫ x in oneSidedCylinder T a, |g x| ∂ν) / ν.real (oneSidedCylinder T a)) *
                (oneSidedCylinder T a).indicator (fun _ ↦ 1) u) +
              (fun u ↦ ∑ w ∈ s, ((∫ x in oneSidedCylinder T w, |g x| ∂ν) /
                ν.real (oneSidedCylinder T w)) * (oneSidedCylinder T w).indicator (fun _ ↦ 1) u)
            by rfl, hsplit, ih z, ← hsmul_a]
          rfl
      have hconst_op :
          (sftBranchTransferOp T (ruelleNormalizedWeight T ψ lam h))^[n]
            (fun _ ↦ oneSidedVar n g) y = oneSidedVar n g := by
        rw [show (fun _ : OneSidedMarkovSpace T ↦ oneSidedVar n g) =
            (oneSidedVar n g) • (fun _ ↦ (1 : ℝ)) from funext fun _ ↦ by simp,
          sftBranchTransferOp_iterate_smul,
          ← normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne,
          H.normalizedTransferOp_iterate_one n y, mul_one]
      have hadd_op := sftBranchTransferOp_iterate_add T (ruelleNormalizedWeight T ψ lam h)
        (fun u ↦ ∑ w : Fin n → β,
          ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
            (oneSidedCylinder T w).indicator (fun _ ↦ 1) u)
        (fun _ ↦ oneSidedVar n g) n y
      change _ = _
      rw [show (fun z ↦ (∑ w : Fin n → β,
            ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
              (oneSidedCylinder T w).indicator (fun _ ↦ 1) z) + oneSidedVar n g) =
          (fun u ↦ ∑ w : Fin n → β,
            ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
              (oneSidedCylinder T w).indicator (fun _ ↦ 1) u) +
            (fun _ ↦ oneSidedVar n g) by rfl, hadd_op, hsum_op Finset.univ y, hconst_op]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← normalizedTransferOp_iterate_eq_sftBranchTransferOp hh_ne]
    have hsum_kern :
        (∑ w : Fin n → β,
          ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
            (normalizedTransferOp T ψ lam h)^[n]
              ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y) ≤
          C_kern * ∫ x, |g x| ∂ν := by
      rw [← hsum_int_g, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hint_nn : 0 ≤ ∫ x in oneSidedCylinder T w, |g x| ∂ν :=
        setIntegral_nonneg (measurableSet_oneSidedCylinder T w) fun _ _ ↦ abs_nonneg _
      by_cases hw0 : ν.real (oneSidedCylinder T w) = 0
      · rw [hw0, div_zero, zero_mul]
        exact mul_nonneg hC_kern.le hint_nn
      · calc ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
                (normalizedTransferOp T ψ lam h)^[n]
                  ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y
            ≤ ((∫ x in oneSidedCylinder T w, |g x| ∂ν) / ν.real (oneSidedCylinder T w)) *
                (C_kern * ν.real (oneSidedCylinder T w)) :=
              mul_le_mul_of_nonneg_left (hkern n w y) (div_nonneg hint_nn measureReal_nonneg)
          _ = C_kern * ∫ x in oneSidedCylinder T w, |g x| ∂ν := by field_simp [hw0]
    have hint_g_le_f : ∫ x, |g x| ∂ν ≤ ∫ x, |f x| ∂ν :=
      H.integral_abs_puncturedTransferOp_iterate_le hH_meas (hf.measurable H.rho_lt_one)
        (oneSidedSupNorm_nonneg f) (abs_apply_le_oneSidedSupNorm hf) m
    have hv_le : oneSidedVar n g ≤
        (ρ ^ m + (C_wt / (1 - ρ)) * ρ ^ n) * scaleNorm ρ n f := by
      calc oneSidedVar n g
          ≤ ρ ^ m * (ρ ^ n * oneSidedHolderSeminorm ρ f) +
              (C_wt / (1 - ρ)) * ρ ^ n * oneSidedSupNorm f := hvar_m hf m
        _ ≤ ρ ^ m * scaleNorm ρ n f +
              (C_wt / (1 - ρ)) * ρ ^ n * scaleNorm ρ n f :=
            add_le_add
              (mul_le_mul_of_nonneg_left (mul_oneSidedHolderSeminorm_le_scaleNorm ρ n f)
                (pow_nonneg H.rho_pos.le m))
              (mul_le_mul_of_nonneg_left (oneSidedSupNorm_le_scaleNorm H.rho_pos n f)
                (mul_nonneg (div_nonneg hC_wt (sub_nonneg.mpr H.rho_lt_one.le))
                  (pow_nonneg H.rho_pos.le n)))
        _ = (ρ ^ m + (C_wt / (1 - ρ)) * ρ ^ n) * scaleNorm ρ n f := by ring
    linarith [mul_le_mul_of_nonneg_left hint_g_le_f hC_kern.le]
  refine Real.sSup_le ?_ (by
    have hint_f_nn : 0 ≤ ∫ x, |f x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
    have := scaleNorm_nonneg H.rho_pos n f
    have := sub_nonneg.mpr H.rho_lt_one.le
    positivity [H.rho_pos])
  rintro _ ⟨y, rfl⟩
  exact hpt_y y

end IsRuelleGibbsEquilibrium

end ScaleNormAndLasotaYorke

end Dynamics
