module

public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.Basic
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Nonautonomous Linear ODE Systems and Propagators on Open Rays

This module develops nonautonomous linear differential equations $x' = A(t)x$ on an open ray
$I(a_0) = (a_0, \infty) \subseteq \mathbb{R}$ (`PaperLib.Dynamics.openRay a₀`) for continuous
operator-valued coefficients $A : \mathbb{R} \to E \to_L[\mathbb{R}] E$ in a Banach space $E$,
constructing the canonical two-sided Cauchy propagator `PaperLib.Dynamics.rayODEEvol` from clamped
Dyson series (`TauCeti.dysonSeriesLeft` and `TauCeti.dysonSeries`), establishing its two-sided
evolution family, joint continuity, differentiability, uniqueness, and fundamental-operator laws,
lifting to the Taylor-normed complexification `TauCeti.Complexification E`, bridging
finite-dimensional matrix ODEs $y' = A(t) y$ via bases and linear equivalences, and giving concrete
examples including the singular nonautonomous ODE $x' = -(1/t)x$ on $(0, \infty)$.

## Main declarations

- `PaperLib.Dynamics.IsRayLinearSol`, `PaperLib.Dynamics.isRayLinearSol_def`,
  `PaperLib.Dynamics.isRayLinearSol_iff`: classical solution predicate on `openRay a₀`, with
  linearity (`zero`, `add`, `smul`, `neg`, `sub`), continuity (`continuousOn`), and ray-restriction
  (`of_le`) lemmas.
- `PaperLib.Dynamics.IsFundamentalOp`, `PaperLib.Dynamics.isFundamentalOp_def`,
  `PaperLib.Dynamics.isFundamentalOp_iff`: invertible operator-valued fundamental solution predicate
  on `openRay a₀`, with continuity and column-solution properties.
- `PaperLib.Dynamics.rayODEEvol`, `PaperLib.Dynamics.rayODEEvol_def`,
  `PaperLib.Dynamics.rayODEEvol_eq_dysonSeriesLeft_comp_of_le`, `PaperLib.Dynamics.rayODEEvol_self`,
  `PaperLib.Dynamics.rayODEEvol_hasDerivAt_fst`, `PaperLib.Dynamics.rayODEEvol_hasDerivAt_snd`,
  `PaperLib.Dynamics.rayODEEvol_comp`, `PaperLib.Dynamics.rayODEEvol_comp_symm`,
  `PaperLib.Dynamics.rayODEEvol_isUnit`, `PaperLib.Dynamics.isTwoSidedEvolutionFamily_rayODEEvol`,
  `PaperLib.Dynamics.continuousOn_rayODEEvol`, `PaperLib.Dynamics.isRayLinearSol_rayODEEvol_apply`,
  `PaperLib.Dynamics.IsRayLinearSol.eq_rayODEEvol_apply`,
  `PaperLib.Dynamics.isFundamentalOp_rayODEEvol`,
  `PaperLib.Dynamics.IsFundamentalOp.comp_inv_eq_rayODEEvol`,
  `PaperLib.Dynamics.IsFundamentalOp.eq_mul_const`,
  `PaperLib.Dynamics.IsFundamentalOp.isRayLinearSol_apply_iff`: canonical Cauchy propagator
  constructed via clamping `t ↦ A (max t (min τ σ))`, independence of the clamping threshold,
  two-sided groupoid and evolution-family properties, joint operator-norm continuity, and complete
  characterization of vector and fundamental solutions.
- `PaperLib.Dynamics.IsComplexRayLinearSol`, `PaperLib.Dynamics.isComplexRayLinearSol_def`,
  `PaperLib.Dynamics.isComplexRayLinearSol_iff`,
  `PaperLib.Dynamics.isComplexRayLinearSol_complexify_rayODEEvol_apply`,
  `PaperLib.Dynamics.complexify_rayODEEvol`,
  `PaperLib.Dynamics.IsComplexRayLinearSol.eq_complexify_rayODEEvol_apply`,
  `PaperLib.Dynamics.IsFundamentalOp.isComplexRayLinearSol_apply_iff`: complexified linear ODE
  solutions on `TauCeti.Complexification E`.
- `PaperLib.Dynamics.matrixCLM`, `PaperLib.Dynamics.matrixCLMOfEquiv`,
  `PaperLib.Dynamics.isRayLinearSol_matrixCLM_iff`, `PaperLib.Dynamics.rayODEEvol_matrixCLM_mulVec`,
  `PaperLib.Dynamics.isFundamentalOp_matrixCLM_iff`,
  `PaperLib.Dynamics.rayODEEvol_matrixCLM_eq_mul_inv`: algebra-isomorphism bridge between
  time-dependent square matrices `Matrix ι ι ℝ` and bounded operators on finite-dimensional real
  normed spaces equipped with a basis or coordinate equivalence.
- `PaperLib.Dynamics.rayODEEvol_zero`,
  `PaperLib.Dynamics.isTwoSidedEvolutionFamily_rayODEEvol_zero`,
  `PaperLib.Dynamics.isFundamentalOp_inv_id`, `PaperLib.Dynamics.rayODEEvol_neg_inv_id`,
  `PaperLib.Dynamics.isTwoSidedEvolutionFamily_rayODEEvol_neg_inv_id`,
  `PaperLib.Dynamics.not_isFundamentalOp_zero_zero`: concrete examples (the zero generator, the
  singular nonautonomous equation $x' = -(1/t)x$ on $(0, \infty)$, and non-invertibility of the
  zero operator on nontrivial spaces).
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Solutions and fundamental operators on open rays -/

section RayLinearSol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a classical solution of `x' = A(t) x` on `openRay a₀` if it has
derivative `A t (x t)` at every `t ∈ openRay a₀`. -/
def IsRayLinearSol (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ openRay a₀, HasDerivAt x (A t (x t)) t

/-- Definitional characterization of `IsRayLinearSol`. -/
theorem isRayLinearSol_def (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (x : ℝ → E) :
    IsRayLinearSol A a₀ x ↔ ∀ t ∈ openRay a₀, HasDerivAt x (A t (x t)) t :=
  Iff.rfl

@[grind =]
theorem isRayLinearSol_iff {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ} {x : ℝ → E} :
    IsRayLinearSol A a₀ x ↔ ∀ t ∈ openRay a₀, HasDerivAt x (A t (x t)) t :=
  Iff.rfl

namespace IsRayLinearSol

variable {A : ℝ → E →L[ℝ] E} {a₀ b₀ : WithBot ℝ} {x y : ℝ → E}

/-- Derivative of a ray linear solution at a point `t ∈ openRay a₀`. -/
theorem hasDerivAt (hx : IsRayLinearSol A a₀ x) {t : ℝ} (ht : t ∈ openRay a₀) :
    HasDerivAt x (A t (x t)) t :=
  hx t ht

/-- The zero curve is a solution of `x' = A(t) x` on every open ray. -/
theorem zero (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) : IsRayLinearSol A a₀ 0 := by
  intro t _
  change HasDerivAt (fun _ : ℝ ↦ (0 : E)) (A t 0) t
  rw [map_zero]
  exact hasDerivAt_const t (0 : E)

/-- The sum of two solutions of `x' = A(t) x` on `openRay a₀` is a solution. -/
theorem add (hx : IsRayLinearSol A a₀ x) (hy : IsRayLinearSol A a₀ y) :
    IsRayLinearSol A a₀ (x + y) := by
  intro t ht
  simpa only [Pi.add_apply, map_add] using (hx t ht).add (hy t ht)

/-- A scalar multiple of a solution of `x' = A(t) x` on `openRay a₀` is a solution. -/
theorem smul (hx : IsRayLinearSol A a₀ x) (c : ℝ) : IsRayLinearSol A a₀ (c • x) := by
  intro t ht
  simpa only [Pi.smul_apply, map_smul] using (hx t ht).const_smul c

/-- The negation of a solution of `x' = A(t) x` on `openRay a₀` is a solution. -/
theorem neg (hx : IsRayLinearSol A a₀ x) : IsRayLinearSol A a₀ (-x) := by
  intro t ht
  simpa only [Pi.neg_apply, map_neg] using (hx t ht).neg

/-- The difference of two solutions of `x' = A(t) x` on `openRay a₀` is a solution. -/
theorem sub (hx : IsRayLinearSol A a₀ x) (hy : IsRayLinearSol A a₀ y) :
    IsRayLinearSol A a₀ (x - y) := by
  intro t ht
  simpa only [Pi.sub_apply, map_sub] using (hx t ht).sub (hy t ht)

/-- Every solution of `x' = A(t) x` on `openRay a₀` is continuous on `openRay a₀`. -/
theorem continuousOn (hx : IsRayLinearSol A a₀ x) : ContinuousOn x (openRay a₀) :=
  fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt

/-- Restricting a solution from `openRay b₀` to a smaller ray `openRay a₀` (`b₀ ≤ a₀`). -/
theorem of_le (hx : IsRayLinearSol A b₀ x) (hba : b₀ ≤ a₀) : IsRayLinearSol A a₀ x :=
  fun t ht ↦ hx t (openRay_subset_openRay_of_le hba ht)

end IsRayLinearSol

/-- An operator-valued function `Φ : ℝ → E →L[ℝ] E` is a *fundamental operator* of
`x' = A(t) x` on `openRay a₀` if `Φ'(t) = A(t) ∘ Φ(t)` and `Φ(t)` is a unit in `E →L[ℝ] E`
for every `t ∈ openRay a₀`. -/
def IsFundamentalOp (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (Φ : ℝ → E →L[ℝ] E) : Prop :=
  (∀ t ∈ openRay a₀, HasDerivAt Φ ((A t).comp (Φ t)) t) ∧ (∀ t ∈ openRay a₀, IsUnit (Φ t))

/-- Definitional characterization of `IsFundamentalOp`. -/
theorem isFundamentalOp_def (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (Φ : ℝ → E →L[ℝ] E) :
    IsFundamentalOp A a₀ Φ ↔
      (∀ t ∈ openRay a₀, HasDerivAt Φ ((A t).comp (Φ t)) t) ∧
      (∀ t ∈ openRay a₀, IsUnit (Φ t)) :=
  Iff.rfl

@[grind =]
theorem isFundamentalOp_iff {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ} {Φ : ℝ → E →L[ℝ] E} :
    IsFundamentalOp A a₀ Φ ↔
      (∀ t ∈ openRay a₀, HasDerivAt Φ ((A t).comp (Φ t)) t) ∧
      (∀ t ∈ openRay a₀, IsUnit (Φ t)) :=
  Iff.rfl

namespace IsFundamentalOp

variable {A : ℝ → E →L[ℝ] E} {a₀ b₀ : WithBot ℝ} {Φ : ℝ → E →L[ℝ] E}

/-- Derivative of a fundamental operator at a point `t ∈ openRay a₀`. -/
theorem hasDerivAt (hΦ : IsFundamentalOp A a₀ Φ) {t : ℝ} (ht : t ∈ openRay a₀) :
    HasDerivAt Φ ((A t).comp (Φ t)) t :=
  hΦ.1 t ht

/-- Invertibility of `Φ t` in `E →L[ℝ] E` at every `t ∈ openRay a₀`. -/
theorem isUnit (hΦ : IsFundamentalOp A a₀ Φ) {t : ℝ} (ht : t ∈ openRay a₀) :
    IsUnit (Φ t) :=
  hΦ.2 t ht

/-- A fundamental operator on `openRay a₀` is operator-norm continuous on `openRay a₀`. -/
theorem continuousOn (hΦ : IsFundamentalOp A a₀ Φ) : ContinuousOn Φ (openRay a₀) :=
  fun _ ht ↦ (hΦ.hasDerivAt ht).continuousAt.continuousWithinAt

/-- Every column `t ↦ Φ t v` of a fundamental operator is a solution of `x' = A(t) x`. -/
theorem isRayLinearSol_apply (hΦ : IsFundamentalOp A a₀ Φ) (v : E) :
    IsRayLinearSol A a₀ (fun t ↦ Φ t v) := by
  intro t ht
  simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
    (hΦ.hasDerivAt ht).clm_apply (hasDerivAt_const t v)

/-- Restricting a fundamental operator from `openRay b₀` to a smaller ray `openRay a₀`. -/
theorem of_le (hΦ : IsFundamentalOp A b₀ Φ) (hba : b₀ ≤ a₀) : IsFundamentalOp A a₀ Φ :=
  ⟨fun _ ht ↦ hΦ.hasDerivAt (openRay_subset_openRay_of_le hba ht),
   fun _ ht ↦ hΦ.isUnit (openRay_subset_openRay_of_le hba ht)⟩

end IsFundamentalOp

end RayLinearSol

/-! ### 2. Clamped Dyson series and canonical propagator `rayODEEvol` -/

section RayODEEvol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def clampA (A : ℝ → E →L[ℝ] E) (c t : ℝ) : E →L[ℝ] E :=
  A (max t c)

private lemma clampA_eq_self (A : ℝ → E →L[ℝ] E) {c t : ℝ} (hct : c ≤ t) :
    clampA A c t = A t := by
  rw [clampA, max_eq_left hct]

private lemma continuous_clampA {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c : ℝ} (hc : c ∈ openRay a₀) :
    Continuous (clampA A c) :=
  hA.comp_continuous (continuous_id.max continuous_const) fun t ↦
    mem_openRay_of_le hc (le_max_right t c)

private noncomputable def clampedEvol (A : ℝ → E →L[ℝ] E) (c t s : ℝ) : E →L[ℝ] E :=
  (TauCeti.dysonSeriesLeft (clampA A c) t).comp (TauCeti.dysonSeries (-clampA A c) s)

/-- Canonical two-sided Cauchy propagator of `x' = A(t) x` on `openRay a₀`, constructed from
left and right Dyson series clamped at `min t s` for `t, s ∈ openRay a₀` (and `id` outside). -/
noncomputable def rayODEEvol (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (t s : ℝ) : E →L[ℝ] E :=
  if a₀ < (t : WithBot ℝ) ∧ a₀ < (s : WithBot ℝ) then
    (TauCeti.dysonSeriesLeft (fun u ↦ A (max u (min t s))) t).comp
      (TauCeti.dysonSeries (-(fun u ↦ A (max u (min t s)))) s)
  else
    ContinuousLinearMap.id ℝ E

/-- Definitional characterization of `rayODEEvol`. -/
theorem rayODEEvol_def (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ) (t s : ℝ) :
    rayODEEvol A a₀ t s =
      if a₀ < (t : WithBot ℝ) ∧ a₀ < (s : WithBot ℝ) then
        (TauCeti.dysonSeriesLeft (fun u ↦ A (max u (min t s))) t).comp
          (TauCeti.dysonSeries (-(fun u ↦ A (max u (min t s)))) s)
      else
        ContinuousLinearMap.id ℝ E := by
  rfl

private lemma rayODEEvol_eq_clampedEvol {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ} {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    rayODEEvol A a₀ t s = clampedEvol A (min t s) t s := by
  have hmem : a₀ < (t : WithBot ℝ) ∧ a₀ < (s : WithBot ℝ) :=
    ⟨mem_openRay.mp ht, mem_openRay.mp hs⟩
  rw [rayODEEvol_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  rfl

private lemma rayODEEvol_eq_id_of_not_mem {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ} {t s : ℝ}
    (h : ¬ (t ∈ openRay a₀ ∧ s ∈ openRay a₀)) :
    rayODEEvol A a₀ t s = ContinuousLinearMap.id ℝ E := by
  have h' : ¬ (a₀ < (t : WithBot ℝ) ∧ a₀ < (s : WithBot ℝ)) := by
    simpa only [mem_openRay] using h
  rw [rayODEEvol_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h']

private lemma min_mem_openRay {a₀ : WithBot ℝ} {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) : min t s ∈ openRay a₀ := by
  rcases le_total t s with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private lemma exists_mem_openRay_lt {a₀ : WithBot ℝ} {t : ℝ} (ht : t ∈ openRay a₀) :
    ∃ c ∈ openRay a₀, c < t := by
  cases a₀ with
  | bot => exact ⟨t - 1, by simp, by linarith⟩
  | coe a =>
    have ha : a < t := by simpa only [openRay_coe, Set.mem_Ioi] using ht
    exact ⟨(a + t) / 2, by simp only [openRay_coe, Set.mem_Ioi]; linarith, by linarith⟩

private lemma eqOn_Icc_of_hasDerivAt_clm_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : ℝ → F →L[ℝ] F} {a b t₀ : ℝ}
    (hL : ContinuousOn L (Set.Icc a b)) {x y : ℝ → F}
    (hx : ∀ t ∈ Set.Icc a b, HasDerivAt x (L t (x t)) t)
    (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (L t (y t)) t)
    (ht₀ : t₀ ∈ Set.Icc a b) (heq : x t₀ = y t₀) :
    Set.EqOn x y (Set.Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  have hLip : ∀ t ∈ Set.Icc a b, LipschitzOnWith (Real.toNNReal C) (L t) Set.univ := fun t ht ↦
    ((L t).lipschitzWith.weaken (NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal']
      exact (hC t ht).trans (le_max_left C 0)))).lipschitzOnWith
  have hleft : Set.EqOn x y (Set.Icc a t₀) :=
    ODE_solution_unique_of_mem_Icc_left (K := Real.toNNReal C)
      (v := fun t ↦ L t) (s := fun _ ↦ Set.univ)
      (fun t ht ↦ hLip t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
      (fun t ht ↦ (hx t ⟨ht.1, ht.2.trans ht₀.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hx t ⟨ht.1.le, ht.2.trans ht₀.2⟩).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _)
      (fun t ht ↦ (hy t ⟨ht.1, ht.2.trans ht₀.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hy t ⟨ht.1.le, ht.2.trans ht₀.2⟩).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _)
      heq
  have hright : Set.EqOn x y (Set.Icc t₀ b) :=
    ODE_solution_unique_of_mem_Icc_right (K := Real.toNNReal C)
      (v := fun t ↦ L t) (s := fun _ ↦ Set.univ)
      (fun t ht ↦ hLip t ⟨ht₀.1.trans ht.1, ht.2.le⟩)
      (fun t ht ↦ (hx t ⟨ht₀.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hx t ⟨ht₀.1.trans ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _)
      (fun t ht ↦ (hy t ⟨ht₀.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hy t ⟨ht₀.1.trans ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _)
      heq
  rw [← Set.Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  exact hleft.union hright

variable [CompleteSpace E]

private lemma clampedEvol_self {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c : ℝ} (hc : c ∈ openRay a₀) (t : ℝ) :
    clampedEvol A c t t = ContinuousLinearMap.id ℝ E := by
  rw [clampedEvol, ← ContinuousLinearMap.mul_def,
    TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_clampA hA hc) t,
    ContinuousLinearMap.one_def]

private lemma clampedEvol_comp {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c : ℝ} (hc : c ∈ openRay a₀) (t s r : ℝ) :
    (clampedEvol A c t s).comp (clampedEvol A c s r) = clampedEvol A c t r := by
  simp only [clampedEvol, ← ContinuousLinearMap.mul_def]
  rw [mul_assoc, ← mul_assoc (TauCeti.dysonSeries (-clampA A c) s),
    TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (continuous_clampA hA hc) s, one_mul]

private lemma clampedEvol_hasDerivAt_fst {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c : ℝ} (hc : c ∈ openRay a₀) (t s : ℝ) :
    HasDerivAt (fun τ ↦ clampedEvol A c τ s)
      ((clampA A c t).comp (clampedEvol A c t s)) t := by
  simpa only [clampedEvol, ← ContinuousLinearMap.mul_def, mul_assoc] using
    (TauCeti.hasDerivAt_dysonSeriesLeft (continuous_clampA hA hc) t).mul_const
      (TauCeti.dysonSeries (-clampA A c) s)

private lemma clampedEvol_hasDerivAt_snd {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c : ℝ} (hc : c ∈ openRay a₀) (t s : ℝ) :
    HasDerivAt (fun σ ↦ clampedEvol A c t σ)
      (-((clampedEvol A c t s).comp (clampA A c s))) s := by
  simpa only [clampedEvol, ← ContinuousLinearMap.mul_def, Pi.neg_apply, mul_neg, mul_assoc] using
    (TauCeti.hasDerivAt_dysonSeries (continuous_clampA hA hc).neg s).const_mul
      (TauCeti.dysonSeriesLeft (clampA A c) t)

private lemma continuous_clampedEvol {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c : ℝ} (hc : c ∈ openRay a₀) :
    Continuous (fun p : ℝ × ℝ ↦ clampedEvol A c p.1 p.2) := by
  have hcont := continuous_clampA hA hc
  have h1 : Continuous (fun p : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (clampA A c) p.1) :=
    (TauCeti.continuous_dysonSeriesLeft hcont).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ ↦ TauCeti.dysonSeries (-clampA A c) p.2) :=
    (TauCeti.continuous_dysonSeries hcont.neg).comp continuous_snd
  change Continuous (fun p : ℝ × ℝ ↦
    TauCeti.dysonSeriesLeft (clampA A c) p.1 * TauCeti.dysonSeries (-clampA A c) p.2)
  exact h1.mul h2

private lemma clampedEvol_eq_of_le {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c₁ c₂ t s : ℝ}
    (hc₁ : c₁ ∈ openRay a₀) (hc₂ : c₂ ∈ openRay a₀) (hc₁₂ : c₁ ≤ c₂)
    (hct : c₂ ≤ t) (hcs : c₂ ≤ s) :
    clampedEvol A c₁ t s = clampedEvol A c₂ t s := by
  let a : ℝ := min t s
  let b : ℝ := max t s
  have hac₂ : c₂ ≤ a := le_min hct hcs
  have hsub : Set.Icc a b ⊆ openRay a₀ := fun τ hτ ↦
    mem_openRay_of_le hc₂ (hac₂.trans hτ.1)
  have hL : ContinuousOn (fun τ ↦ ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ)) (Set.Icc a b) :=
    (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous.comp_continuousOn (hA.mono hsub)
  have hdx : ∀ τ ∈ Set.Icc a b, HasDerivAt (fun r ↦ clampedEvol A c₁ r s)
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ)) (clampedEvol A c₁ τ s)) τ := by
    intro τ hτ
    have hd := clampedEvol_hasDerivAt_fst hA hc₁ τ s
    rwa [clampA_eq_self A (hc₁₂.trans (hac₂.trans hτ.1)), ← ContinuousLinearMap.mul_def] at hd
  have hdy : ∀ τ ∈ Set.Icc a b, HasDerivAt (fun r ↦ clampedEvol A c₂ r s)
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A τ)) (clampedEvol A c₂ τ s)) τ := by
    intro τ hτ
    have hd := clampedEvol_hasDerivAt_fst hA hc₂ τ s
    rwa [clampA_eq_self A (hac₂.trans hτ.1), ← ContinuousLinearMap.mul_def] at hd
  have hs_mem : s ∈ Set.Icc a b := ⟨min_le_right t s, le_max_right t s⟩
  have ht_mem : t ∈ Set.Icc a b := ⟨min_le_left t s, le_max_left t s⟩
  have heq_s : clampedEvol A c₁ s s = clampedEvol A c₂ s s := by
    rw [clampedEvol_self hA hc₁ s, clampedEvol_self hA hc₂ s]
  exact eqOn_Icc_of_hasDerivAt_clm_apply hL hdx hdy hs_mem heq_s ht_mem

/-- Independence of the clamping threshold: for any `c₀ ∈ openRay a₀` and all `t, s ≥ c₀`,
`rayODEEvol A a₀ t s` coincides with the `c₀`-clamped Dyson propagator. -/
theorem rayODEEvol_eq_dysonSeriesLeft_comp_of_le {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c₀ t s : ℝ} (hc₀ : c₀ ∈ openRay a₀)
    (hct : c₀ ≤ t) (hcs : c₀ ≤ s) :
    rayODEEvol A a₀ t s =
      (TauCeti.dysonSeriesLeft (fun u ↦ A (max u c₀)) t).comp
        (TauCeti.dysonSeries (-(fun u ↦ A (max u c₀))) s) := by
  have ht : t ∈ openRay a₀ := mem_openRay_of_le hc₀ hct
  have hs : s ∈ openRay a₀ := mem_openRay_of_le hc₀ hcs
  have hmin : min t s ∈ openRay a₀ := min_mem_openRay ht hs
  rw [rayODEEvol_eq_clampedEvol ht hs]
  exact (clampedEvol_eq_of_le hA hc₀ hmin (le_min hct hcs) (min_le_left t s)
    (min_le_right t s)).symm

private lemma rayODEEvol_eq_clampedEvol_of_le {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c₀ t s : ℝ} (hc₀ : c₀ ∈ openRay a₀)
    (hct : c₀ ≤ t) (hcs : c₀ ≤ s) :
    rayODEEvol A a₀ t s = clampedEvol A c₀ t s :=
  rayODEEvol_eq_dysonSeriesLeft_comp_of_le hA hc₀ hct hcs

/-- For any `c₀ ∈ openRay a₀` and `t, s ∈ Set.Ioi c₀`, `rayODEEvol A a₀ t s` agrees with the
`c₀`-clamped propagator. -/
theorem rayODEEvol_eq_dysonSeriesLeft_comp_of_mem_Ioi {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {c₀ t s : ℝ} (hc₀ : c₀ ∈ openRay a₀)
    (ht : t ∈ Set.Ioi c₀) (hs : s ∈ Set.Ioi c₀) :
    rayODEEvol A a₀ t s =
      (TauCeti.dysonSeriesLeft (fun u ↦ A (max u c₀)) t).comp
        (TauCeti.dysonSeries (-(fun u ↦ A (max u c₀))) s) :=
  rayODEEvol_eq_dysonSeriesLeft_comp_of_le hA hc₀ ht.le hs.le

/-- Diagonal identity `rayODEEvol A a₀ t t = id` for all `t : ℝ`. -/
theorem rayODEEvol_self {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) (t : ℝ) :
    rayODEEvol A a₀ t t = ContinuousLinearMap.id ℝ E := by
  by_cases ht : t ∈ openRay a₀
  · rw [rayODEEvol_eq_clampedEvol ht ht, clampedEvol_self hA (by simpa using ht) t]
  · exact rayODEEvol_eq_id_of_not_mem fun h ↦ ht h.1

/-- First-variable derivative `∂_t rayODEEvol A a₀ t s = A(t) ∘ rayODEEvol A a₀ t s` on
`openRay a₀`. -/
theorem rayODEEvol_hasDerivAt_fst {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    HasDerivAt (fun τ ↦ rayODEEvol A a₀ τ s) ((A t).comp (rayODEEvol A a₀ t s)) t := by
  obtain ⟨c₀, hc₀, hct⟩ := exists_mem_openRay_lt (min_mem_openRay ht hs)
  have hcs : c₀ ≤ s := hct.le.trans (min_le_right t s)
  have hct' : c₀ < t := lt_of_lt_of_le hct (min_le_left t s)
  have hev : (fun τ ↦ rayODEEvol A a₀ τ s) =ᶠ[nhds t] (fun τ ↦ clampedEvol A c₀ τ s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hct'] with τ hτ
    exact rayODEEvol_eq_clampedEvol_of_le hA hc₀ hτ.le hcs
  have hd := clampedEvol_hasDerivAt_fst hA hc₀ t s
  rw [clampA_eq_self A hct'.le, ← rayODEEvol_eq_clampedEvol_of_le hA hc₀ hct'.le hcs] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Second-variable derivative `∂_s rayODEEvol A a₀ t s = -(rayODEEvol A a₀ t s ∘ A(s))` on
`openRay a₀`. -/
theorem rayODEEvol_hasDerivAt_snd {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    HasDerivAt (fun σ ↦ rayODEEvol A a₀ t σ) (-((rayODEEvol A a₀ t s).comp (A s))) s := by
  obtain ⟨c₀, hc₀, hcm⟩ := exists_mem_openRay_lt (min_mem_openRay ht hs)
  have hct : c₀ ≤ t := hcm.le.trans (min_le_left t s)
  have hcs : c₀ < s := lt_of_lt_of_le hcm (min_le_right t s)
  have hev : (fun σ ↦ rayODEEvol A a₀ t σ) =ᶠ[nhds s] (fun σ ↦ clampedEvol A c₀ t σ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hcs] with σ hσ
    exact rayODEEvol_eq_clampedEvol_of_le hA hc₀ hct hσ.le
  have hd := clampedEvol_hasDerivAt_snd hA hc₀ t s
  rw [clampA_eq_self A hcs.le, ← rayODEEvol_eq_clampedEvol_of_le hA hc₀ hct hcs.le] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Two-sided cocycle law `(rayODEEvol A a₀ t s).comp (rayODEEvol A a₀ s r) = rayODEEvol A a₀ t r`
for all `t, s, r ∈ openRay a₀`. -/
theorem rayODEEvol_comp {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {t s r : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hr : r ∈ openRay a₀) :
    (rayODEEvol A a₀ t s).comp (rayODEEvol A a₀ s r) = rayODEEvol A a₀ t r := by
  let c₀ : ℝ := min (min t s) r
  have hc₀ : c₀ ∈ openRay a₀ := min_mem_openRay (min_mem_openRay ht hs) hr
  have hct : c₀ ≤ t := (min_le_left _ _).trans (min_le_left t s)
  have hcs : c₀ ≤ s := (min_le_left _ _).trans (min_le_right t s)
  have hcr : c₀ ≤ r := min_le_right _ _
  rw [rayODEEvol_eq_clampedEvol_of_le hA hc₀ hct hcs,
    rayODEEvol_eq_clampedEvol_of_le hA hc₀ hcs hcr,
    rayODEEvol_eq_clampedEvol_of_le hA hc₀ hct hcr]
  exact clampedEvol_comp hA hc₀ t s r

/-- Inverse composition law `(rayODEEvol A a₀ t s).comp (rayODEEvol A a₀ s t) = id` for all
`t, s ∈ openRay a₀`. -/
theorem rayODEEvol_comp_symm {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    (rayODEEvol A a₀ t s).comp (rayODEEvol A a₀ s t) = ContinuousLinearMap.id ℝ E :=
  (rayODEEvol_comp hA ht hs ht).trans (rayODEEvol_self hA t)

/-- Every propagator `rayODEEvol A a₀ t s` (`t, s ∈ openRay a₀`) is a unit in `E →L[ℝ] E`. -/
theorem rayODEEvol_isUnit {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    IsUnit (rayODEEvol A a₀ t s) :=
  ⟨⟨rayODEEvol A a₀ t s, rayODEEvol A a₀ s t,
    rayODEEvol_comp_symm hA ht hs, rayODEEvol_comp_symm hA hs ht⟩, rfl⟩

/-- `rayODEEvol A a₀` is a two-sided evolution family on `openRay a₀`. -/
theorem isTwoSidedEvolutionFamily_rayODEEvol {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) :
    IsTwoSidedEvolutionFamily ℝ a₀ (rayODEEvol A a₀) := by
  rw [isTwoSidedEvolutionFamily_iff, isEvolutionFamily_iff]
  refine ⟨⟨fun t _ ↦ rayODEEvol_self hA t, ?_, ?_⟩, ?_⟩
  · intro t s r hr hrs hst
    have hs : s ∈ openRay a₀ := mem_openRay_of_le hr hrs
    have ht : t ∈ openRay a₀ := mem_openRay_of_le hs hst
    exact (rayODEEvol_comp hA ht hs hr).symm
  · intro s hs v t ht
    have ht_ray : t ∈ openRay a₀ := mem_openRay_of_le hs ht
    exact ((rayODEEvol_hasDerivAt_fst hA ht_ray hs).clm_apply
      (hasDerivAt_const t v)).continuousAt.continuousWithinAt
  · intro t s r ht hs hr
    exact (rayODEEvol_comp hA ht hs hr).symm

/-- Joint operator-norm continuity of `(t, s) ↦ rayODEEvol A a₀ t s` on
`openRay a₀ ×ˢ openRay a₀`. -/
theorem continuousOn_rayODEEvol {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rayODEEvol A a₀ p.1 p.2) (openRay a₀ ×ˢ openRay a₀) := by
  rintro ⟨t₀, s₀⟩ ⟨ht₀, hs₀⟩
  obtain ⟨c₀, hc₀, hcm⟩ := exists_mem_openRay_lt (min_mem_openRay ht₀ hs₀)
  have hct₀ : c₀ < t₀ := lt_of_lt_of_le hcm (min_le_left t₀ s₀)
  have hcs₀ : c₀ < s₀ := lt_of_lt_of_le hcm (min_le_right t₀ s₀)
  have hU : Set.Ioi c₀ ×ˢ Set.Ioi c₀ ∈ nhds (t₀, s₀) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hct₀, hcs₀⟩
  have hev : (fun p : ℝ × ℝ ↦ rayODEEvol A a₀ p.1 p.2) =ᶠ[nhds (t₀, s₀)]
      (fun p : ℝ × ℝ ↦ clampedEvol A c₀ p.1 p.2) := by
    filter_upwards [hU] with p hp
    exact rayODEEvol_eq_clampedEvol_of_le hA hc₀ hp.1.le hp.2.le
  exact ((continuous_clampedEvol hA hc₀).continuousAt.congr_of_eventuallyEq
    hev).continuousWithinAt

/-- Every column `t ↦ rayODEEvol A a₀ t s v` (`s ∈ openRay a₀`) is a ray linear solution of
`x' = A(t) x` on `openRay a₀`. -/
theorem isRayLinearSol_rayODEEvol_apply {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {s : ℝ} (hs : s ∈ openRay a₀) (v : E) :
    IsRayLinearSol A a₀ (fun t ↦ rayODEEvol A a₀ t s v) := by
  intro t ht
  simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
    (rayODEEvol_hasDerivAt_fst hA ht hs).clm_apply (hasDerivAt_const t v)

/-- Uniqueness representation for ray linear solutions: if `x` solves `x' = A(t) x` on
`openRay a₀`, then `x t = rayODEEvol A a₀ t s (x s)` for all `t, s ∈ openRay a₀`. -/
theorem IsRayLinearSol.eq_rayODEEvol_apply {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {x : ℝ → E} (hx : IsRayLinearSol A a₀ x)
    {s t : ℝ} (hs : s ∈ openRay a₀) (ht : t ∈ openRay a₀) :
    x t = rayODEEvol A a₀ t s (x s) := by
  let a : ℝ := min t s
  let b : ℝ := max t s
  have ha : a ∈ openRay a₀ := min_mem_openRay ht hs
  have hsub : Set.Icc a b ⊆ openRay a₀ := fun τ hτ ↦ mem_openRay_of_le ha hτ.1
  have hsol : IsRayLinearSol A a₀ (fun τ ↦ rayODEEvol A a₀ τ s (x s)) :=
    isRayLinearSol_rayODEEvol_apply hA hs (x s)
  have hs_mem : s ∈ Set.Icc a b := ⟨min_le_right t s, le_max_right t s⟩
  have ht_mem : t ∈ Set.Icc a b := ⟨min_le_left t s, le_max_left t s⟩
  have heq_s : x s = rayODEEvol A a₀ s s (x s) := by
    rw [rayODEEvol_self hA s, ContinuousLinearMap.id_apply]
  exact eqOn_Icc_of_hasDerivAt_clm_apply (hA.mono hsub)
    (fun τ hτ ↦ hx τ (hsub hτ)) (fun τ hτ ↦ hsol τ (hsub hτ)) hs_mem heq_s ht_mem

/-- For every `s ∈ openRay a₀`, `t ↦ rayODEEvol A a₀ t s` is a fundamental operator of
`x' = A(t) x` on `openRay a₀`. -/
theorem isFundamentalOp_rayODEEvol {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) {s : ℝ} (hs : s ∈ openRay a₀) :
    IsFundamentalOp A a₀ (fun t ↦ rayODEEvol A a₀ t s) :=
  ⟨fun _ ht ↦ rayODEEvol_hasDerivAt_fst hA ht hs, fun _ ht ↦ rayODEEvol_isUnit hA ht hs⟩

/-- Factoring a fundamental operator through `rayODEEvol`: `Φ t = rayODEEvol A a₀ t s ∘ Φ s`
for all `t, s ∈ openRay a₀`. -/
theorem IsFundamentalOp.eq_rayODEEvol_comp {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {Φ : ℝ → E →L[ℝ] E} (hΦ : IsFundamentalOp A a₀ Φ) (hA : ContinuousOn A (openRay a₀))
    {t s : ℝ} (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    Φ t = (rayODEEvol A a₀ t s).comp (Φ s) := by
  ext v
  exact (hΦ.isRayLinearSol_apply v).eq_rayODEEvol_apply hA hs ht

/-- Any fundamental operator recovers the canonical propagator via
`Φ t ∘ (Φ s)⁻¹ = rayODEEvol A a₀ t s` for all `t, s ∈ openRay a₀`. -/
theorem IsFundamentalOp.comp_inv_eq_rayODEEvol {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {Φ : ℝ → E →L[ℝ] E} (hΦ : IsFundamentalOp A a₀ Φ) (hA : ContinuousOn A (openRay a₀))
    {t s : ℝ} (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    (Φ t).comp (Ring.inverse (Φ s)) = rayODEEvol A a₀ t s := by
  rw [hΦ.eq_rayODEEvol_comp hA ht hs, ContinuousLinearMap.comp_assoc]
  change (rayODEEvol A a₀ t s).comp (Φ s * Ring.inverse (Φ s)) = _
  rw [Ring.mul_inverse_cancel _ (hΦ.isUnit hs), ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]

/-- Any two fundamental operators of `x' = A(t) x` on `openRay a₀` differ by right composition
with a constant invertible operator. -/
theorem IsFundamentalOp.eq_mul_const {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {Φ Ψ : ℝ → E →L[ℝ] E} (hΦ : IsFundamentalOp A a₀ Φ) (hΨ : IsFundamentalOp A a₀ Ψ)
    (hA : ContinuousOn A (openRay a₀)) :
    ∃ C : E →L[ℝ] E, IsUnit C ∧ ∀ t ∈ openRay a₀, Φ t = (Ψ t).comp C := by
  obtain ⟨s, hs⟩ := nonempty_openRay a₀
  let C : E →L[ℝ] E := (Ring.inverse (Ψ s)).comp (Φ s)
  have hC : IsUnit C := by
    have hinv : IsUnit (Ring.inverse (Ψ s)) := by
      rw [← (hΨ.isUnit hs).unit_spec, Ring.inverse_unit]
      exact Units.isUnit _
    change IsUnit (Ring.inverse (Ψ s) * Φ s)
    exact hinv.mul (hΦ.isUnit hs)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rw [← ContinuousLinearMap.comp_assoc, hΨ.comp_inv_eq_rayODEEvol hA ht hs,
    ← hΦ.eq_rayODEEvol_comp hA ht hs]

/-- Complete characterization of ray linear solutions via any fundamental operator `Φ`: `x` solves
`x' = A(t) x` on `openRay a₀` iff `x t = Φ t v` on `openRay a₀` for some `v : E`. -/
theorem IsFundamentalOp.isRayLinearSol_apply_iff {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {Φ : ℝ → E →L[ℝ] E} (hΦ : IsFundamentalOp A a₀ Φ) (hA : ContinuousOn A (openRay a₀))
    {x : ℝ → E} :
    IsRayLinearSol A a₀ x ↔ ∃ v : E, ∀ t ∈ openRay a₀, x t = Φ t v := by
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := nonempty_openRay a₀
    refine ⟨Ring.inverse (Φ s) (x s), fun t ht ↦ ?_⟩
    rw [hx.eq_rayODEEvol_apply hA hs ht, ← hΦ.comp_inv_eq_rayODEEvol hA ht hs,
      ContinuousLinearMap.comp_apply]
  · rintro ⟨v, hv⟩ t ht
    have hev : x =ᶠ[nhds t] (fun τ ↦ Φ τ v) := by
      filter_upwards [(isOpen_openRay a₀).mem_nhds ht] with τ hτ
      exact hv τ hτ
    have hd := (hΦ.isRayLinearSol_apply v) t ht
    dsimp only at hd
    rw [← hv t ht] at hd
    exact hd.congr_of_eventuallyEq hev

end RayODEEvol

/-! ### 3. Complexification and matrix bridge -/

section Complexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → TauCeti.Complexification E` is a complexified ray linear solution of
`x' = A(t) x` on `openRay a₀` if it has derivative `(A t).complexify (x t)` at every
`t ∈ openRay a₀`. -/
def IsComplexRayLinearSol (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ)
    (x : ℝ → TauCeti.Complexification E) : Prop :=
  ∀ t ∈ openRay a₀, HasDerivAt x ((A t).complexify (x t)) t

/-- Definitional characterization of `IsComplexRayLinearSol`. -/
theorem isComplexRayLinearSol_def (A : ℝ → E →L[ℝ] E) (a₀ : WithBot ℝ)
    (x : ℝ → TauCeti.Complexification E) :
    IsComplexRayLinearSol A a₀ x ↔
      ∀ t ∈ openRay a₀, HasDerivAt x ((A t).complexify (x t)) t :=
  Iff.rfl

@[grind =]
theorem isComplexRayLinearSol_iff {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {x : ℝ → TauCeti.Complexification E} :
    IsComplexRayLinearSol A a₀ x ↔
      ∀ t ∈ openRay a₀, HasDerivAt x ((A t).complexify (x t)) t :=
  Iff.rfl

/-- Real part of a complexified ray linear solution is a real ray linear solution. -/
theorem IsComplexRayLinearSol.re {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {x : ℝ → TauCeti.Complexification E} (hx : IsComplexRayLinearSol A a₀ x) :
    IsRayLinearSol A a₀ (fun t ↦ (x t).re) := by
  intro t ht
  simpa only [Function.comp_def, TauCeti.Complexification.reCLM_apply,
    ContinuousLinearMap.complexify_apply_re] using
    (TauCeti.Complexification.reCLM E).hasFDerivAt.comp_hasDerivAt t (hx t ht)

/-- Imaginary part of a complexified ray linear solution is a real ray linear solution. -/
theorem IsComplexRayLinearSol.im {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {x : ℝ → TauCeti.Complexification E} (hx : IsComplexRayLinearSol A a₀ x) :
    IsRayLinearSol A a₀ (fun t ↦ (x t).im) := by
  intro t ht
  simpa only [Function.comp_def, TauCeti.Complexification.imCLM_apply,
    ContinuousLinearMap.complexify_apply_im] using
    (TauCeti.Complexification.imCLM E).hasFDerivAt.comp_hasDerivAt t (hx t ht)

/-- A curve in `TauCeti.Complexification E` is a complexified ray linear solution iff both its
real and imaginary parts are real ray linear solutions. -/
theorem isComplexRayLinearSol_iff_re_im {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    {x : ℝ → TauCeti.Complexification E} :
    IsComplexRayLinearSol A a₀ x ↔
      IsRayLinearSol A a₀ (fun t ↦ (x t).re) ∧ IsRayLinearSol A a₀ (fun t ↦ (x t).im) := by
  refine ⟨fun hx ↦ ⟨hx.re, hx.im⟩, fun ⟨hre, him⟩ t ht ↦ ?_⟩
  have hprod : HasDerivAt (fun τ ↦ ((x τ).re, (x τ).im))
      (A t (x t).re, A t (x t).im) t :=
    (hre t ht).prodMk (him t ht)
  have hcomp :=
    (TauCeti.Complexification.equivProd E).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hprod
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · ext <;> simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      TauCeti.Complexification.equivProd_symm_apply]
  · ext <;> simp only [ContinuousLinearEquiv.coe_coe,
      TauCeti.Complexification.equivProd_symm_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]

variable [CompleteSpace E]

/-- Uniqueness representation for complexified ray linear solutions: every solution `x` satisfies
`x t = (rayODEEvol A a₀ t s).complexify (x s)` for all `t, s ∈ openRay a₀`. -/
theorem IsComplexRayLinearSol.eq_complexify_rayODEEvol_apply {A : ℝ → E →L[ℝ] E}
    {a₀ : WithBot ℝ} (hA : ContinuousOn A (openRay a₀))
    {x : ℝ → TauCeti.Complexification E} (hx : IsComplexRayLinearSol A a₀ x)
    {s t : ℝ} (hs : s ∈ openRay a₀) (ht : t ∈ openRay a₀) :
    x t = (rayODEEvol A a₀ t s).complexify (x s) := by
  ext
  · simpa only [ContinuousLinearMap.complexify_apply_re] using
      hx.re.eq_rayODEEvol_apply hA hs ht
  · simpa only [ContinuousLinearMap.complexify_apply_im] using
      hx.im.eq_rayODEEvol_apply hA hs ht

/-- Applying the complexified propagator `(rayODEEvol A a₀ t s).complexify` to any vector
`v : TauCeti.Complexification E` yields a complexified ray linear solution on `openRay a₀`. -/
theorem isComplexRayLinearSol_complexify_rayODEEvol_apply {A : ℝ → E →L[ℝ] E}
    {a₀ : WithBot ℝ} (hA : ContinuousOn A (openRay a₀)) {s : ℝ} (hs : s ∈ openRay a₀)
    (v : TauCeti.Complexification E) :
    IsComplexRayLinearSol A a₀ (fun t ↦ (rayODEEvol A a₀ t s).complexify v) := by
  rw [isComplexRayLinearSol_iff_re_im]
  refine ⟨?_, ?_⟩
  · simpa only [ContinuousLinearMap.complexify_apply_re] using
      isRayLinearSol_rayODEEvol_apply hA hs v.re
  · simpa only [ContinuousLinearMap.complexify_apply_im] using
      isRayLinearSol_rayODEEvol_apply hA hs v.im

/-- Complexifying `rayODEEvol A a₀` commutes with restricting scalars to `ℝ` and taking the
propagator of `t ↦ (A t).complexify.restrictScalars ℝ`. -/
theorem complexify_rayODEEvol {A : ℝ → E →L[ℝ] E} {a₀ : WithBot ℝ}
    (hA : ContinuousOn A (openRay a₀)) (t s : ℝ) :
    (rayODEEvol A a₀ t s).complexify.restrictScalars ℝ =
      rayODEEvol (fun τ ↦ (A τ).complexify.restrictScalars ℝ) a₀ t s := by
  by_cases hmem : t ∈ openRay a₀ ∧ s ∈ openRay a₀
  · rcases hmem with ⟨ht, hs⟩
    have hA_c : ContinuousOn (fun τ ↦ (A τ).complexify.restrictScalars ℝ) (openRay a₀) := by
      let L : (E →L[ℝ] E) →L[ℝ]
          (TauCeti.Complexification E →L[ℝ] TauCeti.Complexification E) :=
        ((ContinuousLinearMap.restrictScalarsIsometry ℂ
          (TauCeti.Complexification E) (TauCeti.Complexification E) ℝ ℝ).comp
          (ContinuousLinearMap.complexifyₗᵢ E E)).toContinuousLinearMap
      refine (L.continuous.comp_continuousOn hA).congr fun _ _ ↦ ?_
      simp only [L, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.coe_comp, ContinuousLinearMap.coe_restrictScalarsIsometry,
        ContinuousLinearMap.complexifyₗᵢ_apply]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hsol : IsComplexRayLinearSol A a₀
        (fun τ ↦ rayODEEvol (fun r ↦ (A r).complexify.restrictScalars ℝ) a₀ τ s z) := by
      intro τ hτ
      exact isRayLinearSol_rayODEEvol_apply hA_c hs z τ hτ
    have heq := hsol.eq_complexify_rayODEEvol_apply hA hs ht
    rw [rayODEEvol_self hA_c s, ContinuousLinearMap.id_apply] at heq
    exact heq.symm
  · rw [rayODEEvol_eq_id_of_not_mem hmem, rayODEEvol_eq_id_of_not_mem hmem,
      ContinuousLinearMap.complexify_id]
    ext z <;> rfl

/-- Complexified ray solutions are parameterized by `TauCeti.Complexification E` via any
fundamental operator `Φ`. -/
theorem IsFundamentalOp.isComplexRayLinearSol_apply_iff {A : ℝ → E →L[ℝ] E}
    {a₀ : WithBot ℝ} {Φ : ℝ → E →L[ℝ] E} (hΦ : IsFundamentalOp A a₀ Φ)
    (hA : ContinuousOn A (openRay a₀)) {x : ℝ → TauCeti.Complexification E} :
    IsComplexRayLinearSol A a₀ x ↔
      ∃ v : TauCeti.Complexification E, ∀ t ∈ openRay a₀, x t = (Φ t).complexify v := by
  rw [isComplexRayLinearSol_iff_re_im, hΦ.isRayLinearSol_apply_iff hA,
    hΦ.isRayLinearSol_apply_iff hA]
  constructor
  · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    refine ⟨⟨v₁, v₂⟩, fun t ht ↦ ?_⟩
    ext
    · simpa only [ContinuousLinearMap.complexify_apply_re] using hv₁ t ht
    · simpa only [ContinuousLinearMap.complexify_apply_im] using hv₂ t ht
  · rintro ⟨v, hv⟩
    refine ⟨⟨v.re, fun t ht ↦ ?_⟩, ⟨v.im, fun t ht ↦ ?_⟩⟩
    · simpa only [ContinuousLinearMap.complexify_apply_re] using
        congrArg TauCeti.Complexification.re (hv t ht)
    · simpa only [ContinuousLinearMap.complexify_apply_im] using
        congrArg TauCeti.Complexification.im (hv t ht)

end Complexification

section MatrixBridge

open scoped Matrix

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Algebra isomorphism from square matrices `Matrix ι ι ℝ` to bounded linear endomorphisms
`E →L[ℝ] E` induced by a finite basis `b : Module.Basis ι ℝ E`. -/
noncomputable def matrixCLM (b : Module.Basis ι ℝ E) : Matrix ι ι ℝ ≃ₐ[ℝ] (E →L[ℝ] E) :=
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  (Matrix.toLinAlgEquiv b).trans (Module.End.toContinuousLinearMap E)

/-- Definitional characterization of `matrixCLM`. -/
theorem matrixCLM_def (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) :
    (matrixCLM b M : E →ₗ[ℝ] E) = Matrix.toLin b b M := by
  rfl

@[simp, grind =]
theorem matrixCLM_apply (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) (v : E) :
    matrixCLM b M v = ∑ j, (M *ᵥ b.repr v) j • b j :=
  Matrix.toLinAlgEquiv_apply b M v

/-- Evaluation of `matrixCLM b M` on a basis vector `b i`. -/
theorem matrixCLM_self (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) (i : ι) :
    matrixCLM b M (b i) = ∑ j, M j i • b j :=
  Matrix.toLinAlgEquiv_self b M i

@[simp]
theorem matrixCLM_symm_apply (b : Module.Basis ι ℝ E) (T : E →L[ℝ] E) (i j : ι) :
    (matrixCLM b).symm T i j = b.repr (T (b j)) i := by
  change (LinearMap.toMatrixAlgEquiv b T.toLinearMap) i j = _
  exact LinearMap.toMatrixAlgEquiv_apply b T.toLinearMap i j

/-- `matrixCLM b` sends matrix multiplication to operator composition. -/
theorem matrixCLM_mul (b : Module.Basis ι ℝ E) (M N : Matrix ι ι ℝ) :
    matrixCLM b (M * N) = (matrixCLM b M).comp (matrixCLM b N) :=
  map_mul (matrixCLM b) M N

/-- `matrixCLM b` sends the identity matrix to `ContinuousLinearMap.id ℝ E`. -/
theorem matrixCLM_one (b : Module.Basis ι ℝ E) :
    matrixCLM b 1 = ContinuousLinearMap.id ℝ E :=
  map_one (matrixCLM b)

/-- A matrix `M` is a unit iff `matrixCLM b M` is a unit in `E →L[ℝ] E`. -/
theorem matrixCLM_isUnit_iff (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) :
    IsUnit (matrixCLM b M) ↔ IsUnit M :=
  MulEquiv.isUnit_map (matrixCLM b)

private lemma matrix_eq_sum_single (M : Matrix ι ι ℝ) :
    M = ∑ i : ι, ∑ j : ι, M i j • Matrix.single i j (1 : ℝ) := by
  ext i' j'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i', Finset.sum_eq_single j']
  · simp
  · intro j _ hj
    simp [hj]
  · intro hj
    exact absurd (Finset.mem_univ j') hj
  · intro i _ hi
    simp [hi]
  · intro hi
    exact absurd (Finset.mem_univ i') hi

/-- `matrixCLM b` is continuous with respect to the product topology on `Matrix ι ι ℝ` and
the operator norm topology on `E →L[ℝ] E`. -/
theorem continuous_matrixCLM (b : Module.Basis ι ℝ E) : Continuous (matrixCLM b) := by
  have hfun : (matrixCLM b : Matrix ι ι ℝ → (E →L[ℝ] E)) =
      fun M ↦ ∑ i : ι, ∑ j : ι, M i j • matrixCLM b (Matrix.single i j 1) := by
    ext M v
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply]
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact ((continuous_apply (A := fun _ : ι ↦ ℝ) j).comp
    (continuous_apply (A := fun _ : ι ↦ ι → ℝ) i)).smul continuous_const

/-- `(matrixCLM b).symm` is continuous from `E →L[ℝ] E` to `Matrix ι ι ℝ`. -/
theorem continuous_matrixCLM_symm (b : Module.Basis ι ℝ E) : Continuous (matrixCLM b).symm := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun T : E →L[ℝ] E ↦ (matrixCLM b).symm T i j) =
      fun T ↦ (b.coord i).toContinuousLinearMap (T (b j)) := by
    ext T
    rw [matrixCLM_symm_apply]
    rfl
  rw [heq]
  exact (b.coord i).toContinuousLinearMap.continuous.comp
    (ContinuousLinearMap.apply ℝ E (b j)).continuous

/-- Continuity on a set `s` of `t ↦ matrixCLM b (A t)` is equivalent to continuity on `s` of
`A : ℝ → Matrix ι ι ℝ`. -/
theorem continuousOn_matrixCLM_comp_iff (b : Module.Basis ι ℝ E) (A : ℝ → Matrix ι ι ℝ)
    (s : Set ℝ) :
    ContinuousOn (fun t ↦ matrixCLM b (A t)) s ↔ ContinuousOn A s := by
  refine ⟨fun h ↦ ?_, fun h ↦ (continuous_matrixCLM b).comp_continuousOn h⟩
  have hcomp := (continuous_matrixCLM_symm b).comp_continuousOn h
  simpa only [Function.comp_def, AlgEquiv.symm_apply_apply] using hcomp

/-- A matrix-valued curve `Y` has entrywise derivative `M` at `t` iff `τ ↦ matrixCLM b (Y τ)`
has operator-norm derivative `matrixCLM b M` at `t`. -/
theorem hasDerivAt_matrixCLM_iff (b : Module.Basis ι ℝ E) (Y : ℝ → Matrix ι ι ℝ)
    (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ matrixCLM b (Y τ)) (matrixCLM b M) t ↔
      ∀ i j : ι, HasDerivAt (fun τ ↦ Y τ i j) (M i j) t := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  constructor
  · intro h i j
    let L : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (b.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E (b j))
    have hL := L.hasFDerivAt.comp_hasDerivAt t h
    simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, ← matrixCLM_symm_apply, AlgEquiv.symm_apply_apply] using hL
  · intro h
    have hfun : (fun τ ↦ matrixCLM b (Y τ)) =
        fun τ ↦ ∑ i : ι, ∑ j : ι, Y τ i j • matrixCLM b (Matrix.single i j 1) := by
      ext τ v
      conv_lhs => rw [matrix_eq_sum_single (Y τ)]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply]
    have hM : matrixCLM b M =
        ∑ i : ι, ∑ j : ι, M i j • matrixCLM b (Matrix.single i j 1) := by
      conv_lhs => rw [matrix_eq_sum_single M]
      simp only [map_sum, map_smul]
    rw [hfun, hM]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (h i j).smul_const _

/-- Algebra isomorphism from square matrices `Matrix ι ι ℝ` to `E →L[ℝ] E` induced by a linear
equivalence `e : E ≃ₗ[ℝ] (ι → ℝ)`. -/
noncomputable def matrixCLMOfEquiv (e : E ≃ₗ[ℝ] (ι → ℝ)) : Matrix ι ι ℝ ≃ₐ[ℝ] (E →L[ℝ] E) :=
  matrixCLM (Module.Basis.ofEquivFun e)

/-- Definitional characterization of `matrixCLMOfEquiv`. -/
theorem matrixCLMOfEquiv_def (e : E ≃ₗ[ℝ] (ι → ℝ)) :
    matrixCLMOfEquiv e = matrixCLM (Module.Basis.ofEquivFun e) := by
  rfl

@[simp]
theorem matrixCLMOfEquiv_apply (e : E ≃ₗ[ℝ] (ι → ℝ)) (M : Matrix ι ι ℝ) (v : E) :
    matrixCLMOfEquiv e M v = e.symm (M *ᵥ e v) := by
  simp only [matrixCLMOfEquiv_def, matrixCLM_apply, Module.Basis.coe_ofEquivFun]
  have hrepr : ⇑((Module.Basis.ofEquivFun e).repr v) = e v := rfl
  rw [hrepr]
  simp_rw [← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]

private lemma equivFun_matrixCLM (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) (v : E) :
    b.equivFun (matrixCLM b M v) = M *ᵥ b.equivFun v := by
  rw [matrixCLM_apply, map_sum]
  ext i
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Equivalence between `IsRayLinearSol` for `t ↦ matrixCLM b (A t)` and the coordinatewise
linear ODE `(b.equivFun (x τ))' = A(t) *ᵥ b.equivFun (x t)` on `openRay a₀`. -/
theorem isRayLinearSol_matrixCLM_iff (b : Module.Basis ι ℝ E) (A : ℝ → Matrix ι ι ℝ)
    (a₀ : WithBot ℝ) (x : ℝ → E) :
    IsRayLinearSol (fun t ↦ matrixCLM b (A t)) a₀ x ↔
      ∀ t ∈ openRay a₀,
        HasDerivAt (fun τ ↦ b.equivFun (x τ)) (A t *ᵥ b.equivFun (x t)) t := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let eCLE : E ≃L[ℝ] (ι → ℝ) := b.equivFun.toContinuousLinearEquiv
  constructor
  · intro hx t ht
    have h1 := eCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx t ht)
    simpa only [eCLE, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      LinearEquiv.coe_toContinuousLinearEquiv', equivFun_matrixCLM] using h1
  · intro hy t ht
    have h1 := eCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hy t ht)
    have heq : (fun τ ↦ eCLE.symm.toContinuousLinearMap (b.equivFun (x τ))) = x := by
      ext τ
      exact b.equivFun.symm_apply_apply (x τ)
    have hval : eCLE.symm.toContinuousLinearMap (A t *ᵥ b.equivFun (x t)) =
        matrixCLM b (A t) (x t) := by
      rw [← equivFun_matrixCLM]
      exact b.equivFun.symm_apply_apply _
    have h1' : HasDerivAt (fun τ ↦ eCLE.symm.toContinuousLinearMap (b.equivFun (x τ)))
        (eCLE.symm.toContinuousLinearMap (A t *ᵥ b.equivFun (x t))) t := h1
    rwa [heq, hval] at h1'

/-- Matrix propagator action on coordinate solutions `y' = A(t) *ᵥ y(t)` over `openRay a₀`. -/
theorem rayODEEvol_matrixCLM_mulVec (b : Module.Basis ι ℝ E) {A : ℝ → Matrix ι ι ℝ}
    {a₀ : WithBot ℝ} (hA : ContinuousOn A (openRay a₀)) {y : ℝ → (ι → ℝ)}
    (hy : ∀ t ∈ openRay a₀, HasDerivAt y (A t *ᵥ y t) t)
    {s t : ℝ} (hs : s ∈ openRay a₀) (ht : t ∈ openRay a₀) :
    y t = (matrixCLM b).symm (rayODEEvol (fun τ ↦ matrixCLM b (A τ)) a₀ t s) *ᵥ y s := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hcont : ContinuousOn (fun τ ↦ matrixCLM b (A τ)) (openRay a₀) :=
    (continuousOn_matrixCLM_comp_iff b A (openRay a₀)).mpr hA
  let x : ℝ → E := fun τ ↦ b.equivFun.symm (y τ)
  have hx : IsRayLinearSol (fun τ ↦ matrixCLM b (A τ)) a₀ x := by
    rw [isRayLinearSol_matrixCLM_iff]
    intro τ hτ
    simpa only [x, LinearEquiv.apply_symm_apply] using hy τ hτ
  have heq := hx.eq_rayODEEvol_apply hcont hs ht
  have heq' := congrArg b.equivFun heq
  simp only [x, LinearEquiv.apply_symm_apply] at heq'
  rw [heq']
  set T := rayODEEvol (fun τ ↦ matrixCLM b (A τ)) a₀ t s
  have hT : T = matrixCLM b ((matrixCLM b).symm T) := ((matrixCLM b).apply_symm_apply T).symm
  nth_rw 1 [hT]
  rw [equivFun_matrixCLM, LinearEquiv.apply_symm_apply]

/-- A matrix-valued family `Y : ℝ → Matrix ι ι ℝ` induces a fundamental operator
`t ↦ matrixCLM b (Y t)` for `t ↦ matrixCLM b (A t)` on `openRay a₀` iff `Y` satisfies the
entrywise matrix ODE `Y' = A * Y` and is invertible at every `t ∈ openRay a₀`. -/
theorem isFundamentalOp_matrixCLM_iff (b : Module.Basis ι ℝ E) (A Y : ℝ → Matrix ι ι ℝ)
    (a₀ : WithBot ℝ) :
    IsFundamentalOp (fun t ↦ matrixCLM b (A t)) a₀ (fun t ↦ matrixCLM b (Y t)) ↔
      (∀ t ∈ openRay a₀, ∀ i j : ι, HasDerivAt (fun τ ↦ Y τ i j) ((A t * Y t) i j) t) ∧
      (∀ t ∈ openRay a₀, IsUnit (Y t)) := by
  simp only [isFundamentalOp_iff, ← matrixCLM_mul, hasDerivAt_matrixCLM_iff,
    matrixCLM_isUnit_iff]

/-- Matrix representation of the canonical propagator via any invertible matrix fundamental
solution `Y` of `Y' = A * Y` on `openRay a₀`. -/
theorem rayODEEvol_matrixCLM_eq_mul_inv (b : Module.Basis ι ℝ E) {A Y : ℝ → Matrix ι ι ℝ}
    {a₀ : WithBot ℝ} (hA : ContinuousOn A (openRay a₀))
    (hY : ∀ t ∈ openRay a₀, ∀ i j : ι, HasDerivAt (fun τ ↦ Y τ i j) ((A t * Y t) i j) t)
    (hY_unit : ∀ t ∈ openRay a₀, IsUnit (Y t))
    {t s : ℝ} (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    (matrixCLM b).symm (rayODEEvol (fun τ ↦ matrixCLM b (A τ)) a₀ t s) =
      Y t * (Y s)⁻¹ := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hcont : ContinuousOn (fun τ ↦ matrixCLM b (A τ)) (openRay a₀) :=
    (continuousOn_matrixCLM_comp_iff b A (openRay a₀)).mpr hA
  have hΦ : IsFundamentalOp (fun τ ↦ matrixCLM b (A τ)) a₀ (fun τ ↦ matrixCLM b (Y τ)) :=
    (isFundamentalOp_matrixCLM_iff b A Y a₀).mpr ⟨hY, hY_unit⟩
  have hcomp := hΦ.comp_inv_eq_rayODEEvol hcont ht hs
  have hinv_mat : Ring.inverse (matrixCLM b (Y s)) = matrixCLM b (Y s)⁻¹ := by
    have hdet : IsUnit (Y s).det := (Matrix.isUnit_iff_isUnit_det (Y s)).mp (hY_unit s hs)
    have hmul1 : Y s * (Y s)⁻¹ = 1 := Matrix.mul_nonsing_inv (Y s) hdet
    have hclm1 : matrixCLM b (Y s) * matrixCLM b (Y s)⁻¹ = 1 := by
      rw [← map_mul, hmul1, map_one]
    calc
      Ring.inverse (matrixCLM b (Y s))
          = Ring.inverse (matrixCLM b (Y s)) * (matrixCLM b (Y s) * matrixCLM b (Y s)⁻¹) := by
              rw [hclm1, mul_one]
      _ = (Ring.inverse (matrixCLM b (Y s)) * matrixCLM b (Y s)) * matrixCLM b (Y s)⁻¹ :=
          (mul_assoc _ _ _).symm
      _ = matrixCLM b (Y s)⁻¹ := by
          rw [Ring.inverse_mul_cancel _ ((matrixCLM_isUnit_iff b (Y s)).mpr (hY_unit s hs)),
            one_mul]
  rw [← hcomp, hinv_mat, ← ContinuousLinearMap.mul_def, ← map_mul, AlgEquiv.symm_apply_apply]

end MatrixBridge

/-! ### 4. Concrete examples -/

section Witnesses

/-- Closed form of the propagator for the zero generator `A = 0` on any open ray `openRay a₀`. -/
theorem rayODEEvol_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a₀ : WithBot ℝ) (t s : ℝ) :
    rayODEEvol (0 : ℝ → E →L[ℝ] E) a₀ t s = ContinuousLinearMap.id ℝ E := by
  by_cases hmem : t ∈ openRay a₀ ∧ s ∈ openRay a₀
  · rcases hmem with ⟨ht, hs⟩
    have hΦ : IsFundamentalOp (0 : ℝ → E →L[ℝ] E) a₀
        (fun _ ↦ ContinuousLinearMap.id ℝ E) := by
      refine ⟨fun τ _ ↦ ?_, fun _ _ ↦ isUnit_one⟩
      simpa only [Pi.zero_apply, ContinuousLinearMap.zero_comp] using
        hasDerivAt_const τ (ContinuousLinearMap.id ℝ E)
    have h := hΦ.comp_inv_eq_rayODEEvol continuousOn_const ht hs
    rw [← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp] at h
    exact h.symm
  · exact rayODEEvol_eq_id_of_not_mem hmem

/-- The propagator `rayODEEvol 0 ⊥` of the zero generator is a two-sided evolution family on `ℝ`. -/
theorem isTwoSidedEvolutionFamily_rayODEEvol_zero :
    IsTwoSidedEvolutionFamily ℝ ⊥ (rayODEEvol (0 : ℝ → ℝ →L[ℝ] ℝ) ⊥) :=
  isTwoSidedEvolutionFamily_rayODEEvol continuousOn_const

private lemma pos_of_mem_openRay_zero {t : ℝ} (ht : t ∈ openRay (0 : WithBot ℝ)) : 0 < t := by
  simpa only [← WithBot.coe_zero, openRay_coe, Set.mem_Ioi] using ht

private lemma continuousOn_neg_inv_id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousOn (fun τ : ℝ ↦ -(1 / τ) • ContinuousLinearMap.id ℝ E)
      (openRay (0 : WithBot ℝ)) := by
  have hcoeff : ContinuousOn (fun τ : ℝ ↦ -(1 / τ)) (openRay (0 : WithBot ℝ)) :=
    (continuousOn_const.div continuousOn_id fun τ hτ ↦
      (pos_of_mem_openRay_zero hτ).ne').neg
  exact hcoeff.smul continuousOn_const

/-- `Φ(t) = (1 / t) • id` is a fundamental operator for the singular nonautonomous ODE
`x' = -(1 / t) x` on `openRay (0 : WithBot ℝ) = (0, ∞)`. -/
theorem isFundamentalOp_inv_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsFundamentalOp (fun t ↦ -(1 / t) • ContinuousLinearMap.id ℝ E) (0 : WithBot ℝ)
      (fun t ↦ (1 / t) • ContinuousLinearMap.id ℝ E) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_pos : 0 < t := pos_of_mem_openRay_zero ht
    have hd : HasDerivAt (fun τ : ℝ ↦ 1 / τ) (-(1 / t) * (1 / t)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht_pos.ne').congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    refine (hd.smul_const (ContinuousLinearMap.id ℝ E)).congr_deriv ?_
    ext v
    simp [smul_smul]
  · have ht_pos : 0 < t := pos_of_mem_openRay_zero ht
    refine ⟨⟨(1 / t) • ContinuousLinearMap.id ℝ E, t • ContinuousLinearMap.id ℝ E, ?_, ?_⟩, rfl⟩
    · ext v
      simp [ContinuousLinearMap.mul_def, smul_smul, mul_inv_cancel₀ ht_pos.ne']
    · ext v
      simp [ContinuousLinearMap.mul_def, smul_smul, inv_mul_cancel₀ ht_pos.ne']

/-- Closed form of the propagator for `x' = -(1 / t) x` on `openRay (0 : WithBot ℝ)`:
`rayODEEvol A 0 t s = (s / t) • id`. -/
theorem rayODEEvol_neg_inv_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t s : ℝ} (ht : t ∈ openRay (0 : WithBot ℝ))
    (hs : s ∈ openRay (0 : WithBot ℝ)) :
    rayODEEvol (fun τ ↦ -(1 / τ) • ContinuousLinearMap.id ℝ E) (0 : WithBot ℝ) t s =
      (s / t) • ContinuousLinearMap.id ℝ E := by
  have hs_pos : 0 < s := pos_of_mem_openRay_zero hs
  have hinv : Ring.inverse ((1 / s) • ContinuousLinearMap.id ℝ E) =
      s • ContinuousLinearMap.id ℝ E := by
    let u : (E →L[ℝ] E)ˣ :=
      ⟨(1 / s) • ContinuousLinearMap.id ℝ E, s • ContinuousLinearMap.id ℝ E,
        by ext v; simp [ContinuousLinearMap.mul_def, smul_smul, mul_inv_cancel₀ hs_pos.ne'],
        by ext v; simp [ContinuousLinearMap.mul_def, smul_smul, inv_mul_cancel₀ hs_pos.ne']⟩
    change Ring.inverse (u : E →L[ℝ] E) = s • ContinuousLinearMap.id ℝ E
    rw [Ring.inverse_unit]
    rfl
  rw [← (isFundamentalOp_inv_id (E := E)).comp_inv_eq_rayODEEvol
    (continuousOn_neg_inv_id E) ht hs, hinv]
  ext v
  simp [smul_smul, div_eq_mul_inv, mul_comm]

/-- Positive witness: `rayODEEvol` of `A(t) = -(1 / t) • id` is a two-sided evolution family
on `openRay (0 : WithBot ℝ) = (0, ∞)`. -/
theorem isTwoSidedEvolutionFamily_rayODEEvol_neg_inv_id :
    IsTwoSidedEvolutionFamily ℝ (0 : WithBot ℝ)
      (rayODEEvol (fun t ↦ -(1 / t) • ContinuousLinearMap.id ℝ ℝ) (0 : WithBot ℝ)) :=
  isTwoSidedEvolutionFamily_rayODEEvol (continuousOn_neg_inv_id ℝ)

/-- Negative witness: the zero operator family `fun _ ↦ 0` is not a fundamental operator of
`x' = 0` on `ℝ` (`openRay ⊥`). -/
theorem not_isFundamentalOp_zero_zero :
    ¬ IsFundamentalOp (0 : ℝ → ℝ →L[ℝ] ℝ) ⊥ (fun _ ↦ 0) := by
  rintro ⟨_, hunit⟩
  have hu : IsUnit (0 : ℝ →L[ℝ] ℝ) := hunit 0 (by simp)
  rcases hu with ⟨u, hu_eq⟩
  have hmul : (0 : ℝ →L[ℝ] ℝ) * (u⁻¹ : (ℝ →L[ℝ] ℝ)ˣ) = 1 := by
    rw [← hu_eq]
    exact u.mul_inv
  rw [zero_mul] at hmul
  have hval := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f (1 : ℝ)) hmul
  simp only [zero_apply, one_apply_eq_self, zero_ne_one] at hval

end Witnesses

end PaperLib.Dynamics
