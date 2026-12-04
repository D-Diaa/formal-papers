/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Partial Least Squares Quadratic Risk, Krylov Subspaces, and Theoretical Variables

Reusable foundation for linear prediction risk under covariance-weighted quadratic forms,
population partial least squares (PLS) Krylov subspaces, and theoretical/accessible statistical
variables on complex Hilbert spaces. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.IsMaximalAccessibleVariable`,
  `PaperLib.ProbabilityTheory.AreRelatedAccessibleVariables`: maximal accessible theoretical
  variables under injective factorization and relatedness via transformations of an ambient
  parameter space.
- `PaperLib.ProbabilityTheory.mulBoundedRealLp`: bounded real multiplication operators on
  `MeasureTheory.Lp ℂ 2 ν` as continuous complex-linear maps.
- `PaperLib.ProbabilityTheory.covQuadForm`, `PaperLib.ProbabilityTheory.linearPredictionMse`:
  covariance-weighted quadratic form `v ⬝ᵥ S.mulVec v` and mean square prediction error
  `∫ ω, (Y ω - b ⬝ᵥ X ω) ^ 2 ∂P`.
- `PaperLib.ProbabilityTheory.plsKrylovSubspace`: finite-step Krylov subspace
  `span {(S ^ j).mulVec σ | j < m}`.

## Main results

- `PaperLib.ProbabilityTheory.norm_mulBoundedRealLp_le_of_bound`,
  `PaperLib.ProbabilityTheory.opNorm_mulBoundedRealLp_le_of_bound`,
  `PaperLib.ProbabilityTheory.mulBoundedRealLp_isSymmetric`,
  `PaperLib.ProbabilityTheory.unitaryConj_isSymmetric`: operator norm bounds and symmetry of
  bounded real multiplication operators on `L²(ν)`, and preservation under unitary conjugation.
- `PaperLib.ProbabilityTheory.linearPredictionMse_eq_residual_add_covQuadForm`,
  `PaperLib.ProbabilityTheory.linearPredictionMse_sub_eq`,
  `PaperLib.ProbabilityTheory.covQuadForm_sum_eigenvector`: exact excess MSPE decomposition around
  a normal-equation solution `S.mulVec β = σ`, two-predictor MSPE difference identity, and
  eigenbasis diagonalization of covariance quadratic forms.
- `PaperLib.ProbabilityTheory.covQuadForm_sub_pos_of_four_mul_lt`,
  `PaperLib.ProbabilityTheory.covQuadForm_sub_nonneg_of_four_mul_le`,
  `PaperLib.ProbabilityTheory.integral_covQuadForm_sub_pos_of_four_mul_lt`,
  `PaperLib.ProbabilityTheory.integral_covQuadForm_sub_nonneg_of_four_mul_le`: Cauchy--Schwarz
  quadratic dominance criteria (`4 ‖v‖_S^2 < ‖u‖_S^2` implies `‖u‖_S^2 - 2 ⟪v, u⟫_S > 0`)
  pointwise and in expectation.
- `PaperLib.ProbabilityTheory.plsKrylovSubspace_finrank_le`: dimension bound
  `dim K_m(S, σ) ≤ m`.

## References

- I. S. Helland, *On the structure of partial least squares regression*, Commun. Stat. Simul.
  Comput. **17** (1988), 581--607, `doi:10.1080/03610918808812681`.
- I. S. Helland, *Partial least squares regression and statistical models*, Scand. J. Stat. **17**
  (1990), 97--114.
- R. D. Cook, I. S. Helland, and Z. Su, *Envelopes and partial least squares regression*, J. R.
  Stat. Soc. Ser. B **75** (2013), 851--877, `doi:10.1111/rssb.12018`.
- R. D. Cook, *An Introduction to Envelopes: Dimension Reduction for Efficient Estimation in
  Multivariate Statistics*, John Wiley & Sons, Hoboken, NJ, 2018, `doi:10.1002/9781119422976`.
- T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, New York, 2009, `doi:10.1007/978-0-387-84858-7`.
- I. S. Helland, *An alternative foundation of quantum theory*, Found. Phys. **54** (2024), 3,
  `doi:10.1007/s10701-023-00734-8`.
-/

open MeasureTheory Matrix

universe u v

public section

namespace PaperLib.ProbabilityTheory

/-! ### Theoretical and accessible variables -/

/-- An accessible variable `θ : Ω → β` is *maximal* if whenever `θ = f ∘ ψ` for a map
`f : γ → β` that is not injective on `Set.range ψ` (so `ψ` strictly refines `θ`), the finer
variable `ψ : Ω → γ` is not accessible. -/
@[expose] def IsMaximalAccessibleVariable {Ω : Type u}
    (isAccessible : ∀ {α : Type v}, (Ω → α) → Prop) {β : Type v} (θ : Ω → β) : Prop :=
  isAccessible θ ∧
    ∀ {γ : Type v} (ψ : Ω → γ) (f : γ → β),
      θ = f ∘ ψ → ¬Set.InjOn f (Set.range ψ) → ¬isAccessible ψ

lemma isMaximalAccessibleVariable_iff {Ω : Type u}
    (isAccessible : ∀ {α : Type v}, (Ω → α) → Prop) {β : Type v} (θ : Ω → β) :
    IsMaximalAccessibleVariable isAccessible θ ↔
      isAccessible θ ∧
        ∀ {γ : Type v} (ψ : Ω → γ) (f : γ → β),
          θ = f ∘ ψ → ¬Set.InjOn f (Set.range ψ) → ¬isAccessible ψ :=
  Iff.rfl

/-- A maximal accessible variable is accessible. -/
lemma IsMaximalAccessibleVariable.isAccessible {Ω : Type u}
    {isAccessible : ∀ {α : Type v}, (Ω → α) → Prop} {β : Type v} {θ : Ω → β}
    (hθ : IsMaximalAccessibleVariable isAccessible θ) :
    isAccessible θ :=
  hθ.1

/-- A maximal accessible variable admits no accessible strict refinement `θ = f ∘ ψ` where `f`
is non-injective on `Set.range ψ`. -/
lemma IsMaximalAccessibleVariable.not_isAccessible_of_comp {Ω : Type u}
    {isAccessible : ∀ {α : Type v}, (Ω → α) → Prop} {β γ : Type v} {θ : Ω → β}
    (hθ : IsMaximalAccessibleVariable isAccessible θ) (ψ : Ω → γ) (f : γ → β)
    (hcomp : θ = f ∘ ψ) (hf : ¬Set.InjOn f (Set.range ψ)) :
    ¬isAccessible ψ :=
  hθ.2 ψ f hcomp hf

/-- Two variables `θ, η : Ω → β` on an ambient parameter space `Ω` are *related* if there exists
a self-map `k : Ω → Ω` such that `η = θ ∘ k`. -/
@[expose] def AreRelatedAccessibleVariables {Ω : Type u} {β : Type v} (θ η : Ω → β) : Prop :=
  ∃ k : Ω → Ω, η = θ ∘ k

lemma areRelatedAccessibleVariables_iff {Ω : Type u} {β : Type v} (θ η : Ω → β) :
    AreRelatedAccessibleVariables θ η ↔ ∃ k : Ω → Ω, η = θ ∘ k :=
  Iff.rfl

/-- Every variable is related to itself via the identity transformation on `Ω`. -/
lemma areRelatedAccessibleVariables_refl {Ω : Type u} {β : Type v} (θ : Ω → β) :
    AreRelatedAccessibleVariables θ θ :=
  ⟨id, rfl⟩

-- Positive non-surjective benchmark: in the post-composition closure of `Prod.fst` on
-- `Bool × Bool`, a non-surjective injective transform of `Prod.fst` is maximal.
example :
    IsMaximalAccessibleVariable
      (Ω := Bool × Bool) (fun {α} (ζ : Bool × Bool → α) ↦ ∃ g : Bool → α, ζ = g ∘ Prod.fst)
      (fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else 0) := by
  refine ⟨⟨fun b ↦ if b then 1 else 0, rfl⟩, fun ψ f hcomp hnot ⟨g, hg⟩ ↦ hnot ?_⟩
  rintro _ ⟨⟨a₁, b₁⟩, rfl⟩ _ ⟨⟨a₂, b₂⟩, rfl⟩ hfa
  have h1 := congrFun hcomp (a₁, b₁)
  have h2 := congrFun hcomp (a₂, b₂)
  simp only [Function.comp_apply] at h1 h2
  have heq : (if a₁ then (1 : ℝ) else 0) = if a₂ then 1 else 0 := h1.trans (hfa.trans h2.symm)
  have ha : a₁ = a₂ := by
    cases a₁ <;> cases a₂ <;> first | rfl | (norm_num at heq)
  simp [hg, ha]

-- Negative benchmark: in the same family, a constant variable is accessible but not maximal,
-- since `Prod.fst` is an accessible strict refinement.
example :
    ¬IsMaximalAccessibleVariable
      (Ω := Bool × Bool) (fun {α} (ζ : Bool × Bool → α) ↦ ∃ g : Bool → α, ζ = g ∘ Prod.fst)
      (fun _ : Bool × Bool ↦ (0 : ℝ)) := by
  intro hmax
  refine hmax.not_isAccessible_of_comp Prod.fst (fun _ ↦ (0 : ℝ)) rfl ?_ ⟨id, rfl⟩
  intro hinj
  have h := hinj ⟨(true, false), rfl⟩ ⟨(false, false), rfl⟩ rfl
  cases h

-- Negative benchmark: when every variable on `Bool × Bool` is accessible, `Prod.fst` is not
-- maximal because `id` strictly refines it.
example :
    ¬IsMaximalAccessibleVariable (Ω := Bool × Bool) (fun {_} _ ↦ True) Prod.fst := by
  intro hmax
  refine hmax.not_isAccessible_of_comp id Prod.fst rfl ?_ trivial
  intro hinj
  have h := hinj ⟨(true, true), rfl⟩ ⟨(true, false), rfl⟩ rfl
  simp at h

/-! ### Bounded real multiplication operators on `L²(ν)` -/

private lemma memLp_mul_bounded_real {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (u : Lp ℂ 2 ν) :
    MemLp (fun x ↦ (h x : ℂ) * u x) 2 ν := by
  rcases hb with ⟨C, hC⟩
  have hae : AEStronglyMeasurable (fun x ↦ (h x : ℂ) * u x) ν :=
    (Complex.continuous_ofReal.measurable.comp hh).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  refine (Lp.memLp u).of_le_mul (c := max C 0) hae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (norm_nonneg _)

private lemma norm_toLp_mul_bounded_real_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (h : α → ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C)
    (u : Lp ℂ 2 ν) (hmem : MemLp (fun x ↦ (h x : ℂ) * u x) 2 ν) :
    ‖hmem.toLp (fun x ↦ (h x : ℂ) * u x)‖ ≤ C * ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmem)]
  have hle1 : eLpNorm (fun x ↦ (h x : ℂ) * u x) 2 ν ≤
      eLpNorm (C • (u : α → ℂ)) 2 ν := by
    refine eLpNorm_mono_ae hmem.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hle2 : eLpNorm (C • (u : α → ℂ)) 2 ν ≤ ‖C‖ₑ * eLpNorm (u : α → ℂ) 2 ν :=
    eLpNorm_const_smul_le
  have hne_top : ‖C‖ₑ * eLpNorm (u : α → ℂ) 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top eNorm_ne_top (Lp.memLp u).eLpNorm_lt_top.ne
  refine (ENNReal.toReal_mono hne_top (hle1.trans hle2)).trans_eq ?_
  rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg hC0]

private noncomputable def mulBoundedRealLpLinear {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C) :
    Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν where
  toFun u := (memLp_mul_bounded_real h hh hb u).toLp (fun x ↦ (h x : ℂ) * u x)
  map_add' u v := by
    ext1
    have huv : ((memLp_mul_bounded_real h hh hb (u + v)).toLp (fun x ↦ (h x : ℂ) * (u + v) x) :
        α → ℂ) =ᵐ[ν] fun x ↦ (h x : ℂ) * (u + v) x :=
      MemLp.coeFn_toLp _
    have hu : ((memLp_mul_bounded_real h hh hb u).toLp (fun x ↦ (h x : ℂ) * u x) : α → ℂ)
        =ᵐ[ν] fun x ↦ (h x : ℂ) * u x := MemLp.coeFn_toLp _
    have hv : ((memLp_mul_bounded_real h hh hb v).toLp (fun x ↦ (h x : ℂ) * v x) : α → ℂ)
        =ᵐ[ν] fun x ↦ (h x : ℂ) * v x := MemLp.coeFn_toLp _
    have hadd_uv := Lp.coeFn_add u v
    have hadd_res := Lp.coeFn_add
      ((memLp_mul_bounded_real h hh hb u).toLp (fun x ↦ (h x : ℂ) * u x))
      ((memLp_mul_bounded_real h hh hb v).toLp (fun x ↦ (h x : ℂ) * v x))
    filter_upwards [huv, hu, hv, hadd_uv, hadd_res] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx4, hx5]
    simp only [Pi.add_apply]
    rw [hx2, hx3]
    ring
  map_smul' c u := by
    ext1
    have hcu : ((memLp_mul_bounded_real h hh hb (c • u)).toLp (fun x ↦ (h x : ℂ) * (c • u) x) :
        α → ℂ) =ᵐ[ν] fun x ↦ (h x : ℂ) * (c • u) x :=
      MemLp.coeFn_toLp _
    have hu : ((memLp_mul_bounded_real h hh hb u).toLp (fun x ↦ (h x : ℂ) * u x) : α → ℂ)
        =ᵐ[ν] fun x ↦ (h x : ℂ) * u x := MemLp.coeFn_toLp _
    have hsmul_u := Lp.coeFn_smul c u
    have hsmul_res := Lp.coeFn_smul c
      ((memLp_mul_bounded_real h hh hb u).toLp (fun x ↦ (h x : ℂ) * u x))
    filter_upwards [hcu, hu, hsmul_u, hsmul_res] with x hx1 hx2 hx3 hx4
    rw [hx1, hx3]
    simp only [RingHom.id_apply, hx4, Pi.smul_apply, smul_eq_mul]
    rw [hx2]
    ring

/-- Bounded multiplication operator `ψ ↦ h • ψ` on `MeasureTheory.Lp ℂ 2 ν` induced by a
bounded measurable real-valued function `h : α → ℝ`. -/
noncomputable def mulBoundedRealLp {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (mulBoundedRealLpLinear ν h hh hb).mkContinuous (max hb.choose 0) fun u ↦
    norm_toLp_mul_bounded_real_le h (le_max_right hb.choose 0)
      (fun x ↦ (hb.choose_spec x).trans (le_max_left _ _)) u
      (memLp_mul_bounded_real h hh hb u)

/-- Almost-everywhere pointwise action of `mulBoundedRealLp`. -/
lemma mulBoundedRealLp_coeFn_ae {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (u : Lp ℂ 2 ν) :
    ((mulBoundedRealLp ν h hh hb u : Lp ℂ 2 ν) : α → ℂ) =ᵐ[ν] fun x ↦ (h x : ℂ) * u x :=
  MemLp.coeFn_toLp (memLp_mul_bounded_real h hh hb u)

/-- Unfolding formula for `mulBoundedRealLp` in terms of `MemLp.toLp`. -/
theorem mulBoundedRealLp_eq_toLp {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (u : Lp ℂ 2 ν) (hmem : MemLp (fun x ↦ (h x : ℂ) * u x) 2 ν) :
    mulBoundedRealLp ν h hh hb u = hmem.toLp (fun x ↦ (h x : ℂ) * u x) := by
  rfl

/-- `L²` norm bound for `mulBoundedRealLp` under any uniform bound `‖h‖_∞ ≤ C`. -/
theorem norm_mulBoundedRealLp_le_of_bound {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C) (u : Lp ℂ 2 ν) :
    ‖mulBoundedRealLp ν h hh hb u‖ ≤ C * ‖u‖ :=
  norm_toLp_mul_bounded_real_le h hC0 hC u (memLp_mul_bounded_real h hh hb u)

/-- Operator norm bound for `mulBoundedRealLp` under any uniform bound `‖h‖_∞ ≤ C`. -/
theorem opNorm_mulBoundedRealLp_le_of_bound {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C) :
    ‖mulBoundedRealLp ν h hh hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 (norm_mulBoundedRealLp_le_of_bound ν h hh hb hC0 hC)

/-- Every bounded real multiplication operator on `Lp ℂ 2 ν` is symmetric with respect to the
`L²` inner product. -/
theorem mulBoundedRealLp_isSymmetric {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h : α → ℝ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (u v : Lp ℂ 2 ν) :
    inner ℂ (mulBoundedRealLp ν h hh hb u) v = inner ℂ u (mulBoundedRealLp ν h hh hb v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hu := mulBoundedRealLp_coeFn_ae ν h hh hb u
  have hv := mulBoundedRealLp_coeFn_ae ν h hh hb v
  filter_upwards [hu, hv] with x hxu hxv
  change inner ℂ (((mulBoundedRealLp ν h hh hb u : Lp ℂ 2 ν) : α → ℂ) x) ((v : α → ℂ) x) =
    inner ℂ ((u : α → ℂ) x) (((mulBoundedRealLp ν h hh hb v : Lp ℂ 2 ν) : α → ℂ) x)
  rw [hxu, hxv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Conjugating a symmetric operator `A` on a complex inner product space by a unitary
equivalence `U` yields a symmetric operator `U⁻¹ ∘ A ∘ U`. -/
theorem unitaryConj_isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →ₗ[ℂ] H)
    (hA : ∀ u v : H, inner ℂ (A u) v = inner ℂ u (A v)) (u v : H) :
    inner ℂ (U.symm (A (U u))) v = inner ℂ u (U.symm (A (U v))) := by
  calc
    inner ℂ (U.symm (A (U u))) v
        = inner ℂ (U (U.symm (A (U u)))) (U v) := (U.inner_map_map _ _).symm
    _ = inner ℂ (A (U u)) (U v) := by rw [U.apply_symm_apply]
    _ = inner ℂ (U u) (A (U v)) := hA (U u) (U v)
    _ = inner ℂ (U u) (U (U.symm (A (U v)))) := by rw [U.apply_symm_apply]
    _ = inner ℂ u (U.symm (A (U v))) := U.inner_map_map _ _

/-! ### Covariance-weighted quadratic prediction risk -/

/-- Covariance-weighted quadratic form `v' S v` for a matrix `S : Matrix κ κ ℝ` and vector
`v : κ → ℝ`. -/
@[expose] def covQuadForm {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) (v : κ → ℝ) : ℝ :=
  v ⬝ᵥ S.mulVec v

/-- Application equation for `covQuadForm`. -/
lemma covQuadForm_apply {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) (v : κ → ℝ) :
    covQuadForm S v = v ⬝ᵥ S.mulVec v :=
  rfl

/-- The covariance-weighted quadratic form vanishes at `0`. -/
@[simp]
lemma covQuadForm_zero {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) :
    covQuadForm S 0 = 0 := by
  simp [covQuadForm]

/-- The covariance-weighted quadratic form is even under negation. -/
@[simp]
lemma covQuadForm_neg {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) (v : κ → ℝ) :
    covQuadForm S (-v) = covQuadForm S v := by
  simp [covQuadForm, Matrix.mulVec_neg]

/-- Quadratic scaling of `covQuadForm` under scalar multiplication. -/
lemma covQuadForm_smul {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) (c : ℝ) (v : κ → ℝ) :
    covQuadForm S (c • v) = c ^ 2 * covQuadForm S v := by
  simp only [covQuadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- For a positive semidefinite matrix `S`, `covQuadForm S v` is nonnegative. -/
lemma covQuadForm_nonneg_of_posSemidef {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (v : κ → ℝ) :
    0 ≤ covQuadForm S v := by
  simpa [covQuadForm] using hS.dotProduct_mulVec_nonneg v

/-- For a positive definite matrix `S`, `covQuadForm S v` is strictly positive for `v ≠ 0`. -/
lemma covQuadForm_pos_of_posDef {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) {v : κ → ℝ} (hv : v ≠ 0) :
    0 < covQuadForm S v := by
  simpa [covQuadForm] using hS.dotProduct_mulVec_pos hv

/-- Symmetry of the bilinear form `u ⬝ᵥ S.mulVec v` when `S` is symmetric. -/
lemma dotProduct_mulVec_comm_of_isSymm {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) (u v : κ → ℝ) :
    u ⬝ᵥ S.mulVec v = v ⬝ᵥ S.mulVec u := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hS.apply i j]
  ring

private lemma posSemidef_isSymm_real {κ : Type*}
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) : S.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian

/-- Difference-of-squares factorization for a symmetric covariance quadratic form:
`b₂' S b₂ - b₁' S b₁ = (b₂ + b₁)' S (b₂ - b₁)`. -/
theorem covQuadForm_sub_eq_of_isSymm {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) (b₂ b₁ : κ → ℝ) :
    covQuadForm S b₂ - covQuadForm S b₁ = (b₂ + b₁) ⬝ᵥ S.mulVec (b₂ - b₁) := by
  have hcross : b₂ ⬝ᵥ S.mulVec b₁ = b₁ ⬝ᵥ S.mulVec b₂ :=
    dotProduct_mulVec_comm_of_isSymm hS b₂ b₁
  simp only [covQuadForm, Matrix.mulVec_sub, dotProduct_sub, add_dotProduct]
  linarith

/-- Mean square prediction error `E[(Y - b · X)²]` of a linear predictor `b : κ → ℝ`. -/
@[expose] noncomputable def linearPredictionMse {Ω κ : Type*} [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → κ → ℝ) (Y : Ω → ℝ) (b : κ → ℝ) : ℝ :=
  ∫ ω, (Y ω - b ⬝ᵥ X ω) ^ 2 ∂P

/-- Application equation for `linearPredictionMse`. -/
lemma linearPredictionMse_apply {Ω κ : Type*} [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → κ → ℝ) (Y : Ω → ℝ) (b : κ → ℝ) :
    linearPredictionMse P X Y b = ∫ ω, (Y ω - b ⬝ᵥ X ω) ^ 2 ∂P :=
  rfl

/-- Mean square prediction error is always nonnegative. -/
lemma linearPredictionMse_nonneg {Ω κ : Type*} [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → κ → ℝ) (Y : Ω → ℝ) (b : κ → ℝ) :
    0 ≤ linearPredictionMse P X Y b :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma integrable_finset_sum_set {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) (s : Finset ι) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a).add ih

private lemma integrable_finset_sum_univ {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i, f i ω) P :=
  integrable_finset_sum_set hf Finset.univ

private lemma integral_finset_sum_univ {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    (∫ ω, ∑ i, f i ω ∂P) = ∑ i, ∫ ω, f i ω ∂P := by
  classical
  have h : ∀ s : Finset ι, (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [heq, integral_add (hf a) (integrable_finset_sum_set hf s), Finset.sum_insert ha, ih]
  exact h Finset.univ

private lemma linearPredictionMse_expand {Ω κ : Type*} [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → κ → ℝ) (Y : Ω → ℝ) (S : Matrix κ κ ℝ) (σ : κ → ℝ)
    (hS_eq : ∀ i j, S i j = ∫ ω, X ω i * X ω j ∂P)
    (hσ_eq : ∀ i, σ i = ∫ ω, Y ω * X ω i ∂P)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P)
    (hYX : ∀ i, Integrable (fun ω ↦ Y ω * X ω i) P)
    (hXX : ∀ i j, Integrable (fun ω ↦ X ω i * X ω j) P)
    (c : κ → ℝ) :
    linearPredictionMse P X Y c =
      (∫ ω, Y ω ^ 2 ∂P) - 2 * (c ⬝ᵥ σ) + covQuadForm S c := by
  have h1 : (fun ω ↦ (Y ω - c ⬝ᵥ X ω) ^ 2) =
      fun ω ↦ (Y ω ^ 2 - 2 * ∑ i, c i * (Y ω * X ω i)) +
        ∑ i, ∑ j, (c i * c j) * (X ω i * X ω j) := by
    ext ω
    simp only [dotProduct]
    have hsq : (∑ i, c i * X ω i) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (X ω i * X ω j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hmid : Y ω * ∑ i, c i * X ω i = ∑ i, c i * (Y ω * X ω i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      (Y ω - ∑ i, c i * X ω i) ^ 2
          = Y ω ^ 2 - 2 * (Y ω * ∑ i, c i * X ω i) + (∑ i, c i * X ω i) ^ 2 := by ring
      _ = (Y ω ^ 2 - 2 * ∑ i, c i * (Y ω * X ω i)) +
            ∑ i, ∑ j, (c i * c j) * (X ω i * X ω j) := by rw [hmid, hsq]
  have hint1 : Integrable (fun ω ↦ 2 * ∑ i, c i * (Y ω * X ω i)) P :=
    (integrable_finset_sum_univ fun i ↦ (hYX i).const_mul (c i)).const_mul 2
  have hint2 : Integrable (fun ω ↦ ∑ i, ∑ j, (c i * c j) * (X ω i * X ω j)) P :=
    integrable_finset_sum_univ fun i ↦
      integrable_finset_sum_univ fun j ↦ (hXX i j).const_mul (c i * c j)
  rw [linearPredictionMse, h1,
    integral_add (f := fun ω ↦ Y ω ^ 2 - 2 * ∑ i, c i * (Y ω * X ω i)) (hY2.sub hint1) hint2,
    integral_sub (f := fun ω ↦ Y ω ^ 2) hY2 hint1,
    integral_const_mul,
    integral_finset_sum_univ fun i ↦ (hYX i).const_mul (c i),
    integral_finset_sum_univ fun i ↦
      integrable_finset_sum_univ fun j ↦ (hXX i j).const_mul (c i * c j)]
  have hsum1 : (∑ i, ∫ ω, c i * (Y ω * X ω i) ∂P) = c ⬝ᵥ σ := by
    simp only [dotProduct, integral_const_mul, hσ_eq]
  have hsum2 : (∑ i, ∫ ω, ∑ j, (c i * c j) * (X ω i * X ω j) ∂P) = covQuadForm S c := by
    simp only [covQuadForm, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_univ fun j ↦ (hXX i j).const_mul (c i * c j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hS_eq]
    ring
  rw [hsum1, hsum2]

/-- Exact excess MSPE decomposition: when `S` is the second-moment matrix of `X`, `σ` is the
cross-moment vector of `(X, Y)`, and `S.mulVec β = σ`, the mean square prediction error of any
vector `b` equals the irreducible MSPE at `β` plus `(b - β)' S (b - β)`. -/
theorem linearPredictionMse_eq_residual_add_covQuadForm {Ω κ : Type*} [Fintype κ]
    [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → κ → ℝ) (Y : Ω → ℝ)
    (S : Matrix κ κ ℝ) (σ β : κ → ℝ)
    (hS : S.IsSymm)
    (hS_eq : ∀ i j, S i j = ∫ ω, X ω i * X ω j ∂P)
    (hσ_eq : ∀ i, σ i = ∫ ω, Y ω * X ω i ∂P)
    (hβ : S.mulVec β = σ)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P)
    (hYX : ∀ i, Integrable (fun ω ↦ Y ω * X ω i) P)
    (hXX : ∀ i j, Integrable (fun ω ↦ X ω i * X ω j) P)
    (b : κ → ℝ) :
    linearPredictionMse P X Y b =
      linearPredictionMse P X Y β + covQuadForm S (b - β) := by
  rw [linearPredictionMse_expand P X Y S σ hS_eq hσ_eq hY2 hYX hXX b,
    linearPredictionMse_expand P X Y S σ hS_eq hσ_eq hY2 hYX hXX β]
  have hquad : covQuadForm S b - covQuadForm S β =
      (b + β) ⬝ᵥ S.mulVec (b - β) := covQuadForm_sub_eq_of_isSymm hS b β
  have hlin : (b + β) ⬝ᵥ S.mulVec (b - β) =
      2 * ((b - β) ⬝ᵥ σ) + covQuadForm S (b - β) := by
    have hcomm : β ⬝ᵥ S.mulVec (b - β) = (b - β) ⬝ᵥ S.mulVec β :=
      dotProduct_mulVec_comm_of_isSymm hS β (b - β)
    have hsplit : b + β = (b - β) + 2 • β := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      norm_num
      ring
    rw [hsplit, add_dotProduct, smul_dotProduct, nsmul_eq_mul, Nat.cast_ofNat, hcomm, hβ,
      covQuadForm]
    ring
  have hdot : b ⬝ᵥ σ - β ⬝ᵥ σ = (b - β) ⬝ᵥ σ := by
    simp only [sub_dotProduct]
  linarith

/-- Difference of mean square prediction errors between two linear predictors `b₂` and `b₁`. -/
theorem linearPredictionMse_sub_eq {Ω κ : Type*} [Fintype κ]
    [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → κ → ℝ) (Y : Ω → ℝ)
    (S : Matrix κ κ ℝ) (σ β : κ → ℝ)
    (hS : S.IsSymm)
    (hS_eq : ∀ i j, S i j = ∫ ω, X ω i * X ω j ∂P)
    (hσ_eq : ∀ i, σ i = ∫ ω, Y ω * X ω i ∂P)
    (hβ : S.mulVec β = σ)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P)
    (hYX : ∀ i, Integrable (fun ω ↦ Y ω * X ω i) P)
    (hXX : ∀ i j, Integrable (fun ω ↦ X ω i * X ω j) P)
    (b₁ b₂ : κ → ℝ) :
    linearPredictionMse P X Y b₂ - linearPredictionMse P X Y b₁ =
      (b₂ + b₁ - 2 • β) ⬝ᵥ S.mulVec (b₂ - b₁) := by
  rw [linearPredictionMse_eq_residual_add_covQuadForm P X Y S σ β hS hS_eq hσ_eq hβ hY2 hYX hXX b₂,
    linearPredictionMse_eq_residual_add_covQuadForm P X Y S σ β hS hS_eq hσ_eq hβ hY2 hYX hXX b₁]
  have hsub : (b₂ - β) + (b₁ - β) = b₂ + b₁ - 2 • β := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    norm_num
    ring
  have hdiff : (b₂ - β) - (b₁ - β) = b₂ - b₁ := by
    ext i
    simp only [Pi.sub_apply]
    ring
  have hq := covQuadForm_sub_eq_of_isSymm hS (b₂ - β) (b₁ - β)
  rw [hsub, hdiff] at hq
  linarith

/-- Diagonalization of a covariance quadratic form in an orthonormal eigenbasis: if
`S.mulVec (d j) = lam j • d j` and `d i ⬝ᵥ d j = δ_{ij}`, then
`covQuadForm S (∑ j, c j • d j) = ∑ j, c j ^ 2 * lam j`. -/
theorem covQuadForm_sum_eigenvector {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (S : Matrix κ κ ℝ) (d : ι → κ → ℝ) (lam c : ι → ℝ)
    (heig : ∀ j, S.mulVec (d j) = lam j • d j)
    (horth : ∀ i j, d i ⬝ᵥ d j = if i = j then 1 else 0) :
    covQuadForm S (∑ j, c j • d j) = ∑ j, c j ^ 2 * lam j := by
  have hmul : S.mulVec (∑ j, c j • d j) = ∑ j, (c j * lam j) • d j := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, heig j, smul_smul]
  rw [covQuadForm, hmul, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct_sum, smul_dotProduct]
  have hinner : ∀ j : ι, c i * (d i ⬝ᵥ (c j * lam j) • d j) =
      if i = j then c i ^ 2 * lam i else 0 := by
    intro j
    rw [dotProduct_smul, horth i j]
    split_ifs with hij
    · subst hij
      ring
    · rw [smul_zero, mul_zero]
  simp only [smul_eq_mul, hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### Cauchy--Schwarz quadratic dominance criteria -/

private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) :
    b ^ 2 ≤ c * a := by
  by_cases ha0 : a = 0
  · rw [ha0, mul_zero]
    by_contra hlt
    push Not at hlt
    have hb : b ≠ 0 := by
      intro h0
      rw [h0] at hlt
      norm_num at hlt
    have h1 := hquad (-(c + 1) / (2 * b))
    rw [ha0, zero_mul, zero_add] at h1
    have hcancel : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by
      field_simp [hb]
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := hquad (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (c * a - b ^ 2) / a := by
      field_simp [ha0]
      ring
    rw [hsimp, le_div_iff₀ hapos, zero_mul] at h1
    linarith

private lemma covQuadForm_sub_sub_eq {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) (u v : κ → ℝ) :
    covQuadForm S (u - v) - covQuadForm S v =
      covQuadForm S u - 2 * (v ⬝ᵥ S.mulVec u) := by
  have hcomm : u ⬝ᵥ S.mulVec v = v ⬝ᵥ S.mulVec u :=
    dotProduct_mulVec_comm_of_isSymm hS u v
  simp only [covQuadForm, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith

private lemma sub_two_mul_pos_of_sq_le {a b c : ℝ}
    (hc : 0 ≤ c) (hcs : b ^ 2 ≤ c * a) (h4 : 4 * c < a) :
    0 < a - 2 * b := by
  by_cases hsign : b ≤ 0
  · linarith
  · push Not at hsign
    have ha : 0 < a := by linarith
    have hsq : (2 * b) ^ 2 < a ^ 2 := by nlinarith
    nlinarith [ha, hsq]

private lemma sub_two_mul_nonneg_of_sq_le {a b c : ℝ}
    (hc : 0 ≤ c) (hcs : b ^ 2 ≤ c * a) (h4 : 4 * c ≤ a) :
    0 ≤ a - 2 * b := by
  by_cases hsign : b ≤ 0
  · linarith
  · push Not at hsign
    have ha : 0 ≤ a := by linarith
    have hsq : (2 * b) ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith [ha, hsq]

private lemma inner_cov_sq_le {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (v u : κ → ℝ) :
    (v ⬝ᵥ S.mulVec u) ^ 2 ≤ covQuadForm S v * covQuadForm S u := by
  have hSymm : S.IsSymm := posSemidef_isSymm_real hS
  refine sq_le_mul_of_quad_nonneg (covQuadForm_nonneg_of_posSemidef hS u) fun t ↦ ?_
  have h0 := covQuadForm_nonneg_of_posSemidef hS (v + t • u)
  have hcomm : u ⬝ᵥ S.mulVec v = v ⬝ᵥ S.mulVec u :=
    dotProduct_mulVec_comm_of_isSymm hSymm u v
  simp only [covQuadForm, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at h0 ⊢
  rw [hcomm] at h0
  exact le_of_le_of_eq h0 (by ring)

/-- Pointwise quadratic dominance: if `4 (v' S v) < u' S u` for `S` positive semidefinite,
then `(u - v)' S (u - v) - v' S v = u' S u - 2 v' S u > 0`. -/
theorem covQuadForm_sub_pos_of_four_mul_lt {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) {v u : κ → ℝ}
    (h4 : 4 * covQuadForm S v < covQuadForm S u) :
    0 < covQuadForm S (u - v) - covQuadForm S v := by
  rw [covQuadForm_sub_sub_eq (posSemidef_isSymm_real hS) u v]
  exact sub_two_mul_pos_of_sq_le (covQuadForm_nonneg_of_posSemidef hS v)
    (inner_cov_sq_le hS v u) h4

/-- Non-strict pointwise quadratic dominance: `4 (v' S v) ≤ u' S u` implies
`0 ≤ (u - v)' S (u - v) - v' S v`. -/
theorem covQuadForm_sub_nonneg_of_four_mul_le {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) {v u : κ → ℝ}
    (h4 : 4 * covQuadForm S v ≤ covQuadForm S u) :
    0 ≤ covQuadForm S (u - v) - covQuadForm S v := by
  rw [covQuadForm_sub_sub_eq (posSemidef_isSymm_real hS) u v]
  exact sub_two_mul_nonneg_of_sq_le (covQuadForm_nonneg_of_posSemidef hS v)
    (inner_cov_sq_le hS v u) h4

private lemma integral_inner_cov_sq_le {Ω κ : Type*} [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (v u : Ω → κ → ℝ)
    (hvv : Integrable (fun ω ↦ covQuadForm S (v ω)) P)
    (huu : Integrable (fun ω ↦ covQuadForm S (u ω)) P)
    (hvu : Integrable (fun ω ↦ v ω ⬝ᵥ S.mulVec (u ω)) P) :
    (∫ ω, v ω ⬝ᵥ S.mulVec (u ω) ∂P) ^ 2 ≤
      (∫ ω, covQuadForm S (v ω) ∂P) * (∫ ω, covQuadForm S (u ω) ∂P) := by
  have hSymm : S.IsSymm := posSemidef_isSymm_real hS
  refine sq_le_mul_of_quad_nonneg
    (integral_nonneg fun ω ↦ covQuadForm_nonneg_of_posSemidef hS (u ω)) fun t ↦ ?_
  have hpt : ∀ ω, 0 ≤ (covQuadForm S (u ω) * t ^ 2 +
      2 * (v ω ⬝ᵥ S.mulVec (u ω)) * t) + covQuadForm S (v ω) := by
    intro ω
    have hcomm : u ω ⬝ᵥ S.mulVec (v ω) = v ω ⬝ᵥ S.mulVec (u ω) :=
      dotProduct_mulVec_comm_of_isSymm hSymm (u ω) (v ω)
    have h0 := covQuadForm_nonneg_of_posSemidef hS (v ω + t • u ω)
    simp only [covQuadForm, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at h0
    rw [hcomm] at h0
    exact le_of_le_of_eq h0 (by simp only [covQuadForm]; ring)
  have hint1 : Integrable (fun ω ↦ covQuadForm S (u ω) * t ^ 2) P := huu.mul_const (t ^ 2)
  have hint2 : Integrable (fun ω ↦ 2 * (v ω ⬝ᵥ S.mulVec (u ω)) * t) P :=
    (hvu.const_mul 2).mul_const t
  have hnonneg : 0 ≤ ∫ ω, ((covQuadForm S (u ω) * t ^ 2 +
      2 * (v ω ⬝ᵥ S.mulVec (u ω)) * t) + covQuadForm S (v ω)) ∂P :=
    integral_nonneg hpt
  rw [integral_add (f := fun ω ↦ covQuadForm S (u ω) * t ^ 2 +
        2 * (v ω ⬝ᵥ S.mulVec (u ω)) * t) (hint1.add hint2) hvv,
    integral_add (f := fun ω ↦ covQuadForm S (u ω) * t ^ 2) hint1 hint2,
    integral_mul_const, integral_mul_const, integral_const_mul] at hnonneg
  exact hnonneg

private lemma integral_covQuadForm_sub_sub_eq {Ω κ : Type*} [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) {S : Matrix κ κ ℝ} (hS : S.IsSymm) (v u : Ω → κ → ℝ)
    (hvv : Integrable (fun ω ↦ covQuadForm S (v ω)) P)
    (huu : Integrable (fun ω ↦ covQuadForm S (u ω)) P)
    (hvu : Integrable (fun ω ↦ v ω ⬝ᵥ S.mulVec (u ω)) P) :
    (∫ ω, covQuadForm S (u ω - v ω) ∂P) - ∫ ω, covQuadForm S (v ω) ∂P =
      (∫ ω, covQuadForm S (u ω) ∂P) - 2 * ∫ ω, v ω ⬝ᵥ S.mulVec (u ω) ∂P := by
  have hpt : (fun ω ↦ covQuadForm S (u ω - v ω)) =
      fun ω ↦ (covQuadForm S (u ω) - 2 * (v ω ⬝ᵥ S.mulVec (u ω))) + covQuadForm S (v ω) := by
    ext ω
    linarith [covQuadForm_sub_sub_eq hS (u ω) (v ω)]
  rw [hpt,
    integral_add (f := fun ω ↦ covQuadForm S (u ω) - 2 * (v ω ⬝ᵥ S.mulVec (u ω)))
      (huu.sub (hvu.const_mul 2)) hvv,
    integral_sub (f := fun ω ↦ covQuadForm S (u ω)) huu (hvu.const_mul 2),
    integral_const_mul]
  ring

/-- Expected quadratic dominance: if `4 E[v' S v] < E[u' S u]`, then
`0 < E[(u - v)' S (u - v)] - E[v' S v]`. -/
theorem integral_covQuadForm_sub_pos_of_four_mul_lt {Ω κ : Type*} [Fintype κ]
    [MeasurableSpace Ω] (P : Measure Ω) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (v u : Ω → κ → ℝ)
    (hvv : Integrable (fun ω ↦ covQuadForm S (v ω)) P)
    (huu : Integrable (fun ω ↦ covQuadForm S (u ω)) P)
    (hvu : Integrable (fun ω ↦ v ω ⬝ᵥ S.mulVec (u ω)) P)
    (h4 : 4 * (∫ ω, covQuadForm S (v ω) ∂P) < ∫ ω, covQuadForm S (u ω) ∂P) :
    0 < (∫ ω, covQuadForm S (u ω - v ω) ∂P) - ∫ ω, covQuadForm S (v ω) ∂P := by
  rw [integral_covQuadForm_sub_sub_eq P (posSemidef_isSymm_real hS) v u hvv huu hvu]
  exact sub_two_mul_pos_of_sq_le
    (integral_nonneg fun ω ↦ covQuadForm_nonneg_of_posSemidef hS (v ω))
    (integral_inner_cov_sq_le P hS v u hvv huu hvu) h4

/-- Non-strict expected quadratic dominance: `4 E[v' S v] ≤ E[u' S u]` implies
`0 ≤ E[(u - v)' S (u - v)] - E[v' S v]`. -/
theorem integral_covQuadForm_sub_nonneg_of_four_mul_le {Ω κ : Type*} [Fintype κ]
    [MeasurableSpace Ω] (P : Measure Ω) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (v u : Ω → κ → ℝ)
    (hvv : Integrable (fun ω ↦ covQuadForm S (v ω)) P)
    (huu : Integrable (fun ω ↦ covQuadForm S (u ω)) P)
    (hvu : Integrable (fun ω ↦ v ω ⬝ᵥ S.mulVec (u ω)) P)
    (h4 : 4 * (∫ ω, covQuadForm S (v ω) ∂P) ≤ ∫ ω, covQuadForm S (u ω) ∂P) :
    0 ≤ (∫ ω, covQuadForm S (u ω - v ω) ∂P) - ∫ ω, covQuadForm S (v ω) ∂P := by
  rw [integral_covQuadForm_sub_sub_eq P (posSemidef_isSymm_real hS) v u hvv huu hvu]
  exact sub_two_mul_nonneg_of_sq_le
    (integral_nonneg fun ω ↦ covQuadForm_nonneg_of_posSemidef hS (v ω))
    (integral_inner_cov_sq_le P hS v u hvv huu hvu) h4

/-! ### Population PLS Krylov subspace -/

/-- The `m`-step Krylov subspace `span {(S ^ j).mulVec σ | j < m}` generated by `(S, σ)`. -/
@[expose] def plsKrylovSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (σ : κ → ℝ) (m : ℕ) : Submodule ℝ (κ → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin m ↦ (S ^ j.val).mulVec σ)

@[simp]
lemma plsKrylovSubspace_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (σ : κ → ℝ) :
    plsKrylovSubspace S σ 0 = ⊥ := by
  simp [plsKrylovSubspace]

/-- The `m`-step Krylov subspace has dimension at most `m`. -/
theorem plsKrylovSubspace_finrank_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (σ : κ → ℝ) (m : ℕ) :
    Module.finrank ℝ (plsKrylovSubspace S σ m) ≤ m := by
  rw [plsKrylovSubspace]
  calc
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin m ↦ (S ^ j.val).mulVec σ))
        ≤ Fintype.card (Fin m) := finrank_range_le_card _
    _ = m := Fintype.card_fin m

end PaperLib.ProbabilityTheory
