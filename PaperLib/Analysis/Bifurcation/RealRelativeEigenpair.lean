/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Real Simple Relative Eigenpair Curves and Second-Order Formulas

Real-Banach perturbation theory for simple relative eigenpairs of $C^n$ ($1 \le n$) operator
families $T : \mathbb{R} \to \mathcal{L}_{\mathbb{R}}(U, V)$ relative to a fixed bounded
$\mathbb{R}$-linear operator $\iota : U \to V$, together with first- and second-order transversality
identities, dual annihilator eigenvalue derivative formulas, and concrete $\mathbb{R}^2$ witnesses:

1. **Simple relative eigenpairs over $\mathbb{R}$**: `IsSimpleRelativeEigenpairReal` with
   definitional API (`isSimpleRelativeEigenpairReal_def`, `isSimpleRelativeEigenpairReal_iff`,
   `IsSimpleRelativeEigenpairReal.of_injective`, `isSimpleRelativeEigenpairReal_iff_not_mem_range`),
   Hahn–Banach normalizing functional existence (`exists_realDual_apply_eq_one`), and unique
   codomain annihilator existence (`existsUnique_dual_of_isSimpleRelativeEigenpairReal`).
2. **$C^n$ eigenpair curve persistence**: `exists_contDiffOn_simple_relative_eigenpair_curve_real`
   via the real Banach implicit function theorem.
3. **First- and second-order transversality & eigenvalue derivatives**:
   `transversality_eq_of_eigenpair_curve_real`,
   `deriv_eigenvalue_eq_of_isSimpleRelativeEigenpairReal`,
   `deriv_eigenvalue_eq_of_dual_real`,
   `eigenpair_curve_first_deriv_eq_of_deriv_zero_real`,
   `second_transversality_eq_of_eigenpair_curve_real`,
   `iteratedDeriv_two_eigenvalue_eq_of_dual_real`,
   `iteratedDeriv_two_eigenvalue_eq_of_deriv_zero_real`, and
   `iteratedDeriv_two_eigenvalue_eq_of_isSimpleRelativeEigenpairReal`.
4. **Concrete $\mathbb{R}^2$ witnesses**: `projSecondReal`,
   `isSimpleRelativeEigenpairReal_projSecondReal`, `nilpotentJordanReal`,
   `not_isSimpleRelativeEigenpairReal_nilpotentJordanReal`,
   `not_isSimpleRelativeEigenpairReal_zero`, `sharpness_zero_iota_real_counterexample`, and the
   second-order curvature family `quadPerturbReal` ($T(\varepsilon)(x_1, x_2) = (2\varepsilon^2 x_1
   + \varepsilon x_2,\, x_2 + \varepsilon x_1)$) exhibiting $\mu'(0) = 0$ and $\mu''(0) = 2 \neq 0$.

## Main declarations

- `Bifurcation.IsSimpleRelativeEigenpairReal`, `Bifurcation.isSimpleRelativeEigenpairReal_def`,
  `Bifurcation.isSimpleRelativeEigenpairReal_iff`,
  `Bifurcation.IsSimpleRelativeEigenpairReal.of_injective`,
  `Bifurcation.isSimpleRelativeEigenpairReal_iff_not_mem_range`,
  `Bifurcation.exists_realDual_apply_eq_one`,
  `Bifurcation.existsUnique_dual_of_isSimpleRelativeEigenpairReal`.
- `Bifurcation.exists_contDiffOn_simple_relative_eigenpair_curve_real`.
- `Bifurcation.transversality_eq_of_eigenpair_curve_real`,
  `Bifurcation.deriv_eigenvalue_eq_of_isSimpleRelativeEigenpairReal`,
  `Bifurcation.deriv_eigenvalue_eq_of_dual_real`,
  `Bifurcation.eigenpair_curve_first_deriv_eq_of_deriv_zero_real`,
  `Bifurcation.second_transversality_eq_of_eigenpair_curve_real`,
  `Bifurcation.iteratedDeriv_two_eigenvalue_eq_of_dual_real`,
  `Bifurcation.iteratedDeriv_two_eigenvalue_eq_of_deriv_zero_real`,
  `Bifurcation.iteratedDeriv_two_eigenvalue_eq_of_isSimpleRelativeEigenpairReal`.
- `Bifurcation.projSecondReal`, `Bifurcation.isSimpleRelativeEigenpairReal_projSecondReal`,
  `Bifurcation.nilpotentJordanReal`,
  `Bifurcation.not_isSimpleRelativeEigenpairReal_nilpotentJordanReal`,
  `Bifurcation.not_isSimpleRelativeEigenpairReal_zero`,
  `Bifurcation.sharpness_zero_iota_real_counterexample`,
  `Bifurcation.quadPerturbReal`, `Bifurcation.iteratedDeriv_two_eigenvalue_quadPerturbReal`,
  `Bifurcation.exists_contDiffOn_quadPerturbReal_curvature`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. Real Simple Relative Eigenpairs and Dual Functionals -/

section RealRelativeEigenpairDef
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A pair $(\mu_0, \psi_0) \in \mathbb{R} \times U$ is a **simple relative eigenpair** of
$T_0 : U \to V$ with respect to $\iota : U \to V$ if $\psi_0 \neq 0$, $\iota \psi_0 \neq 0$,
$T_0 \psi_0 = \mu_0 \iota \psi_0$, $\ker(\mu_0 \iota - T_0) = \mathbb{R} \psi_0$, and
$V = \mathrm{ran}(\mu_0 \iota - T_0) \oplus \mathbb{R}(\iota \psi_0)$.

Note that $\iota \psi_0 \neq 0$ is sharp: without it, a surjective operator with 1-dimensional
kernel (such as $U = \mathbb{R}^2, V = \mathbb{R}, \iota = 0, T_0(x_1, x_2) = x_2$) satisfies
`IsCompl range (span {0})`, yet $\mu'(0)$ is not uniquely determined. -/
def IsSimpleRelativeEigenpairReal (ι T₀ : U →L[ℝ] V) (μ₀ : ℝ) (ψ₀ : U) : Prop :=
  ψ₀ ≠ 0 ∧ ι ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
    LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℝ {ψ₀} ∧
    IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℝ {ι ψ₀})

/-- Definitional unfolding of `Bifurcation.IsSimpleRelativeEigenpairReal`. -/
theorem isSimpleRelativeEigenpairReal_def (ι T₀ : U →L[ℝ] V) (μ₀ : ℝ) (ψ₀ : U) :
    IsSimpleRelativeEigenpairReal ι T₀ μ₀ ψ₀ =
      (ψ₀ ≠ 0 ∧ ι ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
        LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℝ {ψ₀} ∧
        IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℝ {ι ψ₀})) := by rfl

/-- Characterization of `Bifurcation.IsSimpleRelativeEigenpairReal` as an equivalence. -/
theorem isSimpleRelativeEigenpairReal_iff (ι T₀ : U →L[ℝ] V) (μ₀ : ℝ) (ψ₀ : U) :
    IsSimpleRelativeEigenpairReal ι T₀ μ₀ ψ₀ ↔
      ψ₀ ≠ 0 ∧ ι ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
        LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℝ {ψ₀} ∧
        IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℝ {ι ψ₀}) := by rfl

/-- Constructor for `IsSimpleRelativeEigenpairReal` when $\iota$ is injective. -/
theorem IsSimpleRelativeEigenpairReal.of_injective {ι T₀ : U →L[ℝ] V} {μ₀ : ℝ} {ψ₀ : U}
    (hι : Function.Injective ι) (hψ₀ : ψ₀ ≠ 0) (heig : T₀ ψ₀ = μ₀ • ι ψ₀)
    (hker : LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℝ {ψ₀})
    (hcompl : IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℝ {ι ψ₀})) :
    IsSimpleRelativeEigenpairReal ι T₀ μ₀ ψ₀ :=
  ⟨hψ₀, fun h ↦ hψ₀ (hι (by simpa using h)), heig, hker, hcompl⟩

/-- Equivalent characterization using $\iota \psi_0 \notin \mathrm{ran}(\mu_0 \iota - T_0)$ and
$\mathrm{ran}(\mu_0 \iota - T_0) \sqcup \mathbb{R} (\iota \psi_0) = \top$. -/
theorem isSimpleRelativeEigenpairReal_iff_not_mem_range (ι T₀ : U →L[ℝ] V) (μ₀ : ℝ) (ψ₀ : U) :
    IsSimpleRelativeEigenpairReal ι T₀ μ₀ ψ₀ ↔
      ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
        LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℝ {ψ₀} ∧
        ι ψ₀ ∉ LinearMap.range (μ₀ • ι - T₀).toLinearMap ∧
        LinearMap.range (μ₀ • ι - T₀).toLinearMap ⊔ Submodule.span ℝ {ι ψ₀} = ⊤ := by
  constructor
  · rintro ⟨hψ, hιψ, heig, hker, hcompl⟩
    refine ⟨hψ, heig, hker, fun hmem ↦ hιψ ?_, hcompl.codisjoint.eq_top⟩
    exact (Submodule.mem_bot ℝ).mp
      (hcompl.disjoint.le_bot ⟨hmem, Submodule.subset_span (mem_singleton _)⟩)
  · rintro ⟨hψ, heig, hker, hnot, htop⟩
    refine ⟨hψ, fun h ↦ hnot (by rw [h]; exact Submodule.zero_mem _), heig, hker,
      ⟨?_, codisjoint_iff.mpr htop⟩⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hv_ran, hv_span⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      exact hnot (by simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hv_ran)

/-- Hahn–Banach existence of a continuous $\mathbb{R}$-linear functional $l \in U^*$ with
$l(\psi_0) = 1$ for any nonzero $\psi_0 \neq 0$. -/
theorem exists_realDual_apply_eq_one {ψ₀ : U} (hψ₀ : ψ₀ ≠ 0) :
    ∃ l : U →L[ℝ] ℝ, l ψ₀ = 1 := by
  have hnorm : ‖ψ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hψ₀
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ ψ₀ hnorm
  refine ⟨‖ψ₀‖⁻¹ • g, ?_⟩
  simp only [smul_apply, hg, smul_eq_mul]
  exact inv_mul_cancel₀ hnorm

/-- On real Banach spaces, any simple relative eigenpair $(\mu_0, \psi_0)$ admits a unique
continuous linear functional $\xi \in V^*$ annihilating $\mathrm{ran}(\mu_0 \iota - T_0)$ with
$\xi(\iota \psi_0) = 1$. -/
theorem existsUnique_dual_of_isSimpleRelativeEigenpairReal [CompleteSpace U] [CompleteSpace V]
    {ι T₀ : U →L[ℝ] V} {μ₀ : ℝ} {ψ₀ : U}
    (hsimp : IsSimpleRelativeEigenpairReal ι T₀ μ₀ ψ₀) :
    ∃! ξ : V →L[ℝ] ℝ, (∀ u : U, ξ ((μ₀ • ι - T₀) u) = 0) ∧ ξ (ι ψ₀) = 1 := by
  obtain ⟨-, hιψ₀, -, -, hcompl⟩ := hsimp
  let A : U →L[ℝ] V := μ₀ • ι - T₀
  let Φ : (U × ℝ) →L[ℝ] V := A.coprod (ContinuousLinearMap.toSpanSingleton ℝ (ι ψ₀))
  have hΦ_apply (p : U × ℝ) : Φ p = A p.1 + p.2 • ι ψ₀ := rfl
  have hsurj : Function.Surjective Φ := by
    change Function.Surjective Φ.toLinearMap
    rw [← LinearMap.range_eq_top]
    have hran_Φ : LinearMap.range Φ.toLinearMap =
        LinearMap.range A.toLinearMap ⊔
          LinearMap.range (ContinuousLinearMap.toSpanSingleton ℝ (ι ψ₀)).toLinearMap :=
      LinearMap.range_coprod _ _
    have hspan : LinearMap.range (ContinuousLinearMap.toSpanSingleton ℝ (ι ψ₀)).toLinearMap =
        Submodule.span ℝ {ι ψ₀} := by
      ext v
      simp [Submodule.mem_span_singleton]
    rw [hran_Φ, hspan]
    exact hcompl.codisjoint.eq_top
  let eQ : ((U × ℝ) ⧸ LinearMap.ker Φ.toLinearMap) ≃ₗ[ℝ] V :=
    Φ.toLinearMap.quotKerEquivOfSurjective hsurj
  have hker_le : LinearMap.ker Φ.toLinearMap ≤
      LinearMap.ker (ContinuousLinearMap.snd ℝ U ℝ).toLinearMap := by
    rintro ⟨u, c⟩ hmem
    have hΦ0 : A u + c • ι ψ₀ = 0 := hmem
    have hmem_ran : c • ι ψ₀ ∈ LinearMap.range A.toLinearMap :=
      ⟨-u, by change A (-u) = c • ι ψ₀; rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hΦ0).symm⟩
    have h0 : c • ι ψ₀ = 0 := (Submodule.mem_bot ℝ).mp
      (hcompl.disjoint.le_bot ⟨hmem_ran, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩)
    exact (smul_eq_zero.mp h0).resolve_right hιψ₀
  let ξ_lin : V →ₗ[ℝ] ℝ :=
    ((LinearMap.ker Φ.toLinearMap).liftQ
      (ContinuousLinearMap.snd ℝ U ℝ).toLinearMap hker_le).comp eQ.symm.toLinearMap
  have hξ_comp : ⇑ξ_lin ∘ ⇑Φ = ⇑(ContinuousLinearMap.snd ℝ U ℝ) := by
    ext p
    have heq : eQ (Submodule.Quotient.mk p) = Φ p :=
      LinearMap.quotKerEquivOfSurjective_apply_mk Φ.toLinearMap hsurj p
    change ((LinearMap.ker Φ.toLinearMap).liftQ
      (ContinuousLinearMap.snd ℝ U ℝ).toLinearMap hker_le) (eQ.symm (Φ p)) = p.2
    rw [← heq, eQ.symm_apply_apply]
    rfl
  have hξ_cont : Continuous ξ_lin :=
    (Φ.isQuotientMap hsurj).continuous_iff.mpr (by rw [hξ_comp]; exact continuous_snd)
  let ξ : V →L[ℝ] ℝ := ⟨ξ_lin, hξ_cont⟩
  refine ⟨ξ, ⟨fun u ↦ ?_, ?_⟩, fun ξ' ⟨hξ'_ran, hξ'_ι⟩ ↦ ?_⟩
  · have h0 := congrFun hξ_comp (u, 0)
    simpa [ξ, A, hΦ_apply] using h0
  · have h1 := congrFun hξ_comp (0, 1)
    simpa [ξ, A, hΦ_apply] using h1
  · ext v
    obtain ⟨⟨u, c⟩, rfl⟩ := hsurj v
    have h1 : ξ' (Φ (u, c)) = c := by
      rw [hΦ_apply, map_add, map_smul, hξ'_ran u, hξ'_ι, zero_add, smul_eq_mul, mul_one]
    have h2 : ξ (Φ (u, c)) = c := congrFun hξ_comp (u, c)
    exact h1.trans h2.symm

end RealRelativeEigenpairDef

/-! ### 2. Perturbed Real Simple Relative Eigenpair Curves and Derivative Formulas -/

section RealEigenpairCurve
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma isBoundedBilinearMap_evalReal :
    IsBoundedBilinearMap ℝ (fun p : (U →L[ℝ] V) × U ↦ p.1 p.2) where
  add_left A B u := by simp
  smul_left r A u := by simp
  add_right A u v := map_add A u v
  smul_right r A u := map_smul A r u
  bound := ⟨1, one_pos, fun A u ↦ by simpa using A.le_opNorm u⟩

private lemma isBoundedBilinearMap_smulReal :
    IsBoundedBilinearMap ℝ (fun p : ℝ × V ↦ p.1 • p.2) where
  add_left c d v := add_smul c d v
  smul_left r c v := by rw [smul_assoc]
  add_right c v w := smul_add c v w
  smul_right r c v := (smul_comm r c v).symm
  bound := ⟨1, one_pos, fun c v ↦ by rw [one_mul, norm_smul]⟩

private lemma bijective_eigenpair_linearization_real {ι T₀ : U →L[ℝ] V} {μ₀ : ℝ} {ψ₀ : U}
    (hsimp : IsSimpleRelativeEigenpairReal ι T₀ μ₀ ψ₀) {l : U →L[ℝ] ℝ} (hl : l ψ₀ = 1) :
    Function.Bijective (fun p : ℝ × U ↦ (l p.2, p.1 • ι ψ₀ + (μ₀ • ι - T₀) p.2)) := by
  obtain ⟨-, hιψ₀, heig, hker, hcompl⟩ := hsimp
  constructor
  · rintro ⟨dμ₁, dψ₁⟩ ⟨dμ₂, dψ₂⟩ heq
    have h1 : l dψ₁ = l dψ₂ := congrArg Prod.fst heq
    have hl_eq : l (dψ₁ - dψ₂) = 0 := by rw [map_sub, h1, sub_self]
    have h2 : dμ₁ • ι ψ₀ + (μ₀ • ι - T₀) dψ₁ = dμ₂ • ι ψ₀ + (μ₀ • ι - T₀) dψ₂ :=
      congrArg Prod.snd heq
    have hv_eq : (dμ₁ - dμ₂) • ι ψ₀ + (μ₀ • ι - T₀) (dψ₁ - dψ₂) = 0 := calc
      (dμ₁ - dμ₂) • ι ψ₀ + (μ₀ • ι - T₀) (dψ₁ - dψ₂)
          = (dμ₁ • ι ψ₀ + (μ₀ • ι - T₀) dψ₁) - (dμ₂ • ι ψ₀ + (μ₀ • ι - T₀) dψ₂) := by
            rw [sub_smul, map_sub]; abel
      _ = 0 := sub_eq_zero.mpr h2
    have hmem_ran : (dμ₁ - dμ₂) • ι ψ₀ ∈ LinearMap.range (μ₀ • ι - T₀).toLinearMap :=
      ⟨-(dψ₁ - dψ₂), by
        change (μ₀ • ι - T₀) (-(dψ₁ - dψ₂)) = (dμ₁ - dμ₂) • ι ψ₀
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_right hv_eq).symm |> fun h ↦ by rw [← h, neg_neg]⟩
    have hμ_zero : (dμ₁ - dμ₂) • ι ψ₀ = 0 := (Submodule.mem_bot ℝ).mp
      (hcompl.disjoint.le_bot
        ⟨hmem_ran, Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))⟩)
    have hdμ : dμ₁ = dμ₂ := sub_eq_zero.mp ((smul_eq_zero.mp hμ_zero).resolve_right hιψ₀)
    have hdψ_ker : dψ₁ - dψ₂ ∈ LinearMap.ker (μ₀ • ι - T₀).toLinearMap := by
      rw [LinearMap.mem_ker]; change (μ₀ • ι - T₀) (dψ₁ - dψ₂) = 0; simpa [hdμ] using hv_eq
    rw [hker] at hdψ_ker
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdψ_ker
    have hc0 : c = 0 := by
      have := congrArg l hc; simpa [map_smul, hl, hl_eq] using this
    exact Prod.ext hdμ (sub_eq_zero.mp (by rw [← hc, hc0, zero_smul]))
  · rintro ⟨a, v⟩
    have hv_top : v ∈ LinearMap.range (μ₀ • ι - T₀).toLinearMap ⊔ Submodule.span ℝ {ι ψ₀} := by
      rw [hcompl.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨v₁, ⟨u₁, rfl⟩, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv_top
    obtain ⟨dμ, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    refine ⟨(dμ, u₁ + (a - l u₁) • ψ₀), Prod.ext (by simp [map_add, map_smul, hl]) ?_⟩
    have hAψ : (μ₀ • ι - T₀) ψ₀ = 0 := by simp [heig]
    change dμ • ι ψ₀ + (μ₀ • ι - T₀) (u₁ + (a - l u₁) • ψ₀) = (μ₀ • ι - T₀) u₁ + dμ • ι ψ₀
    rw [map_add, map_smul, hAψ, smul_zero, add_zero, add_comm]

/-- **Perturbed real simple relative eigenpair curves.**
Let $U, V$ be real Banach spaces, $\iota : U \to V$ bounded $\mathbb{R}$-linear, and
$T : \mathbb{R} \to \mathcal{L}_{\mathbb{R}}(U, V)$ be $C^n$ ($1 \le n$) on an open neighborhood
$K \subseteq \mathbb{R}$ of $0$. Given a simple relative eigenpair $(\mu_0, \psi_0)$ of $T(0)$
with respect to $\iota$ and $l \in U^*$ with $l(\psi_0) = 1$, there exist $r > 0$ with
$(-r, r) \subseteq K$ and $C^n$ curves $\mu : \mathbb{R} \to \mathbb{R}$, $\psi : \mathbb{R} \to U$
through $(\mu_0, \psi_0)$ at $0$ satisfying $l(\psi(\lambda)) = 1$ and
$T(\lambda)\psi(\lambda) = \mu(\lambda)\,\iota(\psi(\lambda))$ on $(-r, r)$. -/
theorem exists_contDiffOn_simple_relative_eigenpair_curve_real
    [CompleteSpace U] [CompleteSpace V]
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {K : Set ℝ} {n : ℕ∞}
    (hK : IsOpen K) (h0K : (0 : ℝ) ∈ K) (hn : 1 ≤ n) (hT : ContDiffOn ℝ n T K)
    {μ₀ : ℝ} {ψ₀ : U} (hsimp : IsSimpleRelativeEigenpairReal ι (T 0) μ₀ ψ₀)
    {l : U →L[ℝ] ℝ} (hl : l ψ₀ = 1) :
    ∃ (r : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → U),
      0 < r ∧ Ioo (-r) r ⊆ K ∧
      ContDiffOn ℝ n μ (Ioo (-r) r) ∧ ContDiffOn ℝ n ψ (Ioo (-r) r) ∧
      μ 0 = μ₀ ∧ ψ 0 = ψ₀ ∧
      (∀ lam ∈ Ioo (-r) r, l (ψ lam) = 1) ∧
      (∀ lam ∈ Ioo (-r) r, T lam (ψ lam) = μ lam • ι (ψ lam)) := by
  set F : ℝ × (ℝ × U) → ℝ × V := fun q ↦ (l q.2.2 - 1, q.2.1 • ι q.2.2 - T q.1 q.2.2)
  set Ω : Set (ℝ × (ℝ × U)) := K ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := hK.prod isOpen_univ
  have h0Ω : ((0 : ℝ), (μ₀, ψ₀)) ∈ Ω := ⟨h0K, mem_univ _⟩
  have hF0 : F (0, (μ₀, ψ₀)) = 0 :=
    Prod.ext (by change l ψ₀ - 1 = 0; rw [hl, sub_self])
      (by change μ₀ • ι ψ₀ - T 0 ψ₀ = 0; rw [hsimp.2.2.1, sub_self])
  have hF_cd : ContDiffOn ℝ (n : ℕ∞ω) F Ω := by
    have h1 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : ℝ × (ℝ × U) ↦ l q.2.2 - 1) Ω :=
      ((l.contDiff.comp (contDiff_snd.comp contDiff_snd)).sub contDiff_const).contDiffOn
    have h2 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : ℝ × (ℝ × U) ↦ q.2.1 • ι q.2.2) Ω :=
      ((isBoundedBilinearMap_smulReal.contDiff.of_le le_top).comp
        ((contDiff_fst.comp contDiff_snd).prodMk
          (ι.contDiff.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
    have h3 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : ℝ × (ℝ × U) ↦ T q.1 q.2.2) Ω :=
      ((isBoundedBilinearMap_evalReal (U := U) (V := V)).contDiff.of_le le_top).comp_contDiffOn
        (((by exact_mod_cast hT : ContDiffOn ℝ (n : ℕ∞ω) T K).comp contDiff_fst.contDiffOn
          fun q (hq : q ∈ Ω) ↦ hq.1).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
    exact h1.prodMk (h2.sub h3)
  have hn_ne : (n : ℕ∞ω) ≠ 0 := by
    intro h; have hn0 : n = 0 := by exact_mod_cast h
    rw [hn0] at hn; exact absurd hn (by decide)
  set L₁ : (ℝ × U) →L[ℝ] V :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ι ψ₀)).comp (.fst ℝ ℝ U)
  set L : (ℝ × U) →L[ℝ] ℝ × V :=
    (l.comp (.snd ℝ ℝ U)).prod (L₁ + (μ₀ • ι - T 0).comp (.snd ℝ ℝ U))
  have hL_apply : ∀ p : ℝ × U, L p = (l p.2, p.1 • ι ψ₀ + (μ₀ • ι - T 0) p.2) := fun ⟨_, _⟩ ↦
    Prod.ext rfl (by simp [L, L₁])
  have hslice_deriv : HasFDerivAt (fun p : ℝ × U ↦ F (0, p)) L (μ₀, ψ₀) := by
    have h1 : HasFDerivAt (fun p : ℝ × U ↦ l p.2 - 1) (l.comp (.snd ℝ ℝ U)) (μ₀, ψ₀) :=
      (l.comp (.snd ℝ ℝ U)).hasFDerivAt.sub_const 1
    have h2 : HasFDerivAt (fun p : ℝ × U ↦ p.1 • ι p.2)
        (L₁ + (μ₀ • ι).comp (.snd ℝ ℝ U)) (μ₀, ψ₀) := by
      have hsmul := (isBoundedBilinearMap_smulReal (V := V)).hasFDerivAt (μ₀, ι ψ₀)
      have hpair : HasFDerivAt (fun p : ℝ × U ↦ (p.1, ι p.2))
          ((ContinuousLinearMap.fst ℝ ℝ U).prod (ι.comp (.snd ℝ ℝ U))) (μ₀, ψ₀) :=
        (ContinuousLinearMap.fst ℝ ℝ U).hasFDerivAt.prodMk (ι.comp (.snd ℝ ℝ U)).hasFDerivAt
      have heq : (isBoundedBilinearMap_smulReal (V := V)).deriv (μ₀, ι ψ₀) ∘L
          (ContinuousLinearMap.fst ℝ ℝ U).prod (ι.comp (.snd ℝ ℝ U)) =
          L₁ + (μ₀ • ι).comp (.snd ℝ ℝ U) :=
        ContinuousLinearMap.ext fun ⟨dμ, dψ⟩ ↦ by simp [L₁, add_comm]
      exact (hsmul.comp (μ₀, ψ₀) hpair).congr_fderiv heq
    have h3 : HasFDerivAt (fun p : ℝ × U ↦ T 0 p.2)
        ((T 0).comp (.snd ℝ ℝ U)) (μ₀, ψ₀) :=
      ((T 0).comp (.snd ℝ ℝ U)).hasFDerivAt
    have heqL : (l.comp (.snd ℝ ℝ U)).prod
        (L₁ + (μ₀ • ι).comp (.snd ℝ ℝ U) - (T 0).comp (.snd ℝ ℝ U)) = L :=
      ContinuousLinearMap.ext fun ⟨dμ, dψ⟩ ↦ Prod.ext (by simp [L]) (by
        simp [L, L₁, sub_eq_add_neg, add_assoc])
    exact (h1.prodMk (h2.fun_sub h3)).congr_fderiv heqL
  have hD₂F_eq : (fderiv ℝ F (0, (μ₀, ψ₀))).comp (.inr ℝ ℝ (ℝ × U)) = L :=
    (((hF_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)).differentiableAt hn_ne).hasFDerivAt.comp
      (μ₀, ψ₀) (hasFDerivAt_prodMk_right (0 : ℝ) (μ₀, ψ₀))).unique hslice_deriv
  have hL_bij : Function.Bijective L := by
    rw [show ⇑L = fun p : ℝ × U ↦ (l p.2, p.1 • ι ψ₀ + (μ₀ • ι - T 0) p.2) from funext hL_apply]
    exact bijective_eigenpair_linearization_real hsimp hl
  let eL : (ℝ × U) ≃L[ℝ] ℝ × V := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL_bij.1) (LinearMap.range_eq_top.mpr hL_bij.2)
  have hi : (fderiv ℝ F (0, (μ₀, ψ₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × U)).IsInvertible :=
    ⟨eL, (ContinuousLinearEquiv.coe_ofBijective L _ _).trans hD₂F_eq.symm⟩
  obtain ⟨U₁, hU₁_open, h0U₁, hφ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hF_cd hΩ_open h0Ω hn_ne hi
  set φ : ℝ → ℝ × U := (hF_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)).implicitFunction hn_ne hi
  have hφ0 : φ 0 = (μ₀, ψ₀) := ContDiffAt.implicitFunction_apply_self _ hn_ne hi
  have hφ_sol : ∀ᶠ lam in 𝓝 (0 : ℝ), F (lam, φ lam) = 0 := by
    simpa [hF0] using ContDiffAt.eventually_apply_implicitFunction _ hn_ne hi
  have h0U₁' : (0 : ℝ) ∈ U₁ := h0U₁
  have hnhds : ∀ᶠ lam in 𝓝 (0 : ℝ), lam ∈ K ∧ lam ∈ U₁ ∧ F (lam, φ lam) = 0 := by
    filter_upwards [hK.mem_nhds h0K, hU₁_open.mem_nhds h0U₁', hφ_sol] with lam h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hIoo_sub : ∀ lam ∈ Ioo (-r) r, lam ∈ Metric.ball (0 : ℝ) r := fun lam hlam ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hlam
  have hφ_cd_r : ContDiffOn ℝ n φ (Ioo (-r) r) := by
    have h1 : ContDiffOn ℝ (n : ℕ∞ω) φ (Ioo (-r) r) :=
      hφ_cd.mono fun lam hlam ↦ (hr_sub (hIoo_sub lam hlam)).2.1
    exact_mod_cast h1
  refine ⟨r, fun lam ↦ (φ lam).1, fun lam ↦ (φ lam).2, hr_pos,
    fun lam hlam ↦ (hr_sub (hIoo_sub lam hlam)).1, hφ_cd_r.fst, hφ_cd_r.snd,
    congrArg Prod.fst hφ0, congrArg Prod.snd hφ0,
    fun lam hlam ↦ sub_eq_zero.mp (congrArg Prod.fst (hr_sub (hIoo_sub lam hlam)).2.2),
    fun lam hlam ↦ (sub_eq_zero.mp (congrArg Prod.snd (hr_sub (hIoo_sub lam hlam)).2.2)).symm⟩

/-- **First-order transversality identity** for any differentiable real relative eigenpair curve
$(\mu(\lambda), \psi(\lambda))$ through $(\mu_0, \psi_0)$ at $\lambda = 0$:
$\mu'(0)\,\iota(\psi_0) + (\mu_0 \iota - T(0))\,\psi'(0) = T'(0)\,\psi_0$. -/
theorem transversality_eq_of_eigenpair_curve_real
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ : ℝ → ℝ} {ψ : ℝ → U} {μ₀ : ℝ} {ψ₀ : U}
    (hT : DifferentiableAt ℝ T 0) (hμ : DifferentiableAt ℝ μ 0) (hψ : DifferentiableAt ℝ ψ 0)
    (hμ0 : μ 0 = μ₀) (hψ0 : ψ 0 = ψ₀)
    (heq : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ lam) = μ lam • ι (ψ lam)) :
    deriv μ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ 0) = deriv T 0 ψ₀ := by
  have hLHS : HasDerivAt (fun lam : ℝ ↦ T lam (ψ lam)) (deriv T 0 ψ₀ + T 0 (deriv ψ 0)) 0 := by
    simpa [Function.comp_def, hψ0, add_comm] using
      ((isBoundedBilinearMap_evalReal (U := U) (V := V)).hasFDerivAt (T 0, ψ 0)).comp_hasDerivAt 0
        (hT.hasDerivAt.prodMk hψ.hasDerivAt)
  have hRHS : HasDerivAt (fun lam : ℝ ↦ μ lam • ι (ψ lam))
      (deriv μ 0 • ι ψ₀ + μ₀ • ι (deriv ψ 0)) 0 := by
    have hιψ : HasDerivAt (fun lam : ℝ ↦ ι (ψ lam)) (ι (deriv ψ 0)) 0 := by
      simpa [Function.comp_def] using ι.hasFDerivAt.comp_hasDerivAt 0 hψ.hasDerivAt
    simpa [Function.comp_def, hμ0, hψ0, add_comm] using
      ((isBoundedBilinearMap_smulReal (V := V)).hasFDerivAt (μ 0, ι (ψ 0))).comp_hasDerivAt 0
        (hμ.hasDerivAt.prodMk hιψ)
  have hd_eq : deriv T 0 ψ₀ + T 0 (deriv ψ 0) = deriv μ 0 • ι ψ₀ + μ₀ • ι (deriv ψ 0) :=
    hLHS.unique (hRHS.congr_of_eventuallyEq heq)
  rw [← sub_eq_zero]
  calc deriv μ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ 0) - deriv T 0 ψ₀
      = (deriv μ 0 • ι ψ₀ + μ₀ • ι (deriv ψ 0)) - (deriv T 0 ψ₀ + T 0 (deriv ψ 0)) := by
        simp; abel
    _ = 0 := sub_eq_zero.mpr hd_eq.symm

/-- **Curve-invariance of $\mu'(0)$**: at a simple relative eigenpair $(\mu_0, \psi_0)$, any two
differentiable eigenpair curves $(\mu_1, \psi_1)$ and $(\mu_2, \psi_2)$ through $(\mu_0, \psi_0)$
at $\lambda = 0$ satisfy $\mu_1'(0) = \mu_2'(0)$. -/
theorem deriv_eigenvalue_eq_of_isSimpleRelativeEigenpairReal
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ₀ : ℝ} {ψ₀ : U}
    (hT : DifferentiableAt ℝ T 0) (hsimp : IsSimpleRelativeEigenpairReal ι (T 0) μ₀ ψ₀)
    {μ₁ μ₂ : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → U}
    (hμ₁ : DifferentiableAt ℝ μ₁ 0) (hψ₁ : DifferentiableAt ℝ ψ₁ 0)
    (hμ₁0 : μ₁ 0 = μ₀) (hψ₁0 : ψ₁ 0 = ψ₀)
    (heq₁ : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ₁ lam) = μ₁ lam • ι (ψ₁ lam))
    (hμ₂ : DifferentiableAt ℝ μ₂ 0) (hψ₂ : DifferentiableAt ℝ ψ₂ 0)
    (hμ₂0 : μ₂ 0 = μ₀) (hψ₂0 : ψ₂ 0 = ψ₀)
    (heq₂ : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ₂ lam) = μ₂ lam • ι (ψ₂ lam)) :
    deriv μ₁ 0 = deriv μ₂ 0 := by
  have ht₁ := transversality_eq_of_eigenpair_curve_real hT hμ₁ hψ₁ hμ₁0 hψ₁0 heq₁
  have ht₂ := transversality_eq_of_eigenpair_curve_real hT hμ₂ hψ₂ hμ₂0 hψ₂0 heq₂
  have hdiff : (deriv μ₁ 0 - deriv μ₂ 0) • ι ψ₀ = (μ₀ • ι - T 0) (deriv ψ₂ 0 - deriv ψ₁ 0) := by
    rw [← sub_eq_zero]
    calc (deriv μ₁ 0 - deriv μ₂ 0) • ι ψ₀ - (μ₀ • ι - T 0) (deriv ψ₂ 0 - deriv ψ₁ 0)
        = (deriv μ₁ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ₁ 0)) -
            (deriv μ₂ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ₂ 0)) := by
          rw [sub_smul, map_sub]; abel
      _ = 0 := sub_eq_zero.mpr (ht₁.trans ht₂.symm)
  have hzero : (deriv μ₁ 0 - deriv μ₂ 0) • ι ψ₀ = 0 := (Submodule.mem_bot ℝ).mp
    (hsimp.2.2.2.2.disjoint.le_bot
      ⟨⟨deriv ψ₂ 0 - deriv ψ₁ 0, hdiff.symm⟩,
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))⟩)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hsimp.2.1)

/-- **Dual first-order eigenvalue derivative formula**: if $\xi \in V^*$ vanishes on
$\mathrm{ran}(\mu_0 \iota - T(0))$ and $\xi(\iota \psi_0) = 1$, then along any differentiable
eigenpair curve $(\mu, \psi)$ through $(\mu_0, \psi_0)$ at $0$, $\mu'(0) = \xi(T'(0)\psi_0)$. -/
theorem deriv_eigenvalue_eq_of_dual_real
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ : ℝ → ℝ} {ψ : ℝ → U} {μ₀ : ℝ} {ψ₀ : U}
    (hT : DifferentiableAt ℝ T 0) (hμ : DifferentiableAt ℝ μ 0) (hψ : DifferentiableAt ℝ ψ 0)
    (hμ0 : μ 0 = μ₀) (hψ0 : ψ 0 = ψ₀)
    (heq : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ lam) = μ lam • ι (ψ lam))
    {ξ : V →L[ℝ] ℝ} (hξ_ran : ∀ u : U, ξ ((μ₀ • ι - T 0) u) = 0)
    (hξ_ι : ξ (ι ψ₀) = 1) :
    deriv μ 0 = ξ (deriv T 0 ψ₀) := by
  have ht := congrArg ξ (transversality_eq_of_eigenpair_curve_real hT hμ hψ hμ0 hψ0 heq)
  rw [map_add, map_smul, hξ_ran (deriv ψ 0), hξ_ι, smul_eq_mul, mul_one, add_zero] at ht
  exact ht

/-- When $\mu'(0) = 0$, the first-order transversality identity simplifies to
$(\mu_0 \iota - T(0))\,\psi'(0) = T'(0)\,\psi_0$. -/
theorem eigenpair_curve_first_deriv_eq_of_deriv_zero_real
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ : ℝ → ℝ} {ψ : ℝ → U} {μ₀ : ℝ} {ψ₀ : U}
    (hT : DifferentiableAt ℝ T 0) (hμ : DifferentiableAt ℝ μ 0) (hψ : DifferentiableAt ℝ ψ 0)
    (hμ0 : μ 0 = μ₀) (hψ0 : ψ 0 = ψ₀)
    (heq : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ lam) = μ lam • ι (ψ lam))
    (hdμ0 : deriv μ 0 = 0) :
    (μ₀ • ι - T 0) (deriv ψ 0) = deriv T 0 ψ₀ := by
  have ht := transversality_eq_of_eigenpair_curve_real hT hμ hψ hμ0 hψ0 heq
  simpa [hdμ0] using ht

private lemma eventually_differentiableAt_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    ∀ᶠ lam in 𝓝 (0 : ℝ), DifferentiableAt ℝ f lam :=
  ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
    fun _ hs ↦ hs.differentiableAt one_ne_zero

private lemma differentiableAt_deriv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    DifferentiableAt ℝ (deriv f) 0 := by
  rw [show deriv f = fun s ↦ fderiv ℝ f s 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    one_ne_zero

/-- **Second-order transversality identity** for any $C^2$ real relative eigenpair curve
$(\mu(\lambda), \psi(\lambda))$ through $(\mu_0, \psi_0)$ at $\lambda = 0$:
$\mu''(0)\,\iota(\psi_0) + (\mu_0 \iota - T(0))\,\psi''(0) =
T''(0)\,\psi_0 + 2\,\bigl(T'(0)\,\psi'(0) - \mu'(0)\,\iota(\psi'(0))\bigr)$. -/
theorem second_transversality_eq_of_eigenpair_curve_real
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ : ℝ → ℝ} {ψ : ℝ → U} {μ₀ : ℝ} {ψ₀ : U}
    (hT : ContDiffAt ℝ 2 T 0) (hμ : ContDiffAt ℝ 2 μ 0) (hψ : ContDiffAt ℝ 2 ψ 0)
    (hμ0 : μ 0 = μ₀) (hψ0 : ψ 0 = ψ₀)
    (heq : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ lam) = μ lam • ι (ψ lam)) :
    iteratedDeriv 2 μ 0 • ι ψ₀ + (μ₀ • ι - T 0) (iteratedDeriv 2 ψ 0) =
      iteratedDeriv 2 T 0 ψ₀ + (2 : ℝ) • (deriv T 0 (deriv ψ 0) - deriv μ 0 • ι (deriv ψ 0)) := by
  have hT_ev := eventually_differentiableAt_of_contDiffAt_two hT
  have hμ_ev := eventually_differentiableAt_of_contDiffAt_two hμ
  have hψ_ev := eventually_differentiableAt_of_contDiffAt_two hψ
  have hev_dLHS : deriv (fun lam : ℝ ↦ T lam (ψ lam)) =ᶠ[𝓝 (0 : ℝ)]
      fun lam ↦ deriv T lam (ψ lam) + T lam (deriv ψ lam) := by
    filter_upwards [hT_ev, hψ_ev] with lam hTl hψl
    simpa [Function.comp_def, add_comm] using
      (((isBoundedBilinearMap_evalReal (U := U) (V := V)).hasFDerivAt
        (T lam, ψ lam)).comp_hasDerivAt lam (hTl.hasDerivAt.prodMk hψl.hasDerivAt)).deriv
  have hev_dRHS : deriv (fun lam : ℝ ↦ μ lam • ι (ψ lam)) =ᶠ[𝓝 (0 : ℝ)]
      fun lam ↦ deriv μ lam • ι (ψ lam) + μ lam • ι (deriv ψ lam) := by
    filter_upwards [hμ_ev, hψ_ev] with lam hμl hψl
    have hιψ : HasDerivAt (fun t : ℝ ↦ ι (ψ t)) (ι (deriv ψ lam)) lam :=
      ι.hasFDerivAt.comp_hasDerivAt lam hψl.hasDerivAt
    simpa [Function.comp_def, add_comm] using
      (((isBoundedBilinearMap_smulReal (V := V)).hasFDerivAt
        (μ lam, ι (ψ lam))).comp_hasDerivAt lam (hμl.hasDerivAt.prodMk hιψ)).deriv
  have hT0_d := hT_ev.self_of_nhds
  have hμ0_d := hμ_ev.self_of_nhds
  have hψ0_d := hψ_ev.self_of_nhds
  have hdT := differentiableAt_deriv_of_contDiffAt_two hT
  have hdμ := differentiableAt_deriv_of_contDiffAt_two hμ
  have hdψ := differentiableAt_deriv_of_contDiffAt_two hψ
  have hd2LHS : HasDerivAt (fun lam : ℝ ↦ deriv T lam (ψ lam) + T lam (deriv ψ lam))
      (iteratedDeriv 2 T 0 ψ₀ + (2 : ℝ) • deriv T 0 (deriv ψ 0) +
        T 0 (iteratedDeriv 2 ψ 0)) 0 := by
    have h1 : HasDerivAt (fun lam : ℝ ↦ deriv T lam (ψ lam))
        (iteratedDeriv 2 T 0 ψ₀ + deriv T 0 (deriv ψ 0)) 0 := by
      simpa [Function.comp_def, hψ0, iteratedDeriv_succ, iteratedDeriv_one, add_comm] using
        ((isBoundedBilinearMap_evalReal (U := U) (V := V)).hasFDerivAt
          (deriv T 0, ψ 0)).comp_hasDerivAt 0 (hdT.hasDerivAt.prodMk hψ0_d.hasDerivAt)
    have h2 : HasDerivAt (fun lam : ℝ ↦ T lam (deriv ψ lam))
        (deriv T 0 (deriv ψ 0) + T 0 (iteratedDeriv 2 ψ 0)) 0 := by
      simpa [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one, add_comm] using
        ((isBoundedBilinearMap_evalReal (U := U) (V := V)).hasFDerivAt
          (T 0, deriv ψ 0)).comp_hasDerivAt 0 (hT0_d.hasDerivAt.prodMk hdψ.hasDerivAt)
    simpa [two_smul, add_assoc] using h1.fun_add h2
  have hd2RHS : HasDerivAt (fun lam : ℝ ↦ deriv μ lam • ι (ψ lam) + μ lam • ι (deriv ψ lam))
      (iteratedDeriv 2 μ 0 • ι ψ₀ + (2 : ℝ) • (deriv μ 0 • ι (deriv ψ 0)) +
        μ₀ • ι (iteratedDeriv 2 ψ 0)) 0 := by
    have hιψ0 : HasDerivAt (fun lam : ℝ ↦ ι (ψ lam)) (ι (deriv ψ 0)) 0 :=
      ι.hasFDerivAt.comp_hasDerivAt 0 hψ0_d.hasDerivAt
    have hιdψ0 : HasDerivAt (fun lam : ℝ ↦ ι (deriv ψ lam)) (ι (iteratedDeriv 2 ψ 0)) 0 := by
      simpa [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one] using
        ι.hasFDerivAt.comp_hasDerivAt 0 hdψ.hasDerivAt
    have h1 : HasDerivAt (fun lam : ℝ ↦ deriv μ lam • ι (ψ lam))
        (iteratedDeriv 2 μ 0 • ι ψ₀ + deriv μ 0 • ι (deriv ψ 0)) 0 := by
      simpa [Function.comp_def, hψ0, iteratedDeriv_succ, iteratedDeriv_one, add_comm] using
        ((isBoundedBilinearMap_smulReal (V := V)).hasFDerivAt
          (deriv μ 0, ι (ψ 0))).comp_hasDerivAt 0 (hdμ.hasDerivAt.prodMk hιψ0)
    have h2 : HasDerivAt (fun lam : ℝ ↦ μ lam • ι (deriv ψ lam))
        (deriv μ 0 • ι (deriv ψ 0) + μ₀ • ι (iteratedDeriv 2 ψ 0)) 0 := by
      simpa [Function.comp_def, hμ0, add_comm] using
        ((isBoundedBilinearMap_smulReal (V := V)).hasFDerivAt
          (μ 0, ι (deriv ψ 0))).comp_hasDerivAt 0 (hμ0_d.hasDerivAt.prodMk hιdψ0)
    simpa [two_smul, add_assoc] using h1.fun_add h2
  have h_d1 : deriv (fun lam : ℝ ↦ T lam (ψ lam)) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun lam : ℝ ↦ μ lam • ι (ψ lam)) := Filter.EventuallyEq.deriv heq
  have h_d2LHS : iteratedDeriv 2 (fun lam : ℝ ↦ T lam (ψ lam)) 0 =
      iteratedDeriv 2 T 0 ψ₀ + (2 : ℝ) • deriv T 0 (deriv ψ 0) + T 0 (iteratedDeriv 2 ψ 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dLHS.deriv_eq, hd2LHS.deriv]
  have h_d2RHS : iteratedDeriv 2 (fun lam : ℝ ↦ μ lam • ι (ψ lam)) 0 =
      iteratedDeriv 2 μ 0 • ι ψ₀ + (2 : ℝ) • (deriv μ 0 • ι (deriv ψ 0)) +
        μ₀ • ι (iteratedDeriv 2 ψ 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dRHS.deriv_eq, hd2RHS.deriv]
  have h2_eq : iteratedDeriv 2 T 0 ψ₀ + (2 : ℝ) • deriv T 0 (deriv ψ 0) +
        T 0 (iteratedDeriv 2 ψ 0) =
      iteratedDeriv 2 μ 0 • ι ψ₀ + (2 : ℝ) • (deriv μ 0 • ι (deriv ψ 0)) +
        μ₀ • ι (iteratedDeriv 2 ψ 0) := by
    rw [← h_d2LHS, ← h_d2RHS, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, h_d1.deriv_eq]
  rw [← sub_eq_zero]
  calc iteratedDeriv 2 μ 0 • ι ψ₀ + (μ₀ • ι - T 0) (iteratedDeriv 2 ψ 0) -
        (iteratedDeriv 2 T 0 ψ₀ + (2 : ℝ) • (deriv T 0 (deriv ψ 0) - deriv μ 0 • ι (deriv ψ 0)))
      = (iteratedDeriv 2 μ 0 • ι ψ₀ + (2 : ℝ) • (deriv μ 0 • ι (deriv ψ 0)) +
          μ₀ • ι (iteratedDeriv 2 ψ 0)) -
          (iteratedDeriv 2 T 0 ψ₀ + (2 : ℝ) • deriv T 0 (deriv ψ 0) +
            T 0 (iteratedDeriv 2 ψ 0)) := by
        simp [smul_sub]; abel
    _ = 0 := sub_eq_zero.mpr h2_eq.symm

/-- **Dual second-order eigenvalue derivative formula**: applying $\xi \in V^*$ with
$\xi \circ (\mu_0 \iota - T(0)) = 0$ and $\xi(\iota \psi_0) = 1$ to the second-order
transversality identity gives
$\mu''(0) = \xi(T''(0)\psi_0) + 2\,\bigl(\xi(T'(0)\psi'(0)) - \mu'(0)\,\xi(\iota\psi'(0))\bigr)$.
-/
theorem iteratedDeriv_two_eigenvalue_eq_of_dual_real
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ : ℝ → ℝ} {ψ : ℝ → U} {μ₀ : ℝ} {ψ₀ : U}
    (hT : ContDiffAt ℝ 2 T 0) (hμ : ContDiffAt ℝ 2 μ 0) (hψ : ContDiffAt ℝ 2 ψ 0)
    (hμ0 : μ 0 = μ₀) (hψ0 : ψ 0 = ψ₀)
    (heq : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ lam) = μ lam • ι (ψ lam))
    {ξ : V →L[ℝ] ℝ} (hξ_ran : ∀ u : U, ξ ((μ₀ • ι - T 0) u) = 0)
    (hξ_ι : ξ (ι ψ₀) = 1) :
    iteratedDeriv 2 μ 0 =
      ξ (iteratedDeriv 2 T 0 ψ₀) +
        2 * (ξ (deriv T 0 (deriv ψ 0)) - deriv μ 0 * ξ (ι (deriv ψ 0))) := by
  have ht2 := congrArg ξ
    (second_transversality_eq_of_eigenpair_curve_real hT hμ hψ hμ0 hψ0 heq)
  rw [map_add, map_smul, hξ_ran (iteratedDeriv 2 ψ 0), hξ_ι, smul_eq_mul, mul_one, add_zero] at ht2
  simpa [map_add, map_sub, map_smul, smul_eq_mul] using ht2

/-- **Simplified second-order eigenvalue derivative formula when $\mu'(0) = 0$**:
$\mu''(0) = \xi(T''(0)\psi_0) + 2\,\xi(T'(0)\psi'(0))$. -/
theorem iteratedDeriv_two_eigenvalue_eq_of_deriv_zero_real
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ : ℝ → ℝ} {ψ : ℝ → U} {μ₀ : ℝ} {ψ₀ : U}
    (hT : ContDiffAt ℝ 2 T 0) (hμ : ContDiffAt ℝ 2 μ 0) (hψ : ContDiffAt ℝ 2 ψ 0)
    (hμ0 : μ 0 = μ₀) (hψ0 : ψ 0 = ψ₀)
    (heq : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ lam) = μ lam • ι (ψ lam))
    {ξ : V →L[ℝ] ℝ} (hξ_ran : ∀ u : U, ξ ((μ₀ • ι - T 0) u) = 0)
    (hξ_ι : ξ (ι ψ₀) = 1) (hdμ0 : deriv μ 0 = 0) :
    iteratedDeriv 2 μ 0 = ξ (iteratedDeriv 2 T 0 ψ₀) + 2 * ξ (deriv T 0 (deriv ψ 0)) := by
  rw [iteratedDeriv_two_eigenvalue_eq_of_dual_real hT hμ hψ hμ0 hψ0 heq hξ_ran hξ_ι, hdμ0,
    zero_mul, sub_zero]

/-- **Curve-invariance of $\mu''(0)$**: at a simple relative eigenpair $(\mu_0, \psi_0)$, any two
$C^2$ eigenpair curves $(\mu_1, \psi_1)$ and $(\mu_2, \psi_2)$ through $(\mu_0, \psi_0)$ at
$\lambda = 0$ satisfy $\mu_1''(0) = \mu_2''(0)$. -/
theorem iteratedDeriv_two_eigenvalue_eq_of_isSimpleRelativeEigenpairReal
    {ι : U →L[ℝ] V} {T : ℝ → (U →L[ℝ] V)} {μ₀ : ℝ} {ψ₀ : U}
    (hT : ContDiffAt ℝ 2 T 0) (hsimp : IsSimpleRelativeEigenpairReal ι (T 0) μ₀ ψ₀)
    {μ₁ μ₂ : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → U}
    (hμ₁ : ContDiffAt ℝ 2 μ₁ 0) (hψ₁ : ContDiffAt ℝ 2 ψ₁ 0)
    (hμ₁0 : μ₁ 0 = μ₀) (hψ₁0 : ψ₁ 0 = ψ₀)
    (heq₁ : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ₁ lam) = μ₁ lam • ι (ψ₁ lam))
    (hμ₂ : ContDiffAt ℝ 2 μ₂ 0) (hψ₂ : ContDiffAt ℝ 2 ψ₂ 0)
    (hμ₂0 : μ₂ 0 = μ₀) (hψ₂0 : ψ₂ 0 = ψ₀)
    (heq₂ : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ₂ lam) = μ₂ lam • ι (ψ₂ lam)) :
    iteratedDeriv 2 μ₁ 0 = iteratedDeriv 2 μ₂ 0 := by
  have hT_d := hT.differentiableAt (by norm_num)
  have hμ₁_d := hμ₁.differentiableAt (by norm_num)
  have hψ₁_d := hψ₁.differentiableAt (by norm_num)
  have hμ₂_d := hμ₂.differentiableAt (by norm_num)
  have hψ₂_d := hψ₂.differentiableAt (by norm_num)
  have hdμ : deriv μ₁ 0 = deriv μ₂ 0 :=
    deriv_eigenvalue_eq_of_isSimpleRelativeEigenpairReal hT_d hsimp
      hμ₁_d hψ₁_d hμ₁0 hψ₁0 heq₁ hμ₂_d hψ₂_d hμ₂0 hψ₂0 heq₂
  have ht₁ := transversality_eq_of_eigenpair_curve_real hT_d hμ₁_d hψ₁_d hμ₁0 hψ₁0 heq₁
  have ht₂ := transversality_eq_of_eigenpair_curve_real hT_d hμ₂_d hψ₂_d hμ₂0 hψ₂0 heq₂
  have hker_diff : deriv ψ₁ 0 - deriv ψ₂ 0 ∈ LinearMap.ker (μ₀ • ι - T 0).toLinearMap := by
    rw [LinearMap.mem_ker]
    change (μ₀ • ι - T 0) (deriv ψ₁ 0 - deriv ψ₂ 0) = 0
    rw [map_sub]
    calc (μ₀ • ι - T 0) (deriv ψ₁ 0) - (μ₀ • ι - T 0) (deriv ψ₂ 0)
        = (deriv μ₁ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ₁ 0)) -
            (deriv μ₂ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ₂ 0)) := by
          rw [hdμ]; abel
      _ = 0 := sub_eq_zero.mpr (ht₁.trans ht₂.symm)
  rw [hsimp.2.2.2.1] at hker_diff
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hker_diff
  have hs₁ := second_transversality_eq_of_eigenpair_curve_real hT hμ₁ hψ₁ hμ₁0 hψ₁0 heq₁
  have hs₂ := second_transversality_eq_of_eigenpair_curve_real hT hμ₂ hψ₂ hμ₂0 hψ₂0 heq₂
  have hψ₁_split : deriv ψ₁ 0 = deriv ψ₂ 0 + c • ψ₀ := by
    rw [hc]; abel
  have hdiff_ran : (iteratedDeriv 2 μ₁ 0 - iteratedDeriv 2 μ₂ 0) • ι ψ₀ =
      (μ₀ • ι - T 0) (iteratedDeriv 2 ψ₂ 0 - iteratedDeriv 2 ψ₁ 0 + (2 * c) • deriv ψ₂ 0) := by
    have hstep1 : (iteratedDeriv 2 μ₁ 0 - iteratedDeriv 2 μ₂ 0) • ι ψ₀ =
        (μ₀ • ι - T 0) (iteratedDeriv 2 ψ₂ 0 - iteratedDeriv 2 ψ₁ 0) +
          (2 * c) • (deriv T 0 ψ₀ - deriv μ₂ 0 • ι ψ₀) := by
      rw [← sub_eq_zero]
      calc (iteratedDeriv 2 μ₁ 0 - iteratedDeriv 2 μ₂ 0) • ι ψ₀ -
            ((μ₀ • ι - T 0) (iteratedDeriv 2 ψ₂ 0 - iteratedDeriv 2 ψ₁ 0) +
              (2 * c) • (deriv T 0 ψ₀ - deriv μ₂ 0 • ι ψ₀))
          = (iteratedDeriv 2 μ₁ 0 • ι ψ₀ + (μ₀ • ι - T 0) (iteratedDeriv 2 ψ₁ 0)) -
              (iteratedDeriv 2 μ₂ 0 • ι ψ₀ + (μ₀ • ι - T 0) (iteratedDeriv 2 ψ₂ 0)) -
              (2 * c) • (deriv T 0 ψ₀ - deriv μ₂ 0 • ι ψ₀) := by
            rw [sub_smul, map_sub]; abel
        _ = ((iteratedDeriv 2 T 0 ψ₀ +
                (2 : ℝ) • (deriv T 0 (deriv ψ₁ 0) - deriv μ₁ 0 • ι (deriv ψ₁ 0))) -
              (iteratedDeriv 2 T 0 ψ₀ +
                (2 : ℝ) • (deriv T 0 (deriv ψ₂ 0) - deriv μ₂ 0 • ι (deriv ψ₂ 0)))) -
              (2 * c) • (deriv T 0 ψ₀ - deriv μ₂ 0 • ι ψ₀) := by
            rw [hs₁, hs₂]
        _ = 0 := by
            rw [hψ₁_split, hdμ, map_add, map_smul, map_add, map_smul]
            simp only [smul_add, smul_sub, smul_smul]
            rw [mul_comm (deriv μ₂ 0) c, mul_assoc (2 : ℝ) c (deriv μ₂ 0)]
            abel
    have ht₂' : deriv T 0 ψ₀ - deriv μ₂ 0 • ι ψ₀ = (μ₀ • ι - T 0) (deriv ψ₂ 0) :=
      sub_eq_iff_eq_add'.mpr ht₂.symm
    rw [hstep1, ht₂', map_add, map_smul]
  have hzero : (iteratedDeriv 2 μ₁ 0 - iteratedDeriv 2 μ₂ 0) • ι ψ₀ = 0 :=
    (Submodule.mem_bot ℝ).mp
      (hsimp.2.2.2.2.disjoint.le_bot
        ⟨⟨_, hdiff_ran.symm⟩,
          Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))⟩)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hsimp.2.1)

end RealEigenpairCurve

/-! ### 3. Concrete $\mathbb{R} \times \mathbb{R}$ Witnesses and Second-Order Curvature -/

section RealEigenpairWitnesses

/-- The diagonal projection operator `(x₁, x₂) ↦ (0, x₂)` on `ℝ × ℝ` (positive witness). -/
noncomputable def projSecondReal : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional unfolding of `Bifurcation.projSecondReal`. -/
theorem projSecondReal_def :
    projSecondReal = (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl

@[simp, grind =]
theorem projSecondReal_apply (x : ℝ × ℝ) : projSecondReal x = (0, x.2) := by rfl

/-- Positive example: `(0, (1, 0))` is a simple relative eigenpair of `projSecondReal` with
respect to `id` on `ℝ × ℝ`. -/
theorem isSimpleRelativeEigenpairReal_projSecondReal :
    IsSimpleRelativeEigenpairReal (ContinuousLinearMap.id ℝ (ℝ × ℝ)) projSecondReal 0 (1, 0) := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · ext ⟨x₁, x₂⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, zero_smul, zero_sub,
      neg_apply, projSecondReal_apply, Submodule.mem_span_singleton,
      Prod.mk_eq_zero, neg_eq_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, true_and]
    exact ⟨fun hx₂ ↦ ⟨x₁, Prod.ext rfl hx₂.symm⟩, fun ⟨_, hc⟩ ↦ (congrArg Prod.snd hc).symm⟩
  · refine ⟨?_, codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ Submodule.mem_sup.mpr
      ⟨(0, x₂), ⟨(0, -x₂), by simp⟩, (x₁, 0), Submodule.mem_span_singleton.mpr ⟨x₁, by simp⟩,
        by simp⟩)⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro ⟨x₁, x₂⟩ ⟨⟨⟨_, _⟩, hu⟩, hsp⟩
    obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp hsp
    exact Prod.ext (by simpa [projSecondReal] using (congrArg Prod.fst hu).symm)
      (by simpa using (congrArg Prod.snd hc).symm)

/-- The nilpotent Jordan block `(x₁, x₂) ↦ (x₂, 0)` on `ℝ × ℝ` (negative witness). -/
noncomputable def nilpotentJordanReal : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)

/-- Definitional unfolding of `Bifurcation.nilpotentJordanReal`. -/
theorem nilpotentJordanReal_def :
    nilpotentJordanReal = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ) := by rfl

@[simp, grind =]
theorem nilpotentJordanReal_apply (x : ℝ × ℝ) : nilpotentJordanReal x = (x.2, 0) := by rfl

/-- Negative witness (Jordan block): `(0, (1, 0))` fails `IsSimpleRelativeEigenpairReal` for
`nilpotentJordanReal` because `(1, 0)` lies in the range of `-nilpotentJordanReal`. -/
theorem not_isSimpleRelativeEigenpairReal_nilpotentJordanReal :
    ¬ IsSimpleRelativeEigenpairReal (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        nilpotentJordanReal 0 (1, 0) := fun h ↦
  ((isSimpleRelativeEigenpairReal_iff_not_mem_range _ _ _ _).mp h).2.2.2.1 ⟨(0, -1), by simp⟩

/-- Negative witness (non-simple kernel): `(0, (1, 0))` fails `IsSimpleRelativeEigenpairReal`
for `0` on `ℝ × ℝ` because the kernel is 2-dimensional. -/
theorem not_isSimpleRelativeEigenpairReal_zero :
    ¬ IsSimpleRelativeEigenpairReal (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 0 (1, 0) := by
  intro h
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈
      LinearMap.ker ((0 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ) - 0).toLinearMap := by simp
  rw [h.2.2.2.1] at hmem
  obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact zero_ne_one (α := ℝ) (by simpa using congrArg Prod.snd hc)

/-- Sharpness witness for `ι ψ₀ ≠ 0`: on `U = ℝ × ℝ`, `V = ℝ` with `ι = 0` and
`T₀ (x₁, x₂) = x₂`, all conditions without `ι ψ₀ ≠ 0` hold at `(0, (1, 0))`, yet
`¬ IsSimpleRelativeEigenpairReal` and distinct eigenpair curves have different derivatives at
`0`. -/
theorem sharpness_zero_iota_real_counterexample :
    let ι : (ℝ × ℝ) →L[ℝ] ℝ := 0
    let T₀ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    ((1 : ℝ), (0 : ℝ)) ≠ 0 ∧ T₀ (1, 0) = (0 : ℝ) • ι (1, 0) ∧
      LinearMap.ker ((0 : ℝ) • ι - T₀).toLinearMap = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} ∧
      IsCompl (LinearMap.range ((0 : ℝ) • ι - T₀).toLinearMap) (Submodule.span ℝ {ι (1, 0)}) ∧
      ¬ IsSimpleRelativeEigenpairReal ι T₀ 0 (1, 0) ∧
      deriv (fun t : ℝ ↦ t) 0 ≠ deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  refine ⟨by simp, by simp, ?_, ?_, fun h ↦ h.2.1 (by simp), ?_⟩
  · ext ⟨x₁, x₂⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton,
      Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    constructor
    · intro h
      have hx₂ : x₂ = 0 := by simpa using h
      exact ⟨x₁, Prod.ext rfl hx₂.symm⟩
    · rintro ⟨c, hc⟩
      have hx₂ : x₂ = 0 := (congrArg Prod.snd hc).symm
      simp [hx₂]
  · have hran : LinearMap.range
        ((0 : ℝ) • (0 : (ℝ × ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ ⟨(0, -x), by simp⟩
    rw [hran, show Submodule.span ℝ {((0 : (ℝ × ℝ) →L[ℝ] ℝ) (1, 0))} = ⊥ by simp]
    exact isCompl_top_bot
  · rw [show (fun t : ℝ ↦ t) = id from rfl, (hasDerivAt_id (0 : ℝ)).deriv,
      (hasDerivAt_const 0 (0 : ℝ)).deriv]
    exact one_ne_zero

/-- The quadratic planar operator family $T(\varepsilon)(x_1, x_2) =
(2\varepsilon^2 x_1 + \varepsilon x_2,\, x_2 + \varepsilon x_1)$ on $\mathbb{R} \times \mathbb{R}$.
-/
noncomputable def quadPerturbReal (ε : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  ((2 * ε ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ε • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + ε • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Definitional unfolding of `Bifurcation.quadPerturbReal`. -/
theorem quadPerturbReal_def (ε : ℝ) :
    quadPerturbReal ε =
      ((2 * ε ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ε • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + ε • ContinuousLinearMap.fst ℝ ℝ ℝ) := by rfl

@[simp, grind =]
theorem quadPerturbReal_apply (ε : ℝ) (x : ℝ × ℝ) :
    quadPerturbReal ε x = (2 * ε ^ 2 * x.1 + ε * x.2, x.2 + ε * x.1) := by
  simp [quadPerturbReal]

private lemma quadPerturbReal_eq_quadratic :
    let A₁ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let A₂ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
    quadPerturbReal = fun ε : ℝ ↦ projSecondReal + ε • A₁ + ε ^ 2 • A₂ := by
  intro A₁ A₂
  funext ε
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext ?_ ?_
  · simp [A₁, A₂]; ring
  · simp [A₁, A₂]

private lemma hasDerivAt_quadPerturbReal (ε : ℝ) :
    let A₁ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let A₂ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
    HasDerivAt quadPerturbReal (A₁ + (2 * ε) • A₂) ε := by
  intro A₁ A₂
  rw [quadPerturbReal_eq_quadratic]
  have h1 : HasDerivAt (fun t : ℝ ↦ projSecondReal + t • A₁) A₁ ε := by
    simpa using ((hasDerivAt_id ε).smul_const A₁).const_add projSecondReal
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 • A₂) ((2 * ε) • A₂) ε := by
    simpa using (hasDerivAt_pow 2 ε).smul_const A₂
  exact h1.add h2

/-- `quadPerturbReal 0 = projSecondReal`, so `(0, (1, 0))` is a simple relative eigenpair of
`quadPerturbReal 0` with respect to `id`. -/
theorem isSimpleRelativeEigenpairReal_quadPerturbReal_zero :
    IsSimpleRelativeEigenpairReal (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (quadPerturbReal 0) 0 (1, 0) := by
  have h0 : quadPerturbReal 0 = projSecondReal := ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
  rw [h0]
  exact isSimpleRelativeEigenpairReal_projSecondReal

/-- `quadPerturbReal` is $C^\infty$ globally on $\mathbb{R}$. -/
theorem contDiff_quadPerturbReal : ContDiff ℝ ⊤ quadPerturbReal := by
  rw [quadPerturbReal_eq_quadratic]
  fun_prop

/-- **Second-order curvature witness**: along any $C^2$ relative eigenpair curve $(\mu, \psi)$
of `quadPerturbReal` through $(0, (1, 0))$ at $\varepsilon = 0$, one has $\mu'(0) = 0$ and
$\mu''(0) = 2 \neq 0$. -/
theorem iteratedDeriv_two_eigenvalue_quadPerturbReal
    {μ : ℝ → ℝ} {ψ : ℝ → ℝ × ℝ}
    (hμ : ContDiffAt ℝ 2 μ 0) (hψ : ContDiffAt ℝ 2 ψ 0)
    (hμ0 : μ 0 = 0) (hψ0 : ψ 0 = (1, 0))
    (heq : ∀ᶠ ε in 𝓝 (0 : ℝ), quadPerturbReal ε (ψ ε) = μ ε • ψ ε) :
    deriv μ 0 = 0 ∧ iteratedDeriv 2 μ 0 = 2 ∧ iteratedDeriv 2 μ 0 ≠ 0 := by
  let A₁ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let A₂ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
  have hT_cd : ContDiffAt ℝ 2 quadPerturbReal 0 :=
    contDiff_quadPerturbReal.contDiffAt.of_le le_top
  have hT_d : DifferentiableAt ℝ quadPerturbReal 0 :=
    (hasDerivAt_quadPerturbReal 0).differentiableAt
  have hdT0 : deriv quadPerturbReal 0 = A₁ := by
    simpa [A₁] using (hasDerivAt_quadPerturbReal 0).deriv
  have hd2T0 : iteratedDeriv 2 quadPerturbReal 0 = (2 : ℝ) • A₂ := by
    have hev : deriv quadPerturbReal = fun ε : ℝ ↦ A₁ + (2 * ε) • A₂ :=
      funext fun ε ↦ (hasDerivAt_quadPerturbReal ε).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev]
    have hmul : HasDerivAt (fun ε : ℝ ↦ 2 * ε) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hd : HasDerivAt (fun ε : ℝ ↦ A₁ + (2 * ε) • A₂) ((2 : ℝ) • A₂) 0 := by
      simpa using (hmul.smul_const A₂).const_add A₁
    exact hd.deriv
  let ξ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hξ_ran : ∀ u : ℝ × ℝ,
      ξ (((0 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ) - quadPerturbReal 0) u) = 0 := by
    intro ⟨x₁, x₂⟩
    simp [ξ]
  have hξ_ι : ξ (ContinuousLinearMap.id ℝ (ℝ × ℝ) (1, 0)) = 1 := by simp [ξ]
  have heq' : ∀ᶠ ε in 𝓝 (0 : ℝ),
      quadPerturbReal ε (ψ ε) = μ ε • ContinuousLinearMap.id ℝ (ℝ × ℝ) (ψ ε) := by
    simpa using heq
  have hdμ0 : deriv μ 0 = 0 := by
    rw [deriv_eigenvalue_eq_of_dual_real hT_d (hμ.differentiableAt (by norm_num))
      (hψ.differentiableAt (by norm_num)) hμ0 hψ0 heq' hξ_ran hξ_ι, hdT0]
    simp [ξ, A₁]
  have h1st := eigenpair_curve_first_deriv_eq_of_deriv_zero_real hT_d
    (hμ.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num)) hμ0 hψ0 heq' hdμ0
  have hdψ2 : (deriv ψ 0).2 = -1 := by
    have hsnd := congrArg Prod.snd h1st
    rw [hdT0] at hsnd
    simp only [zero_smul, zero_sub, neg_apply, quadPerturbReal_apply, zero_mul, Prod.snd_neg,
      A₁, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst'] at hsnd
    linarith
  have hd2μ0 : iteratedDeriv 2 μ 0 = 2 := by
    rw [iteratedDeriv_two_eigenvalue_eq_of_deriv_zero_real hT_cd hμ hψ hμ0 hψ0 heq'
      hξ_ran hξ_ι hdμ0, hd2T0, hdT0]
    simp [ξ, A₁, A₂, hdψ2]
    norm_num
  exact ⟨hdμ0, hd2μ0, hd2μ0 ▸ two_ne_zero⟩

/-- Existence of a $C^\infty$ eigenpair curve for `quadPerturbReal` with $\mu'(0) = 0$ and
$\mu''(0) = 2 \neq 0$, combining `exists_contDiffOn_simple_relative_eigenpair_curve_real` with
`iteratedDeriv_two_eigenvalue_quadPerturbReal`. -/
theorem exists_contDiffOn_quadPerturbReal_curvature :
    ∃ (r : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ × ℝ),
      0 < r ∧ ContDiffOn ℝ (⊤ : ℕ∞) μ (Ioo (-r) r) ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioo (-r) r) ∧
      μ 0 = 0 ∧ ψ 0 = (1, 0) ∧
      (∀ ε ∈ Ioo (-r) r, (ψ ε).1 = 1 ∧ quadPerturbReal ε (ψ ε) = μ ε • ψ ε) ∧
      deriv μ 0 = 0 ∧ iteratedDeriv 2 μ 0 = 2 ∧ iteratedDeriv 2 μ 0 ≠ 0 := by
  let l : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  obtain ⟨r, μ, ψ, hr, -, hμ_cd, hψ_cd, hμ0, hψ0, hlψ, heq⟩ :=
    exists_contDiffOn_simple_relative_eigenpair_curve_real isOpen_univ (mem_univ (0 : ℝ))
      (le_top : (1 : ℕ∞) ≤ ⊤) (contDiff_quadPerturbReal.of_le le_top).contDiffOn
      isSimpleRelativeEigenpairReal_quadPerturbReal_zero (l := l) (by simp [l])
  have hnhds : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hr, hr⟩
  have hμ_at : ContDiffAt ℝ 2 μ 0 := (hμ_cd.contDiffAt hnhds).of_le (by norm_num)
  have hψ_at : ContDiffAt ℝ 2 ψ 0 := (hψ_cd.contDiffAt hnhds).of_le (by norm_num)
  have heq_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ), quadPerturbReal ε (ψ ε) = μ ε • ψ ε := by
    filter_upwards [hnhds] with ε hε
    simpa using heq ε hε
  obtain ⟨hdμ, hd2μ, hne⟩ := iteratedDeriv_two_eigenvalue_quadPerturbReal hμ_at hψ_at hμ0 hψ0
    heq_nhds
  exact ⟨r, μ, ψ, hr, hμ_cd, hψ_cd, hμ0, hψ0,
    fun ε hε ↦ ⟨hlψ ε hε, by simpa using heq ε hε⟩, hdμ, hd2μ, hne⟩

end RealEigenpairWitnesses

end Bifurcation
end
