module

import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution
public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletDuhamelFubini
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.SPDE.BurgersWeakPillar
import PaperLib.Probability.SPDE.CylindricalGirsanovMild
import PaperLib.Probability.SPDE.LipschitzMildPillar
import PaperLib.Probability.SPDE.MildMomentFactorization
import PaperLib.Probability.SPDE.RdMildTransport
import PaperLib.Probability.SPDE.ReactionDiffusionApproximation
import PaperLib.Probability.SPDE.ReactionDiffusionBdg
import PaperLib.Probability.SPDE.ReactionDiffusionMoment
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stochastic Factorization, Parabolic & Burgers SPDEs, and Reaction–Diffusion Pillars

Infinite-dimensional SPDE pillars, `@[megatheorem_corollary]` interfaces, and standard-axiom
theorems in `PaperLib.ProbabilityTheory`:
1. **Da Prato–Zabczyk singular BDG, factorization & mild moments** (standard Lean axioms:
   `daPratoZabczyk_{singularMildStochasticConv_bdg,mildStochasticConv_factorization}`,
   `daPratoZabczyk_mildSolution_moment_factorization`; Da Prato–Kwapień–Zabczyk, 1987; Da Prato &
   Zabczyk, 2014, Thms. 4.36, 5.10 & 7.5).
2. **Da Prato–Zabczyk & Ondreját Lipschitz, Girsanov & Markov semigroup**
   (`daPratoZabczyk_lipschitz_{pathLaw_unique,feedback_coupling}`,
   `daPratoZabczyk_cylindrical_girsanov_klDiv` reduced to
   `daPratoZabczyk_lipschitz_strong_wellPosedness`; `daPratoZabczyk_markovSemigroup_of_unique_law`;
   Da Prato–Debussche–Temam, 1994; Ondreját, 2004; Da Prato & Zabczyk, 1996, 2014).
3. **Gątarek–Gołdys parabolic weak existence & tight Galerkin limit**
   (`gatarekGoldys_{parabolic_weak_existence,tight_galerkin_burgers_limit}` reduced to
   `gatarekGoldys_burgers_weak_existence`; Gątarek & Gołdys, 1994, Thm. 2; Da Prato & Zabczyk,
   2014, Thm. 8.2).
4. **Cerrai & martingale-compactness 1D Dirichlet reaction–diffusion**
   (`cerrai_reactionDiffusion_{spatial_bdg,uniform_moment}` under standard Lean axioms;
   `cerrai_reactionDiffusion_{lipschitz_pathLaw_unique,cylindrical_girsanov}` reduced to
   `daPratoZabczyk_lipschitz_strong_wellPosedness`; `cerrai_reactionDiffusion_weak_existence`,
   `cerrai_reactionDiffusion_lipschitz_feedback`; Cerrai, 2001, 2003; Cerrai & Röckner, 2004;
   Gątarek & Gołdys, 1994; Peszat, 1995; Da Prato & Zabczyk, 2014).

## Main definitions

- `IsAdmissibleFactorizationExponent` and clause abbreviations (`SingularMildConvBdgClause`,
  `MildConvFactorizationClause`, `MildConvFactorizationStopClause`,
  `MildMomentFactorizationClause`, `LipschitzFeedbackCouplingClause`, `CylindricalGirsanovClause`,
  `MarkovSemigroupOfUniqueLawClause`, `TightGalerkinBurgersLimitClause`, `CerraiSpatialBdgClause`,
  `CerraiLipschitzPathLawUniqueClause`, `CerraiLipschitzFeedbackClause`,
  `CerraiCylindricalGirsanovClause`, `CerraiLipschitzFeedbackGirsanovClause`).

## Main results

- Standard-axiom theorems (`PaperLib.ProbabilityTheory`):
  `IsMildStochasticConv.{ae_forall_eq, ae_eq_stopped}`,
  `exists_mildStochasticConv_factorization_zero`,
  `not_summable_semigroup_sq_of_nonsymmetric_l1_l2`,
  `IsReactionDiffusion{Feedback,Mild}Solution.continuous_duhamel`,
  `exists_isReactionDiffusionMildSolution_eigenmode`, `isAdmissibleFactorizationExponent_iff`,
  `not_isAdmissibleFactorizationExponent_{one_div,half}`,
  `daPratoZabczyk_{singularMildStochasticConv_bdg,mildStochasticConv_factorization}`,
  `exists_{singularMildStochasticConv_bdg,mildStochasticConv_factorization_stop}`,
  `daPratoZabczyk_mildSolution_moment_factorization`, `weakMildSolution_moment_and_factorization`,
  `cerrai_reactionDiffusion_{spatial_bdg,uniform_moment}`, `cerrai_damped_conv_spatial_bdg`,
  `cerrai_uniform_moment_bound`.
- `@[megatheorem_corollary]` interfaces (`PaperLib.ProbabilityTheory`):
  `daPratoZabczyk_lipschitz_{pathLaw_unique,feedback_coupling}`,
  `gatarekGoldys_{parabolic_weak_existence,tight_galerkin_burgers_limit}`,
  `cerrai_reactionDiffusion_{lipschitz_pathLaw_unique,cylindrical_girsanov}`,
  `hasSamePathLaw_of_lipschitz_burgers`, `exists_feedbackBurgersMildSolution_of_lipschitz`,
  `klDiv_pathLawOn_le_of_girsanov`, `exists_markovSemigroup_of_unique_law_burgers`,
  `exists_isWeakMildSolution_of_continuous`, `exists_isBurgersWeakMildSolution_of_tight_galerkin`,
  `cerrai_exists_reactionDiffusion_weak_solution`, `cerrai_lipschitz_feedback_and_girsanov`.

## References

- S. Cerrai, *Second Order PDE's in Finite and Infinite Dimension*, LNM 1762, Springer, 2001, DOI
  `10.1007/b80743`.
- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probab. Theory Relat. Fields* 125(2), 271–304 (2003), DOI
  `10.1007/s00440-002-0230-6`.
- S. Cerrai & M. Röckner, "Large deviations for stochastic reaction-diffusion systems with
  multiplicative noise and non-Lipschitz reaction term", *Ann. Probab.* 32(1B), 1100–1139 (2004),
  DOI `10.1214/aop/1079021473`.
- G. Da Prato, A. Debussche & R. Temam, "Stochastic Burgers' equation", *Nonlinear Differential
  Equations and Applications NoDEA* 1(4), 389–402 (1994), DOI `10.1007/BF01194987`.
- G. Da Prato, S. Kwapień & J. Zabczyk, "Regularity of solutions of linear stochastic equations in
  Hilbert spaces", *Stochastics* 23(1), 1–23 (1987), DOI `10.1080/17442508708833480`.
- G. Da Prato & J. Zabczyk, *Ergodicity for Infinite Dimensional Systems*, Cambridge Univ. Press,
  1996, DOI `10.1017/CBO9780511662829`.
- G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ.
  Press, 2014, DOI `10.1017/CBO9781107295513`.
- D. Gątarek & B. Gołdys, "On weak solutions of stochastic equations in Hilbert spaces",
  *Stochastics and Stochastic Reports* 46(1–2), 41–51 (1994), DOI `10.1080/17442509408833868`.
- M. Ondreját, "Uniqueness for stochastic evolution equations in Banach spaces",
  *Dissertationes Math.* 426 (2004), DOI `10.4064/dm426-0-1`.
- S. Peszat, *Stochastics and Stochastic Reports* 55(3–4), 167–193 (1995).
- S. Peszat & J. Zabczyk, *Stochastic Partial Differential Equations with Lévy Noise*, Cambridge
  Univ. Press, 2007, DOI `10.1017/CBO9780511721373`.
- C. Prévôt & M. Röckner, *A Concise Course on Stochastic Partial Differential Equations*, Springer,
  2007, DOI `10.1007/978-3-540-70781-3`.
-/

public section

noncomputable section

universe u v w

open Filter Topology MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators InnerProductSpace NNReal ENNReal lp

namespace PaperLib.ProbabilityTheory

/-! ### 1. Unmarked Base-Case, Localization, and Sharpness Theorems Under Standard Lean Axioms -/

section UnmarkedStandardAxiomTheorems

/-- **Pathwise indistinguishability of mild stochastic convolutions** (proved under standard Lean
axioms): any two mild stochastic convolutions `I₁, I₂` of the same integrand `Φ` against a normal
cylindrical Brownian motion `β` satisfy `∀ᵐ ω ∂P, ∀ t : ℝ≥0, I₁ t ω = I₂ t ω`. -/
theorem IsMildStochasticConv.ae_forall_eq {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {e₀ : ℕ → H₀} {lam : ℝ}
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (h₁ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ I₁)
    (h₂ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ I₂) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, I₁ t ω = I₂ t ω := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  rw [isMildStochasticConv_iff] at h₁ h₂
  have hpt (t : ℝ≥0) : ∀ᵐ ω ∂P, I₁ t ω = I₂ t ω := by
    have hk (k : ℕ) : ∀ᵐ ω ∂P, ⟪I₁ t ω, b k⟫_ℝ = ⟪I₂ t ω, b k⟫_ℝ := by
      obtain ⟨J₁, hJ₁, hae₁⟩ := h₁.2.2.2 t k; obtain ⟨J₂, hJ₂, hae₂⟩ := h₂.2.2.2 t k
      have hJeq := IsCylindricalHSWienerIntegral.ae_forall_eq_of_ae_eq hβ hJ₁ hJ₂
        (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [hae₁, hae₂, hJeq] with ω hω₁ hω₂ hωJ; rw [hω₁, hω₂, hωJ t le_rfl]
    filter_upwards [ae_all_iff.mpr hk] with ω hω; apply b.repr.injective; ext k
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, hω k, real_inner_comm]
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have _ : Countable D := hD_cnt.to_subtype
  filter_upwards [ae_all_iff.mpr fun q : D ↦ hpt q.1] with ω hω
  exact congr_fun (Continuous.ext_on hD_dense (h₁.2.1 ω) (h₂.2.1 ω) fun t ht ↦ hω ⟨t, ht⟩)

/-- **Stopping-time pathwise localization of mild stochastic convolutions** (proved under standard
Lean axioms): for any `ℱ`-stopping time `τ ≤ T.toNNReal` (`T > 0`), an unstopped mild stochastic
convolution `Γ` of `Φ` agrees almost surely for all `t ≤ τ ω` with any mild stochastic convolution
`Iτ` of the stopped integrand `1_{s ≤ T} 1_{s ≤ τ} Φ(s)`. -/
theorem IsMildStochasticConv.ae_eq_stopped {Ω H H₀ : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {e₀ : ℕ → H₀} {lam T : ℝ} (hT : 0 < T)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {Γ Iτ : ℝ≥0 → Ω → H} {τ : Ω → ℝ≥0}
    (hτ_le : ∀ ω, τ ω ≤ T.toNNReal)
    (hτ_meas : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (hΓ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ Γ)
    (hIτ : IsMildStochasticConv ℱ P β b ev e₀ lam
      (fun s ω ↦ if (s : ℝ) ≤ T then (if s ≤ τ ω then Φ s ω else 0) else 0) Iτ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → Γ t ω = Iτ t ω := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hpt (t : ℝ≥0) (k : ℕ) (htT : t ≤ T.toNNReal) :
      ∀ᵐ ω ∂P, t ≤ τ ω → ⟪Γ t ω, b k⟫_ℝ = ⟪Iτ t ω, b k⟫_ℝ := by
    obtain ⟨J₁, hJ₁, hae₁⟩ := (isMildStochasticConv_iff.mp hΓ).2.2.2 t k
    obtain ⟨J₂, hJ₂, hae₂⟩ := (isMildStochasticConv_iff.mp hIτ).2.2.2 t k
    have hτ_t_stop : ∀ s ≤ t, MeasurableSet[ℱ s] {ω | min t (τ ω) ≤ s} := fun s hs ↦ by
      by_cases hst : t ≤ s
      · rw [show {ω | min t (τ ω) ≤ s} = Set.univ from
          Set.eq_univ_of_forall fun _ ↦ (min_le_left _ _).trans hst]
        exact @MeasurableSet.univ _ (ℱ s)
      · rw [show {ω | min t (τ ω) ≤ s} = {ω | τ ω ≤ s} from by ext ω; simp [min_le_iff, hst]]
        exact hτ_meas s (hs.trans htT)
    have hae_J := (hJ₁.stopped hβ (fun _ ↦ min_le_left _ _) hτ_t_stop).ae_forall_eq_of_ae_eq hβ
      (hJ₂.stopped hβ (fun _ ↦ min_le_left _ _) hτ_t_stop) (Eventually.of_forall fun ω ↦
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        have hs_T : s ≤ T := hs.2.trans ((NNReal.coe_le_coe.mpr htT).trans_eq hT_coe)
        by_cases hs_τ : s.toNNReal ≤ min t (τ ω)
        · simp [hs_τ, hs_T, hT.le, hs_τ.trans (min_le_right _ _)]
        · simp [hs_τ])
    filter_upwards [hae₁, hae₂, hae_J] with ω hω₁ hω₂ hωJ ht_τ
    have hJeq := hωJ t le_rfl
    simp only [min_eq_left ht_τ, min_self] at hJeq
    rw [hω₁, hω₂, hJeq]
  have hpt_vec (t : ℝ≥0) (htT : t ≤ T.toNNReal) : ∀ᵐ ω ∂P, t ≤ τ ω → Γ t ω = Iτ t ω := by
    filter_upwards [ae_all_iff.mpr fun k ↦ hpt t k htT] with ω hω ht_τ
    apply b.repr.injective; ext k
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, hω k ht_τ, real_inner_comm]
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ).toNNReal ≤ τ ω →
      Γ (q : ℝ).toNNReal ω = Iτ (q : ℝ).toNNReal ω := ae_all_iff.mpr fun q ↦ by
    by_cases hq : (q : ℝ).toNNReal ≤ T.toNNReal
    · exact hpt_vec _ hq
    · exact Eventually.of_forall fun ω hle ↦ absurd (hle.trans (hτ_le ω)) hq
  filter_upwards [hrat] with ω hω t ht
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | ht_pos
  · subst h0; rw [(isMildStochasticConv_iff.mp hΓ).2.2.1 ω,
      (isMildStochasticConv_iff.mp hIτ).2.2.1 ω]
  · have hex (n : ℕ) : ∃ q : ℚ, max 0 ((t : ℝ) - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < t :=
      exists_rat_btwn (max_lt (NNReal.coe_pos.mpr ht_pos) (sub_lt_self _ (by positivity)))
    choose q hq1 hq2 using hex
    let s : ℕ → ℝ≥0 := fun n ↦ ((q n : ℝ)).toNNReal
    have hs_le (n : ℕ) : s n ≤ t := Real.toNNReal_le_iff_le_coe.mpr (hq2 n).le
    have hs_lim : Tendsto s atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hlo : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
        (fun n ↦ NNReal.coe_le_coe.mpr (hs_le n))
      rw [Real.coe_toNNReal _ ((le_max_left _ _).trans_lt (hq1 n)).le]
      exact ((le_max_right _ _).trans_lt (hq1 n)).le
    exact tendsto_nhds_unique (((isMildStochasticConv_iff.mp hΓ).2.1 ω).tendsto t |>.comp hs_lim)
      ((((isMildStochasticConv_iff.mp hIτ).2.1 ω).tendsto t |>.comp hs_lim).congr
        fun n ↦ (hω (q n) ((hs_le n).trans ht)).symm)

/-- **Zero-integrand base case for stochastic factorization and BDG** (proved under standard Lean
axioms): for `Φ = 0`, `I = 0` and `Z = 0` satisfy `IsMildStochasticConv`,
`IsSingularMildStochasticConv`, the stochastic factorization formula, and the BDG inequality. -/
theorem exists_mildStochasticConv_factorization_zero {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) (e₀ : ℕ → H₀)
    (α lam T p : ℝ) (hp : 2 ≤ p) :
    ∃ I Z : ℝ≥0 → Ω → H,
      IsMildStochasticConv ℱ P β b ev e₀ lam (0 : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) I ∧
      IsSingularMildStochasticConv ℱ P β b ev e₀ α lam (0 : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) Z ∧
      (∀ ω, ∀ t ∈ Icc (0 : ℝ) T,
        I t.toNNReal ω = (Real.sin (α * Real.pi) / Real.pi) •
          factorizationOp b ev hev α lam (fun s ↦ Z s.toNNReal ω) t) ∧
      (∫ ω, ‖Z T.toNNReal ω‖ ^ p ∂P ≤ 0) := by
  refine ⟨0, 0, isMildStochasticConv_zero hβ b ev e₀ lam, ?_, fun _ _ _ ↦ by
    simp [factorizationOp_apply], by simp [Real.zero_rpow (by linarith : p ≠ 0)]⟩
  rw [isSingularMildStochasticConv_iff]
  exact ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ rfl, fun t _ ↦ ⟨0,
    (isCylindricalHSWienerIntegral_zero (H := ℝ) hβ.isCylindricalPreBrownian b
      t).congr_integrand fun _ _ _ ↦ by simp, Filter.Eventually.of_forall fun _ ↦ by simp⟩⟩

/-- **Sharpness of `IsSymmetricOnBasis` for Hilbert–Schmidt semigroup summability** (proved under
standard Lean axioms): on `H₀ = ℓ¹(ℕ) ↪ H = ℓ²(ℕ)`, there exists a continuous linear operator
`Φ : H₀ →L[ℝ] H` with `‖Φ‖ ≤ 1` (violating `IsSymmetricOnBasis`) such that for every `t > 0`,
`fun j : ℕ ↦ ‖S(t)(Φ (e₀ j))‖ ^ 2` is NOT summable, showing `IsSymmetricOnBasis` cannot be dropped
from the cylindrical BDG series on embedded Banach spaces. -/
theorem not_summable_semigroup_sq_of_nonsymmetric_l1_l2 :
    let H₀ := lp (fun _ : ℕ ↦ ℝ) 1
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let e₀ : ℕ → H₀ := fun k ↦ lp.single 1 k 1
    let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
    let hev : ∀ k, 0 ≤ ev k := fun _ ↦ sq_nonneg _
    ∃ Φ : H₀ →L[ℝ] H, ‖Φ‖ ≤ 1 ∧ ¬ IsSymmetricOnBasis b e₀ Φ ∧
      ∀ t > 0, ¬ Summable (fun j : ℕ ↦ ‖b.spectralSemigroupOp ev hev t (Φ (e₀ j))‖ ^ 2) := by
  intro H₀ H b e₀ ev hev
  have hsum_l1 (u : H₀) : Summable (fun j : ℕ ↦ (u : ℕ → ℝ) j) := u.2.summable_of_one
  have htsum_le (u : H₀) : |∑' j : ℕ, (u : ℕ → ℝ) j| ≤ ‖u‖ := by
    have hnorm := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) u
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hnorm
    rw [hnorm, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hsum_l1 u).norm).trans_eq
      (tsum_congr fun _ ↦ Real.norm_eq_abs _)
  let functionalLin : H₀ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑' j : ℕ, (u : ℕ → ℝ) j
      map_add' := fun u v ↦ (hsum_l1 u).tsum_add (hsum_l1 v)
      map_smul' := fun c u ↦ (hsum_l1 u).tsum_mul_left c }
  let functional : H₀ →L[ℝ] ℝ := functionalLin.mkContinuous 1 fun u ↦
    show |∑' j : ℕ, (u : ℕ → ℝ) j| ≤ 1 * ‖u‖ from by simpa only [one_mul] using htsum_le u
  let Φ : H₀ →L[ℝ] H := functional.smulRight (b 0)
  have hΦ_apply (j : ℕ) : Φ (e₀ j) = b 0 := by
    have hsingle : (∑' i : ℕ, ((e₀ j : H₀) : ℕ → ℝ) i) = 1 := by
      rw [tsum_eq_single j]
      · simp [e₀]
      · intro i hij; simp [e₀, Pi.single_eq_of_ne hij]
    change (∑' i : ℕ, ((e₀ j : H₀) : ℕ → ℝ) i) • b 0 = b 0
    rw [hsingle, one_smul]
  refine ⟨Φ, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · simp only [Φ, ContinuousLinearMap.smulRight_apply, norm_smul, b.orthonormal.1 0, mul_one,
      one_mul]
    exact (ContinuousLinearMap.le_opNorm functional u).trans
      (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  · rw [isSymmetricOnBasis_iff]; intro hsymm
    have h01 := hsymm 1 0
    rw [hΦ_apply 1, hΦ_apply 0, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow,
      b.orthonormal.2 (by decide : (1 : ℕ) ≠ 0)] at h01
    norm_num at h01
  · have hval (j : ℕ) : ‖b.spectralSemigroupOp ev hev t (Φ (e₀ j))‖ ^ 2 =
        Real.exp (-(ev 0) * t) ^ 2 := by
      rw [hΦ_apply j, b.spectralSemigroupOp_apply_basis, max_eq_left ht.le, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _), b.orthonormal.1 0, mul_one]
    simp_rw [hval]
    exact mt Summable.tendsto_atTop_zero fun hlim ↦
      (sq_pos_of_pos (Real.exp_pos _)).ne' (tendsto_const_nhds_iff.mp hlim)

/-- Sample-path continuity in `RDStateSpace r` of the Duhamel remainder
`t ↦ X t ω - rdHeatSemigroupMap r t x₀` for any reaction–diffusion feedback mild solution. -/
theorem IsReactionDiffusionFeedbackSolution.continuous_duhamel {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {fb : ℝ≥0 → Ω → RDStateSpace r} {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (h : IsReactionDiffusionFeedbackSolution ℱ P W f g fb x₀ X) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) :=
  (isReactionDiffusionFeedbackSolution_iff.mp h).2.2.2.2.1 ω

/-- Sample-path continuity in `RDStateSpace r` of the Duhamel remainder
`t ↦ X t ω - rdHeatSemigroupMap r t x₀` for any unperturbed reaction–diffusion mild solution. -/
theorem IsReactionDiffusionMildSolution.continuous_duhamel {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (h : IsReactionDiffusionMildSolution ℱ P W f g x₀ X) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) :=
  IsReactionDiffusionFeedbackSolution.continuous_duhamel
    (isReactionDiffusionMildSolution_iff.mp h) ω

/-- Joint non-degenerate non-autonomous and non-locally-Lipschitz dissipative witness for
`cerrai_reactionDiffusion_weak_existence` (proved under standard Lean axioms): on `RDStateSpace 2`,
the time-dependent cross-coupling `h_i(t, ξ, σ) = (1 + t ^ 2)⁻¹ * σ₀`, cubic dissipative
self-reaction `k_i(t, ξ, u) = u - u ^ 3`, non-autonomous non-Lipschitz continuous diffusion
`g_i(t, ξ, σ) = (2 + |t|)⁻¹ + min 1 (Real.sqrt |σ₀|)`, and nonzero constant profile `x₀ ≡ 1`
satisfy `IsDissipativePolyRDCoeffs f g h k 2 1 2 3 2`, `¬ IsLocallyLipschitzRDCoeffs f g`,
`x₀ ≠ 0`, and `x₀.ofLp 0 0 ≠ 0`. -/
private theorem witness_cerrai_weak_existence_nonLipschitz_coeffs :
    let h : Fin 2 → ℝ → unitInterval → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ t _ σ ↦ (1 + t ^ 2)⁻¹ * σ.ofLp 0
    let k : Fin 2 → ℝ → unitInterval → ℝ → ℝ := fun _ _ _ u ↦ u - u ^ 3
    let f : Fin 2 → ℝ → unitInterval → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i t ξ σ ↦ h i t ξ σ + k i t ξ (σ.ofLp i)
    let g : Fin 2 → ℝ → unitInterval → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ t _ σ ↦ (2 + |t|)⁻¹ + min 1 (Real.sqrt |σ.ofLp 0|)
    let x₀ : RDStateSpace 2 := WithLp.toLp 2 fun _ ↦ ContinuousMap.const unitInterval 1
    IsDissipativePolyRDCoeffs f g h k 2 1 2 3 2 ∧
      ¬ IsLocallyLipschitzRDCoeffs f g ∧ x₀ ≠ 0 ∧ x₀.ofLp 0 0 ≠ 0 := by
  intro h k f g x₀
  have hcoord : Continuous (fun σ : EuclideanSpace ℝ (Fin 2) ↦ σ.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hh_c : Continuous fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin 2) ↦
      h 0 p.1 p.2.1 p.2.2 :=
    (Continuous.inv₀ (continuous_const.add (continuous_fst.pow 2))
      fun p ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg p.1)).ne').mul
      (hcoord.comp (continuous_snd.comp continuous_snd))
  have hg_c : Continuous fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin 2) ↦
      g 0 p.1 p.2.1 p.2.2 :=
    (Continuous.inv₀ (continuous_const.add continuous_fst.abs)
      fun p ↦ (add_pos_of_pos_of_nonneg zero_lt_two (abs_nonneg p.1)).ne').add
      (continuous_const.min
        (Real.continuous_sqrt.comp (hcoord.comp (continuous_snd.comp continuous_snd)).abs))
  refine ⟨?_, ?_, fun hz ↦ by simpa [x₀] using congr_arg (fun x : RDStateSpace 2 ↦ x.ofLp 0 0) hz,
    by simp [x₀]⟩
  · rw [isDissipativePolyRDCoeffs_iff]
    refine ⟨by norm_num, zero_lt_two, zero_lt_one, zero_lt_two, by norm_num, zero_lt_two,
      fun _ ↦ hh_c.measurable, fun _ ↦ (by dsimp [k]; fun_prop : Continuous
        fun p : ℝ × unitInterval × ℝ ↦ k 0 p.1 p.2.1 p.2.2).measurable, fun _ ↦ hg_c.measurable,
      fun _ t _ ↦ continuous_const.mul (hcoord.comp continuous_snd),
      fun _ t _ ↦ by dsimp [k]; fun_prop, fun _ t _ ↦ continuous_const.add
        (continuous_const.min (Real.continuous_sqrt.comp (hcoord.comp continuous_snd).abs)),
      fun _ t _ σ _ ↦ by
        have h1 : (2 + |t|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
        dsimp [g]; rw [abs_of_nonneg (by positivity)]
        linarith [min_le_left (1 : ℝ) (Real.sqrt |σ.ofLp 0|)],
      fun _ _ _ _ ↦ rfl, fun _ t _ σ _ ↦ by
        have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
        have hσ : |σ.ofLp 0| ≤ ‖σ‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le σ 0
        dsimp [h]; rw [abs_mul, abs_of_nonneg (by positivity), one_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hσ.trans (by linarith)),
      fun i _ _ σ _ ↦ by
        set u := σ.ofLp i
        have hu_le : |u| ≤ ‖σ‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le σ i
        have hu1 : |u| ≤ 1 + |u| ^ 3 := by
          rcases le_total |u| 1 with h1 | h1 <;> [linarith [pow_nonneg (abs_nonneg u) 3];
            linarith [pow_le_pow_right₀ h1 (by omega : 1 ≤ 3)]]
        calc |k i 1 0 u| ≤ |u| + |u| ^ 3 := (abs_sub u (u ^ 3)).trans_eq (by rw [abs_pow])
          _ ≤ 2 * (1 + |u| ^ 3) := by linarith
          _ ≤ 2 * (1 + ‖σ‖ ^ 3) := mul_le_mul_of_nonneg_left
              (add_le_add_right (pow_le_pow_left₀ (abs_nonneg u) hu_le 3) 1) zero_le_two,
      fun _ _ _ a b _ ↦ ⟨1 - (a ^ 2 + a * b + b ^ 2),
        by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b], by dsimp [k]; ring⟩⟩
  · intro hloc
    obtain ⟨L, hL0, hLip⟩ := (isLocallyLipschitzRDCoeffs_iff.mp hloc) 1
    let u : ℝ := (L + 2) ^ (-2 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have hu_le1 : u ≤ 1 := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L + 2)
      (by norm_num : (-2 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
    let σ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Function.update (0 : Fin 2 → ℝ) 0 u)
    have hσ_norm : ‖σ‖ = u := by
      rw [← Real.sqrt_sq hu_pos.le, PiLp.norm_eq_of_L2]; congr 1; simp [σ, Fin.sum_univ_two]
    have hstep := (hLip 0 1 0 σ 0 zero_lt_one (by simpa [hσ_norm] using hu_le1) (by simp)).2
    have hsqrt : Real.sqrt u = (L + 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, show u = (L + 2) ^ (-2 : ℝ) by rfl, ← Real.rpow_mul (by linarith),
        show (-2 : ℝ) * (1 / 2) = -1 by ring, Real.rpow_neg_one]
    have hg_diff : g 0 1 0 σ - g 0 1 0 0 = (L + 2)⁻¹ := by
      have hinv_le1 : (2 + L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      simp only [g, show σ.ofLp 0 = u by simp [σ], abs_of_pos hu_pos, hsqrt,
        show (L + 2)⁻¹ = (2 + L)⁻¹ by ring, min_eq_right hinv_le1, Pi.zero_apply,
        WithLp.ofLp_zero, abs_zero, Real.sqrt_zero, min_eq_right zero_le_one, add_zero]; ring
    have hmul : u = (L + 2)⁻¹ * (L + 2)⁻¹ := by
      dsimp [u]; rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add (by linarith)]
      rw [Real.rpow_neg_one]
    rw [hg_diff, abs_of_pos (inv_pos.mpr (by linarith)), sub_zero, hσ_norm, hmul] at hstep
    linarith [(le_mul_inv_iff₀ (by linarith : 0 < L + 2)).mp
      (by nlinarith [inv_pos.mpr (by linarith : 0 < L + 2)] : 1 ≤ L * (L + 2)⁻¹)]

/-- **Dirichlet eigenmode reaction–diffusion mild solution** in `RDStateSpace 2` (proved under
standard Lean axioms): for `f = 0`, `g = 0` (which satisfy
`IsDissipativePolyRDCoeffs 0 0 0 0 1 1 1 1 1`) and the nonzero Dirichlet eigenmode initial state
`x₀ = (e₀, e₀) ≠ 0`, the deterministic heat semigroup orbit
`X t ω = rdHeatSemigroupMap 2 (t : ℝ) x₀` is an `IsReactionDiffusionMildSolution` on a nontrivial
filtered probability space with `∀ t ω, X t ω ≠ 0`. -/
theorem exists_isReactionDiffusionMildSolution_eigenmode :
    let x₀ : RDStateSpace 2 :=
      WithLp.toLp 2 fun _ ↦ ⟨dirichletSineMode 0, continuous_dirichletSineMode 0⟩
    IsDissipativePolyRDCoeffs (r := 2) 0 0 0 0 1 1 1 1 1 ∧ x₀ ≠ 0 ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : @Measure Ω mΩ) (W : Fin 2 → ℕ → ℝ≥0 → Ω → ℝ)
        (X : ℝ≥0 → Ω → RDStateSpace 2),
        @IsReactionDiffusionMildSolution Ω mΩ 2 ℱ P W 0 0 x₀ X ∧ ∀ t ω, X t ω ≠ 0 := by
  intro x₀
  have hmid : x₀.ofLp 0 ⟨1 / 2, by norm_num, by norm_num⟩ = Real.sqrt 2 := by
    dsimp [x₀]; rw [dirichletSineMode_apply]; simp only [Nat.cast_zero, zero_add, one_mul]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ absurd
    (congr_arg (fun z : RDStateSpace 2 ↦ z.ofLp 0 ⟨1 / 2, by norm_num, by norm_num⟩) h0)
    (by rw [hmid]; simp)
  have hsg (t : ℝ≥0) :
      rdHeatSemigroupMap 2 (t : ℝ) x₀ = Real.exp (-dirichletEigenvalue 0 * (t : ℝ)) • x₀ := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · simp
    · have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
      ext i ξ
      rw [WithLp.ofLp_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        rdHeatSemigroupMap_apply, rdHeatSemigroup_def]; simp only [ht, ↓reduceIte]
      have hcomm : (fun η : ℝ ↦ dirichletHeatKernel (t : ℝ) ξ (Set.projIcc 0 1 zero_le_one η) *
            dirichletSineMode 0 (Set.projIcc 0 1 zero_le_one η)) = fun η ↦
            dirichletSineMode 0 (Set.projIcc 0 1 zero_le_one η) *
              dirichletHeatKernel (t : ℝ) (Set.projIcc 0 1 zero_le_one η) ξ :=
        funext fun η ↦ by rw [mul_comm, dirichletHeatKernel_symm]
      simp only [x₀, ContinuousMap.coe_mk]; rw [hcomm]
      exact integral_dirichletSineMode_mul_heatKernel 0 ht ξ
  obtain ⟨Ω, mΩ, hnt, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian (Fin 2 × ℕ)
  let X : ℝ≥0 → Ω → RDStateSpace 2 := fun t _ ↦ rdHeatSemigroupMap 2 (t : ℝ) x₀
  have hX_c : Continuous (fun t : ℝ≥0 ↦ rdHeatSemigroupMap 2 (t : ℝ) x₀) := by
    simp_rw [hsg]; exact (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe)).smul continuous_const
  refine ⟨isDissipativePolyRDCoeffs_iff.mpr ⟨by norm_num, zero_lt_one, zero_lt_one, zero_lt_one,
      le_rfl, zero_lt_one, fun _ ↦ measurable_zero, fun _ ↦ measurable_zero,
      fun _ ↦ measurable_zero, fun _ _ _ ↦ continuous_zero, fun _ _ _ ↦ continuous_zero,
      fun _ _ _ ↦ continuous_zero, fun _ _ _ _ _ ↦ by norm_num, fun _ _ _ _ ↦ by simp,
      fun _ _ _ _ _ ↦ by simp only [Pi.zero_apply, abs_zero, one_mul]; positivity,
      fun _ _ _ _ _ ↦ by simp only [Pi.zero_apply, abs_zero, pow_one, one_mul]; positivity,
      fun _ _ _ _ _ _ ↦ ⟨0, zero_lt_one, by simp⟩⟩, hx₀_ne, Ω, mΩ, hnt, ℱ, P,
    fun i k ↦ β (i, k), X, (isReactionDiffusionMildSolution_iff.trans
      isReactionDiffusionFeedbackSolution_iff).mpr ⟨hβ, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ (rdEmbedL2 2).continuous.comp hX_c, fun _ ↦ hX_c.continuousOn,
      fun _ ↦ by dsimp [X]; simp only [sub_self]; exact continuous_const,
      fun _ _ ↦ ⟨‖x₀‖, fun t _ ↦ by
        dsimp [X]; rw [hsg t, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (dirichletEigenvalue_pos 0).le)
            (NNReal.coe_nonneg t)))⟩,
      0, 0, fun _ _ _ _ _ ↦ by simp [rdNemytskiiEval_apply], isReactionDiffusionMildConv_zero hβ 0,
      fun _ ↦ Eventually.of_forall fun _ _ _ ↦ by
        simp [X, rdNemytskiiEval_apply, rdHeatSemigroupMap_apply]⟩, fun t _ h0 ↦ by
    have h1 := congr_arg (fun z : RDStateSpace 2 ↦ z.ofLp 0 ⟨1 / 2, by norm_num, by norm_num⟩) h0
    dsimp [X] at h1
    rw [hsg t, WithLp.ofLp_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, hmid] at h1
    simp at h1⟩
end UnmarkedStandardAxiomTheorems
/-! ### 2. Clause Abbreviations for Published External Pillars -/
section PillarClauses
section HilbertFactorizationClauses

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- Singular mild stochastic convolution existence and BDG $L^p$ estimate clause
(Da Prato & Zabczyk, 2014, Theorem 4.36) for $\alpha \in (0, \eta_0 / 2)$ and $p \ge 2$. -/
abbrev SingularMildConvBdgClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (p C_bdg : ℝ) : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
    ∀ {α lam T : ℝ}, α ∈ Ioo (0 : ℝ) (η₀ / 2) → 0 ≤ lam → 0 < T →
    ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ},
      (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
      (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
      (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
      (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
      ∃ Z : ℝ≥0 → Ω → H,
        IsStronglyProgressiveOn ℱ T.toNNReal Z ∧
        IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
          (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z ∧
        (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T))) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
        Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
          ((volume.restrict (Ioo 0 T)).prod P) ∧
        AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z q.1.toNNReal q.2)
          ((volume.restrict (Ioo 0 T)).prod P) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          Integrable (fun ω ↦ ‖Z t.toNNReal ω‖ ^ p) P ∧
          Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
            ∑' j, ‖Real.exp (-lam * (t - s)) •
              b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
          ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
            ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
              ∑' j, ‖Real.exp (-lam * (t - s)) •
                b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                  (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P

/-- Admissibility range $1 / p < \alpha < \eta_0 / 2$ for Da Prato–Zabczyk factorization. -/
def IsAdmissibleFactorizationExponent (p η₀ α : ℝ) : Prop :=
  1 / p < α ∧ α < η₀ / 2

/-- Logical characterization of `IsAdmissibleFactorizationExponent`. -/
theorem isAdmissibleFactorizationExponent_iff {p η₀ α : ℝ} :
    IsAdmissibleFactorizationExponent p η₀ α ↔ 1 / p < α ∧ α < η₀ / 2 := Iff.rfl

/-- The lower endpoint `1 / p` is never an admissible factorization exponent. -/
theorem not_isAdmissibleFactorizationExponent_one_div (p η₀ : ℝ) :
    ¬ IsAdmissibleFactorizationExponent p η₀ (1 / p) :=
  fun h ↦ lt_irrefl _ h.1

/-- The upper endpoint `η₀ / 2` is never an admissible factorization exponent. -/
@[simp]
theorem not_isAdmissibleFactorizationExponent_half (p η₀ : ℝ) :
    ¬ IsAdmissibleFactorizationExponent p η₀ (η₀ / 2) :=
  fun h ↦ lt_irrefl _ h.2

/-- Continuous mild stochastic convolution and stochastic factorization identity clause
(Da Prato & Zabczyk, 2014, Theorem 5.10) for $1 / p < \alpha < \eta_0 / 2$. -/
abbrev MildConvFactorizationClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (p : ℝ) : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
    ∀ {α lam T : ℝ}, IsAdmissibleFactorizationExponent p η₀ α → 0 ≤ lam → 0 < T →
    ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ} {Z : ℝ≥0 → Ω → H},
      (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
      (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
      (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
      (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
      IsStronglyProgressiveOn ℱ T.toNNReal Z →
      IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
        (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z →
      (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T))) →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) →
      Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) →
      AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z q.1.toNNReal q.2)
        ((volume.restrict (Ioo 0 T)).prod P) →
      ∃ I : ℝ≥0 → Ω → H,
        IsMildStochasticConv ℱ P β b ev e₀ lam
          (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I ∧
        ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
          I t.toNNReal ω = (Real.sin (α * Real.pi) / Real.pi) •
            factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at α lam
              (fun s ↦ Z s.toNNReal ω) t

/-- Combined continuous mild stochastic convolution, stochastic factorization identity, and
stopping-time localization interface for $1 / p < \alpha < \eta_0 / 2$. -/
abbrev MildConvFactorizationStopClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (p C_bdg : ℝ) : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
    ∀ {α lam T : ℝ}, IsAdmissibleFactorizationExponent p η₀ α → 0 ≤ lam → 0 < T →
    ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ},
      (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
      (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
      (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
      (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
      (∃ (I Z : ℝ≥0 → Ω → H),
        IsMildStochasticConv ℱ P β b ev e₀ lam
          (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I ∧
        IsStronglyProgressiveOn ℱ T.toNNReal Z ∧
        IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
          (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z ∧
        (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T))) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
        Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
          ((volume.restrict (Ioo 0 T)).prod P) ∧
        AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z q.1.toNNReal q.2)
          ((volume.restrict (Ioo 0 T)).prod P) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
          I t.toNNReal ω = (Real.sin (α * Real.pi) / Real.pi) •
            factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at α lam
              (fun s ↦ Z s.toNNReal ω) t) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
            ∑' j, ‖Real.exp (-lam * (t - s)) •
              b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
          ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
            ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
              ∑' j, ‖Real.exp (-lam * (t - s)) •
                b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                  (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P)) ∧
      (∀ {Γ Iτ : ℝ≥0 → Ω → H} {τ : Ω → ℝ≥0},
        (∀ ω, τ ω ≤ T.toNNReal) →
        (∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
        IsMildStochasticConv ℱ P β b ev e₀ lam Φ Γ →
        IsMildStochasticConv ℱ P β b ev e₀ lam
          (fun s ω ↦ if (s : ℝ) ≤ T then (if s ≤ τ ω then Φ s ω else 0) else 0) Iτ →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → Γ t ω = Iτ t ω)

end HilbertFactorizationClauses

section HilbertClauses

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- Uniform $L^p$ moment bound and compact factorization decomposition clause
(Da Prato & Zabczyk, 2014, Theorem 7.5) for $p > \max(2 / \eta_0, 1 / (1 - \vartheta))$. -/
abbrev MildMomentFactorizationClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ M_g T p : ℝ) : Prop :=
  ∃ C_mom : ℝ, 0 < C_mom ∧ ∃ η ∈ Ioo (1 / p) (η₀ / 2),
    ∀ {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)},
      Measurable (Function.uncurry bDrift) → Measurable (Function.uncurry FDrift) →
      (∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j))) →
      HasLinearGrowth M_g bDrift → HasLinearGrowth M_g FDrift → HasLinearGrowth M_g σ →
      (∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) →
      ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X : ℝ≥0 → Ω → H},
        IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          e₀ ϑ bDrift FDrift σ x₀ X →
        (Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p) P ∧
          ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p ∂P ≤
            C_mom * (1 + ‖x₀‖ ^ p)) ∧
        ∃ Y : ℝ≥0 → Ω → H,
          Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖bDrift s (X s.toNNReal ω)‖ ^ p) P ∧
          Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖FDrift s (X s.toNNReal ω)‖ ^ p) P ∧
          Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) P ∧
          (∫ ω, (∫ s in Ioo 0 T, ‖bDrift s (X s.toNNReal ω)‖ ^ p) ∂P ≤
            C_mom * (1 + ‖x₀‖ ^ p)) ∧
          (∫ ω, (∫ s in Ioo 0 T, ‖FDrift s (X s.toNNReal ω)‖ ^ p) ∂P ≤
            C_mom * (1 + ‖x₀‖ ^ p)) ∧
          (∫ ω, (∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) ∂P ≤
            C_mom * (1 + ‖x₀‖ ^ p)) ∧
          ∀ᵐ ω ∂P,
            AEStronglyMeasurable (fun s : ℝ ↦ bDrift s (X s.toNNReal ω))
              (volume.restrict (Ioo 0 T)) ∧
            IntegrableOn (fun s : ℝ ↦ ‖bDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
            AEStronglyMeasurable (fun s : ℝ ↦ FDrift s (X s.toNNReal ω))
              (volume.restrict (Ioo 0 T)) ∧
            IntegrableOn (fun s : ℝ ↦ ‖FDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
            AEStronglyMeasurable (fun s : ℝ ↦ Y s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
            IntegrableOn (fun s : ℝ ↦ ‖Y s.toNNReal ω‖ ^ p) (Ioo 0 T) volume ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              X t.toNNReal ω =
                b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at t x₀ +
                factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at 1 0
                  (fun s ↦ bDrift s (X s.toNNReal ω)) t +
                (Real.sin (η * Real.pi) / Real.pi) •
                  factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at η 0
                    (fun s ↦ Y s.toNNReal ω) t +
                burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
                  (fun s ↦ FDrift s (X s.toNNReal ω)) t

/-- Strong feedback coupling and damped mild difference clause for globally state-Lipschitz
coefficients (Da Prato & Zabczyk, 2014, Theorem 7.2), for reference processes `Z` with finite
$L^p$ supremum moments on `[0, R]` (`p > max (2 / η₀) (1 / (1 - ϑ))`). -/
abbrev LipschitzFeedbackCouplingClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ : ℝ)
    (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H)) : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
    ∀ (x₀ : H) {lam : ℝ}, 0 ≤ lam →
    ∀ {Z : ℝ≥0 → Ω → H}, StronglyAdapted ℱ Z → (∀ ω, Continuous (fun t : ℝ≥0 ↦ Z t ω)) →
    (∃ p : ℝ, max (2 / η₀) (1 / (1 - ϑ)) < p ∧
      ∀ R : ℝ, 0 < R →
        Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Z t ω‖) '' Iic R.toNNReal)) ^ p) P) →
    ∀ {T : ℝ≥0} {τ : Ω → ℝ≥0}, (∀ ω, τ ω ≤ T) →
      (∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
      ∃ (X_unpert Y_fb Y_stop : ℝ≥0 → Ω → H),
        IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          e₀ ϑ bDrift FDrift σ x₀ X_unpert ∧
        IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          e₀ ϑ bDrift FDrift σ (fun s ω ↦ lam • (Z s ω - Y_fb s ω)) x₀ Y_fb ∧
        IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          e₀ ϑ bDrift FDrift σ
          (fun s ω ↦ if s ≤ τ ω then lam • (Z s ω - Y_stop s ω) else 0) x₀ Y_stop ∧
        (∀ᵐ ω ∂P, ∀ t ≤ τ ω, Y_stop t ω = Y_fb t ω) ∧
        ∀ {b₀ F₀ : ℝ → H → H} {σ₀ : ℝ → H → (H₀ →L[ℝ] H)} {M₀_g : ℝ} {z₀ : H},
          Measurable (Function.uncurry b₀) →
          Measurable (Function.uncurry F₀) →
          HasLinearGrowth M₀_g b₀ →
          HasLinearGrowth M₀_g F₀ →
          IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
            e₀ ϑ b₀ F₀ σ₀ z₀ Z →
          ∃ I_diff : ℝ≥0 → Ω → H,
            IsMildStochasticConv ℱ P β b ev e₀ lam
              (fun s ω ↦ σ₀ (s : ℝ) (Z s ω) - σ (s : ℝ) (Y_fb s ω)) I_diff ∧
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
              Z t ω - Y_fb t ω =
                Real.exp (-lam * (t : ℝ)) •
                  b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
                    t (z₀ - x₀) +
                (∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) •
                  b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
                    ((t : ℝ) - s) (b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω))) +
                burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ lam
                  (fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)) t +
                I_diff t ω

/-- Cylindrical Girsanov entropy clause (Da Prato & Zabczyk, 2014, Thm. 10.14). -/
abbrev CylindricalGirsanovClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ C_inv : ℝ)
    (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H)) : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X Y h : ℝ≥0 → Ω → H} {T : ℝ}, 0 < T →
    ∀ (hX : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
        e₀ ϑ bDrift FDrift σ x₀ X)
      (hY : IsFeedbackBurgersMildSolution ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ h x₀ Y),
      IsStronglyProgressiveOn ℱ T.toNNReal h →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) →
      Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) P →
      klDiv (pathLawOn T P Y (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1)
        (pathLawOn T P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1) ≤
        ENNReal.ofReal ((1 / 2) * C_inv ^ 2 * ∫ ω, (∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) ∂P)

/-- Markov semigroup clause for unique-in-law solutions (Da Prato & Zabczyk, 2014, Thm. 9.14). -/
abbrev MarkovSemigroupOfUniqueLawClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ : ℝ)
    (bDrift FDrift : H → H) (σ : H → (H₀ →L[ℝ] H)) : Prop :=
  (∀ x₀ : H,
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
      @IsBurgersWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ
        (fun _ ↦ bDrift) (fun _ ↦ FDrift) (fun _ ↦ σ) x₀ X) ∧
    (∀ {Ω₁ : Type v} {Ω₂ : Type w} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
      {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
      {β₁ : ℕ → ℝ≥0 → Ω₁ → ℝ} {β₂ : ℕ → ℝ≥0 → Ω₂ → ℝ}
      {X₁ : ℝ≥0 → Ω₁ → H} {X₂ : ℝ≥0 → Ω₂ → H}
      (h₁ : IsBurgersWeakMildSolution ℱ₁ P₁ β₁ b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ
        (fun _ ↦ bDrift) (fun _ ↦ FDrift) (fun _ ↦ σ) x₀ X₁)
      (h₂ : IsBurgersWeakMildSolution ℱ₂ P₂ β₂ b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ
        (fun _ ↦ bDrift) (fun _ ↦ FDrift) (fun _ ↦ σ) x₀ X₂),
      HasSamePathLaw P₁ X₁ (isBurgersWeakMildSolution_iff.mp h₁).2.2.1
        P₂ X₂ (isBurgersWeakMildSolution_iff.mp h₂).2.2.1)) →
  ∃ (P_sg : ℝ → Kernel H H), IsMarkovSemigroup P_sg ∧
    ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X : ℝ≥0 → Ω → H},
      IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀
        ϑ (fun _ ↦ bDrift) (fun _ ↦ FDrift) (fun _ ↦ σ) x₀ X →
      ∀ t : ℝ≥0, P.map (X t) = P_sg (t : ℝ) x₀

/-- Weak-limit passage clause for tight sequences of Galerkin-truncated Burgers weak mild
solutions (Gątarek & Gołdys, 1994, Sections 2–3; Da Prato, Debussche & Temam, 1994; Da Prato &
Zabczyk, 2014, Chapter 8, Theorem 8.2). -/
abbrev TightGalerkinBurgersLimitClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ : ℝ)
    (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H)) (x₀ : H) : Prop :=
  ∀ {p : ℝ}, max (2 / η₀) (1 / (1 - ϑ)) < p →
    ∀ (Ω_m : ℕ → Type) [∀ m, MeasurableSpace (Ω_m m)]
      (ℱ_m : ∀ m, Filtration ℝ≥0 (by infer_instance : MeasurableSpace (Ω_m m)))
      (P_m : ∀ m, Measure (Ω_m m))
      (β_m : ∀ m, ℕ → ℝ≥0 → Ω_m m → ℝ) (X_m : ∀ m, ℝ≥0 → Ω_m m → H)
      (hsol_m : ∀ m, IsBurgersWeakMildSolution (ℱ_m m) (P_m m) (β_m m) b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift
        (fun t x ↦ b.galerkinProj m (FDrift t x)) σ x₀ (X_m m)),
      (∀ (T : ℝ), 0 < T → ∃ C_T > 0, ∀ m : ℕ,
        (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X_m m t ω‖) '' Iic T.toNNReal)) ^ p ∂(P_m m)) ≤ C_T) →
      (∀ (T : ℝ), 0 < T → ∀ (ε : ℝ), 0 < ε → ∃ K : Set C(Icc (0 : ℝ) T, H), IsCompact K ∧
        ∀ m : ℕ, 1 - ε ≤
          (pathLawOn T (P_m m) (X_m m)
            (isBurgersWeakMildSolution_iff.mp (hsol_m m)).2.2.1).real K) →
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
        (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
        @IsBurgersWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
          (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X

end HilbertClauses

/-- Spatial BDG & Sobolev maximal estimate clause in `RDStateSpace r` (Cerrai, 2003, Thm. 4.2). -/
abbrev CerraiSpatialBdgClause (r : ℕ) (α : ℝ) : Prop :=
  ∃ p_star : ℝ, 2 ≤ p_star ∧
    ∀ p : ℝ, p_star ≤ p → ∀ T : ℝ, 0 < T → ∃ C_cerrai : ℝ, 0 < C_cerrai ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ},
        IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P →
        ∀ {lam : ℝ}, 0 ≤ lam →
        ∀ {Φ Γ : ℝ≥0 → Ω → RDStateSpace r} {M_Φ : Ω → ℝ} {τ : Ω → ℝ≥0},
          IsStronglyProgressiveOn ℱ T.toNNReal Φ →
          IsReactionDiffusionMildConv ℱ P W lam Φ Γ →
          (∀ ω, τ ω ≤ T.toNNReal) →
          (∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
          (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
          (∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ τ ω → ‖Φ s ω‖ ≤ M_Φ ω) →
          Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω))) ^ p) P ∧
          ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω))) ^ p ∂P ≤
            C_cerrai *
              (∫ s in Ioo 0 T, s ^ (-(2 * α + 1 / 2)) * Real.exp (-2 * lam * s)) ^ (p / 2) *
              ∫ ω, M_Φ ω ^ p ∂P

/-- Globally Lipschitz Duhamel-remainder path-law uniqueness clause in `RDStateSpace r`
(Cerrai, 2003, §3 & Da Prato & Zabczyk, 2014, Thm. 7.2). -/
abbrev CerraiLipschitzPathLawUniqueClause {r : ℕ}
    (fn gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) : Prop :=
  ∀ {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : Fin r → ℕ → ℝ≥0 → Ω₁ → ℝ} {W₂ : Fin r → ℕ → ℝ≥0 → Ω₂ → ℝ} {x₀ : RDStateSpace r}
    {X₁ : ℝ≥0 → Ω₁ → RDStateSpace r} {X₂ : ℝ≥0 → Ω₂ → RDStateSpace r}
    (h₁ : IsReactionDiffusionMildSolution ℱ₁ P₁ W₁ fn gn x₀ X₁)
    (h₂ : IsReactionDiffusionMildSolution ℱ₂ P₂ W₂ fn gn x₀ X₂),
    HasSamePathLaw P₁ (fun t ω ↦ X₁ t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
      (IsReactionDiffusionMildSolution.continuous_duhamel h₁)
      P₂ (fun t ω ↦ X₂ t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
      (IsReactionDiffusionMildSolution.continuous_duhamel h₂)

/-- Globally Lipschitz strong feedback coupling and damped mild $H_0$-difference clause in
`RDStateSpace r` (Cerrai, 2003, §3 & Da Prato & Zabczyk, 2014, Thm. 7.2). -/
abbrev CerraiLipschitzFeedbackClause {r : ℕ}
    (fn gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ},
    IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P →
    ∀ (x₀ y₀ : RDStateSpace r) {lam : ℝ}, 0 < lam →
    ∀ {f₀ g₀ h₀ : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
      {k₀ : Fin r → ℝ → unitInterval → ℝ → ℝ}
      {C₂₀ C₃₀ C₄₀ : ℝ} {m₀ : ℕ} {C₅₀ : ℝ} {Z : ℝ≥0 → Ω → RDStateSpace r},
      IsDissipativePolyRDCoeffs f₀ g₀ h₀ k₀ C₂₀ C₃₀ C₄₀ m₀ C₅₀ →
      IsReactionDiffusionMildSolution ℱ P W f₀ g₀ x₀ Z →
      ∀ (T : ℝ≥0),
        ∃ (Xn Yn Γ_diff G_diff : ℝ≥0 → Ω → RDStateSpace r),
          IsReactionDiffusionMildSolution ℱ P W fn gn y₀ Xn ∧
          IsReactionDiffusionFeedbackSolution ℱ P W fn gn
            (fun s ω ↦ lam • (Z s ω - Yn s ω)) y₀ Yn ∧
          IsStronglyProgressiveOn ℱ T G_diff ∧
          (∀ (s : ℝ≥0) ω i ξ, 0 < (s : ℝ) → (G_diff s ω).ofLp i ξ =
            rdNemytskiiEval g₀ (s : ℝ) (Z s ω) i ξ -
              rdNemytskiiEval gn (s : ℝ) (Yn s ω) i ξ) ∧
          IsReactionDiffusionMildConv ℱ P W lam G_diff Γ_diff ∧
          ∀ {τ : Ω → ℝ≥0}, (∀ ω, τ ω ≤ T) →
            (∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
            (∃ Yn_stop : ℝ≥0 → Ω → RDStateSpace r,
              IsReactionDiffusionFeedbackSolution ℱ P W fn gn
                (fun s ω ↦ if s ≤ τ ω then lam • (Z s ω - Yn_stop s ω) else 0) y₀ Yn_stop ∧
              ∀ᵐ ω ∂P, ∀ t ≤ τ ω, Yn_stop t ω = Yn t ω) ∧
            (∀ᵐ ω ∂P, ∀ {B_f : ℝ}, 0 ≤ B_f →
              (∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ τ ω → ∀ i ξ,
                |rdNemytskiiEval f₀ (s : ℝ) (Z s ω) i ξ -
                  rdNemytskiiEval fn (s : ℝ) (Yn s ω) i ξ| ≤ B_f) →
              ∀ t ≤ τ ω, ‖Z t ω - Yn t ω‖ ≤
                Real.exp (-lam * (t : ℝ)) * ‖x₀ - y₀‖ + Real.sqrt r * B_f / lam + ‖Γ_diff t ω‖)

/-- One-way cylindrical Girsanov relative-entropy clause in `RDStateSpace r`
(Da Prato & Zabczyk, 2014, Thm. 10.14; Cerrai, 2003, §3). -/
abbrev CerraiCylindricalGirsanovClause {r : ℕ}
    (fn gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) : Prop :=
  ∀ {c₁ : ℝ}, 0 < c₁ → (∀ i t ξ σ, 0 < t → c₁ ≤ |gn i t ξ σ|) →
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ} {y₀ : RDStateSpace r}
      {Xn Yn fb : ℝ≥0 → Ω → RDStateSpace r} {T : ℝ}, 0 < T →
      ∀ (hX : IsReactionDiffusionMildSolution ℱ P W fn gn y₀ Xn)
        (hY : IsReactionDiffusionFeedbackSolution ℱ P W fn gn fb y₀ Yn),
        IsStronglyProgressiveOn ℱ T.toNNReal fb →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2)
          (Ioo 0 T) volume) →
        Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2) P →
        klDiv
          (pathLawOn T P (fun t ω ↦ Yn t ω - rdHeatSemigroupMap r (t : ℝ) y₀)
            (IsReactionDiffusionFeedbackSolution.continuous_duhamel hY))
          (pathLawOn T P (fun t ω ↦ Xn t ω - rdHeatSemigroupMap r (t : ℝ) y₀)
            (IsReactionDiffusionMildSolution.continuous_duhamel hX)) ≤
          ENNReal.ofReal ((1 / 2) * c₁ ^ (-2 : ℤ) *
            ∫ ω, (∫ s in Ioo 0 T, ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2) ∂P)

/-- Combined globally Lipschitz Duhamel-remainder uniqueness, strong feedback coupling, and
cylindrical Girsanov relative-entropy interface in `RDStateSpace r`. -/
abbrev CerraiLipschitzFeedbackGirsanovClause {r : ℕ}
    (fn gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) : Prop :=
  CerraiLipschitzPathLawUniqueClause.{u, v} fn gn ∧
    CerraiLipschitzFeedbackClause.{u} fn gn ∧
    CerraiCylindricalGirsanovClause.{u} fn gn

end PillarClauses

/-! ### 3. Published Atomic External Pillar Megatheorems -/

section Megatheorems

section HilbertFactorizationTheorems

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- **Da Prato–Zabczyk Singular Mild Stochastic Convolution and Cylindrical BDG Theorem** (Da Prato
& Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ. Press, 2014,
Thm. 4.36, DOI `10.1017/CBO9781107295513`; Da Prato, Kwapień & Zabczyk, "Regularity of solutions
of linear stochastic equations in Hilbert spaces", *Stochastics* 23(1), 1–23, 1987, DOI
`10.1080/17442508708833480`), proved under standard Lean axioms. -/
theorem daPratoZabczyk_singularMildStochasticConv_bdg
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_bdg : ℝ, 0 < C_bdg ∧ SingularMildConvBdgClause.{u, v} hemb p C_bdg := by
  refine ⟨hilbertBdgConst p, hilbertBdgConst_pos p, ?_⟩
  intro Ω mΩ ℱ P β hβ α lam T hα hlam hT Φ M_Φ hprog hsymm hM_nn hM_int hΦ_bd
  obtain ⟨Z, hZp, hZc, hZm, hZl, hZpr, hZb⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg
      hemb hp hβ hα hlam hT hprog hsymm hM_nn hM_int hΦ_bd
  exact ⟨Z, hZp, hZc, hZm, hZl, hZpr,
    (isStronglyProgressiveOn_aestronglyMeasurable_prod hZp).1, hZb⟩

/-- **Da Prato–Zabczyk Stochastic Factorization Theorem** (Da Prato, Kwapień & Zabczyk,
*Stochastics* 23(1), 1–23, 1987, DOI `10.1080/17442508708833480`; Da Prato & Zabczyk,
*Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ. Press, 2014, Thm. 5.10,
DOI `10.1017/CBO9781107295513`), proved under standard Lean axioms. -/
theorem daPratoZabczyk_mildStochasticConv_factorization
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p) :
    MildConvFactorizationClause.{u, v} hemb p := by
  intro Ω mΩ ℱ P β hβ α lam T hadm hlam hT Φ M_Φ Z hprog hsymm hM_nn hM_int hΦ_bd hZp hZc _ _ _ _
  exact mildConvFactorization_of_isStronglyProgressiveOn hemb hp hβ
    (isAdmissibleFactorizationExponent_iff.mp hadm) hlam hT hprog hsymm hM_nn hM_int hΦ_bd
    hZp hZc

end HilbertFactorizationTheorems

section HilbertMegatheorems

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- **Da Prato–Zabczyk Uniform $L^p$ Mild Moment and Factorization Representation Theorem** (Da
Prato & Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ. Press,
2014, Thm. 7.5, DOI `10.1017/CBO9781107295513`; Da Prato, Kwapień & Zabczyk, *Stochastics* 23(1),
1–23, 1987, DOI `10.1080/17442508708833480`), proved under standard Lean axioms. -/
theorem daPratoZabczyk_mildSolution_moment_factorization [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T p : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    (hp : max (2 / η₀) (1 / (1 - ϑ)) < p) :
    MildMomentFactorizationClause.{u, v} hemb ϑ M_g T p := by
  let _ := ‹CompleteSpace H₀›
  exact mildSolution_moment_factorization_of_isSpectralEmbedding.{u, v} hemb hϑ hM hT hp

/-- **Da Prato–Zabczyk Path-Law Uniqueness Theorem for Globally Lipschitz SPDEs** (Da Prato &
Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., 2014, Thm. 7.2, DOI
`10.1017/CBO9781107295513`; Da Prato–Debussche–Temam, *NoDEA* 1(4), 1994, DOI
`10.1007/BF01194987`), reduced to `daPratoZabczyk_lipschitz_strong_wellPosedness`. -/
@[megatheorem_corollary]
theorem daPratoZabczyk_lipschitz_pathLaw_unique [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω₁ : Type v} {Ω₂ : Type w} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {β₁ : ℕ → ℝ≥0 → Ω₁ → ℝ} {β₂ : ℕ → ℝ≥0 → Ω₂ → ℝ} {x₀ : H}
    {X₁ : ℝ≥0 → Ω₁ → H} {X₂ : ℝ≥0 → Ω₂ → H}
    (h₁ : IsBurgersWeakMildSolution ℱ₁ P₁ β₁ b ev
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X₁)
    (h₂ : IsBurgersWeakMildSolution ℱ₂ P₂ β₂ b ev
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X₂) :
    HasSamePathLaw P₁ X₁ (isBurgersWeakMildSolution_iff.mp h₁).2.2.1
      P₂ X₂ (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 :=
  lipschitz_pathLaw_unique_of_strong_wellPosedness.{u, v, w} hemb hϑ hM hL
    hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm h₁ h₂

/-- **Da Prato–Zabczyk Strong Existence and Damped Feedback Variation-of-Constants Theorem** (Da
Prato & Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., 2014, Thm. 7.2, DOI
`10.1017/CBO9781107295513`; Da Prato–Debussche–Temam, *NoDEA* 1(4), 1994, DOI
`10.1007/BF01194987`), reduced to `daPratoZabczyk_lipschitz_strong_wellPosedness`. -/
@[megatheorem_corollary]
theorem daPratoZabczyk_lipschitz_feedback_coupling [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) :
    LipschitzFeedbackCouplingClause.{u, v} hemb ϑ bDrift FDrift σ :=
  lipschitz_feedback_coupling_of_strong_wellPosedness.{u, v} hemb hϑ hM hL
    hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm

/-- **Da Prato–Zabczyk Cylindrical Girsanov Relative-Entropy Theorem** (Da Prato & Zabczyk,
2014, Thm. 10.14, DOI `10.1017/CBO9781107295513`), reduced to
`daPratoZabczyk_lipschitz_strong_wellPosedness`. -/
@[megatheorem_corollary]
theorem daPratoZabczyk_cylindrical_girsanov_klDiv [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L C_inv : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    (hinv : IsRightInvertibleDiffusion ι σ C_inv) :
    CylindricalGirsanovClause.{u, v} hemb ϑ C_inv bDrift FDrift σ :=
  fun hT hX hY hh_prog hh_ae hh_int ↦ cylindrical_girsanov_klDiv_of_strong_wellPosedness.{u, v}
    hemb hϑ hM hL hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm hinv hT hX hY hh_prog hh_ae
    hh_int

/-- **Da Prato–Zabczyk Time-Homogeneous Markov Semigroup Theorem from Unique-in-Law Solutions**
(Da Prato & Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ.
Press, 2014, Thm. 9.14, DOI `10.1017/CBO9781107295513`; Da Prato & Zabczyk, *Ergodicity for
Infinite Dimensional Systems*, Cambridge Univ. Press, 1996, DOI `10.1017/CBO9780511662829`). -/
megatheorem daPratoZabczyk_markovSemigroup_of_unique_law [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g)
    {bDrift FDrift : H → H} {σ : H → (H₀ →L[ℝ] H)}
    (hb_cont : Continuous bDrift) (hF_cont : Continuous FDrift) (hσ_cont : Continuous σ)
    (hb : HasLinearGrowth M_g (fun _ ↦ bDrift)) (hF : HasLinearGrowth M_g (fun _ ↦ FDrift))
    (hσ : HasLinearGrowth M_g (fun _ ↦ σ)) (hsymm : ∀ x, IsSymmetricOnBasis b e₀ (σ x)) :
    MarkovSemigroupOfUniqueLawClause.{u, v, w} hemb ϑ bDrift FDrift σ

/-- **Gątarek–Gołdys Weak Mild Existence Theorem for Parabolic SPDEs** (Gątarek & Gołdys,
*Stochastics and Stochastic Reports* 46(1–2), 41–51, 1994, Thm. 2, DOI
`10.1080/17442509408833868`; Da Prato & Zabczyk, 2nd ed., 2014, Ch. 8, Thm. 8.2, DOI
`10.1017/CBO9781107295513`), reduced to `gatarekGoldys_burgers_weak_existence`. -/
@[megatheorem_corollary]
theorem gatarekGoldys_parabolic_weak_existence [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {M_g : ℝ} (hM : 0 < M_g)
    {bDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_cont : ∀ t > 0, Continuous (bDrift t)) (hσ_cont : ∀ t > 0, Continuous (σ t))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hσ : HasLinearGrowth M_g σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) (x₀ : H) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
      @IsWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ bDrift σ x₀ X :=
  parabolic_weak_existence_of_burgers.{u} hemb hM hb_cont hσ_cont hb_meas hσ_meas hb hσ hsymm x₀

/-- **Gątarek–Gołdys Tight Galerkin Weak-Limit Passage Theorem** (Gątarek & Gołdys, *Stochastics
and Stochastic Reports* 46(1–2), 1994, §§2–3, DOI `10.1080/17442509408833868`; Da Prato–Debussche–
Temam, *NoDEA* 1(4), 1994, DOI `10.1007/BF01194987`; Da Prato & Zabczyk, 2nd ed., 2014, Ch. 8,
Thm. 8.2, DOI `10.1017/CBO9781107295513`), reduced to `gatarekGoldys_burgers_weak_existence`. -/
@[megatheorem_corollary]
theorem gatarekGoldys_tight_galerkin_burgers_limit [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_cont : ∀ t > 0, Continuous (bDrift t)) (hF_cont : ∀ t > 0, Continuous (FDrift t))
    (hσ_cont : ∀ t > 0, Continuous (σ t))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ) (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    (x₀ : H) :
    TightGalerkinBurgersLimitClause.{u} hemb ϑ bDrift FDrift σ x₀ :=
  tight_galerkin_burgers_limit_of_weak_existence.{u} hemb hϑ hM hb_cont hF_cont hσ_cont
    hb_meas hF_meas hσ_meas hb hF hσ hsymm x₀

end HilbertMegatheorems

section CerraiMegatheorems

/-- **Cerrai Spatial BDG and Sobolev Maximal Theorem in $C([0, 1]; \mathbb{R}^r)$** (S. Cerrai,
"Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz reaction term",
*Probab. Theory Relat. Fields* 125(2), 271–304, 2003, Thm. 4.2, DOI `10.1007/s00440-002-0230-6`;
Cerrai, *Second Order PDE's in Finite and Infinite Dimension*, Springer, 2001, DOI
`10.1007/b80743`), proved under standard Lean axioms. -/
theorem cerrai_reactionDiffusion_spatial_bdg {r : ℕ} (hr : 0 < r) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) (1 / 4)) :
    CerraiSpatialBdgClause.{u} r α :=
  rdMildConv_spatial_bdg.{u} hr hα

/-- **Cerrai Uniform $L^p(H_0)$ Supremum-Moment Bound for Dissipative Polynomial Systems** (Cerrai,
"Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz reaction term",
*Probab. Theory Relat. Fields* 125(2), 271–304, 2003, Lem. 5.4, DOI `10.1007/s00440-002-0230-6`;
Cerrai, *Second Order PDE's in Finite and Infinite Dimension*, Springer, 2001, DOI
`10.1007/b80743`), proved under standard Lean axioms via `cerrai_reactionDiffusion_spatial_bdg`. -/
theorem cerrai_reactionDiffusion_uniform_moment {r : ℕ} (hr : 0 < r)
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ T p : ℝ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hm : 1 ≤ m) (hC₅ : 0 < C₅)
    (hT : 0 < T) (hp : 1 ≤ p) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
        {k : Fin r → ℝ → unitInterval → ℝ → ℝ},
        IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅ →
        IsLocallyLipschitzRDCoeffs f g →
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
          {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ} {x₀ : RDStateSpace r}
          {X : ℝ≥0 → Ω → RDStateSpace r},
          IsReactionDiffusionMildSolution ℱ P W f g x₀ X →
          Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p) P ∧
          ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p ∂P ≤
            C_mom * (1 + ‖x₀‖) ^ p :=
  cerrai_rd_uniform_moment_of_spatial_bdg.{u} hr hC₂ hC₃ hC₄ hm hC₅ hT hp
    (cerrai_reactionDiffusion_spatial_bdg.{u} hr (by norm_num))

/-- **Reaction–Diffusion Weak (Martingale) Mild Existence for Dissipative Polynomial Systems**
(S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
reaction term", *Probab. Theory Relat. Fields* 125(2), 271–304, 2003, Thm. 4.2, Prop. 5.3, Lem.
5.4 & §5, DOI `10.1007/s00440-002-0230-6`; D. Gątarek & B. Gołdys, "On weak solutions of stochastic
equations in Hilbert spaces", *Stochastics and Stochastic Reports* 46(1–2), 41–51, 1994, Thm. 2,
DOI `10.1080/17442509408833868`; S. Peszat, *Stochastics and Stochastic Reports* 55(3–4), 167–193,
1995; G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
Univ. Press, 2014, Ch. 8, Thm. 8.2, DOI `10.1017/CBO9781107295513`): applies to Borel
measurable-in-$t$ Carathéodory coefficients and continuous bounded non-Lipschitz noise. -/
megatheorem cerrai_reactionDiffusion_weak_existence {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (x₀ : RDStateSpace r) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (W : Fin r → ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → RDStateSpace r),
      @IsReactionDiffusionMildSolution Ω mΩ r ℱ P W f g x₀ X

/-- **Globally Lipschitz Duhamel-Remainder Path-Law Uniqueness in $C([0, 1]; \mathbb{R}^r)$**
(Cerrai, *Probab. Theory Relat. Fields* 125(2), 271–304, 2003, §3, DOI
`10.1007/s00440-002-0230-6`; Cerrai & Röckner, *Ann. Probab.* 32(1B), 1100–1139, 2004, DOI
`10.1214/aop/1079021473`; Da Prato & Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd
ed., Cambridge Univ. Press, 2014, Thm. 7.2, DOI `10.1017/CBO9781107295513`), reduced to
`daPratoZabczyk_lipschitz_pathLaw_unique`. -/
@[megatheorem_corollary]
theorem cerrai_reactionDiffusion_lipschitz_pathLaw_unique {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L) :
    CerraiLipschitzPathLawUniqueClause.{u, v} fn gn := by
  intro Ω₁ Ω₂ m₁ m₂ ℱ₁ ℱ₂ P₁ P₂ W₁ W₂ x₀ X₁ X₂ h₁ h₂
  let _ : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
  have : BorelSpace (RDL2Space r) := ⟨rfl⟩
  exact rd_lipschitz_pathLaw_unique_of_hilbert hdiss hlip h₁ h₂ fun hMg hLh hbM hσM hbg hσg hbL
      hσL hsymm hU₁ hU₂ ↦ daPratoZabczyk_lipschitz_pathLaw_unique (ϑ := 1 / 2) (FDrift := 0)
    (isSpectralEmbedding_rdDirichlet (isDissipativePolyRDCoeffs_iff.mp hdiss).1) (by norm_num)
    hMg hLh hbM measurable_const hσM hbg (hasLinearGrowth_iff.mpr ⟨hMg, fun _ _ _ ↦
      norm_zero.trans_le (by positivity)⟩) hσg hbL (isGloballyLipschitzInState_iff.mpr ⟨hLh,
      fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity⟩) hσL hsymm
    ((isWeakMildSolution_iff_burgers_zero _).mp hU₁)
    ((isWeakMildSolution_iff_burgers_zero _).mp hU₂)

/-- **Globally Lipschitz Strong Feedback Coupling in $C([0, 1]; \mathbb{R}^r)$** (Cerrai,
*Probab. Theory Relat. Fields* 125(2), 271–304, 2003, §3, DOI `10.1007/s00440-002-0230-6`;
Cerrai & Röckner, *Ann. Probab.* 32(1B), 1100–1139, 2004, DOI `10.1214/aop/1079021473`; Da Prato
& Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ. Press, 2014,
Thm. 7.2, DOI `10.1017/CBO9781107295513`). -/
megatheorem cerrai_reactionDiffusion_lipschitz_feedback {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L) :
    CerraiLipschitzFeedbackClause.{u} fn gn

/-- **Cylindrical Girsanov Relative-Entropy Bound in $C([0, 1]; \mathbb{R}^r)$** (Da Prato &
Zabczyk, 2014, Thm. 10.14, DOI `10.1017/CBO9781107295513`; Cerrai, 2003, §3, DOI
`10.1007/s00440-002-0230-6`), reduced to `daPratoZabczyk_lipschitz_strong_wellPosedness`. -/
@[megatheorem_corollary]
theorem cerrai_reactionDiffusion_cylindrical_girsanov {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L) :
    CerraiCylindricalGirsanovClause.{u} fn gn := by
  intro c₁ hc₁ hgn_lb Ω mΩ ℱ P W y₀ Xn Yn fb T hT hX hY hfb_prog hfb_ae hfb_int
  let hr := (isDissipativePolyRDCoeffs_iff.mp hdiss).1; let hemb := isSpectralEmbedding_rdSine r hr
  let _ : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
  have _ : BorelSpace (RDL2Space r) := ⟨rfl⟩
  obtain ⟨M_g, hM_pos, hL, hb_mg, hσ_mg, hbL, hσL⟩ := rdL2_lipschitz_growth_bounds hdiss hlip
  have hF_mg : HasLinearGrowth M_g (0 : ℝ → RDL2Space r → RDL2Space r) := hasLinearGrowth_iff.mpr
    ⟨hM_pos, fun _ _ _ ↦ by simp only [Pi.zero_apply, norm_zero]; positivity⟩
  have hFL := (isGloballyLipschitzInState_iff (f := (0 : ℝ → RDL2Space r → RDL2Space r))).mpr
    ⟨hL, fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity⟩
  have hbm := measurable_uncurry_rdL2Drift hdiss hlip
  have hσm := measurable_rdL2Diffusion_apply hdiss hlip
  have hsy := isSymmetricOnBasis_rdL2Diffusion hdiss
  have hY' := isReactionDiffusionFeedbackSolution_iff.mp hY
  have hX' := isReactionDiffusionFeedbackSolution_iff.mp (isReactionDiffusionMildSolution_iff.mp hX)
  have hβ := isNormalCylindricalBrownian_rdBrownianNat hr hY'.1; have := hβ.isProbabilityMeasure
  let h : ℝ≥0 → Ω → RDL2Space r := fun s ω ↦ rdEmbedL2 r (fb s ω)
  have hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h := fun t ht ↦
    (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hfb_prog t ht)
  obtain ⟨_, _, hwp⟩ := daPratoZabczyk_lipschitz_strong_wellPosedness.{0, u} hemb
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) hM_pos hL hbm measurable_const hσm hb_mg hF_mg
    hσ_mg hbL hFL hσL hsy (rdEmbedL2 r y₀)
  choose Y_N hY_N using fun N : ℕ ↦ (hwp hβ).2 (L_g := 0) (p := 6) le_rfl (by norm_num)
    (g := fun s ω _ ↦ rdTruncFeedback T N h s ω)
    (fun _ R ↦ isStronglyProgressiveOn_rdTruncFeedback hT.le N hh_prog R) (fun _ _ _ _ ↦ by simp)
    ⟨fun _ _ ↦ (N : ℝ), fun s ω _ ↦ by simpa using norm_rdTruncFeedback_le T N _ s ω,
      fun _ _ ↦ ⟨fun _ ↦ (N : ℝ), fun _ ↦ Nat.cast_nonneg N, integrable_const _,
        Eventually.of_forall fun _ _ _ ↦ le_rfl⟩⟩
  obtain ⟨I_Y, hI_Y, hmild_Y⟩ :=
    rdEmbedL2_reactionDiffusionFeedbackSolution_ae_forall_Icc hdiss hlip hT hfb_prog hfb_ae hY
  have hlim := klDiv_duhamel_le_of_truncated_klDiv hr hT hM_pos.le hbm (hasLinearGrowth_iff.mp
    hb_mg).2 hbL hσm hσL hsy (fun t ↦ (hX'.2.1 t).mono (ℱ.le t)) (fun t ↦ (hY'.2.1 t).mono (ℱ.le t))
    hX'.2.2.2.2.1 hY'.2.2.2.2.1 hX'.2.2.1 hh_prog hfb_ae (isSemilinearFeedbackMildSolutionOn_iff.mpr
    ⟨hβ, fun t ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hY'.2.1 t), hY'.2.2.1, I_Y, hI_Y,
      fun t ht ↦ hmild_Y.mono fun ω hω ↦ by simpa [Real.toNNReal_coe] using hω t ⟨t.2, ht⟩⟩)
    (fun N ↦ let h' := isFeedbackBurgersMildSolution_iff.mp (hY_N N);
      let ⟨I_N, hI_N, hm_N⟩ := h'.2.2.2; isSemilinearFeedbackMildSolutionOn_iff.mpr
      ⟨h'.1, h'.2.1, h'.2.2.1, I_N, hI_N, fun t _ ↦ (hm_N t).mono fun ω hω ↦ by
        simpa only [Pi.zero_apply, ← Pi.zero_def, burgersConvOp_zero_fun, add_zero] using hω⟩)
  refine ge_of_tendsto (f := fun n : ℕ ↦ ENNReal.ofReal ((1 / 2) * (c₁⁻¹ + 1 / ((n : ℝ) + 1)) ^ 2 *
      ∫ ω, (∫ s in Ioo 0 T, ‖h s.toNNReal ω‖ ^ 2) ∂P))
    (by rw [show c₁ ^ (-2 : ℤ) = (c₁⁻¹) ^ 2 by rw [zpow_neg, inv_pow]; norm_cast]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds.mul
          ((show Tendsto (fun n : ℕ ↦ c₁⁻¹ + 1 / ((n : ℝ) + 1)) atTop (𝓝 c₁⁻¹) by
            simpa only [add_zero, one_div] using tendsto_const_nhds.add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).pow 2)).mul tendsto_const_nhds))
    (Eventually.of_forall fun n ↦ hlim.trans <| Filter.liminf_le_of_le (by isBoundedDefault)
      fun b hb ↦ hb.exists.elim fun N hN ↦ by
        obtain ⟨hN_ae, hN_int⟩ := integrable_rdTruncFeedback_sq (P := P) hT.le N hh_prog
        exact hN.trans ((daPratoZabczyk_cylindrical_girsanov_klDiv.{0, u} hemb
          (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) hM_pos hL hbm measurable_const hσm hb_mg hF_mg
          hσ_mg hbL hFL hσL hsy (isRightInvertibleDiffusion_rdL2Diffusion hdiss hlip hc₁ hgn_lb
            (by positivity)) hT (isBurgersWeakMildSolution_rdEmbedL2 hdiss hlip
            (isReactionDiffusionMildSolution_iff.mp hX)) (hY_N N)
          (isStronglyProgressiveOn_rdTruncFeedback hT.le N hh_prog T.toNNReal) hN_ae hN_int).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (integral_mono_ae hN_int hfb_int
            ((hN_ae.and hfb_ae).mono fun ω ⟨h1, h2⟩ ↦ setIntegral_mono_on h1 h2 measurableSet_Ioo
              fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                (norm_rdTruncFeedback_le_norm T N h _ _) 2)) (by positivity)))))
end CerraiMegatheorems
end Megatheorems
/-! ### 4. Standard `@[megatheorem_corollary]` Projections -/
section Corollaries
section HilbertFactorizationCorollaries
variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
/-- Singular mild stochastic convolution existence and BDG $L^p$ estimate (standard Lean axioms). -/
theorem exists_singularMildStochasticConv_bdg
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_bdg : ℝ, 0 < C_bdg ∧ SingularMildConvBdgClause.{u, v} hemb p C_bdg :=
  daPratoZabczyk_singularMildStochasticConv_bdg.{u, v} hemb hp
/-- Continuous mild stochastic convolution, factorization & stopping localization. -/
theorem exists_mildStochasticConv_factorization_stop
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_bdg : ℝ, 0 < C_bdg ∧ MildConvFactorizationStopClause.{u, v} hemb p C_bdg := by
  obtain ⟨C_bdg, hC, hsing⟩ := daPratoZabczyk_singularMildStochasticConv_bdg.{u, v} hemb hp
  refine ⟨C_bdg, hC, ?_⟩
  intro Ω mΩ ℱ P β hβ α lam T hadm hlam hT Φ M_Φ hprog hsymm hM_nn hM_int hΦ_bd
  refine ⟨?_, fun hτ_le hτ_meas hΓ hIτ ↦
    IsMildStochasticConv.ae_eq_stopped hβ hT hτ_le hτ_meas hΓ hIτ⟩
  have hα := isAdmissibleFactorizationExponent_iff.mp hadm
  obtain ⟨Z, hZp, hZc, hZm, hZl, hZpr, hZpm, hZb⟩ := hsing hβ
    ⟨(div_pos zero_lt_one (by linarith)).trans hα.1, hα.2⟩ hlam hT hprog hsymm hM_nn hM_int hΦ_bd
  obtain ⟨I, hIc, hIf⟩ := daPratoZabczyk_mildStochasticConv_factorization.{u, v} hemb hp hβ hadm
    hlam hT hprog hsymm hM_nn hM_int hΦ_bd hZp hZc hZm hZl hZpr hZpm
  exact ⟨I, Z, hIc, hZp, hZc, hZm, hZl, hZpr, hZpm, hIf,
    fun t ht ↦ ⟨(hZb t ht).2.1, (hZb t ht).2.2⟩⟩
end HilbertFactorizationCorollaries
section HilbertCorollaries
variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- Uniform $L^p$ moment bound and compact factorization for Burgers weak mild solutions. -/
theorem weakMildSolution_moment_and_factorization [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T p : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    (hp : max (2 / η₀) (1 / (1 - ϑ)) < p) :
    MildMomentFactorizationClause.{u, v} hemb ϑ M_g T p :=
  daPratoZabczyk_mildSolution_moment_factorization.{u, v} hemb hϑ hM hT hp

/-- Uniqueness in path law for globally Lipschitz Burgers-type spectral SPDEs. -/
@[megatheorem_corollary]
theorem hasSamePathLaw_of_lipschitz_burgers [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {ϑ M_g L : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω₁ : Type v} {Ω₂ : Type w} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {β₁ : ℕ → ℝ≥0 → Ω₁ → ℝ} {β₂ : ℕ → ℝ≥0 → Ω₂ → ℝ} {x₀ : H}
    {X₁ : ℝ≥0 → Ω₁ → H} {X₂ : ℝ≥0 → Ω₂ → H}
    (h₁ : IsBurgersWeakMildSolution ℱ₁ P₁ β₁ b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₁)
    (h₂ : IsBurgersWeakMildSolution ℱ₂ P₂ β₂ b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ x₀ X₂) :
    HasSamePathLaw P₁ X₁ (isBurgersWeakMildSolution_iff.mp h₁).2.2.1
      P₂ X₂ (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 :=
  daPratoZabczyk_lipschitz_pathLaw_unique.{u, v, w} hemb hϑ hM hL hb_meas hF_meas hσ_meas
    hb hF hσ hbL hFL hσL hsymm h₁ h₂

/-- Strong existence of unperturbed, feedback, and stopped-feedback Lipschitz solutions. -/
@[megatheorem_corollary]
theorem exists_feedbackBurgersMildSolution_of_lipschitz [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {ϑ M_g L : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) :
    LipschitzFeedbackCouplingClause.{u, v} hemb ϑ bDrift FDrift σ :=
  daPratoZabczyk_lipschitz_feedback_coupling.{u, v} hemb hϑ hM hL hb_meas hF_meas hσ_meas
    hb hF hσ hbL hFL hσL hsymm

/-- One-way cylindrical Girsanov relative-entropy bound under `IsRightInvertibleDiffusion`. -/
@[megatheorem_corollary]
theorem klDiv_pathLawOn_le_of_girsanov [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {ϑ M_g L C_inv : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    (hinv : IsRightInvertibleDiffusion ι σ C_inv) :
    CylindricalGirsanovClause.{u, v} hemb ϑ C_inv bDrift FDrift σ :=
  daPratoZabczyk_cylindrical_girsanov_klDiv.{u, v} hemb hϑ hM hL hb_meas hF_meas hσ_meas
    hb hF hσ hbL hFL hσL hsymm hinv
/-- Time-homogeneous Markov semigroup from unique-in-law weak mild solutions. -/
@[megatheorem_corollary]
theorem exists_markovSemigroup_of_unique_law_burgers [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g)
    {bDrift FDrift : H → H} {σ : H → (H₀ →L[ℝ] H)}
    (hb_cont : Continuous bDrift) (hF_cont : Continuous FDrift) (hσ_cont : Continuous σ)
    (hb : HasLinearGrowth M_g (fun _ ↦ bDrift)) (hF : HasLinearGrowth M_g (fun _ ↦ FDrift))
    (hσ : HasLinearGrowth M_g (fun _ ↦ σ)) (hsymm : ∀ x, IsSymmetricOnBasis b e₀ (σ x)) :
    MarkovSemigroupOfUniqueLawClause.{u, v, w} hemb ϑ bDrift FDrift σ :=
  daPratoZabczyk_markovSemigroup_of_unique_law.{u, v, w} hemb hϑ hM hb_cont hF_cont hσ_cont
    hb hF hσ hsymm
/-- Gątarek–Gołdys weak mild existence for continuous linear-growth parabolic SPDEs. -/
@[megatheorem_corollary]
theorem exists_isWeakMildSolution_of_continuous [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {M_g : ℝ} (hM : 0 < M_g)
    {bDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_cont : ∀ t > 0, Continuous (bDrift t)) (hσ_cont : ∀ t > 0, Continuous (σ t))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hσ : HasLinearGrowth M_g σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) (x₀ : H) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → H),
      @IsWeakMildSolution Ω H H₀ mΩ _ _ _ _ _ ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ bDrift σ x₀ X :=
  gatarekGoldys_parabolic_weak_existence.{u} hemb hM hb_cont hσ_cont hb_meas hσ_meas hb hσ hsymm x₀
/-- Gątarek–Gołdys weak-limit passage for tight Galerkin-truncated Burgers SPDE sequences
(Gątarek & Gołdys, 1994; Da Prato, Debussche & Temam, 1994; Da Prato & Zabczyk, 2014). -/
@[megatheorem_corollary]
theorem exists_isBurgersWeakMildSolution_of_tight_galerkin [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {ϑ M_g : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_cont : ∀ t > 0, Continuous (bDrift t)) (hF_cont : ∀ t > 0, Continuous (FDrift t))
    (hσ_cont : ∀ t > 0, Continuous (σ t))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ) (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    (x₀ : H) :
    TightGalerkinBurgersLimitClause.{u} hemb ϑ bDrift FDrift σ x₀ :=
  gatarekGoldys_tight_galerkin_burgers_limit.{u} hemb hϑ hM hb_cont hF_cont hσ_cont
    hb_meas hF_meas hσ_meas hb hF hσ hsymm x₀

end HilbertCorollaries
section CerraiCorollaries
/-- Cerrai's spatial BDG and Sobolev embedding maximal estimate in `RDStateSpace r`
(proved under standard Lean axioms). -/
theorem cerrai_damped_conv_spatial_bdg {r : ℕ} (hr : 0 < r) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) (1 / 4)) : CerraiSpatialBdgClause.{u} r α :=
  cerrai_reactionDiffusion_spatial_bdg.{u} hr hα
/-- Cerrai Lemma 5.4 uniform $L^p(H_0)$ supremum-moment bound for locally Lipschitz dissipative
polynomial 1D Dirichlet reaction–diffusion SPDEs (proved under standard Lean axioms). -/
theorem cerrai_uniform_moment_bound {r : ℕ} (hr : 0 < r)
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ T p : ℝ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hm : 1 ≤ m) (hC₅ : 0 < C₅)
    (hT : 0 < T) (hp : 1 ≤ p) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
        {k : Fin r → ℝ → unitInterval → ℝ → ℝ},
        IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅ →
        IsLocallyLipschitzRDCoeffs f g →
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
          {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ} {x₀ : RDStateSpace r}
          {X : ℝ≥0 → Ω → RDStateSpace r},
          IsReactionDiffusionMildSolution ℱ P W f g x₀ X →
          Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p) P ∧
          ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p ∂P ≤
            C_mom * (1 + ‖x₀‖) ^ p :=
  cerrai_reactionDiffusion_uniform_moment.{u} hr hC₂ hC₃ hC₄ hm hC₅ hT hp
/-- Weak (martingale) mild existence in `RDStateSpace r` for dissipative polynomial 1D Dirichlet
reaction–diffusion SPDEs with continuous non-Lipschitz diffusion and Borel measurable-in-$t$
coefficients (Cerrai, 2003; Gątarek & Gołdys, 1994; Peszat, 1995; Da Prato & Zabczyk, 2014). -/
@[megatheorem_corollary]
theorem cerrai_exists_reactionDiffusion_weak_solution {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (x₀ : RDStateSpace r) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (W : Fin r → ℕ → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → RDStateSpace r),
      @IsReactionDiffusionMildSolution Ω mΩ r ℱ P W f g x₀ X :=
  cerrai_reactionDiffusion_weak_existence hdiss x₀
/-- Globally Lipschitz Duhamel-remainder uniqueness, strong feedback coupling, and cylindrical
Girsanov relative-entropy bound in `RDStateSpace r`. -/
@[megatheorem_corollary]
theorem cerrai_lipschitz_feedback_and_girsanov {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L) :
    CerraiLipschitzFeedbackGirsanovClause.{u, v} fn gn :=
  ⟨cerrai_reactionDiffusion_lipschitz_pathLaw_unique.{u, v} hdiss hlip,
    cerrai_reactionDiffusion_lipschitz_feedback.{u} hdiss hlip,
    cerrai_reactionDiffusion_cylindrical_girsanov.{u} hdiss hlip⟩
end CerraiCorollaries
end Corollaries
/-! ### 5. Non-Degenerate Joint-Hypothesis Witness -/
section Witness

/-- Non-degenerate joint-hypothesis witness for `SingularMildConvBdgClause` and
`MildConvFactorizationClause` on $\ell^2(\mathbb{N}, \mathbb{R})$ with $\lambda_k = ((k+1)\pi)^2$,
rank-one $\Phi = \langle b_0, \cdot \rangle b_0$, $p = 8$, $\alpha = 1/5$, $T = 1$, and $Z, I$. -/
private theorem exists_nondeg_singularConv_factorization_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ) (I Z : ℝ≥0 → Ω → H),
      let Φ : ℝ≥0 → Ω → (H →L[ℝ] H) := fun _ _ ↦ (innerSL ℝ (b 0)).smulRight (b 0)
      let M_Φ : Ω → ℝ := fun _ ↦ 1
      IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2) (ContinuousLinearMap.id ℝ H) b 1 ∧
      IsAdmissibleFactorizationExponent 8 (1 / 2) (1 / 5) ∧ IsNormalCylindricalBrownian ℱ β P ∧
      (∀ j : ℕ, IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal (fun s ω ↦ Φ s ω (b j))) ∧
      (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ 1 → IsSymmetricOnBasis b b (Φ s ω)) ∧
      (∀ ω, 0 ≤ M_Φ ω) ∧ Integrable (fun ω ↦ M_Φ ω ^ (8 : ℝ)) P ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) 1, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) ∧ (∀ ω, ‖Φ 1 ω‖ = 1) ∧
      IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal Z ∧
      @IsMildStochasticConv Ω H H mΩ _ _ _ _ _ ℱ P β b ev b 0
        (fun s ω ↦ if (s : ℝ) ≤ 1 then Φ s ω else 0) I := by
  intro H b ev; obtain ⟨Ω, mΩ, hnt, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : MeasurableSpace Ω := mΩ; have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hemb : IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2) (ContinuousLinearMap.id ℝ H) b 1 :=
    isSpectralEmbedding_iff.mpr ⟨hasSpectralSummabilityGap_dirichletLaplacian,
      Function.injective_id, zero_lt_one, fun _ ↦ rfl, fun k ↦ (b.orthonormal.1 k).le⟩
  have hadm : IsAdmissibleFactorizationExponent 8 (1 / 2) (1 / 5) := ⟨by norm_num, by norm_num⟩
  have hnorm0 : ‖(innerSL ℝ (b 0)).smulRight (b 0)‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, b.orthonormal.1 0, mul_one]
  have hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal
      (fun _ _ ↦ ((innerSL ℝ (b 0)).smulRight (b 0) : H →L[ℝ] H) (b j)) :=
    fun _ ↦ isStronglyProgressiveOn_const ℱ (1 : ℝ).toNNReal _
  have hsymm : ∀ (s : ℝ≥0) (_ : Ω), 0 < (s : ℝ) → (s : ℝ) ≤ 1 →
      IsSymmetricOnBasis b b ((innerSL ℝ (b 0)).smulRight (b 0)) := fun _ _ _ _ ↦
    isSymmetricOnBasis_iff.mpr fun j k ↦ by
      simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm (b 0) (b j), mul_comm]
  have hbd : ∀ᵐ _ : Ω ∂P, ∀ s ∈ Ioc (0 : ℝ) 1, ‖(innerSL ℝ (b 0)).smulRight (b 0)‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun _ _ _ ↦ hnorm0.le
  obtain ⟨_, _, hfac⟩ :=
    exists_mildStochasticConv_factorization_stop hemb (by norm_num : (2 : ℝ) ≤ 8)
  obtain ⟨⟨I, Z, hIc, hZp, _⟩, _⟩ :=
    hfac hβ hadm le_rfl zero_lt_one hprog hsymm (fun _ ↦ zero_le_one) (integrable_const _) hbd
  exact ⟨Ω, mΩ, hnt, ℱ, P, β, I, Z, hemb, hadm, hβ, hprog, hsymm, fun _ ↦ zero_le_one,
    integrable_const _, hbd, fun _ ↦ hnorm0, hZp, hIc⟩
end Witness
end PaperLib.ProbabilityTheory
