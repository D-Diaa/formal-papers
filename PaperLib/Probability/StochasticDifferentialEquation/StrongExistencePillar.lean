module

public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution

import PaperLib.Probability.SDE.LanWuExistence
import PaperLib.Probability.SDE.StrongSolutionMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strong SDE Existence under Local Weak Monotonicity and Yamada–Watanabe Path Maps

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) two canonical theorems for multidimensional Carathéodory Itô stochastic differential
equations on $[0, T]$:

1. **Lan–Wu Strong SDE Existence** (`ProbabilityTheory.lan_wu_exists_caratheodoryStrongSDE`,
   Lan & Wu 2014, *Stochastic Process. Appl.* 124(12), 4030–4049, Theorem 1.1): existence of a
   global sample-continuous strong solution under Carathéodory regularity, local ball
   integrability, local weak monotonicity (Osgood modulus), and a coercive $C^2$ Lyapunov bound,
   proved in `PaperLib.Probability.SDE.LanWuExistence`.
2. **Yamada–Watanabe Strong Solution Map**
   (`ProbabilityTheory.yamada_watanabe_exists_strongSolutionMap`, Yamada & Watanabe 1971,
   *J. Math. Kyoto Univ.* 11, 155–167, Theorem 1 & Corollary 3; Ikeda & Watanabe 1989,
   *Stochastic Differential Equations and Diffusion Processes*, 2nd ed., Ch. IV, Theorem 1.1):
   existence of a universal Borel measurable path map
   $\Gamma : C([0, T], \mathbb{R}^m) \to C([0, T], \mathbb{R}^d)$ representing every strong
   solution as $X|_{[0, T]} = \Gamma(B|_{[0, T]})$ almost surely whenever strong existence and
   pathwise uniqueness hold, proved in
   `PaperLib.Probability.SDE.StrongSolutionMap`.

Combining these theorems with `IsCaratheodoryStrongSDE.toControlled_of_girsanov` yields the
Girsanov-shifted controlled SDE representation `exists_controlledCaratheodorySDE_eq_solutionMap`.
We also prove two base-case and sharpness theorems: the unconditional zero-coefficient
representation `exists_strongSolutionMap_of_zero_coeff` and the non-Osgood Peano branching
sharpness theorem `exists_ne_caratheodoryStrongSDE_two_mul_sqrt`.

## Main declarations

* `ProbabilityTheory.continuousSampleRestriction`
* `ProbabilityTheory.lan_wu_exists_caratheodoryStrongSDE`
* `ProbabilityTheory.yamada_watanabe_exists_strongSolutionMap`
* `ProbabilityTheory.exists_controlledCaratheodorySDE_eq_solutionMap`
* `ProbabilityTheory.exists_strongSolutionMap_of_zero_coeff`
* `ProbabilityTheory.exists_ne_caratheodoryStrongSDE_two_mul_sqrt`
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-- Restriction $\omega \mapsto X(\cdot, \omega)|_{[0, T]} \in C([0, T], \mathbb{R}^d)$ of an
everywhere sample-continuous process. -/
def continuousSampleRestriction {Ω : Type*} {d : ℕ} (T : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : ∀ ω : Ω, Continuous (fun t ↦ X t ω)) (ω : Ω) :
    C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ X t.1 ω, (hX ω).comp continuous_subtype_val⟩

@[simp]
lemma continuousSampleRestriction_apply {Ω : Type*} {d : ℕ} (T : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : ∀ ω : Ω, Continuous (fun t ↦ X t ω)) (ω : Ω) (t : Set.Icc (0 : ℝ≥0) T) :
    continuousSampleRestriction T X hX ω t = X t.1 ω := by rfl

lemma measurable_continuousSampleRestriction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ ω : Ω, Continuous (fun t ↦ X t ω)) :
    Measurable (continuousSampleRestriction T X hX_cont) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, measurable_iff_comap_le]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
  intro t
  rw [← measurable_iff_comap_le]
  exact (hX_ad t.1).mono (ℱ.le t.1) le_rfl

/-! ### 1. Strong Existence and Universal Measurable Solution Map Theorems -/

/-- **Lan–Wu Multidimensional Strong SDE Existence under Local Weak Monotonicity and Coercive
Lyapunov Bounds** (G. Lan and J.-L. Wu, *New sufficient conditions of existence, moment estimations
and non-confluence for SDEs with non-Lipschitzian coefficients*, Stochastic Process. Appl. 124
(2014), no. 12, 4030–4049, Theorem 1.1): on any filtered probability space satisfying the usual
conditions carrying a continuous $m$-dimensional Brownian motion $B$, every Carathéodory SDE on
$[0, T]$ satisfying local ball integrability, local weak monotonicity with an Osgood modulus, and a
coercive $C^2$ Lyapunov generator bound admits a strong continuous solution. -/
theorem lan_wu_exists_caratheodoryStrongSDE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P)
    {d m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {g f : ℝ≥0 → ℝ} {ε₀ : ℝ} {ηMod : ℝ → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (hmono : HasLocalWeakMonotonicity T b σ g ε₀ ηMod)
    (hlyap : HasCoerciveLyapunovBound T b σ f V γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsCaratheodoryStrongSDE ℱ P B hB T b σ x₀ X :=
  PaperLib.ProbabilityTheory.exists_caratheodoryStrongSDE_of_localWeakMonotonicity
    hℱ hB hB_cont hreg hball hmono hlyap x₀

/-- **Yamada–Watanabe Universal Measurable Strong Solution Map** (T. Yamada and S. Watanabe,
*On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11
(1971), 155–167, Theorem 1 and Corollary 3; N. Ikeda and S. Watanabe, *Stochastic Differential
Equations and Diffusion Processes*, 2nd ed., North-Holland, Amsterdam, 1989, Chapter IV,
Theorem 1.1): whenever a Carathéodory SDE on $[0, T]$ with locally integrable ball suprema enjoys
strong existence and pathwise uniqueness on every filtered Brownian probability space satisfying
the usual conditions, there exists a Borel measurable solution map
$\Gamma : C([0, T], \mathbb{R}^m) \to C([0, T], \mathbb{R}^d)$ such that on every such space, any
strong solution satisfies $X|_{[0, T]} = \Gamma(B|_{[0, T]})$ almost surely. -/
theorem yamada_watanabe_exists_strongSolutionMap.{u}
    {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (hexists : ∀ {Ω₀ : Type u} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
      {P₀ : Measure Ω₀} {B₀ : Fin m → ℝ≥0 → Ω₀ → ℝ}
      (_ : SatisfiesUsualConditions ℱ₀ P₀)
      (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
      (_ : ∀ k : Fin m, ∀ᵐ ω ∂P₀, Continuous (fun t ↦ B₀ k t ω)),
      ∃ X₀ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d),
        IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₀)
    (hunique : ∀ {Ω₀ : Type u} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
      {P₀ : Measure Ω₀} {B₀ : Fin m → ℝ≥0 → Ω₀ → ℝ}
      (_ : SatisfiesUsualConditions ℱ₀ P₀)
      (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
      (_ : ∀ k : Fin m, ∀ᵐ ω ∂P₀, Continuous (fun t ↦ B₀ k t ω))
      {X₁ X₂ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
      IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₁ →
      IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₂ →
      ∀ᵐ ω ∂P₀, ∀ t ≤ T, X₁ t ω = X₂ t ω) :
    ∃ Γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) →
        C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)),
      Measurable Γ ∧
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {B : Fin m → ℝ≥0 → Ω → ℝ}
        (_ : SatisfiesUsualConditions ℱ P)
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_ : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
        (hX : IsCaratheodoryStrongSDE ℱ P B hB T b σ x₀ X),
        ∀ᵐ ω ∂P,
          continuousSampleRestriction T X hX.continuous_paths ω =
            Γ (continuousPathOnIcc T B ω) :=
  PaperLib.ProbabilityTheory.exists_strongSolutionMap_of_strongExistence_pathwiseUniqueness.{u}
    hreg hball hexists hunique

/-! ### 2. Controlled SDE Yamada–Watanabe–Girsanov Corollary -/

/-- **Controlled SDE Existence and Shifted Yamada–Watanabe Representation**: under the hypotheses
of `lan_wu_exists_caratheodoryStrongSDE` and universal pathwise uniqueness, there exists a Borel
measurable map $\Gamma : C([0, T], \mathbb{R}^m) \to C([0, T], \mathbb{R}^d)$ representing every
uncontrolled strong solution as $X|_{[0, T]} = \Gamma(B|_{[0, T]})$ $P$-almost surely, and for
every bounded-energy predictable control $v$ on $[0, T]$, there exists a strong solution $Y$ of
the controlled SDE satisfying
$Y|_{[0, T]} = \Gamma(B|_{[0, T]} + \int_0^\cdot v(s)\,\mathrm{d}s)$ $P$-almost surely. -/
theorem exists_controlledCaratheodorySDE_eq_solutionMap.{u}
    {d m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {g f : ℝ≥0 → ℝ} {ε₀ : ℝ} {ηMod : ℝ → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R : ℝ, 0 < R → IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (hmono : HasLocalWeakMonotonicity T b σ g ε₀ ηMod)
    (hlyap : HasCoerciveLyapunovBound T b σ f V γ)
    (hunique : ∀ {Ω₀ : Type u} {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
      {P₀ : Measure Ω₀} {B₀ : Fin m → ℝ≥0 → Ω₀ → ℝ}
      (_ : SatisfiesUsualConditions ℱ₀ P₀)
      (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
      (_ : ∀ k : Fin m, ∀ᵐ ω ∂P₀, Continuous (fun t ↦ B₀ k t ω))
      {X₁ X₂ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
      IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₁ →
      IsCaratheodoryStrongSDE ℱ₀ P₀ B₀ hB₀ T b σ x₀ X₂ →
      ∀ᵐ ω ∂P₀, ∀ t ≤ T, X₁ t ω = X₂ t ω) :
    ∃ Γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) →
        C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)),
      Measurable Γ ∧
      (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {B : Fin m → ℝ≥0 → Ω → ℝ}
        (_ : SatisfiesUsualConditions ℱ P)
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_ : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
        (hX : IsCaratheodoryStrongSDE ℱ P B hB T b σ x₀ X),
        ∀ᵐ ω ∂P,
          continuousSampleRestriction T X hX.continuous_paths ω =
            Γ (continuousPathOnIcc T B ω)) ∧
      (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {B : Fin m → ℝ≥0 → Ω → ℝ}
        (_ : SatisfiesUsualConditions ℱ P)
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_ : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
        {N : ℝ} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
        (_ : IsBoundedPredictableControl ℱ P m T N v),
        ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
          (hY : IsControlledCaratheodorySDE ℱ P B hB T b σ x₀ v Y),
          ∀ᵐ ω ∂P,
            continuousSampleRestriction T Y hY.continuous_paths ω =
              Γ (continuousPathOnIcc T
                (fun k ↦ girsanovDrift (B k)
                  (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω)) := by
  obtain ⟨Γ, hΓ_meas, hΓ_rep⟩ := yamada_watanabe_exists_strongSolutionMap.{u} hreg hball
    (fun hℱ₀ hB₀ hB₀_cont ↦
      lan_wu_exists_caratheodoryStrongSDE hℱ₀ hB₀ hB₀_cont hreg hball hmono hlyap x₀)
    hunique
  refine ⟨Γ, hΓ_meas, hΓ_rep, ?_⟩
  intro Ω mΩ ℱ P B hℱ hB hB_cont N v hv
  obtain ⟨hProbQ, hQP, hPQ, hBv, hBv_cont, htransfer⟩ :=
    IsCaratheodoryStrongSDE.toControlled_of_girsanov hB hB_cont hreg hball hv
  have hℱQ : SatisfiesUsualConditions ℱ
      (girsanovMeasure P
        (indepStochasticExp hB (fun k s ω ↦ if s ≤ T then -v s ω k else 0)) T) :=
    ⟨hℱ.isRightContinuous, fun N_null hN ↦ hℱ.measurableSet_of_null (hPQ hN)⟩
  obtain ⟨Y, hY_Q⟩ :=
    lan_wu_exists_caratheodoryStrongSDE hℱQ hBv hBv_cont hreg hball hmono hlyap x₀
  have hY_ctrl : IsControlledCaratheodorySDE ℱ P B hB T b σ x₀ v Y := htransfer Y hY_Q
  have hY_rep_Q := hΓ_rep hℱQ hBv hBv_cont hY_Q
  exact ⟨Y, hY_ctrl, hPQ hY_rep_Q⟩

/-! ### 3. Unmarked Base-Case and Non-Osgood Sharpness Theorems (Standard Lean Axioms) -/

/-- **Unconditional Zero-Coefficient Yamada–Watanabe Map**: for identically zero drift and
dispersion, the constant path map $\Gamma(w) \equiv x_0$ is Borel measurable and represents every
strong solution on $[0, T]$ almost surely. -/
theorem exists_strongSolutionMap_of_zero_coeff {d m : ℕ} (T : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ Γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) →
        C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin d)),
      Measurable Γ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {B : Fin m → ℝ≥0 → Ω → ℝ}
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_ : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
        (hX : IsCaratheodoryStrongSDE ℱ P B hB T (fun _ _ ↦ 0) (fun _ _ ↦ 0) x₀ X),
        ∀ᵐ ω ∂P,
          continuousSampleRestriction T X hX.continuous_paths ω =
            Γ (continuousPathOnIcc T B ω) := by
  refine ⟨fun _ ↦ ContinuousMap.const _ x₀, measurable_const, ?_⟩
  intro Ω mΩ ℱ P B hB hB_cont X hX
  have hzero (k : Fin m) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral 0 ≡ᵐ[P] 0 :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hB_cont k)
  filter_upwards [hX.ae_eq, ae_all_iff.mpr hzero] with ω heq h0
  ext t i
  have h1 := heq t.1 t.2.2 i
  have hfn (k : Fin m) :
      (fun s (_ : Ω) ↦ if s ≤ T then (0 : Matrix (Fin d) (Fin m) ℝ) i k else 0) = 0 := by
    ext s ω'; simp
  have hsum_zero : (∑ k : Fin m,
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ if s ≤ T then (0 : Matrix (Fin d) (Fin m) ℝ) i k else 0) t.1 ω) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hfn k]
    exact h0 k t.1
  rw [hsum_zero] at h1
  simpa using h1

/-- **Peano Branching Non-Uniqueness Sharpness Counterexample**: when the Osgood weak-monotonicity
hypothesis is dropped, the continuous Carathéodory drift $b(s, x) = 2\sqrt{|x|}$ with $\sigma = 0$
and $x_0 = 0$ on $[0, 1]$ admits two strong solutions $X^{(0)}_t = 0$ and $X^{(1)}_t = t^2$ with
$X^{(0)}_1 \ne X^{(1)}_1$ everywhere, so no single function $\Gamma(B|_{[0, 1]})$ can equal both
solutions almost surely. -/
theorem exists_ne_caratheodoryStrongSDE_two_mul_sqrt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin 1 → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) :
    let b : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 (fun i ↦ 2 * Real.sqrt |x i|)
    let σ : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun t _ ↦ WithLp.toLp 2 (fun _ ↦ (t : ℝ) ^ 2)
    IsCaratheodoryCoeff 1 b σ ∧
    IsCaratheodoryStrongSDE ℱ P B hB 1 b σ 0 X₀ ∧
    IsCaratheodoryStrongSDE ℱ P B hB 1 b σ 0 X₁ ∧
    (¬ ∃ Γ : C(Set.Icc (0 : ℝ≥0) 1, EuclideanSpace ℝ (Fin 1)) →
        C(Set.Icc (0 : ℝ≥0) 1, EuclideanSpace ℝ (Fin 1)),
      (∀ᵐ ω ∂P, continuousSampleRestriction 1 X₀ (fun _ ↦ continuous_const) ω =
        Γ (continuousPathOnIcc 1 B ω)) ∧
      (∀ᵐ ω ∂P, continuousSampleRestriction 1 X₁
        (fun _ ↦ (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun _ ↦ NNReal.continuous_coe.pow 2)) ω =
        Γ (continuousPathOnIcc 1 B ω))) := by
  intro b σ X₀ X₁
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hcb : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ b 0 x) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ continuous_const.mul
        (Real.continuous_sqrt.comp ((EuclideanSpace.proj i).continuous.abs)))
  have hreg : IsCaratheodoryCoeff 1 b σ :=
    ⟨hcb.measurable.comp measurable_snd, measurable_const,
      fun _ _ ↦ hcb, fun _ _ ↦ continuous_const⟩
  have h0_ito : (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral 0 ≡ᵐ[P] 0 :=
    (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral_zero_indist (hB_cont 0)
  have hsig_zero (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) :
      LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ if s ≤ (1 : ℝ≥0) then σ s (Y s ω) 0 0 else 0) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hzero_lbi : LocallyBrownianIntegrable ℱ P 0 :=
      ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ by
        rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]; exact MemLp.zero⟩
    have heq : (fun s ω ↦ if s ≤ (1 : ℝ≥0) then σ s (Y s ω) 0 0 else 0) = 0 := by
      ext s ω; simp [σ]
    rwa [heq]
  have hX₀ : IsCaratheodoryStrongSDE ℱ P B hB 1 b σ 0 X₀ := by
    refine ⟨fun _ ↦ measurable_const, fun _ ↦ continuous_const,
      .of_forall fun _ ↦ ?_, fun i k ↦ by fin_cases i; fin_cases k; exact hsig_zero X₀, ?_⟩
    · simp [b, X₀]
    · filter_upwards [h0_ito] with ω h0 t _ i
      fin_cases i
      dsimp only
      have hfn : (fun s (ω' : Ω) ↦ if s ≤ (1 : ℝ≥0) then σ s (X₀ s ω') 0 0 else 0) = 0 := by
        ext s ω'; simp [σ]
      simp [X₀, b, hfn, h0 t]
  have hX₁_cont : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ X₁ t ω) := fun _ ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ NNReal.continuous_coe.pow 2)
  have hX₁ : IsCaratheodoryStrongSDE ℱ P B hB 1 b σ 0 X₁ := by
    refine ⟨fun _ ↦ measurable_const, hX₁_cont, .of_forall fun ω ↦ ?_,
      fun i k ↦ by fin_cases i; fin_cases k; exact hsig_zero X₁, ?_⟩
    · exact (hcb.comp (hX₁_cont ω)).continuousOn.integrableOn_compact isCompact_Icc
    · filter_upwards [h0_ito] with ω h0 t _ i
      fin_cases i
      dsimp only
      have hfn : (fun s (ω' : Ω) ↦ if s ≤ (1 : ℝ≥0) then σ s (X₁ s ω') 0 0 else 0) = 0 := by
        ext s ω'; simp [σ]
      have hint_eq : ∫ s in Set.Icc (0 : ℝ≥0) t, b s (X₁ s ω) 0 ∂nnvolume = (t : ℝ) ^ 2 := by
        have hcongr : ∫ s in Set.Icc (0 : ℝ≥0) t, b s (X₁ s ω) 0 ∂nnvolume =
            ∫ s in Set.Icc (0 : ℝ≥0) t, (2 * (s : ℝ)) ∂nnvolume := by
          refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
          simp only [b, X₁, abs_pow, Real.sqrt_sq (abs_nonneg (s : ℝ))]
          rw [abs_of_nonneg (NNReal.coe_nonneg s)]
        rw [hcongr]
        have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
          NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
        have hmap_int :=
          hemb.setIntegral_map (μ := nnvolume) (fun r : ℝ ↦ 2 * r) (Set.Icc 0 (t : ℝ))
        have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc 0 (t : ℝ) = Set.Icc 0 t := by
          ext q
          simp
        have hinter : Set.Icc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Icc 0 (t : ℝ) :=
          Set.inter_eq_left.mpr fun _ hr ↦ hr.1
        rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc, hinter, hpre] at hmap_int
        rw [← hmap_int, ← restrict_Ioc_eq_restrict_Icc,
          ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
        have hder : ∀ r ∈ Set.uIcc (0 : ℝ) (t : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r :=
          fun r _ ↦ by simpa using hasDerivAt_pow 2 r
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((continuous_const.mul continuous_id).intervalIntegrable 0 (t : ℝ))]
        ring
      simp [X₁, hfn, h0 t, hint_eq]
  refine ⟨hreg, hX₀, hX₁, ?_⟩
  rintro ⟨Γ, h0_rep, h1_rep⟩
  obtain ⟨ω, hω0, hω1⟩ := (h0_rep.and h1_rep).exists
  have heq : continuousSampleRestriction 1 X₀ (fun _ ↦ continuous_const) ω =
      continuousSampleRestriction 1 X₁ hX₁_cont ω := hω0.trans hω1.symm
  have hval0 : continuousSampleRestriction 1 X₀ (fun _ ↦ continuous_const) ω
      ⟨1, ⟨zero_le, le_rfl⟩⟩ 0 = 0 := by rfl
  have hval1 : continuousSampleRestriction 1 X₁ hX₁_cont ω
      ⟨1, ⟨zero_le, le_rfl⟩⟩ 0 = 1 := by simp [continuousSampleRestriction, X₁]
  rw [heq] at hval0
  linarith

end ProbabilityTheory
