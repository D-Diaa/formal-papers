module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.VariationalSPDE.EnergyStability

import PaperLib.Probability.VariationalSPDE.DifferenceEnergy
import PaperLib.Probability.VariationalSPDE.VariationalExistence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Krylov–Rozovskii and Liu–Röckner Variational SPDE Well-Posedness

Canonical well-posedness pillars, global consequences, concrete SPDE instantiations, and
unconditional base cases under standard Lean axioms and hypothesis-sharpness counterexamples for
coercive-monotone
variational SPDEs on a separable Gelfand triple $V \hookrightarrow H \hookrightarrow V^*$:

1. **Canonical Krylov–Rozovskii / Liu–Röckner pillars (`megatheorem`)**:
   - `ProbabilityTheory.exists_isVariationalSPDESolution` (Krylov–Rozovskii 1979;
     Prévôt–Röckner 2007 / Liu–Röckner 2015, Theorem 4.2.4): existence of a variational SPDE
     solution `(u, X)` on `[0, T]` for every `ℱ 0`-strongly measurable `X₀ ∈ L^2(P; H)`.
   - `ProbabilityTheory.IsVariationalSPDESolution.hasVariationalDifferenceEnergy`
     (Krylov–Rozovskii 1979, Theorem 3.2; Liu–Röckner 2015, Theorem 4.2.5): two-solution
     difference variational Itô energy identity `HasVariationalDifferenceEnergy` on `[0, T]`.
2. **Under standard Lean axioms, cubic Allen–Cahn admissibility bridge**:
   `ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_cubicAllenCahn` on any complete real
   Hilbert space `H` with `p = 4`, `θ = κ > 0`, and constant Hilbert–Schmidt diffusion `B₀`.
3. **Global well-posedness and concrete SPDE consequences (`@[megatheorem_corollary]`)**:
   unconditional $L^2(\Omega; H)$ continuous dependence, pathwise indistinguishability of `X` and
   `(dt|_{[0, T]} ⊗ P)`-a.e. uniqueness of `u`, global existence-and-uniqueness with Grönwall
   $H$-energy and $V$-dissipation bounds, literal Liu–Röckner sublinear dual-growth
   well-posedness, Gårding affine-drift + additive-noise well-posedness, and defocusing cubic
   Allen–Cahn SPDE well-posedness.
4. **Unmarked (under standard Lean axioms) base-case witnesses and sharpness counterexamples**:
   damped linear evolution on any complete Hilbert space and concretely on
   `EuclideanSpace ℝ (Fin 2)` (with two distinct non-constant solutions and exact difference
   energy), stationary restoring-drift realization with a non-identity weighted diagonal embedding,
   finite-time superlinear blowup non-existence for $A(v) = v^3$ on $\mathbb{R}$, and failure of
   coercive-monotone admissibility for $A(v) = v^3$.

## Main declarations

* `ProbabilityTheory.exists_isVariationalSPDESolution`,
  `ProbabilityTheory.IsVariationalSPDESolution.hasVariationalDifferenceEnergy`
* `ProbabilityTheory.IsStronglyProgressiveOn.hilbertSchmidtNorm_sq`,
  `ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_cubicAllenCahn`
* `ProbabilityTheory.IsVariationalSPDESolution.continuous_dependence_of_coerciveMonotone`,
  `ProbabilityTheory.IsVariationalSPDESolution.pathwise_unique_of_coerciveMonotone`,
  `ProbabilityTheory.exists_unique_isVariationalSPDESolution`,
  `ProbabilityTheory.exists_unique_isVariationalSPDESolution_sublinear`,
  `ProbabilityTheory.exists_unique_isVariationalSPDESolution_affine`,
  `ProbabilityTheory.exists_unique_isVariationalSPDESolution_cubicAllenCahn`
* `ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_dampedLinear`,
  `ProbabilityTheory.isVariationalSPDESolution_dampedLinear`,
  `ProbabilityTheory.hasVariationalDifferenceEnergy_dampedLinear`,
  `ProbabilityTheory.exists_dampedLinear_wellPosedness_baseCase_finTwo`,
  `ProbabilityTheory.exists_stationary_baseCase_weightedDiag`,
  `ProbabilityTheory.not_exists_isVariationalSPDESolution_superlinear_blowup`,
  `ProbabilityTheory.not_isCoerciveMonotoneVariationalSPDE_cubic_antidissipative`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

/-! ### Canonical Krylov–Rozovskii and Liu–Röckner well-posedness pillars -/

section CanonicalMegatheorems

/-- **Krylov–Rozovskii Variational SPDE Existence** (Krylov–Rozovskii 1979; Prévôt–Röckner 2007,
Theorem 4.2.4; Liu–Röckner 2015, Theorem 4.2.4): on a separable Gelfand triple
`ι : V →L[ℝ] H` with separable complete Hilbert driver space `U` and orthonormal basis `e`, every
coercive-monotone admissible variational SPDE on `[0, T]` with `ℱ 0`-strongly measurable initial
datum `X₀ ∈ L^2(P; H)` admits a variational SPDE solution `(u, X)`. -/
theorem exists_isVariationalSPDESolution.{uΩ, uκ, uU, uV, uH}
    {Ω : Type uΩ} {κ : Type uκ} {U : Type uU} {V : Type uV} {H : Type uH}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (u : ℝ≥0 → Ω → V) (X : ℝ≥0 → Ω → H),
      IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X :=
  exists_isVariationalSPDESolution_proof e hadm hX₀_meas hX₀_lp

/-- **Krylov–Rozovskii and Liu–Röckner Two-Solution Variational Itô Difference Energy**
(Krylov–Rozovskii 1979, Theorem 3.2; Liu–Röckner 2015, Theorem 4.2.5): under coercive-monotone
admissibility on a separable Gelfand triple, any two variational SPDE solutions `(u₁, X₁)` and
`(u₂, X₂)` with `ℱ 0`-strongly measurable `L^2(P; H)` initial data satisfy
`ProbabilityTheory.HasVariationalDifferenceEnergy` on `[0, T]`. -/
theorem IsVariationalSPDESolution.hasVariationalDifferenceEnergy.{uΩ, uκ, uU, uV, uH}
    {Ω : Type uΩ} {κ : Type uκ} {U : Type uU} {V : Type uV} {H : Type uH}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p : ℝ} {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hsol₁ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₁ u₁ X₁)
    (hsol₂ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₂ u₂ X₂)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀₁_meas : StronglyMeasurable[ℱ 0] X₀₁) (hX₀₁_lp : MemLp X₀₁ 2 P)
    (hX₀₂_meas : StronglyMeasurable[ℱ 0] X₀₂) (hX₀₂_lp : MemLp X₀₂ 2 P) :
    HasVariationalDifferenceEnergy ℱ P β e T A B X₀₁ X₀₂ u₁ u₂ X₁ X₂ := by
  have _ : CompleteSpace V ∧ StronglyMeasurable[ℱ 0] X₀₁ ∧ MemLp X₀₁ 2 P ∧
      StronglyMeasurable[ℱ 0] X₀₂ ∧ MemLp X₀₂ 2 P :=
    ⟨inferInstance, hX₀₁_meas, hX₀₁_lp, hX₀₂_meas, hX₀₂_lp⟩
  exact hsol₁.hasVariationalDifferenceEnergy_of_coerciveMonotone hsol₂ hadm

end CanonicalMegatheorems

/-! ### standard Lean axioms Hilbert–Schmidt progressivity and cubic Allen–Cahn admissibility
bridges -/

section CubicAllenCahnBridge

/-- For a strongly progressive Hilbert–Schmidt operator process `Φ` on `[0, T]` with separable
complete Hilbert source `U` and complete Hilbert target `H`, the squared Hilbert–Schmidt norm
`(t, ω) ↦ (Φ t ω).hilbertSchmidtNorm ^ 2` is strongly progressive on `[0, T]`. -/
theorem IsStronglyProgressiveOn.hilbertSchmidtNorm_sq {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ : IsStronglyProgressiveOn ℱ T Φ) (e : HilbertBasis κ ℝ U)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ (Φ t ω).hilbertSchmidtNorm ^ 2) := by
  have : Countable κ :=
    Pairwise.countable_of_isOpen_disjoint (s := fun k : κ ↦ Metric.ball (e k) (1 / 2))
      (fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
        have hsq : ‖e i - e j‖ ^ 2 = 2 := by
          rw [norm_sub_sq_real, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]; ring
        have hlt : ‖e i - e j‖ < 1 := by
          rw [← dist_eq_norm]
          linarith [dist_triangle_left (e i) (e j) x, Metric.mem_ball.mp hxi,
            Metric.mem_ball.mp hxj]
        nlinarith [norm_nonneg (e i - e j)])
      (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  intro t ht
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hsum : ∀ s : Finset κ, StronglyMeasurable[m]
      (fun p : Set.Iic t × Ω ↦ ∑ k ∈ s, ‖Φ p.1 p.2 (e k)‖ ^ 2) := fun s ↦
    Finset.stronglyMeasurable_fun_sum s fun k _ ↦
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
        ((ContinuousLinearMap.apply ℝ H (e k)).continuous.comp_stronglyMeasurable (hΦ t ht))
  refine @stronglyMeasurable_of_tendsto (Set.Iic t × Ω) ℝ (Finset κ) m _ _ atTop _ _
    (fun s p ↦ ∑ k ∈ s, ‖Φ p.1 p.2 (e k)‖ ^ 2) _ hsum ?_
  rw [tendsto_pi_nhds]
  intro p
  have hhs := hΦ_hs p.1 (p.1.2.trans ht) p.2
  dsimp only
  rw [← hhs.tsum_norm_sq_apply e]
  exact (hhs.summable_norm_sq_apply e).hasSum

/-- **Defocusing cubic Allen–Cahn SPDE admissibility (under standard Lean axioms)**: on any
complete real Hilbert
space `H` with `ι = id`, `κ > 0`, and constant Hilbert–Schmidt diffusion `B₀ : U →L[ℝ] H`, the
cubic Allen–Cahn pair `(cubicAllenCahnDrift lam kap, const B₀)` satisfies
`ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE` on `[0, T]` with `p = 4`, `θ = kap`, and
`K = max 0 (2 * lam)`. -/
theorem isCoerciveMonotoneVariationalSPDE_cubicAllenCahn {Ω κ U H : Type*}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (T : ℝ≥0) (lam : ℝ) {kap : ℝ} (hkap : 0 < kap)
    {B₀ : U →L[ℝ] H} (hB₀ : B₀.IsHilbertSchmidt) :
    IsCoerciveMonotoneVariationalSPDE ℱ P β T (ContinuousLinearMap.id ℝ H)
      (fun _ _ v ↦ cubicAllenCahnDrift lam kap v) (fun _ _ _ ↦ B₀) 4 kap (max 0 (2 * lam))
      (2 ^ ((4 : ℝ) / 3) * (|kap| + |lam|) ^ ((4 : ℝ) / 3))
      (fun _ _ ↦ B₀.hilbertSchmidtNorm ^ 2 + kap +
        2 ^ ((4 : ℝ) / 3) * |lam| ^ ((4 : ℝ) / 3)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let μT := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  have hsub := isCoerciveMonotoneVariationalSPDE_sublinear
    (ι := ContinuousLinearMap.id ℝ H)
    (A := fun (_ : ℝ≥0) (_ : Ω) v ↦ cubicAllenCahnDrift lam kap v)
    (B := fun (_ : ℝ≥0) (_ : Ω) (_ : H) ↦ B₀)
    (p := 4) (c := 2 * lam) (c₁ := 2 * lam) (c₂ := kap) (c₃ := |kap| + |lam|)
    (g := fun _ _ ↦ B₀.hilbertSchmidtNorm ^ 2 + kap) (h := fun _ _ ↦ |lam|)
    hβ Function.injective_id Function.surjective_id.denseRange
    surjective_inclusionInDoubleDual_hilbert (by norm_num) hkap (by positivity)
    (fun v w ↦ isStronglyProgressiveOn_const ℱ T _) (fun _ ↦ isStronglyProgressiveOn_const ℱ T B₀)
    (fun _ _ _ _ ↦ hB₀) (isStronglyProgressiveOn_const ℱ T _) (memLp_const _)
    (isStronglyProgressiveOn_const ℱ T _) (memLp_const _)
    (fun _ _ _ ↦ isHemicontinuous_cubicAllenCahnDrift lam kap)
    (fun _ _ _ u v ↦ (isVariationalMonotone_cubicAllenCahnDrift_const hkap.le hB₀).2 u v)
    (fun _ _ _ u ↦ by
      linarith [(isVariationalCoercive_cubicAllenCahnDrift_const (lam := lam)
        hkap hB₀).coercive_bound u])
    (fun _ _ _ u ↦ by
      rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      linarith [norm_cubicAllenCahnDrift_le lam kap u])
  have hq : (4 : ℝ) / (4 - 1) = 4 / 3 := by norm_num
  have hpos : 0 ≤ B₀.hilbertSchmidtNorm ^ 2 + kap := by positivity
  simpa only [hq, max_self, abs_of_nonneg hpos, abs_abs] using hsub

end CubicAllenCahnBridge

/-! ### Global well-posedness and concrete SPDE consequences -/

section WellPosednessCorollaries

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {ι : V →L[ℝ] H}
  {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}

/-- **Unconditional $L^2(\Omega; H)$ continuous dependence on initial data**: under
coercive-monotone admissibility, any two variational SPDE solutions `(u₁, X₁)` and `(u₂, X₂)`
with `ℱ 0`-strongly measurable `L^2(P; H)` initial data satisfy
`E[‖X₁ t - X₂ t‖^2] ≤ E[‖X₀₁ - X₀₂‖^2] * exp (K * t)` for all `t ≤ T`. -/
theorem IsVariationalSPDESolution.continuous_dependence_of_coerciveMonotone
    {e : HilbertBasis κ ℝ U} {p : ℝ}
    {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hsol₁ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₁ u₁ X₁)
    (hsol₂ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₂ u₂ X₂)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀₁_meas : StronglyMeasurable[ℱ 0] X₀₁) (hX₀₁_lp : MemLp X₀₁ 2 P)
    (hX₀₂_meas : StronglyMeasurable[ℱ 0] X₀₂) (hX₀₂_lp : MemLp X₀₂ 2 P)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂P ≤
      (∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂P) * Real.exp (K * (t : ℝ)) :=
  hsol₁.continuous_dependence_norm_sq hsol₂ hadm hX₀₁_lp hX₀₂_lp
    (hsol₁.hasVariationalDifferenceEnergy hsol₂ hadm hX₀₁_meas hX₀₁_lp hX₀₂_meas hX₀₂_lp) ht

/-- **Unconditional pathwise indistinguishability and product-a.e. uniqueness**: under
coercive-monotone admissibility, any two variational SPDE solutions with `P`-a.e. equal
`ℱ 0`-strongly measurable `L^2(P; H)` initial data satisfy `X₁ t ω = X₂ t ω` for all `t ≤ T`
`P`-almost surely and `u₁ = u₂` `(dt|_{[0, T]} ⊗ P)`-almost everywhere. -/
theorem IsVariationalSPDESolution.pathwise_unique_of_coerciveMonotone
    {e : HilbertBasis κ ℝ U} {p : ℝ}
    {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hsol₁ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₁ u₁ X₁)
    (hsol₂ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₂ u₂ X₂)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀₁_meas : StronglyMeasurable[ℱ 0] X₀₁) (hX₀₁_lp : MemLp X₀₁ 2 P)
    (hX₀₂_meas : StronglyMeasurable[ℱ 0] X₀₂) (hX₀₂_lp : MemLp X₀₂ 2 P)
    (hX₀_eq : X₀₁ =ᵐ[P] X₀₂) :
    (∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
      (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
        u₁ q.1.toNNReal q.2 = u₂ q.1.toNNReal q.2) := by
  have hdiff :=
    hsol₁.hasVariationalDifferenceEnergy hsol₂ hadm hX₀₁_meas hX₀₁_lp hX₀₂_meas hX₀₂_lp
  exact ⟨hsol₁.pathwise_unique_X hsol₂ hadm hX₀₁_lp hX₀₂_lp hX₀_eq hdiff,
    hsol₁.ae_prod_unique_u hsol₂ hadm hX₀₁_lp hX₀₂_lp hX₀_eq hdiff⟩

/-- **Global Krylov–Rozovskii well-posedness and a priori energy bounds**: every coercive-monotone
admissible variational SPDE on `[0, T]` with `ℱ 0`-strongly measurable `X₀ ∈ L^2(P; H)` admits a
variational solution `(u, X)` satisfying both Grönwall $H$-energy and integrated $V$-dissipation
bounds, unique up to pathwise indistinguishability of `X` and `(dt|_{[0, T]} ⊗ P)`-a.e. equality
of `u`. -/
theorem exists_unique_isVariationalSPDESolution (e : HilbertBasis κ ℝ U)
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (u : ℝ≥0 → Ω → V) (X : ℝ≥0 → Ω → H),
      IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X ∧
      (∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
        ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) *
          Real.exp (K * (t : ℝ))) ∧
      (θ * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P ≤
        ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) *
          (1 + K * (T : ℝ) * Real.exp (K * (T : ℝ)))) ∧
      ∀ {X₀' : Ω → H} {u' : ℝ≥0 → Ω → V} {X' : ℝ≥0 → Ω → H},
        StronglyMeasurable[ℱ 0] X₀' → MemLp X₀' 2 P → X₀' =ᵐ[P] X₀ →
        IsVariationalSPDESolution ℱ P β e T ι A B p X₀' u' X' →
        (∀ᵐ ω ∂P, ∀ t ≤ T, X' t ω = X t ω) ∧
        (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
          u' q.1.toNNReal q.2 = u q.1.toNNReal q.2) := by
  obtain ⟨u, X, hsol⟩ := exists_isVariationalSPDESolution e hadm hX₀_meas hX₀_lp
  exact ⟨u, X, hsol, fun _ ht ↦ hsol.integral_energy_le_gronwall hadm hX₀_lp ht,
    hsol.integral_V_energy_le_gronwall hadm hX₀_lp,
    fun hX₀'_m hX₀'_lp hEq hsol' ↦
      hsol'.pathwise_unique_of_coerciveMonotone hsol hadm hX₀'_m hX₀'_lp hX₀_meas hX₀_lp hEq⟩

/-- **Literal Liu–Röckner signed-coefficient sublinear dual-growth well-posedness**: under the
hypotheses of `ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_sublinear`, every
`ℱ 0`-strongly measurable `X₀ ∈ L^2(P; H)` admits a unique variational SPDE solution `(u, X)` on
`[0, T]` with `u ∈ L^p([0, T] × Ω; V)` and `X ∈ L^2([0, T] × Ω; H)`. -/
theorem exists_unique_isVariationalSPDESolution_sublinear (e : HilbertBasis κ ℝ U)
    (hβ : IsNormalCylindricalBrownian ℱ β P) (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι)
    (hV_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {p c c₁ c₂ c₃ : ℝ} (hp : 1 < p) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) {g h : ℝ≥0 → Ω → ℝ}
    (hA_prog : ∀ v w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω v w))
    (hB_prog : ∀ v : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω v))
    (hB_hs : ∀ t ≤ T, ∀ ω, ∀ v : V, (B t ω v).IsHilbertSchmidt)
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_lp : MemLp (fun q : ℝ × Ω ↦ g q.1.toNNReal q.2) 1
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P))
    (hh_prog : IsStronglyProgressiveOn ℱ T h)
    (hh_lp : MemLp (fun q : ℝ × Ω ↦ h q.1.toNNReal q.2) (ENNReal.ofReal (p / (p - 1)))
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P))
    (hH1 : ∀ t ≤ T, ∀ ω, IsHemicontinuous (A t ω))
    (hH2 : ∀ t ≤ T, ∀ ω, ∀ u v : V,
      2 * (A t ω u - A t ω v) (u - v) + (B t ω u - B t ω v).hilbertSchmidtNorm ^ 2 ≤
        c * ‖ι (u - v)‖ ^ 2)
    (hH3 : ∀ t ≤ T, ∀ ω, ∀ u : V,
      2 * A t ω u u + (B t ω u).hilbertSchmidtNorm ^ 2 ≤
        c₁ * ‖ι u‖ ^ 2 - c₂ * ‖u‖ ^ p + g t ω)
    (hH4 : ∀ t ≤ T, ∀ ω, ∀ u : V, ‖A t ω u‖ ≤ h t ω + c₃ * ‖u‖ ^ (p - 1))
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (u : ℝ≥0 → Ω → V) (X : ℝ≥0 → Ω → H),
      IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X ∧
      MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) (ENNReal.ofReal p)
        ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) ∧
      MemLp (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2) 2
        ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) ∧
      ∀ {X₀' : Ω → H} {u' : ℝ≥0 → Ω → V} {X' : ℝ≥0 → Ω → H},
        StronglyMeasurable[ℱ 0] X₀' → MemLp X₀' 2 P → X₀' =ᵐ[P] X₀ →
        IsVariationalSPDESolution ℱ P β e T ι A B p X₀' u' X' →
        (∀ᵐ ω ∂P, ∀ t ≤ T, X' t ω = X t ω) ∧
        (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
          u' q.1.toNNReal q.2 = u q.1.toNNReal q.2) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hadm := isCoerciveMonotoneVariationalSPDE_sublinear hβ hι_inj hι_dense hV_refl
    hp hc₂ hc₃ hA_prog hB_prog hB_hs hg_prog hg_lp hh_prog hh_lp hH1 hH2 hH3 hH4
  obtain ⟨u, X, hsol, _, _, huniq⟩ :=
    exists_unique_isVariationalSPDESolution e hadm hX₀_meas hX₀_lp
  exact ⟨u, X, hsol, hsol.memLp_prod_u hp, hsol.memLp_prod_X, huniq⟩

/-- **Gårding affine-drift and additive-noise SPDE well-posedness**: under the hypotheses of
`ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_affine` (with squared Hilbert–Schmidt norm
progressivity derived automatically via `IsStronglyProgressiveOn.hilbertSchmidtNorm_sq`), every
`ℱ 0`-strongly measurable `X₀ ∈ L^2(P; H)` admits a unique variational SPDE solution `(u, X)` on
`[0, T]` obeying the explicit `exp ((2 * μ_L + 1) * t)` energy bound. -/
theorem exists_unique_isVariationalSPDESolution_affine (e : HilbertBasis κ ℝ U)
    (hβ : IsNormalCylindricalBrownian ℱ β P) (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι)
    (hV_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {L : V →L[ℝ] StrongDual ℝ V} {θ_L μ_L : ℝ} (hθ : 0 < θ_L) (hμ : 0 ≤ μ_L)
    (hL : ∀ v : V, L v v ≤ -θ_L * ‖v‖ ^ 2 + μ_L * ‖ι v‖ ^ 2)
    {F : ℝ≥0 → Ω → H} (hF_prog : IsStronglyProgressiveOn ℱ T F)
    (hF_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖F s.toNNReal ω‖ ^ 2) (Set.Icc 0 T))
    (hF_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖F s.toNNReal ω‖ ^ 2) P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (u : ℝ≥0 → Ω → V) (X : ℝ≥0 → Ω → H),
      IsVariationalSPDESolution ℱ P β e T ι
        (fun t ω v ↦ L v + ι.gelfandDual (F t ω)) (fun t ω _ ↦ Φ t ω) 2 X₀ u X ∧
      (∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
        ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
          ((1 + 2 * ‖ι‖ ^ 2) * ‖F s.toNNReal ω‖ ^ 2 +
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)) ∂P) *
          Real.exp ((2 * μ_L + 1) * (t : ℝ))) ∧
      ∀ {X₀' : Ω → H} {u' : ℝ≥0 → Ω → V} {X' : ℝ≥0 → Ω → H},
        StronglyMeasurable[ℱ 0] X₀' → MemLp X₀' 2 P → X₀' =ᵐ[P] X₀ →
        IsVariationalSPDESolution ℱ P β e T ι
          (fun t ω v ↦ L v + ι.gelfandDual (F t ω)) (fun t ω _ ↦ Φ t ω) 2 X₀' u' X' →
        (∀ᵐ ω ∂P, ∀ t ≤ T, X' t ω = X t ω) ∧
        (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
          u' q.1.toNNReal q.2 = u q.1.toNNReal q.2) := by
  have hadm := isCoerciveMonotoneVariationalSPDE_affine hβ hι_inj hι_dense hV_refl hθ hμ hL
    hF_prog hF_ae hF_int hΦ_prog hΦ_hs (hΦ_prog.hilbertSchmidtNorm_sq e hΦ_hs) hΦ_ae hΦ_int
  obtain ⟨u, X, hsol, hgr, _, huniq⟩ :=
    exists_unique_isVariationalSPDESolution e hadm hX₀_meas hX₀_lp
  exact ⟨u, X, hsol, hgr, huniq⟩

/-- **Defocusing cubic Allen–Cahn SPDE well-posedness**: on any separable complete real Hilbert
space `H` with `κ > 0` and constant Hilbert–Schmidt diffusion `B₀ : U →L[ℝ] H`, every
`ℱ 0`-strongly measurable `X₀ ∈ L^2(P; H)` admits a unique variational SPDE solution `(u, X)` on
`[0, T]` with `u ∈ L^4([0, T] × Ω; H)`, `X ∈ L^2([0, T] × Ω; H)`, and explicit Grönwall
$H$-energy and $L^4$-dissipation bounds. -/
theorem exists_unique_isVariationalSPDESolution_cubicAllenCahn (e : HilbertBasis κ ℝ U)
    (hβ : IsNormalCylindricalBrownian ℱ β P) (lam : ℝ) {kap : ℝ} (hkap : 0 < kap)
    {B₀ : U →L[ℝ] H} (hB₀ : B₀.IsHilbertSchmidt)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (u X : ℝ≥0 → Ω → H),
      IsVariationalSPDESolution ℱ P β e T (ContinuousLinearMap.id ℝ H)
        (fun _ _ v ↦ cubicAllenCahnDrift lam kap v) (fun _ _ _ ↦ B₀) 4 X₀ u X ∧
      MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) (ENNReal.ofReal 4)
        ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) ∧
      MemLp (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2) 2
        ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) ∧
      (∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
        ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + (T : ℝ) * (B₀.hilbertSchmidtNorm ^ 2 + kap +
          2 ^ ((4 : ℝ) / 3) * |lam| ^ ((4 : ℝ) / 3))) *
          Real.exp (max 0 (2 * lam) * (t : ℝ))) ∧
      (kap * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ (4 : ℝ)) ∂P ≤
        ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + (T : ℝ) * (B₀.hilbertSchmidtNorm ^ 2 + kap +
          2 ^ ((4 : ℝ) / 3) * |lam| ^ ((4 : ℝ) / 3))) *
          (1 + max 0 (2 * lam) * (T : ℝ) * Real.exp (max 0 (2 * lam) * (T : ℝ)))) ∧
      ∀ {X₀' : Ω → H} {u' X' : ℝ≥0 → Ω → H},
        StronglyMeasurable[ℱ 0] X₀' → MemLp X₀' 2 P → X₀' =ᵐ[P] X₀ →
        IsVariationalSPDESolution ℱ P β e T (ContinuousLinearMap.id ℝ H)
          (fun _ _ v ↦ cubicAllenCahnDrift lam kap v) (fun _ _ _ ↦ B₀) 4 X₀' u' X' →
        (∀ᵐ ω ∂P, ∀ t ≤ T, X' t ω = X t ω) ∧
        (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
          u' q.1.toNNReal q.2 = u q.1.toNNReal q.2) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hadm := isCoerciveMonotoneVariationalSPDE_cubicAllenCahn hβ T lam hkap hB₀
  obtain ⟨u, X, hsol, hH, hV, huniq⟩ :=
    exists_unique_isVariationalSPDESolution e hadm hX₀_meas hX₀_lp
  have hconst_int (c : ℝ) : (∫ _ : Ω, (∫ _ in Set.Icc (0 : ℝ) T, c) ∂P) = (T : ℝ) * c := by
    simp [Real.volume_real_Icc_of_le T.coe_nonneg]
  simp only [hconst_int] at hH hV
  exact ⟨u, X, hsol, hsol.memLp_prod_u (by norm_num), hsol.memLp_prod_X, hH, hV, huniq⟩

end WellPosednessCorollaries

/-! ### Unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsBaseCasesAndSharpness

private lemma setIntegral_neg_mul_exp (a : ℝ) (t : ℝ≥0) :
    ∫ s in Set.Icc (0 : ℝ) t, (-a * Real.exp (-a * s)) = Real.exp (-a * (t : ℝ)) - 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -a * r) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    simpa [mul_comm] using h1.exp
  have hint : IntervalIntegrable (fun s : ℝ ↦ -a * Real.exp (-a * s)) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma isStronglyProgressiveOn_dampedLinear {Ω W : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (γ : ℝ) (x₀ : W) :
    IsStronglyProgressiveOn ℱ T (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀) := fun t _ ↦ by
  have hc : Continuous (fun s : Set.Iic t ↦ Real.exp (-γ * ((s : ℝ≥0) : ℝ)) • x₀) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val))).smul
        continuous_const
  exact hc.stronglyMeasurable.comp_measurable
    (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ t))

private lemma hasContinuousSupMoment_dampedLinear {Ω W : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (T : ℝ≥0) (γ : ℝ) (x₀ : W) :
    HasContinuousSupMoment ℱ P T 2 (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀) :=
  ⟨fun _ _ ↦ stronglyMeasurable_const,
    fun _ ↦ ((Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe)).smul continuous_const).continuousOn,
    memLp_const _⟩

private lemma dampedLinear_energy_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (γ : ℝ) (x₀ : W) (t : ℝ≥0) :
    ‖Real.exp (-γ * (t : ℝ)) • x₀‖ ^ 2 = ‖x₀‖ ^ 2 +
      2 * ∫ s in Set.Icc (0 : ℝ) t,
        (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀))
          (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀) := by
  have hint : (∫ s in Set.Icc (0 : ℝ) t,
      (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀))
        (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀)) =
      (1 / 2 : ℝ) * (Real.exp (-(2 * γ) * (t : ℝ)) - 1) * ‖x₀‖ ^ 2 := by
    have hcongr := setIntegral_congr_fun (μ := volume) (s := Set.Icc (0 : ℝ) t) measurableSet_Icc
      (f := fun s : ℝ ↦ (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀))
        (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀))
      (g := fun s : ℝ ↦ ((1 / 2 : ℝ) * (-(2 * γ) * Real.exp (-(2 * γ) * s))) * ‖x₀‖ ^ 2)
      fun s hs ↦ by
        simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
          Real.coe_toNNReal s hs.1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hexp : Real.exp (-γ * s) ^ 2 = Real.exp (-(2 * γ) * s) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    rw [hcongr, integral_mul_const, integral_const_mul, setIntegral_neg_mul_exp (2 * γ) t]
  rw [hint, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have hexp : Real.exp (-γ * (t : ℝ)) ^ 2 = Real.exp (-(2 * γ) * (t : ℝ)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- **Damped linear SPDE admissibility (under standard Lean axioms)**: on any complete real
Hilbert space `W` with
`ι = id`, damping rate `γ > 0`, and zero noise `B = 0`, the linear drift `v ↦ -γ • innerSL ℝ v`
satisfies `ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE` with `p = 2`, `θ = 2 * γ`,
`K = 0`, `Cgrow = γ ^ 2`, and `f = 0`. -/
theorem isCoerciveMonotoneVariationalSPDE_dampedLinear {Ω κ U W : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (T : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    IsCoerciveMonotoneVariationalSPDE ℱ P β T (ContinuousLinearMap.id ℝ W)
      (fun _ _ v ↦ -γ • innerSL ℝ v) (0 : ℝ≥0 → Ω → W → (U →L[ℝ] W)) 2 (2 * γ) 0 (γ ^ 2) 0 := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  refine ⟨hβ, Function.injective_id, Function.surjective_id.denseRange,
    surjective_inclusionInDoubleDual_hilbert, one_lt_two, mul_pos zero_lt_two hγ, le_rfl,
    sq_nonneg γ, fun u hu w ↦ ?_, fun _ _ ↦ isStronglyProgressiveOn_const ℱ T 0,
    isStronglyProgressiveOn_const ℱ T 0, fun _ _ _ ↦ le_rfl,
    Eventually.of_forall fun _ ↦ by simp, by simp, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_,
    fun _ _ _ ↦ ?_, fun _ _ _ v ↦ ?_⟩
  · have hcomp : (fun t ω ↦ (-γ • innerSL ℝ (u t ω)) w) =
        fun t ω ↦ (-γ) * ⟪u t ω, w⟫_ℝ := by ext t ω; simp
    rw [hcomp]
    exact (hu.inner (isStronglyProgressiveOn_const ℱ T w)).comp_continuous
      (continuous_const.mul continuous_id)
  · exact isHemicontinuous_of_continuous (by fun_prop)
  · refine ⟨fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero, fun u v ↦ ?_⟩
    simp only [Pi.zero_apply, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
      zero_pow two_ne_zero, add_zero, zero_mul, sub_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    have hsub : -γ * ⟪u, u - v⟫_ℝ - -γ * ⟪v, u - v⟫_ℝ = -γ * ‖u - v‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hsub]; nlinarith [sq_nonneg ‖u - v‖]
  · refine ⟨one_lt_two, mul_pos zero_lt_two hγ,
      fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero, fun v ↦ ?_⟩
    simp only [Pi.zero_apply, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero,
      add_zero, zero_mul, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
      Real.rpow_two]
    linarith
  · rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
    simp [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]

/-- **Explicit exponentially damped linear variational SPDE solution (in Lean with standard
axioms)**: on any complete
real Hilbert space `W`, for every `γ : ℝ` and deterministic `x₀ : W`, the trajectory
`u t ω = X t ω = exp (-γ * t) • x₀` solves the zero-noise damped linear SPDE on `[0, T]`. -/
theorem isVariationalSPDESolution_dampedLinear {Ω κ U W : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0) (γ : ℝ)
    (x₀ : W) :
    IsVariationalSPDESolution ℱ P β e T (ContinuousLinearMap.id ℝ W)
      (fun _ _ v ↦ -γ • innerSL ℝ v) (0 : ℝ≥0 → Ω → W → (U →L[ℝ] W)) 2 (fun _ ↦ x₀)
      (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀) (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hX_sup := hasContinuousSupMoment_dampedLinear ℱ P T γ x₀
  have hcont_u : Continuous (fun s : ℝ ↦ Real.exp (-γ * (s.toNNReal : ℝ)) • x₀) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_real_toNNReal))).smul
        continuous_const
  refine ⟨isStronglyProgressiveOn_dampedLinear ℱ T γ x₀,
    Eventually.of_forall fun _ ↦
      ((continuous_norm.comp hcont_u).rpow_const fun _ ↦ Or.inr zero_le_two).continuousOn
        |>.integrableOn_Icc,
    integrable_const _, hX_sup, Eventually.of_forall fun _ ↦ rfl,
    fun v ↦ Eventually.of_forall fun _ ↦
      (continuous_const.mul (hcont_u.inner continuous_const)).continuousOn.integrableOn_Icc,
    Eventually.of_forall fun _ ↦
      (continuous_const.mul (hcont_u.inner hcont_u)).continuousOn.integrableOn_Icc,
    0, 0, isCylindricalHSWienerIntegral_zero hβ.isCylindricalPreBrownian e T,
    isCylindricalInnerIntegral_zero hβ.isCylindricalPreBrownian e hX_sup,
    fun v ↦ Eventually.of_forall fun _ t _ ↦ ?_,
    Eventually.of_forall fun _ t _ ↦ ?_⟩
  · have hint : (∫ s in Set.Icc (0 : ℝ) t,
        (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀)) v) =
        (Real.exp (-γ * (t : ℝ)) - 1) * ⟪x₀, v⟫_ℝ := by
      have hcongr := setIntegral_congr_fun (μ := volume) (s := Set.Icc (0 : ℝ) t) measurableSet_Icc
        (f := fun s : ℝ ↦ (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀)) v)
        (g := fun s : ℝ ↦ (-γ * Real.exp (-γ * s)) * ⟪x₀, v⟫_ℝ) fun s hs ↦ by
          simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
            Real.coe_toNNReal s hs.1]
          ring
      rw [hcongr, integral_mul_const, setIntegral_neg_mul_exp γ t]
    simp only [ContinuousLinearMap.id_apply, Pi.zero_apply, inner_zero_left, add_zero, hint,
      real_inner_smul_left]
    ring
  · simp only [Pi.zero_apply, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero,
      integral_zero, mul_zero, add_zero]
    exact dampedLinear_energy_eq γ x₀ t

/-- **Two-solution difference variational Itô energy identity for damped linear evolutions
(under standard Lean axioms)**: for any two deterministic initial vectors `x₀₁, x₀₂ : W`, the
exponentially damped
solutions satisfy `ProbabilityTheory.HasVariationalDifferenceEnergy` on `[0, T]` with `M = 0`. -/
theorem hasVariationalDifferenceEnergy_dampedLinear {Ω κ U W : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0) (γ : ℝ)
    (x₀₁ x₀₂ : W) :
    HasVariationalDifferenceEnergy ℱ P β e T (fun _ _ v ↦ -γ • innerSL ℝ v)
      (0 : ℝ≥0 → Ω → W → (U →L[ℝ] W)) (fun _ ↦ x₀₁) (fun _ ↦ x₀₂)
      (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀₁) (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀₂)
      (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀₁) (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀₂) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hsol_diff := isVariationalSPDESolution_dampedLinear hβ e T γ (x₀₁ - x₀₂)
  have hsub_eq (t : ℝ≥0) : Real.exp (-γ * (t : ℝ)) • x₀₁ - Real.exp (-γ * (t : ℝ)) • x₀₂ =
      Real.exp (-γ * (t : ℝ)) • (x₀₁ - x₀₂) := (smul_sub _ _ _).symm
  have hA_sub (s : ℝ) :
      ((-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀₁)) -
        (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀₂)))
        (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀₁ - Real.exp (-γ * (s.toNNReal : ℝ)) • x₀₂) =
      (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • (x₀₁ - x₀₂)))
        (Real.exp (-γ * (s.toNNReal : ℝ)) • (x₀₁ - x₀₂)) := by
    rw [hsub_eq s.toNNReal]
    simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, ← inner_sub_left,
      ← smul_sub]
  have hX_sup : HasContinuousSupMoment ℱ P T 2
      (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀₁ - Real.exp (-γ * (t : ℝ)) • x₀₂) := by
    simpa only [smul_sub] using hasContinuousSupMoment_dampedLinear ℱ P T γ (x₀₁ - x₀₂)
  have hM0 : IsCylindricalInnerIntegral ℱ P β e T
      (fun t _ ↦ Real.exp (-γ * (t : ℝ)) • x₀₁ - Real.exp (-γ * (t : ℝ)) • x₀₂)
      (fun _ _ ↦ (0 : U →L[ℝ] W)) 0 :=
    isCylindricalInnerIntegral_zero hβ.isCylindricalPreBrownian e hX_sup
  refine ⟨by simpa only [hA_sub] using hsol_diff.ae_integrableOn_drift_self, 0,
    by simpa only [Pi.zero_apply, sub_self] using hM0,
    Eventually.of_forall fun _ t _ ↦ ?_⟩
  simp only [hsub_eq, Pi.zero_apply, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
    zero_pow two_ne_zero, integral_zero, mul_zero, add_zero]
  have hint_eq : (∫ s in Set.Icc (0 : ℝ) t,
      (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀₁) -
        -γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • x₀₂))
        (Real.exp (-γ * (s.toNNReal : ℝ)) • (x₀₁ - x₀₂))) =
      ∫ s in Set.Icc (0 : ℝ) t,
        (-γ • innerSL ℝ (Real.exp (-γ * (s.toNNReal : ℝ)) • (x₀₁ - x₀₂)))
          (Real.exp (-γ * (s.toNNReal : ℝ)) • (x₀₁ - x₀₂)) :=
    setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      simpa only [hsub_eq s.toNNReal] using hA_sub s
  rw [hint_eq]
  exact dampedLinear_energy_eq γ (x₀₁ - x₀₂) t

/-- **Under standard Lean axioms, non-constant damped linear base-case witness on `EuclideanSpace
ℝ (Fin 2)`**:
simultaneously instantiates `IsCoerciveMonotoneVariationalSPDE`, two distinct time-varying
`IsVariationalSPDESolution`s (`X₁ 0 ≠ X₁ 1` and `X₁ 0 ≠ X₂ 0`), and
`HasVariationalDifferenceEnergy` on `[0, 1]` with `Nontrivial Ω`. -/
theorem exists_dampedLinear_wellPosedness_baseCase_finTwo.{u} {κ : Type u} {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] (e : HilbertBasis κ ℝ U) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
      (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → (U →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ)
      (X₀₁ X₀₂ : Ω → EuclideanSpace ℝ (Fin 2))
      (u₁ u₂ X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      @IsCoerciveMonotoneVariationalSPDE Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β 1 ι A B p θ K Cgrow f ∧
      X₁ 0 ≠ X₁ 1 ∧ X₁ 0 ≠ X₂ 0 ∧
      @IsVariationalSPDESolution Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 ι A B p X₀₁ u₁ X₁ ∧
      @IsVariationalSPDESolution Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 ι A B p X₀₂ u₂ X₂ ∧
      @HasVariationalDifferenceEnergy Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 A B X₀₁ X₀₂ u₁ u₂ X₁ X₂ := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian κ
  let : MeasurableSpace Ω := mΩ
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨ω₀⟩ := hNontriv.to_nonempty
  have hne_time :
      (fun _ : Ω ↦ Real.exp (-(1 : ℝ) * ((0 : ℝ≥0) : ℝ)) • e₀) ≠
        fun _ : Ω ↦ Real.exp (-(1 : ℝ) * ((1 : ℝ≥0) : ℝ)) • e₀ := fun h ↦ by
    have h0 := congrArg (fun f : Ω → EuclideanSpace ℝ (Fin 2) ↦ ‖f ω₀‖) h
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, one_smul, NNReal.coe_one, mul_one,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀_norm, mul_one] at h0
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hne_init :
      (fun _ : Ω ↦ Real.exp (-(1 : ℝ) * ((0 : ℝ≥0) : ℝ)) • e₀) ≠
        fun _ : Ω ↦ Real.exp (-(1 : ℝ) * ((0 : ℝ≥0) : ℝ)) • e₁ := fun h ↦ by
    have h0 := congrArg (fun f : Ω → EuclideanSpace ℝ (Fin 2) ↦ (f ω₀) 0) h
    simp [e₀, e₁] at h0
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, ContinuousLinearMap.id ℝ _,
    fun _ _ v ↦ -(1 : ℝ) • innerSL ℝ v, 0, 2, 2 * 1, 0, 1 ^ 2, 0,
    fun _ ↦ e₀, fun _ ↦ e₁,
    fun t _ ↦ Real.exp (-(1 : ℝ) * (t : ℝ)) • e₀,
    fun t _ ↦ Real.exp (-(1 : ℝ) * (t : ℝ)) • e₁,
    fun t _ ↦ Real.exp (-(1 : ℝ) * (t : ℝ)) • e₀,
    fun t _ ↦ Real.exp (-(1 : ℝ) * (t : ℝ)) • e₁,
    isCoerciveMonotoneVariationalSPDE_dampedLinear hβ 1 zero_lt_one,
    hne_time, hne_init,
    isVariationalSPDESolution_dampedLinear hβ e 1 1 e₀,
    isVariationalSPDESolution_dampedLinear hβ e 1 1 e₁,
    hasVariationalDifferenceEnergy_dampedLinear hβ e 1 1 e₀ e₁⟩

/-- **Under standard Lean axioms, stationary restoring-drift base-case witness with non-identity
Gelfand embedding**:
on `EuclideanSpace ℝ (Fin 2)` with scaled diagonal embedding `ι = 2 • id ≠ id`, simultaneously
instantiates `IsCoerciveMonotoneVariationalSPDE`, a nonzero stationary `IsVariationalSPDESolution`,
and `HasVariationalDifferenceEnergy`. -/
theorem exists_stationary_baseCase_weightedDiag.{u} {κ : Type u} {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] (e : HilbertBasis κ ℝ U) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
      (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → (U →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ)
      (X₀ : Ω → EuclideanSpace ℝ (Fin 2))
      (u X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      ι ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      @IsCoerciveMonotoneVariationalSPDE Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β 1 ι A B p θ K Cgrow f ∧
      ¬ (u 0 =ᵐ[P] 0) ∧ ¬ (X 0 =ᵐ[P] 0) ∧
      @IsVariationalSPDESolution Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 ι A B p X₀ u X ∧
      @HasVariationalDifferenceEnergy Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 A B X₀ X₀ u u X X := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian κ
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀, h0] using (show ‖e₀‖ = 1 by simp [e₀])
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hι_inj : Function.Injective ι := fun x y h ↦
    smul_right_injective (EuclideanSpace ℝ (Fin 2)) (two_ne_zero (α := ℝ)) (by simpa [ι] using h)
  have hι_dense : DenseRange ι :=
    Function.Surjective.denseRange fun y ↦ ⟨(2 : ℝ)⁻¹ • y, by simp [ι]⟩
  have hι_ne : ι ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun h ↦ by
    have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (f e₀) 0) h
    norm_num [ι, e₀] at h0
  have hM0 : IsCylindricalInnerIntegral ℱ P β e 1
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun _ _ ↦ (0 : U →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 :=
    isCylindricalInnerIntegral_zero hβ.isCylindricalPreBrownian e
      (hasContinuousSupMoment_zero (E := EuclideanSpace ℝ (Fin 2)) ℱ P 1 2)
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, ι, _, _, _, _, _, _, _, _, _, _,
    hι_ne,
    isCoerciveMonotoneVariationalSPDE_restoring_of_hilbert hβ 1 ι hι_inj hι_dense zero_lt_one
      (v₀ := fun _ ↦ e₀) stronglyMeasurable_const (memLp_const e₀),
    fun hae ↦ he₀_ne hae.exists.choose_spec,
    fun hae ↦ he₀_ne (hι_inj (by simpa using hae.exists.choose_spec)),
    isVariationalSPDESolution_const_of_hilbert hβ e 1 ι 1 (v₀ := fun _ ↦ e₀)
      stronglyMeasurable_const (memLp_const e₀),
    ⟨Eventually.of_forall fun _ ↦ by simp, 0, by simpa only [sub_self, Pi.zero_apply] using hM0,
      Eventually.of_forall fun _ _ _ ↦ by simp⟩⟩

/-- **Finite-time superlinear blowup sharpness counterexample (under standard Lean axioms)**: on
`V = H = ℝ` with
`ι = id`, `T ≥ 1`, anti-dissipative cubic drift `A(v) w = v ^ 3 * w`, zero noise `B = 0`, and
initial datum `X₀ ≡ 1`, no variational SPDE solution exists on `[0, T]` for any `p : ℝ`. -/
theorem not_exists_isVariationalSPDESolution_superlinear_blowup {Ω κ U : Type*}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {T : ℝ≥0} (hT : 1 ≤ T) (p : ℝ) :
    ¬ ∃ (u X : ℝ≥0 → Ω → ℝ),
      IsVariationalSPDESolution ℱ P β e T (ContinuousLinearMap.id ℝ ℝ)
        (fun _ _ v ↦ (v ^ 3) • innerSL ℝ (1 : ℝ)) 0 p (fun _ ↦ (1 : ℝ)) u X := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rintro ⟨u, X, hsol⟩
  rcases hsol.exists_wiener_and_energy with ⟨I, _, hI, _, hweak, _⟩
  have : Nonempty (Set.Iic T) := (Set.nonempty_Iic (a := T)).to_subtype
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  have hI_zero : ∀ᵐ ω ∂P, ∀ t ≤ T, I t ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun n ↦ hI.ae_eq_zero_of_zero (q n).2] with ω hω t ht
    exact congrFun (hq_dense.equalizer
      (hI.hasContinuousSupMoment.continuousOn_path ω).domRestrict continuous_const
      (funext hω)) ⟨t, ht⟩
  obtain ⟨ω, hω_I, hω_emb, hω_weak⟩ :=
    (hI_zero.and (hsol.ae_ae_eq_embed.and (hweak 1))).exists
  let g : ℝ → ℝ := fun t ↦ X t.toNNReal ω
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (hsol.hasContinuousSupMoment_X.continuousOn_path ω).comp
      continuous_real_toNNReal.continuousOn fun s hs ↦
        (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hT
  have hg_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 1 + ∫ s in (0 : ℝ)..t, (g s) ^ 3 := fun t ht ↦ by
    have htT : t.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr ht.2).trans hT
    have hw := hω_weak t.toNNReal htT
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial, one_mul,
      hω_I t.toNNReal htT, add_zero, smul_apply, innerSL_apply_apply, smul_eq_mul, mul_one] at hw
    have hsub : Set.Icc (0 : ℝ) t.toNNReal ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT)
    have hsub_ae : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) t.toNNReal),
        X s.toNNReal ω = u s.toNNReal ω :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hω_emb
    have hae_cube : (fun s : ℝ ↦ (u s.toNNReal ω) ^ 3) =ᵐ[volume.restrict (Set.Icc (0 : ℝ)
        t.toNNReal)] fun s : ℝ ↦ (g s) ^ 3 :=
      hsub_ae.mono fun s hs ↦ by dsimp only [g]; rw [hs]
    rw [integral_congr_ae hae_cube, Real.coe_toNNReal t ht.1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1] at hw
    exact hw
  have hg_zero : g 0 = 1 := by
    simpa [intervalIntegral.integral_same] using hg_eq 0 ⟨le_rfl, zero_le_one⟩
  have hg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < g t := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g t ≤ 0}
    have hS_ne : S.Nonempty := hnot
    have hS_closed : IsClosed S :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ h ↦ h.1
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
      have : g 0 ≤ 0 := h0 ▸ ht₁_mem.2
      linarith
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t₁, (g s) ^ 3 := by
      rw [intervalIntegral.integral_of_le ht₁_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ pow_nonneg ?_ 3
      by_contra hneg
      have hmem : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, le_of_not_ge hneg⟩
      have hle : t₁ ≤ s := ht₁_min hmem
      linarith [hs.2]
    linarith [hg_eq t₁ ht₁_mem.1, ht₁_mem.2]
  let Ψ : ℝ → ℝ := fun t ↦ ((g t) ^ 2)⁻¹ + 2 * t
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1) :=
    ((hg_cont.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hg_pos t ht).ne').add
      (continuousOn_const.mul continuousOn_id)
  have hΨ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ψ 0 t := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hg_int_deriv : HasDerivAt (fun x ↦ 1 + ∫ s in (0 : ℝ)..x, (g s) ^ 3) ((g t) ^ 3) t := by
      have h_int : IntervalIntegrable (fun s ↦ (g s) ^ 3) volume 0 t :=
        ((hg_cont.pow 3).mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      have hc_at : ContinuousAt (fun s ↦ (g s) ^ 3) t :=
        (hg_cont.pow 3).continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hsm : StronglyMeasurableAtFilter (fun s ↦ (g s) ^ 3) (𝓝 t) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          ((hg_cont.pow 3).mono Ioo_subset_Icc_self) t ht
      have h_ftc := intervalIntegral.integral_hasDerivAt_right h_int hsm hc_at
      simpa using h_ftc.const_add (1 : ℝ)
    have hg_deriv : HasDerivAt g ((g t) ^ 3) t :=
      hg_int_deriv.congr_of_eventuallyEq
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun x hx ↦ hg_eq x hx)
    have hgt_ne : g t ≠ 0 := (hg_pos t ht_Icc).ne'
    have hsq_deriv : HasDerivAt (fun x ↦ (g x) ^ 2) (2 * g t ^ (2 - 1) * (g t) ^ 3) t :=
      hg_deriv.pow 2
    have hinv_deriv := hsq_deriv.inv (pow_ne_zero 2 hgt_ne)
    have hlin_deriv : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hsum := hinv_deriv.add hlin_deriv
    have hzero : -(2 * g t ^ (2 - 1) * g t ^ 3) / (g t ^ 2) ^ 2 + 2 = 0 := by
      field_simp [hgt_ne]; ring
    exact hzero ▸ hsum
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Ψ (fun _ ↦ 0) zero_lt_one hΨ_cont hΨ_deriv
  have hΨ_eq : Ψ 1 = Ψ 0 := by linarith
  have hΨ0 : Ψ 0 = 1 := by simp [Ψ, hg_zero]
  have hinv_neg : ((g 1) ^ 2)⁻¹ = -1 := by dsimp only [Ψ] at hΨ_eq; linarith
  linarith [inv_nonneg.mpr (sq_nonneg (g 1))]

/-- **Anti-dissipative cubic admissibility failure (under standard Lean axioms)**: on `V = H = ℝ`
with `ι = id`,
the anti-dissipative cubic drift `A(v) w = v ^ 3 * w` fails
`ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE` for all horizons, diffusions, exponents,
and constants. -/
theorem not_isCoerciveMonotoneVariationalSPDE_cubic_antidissipative {Ω κ U : Type*}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ → (U →L[ℝ] ℝ)) (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ) :
    ¬ IsCoerciveMonotoneVariationalSPDE ℱ P β T (ContinuousLinearMap.id ℝ ℝ)
      (fun _ _ v ↦ (v ^ 3) • innerSL ℝ (1 : ℝ)) B p θ K Cgrow f := by
  intro hadm
  have : IsProbabilityMeasure P := hadm.isNormalCylindricalBrownian.isProbabilityMeasure
  obtain ⟨ω₀, _⟩ := (Filter.Eventually.of_forall (f := ae P) fun _ : Ω ↦ trivial).exists
  have hA_eq : (fun v : ℝ ↦ (v ^ 3) • innerSL ℝ (1 : ℝ)) =
      cubicAllenCahnDrift (H := ℝ) 0 (-1) := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, mul_one,
      smul_eq_mul, cubicAllenCahnDrift_apply_eq, Real.norm_eq_abs, sq_abs]
    ring
  have hcoerc := hadm.isVariationalCoercive (zero_le (a := T)) ω₀
  rw [hA_eq] at hcoerc
  exact not_isVariationalCoercive_cubicAllenCahnDrift_of_neg (by norm_num : (-1 : ℝ) < 0) _ _ _ _ _
    hcoerc

end StandardAxiomsBaseCasesAndSharpness

end ProbabilityTheory
