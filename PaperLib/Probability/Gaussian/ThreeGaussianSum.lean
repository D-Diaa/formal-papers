module

public import PaperLib.Probability.ConvexOrder.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Three-Gaussian Convex-Order Representation

Theory of laws expressible as the sum of three marginally standard Gaussian random vectors on a
finite-dimensional real inner product space, including isometric invariance, three-set union
bounds, explicit constructions for `stdGaussian E` and `Measure.dirac 0`, and the convex-order
representation property (`ConvexOrder μ (stdGaussian E) → IsThreeGaussianSumLaw μ`).

## Main declarations

* `ProbabilityTheory.IsThreeGaussianSumLaw`: a measure `μ` is the law of `G₁ + G₂ + G₃` for a
  joint probability coupling of three marginally standard Gaussian vectors `G₁, G₂, G₃`.
* `ProbabilityTheory.isThreeGaussianSumLaw_iff_exists_probSpace`: equivalent formulation over an
  arbitrary probability space `(Ω, P)`.
* `ProbabilityTheory.IsThreeGaussianSumLaw.isProbabilityMeasure`,
  `ProbabilityTheory.IsThreeGaussianSumLaw.map_linearIsometryEquiv`,
  `ProbabilityTheory.IsThreeGaussianSumLaw.measureReal_le_of_add_subset`,
  `ProbabilityTheory.IsThreeGaussianSumLaw.measureReal_unionBound`: probability, isometric
  invariance, and three-set union bounds for sums of three standard Gaussians.
* `ProbabilityTheory.isThreeGaussianSumLaw_stdGaussian`,
  `ProbabilityTheory.isThreeGaussianSumLaw_dirac_zero`: explicit couplings showing both
  `stdGaussian E` and `Measure.dirac 0` satisfy `IsThreeGaussianSumLaw`.
* `ProbabilityTheory.hasFiniteFirstMoment_map_linearIsometryEquiv`,
  `ProbabilityTheory.convexOrder_map_linearIsometryEquiv`: isometric invariance of finite first
  moment and convex order.
* `ProbabilityTheory.HuaSongTudoseThreeGaussianHypothesisAt`,
  `ProbabilityTheory.HuaSongTudoseThreeGaussianHypothesis`: the convex-order three-Gaussian
  representation property, its equivalence with the coordinate-space formulation on
  `EuclideanSpace ℝ (Fin d)`, and the resulting three-set union bounds.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ProbabilityTheory

section ThreeGaussianSumLaw

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A measure `μ` on a finite-dimensional real inner product space `E` is a **three-Gaussian sum
law** if there exists a probability coupling `π` on `E × E × E` whose three marginals are each
`stdGaussian E` and whose sum pushforward `x ↦ x.1 + x.2.1 + x.2.2` equals `μ`. -/
def IsThreeGaussianSumLaw (μ : Measure E) : Prop :=
  ∃ π : Measure (E × E × E),
    IsProbabilityMeasure π ∧
    π.map Prod.fst = stdGaussian E ∧
    π.map (Prod.fst ∘ Prod.snd) = stdGaussian E ∧
    π.map (Prod.snd ∘ Prod.snd) = stdGaussian E ∧
    π.map (fun x ↦ x.1 + x.2.1 + x.2.2) = μ

/-- Definitional unfolding of `ProbabilityTheory.IsThreeGaussianSumLaw`. -/
lemma isThreeGaussianSumLaw_def (μ : Measure E) :
    IsThreeGaussianSumLaw μ =
      (∃ π : Measure (E × E × E),
        IsProbabilityMeasure π ∧
        π.map Prod.fst = stdGaussian E ∧
        π.map (Prod.fst ∘ Prod.snd) = stdGaussian E ∧
        π.map (Prod.snd ∘ Prod.snd) = stdGaussian E ∧
        π.map (fun x ↦ x.1 + x.2.1 + x.2.2) = μ) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsThreeGaussianSumLaw`. -/
lemma isThreeGaussianSumLaw_iff {μ : Measure E} :
    IsThreeGaussianSumLaw μ ↔
      ∃ π : Measure (E × E × E),
        IsProbabilityMeasure π ∧
        π.map Prod.fst = stdGaussian E ∧
        π.map (Prod.fst ∘ Prod.snd) = stdGaussian E ∧
        π.map (Prod.snd ∘ Prod.snd) = stdGaussian E ∧
        π.map (fun x ↦ x.1 + x.2.1 + x.2.2) = μ :=
  Iff.rfl

variable [BorelSpace E]

/-- Equivalent formulation of `IsThreeGaussianSumLaw` in terms of an arbitrary probability space
`(Ω, P)` and three measurable `stdGaussian E`-distributed random vectors summing to `μ`. -/
theorem isThreeGaussianSumLaw_iff_exists_probSpace {μ : Measure E} :
    IsThreeGaussianSumLaw μ ↔
      ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (G₁ G₂ G₃ : Ω → E),
        IsProbabilityMeasure P ∧
        Measurable G₁ ∧ Measurable G₂ ∧ Measurable G₃ ∧
        P.map G₁ = stdGaussian E ∧
        P.map G₂ = stdGaussian E ∧
        P.map G₃ = stdGaussian E ∧
        P.map (fun ω ↦ G₁ ω + G₂ ω + G₃ ω) = μ := by
  constructor
  · rintro ⟨π, hπ, h₁, h₂, h₃, hsum⟩
    refine ⟨ULift.{v} (E × E × E), inferInstance, π.map ULift.up,
      Prod.fst ∘ ULift.down, (Prod.fst ∘ Prod.snd) ∘ ULift.down,
      (Prod.snd ∘ Prod.snd) ∘ ULift.down, ?_, by fun_prop, by fun_prop, by fun_prop, ?_, ?_, ?_,
      ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr hπ
    · rw [Measure.map_map (by fun_prop) measurable_up]; simpa [Function.comp_def] using h₁
    · rw [Measure.map_map (by fun_prop) measurable_up]; simpa [Function.comp_def] using h₂
    · rw [Measure.map_map (by fun_prop) measurable_up]; simpa [Function.comp_def] using h₃
    · rw [Measure.map_map (by fun_prop) measurable_up]; simpa [Function.comp_def] using hsum
  · rintro ⟨Ω, _, P, G₁, G₂, G₃, hP, hm₁, hm₂, hm₃, h₁, h₂, h₃, hsum⟩
    let φ : Ω → E × E × E := fun ω ↦ (G₁ ω, G₂ ω, G₃ ω)
    have hφ : Measurable φ := hm₁.prodMk (hm₂.prodMk hm₃)
    refine ⟨P.map φ, (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hP,
      ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map (by fun_prop) hφ]; exact h₁
    · rw [Measure.map_map (by fun_prop) hφ]; exact h₂
    · rw [Measure.map_map (by fun_prop) hφ]; exact h₃
    · rw [Measure.map_map (by fun_prop) hφ]; exact hsum

/-- Any measure satisfying `IsThreeGaussianSumLaw` is a probability measure. -/
theorem IsThreeGaussianSumLaw.isProbabilityMeasure {μ : Measure E}
    (hμ : IsThreeGaussianSumLaw μ) : IsProbabilityMeasure μ := by
  obtain ⟨π, hπ, _, _, _, rfl⟩ := hμ
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hπ

/-- Linear isometric equivalences preserve `IsThreeGaussianSumLaw`. -/
theorem IsThreeGaussianSumLaw.map_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} (hμ : IsThreeGaussianSumLaw μ) (e : E ≃ₗᵢ[ℝ] F) :
    have : FiniteDimensional ℝ F := e.finiteDimensional
    IsThreeGaussianSumLaw (μ.map e) := by
  have : FiniteDimensional ℝ F := e.finiteDimensional
  obtain ⟨π, hπ, h₁, h₂, h₃, hsum⟩ := hμ
  let map₃ : E × E × E → F × F × F := fun x ↦ (e x.1, e x.2.1, e x.2.2)
  have hm₃ : Measurable map₃ :=
    e.continuous.measurable.comp measurable_fst |>.prodMk
      ((e.continuous.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (e.continuous.measurable.comp (measurable_snd.comp measurable_snd)))
  refine ⟨π.map map₃, (Measure.isProbabilityMeasure_map_iff hm₃.aemeasurable).mpr hπ,
    ?_, ?_, ?_, ?_⟩
  · have hc : Prod.fst ∘ map₃ = (⇑e) ∘ Prod.fst := rfl
    rw [Measure.map_map measurable_fst hm₃, hc, ← Measure.map_map e.continuous.measurable
      measurable_fst, h₁, stdGaussian_map e]
  · have hc : (Prod.fst ∘ Prod.snd) ∘ map₃ = (⇑e) ∘ (Prod.fst ∘ Prod.snd) := rfl
    rw [Measure.map_map (by fun_prop) hm₃, hc, ← Measure.map_map e.continuous.measurable
      (by fun_prop), h₂, stdGaussian_map e]
  · have hc : (Prod.snd ∘ Prod.snd) ∘ map₃ = (⇑e) ∘ (Prod.snd ∘ Prod.snd) := rfl
    rw [Measure.map_map (by fun_prop) hm₃, hc, ← Measure.map_map e.continuous.measurable
      (by fun_prop), h₃, stdGaussian_map e]
  · have hc₁ : (fun x : F × F × F ↦ x.1 + x.2.1 + x.2.2) ∘ map₃ =
        (⇑e) ∘ (fun x : E × E × E ↦ x.1 + x.2.1 + x.2.2) := by
      ext x; simp [map₃]
    rw [Measure.map_map (by fun_prop) hm₃, hc₁, ← Measure.map_map e.continuous.measurable
      (by fun_prop), hsum]

/-- Union-bound lower estimate for a three-Gaussian sum law: if every sum `x₁ + x₂ + x₃` with
`xᵢ ∈ Aᵢ` lies in a measurable set `B`, then
`(stdGaussian E).real A₁ + (stdGaussian E).real A₂ + (stdGaussian E).real A₃ - 2 ≤ μ.real B`. -/
theorem IsThreeGaussianSumLaw.measureReal_unionBound {μ : Measure E}
    (hμ : IsThreeGaussianSumLaw μ) {A₁ A₂ A₃ B : Set E}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hB : MeasurableSet B)
    (hsub : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃, x₁ + x₂ + x₃ ∈ B) :
    (stdGaussian E).real A₁ + (stdGaussian E).real A₂ + (stdGaussian E).real A₃ - 2 ≤
      μ.real B := by
  obtain ⟨π, hπ, h₁, h₂, h₃, hsum⟩ := hμ
  let S₁ : Set (E × E × E) := Prod.fst ⁻¹' A₁
  let S₂ : Set (E × E × E) := (Prod.fst ∘ Prod.snd) ⁻¹' A₂
  let S₃ : Set (E × E × E) := (Prod.snd ∘ Prod.snd) ⁻¹' A₃
  let SB : Set (E × E × E) := (fun x ↦ x.1 + x.2.1 + x.2.2) ⁻¹' B
  have hmS₁ : MeasurableSet S₁ := hA₁.preimage measurable_fst
  have hmS₂ : MeasurableSet S₂ := hA₂.preimage (measurable_fst.comp measurable_snd)
  have hmS₃ : MeasurableSet S₃ := hA₃.preimage (measurable_snd.comp measurable_snd)
  have hSsub : S₁ ∩ (S₂ ∩ S₃) ⊆ SB := fun x ⟨hx₁, hx₂, hx₃⟩ ↦ hsub x.1 hx₁ x.2.1 hx₂ x.2.2 hx₃
  have hB_ge : π.real (S₁ ∩ (S₂ ∩ S₃)) ≤ μ.real B := by
    rw [← hsum, Measure.real_def, Measure.real_def, Measure.map_apply (by fun_prop) hB]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSsub)
  have hcompl_eq : (S₁ ∩ (S₂ ∩ S₃))ᶜ = S₁ᶜ ∪ (S₂ᶜ ∪ S₃ᶜ) := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
  have hunion : π.real (S₁ᶜ ∪ (S₂ᶜ ∪ S₃ᶜ)) ≤ π.real S₁ᶜ + π.real S₂ᶜ + π.real S₃ᶜ := by
    calc π.real (S₁ᶜ ∪ (S₂ᶜ ∪ S₃ᶜ))
        ≤ π.real S₁ᶜ + π.real (S₂ᶜ ∪ S₃ᶜ) := measureReal_union_le _ _
      _ ≤ π.real S₁ᶜ + (π.real S₂ᶜ + π.real S₃ᶜ) := by gcongr; exact measureReal_union_le _ _
      _ = π.real S₁ᶜ + π.real S₂ᶜ + π.real S₃ᶜ := (add_assoc _ _ _).symm
  have hcompl_ge : 1 - (π.real S₁ᶜ + π.real S₂ᶜ + π.real S₃ᶜ) ≤ π.real (S₁ ∩ (S₂ ∩ S₃)) := by
    have hsum1 : π.real (S₁ ∩ (S₂ ∩ S₃)) + π.real (S₁ ∩ (S₂ ∩ S₃))ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl (hmS₁.inter (hmS₂.inter hmS₃))]
      simp [Measure.real_def]
    rw [hcompl_eq] at hsum1
    linarith
  have hm₁ : π.real S₁ = (stdGaussian E).real A₁ := by
    rw [Measure.real_def, ← Measure.map_apply measurable_fst hA₁, h₁, Measure.real_def]
  have hm₂ : π.real S₂ = (stdGaussian E).real A₂ := by
    rw [Measure.real_def, ← Measure.map_apply (measurable_fst.comp measurable_snd) hA₂, h₂,
      Measure.real_def]
  have hm₃ : π.real S₃ = (stdGaussian E).real A₃ := by
    rw [Measure.real_def, ← Measure.map_apply (measurable_snd.comp measurable_snd) hA₃, h₃,
      Measure.real_def]
  have hc₁ : π.real S₁ᶜ = 1 - (stdGaussian E).real A₁ := by
    rw [← hm₁, measureReal_compl hmS₁]; simp [Measure.real_def]
  have hc₂ : π.real S₂ᶜ = 1 - (stdGaussian E).real A₂ := by
    rw [← hm₂, measureReal_compl hmS₂]; simp [Measure.real_def]
  have hc₃ : π.real S₃ᶜ = 1 - (stdGaussian E).real A₃ := by
    rw [← hm₃, measureReal_compl hmS₃]; simp [Measure.real_def]
  linarith

/-- Sumset specialization of `IsThreeGaussianSumLaw.measureReal_unionBound`. -/
theorem IsThreeGaussianSumLaw.measureReal_le_of_add_subset {μ : Measure E}
    (hμ : IsThreeGaussianSumLaw μ) {A₁ A₂ A₃ B : Set E}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hB : MeasurableSet B) (hsub : A₁ + A₂ + A₃ ⊆ B) :
    (stdGaussian E).real A₁ + (stdGaussian E).real A₂ + (stdGaussian E).real A₃ - 2 ≤
      μ.real B :=
  hμ.measureReal_unionBound hA₁ hA₂ hA₃ hB fun _ hx₁ _ hx₂ _ hx₃ ↦
    hsub (Set.add_mem_add (Set.add_mem_add hx₁ hx₂) hx₃)

private lemma map_linearCombo_stdGaussian_prod {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E ↦ a • p.1 + b • p.2) =
      stdGaussian E := by
  apply Measure.ext_of_charFunDual
  ext L
  have hm : Measurable (fun p : E × E ↦ a • p.1 + b • p.2) := by fun_prop
  rw [charFunDual_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hsplit : (fun p : E × E ↦ cexp ((L (a • p.1 + b • p.2) : ℂ) * I)) =
      fun p : E × E ↦ cexp (((a • L) p.1 : ℂ) * I) * cexp (((b • L) p.2 : ℂ) * I) := by
    ext p
    have hL : (L (a • p.1 + b • p.2) : ℂ) * I =
        ((a • L) p.1 : ℂ) * I + ((b • L) p.2 : ℂ) * I := by
      simp only [map_add, map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply,
        ofReal_add, ofReal_mul]
      ring
    rw [hL, Complex.exp_add]
  rw [hsplit, integral_prod_mul (f := fun x : E ↦ cexp (((a • L) x : ℂ) * I))
    (g := fun x : E ↦ cexp (((b • L) x : ℂ) * I))]
  change charFunDual (stdGaussian E) (a • L) * charFunDual (stdGaussian E) (b • L) =
    charFunDual (stdGaussian E) L
  rw [charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs]
  push_cast
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have haC : ((|a| : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 := by exact_mod_cast sq_abs a
  have hbC : ((|b| : ℝ) : ℂ) ^ 2 = (b : ℂ) ^ 2 := by exact_mod_cast sq_abs b
  calc -((↑|a| * ↑‖L‖ : ℂ) ^ 2) / 2 + -((↑|b| * ↑‖L‖ : ℂ) ^ 2) / 2
      = -(((↑|a| : ℂ) ^ 2 + (↑|b| : ℂ) ^ 2) * (↑‖L‖ : ℂ) ^ 2) / 2 := by ring
    _ = -((↑a ^ 2 + ↑b ^ 2) * (↑‖L‖ : ℂ) ^ 2) / 2 := by rw [haC, hbC]
    _ = -((↑‖L‖ : ℂ) ^ 2) / 2 := by rw [habC, one_mul]

/-- The standard Gaussian measure `stdGaussian E` satisfies `IsThreeGaussianSumLaw` unconditionally
via `(Z₁, -Z₁, Z₂)` with `(Z₁, Z₂)` independent `stdGaussian E`. -/
theorem isThreeGaussianSumLaw_stdGaussian : IsThreeGaussianSumLaw (stdGaussian E) := by
  let P := (stdGaussian E).prod (stdGaussian E)
  let φ : E × E → E × E × E := fun p ↦ (p.1, -p.1, p.2)
  have hφ : Measurable φ := by fun_prop
  refine ⟨P.map φ, (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance,
    ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) hφ]
    change P.map Prod.fst = stdGaussian E
    exact Measure.fst_prod
  · rw [Measure.map_map (by fun_prop) hφ]
    have heq : (Prod.fst ∘ Prod.snd) ∘ φ = fun p : E × E ↦ (-1 : ℝ) • p.1 + (0 : ℝ) • p.2 := by
      ext p; simp [φ]
    rw [heq]
    exact map_linearCombo_stdGaussian_prod (by norm_num)
  · rw [Measure.map_map (by fun_prop) hφ]
    change P.map Prod.snd = stdGaussian E
    exact Measure.snd_prod
  · rw [Measure.map_map (by fun_prop) hφ]
    have heq : (fun x : E × E × E ↦ x.1 + x.2.1 + x.2.2) ∘ φ = Prod.snd := by
      ext p; simp [φ]
    rw [heq]
    exact Measure.snd_prod

/-- The point mass at zero `Measure.dirac 0` satisfies `IsThreeGaussianSumLaw` unconditionally via
equiangular centered Gaussians `(Z₁, -Z₁/2 + (√3/2)Z₂, -Z₁/2 - (√3/2)Z₂)`. -/
theorem isThreeGaussianSumLaw_dirac_zero : IsThreeGaussianSumLaw (Measure.dirac (0 : E)) := by
  let P := (stdGaussian E).prod (stdGaussian E)
  let a : ℝ := -1 / 2
  let b : ℝ := Real.sqrt 3 / 2
  let φ : E × E → E × E × E := fun p ↦ (p.1, a • p.1 + b • p.2, a • p.1 + (-b) • p.2)
  have hφ : Measurable φ := by fun_prop
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hab' : a ^ 2 + (-b) ^ 2 = 1 := by simpa [neg_sq] using hab
  refine ⟨P.map φ, (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance,
    ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) hφ]
    change P.map Prod.fst = stdGaussian E
    exact Measure.fst_prod
  · rw [Measure.map_map (by fun_prop) hφ]
    exact map_linearCombo_stdGaussian_prod hab
  · rw [Measure.map_map (by fun_prop) hφ]
    exact map_linearCombo_stdGaussian_prod hab'
  · rw [Measure.map_map (by fun_prop) hφ]
    have hzero : (fun x : E × E × E ↦ x.1 + x.2.1 + x.2.2) ∘ φ = fun _ ↦ (0 : E) := by
      ext p
      dsimp [φ, a, b]
      module
    rw [hzero, Measure.map_const, measure_univ, one_smul]

end ThreeGaussianSumLaw

section HuaSongTudoseHypothesis

/-- The three-Gaussian convex-order representation property on `EuclideanSpace ℝ (Fin d)`: every
Borel measure `μ` with `ConvexOrder μ (stdGaussian (EuclideanSpace ℝ (Fin d)))` is the law of
the sum of three marginally standard Gaussian vectors. -/
def HuaSongTudoseThreeGaussianHypothesisAt (d : ℕ) : Prop :=
  ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
    ConvexOrder μ (stdGaussian (EuclideanSpace ℝ (Fin d))) → IsThreeGaussianSumLaw μ

/-- Definitional unfolding of `ProbabilityTheory.HuaSongTudoseThreeGaussianHypothesisAt`. -/
lemma huaSongTudoseThreeGaussianHypothesisAt_def (d : ℕ) :
    HuaSongTudoseThreeGaussianHypothesisAt d =
      (∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
        ConvexOrder μ (stdGaussian (EuclideanSpace ℝ (Fin d))) → IsThreeGaussianSumLaw μ) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.HuaSongTudoseThreeGaussianHypothesisAt`. -/
lemma huaSongTudoseThreeGaussianHypothesisAt_iff (d : ℕ) :
    HuaSongTudoseThreeGaussianHypothesisAt d ↔
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
        ConvexOrder μ (stdGaussian (EuclideanSpace ℝ (Fin d))) → IsThreeGaussianSumLaw μ :=
  Iff.rfl

/-- The three-Gaussian convex-order representation property in universe `u`: for every
finite-dimensional real inner product space `E : Type u` and every measure `μ` with
`ConvexOrder μ (stdGaussian E)`, `μ` satisfies `IsThreeGaussianSumLaw`. -/
def HuaSongTudoseThreeGaussianHypothesis.{u} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E),
    ConvexOrder μ (stdGaussian E) → IsThreeGaussianSumLaw μ

/-- Definitional unfolding of `ProbabilityTheory.HuaSongTudoseThreeGaussianHypothesis`. -/
lemma huaSongTudoseThreeGaussianHypothesis_def.{u} :
    HuaSongTudoseThreeGaussianHypothesis.{u} =
      (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (μ : Measure E),
        ConvexOrder μ (stdGaussian E) → IsThreeGaussianSumLaw μ) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.HuaSongTudoseThreeGaussianHypothesis`. -/
lemma huaSongTudoseThreeGaussianHypothesis_iff.{u} :
    HuaSongTudoseThreeGaussianHypothesis.{u} ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (μ : Measure E),
        ConvexOrder μ (stdGaussian E) → IsThreeGaussianSumLaw μ :=
  Iff.rfl

/-- Linear isometric equivalences preserve `HasFiniteFirstMoment`. -/
theorem hasFiniteFirstMoment_map_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} (hμ : HasFiniteFirstMoment μ) (e : E ≃ₗᵢ[ℝ] F) :
    HasFiniteFirstMoment (μ.map e) := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have := e.finiteDimensional
  rw [hasFiniteFirstMoment_iff]
  refine ⟨(Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr hprob, ?_⟩
  rw [integrable_map_measure continuous_id.aestronglyMeasurable
    e.continuous.measurable.aemeasurable]
  change Integrable (fun x ↦ e x) μ
  have heq : (fun x ↦ e x) = e.toContinuousLinearEquiv.toContinuousLinearMap ∘ id := rfl
  rw [heq]
  exact e.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hμ.integrable_id

/-- Linear isometric equivalences preserve `ConvexOrder`. -/
theorem convexOrder_map_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ ν : Measure E} (h : ConvexOrder μ ν) (e : E ≃ₗᵢ[ℝ] F) :
    ConvexOrder (μ.map e) (ν.map e) := by
  rw [convexOrder_iff]
  refine ⟨hasFiniteFirstMoment_map_linearIsometryEquiv h.hasFiniteFirstMoment_left e,
    hasFiniteFirstMoment_map_linearIsometryEquiv h.hasFiniteFirstMoment_right e, ?_⟩
  intro f hfc hfcont hfμ hfν
  rw [integral_map e.continuous.measurable.aemeasurable hfcont.aestronglyMeasurable,
    integral_map e.continuous.measurable.aemeasurable hfcont.aestronglyMeasurable]
  have hf_comp_conv : ConvexOn ℝ Set.univ (f ∘ e) :=
    hfc.comp_linearMap e.toLinearMap
  have hf_comp_cont : Continuous (f ∘ e) := hfcont.comp e.continuous
  have hf_comp_μ : Integrable (f ∘ e) μ :=
    (integrable_map_measure hfcont.aestronglyMeasurable
      e.continuous.measurable.aemeasurable).mp hfμ
  have hf_comp_ν : Integrable (f ∘ e) ν :=
    (integrable_map_measure hfcont.aestronglyMeasurable
      e.continuous.measurable.aemeasurable).mp hfν
  exact h.integral_le hf_comp_conv hf_comp_cont hf_comp_μ hf_comp_ν

/-- Every finite-dimensional real inner product space is isometrically invariant for
three-Gaussian sum representations, yielding equivalence between the abstract
finite-dimensional formulation and the coordinate formulation on `EuclideanSpace ℝ (Fin d)`. -/
theorem huaSongTudoseThreeGaussianHypothesis_iff_forall_euclideanSpace :
    HuaSongTudoseThreeGaussianHypothesis.{0} ↔
      ∀ d : ℕ, HuaSongTudoseThreeGaussianHypothesisAt d := by
  constructor
  · intro h d μ hcx
    exact h (EuclideanSpace ℝ (Fin d)) μ hcx
  · intro h E _ _ _ _ _ μ hcx
    let d := Module.finrank ℝ E
    let b := stdOrthonormalBasis ℝ E
    let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (EuclideanSpace.basisFun (Fin d) ℝ).equiv b
      (Equiv.refl (Fin d))
    have hcx' : ConvexOrder (μ.map e.symm) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hstd := convexOrder_map_linearIsometryEquiv hcx e.symm
      rwa [stdGaussian_map e.symm] at hstd
    have hsum := h d (μ.map e.symm) hcx'
    have hres := hsum.map_linearIsometryEquiv e
    rwa [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      show (⇑e ∘ ⇑e.symm) = id by ext x; simp, Measure.map_id] at hres

/-- Under `HuaSongTudoseThreeGaussianHypothesis`, every `μ` dominated by `stdGaussian E` in
convex order satisfies the three-set Talagrand union bound on any `B ⊇ A₁ + A₂ + A₃`. -/
theorem HuaSongTudoseThreeGaussianHypothesis.measureReal_le_of_add_subset.{u} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hHST : HuaSongTudoseThreeGaussianHypothesis.{u}) {μ : Measure E}
    (hcx : ConvexOrder μ (stdGaussian E)) {A₁ A₂ A₃ B : Set E}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hB : MeasurableSet B) (hsub : A₁ + A₂ + A₃ ⊆ B) :
    (stdGaussian E).real A₁ + (stdGaussian E).real A₂ + (stdGaussian E).real A₃ - 2 ≤
      μ.real B :=
  (hHST E μ hcx).measureReal_le_of_add_subset hA₁ hA₂ hA₃ hB hsub

/-- Coordinate specialization of the three-set union bound under
`HuaSongTudoseThreeGaussianHypothesisAt d`. -/
theorem HuaSongTudoseThreeGaussianHypothesisAt.measureReal_le_of_add_subset {d : ℕ}
    (hHST : HuaSongTudoseThreeGaussianHypothesisAt d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hcx : ConvexOrder μ (stdGaussian (EuclideanSpace ℝ (Fin d))))
    {A₁ A₂ A₃ B : Set (EuclideanSpace ℝ (Fin d))}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hB : MeasurableSet B) (hsub : A₁ + A₂ + A₃ ⊆ B) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real A₁ +
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real A₂ +
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real A₃ - 2 ≤
      μ.real B :=
  (hHST μ hcx).measureReal_le_of_add_subset hA₁ hA₂ hA₃ hB hsub

end HuaSongTudoseHypothesis

end ProbabilityTheory
