module

public import PaperLib.Probability.InteractingParticle.ExclusionStirring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Symmetric Exclusion Semigroup, Generator, Resolvent, and Variational Energy Bound

Constructs the finite-volume generator `truncExclusionGen`, carré du champ
`truncExclusionCarreDuChamp`, Markov semigroup `truncExclusionSemigroup`, and resolvent
`truncExclusionResolvent` for the symmetric exclusion process on an arbitrary countable site space
`S`, together with their infinite-volume graphical limits `exclusionSemigroup` and
`exclusionResolvent`. Establishes `L²(ν_b)`-symmetry and Dirichlet-form identities, the
Chapman–Kolmogorov semigroup property, Kolmogorov forward/backward equations, `L²(ν_b)`
self-adjointness, the resolvent equation and Dirichlet energy identity, monotone exhaustion
convergence along `F n ↑ S`, and the variational resolvent energy bound
`∫ f · R_λ f dν_b ≤ 4 B`, under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.truncExclusionGen`,
  `PaperLib.ProbabilityTheory.truncExclusionCarreDuChamp`: finite-volume exclusion generator and
  carré du champ.
* `PaperLib.ProbabilityTheory.truncExclusionSemigroup`,
  `PaperLib.ProbabilityTheory.exclusionSemigroup`: finite- and infinite-volume symmetric exclusion
  Markov semigroups.
* `PaperLib.ProbabilityTheory.truncExclusionResolvent`,
  `PaperLib.ProbabilityTheory.exclusionResolvent`: finite- and infinite-volume exclusion resolvents.

## Main results

* `PaperLib.ProbabilityTheory.truncExclusionSemigroup_add`: Chapman–Kolmogorov semigroup identity.
* `PaperLib.ProbabilityTheory.integral_mul_truncExclusionSemigroup`: `L²(ν_b)` self-adjointness of
  the finite-volume exclusion semigroup.
* `PaperLib.ProbabilityTheory.hasDerivWithinAt_truncExclusionSemigroup`: Kolmogorov forward
  equation.
* `PaperLib.ProbabilityTheory.truncExclusionResolvent_eq`,
  `PaperLib.ProbabilityTheory.truncExclusionResolvent_energy_eq`: finite-volume resolvent equation
  and Dirichlet energy identity.
* `PaperLib.ProbabilityTheory.tendsto_truncExclusionSemigroup`,
  `PaperLib.ProbabilityTheory.tendsto_truncExclusionResolvent`: monotone exhaustion convergence.
* `PaperLib.ProbabilityTheory.integral_mul_exclusionResolvent_le`: variational resolvent energy
  bound.

## References

* T. M. Liggett, *Interacting Particle Systems*, Grundlehren der mathematischen Wissenschaften 276,
  Springer-Verlag, New York, 1985, Chapters I and VIII. ISBN: `978-0-387-96069-2`.
* C. Kipnis and C. Landim, *Scaling Limits of Interacting Particle Systems*, Grundlehren der
  mathematischen Wissenschaften 320, Springer-Verlag, Berlin, 1999, Appendix 1, §§1.5–1.6.
  ISBN: `978-3-540-64913-7`.
-/

public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory
variable {S : Type*}

private lemma continuous_sum_fin {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_fin {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_fin {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using
      (integral_add (hf a (Finset.mem_insert_self _ _)) (integrable_sum_fin s hs)).trans
        (by rw [ih hs])

private lemma abs_integral_le_integral_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) : |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

/-! ### Part 1: Finite-Volume Generator, Carré du Champ, and Dirichlet Form -/
section Generator

/-- Finite-volume symmetric exclusion generator on `F : Finset S`. -/
def truncExclusionGen (c : S → S → ℝ) (F : Finset S) (g : (S → Bool) → ℝ) (η : S → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y * (g (swapCoord x y η) - g η)

/-- Definitional expansion of `truncExclusionGen`. -/
theorem truncExclusionGen_def (c : S → S → ℝ) (F : Finset S) (g : (S → Bool) → ℝ)
    (η : S → Bool) :
    truncExclusionGen c F g η =
      (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y * (g (swapCoord x y η) - g η) := by rfl

/-- Finite-volume carré du champ operator on `F : Finset S`. -/
def truncExclusionCarreDuChamp (c : S → S → ℝ) (F : Finset S) (g : (S → Bool) → ℝ)
    (η : S → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y * (g (swapCoord x y η) - g η) ^ 2

/-- Definitional expansion of `truncExclusionCarreDuChamp`. -/
theorem truncExclusionCarreDuChamp_def (c : S → S → ℝ) (F : Finset S) (g : (S → Bool) → ℝ)
    (η : S → Bool) :
    truncExclusionCarreDuChamp c F g η =
      (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y * (g (swapCoord x y η) - g η) ^ 2 := by rfl

private lemma continuous_swapCoord (x y : S) : Continuous (swapCoord x y) :=
  continuous_pi fun z ↦ by
    simpa only [swapCoord_def, Function.comp_apply] using
      continuous_apply (@Equiv.swap S (Classical.decEq S) x y z)

/-- Continuity of `truncExclusionGen c F g` for continuous `g`. -/
@[continuity, fun_prop]
theorem continuous_truncExclusionGen (c : S → S → ℝ) (F : Finset S) {g : (S → Bool) → ℝ}
    (hg : Continuous g) : Continuous (truncExclusionGen c F g) := by
  simp only [funext (truncExclusionGen_def c F g)]
  exact continuous_const.mul (continuous_sum_fin F fun x _ ↦ continuous_sum_fin F fun y _ ↦
    continuous_const.mul ((hg.comp (continuous_swapCoord x y)).sub hg))

/-- Continuity of `truncExclusionCarreDuChamp c F g` for continuous `g`. -/
@[continuity, fun_prop]
theorem continuous_truncExclusionCarreDuChamp (c : S → S → ℝ) (F : Finset S) {g : (S → Bool) → ℝ}
    (hg : Continuous g) : Continuous (truncExclusionCarreDuChamp c F g) := by
  simp only [funext (truncExclusionCarreDuChamp_def c F g)]
  exact continuous_const.mul (continuous_sum_fin F fun x _ ↦ continuous_sum_fin F fun y _ ↦
    continuous_const.mul (((hg.comp (continuous_swapCoord x y)).sub hg).pow 2))

/-- Algebraic carré du champ identity `Γ_F(g) = L_F(g²) - 2 g L_F(g)`. -/
theorem truncExclusionCarreDuChamp_eq_gen_sq_sub (c : S → S → ℝ) (F : Finset S)
    (g : (S → Bool) → ℝ) (η : S → Bool) :
    truncExclusionCarreDuChamp c F g η =
      truncExclusionGen c F (fun η' ↦ g η' ^ 2) η - 2 * g η * truncExclusionGen c F g η := by
  simp only [truncExclusionCarreDuChamp_def, truncExclusionGen_def]
  simp_rw [show ∀ x y, c x y * (g (swapCoord x y η) - g η) ^ 2 =
      c x y * (g (swapCoord x y η) ^ 2 - g η ^ 2) -
        2 * g η * (c x y * (g (swapCoord x y η) - g η)) from fun x y ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma tsum_truncRate_eq_sum (c : S → S → ℝ) (F : Finset S) (h : S → S → ℝ) :
    (∑' x, ∑' y, truncRate c F x y * h x y) = ∑ x ∈ F, ∑ y ∈ F, c x y * h x y := by
  classical
  rw [tsum_eq_sum (s := F) fun x hx ↦ by simp [truncRate_def, hx]]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [tsum_eq_sum (s := F) fun y hy ↦ by simp [truncRate_def, hx, hy]]
  exact Finset.sum_congr rfl fun y hy ↦ by simp [truncRate_def, hx, hy]

private lemma tsum_prod_truncRate_eq_sum (c : S → S → ℝ) (F : Finset S) (h : S → S → ℝ) :
    (∑' p : S × S, truncRate c F p.1 p.2 * h p.1 p.2) = ∑ x ∈ F, ∑ y ∈ F, c x y * h x y := by
  classical
  rw [tsum_eq_sum (s := F ×ˢ F) fun p hp ↦ by
    have hnot : ¬ (p.1 ∈ F ∧ p.2 ∈ F) := fun h' ↦ hp (Finset.mem_product.mpr h')
    simp [truncRate_def, hnot], Finset.sum_product]
  exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
    simp [truncRate_def, hx, hy]

/-- Action of `truncExclusionGen` on a linear exclusion field `exclusionField b w`. -/
theorem truncExclusionGen_exclusionField {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) (b : ℝ) {w : S → ℝ} (hw : Summable w) (η : S → Bool) :
    truncExclusionGen c F (exclusionField b w) η =
      exclusionField b (exclusionDriftWeight (truncRate c F) w) η := by
  rw [← generator_exclusionField (isSymmetricExclusionRate_truncRate hc F) b hw η,
    truncExclusionGen_def]
  congr 1
  simpa [bondSwapDiff_apply] using
    (tsum_truncRate_eq_sum c F fun x y ↦ bondSwapDiff x y (exclusionField b w) η).symm

/-- Action of `truncExclusionCarreDuChamp` on a linear exclusion field `exclusionField b w`. -/
theorem truncExclusionCarreDuChamp_exclusionField (c : S → S → ℝ) (F : Finset S) (b : ℝ)
    {w : S → ℝ} (hw : Summable w) (η : S → Bool) :
    truncExclusionCarreDuChamp c F (exclusionField b w) η =
      exclusionCarreDuChamp (truncRate c F) w η := by
  rw [truncExclusionCarreDuChamp_def, exclusionCarreDuChamp_def, tsum_truncRate_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [exclusionField_swapCoord b hw x y η]; ring

private lemma memLp_two_of_continuous [Countable S] (b : unitInterval) {g : (S → Bool) → ℝ}
    (hg : Continuous g) : MemLp g 2 (bernoulliHomMeasure S b) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.measurable.aestronglyMeasurable M (ae_of_all _ fun η ↦ hM η trivial)

private lemma exists_abs_le_of_continuous {g : (S → Bool) → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η : S → Bool, |g η| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun η ↦
    (Real.norm_eq_abs (g η) ▸ hM η trivial).trans (le_max_left _ _)⟩

private lemma integral_comp_swapCoord (b : unitInterval) (x y : S) (f : (S → Bool) → ℝ) :
    ∫ η, f (swapCoord x y η) ∂bernoulliHomMeasure S b = ∫ η, f η ∂bernoulliHomMeasure S b := by
  have hmp : MeasurePreserving (swapCoordEquiv x y)
      (bernoulliHomMeasure S b) (bernoulliHomMeasure S b) := by
    simpa only [coe_swapCoordEquiv] using measurePreserving_swapCoord_bernoulliHomMeasure x y b
  simpa only [swapCoordEquiv_apply] using hmp.integral_comp' f

private lemma integrable_mul_pointwise {ν : Measure (S → Bool)} {g h : (S → Bool) → ℝ}
    (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) : Integrable (fun η ↦ g η * h η) ν :=
  hg.integrable_mul hh

private lemma memLp_comp_swapCoord (b : unitInterval) (x y : S) {g : (S → Bool) → ℝ}
    (hg : MemLp g 2 (bernoulliHomMeasure S b)) :
    MemLp (fun η ↦ g (swapCoord x y η)) 2 (bernoulliHomMeasure S b) :=
  hg.comp_measurePreserving (measurePreserving_swapCoord_bernoulliHomMeasure x y b)

/-- `L²(ν_b)`-symmetry of the finite-volume exclusion generator `truncExclusionGen`. -/
theorem integral_mul_truncExclusionGen (c : S → S → ℝ) (F : Finset S) (b : unitInterval)
    {g h : (S → Bool) → ℝ} (hg : MemLp g 2 (bernoulliHomMeasure S b))
    (hh : MemLp h 2 (bernoulliHomMeasure S b)) :
    ∫ η, g η * truncExclusionGen c F h η ∂bernoulliHomMeasure S b =
      ∫ η, truncExclusionGen c F g η * h η ∂bernoulliHomMeasure S b := by
  let ν := bernoulliHomMeasure S b
  have h1 : ∀ x y, Integrable (fun η ↦ c x y * (g η * h (swapCoord x y η) - g η * h η)) ν :=
    fun x y ↦ ((integrable_mul_pointwise hg (memLp_comp_swapCoord b x y hh)).sub
      (integrable_mul_pointwise hg hh)).const_mul (c x y)
  have h2 : ∀ x y, Integrable (fun η ↦ c x y * (g (swapCoord x y η) * h η - g η * h η)) ν :=
    fun x y ↦ ((integrable_mul_pointwise (memLp_comp_swapCoord b x y hg) hh).sub
      (integrable_mul_pointwise hg hh)).const_mul (c x y)
  rw [show (fun η ↦ g η * truncExclusionGen c F h η) = fun η ↦ (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F,
        c x y * (g η * h (swapCoord x y η) - g η * h η) by
      ext η; simp only [truncExclusionGen_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring,
    show (fun η ↦ truncExclusionGen c F g η * h η) = fun η ↦ (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F,
        c x y * (g (swapCoord x y η) * h η - g η * h η) by
      ext η; simp only [truncExclusionGen_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring,
    integral_const_mul, integral_const_mul,
    integral_sum_fin F fun x _ ↦ integrable_sum_fin F fun y _ ↦ h1 x y,
    integral_sum_fin F fun x _ ↦ integrable_sum_fin F fun y _ ↦ h2 x y]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_sum_fin F fun y _ ↦ h1 x y, integral_sum_fin F fun y _ ↦ h2 x y]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    integral_sub (integrable_mul_pointwise hg (memLp_comp_swapCoord b x y hh))
      (integrable_mul_pointwise hg hh),
    integral_sub (integrable_mul_pointwise (memLp_comp_swapCoord b x y hg) hh)
      (integrable_mul_pointwise hg hh)]
  congr 2
  simpa only [swapCoord_swapCoord] using
    (integral_comp_swapCoord b x y fun η ↦ g η * h (swapCoord x y η)).symm

/-- Integration by parts: `∫ g L_F g dν_b = -E_{c_F}(g)`. -/
theorem integral_mul_truncExclusionGen_eq_neg_dirichletForm (c : S → S → ℝ) (F : Finset S)
    (b : unitInterval) {g : (S → Bool) → ℝ} (hg : MemLp g 2 (bernoulliHomMeasure S b)) :
    ∫ η, g η * truncExclusionGen c F g η ∂bernoulliHomMeasure S b =
      -exclusionDirichletForm (truncRate c F) b g := by
  let ν := bernoulliHomMeasure S b
  have h1 : ∀ x y, Integrable (fun η ↦ c x y * (g η * g (swapCoord x y η) - g η * g η)) ν :=
    fun x y ↦ ((integrable_mul_pointwise hg (memLp_comp_swapCoord b x y hg)).sub
      (integrable_mul_pointwise hg hg)).const_mul (c x y)
  rw [show (fun η ↦ g η * truncExclusionGen c F g η) = fun η ↦ (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F,
        c x y * (g η * g (swapCoord x y η) - g η * g η) by
      ext η; simp only [truncExclusionGen_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring,
    integral_const_mul, integral_sum_fin F fun x _ ↦ integrable_sum_fin F fun y _ ↦ h1 x y,
    exclusionDirichletForm_def,
    tsum_prod_truncRate_eq_sum c F fun x y ↦ exclusionBondIntegral b x y g]
  have hbond : ∀ x y, ∫ η, (g η * g (swapCoord x y η) - g η * g η) ∂ν =
      -(1 / 2 : ℝ) * exclusionBondIntegral b x y g := fun x y ↦ by
    have hsw := memLp_comp_swapCoord b x y hg
    have hint1 : Integrable (fun η ↦ g (swapCoord x y η) * g (swapCoord x y η) -
        2 * (g η * g (swapCoord x y η))) ν :=
      (integrable_mul_pointwise hsw hsw).sub ((integrable_mul_pointwise hg hsw).const_mul 2)
    rw [exclusionBondIntegral_def, show (fun η ↦ (g (swapCoord x y η) - g η) ^ 2) = fun η ↦
        (g (swapCoord x y η) * g (swapCoord x y η) - 2 * (g η * g (swapCoord x y η))) +
          g η * g η by ext η; ring,
      integral_add hint1 (integrable_mul_pointwise hg hg),
      integral_sub (integrable_mul_pointwise hsw hsw)
        ((integrable_mul_pointwise hg hsw).const_mul 2),
      integral_const_mul, integral_comp_swapCoord b x y fun η ↦ g η * g η,
      integral_sub (integrable_mul_pointwise hg hsw) (integrable_mul_pointwise hg hg)]
    ring
  simp_rw [integral_sum_fin F fun y _ ↦ h1 _ y, integral_const_mul, hbond]
  simp_rw [show ∀ x, ∑ y ∈ F, c x y * (-(1 / 2 : ℝ) * exclusionBondIntegral b x y g) =
      -(1 / 2 : ℝ) * ∑ y ∈ F, c x y * exclusionBondIntegral b x y g from fun x ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring, ← Finset.mul_sum]; ring

/-- Integrated carré du champ equals twice the truncated Dirichlet form. -/
theorem integral_truncExclusionCarreDuChamp_eq_two_mul_dirichletForm (c : S → S → ℝ) (F : Finset S)
    (b : unitInterval) {g : (S → Bool) → ℝ} (hg : MemLp g 2 (bernoulliHomMeasure S b)) :
    ∫ η, truncExclusionCarreDuChamp c F g η ∂bernoulliHomMeasure S b =
      2 * exclusionDirichletForm (truncRate c F) b g := by
  let ν := bernoulliHomMeasure S b
  have hterm : ∀ x y, Integrable (fun η ↦ c x y * (g (swapCoord x y η) - g η) ^ 2) ν :=
    fun x y ↦ (((memLp_comp_swapCoord b x y hg).sub hg).integrable_sq).const_mul (c x y)
  simp only [funext (truncExclusionCarreDuChamp_def c F g), exclusionDirichletForm_def]
  rw [tsum_prod_truncRate_eq_sum c F fun x y ↦ exclusionBondIntegral b x y g, integral_const_mul,
    integral_sum_fin F fun x _ ↦ integrable_sum_fin F fun y _ ↦ hterm x y]
  simp_rw [integral_sum_fin F fun y _ ↦ hterm _ y, integral_const_mul]
  dsimp only [ν]; simp_rw [← exclusionBondIntegral_def]; ring

end Generator

/-! ### Part 2: Finite-Volume Semigroup, Kolmogorov Equations, and Self-Adjointness -/
section TruncSemigroup

/-- Finite-volume symmetric exclusion semigroup built from the graphical stirring representation. -/
def truncExclusionSemigroup (c : S → S → ℝ) (F : Finset S) (t : ℝ) (g : (S → Bool) → ℝ)
    (η : S → Bool) : ℝ :=
  ∫ ω, g (fun x ↦ η (stirBwd (truncRate c F) 0 t ω x)) ∂exclusionClockMeasure S

/-- Definitional expansion of `truncExclusionSemigroup`. -/
theorem truncExclusionSemigroup_def (c : S → S → ℝ) (F : Finset S) (t : ℝ) (g : (S → Bool) → ℝ)
    (η : S → Bool) :
    truncExclusionSemigroup c F t g η =
      ∫ ω, g (fun x ↦ η (stirBwd (truncRate c F) 0 t ω x)) ∂exclusionClockMeasure S := by rfl

/-- At time `0`, `truncExclusionSemigroup` is the identity operator. -/
@[simp]
theorem truncExclusionSemigroup_zero (c : S → S → ℝ) (F : Finset S) (g : (S → Bool) → ℝ)
    (η : S → Bool) : truncExclusionSemigroup c F 0 g η = g η := by
  simp [truncExclusionSemigroup_def, stirBwd_self]

/-- Sup-norm contraction of `truncExclusionSemigroup`. -/
theorem abs_truncExclusionSemigroup_le (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    {g : (S → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ η, |g η| ≤ M) (η : S → Bool) :
    |truncExclusionSemigroup c F t g η| ≤ M := by
  rw [truncExclusionSemigroup_def]
  by_cases hInt : Integrable (fun ω ↦ g (fun x ↦ η (stirBwd (truncRate c F) 0 t ω x)))
      (exclusionClockMeasure S)
  · exact (abs_integral_le_integral_abs _).trans <|
      (integral_mono hInt.abs (integrable_const M) fun _ ↦ hg _).trans (by simp)
  · rw [integral_undef hInt, abs_zero]; exact hM

private def finMapExtend (F : Finset S) (σ : F → F) (x : S) : S :=
  @dite S (x ∈ F) (Classical.propDecidable _) (fun hx ↦ (σ ⟨x, hx⟩ : S)) (fun _ ↦ x)

private lemma finMapExtend_mem (F : Finset S) (σ : F → F) {x : S} (hx : x ∈ F) :
    finMapExtend F σ x = (σ ⟨x, hx⟩ : S) := by classical simp [finMapExtend, hx]

private lemma finMapExtend_notMem (F : Finset S) (σ : F → F) {x : S} (hx : x ∉ F) :
    finMapExtend F σ x = x := by classical simp [finMapExtend, hx]

private lemma finMapExtend_comp (F : Finset S) (σ τ : F → F) (x : S) :
    finMapExtend F σ (finMapExtend F τ x) = finMapExtend F (σ ∘ τ) x := by
  by_cases hx : x ∈ F
  · rw [finMapExtend_mem F τ hx, finMapExtend_mem F σ (τ ⟨x, hx⟩).2,
      finMapExtend_mem F (σ ∘ τ) hx]; rfl
  · rw [finMapExtend_notMem F τ hx, finMapExtend_notMem F σ hx, finMapExtend_notMem F (σ ∘ τ) hx]

private def stirBwdRestrict (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    (ω : ExclusionClockSample S) : F → F :=
  fun x ↦ ⟨stirBwd (truncRate c F) 0 t ω x.1, stirBwd_truncRate_mem 0 t ω x.2⟩

private lemma stirBwd_truncRate_eq_finMapExtend (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    (ω : ExclusionClockSample S) (x : S) :
    stirBwd (truncRate c F) 0 t ω x = finMapExtend F (stirBwdRestrict c F t ω) x := by
  by_cases hx : x ∈ F
  · rw [finMapExtend_mem F _ hx]; rfl
  · rw [finMapExtend_notMem F _ hx, stirBwd_truncRate_of_notMem 0 t ω hx]

private def stirBwdEvent (c : S → S → ℝ) (F : Finset S) (t : ℝ) (σ : F → F) :
    Set (ExclusionClockSample S) :=
  {ω | stirBwdRestrict c F t ω = σ}

private lemma measurableSet_stirBwdEvent [Countable S] (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    (σ : F → F) : MeasurableSet (stirBwdEvent c F t σ) := by
  rw [show stirBwdEvent c F t σ =
      ⋂ x : F, {ω : ExclusionClockSample S | stirBwd (truncRate c F) 0 t ω x.1 = (σ x).1} by
    ext ω; simp [stirBwdEvent, stirBwdRestrict, funext_iff, Subtype.ext_iff]]
  exact MeasurableSet.iInter fun x ↦ measurableSet_stirBwd_eq (truncRate c F) 0 t x.1 (σ x).1

private lemma stirBwd_finSum_eq [DecidableEq S] (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    (g : (S → Bool) → ℝ) (η : S → Bool) :
    (fun ω ↦ g (fun x ↦ η (stirBwd (truncRate c F) 0 t ω x))) =
      fun ω ↦ ∑ σ : F → F, (stirBwdEvent c F t σ).indicator
        (fun _ ↦ g (fun x ↦ η (finMapExtend F σ x))) ω := by
  ext ω
  rw [Finset.sum_eq_single (stirBwdRestrict c F t ω)]
  · rw [Set.indicator_of_mem (show ω ∈ stirBwdEvent c F t _ from rfl)]
    congr 1; ext x; rw [stirBwd_truncRate_eq_finMapExtend]
  · exact fun σ _ hne ↦
      Set.indicator_of_notMem (fun h : stirBwdRestrict c F t ω = σ ↦ hne h.symm) _
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma integrable_comp_stirBwd_truncRate [Countable S] (c : S → S → ℝ) (F : Finset S)
    (t : ℝ) (g : (S → Bool) → ℝ) (η : S → Bool) :
    Integrable (fun ω ↦ g (fun x ↦ η (stirBwd (truncRate c F) 0 t ω x)))
      (exclusionClockMeasure S) := by
  classical
  rw [stirBwd_finSum_eq]
  exact integrable_sum_fin Finset.univ fun σ _ ↦
    (integrable_const _).indicator (measurableSet_stirBwdEvent c F t σ)

private lemma truncExclusionSemigroup_eq_finSum [Countable S] [DecidableEq S]
    (c : S → S → ℝ) (F : Finset S) (t : ℝ) (g : (S → Bool) → ℝ) (η : S → Bool) :
    truncExclusionSemigroup c F t g η =
      ∑ σ : F → F, (exclusionClockMeasure S).real (stirBwdEvent c F t σ) *
        g (fun x ↦ η (finMapExtend F σ x)) := by
  rw [truncExclusionSemigroup_def, stirBwd_finSum_eq, integral_sum_fin Finset.univ fun σ _ ↦
    (integrable_const _).indicator (measurableSet_stirBwdEvent c F t σ)]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [integral_indicator_const _ (measurableSet_stirBwdEvent c F t σ), smul_eq_mul]

private lemma sum_measureReal_stirBwdEvent [Countable S] [DecidableEq S]
    (c : S → S → ℝ) (F : Finset S) (t : ℝ) :
    ∑ σ : F → F, (exclusionClockMeasure S).real (stirBwdEvent c F t σ) = 1 := by
  simpa [truncExclusionSemigroup_def] using
    (truncExclusionSemigroup_eq_finSum c F t (fun _ ↦ (1 : ℝ)) (fun _ ↦ false)).symm

private lemma abs_sum_stirBwdEvent_mul_le [Countable S] [DecidableEq S]
    (c : S → S → ℝ) (F : Finset S) (t : ℝ) {u : (F → F) → ℝ} {B : ℝ}
    (hB : ∀ σ, |u σ| ≤ B) :
    |∑ σ : F → F, (exclusionClockMeasure S).real (stirBwdEvent c F t σ) * u σ| ≤ B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun σ ↦ (exclusionClockMeasure S).real (stirBwdEvent c F t σ) * B)
      fun σ _ ↦ by
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hB σ) measureReal_nonneg).trans <| by
    rw [← Finset.sum_mul, sum_measureReal_stirBwdEvent, one_mul]

/-- Continuity of `truncExclusionSemigroup c F t g` for continuous `g`. -/
@[continuity, fun_prop]
theorem continuous_truncExclusionSemigroup [Countable S] (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    {g : (S → Bool) → ℝ} (hg : Continuous g) : Continuous (truncExclusionSemigroup c F t g) := by
  classical
  simp only [funext (truncExclusionSemigroup_eq_finSum c F t g)]
  exact continuous_sum_fin Finset.univ fun σ _ ↦
    continuous_const.mul (hg.comp (continuous_pi fun x ↦ continuous_apply (finMapExtend F σ x)))

/-- Chapman–Kolmogorov semigroup identity `P^F_{s+t} = P^F_s ∘ P^F_t`. -/
theorem truncExclusionSemigroup_add [Countable S] {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (g : (S → Bool) → ℝ) (η : S → Bool) :
    truncExclusionSemigroup c F (s + t) g η =
      truncExclusionSemigroup c F s (truncExclusionSemigroup c F t g) η := by
  classical
  let cF := truncRate c F; let hcF := isSymmetricExclusionRate_truncRate hc F
  let s' : ℝ≥0 := Real.toNNReal s; let t' : ℝ≥0 := Real.toNNReal t
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal s hs
  have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht
  let μ := exclusionClockMeasure S
  let tr := exclusionTruncClock cF s'; let sh := exclusionShiftClock cF s'
  let A (σ : F → F) := stirBwdEvent c F s σ; let B (τ : F → F) := stirBwdEvent c F t τ
  have hA : ∀ σ, MeasurableSet (A σ) := measurableSet_stirBwdEvent c F s
  have hB : ∀ τ, MeasurableSet (B τ) := measurableSet_stirBwdEvent c F t
  have htr_m : ∀ σ, MeasurableSet (tr ⁻¹' A σ) := fun σ ↦
    measurable_exclusionTruncClock cF s' (hA σ)
  have hsh_m : ∀ τ, MeasurableSet (sh ⁻¹' B τ) := fun τ ↦
    measurable_exclusionShiftClock cF s' (hB τ)
  have hae_eq : (fun ω ↦ g (fun x ↦ η (stirBwd cF 0 (s + t) ω x))) =ᵐ[μ]
      fun ω ↦ ∑ σ : F → F, ∑ τ : F → F, ((tr ⁻¹' A σ) ∩ (sh ⁻¹' B τ)).indicator
        (fun _ ↦ g (fun x ↦ η (finMapExtend F σ (finMapExtend F τ x)))) ω := by
    filter_upwards [ae_stirBwd_add hcF s' t'] with ω hω
    rw [hs', ht'] at hω
    rw [Finset.sum_eq_single (stirBwdRestrict c F s (tr ω))]
    · rw [Finset.sum_eq_single (stirBwdRestrict c F t (sh ω))]
      · rw [Set.indicator_of_mem (show ω ∈ (tr ⁻¹' A _) ∩ (sh ⁻¹' B _) from ⟨rfl, rfl⟩)]
        congr 1; ext x
        rw [hω x, stirBwd_truncRate_eq_finMapExtend c F s (tr ω),
          stirBwd_truncRate_eq_finMapExtend c F t (sh ω)]
      · exact fun τ _ hne ↦ Set.indicator_of_notMem
          (fun h : ω ∈ (tr ⁻¹' A _) ∩ (sh ⁻¹' B τ) ↦ hne h.2.symm) _
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact fun σ _ hne ↦ Finset.sum_eq_zero fun τ _ ↦
        Set.indicator_of_notMem (fun h : ω ∈ (tr ⁻¹' A σ) ∩ (sh ⁻¹' B τ) ↦ hne h.1.symm) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [truncExclusionSemigroup_def, integral_congr_ae hae_eq,
    integral_sum_fin Finset.univ fun σ _ ↦ integrable_sum_fin Finset.univ fun τ _ ↦
      (integrable_const _).indicator ((htr_m σ).inter (hsh_m τ)),
    truncExclusionSemigroup_eq_finSum c F s]
  have hind := indepFun_exclusionTruncClock_exclusionShiftClock cF s'
  have htr_ae : ∀ σ, tr ⁻¹' A σ =ᵐ[μ] A σ := fun σ ↦ by
    filter_upwards [ae_mem_exclusionGoodClocks hcF] with ω hω
    change stirBwdRestrict c F s (tr ω) = σ ↔ stirBwdRestrict c F s ω = σ
    rw [show stirBwdRestrict c F s (tr ω) = stirBwdRestrict c F s ω by
      ext x; exact stirBwd_truncClock hω s' hs (by rw [hs']) x.1]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_sum_fin Finset.univ fun τ _ ↦
      (integrable_const _).indicator ((htr_m σ).inter (hsh_m τ)),
    truncExclusionSemigroup_eq_finSum c F t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_indicator_const _ ((htr_m σ).inter (hsh_m τ)), smul_eq_mul,
    Measure.real, hind.measure_inter_preimage_eq_mul (A σ) (B τ) (hA σ) (hB τ),
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real, measureReal_congr (htr_ae σ),
    (measurePreserving_exclusionShiftClock cF s').measureReal_preimage (hB τ).nullMeasurableSet,
    mul_assoc]

private lemma measurableSet_silentRingsEvent (c : S → S → ℝ) (F : Finset S) (s h : ℝ) :
    MeasurableSet (silentRingsEvent c F s h) := by
  let inW (p : S × S) (n : ℕ) : Set (ExclusionClockSample S) :=
    {ω | 0 < c p.1 p.2} ∩ ({ω | s < exclusionArrival c p n ω} ∩
      {ω | exclusionArrival c p n ω ≤ s + h})
  rw [silentRingsEvent_def,
    show {ω : ExclusionClockSample S | ∀ p ∈ F ×ˢ F, ∀ n : ℕ,
      ¬ (0 < c p.1 p.2 ∧ s < exclusionArrival c p n ω ∧ exclusionArrival c p n ω ≤ s + h)} =
      ⋂ p ∈ F ×ˢ F, ⋂ n : ℕ, (inW p n)ᶜ by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, inW]]
  exact Finset.measurableSet_biInter _ fun p _ ↦ MeasurableSet.iInter fun n ↦
    ((MeasurableSet.const _).inter
      ((measurableSet_lt measurable_const (measurable_exclusionArrival c p n)).inter
        (measurableSet_le (measurable_exclusionArrival c p n) measurable_const))).compl

private lemma measurableSet_singleRingEvent (c : S → S → ℝ) (F : Finset S) (s h : ℝ)
    (p : S × S) : MeasurableSet (singleRingEvent c F s h p) := by
  let inWin (q : S × S) (n : ℕ) : Set (ExclusionClockSample S) :=
    {ω | s < exclusionArrival c q n ω} ∩ {ω | exclusionArrival c q n ω ≤ s + h}
  have hinWin : ∀ q n, MeasurableSet (inWin q n) := fun q n ↦
    (measurableSet_lt measurable_const (measurable_exclusionArrival c q n)).inter
      (measurableSet_le (measurable_exclusionArrival c q n) measurable_const)
  rw [singleRingEvent_def,
    show {ω : ExclusionClockSample S | p ∈ F ×ˢ F ∧ 0 < c p.1 p.2 ∧
      (∃! n : ℕ, s < exclusionArrival c p n ω ∧ exclusionArrival c p n ω ≤ s + h) ∧
      ∀ q ∈ F ×ˢ F, q ≠ p → ∀ n : ℕ,
        ¬ (0 < c q.1 q.2 ∧ s < exclusionArrival c q n ω ∧ exclusionArrival c q n ω ≤ s + h)} =
      {ω | p ∈ F ×ˢ F ∧ 0 < c p.1 p.2} ∩
      (⋃ n : ℕ, inWin p n ∩ ⋂ m : ℕ, ⋂ _ : m ≠ n, (inWin p m)ᶜ) ∩
      ⋂ q ∈ F ×ˢ F, ⋂ _ : q ≠ p, ⋂ n : ℕ, ({ω | 0 < c q.1 q.2} ∩ inWin q n)ᶜ by
    ext ω
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, inWin, ExistsUnique]
    exact ⟨fun ⟨hp, hcp, ⟨n, hn, hu⟩, ho⟩ ↦
        ⟨⟨⟨hp, hcp⟩, n, hn, fun m hmn hm ↦ hmn (hu m hm)⟩, fun q hq hqp m h' ↦ ho q hq hqp m h'⟩,
      fun ⟨⟨⟨hp, hcp⟩, n, hn, hu⟩, ho⟩ ↦
        ⟨hp, hcp, ⟨n, hn, fun m hm ↦ by_contra fun hmn ↦ hu m hmn hm⟩,
          fun q hq hqp m h' ↦ ho q hq hqp m h'⟩⟩]
  exact ((MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun n ↦ (hinWin p n).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ (hinWin p m).compl))).inter
    (Finset.measurableSet_biInter _ fun q _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ ((MeasurableSet.const _).inter (hinWin q n)).compl)

private lemma truncTotalRate_nonneg {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) : 0 ≤ truncTotalRate c F := by
  rw [truncTotalRate_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hc.nonneg x y)

private lemma abs_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - 1| ≤ x := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))]
  linarith [Real.add_one_le_exp (-x)]

private lemma orbit_bound (F : Finset S) (g : (S → Bool) → ℝ) (η : S → Bool) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : F → F, |g (fun x ↦ η (finMapExtend F σ x))| ≤ M := by
  classical
  exact ⟨∑ σ : F → F, |g (fun x ↦ η (finMapExtend F σ x))|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun σ ↦
      Finset.single_le_sum (f := fun τ : F → F ↦ |g (fun x ↦ η (finMapExtend F τ x))|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)⟩

private lemma abs_truncExclusionSemigroup_sub_gen_le [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (g : (S → Bool) → ℝ) (η : S → Bool)
    {h : ℝ} (hh : 0 ≤ h) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω, |g (fun x ↦ η (stirBwd (truncRate c F) 0 h ω x)) - g η| ≤ M) :
    |truncExclusionSemigroup c F h g η - g η - h * truncExclusionGen c F g η| ≤
      (truncTotalRate c F * |truncExclusionGen c F g η| + M * truncTotalRate c F ^ 2) * h ^ 2 := by
  classical
  let μ := exclusionClockMeasure S
  let E₀ := silentRingsEvent c F 0 h; let E₁ (p : S × S) := singleRingEvent c F 0 h p
  let E₂ := multiRingEvent c F 0 h; let U₁ := ⋃ p ∈ F ×ˢ F, E₁ p
  have hE₀ := measurableSet_silentRingsEvent c F 0 h
  have hE₁ : ∀ p, MeasurableSet (E₁ p) := measurableSet_singleRingEvent c F 0 h
  have hU₁ : MeasurableSet U₁ := Finset.measurableSet_biUnion _ fun p _ ↦ hE₁ p
  have hdisj₁ : Set.PairwiseDisjoint ((F ×ˢ F : Finset (S × S)) : Set (S × S)) E₁ :=
    fun p₁ _ p₂ hp₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      change ω ∈ singleRingEvent c F 0 h p₁ at h1; change ω ∈ singleRingEvent c F 0 h p₂ at h2
      rw [singleRingEvent_def] at h1 h2; rcases h2.2.2.1 with ⟨n, hn, _⟩
      exact h1.2.2.2 p₂ hp₂ hne.symm n ⟨h2.2.1, hn.1, hn.2⟩
  have hdisj₀₁ : Disjoint E₀ U₁ := Set.disjoint_left.mpr fun ω h0 h1 ↦ by
    rcases Set.mem_iUnion₂.mp h1 with ⟨p, hp, h1p⟩
    change ω ∈ silentRingsEvent c F 0 h at h0; change ω ∈ singleRingEvent c F 0 h p at h1p
    rw [silentRingsEvent_def] at h0; rw [singleRingEvent_def] at h1p
    rcases h1p.2.2.1 with ⟨n, hn, _⟩; exact h0 p hp n ⟨h1p.2.1, hn.1, hn.2⟩
  let φ (ω : ExclusionClockSample S) : ℝ :=
    g (fun x ↦ η (stirBwd (truncRate c F) 0 h ω x)) - g η
  have hφ_int : Integrable φ μ :=
    (integrable_comp_stirBwd_truncRate c F h g η).sub (integrable_const _)
  have hsplit : truncExclusionSemigroup c F h g η - g η =
      (∫ ω in E₀, φ ω ∂μ) + (∫ ω in U₁, φ ω ∂μ) + ∫ ω in E₂, φ ω ∂μ := by
    have hdiff : truncExclusionSemigroup c F h g η - g η = ∫ ω, φ ω ∂μ := by
      rw [truncExclusionSemigroup_def,
        integral_sub (integrable_comp_stirBwd_truncRate c F h g η) (integrable_const _)]; simp
    rw [hdiff, show E₂ = (E₀ ∪ U₁)ᶜ from multiRingEvent_def c F 0 h,
      ← integral_add_compl (hE₀.union hU₁) hφ_int,
      setIntegral_union hdisj₀₁ hU₁ hφ_int.integrableOn hφ_int.integrableOn]
  have hI₀ : ∫ ω in E₀, φ ω ∂μ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
    have hst : ∀ x, stirBwd (truncRate c F) 0 h ω x = x := fun x ↦ by
      simpa using stirBwd_eq_of_silentRingsEvent hω x
    simp [φ, hst]
  have hI₁ : ∫ ω in U₁, φ ω ∂μ =
      h * Real.exp (-(truncTotalRate c F * h)) * truncExclusionGen c F g η := by
    rw [integral_biUnion_finset (F ×ˢ F) (fun p _ ↦ hE₁ p) hdisj₁ (fun _ _ ↦ hφ_int.integrableOn)]
    have hpiece : ∀ p ∈ F ×ˢ F, ∫ ω in E₁ p, φ ω ∂μ =
        (c p.1 p.2 / 2) * h * Real.exp (-(truncTotalRate c F * h)) *
          (g (swapCoord p.1 p.2 η) - g η) := fun p hp ↦ by
      have hae : ∀ᵐ ω ∂(μ.restrict (E₁ p)), φ ω = g (swapCoord p.1 p.2 η) - g η := by
        rw [ae_restrict_iff' (hE₁ p)]
        filter_upwards [ae_mem_exclusionGoodClocks hc] with ω hω h1p
        have hst : (fun x ↦ η (stirBwd (truncRate c F) 0 h ω x)) = swapCoord p.1 p.2 η := by
          ext x; have h1 := stirBwd_eq_of_single_ring hω le_rfl h1p x
          rw [zero_add] at h1; rw [h1, swapCoord_def]; rfl
        simp [φ, hst]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul,
        measureReal_singleRingEvent hc F le_rfl hh hp]
    rw [Finset.sum_congr rfl hpiece, Finset.sum_product, truncExclusionGen_def]
    simp_rw [show ∀ x y, (c x y / 2) * h * Real.exp (-(truncTotalRate c F * h)) *
        (g (swapCoord x y η) - g η) =
        (h * Real.exp (-(truncTotalRate c F * h)) * (1 / 2 : ℝ)) *
          (c x y * (g (swapCoord x y η) - g η)) from fun x y ↦ by ring, ← Finset.mul_sum]; ring
  have hI₂ : |∫ ω in E₂, φ ω ∂μ| ≤ M * (truncTotalRate c F * h) ^ 2 :=
    (abs_integral_le_integral_abs _).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrableOn_const (hs := measure_ne_top _ _)) (ae_of_all _ hM)).trans <| by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (measureReal_multiRingEvent_le hc F le_rfl hh) hM0
  have hR0 : 0 ≤ truncTotalRate c F := truncTotalRate_nonneg hc F
  rw [hsplit, hI₀, zero_add, hI₁, show h * Real.exp (-(truncTotalRate c F * h)) *
      truncExclusionGen c F g η + (∫ ω in E₂, φ ω ∂μ) - h * truncExclusionGen c F g η =
      h * (Real.exp (-(truncTotalRate c F * h)) - 1) * truncExclusionGen c F g η +
        ∫ ω in E₂, φ ω ∂μ by ring]
  calc |h * (Real.exp (-(truncTotalRate c F * h)) - 1) * truncExclusionGen c F g η +
          ∫ ω in E₂, φ ω ∂μ|
      ≤ h * |Real.exp (-(truncTotalRate c F * h)) - 1| * |truncExclusionGen c F g η| +
          |∫ ω in E₂, φ ω ∂μ| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hh]
    _ ≤ h * (truncTotalRate c F * h) * |truncExclusionGen c F g η| +
          M * (truncTotalRate c F * h) ^ 2 := by
        gcongr; exact abs_exp_neg_sub_one_le (mul_nonneg hR0 hh)
    _ = (truncTotalRate c F * |truncExclusionGen c F g η| + M * truncTotalRate c F ^ 2) *
          h ^ 2 := by ring

private lemma exists_quadratic_bound_orbit [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (g : (S → Bool) → ℝ) (η : S → Bool) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (σ : F → F) {h : ℝ}, 0 ≤ h →
      |truncExclusionSemigroup c F h g (fun x ↦ η (finMapExtend F σ x)) -
          g (fun x ↦ η (finMapExtend F σ x)) -
          h * truncExclusionGen c F g (fun x ↦ η (finMapExtend F σ x))| ≤ K * h ^ 2 := by
  classical
  obtain ⟨M, hM0, hM⟩ := orbit_bound F g η
  have hR0 : 0 ≤ truncTotalRate c F := truncTotalRate_nonneg hc F
  refine ⟨truncTotalRate c F * (2 * truncTotalRate c F * M) + (2 * M) * truncTotalRate c F ^ 2,
    by positivity, fun σ {h} hh ↦ ?_⟩
  let η' : S → Bool := fun x ↦ η (finMapExtend F σ x)
  have hstep : ∀ ω, |g (fun x ↦ η' (stirBwd (truncRate c F) 0 h ω x)) - g η'| ≤ 2 * M := fun ω ↦ by
    rw [show (fun x ↦ η' (stirBwd (truncRate c F) 0 h ω x)) =
        fun x ↦ η (finMapExtend F (σ ∘ stirBwdRestrict c F h ω) x) by
      ext x; simp only [η', stirBwd_truncRate_eq_finMapExtend, finMapExtend_comp]]
    exact (abs_sub _ _).trans (by linarith [hM (σ ∘ stirBwdRestrict c F h ω), hM σ])
  have hgen : |truncExclusionGen c F g η'| ≤ 2 * truncTotalRate c F * M := by
    rw [truncExclusionGen_def, truncTotalRate_def, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ x ∈ F, ∑ y ∈ F, c x y * (g (swapCoord x y η') - g η')|
        ≤ (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, |c x y * (g (swapCoord x y η') - g η')| := by
          gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y * (2 * M) := by
          gcongr with x hx y hy
          rw [abs_mul, abs_of_nonneg (hc.nonneg x y)]
          refine mul_le_mul_of_nonneg_left ?_ (hc.nonneg x y)
          let sw : F → F := fun z ↦
            if z.1 = x then ⟨y, hy⟩ else if z.1 = y then ⟨x, hx⟩ else z
          rw [show swapCoord x y η' = fun z ↦ η (finMapExtend F (σ ∘ sw) z) by
            ext z; by_cases hz : z ∈ F
            · rw [finMapExtend_mem F (σ ∘ sw) hz]
              by_cases hzx : z = x
              · subst hzx; simp [η', sw, swapCoord_left, finMapExtend_mem F σ hy]
              · by_cases hzy : z = y
                · subst hzy; simp [η', sw, hzx, swapCoord_right, finMapExtend_mem F σ hx]
                · simp [η', sw, hzx, hzy, swapCoord_of_ne _ hzx hzy, finMapExtend_mem F σ hz]
            · simp [η', swapCoord_of_ne _ (fun h : z = x ↦ hz (h ▸ hx))
                (fun h : z = y ↦ hz (h ▸ hy)), finMapExtend_notMem F _ hz]]
          exact (abs_sub _ _).trans (by linarith [hM (σ ∘ sw), hM σ])
      _ = 2 * ((1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y) * M := by simp_rw [← Finset.sum_mul]; ring
  exact (abs_truncExclusionSemigroup_sub_gen_le hc F g η' hh
    (by positivity) hstep).trans (by gcongr)

/-- Kolmogorov differential equation `d/dt (P^F_t g)(η) = P^F_t (L_F g)(η)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_truncExclusionSemigroup [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) {t : ℝ} (ht : 0 ≤ t)
    (g : (S → Bool) → ℝ) (η : S → Bool) :
    HasDerivWithinAt (fun s ↦ truncExclusionSemigroup c F s g η)
      (truncExclusionSemigroup c F t (truncExclusionGen c F g) η) (Set.Ici 0) t := by
  classical
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_quadratic_bound_orbit hc F g η
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_quadratic_bound_orbit hc F (truncExclusionGen c F g) η
  obtain ⟨M₃, hM₃0, hM₃⟩ := orbit_bound F (truncExclusionGen c F (truncExclusionGen c F g)) η
  let K : ℝ := K₁ + M₃ + K₂
  have hK0 : 0 ≤ K := by positivity
  have hstep_quad : ∀ (f : (S → Bool) → ℝ) {Kf : ℝ},
      (∀ (σ : F → F) {h : ℝ}, 0 ≤ h →
        |truncExclusionSemigroup c F h f (fun x ↦ η (finMapExtend F σ x)) -
          f (fun x ↦ η (finMapExtend F σ x)) -
          h * truncExclusionGen c F f (fun x ↦ η (finMapExtend F σ x))| ≤ Kf * h ^ 2) →
      ∀ {u h : ℝ}, 0 ≤ u → 0 ≤ h →
        |truncExclusionSemigroup c F (u + h) f η - truncExclusionSemigroup c F u f η -
          h * truncExclusionSemigroup c F u (truncExclusionGen c F f) η| ≤ Kf * h ^ 2 :=
    fun f {_} hKf {u h} hu hh ↦ by
      rw [truncExclusionSemigroup_add hc F hu hh,
        truncExclusionSemigroup_eq_finSum c F u, truncExclusionSemigroup_eq_finSum c F u,
        truncExclusionSemigroup_eq_finSum c F u, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      simp_rw [show ∀ σ : F → F,
          (exclusionClockMeasure S).real (stirBwdEvent c F u σ) *
              truncExclusionSemigroup c F h f (fun x ↦ η (finMapExtend F σ x)) -
            (exclusionClockMeasure S).real (stirBwdEvent c F u σ) *
              f (fun x ↦ η (finMapExtend F σ x)) -
            h * ((exclusionClockMeasure S).real (stirBwdEvent c F u σ) *
              truncExclusionGen c F f (fun x ↦ η (finMapExtend F σ x))) =
          (exclusionClockMeasure S).real (stirBwdEvent c F u σ) *
            (truncExclusionSemigroup c F h f (fun x ↦ η (finMapExtend F σ x)) -
              f (fun x ↦ η (finMapExtend F σ x)) -
              h * truncExclusionGen c F f (fun x ↦ η (finMapExtend F σ x))) from fun _ ↦ by ring]
      exact abs_sum_stirBwdEvent_mul_le c F u fun σ ↦ hKf σ hh
  have hquad : ∀ s : ℝ, 0 ≤ s → |s - t| ≤ 1 →
      |truncExclusionSemigroup c F s g η - truncExclusionSemigroup c F t g η -
        (s - t) * truncExclusionSemigroup c F t (truncExclusionGen c F g) η| ≤
        K * (s - t) ^ 2 := fun s hs hle1 ↦ by
    rcases le_total t s with hts | hst
    · have h1 := hstep_quad g hK₁ ht (sub_nonneg.mpr hts)
      rw [add_sub_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg _))
    · let h := t - s
      have hh : 0 ≤ h := sub_nonneg.mpr hst
      have hh1 : h ≤ 1 := by rwa [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at hle1
      have ht_eq : t = s + h := by ring
      have hpart1 : |truncExclusionSemigroup c F t g η - truncExclusionSemigroup c F s g η -
          h * truncExclusionSemigroup c F s (truncExclusionGen c F g) η| ≤ K₁ * h ^ 2 := by
        simpa only [← ht_eq] using hstep_quad g hK₁ hs hh
      have hpart2_q : |truncExclusionSemigroup c F t (truncExclusionGen c F g) η -
          truncExclusionSemigroup c F s (truncExclusionGen c F g) η -
          h * truncExclusionSemigroup c F s
            (truncExclusionGen c F (truncExclusionGen c F g)) η| ≤ K₂ * h ^ 2 := by
        simpa only [← ht_eq] using hstep_quad (truncExclusionGen c F g) hK₂ hs hh
      have hLL : |truncExclusionSemigroup c F s
          (truncExclusionGen c F (truncExclusionGen c F g)) η| ≤ M₃ := by
        rw [truncExclusionSemigroup_eq_finSum c F s]; exact abs_sum_stirBwdEvent_mul_le c F s hM₃
      have hpart2 : |truncExclusionSemigroup c F t (truncExclusionGen c F g) η -
          truncExclusionSemigroup c F s (truncExclusionGen c F g) η| ≤ (M₃ + K₂) * h := by
        have htri := abs_add_le
          (truncExclusionSemigroup c F t (truncExclusionGen c F g) η -
            truncExclusionSemigroup c F s (truncExclusionGen c F g) η -
            h * truncExclusionSemigroup c F s
              (truncExclusionGen c F (truncExclusionGen c F g)) η)
          (h * truncExclusionSemigroup c F s (truncExclusionGen c F (truncExclusionGen c F g)) η)
        rw [sub_add_cancel, abs_mul, abs_of_nonneg hh] at htri
        have hsqh : h ^ 2 ≤ h := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hLL hh, mul_le_mul_of_nonneg_left hsqh hK₂0]
      rw [show truncExclusionSemigroup c F s g η - truncExclusionSemigroup c F t g η -
          (s - t) * truncExclusionSemigroup c F t (truncExclusionGen c F g) η =
          -(truncExclusionSemigroup c F t g η - truncExclusionSemigroup c F s g η -
              h * truncExclusionSemigroup c F s (truncExclusionGen c F g) η) +
            h * (truncExclusionSemigroup c F t (truncExclusionGen c F g) η -
              truncExclusionSemigroup c F s (truncExclusionGen c F g) η) by ring]
      have htri := abs_add_le
        (-(truncExclusionSemigroup c F t g η - truncExclusionSemigroup c F s g η -
          h * truncExclusionSemigroup c F s (truncExclusionGen c F g) η))
        (h * (truncExclusionSemigroup c F t (truncExclusionGen c F g) η -
          truncExclusionSemigroup c F s (truncExclusionGen c F g) η))
      rw [abs_neg, abs_mul, abs_of_nonneg hh] at htri
      have : (s - t) ^ 2 = h ^ 2 := by dsimp [h]; ring
      nlinarith [mul_le_mul_of_nonneg_left hpart2 hh]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hball : Metric.ball t (min 1 (ε / (K + 1))) ∈ 𝓝[Set.Ici 0 \ {t}] t :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t (lt_min one_pos (div_pos hε (by positivity))))
  filter_upwards [self_mem_nhdsWithin, hball] with s ⟨hs0, hne⟩ hdist
  have hne' : s - t ≠ 0 := sub_ne_zero.mpr hne
  rw [Metric.mem_ball, Real.dist_eq] at hdist
  rw [Real.dist_eq, slope_def_field]
  have hdiv : |(truncExclusionSemigroup c F s g η - truncExclusionSemigroup c F t g η) / (s - t) -
      truncExclusionSemigroup c F t (truncExclusionGen c F g) η| ≤ K * |s - t| := by
    rw [show (truncExclusionSemigroup c F s g η - truncExclusionSemigroup c F t g η) / (s - t) -
        truncExclusionSemigroup c F t (truncExclusionGen c F g) η =
        (truncExclusionSemigroup c F s g η - truncExclusionSemigroup c F t g η -
          (s - t) * truncExclusionSemigroup c F t (truncExclusionGen c F g) η) / (s - t) by
      field_simp [hne'], abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hne')).mpr (by
      simpa [sq, mul_assoc, abs_mul_abs_self] using
        hquad s hs0 (hdist.le.trans (min_le_left _ _)))
  have hlt : |s - t| < ε / (K + 1) := hdist.trans_le (min_le_right _ _)
  calc |(truncExclusionSemigroup c F s g η - truncExclusionSemigroup c F t g η) / (s - t) -
          truncExclusionSemigroup c F t (truncExclusionGen c F g) η|
      ≤ K * |s - t| := hdiv
    _ < (K + 1) * (ε / (K + 1)) := by
        nlinarith [abs_nonneg (s - t), div_pos hε (show (0 : ℝ) < K + 1 by positivity)]
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Right derivative of `t ↦ truncExclusionSemigroup c F t g η` at `0` equals
`truncExclusionGen c F g η`. -/
theorem hasDerivWithinAt_truncExclusionSemigroup_zero [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (g : (S → Bool) → ℝ) (η : S → Bool) :
    HasDerivWithinAt (fun t ↦ truncExclusionSemigroup c F t g η) (truncExclusionGen c F g η)
      (Set.Ici 0) 0 := by
  simpa only [truncExclusionSemigroup_zero] using
    hasDerivWithinAt_truncExclusionSemigroup hc F le_rfl g η

/-- Commutation `P^F_t (L_F g) = L_F (P^F_t g)` for `t ≥ 0`. -/
theorem truncExclusionSemigroup_comm_gen [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) {t : ℝ} (ht : 0 ≤ t)
    (g : (S → Bool) → ℝ) (η : S → Bool) :
    truncExclusionSemigroup c F t (truncExclusionGen c F g) η =
      truncExclusionGen c F (truncExclusionSemigroup c F t g) η := by
  have h1 : HasDerivWithinAt (fun s ↦ truncExclusionSemigroup c F (t + s) g η)
      (truncExclusionSemigroup c F t (truncExclusionGen c F g) η) (Set.Ici 0) 0 := by
    have hshift : HasDerivWithinAt (fun s : ℝ ↦ t + s) 1 (Set.Ici 0) 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_add t
    have hcomp := (show HasDerivWithinAt (fun s ↦ truncExclusionSemigroup c F s g η)
        (truncExclusionSemigroup c F t (truncExclusionGen c F g) η) (Set.Ici 0) (t + 0) by
        simpa only [add_zero] using hasDerivWithinAt_truncExclusionSemigroup hc F ht g η).comp
      (0 : ℝ) hshift
      (show Set.MapsTo (fun s : ℝ ↦ t + s) (Set.Ici 0) (Set.Ici 0) from fun s hs ↦ add_nonneg ht hs)
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivWithinAt (fun s ↦ truncExclusionSemigroup c F (t + s) g η)
      (truncExclusionGen c F (truncExclusionSemigroup c F t g) η) (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_truncExclusionSemigroup_zero hc F
      (truncExclusionSemigroup c F t g) η).congr (fun s hs ↦ ?_) (by simp)
    rw [add_comm t s, truncExclusionSemigroup_add hc F hs ht]
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)

private lemma hasDerivAt_truncExclusionSemigroup [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) {t : ℝ} (ht : 0 < t)
    (g : (S → Bool) → ℝ) (η : S → Bool) :
    HasDerivAt (fun s ↦ truncExclusionSemigroup c F s g η)
      (truncExclusionSemigroup c F t (truncExclusionGen c F g) η) t :=
  (hasDerivWithinAt_truncExclusionSemigroup hc F ht.le g η).hasDerivAt (Ici_mem_nhds ht)

private lemma continuousOn_truncExclusionSemigroup [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (g : (S → Bool) → ℝ) (η : S → Bool) :
    ContinuousOn (fun s ↦ truncExclusionSemigroup c F s g η) (Set.Ici 0) := fun _ hs ↦
  (hasDerivWithinAt_truncExclusionSemigroup hc F hs g η).continuousWithinAt

/-- Integral form of the Kolmogorov equation on `[s, t]` (`0 ≤ s ≤ t`). -/
theorem truncExclusionSemigroup_sub_eq_integral [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (g : (S → Bool) → ℝ) (η : S → Bool) :
    truncExclusionSemigroup c F t g η - truncExclusionSemigroup c F s g η =
      ∫ r in s..t, truncExclusionSemigroup c F r (truncExclusionGen c F g) η := by
  have hsub : Set.Icc s t ⊆ Set.Ici (0 : ℝ) := fun r hr ↦ hs.trans hr.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    ((continuousOn_truncExclusionSemigroup hc F g η).mono hsub)
    (fun r hr ↦ hasDerivAt_truncExclusionSemigroup hc F (hs.trans_lt hr.1) g η)
    (((continuousOn_truncExclusionSemigroup hc F (truncExclusionGen c F g) η).mono
      hsub).intervalIntegrable_of_Icc hst)).symm

private lemma abs_truncExclusionGen_le {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {g : (S → Bool) → ℝ} {M : ℝ} (hM : ∀ η, |g η| ≤ M) (η : S → Bool) :
    |truncExclusionGen c F g η| ≤ 2 * truncTotalRate c F * M := by
  rw [truncExclusionGen_def, truncTotalRate_def, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∑ x ∈ F, ∑ y ∈ F, c x y * (g (swapCoord x y η) - g η)|
      ≤ (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, |c x y * (g (swapCoord x y η) - g η)| := by
        gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y * (2 * M) := by
        gcongr with x _ y _
        rw [abs_mul, abs_of_nonneg (hc.nonneg x y)]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hM (swapCoord x y η), hM η])) (hc.nonneg x y)
    _ = 2 * ((1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y) * M := by simp_rw [← Finset.sum_mul]; ring

/-- `L²(ν_b)` self-adjointness of `truncExclusionSemigroup c F t` for `t ≥ 0`. -/
theorem integral_mul_truncExclusionSemigroup [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (b : unitInterval) {t : ℝ} (ht : 0 ≤ t)
    {g h : (S → Bool) → ℝ} (hg : Continuous g) (hh : Continuous h) :
    ∫ η, g η * truncExclusionSemigroup c F t h η ∂bernoulliHomMeasure S b =
      ∫ η, truncExclusionSemigroup c F t g η * h η ∂bernoulliHomMeasure S b := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp [truncExclusionSemigroup_zero]
  let ν := bernoulliHomMeasure S b
  obtain ⟨Mg, hMg0, hMg⟩ := exists_abs_le_of_continuous hg
  obtain ⟨Mh, hMh0, hMh⟩ := exists_abs_le_of_continuous hh
  let Ff (r : ℝ) (η : S → Bool) : ℝ :=
    truncExclusionSemigroup c F r g η * truncExclusionSemigroup c F (t - r) h η
  let Ff' (r : ℝ) (η : S → Bool) : ℝ :=
    truncExclusionSemigroup c F r (truncExclusionGen c F g) η *
      truncExclusionSemigroup c F (t - r) h η -
    truncExclusionSemigroup c F r g η *
      truncExclusionSemigroup c F (t - r) (truncExclusionGen c F h) η
  let φ (r : ℝ) : ℝ := ∫ η, Ff r η ∂ν
  have hcont_φ : ContinuousOn φ (Set.Icc 0 t) :=
    continuousOn_of_dominated (bound := fun _ ↦ Mg * Mh)
      (fun r _ ↦ ((continuous_truncExclusionSemigroup c F r hg).mul
        (continuous_truncExclusionSemigroup c F (t - r) hh)).measurable.aestronglyMeasurable)
      (fun r _ ↦ ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_truncExclusionSemigroup_le c F r hMg0 hMg η)
          (abs_truncExclusionSemigroup_le c F (t - r) hMh0 hMh η) (abs_nonneg _) hMg0)
      (integrable_const _) (ae_of_all _ fun η ↦
        ((continuousOn_truncExclusionSemigroup hc F g η).mono fun r (hr : r ∈ Set.Icc 0 t) ↦
            hr.1).mul
          ((continuousOn_truncExclusionSemigroup hc F h η).comp
            (continuous_const.sub continuous_id).continuousOn
            fun r (hr : r ∈ Set.Icc 0 t) ↦ sub_nonneg.mpr hr.2))
  have hderiv_φ : ∀ r ∈ Set.Ioo (0 : ℝ) t, HasDerivAt φ 0 r := fun r hr ↦ by
    let C : ℝ := 4 * truncTotalRate c F * Mg * Mh
    have hR0 : 0 ≤ truncTotalRate c F := truncTotalRate_nonneg hc F
    have hD : HasDerivAt φ (∫ η, Ff' r η ∂ν) r :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo 0 t) (bound := fun _ ↦ C)
        (isOpen_Ioo.mem_nhds hr)
        (Eventually.of_forall fun u ↦ ((continuous_truncExclusionSemigroup c F u hg).mul
          (continuous_truncExclusionSemigroup c F (t - u) hh)).measurable.aestronglyMeasurable)
        (integrable_mul_pointwise
          (memLp_two_of_continuous b (continuous_truncExclusionSemigroup c F r hg))
          (memLp_two_of_continuous b (continuous_truncExclusionSemigroup c F (t - r) hh)))
        ((((continuous_truncExclusionSemigroup c F r (continuous_truncExclusionGen c F hg)).mul
            (continuous_truncExclusionSemigroup c F (t - r) hh)).sub
          ((continuous_truncExclusionSemigroup c F r hg).mul
            (continuous_truncExclusionSemigroup c F (t - r)
              (continuous_truncExclusionGen c F hh)))).measurable.aestronglyMeasurable)
        (ae_of_all _ fun η u _ ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 := mul_le_mul
            (abs_truncExclusionSemigroup_le c F u (by positivity)
              (abs_truncExclusionGen_le hc F hMg) η)
            (abs_truncExclusionSemigroup_le c F (t - u) hMh0 hMh η) (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul (abs_truncExclusionSemigroup_le c F u hMg0 hMg η)
            (abs_truncExclusionSemigroup_le c F (t - u) (by positivity)
              (abs_truncExclusionGen_le hc F hMh) η) (abs_nonneg _) hMg0
          dsimp [C]; linarith)
        (integrable_const C)
        (ae_of_all _ fun η u hu ↦ by
          have hd1 := hasDerivAt_truncExclusionSemigroup hc F hu.1 g η
          have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub t
          have hd2 : HasDerivAt (fun x : ℝ ↦ truncExclusionSemigroup c F (t - x) h η)
              (-truncExclusionSemigroup c F (t - u) (truncExclusionGen c F h) η) u := by
            simpa [Function.comp_def] using
              (hasDerivAt_truncExclusionSemigroup hc F (sub_pos.mpr hu.2) h η).comp u hsub
          convert hd1.mul hd2 using 1; dsimp [Ff']; ring)).2
    have hzero : ∫ η, Ff' r η ∂ν = 0 := by
      have hg_r := memLp_two_of_continuous b (continuous_truncExclusionSemigroup c F r hg)
      have hh_tr := memLp_two_of_continuous b (continuous_truncExclusionSemigroup c F (t - r) hh)
      have hLg_r := memLp_two_of_continuous b
        (continuous_truncExclusionGen c F (continuous_truncExclusionSemigroup c F r hg))
      have hLh_tr := memLp_two_of_continuous b
        (continuous_truncExclusionGen c F (continuous_truncExclusionSemigroup c F (t - r) hh))
      rw [show (fun η ↦ Ff' r η) = fun η ↦
            truncExclusionGen c F (truncExclusionSemigroup c F r g) η *
              truncExclusionSemigroup c F (t - r) h η -
            truncExclusionSemigroup c F r g η *
              truncExclusionGen c F (truncExclusionSemigroup c F (t - r) h) η by
          ext η; simp only [Ff', truncExclusionSemigroup_comm_gen hc F hr.1.le,
            truncExclusionSemigroup_comm_gen hc F (sub_nonneg.mpr hr.2.le)],
        integral_sub (integrable_mul_pointwise hLg_r hh_tr) (integrable_mul_pointwise hg_r hLh_tr),
        ← integral_mul_truncExclusionGen c F b hg_r hh_tr, sub_self]
    rwa [hzero] at hD
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_φ hderiv_φ
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  simpa [φ, Ff, truncExclusionSemigroup_zero] using (show φ 0 = φ t by linarith)

end TruncSemigroup

/-! ### Part 3: Finite-Volume Resolvent, Resolvent Equation, and Dirichlet Energy -/
section TruncResolvent

/-- Finite-volume resolvent `R^F_λ f(η) = ∫_0^∞ e^{-λ t} P^F_t f(η) dt`. -/
def truncExclusionResolvent (c : S → S → ℝ) (F : Finset S) (lam : ℝ) (f : (S → Bool) → ℝ)
    (η : S → Bool) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η

/-- Definitional expansion of `truncExclusionResolvent`. -/
theorem truncExclusionResolvent_def (c : S → S → ℝ) (F : Finset S) (lam : ℝ) (f : (S → Bool) → ℝ)
    (η : S → Bool) :
    truncExclusionResolvent c F lam f η =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η := by rfl

private lemma integrableOn_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi (0 : ℝ)) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0

private lemma integral_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
  have h := integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0
  simp only [neg_mul, mul_zero, Real.exp_zero, neg_div] at h
  simpa [neg_mul, one_div] using h

private lemma integrableOn_exp_mul_truncSemigroup [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) {lam : ℝ} (hlam : 0 < lam)
    (f : (S → Bool) → ℝ) (η : S → Bool) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η)
      (Set.Ioi (0 : ℝ)) := by
  classical
  obtain ⟨M, _, hM⟩ := orbit_bound F f η
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
      truncExclusionSemigroup c F t f η) (Set.Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      ((continuousOn_truncExclusionSemigroup hc F f η).mono Set.Ioi_subset_Ici_self)
  refine ((integrableOn_exp_neg_mul_Ioi hlam).mul_const M).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    truncExclusionSemigroup_eq_finSum c F t]
  exact mul_le_mul_of_nonneg_left (abs_sum_stirBwdEvent_mul_le c F t hM) (Real.exp_pos _).le

/-- Continuity of `truncExclusionResolvent c F lam f` for continuous `f` and `lam > 0`. -/
@[continuity, fun_prop]
theorem continuous_truncExclusionResolvent [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) {lam : ℝ} (hlam : 0 < lam)
    {f : (S → Bool) → ℝ} (hf : Continuous f) :
    Continuous (truncExclusionResolvent c F lam f) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hf
  simp only [funext (truncExclusionResolvent_def c F lam f)]
  refine continuous_of_dominated (bound := fun t : ℝ ↦ Real.exp (-(lam * t)) * M)
    (fun η ↦ (integrableOn_exp_mul_truncSemigroup hc F hlam f η).aestronglyMeasurable)
    (fun η ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_truncExclusionSemigroup_le c F t hM0 hM η)
        (Real.exp_pos _).le)
    ((integrableOn_exp_neg_mul_Ioi hlam).mul_const M)
    (ae_of_all _ fun t ↦ continuous_const.mul (continuous_truncExclusionSemigroup c F t hf))

/-- Sup-norm resolvent contraction `|R^F_λ f(η)| ≤ M / λ`. -/
theorem abs_truncExclusionResolvent_le (c : S → S → ℝ) (F : Finset S) {lam : ℝ} (hlam : 0 < lam)
    {f : (S → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ η, |f η| ≤ M) (η : S → Bool) :
    |truncExclusionResolvent c F lam f η| ≤ M / lam := by
  rw [truncExclusionResolvent_def]
  by_cases hInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η) (Set.Ioi 0)
  · exact (abs_integral_le_integral_abs _).trans <|
      (integral_mono hInt.abs ((integrableOn_exp_neg_mul_Ioi hlam).mul_const M) fun t ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (abs_truncExclusionSemigroup_le c F t hM hf η)
          (Real.exp_pos _).le).trans <| by
      rw [integral_mul_const, integral_exp_neg_mul_Ioi hlam]; ring_nf; rfl
  · rw [integral_undef hInt, abs_zero]; positivity

/-- Finite-volume resolvent equation `(λ - L_F) R^F_λ f = f`. -/
theorem truncExclusionResolvent_eq [Countable S] {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {lam : ℝ} (hlam : 0 < lam) (f : (S → Bool) → ℝ) (η : S → Bool) :
    lam * truncExclusionResolvent c F lam f η -
      truncExclusionGen c F (truncExclusionResolvent c F lam f) η = f η := by
  classical
  obtain ⟨M, _, hM⟩ := orbit_bound F f η
  let ψ (t : ℝ) : ℝ := Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η
  let ψ' (t : ℝ) : ℝ :=
    -lam * (Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η) +
      Real.exp (-(lam * t)) * truncExclusionSemigroup c F t (truncExclusionGen c F f) η
  have hcont : ContinuousOn ψ (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (continuousOn_truncExclusionSemigroup hc F f η)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(lam * s)) (-lam) t := by
      rw [show (fun s : ℝ ↦ -(lam * s)) = fun s ↦ (-lam) * s by ext s; ring]
      simpa using (hasDerivAt_id t).const_mul (-lam)
    convert h1.exp.mul (hasDerivAt_truncExclusionSemigroup hc F ht f η) using 1
    dsimp [ψ']; ring
  have hInt : IntegrableOn ψ' (Set.Ioi 0) :=
    ((integrableOn_exp_mul_truncSemigroup hc F hlam f η).const_mul (-lam)).add
      (integrableOn_exp_mul_truncSemigroup hc F hlam (truncExclusionGen c F f) η)
  have htend0 : Tendsto ψ atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) (by
      simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hlam tendsto_id))).mul_const M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      truncExclusionSemigroup_eq_finSum c F t]
    exact mul_le_mul_of_nonneg_left (abs_sum_stirBwdEvent_mul_le c F t hM) (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hcont 0 le_rfl) hderiv hInt htend0
  rw [show ψ 0 = f η by simp [ψ, truncExclusionSemigroup_zero], zero_sub] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), ψ' t =
      -lam * truncExclusionResolvent c F lam f η +
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          truncExclusionSemigroup c F t (truncExclusionGen c F f) η := by
    dsimp [ψ']
    rw [integral_add ((integrableOn_exp_mul_truncSemigroup hc F hlam f η).const_mul (-lam))
      (integrableOn_exp_mul_truncSemigroup hc F hlam (truncExclusionGen c F f) η),
      integral_const_mul, ← truncExclusionResolvent_def]
  have hcomm : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        truncExclusionSemigroup c F t (truncExclusionGen c F f) η =
      truncExclusionGen c F (truncExclusionResolvent c F lam f) η := by
    have hterm : ∀ x y, IntegrableOn (fun t : ℝ ↦ c x y *
        (Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f (swapCoord x y η) -
          Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η)) (Set.Ioi 0) :=
      fun x y ↦ ((integrableOn_exp_mul_truncSemigroup hc F hlam f (swapCoord x y η)).sub
        (integrableOn_exp_mul_truncSemigroup hc F hlam f η)).const_mul (c x y)
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Real.exp (-(lam * t)) * truncExclusionSemigroup c F t (truncExclusionGen c F f) η =
        (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y *
          (Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f (swapCoord x y η) -
            Real.exp (-(lam * t)) * truncExclusionSemigroup c F t f η) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
      rw [truncExclusionSemigroup_comm_gen hc F ht.le, truncExclusionGen_def]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_sum_fin F fun x _ ↦ integrable_sum_fin F fun y _ ↦ hterm x y,
      truncExclusionGen_def]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_sum_fin F fun y _ ↦ hterm x y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_const_mul, integral_sub
      (integrableOn_exp_mul_truncSemigroup hc F hlam f (swapCoord x y η))
      (integrableOn_exp_mul_truncSemigroup hc F hlam f η),
      ← truncExclusionResolvent_def, ← truncExclusionResolvent_def]
  rw [hsplit, hcomm] at hftc; linarith

/-- Finite-volume Dirichlet energy identity for `truncExclusionResolvent`. -/
theorem truncExclusionResolvent_energy_eq [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (b : unitInterval) {lam : ℝ} (hlam : 0 < lam)
    {f : (S → Bool) → ℝ} (hf : Continuous f) :
    lam * ∫ η, (truncExclusionResolvent c F lam f η) ^ 2 ∂bernoulliHomMeasure S b +
      exclusionDirichletForm (truncRate c F) b (truncExclusionResolvent c F lam f) =
      ∫ η, f η * truncExclusionResolvent c F lam f η ∂bernoulliHomMeasure S b := by
  let ν := bernoulliHomMeasure S b; let u := truncExclusionResolvent c F lam f
  have hu_cont : Continuous u := continuous_truncExclusionResolvent hc F hlam hf
  have hu_L2 : MemLp u 2 ν := memLp_two_of_continuous b hu_cont
  have hLu_L2 : MemLp (truncExclusionGen c F u) 2 ν :=
    memLp_two_of_continuous b (continuous_truncExclusionGen c F hu_cont)
  have hpt : (fun η ↦ f η * u η) = fun η ↦ lam * u η ^ 2 - u η * truncExclusionGen c F u η := by
    ext η; have heq := truncExclusionResolvent_eq hc F hlam f η; dsimp [u]; rw [← heq]; ring
  rw [show (∫ η, f η * truncExclusionResolvent c F lam f η ∂ν) =
      ∫ η, (lam * u η ^ 2 - u η * truncExclusionGen c F u η) ∂ν from congrArg _ hpt,
    integral_sub ((hu_L2.integrable_sq).const_mul lam) (integrable_mul_pointwise hu_L2 hLu_L2),
    integral_const_mul, integral_mul_truncExclusionGen_eq_neg_dirichletForm c F b hu_L2,
    sub_neg_eq_add]

end TruncResolvent

/-! ### Part 4: Infinite-Volume Semigroup, Resolvent, Exhaustion Limits, and Variational Bound -/
section InfiniteVolume

/-- Infinite-volume symmetric exclusion semigroup from the graphical stirring representation. -/
def exclusionSemigroup (c : S → S → ℝ) (t : ℝ) (g : (S → Bool) → ℝ) (η : S → Bool) : ℝ :=
  ∫ ω, g (fun x ↦ η (stirBwd c 0 t ω x)) ∂exclusionClockMeasure S

/-- Definitional expansion of `exclusionSemigroup`. -/
theorem exclusionSemigroup_def (c : S → S → ℝ) (t : ℝ) (g : (S → Bool) → ℝ) (η : S → Bool) :
    exclusionSemigroup c t g η =
      ∫ ω, g (fun x ↦ η (stirBwd c 0 t ω x)) ∂exclusionClockMeasure S := by rfl

/-- Infinite-volume symmetric exclusion resolvent `R_λ f(η) = ∫_0^∞ e^{-λ t} P_t f(η) dt`. -/
def exclusionResolvent (c : S → S → ℝ) (lam : ℝ) (f : (S → Bool) → ℝ) (η : S → Bool) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * exclusionSemigroup c t f η

/-- Definitional expansion of `exclusionResolvent`. -/
theorem exclusionResolvent_def (c : S → S → ℝ) (lam : ℝ) (f : (S → Bool) → ℝ) (η : S → Bool) :
    exclusionResolvent c lam f η =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * exclusionSemigroup c t f η := by rfl

private lemma measurable_eval_stirBwd [Countable S] (c : S → S → ℝ) (t : ℝ) (η : S → Bool)
    (x : S) : Measurable (fun ω ↦ η (stirBwd c 0 t ω x)) :=
  measurable_to_countable' fun b ↦ by
    change MeasurableSet {ω : ExclusionClockSample S | η (stirBwd c 0 t ω x) = b}
    rw [show {ω : ExclusionClockSample S | η (stirBwd c 0 t ω x) = b} =
        ⋃ y : S, ⋃ _ : η y = b, {ω | stirBwd c 0 t ω x = y} by ext ω; simp]
    exact MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_stirBwd_eq c 0 t x y

/-- Pointwise convergence `P^{F_n}_t f(η) → P_t f(η)` along any monotone exhaustion `F n ↑ S`. -/
theorem tendsto_truncExclusionSemigroup [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {F : ℕ → Finset S} (hmono : Monotone F)
    (hexh : ∀ x : S, ∃ n, x ∈ F n) {t : ℝ} (ht : 0 ≤ t) {f : (S → Bool) → ℝ} (hf : Continuous f)
    (η : S → Bool) :
    Tendsto (fun n ↦ truncExclusionSemigroup c (F n) t f η) atTop
      (𝓝 (exclusionSemigroup c t f η)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous hf
  simp only [truncExclusionSemigroup_def, exclusionSemigroup_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (hf.measurable.comp (measurable_pi_iff.mpr fun x ↦
      measurable_eval_stirBwd (truncRate c (F n)) t η x)).aestronglyMeasurable)
    (integrable_const M)
    (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hM _) ?_
  filter_upwards [ae_mem_exclusionGoodClocks hc] with ω hω
  refine hf.tendsto _ |>.comp (tendsto_pi_nhds.mpr fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_stabilize_stirBwd_truncRate hmono hexh hω x (T := t)
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by rw [hN n hn t ⟨ht, le_rfl⟩]

/-- Pointwise convergence `R^{F_n}_λ f(η) → R_λ f(η)` along any monotone exhaustion `F n ↑ S`. -/
theorem tendsto_truncExclusionResolvent [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {F : ℕ → Finset S} (hmono : Monotone F)
    (hexh : ∀ x : S, ∃ n, x ∈ F n) {lam : ℝ} (hlam : 0 < lam) {f : (S → Bool) → ℝ}
    (hf : Continuous f) (η : S → Bool) :
    Tendsto (fun n ↦ truncExclusionResolvent c (F n) lam f η) atTop
      (𝓝 (exclusionResolvent c lam f η)) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hf
  simp only [truncExclusionResolvent_def, exclusionResolvent_def]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-(lam * t)) * M)
    (fun n ↦ (integrableOn_exp_mul_truncSemigroup hc (F n) hlam f η).aestronglyMeasurable)
    ((integrableOn_exp_neg_mul_Ioi hlam).mul_const M)
    (fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_truncExclusionSemigroup_le c (F n) t hM0 hM η)
        (Real.exp_pos _).le)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      (tendsto_truncExclusionSemigroup hc hmono hexh ht.le hf η).const_mul _)

/-- Convergence of the resolvent inner product `∫ f R^{F_n}_λ f dν_b → ∫ f R_λ f dν_b`. -/
theorem tendsto_integral_mul_truncExclusionResolvent [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {F : ℕ → Finset S} (hmono : Monotone F)
    (hexh : ∀ x : S, ∃ n, x ∈ F n) (b : unitInterval) {lam : ℝ} (hlam : 0 < lam)
    {f : (S → Bool) → ℝ} (hf : Continuous f) :
    Tendsto (fun n ↦ ∫ η, f η * truncExclusionResolvent c (F n) lam f η ∂bernoulliHomMeasure S b)
      atTop (𝓝 (∫ η, f η * exclusionResolvent c lam f η ∂bernoulliHomMeasure S b)) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hf
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M * (M / lam))
    (fun n ↦ (hf.mul
      (continuous_truncExclusionResolvent hc (F n) hlam hf)).measurable.aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ ae_of_all _ fun η ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM η) (abs_truncExclusionResolvent_le c (F n) hlam hM0 hM η)
        (abs_nonneg _) hM0)
    (ae_of_all _ fun η ↦ (tendsto_truncExclusionResolvent hc hmono hexh hlam hf η).const_mul _)

private lemma exists_monotone_exhaustion [Countable S] :
    ∃ F : ℕ → Finset S, Monotone F ∧ ∀ x : S, ∃ n, x ∈ F n := by
  classical
  by_cases hne : Nonempty S
  · obtain ⟨e, he⟩ := exists_surjective_nat S
    refine ⟨fun n ↦ (Finset.range (n + 1)).image e,
      fun m n hmn ↦ Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)),
      fun x ↦ ?_⟩
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self n))⟩
  · exact ⟨fun _ ↦ ∅, monotone_const, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- Variational energy bound on the infinite-volume resolvent: if
`∫ f g dν_b - E_c(g) ≤ B` for every `g ∈ L²(ν_b)` with finite Dirichlet energy, then
`∫ f R_λ f dν_b ≤ 4 B` uniformly in `λ > 0`. -/
theorem integral_mul_exclusionResolvent_le [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : unitInterval) {lam : ℝ} (hlam : 0 < lam)
    {f : (S → Bool) → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ g : (S → Bool) → ℝ, MemLp g 2 (bernoulliHomMeasure S b) →
      Summable (fun p : S × S ↦ c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g) →
      ∫ η, f η * g η ∂bernoulliHomMeasure S b - exclusionDirichletForm c b g ≤ B) :
    ∫ η, f η * exclusionResolvent c lam f η ∂bernoulliHomMeasure S b ≤ 4 * B := by
  classical
  let ν := bernoulliHomMeasure S b; let u := exclusionResolvent c lam f
  let a := ∫ η, f η * u η ∂ν
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hf
  obtain ⟨F, hmono, hexh⟩ := exists_monotone_exhaustion (S := S)
  let uₙ (n : ℕ) := truncExclusionResolvent c (F n) lam f
  have huₙ_cont : ∀ n, Continuous (uₙ n) := fun n ↦
    continuous_truncExclusionResolvent hc (F n) hlam hf
  have huₙ_bd : ∀ n η, |uₙ n η| ≤ M / lam := fun n η ↦
    abs_truncExclusionResolvent_le c (F n) hlam hM0 hM η
  have huₙ_lim : ∀ η, Tendsto (fun n ↦ uₙ n η) atTop (𝓝 (u η)) := fun η ↦
    tendsto_truncExclusionResolvent hc hmono hexh hlam hf η
  have hu_L2 : MemLp u 2 ν := MemLp.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (huₙ_cont n).measurable.aestronglyMeasurable) (ae_of_all _ huₙ_lim))
    (M / lam) (ae_of_all _ fun η ↦ by
      rw [Real.norm_eq_abs]
      exact le_of_tendsto (huₙ_lim η).abs (Eventually.of_forall fun n ↦ huₙ_bd n η))
  have ha_lim : Tendsto (fun n ↦ ∫ η, f η * uₙ n η ∂ν) atTop (𝓝 a) :=
    tendsto_integral_mul_truncExclusionResolvent hc hmono hexh b hlam hf
  have ha_nn : 0 ≤ a := ge_of_tendsto ha_lim (Eventually.of_forall fun n ↦ by
    rw [← truncExclusionResolvent_energy_eq hc (F n) b hlam hf]
    exact add_nonneg (mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _))
      (exclusionDirichletForm_nonneg (isSymmetricExclusionRate_truncRate hc (F n)).nonneg b _))
  have hsq_lim : Tendsto (fun n ↦ ∫ η, (uₙ n η) ^ 2 ∂ν) atTop (𝓝 (∫ η, (u η) ^ 2 ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (M / lam) ^ 2)
      (fun n ↦ ((huₙ_cont n).pow 2).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [huₙ_bd n η, abs_nonneg (uₙ n η), sq_abs (uₙ n η)])
      (ae_of_all _ fun η ↦ (huₙ_lim η).pow 2)
  have hbond_lim : ∀ x y : S, Tendsto (fun n ↦ exclusionBondIntegral b x y (uₙ n))
      atTop (𝓝 (exclusionBondIntegral b x y u)) := fun x y ↦ by
    simp only [exclusionBondIntegral_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * (M / lam)) ^ 2)
      (fun n ↦ (((huₙ_cont n).comp (continuous_swapCoord x y)).sub (huₙ_cont n)).pow 2
        |>.measurable.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hd : |uₙ n (swapCoord x y η) - uₙ n η| ≤ 2 * (M / lam) :=
          (abs_sub _ _).trans (by linarith [huₙ_bd n (swapCoord x y η), huₙ_bd n η])
        nlinarith [abs_nonneg (uₙ n (swapCoord x y η) - uₙ n η),
          sq_abs (uₙ n (swapCoord x y η) - uₙ n η)])
      (ae_of_all _ fun η ↦ ((huₙ_lim (swapCoord x y η)).sub (huₙ_lim η)).pow 2)
  have hfin_le : ∀ E : Finset (S × S),
      lam * ∫ η, (u η) ^ 2 ∂ν +
        (1 / 4 : ℝ) * ∑ p ∈ E, c p.1 p.2 * exclusionBondIntegral b p.1 p.2 u ≤ a := fun E ↦ by
    choose idx hidx using hexh
    let N : ℕ := E.sup fun p ↦ max (idx p.1) (idx p.2)
    have hE_sub : ∀ n ≥ N, E ⊆ F n ×ˢ F n := fun n hn p hp ↦
      Finset.mem_product.mpr
        ⟨hmono ((le_max_left _ _).trans ((Finset.le_sup (f := fun q : S × S ↦
            max (idx q.1) (idx q.2)) hp).trans hn)) (hidx p.1),
         hmono ((le_max_right _ _).trans ((Finset.le_sup (f := fun q : S × S ↦
            max (idx q.1) (idx q.2)) hp).trans hn)) (hidx p.2)⟩
    refine le_of_tendsto_of_tendsto ((hsq_lim.const_mul lam).add
      ((tendsto_sum_fin E fun p _ ↦ (hbond_lim p.1 p.2).const_mul (c p.1 p.2)).const_mul _))
      ha_lim ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← truncExclusionResolvent_energy_eq hc (F n) b hlam hf]; gcongr
    rw [exclusionDirichletForm_def,
      tsum_prod_truncRate_eq_sum c (F n) fun x y ↦ exclusionBondIntegral b x y (uₙ n),
      ← Finset.sum_product']
    gcongr
    · exact fun p _ _ ↦
        mul_nonneg (hc.nonneg p.1 p.2) (exclusionBondIntegral_nonneg b p.1 p.2 (uₙ n))
    · exact hE_sub n hn
  have hnn : ∀ p : S × S, 0 ≤ c p.1 p.2 * exclusionBondIntegral b p.1 p.2 u := fun p ↦
    mul_nonneg (hc.nonneg p.1 p.2) (exclusionBondIntegral_nonneg b p.1 p.2 u)
  have hu_sq_nn : 0 ≤ lam * ∫ η, (u η) ^ 2 ∂ν :=
    mul_nonneg hlam.le (integral_nonneg fun η ↦ sq_nonneg (u η))
  have hsum : Summable (fun p : S × S ↦ c p.1 p.2 * exclusionBondIntegral b p.1 p.2 u) :=
    summable_of_sum_le (c := 4 * a) hnn fun E ↦ by linarith [hfin_le E]
  have hE_le_a : exclusionDirichletForm c b u ≤ a := by
    rw [exclusionDirichletForm_def]
    linarith [hsum.tsum_le_of_sum_le (a₂ := 4 * a) fun E ↦ by linarith [hfin_le E]]
  have hquad : ∀ α : ℝ, α * a - α ^ 2 * exclusionDirichletForm c b u ≤ B := fun α ↦ by
    have hbm : ∀ x y : S,
        exclusionBondIntegral b x y (fun η ↦ α * u η) = α ^ 2 * exclusionBondIntegral b x y u :=
      fun x y ↦ by
        simp only [exclusionBondIntegral_def]
        rw [show (fun η ↦ (α * u (swapCoord x y η) - α * u η) ^ 2) =
            fun η ↦ α ^ 2 * (u (swapCoord x y η) - u η) ^ 2 by ext η; ring, integral_const_mul]
    have hsum_α : Summable (fun p : S × S ↦
        c p.1 p.2 * exclusionBondIntegral b p.1 p.2 (fun η ↦ α * u η)) := by
      rw [show (fun p : S × S ↦ c p.1 p.2 * exclusionBondIntegral b p.1 p.2 (fun η ↦ α * u η)) =
          fun p ↦ α ^ 2 * (c p.1 p.2 * exclusionBondIntegral b p.1 p.2 u) by
        ext p; rw [hbm]; ring]
      exact hsum.mul_left (α ^ 2)
    have hv := hvar (fun η ↦ α * u η) (hu_L2.const_mul α) hsum_α
    rw [show ∫ η, f η * (α * u η) ∂ν = α * a by
          rw [show (fun η ↦ f η * (α * u η)) = fun η ↦ α * (f η * u η) by ext η; ring,
            integral_const_mul],
      show exclusionDirichletForm c b (fun η ↦ α * u η) =
          α ^ 2 * exclusionDirichletForm c b u by
        simp only [exclusionDirichletForm_def, hbm]
        rw [show (fun p : S × S ↦ c p.1 p.2 * (α ^ 2 * exclusionBondIntegral b p.1 p.2 u)) =
            fun p ↦ α ^ 2 * (c p.1 p.2 * exclusionBondIntegral b p.1 p.2 u) by ext p; ring,
          tsum_mul_left]; ring] at hv
    exact hv
  rcases (exclusionDirichletForm_nonneg hc.nonneg b u).eq_or_lt with hE0 | hEpos
  · by_contra hgt; push Not at hgt
    have ht := hquad ((B + 1) / a)
    rw [← hE0, mul_zero, sub_zero, div_mul_cancel₀ _ (show a ≠ 0 by linarith)] at ht; linarith
  · have ht := hquad (a / (2 * exclusionDirichletForm c b u))
    have hne : (2 * exclusionDirichletForm c b u) ≠ 0 := by positivity
    rw [show a / (2 * exclusionDirichletForm c b u) * a -
        (a / (2 * exclusionDirichletForm c b u)) ^ 2 * exclusionDirichletForm c b u =
        a ^ 2 / (4 * exclusionDirichletForm c b u) by field_simp; ring] at ht
    have hsq : a ^ 2 ≤ 4 * B * exclusionDirichletForm c b u := by
      linarith [(div_le_iff₀ (show (0 : ℝ) < 4 * exclusionDirichletForm c b u by
        positivity)).mp ht]
    nlinarith [hsq.trans (by nlinarith : 4 * B * exclusionDirichletForm c b u ≤ 4 * B * a)]

end InfiniteVolume
end PaperLib.ProbabilityTheory
end
