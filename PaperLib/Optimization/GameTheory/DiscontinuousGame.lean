module

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Discontinuous Strategic-Form Games, Security Conditions, and Mixed-Strategy Existence

This module formalizes the canonical probability-measure mixed extension of strategic-form games
and the discontinuous-game existence theory of Reny (1999), Monteiro & Page (2007), and
Prokopovych (2014) under standard Lean axioms.

## Main declarations

- `GameTheory.mixedExtension`, `GameTheory.diracProfile`, `GameTheory.probConvexComb`:
  canonical probability-measure mixed extension, pure Dirac profiles, and finite convex
  combinations of probability measures.
- `GameTheory.mixedExtension_diracProfile`, `GameTheory.isPermInvariant_mixedExtension`,
  `GameTheory.mixedExtension_update_eq_integral`, `GameTheory.mixedExtension_probConvexComb`,
  `GameTheory.mixedExtension_update_probConvexComb`,
  `GameTheory.isNashEquilibrium_mixedExtension_iff_forall_pure`,
  `GameTheory.continuous_mixedExtension`: structural, Fubini, multilinearity, pure-deviation
  equilibrium, and weak-continuity properties of `mixedExtension`.
- `GameTheory.IsPayoffSecure`, `GameTheory.IsUniformlyPayoffSecure`,
  `GameTheory.IsDiagonallyPayoffSecure`, `GameTheory.IsStrongDiagonallyPayoffSecure`,
  `GameTheory.IsUniformlyDiagonallySecure`, `GameTheory.IsReciprocallyUSC`,
  `GameTheory.IsDiagonallyReciprocallyUSC`, `GameTheory.IsBetterReplySecure`,
  `GameTheory.IsDiagonallyBetterReplySecure`: security and semicontinuity hierarchy.
- `GameTheory.isBetterReplySecure_of_isReciprocallyUSC_of_isPayoffSecure`,
  `GameTheory.isDiagonallyBetterReplySecure_of_strongDiagonallyPayoffSecure`,
  `GameTheory.isDiagonallyBetterReplySecure_of_isUniformlyDiagonallySecure`: Reny's better-reply
  security criteria.
- `GameTheory.exists_isNashEquilibrium_mixedExtension_of_isBetterReplySecure`,
  `GameTheory.exists_isNashEquilibrium_mixedExtension_of_isReciprocallyUSC_of_isPayoffSecure`,
  `GameTheory.exists_isNashEquilibrium_mixedExtension_of_continuous`: Reny's mixed-strategy Nash
  equilibrium existence theorem and Glicksberg's continuous-game corollary.
- `GameTheory.bilinearZeroSumPayoff`, `GameTheory.nonUniformPayoffSecurePayoff`,
  `GameTheory.stepZeroSumPayoff`: concrete continuum witnesses separating the security hierarchy.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace GameTheory

section MixedExtensionMeasure
variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]

/-- Canonical mixed extension of $u : \iota \to (\prod_j S_j) \to \mathbb{R}$ to probability
measure profiles $\mu \in \prod_j \mathcal{P}(S_j)$, integrating $u_i$ against $\prod_j \mu_j$. -/
noncomputable def mixedExtension (u : ι → (∀ j, S j) → ℝ) (i : ι)
    (μ : ∀ j, ProbabilityMeasure (S j)) : ℝ :=
  ∫ x, u i x ∂(ProbabilityMeasure.pi μ : Measure (∀ j, S j))

/-- Definitional unfolding of `mixedExtension`. -/
theorem mixedExtension_def (u : ι → (∀ j, S j) → ℝ) (i : ι) (μ : ∀ j, ProbabilityMeasure (S j)) :
    mixedExtension u i μ = ∫ x, u i x ∂(ProbabilityMeasure.pi μ : Measure (∀ j, S j)) := (rfl)

@[grind =]
theorem mixedExtension_apply {u : ι → (∀ j, S j) → ℝ} {i : ι} {μ : ∀ j, ProbabilityMeasure (S j)} :
    mixedExtension u i μ = ∫ x, u i x ∂(ProbabilityMeasure.pi μ : Measure (∀ j, S j)) := (rfl)

/-- A measurable, uniformly bounded payoff $u_i$ is integrable against $\prod_j \mu_j$. -/
theorem integrable_of_bound_mixedExtension {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ}
    (hmeas : Measurable (u i)) (hbdd : ∀ x, |u i x| ≤ M) (μ : ∀ j, ProbabilityMeasure (S j)) :
    Integrable (u i) (ProbabilityMeasure.pi μ : Measure (∀ j, S j)) :=
  Integrable.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using hbdd x)

/-- Upper bound for `mixedExtension` from a pointwise upper bound on an integrable payoff $u_i$. -/
theorem mixedExtension_le_of_le {u : ι → (∀ j, S j) → ℝ} {i : ι} {c : ℝ}
    {μ : ∀ j, ProbabilityMeasure (S j)}
    (hint : Integrable (u i) (ProbabilityMeasure.pi μ : Measure (∀ j, S j)))
    (hle : ∀ x, u i x ≤ c) : mixedExtension u i μ ≤ c := by
  rw [mixedExtension_def]
  exact (integral_mono hint (integrable_const c) hle).trans_eq (by simp [integral_const])

/-- Lower bound for `mixedExtension` from a pointwise lower bound on an integrable payoff $u_i$. -/
theorem le_mixedExtension_of_le {u : ι → (∀ j, S j) → ℝ} {i : ι} {c : ℝ}
    {μ : ∀ j, ProbabilityMeasure (S j)}
    (hint : Integrable (u i) (ProbabilityMeasure.pi μ : Measure (∀ j, S j)))
    (hle : ∀ x, c ≤ u i x) : c ≤ mixedExtension u i μ := by
  rw [mixedExtension_def]
  exact (by simp [integral_const] :
    c = ∫ _ : (∀ j, S j), c ∂(ProbabilityMeasure.pi μ : Measure _)).trans_le
    (integral_mono (integrable_const c) hint hle)

/-- Uniform absolute bound for `mixedExtension` from a pointwise absolute bound on $u_i$. -/
theorem abs_mixedExtension_le {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ}
    (hbdd : ∀ x, |u i x| ≤ M) (μ : ∀ j, ProbabilityMeasure (S j)) : |mixedExtension u i μ| ≤ M := by
  rw [mixedExtension_def, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := (ProbabilityMeasure.pi μ : Measure (∀ j, S j)))
    (f := u i) (C := M) (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbdd x)
  simpa using h

end MixedExtensionMeasure

section DiracAndSymmetry

/-- Pure-strategy Dirac profile embedding $x \in \prod_j S_j$ into $\prod_j \mathcal{P}(S_j)$. -/
noncomputable def diracProfile {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (x : ∀ j, S j) : ∀ j, ProbabilityMeasure (S j) := fun j ↦ diracProba (x j)

/-- Definitional unfolding of `diracProfile`. -/
theorem diracProfile_def {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)] (x : ∀ j, S j) :
    diracProfile x = fun j ↦ diracProba (x j) := (rfl)

@[simp, grind =]
theorem diracProfile_apply {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (x : ∀ j, S j) (j : ι) : diracProfile x j = diracProba (x j) := (rfl)

/-- Unilateral update equivariance of `diracProfile`. -/
theorem diracProfile_update {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (x : ∀ j, S j) (i : ι) (y : S i) :
    diracProfile (Function.update x i y) = Function.update (diracProfile x) i (diracProba y) := by
  funext j; by_cases hji : j = i
  · subst hji; simp [diracProfile_apply]
  · simp [diracProfile_apply, hji]

/-- The product of coordinate Dirac probability measures equals the joint Dirac measure. -/
theorem toMeasure_pi_diracProfile {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (x : ∀ j, S j) :
    (ProbabilityMeasure.pi (diracProfile x) : Measure (∀ j, S j)) = Measure.dirac x := by
  classical
  change Measure.pi (fun j ↦ (diracProba (x j) : Measure (S j))) = Measure.dirac x
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs)]
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact (Finset.prod_eq_one fun j _ ↦ Measure.dirac_apply_of_mem (hx j (Set.mem_univ j))).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi, not_forall] at hx; obtain ⟨j, hj⟩ := hx
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    change Measure.dirac (x j) (s j) = 0
    rw [Measure.dirac_apply' (x j) (hs j), Set.indicator_of_notMem hj]

/-- Evaluating `mixedExtension` on a pure Dirac profile recovers $u_i(x)$ for measurable $u_i$. -/
theorem mixedExtension_diracProfile {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] {u : ι → (∀ j, S j) → ℝ} {i : ι}
    (hmeas : Measurable (u i)) (x : ∀ j, S j) : mixedExtension u i (diracProfile x) = u i x := by
  rw [mixedExtension_def, toMeasure_pi_diracProfile, integral_dirac' _ _ hmeas.stronglyMeasurable]

/-- Player-permutation change-of-variables identity for `mixedExtension` on a common space $A$. -/
theorem mixedExtension_permuteProfile {ι A : Type*} [Fintype ι] [MeasurableSpace A]
    (u : ι → (ι → A) → ℝ) (π : Equiv.Perm ι) (i : ι) (μ : ι → ProbabilityMeasure A) :
    mixedExtension u i (permuteProfile π μ) =
      ∫ x, u i (permuteProfile π x) ∂(ProbabilityMeasure.pi μ : Measure (ι → A)) := by
  rw [mixedExtension_def]
  have hmp := (measurePreserving_piCongrLeft (fun j ↦ (μ j : Measure A)) π).symm
  have hcoe : ∀ x : ι → A,
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ A) π).symm x = permuteProfile π x :=
    fun _ ↦ funext fun _ ↦ rfl
  simpa only [ProbabilityMeasure.toMeasure_pi, permuteProfile_apply, hcoe] using
    (hmp.integral_comp' (u i)).symm

/-- The canonical mixed extension preserves player-permutation invariance (`IsPermInvariant`). -/
theorem isPermInvariant_mixedExtension {ι A : Type*} [Fintype ι] [MeasurableSpace A]
    {u : ι → (ι → A) → ℝ} (hu : IsPermInvariant u) : IsPermInvariant (mixedExtension u) :=
  fun π i μ ↦ by
    rw [mixedExtension_permuteProfile, mixedExtension_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ hu π i x)

end DiracAndSymmetry

section FubiniAndConvexComb

private def splitCoordEquiv {ι : Type*} [DecidableEq ι] (S : ι → Type*)
    [∀ j, MeasurableSpace (S j)] (i : ι) :
    S i × (∀ j : {j // j ≠ i}, S j.1) ≃ᵐ (∀ j, S j) :=
  ((MeasurableEquiv.piUnique (fun j : {j // j = i} ↦ S j.1)).symm.prodCongr
      (MeasurableEquiv.refl (∀ j : {j // j ≠ i}, S j.1))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd S (· = i)).symm

private lemma splitCoordEquiv_self {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] (i : ι) (y : S i) (z : ∀ j : {j // j ≠ i}, S j.1) :
    splitCoordEquiv S i (y, z) i = y := by
  simp only [splitCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique, Equiv.piUnique, MeasurableEquiv.symm_mk,
    Equiv.coe_fn_symm_mk, dite_true]; rfl

private lemma splitCoordEquiv_of_ne {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] {i j : ι} (hji : j ≠ i) (y : S i)
    (z : ∀ k : {k // k ≠ i}, S k.1) : splitCoordEquiv S i (y, z) j = z ⟨j, hji⟩ := by
  simp [splitCoordEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.prodCongr, Equiv.prodCongr, hji]

private lemma measurePreserving_splitCoordEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] (i : ι)
    (μ : ∀ j, ProbabilityMeasure (S j)) (ν : ProbabilityMeasure (S i)) :
    MeasurePreserving (splitCoordEquiv S i)
      ((ν : Measure (S i)).prod (Measure.pi fun j : {j // j ≠ i} ↦ (μ j.1 : Measure (S j.1))))
      (Measure.pi fun j ↦ (Function.update μ i ν j : Measure (S j))) := by
  let e := splitCoordEquiv S i
  refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s = s i ×ˢ Set.univ.pi (fun j : {j // j ≠ i} ↦ s j.1) := by
    ext ⟨y, z⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨splitCoordEquiv_self i y z ▸ h i, fun j ↦
      splitCoordEquiv_of_ne j.2 y z ▸ h j.1⟩, fun ⟨hy, hz⟩ j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa only [e, splitCoordEquiv_self] using hy
    · simpa only [e, splitCoordEquiv_of_ne hji] using hz ⟨j, hji⟩
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]; congr 1
  refine Finset.prod_bij (fun (j : {j // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ by simp [j.2]

private lemma dirac_prod_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (y : α) (ρ : Measure β) [SFinite ρ] : (Measure.dirac y).prod ρ = ρ.map (Prod.mk y) := by
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

private lemma mixedExtension_update_dirac_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι}
    (hmeas : Measurable (u i)) (μ : ∀ j, ProbabilityMeasure (S j)) (y : S i) :
    mixedExtension u i (Function.update μ i (diracProba y)) =
      ∫ z, u i (splitCoordEquiv S i (y, z))
        ∂(Measure.pi fun j : {j // j ≠ i} ↦ (μ j.1 : Measure (S j.1))) := by
  let ρ := Measure.pi fun j : {j // j ≠ i} ↦ (μ j.1 : Measure (S j.1))
  let e := splitCoordEquiv S i
  have hmp := measurePreserving_splitCoordEquiv i μ (diracProba y)
  rw [mixedExtension_def, ProbabilityMeasure.toMeasure_pi, ← hmp.integral_comp' (u i)]
  change ∫ p, u i (e p) ∂((Measure.dirac y).prod ρ) = ∫ z, u i (e (y, z)) ∂ρ
  rw [dirac_prod_eq_map y ρ]
  exact integral_map measurable_prodMk_left.aemeasurable
    (hmeas.stronglyMeasurable.comp_measurable e.measurable).aestronglyMeasurable

/-- **Unilateral Fubini decomposition of `mixedExtension`**: player $i$'s expected payoff under
deviation $\nu \in \mathcal{P}(S_i)$ against $\mu_{-i}$ equals the $\nu$-integral of the
pure-deviation payoffs $y \mapsto U_i(\mu_{-i}, \delta_y)$. -/
theorem mixedExtension_update_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι}
    (hmeas : Measurable (u i)) (μ : ∀ j, ProbabilityMeasure (S j)) (ν : ProbabilityMeasure (S i))
    (hint : Integrable (u i)
      (ProbabilityMeasure.pi (Function.update μ i ν) : Measure (∀ j, S j))) :
    mixedExtension u i (Function.update μ i ν) =
      ∫ y, mixedExtension u i (Function.update μ i (diracProba y)) ∂(ν : Measure (S i)) := by
  let e := splitCoordEquiv S i
  have hmp := measurePreserving_splitCoordEquiv i μ ν
  rw [mixedExtension_def, ProbabilityMeasure.toMeasure_pi, ← hmp.integral_comp' (u i)]
  have hint_prod : Integrable (fun p ↦ u i (e p))
      ((ν : Measure (S i)).prod (Measure.pi fun j : {j // j ≠ i} ↦ (μ j.1 : Measure (S j.1)))) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [integral_prod (fun p ↦ u i (e p)) hint_prod]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    (mixedExtension_update_dirac_eq_inner hmeas μ y).symm)

/-- Finite convex combination $\sum_{a \in \alpha} w_a \nu_a \in \mathcal{P}(X)$ of probability
measures $\nu : \alpha \to \mathcal{P}(X)$ with weights in `Convexity.StdSimplex ℝ α`. -/
noncomputable def probConvexComb {α X : Type*} [Fintype α] [MeasurableSpace X]
    (w : Convexity.StdSimplex ℝ α) (ν : α → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ a : α, ENNReal.ofReal (w.weights a) • (ν a : Measure X), ⟨by
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ w.weights_nonneg a), w.total_of_fintype,
      ENNReal.ofReal_one]⟩⟩

/-- Definitional unfolding of `probConvexComb`. -/
theorem probConvexComb_def {α X : Type*} [Fintype α] [MeasurableSpace X]
    (w : Convexity.StdSimplex ℝ α) (ν : α → ProbabilityMeasure X) :
    (probConvexComb w ν : Measure X) =
      ∑ a : α, ENNReal.ofReal (w.weights a) • (ν a : Measure X) := (rfl)

@[simp]
theorem toMeasure_probConvexComb {α X : Type*} [Fintype α] [MeasurableSpace X]
    (w : Convexity.StdSimplex ℝ α) (ν : α → ProbabilityMeasure X) :
    (probConvexComb w ν : Measure X) =
      ∑ a : α, ENNReal.ofReal (w.weights a) • (ν a : Measure X) := (rfl)

/-- A point-mass simplex weight selects the corresponding measure in `probConvexComb`. -/
@[simp]
theorem probConvexComb_single {α X : Type*} [Fintype α] [MeasurableSpace X]
    (a : α) (ν : α → ProbabilityMeasure X) : probConvexComb (.single a) ν = ν a := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_probConvexComb, Finset.sum_eq_single a]
  · simp [Convexity.StdSimplex.weights_single]
  · intro b _ hba
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne hba]; simp
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Product of finite convex combinations of probability measures expands multilinearly. -/
theorem toMeasure_pi_probConvexComb {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] {S : ι → Type*} [∀ j, MeasurableSpace (S j)]
    (σ : ∀ j, Convexity.StdSimplex ℝ (α j)) (ν : ∀ j, α j → ProbabilityMeasure (S j)) :
    (ProbabilityMeasure.pi (fun j ↦ probConvexComb (σ j) (ν j)) : Measure (∀ j, S j)) =
      ∑ a : (∀ j, α j), ENNReal.ofReal (∏ j, (σ j).weights (a j)) •
        (ProbabilityMeasure.pi (fun j ↦ ν j (a j)) : Measure (∀ j, S j)) := by
  change Measure.pi (fun j ↦ (probConvexComb (σ j) (ν j) : Measure (S j))) = _
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul, ProbabilityMeasure.toMeasure_pi, Measure.pi_pi,
    toMeasure_probConvexComb, FunLike.coe_sum, Finset.sum_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (σ j).weights_nonneg (a j)]

/-- **Multilinearity of `mixedExtension` over finite convex combinations**: evaluating
`mixedExtension u` on coordinatewise mixtures coincides with `GameTheory.mixedPayoff`. -/
theorem mixedExtension_probConvexComb {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] {S : ι → Type*} [∀ j, MeasurableSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ} (hmeas : Measurable (u i)) (hbdd : ∀ x, |u i x| ≤ M)
    (σ : ∀ j, Convexity.StdSimplex ℝ (α j)) (ν : ∀ j, α j → ProbabilityMeasure (S j)) :
    mixedExtension u i (fun j ↦ probConvexComb (σ j) (ν j)) =
      mixedPayoff (fun k (a : ∀ j, α j) ↦ mixedExtension u k (fun j ↦ ν j (a j))) i σ := by
  classical
  rw [mixedExtension_def, toMeasure_pi_probConvexComb, mixedPayoff_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (σ j).weights_nonneg (a j)),
      mixedExtension_def]
  · exact fun a _ ↦ (integrable_of_bound_mixedExtension hmeas hbdd
      (fun j ↦ ν j (a j))).smul_measure ENNReal.ofReal_ne_top

/-- **Unilateral convex-combination linearity of `mixedExtension`**. -/
theorem mixedExtension_update_probConvexComb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] {S : ι → Type*} [∀ j, MeasurableSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ} (hmeas : Measurable (u i)) (hbdd : ∀ x, |u i x| ≤ M)
    (μ : ∀ j, ProbabilityMeasure (S j)) (w : Convexity.StdSimplex ℝ α)
    (ν : α → ProbabilityMeasure (S i)) :
    mixedExtension u i (Function.update μ i (probConvexComb w ν)) =
      ∑ a : α, w.weights a * mixedExtension u i (Function.update μ i (ν a)) := by
  have hpi :
      (ProbabilityMeasure.pi (Function.update μ i (probConvexComb w ν)) : Measure (∀ j, S j)) =
        ∑ a : α, ENNReal.ofReal (w.weights a) •
          (ProbabilityMeasure.pi (Function.update μ i (ν a)) : Measure (∀ j, S j)) := by
    change Measure.pi (fun j ↦ (Function.update μ i (probConvexComb w ν) j : Measure (S j))) = _
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, smul_eq_mul, ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, toMeasure_probConvexComb, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [mixedExtension_def, hpi, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w.weights_nonneg a),
      mixedExtension_def]
  · exact fun a _ ↦ (integrable_of_bound_mixedExtension hmeas hbdd
      (Function.update μ i (ν a))).smul_measure ENNReal.ofReal_ne_top

/-- **Pure-deviation characterization of mixed-strategy Nash equilibrium**: for a bounded
measurable game $u$, $\mu$ is a Nash equilibrium of `mixedExtension u` iff no pure Dirac
deviation improves any player's payoff. -/
theorem isNashEquilibrium_mixedExtension_iff_forall_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {M : ℝ}
    (hmeas : ∀ i, Measurable (u i)) (hbdd : ∀ i x, |u i x| ≤ M)
    {μ : ∀ j, ProbabilityMeasure (S j)} :
    IsNashEquilibrium (mixedExtension u) μ ↔
      ∀ i (y : S i), mixedExtension u i (Function.update μ i (diracProba y)) ≤
        mixedExtension u i μ := by
  rw [isNashEquilibrium_iff]
  refine ⟨fun h i y ↦ h i (diracProba y), fun h i ν ↦ ?_⟩
  rw [mixedExtension_update_eq_integral (hmeas i) μ ν
    (integrable_of_bound_mixedExtension (hmeas i) (hbdd i) _)]
  have hmeas_pure : StronglyMeasurable
      (fun y : S i ↦ mixedExtension u i (Function.update μ i (diracProba y))) := by
    simp_rw [mixedExtension_update_dirac_eq_inner (hmeas i) μ]
    exact ((hmeas i).stronglyMeasurable.comp_measurable
      (splitCoordEquiv S i).measurable).integral_prod_right'
  have hint_pure : Integrable
      (fun y : S i ↦ mixedExtension u i (Function.update μ i (diracProba y)))
      (ν : Measure (S i)) :=
    Integrable.of_bound hmeas_pure.aestronglyMeasurable M (Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using abs_mixedExtension_le (hbdd i) _)
  exact (integral_mono hint_pure (integrable_const _) (h i)).trans_eq (by simp [integral_const])

/-- **Weak continuity of `mixedExtension`** on compact second-countable Hausdorff Borel spaces. -/
theorem continuous_mixedExtension {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)] [∀ j, T2Space (S j)]
    [∀ j, SecondCountableTopology (S j)] [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} (hcont : Continuous (u i)) :
    Continuous (mixedExtension u i) := by
  have : ∀ j, TopologicalSpace.PseudoMetrizableSpace (S j) := fun j ↦
    let _ := TopologicalSpace.metrizableSpace_of_t3_secondCountable (S j); inferInstance
  let f : C(∀ j, S j, ℝ) := ⟨u i, hcont⟩
  exact ((ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mp
    continuous_id) f).comp ProbabilityMeasure.continuous_pi

end FubiniAndConvexComb

section SecurityConditions
variable {ι : Type*} {X : ι → Type*} {A : Type*}

private lemma continuous_update_const [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    (i : ι) (xᵢ : X i) : Continuous (fun y : ∀ j, X j ↦ Function.update y i xᵢ) := by
  refine continuous_pi fun j ↦ ?_; by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using continuous_const
  · simpa only [Function.update_of_ne hji] using continuous_apply j

private lemma continuous_diag_update [DecidableEq ι] [TopologicalSpace A] (i : ι) (xᵢ : A) :
    Continuous (fun y : A ↦ Function.update (fun _ : ι ↦ y) i xᵢ) := by
  refine continuous_pi fun j ↦ ?_; by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using continuous_const
  · have heq : (fun y : A ↦ Function.update (fun _ : ι ↦ y) i xᵢ j) = id :=
      funext fun _ ↦ Function.update_of_ne hji _ _
    rw [heq]; exact continuous_id

/-- **Payoff security** (Reny 1999): for every player $i$, profile $x$, and $\varepsilon > 0$,
some strategy $\bar{x}_i \in X_i$ secures $u_i(x) - \varepsilon$ on a neighborhood of $x$. -/
def IsPayoffSecure [DecidableEq ι] [∀ i, TopologicalSpace (X i)] (u : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ (i : ι) (x : ∀ j, X j) (ε : ℝ), 0 < ε →
    ∃ (xBar : X i) (V : Set (∀ j, X j)), V ∈ 𝓝 x ∧
      ∀ y ∈ V, u i x - ε ≤ u i (Function.update y i xBar)

/-- Definitional unfolding of `IsPayoffSecure`. -/
theorem isPayoffSecure_def [DecidableEq ι] [∀ i, TopologicalSpace (X i)] (u : ι → (∀ j, X j) → ℝ) :
    IsPayoffSecure u = (∀ (i : ι) (x : ∀ j, X j) (ε : ℝ), 0 < ε →
      ∃ (xBar : X i) (V : Set (∀ j, X j)), V ∈ 𝓝 x ∧
        ∀ y ∈ V, u i x - ε ≤ u i (Function.update y i xBar)) := (rfl)

@[grind =]
theorem isPayoffSecure_iff [DecidableEq ι] [∀ i, TopologicalSpace (X i)] {u : ι → (∀ j, X j) → ℝ} :
    IsPayoffSecure u ↔ ∀ (i : ι) (x : ∀ j, X j) (ε : ℝ), 0 < ε →
      ∃ (xBar : X i) (V : Set (∀ j, X j)), V ∈ 𝓝 x ∧
        ∀ y ∈ V, u i x - ε ≤ u i (Function.update y i xBar) := (Iff.rfl)

/-- Equivalence between `IsPayoffSecure` via neighborhoods of $x \in \prod_j X_j$ and via
neighborhoods of opponents' profiles $x_{-i} \in \prod_{j \ne i} X_j$. -/
theorem isPayoffSecure_iff_nhds_others [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} :
    IsPayoffSecure u ↔ ∀ (i : ι) (x : ∀ j, X j) (ε : ℝ), 0 < ε →
      ∃ (xBar : X i) (W : Set (∀ j : {j // j ≠ i}, X j.1)),
        W ∈ 𝓝 (fun j : {j // j ≠ i} ↦ x j.1) ∧
          ∀ y : ∀ j, X j, (fun j : {j // j ≠ i} ↦ y j.1) ∈ W →
            u i x - ε ≤ u i (Function.update y i xBar) := by
  constructor
  · intro hu i x ε hε; obtain ⟨xBar, V, hV, hsec⟩ := hu i x ε hε
    let f : (∀ j : {j // j ≠ i}, X j.1) → (∀ j, X j) :=
      fun z j ↦ if h : j = i then h ▸ x i else z ⟨j, h⟩
    have hf_cont : Continuous f := by
      refine continuous_pi fun j ↦ ?_; by_cases hji : j = i
      · subst hji; simpa only [f, dite_true] using continuous_const
      · have hfun : (fun z : ∀ k : {k // k ≠ i}, X k.1 ↦ f z j) = fun z ↦ z ⟨j, hji⟩ := by
          funext z; simp [f, hji]
        rw [hfun]; exact continuous_apply (⟨j, hji⟩ : {k // k ≠ i})
    have hfx : f (fun j : {j // j ≠ i} ↦ x j.1) = x := by
      funext j; by_cases hji : j = i
      · subst hji; simp [f]
      · simp [f, hji]
    refine ⟨xBar, f ⁻¹' V, hf_cont.continuousAt.preimage_mem_nhds (hfx.symm ▸ hV), fun y hy ↦ ?_⟩
    have hupd : Function.update (f (fun j : {j // j ≠ i} ↦ y j.1)) i xBar =
        Function.update y i xBar := by
      funext j; by_cases hji : j = i
      · subst hji; simp
      · simp [f, hji]
    exact hupd ▸ hsec _ hy
  · intro hu i x ε hε; obtain ⟨xBar, W, hW, hsec⟩ := hu i x ε hε
    have hproj : Continuous (fun (y : ∀ j, X j) (j : {j // j ≠ i}) ↦ y j.1) :=
      continuous_pi fun j ↦ continuous_apply j.1
    exact ⟨xBar, _, hproj.continuousAt.preimage_mem_nhds hW, fun y hy ↦ hsec y hy⟩

/-- **Uniform payoff security** (Monteiro & Page 2007): for every player $i$, action $x_i$, and
$\varepsilon > 0$, a single strategy $\bar{x}_i$ secures $u_i(x) - \varepsilon$ locally around
every profile $x$ with $x_i$ in coordinate $i$. -/
def IsUniformlyPayoffSecure [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    (u : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ (i : ι) (xᵢ : X i) (ε : ℝ), 0 < ε →
    ∃ xBar : X i, ∀ x : ∀ j, X j, x i = xᵢ →
      ∃ V ∈ 𝓝 x, ∀ y ∈ V, u i x - ε ≤ u i (Function.update y i xBar)

/-- Definitional unfolding of `IsUniformlyPayoffSecure`. -/
theorem isUniformlyPayoffSecure_def [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    (u : ι → (∀ j, X j) → ℝ) :
    IsUniformlyPayoffSecure u = (∀ (i : ι) (xᵢ : X i) (ε : ℝ), 0 < ε →
      ∃ xBar : X i, ∀ x : ∀ j, X j, x i = xᵢ →
        ∃ V ∈ 𝓝 x, ∀ y ∈ V, u i x - ε ≤ u i (Function.update y i xBar)) := (rfl)

@[grind =]
theorem isUniformlyPayoffSecure_iff [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} :
    IsUniformlyPayoffSecure u ↔ ∀ (i : ι) (xᵢ : X i) (ε : ℝ), 0 < ε →
      ∃ xBar : X i, ∀ x : ∀ j, X j, x i = xᵢ →
        ∃ V ∈ 𝓝 x, ∀ y ∈ V, u i x - ε ≤ u i (Function.update y i xBar) := (Iff.rfl)

/-- Equivalent `Function.update` formulation of `IsUniformlyPayoffSecure` over all profiles $x$. -/
theorem isUniformlyPayoffSecure_iff_update [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} :
    IsUniformlyPayoffSecure u ↔ ∀ (i : ι) (xᵢ : X i) (ε : ℝ), 0 < ε →
      ∃ xBar : X i, ∀ x : ∀ j, X j,
        ∃ V ∈ 𝓝 x, ∀ y ∈ V, u i (Function.update x i xᵢ) - ε ≤ u i (Function.update y i xBar) := by
  constructor
  · intro hu i xᵢ ε hε; obtain ⟨xBar, hxBar⟩ := hu i xᵢ ε hε
    refine ⟨xBar, fun x ↦ ?_⟩
    obtain ⟨U, hU, hsec⟩ := hxBar (Function.update x i xᵢ) (Function.update_self i xᵢ x)
    refine ⟨(fun y ↦ Function.update y i xᵢ) ⁻¹' U,
      (continuous_update_const i xᵢ).continuousAt.preimage_mem_nhds hU, fun y hy ↦ ?_⟩
    simpa only [Function.update_idem] using hsec _ hy
  · intro hu i xᵢ ε hε; obtain ⟨xBar, hxBar⟩ := hu i xᵢ ε hε
    refine ⟨xBar, fun x hx ↦ ?_⟩
    obtain ⟨V, hV, hsec⟩ := hxBar x
    have hself : Function.update x i xᵢ = x := by rw [← hx, Function.update_eq_self]
    exact ⟨V, hV, fun y hy ↦ hself ▸ hsec y hy⟩

/-- Uniform payoff security implies payoff security. -/
theorem IsUniformlyPayoffSecure.isPayoffSecure [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} (hu : IsUniformlyPayoffSecure u) : IsPayoffSecure u := by
  intro i x ε hε; obtain ⟨xBar, hxBar⟩ := hu i (x i) ε hε
  obtain ⟨V, hV, hsec⟩ := hxBar x rfl; exact ⟨xBar, V, hV, hsec⟩

/-- **Diagonal payoff security**: player $i$ can locally secure the diagonal payoff
$u_i(x, \dots, x) - \varepsilon$ against diagonal perturbations. -/
def IsDiagonallyPayoffSecure [DecidableEq ι] [TopologicalSpace A] (u : ι → (ι → A) → ℝ) : Prop :=
  ∀ (i : ι) (x : A) (ε : ℝ), 0 < ε →
    ∃ (xBar : A) (V : Set A), V ∈ 𝓝 x ∧
      ∀ y ∈ V, u i (fun _ ↦ x) - ε ≤ u i (Function.update (fun _ ↦ y) i xBar)

/-- Definitional unfolding of `IsDiagonallyPayoffSecure`. -/
theorem isDiagonallyPayoffSecure_def [DecidableEq ι] [TopologicalSpace A] (u : ι → (ι → A) → ℝ) :
    IsDiagonallyPayoffSecure u = (∀ (i : ι) (x : A) (ε : ℝ), 0 < ε →
      ∃ (xBar : A) (V : Set A), V ∈ 𝓝 x ∧
        ∀ y ∈ V, u i (fun _ ↦ x) - ε ≤ u i (Function.update (fun _ ↦ y) i xBar)) := (rfl)

@[grind =]
theorem isDiagonallyPayoffSecure_iff [DecidableEq ι] [TopologicalSpace A] {u : ι → (ι → A) → ℝ} :
    IsDiagonallyPayoffSecure u ↔ ∀ (i : ι) (x : A) (ε : ℝ), 0 < ε →
      ∃ (xBar : A) (V : Set A), V ∈ 𝓝 x ∧
        ∀ y ∈ V, u i (fun _ ↦ x) - ε ≤ u i (Function.update (fun _ ↦ y) i xBar) := (Iff.rfl)

/-- **Strong diagonal payoff security** (Reny 1999): player $i$ can locally secure
$u_i((x, \dots, x)_{-i}, x') - \varepsilon$ against diagonal perturbations for any $x, x' \in A$. -/
def IsStrongDiagonallyPayoffSecure [DecidableEq ι] [TopologicalSpace A]
    (u : ι → (ι → A) → ℝ) : Prop :=
  ∀ (i : ι) (x x' : A) (ε : ℝ), 0 < ε →
    ∃ (xBar : A) (V : Set A), V ∈ 𝓝 x ∧
      ∀ y ∈ V, u i (Function.update (fun _ ↦ x) i x') - ε ≤
        u i (Function.update (fun _ ↦ y) i xBar)

/-- Definitional unfolding of `IsStrongDiagonallyPayoffSecure`. -/
theorem isStrongDiagonallyPayoffSecure_def [DecidableEq ι] [TopologicalSpace A]
    (u : ι → (ι → A) → ℝ) :
    IsStrongDiagonallyPayoffSecure u = (∀ (i : ι) (x x' : A) (ε : ℝ), 0 < ε →
      ∃ (xBar : A) (V : Set A), V ∈ 𝓝 x ∧
        ∀ y ∈ V, u i (Function.update (fun _ ↦ x) i x') - ε ≤
          u i (Function.update (fun _ ↦ y) i xBar)) := (rfl)

@[grind =]
theorem isStrongDiagonallyPayoffSecure_iff [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} :
    IsStrongDiagonallyPayoffSecure u ↔ ∀ (i : ι) (x x' : A) (ε : ℝ), 0 < ε →
      ∃ (xBar : A) (V : Set A), V ∈ 𝓝 x ∧
        ∀ y ∈ V, u i (Function.update (fun _ ↦ x) i x') - ε ≤
          u i (Function.update (fun _ ↦ y) i xBar) := (Iff.rfl)

/-- Payoff security implies strong diagonal payoff security on a common action space. -/
theorem IsPayoffSecure.isStrongDiagonallyPayoffSecure [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} (hu : IsPayoffSecure u) : IsStrongDiagonallyPayoffSecure u := by
  intro i x x' ε hε; obtain ⟨xBar, U, hU, hsec⟩ := hu i (Function.update (fun _ ↦ x) i x') ε hε
  refine ⟨xBar, (fun y ↦ Function.update (fun _ ↦ y) i x') ⁻¹' U,
    (continuous_diag_update i x').continuousAt.preimage_mem_nhds hU, fun y hy ↦ ?_⟩
  simpa only [Function.update_idem] using hsec _ hy

/-- Strong diagonal payoff security implies diagonal payoff security. -/
theorem IsStrongDiagonallyPayoffSecure.isDiagonallyPayoffSecure [DecidableEq ι]
    [TopologicalSpace A] {u : ι → (ι → A) → ℝ} (hu : IsStrongDiagonallyPayoffSecure u) :
    IsDiagonallyPayoffSecure u :=
  fun i x ε hε ↦ by simpa only [Function.update_eq_self] using hu i x x ε hε

/-- Payoff security implies diagonal payoff security on a common action space. -/
theorem IsPayoffSecure.isDiagonallyPayoffSecure [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} (hu : IsPayoffSecure u) : IsDiagonallyPayoffSecure u :=
  hu.isStrongDiagonallyPayoffSecure.isDiagonallyPayoffSecure

/-- **Uniform diagonal security** (Prokopovych 2014): for every $i$, $x_i \in A$, and
$\varepsilon > 0$, a single $\bar{x} \in A$ locally secures
$u_i((x, \dots, x)_{-i}, x_i) - \varepsilon$ at every diagonal point $x \in A$. -/
def IsUniformlyDiagonallySecure [DecidableEq ι] [TopologicalSpace A] (u : ι → (ι → A) → ℝ) : Prop :=
  ∀ (i : ι) (xᵢ : A) (ε : ℝ), 0 < ε →
    ∃ xBar : A, ∀ x : A, ∃ V ∈ 𝓝 x,
      ∀ y ∈ V, u i (Function.update (fun _ ↦ x) i xᵢ) - ε ≤
        u i (Function.update (fun _ ↦ y) i xBar)

/-- Definitional unfolding of `IsUniformlyDiagonallySecure`. -/
theorem isUniformlyDiagonallySecure_def [DecidableEq ι] [TopologicalSpace A]
    (u : ι → (ι → A) → ℝ) :
    IsUniformlyDiagonallySecure u = (∀ (i : ι) (xᵢ : A) (ε : ℝ), 0 < ε →
      ∃ xBar : A, ∀ x : A, ∃ V ∈ 𝓝 x,
        ∀ y ∈ V, u i (Function.update (fun _ ↦ x) i xᵢ) - ε ≤
          u i (Function.update (fun _ ↦ y) i xBar)) := (rfl)

@[grind =]
theorem isUniformlyDiagonallySecure_iff [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} :
    IsUniformlyDiagonallySecure u ↔ ∀ (i : ι) (xᵢ : A) (ε : ℝ), 0 < ε →
      ∃ xBar : A, ∀ x : A, ∃ V ∈ 𝓝 x,
        ∀ y ∈ V, u i (Function.update (fun _ ↦ x) i xᵢ) - ε ≤
          u i (Function.update (fun _ ↦ y) i xBar) := (Iff.rfl)

/-- Uniform payoff security implies uniform diagonal security on a common action space. -/
theorem IsUniformlyPayoffSecure.isUniformlyDiagonallySecure [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} (hu : IsUniformlyPayoffSecure u) : IsUniformlyDiagonallySecure u := by
  intro i xᵢ ε hε; obtain ⟨xBar, hxBar⟩ := hu i xᵢ ε hε; refine ⟨xBar, fun x ↦ ?_⟩
  obtain ⟨U, hU, hsec⟩ := hxBar (Function.update (fun _ ↦ x) i xᵢ)
    (Function.update_self i xᵢ (fun _ : ι ↦ x))
  refine ⟨(fun y ↦ Function.update (fun _ ↦ y) i xᵢ) ⁻¹' U,
    (continuous_diag_update i xᵢ).continuousAt.preimage_mem_nhds hU, fun y hy ↦ ?_⟩
  simpa only [Function.update_idem] using hsec _ hy

/-- Uniform diagonal security implies strong diagonal payoff security. -/
theorem IsUniformlyDiagonallySecure.isStrongDiagonallyPayoffSecure [DecidableEq ι]
    [TopologicalSpace A] {u : ι → (ι → A) → ℝ} (hu : IsUniformlyDiagonallySecure u) :
    IsStrongDiagonallyPayoffSecure u := by
  intro i x x' ε hε; obtain ⟨xBar, hxBar⟩ := hu i x' ε hε
  obtain ⟨V, hV, hsec⟩ := hxBar x; exact ⟨xBar, V, hV, hsec⟩

/-- Uniform diagonal security implies diagonal payoff security. -/
theorem IsUniformlyDiagonallySecure.isDiagonallyPayoffSecure [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} (hu : IsUniformlyDiagonallySecure u) : IsDiagonallyPayoffSecure u :=
  hu.isStrongDiagonallyPayoffSecure.isDiagonallyPayoffSecure

/-- Lower semicontinuity in opponents' strategies implies uniform payoff security. -/
theorem isUniformlyPayoffSecure_of_lowerSemicontinuous_others [DecidableEq ι]
    [∀ i, TopologicalSpace (X i)] {u : ι → (∀ j, X j) → ℝ}
    (hlsc : ∀ (i : ι) (xᵢ : X i), LowerSemicontinuous (fun y ↦ u i (Function.update y i xᵢ))) :
    IsUniformlyPayoffSecure u := by
  intro i xᵢ ε hε; refine ⟨xᵢ, fun x hx ↦ ?_⟩
  have hlt : u i x - ε < u i (Function.update x i xᵢ) := by
    rw [← hx, Function.update_eq_self]; linarith
  exact ⟨_, (hlsc i xᵢ x) (u i x - ε) hlt, fun _ hy ↦ le_of_lt hy⟩

/-- Every game with continuous payoff functions is uniformly payoff secure. -/
theorem isUniformlyPayoffSecure_of_continuous [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} (hcont : ∀ i, Continuous (u i)) : IsUniformlyPayoffSecure u :=
  isUniformlyPayoffSecure_of_lowerSemicontinuous_others fun i xᵢ ↦
    ((hcont i).comp (continuous_update_const i xᵢ)).lowerSemicontinuous

/-- Every game with continuous payoff functions is payoff secure. -/
theorem isPayoffSecure_of_continuous [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} (hcont : ∀ i, Continuous (u i)) : IsPayoffSecure u :=
  (isUniformlyPayoffSecure_of_continuous hcont).isPayoffSecure

end SecurityConditions

section SemicontinuityAndBetterReply
variable {ι : Type*} {X : ι → Type*} {A : Type*}

/-- **Reciprocal upper semicontinuity** (Reny 1999): whenever $(x, v)$ lies in the closure of the
payoff graph and $v \ne (u_i(x))_i$, some player $i$ satisfies $v_i < u_i(x)$. -/
def IsReciprocallyUSC [∀ i, TopologicalSpace (X i)] (u : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ (x : ∀ j, X j) (v : ι → ℝ),
    (x, v) ∈ closure (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) →
      v ≠ (fun i ↦ u i x) → ∃ i, v i < u i x

/-- Definitional unfolding of `IsReciprocallyUSC`. -/
theorem isReciprocallyUSC_def [∀ i, TopologicalSpace (X i)] (u : ι → (∀ j, X j) → ℝ) :
    IsReciprocallyUSC u = (∀ (x : ∀ j, X j) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) →
        v ≠ (fun i ↦ u i x) → ∃ i, v i < u i x) := (rfl)

@[grind =]
theorem isReciprocallyUSC_iff [∀ i, TopologicalSpace (X i)] {u : ι → (∀ j, X j) → ℝ} :
    IsReciprocallyUSC u ↔ ∀ (x : ∀ j, X j) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) →
        v ≠ (fun i ↦ u i x) → ∃ i, v i < u i x := (Iff.rfl)

/-- **Diagonal reciprocal upper semicontinuity**: reciprocal u.s.c. along the diagonal graph. -/
def IsDiagonallyReciprocallyUSC [TopologicalSpace A] (u : ι → (ι → A) → ℝ) : Prop :=
  ∀ (x : A) (v : ι → ℝ),
    (x, v) ∈ closure (Set.range fun y : A ↦ (y, fun i ↦ u i (fun _ ↦ y))) →
      v ≠ (fun i ↦ u i (fun _ ↦ x)) → ∃ i, v i < u i (fun _ ↦ x)

/-- Definitional unfolding of `IsDiagonallyReciprocallyUSC`. -/
theorem isDiagonallyReciprocallyUSC_def [TopologicalSpace A] (u : ι → (ι → A) → ℝ) :
    IsDiagonallyReciprocallyUSC u = (∀ (x : A) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : A ↦ (y, fun i ↦ u i (fun _ ↦ y))) →
        v ≠ (fun i ↦ u i (fun _ ↦ x)) → ∃ i, v i < u i (fun _ ↦ x)) := (rfl)

@[grind =]
theorem isDiagonallyReciprocallyUSC_iff [TopologicalSpace A] {u : ι → (ι → A) → ℝ} :
    IsDiagonallyReciprocallyUSC u ↔ ∀ (x : A) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : A ↦ (y, fun i ↦ u i (fun _ ↦ y))) →
        v ≠ (fun i ↦ u i (fun _ ↦ x)) → ∃ i, v i < u i (fun _ ↦ x) := (Iff.rfl)

private lemma mem_closure_graph_of_mem_closure_diag [TopologicalSpace A] {u : ι → (ι → A) → ℝ}
    {x : A} {v : ι → ℝ}
    (hcl : (x, v) ∈ closure (Set.range fun y : A ↦ (y, fun i ↦ u i (fun _ ↦ y)))) :
    ((fun _ : ι ↦ x), v) ∈ closure (Set.range fun z : ι → A ↦ (z, fun i ↦ u i z)) := by
  have hφ : Continuous (fun p : A × (ι → ℝ) ↦ ((fun _ : ι ↦ p.1), p.2)) :=
    (continuous_pi fun _ ↦ continuous_fst).prodMk continuous_snd
  refine closure_mono ?_ (image_closure_subset_closure_image hφ ⟨(x, v), hcl, rfl⟩)
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨fun _ ↦ y, rfl⟩

/-- Reciprocal upper semicontinuity implies diagonal reciprocal upper semicontinuity. -/
theorem IsReciprocallyUSC.isDiagonallyReciprocallyUSC [TopologicalSpace A] {u : ι → (ι → A) → ℝ}
    (hu : IsReciprocallyUSC u) : IsDiagonallyReciprocallyUSC u :=
  fun _ _ hcl hne ↦ hu _ _ (mem_closure_graph_of_mem_closure_diag hcl) hne

/-- Upper semicontinuity of $y \mapsto \sum_i u_i(y)$ implies reciprocal upper semicontinuity. -/
theorem isReciprocallyUSC_of_upperSemicontinuous_sum [Fintype ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} (husc : UpperSemicontinuous fun y ↦ ∑ i, u i y) :
    IsReciprocallyUSC u := by
  intro x v hcl hne; by_contra h; push Not at h
  have hex : ∃ i, u i x < v i := by
    by_contra hall; push Not at hall; exact hne (funext fun i ↦ le_antisymm (hall i) (h i))
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum_lt : ∑ i, u i x < ∑ i, v i :=
    Finset.sum_lt_sum (fun i _ ↦ h i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  let c : ℝ := (∑ i, u i x + ∑ i, v i) / 2
  have hU₁ : {y : ∀ j, X j | ∑ i, u i y < c} ∈ 𝓝 x := husc x c (by dsimp only [c]; linarith)
  have hU₂ : {w : ι → ℝ | c < ∑ i, w i} ∈ 𝓝 v :=
    (isOpen_Ioi.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).mem_nhds
      (show c < ∑ i, v i by dsimp only [c]; linarith)
  have hprod : ({y : ∀ j, X j | ∑ i, u i y < c} ×ˢ {w : ι → ℝ | c < ∑ i, w i}) ∈ 𝓝 (x, v) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU₁ hU₂
  obtain ⟨_, ⟨hy₁, hy₂⟩, y, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hprod
  change ∑ i, u i y < c at hy₁; change c < ∑ i, u i y at hy₂
  exact not_lt_of_ge (le_of_lt hy₁) hy₂

/-- Continuity of $y \mapsto \sum_i u_i(y)$ implies reciprocal upper semicontinuity. -/
theorem isReciprocallyUSC_of_continuous_sum [Fintype ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} (hcont : Continuous fun y ↦ ∑ i, u i y) : IsReciprocallyUSC u :=
  isReciprocallyUSC_of_upperSemicontinuous_sum hcont.upperSemicontinuous

/-- Every constant-sum (in particular zero-sum) game is reciprocally upper semicontinuous. -/
theorem isReciprocallyUSC_of_const_sum [Fintype ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} {c : ℝ} (hsum : ∀ y, ∑ i, u i y = c) : IsReciprocallyUSC u :=
  isReciprocallyUSC_of_continuous_sum (by simp_rw [hsum]; exact continuous_const)

/-- Every game with continuous payoffs is reciprocally upper semicontinuous. -/
theorem isReciprocallyUSC_of_continuous [∀ i, TopologicalSpace (X i)] {u : ι → (∀ j, X j) → ℝ}
    (hcont : ∀ i, Continuous (u i)) : IsReciprocallyUSC u := by
  intro x v hcl hne
  have hclosed : IsClosed (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) := by
    have hgraph : (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) =
        {p : (∀ j, X j) × (ι → ℝ) | (fun i ↦ u i p.1) = p.2} := by
      ext ⟨y, w⟩; simp only [Set.mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hz, hw⟩ ↦ hz ▸ hw, fun h ↦ ⟨y, rfl, h⟩⟩
    rw [hgraph]; exact isClosed_eq (continuous_pi fun i ↦ (hcont i).comp continuous_fst)
      continuous_snd
  rw [hclosed.closure_eq] at hcl; obtain ⟨_, hy⟩ := hcl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy; exact (hne rfl).elim

/-- **Better-reply security** (Reny 1999): whenever $(x, v)$ lies in the closure of the payoff
graph and $x$ is not a Nash equilibrium, some player $i$ can locally secure strictly above $v_i$. -/
def IsBetterReplySecure [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    (u : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ (x : ∀ j, X j) (v : ι → ℝ),
    (x, v) ∈ closure (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) →
      ¬ IsNashEquilibrium u x →
        ∃ (i : ι) (xBar : X i) (α : ℝ) (V : Set (∀ j, X j)),
          v i < α ∧ V ∈ 𝓝 x ∧ ∀ y ∈ V, α ≤ u i (Function.update y i xBar)

/-- Definitional unfolding of `IsBetterReplySecure`. -/
theorem isBetterReplySecure_def [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    (u : ι → (∀ j, X j) → ℝ) :
    IsBetterReplySecure u = (∀ (x : ∀ j, X j) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) →
        ¬ IsNashEquilibrium u x →
          ∃ (i : ι) (xBar : X i) (α : ℝ) (V : Set (∀ j, X j)),
            v i < α ∧ V ∈ 𝓝 x ∧ ∀ y ∈ V, α ≤ u i (Function.update y i xBar)) := (rfl)

@[grind =]
theorem isBetterReplySecure_iff [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} :
    IsBetterReplySecure u ↔ ∀ (x : ∀ j, X j) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : ∀ j, X j ↦ (y, fun i ↦ u i y)) →
        ¬ IsNashEquilibrium u x →
          ∃ (i : ι) (xBar : X i) (α : ℝ) (V : Set (∀ j, X j)),
            v i < α ∧ V ∈ 𝓝 x ∧ ∀ y ∈ V, α ≤ u i (Function.update y i xBar) := (Iff.rfl)

/-- **Diagonal better-reply security** (Reny 1999): better-reply security along the diagonal. -/
def IsDiagonallyBetterReplySecure [DecidableEq ι] [TopologicalSpace A]
    (u : ι → (ι → A) → ℝ) : Prop :=
  ∀ (x : A) (v : ι → ℝ),
    (x, v) ∈ closure (Set.range fun y : A ↦ (y, fun i ↦ u i (fun _ ↦ y))) →
      ¬ IsNashEquilibrium u (fun _ ↦ x) →
        ∃ (i : ι) (xBar : A) (α : ℝ) (V : Set A),
          v i < α ∧ V ∈ 𝓝 x ∧ ∀ y ∈ V, α ≤ u i (Function.update (fun _ ↦ y) i xBar)

/-- Definitional unfolding of `IsDiagonallyBetterReplySecure`. -/
theorem isDiagonallyBetterReplySecure_def [DecidableEq ι] [TopologicalSpace A]
    (u : ι → (ι → A) → ℝ) :
    IsDiagonallyBetterReplySecure u = (∀ (x : A) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : A ↦ (y, fun i ↦ u i (fun _ ↦ y))) →
        ¬ IsNashEquilibrium u (fun _ ↦ x) →
          ∃ (i : ι) (xBar : A) (α : ℝ) (V : Set A),
            v i < α ∧ V ∈ 𝓝 x ∧ ∀ y ∈ V, α ≤ u i (Function.update (fun _ ↦ y) i xBar)) := (rfl)

@[grind =]
theorem isDiagonallyBetterReplySecure_iff [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} :
    IsDiagonallyBetterReplySecure u ↔ ∀ (x : A) (v : ι → ℝ),
      (x, v) ∈ closure (Set.range fun y : A ↦ (y, fun i ↦ u i (fun _ ↦ y))) →
        ¬ IsNashEquilibrium u (fun _ ↦ x) →
          ∃ (i : ι) (xBar : A) (α : ℝ) (V : Set A),
            v i < α ∧ V ∈ 𝓝 x ∧ ∀ y ∈ V, α ≤ u i (Function.update (fun _ ↦ y) i xBar) := (Iff.rfl)

/-- Better-reply security implies diagonal better-reply security on a common action space. -/
theorem IsBetterReplySecure.isDiagonallyBetterReplySecure [DecidableEq ι] [TopologicalSpace A]
    {u : ι → (ι → A) → ℝ} (hu : IsBetterReplySecure u) : IsDiagonallyBetterReplySecure u := by
  intro x v hcl hne
  obtain ⟨i, xBar, α, U, hα, hU, hsec⟩ :=
    hu (fun _ ↦ x) v (mem_closure_graph_of_mem_closure_diag hcl) hne
  have hdiag : Continuous (fun y : A ↦ (fun _ : ι ↦ y)) := continuous_pi fun _ ↦ continuous_id
  exact ⟨i, xBar, α, _, hα, hdiag.continuousAt.preimage_mem_nhds hU, fun _ hy ↦ hsec _ hy⟩

/-- **Reny's better-reply security criterion**: reciprocal u.s.c. and payoff security imply
better-reply security. -/
theorem isBetterReplySecure_of_isReciprocallyUSC_of_isPayoffSecure [DecidableEq ι]
    [∀ i, TopologicalSpace (X i)] {u : ι → (∀ j, X j) → ℝ}
    (husc : IsReciprocallyUSC u) (hsec : IsPayoffSecure u) : IsBetterReplySecure u := by
  intro x v hcl hne; by_cases hv : v = fun i ↦ u i x
  · rw [isNashEquilibrium_iff] at hne; push Not at hne; obtain ⟨i, x', hlt⟩ := hne
    let ε : ℝ := (u i (Function.update x i x') - u i x) / 2
    obtain ⟨xBar, U, hU, hUsec⟩ := hsec i (Function.update x i x') ε (by dsimp only [ε]; linarith)
    refine ⟨i, xBar, u i (Function.update x i x') - ε,
      (fun y ↦ Function.update y i x') ⁻¹' U, by rw [hv]; dsimp only [ε]; linarith,
      (continuous_update_const i x').continuousAt.preimage_mem_nhds hU, fun y hy ↦ ?_⟩
    simpa only [Function.update_idem] using hUsec _ hy
  · obtain ⟨i, hi⟩ := husc x v hcl hv; let ε : ℝ := (u i x - v i) / 2
    obtain ⟨xBar, V, hV, hVsec⟩ := hsec i x ε (by dsimp only [ε]; linarith)
    exact ⟨i, xBar, u i x - ε, V, by dsimp only [ε]; linarith, hV, hVsec⟩

/-- **Diagonal better-reply security criterion**: diagonal reciprocal u.s.c. and strong diagonal
payoff security imply diagonal better-reply security. -/
theorem isDiagonallyBetterReplySecure_of_strongDiagonallyPayoffSecure [DecidableEq ι]
    [TopologicalSpace A] {u : ι → (ι → A) → ℝ}
    (husc : IsDiagonallyReciprocallyUSC u) (hsec : IsStrongDiagonallyPayoffSecure u) :
    IsDiagonallyBetterReplySecure u := by
  intro x v hcl hne; by_cases hv : v = fun i ↦ u i (fun _ ↦ x)
  · rw [isNashEquilibrium_iff] at hne; push Not at hne; obtain ⟨i, x', hlt⟩ := hne
    let ε : ℝ := (u i (Function.update (fun _ ↦ x) i x') - u i (fun _ ↦ x)) / 2
    obtain ⟨xBar, V, hV, hVsec⟩ := hsec i x x' ε (by dsimp only [ε]; linarith)
    exact ⟨i, xBar, u i (Function.update (fun _ ↦ x) i x') - ε, V,
      by rw [hv]; dsimp only [ε]; linarith, hV, hVsec⟩
  · obtain ⟨i, hi⟩ := husc x v hcl hv; let ε : ℝ := (u i (fun _ ↦ x) - v i) / 2
    obtain ⟨xBar, V, hV, hVsec⟩ := hsec.isDiagonallyPayoffSecure i x ε (by dsimp only [ε]; linarith)
    exact ⟨i, xBar, u i (fun _ ↦ x) - ε, V, by dsimp only [ε]; linarith, hV, hVsec⟩

/-- Diagonal reciprocal u.s.c. and uniform diagonal security imply diagonal better-reply
security. -/
theorem isDiagonallyBetterReplySecure_of_isUniformlyDiagonallySecure [DecidableEq ι]
    [TopologicalSpace A] {u : ι → (ι → A) → ℝ}
    (husc : IsDiagonallyReciprocallyUSC u) (hsec : IsUniformlyDiagonallySecure u) :
    IsDiagonallyBetterReplySecure u :=
  isDiagonallyBetterReplySecure_of_strongDiagonallyPayoffSecure husc
    hsec.isStrongDiagonallyPayoffSecure

/-- Every game with continuous payoff functions is better-reply secure. -/
theorem isBetterReplySecure_of_continuous [DecidableEq ι] [∀ i, TopologicalSpace (X i)]
    {u : ι → (∀ j, X j) → ℝ} (hcont : ∀ i, Continuous (u i)) : IsBetterReplySecure u :=
  isBetterReplySecure_of_isReciprocallyUSC_of_isPayoffSecure
    (isReciprocallyUSC_of_continuous hcont) (isPayoffSecure_of_continuous hcont)

end SemicontinuityAndBetterReply

section RenyExistence

/-- **Reny's mixed-strategy equilibrium existence theorem**: every bounded measurable game on
nonempty compact Hausdorff Borel strategy spaces whose mixed extension is better-reply secure in
the weak topology admits a mixed-strategy Nash equilibrium. -/
theorem exists_isNashEquilibrium_mixedExtension_of_isBetterReplySecure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] [∀ i, T2Space (S i)]
    [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ i, Measurable (u i)) (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M)
    (hbrs : IsBetterReplySecure (mixedExtension u)) :
    ∃ μ : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μ := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  let Grid := {F : ∀ i, Finset (ProbabilityMeasure (S i)) // ∀ i, (F i).Nonempty}
  have hsubEq : ∀ F : Grid, ∃ μ : ∀ i, ProbabilityMeasure (S i), ∀ i, ∀ ν ∈ F.1 i,
      mixedExtension u i (Function.update μ i ν) ≤ mixedExtension u i μ := by
    intro F
    have : ∀ i, Nonempty {ν : ProbabilityMeasure (S i) // ν ∈ F.1 i} :=
      fun i ↦ ⟨⟨(F.2 i).choose, (F.2 i).choose_spec⟩⟩
    let uF : ι → (∀ j, {ν : ProbabilityMeasure (S j) // ν ∈ F.1 j}) → ℝ :=
      fun i a ↦ mixedExtension u i (fun j ↦ (a j).1)
    obtain ⟨σ, hσ⟩ := exists_isMixedNashEquilibrium uF
    let μ : ∀ j, ProbabilityMeasure (S j) := fun j ↦ probConvexComb (σ j) Subtype.val
    refine ⟨μ, fun i ν hν ↦ ?_⟩
    have hupd : Function.update μ i ν =
        fun j ↦ probConvexComb (Function.update σ i (.single ⟨ν, hν⟩) j) Subtype.val := by
      funext j; by_cases hji : j = i
      · subst hji; simp [μ]
      · simp [μ, hji]
    rw [hupd, mixedExtension_probConvexComb (hmeas i) (hM i),
      mixedExtension_probConvexComb (hmeas i) (hM i)]
    exact isMixedNashEquilibrium_iff_pure.mp hσ i ⟨ν, hν⟩
  choose μOf hμOf using hsubEq
  let R : Set ((∀ j, ProbabilityMeasure (S j)) × (ι → ℝ)) :=
    Set.range fun μ ↦ (μ, fun i ↦ mixedExtension u i μ)
  let K : Set ((∀ j, ProbabilityMeasure (S j)) × (ι → ℝ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M)
  have hRK : R ⊆ K := fun _ ⟨μ, hp⟩ ↦
    hp ▸ ⟨trivial, fun i _ ↦ abs_le.mp (abs_mixedExtension_le (hM i) μ)⟩
  have hG_comp : IsCompact (closure R) :=
    (isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset
      isClosed_closure (closure_minimal hRK
        (isClosed_univ.prod (isClosed_set_pi fun _ _ ↦ isClosed_Icc)))
  let A : Grid → Set ((∀ j, ProbabilityMeasure (S j)) × (ι → ℝ)) :=
    fun F ↦ {p | ∃ F' : Grid, (∀ i, F.1 i ⊆ F'.1 i) ∧
      p = (μOf F', fun i ↦ mixedExtension u i (μOf F'))}
  let C : Grid → Set ((∀ j, ProbabilityMeasure (S j)) × (ι → ℝ)) := fun F ↦ closure (A F)
  have hF0_ne : Nonempty Grid :=
    ⟨⟨fun i ↦ {diracProba (Classical.arbitrary (S i))}, fun _ ↦ Finset.singleton_nonempty _⟩⟩
  have hdir : Directed (· ⊇ ·) C := fun F₁ F₂ ↦
    ⟨⟨fun i ↦ F₁.1 i ∪ F₂.1 i, fun i ↦ (F₁.2 i).mono Finset.subset_union_left⟩,
      closure_mono fun _ ⟨F', hF', hp⟩ ↦ ⟨F', fun i ↦ Finset.subset_union_left.trans (hF' i), hp⟩,
      closure_mono fun _ ⟨F', hF', hp⟩ ↦ ⟨F', fun i ↦ Finset.subset_union_right.trans (hF' i), hp⟩⟩
  have hAR : ∀ F : Grid, A F ⊆ R := by rintro F _ ⟨F', -, rfl⟩; exact ⟨μOf F', rfl⟩
  have hC_ne : ∀ F : Grid, (C F).Nonempty :=
    fun F ↦ ⟨_, subset_closure ⟨F, fun _ ↦ Finset.Subset.refl _, rfl⟩⟩
  have hC_comp : ∀ F : Grid, IsCompact (C F) :=
    fun F ↦ hG_comp.of_isClosed_subset isClosed_closure (closure_mono (hAR F))
  obtain ⟨⟨μStar, vStar⟩, hmem⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hC_ne hC_comp
      (fun _ ↦ isClosed_closure)
  refine ⟨μStar, ?_⟩; by_contra hnot
  have hG_mem : (μStar, vStar) ∈ closure R :=
    let ⟨F₀⟩ := hF0_ne; closure_mono (hAR F₀) (Set.mem_iInter.mp hmem F₀)
  obtain ⟨i, νBar, α, V, hα, hV, hsec⟩ := hbrs μStar vStar hG_mem hnot
  let baseF : ∀ j, Finset (ProbabilityMeasure (S j)) :=
    fun j ↦ {diracProba (Classical.arbitrary (S j))}
  let Fν : Grid := ⟨Function.update baseF i {νBar}, fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, baseF]⟩
  have hW : (V ×ˢ {w : ι → ℝ | w i < α}) ∈ 𝓝 (μStar, vStar) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hV ((isOpen_Iio.preimage (continuous_apply i)).mem_nhds hα)
  obtain ⟨_, ⟨hV', hlt'⟩, F', hle', rfl⟩ :=
    mem_closure_iff_nhds.mp (Set.mem_iInter.mp hmem Fν) _ hW
  exact not_lt_of_ge ((hsec (μOf F') hV').trans (hμOf F' i νBar (hle' i (by simp [Fν])))) hlt'

/-- **Reny's equilibrium theorem under payoff security and reciprocal upper semicontinuity**. -/
theorem exists_isNashEquilibrium_mixedExtension_of_isReciprocallyUSC_of_isPayoffSecure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] [∀ i, T2Space (S i)]
    [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ i, Measurable (u i)) (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M)
    (husc : IsReciprocallyUSC (mixedExtension u)) (hsec : IsPayoffSecure (mixedExtension u)) :
    ∃ μ : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μ :=
  exists_isNashEquilibrium_mixedExtension_of_isBetterReplySecure hmeas hbdd
    (isBetterReplySecure_of_isReciprocallyUSC_of_isPayoffSecure husc hsec)

/-- **Glicksberg's mixed-strategy equilibrium theorem** on compact second-countable spaces. -/
theorem exists_isNashEquilibrium_mixedExtension_of_continuous
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] [∀ i, T2Space (S i)]
    [∀ i, Nonempty (S i)] [∀ i, SecondCountableTopology (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    {u : ι → (∀ j, S j) → ℝ} (hcont : ∀ i, Continuous (u i)) :
    ∃ μ : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μ := by
  have hex : ∀ i, ∃ M : ℝ, ∀ x, |u i x| ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont i).continuousOn
    exact ⟨M, fun x ↦ by simpa only [Real.norm_eq_abs] using hM x trivial⟩
  choose f hf using hex
  have hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M :=
    ⟨∑ j, max (f j) 0, fun i x ↦ (hf i x).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (f j) 0) (Finset.mem_univ i)))⟩
  exact exists_isNashEquilibrium_mixedExtension_of_isBetterReplySecure
    (fun i ↦ (hcont i).measurable) hbdd
    (isBetterReplySecure_of_continuous fun i ↦ continuous_mixedExtension (hcont i))

end RenyExistence

section Witnesses

private lemma tendsto_inv_add_Icc (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (⟨(1 : ℝ) / ((n : ℝ) + k), by positivity, by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]⟩ :
      Set.Icc (0 : ℝ) 1)) atTop (𝓝 ⟨0, le_rfl, zero_le_one⟩) := by
  rw [tendsto_subtype_rng]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Continuous two-player bilinear zero-sum game on $[0, 1]$ with $u_0(x) = x_0 x_1$ and
$u_1(x) = -x_0 x_1$. -/
def bilinearZeroSumPayoff (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  if i = 0 then (x 0 : ℝ) * (x 1 : ℝ) else -((x 0 : ℝ) * (x 1 : ℝ))

/-- Definitional unfolding of `bilinearZeroSumPayoff`. -/
theorem bilinearZeroSumPayoff_def (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    bilinearZeroSumPayoff i x =
      if i = 0 then (x 0 : ℝ) * (x 1 : ℝ) else -((x 0 : ℝ) * (x 1 : ℝ)) := (rfl)

/-- Continuity of `bilinearZeroSumPayoff` on $[0, 1]^2$. -/
theorem continuous_bilinearZeroSumPayoff (i : Fin 2) : Continuous (bilinearZeroSumPayoff i) := by
  have hmul : Continuous (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x 0 : ℝ) * (x 1 : ℝ)) :=
    (continuous_subtype_val.comp (continuous_apply 0)).mul
      (continuous_subtype_val.comp (continuous_apply 1))
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · convert hmul using 1; ext x; simp [bilinearZeroSumPayoff_def]
  · convert hmul.neg using 1; ext x; simp [bilinearZeroSumPayoff_def]

/-- `bilinearZeroSumPayoff` is uniformly payoff secure on $[0, 1]^2$. -/
theorem isUniformlyPayoffSecure_bilinearZeroSumPayoff :
    IsUniformlyPayoffSecure bilinearZeroSumPayoff :=
  isUniformlyPayoffSecure_of_continuous continuous_bilinearZeroSumPayoff

/-- `bilinearZeroSumPayoff` is better-reply secure on $[0, 1]^2$. -/
theorem isBetterReplySecure_bilinearZeroSumPayoff : IsBetterReplySecure bilinearZeroSumPayoff :=
  isBetterReplySecure_of_continuous continuous_bilinearZeroSumPayoff

/-- Non-vacuity witness for Glicksberg's and Reny's mixed equilibrium theorems on $[0, 1]$. -/
theorem exists_isNashEquilibrium_mixedExtension_bilinearZeroSumPayoff :
    ∃ μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      IsNashEquilibrium (mixedExtension bilinearZeroSumPayoff) μ :=
  exists_isNashEquilibrium_mixedExtension_of_continuous continuous_bilinearZeroSumPayoff

/-- Matching Pennies admits a mixed-strategy Nash equilibrium in `ProbabilityMeasure (Fin 2)`. -/
theorem exists_isNashEquilibrium_mixedExtension_matchingPennies :
    ∃ μ : Fin 2 → ProbabilityMeasure (Fin 2),
      IsNashEquilibrium (mixedExtension matchingPenniesPayoff) μ :=
  exists_isNashEquilibrium_mixedExtension_of_continuous fun _ ↦ continuous_of_discreteTopology

/-- Discontinuous two-player game on $[0, 1]$ separating payoff security from uniform payoff
security. -/
noncomputable def nonUniformPayoffSecurePayoff (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  let _ := Classical.propDecidable
  if i = 0 then
    if (x 0 : ℝ) = 0 then if (x 1 : ℝ) = 0 ∨ (1 / 2 : ℝ) ≤ (x 1 : ℝ) then 1 else 0
    else if (x 1 : ℝ) = (1 + (x 0 : ℝ)) / 2 then 0 else 1
  else 0

/-- Definitional unfolding of `nonUniformPayoffSecurePayoff`. -/
theorem nonUniformPayoffSecurePayoff_def (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    nonUniformPayoffSecurePayoff i x =
      let _ := Classical.propDecidable
      if i = 0 then
        if (x 0 : ℝ) = 0 then if (x 1 : ℝ) = 0 ∨ (1 / 2 : ℝ) ≤ (x 1 : ℝ) then 1 else 0
        else if (x 1 : ℝ) = (1 + (x 0 : ℝ)) / 2 then 0 else 1
      else 0 := (rfl)

/-- `nonUniformPayoffSecurePayoff` is payoff secure on $[0, 1]^2$. -/
theorem isPayoffSecure_nonUniformPayoffSecurePayoff :
    IsPayoffSecure nonUniformPayoffSecurePayoff := by
  classical
  intro i x ε hε; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · have hle1 : nonUniformPayoffSecurePayoff 0 x ≤ 1 := by
      simp only [nonUniformPayoffSecurePayoff_def, ite_true]; split_ifs <;> norm_num
    by_cases hx1 : (x 1 : ℝ) = 1
    · let xBar : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
      have hV : {y : Fin 2 → Set.Icc (0 : ℝ) 1 | (y 1 : ℝ) ≠ 3 / 4} ∈ 𝓝 x :=
        (isOpen_ne.preimage (continuous_subtype_val.comp (continuous_apply 1))).mem_nhds
          (by change (x 1 : ℝ) ≠ 3 / 4; linarith)
      refine ⟨xBar, _, hV, fun y hy ↦ ?_⟩
      have hxBar0 : (xBar : ℝ) ≠ 0 := by norm_num [xBar]
      have hyBar : (y 1 : ℝ) ≠ (1 + (xBar : ℝ)) / 2 := by
        change (y 1 : ℝ) ≠ 3 / 4 at hy; norm_num [xBar]; exact hy
      have hy1 : nonUniformPayoffSecurePayoff 0 (Function.update y 0 xBar) = 1 := by
        simp [nonUniformPayoffSecurePayoff_def, hxBar0, hyBar]
      rw [hy1]; linarith
    · let xBar : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
      have hV : {y : Fin 2 → Set.Icc (0 : ℝ) 1 | (y 1 : ℝ) ≠ 1} ∈ 𝓝 x :=
        (isOpen_ne.preimage (continuous_subtype_val.comp (continuous_apply 1))).mem_nhds hx1
      refine ⟨xBar, _, hV, fun y hy ↦ ?_⟩
      have hxBar0 : (xBar : ℝ) ≠ 0 := by norm_num [xBar]
      have hy_ne : (y 1 : ℝ) ≠ 1 := hy
      have hyBar : (y 1 : ℝ) ≠ (1 + (xBar : ℝ)) / 2 := by
        intro hEq; exact hy_ne (hEq.trans (by norm_num [xBar]))
      have hy1 : nonUniformPayoffSecurePayoff 0 (Function.update y 0 xBar) = 1 := by
        simp [nonUniformPayoffSecurePayoff_def, hxBar0, hyBar]
      rw [hy1]; linarith
  · refine ⟨x 1, Set.univ, Filter.univ_mem, fun y _ ↦ ?_⟩
    simp only [nonUniformPayoffSecurePayoff_def, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    linarith

/-- Sharpness witness: `nonUniformPayoffSecurePayoff` is not uniformly payoff secure. -/
theorem not_isUniformlyPayoffSecure_nonUniformPayoffSecurePayoff :
    ¬ IsUniformlyPayoffSecure nonUniformPayoffSecurePayoff := by
  classical
  intro hu; let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨xBar, hxBar⟩ := hu 0 z0 (1 / 2) (by norm_num)
  by_cases h0 : (xBar : ℝ) = 0
  · let x : Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ ↦ z0
    obtain ⟨V, hV, hsec⟩ := hxBar x rfl
    let seq : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1 := fun n j ↦
      if j = 0 then z0 else ⟨(1 : ℝ) / ((n : ℝ) + 3), by positivity, by
        rw [div_le_one (by positivity)]; linarith⟩
    have htend : Tendsto seq atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]; intro j
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · simp [seq, x]
      · simpa [seq, x, z0] using tendsto_inv_add_Icc 3 (by norm_num)
    obtain ⟨N, hN⟩ := (htend.eventually hV).exists
    have hbound := hsec (seq N) hN
    have hx_val : nonUniformPayoffSecurePayoff 0 x = 1 := by
      simp [nonUniformPayoffSecurePayoff_def, x, z0]
    have hy_val : nonUniformPayoffSecurePayoff 0 (Function.update (seq N) 0 xBar) = 0 := by
      simp only [nonUniformPayoffSecurePayoff_def, ite_true, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), h0]
      split_ifs with h1
      · exfalso
        have hpos : (0 : ℝ) < (1 : ℝ) / ((N : ℝ) + 3) := by positivity
        have hlt : (1 : ℝ) / ((N : ℝ) + 3) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        rcases h1 with h1 | h1 <;> simp only [seq, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h1
        · exact ne_of_gt hpos h1
        · linarith
      · rfl
    rw [hx_val, hy_val] at hbound; linarith
  · let b : Set.Icc (0 : ℝ) 1 := ⟨(1 + (xBar : ℝ)) / 2, by linarith [xBar.2.1],
      by linarith [xBar.2.2]⟩
    let x : Fin 2 → Set.Icc (0 : ℝ) 1 := fun j ↦ if j = 0 then z0 else b
    obtain ⟨V, hV, hsec⟩ := hxBar x (by simp [x])
    have hbound := hsec x (mem_of_mem_nhds hV)
    have hx_val : nonUniformPayoffSecurePayoff 0 x = 1 := by
      simp only [nonUniformPayoffSecurePayoff_def, ite_true, x, show (1 : Fin 2) ≠ 0 by decide,
        ite_false, z0]
      split_ifs with h1
      · rfl
      · exfalso; exact h1 (Or.inr (by dsimp only [b]; linarith [xBar.2.1]))
    have hupd_val : nonUniformPayoffSecurePayoff 0 (Function.update x 0 xBar) = 0 := by
      simp [nonUniformPayoffSecurePayoff_def, h0, x, b]
    rw [hx_val, hupd_val] at hbound; linarith

/-- Discontinuous zero-sum step game on $[0, 1]$ with $u_0(x) = \mathbf{1}_{x_1 = 0}$ and
$u_1 = -u_0$, separating reciprocal upper semicontinuity from payoff security. -/
noncomputable def stepZeroSumPayoff (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  let _ := Classical.propDecidable
  if i = 0 then if (x 1 : ℝ) = 0 then 1 else 0 else -(if (x 1 : ℝ) = 0 then 1 else 0)

/-- Definitional unfolding of `stepZeroSumPayoff`. -/
theorem stepZeroSumPayoff_def (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    stepZeroSumPayoff i x =
      let _ := Classical.propDecidable
      if i = 0 then if (x 1 : ℝ) = 0 then 1 else 0 else -(if (x 1 : ℝ) = 0 then 1 else 0) :=
  (rfl)

/-- `stepZeroSumPayoff` is zero-sum and therefore reciprocally upper semicontinuous. -/
theorem isReciprocallyUSC_stepZeroSumPayoff : IsReciprocallyUSC stepZeroSumPayoff :=
  isReciprocallyUSC_of_const_sum (c := 0) fun _ ↦ by
    classical
    simp [Fin.sum_univ_two, stepZeroSumPayoff_def]

/-- `stepZeroSumPayoff` fails diagonal payoff security at $x = 0$. -/
theorem not_isDiagonallyPayoffSecure_stepZeroSumPayoff :
    ¬ IsDiagonallyPayoffSecure stepZeroSumPayoff := by
  classical
  intro hsec; let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨xBar, V, hV, hbound⟩ := hsec 0 z0 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := ((tendsto_inv_add_Icc 2 (by norm_num)).eventually hV).exists
  let y : Set.Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / ((N : ℝ) + 2), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  have h0 := hbound y hN
  have h1 : stepZeroSumPayoff 0 (fun _ ↦ z0) = 1 := by simp [stepZeroSumPayoff_def, z0]
  have h2 : stepZeroSumPayoff 0 (Function.update (fun _ ↦ y) 0 xBar) = 0 := by
    simp only [stepZeroSumPayoff_def, ite_true, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    split_ifs with hy0
    · exfalso; exact ne_of_gt (by positivity : (0 : ℝ) < (1 : ℝ) / ((N : ℝ) + 2)) hy0
    · rfl
  rw [h1, h2] at h0; linarith

/-- `stepZeroSumPayoff` fails payoff security (separating reciprocal u.s.c. from security). -/
theorem not_isPayoffSecure_stepZeroSumPayoff : ¬ IsPayoffSecure stepZeroSumPayoff :=
  fun h ↦ not_isDiagonallyPayoffSecure_stepZeroSumPayoff h.isDiagonallyPayoffSecure

end Witnesses

end GameTheory
