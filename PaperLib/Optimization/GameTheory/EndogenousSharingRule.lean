module

public import PaperLib.Optimization.GameTheory.DiscontinuousGame
public import Mathlib.Analysis.Convex.Hull

import PaperLib.Optimization.GameTheory.Kakutani
import PaperLib.Optimization.GameTheory.SemicontinuousPayoff
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Endogenous Sharing Rules and Mixed-Strategy Equilibrium Existence

This module formalizes Simon and Zame's (1990) endogenous sharing rule framework for strategic-form
games with discontinuous payoffs on compact metric spaces under standard Lean axioms:

- **Bounded compact convex correspondences and sharing rules**
  (`GameTheory.IsBoundedCompactConvexCorrespondence`, `GameTheory.IsSharingRule`,
  `GameTheory.IsMixedSharingRuleSolution`): upper hemicontinuous payoff correspondences $Q(x)$
  with nonempty compact convex uniformly bounded values, Borel measurable selections
  $r(x) \in Q(x)$, and mixed-strategy Nash equilibria of `mixedExtension r`.
- **Payoff correspondence** (`GameTheory.payoffCorrespondence`): the pointwise convex hull of
  cluster values of a bounded payoff profile $u$, shown to satisfy
  `IsBoundedCompactConvexCorrespondence` on first-countable spaces
  (`GameTheory.isBoundedCompactConvexCorrespondence_payoffCorrespondence`) and to collapse to the
  singleton $\{u(x)\}$ at every joint continuity point
  (`GameTheory.payoffCorrespondence_eq_singleton_of_continuousAt`,
  `GameTheory.IsSharingRule.apply_eq_of_continuousAt`).
- **Simon–Zame existence theorem** (`GameTheory.exists_isMixedSharingRuleSolution`): every bounded
  compact convex correspondence $Q$ on a finite product of nonempty compact metrizable Borel
  spaces admits a Borel measurable sharing rule $r$ and a mixed-strategy Nash equilibrium $\mu$ of
  `mixedExtension r`.
- **Corollary for discontinuous compact metric games**
  (`GameTheory.exists_isMixedSharingRuleSolution_payoffCorrespondence`): every uniformly bounded
  game $u$ on nonempty compact metrizable Borel spaces admits a Borel measurable sharing rule $r$ of
  `payoffCorrespondence u` agreeing with $u$ at all continuity points and a mixed-strategy Nash
  equilibrium $\mu$ of `mixedExtension r`.

## Main declarations

- `GameTheory.IsBoundedCompactConvexCorrespondence`, `GameTheory.IsSharingRule`,
  `GameTheory.IsMixedSharingRuleSolution`: payoff correspondences and sharing rules.
- `GameTheory.payoffCorrespondence`, `GameTheory.IsSharingRule.apply_eq_of_continuousAt`:
  payoff correspondence construction, regularity, and continuity-point agreement.
- `GameTheory.exists_isMixedSharingRuleSolution`,
  `GameTheory.exists_isMixedSharingRuleSolution_payoffCorrespondence`: Simon–Zame existence.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace GameTheory

section Definitions

/-- A payoff correspondence $Q : X \to \mathcal{P}(\mathbb{R}^\iota)$ is bounded, compact,
convex, and upper hemicontinuous with bound $M$ if $Q$ is upper hemicontinuous and every fiber
$Q(x)$ is nonempty, compact, convex, and contained in $[-M, M]^\iota$. -/
def IsBoundedCompactConvexCorrespondence {ι X : Type*} [TopologicalSpace X]
    (Q : X → Set (ι → ℝ)) (M : ℝ) : Prop :=
  UpperHemicontinuous Q ∧ (∀ x, (Q x).Nonempty) ∧ (∀ x, IsCompact (Q x)) ∧
    (∀ x, Convex ℝ (Q x)) ∧ (∀ x, ∀ v ∈ Q x, ∀ i, |v i| ≤ M)

/-- Definitional unfolding of `IsBoundedCompactConvexCorrespondence`. -/
theorem isBoundedCompactConvexCorrespondence_def {ι X : Type*} [TopologicalSpace X]
    (Q : X → Set (ι → ℝ)) (M : ℝ) :
    IsBoundedCompactConvexCorrespondence Q M =
      (UpperHemicontinuous Q ∧ (∀ x, (Q x).Nonempty) ∧ (∀ x, IsCompact (Q x)) ∧
        (∀ x, Convex ℝ (Q x)) ∧ (∀ x, ∀ v ∈ Q x, ∀ i, |v i| ≤ M)) := (rfl)

/-- Logical equivalence for `IsBoundedCompactConvexCorrespondence`. -/
@[grind =]
theorem isBoundedCompactConvexCorrespondence_iff {ι X : Type*} [TopologicalSpace X]
    {Q : X → Set (ι → ℝ)} {M : ℝ} :
    IsBoundedCompactConvexCorrespondence Q M ↔
      UpperHemicontinuous Q ∧ (∀ x, (Q x).Nonempty) ∧ (∀ x, IsCompact (Q x)) ∧
        (∀ x, Convex ℝ (Q x)) ∧ (∀ x, ∀ v ∈ Q x, ∀ i, |v i| ≤ M) := (Iff.rfl)

theorem IsBoundedCompactConvexCorrespondence.upperHemicontinuous {ι X : Type*}
    [TopologicalSpace X] {Q : X → Set (ι → ℝ)} {M : ℝ}
    (h : IsBoundedCompactConvexCorrespondence Q M) : UpperHemicontinuous Q := h.1

theorem IsBoundedCompactConvexCorrespondence.nonempty {ι X : Type*}
    [TopologicalSpace X] {Q : X → Set (ι → ℝ)} {M : ℝ}
    (h : IsBoundedCompactConvexCorrespondence Q M) (x : X) : (Q x).Nonempty := h.2.1 x

theorem IsBoundedCompactConvexCorrespondence.isCompact {ι X : Type*}
    [TopologicalSpace X] {Q : X → Set (ι → ℝ)} {M : ℝ}
    (h : IsBoundedCompactConvexCorrespondence Q M) (x : X) : IsCompact (Q x) := h.2.2.1 x

theorem IsBoundedCompactConvexCorrespondence.convex {ι X : Type*}
    [TopologicalSpace X] {Q : X → Set (ι → ℝ)} {M : ℝ}
    (h : IsBoundedCompactConvexCorrespondence Q M) (x : X) : Convex ℝ (Q x) := h.2.2.2.1 x

theorem IsBoundedCompactConvexCorrespondence.bound {ι X : Type*}
    [TopologicalSpace X] {Q : X → Set (ι → ℝ)} {M : ℝ}
    (h : IsBoundedCompactConvexCorrespondence Q M) (x : X) {v : ι → ℝ} (hv : v ∈ Q x) (i : ι) :
    |v i| ≤ M := h.2.2.2.2 x v hv i

/-- A sharing rule for $Q : X \to \mathcal{P}(\mathbb{R}^\iota)$ is a profile of measurable
functions $r_i : X \to \mathbb{R}$ ($i \in \iota$) selecting $(r_i(x))_{i \in \iota} \in Q(x)$ at
every point $x \in X$. -/
def IsSharingRule {ι X : Type*} [MeasurableSpace X] (Q : X → Set (ι → ℝ)) (r : ι → X → ℝ) : Prop :=
  (∀ i, Measurable (r i)) ∧ ∀ x, (fun i ↦ r i x) ∈ Q x

/-- Definitional unfolding of `IsSharingRule`. -/
theorem isSharingRule_def {ι X : Type*} [MeasurableSpace X] (Q : X → Set (ι → ℝ))
    (r : ι → X → ℝ) :
    IsSharingRule Q r = ((∀ i, Measurable (r i)) ∧ ∀ x, (fun i ↦ r i x) ∈ Q x) := (rfl)

/-- Logical equivalence for `IsSharingRule`. -/
@[grind =]
theorem isSharingRule_iff {ι X : Type*} [MeasurableSpace X] {Q : X → Set (ι → ℝ)}
    {r : ι → X → ℝ} :
    IsSharingRule Q r ↔ (∀ i, Measurable (r i)) ∧ ∀ x, (fun i ↦ r i x) ∈ Q x := (Iff.rfl)

theorem IsSharingRule.measurable {ι X : Type*} [MeasurableSpace X] {Q : X → Set (ι → ℝ)}
    {r : ι → X → ℝ} (h : IsSharingRule Q r) (i : ι) : Measurable (r i) := h.1 i

theorem IsSharingRule.mem {ι X : Type*} [MeasurableSpace X] {Q : X → Set (ι → ℝ)}
    {r : ι → X → ℝ} (h : IsSharingRule Q r) (x : X) : (fun i ↦ r i x) ∈ Q x := h.2 x

/-- A pair $(r, \mu)$ is a mixed sharing-rule solution for $Q$ if $r$ is a measurable sharing rule
of $Q$ and $\mu$ is a mixed-strategy Nash equilibrium of `mixedExtension r`. -/
def IsMixedSharingRuleSolution {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] (Q : (∀ j, S j) → Set (ι → ℝ))
    (r : ι → (∀ j, S j) → ℝ) (μ : ∀ j, ProbabilityMeasure (S j)) : Prop :=
  let _ : DecidableEq ι := Classical.decEq ι
  IsSharingRule Q r ∧
    @IsNashEquilibrium ι (fun j ↦ ProbabilityMeasure (S j)) ℝ _ _ (mixedExtension r) μ

/-- Definitional unfolding of `IsMixedSharingRuleSolution`. -/
theorem isMixedSharingRuleSolution_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] (Q : (∀ j, S j) → Set (ι → ℝ))
    (r : ι → (∀ j, S j) → ℝ) (μ : ∀ j, ProbabilityMeasure (S j)) :
    IsMixedSharingRuleSolution Q r μ =
      (IsSharingRule Q r ∧
        @IsNashEquilibrium ι (fun j ↦ ProbabilityMeasure (S j)) ℝ _ _ (mixedExtension r) μ) := by
  dsimp only [IsMixedSharingRuleSolution]
  congr 1
  exact congrArg
    (fun inst : DecidableEq ι ↦
      @IsNashEquilibrium ι (fun j ↦ ProbabilityMeasure (S j)) ℝ inst _ (mixedExtension r) μ)
    (Subsingleton.elim _ _)

/-- Logical equivalence for `IsMixedSharingRuleSolution`. -/
@[simp, grind =]
theorem isMixedSharingRuleSolution_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] {Q : (∀ j, S j) → Set (ι → ℝ)}
    {r : ι → (∀ j, S j) → ℝ} {μ : ∀ j, ProbabilityMeasure (S j)} :
    IsMixedSharingRuleSolution Q r μ ↔
      IsSharingRule Q r ∧
        @IsNashEquilibrium ι (fun j ↦ ProbabilityMeasure (S j)) ℝ _ _ (mixedExtension r) μ := by
  rw [isMixedSharingRuleSolution_def]

theorem IsMixedSharingRuleSolution.isSharingRule {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] {Q : (∀ j, S j) → Set (ι → ℝ)}
    {r : ι → (∀ j, S j) → ℝ} {μ : ∀ j, ProbabilityMeasure (S j)}
    (h : IsMixedSharingRuleSolution Q r μ) : IsSharingRule Q r := h.1

theorem IsMixedSharingRuleSolution.isNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {Q : (∀ j, S j) → Set (ι → ℝ)}
    {r : ι → (∀ j, S j) → ℝ} {μ : ∀ j, ProbabilityMeasure (S j)}
    (h : IsMixedSharingRuleSolution Q r μ) :
    @IsNashEquilibrium ι (fun j ↦ ProbabilityMeasure (S j)) ℝ _ _ (mixedExtension r) μ :=
  (isMixedSharingRuleSolution_iff.mp h).2

/-- The payoff correspondence associated with a payoff profile $u : \iota \to X \to \mathbb{R}$
maps $x \in X$ to the convex hull of all cluster points of $y \mapsto (u_i(y))_{i \in \iota}$ as
$y \to x$. -/
noncomputable def payoffCorrespondence {ι X : Type*} [TopologicalSpace X]
    (u : ι → X → ℝ) (x : X) : Set (ι → ℝ) :=
  convexHull ℝ {v : ι → ℝ | MapClusterPt v (𝓝 x) (fun y i ↦ u i y)}

/-- Definitional unfolding of `payoffCorrespondence`. -/
theorem payoffCorrespondence_def {ι X : Type*} [TopologicalSpace X]
    (u : ι → X → ℝ) (x : X) :
    payoffCorrespondence u x =
      convexHull ℝ {v : ι → ℝ | MapClusterPt v (𝓝 x) (fun y i ↦ u i y)} := (rfl)

/-- Membership characterization for `payoffCorrespondence`. -/
@[grind =]
theorem mem_payoffCorrespondence_iff {ι X : Type*} [TopologicalSpace X]
    {u : ι → X → ℝ} {x : X} {v : ι → ℝ} :
    v ∈ payoffCorrespondence u x ↔
      v ∈ convexHull ℝ {w : ι → ℝ | MapClusterPt w (𝓝 x) (fun y i ↦ u i y)} := (Iff.rfl)

end Definitions

section PayoffCorrespondenceProperties

private noncomputable def stdSimplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

private lemma isCompact_stdSimplexSet (α : Type*) [Fintype α] : IsCompact (stdSimplexSet α) := by
  classical
  have heq : stdSimplexSet α =
      (Set.pi Set.univ fun _ : α ↦ Set.Ici (0 : ℝ)) ∩ {w : α → ℝ | ∑ a, w a = 1} := by
    ext w; simp [stdSimplexSet, Pi.le_def]
  have hcl : IsClosed (stdSimplexSet α) := by
    rw [heq]
    refine (isClosed_set_pi fun _ _ ↦ isClosed_Ici).inter (isClosed_eq ?_ continuous_const)
    have hsum_cont : ∀ s : Finset α, Continuous (fun w : α → ℝ ↦ ∑ a ∈ s, w a) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_apply a).add ih
    exact hsum_cont Finset.univ
  have hsub : stdSimplexSet α ⊆ Set.pi Set.univ (fun _ : α ↦ Set.Icc (0 : ℝ) 1) := fun w hw a _ ↦
    ⟨hw.1 a, hw.2 ▸ Finset.single_le_sum (fun b _ ↦ hw.1 b) (Finset.mem_univ a)⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl hsub

private lemma continuous_sum_smul_pi {ι : Type*} {d : ℕ} :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → (ι → ℝ)) ↦ ∑ k : Fin d, p.1 k • p.2 k) := by
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun p : (Fin d → ℝ) × (Fin d → (ι → ℝ)) ↦ ∑ k ∈ s, p.1 k • p.2 k) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_apply a).comp continuous_fst).smul
        ((continuous_apply a).comp continuous_snd)).add ih
  exact hsum Finset.univ

private lemma exists_fin_convexComb_of_mem_convexHull {ι : Type*} [Fintype ι]
    {s : Set (ι → ℝ)} {w : ι → ℝ} (hw : w ∈ convexHull ℝ s) :
    ∃ (c : Fin (Fintype.card ι + 1) → ℝ) (v : Fin (Fintype.card ι + 1) → (ι → ℝ)),
      (∀ k, 0 ≤ c k) ∧ (∑ k, c k = 1) ∧ (∀ k, v k ∈ s) ∧ (∑ k, c k • v k = w) := by
  classical
  obtain ⟨κ, _, z, α, hz_sub, haff, hα_pos, hα_sum, hαz⟩ := eq_pos_convex_span_of_mem_convexHull hw
  have hcard : Fintype.card κ ≤ Fintype.card ι + 1 := by
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (ι → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi] at h2
    linarith
  let e : κ ↪ Fin (Fintype.card ι + 1) :=
    (Fintype.equivFin κ).toEmbedding.trans (Fin.castLEEmb hcard)
  have he_inj : Function.Injective e := e.injective
  have hs_ne : s.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hw
  let v₀ : ι → ℝ := hs_ne.choose
  have hv₀ : v₀ ∈ s := hs_ne.choose_spec
  let c : Fin (Fintype.card ι + 1) → ℝ := fun k ↦
    if hk : k ∈ Set.range e then α (Classical.choose hk) else 0
  let v : Fin (Fintype.card ι + 1) → (ι → ℝ) := fun k ↦
    if hk : k ∈ Set.range e then z (Classical.choose hk) else v₀
  have hc_eval : ∀ j : κ, c (e j) = α j := fun j ↦ by
    have hk : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [c]; split_ifs
    exact congrArg α (he_inj (Classical.choose_spec hk))
  have hv_eval : ∀ j : κ, v (e j) = z j := fun j ↦ by
    have hk : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [v]; split_ifs
    exact congrArg z (he_inj (Classical.choose_spec hk))
  have hc_zero : ∀ k, k ∉ Finset.univ.image e → c k = 0 := fun k hk_not ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk_not; simp [c, hk_not]
  refine ⟨c, v, fun k ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
  · dsimp only [c]; split_ifs
    · exact (hα_pos _).le
    · exact le_rfl
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
      Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
    · simp_rw [hc_eval]; exact hα_sum
    · intro k _ hk_not; exact hc_zero k hk_not
  · dsimp only [v]; split_ifs
    · exact hz_sub (Set.mem_range_self _)
    · exact hv₀
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
      Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
    · simp_rw [hc_eval, hv_eval]; exact hαz
    · intro k _ hk_not; simp [hc_zero k hk_not]

private lemma isCompact_convexHull_pi {ι : Type*} [Finite ι] {s : Set (ι → ℝ)}
    (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Fintype.card ι + 1
  let P := stdSimplexSet (Fin d) × (Fin d → s)
  have : CompactSpace (stdSimplexSet (Fin d)) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplexSet (Fin d))
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let φ : P → (ι → ℝ) := fun p ↦ ∑ k : Fin d, p.1.1 k • (p.2 k).1
  have hφ_cont : Continuous φ :=
    continuous_sum_smul_pi.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_pi fun k ↦
        continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)))
  have hrange : Set.range φ = convexHull ℝ s := by
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨⟨⟨c, hc⟩, v⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun k _ ↦ hc.1 k) hc.2
        (fun k _ ↦ subset_convexHull ℝ s (v k).2)
    · obtain ⟨c, v, hc0, hc1, hvs, hsum⟩ := exists_fin_convexComb_of_mem_convexHull hw
      exact ⟨⟨⟨c, hc0, hc1⟩, fun k ↦ ⟨v k, hvs k⟩⟩, hsum⟩
  rw [← hrange]
  exact isCompact_range hφ_cont

private lemma mapClusterPt_apply_self {ι X : Type*} [TopologicalSpace X]
    (u : ι → X → ℝ) (x : X) :
    MapClusterPt (fun i ↦ u i x) (𝓝 x) (fun y i ↦ u i y) := by
  rw [MapClusterPt, ClusterPt, Filter.inf_neBot_iff]
  intro U hU V hV
  rw [Filter.mem_map] at hV
  exact ⟨fun i ↦ u i x, mem_of_mem_nhds hU, (mem_of_mem_nhds hV : x ∈ (fun y i ↦ u i y) ⁻¹' V)⟩

/-- The actual payoff vector $(u_i(x))_{i \in \iota}$ always belongs to
`payoffCorrespondence u x`. -/
theorem apply_mem_payoffCorrespondence {ι X : Type*} [TopologicalSpace X]
    (u : ι → X → ℝ) (x : X) : (fun i ↦ u i x) ∈ payoffCorrespondence u x :=
  subset_convexHull ℝ _ (mapClusterPt_apply_self u x)

/-- `payoffCorrespondence u x` is nonempty at every $x \in X$. -/
theorem payoffCorrespondence_nonempty {ι X : Type*} [TopologicalSpace X]
    (u : ι → X → ℝ) (x : X) : (payoffCorrespondence u x).Nonempty :=
  ⟨fun i ↦ u i x, apply_mem_payoffCorrespondence u x⟩

/-- `payoffCorrespondence u x` is convex at every $x \in X$. -/
theorem payoffCorrespondence_convex {ι X : Type*} [TopologicalSpace X]
    (u : ι → X → ℝ) (x : X) : Convex ℝ (payoffCorrespondence u x) :=
  convex_convexHull ℝ _

private lemma clusterPt_bound {ι X : Type*} [TopologicalSpace X] {u : ι → X → ℝ} {M : ℝ}
    (hbdd : ∀ i x, |u i x| ≤ M) (x : X) {v : ι → ℝ}
    (hv : MapClusterPt v (𝓝 x) (fun y i ↦ u i y)) :
    v ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M) := by
  let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M)
  have hB_closed : IsClosed B := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hrange : Set.range (fun y i ↦ u i y) ⊆ B := fun _ ⟨y, hy⟩ i _ ↦ hy ▸ abs_le.mp (hbdd i y)
  have hcl : v ∈ closure (Set.range (fun y i ↦ u i y)) :=
    hv.mem_closure_of_mem (Set.range (fun y i ↦ u i y)) Filter.range_mem_map
  exact hB_closed.closure_subset_iff.mpr hrange hcl

/-- Every element of `payoffCorrespondence u x` inherits the uniform payoff bound $M$. -/
theorem abs_le_of_mem_payoffCorrespondence {ι X : Type*} [TopologicalSpace X]
    {u : ι → X → ℝ} {M : ℝ} (hbdd : ∀ i x, |u i x| ≤ M) {x : X} {v : ι → ℝ}
    (hv : v ∈ payoffCorrespondence u x) (i : ι) : |v i| ≤ M := by
  let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M)
  have hsub : payoffCorrespondence u x ⊆ B :=
    convexHull_min (fun _ hw ↦ clusterPt_bound hbdd x hw) (convex_pi fun _ _ ↦ convex_Icc (-M) M)
  exact abs_le.mpr (hsub hv i (Set.mem_univ i))

/-- `payoffCorrespondence u x` is compact for any uniformly bounded game $u$ with finite $\iota$. -/
theorem isCompact_payoffCorrespondence {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {u : ι → X → ℝ} {M : ℝ} (hbdd : ∀ i x, |u i x| ≤ M) (x : X) :
    IsCompact (payoffCorrespondence u x) := by
  let K := {v : ι → ℝ | MapClusterPt v (𝓝 x) (fun y i ↦ u i y)}
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_setOfPred_clusterPt
      (fun _ hv ↦ clusterPt_bound hbdd x hv)
  exact isCompact_convexHull_pi hK_comp

private lemma mapClusterPt_of_tendsto {ι X : Type*} [TopologicalSpace X]
    {f : X → (ι → ℝ)} {x : X} {s : ℕ → X} {w : ℕ → (ι → ℝ)} {v : ι → ℝ}
    (hs : Tendsto s atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 v))
    (hmem : ∀ n, MapClusterPt (w n) (𝓝 (s n)) f) :
    MapClusterPt v (𝓝 x) f := by
  rw [MapClusterPt, ClusterPt, Filter.inf_neBot_iff]
  intro U hU V' hV'
  rw [Filter.mem_map] at hV'
  obtain ⟨O, hOV, hOopen, hxO⟩ := mem_nhds_iff.mp hV'
  obtain ⟨W, hWU, hWopen, hvW⟩ := mem_nhds_iff.mp hU
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hs.eventually (hOopen.mem_nhds hxO))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hw.eventually (hWopen.mem_nhds hvW))
  let N := max N₁ N₂
  obtain ⟨z, hzW, hzV'⟩ := Filter.inf_neBot_iff.mp (hmem N)
    (hWopen.mem_nhds (hN₂ N (le_max_right N₁ N₂)))
    (Filter.mem_map.mpr (Filter.mem_of_superset (hOopen.mem_nhds (hN₁ N (le_max_left N₁ N₂))) hOV))
  exact ⟨z, hWU hzW, hzV'⟩

/-- On a first-countable space $X$, `payoffCorrespondence u` is upper hemicontinuous for any
uniformly bounded game $u$ with finite player set $\iota$. -/
theorem upperHemicontinuous_payoffCorrespondence {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [FirstCountableTopology X] {u : ι → X → ℝ} {M : ℝ}
    (hbdd : ∀ i x, |u i x| ≤ M) :
    UpperHemicontinuous (payoffCorrespondence u) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine UpperHemicontinuous.of_forall_isOpen fun x U hU hsub ↦ ?_
  by_contra hnot
  have hx_cl : x ∈ closure {y : X | ¬ (payoffCorrespondence u y ⊆ U)} := by
    rw [mem_closure_iff_nhds]
    intro V hV
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    exact hnot (Filter.mem_of_superset hV fun y hy ↦ by_contra fun hy_not ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hy, hy_not⟩)
  obtain ⟨s, hs_mem, hs_tend⟩ := mem_closure_iff_seq_limit.mp hx_cl
  have hz_ex : ∀ n : ℕ, ∃ z : ι → ℝ, z ∈ payoffCorrespondence u (s n) ∧ z ∉ U := fun n ↦ by
    have h := hs_mem n; rwa [Set.mem_ofPred_eq, Set.not_subset] at h
  choose z hz_mem hz_notU using hz_ex
  choose c v hc0 hc1 hv_cl hsum using fun n : ℕ ↦
    exists_fin_convexComb_of_mem_convexHull (hz_mem n)
  let d := Fintype.card ι + 1
  let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M)
  have hprod_comp : IsCompact (stdSimplexSet (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d ↦ B)) :=
    (isCompact_stdSimplexSet (Fin d)).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨⟨cStar, vStar⟩, hp_mem, φ, hφ_mono, hp_tend⟩ := hprod_comp.tendsto_subseq fun n : ℕ ↦
    (⟨⟨hc0 n, hc1 n⟩, fun k _ ↦ clusterPt_bound hbdd (s n) (hv_cl n k)⟩ :
      (c n, v n) ∈ stdSimplexSet (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d ↦ B))
  have hc_tend : Tendsto (fun n ↦ c (φ n)) atTop (𝓝 cStar) :=
    continuous_fst.continuousAt.tendsto.comp hp_tend
  have hv_tend : Tendsto (fun n ↦ v (φ n)) atTop (𝓝 vStar) :=
    continuous_snd.continuousAt.tendsto.comp hp_tend
  have hvStar_cl : ∀ k : Fin d, MapClusterPt (vStar k) (𝓝 x) (fun y i ↦ u i y) := fun k ↦
    mapClusterPt_of_tendsto (hs_tend.comp hφ_mono.tendsto_atTop)
      ((continuous_apply k).continuousAt.tendsto.comp hv_tend) (fun n ↦ hv_cl (φ n) k)
  let zStar : ι → ℝ := ∑ k : Fin d, cStar k • vStar k
  have hzStar_mem : zStar ∈ payoffCorrespondence u x :=
    (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hp_mem.1.1 k) hp_mem.1.2
      (fun k _ ↦ subset_convexHull ℝ _ (hvStar_cl k))
  have hz_tend : Tendsto (fun n ↦ z (φ n)) atTop (𝓝 zStar) := by
    have hsum_tend : ∀ t : Finset (Fin d),
        Tendsto (fun n ↦ ∑ k ∈ t, c (φ n) k • v (φ n) k) atTop
          (𝓝 (∑ k ∈ t, cStar k • vStar k)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_apply a).continuousAt.tendsto.comp hc_tend).smul
          ((continuous_apply a).continuousAt.tendsto.comp hv_tend)).add ih
    convert hsum_tend Finset.univ using 1
    exact funext fun n ↦ (hsum (φ n)).symm
  obtain ⟨N, hN⟩ := (hz_tend.eventually (hU.mem_nhds (hsub hzStar_mem))).exists
  exact hz_notU (φ N) hN

/-- For a uniformly bounded game $u$ on a first-countable space with finite $\iota$,
`payoffCorrespondence u` is a bounded compact convex correspondence. -/
theorem isBoundedCompactConvexCorrespondence_payoffCorrespondence {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [FirstCountableTopology X] {u : ι → X → ℝ} {M : ℝ}
    (hbdd : ∀ i x, |u i x| ≤ M) :
    IsBoundedCompactConvexCorrespondence (payoffCorrespondence u) M :=
  ⟨upperHemicontinuous_payoffCorrespondence hbdd, payoffCorrespondence_nonempty u,
    isCompact_payoffCorrespondence hbdd, payoffCorrespondence_convex u,
    fun _ _ hv i ↦ abs_le_of_mem_payoffCorrespondence hbdd hv i⟩

/-- At any profile $x$ where every payoff function $u_i$ is continuous, `payoffCorrespondence u x`
collapses to the singleton $\{(u_i(x))_{i \in \iota}\}$. -/
theorem payoffCorrespondence_eq_singleton_of_continuousAt {ι X : Type*} [TopologicalSpace X]
    {u : ι → X → ℝ} {x : X} (hcont : ∀ i, ContinuousAt (u i) x) :
    payoffCorrespondence u x = {fun i ↦ u i x} := by
  have hf_cont : ContinuousAt (fun y i ↦ u i y) x := continuousAt_pi.mpr hcont
  have hset : {v : ι → ℝ | MapClusterPt v (𝓝 x) (fun y i ↦ u i y)} = {fun i ↦ u i x} := by
    ext v
    refine ⟨fun hv ↦ ?_, ?_⟩
    · rw [Set.mem_singleton_iff]
      by_contra hne
      obtain ⟨U, V, hU, hV, hvU, hfxV, hdisj⟩ := t2_separation hne
      obtain ⟨w, hwU, hwV⟩ := Filter.inf_neBot_iff.mp hv (hU.mem_nhds hvU)
        (hf_cont.eventually (hV.mem_nhds hfxV))
      exact Set.disjoint_left.mp hdisj hwU hwV
    · rintro rfl; exact mapClusterPt_apply_self u x
  rw [payoffCorrespondence_def, hset, convexHull_singleton]

/-- Every sharing rule of `payoffCorrespondence u` agrees with $u$ at all joint continuity
points. -/
theorem IsSharingRule.apply_eq_of_continuousAt {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {u : ι → X → ℝ} {r : ι → X → ℝ}
    (hr : IsSharingRule (payoffCorrespondence u) r) {x : X}
    (hcont : ∀ i, ContinuousAt (u i) x) (i : ι) :
    r i x = u i x := by
  have hmem := hr.mem x
  rw [payoffCorrespondence_eq_singleton_of_continuousAt hcont, Set.mem_singleton_iff] at hmem
  exact congrFun hmem i

end PayoffCorrespondenceProperties

section MeasurableSelectionAndFibInf

private noncomputable def fibInf {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (Q : (∀ j, S j) → Set (ι → ℝ)) (i : ι) (x_i : S i) (x_neg : opponentSpace S i) : ℝ :=
  sInf ((fun w : ι → ℝ ↦ w i) '' Q (combineStrategy i x_i x_neg))

private lemma fibInf_le_of_mem {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {Q : (∀ j, S j) → Set (ι → ℝ)} {M : ℝ}
    (hQ : IsBoundedCompactConvexCorrespondence Q M) (i : ι) (x_i : S i)
    (x_neg : opponentSpace S i) {w : ι → ℝ} (hw : w ∈ Q (combineStrategy i x_i x_neg)) :
    fibInf Q i x_i x_neg ≤ w i :=
  csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact neg_le_of_abs_le (hQ.bound _ hv i)⟩ ⟨w, hw, rfl⟩

private lemma abs_fibInf_le {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {Q : (∀ j, S j) → Set (ι → ℝ)} {M : ℝ}
    (hQ : IsBoundedCompactConvexCorrespondence Q M) (i : ι) (x_i : S i)
    (x_neg : opponentSpace S i) :
    |fibInf Q i x_i x_neg| ≤ M := by
  obtain ⟨w₀, hw₀⟩ := hQ.nonempty (combineStrategy i x_i x_neg)
  refine abs_le.mpr ⟨le_csInf ((hQ.nonempty _).image _) ?_,
    (fibInf_le_of_mem hQ i x_i x_neg hw₀).trans (le_of_abs_le (hQ.bound _ hw₀ i))⟩
  rintro _ ⟨v, hv, rfl⟩
  exact neg_le_of_abs_le (hQ.bound _ hv i)

private lemma lowerSemicontinuous_fibInf {ι : Type*} [DecidableEq ι]
    {S : ι → Type*} [∀ j, TopologicalSpace (S j)]
    {Q : (∀ j, S j) → Set (ι → ℝ)} {M : ℝ}
    (hQ : IsBoundedCompactConvexCorrespondence Q M) (i : ι) (x_i : S i) :
    LowerSemicontinuous (fibInf Q i x_i) := by
  intro x_neg c hc
  have hΓ_uhc : UpperHemicontinuous (fun z : opponentSpace S i ↦ Q (combineStrategy i x_i z)) :=
    hQ.upperHemicontinuous.comp (continuous_combineStrategy_right i x_i)
  let U : Set (ι → ℝ) := {w : ι → ℝ | c < w i}
  refine (hΓ_uhc.forall_isOpen x_neg U (isOpen_Ioi.preimage (continuous_apply i))
    (fun _ hw ↦ lt_of_lt_of_le hc (fibInf_le_of_mem hQ i x_i x_neg hw))).mono fun z hz ↦ ?_
  obtain ⟨w₀, hw₀, hmin⟩ := (hQ.isCompact (combineStrategy i x_i z)).exists_isMinOn
    (hQ.nonempty (combineStrategy i x_i z)) (continuous_apply i).continuousOn
  have heq : fibInf Q i x_i z = w₀ i := le_antisymm (fibInf_le_of_mem hQ i x_i z hw₀)
    (le_csInf ((hQ.nonempty _).image _) (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv))
  rw [heq]; exact hz hw₀

private lemma isClosed_graph_of_upperHemicontinuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {Q : X → Set Y}
    (hQ_uhc : UpperHemicontinuous Q) (hQ_comp : ∀ x, IsCompact (Q x)) :
    IsClosed {p : X × Y | p.2 ∈ Q p.1} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hy
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hy
  choose Uz Vz hUz_open hVz_open hzUz hyVz hUV_disj using fun z (hz : z ∈ Q x) ↦
    t2_separation (fun hzy : z = y ↦ hy (hzy ▸ hz))
  let Uz' : Y → Set Y := fun z ↦ if hz : z ∈ Q x then Uz z hz else ∅
  let Vz' : Y → Set Y := fun z ↦ if hz : z ∈ Q x then Vz z hz else Set.univ
  have hUz'_open : ∀ z ∈ Q x, IsOpen (Uz' z) := fun z hz ↦ by
    dsimp only [Uz']; split_ifs; exact hUz_open z hz
  have hzUz' : ∀ z ∈ Q x, z ∈ Uz' z := fun z hz ↦ by
    dsimp only [Uz']; split_ifs; exact hzUz z hz
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := (hQ_comp x).elim_finite_subcover_image
    hUz'_open (fun z hz ↦ Set.mem_biUnion hz (hzUz' z hz))
  let U : Set Y := ⋃ z ∈ b, Uz' z
  let V : Set Y := ⋂ z ∈ b, Vz' z
  have hU_open : IsOpen U := isOpen_biUnion fun z hz ↦ hUz'_open z (hb_sub hz)
  have hV_open : IsOpen V := hb_fin.isOpen_biInter fun z hz ↦ by
    have hzq : z ∈ Q x := hb_sub hz
    dsimp only [Vz']; split_ifs; exact hVz_open z hzq
  have hyV : y ∈ V := Set.mem_iInter₂.mpr fun z hz ↦ by
    have hzq : z ∈ Q x := hb_sub hz
    dsimp only [Vz']; split_ifs; exact hyVz z hzq
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset
    (Filter.prod_mem_prod (hQ_uhc.forall_isOpen x U hU_open hb_cov) (hV_open.mem_nhds hyV)) ?_
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩ hy'Q
  obtain ⟨z, hzb, hy'Uz'⟩ := Set.mem_iUnion₂.mp (hx' hy'Q)
  have hzq : z ∈ Q x := hb_sub hzb
  have hy'Uz : y' ∈ Uz z hzq := by dsimp only [Uz'] at hy'Uz'; split_ifs at hy'Uz'; exact hy'Uz'
  have hy'Vz' := Set.mem_iInter₂.mp hy' z hzb
  have hy'Vz : y' ∈ Vz z hzq := by dsimp only [Vz'] at hy'Vz'; split_ifs at hy'Vz'; exact hy'Vz'
  exact Set.disjoint_left.mp (hUV_disj z hzq) hy'Uz hy'Vz

private lemma exists_measurable_selector_of_upperHemicontinuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Q : X → Set Y} (hQ_uhc : UpperHemicontinuous Q)
    (hQ_ne : ∀ x, (Q x).Nonempty) (hQ_closed : ∀ x, IsClosed (Q x)) :
    ∃ s : X → Y, Measurable s ∧ ∀ x, s x ∈ Q x := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  refine TauCeti.exists_measurable_forall_mem hQ_closed hQ_ne fun U hU ↦ ?_
  obtain ⟨C, hC_closed, -, hCU, -⟩ := hU.exists_iUnion_isClosed
  have heq : {x : X | (Q x ∩ U).Nonempty} = ⋃ n : ℕ, {x : X | Q x ⊆ (C n)ᶜ}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, ← hCU, Set.inter_iUnion, Set.nonempty_iUnion, Set.mem_iUnion,
      Set.mem_compl_iff, Set.subset_compl_iff_disjoint_right,
      Set.not_disjoint_iff_nonempty_inter]
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hopen_n : IsOpen {x : X | Q x ⊆ (C n)ᶜ} := isOpen_iff_mem_nhds.mpr fun x hx ↦
    hQ_uhc.forall_isOpen x _ (hC_closed n).isOpen_compl hx
  exact hopen_n.isClosed_compl.measurableSet

private lemma exists_measurable_argmin_coord {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {Q : X → Set (ι → ℝ)} {M : ℝ}
    (hQ : IsBoundedCompactConvexCorrespondence Q M) (i : ι) :
    ∃ s : X → (ι → ℝ), Measurable s ∧ (∀ x, s x ∈ Q x) ∧ (∀ x, ∀ w ∈ Q x, s x i ≤ w i) := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let m : X → ℝ := fun x ↦ sInf ((fun w : ι → ℝ ↦ w i) '' Q x)
  have hm_lsc : LowerSemicontinuous m := by
    intro x c hc
    have hbdd : BddBelow ((fun w : ι → ℝ ↦ w i) '' Q x) :=
      ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact neg_le_of_abs_le (hQ.bound x hv i)⟩
    refine (hQ.upperHemicontinuous.forall_isOpen x {w : ι → ℝ | c < w i}
      (isOpen_Ioi.preimage (continuous_apply i))
      (fun _ hw ↦ lt_of_lt_of_le hc (csInf_le hbdd ⟨_, hw, rfl⟩))).mono fun z hz ↦ ?_
    obtain ⟨w₀, hw₀, hmin⟩ := (hQ.isCompact z).exists_isMinOn
      (hQ.nonempty z) (continuous_apply i).continuousOn
    have heq : m z = w₀ i := le_antisymm
      (csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact neg_le_of_abs_le (hQ.bound z hv i)⟩
        ⟨w₀, hw₀, rfl⟩)
      (le_csInf ((hQ.nonempty z).image _) (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv))
    rw [heq]; exact hz hw₀
  have hm_meas : Measurable m := hm_lsc.measurable
  let P : X → Set (ι → ℝ) := fun x ↦ Q x ∩ {w : ι → ℝ | w i ≤ m x}
  have hP_closed : ∀ x, IsClosed (P x) := fun x ↦
    (hQ.isCompact x).isClosed.inter (isClosed_le (continuous_apply i) continuous_const)
  have hP_ne : ∀ x, (P x).Nonempty := fun x ↦ by
    obtain ⟨w₀, hw₀, hmin⟩ := (hQ.isCompact x).exists_isMinOn
      (hQ.nonempty x) (continuous_apply i).continuousOn
    exact ⟨w₀, hw₀, le_csInf ((hQ.nonempty x).image _) (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv)⟩
  let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M)
  have hQ_sub_B : ∀ x, Q x ⊆ B := fun x _ hw j _ ↦ abs_le.mp (hQ.bound x hw j)
  have hG_closed : IsClosed {p : X × (ι → ℝ) | p.2 ∈ Q p.1} :=
    isClosed_graph_of_upperHemicontinuous hQ.upperHemicontinuous hQ.isCompact
  have hproj_closed : ∀ {K : Set (ι → ℝ)}, IsCompact K →
      IsClosed {x : X | (Q x ∩ K).Nonempty} := by
    intro K hK
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcl : IsClosed {p : X × K | (p.2 : ι → ℝ) ∈ Q p.1} :=
      hG_closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ hcl using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
      Subtype.exists, exists_prop, Set.Nonempty, Set.mem_inter_iff]
    exact ⟨fun ⟨w, hwK, hwQ⟩ ↦ ⟨w, hwQ, hwK⟩, fun ⟨w, hwQ, hwK⟩ ↦ ⟨w, hwK, hwQ⟩⟩
  have hP_meas : ∀ U : Set (ι → ℝ), IsOpen U → MeasurableSet {x : X | (P x ∩ U).Nonempty} := by
    intro U hU
    let _ : PseudoMetricSpace (ι → ℝ) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ι → ℝ)
    obtain ⟨C, hC_closed, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    let K : ℕ → Set (ι → ℝ) := fun n ↦ C n ∩ B
    have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left (hC_closed n)
    have heq_union : {x : X | (P x ∩ U).Nonempty} = ⋃ n : ℕ, {x : X | (P x ∩ K n).Nonempty} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.Nonempty, Set.mem_inter_iff, P, K]
      refine ⟨?_, fun ⟨n, w, ⟨hwQ, hwm⟩, hwC, _⟩ ↦
        ⟨w, ⟨hwQ, hwm⟩, hCU ▸ Set.mem_iUnion.mpr ⟨n, hwC⟩⟩⟩
      rintro ⟨w, ⟨hwQ, hwm⟩, hwU⟩
      rw [← hCU] at hwU; obtain ⟨n, hwC⟩ := Set.mem_iUnion.mp hwU
      exact ⟨n, w, ⟨hwQ, hwm⟩, hwC, hQ_sub_B x hwQ⟩
    rw [heq_union]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have hchar : {x : X | (P x ∩ K n).Nonempty} =
        ⋂ k : ℕ, ⋃ q : ℚ,
          {x : X | m x < (q : ℝ)} ∩ {x : X | (q : ℝ) < m x + 1 / ((k : ℝ) + 1)} ∩
            {x : X | (Q x ∩ (K n ∩ {w : ι → ℝ | w i ≤ (q : ℝ)})).Nonempty} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨?_, fun hall ↦ ?_⟩
      · rintro ⟨w, ⟨hwQ, hwm⟩, hwK⟩ k
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (lt_add_of_pos_right (m x) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
        exact ⟨q, ⟨hq1, hq2⟩, w, hwQ, hwK, hwm.trans hq1.le⟩
      · have hex : ∀ k : ℕ, ∃ w : ι → ℝ, w ∈ Q x ∩ K n ∧ w i ≤ m x + 1 / ((k : ℝ) + 1) := by
          intro k
          obtain ⟨q, ⟨-, hq2⟩, w, hwQ, hwK, hwq⟩ := hall k
          exact ⟨w, ⟨hwQ, hwK⟩, hwq.trans hq2.le⟩
        choose seq hseq_mem hseq_le using hex
        have hcomp_inter : IsCompact (Q x ∩ K n) := (hK_comp n).inter_left (hQ.isCompact x).isClosed
        obtain ⟨wStar, hwStar, φ, hφ_mono, hw_tend⟩ := hcomp_inter.tendsto_subseq hseq_mem
        refine ⟨wStar, ⟨hwStar.1, ?_⟩, hwStar.2⟩
        have h_ev : Tendsto (fun k : ℕ ↦ m x + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (m x)) := by
          simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
        exact le_of_tendsto_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hw_tend)
          h_ev (Eventually.of_forall fun k ↦ hseq_le (φ k))
    rw [hchar]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_
    have hcomp_q : IsCompact (K n ∩ {w : ι → ℝ | w i ≤ (q : ℝ)}) :=
      (hK_comp n).inter_right (isClosed_le (continuous_apply i) continuous_const)
    exact ((hm_meas measurableSet_Iio).inter
      ((hm_meas.add measurable_const) measurableSet_Ioi)).inter
      (hproj_closed hcomp_q).measurableSet
  obtain ⟨s, hs_meas, hs_mem⟩ := TauCeti.exists_measurable_forall_mem hP_closed hP_ne hP_meas
  refine ⟨s, hs_meas, fun x ↦ (hs_mem x).1, fun x w hw ↦ ?_⟩
  exact (hs_mem x).2.trans (csInf_le
    ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact neg_le_of_abs_le (hQ.bound x hv i)⟩ ⟨w, hw, rfl⟩)

end MeasurableSelectionAndFibInf

section FiniteGridApproximation

private lemma integrable_dirac_of_measurable {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (x : α) : Integrable f (Measure.dirac x) :=
  ⟨hf.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]; exact eNorm_lt_top⟩

private structure FinGrid (ι : Type*) (S : ι → Type*) where
  F : ∀ i, Finset (S i)
  hne : ∀ i, (F i).Nonempty

private lemma exists_finGrid_measure_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, TopologicalSpace (S j)] [∀ j, SecondCountableTopology (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {Q : (∀ j, S j) → Set (ι → ℝ)} {M : ℝ}
    (hQ : IsBoundedCompactConvexCorrespondence Q M) (g : FinGrid ι S) :
    ∃ (μ : ∀ j, ProbabilityMeasure (S j))
      (γ : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ))),
      (γ : Measure ((∀ j, S j) × (ι → ℝ))) {p | p.2 ∈ Q p.1} = 1 ∧
      (γ : Measure ((∀ j, S j) × (ι → ℝ))).fst =
        (ProbabilityMeasure.pi μ : Measure (∀ j, S j)) ∧
      (∀ i (φ : S i → ℝ), Continuous φ →
        ∫ p, φ (p.1 i) * p.2 i ∂(γ : Measure ((∀ j, S j) × (ι → ℝ))) =
          (∫ x_i, φ x_i ∂(μ i : Measure (S i))) *
            (∫ p, p.2 i ∂(γ : Measure ((∀ j, S j) × (ι → ℝ))))) ∧
      (∀ i, ∀ s_i ∈ g.F i,
        ∫ x_neg, fibInf Q i s_i x_neg ∂(opponentMixedMeasure i μ : Measure (opponentSpace S i)) ≤
          ∫ p, p.2 i ∂(γ : Measure ((∀ j, S j) × (ι → ℝ)))) := by
  classical
  have : ∀ j, Nonempty {x : S j // x ∈ g.F j} := fun j ↦ ⟨⟨(g.hne j).choose, (g.hne j).choose_spec⟩⟩
  let q : (∀ j, {x : S j // x ∈ g.F j}) → (ι → ℝ) := fun a ↦ (hQ.nonempty (fun j ↦ (a j).1)).choose
  have hq : ∀ a, q a ∈ Q (fun j ↦ (a j).1) := fun a ↦ (hQ.nonempty (fun j ↦ (a j).1)).choose_spec
  obtain ⟨σ, hσ⟩ := exists_isMixedNashEquilibrium (fun i a ↦ q a i)
  let μ : ∀ j, ProbabilityMeasure (S j) := fun j ↦ probConvexComb (σ j) (fun a ↦ diracProba a.1)
  let wProd : Convexity.StdSimplex ℝ (∀ j, {x : S j // x ∈ g.F j}) :=
    ⟨Finsupp.equivFunOnFinite.symm (fun a ↦ ∏ j, (σ j).weights (a j)),
      fun a ↦ Finset.prod_nonneg fun j _ ↦ (σ j).weights_nonneg (a j), by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun j _ ↦ (σ j).total_of_fintype⟩
  let γ : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ)) :=
    probConvexComb wProd (fun a ↦ diracProba ((fun j ↦ (a j).1), q a))
  have hγ_measure : (γ : Measure ((∀ j, S j) × (ι → ℝ))) =
      ∑ a : (∀ j, {x : S j // x ∈ g.F j}), ENNReal.ofReal (∏ j, (σ j).weights (a j)) •
        Measure.dirac ((fun j ↦ (a j).1), q a) := toMeasure_probConvexComb _ _
  have hγ_graph : (γ : Measure ((∀ j, S j) × (ι → ℝ))) {p | p.2 ∈ Q p.1} = 1 := by
    rw [hγ_measure, FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have hterm : ∀ a, ENNReal.ofReal (∏ j, (σ j).weights (a j)) *
        (Measure.dirac ((fun j ↦ (a j).1), q a)) {p | p.2 ∈ Q p.1} =
        ENNReal.ofReal (wProd.weights a) := fun a ↦ by
      rw [Measure.dirac_apply_of_mem (show ((fun j ↦ (a j).1), q a) ∈ {p | p.2 ∈ Q p.1} from hq a),
        mul_one]; simp [wProd]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ wProd.weights_nonneg a),
      wProd.total_of_fintype, ENNReal.ofReal_one]
  have hγ_fst : (γ : Measure ((∀ j, S j) × (ι → ℝ))).fst =
      (ProbabilityMeasure.pi μ : Measure (∀ j, S j)) := by
    rw [toMeasure_pi_probConvexComb]
    ext s hs
    rw [Measure.fst_apply hs, hγ_measure, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (ENNReal.ofReal (∏ j, (σ j).weights (a j)) •
        Measure.dirac ((fun j ↦ (a j).1), q a)) (Prod.fst ⁻¹' s) =
      (ENNReal.ofReal (∏ j, (σ j).weights (a j)) •
        (ProbabilityMeasure.pi (fun j ↦ diracProba (a j).1) : Measure (∀ j, S j))) s
    rw [← diracProfile_def, toMeasure_pi_diracProfile]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hs.preimage measurable_fst)]
    by_cases hmem : (fun j ↦ (a j).1) ∈ s <;> simp [hmem]
  have hγ_int : ∀ i, ∫ p, p.2 i ∂(γ : Measure ((∀ j, S j) × (ι → ℝ))) =
      mixedPayoff (fun k a ↦ q a k) i σ := fun i ↦ by
    have hmeas_snd : Measurable (fun p : (∀ j, S j) × (ι → ℝ) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    rw [hγ_measure, integral_finsetSum_measure fun a _ ↦
        (integrable_dirac_of_measurable hmeas_snd _).smul_measure ENNReal.ofReal_ne_top,
      mixedPayoff_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (σ j).weights_nonneg (a j)),
      integral_dirac' _ _ hmeas_snd.stronglyMeasurable]
  refine ⟨μ, γ, hγ_graph, hγ_fst, fun i φ hφ_cont ↦ ?_, fun i s_i hs_i ↦ ?_⟩
  · have hμi_int : ∫ x_i, φ x_i ∂(μ i : Measure (S i)) =
        ∑ a_i : {x : S i // x ∈ g.F i}, (σ i).weights a_i * φ a_i.1 := by
      rw [toMeasure_probConvexComb]
      change ∫ x_i, φ x_i ∂∑ a_i : {x : S i // x ∈ g.F i},
        ENNReal.ofReal ((σ i).weights a_i) • Measure.dirac a_i.1 = _
      rw [integral_finsetSum_measure fun a_i _ ↦
        (integrable_dirac_of_measurable hφ_cont.measurable _).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun a_i _ ↦ ?_
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal ((σ i).weights_nonneg a_i)]
      change (σ i).weights a_i * ∫ x_i, φ x_i ∂Measure.dirac a_i.1 = _
      rw [integral_dirac' _ _ hφ_cont.stronglyMeasurable]
    have hmeas_prod : Measurable (fun p : (∀ j, S j) × (ι → ℝ) ↦ φ (p.1 i) * p.2 i) :=
      (hφ_cont.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd)
    have hjoint_int : ∫ p, φ (p.1 i) * p.2 i ∂(γ : Measure ((∀ j, S j) × (ι → ℝ))) =
        ∑ a_i : {x : S i // x ∈ g.F i}, (σ i).weights a_i * φ a_i.1 *
          mixedPayoff (fun k a ↦ q a k) i (Function.update σ i (.single a_i)) := by
      rw [hγ_measure, integral_finsetSum_measure]
      · have hterm : ∀ a : (∀ j, {x : S j // x ∈ g.F j}),
            ∫ p, φ (p.1 i) * p.2 i ∂(ENNReal.ofReal (∏ j, (σ j).weights (a j)) •
              Measure.dirac ((fun j ↦ (a j).1), q a)) =
            (∏ j, (σ j).weights (a j)) * (φ (a i).1 * q a i) := fun a ↦ by
          rw [integral_smul_measure, smul_eq_mul,
            ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (σ j).weights_nonneg (a j)),
            integral_dirac' _ _ hmeas_prod.stronglyMeasurable]
        simp_rw [hterm]
        have hfib : ∀ a : (∀ j, {x : S j // x ∈ g.F j}),
            (∏ j, (σ j).weights (a j)) * (φ (a i).1 * q a i) =
            ∑ a_i : {x : S i // x ∈ g.F i}, if a i = a_i then
              (σ i).weights a_i * φ a_i.1 *
                ((∏ j, (Function.update σ i (.single a_i) j).weights (a j)) * q a i)
            else 0 := fun a ↦ by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ
              (fun j ↦ (Function.update σ i (.single (a i)) j).weights (a j)) (Finset.mem_univ i),
            Function.update_self, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same,
            one_mul]
          have hrest : ∏ j ∈ Finset.univ.erase i,
              (Function.update σ i (.single (a i)) j).weights (a j) =
              ∏ j ∈ Finset.univ.erase i, (σ j).weights (a j) :=
            Finset.prod_congr rfl fun j hj ↦ DFunLike.congr_fun
              (congrArg Convexity.StdSimplex.weights
                (Function.update_of_ne (Finset.ne_of_mem_erase hj) (.single (a i)) σ)) _
          rw [hrest]; ring
        simp_rw [hfib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a_i _ ↦ ?_
        rw [mixedPayoff_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs with hai
        · rfl
        · have h0 : ∏ j, (Function.update σ i (.single a_i) j).weights (a j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i)
              (by simp [Function.update_self, Convexity.StdSimplex.weights_single, hai])
          rw [h0, zero_mul, mul_zero]
      · intro a _
        exact (integrable_dirac_of_measurable hmeas_prod _).smul_measure ENNReal.ofReal_ne_top
    rw [hjoint_int, hμi_int, hγ_int i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a_i _ ↦ ?_
    by_cases hpos : (σ i).weights a_i = 0
    · simp [hpos]
    · rw [hσ.mixedPayoff_update_single_eq_of_pos
        (lt_of_le_of_ne ((σ i).weights_nonneg a_i) (Ne.symm hpos))]
  · let SG : ι → Type _ := fun j ↦ {x : S j // x ∈ g.F j}
    let a_i : SG i := ⟨s_i, hs_i⟩
    rw [opponentMixedMeasure_def, toMeasure_pi_probConvexComb, integral_finsetSum_measure,
      hγ_int i]
    · refine le_trans ?_ (isMixedNashEquilibrium_iff_pure.mp hσ i a_i)
      rw [mixedPayoff_def]
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun a_neg : opponentSpace SG i ↦ combineStrategy (S := SG) i a_i a_neg))]
      · rw [Finset.sum_image]
        · refine Finset.sum_le_sum fun a_neg _ ↦ ?_
          rw [← diracProfile_def, toMeasure_pi_diracProfile, integral_smul_measure, smul_eq_mul,
            ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (σ j.1).weights_nonneg (a_neg j)),
            integral_dirac' _ _ (lowerSemicontinuous_fibInf hQ i s_i).measurable.stronglyMeasurable]
          have hprod_eq : (∏ j : {j // j ≠ i}, (σ j.1).weights (a_neg j)) =
              ∏ j, (Function.update σ i (.single a_i) j).weights
                (combineStrategy i a_i a_neg j) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
              combineStrategy_self, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same,
              one_mul]
            refine Finset.prod_bij (fun (j : {j // j ≠ i}) _ ↦ j.1)
              (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
              fun j _ ↦ by simp [Function.update_of_ne j.2, combineStrategy_of_ne j.2]
          rw [hprod_eq]
          refine mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun j _ ↦ (Function.update σ i (.single a_i) j).weights_nonneg _)
          have hcomb : combineStrategy i s_i (fun j : {j // j ≠ i} ↦ (a_neg j).1) =
              fun j ↦ (combineStrategy i a_i a_neg j).1 := by
            ext j; rcases eq_or_ne j i with rfl | hji
            · simp [a_i, combineStrategy_self]
            · simp [combineStrategy_of_ne hji]
          exact fibInf_le_of_mem hQ i s_i (fun j : {j // j ≠ i} ↦ (a_neg j).1)
            (hcomb ▸ hq (combineStrategy i a_i a_neg))
        · intro a₁ _ a₂ _ h
          exact funext fun j ↦ by simpa [combineStrategy_of_ne j.2] using congrFun h j.1
      · intro a _ ha_not
        have hai : a i ≠ a_i := by
          intro heq
          refine ha_not (Finset.mem_image.mpr ⟨opponentProfile i a, Finset.mem_univ _, ?_⟩)
          ext j; rcases eq_or_ne j i with rfl | hji
          · simp [combineStrategy_self, heq]
          · simp [combineStrategy_of_ne hji]
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [Function.update_self, Convexity.StdSimplex.weights_single, hai]), zero_mul]
    · intro a_neg _
      rw [← diracProfile_def, toMeasure_pi_diracProfile]
      exact (integrable_dirac_of_measurable
        (lowerSemicontinuous_fibInf hQ i s_i).measurable _).smul_measure ENNReal.ofReal_ne_top

end FiniteGridApproximation

section SimonZameExistence

private def evalFst {ι : Type*} {S : ι → Type*} (j : ι) (p : (∀ k, S k) × (ι → ℝ)) : S j := p.1 j

private lemma continuous_evalFst {ι : Type*} {S : ι → Type*} [∀ k, TopologicalSpace (S k)]
    (j : ι) : Continuous (evalFst (S := S) j) := (continuous_apply j).comp continuous_fst

private lemma upperSemicontinuous_indicator_of_isClosed {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsClosed s) :
    UpperSemicontinuous (s.indicator fun _ : α ↦ (1 : ℝ)) := by
  intro x c hc
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs] at hc
    exact Filter.Eventually.of_forall fun y ↦
      (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y).trans_lt hc
  · rw [Set.indicator_of_notMem hxs] at hc
    exact Filter.Eventually.mono (hs.isOpen_compl.mem_nhds hxs) fun y hy ↦ by
      change s.indicator (fun _ ↦ (1 : ℝ)) y < c; rwa [Set.indicator_of_notMem hy]

private lemma ae_mem_of_measure_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (hμs : μ s = 1) :
    ∀ᵐ x ∂μ, x ∈ s := by rw [ae_iff]; change μ sᶜ = 0; rw [prob_compl_eq_one_sub hs, hμs, tsub_self]

private lemma ae_notMem_of_measure_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s = 0) : ∀ᵐ x ∂μ, x ∉ s := by rw [ae_iff]; simpa using hs

private def clampCoord {ι : Type*} {S : ι → Type*} (M : ℝ) (i : ι)
    (p : (∀ j, S j) × (ι → ℝ)) : ℝ := max (-M) (min M (p.2 i))

private lemma continuous_clampCoord {ι : Type*} {S : ι → Type*} [∀ j, TopologicalSpace (S j)]
    (M : ℝ) (i : ι) : Continuous (clampCoord (S := S) M i) :=
  continuous_const.max (continuous_const.min ((continuous_apply i).comp continuous_snd))

private lemma abs_clampCoord_le {ι : Type*} {S : ι → Type*} {M : ℝ} (hM : 0 ≤ M) (i : ι)
    (p : (∀ j, S j) × (ι → ℝ)) : |clampCoord M i p| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp_ae_eq_of_measure_graph_eq_one {ι : Type*} {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, MeasurableSpace (S j)]
    {Q : (∀ j, S j) → Set (ι → ℝ)} {M : ℝ}
    (hQ : IsBoundedCompactConvexCorrespondence Q M)
    (hG_meas : MeasurableSet {p : (∀ j, S j) × (ι → ℝ) | p.2 ∈ Q p.1})
    {ν : Measure ((∀ j, S j) × (ι → ℝ))} [IsProbabilityMeasure ν]
    (hνG : ν {p : (∀ j, S j) × (ι → ℝ) | p.2 ∈ Q p.1} = 1) (i : ι) :
    clampCoord (S := S) M i =ᵐ[ν] fun p ↦ p.2 i := by
  refine (ae_mem_of_measure_eq_one hG_meas hνG).mono fun p hp ↦ ?_
  have hbi := abs_le.mp (hQ.bound p.1 hp i)
  dsimp only [clampCoord]; rw [min_eq_right hbi.2, max_eq_right hbi.1]

private lemma marginal_eval_eq_of_fst_eq_pi {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, SecondCountableTopology (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {γ : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ))} {μ : ∀ j, ProbabilityMeasure (S j)}
    (hfst : (γ : Measure ((∀ j, S j) × (ι → ℝ))).fst =
      (ProbabilityMeasure.pi μ : Measure (∀ j, S j))) (j : ι) :
    γ.map (evalFst j) = μ j := by
  apply ProbabilityMeasure.toMeasure_injective
  have hcomp : evalFst (S := S) j = (fun x : ∀ k, S k ↦ x j) ∘ Prod.fst := rfl
  change (γ : Measure _).map (evalFst j) = (μ j : Measure (S j))
  rw [hcomp, ← Measure.map_map (continuous_apply j).measurable measurable_fst, ← Measure.fst, hfst,
    ProbabilityMeasure.toMeasure_pi,
    (measurePreserving_eval (fun k ↦ (μ k : Measure (S k))) j).map_eq]

private lemma measurePreserving_combineStrategy {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ j, TopologicalSpace (S j)]
    [∀ j, SecondCountableTopology (S j)] [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    (i : ι) (μ : ∀ j, ProbabilityMeasure (S j)) (ν : ProbabilityMeasure (S i)) :
    MeasurePreserving (combineStrategyHomeomorph S i)
      ((ν : Measure (S i)).prod (opponentMixedMeasure i μ : Measure (opponentSpace S i)))
      (Measure.pi fun j ↦ (Function.update μ i ν j : Measure (S j))) := by
  let e := combineStrategyHomeomorph S i
  refine ⟨e.continuous.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s = s i ×ˢ Set.univ.pi (fun j : {j // j ≠ i} ↦ s j.1) := by
    ext ⟨y, z⟩
    simp only [e, combineStrategyHomeomorph_apply, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨combineStrategy_self i y z ▸ h i,
      fun j ↦ combineStrategy_of_ne j.2 y z ▸ h j.1⟩, fun ⟨hy, hz⟩ j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · rwa [combineStrategy_self]
    · rw [combineStrategy_of_ne hji]; exact hz ⟨j, hji⟩
  rw [Measure.map_apply e.continuous.measurable (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, opponentMixedMeasure_def, ProbabilityMeasure.toMeasure_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_bij (fun (j : {j // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ by simp [j.2]

private lemma mem_convex_of_condKernel_measure_eq_one {ι : Type*} [Finite ι]
    {Q : Set (ι → ℝ)} (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    {M : ℝ} (hQ_bdd : ∀ v ∈ Q, ∀ i, |v i| ≤ M)
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (hνQ : ν Q = 1) :
    (fun i ↦ ∫ v, max (-M) (min M (v i)) ∂ν) ∈ Q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_contra hnot
  obtain ⟨f, u, w, hfu, huw, hwf⟩ :=
    geometric_hahn_banach_compact_closed hQ_conv hQ_comp (convex_singleton _) isClosed_singleton
      (Set.disjoint_singleton_right.mpr hnot)
  have hwf' : w < f (fun i ↦ ∫ v, max (-M) (min M (v i)) ∂ν) := hwf _ (Set.mem_singleton _)
  let r : ι → ℝ := fun i ↦ ∫ v, max (-M) (min M (v i)) ∂ν
  have hQ_ne : Q.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hνQ; exact zero_ne_one hνQ
  have hM0 : 0 ≤ M := by
    obtain ⟨v₀, hv₀⟩ := hQ_ne
    by_cases hi : Nonempty ι
    · obtain ⟨i₀⟩ := hi; exact (abs_nonneg (v₀ i₀)).trans (hQ_bdd v₀ hv₀ i₀)
    · rw [not_nonempty_iff] at hi
      change ¬ r ∈ Q at hnot
      rw [(funext fun i ↦ hi.elim i : r = v₀)] at hnot
      exact (hnot hv₀).elim
  have hae_Q : ∀ᵐ v ∂ν, v ∈ Q := ae_mem_of_measure_eq_one hQ_comp.measurableSet hνQ
  have hclamp_ae : ∀ᵐ v ∂ν, (fun i ↦ max (-M) (min M (v i))) = v :=
    hae_Q.mono fun v hv ↦ funext fun i ↦ by
      have hbi := abs_le.mp (hQ_bdd v hv i); rw [min_eq_right hbi.2, max_eq_right hbi.1]
  have hint_v : Integrable (fun v : ι → ℝ ↦ v) ν := by
    have hclamp_meas : Measurable (fun v : ι → ℝ ↦ fun i ↦ max (-M) (min M (v i))) :=
      Measurable.of_eval fun i ↦
        (continuous_const.max (continuous_const.min (continuous_apply i))).measurable
    refine Integrable.of_bound (hclamp_meas.aestronglyMeasurable.congr hclamp_ae) M
      (hae_Q.mono fun v hv ↦ ?_)
    rw [pi_norm_le_iff_of_nonneg hM0]; intro i; rw [Real.norm_eq_abs]; exact hQ_bdd v hv i
  have hint_id : (∫ v, v ∂ν) = r := by
    funext i; change (ContinuousLinearMap.proj (R := ℝ) i) (∫ v, v ∂ν) = r i
    rw [← (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hint_v]
    exact integral_congr_ae (hclamp_ae.mono fun v hv ↦ (congrFun hv i).symm)
  have hf_int : f r = ∫ v, f v ∂ν := by rw [← hint_id, f.integral_comp_comm hint_v]
  have hle_u : ∫ v, f v ∂ν ≤ u := by
    simpa [integral_const] using integral_mono_ae (f.integrable_comp hint_v) (integrable_const u)
      (hae_Q.mono fun v hv ↦ (hfu v hv).le)
  linarith

/-- **Simon and Zame (1990) Endogenous Sharing Rule Existence Theorem**: every bounded compact
convex upper hemicontinuous payoff correspondence $Q$ on a finite product of nonempty compact
metrizable Borel strategy spaces admits a Borel measurable sharing rule $r$ and a mixed-strategy
Nash equilibrium $\mu$ of `mixedExtension r`. -/
theorem exists_isMixedSharingRuleSolution {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)] [∀ j, T2Space (S j)]
    [∀ j, Nonempty (S j)] [∀ j, SecondCountableTopology (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {Q : (∀ j, S j) → Set (ι → ℝ)} {M : ℝ}
    (hQ : IsBoundedCompactConvexCorrespondence Q M) :
    ∃ (r : ι → (∀ j, S j) → ℝ) (μ : ∀ j, ProbabilityMeasure (S j)),
      IsMixedSharingRuleSolution Q r μ := by
  classical
  obtain ⟨s₀, hs₀_meas, hs₀_mem⟩ := exists_measurable_selector_of_upperHemicontinuous
    hQ.upperHemicontinuous hQ.nonempty (fun x ↦ (hQ.isCompact x).isClosed)
  by_cases hι : IsEmpty ι
  · refine ⟨fun i x ↦ s₀ x i, diracProfile (fun j ↦ Classical.arbitrary (S j)), ?_⟩
    rw [isMixedSharingRuleSolution_iff]
    exact ⟨⟨fun i ↦ (measurable_pi_apply i).comp hs₀_meas, hs₀_mem⟩, fun i ↦ hι.elim i⟩
  rw [not_isEmpty_iff] at hι
  let G : Set ((∀ j, S j) × (ι → ℝ)) := {p | p.2 ∈ Q p.1}
  have hG_closed : IsClosed G :=
    isClosed_graph_of_upperHemicontinuous hQ.upperHemicontinuous hQ.isCompact
  have hG_meas : MeasurableSet G := hG_closed.measurableSet
  let KProd : Set ((∀ j, S j) × (ι → ℝ)) := Set.univ ×ˢ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-M) M
  have hKProd_comp : IsCompact KProd :=
    isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hG_sub_K : G ⊆ KProd := fun p hp ↦ ⟨trivial, fun i _ ↦ abs_le.mp (hQ.bound p.1 hp i)⟩
  choose μg γg hγg_G hγg_fst hγg_indiff hγg_dev using fun g : FinGrid ι S ↦
    exists_finGrid_measure_approx hQ g
  let C : FinGrid ι S → Set (ProbabilityMeasure ((∀ j, S j) × (ι → ℝ))) := fun g ↦
    closure {γ | ∃ g' : FinGrid ι S, (∀ j, g.F j ⊆ g'.F j) ∧ γ = γg g'}
  have hg₀ : Nonempty (FinGrid ι S) :=
    ⟨⟨fun j ↦ {Classical.arbitrary (S j)}, fun _ ↦ Finset.singleton_nonempty _⟩⟩
  have hdir : Directed (· ⊇ ·) C := fun g₁ g₂ ↦
    ⟨⟨fun j ↦ g₁.F j ∪ g₂.F j, fun j ↦ (g₁.hne j).mono Finset.subset_union_left⟩,
      closure_mono fun _ ⟨g'', hF, hγ⟩ ↦ ⟨g'', fun j ↦ Finset.subset_union_left.trans (hF j), hγ⟩,
      closure_mono fun _ ⟨g'', hF, hγ⟩ ↦ ⟨g'', fun j ↦ Finset.subset_union_right.trans (hF j), hγ⟩⟩
  have hC_comp : ∀ g : FinGrid ι S, IsCompact (C g) := fun g ↦
    isCompact_closure_of_isTightMeasureSet
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦ ⟨KProd, hKProd_comp, by
        rintro _ ⟨_, ⟨g', -, rfl⟩, rfl⟩
        have h1 : (γg g' : Measure _) KProd = 1 :=
          le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
            ((hγg_G g').symm.trans_le (measure_mono hG_sub_K))
        rw [measure_compl hKProd_comp.measurableSet (measure_ne_top _ _), measure_univ, h1,
          tsub_self]; exact zero_le⟩)
  obtain ⟨γStar, hγStar⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
    (fun g ↦ ⟨γg g, subset_closure ⟨g, fun _ ↦ Finset.Subset.refl _, rfl⟩⟩)
    hC_comp (fun _ ↦ isClosed_closure)
  let indG : ((∀ j, S j) × (ι → ℝ)) → ℝ := G.indicator fun _ ↦ 1
  have hindG_bdd : ∀ p, |indG p| ≤ 1 := fun p ↦ by
    dsimp only [indG, Set.indicator]; split_ifs <;> norm_num
  have hγStar_G : (γStar : Measure ((∀ j, S j) × (ι → ℝ))) G = 1 := by
    have hsub_C : C hg₀.some ⊆ {γ | 1 ≤ ∫ p, indG p ∂(γ : Measure ((∀ j, S j) × (ι → ℝ)))} := by
      refine closure_minimal ?_ ((upperSemicontinuous_integral_of_upperSemicontinuous
        (upperSemicontinuous_indicator_of_isClosed hG_closed) hindG_bdd).isClosed_preimage 1)
      rintro _ ⟨g', -, rfl⟩
      rw [Set.mem_ofPred_eq, integral_indicator hG_meas, integral_const, Measure.real,
        Measure.restrict_apply_univ, hγg_G g', ENNReal.toReal_one, smul_eq_mul, mul_one]
    have hge1 := hsub_C (Set.mem_iInter.mp hγStar hg₀.some)
    rw [Set.mem_ofPred_eq, integral_indicator hG_meas, integral_const, Measure.real,
      Measure.restrict_apply_univ, smul_eq_mul, mul_one] at hge1
    have hle1 : ((γStar : Measure ((∀ j, S j) × (ι → ℝ))) G).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (measure_mono (Set.subset_univ G)).trans_eq measure_univ)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ G), le_antisymm hle1 hge1, ENNReal.ofReal_one]
  let μStar : ∀ j, ProbabilityMeasure (S j) := fun j ↦ γStar.map (evalFst j)
  have hγStar_fst : (γStar : Measure ((∀ j, S j) × (ι → ℝ))).fst =
      (ProbabilityMeasure.pi μStar : Measure (∀ j, S j)) := by
    have hsub_C : C hg₀.some ⊆ {γ : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ)) |
          γ.map Prod.fst = ProbabilityMeasure.pi fun j ↦ γ.map (evalFst j)} := by
      refine closure_minimal ?_ (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst)
        (ProbabilityMeasure.continuous_pi.comp
          (continuous_pi fun j ↦ ProbabilityMeasure.continuous_map (continuous_evalFst j))))
      rintro _ ⟨g', -, rfl⟩
      rw [Set.mem_ofPred_eq]; apply ProbabilityMeasure.toMeasure_injective
      change ((γg g' : Measure ((∀ j, S j) × (ι → ℝ))).map Prod.fst) =
        ProbabilityMeasure.toMeasure (ProbabilityMeasure.pi fun j ↦ (γg g').map (evalFst j))
      rw [← Measure.fst, hγg_fst g']
      exact congrArg (fun ν : ∀ j, ProbabilityMeasure (S j) ↦
          (ProbabilityMeasure.pi ν : Measure (∀ j, S j)))
        (funext fun j ↦ (marginal_eval_eq_of_fst_eq_pi (hγg_fst g') j).symm)
    exact congrArg ProbabilityMeasure.toMeasure (hsub_C (Set.mem_iInter.mp hγStar hg₀.some))
  let ρStar : Measure (∀ j, S j) := (ProbabilityMeasure.pi μStar : Measure (∀ j, S j))
  let κ : ProbabilityTheory.Kernel (∀ j, S j) (ι → ℝ) := (γStar : Measure _).condKernel
  have hdisint : ρStar ⊗ₘ κ = (γStar : Measure ((∀ j, S j) × (ι → ℝ))) := by
    have h := (γStar : Measure ((∀ j, S j) × (ι → ℝ))).disintegrate κ; rwa [hγStar_fst] at h
  let r₀ : ι → (∀ j, S j) → ℝ := fun i x ↦ ∫ v, clampCoord M i (x, v) ∂(κ x)
  have hr₀_meas : ∀ i, Measurable (r₀ i) := fun i ↦
    (continuous_clampCoord (S := S) M i).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hae_κQ : ∀ᵐ x ∂ρStar, κ x (Q x) = 1 := by
    have hcomp1 : ∫⁻ x, κ x (Q x) ∂ρStar = 1 := by
      have h := (hdisint ▸ hγStar_G : (ρStar ⊗ₘ κ) G = 1); rwa [Measure.compProd_apply hG_meas] at h
    exact ae_eq_of_ae_le_of_lintegral_le
      (Eventually.of_forall fun _ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hcomp1.le) measurable_const.aemeasurable
      (by simp [hcomp1])
  have hae_r₀ : ∀ᵐ x ∂ρStar, (fun i ↦ r₀ i x) ∈ Q x :=
    hae_κQ.mono fun x hx ↦ mem_convex_of_condKernel_measure_eq_one (hQ.isCompact x) (hQ.convex x)
      (fun _ hv i ↦ hQ.bound x hv i) hx
  let E₀ : Set (∀ j, S j) := {x | (fun i ↦ r₀ i x) ∉ Q x}
  have hE₀_meas : MeasurableSet E₀ :=
    ((measurable_id.prodMk (Measurable.of_eval fun i ↦ hr₀_meas i)) hG_meas).compl
  have hE₀_null : ρStar E₀ = 0 := ae_iff.mp hae_r₀
  let r₁ : ι → (∀ j, S j) → ℝ := fun i x ↦ if x ∈ E₀ then s₀ x i else r₀ i x
  have hr₁_meas : ∀ i, Measurable (r₁ i) := fun i ↦
    ((measurable_pi_apply i).comp hs₀_meas).piecewise hE₀_meas (hr₀_meas i)
  have hr₁_mem : ∀ x, (fun i ↦ r₁ i x) ∈ Q x := fun x ↦ by
    by_cases hx : x ∈ E₀
    · exact (funext fun i ↦ by simp [r₁, hx] : (fun i ↦ r₁ i x) = s₀ x) ▸ hs₀_mem x
    · rw [(funext fun i ↦ by simp [r₁, hx] : (fun i ↦ r₁ i x) = fun i ↦ r₀ i x)]
      simpa [E₀] using hx
  have hr₁_bdd : ∀ i x, |r₁ i x| ≤ M := fun i x ↦ hQ.bound x (hr₁_mem x) i
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (r₁ (Classical.arbitrary ι) (Classical.arbitrary _))).trans (hr₁_bdd _ _)
  let VStar : ι → ℝ := fun i ↦ ∫ p, p.2 i ∂(γStar : Measure ((∀ j, S j) × (ι → ℝ)))
  have hr₁_eq_VStar : ∀ i, mixedExtension r₁ i μStar = VStar i := fun i ↦ by
    rw [mixedExtension_def]; dsimp only [VStar]; change ∫ x, r₁ i x ∂ρStar = _
    rw [integral_congr_ae (g := r₀ i)
      ((ae_notMem_of_measure_eq_zero hE₀_null).mono fun x hx ↦ by simp [r₁, hx])]
    dsimp only [r₀]; conv_rhs => rw [← hdisint]
    rw [← Measure.integral_compProd (Integrable.of_bound
        (continuous_clampCoord (S := S) M i).measurable.aestronglyMeasurable M
        (Eventually.of_forall fun p ↦ Real.norm_eq_abs _ ▸ abs_clampCoord_le hM_nonneg i p)),
      integral_congr_ae (clamp_ae_eq_of_measure_graph_eq_one hQ hG_meas
        (by rw [hdisint]; exact hγStar_G) i)]
  have hVStar_bdd : ∀ i, |VStar i| ≤ M := fun i ↦
    hr₁_eq_VStar i ▸ abs_mixedExtension_le (hr₁_bdd i) μStar
  let fDev : ∀ i, S i → ℝ := fun i x_i ↦
    ∫ x_neg, r₁ i (combineStrategy i x_i x_neg) ∂(opponentMixedMeasure i μStar : Measure _)
  have hfDev_meas : ∀ i, Measurable (fDev i) := fun i ↦ by
    have hsm : StronglyMeasurable
        (Function.uncurry fun x_i x_neg ↦ r₁ i (combineStrategy i x_i x_neg)) := by
      change StronglyMeasurable
        (r₁ i ∘ fun p : S i × opponentSpace S i ↦ combineStrategy i p.1 p.2)
      exact ((hr₁_meas i).comp (continuous_combineStrategy i).measurable).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hfDev_bdd : ∀ i x_i, |fDev i x_i| ≤ M := fun i x_i ↦ by
    dsimp only [fDev]
    rw [← mixedExtension_update_diracProba_eq_integral (hr₁_meas i) μStar x_i]
    exact abs_mixedExtension_le (hr₁_bdd i) _
  have hfDev_ae_eq : ∀ i, fDev i =ᵐ[(μStar i : Measure (S i))] fun _ ↦ VStar i := by
    intro i
    have hcont_eq : ∀ φ : BoundedContinuousFunction (S i) ℝ,
        ∫ x_i, φ x_i * fDev i x_i ∂(μStar i : Measure (S i)) =
          ∫ x_i, φ x_i * VStar i ∂(μStar i : Measure (S i)) := by
      intro φ
      let Cφ : ℝ := ‖φ‖ + 1
      have hCφ_pos : 0 < Cφ := by positivity
      have hφ_bdd : ∀ x_i, |φ x_i| ≤ Cφ := fun x_i ↦
        (Real.norm_eq_abs _ ▸ φ.norm_coe_le_norm x_i).trans (by linarith)
      let lhsF : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ)) → ℝ := fun γ ↦
        ∫ p, φ (p.1 i) * clampCoord M i p ∂(γ : Measure ((∀ j, S j) × (ι → ℝ)))
      let rhsF : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ)) → ℝ := fun γ ↦
        (∫ x_i, φ x_i ∂(γ.map (evalFst i) : Measure (S i))) *
          (∫ p, clampCoord M i p ∂(γ : Measure ((∀ j, S j) × (ι → ℝ))))
      have hlhs_cont : Continuous lhsF :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ φ (p.1 i) * clampCoord M i p)
            ((φ.continuous.comp (continuous_evalFst i)).mul (continuous_clampCoord M i))
            (Cφ * M) fun p ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hφ_bdd _) (abs_clampCoord_le hM_nonneg i p)
                (abs_nonneg _) hCφ_pos.le)
      have hrhs_cont : Continuous rhsF :=
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp
          (ProbabilityMeasure.continuous_map (continuous_evalFst i))).mul
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
            (BoundedContinuousFunction.ofNormedAddCommGroup (clampCoord M i)
              (continuous_clampCoord M i) M
              (fun p ↦ Real.norm_eq_abs _ ▸ abs_clampCoord_le hM_nonneg i p)))
      have hsub_C : C hg₀.some ⊆ {γ | lhsF γ = rhsF γ} := by
        refine closure_minimal ?_ (isClosed_eq hlhs_cont hrhs_cont)
        rintro _ ⟨g', -, rfl⟩
        rw [Set.mem_ofPred_eq]
        have hclamp_ae' := clamp_ae_eq_of_measure_graph_eq_one hQ hG_meas (hγg_G g') i
        have hμ_marg : ((γg g').map (evalFst i) : Measure (S i)) = (μg g' i : Measure (S i)) :=
          congrArg ProbabilityMeasure.toMeasure (marginal_eval_eq_of_fst_eq_pi (hγg_fst g') i)
        dsimp only [lhsF, rhsF]
        rw [integral_congr_ae (g := fun p ↦ φ (p.1 i) * p.2 i)
            (hclamp_ae'.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]),
          integral_congr_ae hclamp_ae', hμ_marg]
        exact hγg_indiff g' i φ φ.continuous
      have hStar_eq : lhsF γStar = rhsF γStar := hsub_C (Set.mem_iInter.mp hγStar hg₀.some)
      have hclamp_Star := clamp_ae_eq_of_measure_graph_eq_one hQ hG_meas hγStar_G i
      have hμStar_marg : (γStar.map (evalFst i) : Measure (S i)) = (μStar i : Measure (S i)) :=
        congrArg ProbabilityMeasure.toMeasure (marginal_eval_eq_of_fst_eq_pi hγStar_fst i)
      dsimp only [lhsF, rhsF] at hStar_eq
      rw [integral_congr_ae (g := fun p ↦ φ (p.1 i) * p.2 i)
          (hclamp_Star.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]),
        integral_congr_ae hclamp_Star, hμStar_marg] at hStar_eq
      have h_lhs_fub : ∫ x_i, φ x_i * fDev i x_i ∂(μStar i : Measure (S i)) =
          ∫ p, φ (p.1 i) * p.2 i ∂(γStar : Measure ((∀ j, S j) × (ι → ℝ))) := by
        have hmp := measurePreserving_combineStrategy i μStar (μStar i)
        rw [Function.update_eq_self] at hmp
        have hint_prod : Integrable (fun q : S i × opponentSpace S i ↦
            φ q.1 * r₁ i (combineStrategy i q.1 q.2))
            ((μStar i : Measure (S i)).prod
              (opponentMixedMeasure i μStar : Measure (opponentSpace S i))) :=
          Integrable.of_bound
            ((φ.continuous.measurable.comp measurable_fst).mul
              ((hr₁_meas i).comp (continuous_combineStrategy i).measurable)).aestronglyMeasurable
            (Cφ * M) (Eventually.of_forall fun q ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hφ_bdd _) (hr₁_bdd i _) (abs_nonneg _) hCφ_pos.le)
        have h1 : ∫ x_i, φ x_i * fDev i x_i ∂(μStar i : Measure (S i)) =
            ∫ x, φ (x i) * r₁ i x ∂ρStar := by
          dsimp only [ρStar]
          rw [ProbabilityMeasure.toMeasure_pi,
            ← hmp.integral_comp (combineStrategyHomeomorph S i).measurableEmbedding
              (fun x ↦ φ (x i) * r₁ i x)]
          simp only [combineStrategyHomeomorph_apply, combineStrategy_self]
          rw [integral_prod _ hint_prod]
          exact integral_congr_ae (Eventually.of_forall fun x_i ↦ by
            dsimp only [fDev]; rw [← integral_const_mul])
        rw [h1, integral_congr_ae (g := fun x ↦ φ (x i) * r₀ i x)
            ((ae_notMem_of_measure_eq_zero hE₀_null).mono fun x hx ↦ by simp [r₁, hx]), ← hdisint]
        have hint_cp : Integrable (fun p : (∀ j, S j) × (ι → ℝ) ↦ φ (p.1 i) * clampCoord M i p)
            (ρStar ⊗ₘ κ) :=
          Integrable.of_bound
            ((φ.continuous.measurable.comp (continuous_evalFst i).measurable).mul
              (continuous_clampCoord M i).measurable).aestronglyMeasurable
            (Cφ * M) (Eventually.of_forall fun p ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hφ_bdd _) (abs_clampCoord_le hM_nonneg i p)
                (abs_nonneg _) hCφ_pos.le)
        have hcp_eq := Measure.integral_compProd hint_cp
        have hinner : (fun x : ∀ j, S j ↦ ∫ v, φ (x i) * clampCoord M i (x, v) ∂(κ x)) =
            fun x ↦ φ (x i) * r₀ i x := funext fun x ↦ integral_const_mul _ _
        rw [hinner] at hcp_eq; rw [← hcp_eq]
        have hcp_G : (ρStar ⊗ₘ κ) {p | p.2 ∈ Q p.1} = 1 := by rw [hdisint]; exact hγStar_G
        have hcl_prod := clamp_ae_eq_of_measure_graph_eq_one hQ hG_meas hcp_G i
        exact integral_congr_ae (hcl_prod.mono fun p hp ↦ by
          change φ (p.1 i) * clampCoord M i p = φ (p.1 i) * p.2 i; rw [hp])
      rw [h_lhs_fub, integral_mul_const, hStar_eq]
    let d₁ : S i → ℝ≥0 := fun x_i ↦ Real.toNNReal (fDev i x_i + M + 1)
    let d₂ : S i → ℝ≥0 := fun _ ↦ Real.toNNReal (VStar i + M + 1)
    have hd₁_meas : Measurable d₁ := (((hfDev_meas i).add_const M).add_const 1).real_toNNReal
    have hd₁_eq : ∀ x_i, (d₁ x_i : ℝ) = fDev i x_i + M + 1 := fun x_i ↦
      Real.coe_toNNReal _ (by linarith [neg_le_of_abs_le (hfDev_bdd i x_i)])
    have hd₂_eq : ∀ x_i, (d₂ x_i : ℝ) = VStar i + M + 1 := fun _ ↦
      Real.coe_toNNReal _ (by linarith [neg_le_of_abs_le (hVStar_bdd i)])
    have hν₁_fin :
        IsFiniteMeasure ((μStar i : Measure (S i)).withDensity fun x_i ↦ (d₁ x_i : ℝ≥0∞)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * M + 1)) fun x_i ↦ ?_).trans_lt ?_
      · change (d₁ x_i : ℝ≥0∞) ≤ ENNReal.ofReal (2 * M + 1)
        rw [← ENNReal.ofReal_coe_nnreal, hd₁_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_of_abs_le (hfDev_bdd i x_i)])
      · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have hν₂_fin :
        IsFiniteMeasure ((μStar i : Measure (S i)).withDensity fun x_i ↦ (d₂ x_i : ℝ≥0∞)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      dsimp only [d₂]; rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_lt_top⟩
    have hν_eq : ((μStar i : Measure (S i)).withDensity fun x_i ↦ (d₁ x_i : ℝ≥0∞)) =
        ((μStar i : Measure (S i)).withDensity fun x_i ↦ (d₂ x_i : ℝ≥0∞)) := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      rw [integral_withDensity_eq_integral_smul hd₁_meas,
        integral_withDensity_eq_integral_smul measurable_const]
      change ∫ x_i, (d₁ x_i : ℝ) * φ x_i ∂(μStar i : Measure (S i)) =
        ∫ x_i, (d₂ x_i : ℝ) * φ x_i ∂(μStar i : Measure (S i))
      simp_rw [hd₁_eq, hd₂_eq, add_mul, one_mul]
      have h1 : Integrable (fun x_i ↦ fDev i x_i * φ x_i) (μStar i : Measure (S i)) :=
        Integrable.of_bound ((hfDev_meas i).mul φ.continuous.measurable).aestronglyMeasurable
          (M * ‖φ‖) (Eventually.of_forall fun x_i ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hfDev_bdd i x_i) (Real.norm_eq_abs _ ▸ φ.norm_coe_le_norm x_i)
              (abs_nonneg _) hM_nonneg)
      have h2 := (φ.integrable (μStar i : Measure (S i))).const_mul M
      have h4 := (φ.integrable (μStar i : Measure (S i))).const_mul (VStar i)
      have h0 := φ.integrable (μStar i : Measure (S i))
      rw [integral_add (show Integrable (fun x_i ↦ fDev i x_i * φ x_i + M * φ x_i)
            (μStar i : Measure (S i)) from h1.add h2) h0,
        integral_add h1 h2,
        integral_add (show Integrable (fun x_i ↦ VStar i * φ x_i + M * φ x_i)
            (μStar i : Measure (S i)) from h4.add h2) h0,
        integral_add h4 h2,
        show ∫ x_i, fDev i x_i * φ x_i ∂(μStar i : Measure (S i)) =
            ∫ x_i, VStar i * φ x_i ∂(μStar i : Measure (S i)) by
          simp_rw [mul_comm _ (φ _)]; exact hcont_eq φ]
    have hdens_ae := (withDensity_eq_iff_of_sigmaFinite (μ := (μStar i : Measure (S i)))
      hd₁_meas.coe_nnreal_ennreal.aemeasurable
      measurable_const.coe_nnreal_ennreal.aemeasurable).mp hν_eq
    refine hdens_ae.mono fun x_i hx ↦ ?_
    have h1 : (d₁ x_i : ℝ) = (d₂ x_i : ℝ) := by exact_mod_cast ENNReal.coe_inj.mp hx
    rw [hd₁_eq x_i, hd₂_eq x_i] at h1; linarith
  let E : ∀ i, Set (S i) := fun i ↦ {x_i | fDev i x_i ≠ VStar i}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (measurableSet_eq_fun (hfDev_meas i) measurable_const).compl
  have hE_null : ∀ i, (μStar i : Measure (S i)) (E i) = 0 := fun i ↦ by
    have h := hfDev_ae_eq i; rw [EventuallyEq, ae_iff] at h; exact h
  choose sMin hsMin_meas hsMin_mem hsMin_min using fun k : ι ↦ exists_measurable_argmin_coord hQ k
  let D : ι → Set (∀ j, S j) := fun k ↦ {x | x k ∈ E k ∧ ∀ j, j ≠ k → x j ∉ E j}
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ by
    rw [(by ext x; simp [D] : D k = ((fun x : ∀ j, S j ↦ x k) ⁻¹' E k) ∩
      ⋂ j, ⋂ (_ : j ≠ k), ((fun x : ∀ j, S j ↦ x j) ⁻¹' E j)ᶜ)]
    exact ((measurable_pi_apply k) (hE_meas k)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        ((measurable_pi_apply j) (hE_meas j)).compl)
  have hD_disj : Pairwise fun k₁ k₂ ↦ Disjoint (D k₁) (D k₂) := fun _ k₂ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 k₂ hne.symm hx₂.1
  let U : Set (∀ j, S j) := ⋃ k : ι, D k
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hD_meas
  let r : ι → (∀ j, S j) → ℝ := fun i x ↦
    U.piecewise (fun y ↦ ∑ k : ι, (D k).indicator (fun z ↦ sMin k z i) y) (r₁ i) x
  have hr_meas : ∀ i, Measurable (r i) := fun i ↦
    (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply i).comp (hsMin_meas k)).indicator (hD_meas k)).piecewise
      hU_meas (hr₁_meas i)
  have hr_mem : ∀ x, (fun i ↦ r i x) ∈ Q x := fun x ↦ by
    by_cases hxU : x ∈ U
    · obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp hxU
      have heq : (fun i ↦ r i x) = sMin k₀ x := by
        funext i; dsimp only [r]
        rw [Set.piecewise_eq_of_mem _ _ _ hxU, Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hxk₀ _
        · intro k _ hkne
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hkne.symm) hxk₀) _
        · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
      rw [heq]; exact hsMin_mem k₀ x
    · exact (funext fun i ↦ Set.piecewise_eq_of_notMem _ _ _ hxU :
        (fun i ↦ r i x) = fun i ↦ r₁ i x) ▸ hr₁_mem x
  have hr_bdd : ∀ i x, |r i x| ≤ M := fun i x ↦ hQ.bound x (hr_mem x) i
  have hU_null : ρStar U = 0 := by
    refine measure_mono_null (Set.iUnion_mono fun k _ hx ↦ hx.1 :
      U ⊆ ⋃ k : ι, (fun x : ∀ j, S j ↦ x k) ⁻¹' E k) (measure_iUnion_null fun k ↦ ?_)
    have hmp := measurePreserving_eval (fun j ↦ (μStar j : Measure (S j))) k
    change (Measure.pi fun j ↦ (μStar j : Measure (S j))) ((fun x : ∀ j, S j ↦ x k) ⁻¹' E k) = 0
    rw [← Measure.map_apply (measurable_pi_apply k) (hE_meas k), hmp.map_eq, hE_null k]
  have hr_eq_VStar : ∀ i, mixedExtension r i μStar = VStar i := fun i ↦ by
    rw [← hr₁_eq_VStar i, mixedExtension_def, mixedExtension_def]
    exact integral_congr_ae
      ((ae_notMem_of_measure_eq_zero hU_null).mono fun x hx ↦ Set.piecewise_eq_of_notMem _ _ _ hx)
  refine ⟨r, μStar, ?_⟩
  rw [isMixedSharingRuleSolution_iff]; refine ⟨⟨hr_meas, hr_mem⟩, ?_⟩
  rw [isNashEquilibrium_mixedExtension_iff_forall_pure hr_meas hr_bdd]; intro i x_i
  rw [mixedExtension_update_diracProba_eq_integral (hr_meas i) μStar x_i, hr_eq_VStar i]
  let ρNeg : Measure (opponentSpace S i) := (opponentMixedMeasure i μStar : Measure _)
  have hE_neg_null : ρNeg (⋃ j : {j // j ≠ i}, {x_neg | x_neg j ∈ E j.1}) = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    dsimp only [ρNeg]; rw [opponentMixedMeasure_def, ProbabilityMeasure.toMeasure_pi]
    have hmp := measurePreserving_eval (fun k : {k // k ≠ i} ↦ (μStar k.1 : Measure (S k.1))) j
    change (Measure.pi fun k : {k // k ≠ i} ↦ (μStar k.1 : Measure (S k.1)))
      ((fun x_neg : opponentSpace S i ↦ x_neg j) ⁻¹' E j.1) = 0
    rw [← Measure.map_apply (measurable_pi_apply j) (hE_meas j.1), hmp.map_eq, hE_null j.1]
  have hae_good_neg : ∀ᵐ x_neg ∂ρNeg, ∀ j : {j // j ≠ i}, x_neg j ∉ E j.1 :=
    (ae_notMem_of_measure_eq_zero hE_neg_null).mono fun _ hx j hxj ↦
      hx (Set.mem_iUnion.mpr ⟨j, hxj⟩)
  by_cases hxi : x_i ∈ E i
  · have hae_fib : (fun x_neg ↦ r i (combineStrategy i x_i x_neg)) =ᵐ[ρNeg] fibInf Q i x_i := by
      refine hae_good_neg.mono fun x_neg hgood ↦ ?_
      have hxD : combineStrategy i x_i x_neg ∈ D i :=
        ⟨by simpa [combineStrategy_self] using hxi, fun j hji ↦ by
          simpa [combineStrategy_of_ne hji] using hgood ⟨j, hji⟩⟩
      have hr_val : r i (combineStrategy i x_i x_neg) = sMin i (combineStrategy i x_i x_neg) i := by
        dsimp only [r]
        rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_iUnion.mpr ⟨i, hxD⟩), Finset.sum_eq_single i]
        · exact Set.indicator_of_mem hxD _
        · intro k _ hkne
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hkne.symm) hxD) _
        · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
      dsimp only; rw [hr_val]
      exact le_antisymm (le_csInf ((hQ.nonempty _).image _)
          (by rintro _ ⟨w, hw, rfl⟩; exact hsMin_min i _ w hw))
        (fibInf_le_of_mem hQ i x_i x_neg (hsMin_mem i _))
    rw [integral_congr_ae hae_fib]
    let oppInfFunc : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ)) → ℝ := fun γ ↦
      ∫ x_neg, fibInf Q i x_i x_neg
        ∂(opponentMixedMeasure i (fun j ↦ γ.map (evalFst j)) : Measure (opponentSpace S i))
    let payFunc : ProbabilityMeasure ((∀ j, S j) × (ι → ℝ)) → ℝ := fun γ ↦
      ∫ p, clampCoord M i p ∂(γ : Measure ((∀ j, S j) × (ι → ℝ)))
    have hopp_lsc : LowerSemicontinuous oppInfFunc :=
      (lowerSemicontinuous_integral_of_lowerSemicontinuous
        (lowerSemicontinuous_fibInf hQ i x_i) (abs_fibInf_le hQ i x_i)).comp
        ((continuous_opponentMixedMeasure i).comp
          (continuous_pi fun j ↦ ProbabilityMeasure.continuous_map (continuous_evalFst j)))
    have hpay_cont : Continuous payFunc :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (BoundedContinuousFunction.ofNormedAddCommGroup (clampCoord M i) (continuous_clampCoord M i)
          M (fun p ↦ Real.norm_eq_abs _ ▸ abs_clampCoord_le hM_nonneg i p))
    let g_xi : FinGrid ι S :=
      ⟨Function.update (fun k ↦ ({Classical.arbitrary (S k)} : Finset (S k))) i {x_i},
        fun j ↦ by rcases eq_or_ne j i with rfl | hji <;> simp [*, Finset.singleton_nonempty]⟩
    have hsub_C : C g_xi ⊆ {γ | oppInfFunc γ ≤ payFunc γ} := by
      refine closure_minimal ?_ (by
        rw [show {γ | oppInfFunc γ ≤ payFunc γ} =
          (fun γ ↦ oppInfFunc γ - payFunc γ) ⁻¹' Set.Iic 0 by ext γ; simp]
        exact (by convert hopp_lsc.add hpay_cont.neg.lowerSemicontinuous :
          LowerSemicontinuous fun γ ↦ oppInfFunc γ - payFunc γ).isClosed_preimage 0)
      rintro _ ⟨g', hF, rfl⟩; rw [Set.mem_ofPred_eq]
      have hμ_eq : (fun j ↦ (γg g').map (evalFst j)) = μg g' :=
        funext fun j ↦ marginal_eval_eq_of_fst_eq_pi (hγg_fst g') j
      have hpay_eq : payFunc (γg g') = ∫ p, p.2 i ∂(γg g' : Measure ((∀ j, S j) × (ι → ℝ))) :=
        integral_congr_ae (clamp_ae_eq_of_measure_graph_eq_one hQ hG_meas (hγg_G g') i)
      dsimp only [oppInfFunc]; rw [hμ_eq, hpay_eq]
      exact hγg_dev g' i x_i (hF i (by simp [g_xi]))
    have hpayStar_eq : payFunc γStar = VStar i :=
      integral_congr_ae (clamp_ae_eq_of_measure_graph_eq_one hQ hG_meas hγStar_G i)
    simpa [oppInfFunc, hpayStar_eq] using hsub_C (Set.mem_iInter.mp hγStar g_xi)
  · have hae_r₁ : (fun x_neg ↦ r i (combineStrategy i x_i x_neg)) =ᵐ[ρNeg]
        fun x_neg ↦ r₁ i (combineStrategy i x_i x_neg) :=
      hae_good_neg.mono fun x_neg hgood ↦ Set.piecewise_eq_of_notMem _ _ _ (by
        rw [Set.mem_iUnion, not_exists]; intro k hkC
        rcases eq_or_ne k i with rfl | hki
        · apply hxi; simpa [combineStrategy_self] using hkC.1
        · apply hgood ⟨k, hki⟩; simpa [combineStrategy_of_ne hki] using hkC.1)
    rw [integral_congr_ae hae_r₁]
    exact (by simpa [E] using hxi : fDev i x_i = VStar i).le

/-- **Simon and Zame (1990) Corollary for Discontinuous Compact Metric Games**: every uniformly
bounded game $u$ on nonempty compact metrizable Borel spaces admits a Borel measurable sharing rule
$r$ of `payoffCorrespondence u` (which agrees with $u$ at every joint continuity point) and a
mixed-strategy Nash equilibrium $\mu$ of `mixedExtension r`. -/
theorem exists_isMixedSharingRuleSolution_payoffCorrespondence {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)] [∀ j, T2Space (S j)]
    [∀ j, Nonempty (S j)] [∀ j, SecondCountableTopology (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {M : ℝ} (hbdd : ∀ i x, |u i x| ≤ M) :
    ∃ (r : ι → (∀ j, S j) → ℝ) (μ : ∀ j, ProbabilityMeasure (S j)),
      IsMixedSharingRuleSolution (payoffCorrespondence u) r μ := by
  have : ∀ j, FirstCountableTopology (S j) := fun j ↦
    let _ := TopologicalSpace.metrizableSpace_of_t3_secondCountable (S j); inferInstance
  exact exists_isMixedSharingRuleSolution
    (isBoundedCompactConvexCorrespondence_payoffCorrespondence hbdd)

end SimonZameExistence

end GameTheory
