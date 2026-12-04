module

public import PaperLib.Topology.Category.BrownInverseLimit
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bing's Shrinking Criterion for Compact Near-Homeomorphisms

This module formalizes R. H. Bing's shrinking criterion characterizing near-homeomorphisms between
compact metric spaces, together with its inverse-limit consequences via Morton Brown's approximation
theorem and non-degenerate positive and negative witnesses on $[0, 1]$.

A continuous surjection $f \colon X \to Y$ between pseudo-metric spaces satisfies
`PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.IsBingShrinkable f` if for every
$\varepsilon > 0$ there is a self-homeomorphism $h \colon X \simeq_t X$ moving $f$-values by less
than $\varepsilon$ while shrinking every point-preimage $f^{-1}(y)$ to diameter strictly less than
$\varepsilon$. For compact metric spaces $X$ and metric spaces $Y$, Bing's shrinking criterion shows
that `Topology.IsNearHomeomorph f ↔ IsBingShrinkable f`.

All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.IsBingShrinkable`: Bing's shrinking property
  for maps between pseudo-metric spaces, with `isBingShrinkable_iff` and diameter equivalence
  `isBingShrinkable_iff_diam`.

## Main results

* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.isBingShrinkable_of_isNearHomeomorph`: every
  near-homeomorphism from a compact pseudo-metric space to a metric space is Bing-shrinkable.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.isNearHomeomorph_of_isBingShrinkable`: Bing's
  shrinking criterion via the Baire category theorem in $C(X, Y)$.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.isNearHomeomorph_iff_isBingShrinkable`:
  equivalence between near-homeomorphisms and Bing-shrinkable maps on compact metric spaces.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.homeomorph_of_isBingShrinkable` and
  `nonempty_homeomorph_of_cofinal_isBingShrinkable`: inverse-limit stability corollaries for
  Bing-shrinkable bonding maps.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.collapseMiddleThirdIcc`,
  `isBingShrinkable_collapseMiddleThirdIcc`, and `not_isBingShrinkable_tentIcc`: nontrivial
  positive and negative witnesses on $[0, 1]$.

## References

* R. H. Bing, *A homeomorphism between the 3-sphere and the sum of two solid horned spheres*,
  Ann. of Math. 56 (1952), 354–362.
* M. Brown, *Some applications of an approximation theorem for inverse limits*, Proc. Amer. Math.
  Soc. 11 (1960), 478–483.
-/

public section

universe u v

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

open Filter Topology

section Definition

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f \colon X \to Y$ between pseudo-metric spaces is *Bing-shrinkable* if it is continuous,
surjective, and for every $\varepsilon > 0$ admits a self-homeomorphism $h \colon X \simeq_t X$
moving $f$-images by less than $\varepsilon$ while shrinking every fiber of $f$ to pairwise
distance strictly less than $\varepsilon$. -/
def IsBingShrinkable (f : X → Y) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
    ∀ ε : ℝ, 0 < ε → ∃ h : X ≃ₜ X,
      (∀ x : X, dist (f (h x)) (f x) < ε) ∧
      (∀ x₁ x₂ : X, f x₁ = f x₂ → dist (h x₁) (h x₂) < ε)

/-- Definitional unfolding of `IsBingShrinkable`. -/
lemma isBingShrinkable_def (f : X → Y) :
    IsBingShrinkable f =
      (Continuous f ∧ Function.Surjective f ∧
        ∀ ε : ℝ, 0 < ε → ∃ h : X ≃ₜ X,
          (∀ x : X, dist (f (h x)) (f x) < ε) ∧
          (∀ x₁ x₂ : X, f x₁ = f x₂ → dist (h x₁) (h x₂) < ε)) := by
  rfl

/-- Characterization of `IsBingShrinkable`. -/
lemma isBingShrinkable_iff {f : X → Y} :
    IsBingShrinkable f ↔
      Continuous f ∧ Function.Surjective f ∧
        ∀ ε : ℝ, 0 < ε → ∃ h : X ≃ₜ X,
          (∀ x : X, dist (f (h x)) (f x) < ε) ∧
          (∀ x₁ x₂ : X, f x₁ = f x₂ → dist (h x₁) (h x₂) < ε) := by
  exact Iff.rfl

/-- A Bing-shrinkable map is continuous. -/
theorem IsBingShrinkable.continuous {f : X → Y} (hf : IsBingShrinkable f) : Continuous f :=
  hf.1

/-- A Bing-shrinkable map is surjective. -/
theorem IsBingShrinkable.surjective {f : X → Y} (hf : IsBingShrinkable f) :
    Function.Surjective f :=
  hf.2.1

/-- A Bing-shrinkable map admits an $\varepsilon$-shrinking self-homeomorphism for every
$\varepsilon > 0$. -/
theorem IsBingShrinkable.exists_homeomorph {f : X → Y} (hf : IsBingShrinkable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X,
      (∀ x : X, dist (f (h x)) (f x) < ε) ∧
      (∀ x₁ x₂ : X, f x₁ = f x₂ → dist (h x₁) (h x₂) < ε) :=
  hf.2.2 ε hε

/-- Bing-shrinkability is invariant under pointwise equality of functions. -/
theorem IsBingShrinkable.congr {f g : X → Y} (hf : IsBingShrinkable f) (hfg : ∀ x, f x = g x) :
    IsBingShrinkable g := by
  have heq : f = g := funext hfg
  subst heq
  exact hf

/-- Every homeomorphism between pseudo-metric spaces is Bing-shrinkable. -/
theorem isBingShrinkable_of_homeomorph (e : X ≃ₜ Y) : IsBingShrinkable e := by
  refine ⟨e.continuous, e.surjective, fun ε hε ↦ ⟨Homeomorph.refl X, ?_, ?_⟩⟩
  · intro x
    simpa using hε
  · intro x₁ x₂ hx
    have hEq : x₁ = x₂ := e.injective hx
    subst hEq
    simpa using hε

/-- The identity map on a pseudo-metric space is Bing-shrinkable. -/
theorem isBingShrinkable_id : IsBingShrinkable (id : X → X) :=
  isBingShrinkable_of_homeomorph (Homeomorph.refl X)

/-- On a compact pseudo-metric domain, Bing-shrinkability is equivalent to shrinking the metric
diameter `Metric.diam (h '' (f ⁻¹' {y}))` of every fiber strictly below $\varepsilon$. -/
theorem isBingShrinkable_iff_diam [CompactSpace X] {f : X → Y} :
    IsBingShrinkable f ↔
      Continuous f ∧ Function.Surjective f ∧
        ∀ ε : ℝ, 0 < ε → ∃ h : X ≃ₜ X,
          (∀ x : X, dist (f (h x)) (f x) < ε) ∧
          (∀ y : Y, Metric.diam (h '' (f ⁻¹' {y})) < ε) := by
  constructor
  · rintro ⟨hcont, hsurj, hshrink⟩
    refine ⟨hcont, hsurj, fun ε hε ↦ ?_⟩
    obtain ⟨h, hmove, hfib⟩ := hshrink (ε / 2) (half_pos hε)
    refine ⟨h, fun x ↦ (hmove x).trans (half_lt_self hε), fun y ↦ ?_⟩
    have hdiam : Metric.diam (h '' (f ⁻¹' {y})) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hε)) ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      exact le_of_lt (hfib x₁ x₂ (hx₁.trans hx₂.symm))
    exact lt_of_le_of_lt hdiam (half_lt_self hε)
  · rintro ⟨hcont, hsurj, hdiam⟩
    refine ⟨hcont, hsurj, fun ε hε ↦ ?_⟩
    obtain ⟨h, hmove, hfib⟩ := hdiam ε hε
    refine ⟨h, hmove, fun x₁ x₂ hx ↦ ?_⟩
    have hbdd : Bornology.IsBounded (h '' (f ⁻¹' {f x₁})) :=
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    have hmem₁ : h x₁ ∈ h '' (f ⁻¹' {f x₁}) := ⟨x₁, rfl, rfl⟩
    have hmem₂ : h x₂ ∈ h '' (f ⁻¹' {f x₁}) := ⟨x₂, hx.symm, rfl⟩
    exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbdd hmem₁ hmem₂) (hfib (f x₁))

end Definition

section Forward

/-- Every near-homeomorphism from a compact pseudo-metric space to a metric space is
Bing-shrinkable. -/
theorem isBingShrinkable_of_isNearHomeomorph {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Topology.IsNearHomeomorph f) : IsBingShrinkable f := by
  refine ⟨hf.continuous, hf.surjective, fun ε hε ↦ ?_⟩
  obtain ⟨e₁, he₁⟩ := hf.exists_homeomorph_dist_lt (by linarith : 0 < ε / 3)
  have hYcomp : CompactSpace Y := e₁.compactSpace
  have huc : UniformContinuous e₁.symm :=
    CompactSpace.uniformContinuous_of_continuous e₁.symm.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have hη : 0 < min (ε / 3) (δ / 2) := lt_min (by linarith) (half_pos hδ)
  obtain ⟨e₂, he₂⟩ := hf.exists_homeomorph_dist_lt hη
  refine ⟨e₂.trans e₁.symm, ?_, ?_⟩
  · intro x
    have h1 : dist (f (e₁.symm (e₂ x))) (e₁ (e₁.symm (e₂ x))) < ε / 3 := by
      rw [dist_comm]
      exact he₁ (e₁.symm (e₂ x))
    have h2 : dist (e₂ x) (f x) < ε / 3 :=
      lt_of_lt_of_le (he₂ x) (min_le_left _ _)
    calc
      dist (f (e₁.symm (e₂ x))) (f x)
          ≤ dist (f (e₁.symm (e₂ x))) (e₁ (e₁.symm (e₂ x))) +
              dist (e₁ (e₁.symm (e₂ x))) (f x) := dist_triangle _ _ _
      _ = dist (f (e₁.symm (e₂ x))) (e₁ (e₁.symm (e₂ x))) + dist (e₂ x) (f x) := by
            rw [e₁.apply_symm_apply]
      _ < ε / 3 + ε / 3 := add_lt_add h1 h2
      _ < ε := by linarith
  · intro x₁ x₂ hfx
    have hdist : dist (e₂ x₁) (e₂ x₂) < δ := by
      have h1 : dist (e₂ x₁) (f x₁) < δ / 2 :=
        lt_of_lt_of_le (he₂ x₁) (min_le_right _ _)
      have h2 : dist (f x₁) (e₂ x₂) < δ / 2 := by
        rw [hfx, dist_comm]
        exact lt_of_lt_of_le (he₂ x₂) (min_le_right _ _)
      calc
        dist (e₂ x₁) (e₂ x₂) ≤ dist (e₂ x₁) (f x₁) + dist (f x₁) (e₂ x₂) :=
          dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    exact (hδ_uc hdist).trans (half_lt_self hε)

end Forward

section Backward

/-- The set of continuous maps whose point-preimages have pairwise distance strictly below `r`
is open in `C(X, Y)` when `X` is compact. -/
private theorem isOpen_fiber_dist_lt {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [CompactSpace X] [MetricSpace Y] (r : ℝ) :
    IsOpen {g : C(X, Y) | ∀ x₁ x₂ : X, g x₁ = g x₂ → dist x₁ x₂ < r} := by
  rw [Metric.isOpen_iff]
  intro g hg
  let K : Set (X × X) := {p : X × X | r ≤ dist p.1 p.2}
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hK_compact : IsCompact K := hK_closed.isCompact
  by_cases hKne : K.Nonempty
  · have hφ_cont : Continuous fun p : X × X ↦ dist (g p.1) (g p.2) :=
      (g.continuous.comp continuous_fst).dist (g.continuous.comp continuous_snd)
    obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_compact.exists_isMinOn hKne hφ_cont.continuousOn
    have hm_pos : 0 < dist (g p₀.1) (g p₀.2) := by
      refine dist_pos.mpr fun hEq ↦ ?_
      have hlt : dist p₀.1 p₀.2 < r := hg p₀.1 p₀.2 hEq
      exact not_lt_of_ge hp₀K hlt
    refine ⟨dist (g p₀.1) (g p₀.2) / 2, half_pos hm_pos, fun g' hg' x₁ x₂ hx ↦ ?_⟩
    by_contra hge
    have hmemK : (x₁, x₂) ∈ K := not_lt.mp hge
    have hmin : dist (g p₀.1) (g p₀.2) ≤ dist (g x₁) (g x₂) := hp₀min hmemK
    have hg'_lt : ∀ x : X, dist (g' x) (g x) < dist (g p₀.1) (g p₀.2) / 2 :=
      (ContinuousMap.dist_lt_iff (half_pos hm_pos)).mp (Metric.mem_ball.mp hg')
    have htri : dist (g x₁) (g x₂) ≤ dist (g x₁) (g' x₁) + dist (g' x₂) (g x₂) := by
      calc
        dist (g x₁) (g x₂) ≤ dist (g x₁) (g' x₁) + dist (g' x₁) (g x₂) := dist_triangle _ _ _
        _ = dist (g x₁) (g' x₁) + dist (g' x₂) (g x₂) := by rw [hx]
    have h1 : dist (g x₁) (g' x₁) < dist (g p₀.1) (g p₀.2) / 2 := by
      rw [dist_comm]; exact hg'_lt x₁
    have h2 : dist (g' x₂) (g x₂) < dist (g p₀.1) (g p₀.2) / 2 := hg'_lt x₂
    linarith
  · refine ⟨1, zero_lt_one, fun g' _ x₁ x₂ _ ↦ ?_⟩
    by_contra hge
    exact hKne ⟨(x₁, x₂), not_lt.mp hge⟩

/-- Every continuous map in the uniform closure of `{f ∘ h | h : X ≃ₜ X}` is surjective when `X`
is compact and `f` is surjective. -/
private theorem surjective_of_mem_closure_comp_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hsurj : Function.Surjective f)
    {g : C(X, Y)}
    (hg : g ∈ closure {q : C(X, Y) | ∃ h : X ≃ₜ X, ∀ x : X, q x = f (h x)}) :
    Function.Surjective g := by
  intro y
  by_contra hy
  have hclosed : IsClosed (Set.range g) := (isCompact_range g.continuous).isClosed
  have hopen : IsOpen (Set.range g)ᶜ := hclosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen y hy
  obtain ⟨q, ⟨h, hq⟩, hdist⟩ := Metric.mem_closure_iff.mp hg r hr
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hgx_lt : dist (g (h.symm x₀)) (q (h.symm x₀)) < r :=
    (ContinuousMap.dist_lt_iff hr).mp hdist (h.symm x₀)
  have hqval : q (h.symm x₀) = y := by
    rw [hq, h.apply_symm_apply, hx₀]
  rw [hqval] at hgx_lt
  have hmem : g (h.symm x₀) ∈ Metric.ball y r := by
    simpa [Metric.mem_ball, dist_comm] using hgx_lt
  exact hball hmem ⟨h.symm x₀, rfl⟩

/-- Bing's shrinking criterion: every Bing-shrinkable map from a compact metric space to a metric
space is a near-homeomorphism. -/
theorem isNearHomeomorph_of_isBingShrinkable {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsBingShrinkable f) : Topology.IsNearHomeomorph f := by
  have hcont : Continuous f := hf.continuous
  have hsurj : Function.Surjective f := hf.surjective
  have hYcomp : CompactSpace Y :=
    isCompact_univ_iff.mp (hsurj.range_eq ▸ isCompact_range hcont)
  have hYcomplete : CompleteSpace Y :=
    completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  let S : Set C(X, Y) := {q : C(X, Y) | ∃ h : X ≃ₜ X, ∀ x : X, q x = f (h x)}
  let M : Set C(X, Y) := closure S
  have hM_complete : CompleteSpace M := isClosed_closure.isComplete.completeSpace_coe
  let U : ℕ → Set M := fun n ↦
    {g : M | ∀ x₁ x₂ : X, g.1 x₁ = g.1 x₂ → dist x₁ x₂ < 1 / ((n : ℝ) + 1)}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    (isOpen_fiber_dist_lt (1 / ((n : ℝ) + 1))).preimage continuous_subtype_val
  have hU_dense : ∀ n : ℕ, Dense (U n) := by
    intro n
    rw [Metric.dense_iff]
    intro g₀ η hη
    obtain ⟨g₁, ⟨h₁, hg₁⟩, hdist₁⟩ := Metric.mem_closure_iff.mp g₀.2 (η / 2) (half_pos hη)
    have huc : UniformContinuous h₁.symm :=
      CompactSpace.uniformContinuous_of_continuous h₁.symm.continuous
    have hr_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (1 / ((n : ℝ) + 1)) hr_pos
    have hε : 0 < min (η / 2) δ := lt_min (half_pos hη) hδ
    obtain ⟨h₂, h₂_move, h₂_shrink⟩ := hf.exists_homeomorph hε
    let h : X ≃ₜ X := h₁.trans h₂.symm
    let gC : C(X, Y) := ⟨fun x ↦ f (h x), hcont.comp h.continuous⟩
    have hgC_mem : gC ∈ M := subset_closure ⟨h, fun _ ↦ rfl⟩
    let g : M := ⟨gC, hgC_mem⟩
    refine ⟨g, ?_, ?_⟩
    · rw [Metric.mem_ball]
      have hdist₂ : dist gC g₁ < η / 2 := by
        rw [ContinuousMap.dist_lt_iff (half_pos hη)]
        intro x
        have hz : dist (f (h₂ (h₂.symm (h₁ x)))) (f (h₂.symm (h₁ x))) < η / 2 :=
          lt_of_lt_of_le (h₂_move (h₂.symm (h₁ x))) (min_le_left _ _)
        rw [h₂.apply_symm_apply, dist_comm] at hz
        simpa [gC, h, hg₁ x] using hz
      have hdist₁' : dist g₁ g₀.1 < η / 2 := by
        rw [dist_comm]; exact hdist₁
      calc
        dist g g₀ = dist gC g₀.1 := rfl
        _ ≤ dist gC g₁ + dist g₁ g₀.1 := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add hdist₂ hdist₁'
        _ = η := add_halves η
    · intro x₁ x₂ hx
      have hsh : dist (h₁ x₁) (h₁ x₂) < δ := by
        have hlt := h₂_shrink (h₂.symm (h₁ x₁)) (h₂.symm (h₁ x₂)) hx
        rw [h₂.apply_symm_apply, h₂.apply_symm_apply] at hlt
        exact lt_of_lt_of_le hlt (min_le_right _ _)
      have hback := hδ_uc hsh
      simpa [h₁.symm_apply_apply] using hback
  have hInter_dense : Dense (⋂ n : ℕ, U n) :=
    dense_iInter_of_isOpen_nat hU_open hU_dense
  rw [Topology.isNearHomeomorph_iff]
  refine ⟨hcont, fun ε hε ↦ ?_⟩
  let fC : C(X, Y) := ⟨f, hcont⟩
  let fM : M := ⟨fC, subset_closure ⟨Homeomorph.refl X, fun _ ↦ rfl⟩⟩
  obtain ⟨g, hg_ball, hg_inter⟩ := Metric.dense_iff.mp hInter_dense fM ε hε
  have hg_inj : Function.Injective g.1 := by
    intro x₁ x₂ hx
    by_contra hne
    have hpos : 0 < dist x₁ x₂ := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hlt : dist x₁ x₂ < 1 / ((n : ℝ) + 1) :=
      (Set.mem_iInter.mp hg_inter n) x₁ x₂ hx
    linarith
  have hg_surj : Function.Surjective g.1 :=
    surjective_of_mem_closure_comp_homeomorph hsurj g.2
  let e : X ≃ₜ Y :=
    g.1.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g.1 ⟨hg_inj, hg_surj⟩)
  refine ⟨e, fun x ↦ ?_⟩
  have hdist_lt : dist g.1 fC < ε := Metric.mem_ball.mp hg_ball
  exact (ContinuousMap.dist_lt_iff hε).mp hdist_lt x

/-- Bing's shrinking criterion equivalence: on a compact metric domain with metric codomain, a map
is a near-homeomorphism if and only if it is Bing-shrinkable. -/
theorem isNearHomeomorph_iff_isBingShrinkable {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] {f : X → Y} :
    Topology.IsNearHomeomorph f ↔ IsBingShrinkable f :=
  ⟨isBingShrinkable_of_isNearHomeomorph, isNearHomeomorph_of_isBingShrinkable⟩

end Backward

section InverseLimits

/-- If every bonding map in a sequential inverse system on a compact metric space `K` is
Bing-shrinkable, then the inverse limit is homeomorphic to `K` and every coordinate projection is
a near-homeomorphism after composing with the homeomorphism. -/
theorem exists_homeomorph_and_proj_isNearHomeomorph_of_isBingShrinkable
    {K : Type u} [MetricSpace K] [CompactSpace K]
    {f : ℕ → K → K} (hf : ∀ n : ℕ, IsBingShrinkable (f n)) :
    ∃ Φ : Topology.InverseLimit { obj := fun _ ↦ K, bond := f } ≃ₜ K,
      ∀ m : ℕ, Topology.IsNearHomeomorph
        (Topology.InverseLimit.proj { obj := fun _ ↦ K, bond := f } m ∘ Φ.symm) :=
  Topology.InverseLimit.exists_homeomorph_and_proj_isNearHomeomorph
    (fun n ↦ isNearHomeomorph_of_isBingShrinkable (hf n))

/-- An inverse sequence of Bing-shrinkable self-maps of a compact metric space `K` has inverse
limit homeomorphic to `K`. -/
theorem homeomorph_of_isBingShrinkable
    {K : Type u} [MetricSpace K] [CompactSpace K]
    {f : ℕ → K → K} (hf : ∀ n : ℕ, IsBingShrinkable (f n)) :
    Nonempty (Topology.InverseLimit { obj := fun _ ↦ K, bond := f } ≃ₜ K) :=
  Topology.InverseLimit.homeomorph_of_isNearHomeomorph
    (fun n ↦ isNearHomeomorph_of_isBingShrinkable (hf n))

/-- A sequential inverse system whose levels are homeomorphic to a compact metric space `K` via
maps conjugating each bonding map to a Bing-shrinkable self-map of `K` has inverse limit
homeomorphic to `K`. -/
theorem exists_homeomorph_of_isBingShrinkable_conj
    (D : Topology.InverseSeq.{u}) [∀ n, TopologicalSpace (D.obj n)]
    {K : Type v} [MetricSpace K] [CompactSpace K]
    (e : ∀ n : ℕ, D.obj n ≃ₜ K)
    (hbing : ∀ n : ℕ, IsBingShrinkable (e n ∘ D.bond n ∘ (e (n + 1)).symm)) :
    ∃ Ψ : Topology.InverseLimit D ≃ₜ K,
      ∀ m : ℕ, Topology.IsNearHomeomorph (e m ∘ Topology.InverseLimit.proj D m ∘ Ψ.symm) :=
  Topology.InverseLimit.exists_homeomorph_of_isNearHomeomorph_conj e
    (fun n ↦ isNearHomeomorph_of_isBingShrinkable (hbing n))

/-- A directed inverse system with a cofinal countable spine whose bonding maps conjugate to
Bing-shrinkable self-maps of a compact metric space `K` has directed inverse limit homeomorphic to
`K`. -/
theorem nonempty_homeomorph_of_cofinal_isBingShrinkable
    {Γ : Type*} [Preorder Γ]
    {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)]
    {φ : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hφ_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      φ (h₁₂.trans h₂₃) x = φ h₁₂ (φ h₂₃ x))
    (hφ_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (φ h))
    {u : ℕ → Γ} (hu_mono : Monotone u) (hu_cof : ∀ γ : Γ, ∃ n : ℕ, γ ≤ u n)
    {K : Type*} [MetricSpace K] [CompactSpace K]
    (e : ∀ n : ℕ, P (u n) ≃ₜ K)
    (hbing : ∀ n : ℕ,
      IsBingShrinkable (e n ∘ φ (hu_mono (Nat.le_succ n)) ∘ (e (n + 1)).symm)) :
    Nonempty (Topology.DirectedInverseLimit P φ ≃ₜ K) :=
  Topology.DirectedInverseLimit.nonempty_homeomorph_of_cofinal_isNearHomeomorph
    hφ_comp hφ_cont hu_mono hu_cof e
    (fun n ↦ isNearHomeomorph_of_isBingShrinkable (hbing n))

end InverseLimits

section Witnesses

/-- The continuous surjection $[0, 1] \to [0, 1]$ collapsing the middle third $[1/3, 2/3]$ to
$1/2$ and scaling $[0, 1/3]$ and $[2/3, 1]$ affinely onto $[0, 1/2]$ and $[1/2, 1]$. -/
noncomputable def collapseMiddleThirdIcc (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min ((3 / 2 : ℝ) * t.1) (max (1 / 2) ((3 / 2) * t.1 - 1 / 2)),
    le_min (by linarith [t.2.1]) (le_trans (by norm_num) (le_max_left _ _)),
    le_trans (min_le_right _ _) (max_le (by norm_num) (by linarith [t.2.2]))⟩

/-- Underlying real value of `collapseMiddleThirdIcc`. -/
lemma collapseMiddleThirdIcc_coe (t : Set.Icc (0 : ℝ) 1) :
    (collapseMiddleThirdIcc t : ℝ) =
      min ((3 / 2 : ℝ) * t.1) (max (1 / 2) ((3 / 2) * t.1 - 1 / 2)) := by
  rfl

/-- `collapseMiddleThirdIcc` is continuous. -/
@[fun_prop]
theorem continuous_collapseMiddleThirdIcc : Continuous collapseMiddleThirdIcc := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ (3 / 2 : ℝ) * t.1 :=
    continuous_const.mul continuous_subtype_val
  exact h1.min (continuous_const.max (h1.sub continuous_const))

/-- `collapseMiddleThirdIcc` is surjective. -/
theorem surjective_collapseMiddleThirdIcc : Function.Surjective collapseMiddleThirdIcc := by
  intro y
  by_cases hy : y.1 ≤ 1 / 2
  · refine ⟨⟨(2 / 3 : ℝ) * y.1, by linarith [y.2.1], by linarith [y.2.2]⟩, ?_⟩
    apply Subtype.ext
    rw [collapseMiddleThirdIcc_coe]
    have h1 : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * y.1) = y.1 := by ring
    rw [h1]
    have hmax : max (1 / 2 : ℝ) (y.1 - 1 / 2) = 1 / 2 := max_eq_left (by linarith)
    rw [hmax, min_eq_left hy]
  · refine ⟨⟨(2 / 3 : ℝ) * (y.1 + 1 / 2), by linarith [y.2.1], by linarith [y.2.2]⟩, ?_⟩
    apply Subtype.ext
    rw [collapseMiddleThirdIcc_coe]
    have h1 : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (y.1 + 1 / 2)) = y.1 + 1 / 2 := by ring
    have h2 : y.1 + 1 / 2 - 1 / 2 = y.1 := by ring
    rw [h1, h2]
    have hmax : max (1 / 2 : ℝ) y.1 = y.1 := max_eq_right (le_of_not_ge hy)
    rw [hmax, min_eq_right (by linarith)]

/-- `collapseMiddleThirdIcc` is not injective since it collapses `[1/3, 2/3]` to `1/2`. -/
theorem not_injective_collapseMiddleThirdIcc : ¬ Function.Injective collapseMiddleThirdIcc := by
  intro hinj
  let a : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩
  have hfab : collapseMiddleThirdIcc a = collapseMiddleThirdIcc b := by
    apply Subtype.ext
    norm_num [collapseMiddleThirdIcc_coe, a, b]
  have hab : a = b := hinj hfab
  have hval : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val hab
  norm_num at hval

/-- Continuous strictly increasing piecewise-linear function written as a positive combination of
monotone ramps, fixing `(-∞, 1/3 - η]` and `[2/3 + η, ∞)` pointwise while mapping `[1/3, 2/3]`
affinely onto `[1/2 - δ, 1/2 + δ]`. -/
private noncomputable def shrinkThirdFun (η δ x : ℝ) : ℝ :=
  (6 * δ) * x + (1 - 6 * δ) * min (1 / 3 - η) x +
    (1 - 6 * δ + (1 / 6 - δ) / η) * max 0 (min η (x - (1 / 3 - η))) +
    (1 - 6 * δ + (1 / 6 - δ) / η) * max 0 (min η (x - 2 / 3)) +
    (1 - 6 * δ) * max 0 (x - (2 / 3 + η))

private lemma shrinkThirdFun_continuous (η δ : ℝ) : Continuous (shrinkThirdFun η δ) := by
  unfold shrinkThirdFun
  fun_prop

private lemma shrinkThirdFun_strictMono {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 6) :
    StrictMono (shrinkThirdFun η δ) := by
  have hc₁ : 0 ≤ 1 - 6 * δ := by linarith
  have hc₂ : 0 ≤ 1 - 6 * δ + (1 / 6 - δ) / η :=
    add_nonneg hc₁ (div_nonneg (by linarith) (le_of_lt hη))
  have h0 : StrictMono fun x : ℝ ↦ (6 * δ) * x :=
    strictMono_mul_left_of_pos (by linarith)
  have h1 : Monotone fun x : ℝ ↦ (1 - 6 * δ) * min (1 / 3 - η) x :=
    (monotone_const.min monotone_id).const_mul hc₁
  have h2 : Monotone fun x : ℝ ↦
      (1 - 6 * δ + (1 / 6 - δ) / η) * max 0 (min η (x - (1 / 3 - η))) :=
    (monotone_const.max (monotone_const.min fun _ _ hab ↦ sub_le_sub_right hab _)).const_mul hc₂
  have h3 : Monotone fun x : ℝ ↦
      (1 - 6 * δ + (1 / 6 - δ) / η) * max 0 (min η (x - 2 / 3)) :=
    (monotone_const.max (monotone_const.min fun _ _ hab ↦ sub_le_sub_right hab _)).const_mul hc₂
  have h4 : Monotone fun x : ℝ ↦ (1 - 6 * δ) * max 0 (x - (2 / 3 + η)) :=
    (monotone_const.max fun _ _ hab ↦ sub_le_sub_right hab _).const_mul hc₁
  exact (((h0.add_monotone h1).add_monotone h2).add_monotone h3).add_monotone h4

private lemma shrinkThirdFun_eq_self_of_le {η δ x : ℝ} (hη : 0 < η) (hx : x ≤ 1 / 3 - η) :
    shrinkThirdFun η δ x = x := by
  unfold shrinkThirdFun
  rw [min_eq_right hx,
    max_eq_left (le_trans (min_le_right _ _) (by linarith)),
    max_eq_left (le_trans (min_le_right _ _) (by linarith)),
    max_eq_left (by linarith)]
  ring

private lemma shrinkThirdFun_eq_self_of_ge {η δ x : ℝ} (hη : 0 < η) (hx : 2 / 3 + η ≤ x) :
    shrinkThirdFun η δ x = x := by
  have hη_ne : η ≠ 0 := ne_of_gt hη
  unfold shrinkThirdFun
  rw [min_eq_left (by linarith),
    min_eq_left (by linarith), max_eq_right (le_of_lt hη),
    min_eq_left (by linarith), max_eq_right (le_of_lt hη),
    max_eq_right (by linarith)]
  field_simp [hη_ne]
  ring

private lemma shrinkThirdFun_one_third {η δ : ℝ} (hη : 0 < η) :
    shrinkThirdFun η δ (1 / 3) = 1 / 2 - δ := by
  have hη_ne : η ≠ 0 := ne_of_gt hη
  unfold shrinkThirdFun
  rw [min_eq_left (by linarith),
    min_eq_left (by linarith), max_eq_right (le_of_lt hη),
    max_eq_left (le_trans (min_le_right _ _) (by linarith)),
    max_eq_left (by linarith)]
  field_simp [hη_ne]
  ring

private lemma shrinkThirdFun_two_thirds {η δ : ℝ} (hη : 0 < η) :
    shrinkThirdFun η δ (2 / 3) = 1 / 2 + δ := by
  have hη_ne : η ≠ 0 := ne_of_gt hη
  unfold shrinkThirdFun
  rw [min_eq_left (by linarith),
    min_eq_left (by linarith), max_eq_right (le_of_lt hη),
    max_eq_left (le_trans (min_le_right _ _) (by linarith)),
    max_eq_left (by linarith)]
  field_simp [hη_ne]
  ring

/-- Direct proof that `collapseMiddleThirdIcc` is Bing-shrinkable. -/
theorem isBingShrinkable_collapseMiddleThirdIcc :
    IsBingShrinkable collapseMiddleThirdIcc := by
  refine ⟨continuous_collapseMiddleThirdIcc, surjective_collapseMiddleThirdIcc, fun ε hε ↦ ?_⟩
  let η : ℝ := min (1 / 6) (ε / 4)
  let δ : ℝ := min (1 / 6) (ε / 3)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le : η ≤ 1 / 6 := min_le_left _ _
  have hη_eps : η ≤ ε / 4 := min_le_right _ _
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 6 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 3 := min_le_right _ _
  have hcont : Continuous (shrinkThirdFun η δ) := shrinkThirdFun_continuous η δ
  have hsm : StrictMono (shrinkThirdFun η δ) := shrinkThirdFun_strictMono hη hδ hδ_le
  have h0 : shrinkThirdFun η δ 0 = 0 := shrinkThirdFun_eq_self_of_le hη (by linarith)
  have h1 : shrinkThirdFun η δ 1 = 1 := shrinkThirdFun_eq_self_of_ge hη (by linarith)
  have hL : shrinkThirdFun η δ (1 / 3 - η) = 1 / 3 - η :=
    shrinkThirdFun_eq_self_of_le hη le_rfl
  have hR : shrinkThirdFun η δ (2 / 3 + η) = 2 / 3 + η :=
    shrinkThirdFun_eq_self_of_ge hη le_rfl
  have hM1 : shrinkThirdFun η δ (1 / 3) = 1 / 2 - δ := shrinkThirdFun_one_third hη
  have hM2 : shrinkThirdFun η δ (2 / 3) = 1 / 2 + δ := shrinkThirdFun_two_thirds hη
  let φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨shrinkThirdFun η δ t.1,
      le_trans (le_of_eq h0.symm) (hsm.monotone t.2.1),
      le_trans (hsm.monotone t.2.2) (le_of_eq h1)⟩
  have hφ_cont : Continuous φ :=
    (hcont.comp continuous_subtype_val).subtype_mk _
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (hsm.injective (congrArg Subtype.val hab))
  have hφ_surj : Function.Surjective φ := by
    intro y
    have hmem : y.1 ∈ Set.Icc (shrinkThirdFun η δ 0) (shrinkThirdFun η δ 1) := by
      rw [h0, h1]; exact y.2
    obtain ⟨x, hxIcc, hxval⟩ :=
      intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn hmem
    exact ⟨⟨x, hxIcc⟩, Subtype.ext hxval⟩
  let h : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 :=
    hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  have hh_coe : ∀ t : Set.Icc (0 : ℝ) 1, (h t : ℝ) = shrinkThirdFun η δ t.1 := fun _ ↦ rfl
  refine ⟨h, ?_, ?_⟩
  · intro x
    rw [Subtype.dist_eq, Real.dist_eq]
    by_cases hxL : x.1 ≤ 1 / 3 - η
    · have hEq : h x = x := Subtype.ext (by rw [hh_coe]; exact shrinkThirdFun_eq_self_of_le hη hxL)
      rw [hEq, sub_self, abs_zero]
      exact hε
    · by_cases hxR : 2 / 3 + η ≤ x.1
      · have hEq : h x = x :=
          Subtype.ext (by rw [hh_coe]; exact shrinkThirdFun_eq_self_of_ge hη hxR)
        rw [hEq, sub_self, abs_zero]
        exact hε
      · have hx_lo : 1 / 3 - η ≤ x.1 := le_of_not_ge hxL
        have hx_hi : x.1 ≤ 2 / 3 + η := le_of_not_ge hxR
        have hhx_lo : 1 / 3 - η ≤ (h x : ℝ) := by
          rw [hh_coe, ← hL]; exact hsm.monotone hx_lo
        have hhx_hi : (h x : ℝ) ≤ 2 / 3 + η := by
          rw [hh_coe, ← hR]; exact hsm.monotone hx_hi
        have hband : ∀ z : Set.Icc (0 : ℝ) 1, 1 / 3 - η ≤ z.1 → z.1 ≤ 2 / 3 + η →
            1 / 2 - (3 / 2) * η ≤ (collapseMiddleThirdIcc z : ℝ) ∧
            (collapseMiddleThirdIcc z : ℝ) ≤ 1 / 2 + (3 / 2) * η := by
          intro z hz1 hz2
          rw [collapseMiddleThirdIcc_coe]
          refine ⟨le_min (by linarith) (le_trans (by linarith) (le_max_left _ _)),
            le_trans (min_le_right _ _) (max_le (by linarith) (by linarith))⟩
        have hfx := hband x hx_lo hx_hi
        have hfhx := hband (h x) hhx_lo hhx_hi
        rw [abs_lt]
        constructor <;> linarith
  · intro x₁ x₂ hfx
    rw [Subtype.dist_eq, Real.dist_eq]
    have hval_le : ∀ z : Set.Icc (0 : ℝ) 1, z.1 ≤ 1 / 3 →
        (collapseMiddleThirdIcc z : ℝ) = (3 / 2) * z.1 := by
      intro z hz
      rw [collapseMiddleThirdIcc_coe, max_eq_left (by linarith), min_eq_left (by linarith)]
    have hval_mid : ∀ z : Set.Icc (0 : ℝ) 1, 1 / 3 ≤ z.1 → z.1 ≤ 2 / 3 →
        (collapseMiddleThirdIcc z : ℝ) = 1 / 2 := by
      intro z hz1 hz2
      rw [collapseMiddleThirdIcc_coe, max_eq_left (by linarith), min_eq_right (by linarith)]
    have hval_ge : ∀ z : Set.Icc (0 : ℝ) 1, 2 / 3 ≤ z.1 →
        (collapseMiddleThirdIcc z : ℝ) = (3 / 2) * z.1 - 1 / 2 := by
      intro z hz
      rw [collapseMiddleThirdIcc_coe, max_eq_right (by linarith), min_eq_right (by linarith)]
    have hfx' : (collapseMiddleThirdIcc x₁ : ℝ) = (collapseMiddleThirdIcc x₂ : ℝ) :=
      congrArg Subtype.val hfx
    have hfib : x₁ = x₂ ∨ ((1 / 3 ≤ x₁.1 ∧ x₁.1 ≤ 2 / 3) ∧ (1 / 3 ≤ x₂.1 ∧ x₂.1 ≤ 2 / 3)) := by
      rcases lt_or_ge x₁.1 (1 / 3) with h1L | h1M
      · rcases lt_or_ge x₂.1 (1 / 3) with h2L | h2M
        · left; apply Subtype.ext
          rw [hval_le x₁ (le_of_lt h1L), hval_le x₂ (le_of_lt h2L)] at hfx'; linarith
        · rcases le_or_gt x₂.1 (2 / 3) with h2M' | h2R
          · rw [hval_le x₁ (le_of_lt h1L), hval_mid x₂ h2M h2M'] at hfx'; linarith
          · rw [hval_le x₁ (le_of_lt h1L), hval_ge x₂ (le_of_lt h2R)] at hfx'; linarith
      · rcases le_or_gt x₁.1 (2 / 3) with h1M' | h1R
        · rcases lt_or_ge x₂.1 (1 / 3) with h2L | h2M
          · rw [hval_mid x₁ h1M h1M', hval_le x₂ (le_of_lt h2L)] at hfx'; linarith
          · rcases le_or_gt x₂.1 (2 / 3) with h2M' | h2R
            · exact Or.inr ⟨⟨h1M, h1M'⟩, ⟨h2M, h2M'⟩⟩
            · rw [hval_mid x₁ h1M h1M', hval_ge x₂ (le_of_lt h2R)] at hfx'; linarith
        · rcases lt_or_ge x₂.1 (1 / 3) with h2L | h2M
          · rw [hval_ge x₁ (le_of_lt h1R), hval_le x₂ (le_of_lt h2L)] at hfx'; linarith
          · rcases le_or_gt x₂.1 (2 / 3) with h2M' | h2R
            · rw [hval_ge x₁ (le_of_lt h1R), hval_mid x₂ h2M h2M'] at hfx'; linarith
            · left; apply Subtype.ext
              rw [hval_ge x₁ (le_of_lt h1R), hval_ge x₂ (le_of_lt h2R)] at hfx'; linarith
    rcases hfib with rfl | ⟨hx₁, hx₂⟩
    · rw [sub_self, abs_zero]; exact hε
    · have hh₁_lo : 1 / 2 - δ ≤ (h x₁ : ℝ) := by rw [hh_coe, ← hM1]; exact hsm.monotone hx₁.1
      have hh₁_hi : (h x₁ : ℝ) ≤ 1 / 2 + δ := by rw [hh_coe, ← hM2]; exact hsm.monotone hx₁.2
      have hh₂_lo : 1 / 2 - δ ≤ (h x₂ : ℝ) := by rw [hh_coe, ← hM1]; exact hsm.monotone hx₂.1
      have hh₂_hi : (h x₂ : ℝ) ≤ 1 / 2 + δ := by rw [hh_coe, ← hM2]; exact hsm.monotone hx₂.2
      rw [abs_lt]
      constructor <;> linarith

/-- By Bing's shrinking criterion, `collapseMiddleThirdIcc` is a near-homeomorphism on $[0, 1]$. -/
theorem isNearHomeomorph_collapseMiddleThirdIcc :
    Topology.IsNearHomeomorph collapseMiddleThirdIcc :=
  isNearHomeomorph_of_isBingShrinkable isBingShrinkable_collapseMiddleThirdIcc

/-- The tent map on $[0, 1]$ is continuous and surjective, yet not Bing-shrinkable. -/
theorem not_isBingShrinkable_tentIcc : ¬ IsBingShrinkable Topology.tentIcc := by
  intro h
  exact Topology.not_isNearHomeomorph_tentIcc (isNearHomeomorph_of_isBingShrinkable h)

/-- The constant zero map on $[0, 1]$ is not Bing-shrinkable. -/
theorem not_isBingShrinkable_const_zero_Icc :
    ¬ IsBingShrinkable
      (fun _ : Set.Icc (0 : ℝ) 1 ↦ (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) := by
  intro h
  obtain ⟨x, hx⟩ := h.surjective ⟨1, zero_le_one, le_rfl⟩
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val hx
  norm_num at h01

/-- Non-degenerate positive and negative sharpness witness for `IsBingShrinkable` on $[0, 1]$:
there exists a non-injective Bing-shrinkable near-homeomorphism and a continuous surjection that is
not Bing-shrinkable. -/
theorem exists_isBingShrinkable_noninjective_and_not_isBingShrinkable_Icc :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
      (∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
        IsBingShrinkable f ∧ Topology.IsNearHomeomorph f ∧ ¬ Function.Injective f) ∧
      (∃ g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
        Continuous g ∧ Function.Surjective g ∧ ¬ IsBingShrinkable g) :=
  ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
    ⟨collapseMiddleThirdIcc, isBingShrinkable_collapseMiddleThirdIcc,
      isNearHomeomorph_collapseMiddleThirdIcc, not_injective_collapseMiddleThirdIcc⟩,
    ⟨Topology.tentIcc, Topology.continuous_tentIcc, Topology.surjective_tentIcc,
      not_isBingShrinkable_tentIcc⟩⟩

end Witnesses

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
