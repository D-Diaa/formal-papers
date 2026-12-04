module

public import PaperLib.Dynamics.Ergodic.NonlinearMarkovChain.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Extension of Uniformly Strictly Monotone Constant-Additive Operators

This module formalizes the infimal extension lemma for operators defined on a nonempty
constant-shift-invariant domain $\Omega \subseteq \mathbb{R}^X$ over a finite state space $X$.
Given $P : \Omega \to \mathbb{R}^X$ satisfying uniform strict monotonicity with parameter
$\varepsilon_0 > 0$ and constant additivity on $\Omega$, the infimal envelope
$$
  \bar{P} f(x) := \inf \bigl\{ P g(x) - \varepsilon_0 (g(x) - f(x)) :
    g \in \Omega,\, f \le g \bigr\}
$$
agrees with $P$ on $\Omega$, is finite everywhere on $\mathbb{R}^X$, and satisfies global uniform
strict monotonicity with the same parameter $\varepsilon_0$ as well as global constant additivity.
Consequently, $\bar{P}$ is a global discrete-time nonlinear Markov chain on $\mathbb{R}^X$.

We also establish the automatic bound $\varepsilon_0 \le 1$ when $X$ and $\Omega$ are nonempty,
and provide a formal counterexample showing that nonemptiness of $\Omega$ cannot be dropped when
$\varepsilon_0 > 1$.

## Main declarations

- `PaperLib.Dynamics.nlmcInfExtension`: infimal extension $\bar{P}$ from $\Omega$ to
  $X \to \mathbb{R}$.
- `PaperLib.Dynamics.upper_mem_shiftInvariant`: every $f : X \to \mathbb{R}$ is dominated in a
  nonempty shift-invariant set $\Omega$ when $X$ is finite.
- `PaperLib.Dynamics.bddBelow_nlmcInfExtension_set`: the defining set of $\bar{P} f(x)$ is
  bounded below on a finite state space.
- `PaperLib.Dynamics.eqOn_nlmcInfExtension`: $\bar{P}$ agrees with $P$ on $\Omega$.
- `PaperLib.Dynamics.isUniformStrictMonoWith_nlmcInfExtension`: $\bar{P}$ satisfies global
  uniform strict monotonicity with parameter $\varepsilon_0$.
- `PaperLib.Dynamics.isConstAdditive_nlmcInfExtension`: $\bar{P}$ satisfies global constant
  additivity.
- `PaperLib.Dynamics.isNonlinearMarkovChain_nlmcInfExtension`: $\bar{P}$ is a global nonlinear
  Markov chain on $X \to \mathbb{R}$.
- `PaperLib.Dynamics.le_one_of_isUniformStrictMonoWithOn_isConstAdditiveOn`: $\varepsilon_0 \le 1$
  when $X$ and $\Omega$ are nonempty.
- `PaperLib.Dynamics.not_exists_extension_empty_domain_of_one_lt`: sharpness witness for
  $\Omega = \emptyset$ and any $\varepsilon_0 > 1$.
- `PaperLib.Dynamics.not_exists_extension_empty_domain`: sharpness witness for $\Omega = \emptyset$
  and $\varepsilon_0 = 2$.
- `PaperLib.Dynamics.isNonlinearMarkovChain_nlmcInfExtension_finTwoDiag`: positive extension
  witness on the diagonal subspace of $\mathrm{Fin}\, 2 \to \mathbb{R}$.

## Source correspondence

- Lemma `\label{lem:nlmc-inf-extension}`: `PaperLib.Dynamics.nlmcInfExtension`,
  `PaperLib.Dynamics.nlmcInfExtension_def`, `PaperLib.Dynamics.nlmcInfExtension_apply`,
  `PaperLib.Dynamics.upper_mem_shiftInvariant`,
  `PaperLib.Dynamics.bddBelow_nlmcInfExtension_set`,
  `PaperLib.Dynamics.eqOn_nlmcInfExtension`,
  `PaperLib.Dynamics.isUniformStrictMonoWith_nlmcInfExtension`,
  `PaperLib.Dynamics.isConstAdditive_nlmcInfExtension`,
  `PaperLib.Dynamics.isNonlinearMarkovChain_nlmcInfExtension`
- Remark `\label{rem:nlmc-extension-sharpness}`:
  `PaperLib.Dynamics.le_one_of_isUniformStrictMonoWithOn_isConstAdditiveOn`,
  `PaperLib.Dynamics.not_exists_extension_empty_domain_of_one_lt`,
  `PaperLib.Dynamics.not_exists_extension_empty_domain`,
  `PaperLib.Dynamics.isNonlinearMarkovChain_nlmcInfExtension_finTwoDiag`
-/

public section

namespace PaperLib.Dynamics

open Set

section Extension

variable {X : Type*}

/-- On a nonempty state space `X` and a nonempty shift-invariant domain `Ω`, uniform strict
monotonicity with constant `ε₀` and constant additivity force `ε₀ ≤ 1`. -/
theorem le_one_of_isUniformStrictMonoWithOn_isConstAdditiveOn [Nonempty X] {ε₀ : ℝ}
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩne : Ω.Nonempty)
    (hΩshift : IsShiftInvariantSet Ω) (hmono : IsUniformStrictMonoWithOn ε₀ P Ω)
    (hadd : IsConstAdditiveOn P Ω) : ε₀ ≤ 1 := by
  rcases hΩne with ⟨g₀, hg₀⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hg₁ : (fun x ↦ g₀ x + 1) ∈ Ω := hΩshift.add_const hg₀ 1
  have hle : g₀ ≤ fun x ↦ g₀ x + 1 := fun x ↦ by linarith
  have hstep := hmono.2 hg₁ hg₀ hle x₀
  have hshift := congr_fun (hadd g₀ hg₀ 1) x₀
  linarith

/-- The infimal extension of an operator `P` from `Ω ⊆ (X → ℝ)` to all of `X → ℝ` with
uniform strict monotonicity parameter `ε₀`:
`nlmcInfExtension ε₀ Ω P f x = sInf { P g x - ε₀ * (g x - f x) | g ∈ Ω, f ≤ g }`. -/
@[expose]
noncomputable def nlmcInfExtension (ε₀ : ℝ) (Ω : Set (X → ℝ)) (P : (X → ℝ) → (X → ℝ))
    (f : X → ℝ) (x : X) : ℝ :=
  sInf ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f x)) '' {g ∈ Ω | f ≤ g})

theorem nlmcInfExtension_def (ε₀ : ℝ) (Ω : Set (X → ℝ)) (P : (X → ℝ) → (X → ℝ))
    (f : X → ℝ) :
    nlmcInfExtension ε₀ Ω P f =
      fun x ↦ sInf ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f x)) '' {g ∈ Ω | f ≤ g}) := rfl

@[simp, grind =]
theorem nlmcInfExtension_apply (ε₀ : ℝ) (Ω : Set (X → ℝ)) (P : (X → ℝ) → (X → ℝ))
    (f : X → ℝ) (x : X) :
    nlmcInfExtension ε₀ Ω P f x =
      sInf ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f x)) '' {g ∈ Ω | f ≤ g}) := rfl

/-- For a finite state space `X`, every `f : X → ℝ` is dominated by some element of a nonempty
shift-invariant set `Ω ⊆ (X → ℝ)`. -/
theorem upper_mem_shiftInvariant [Finite X] {Ω : Set (X → ℝ)}
    (hΩne : Ω.Nonempty) (hΩshift : IsShiftInvariantSet Ω) (f : X → ℝ) :
    {g ∈ Ω | f ≤ g}.Nonempty := by
  let _ := Fintype.ofFinite X
  rcases hΩne with ⟨g₀, hg₀⟩
  let c : ℝ := ∑ y : X, |f y - g₀ y|
  refine ⟨fun y ↦ g₀ y + c, hΩshift.add_const hg₀ c, fun y ↦ ?_⟩
  have hy : f y - g₀ y ≤ c :=
    (le_abs_self _).trans
      (Finset.single_le_sum (fun z _ ↦ abs_nonneg (f z - g₀ z)) (Finset.mem_univ y))
  linarith

/-- The defining set of `nlmcInfExtension ε₀ Ω P f x` is bounded below whenever `X` is finite,
`Ω` is nonempty and shift-invariant, and `P` is uniformly strictly monotone on `Ω`. -/
theorem bddBelow_nlmcInfExtension_set [Finite X] {ε₀ : ℝ} {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩne : Ω.Nonempty) (hΩshift : IsShiftInvariantSet Ω)
    (hmono : IsUniformStrictMonoWithOn ε₀ P Ω) (f : X → ℝ) (x : X) :
    BddBelow ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f x)) '' {g ∈ Ω | f ≤ g}) := by
  let _ := Fintype.ofFinite X
  rcases hΩne with ⟨g₀, hg₀⟩
  let c : ℝ := ∑ y : X, |f y - g₀ y|
  let h₀ : X → ℝ := fun y ↦ g₀ y - c
  have hh₀ : h₀ ∈ Ω := hΩshift.sub_const hg₀ c
  have hh₀_le : h₀ ≤ f := fun y ↦ by
    have hy : g₀ y - f y ≤ c := by
      have h1 : g₀ y - f y ≤ |g₀ y - f y| := le_abs_self _
      have h2 : |g₀ y - f y| = |f y - g₀ y| := abs_sub_comm _ _
      have h3 : |f y - g₀ y| ≤ c :=
        Finset.single_le_sum (fun z _ ↦ abs_nonneg (f z - g₀ z)) (Finset.mem_univ y)
      linarith
    dsimp only [h₀]
    linarith
  refine ⟨P h₀ x + ε₀ * (f x - h₀ x), ?_⟩
  rintro _ ⟨g, ⟨hg, hfg⟩, rfl⟩
  have hle : h₀ ≤ g := hh₀_le.trans hfg
  have hstep := hmono.2 hg hh₀ hle x
  linarith [show ε₀ * (g x - h₀ x) = ε₀ * (g x - f x) + ε₀ * (f x - h₀ x) by ring]

/-- `nlmcInfExtension ε₀ Ω P` agrees with `P` on `Ω`. -/
theorem eqOn_nlmcInfExtension [Finite X] {ε₀ : ℝ} {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩne : Ω.Nonempty) (hΩshift : IsShiftInvariantSet Ω)
    (hmono : IsUniformStrictMonoWithOn ε₀ P Ω) :
    EqOn (nlmcInfExtension ε₀ Ω P) P Ω := by
  intro f hf
  ext x
  rw [nlmcInfExtension_apply]
  apply le_antisymm
  · refine csInf_le (bddBelow_nlmcInfExtension_set hΩne hΩshift hmono f x) ?_
    refine ⟨f, ⟨hf, le_rfl⟩, by ring⟩
  · refine le_csInf ((upper_mem_shiftInvariant hΩne hΩshift f).image _) ?_
    rintro _ ⟨g, ⟨hg, hfg⟩, rfl⟩
    have hstep := hmono.2 hg hf hfg x
    linarith

/-- `nlmcInfExtension ε₀ Ω P` satisfies global uniform strict monotonicity with parameter `ε₀`. -/
theorem isUniformStrictMonoWith_nlmcInfExtension [Finite X] {ε₀ : ℝ}
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩne : Ω.Nonempty)
    (hΩshift : IsShiftInvariantSet Ω) (hmono : IsUniformStrictMonoWithOn ε₀ P Ω) :
    IsUniformStrictMonoWith ε₀ (nlmcInfExtension ε₀ Ω P) := by
  refine ⟨hmono.1, fun f₁ f₂ hf₂₁ x ↦ ?_⟩
  rw [nlmcInfExtension_apply, nlmcInfExtension_apply]
  have hne : ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f₁ x)) '' {g ∈ Ω | f₁ ≤ g}).Nonempty :=
    (upper_mem_shiftInvariant hΩne hΩshift f₁).image _
  have hcs : sInf ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f₂ x)) '' {g ∈ Ω | f₂ ≤ g}) +
      ε₀ * (f₁ x - f₂ x) ≤
      sInf ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f₁ x)) '' {g ∈ Ω | f₁ ≤ g}) := by
    refine le_csInf hne ?_
    rintro _ ⟨g, ⟨hg, hf₁g⟩, rfl⟩
    have hle : sInf ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f₂ x)) '' {g ∈ Ω | f₂ ≤ g}) ≤
        P g x - ε₀ * (g x - f₂ x) :=
      csInf_le (bddBelow_nlmcInfExtension_set hΩne hΩshift hmono f₂ x)
        ⟨g, ⟨hg, hf₂₁.trans hf₁g⟩, rfl⟩
    linarith
  exact hcs

/-- `nlmcInfExtension ε₀ Ω P` satisfies global constant additivity on `X → ℝ`. -/
theorem isConstAdditive_nlmcInfExtension [Finite X] {ε₀ : ℝ} {P : (X → ℝ) → (X → ℝ)}
    {Ω : Set (X → ℝ)} (hΩne : Ω.Nonempty) (hΩshift : IsShiftInvariantSet Ω)
    (hmono : IsUniformStrictMonoWithOn ε₀ P Ω) (hadd : IsConstAdditiveOn P Ω) :
    IsConstAdditive (nlmcInfExtension ε₀ Ω P) := by
  intro f c
  ext x
  rw [nlmcInfExtension_apply, nlmcInfExtension_apply]
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf ((upper_mem_shiftInvariant hΩne hΩshift f).image _) ?_
    rintro _ ⟨g, ⟨hg, hfg⟩, rfl⟩
    have hg' : (fun y ↦ g y + c) ∈ Ω := hΩshift.add_const hg c
    have hfg' : (fun y ↦ f y + c) ≤ fun y ↦ g y + c := fun y ↦ by linarith [hfg y]
    have hle : sInf ((fun h : X → ℝ ↦ P h x - ε₀ * (h x - (f x + c))) ''
        {h ∈ Ω | (fun y ↦ f y + c) ≤ h}) ≤
        P (fun y ↦ g y + c) x - ε₀ * (g x + c - (f x + c)) :=
      csInf_le (bddBelow_nlmcInfExtension_set hΩne hΩshift hmono (fun y ↦ f y + c) x)
        ⟨fun y ↦ g y + c, ⟨hg', hfg'⟩, rfl⟩
    have hshift := congr_fun (hadd g hg c) x
    linarith
  · refine le_csInf ((upper_mem_shiftInvariant hΩne hΩshift (fun y ↦ f y + c)).image _) ?_
    rintro _ ⟨h, ⟨hh, hfh⟩, rfl⟩
    have hg : (fun y ↦ h y - c) ∈ Ω := hΩshift.sub_const hh c
    have hfg : f ≤ fun y ↦ h y - c := fun y ↦ by
      have hy := hfh y
      linarith
    have hle : sInf ((fun g : X → ℝ ↦ P g x - ε₀ * (g x - f x)) '' {g ∈ Ω | f ≤ g}) ≤
        P (fun y ↦ h y - c) x - ε₀ * ((h x - c) - f x) :=
      csInf_le (bddBelow_nlmcInfExtension_set hΩne hΩshift hmono f x)
        ⟨fun y ↦ h y - c, ⟨hg, hfg⟩, rfl⟩
    have hshift := congr_fun (hadd.sub_const hh c) x
    linarith

/-- `nlmcInfExtension ε₀ Ω P` is a global discrete-time nonlinear Markov chain on `X → ℝ`. -/
theorem isNonlinearMarkovChain_nlmcInfExtension [Fintype X] {ε₀ : ℝ}
    {P : (X → ℝ) → (X → ℝ)} {Ω : Set (X → ℝ)} (hΩne : Ω.Nonempty)
    (hΩshift : IsShiftInvariantSet Ω) (hmono : IsUniformStrictMonoWithOn ε₀ P Ω)
    (hadd : IsConstAdditiveOn P Ω) :
    IsNonlinearMarkovChain (nlmcInfExtension ε₀ Ω P) :=
  have hm := (isUniformStrictMonoWith_nlmcInfExtension hΩne hΩshift hmono).monotone
  ⟨hm, isSupNonexpansive_of_monotone_isConstAdditive hm
    (isConstAdditive_nlmcInfExtension hΩne hΩshift hmono hadd)⟩

end Extension

section Sharpness

/-- Sharpness of the nonempty-domain hypothesis for any `1 < ε₀`: when `Ω = ∅` on a nonempty
state space `X`, `P = id` vacuously satisfies domain closedness, shift invariance,
`IsUniformStrictMonoWithOn ε₀ P ∅`, and `IsConstAdditiveOn P ∅`, yet no global operator on
`X → ℝ` satisfies both `IsUniformStrictMonoWith ε₀` and `IsConstAdditive`. -/
theorem not_exists_extension_empty_domain_of_one_lt {X : Type*} [Nonempty X] {ε₀ : ℝ}
    (hε₀ : 1 < ε₀) :
    IsNLMCDomain (∅ : Set (X → ℝ)) ∧
      MapsTo (id : (X → ℝ) → (X → ℝ)) ∅ ∅ ∧
      IsUniformStrictMonoWithOn ε₀ (id : (X → ℝ) → (X → ℝ)) ∅ ∧
      IsConstAdditiveOn (id : (X → ℝ) → (X → ℝ)) ∅ ∧
      ¬ ∃ Pbar : (X → ℝ) → (X → ℝ),
        IsUniformStrictMonoWith ε₀ Pbar ∧ IsConstAdditive Pbar := by
  refine ⟨isNLMCDomain_empty, mapsTo_empty _ _, ⟨by linarith, fun _ hf ↦ hf.elim⟩,
    fun _ hf ↦ hf.elim, ?_⟩
  rintro ⟨Pbar, hmono, hadd⟩
  have hle : ε₀ ≤ 1 :=
    le_one_of_isUniformStrictMonoWithOn_isConstAdditiveOn (Ω := Set.univ) ⟨0, Set.mem_univ _⟩
      (fun _ _ _ ↦ Set.mem_univ _) ⟨hmono.1, fun _ _ _ _ hgf x ↦ hmono.2 hgf x⟩
      (fun f _ r ↦ hadd f r)
  linarith

/-- Sharpness witness for nonempty domain hypothesis: when `Ω = ∅` on a nonempty state space `X`,
`P = id` vacuously satisfies domain closedness, shift invariance, `IsUniformStrictMonoWithOn 2 P ∅`,
and `IsConstAdditiveOn P ∅`, yet no global operator on `X → ℝ` satisfies both
`IsUniformStrictMonoWith 2` and `IsConstAdditive`. -/
theorem not_exists_extension_empty_domain {X : Type*} [Nonempty X] :
    IsNLMCDomain (∅ : Set (X → ℝ)) ∧
      MapsTo (id : (X → ℝ) → (X → ℝ)) ∅ ∅ ∧
      IsUniformStrictMonoWithOn 2 (id : (X → ℝ) → (X → ℝ)) ∅ ∧
      IsConstAdditiveOn (id : (X → ℝ) → (X → ℝ)) ∅ ∧
      ¬ ∃ Pbar : (X → ℝ) → (X → ℝ),
        IsUniformStrictMonoWith 2 Pbar ∧ IsConstAdditive Pbar :=
  not_exists_extension_empty_domain_of_one_lt (by norm_num)

/-- Positive extension witness on `Fin 2 → ℝ`: restricting `id` to the diagonal subspace
`Ω = {f | f 0 = f 1}` gives a nonempty admissible domain on which `id` extends globally via
`nlmcInfExtension (1 / 2) Ω id`. -/
theorem isNonlinearMarkovChain_nlmcInfExtension_finTwoDiag :
    let Ω : Set (Fin 2 → ℝ) := {f | f 0 = f 1}
    Ω.Nonempty ∧ IsNLMCDomain Ω ∧ MapsTo id Ω Ω ∧
      IsUniformStrictMonoWithOn (1 / 2) id Ω ∧ IsConstAdditiveOn id Ω ∧
      EqOn (nlmcInfExtension (1 / 2) Ω id) id Ω ∧
      IsNonlinearMarkovChain (nlmcInfExtension (1 / 2) Ω id) := by
  intro Ω
  have hΩne : Ω.Nonempty := ⟨0, rfl⟩
  have hΩclosed : IsClosed Ω :=
    isClosed_eq (continuous_apply (0 : Fin 2)) (continuous_apply (1 : Fin 2))
  have hΩshift : IsShiftInvariantSet Ω := fun f hf r ↦ by
    change f 0 + r = f 1 + r
    exact congrArg (· + r) hf
  have hmono : IsUniformStrictMonoWithOn (1 / 2) id Ω := by
    refine ⟨by norm_num, fun f _ g _ hgf i ↦ ?_⟩
    have hi : g i ≤ f i := hgf i
    change g i + 1 / 2 * (f i - g i) ≤ f i
    linarith
  have hadd : IsConstAdditiveOn id Ω := fun _ _ _ ↦ rfl
  exact ⟨hΩne, ⟨hΩclosed, hΩshift⟩, mapsTo_id Ω, hmono, hadd,
    eqOn_nlmcInfExtension hΩne hΩshift hmono,
    isNonlinearMarkovChain_nlmcInfExtension hΩne hΩshift hmono hadd⟩

end Sharpness

end PaperLib.Dynamics
