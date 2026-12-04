/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.Metrizable.DenseMetrizable

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Separate Continuity and Namioka's Theorem

This module develops separate continuity for binary maps `X → Y → Z` and proves Namioka's theorem
for separately continuous real-valued maps on products of compact spaces, together with its
consequence that every compact subset of $C_p(Y, \mathbb{R})$ (for compact $Y$) has a dense
metrizable subspace, and concrete separation witnesses via the Schwartz function.

## Main declarations

- `PaperLib.Topology.IsSeparatelyContinuous`, `PaperLib.Topology.isSeparatelyContinuous_def`,
  `PaperLib.Topology.isSeparatelyContinuous_iff`,
  `PaperLib.Topology.Continuous.isSeparatelyContinuous`,
  `PaperLib.Topology.IsSeparatelyContinuous.continuous_left`,
  `PaperLib.Topology.IsSeparatelyContinuous.continuous_right`,
  `PaperLib.Topology.IsSeparatelyContinuous.flip`,
  `PaperLib.Topology.IsSeparatelyContinuous.comp_continuous`,
  `PaperLib.Topology.Continuous.comp_isSeparatelyContinuous`,
  `PaperLib.Topology.isSeparatelyContinuous_curry`,
  `PaperLib.Topology.isSeparatelyContinuous_curry_uncurry`,
  `PaperLib.Topology.isSeparatelyContinuous_of_continuous_uncurry`: separate continuity and its
  basic categorical and currying API.
- `PaperLib.Topology.exists_nonempty_isOpen_sup_dist_le_of_isSeparatelyContinuous`: Namioka's
  local joint-continuity oscillation lemma for separately continuous maps `K → Y → ℝ` with `K`
  compact Hausdorff and `Y` compact.
- `PaperLib.Topology.dense_isOpen_sup_dist_le_of_isSeparatelyContinuous`: openness and density of
  the $\varepsilon$-uniform-oscillation locus on `K`.
- `PaperLib.Topology.hasDenseMetrizableSubspace_of_compactSpace_t2Space_pointwise`: every compact
  subset of `PointwiseContinuousMap Y ℝ` (for compact `Y`) has a dense metrizable subspace.
- `PaperLib.Topology.schwartzFun`, `PaperLib.Topology.schwartzFun_def`,
  `PaperLib.Topology.schwartzFun_zero_left`, `PaperLib.Topology.schwartzFun_zero_right`,
  `PaperLib.Topology.schwartzFun_diag`, `PaperLib.Topology.isSeparatelyContinuous_schwartzFun`,
  `PaperLib.Topology.not_continuousAt_schwartzFun_zero`,
  `PaperLib.Topology.not_continuous_schwartzFun`,
  `PaperLib.Topology.continuousOn_schwartzFun_compl_zero`: concrete witness showing that separate
  continuity is strictly weaker than joint continuity.

## Source correspondence

- Separate continuity, Namioka's local joint-continuity oscillation lemma, and dense metrizable
  subspaces of compact subsets of $C_p(Y, \mathbb{R})$ (Eberlein compacts):
  I. Namioka, *Separate continuity and joint continuity*, Pacific J. Math. **51** (1974),
  515–531.
-/

public section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction Topology

namespace PaperLib.Topology

/-! ### Separate continuity -/

section SeparateContinuity

variable {X Y Z W X' Y' : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
variable [TopologicalSpace X'] [TopologicalSpace Y']

/-- A binary map `f : X → Y → Z` between topological spaces is *separately continuous* if every
slice `y ↦ f x y` (with `x : X` fixed) and every slice `x ↦ f x y` (with `y : Y` fixed) is
continuous. -/
@[expose]
def IsSeparatelyContinuous (f : X → Y → Z) : Prop :=
  (∀ x : X, Continuous (f x)) ∧ (∀ y : Y, Continuous (fun x ↦ f x y))

/-- Definitional unfolding of `IsSeparatelyContinuous`. -/
theorem isSeparatelyContinuous_def (f : X → Y → Z) :
    IsSeparatelyContinuous f =
      ((∀ x : X, Continuous (f x)) ∧ (∀ y : Y, Continuous (fun x ↦ f x y))) :=
  rfl

/-- Characterization of separate continuity in terms of slice continuity. -/
@[grind =]
theorem isSeparatelyContinuous_iff {f : X → Y → Z} :
    IsSeparatelyContinuous f ↔
      (∀ x : X, Continuous (f x)) ∧ (∀ y : Y, Continuous (fun x ↦ f x y)) :=
  Iff.rfl

/-- Fixing the first variable of a separately continuous map yields a continuous map in the second
variable. -/
theorem IsSeparatelyContinuous.continuous_right {f : X → Y → Z}
    (hf : IsSeparatelyContinuous f) (x : X) : Continuous (f x) :=
  hf.1 x

/-- Fixing the second variable of a separately continuous map yields a continuous map in the first
variable. -/
theorem IsSeparatelyContinuous.continuous_left {f : X → Y → Z}
    (hf : IsSeparatelyContinuous f) (y : Y) : Continuous (fun x ↦ f x y) :=
  hf.2 y

/-- Every jointly continuous map `f : X × Y → Z` curries to a separately continuous map. -/
theorem Continuous.isSeparatelyContinuous {f : X × Y → Z} (hf : Continuous f) :
    IsSeparatelyContinuous (Function.curry f) :=
  ⟨fun _ ↦ hf.comp (continuous_const.prodMk continuous_id),
   fun _ ↦ hf.comp (continuous_id.prodMk continuous_const)⟩

/-- A jointly continuous map in uncurried form yields a separately continuous binary map. -/
theorem isSeparatelyContinuous_of_continuous_uncurry {f : X → Y → Z}
    (hf : Continuous (Function.uncurry f)) : IsSeparatelyContinuous f :=
  Continuous.isSeparatelyContinuous hf

/-- Characterization of separate continuity of `Function.curry f`. -/
@[grind =]
theorem isSeparatelyContinuous_curry {f : X × Y → Z} :
    IsSeparatelyContinuous (Function.curry f) ↔
      (∀ x : X, Continuous (fun y ↦ f (x, y))) ∧ (∀ y : Y, Continuous (fun x ↦ f (x, y))) :=
  Iff.rfl

/-- Characterization of separate continuity of `Function.curry (Function.uncurry f)`. -/
theorem isSeparatelyContinuous_curry_uncurry {f : X → Y → Z} :
    IsSeparatelyContinuous (Function.curry (Function.uncurry f)) ↔ IsSeparatelyContinuous f :=
  Iff.rfl

/-- Swapping the arguments preserves separate continuity. -/
theorem IsSeparatelyContinuous.flip {f : X → Y → Z} (hf : IsSeparatelyContinuous f) :
    IsSeparatelyContinuous (Function.swap f) :=
  ⟨hf.2, hf.1⟩

/-- Precomposing both variables of a separately continuous map with continuous maps preserves
separate continuity. -/
theorem IsSeparatelyContinuous.comp_continuous {f : X → Y → Z} (hf : IsSeparatelyContinuous f)
    {g : X' → X} {h : Y' → Y} (hg : Continuous g) (hh : Continuous h) :
    IsSeparatelyContinuous (fun x' y' ↦ f (g x') (h y')) :=
  ⟨fun x' ↦ (hf.1 (g x')).comp hh, fun y' ↦ (hf.2 (h y')).comp hg⟩

/-- Postcomposing a separately continuous map with a continuous map preserves separate
continuity. -/
theorem Continuous.comp_isSeparatelyContinuous {g : Z → W} (hg : Continuous g)
    {f : X → Y → Z} (hf : IsSeparatelyContinuous f) :
    IsSeparatelyContinuous (fun x y ↦ g (f x y)) :=
  ⟨fun x ↦ hg.comp (hf.1 x), fun y ↦ hg.comp (hf.2 y)⟩

end SeparateContinuity

/-! ### Namioka's local joint-continuity oscillation lemma -/

section NamiokaHelpers

/-- Inductive step data for the contradiction proof of Namioka's local oscillation lemma. -/
private structure NamiokaStep (K Y : Type*) where
  pts : Finset K
  openSet : Set K
  closedSet : Set Y
  ptK : K
  ptY : Y

/-- Given a finite family of subsets `C i` covering `E` and an open set `U` where every nonempty
open subset has `(E, r)`-oscillation, some `C i` inherits `(C i, r)`-oscillation on a nonempty open
subset `W ⊆ U`. -/
private lemma exists_subopen_mem_of_finite_cover {K Y ι : Type*} [TopologicalSpace K] [Finite ι]
    {f : K → Y → ℝ} {U : Set K} {E : Set Y} {r : ℝ} {C : ι → Set Y}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hcov : E ⊆ ⋃ i, C i)
    (hosc : ∀ W ⊆ U, IsOpen W → W.Nonempty →
      ∃ k₁ ∈ W, ∃ k₂ ∈ W, ∃ y ∈ E, r < |f k₁ y - f k₂ y|) :
    ∃ i : ι, ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
      ∀ W' ⊆ W, IsOpen W' → W'.Nonempty →
        ∃ k₁ ∈ W', ∃ k₂ ∈ W', ∃ y ∈ C i, r < |f k₁ y - f k₂ y| := by
  by_contra hnone
  push Not at hnone
  let G : ι → Set K := fun i ↦
    ⋃₀ {O : Set K | O ⊆ U ∧ IsOpen O ∧
      ∀ k₁ ∈ O, ∀ k₂ ∈ O, ∀ y ∈ C i, |f k₁ y - f k₂ y| ≤ r}
  have hGo : ∀ i, IsOpen (G i) := fun i ↦ isOpen_sUnion fun _ hO ↦ hO.2.1
  have hGdense : ∀ i, ∀ V ⊆ U, IsOpen V → V.Nonempty → (V ∩ G i).Nonempty := by
    intro i V hVU hVo hVne
    obtain ⟨W', hW'V, hW'o, hW'ne, hW'le⟩ := hnone i V hVU hVo hVne
    obtain ⟨x, hxW'⟩ := hW'ne
    exact ⟨x, hW'V hxW', mem_sUnion.mpr ⟨W', ⟨hW'V.trans hVU, hW'o, hW'le⟩, hxW'⟩⟩
  have hInter_ne : (U ∩ ⋂ i, G i).Nonempty := by
    classical
    have aux : ∀ s : Finset ι, (U ∩ ⋂ i ∈ s, G i).Nonempty := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hUne
      | insert a s _ ih =>
        have hopen : IsOpen (U ∩ ⋂ i ∈ s, G i) :=
          hUo.inter (s.finite_toSet.isOpen_biInter fun i _ ↦ hGo i)
        obtain ⟨x, ⟨hxU, hxs⟩, hxa⟩ := hGdense a _ inter_subset_left hopen ih
        refine ⟨x, hxU, ?_⟩
        simp only [mem_iInter, Finset.mem_insert]
        rintro i (rfl | his)
        · exact hxa
        · exact mem_iInter₂.mp hxs i his
    have : Fintype ι := Fintype.ofFinite ι
    simpa only [Finset.mem_univ, iInter_true] using aux Finset.univ
  obtain ⟨x, hxU, hxG⟩ := hInter_ne
  have hO_ex : ∀ i, ∃ O : Set K, O ⊆ U ∧ IsOpen O ∧ x ∈ O ∧
      ∀ k₁ ∈ O, ∀ k₂ ∈ O, ∀ y ∈ C i, |f k₁ y - f k₂ y| ≤ r := by
    intro i
    obtain ⟨O, ⟨hOU, hOo, hOle⟩, hxO⟩ := mem_sUnion.mp (mem_iInter.mp hxG i)
    exact ⟨O, hOU, hOo, hxO, hOle⟩
  choose O hOU hOo hxO hOle using hO_ex
  let W : Set K := U ∩ ⋂ i, O i
  have hWo : IsOpen W := hUo.inter (isOpen_iInter_of_finite hOo)
  have hWne : W.Nonempty := ⟨x, hxU, mem_iInter.mpr hxO⟩
  obtain ⟨k₁, hk₁W, k₂, hk₂W, y, hyE, hlt⟩ := hosc W inter_subset_left hWo hWne
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcov hyE)
  exact not_lt_of_ge
    (hOle i k₁ (mem_iInter.mp hk₁W.2 i) k₂ (mem_iInter.mp hk₂W.2 i) y hyi) hlt

/-- Given a finite subset `B ⊆ K`, a closed subset `E ⊆ Y` of a compact space `Y`, and `δ > 0`,
`E` can be covered by finitely many closed subsets of `E` on each of which every `k ∈ B` oscillates
by at most `δ`. -/
private lemma exists_finite_closed_cover_osc_le {K Y : Type*}
    [TopologicalSpace K] [TopologicalSpace Y] [CompactSpace Y]
    {f : K → Y → ℝ} (hf : IsSeparatelyContinuous f) (B : Finset K) {E : Set Y}
    (hEc : IsClosed E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset Y) (C : F → Set Y),
      (∀ i, IsClosed (C i)) ∧ (∀ i, C i ⊆ E) ∧ E ⊆ ⋃ i, C i ∧
      ∀ i, ∀ k ∈ B, ∀ y₁ ∈ C i, ∀ y₂ ∈ C i, |f k y₁ - f k y₂| ≤ δ := by
  classical
  let Φ : Y → (B → ℝ) := fun y k ↦ f k.1 y
  have hΦ : Continuous Φ := continuous_pi fun k ↦ hf.1 k.1
  have hEcomp : IsCompact E := hEc.isCompact
  have hcov_open : E ⊆ ⋃ y ∈ E, Φ ⁻¹' ball (Φ y) (δ / 2) := fun y hy ↦
    mem_biUnion hy (by simp [half_pos hδ])
  obtain ⟨F, -, hFfin, hFcov⟩ := hEcomp.elim_finite_subcover_image
    (fun y _ ↦ isOpen_ball.preimage hΦ) hcov_open
  refine ⟨hFfin.toFinset, fun p ↦ E ∩ Φ ⁻¹' closedBall (Φ p.1) (δ / 2), ?_, ?_, ?_, ?_⟩
  · intro p
    exact hEc.inter (isClosed_closedBall.preimage hΦ)
  · intro p
    exact inter_subset_left
  · intro y hy
    obtain ⟨p, hpF, hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    exact mem_iUnion.mpr ⟨⟨p, hFfin.mem_toFinset.mpr hpF⟩, hy, ball_subset_closedBall hyp⟩
  · intro p k hkB y₁ hy₁ y₂ hy₂
    have h1 : |f k y₁ - f k p.1| ≤ δ / 2 := by
      have hdist : dist (Φ y₁) (Φ p.1) ≤ δ / 2 := mem_closedBall.mp hy₁.2
      have hcoord := (dist_pi_le_iff (half_pos hδ).le).mp hdist ⟨k, hkB⟩
      simpa [Φ, Real.dist_eq] using hcoord
    have h2 : |f k y₂ - f k p.1| ≤ δ / 2 := by
      have hdist : dist (Φ y₂) (Φ p.1) ≤ δ / 2 := mem_closedBall.mp hy₂.2
      have hcoord := (dist_pi_le_iff (half_pos hδ).le).mp hdist ⟨k, hkB⟩
      simpa [Φ, Real.dist_eq] using hcoord
    calc |f k y₁ - f k y₂|
        = |(f k y₁ - f k p.1) - (f k y₂ - f k p.1)| := by ring_nf
      _ ≤ |f k y₁ - f k p.1| + |f k y₂ - f k p.1| := abs_sub _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
      _ = δ := add_halves δ

/-- Inductive invariant for the contradiction proof of Namioka's local oscillation lemma. -/
private def NamiokaGood {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    (f : K → Y → ℝ) (δ : ℝ) (s : NamiokaStep K Y) : Prop :=
  IsOpen s.openSet ∧ s.openSet.Nonempty ∧ s.ptK ∈ s.openSet ∧
  IsClosed s.closedSet ∧ s.closedSet.Nonempty ∧ s.ptY ∈ s.closedSet ∧
  ∀ W ⊆ s.openSet, IsOpen W → W.Nonempty →
    ∃ k₁ ∈ W, ∃ k₂ ∈ W, ∃ y ∈ s.closedSet, 5 * δ < |f k₁ y - f k₂ y|

/-- Inductive transition relation between consecutive `NamiokaStep` states. -/
private def NamiokaStepRel {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    (f : K → Y → ℝ) (δ : ℝ) (s s' : NamiokaStep K Y) : Prop :=
  NamiokaGood f δ s' ∧
  (s.pts ⊆ s'.pts ∧ s.ptK ∈ s'.pts) ∧
  closure s'.openSet ⊆ s.openSet ∧
  s'.closedSet ⊆ s.closedSet ∧
  (∀ k ∈ s'.pts, ∀ y₁ ∈ s'.closedSet, ∀ y₂ ∈ s'.closedSet, |f k y₁ - f k y₂| ≤ δ) ∧
  (5 / 2) * δ < |f s'.ptK s'.ptY - f s.ptK s'.ptY| ∧
  (∀ z ∈ s'.openSet, |f z s'.ptY - f s'.ptK s'.ptY| < δ / 2)

/-- One inductive step of Namioka's local oscillation construction. -/
private lemma namioka_exists_step {K Y : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace Y] [CompactSpace Y]
    {f : K → Y → ℝ} (hf : IsSeparatelyContinuous f) {δ : ℝ} (hδ : 0 < δ)
    (s : NamiokaStep K Y) (hs : NamiokaGood f δ s) :
    ∃ s' : NamiokaStep K Y, NamiokaStepRel f δ s s' := by
  classical
  rcases hs with ⟨hVo, hVne, _, hKc, _, _, hVosc⟩
  let B' : Finset K := insert s.ptK s.pts
  obtain ⟨F, C, hCc, hCsub, hCcov, hCosc⟩ :=
    exists_finite_closed_cover_osc_le hf B' hKc hδ
  obtain ⟨i, Wn, hWnV, hWno, hWnne, hWnosc⟩ :=
    exists_subopen_mem_of_finite_cover hVo hVne hCcov hVosc
  obtain ⟨k₁, hk₁, k₂, hk₂, y', hy'C, h5lt⟩ := hWnosc Wn Subset.rfl hWno hWnne
  have htri : 5 * δ < |f k₁ y' - f s.ptK y'| + |f k₂ y' - f s.ptK y'| := by
    have hle : |f k₁ y' - f k₂ y'| ≤ |f k₁ y' - f s.ptK y'| + |f k₂ y' - f s.ptK y'| := by
      calc |f k₁ y' - f k₂ y'|
          = |(f k₁ y' - f s.ptK y') - (f k₂ y' - f s.ptK y')| := by ring_nf
        _ ≤ |f k₁ y' - f s.ptK y'| + |f k₂ y' - f s.ptK y'| := abs_sub _ _
    exact lt_of_lt_of_le h5lt hle
  have hpick : ∃ x' ∈ Wn, (5 / 2) * δ < |f x' y' - f s.ptK y'| := by
    by_cases h1 : (5 / 2) * δ < |f k₁ y' - f s.ptK y'|
    · exact ⟨k₁, hk₁, h1⟩
    · exact ⟨k₂, hk₂, by linarith⟩
  obtain ⟨x', hx'Wn, hx'gap⟩ := hpick
  let O : Set K := Wn ∩ {z : K | |f z y' - f x' y'| < δ / 2}
  have hOo : IsOpen O :=
    hWno.inter (isOpen_Iio.preimage (((hf.2 y').sub continuous_const).abs))
  have hx'O : x' ∈ O := ⟨hx'Wn, by simp [half_pos hδ]⟩
  obtain ⟨V', ⟨hx'V', hV'o⟩, hV'clos⟩ :=
    (hasBasis_opens_closure x').mem_iff.mp (hOo.mem_nhds hx'O)
  have hV'O : V' ⊆ O := subset_closure.trans hV'clos
  have hV'Wn : V' ⊆ Wn := hV'O.trans inter_subset_left
  exact ⟨⟨B', V', C i, x', y'⟩,
    ⟨hV'o, ⟨x', hx'V'⟩, hx'V', hCc i, ⟨y', hy'C⟩, hy'C, fun W' hW'V' hW'o hW'ne ↦
      hWnosc W' (hW'V'.trans hV'Wn) hW'o hW'ne⟩,
    ⟨Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩,
    hV'clos.trans (inter_subset_left.trans hWnV), hCsub i, hCosc i, hx'gap,
    fun z hz ↦ (hV'O hz).2⟩

end NamiokaHelpers

section NamiokaOscillation

variable {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable [TopologicalSpace Y] [CompactSpace Y]

/-- **Namioka's local joint-continuity oscillation lemma**: for a separately continuous function
`f : K → Y → ℝ` with `K` compact Hausdorff and `Y` compact, every nonempty open subset `U ⊆ K`
contains a nonempty open subset `W ⊆ U` on which the uniform oscillation of `f` over `Y` is at most
any prescribed `ε > 0`. -/
theorem exists_nonempty_isOpen_sup_dist_le_of_isSeparatelyContinuous
    {f : K → Y → ℝ} (hf : IsSeparatelyContinuous f)
    {U : Set K} (hUo : IsOpen U) (hUne : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
      ∀ k₁ ∈ W, ∀ k₂ ∈ W, ∀ y : Y, |f k₁ y - f k₂ y| ≤ ε := by
  classical
  by_contra hcontra
  push Not at hcontra
  set δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  have h5δ : 5 * δ = ε := by ring
  obtain ⟨x₀, hx₀U⟩ := hUne
  have hUne' : U.Nonempty := ⟨x₀, hx₀U⟩
  obtain ⟨_, _, _, _, y₀, _⟩ := hcontra U Subset.rfl hUo hUne'
  let s₀ : NamiokaStep K Y := ⟨{x₀}, U, Set.univ, x₀, y₀⟩
  have hs₀ : NamiokaGood f δ s₀ :=
    ⟨hUo, hUne', hx₀U, isClosed_univ, ⟨y₀, trivial⟩, trivial, fun W hWU hWo hWne ↦ by
      obtain ⟨k₁, hk₁, k₂, hk₂, y, hlt⟩ := hcontra W hWU hWo hWne
      exact ⟨k₁, hk₁, k₂, hk₂, y, trivial, h5δ.symm ▸ hlt⟩⟩
  let next : {s : NamiokaStep K Y // NamiokaGood f δ s} →
      {s : NamiokaStep K Y // NamiokaGood f δ s} := fun ⟨s, hs⟩ ↦
    ⟨(namioka_exists_step hf hδ s hs).choose, (namioka_exists_step hf hδ s hs).choose_spec.1⟩
  let seq : ℕ → {s : NamiokaStep K Y // NamiokaGood f δ s} :=
    Nat.rec ⟨s₀, hs₀⟩ (fun _ cur ↦ next cur)
  let S : ℕ → NamiokaStep K Y := fun n ↦ (seq n).1
  have hSgood : ∀ n, NamiokaGood f δ (S n) := fun n ↦ (seq n).2
  have hSstep : ∀ n, NamiokaStepRel f δ (S n) (S (n + 1)) := fun n ↦
    (namioka_exists_step hf hδ (S n) (hSgood n)).choose_spec
  have hV_anti : Antitone (fun n ↦ (S n).openSet) :=
    antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hSstep n).2.2.1
  have hK_anti : Antitone (fun n ↦ (S n).closedSet) :=
    antitone_nat_of_succ_le fun n ↦ (hSstep n).2.2.2.1
  have hB_mono : Monotone (fun n ↦ (S n).pts) :=
    monotone_nat_of_le_succ fun n ↦ (hSstep n).2.1.1
  have hptK_mem_B : ∀ m n, m < n → (S m).ptK ∈ (S n).pts := fun m n hmn ↦
    hB_mono hmn (hSstep m).2.1.2
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨xStar, -, hxStar⟩ :=
    isCompact_univ.ultrafilter_le_nhds (𝒰.map fun n ↦ (S (n - 1)).ptK) (by simp)
  obtain ⟨yStar, -, hyStar⟩ :=
    isCompact_univ.ultrafilter_le_nhds (𝒰.map fun n ↦ (S n).ptY) (by simp)
  have hxStar_tendsto : Tendsto (fun n ↦ (S (n - 1)).ptK) 𝒰 (𝓝 xStar) := hxStar
  have hyStar_tendsto : Tendsto (fun n ↦ (S n).ptY) 𝒰 (𝓝 yStar) := hyStar
  have hxStar_in_V : ∀ n, xStar ∈ (S n).openSet := by
    intro n
    have hev : ∀ᶠ m in (𝒰 : Filter ℕ), (S (m - 1)).ptK ∈ closure (S (n + 1)).openSet := by
      refine h𝒰_le (eventually_atTop.mpr ⟨n + 2, fun m hm ↦ ?_⟩)
      have hm' : n + 1 ≤ m - 1 := by omega
      exact subset_closure (hV_anti hm' (hSgood (m - 1)).2.2.1)
    exact (hSstep n).2.2.1 (isClosed_closure.mem_of_tendsto hxStar_tendsto hev)
  have hyStar_in_K : ∀ n, yStar ∈ (S n).closedSet := by
    intro n
    have hev : ∀ᶠ m in (𝒰 : Filter ℕ), (S m).ptY ∈ (S n).closedSet :=
      h𝒰_le (eventually_atTop.mpr ⟨n, fun m hm ↦ hK_anti hm (hSgood m).2.2.2.2.2.1⟩)
    exact (hSgood n).2.2.2.1.mem_of_tendsto hyStar_tendsto hev
  have hlower : ∀ n : ℕ, 1 ≤ n → δ < |f xStar (S n).ptY - f (S (n - 1)).ptK yStar| := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hstepm := hSstep m
    have hgap := hstepm.2.2.2.2.2.1
    have hcloseK := hstepm.2.2.2.2.2.2 xStar (hxStar_in_V (m + 1))
    have hcloseY := hstepm.2.2.2.2.1 (S m).ptK (hptK_mem_B m (m + 1) (Nat.lt_succ_self m))
      (S (m + 1)).ptY (hSgood (m + 1)).2.2.2.2.2.1 yStar (hyStar_in_K (m + 1))
    have htri :
        |f (S (m + 1)).ptK (S (m + 1)).ptY - f (S m).ptK (S (m + 1)).ptY| ≤
          |f xStar (S (m + 1)).ptY - f (S (m + 1)).ptK (S (m + 1)).ptY| +
          |f xStar (S (m + 1)).ptY - f (S m).ptK yStar| +
          |f (S m).ptK (S (m + 1)).ptY - f (S m).ptK yStar| := by
      have h1 := abs_sub_le (f (S (m + 1)).ptK (S (m + 1)).ptY) (f xStar (S (m + 1)).ptY)
        (f (S m).ptK (S (m + 1)).ptY)
      have h2 := abs_sub_le (f xStar (S (m + 1)).ptY) (f (S m).ptK yStar)
        (f (S m).ptK (S (m + 1)).ptY)
      have hcomm1 : |f (S (m + 1)).ptK (S (m + 1)).ptY - f xStar (S (m + 1)).ptY| =
          |f xStar (S (m + 1)).ptY - f (S (m + 1)).ptK (S (m + 1)).ptY| := abs_sub_comm _ _
      have hcomm2 : |f (S m).ptK yStar - f (S m).ptK (S (m + 1)).ptY| =
          |f (S m).ptK (S (m + 1)).ptY - f (S m).ptK yStar| := abs_sub_comm _ _
      linarith
    linarith
  have ht1 : Tendsto (fun n ↦ f xStar (S n).ptY) 𝒰 (𝓝 (f xStar yStar)) :=
    ((hf.1 xStar).tendsto yStar).comp hyStar_tendsto
  have ht2 : Tendsto (fun n ↦ f (S (n - 1)).ptK yStar) 𝒰 (𝓝 (f xStar yStar)) :=
    ((hf.2 yStar).tendsto xStar).comp hxStar_tendsto
  have ht0 : Tendsto (fun n ↦ |f xStar (S n).ptY - f (S (n - 1)).ptK yStar|) 𝒰 (𝓝 0) := by
    simpa [sub_self] using (ht1.sub ht2).abs
  have hev_lt : ∀ᶠ n in (𝒰 : Filter ℕ),
      |f xStar (S n).ptY - f (S (n - 1)).ptK yStar| < δ :=
    ht0 (isOpen_Iio.mem_nhds hδ)
  have hev_ge : ∀ᶠ n in (𝒰 : Filter ℕ),
      δ < |f xStar (S n).ptY - f (S (n - 1)).ptK yStar| :=
    h𝒰_le (eventually_atTop.mpr ⟨1, hlower⟩)
  obtain ⟨n, hlt, hgt⟩ := (hev_lt.and hev_ge).exists
  exact lt_asymm hlt hgt

/-- For a separately continuous map `f : K → Y → ℝ` with `K` compact Hausdorff and `Y` compact,
and any `ε > 0`, the set of points `k ∈ K` admitting an open neighborhood on which the uniform
oscillation over `Y` is at most `ε` is open and dense in `K`. -/
theorem dense_isOpen_sup_dist_le_of_isSeparatelyContinuous
    {f : K → Y → ℝ} (hf : IsSeparatelyContinuous f) {ε : ℝ} (hε : 0 < ε) :
    IsOpen {k : K | ∃ W : Set K, IsOpen W ∧ k ∈ W ∧
      ∀ k₁ ∈ W, ∀ k₂ ∈ W, ∀ y : Y, |f k₁ y - f k₂ y| ≤ ε} ∧
    Dense {k : K | ∃ W : Set K, IsOpen W ∧ k ∈ W ∧
      ∀ k₁ ∈ W, ∀ k₂ ∈ W, ∀ y : Y, |f k₁ y - f k₂ y| ≤ ε} := by
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro k ⟨W, hWo, hkW, hWle⟩
    exact Filter.mem_of_superset (hWo.mem_nhds hkW) fun x hxW ↦ ⟨W, hWo, hxW, hWle⟩
  · rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨W, hWU, hWo, ⟨k, hkW⟩, hWle⟩ :=
      exists_nonempty_isOpen_sup_dist_le_of_isSeparatelyContinuous hf hUo hUne hε
    exact ⟨k, hWU hkW, W, hWo, hkW, hWle⟩

end NamiokaOscillation

/-! ### Dense metrizable subspaces of compact subsets of $C_p(Y, \mathbb{R})$ -/

section EberleinCompactDenseMetrizable

/-- Every compact subset `K` of `PointwiseContinuousMap Y ℝ` (with `Y` compact) has a dense
metrizable subspace. -/
theorem hasDenseMetrizableSubspace_of_compactSpace_t2Space_pointwise
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {K : Set (PointwiseContinuousMap Y ℝ)} (hK : IsCompact K) :
    TopologicalSpace.HasDenseMetrizableSubspace K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_cases hY : IsEmpty Y
  · have : Subsingleton K := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      ext y
      exact hY.elim y
    exact TopologicalSpace.MetrizableSpace.hasDenseMetrizableSubspace K
  · rw [not_isEmpty_iff] at hY
    let f : K → Y → ℝ := fun k y ↦ k.1 y
    have hf : IsSeparatelyContinuous f :=
      ⟨fun k ↦ k.1.continuous,
       fun y ↦ (PointwiseContinuousMap.continuous_eval_const y).comp continuous_subtype_val⟩
    let U : ℕ → Set K := fun n ↦
      {k : K | ∃ W : Set K, IsOpen W ∧ k ∈ W ∧
        ∀ k₁ ∈ W, ∀ k₂ ∈ W, ∀ y : Y, |f k₁ y - f k₂ y| ≤ 1 / ((n : ℝ) + 1)}
    have hU : ∀ n : ℕ, IsOpen (U n) ∧ Dense (U n) := fun n ↦
      dense_isOpen_sup_dist_le_of_isSeparatelyContinuous hf (by positivity)
    let G : Set K := ⋂ n : ℕ, U n
    have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
    have hGdense : Dense G := dense_iInter_of_isOpen (fun n ↦ (hU n).1) (fun n ↦ (hU n).2)
    let Φ : G → (Y →ᵇ ℝ) := fun g ↦ BoundedContinuousFunction.mkOfCompact g.1.1.toContinuousMap
    have hΦ_inj : Function.Injective Φ := by
      intro g₁ g₂ hEq
      apply Subtype.ext
      apply Subtype.ext
      ext y
      have := DFunLike.congr_fun hEq y
      simpa [Φ] using this
    have hΦ_ind : IsInducing Φ := by
      rw [isInducing_iff_nhds]
      intro g
      refine le_antisymm ?_ ?_
      · have hcont : Tendsto Φ (𝓝 g) (𝓝 (Φ g)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨W, hWo, hgW, hWle⟩ := mem_iInter.mp g.2 n
          have hWg : (Subtype.val ⁻¹' W : Set G) ∈ 𝓝 g :=
            (hWo.preimage continuous_subtype_val).mem_nhds hgW
          exact Filter.mem_of_superset hWg fun g' hg' ↦ by
            have hle : dist (Φ g') (Φ g) ≤ 1 / ((n : ℝ) + 1) := by
              rw [BoundedContinuousFunction.dist_le (by positivity)]
              intro y
              simpa [Φ, f, Real.dist_eq] using hWle g'.1 hg' g.1 hgW y
            exact hle.trans_lt hn
        exact hcont.le_comap
      · let ψ : (Y →ᵇ ℝ) → PointwiseContinuousMap Y ℝ :=
          fun h ↦ PointwiseContinuousMap.ofContinuousMap h.toContinuousMap
        have hψ : Continuous ψ := by
          rw [PointwiseContinuousMap.continuous_iff_forall_eval]
          intro y
          exact (continuous_apply y).comp BoundedContinuousFunction.continuous_coe
        have h_eq : (fun g' : G ↦ (g'.1.1 : PointwiseContinuousMap Y ℝ)) = ψ ∘ Φ := by
          ext g' y
          rfl
        have hψΦ : ψ (Φ g) = g.1.1 := by
          ext y
          rfl
        have h_ind_val : IsInducing (fun g' : G ↦ (g'.1.1 : PointwiseContinuousMap Y ℝ)) :=
          IsInducing.subtypeVal.comp IsInducing.subtypeVal
        rw [h_ind_val.nhds_eq_comap, h_eq, ← Filter.comap_comap]
        exact Filter.comap_mono (hψΦ ▸ hψ.tendsto (Φ g)).le_comap
    have hΦ_emb : IsEmbedding Φ := ⟨hΦ_ind, hΦ_inj⟩
    exact ⟨G, hGdense, hΦ_emb.metrizableSpace⟩

end EberleinCompactDenseMetrizable

/-! ### Concrete witness: the Schwartz function -/

section SchwartzWitness

/-- The Schwartz function `(s, t) ↦ 2st / (s² + t²)` (with value `0` at `(0, 0)`), a standard
witness of a separately continuous function that fails to be jointly continuous at `(0, 0)`. -/
@[expose]
noncomputable def schwartzFun (s t : ℝ) : ℝ :=
  if s = 0 ∧ t = 0 then 0 else 2 * s * t / (s ^ 2 + t ^ 2)

/-- Definitional unfolding of `schwartzFun`. -/
theorem schwartzFun_def (s t : ℝ) :
    schwartzFun s t = if s = 0 ∧ t = 0 then 0 else 2 * s * t / (s ^ 2 + t ^ 2) :=
  rfl

@[simp, grind =]
theorem schwartzFun_zero_left (t : ℝ) : schwartzFun 0 t = 0 := by
  by_cases ht : t = 0 <;> simp [schwartzFun_def, ht]

@[simp, grind =]
theorem schwartzFun_zero_right (s : ℝ) : schwartzFun s 0 = 0 := by
  by_cases hs : s = 0 <;> simp [schwartzFun_def, hs]

@[simp, grind =]
theorem schwartzFun_diag {t : ℝ} (ht : t ≠ 0) : schwartzFun t t = 1 := by
  simp only [schwartzFun_def, ht, and_self, ↓reduceIte]
  have hden : t ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- The Schwartz function `schwartzFun : ℝ → ℝ → ℝ` is separately continuous. -/
theorem isSeparatelyContinuous_schwartzFun : IsSeparatelyContinuous schwartzFun := by
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · by_cases hs : s = 0
    · subst hs
      have hEq : schwartzFun 0 = fun _ : ℝ ↦ (0 : ℝ) := funext schwartzFun_zero_left
      rw [hEq]
      exact continuous_const
    · have hEq : schwartzFun s = fun t ↦ 2 * s * t / (s ^ 2 + t ^ 2) := by
        ext t
        simp [schwartzFun_def, hs]
      rw [hEq]
      refine (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2)) ?_
      intro t
      have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      positivity
  · by_cases ht : t = 0
    · subst ht
      have hEq : (fun s : ℝ ↦ schwartzFun s 0) = fun _ : ℝ ↦ (0 : ℝ) :=
        funext schwartzFun_zero_right
      rw [hEq]
      exact continuous_const
    · have hEq : (fun s ↦ schwartzFun s t) = fun s ↦ 2 * s * t / (s ^ 2 + t ^ 2) := by
        ext s
        simp [schwartzFun_def, ht]
      rw [hEq]
      refine ((continuous_const.mul continuous_id).mul continuous_const).div
        ((continuous_pow 2).add continuous_const) ?_
      intro s
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      positivity

/-- The uncurried Schwartz function is not jointly continuous at `(0, 0)`. -/
theorem not_continuousAt_schwartzFun_zero :
    ¬ ContinuousAt (Function.uncurry schwartzFun) (0, 0) := by
  intro hcont
  have hseq : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)), (1 / ((n : ℝ) + 1)))) atTop (𝓝 (0, 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ schwartzFun (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (schwartzFun 0 0)) := hcont.tendsto.comp hseq
  have hval : (fun n : ℕ ↦ schwartzFun (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))) = fun _ ↦ 1 := by
    ext n
    exact schwartzFun_diag (by positivity)
  rw [hval, schwartzFun_zero_left] at hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

/-- The uncurried Schwartz function is not jointly continuous on `ℝ × ℝ`. -/
theorem not_continuous_schwartzFun : ¬ Continuous (Function.uncurry schwartzFun) :=
  fun h ↦ not_continuousAt_schwartzFun_zero h.continuousAt

/-- Away from the origin, the uncurried Schwartz function is jointly continuous. -/
theorem continuousOn_schwartzFun_compl_zero :
    ContinuousOn (Function.uncurry schwartzFun) ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2))
      ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by
    refine (((continuous_const.mul continuous_fst).mul continuous_snd).continuousOn).div
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn) ?_
    rintro ⟨s, t⟩ hp
    simp only [mem_compl_iff, mem_singleton_iff, Prod.mk.injEq, not_and_or] at hp
    rcases hp with hs | ht
    · have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      positivity
    · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      positivity
  refine hnum.congr fun p hp ↦ ?_
  simp only [mem_compl_iff, mem_singleton_iff, Prod.ext_iff] at hp
  simp [Function.uncurry, schwartzFun_def, hp]

end SchwartzWitness

end PaperLib.Topology
