module

public import PaperLib.Geometry.MetricMagnitude.MeckesPillar
public import PaperLib.Geometry.MetricMagnitude.LeinsterMeckesPillar
public import PaperLib.Geometry.MetricMagnitude.Tractable
public import PaperLib.Geometry.MetricMagnitude.RealLine

/-!
# Tractable Normed Spaces and Continuity of Magnitude on $\mathbb{R}$

This module proves under standard Lean axioms that $\mathbb{R}$, $[0, \infty)$, and
$\mathbb{N} \subseteq \mathbb{R}$ are tractable, establishes Lipschitz continuity of finite and
compact magnitude on every bounded subset of $\mathbb{R}$ and global continuity on $\mathbb{R}$,
provides base cases ($\ell_1^1$) and sharpness counterexamples ($\ell_\infty^4$ and
$L_1([0, 1])$), and derives the five-way characterization of tractable real normed spaces via
linear isometric embeddings into $L_1([0, 1])$ together with singleton continuity of magnitude on
every tractable real normed space.

## Main declarations

* `Metric.isTractable_real`, `Metric.isTractable_Ici_zero`, `Metric.isTractable_natReal`:
  tractability of $\mathbb{R}$, $[0, \infty)$, and $\mathbb{N} \subseteq \mathbb{R}$.
* `Metric.lipschitzWith_finiteMag_bounded_real`, `Metric.lipschitzWith_compactMag_bounded_real`,
  `Metric.uniformContinuous_compactMag_Icc`, `Metric.uniformContinuous_finiteMag_closedBall_real`:
  Lipschitz and uniform continuity of magnitude on bounded subsets, closed intervals, and closed
  balls in $\mathbb{R}$.
* `Metric.continuous_compactMag_real`, `Metric.continuous_finiteMag_real`: global continuity of
  compact and finite magnitude on $\mathbb{R}$ (`thm:continuity_on_R`).
* `Metric.isTractable_piLp_one_fin_one`, `Metric.not_isTractable_piLp_top_fin_four`,
  `Metric.not_isTractable_lp_one_Icc`: base case and sharpness counterexamples.
* `Metric.tractable_normed_spaces_tfae`,
  `Metric.isTractable_iff_finiteDimensional_and_nonempty_linearIsometry_L1`,
  `Metric.isTractable_iff_exists_finiteDim_subspace_L1`: five-way characterization of tractable
  real normed spaces (`proposition:tractable-normed-spaces`).
* `Metric.isTractable_piLp`, `Metric.isTractable_submodule_L1`,
  `Metric.isTractable_closed_subspace_piLp`, `Metric.isTractable_closed_subspace_submodule_L1`:
  tractable normed examples (`corollary:tractable-examples`).
* `Metric.continuousAt_compactMag_singleton_of_isTractable_normedSpace`,
  `Metric.continuousAt_finiteMag_singleton_of_isTractable_normedSpace`: continuity of magnitude at
  every singleton in any tractable real normed space.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace Metric

/-! ### Under standard Lean axioms, real-line tractability, Lipschitz bounds, and global
continuity -/

section RealLineTractable

/-- The real line $\mathbb{R}$ is tractable (under standard Lean axioms). -/
theorem isTractable_real : IsTractable ℝ :=
  ⟨isPosDef_real, inferInstance, fun x _ hr ↦ by
    rw [Real.closedBall_eq_Icc]
    exact hasFiniteMag_Icc (by linarith)⟩

/-- The closed half-line $[0, \infty) \subseteq \mathbb{R}$ is tractable (in Lean with standard
axioms). -/
theorem isTractable_Ici_zero : IsTractable ↥(Set.Ici (0 : ℝ)) :=
  isTractable_real.subtype_iff_isClosed.mpr isClosed_Ici

/-- The discrete closed subset $\mathbb{N} \subseteq \mathbb{R}$ is tractable (in Lean with standard
axioms). -/
theorem isTractable_natReal : IsTractable ↥(Set.range ((↑) : ℕ → ℝ)) := by
  refine isTractable_real.subtype_iff_isClosed.mpr ?_
  exact Nat.isClosedEmbedding_coe_real.isClosed_range

private def mapNonemptyFinset {M N : Type*} {f : M → N} (hf : Function.Injective f)
    (F : NonemptyFinset M) : NonemptyFinset N :=
  ⟨F.1.map ⟨f, hf⟩, F.2.map⟩

private lemma isometry_mapNonemptyFinset {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} (hf : Isometry f) :
    Isometry (mapNonemptyFinset (M := M) (N := N) hf.injective) := by
  intro F G
  rw [edist_dist, edist_dist]
  congr 1
  rw [nonemptyFinset_dist_eq, nonemptyFinset_dist_eq]
  dsimp only [mapNonemptyFinset]
  rw [Finset.coe_map, Finset.coe_map]
  exact Metric.hausdorffDist_image hf

private lemma finiteMag_mapNonemptyFinset {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} (hf : Isometry f) (F : NonemptyFinset M) :
    finiteMag (mapNonemptyFinset hf.injective F).1 = finiteMag F.1 :=
  hf.finiteMag_map hf.injective F.1

/-- On any bounded subset $B \subseteq \mathbb{R}$, `Metric.finiteMag` on `NonemptyFinset B` is
Lipschitz (under standard Lean axioms). -/
theorem lipschitzWith_finiteMag_bounded_real {B : Set ℝ} (hB : Bornology.IsBounded B) :
    ∃ C : NNReal, LipschitzWith C (fun F : NonemptyFinset ↥B ↦ finiteMag F.1) := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  let a : ℝ := -max R 0
  let b : ℝ := max R 0
  have hab : a ≤ b := by dsimp only [a, b]; linarith [le_max_right R 0]
  have hsub : B ⊆ Set.Icc a b := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp (by simpa [Real.dist_eq] using hR hx : |x| ≤ R)
    exact ⟨by dsimp only [a]; linarith [le_max_left R 0],
      by dsimp only [b]; linarith [le_max_left R 0]⟩
  let ι : ↥B → ↥(Set.Icc a b) := fun x ↦ ⟨x.1, hsub x.2⟩
  have hι : Isometry ι := fun _ _ ↦ rfl
  refine ⟨⟨1 + (b - a) / 2, by linarith⟩, ?_⟩
  have hcomp := (lipschitzWith_finiteMag_Icc hab).comp (isometry_mapNonemptyFinset hι).lipschitzWith
  have heq : (fun F : NonemptyFinset ↥B ↦ finiteMag F.1) =
      (fun F : NonemptyFinset ↥(Set.Icc a b) ↦ finiteMag F.1) ∘
        mapNonemptyFinset hι.injective :=
    funext fun F ↦ (finiteMag_mapNonemptyFinset hι F).symm
  rw [heq]
  exact hcomp.weaken (le_of_eq (mul_one _))

/-- On any bounded subset $B \subseteq \mathbb{R}$, `Metric.compactMag` on `NonemptyCompacts B`
is Lipschitz (under standard Lean axioms). -/
theorem lipschitzWith_compactMag_bounded_real {B : Set ℝ} (hB : Bornology.IsBounded B) :
    ∃ C : NNReal,
      LipschitzWith C
        (fun K : TopologicalSpace.NonemptyCompacts ↥B ↦ compactMag (K : Set ↥B)) :=
  let ⟨C, hLip⟩ := lipschitzWith_finiteMag_bounded_real hB
  ⟨C, lipschitzWith_compactMag_of_lipschitzWith_finiteMag (isPosDef_real.subtype B) hLip⟩

/-- `Metric.compactMag` is uniformly continuous on `NonemptyCompacts [a, b]` for $a \le b$
(under standard Lean axioms). -/
theorem uniformContinuous_compactMag_Icc {a b : ℝ} (hab : a ≤ b) :
    UniformContinuous
      (fun K : TopologicalSpace.NonemptyCompacts (Set.Icc a b) ↦
        compactMag (K : Set (Set.Icc a b))) :=
  (lipschitzWith_compactMag_Icc hab).uniformContinuous

/-- `Metric.finiteMag` is uniformly continuous on `NonemptyFinset (closedBall x r)` for
$r > 0$ (under standard Lean axioms). -/
theorem uniformContinuous_finiteMag_closedBall_real (x : ℝ) {r : ℝ} (hr : 0 < r) :
    UniformContinuous
      (fun F : NonemptyFinset ↥(closedBall x r) ↦ finiteMag F.1) := by
  let ι : ↥(closedBall x r) → ↥(Set.Icc (x - r) (x + r)) :=
    fun y ↦ ⟨y.1, Real.closedBall_eq_Icc ▸ y.2⟩
  have hι : Isometry ι := fun _ _ ↦ rfl
  have hcomp := (lipschitzWith_finiteMag_Icc (by linarith : x - r ≤ x + r)).uniformContinuous.comp
    (isometry_mapNonemptyFinset hι).uniformContinuous
  have heq : (fun F : NonemptyFinset ↥(closedBall x r) ↦ finiteMag F.1) =
      (fun F : NonemptyFinset ↥(Set.Icc (x - r) (x + r)) ↦ finiteMag F.1) ∘
        mapNonemptyFinset hι.injective :=
    funext fun F ↦ (finiteMag_mapNonemptyFinset hι F).symm
  rwa [heq]

/-- `Metric.compactMag` is continuous on `TopologicalSpace.NonemptyCompacts ℝ`
(`thm:continuity_on_R`, under standard Lean axioms). -/
theorem continuous_compactMag_real :
    Continuous
      (fun K : TopologicalSpace.NonemptyCompacts ℝ ↦ compactMag (K : Set ℝ)) :=
  ((isTractable_real.compactMag_continuous_tfae).out 1 3).mpr
    fun x _ hr ↦ uniformContinuous_finiteMag_closedBall_real x hr

/-- `Metric.finiteMag` is continuous on `Metric.NonemptyFinset ℝ`
(`thm:continuity_on_R`, under standard Lean axioms). -/
theorem continuous_finiteMag_real :
    Continuous (fun F : NonemptyFinset ℝ ↦ finiteMag F.1) :=
  isTractable_real.continuous_finiteMag_of_continuous_compactMag continuous_compactMag_real

end RealLineTractable

/-! ### Base case (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

section BaseCaseAndCounterexamples

private def realIsometryEquivPiLpOneFinOne : ℝ ≃ᵢ PiLp 1 (fun _ : Fin 1 ↦ ℝ) where
  toFun r := WithLp.toLp 1 (fun _ ↦ r)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := PiLp.ext fun i ↦ by fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [PiLp.dist_eq_of_L1]
    simp

/-- Base case (under standard Lean axioms): $\ell_1^1$ (`PiLp 1 (fun _ : Fin 1 ↦ ℝ)`) is tractable.
-/
theorem isTractable_piLp_one_fin_one : IsTractable (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) :=
  realIsometryEquivPiLpOneFinOne.isTractable_iff.mp isTractable_real

/-- Sharpness (under standard Lean axioms) counterexample ($p = \infty$): $\ell_\infty^4$ is not
tractable because it
is not positive definite. -/
theorem not_isTractable_piLp_top_fin_four : ¬ IsTractable (PiLp ⊤ (fun _ : Fin 4 ↦ ℝ)) :=
  fun hT ↦ not_isPosDef_piLp_top_fin_four hT.isPosDef

/-- Sharpness (under standard Lean axioms) counterexample (infinite dimension): $L_1([0, 1])$ is not
tractable
because its closed unit ball is not compact. -/
theorem not_isTractable_lp_one_Icc :
    ¬ IsTractable (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  fun hT ↦ by
    have := hT.properSpace
    exact not_isCompact_closedBall_lp_one_Icc (isCompact_closedBall 0 1)

end BaseCaseAndCounterexamples

/-! ### Characterization and examples of tractable real normed spaces -/

section NormedTractable

/-- Five-way characterization of tractable real normed vector spaces
(`proposition:tractable-normed-spaces`). -/
theorem tractable_normed_spaces_tfae (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    List.TFAE
      [IsTractable V,
       FiniteDimensional ℝ V ∧
         Nonempty (V →ₗᵢ[ℝ]
           MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
       ∃ W : Submodule ℝ
           (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
         FiniteDimensional ℝ W ∧ Nonempty (V ≃ₗᵢ[ℝ] W),
       FiniteDimensional ℝ V ∧ IsPosDef V ∧
         ∀ (x : V) {r : ℝ}, 0 < r → HasFiniteMag (closedBall x r),
       FiniteDimensional ℝ V ∧ IsPosDef V ∧
         ∃ (x : V) (r : ℝ), 0 < r ∧ HasFiniteMag (closedBall x r)] := by
  tfae_have 1 → 2 := by
    intro hT
    have : ProperSpace V := hT.properSpace
    have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
    exact ⟨hfin, meckes_separable_posDef_normedSpace_linearIsometry_L1 hT.isPosDef⟩
  tfae_have 2 → 3 := by
    rintro ⟨hfin, ⟨f⟩⟩
    refine ⟨LinearMap.range f.toLinearMap, inferInstance, ⟨?_⟩⟩
    exact
      { LinearEquiv.ofInjective f.toLinearMap f.injective with
        norm_map' := f.norm_map }
  tfae_have 3 → 4 := by
    rintro ⟨W, hW, ⟨e⟩⟩
    have hfin : FiniteDimensional ℝ V := e.symm.toLinearEquiv.finiteDimensional
    have hpd : IsPosDef V := e.isometry.isPosDef (isPosDef_lp_one_Icc.subtype W)
    exact ⟨hfin, hpd, fun x _ _ ↦ hasFiniteMag_closedBall_of_linearIsometryEquiv_finiteDim_L1 e x _⟩
  tfae_have 4 → 5 := fun ⟨hfin, hpd, hball⟩ ↦ ⟨hfin, hpd, 0, 1, one_pos, hball 0 one_pos⟩
  tfae_have 5 → 1 := fun ⟨hfin, hpd, _⟩ ↦ by
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    obtain ⟨W, hW, ⟨e⟩⟩ :=
      exists_finiteDim_subspace_linearIsometryEquiv_L1_of_finiteDimensional_isPosDef hpd
    exact ⟨hpd, inferInstance, fun x r _ ↦
      hasFiniteMag_closedBall_of_linearIsometryEquiv_finiteDim_L1 e x r⟩
  tfae_finish

/-- A real normed space is tractable if and only if it is finite-dimensional and embeds linearly
isometrically into $L_1([0, 1])$. -/
theorem isTractable_iff_finiteDimensional_and_nonempty_linearIsometry_L1
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsTractable V ↔
      FiniteDimensional ℝ V ∧
        Nonempty (V →ₗᵢ[ℝ]
          MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  (tractable_normed_spaces_tfae V).out 1 2

/-- A real normed space is tractable if and only if it is linearly isometric to a
finite-dimensional subspace of $L_1([0, 1])$. -/
theorem isTractable_iff_exists_finiteDim_subspace_L1
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsTractable V ↔
      ∃ W : Submodule ℝ
          (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
        FiniteDimensional ℝ W ∧ Nonempty (V ≃ₗᵢ[ℝ] W) :=
  (tractable_normed_spaces_tfae V).out 1 3

/-- For $1 \le p \le 2$ and every $N \in \mathbb{N}$, $\ell_p^N$ is tractable
(`corollary:tractable-examples`, item 1). -/
theorem isTractable_piLp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (N : ℕ) : IsTractable (PiLp (ENNReal.ofReal p) (fun _ : Fin N ↦ ℝ)) :=
  (isTractable_iff_finiteDimensional_and_nonempty_linearIsometry_L1 _).mpr
    ⟨inferInstance, bretagnolle_dacunhaCastelle_krivine_piLp_linearIsometry_L1 hp1 hp2 N⟩

/-- Every finite-dimensional vector subspace of $L_1([0, 1])$ is tractable
(`corollary:tractable-examples`, item 2; proved under standard Lean axioms). -/
theorem isTractable_submodule_L1
    (W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))))
    [FiniteDimensional ℝ W] : IsTractable W := by
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  refine ⟨isPosDef_lp_one_Icc.subtype W, inferInstance, fun x r _ ↦ ?_⟩
  exact (leinsterMeckes_finiteDim_L1_compact_hasFiniteMag_and_onePointProperty W
    (isCompact_closedBall x r)).1

/-- Every closed subset of $\ell_p^N$ ($1 \le p \le 2$) is tractable
(`corollary:tractable-examples`, item 3). -/
theorem isTractable_closed_subspace_piLp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) (N : ℕ) {A : Set (PiLp (ENNReal.ofReal p) (fun _ : Fin N ↦ ℝ))}
    (hA : IsClosed A) : IsTractable ↥A :=
  (isTractable_piLp hp1 hp2 N).subtype_iff_isClosed.mpr hA

/-- Every closed subset of a finite-dimensional vector subspace of $L_1([0, 1])$ is tractable
(`corollary:tractable-examples`, item 3; proved under standard Lean axioms). -/
theorem isTractable_closed_subspace_submodule_L1
    (W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))))
    [FiniteDimensional ℝ W] {A : Set W} (hA : IsClosed A) : IsTractable ↥A :=
  (isTractable_submodule_L1 W).subtype_iff_isClosed.mpr hA

/-- On any tractable real normed vector space $V$, `Metric.compactMag` is continuous at every
singleton $\{x\}$ in `TopologicalSpace.NonemptyCompacts V`. -/
theorem continuousAt_compactMag_singleton_of_isTractable_normedSpace
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hT : IsTractable V) (x : V) :
    ContinuousAt
      (fun K : TopologicalSpace.NonemptyCompacts V ↦ compactMag (K : Set V)) {x} := by
  obtain ⟨W, _, ⟨e⟩⟩ := (isTractable_iff_exists_finiteDim_subspace_L1 V).mp hT
  have hopp : ∀ K : TopologicalSpace.NonemptyCompacts V, HasOnePointProperty (K : Set V) :=
    fun K ↦ hasOnePointProperty_of_linearIsometryEquiv_finiteDim_L1 e K.isCompact K.nonempty
  exact (hT.onePointProperty_compact_iff_continuousAt_singleton_normedSpace x).mp hopp

/-- On any tractable real normed vector space $V$, `Metric.finiteMag` is continuous at every
singleton $\{x\}$ in `Metric.NonemptyFinset V`. -/
theorem continuousAt_finiteMag_singleton_of_isTractable_normedSpace
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hT : IsTractable V) (x : V) :
    ContinuousAt
      (fun F : NonemptyFinset V ↦ finiteMag F.1) ⟨{x}, Finset.singleton_nonempty x⟩ :=
  (hT.continuousAt_compactMag_singleton_iff_finiteMag x).mp
    (continuousAt_compactMag_singleton_of_isTractable_normedSpace hT x)

end NormedTractable

end Metric
