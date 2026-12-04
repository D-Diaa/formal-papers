module

public import PaperLib.KnotTheory.Slice.AmbientIsotopy
public import TauCeti.KnotTheory.Mutation
public import TauCeti.KnotTheory.TorusKnot

import TauCeti.Geometry.Manifold.SmoothEmbedding.SmoothAmbientIsotopy.Diffeomorph
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Slice-Torus Invariants and Conway Mutation Invariance

This module formalizes **slice-torus invariants** (Livingston 2004, Lewark 2014) and
**Conway mutation invariance** directly on `TauCeti`'s canonical smooth knot carrier
`SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)`.

1. **Orientation-preserving circle reparametrizations**: we characterize orientation-preserving
   smooth self-diffeomorphisms `σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle` via lifted smooth maps
   `F : ℝ → ℝ` with period increment `+2π` and strictly positive derivative
   (`TauCeti.IsOrientationPreservingCircleDiffeomorph`), establish group closure under identity,
   composition, inversion, and circle rotations, prove the orientation dichotomy against
   orientation-reversing lifts, and exhibit `TauCeti.circleReflection` as a negative witness.
2. **Smooth ambient isotopy compatibility with reversal and mirroring**: we prove that smooth
   ambient isotopy commutes with `SmoothEmbedding.transDiffeomorph`,
   `SmoothCircleEmbedding.reverse`, and `SmoothCircleEmbedding.mirror`.
3. **Oriented knot invariants, slice-torus invariants, and Conway mutation invariance**: we define
   `TauCeti.IsOrientedKnotInvariant`, `TauCeti.IsSliceTorusInvariant`, and
   `TauCeti.IsConwayMutationInvariant`, guarding the slice-genus axioms against `ℕ∞`/`WithTop`
   totalization traps by requiring `|ν K| ≤ S.genus` on every `SmoothSliceSurface K` and
   `WithTop.map (Nat.cast : ℕ → ℝ) (sliceGenus (torusKnot p q h)) = (ν (torusKnot p q h) : _)`
   for all coprime positive integers `p, q`.
4. **Consequences (under standard Lean axioms) and convexity**: for every slice-torus invariant `ν`,
   we prove vanishing
   on smoothly slice knots, `unknot`, equatorial great circles, and knots smoothly concordant to
   `unknot` or a great circle; rotation invariance `ν (K.rotate a) = ν K`; additivity-based
   negation on reverse mirrors `ν (reverseMirror ι K) = -ν K`, `ν K.reverse.mirror = -ν K`, and
   `ν K.mirror.reverse = -ν K`; concordance invariance whenever `K₁ # (-K₂)` is smoothly slice (and
   for concordances in connected-sum position under smooth concordance stability of sliceness);
   convexity of the family of (mutation-invariant) slice-torus invariants, the real linear span
   `PaperLib.KnotTheory.Slice.sliceTorusSpan` they generate, and positive/negative non-vacuity
   witnesses for every predicate.

## Main declarations

* `TauCeti.IsOrientationPreservingCircleDiffeomorph`,
  `TauCeti.isOrientationPreservingCircleDiffeomorph_def`,
  `TauCeti.isOrientationPreservingCircleDiffeomorph_iff`,
  `TauCeti.isOrientationPreservingCircleDiffeomorph_refl`,
  `TauCeti.IsOrientationPreservingCircleDiffeomorph.trans`,
  `TauCeti.IsOrientationPreservingCircleDiffeomorph.symm`,
  `TauCeti.isOrientationPreservingCircleDiffeomorph_circleRotationHom`,
  `TauCeti.not_isOrientationPreservingCircleDiffeomorph_circleReflection`,
  `TauCeti.exists_isOrientationPreservingCircleDiffeomorph_and_not`,
  `TauCeti.SmoothCircleEmbedding.rotate_eq_compDiffeomorph`,
  `TauCeti.SmoothCircleEmbedding.reverse_eq_compDiffeomorph`.
* `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic.transDiffeomorph`,
  `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic.reverse`,
  `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic.mirror`.
* `TauCeti.IsOrientedKnotInvariant`, `TauCeti.isOrientedKnotInvariant_iff`,
  `TauCeti.isOrientedKnotInvariant_const`, `TauCeti.IsOrientedKnotInvariant.map_rotate`,
  `TauCeti.not_isOrientedKnotInvariant_eval_one_zero`,
  `TauCeti.exists_isOrientedKnotInvariant_and_not`.
* `TauCeti.IsSliceTorusInvariant`, `TauCeti.isSliceTorusInvariant_iff`,
  `TauCeti.IsSliceTorusInvariant.abs_le_of_sliceGenus_le`,
  `TauCeti.abs_le_sliceGenus_iff`,
  `TauCeti.IsSliceTorusInvariant.sliceGenus_torusKnot_lt_top`,
  `TauCeti.IsSliceTorusInvariant.exists_sliceGenus_torusKnot_eq`,
  `TauCeti.IsSliceTorusInvariant.map_torusKnot_eq_of_sliceGenus_eq`,
  `TauCeti.IsSliceTorusInvariant.map_torusKnot_nonneg`,
  `TauCeti.IsSliceTorusInvariant.map_rotate`,
  `TauCeti.IsSliceTorusInvariant.map_of_isSmoothlySlice`,
  `TauCeti.IsSliceTorusInvariant.map_unknot`,
  `TauCeti.IsSliceTorusInvariant.map_greatCircle`,
  `TauCeti.IsSliceTorusInvariant.map_of_concordant_greatCircle`,
  `TauCeti.IsSliceTorusInvariant.map_of_concordant_unknot`,
  `TauCeti.IsSliceTorusInvariant.map_reverseMirror`,
  `TauCeti.IsSliceTorusInvariant.map_reverse_mirror`,
  `TauCeti.IsSliceTorusInvariant.map_mirror_reverse`,
  `TauCeti.IsSliceTorusInvariant.map_eq_of_isSmoothlySlice_connectedSum_reverseMirror`,
  `TauCeti.IsSliceTorusInvariant.map_eq_of_concordance_isConnectedSumPosition`,
  `TauCeti.IsSliceTorusInvariant.of_eq`,
  `TauCeti.IsSliceTorusInvariant.convex_comb`,
  `TauCeti.not_isSliceTorusInvariant_const_of_ne_zero`,
  `TauCeti.zero_satisfies_nonTorus_sliceTorus_axioms`.
* `TauCeti.IsConwayMutationInvariant`, `TauCeti.isConwayMutationInvariant_iff`,
  `TauCeti.isConwayMutationInvariant_const`,
  `TauCeti.not_isConwayMutationInvariant_eval_one_zero`,
  `TauCeti.exists_isConwayMutationInvariant_and_not`,
  `TauCeti.IsConwayMutationInvariant.convex_comb`.
* `PaperLib.KnotTheory.Slice.sliceTorusSpan`.
-/

public section

noncomputable section

open Metric Module Set
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Orientation-preserving circle reparametrizations -/

/-- A smooth self-diffeomorphism `σ` of `Circle` is **orientation-preserving** if it admits a
smooth real lift `F : ℝ → ℝ` across `Circle.exp` with period increment `+2π` and strictly positive
derivative everywhere. -/
def IsOrientationPreservingCircleDiffeomorph (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) : Prop :=
  ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t : ℝ, Circle.exp (F t) = σ (Circle.exp t)) ∧
    ∀ t : ℝ, F (t + 2 * Real.pi) = F t + 2 * Real.pi ∧ 0 < deriv F t

/-- Definitional unfolding lemma for `IsOrientationPreservingCircleDiffeomorph`. -/
theorem isOrientationPreservingCircleDiffeomorph_def (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    IsOrientationPreservingCircleDiffeomorph σ ↔
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t : ℝ, Circle.exp (F t) = σ (Circle.exp t)) ∧
        ∀ t : ℝ, F (t + 2 * Real.pi) = F t + 2 * Real.pi ∧ 0 < deriv F t :=
  Iff.rfl

/-- Logical characterization of `IsOrientationPreservingCircleDiffeomorph`. -/
@[grind =]
theorem isOrientationPreservingCircleDiffeomorph_iff (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    IsOrientationPreservingCircleDiffeomorph σ ↔
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t : ℝ, Circle.exp (F t) = σ (Circle.exp t)) ∧
        ∀ t : ℝ, F (t + 2 * Real.pi) = F t + 2 * Real.pi ∧ 0 < deriv F t :=
  Iff.rfl

/-- Helper: two continuous lifts of the same map along `Circle.exp` differ by a constant. -/
private theorem exists_const_sub_eq_of_circleExp_eq {F G : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ t : ℝ, Circle.exp (F t) = Circle.exp (G t)) :
    ∃ c : ℝ, ∀ t : ℝ, F t = G t + c := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcoe : ∀ t : ℝ, ((F t : ℝ) : AddCircle (2 * Real.pi)) = (G t : ℝ) := fun t ↦ by
    have ht := congrArg (addCircleDiffeomorphCircle ∞).symm (h t)
    simpa only [addCircleDiffeomorphCircle_symm_apply_exp] using ht
  exact AddCircle.exists_forall_eq_add_of_lift hF hG hcoe

/-- The identity circle diffeomorphism is orientation-preserving. -/
theorem isOrientationPreservingCircleDiffeomorph_refl :
    IsOrientationPreservingCircleDiffeomorph (_root_.Diffeomorph.refl (𝓡 1) Circle ∞) :=
  ⟨id, contDiff_id, fun _ ↦ rfl, fun t ↦ ⟨rfl, by simp⟩⟩

/-- Composition of orientation-preserving circle diffeomorphisms is orientation-preserving. -/
theorem IsOrientationPreservingCircleDiffeomorph.trans
    {σ τ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle}
    (hσ : IsOrientationPreservingCircleDiffeomorph σ)
    (hτ : IsOrientationPreservingCircleDiffeomorph τ) :
    IsOrientationPreservingCircleDiffeomorph (σ.trans τ) := by
  obtain ⟨F, hF, hFexp, hFpos⟩ := hσ
  obtain ⟨G, hG, hGexp, hGpos⟩ := hτ
  refine ⟨G ∘ F, hG.comp hF, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · simp [Function.comp_apply, hFexp t, hGexp (F t)]
  · simp only [Function.comp_apply, (hFpos t).1, (hGpos (F t)).1]
  · have hcomp : HasDerivAt (G ∘ F) (deriv G (F t) * deriv F t) t :=
      ((hG.differentiable (by simp)) (F t)).hasDerivAt.comp t
        ((hF.differentiable (by simp)) t).hasDerivAt
    rw [hcomp.deriv]
    exact mul_pos (hGpos (F t)).2 (hFpos t).2

/-- The inverse of an orientation-preserving circle diffeomorphism is orientation-preserving. -/
theorem IsOrientationPreservingCircleDiffeomorph.symm
    {σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle}
    (hσ : IsOrientationPreservingCircleDiffeomorph σ) :
    IsOrientationPreservingCircleDiffeomorph σ.symm := by
  obtain ⟨F, hF, hFexp, hFpos⟩ := hσ
  obtain ⟨G, hG, hGexp, hGcases⟩ := σ.symm.exists_circle_lift
  rcases hGcases with hpos | hneg
  · exact ⟨G, hG, hGexp, hpos⟩
  · exfalso
    have hGF : ∀ t : ℝ, Circle.exp (G (F t)) = Circle.exp t := fun t ↦ by
      rw [hGexp (F t), hFexp t, σ.symm_apply_apply]
    obtain ⟨c, hc⟩ := exists_const_sub_eq_of_circleExp_eq (hG.continuous.comp hF.continuous)
      continuous_id hGF
    have h1 : HasDerivAt (G ∘ F) (deriv G (F 0) * deriv F 0) 0 :=
      ((hG.differentiable (by simp)) (F 0)).hasDerivAt.comp 0
        ((hF.differentiable (by simp)) 0).hasDerivAt
    have h2 : HasDerivAt (G ∘ F) 1 0 := by
      have hfun : G ∘ F = fun t ↦ t + c := funext hc
      rw [hfun]
      simpa using (hasDerivAt_id 0).add_const c
    have heq := h1.unique h2
    have hneg_prod : deriv G (F 0) * deriv F 0 < 0 :=
      mul_neg_of_neg_of_pos (hneg (F 0)).2 (hFpos 0).2
    linarith

/-- Every circle rotation `z ↦ a * z` is an orientation-preserving smooth circle diffeomorphism. -/
theorem isOrientationPreservingCircleDiffeomorph_circleRotationHom (a : Circle) :
    IsOrientationPreservingCircleDiffeomorph (circleRotationHom a) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨fun t ↦ θ + t, contDiff_const.add contDiff_id, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [Circle.exp_add, circleRotationHom_apply_apply]
  · ring
  · have hd : HasDerivAt (fun s : ℝ ↦ θ + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add θ
    rw [hd.deriv]
    exact zero_lt_one

/-- Circle reflection `z ↦ z⁻¹` (the reparametrization realizing `SmoothCircleEmbedding.reverse`)
is **not** orientation-preserving. -/
theorem not_isOrientationPreservingCircleDiffeomorph_circleReflection :
    ¬ IsOrientationPreservingCircleDiffeomorph circleReflection := by
  rintro ⟨F, hF, hFexp, hFpos⟩
  have hneg : ∀ t : ℝ, Circle.exp (F t) = Circle.exp (-t) := fun t ↦ by
    rw [hFexp t, circleReflection_apply, Circle.exp_neg]
  obtain ⟨c, hc⟩ := exists_const_sub_eq_of_circleExp_eq hF.continuous continuous_neg hneg
  have h1 : F (0 + 2 * Real.pi) = F 0 + 2 * Real.pi := (hFpos 0).1
  have h2 : F (0 + 2 * Real.pi) = -(0 + 2 * Real.pi) + c := hc (0 + 2 * Real.pi)
  have h0 : F 0 = -0 + c := hc 0
  linarith [Real.two_pi_pos]

/-- Non-vacuity and non-tautology witness for `IsOrientationPreservingCircleDiffeomorph`. -/
theorem exists_isOrientationPreservingCircleDiffeomorph_and_not :
    (∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, IsOrientationPreservingCircleDiffeomorph σ) ∧
      ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, ¬ IsOrientationPreservingCircleDiffeomorph σ :=
  ⟨⟨_root_.Diffeomorph.refl (𝓡 1) Circle ∞, isOrientationPreservingCircleDiffeomorph_refl⟩,
    ⟨circleReflection, not_isOrientationPreservingCircleDiffeomorph_circleReflection⟩⟩

/-- Every circle rotation `K.rotate a` equals `K.compDiffeomorph (circleRotationHom a)` for the
orientation-preserving circle diffeomorphism `circleRotationHom a`. -/
theorem SmoothCircleEmbedding.rotate_eq_compDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (K : SmoothCircleEmbedding I M) (a : Circle) :
    K.rotate a = K.compDiffeomorph (circleRotationHom a) :=
  SmoothEmbedding.ext fun z ↦ by
    rw [SmoothCircleEmbedding.rotate_apply, SmoothEmbedding.compDiffeomorph_apply,
      circleRotationHom_apply_apply]

/-- Every orientation reversal `K.reverse` equals `K.compDiffeomorph circleReflection`. -/
theorem SmoothCircleEmbedding.reverse_eq_compDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (K : SmoothCircleEmbedding I M) :
    K.reverse = K.compDiffeomorph circleReflection :=
  SmoothEmbedding.ext fun z ↦ by
    rw [SmoothCircleEmbedding.reverse_apply, SmoothEmbedding.compDiffeomorph_apply,
      circleReflection_apply]

/-! ### 2. Smooth ambient isotopy compatibility with ambient transport, reversal, and mirroring -/

section AmbientIsotopyCompat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {k : ℕ∞ω} {f g : SmoothEmbedding I J k M N}

/-- Transporting two smoothly ambient isotopic embeddings along the same ambient diffeomorphism
preserves smooth ambient isotopy, witnessed by conjugating the diffeotopy. -/
theorem SmoothEmbedding.SmoothAmbientIsotopic.transDiffeomorph [IsManifold J k P]
    (hfg : f.SmoothAmbientIsotopic g) (e : N ≃ₘ^k⟮J, J⟯ P) :
    (f.transDiffeomorph e).SmoothAmbientIsotopic (g.transDiffeomorph e) := by
  rcases SmoothEmbedding.smoothAmbientIsotopic_def.1 hfg with ⟨Φ, hΦ⟩
  refine SmoothEmbedding.SmoothAmbientIsotopic.of_diffeotopy (Φ.transDiffeomorph e) fun x ↦ ?_
  rw [Diffeotopy.final_apply, Diffeotopy.transDiffeomorph_apply,
    SmoothEmbedding.transDiffeomorph_apply, SmoothEmbedding.transDiffeomorph_apply,
    e.symm_apply_apply]
  simpa only [Diffeotopy.final_apply] using congrArg e (hΦ x)

/-- Orientation reversal preserves smooth ambient isotopy of smooth circle embeddings. -/
theorem SmoothEmbedding.SmoothAmbientIsotopic.reverse
    {K₁ K₂ : SmoothCircleEmbedding J N}
    (h : K₁.SmoothAmbientIsotopic K₂) :
    (SmoothCircleEmbedding.reverse K₁).SmoothAmbientIsotopic
      (SmoothCircleEmbedding.reverse K₂) := by
  rw [SmoothCircleEmbedding.reverse_eq_compDiffeomorph,
    SmoothCircleEmbedding.reverse_eq_compDiffeomorph]
  exact h.compDiffeomorph circleReflection

/-- Mirroring preserves smooth ambient isotopy of smooth knots in `Sⁿ`. -/
theorem SmoothEmbedding.SmoothAmbientIsotopic.mirror {n : ℕ}
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (h : K₁.SmoothAmbientIsotopic K₂) :
    K₁.mirror.SmoothAmbientIsotopic K₂.mirror := by
  rw [SmoothCircleEmbedding.mirror_def, SmoothCircleEmbedding.mirror_def]
  exact h.transDiffeomorph
    ((ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ.reflection.unitSphereDiffeomorph ∞)

end AmbientIsotopyCompat

/-! ### 3. Oriented knot invariants, slice-torus invariants, and Conway mutation invariance -/

/-- A real-valued **oriented smooth knot invariant** in `S³` is a function on smooth circle
embeddings `S¹ ↪ S³` that is invariant under smooth ambient isotopy and under orientation-preserving
smooth reparametrizations of `S¹`. -/
class IsOrientedKnotInvariant
    (ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ) : Prop where
  /-- Smoothly ambient isotopic knots have the same invariant value. -/
  map_of_smoothAmbientIsotopic
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    K₁.SmoothAmbientIsotopic K₂ → ν K₁ = ν K₂
  /-- Orientation-preserving smooth circle reparametrization preserves the invariant value. -/
  map_compDiffeomorph
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle} :
    IsOrientationPreservingCircleDiffeomorph σ → ν (K.compDiffeomorph σ) = ν K

/-- Logical characterization of `IsOrientedKnotInvariant`. -/
@[grind =]
theorem isOrientedKnotInvariant_iff
    {ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ} :
    IsOrientedKnotInvariant ν ↔
      (∀ {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
        K₁.SmoothAmbientIsotopic K₂ → ν K₁ = ν K₂) ∧
      (∀ {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle},
        IsOrientationPreservingCircleDiffeomorph σ → ν (K.compDiffeomorph σ) = ν K) :=
  ⟨fun h ↦ ⟨h.map_of_smoothAmbientIsotopic, h.map_compDiffeomorph⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every constant function is an oriented smooth knot invariant. -/
theorem isOrientedKnotInvariant_const (c : ℝ) :
    IsOrientedKnotInvariant (fun _ ↦ c) where
  map_of_smoothAmbientIsotopic _ := rfl
  map_compDiffeomorph _ := rfl

/-- Rotating the circle parametrization of a knot preserves every oriented smooth knot invariant. -/
theorem IsOrientedKnotInvariant.map_rotate
    {ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ}
    [hν : IsOrientedKnotInvariant ν]
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (a : Circle) :
    ν (K.rotate a) = ν K := by
  rw [SmoothCircleEmbedding.rotate_eq_compDiffeomorph]
  exact hν.map_compDiffeomorph (isOrientationPreservingCircleDiffeomorph_circleRotationHom a)

/-- Negative witness: evaluating the first ambient coordinate of `K 1` is not an oriented smooth
knot invariant, because rotating `unknot` by `-1` negates its value at `1`. -/
theorem not_isOrientedKnotInvariant_eval_one_zero :
    ¬ IsOrientedKnotInvariant (fun K ↦ (K 1 : EuclideanSpace ℝ (Fin 4)) 0) := by
  intro h
  have hrot := h.map_rotate unknot (-1)
  have h1 : (unknot 1 : EuclideanSpace ℝ (Fin 4)) 0 = 1 := by
    simp [coe_unknot_apply]
  have h2 : ((unknot.rotate (-1)) 1 : EuclideanSpace ℝ (Fin 4)) 0 = -1 := by
    simp [SmoothCircleEmbedding.rotate_apply, coe_unknot_apply]
  linarith

/-- Non-vacuity and non-tautology witness for `IsOrientedKnotInvariant`. -/
theorem exists_isOrientedKnotInvariant_and_not :
    (∃ ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ,
      IsOrientedKnotInvariant ν) ∧
    (∃ ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ,
      ¬ IsOrientedKnotInvariant ν) :=
  ⟨⟨fun _ ↦ 0, isOrientedKnotInvariant_const 0⟩,
    ⟨fun K ↦ (K 1 : EuclideanSpace ℝ (Fin 4)) 0, not_isOrientedKnotInvariant_eval_one_zero⟩⟩

/-- A real-valued oriented smooth knot invariant `ν` in `S³` is a **slice-torus invariant**
(Livingston 2004, Lewark 2014) if:
1. it is additive under connected sum `ν (K₁ # K₂) = ν K₁ + ν K₂`;
2. `|ν K| ≤ g(S)` for every smooth slice surface `S` of `K` (the totalization-safe formulation of
   `|ν K| ≤ g₄(K)`);
3. `ν (T(p, q)) = g₄(T(p, q))` for all coprime positive integers `p, q`, expressed in `WithTop ℝ`
   so that `sliceGenus (torusKnot p q h)` is forced to be finite and equal to `ν (torusKnot p q h)`.
-/
class IsSliceTorusInvariant
    (ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ) : Prop
    extends IsOrientedKnotInvariant ν where
  /-- Additivity under connected sum of knots in connected-sum position. -/
  map_connectedSum {ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₁)
    (h₂ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₂) :
    ν (SmoothCircleEmbedding.connectedSum K₁ K₂ h₁ h₂) = ν K₁ + ν K₂
  /-- Slice-genus bound: `|ν K|` is bounded by the genus of every smooth slice surface for `K`. -/
  abs_le_genus {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (S : SmoothSliceSurface K) :
    |ν K| ≤ (S.genus : ℝ)
  /-- Torus normalization: `ν (T(p, q)) = g₄(T(p, q))` in `WithTop ℝ` for all coprime positive
  integers `p, q`. -/
  map_torusKnot {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (h : IsCoprime p q) :
    WithTop.map (Nat.cast : ℕ → ℝ) (sliceGenus (torusKnot p q h)) =
      (ν (torusKnot p q h) : WithTop ℝ)

/-- Logical characterization of `IsSliceTorusInvariant`. -/
@[grind =]
theorem isSliceTorusInvariant_iff
    {ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ} :
    IsSliceTorusInvariant ν ↔
      IsOrientedKnotInvariant ν ∧
      (∀ {ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
        {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        (h₁ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₁)
        (h₂ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₂),
        ν (SmoothCircleEmbedding.connectedSum K₁ K₂ h₁ h₂) = ν K₁ + ν K₂) ∧
      (∀ {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        (S : SmoothSliceSurface K), |ν K| ≤ (S.genus : ℝ)) ∧
      (∀ {p q : ℤ}, 0 < p → 0 < q → ∀ (h : IsCoprime p q),
        WithTop.map (Nat.cast : ℕ → ℝ) (sliceGenus (torusKnot p q h)) =
          (ν (torusKnot p q h) : WithTop ℝ)) :=
  ⟨fun h ↦ ⟨h.toIsOrientedKnotInvariant, h.map_connectedSum, h.abs_le_genus, h.map_torusKnot⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦
      { toIsOrientedKnotInvariant := h₁
        map_connectedSum := h₂
        abs_le_genus := h₃
        map_torusKnot := h₄ }⟩

/-- Characterization of the slice-genus bound: `|r| ≤ S.genus` for every smooth slice surface `S`
of `K` if and only if `|r| ≤ m` whenever `sliceGenus K ≤ m` for `m : ℕ`. -/
theorem abs_le_sliceGenus_iff
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {r : ℝ} :
    (∀ S : SmoothSliceSurface K, |r| ≤ (S.genus : ℝ)) ↔
      ∀ m : ℕ, sliceGenus K ≤ (m : ℕ∞) → |r| ≤ (m : ℝ) := by
  constructor
  · intro hS m hm
    have hlt : sliceGenus K < ⊤ := lt_of_le_of_lt hm (WithTop.coe_lt_top m)
    have : Nonempty (SmoothSliceSurface K) := sliceGenus_lt_top_iff.1 hlt
    obtain ⟨S, hS_eq⟩ := exists_genus_eq_sliceGenus (K := K)
    have hSm : S.genus ≤ m := by
      rw [← Nat.cast_le (α := ℕ∞), hS_eq]
      exact hm
    exact (hS S).trans (Nat.cast_le.2 hSm)
  · intro hm S
    exact hm S.genus (sliceGenus_le_genus S)

/-- A real-valued function on smooth knots in `S³` is **Conway mutation invariant** if it takes
equal values on every pair of Conway mutant knots. -/
class IsConwayMutationInvariant
    (ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ) : Prop where
  /-- Any Conway mutant `K'` of `K` has the same invariant value as `K`. -/
  map_of_isConwayMutant
    {K K' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsConwayMutant K K' → ν K' = ν K

/-- Logical characterization of `IsConwayMutationInvariant`. -/
@[grind =]
theorem isConwayMutationInvariant_iff
    {ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ} :
    IsConwayMutationInvariant ν ↔
      ∀ {K K' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
        IsConwayMutant K K' → ν K' = ν K :=
  ⟨fun h ↦ h.map_of_isConwayMutant, fun h ↦ ⟨h⟩⟩

/-- Every constant function on smooth knots in `S³` is Conway mutation invariant. -/
theorem isConwayMutationInvariant_const (c : ℝ) :
    IsConwayMutationInvariant (fun _ ↦ c) where
  map_of_isConwayMutant _ := rfl

/-- Negative witness: evaluating the first ambient coordinate of `K 1` is not Conway mutation
invariant, because `unknot.rotate (-1)` is a Conway mutant of `unknot` with opposite first
coordinate at `1`. -/
theorem not_isConwayMutationInvariant_eval_one_zero :
    ¬ IsConwayMutationInvariant (fun K ↦ (K 1 : EuclideanSpace ℝ (Fin 4)) 0) := by
  intro h
  have hmut : IsConwayMutant unknot (unknot.rotate (-1)) :=
    (isConwayMutant_rotate_right_iff (-1)).2 isConwayMutant_unknot_self
  have heq := h.map_of_isConwayMutant hmut
  have h1 : (unknot 1 : EuclideanSpace ℝ (Fin 4)) 0 = 1 := by
    simp [coe_unknot_apply]
  have h2 : ((unknot.rotate (-1)) 1 : EuclideanSpace ℝ (Fin 4)) 0 = -1 := by
    simp [SmoothCircleEmbedding.rotate_apply, coe_unknot_apply]
  linarith

/-- Non-vacuity and non-tautology witness for `IsConwayMutationInvariant`. -/
theorem exists_isConwayMutationInvariant_and_not :
    (∃ ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ,
      IsConwayMutationInvariant ν) ∧
    (∃ ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ,
      ¬ IsConwayMutationInvariant ν) :=
  ⟨⟨fun _ ↦ 0, isConwayMutationInvariant_const 0⟩,
    ⟨fun K ↦ (K 1 : EuclideanSpace ℝ (Fin 4)) 0, not_isConwayMutationInvariant_eval_one_zero⟩⟩

/-! ### 4. Unconditional consequences under standard Lean axioms of `IsSliceTorusInvariant` -/

namespace IsSliceTorusInvariant

variable {ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ}
  [hν : IsSliceTorusInvariant ν]

/-- If `sliceGenus K ≤ m`, then `|ν K| ≤ m`. -/
theorem abs_le_of_sliceGenus_le
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {m : ℕ} (hm : sliceGenus K ≤ (m : ℕ∞)) :
    |ν K| ≤ (m : ℝ) :=
  (abs_le_sliceGenus_iff.1 fun S ↦ hν.abs_le_genus S) m hm

include hν in
/-- The torus axiom implies that every positive torus knot `T(p, q)` has finite smooth slice genus.
-/
theorem sliceGenus_torusKnot_lt_top {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (h : IsCoprime p q) :
    sliceGenus (torusKnot p q h) < ⊤ := by
  have hmap := hν.map_torusKnot hp hq h
  cases hg : sliceGenus (torusKnot p q h) with
  | top =>
    rw [hg] at hmap
    change WithTop.map (Nat.cast : ℕ → ℝ) ⊤ = _ at hmap
    rw [WithTop.map_top] at hmap
    exact absurd hmap WithTop.top_ne_coe
  | coe g =>
    exact WithTop.coe_lt_top g

/-- For every coprime positive pair `(p, q)`, there exists `g : ℕ` equal to both
`sliceGenus (torusKnot p q h)` and `ν (torusKnot p q h)`. -/
theorem exists_sliceGenus_torusKnot_eq {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (h : IsCoprime p q) :
    ∃ g : ℕ, sliceGenus (torusKnot p q h) = (g : ℕ∞) ∧ ν (torusKnot p q h) = (g : ℝ) := by
  have hmap := @IsSliceTorusInvariant.map_torusKnot ν hν p q hp hq h
  cases hg : sliceGenus (torusKnot p q h) with
  | top =>
    rw [hg] at hmap
    change WithTop.map (Nat.cast : ℕ → ℝ) ⊤ = _ at hmap
    rw [WithTop.map_top] at hmap
    exact absurd hmap WithTop.top_ne_coe
  | coe g =>
    rw [hg] at hmap
    change WithTop.map (Nat.cast : ℕ → ℝ) (WithTop.some g) = _ at hmap
    rw [WithTop.map_coe] at hmap
    exact ⟨g, rfl, (WithTop.coe_inj.1 hmap).symm⟩

/-- If `sliceGenus (torusKnot p q h) = g`, then `ν (torusKnot p q h) = g`. -/
theorem map_torusKnot_eq_of_sliceGenus_eq {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (h : IsCoprime p q)
    {g : ℕ} (hg : sliceGenus (torusKnot p q h) = (g : ℕ∞)) :
    ν (torusKnot p q h) = (g : ℝ) := by
  have hmap := @IsSliceTorusInvariant.map_torusKnot ν hν p q hp hq h
  rw [hg] at hmap
  change WithTop.map (Nat.cast : ℕ → ℝ) (WithTop.some g) = _ at hmap
  rw [WithTop.map_coe] at hmap
  exact (WithTop.coe_inj.1 hmap).symm

/-- Every slice-torus invariant is nonnegative on every positive torus knot `T(p, q)`. -/
theorem map_torusKnot_nonneg {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (h : IsCoprime p q) :
    0 ≤ ν (torusKnot p q h) := by
  obtain ⟨g, -, hνg⟩ := exists_sliceGenus_torusKnot_eq (ν := ν) hp hq h
  rw [hνg]
  exact Nat.cast_nonneg g

/-- Rotation invariance of a slice-torus invariant. -/
theorem map_rotate (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (a : Circle) : ν (K.rotate a) = ν K :=
  IsOrientedKnotInvariant.map_rotate K a

/-- Every slice-torus invariant vanishes on every smoothly slice knot. -/
theorem map_of_isSmoothlySlice
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsSmoothlySlice K) : ν K = 0 := by
  obtain ⟨Φ, hΦ⟩ := hK.elim
  have hle : |ν K| ≤ 0 := by
    simpa only [IsSmoothSliceDisc.genus_toSmoothSliceSurface, Nat.cast_zero] using
      hν.abs_le_genus hΦ.toSmoothSliceSurface
  exact abs_nonpos_iff.1 hle

/-- Every slice-torus invariant vanishes on the standard unknot. -/
theorem map_unknot : ν unknot = 0 :=
  map_of_isSmoothlySlice (ν := ν) isSmoothlySlice_unknot

/-- Every slice-torus invariant vanishes on every equatorial great circle in `S³`. -/
theorem map_greatCircle (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ν (SmoothCircleEmbedding.greatCircle ι) = 0 :=
  map_of_isSmoothlySlice (ν := ν) (isSmoothlySlice_greatCircle ι)

/-- Every slice-torus invariant vanishes on any knot smoothly concordant to an equatorial great
circle. -/
theorem map_of_concordant_greatCircle {ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : SmoothEmbedding.Concordant (SmoothCircleEmbedding.greatCircle ι) K) :
    ν K = 0 :=
  map_of_isSmoothlySlice (ν := ν) h.isSmoothlySlice

/-- Every slice-torus invariant vanishes on any knot smoothly concordant to `unknot`. -/
theorem map_of_concordant_unknot
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : SmoothEmbedding.Concordant unknot K) :
    ν K = 0 :=
  map_of_isSmoothlySlice (ν := ν) (isSmoothlySlice_of_concordant_unknot h)

/-- For a knot `K` in connected-sum position, a slice-torus invariant negates on the
connected-sum reverse mirror `SmoothCircleEmbedding.reverseMirror ι K`. -/
theorem map_reverseMirror {ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : SmoothCircleEmbedding.IsConnectedSumPosition ι K) :
    ν (SmoothCircleEmbedding.reverseMirror ι K) = -ν K := by
  have hsum := hν.map_connectedSum h h.reverseMirror
  have hzero : ν (SmoothCircleEmbedding.connectedSum K
      (SmoothCircleEmbedding.reverseMirror ι K) h h.reverseMirror) = 0 :=
    map_of_isSmoothlySlice (ν := ν)
      (SmoothCircleEmbedding.isSmoothlySlice_connectedSum_reverseMirror h)
  linarith

/-- **Reverse-mirror negation**: for every smooth knot `K` in `S³` (without assuming connected-sum
position), `ν (K.reverse.mirror) = -ν K`. -/
theorem map_reverse_mirror
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ν (SmoothCircleEmbedding.reverse K).mirror = -ν K := by
  obtain ⟨K', hK', hpos⟩ :=
    PaperLib.SmoothCircleEmbedding.exists_smoothAmbientIsotopic_isConnectedSumPosition_unknot K
  have h1 : ν K = ν K' := hν.map_of_smoothAmbientIsotopic hK'
  have h2 : ν (SmoothCircleEmbedding.reverse K).mirror =
      ν (SmoothCircleEmbedding.reverse K').mirror :=
    hν.map_of_smoothAmbientIsotopic (SmoothEmbedding.SmoothAmbientIsotopic.reverse hK').mirror
  have h3 : ν (SmoothCircleEmbedding.reverseMirror complexToEuclideanFour K') =
      ν (SmoothCircleEmbedding.reverse K').mirror :=
    hν.map_of_smoothAmbientIsotopic
      (PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_reverseMirror_reverse_mirror
        complexToEuclideanFour K')
  rw [h2, ← h3, map_reverseMirror (ν := ν) hpos, h1]

/-- **Mirror-reverse negation**: for every smooth knot `K` in `S³`, `ν (K.mirror.reverse) = -ν K`.
-/
theorem map_mirror_reverse
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ν (SmoothCircleEmbedding.reverse K.mirror) = -ν K := by
  rw [SmoothCircleEmbedding.reverse_mirror]
  exact map_reverse_mirror (ν := ν) K

/-- **Slice-difference invariance**: if `K₁` and `K₂` have ambient-isotopic connected-sum
representatives `K₁'` and `K₂'` whose connected sum `K₁' # (-K₂')` is smoothly slice, then
`ν K₁ = ν K₂`. -/
theorem map_eq_of_isSmoothlySlice_connectedSum_reverseMirror
    {ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {K₁ K₂ K₁' K₂' : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hiso₁ : K₁.SmoothAmbientIsotopic K₁') (hiso₂ : K₂.SmoothAmbientIsotopic K₂')
    (h₁ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₁')
    (h₂ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₂')
    (hslice : IsSmoothlySlice (SmoothCircleEmbedding.connectedSum K₁'
      (SmoothCircleEmbedding.reverseMirror ι K₂') h₁ h₂.reverseMirror)) :
    ν K₁ = ν K₂ := by
  have h0 : ν (SmoothCircleEmbedding.connectedSum K₁'
      (SmoothCircleEmbedding.reverseMirror ι K₂') h₁ h₂.reverseMirror) = 0 :=
    map_of_isSmoothlySlice (ν := ν) hslice
  rw [hν.map_connectedSum h₁ h₂.reverseMirror, map_reverseMirror (ν := ν) h₂] at h0
  rw [hν.map_of_smoothAmbientIsotopic hiso₁, hν.map_of_smoothAmbientIsotopic hiso₂]
  linarith

/-- **Concordance invariance in connected-sum position**: given a smooth concordance `F` from `K₁`
to `K₂` in connected-sum position, if smooth concordance preserves smooth sliceness, then
`ν K₁ = ν K₂`. -/
theorem map_eq_of_concordance_isConnectedSumPosition
    {ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {F : SmoothEmbedding.Concordance K₁ K₂}
    (hF : F.IsConnectedSumPosition ι)
    (hglue : ∀ {L₀ L₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
      SmoothEmbedding.Concordant L₀ L₁ → IsSmoothlySlice L₁ → IsSmoothlySlice L₀) :
    ν K₁ = ν K₂ := by
  have hconc : SmoothEmbedding.Concordant
      (SmoothCircleEmbedding.connectedSum K₁
        (SmoothCircleEmbedding.reverseMirror ι K₂) hF.initial hF.final.reverseMirror)
      (SmoothCircleEmbedding.connectedSum K₂
        (SmoothCircleEmbedding.reverseMirror ι K₂) hF.final hF.final.reverseMirror) :=
    SmoothCircleEmbedding.concordant_connectedSum_left hF hF.final.reverseMirror
  have hslice : IsSmoothlySlice (SmoothCircleEmbedding.connectedSum K₁
      (SmoothCircleEmbedding.reverseMirror ι K₂) hF.initial hF.final.reverseMirror) :=
    hglue hconc (SmoothCircleEmbedding.isSmoothlySlice_connectedSum_reverseMirror hF.final)
  exact map_eq_of_isSmoothlySlice_connectedSum_reverseMirror (ν := ν)
    (.refl K₁) (.refl K₂) hF.initial hF.final hslice

/-- Transport `IsSliceTorusInvariant` along pointwise equality of functions. -/
theorem of_eq
    {ν₁ ν₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ}
    [hν₁ : IsSliceTorusInvariant ν₁] (heq : ∀ K, ν₁ K = ν₂ K) :
    IsSliceTorusInvariant ν₂ where
  map_of_smoothAmbientIsotopic h := by
    rw [← heq, ← heq]
    exact hν₁.map_of_smoothAmbientIsotopic h
  map_compDiffeomorph h := by
    rw [← heq, ← heq]
    exact hν₁.map_compDiffeomorph h
  map_connectedSum h₁ h₂ := by
    rw [← heq, ← heq, ← heq]
    exact hν₁.map_connectedSum h₁ h₂
  abs_le_genus S := by
    rw [← heq]
    exact hν₁.abs_le_genus S
  map_torusKnot hp hq h := by
    rw [← heq]
    exact hν₁.map_torusKnot hp hq h

/-- **Convexity of slice-torus invariants** (Lewark 2014): for any `t ∈ [0, 1]`, the convex
combination `(1 - t) • ν₁ + t • ν₂` of two slice-torus invariants is again a slice-torus
invariant. -/
theorem convex_comb
    {ν₁ ν₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ}
    [hν₁ : IsSliceTorusInvariant ν₁] [hν₂ : IsSliceTorusInvariant ν₂]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsSliceTorusInvariant (fun K ↦ (1 - t) * ν₁ K + t * ν₂ K) where
  map_of_smoothAmbientIsotopic h := by
    rw [hν₁.map_of_smoothAmbientIsotopic h, hν₂.map_of_smoothAmbientIsotopic h]
  map_compDiffeomorph h := by
    rw [hν₁.map_compDiffeomorph h, hν₂.map_compDiffeomorph h]
  map_connectedSum h₁ h₂ := by
    rw [hν₁.map_connectedSum h₁ h₂, hν₂.map_connectedSum h₁ h₂]
    ring
  abs_le_genus {K} S := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
    calc
      |(1 - t) * ν₁ K + t * ν₂ K|
          ≤ |(1 - t) * ν₁ K| + |t * ν₂ K| := abs_add_le _ _
      _ = (1 - t) * |ν₁ K| + t * |ν₂ K| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ ≤ (1 - t) * (S.genus : ℝ) + t * (S.genus : ℝ) := by
          gcongr
          · exact hν₁.abs_le_genus S
          · exact hν₂.abs_le_genus S
      _ = (S.genus : ℝ) := by ring
  map_torusKnot hp hq h := by
    obtain ⟨g, hg, hν₁g⟩ := exists_sliceGenus_torusKnot_eq (ν := ν₁) hp hq h
    have hν₂g := map_torusKnot_eq_of_sliceGenus_eq (ν := ν₂) hp hq h hg
    rw [hg, hν₁g, hν₂g]
    have hsum : (1 - t) * (g : ℝ) + t * (g : ℝ) = (g : ℝ) := by ring
    change WithTop.map (Nat.cast : ℕ → ℝ) (WithTop.some g) =
      (((1 - t) * (g : ℝ) + t * (g : ℝ) : ℝ) : WithTop ℝ)
    rw [WithTop.map_coe, hsum]

end IsSliceTorusInvariant

/-- **Convexity of Conway mutation invariance**: any affine (in particular convex) combination of
Conway mutation invariant functions is Conway mutation invariant. -/
theorem IsConwayMutationInvariant.convex_comb
    {ν₁ ν₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ}
    [hν₁ : IsConwayMutationInvariant ν₁] [hν₂ : IsConwayMutationInvariant ν₂] (t : ℝ) :
    IsConwayMutationInvariant (fun K ↦ (1 - t) * ν₁ K + t * ν₂ K) where
  map_of_isConwayMutant h := by
    rw [hν₁.map_of_isConwayMutant h, hν₂.map_of_isConwayMutant h]

/-- Negative witness: no nonzero constant function is a slice-torus invariant, because every
slice-torus invariant must vanish on `unknot`. -/
theorem not_isSliceTorusInvariant_const_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSliceTorusInvariant (fun _ ↦ c) := by
  intro h
  exact hc h.map_unknot

/-- Consistency witness for the non-torus slice-torus axioms: the identically zero knot function
is an oriented knot invariant, Conway mutation invariant, additive under connected sum, and bounded
in absolute value by the genus of every smooth slice surface. -/
theorem zero_satisfies_nonTorus_sliceTorus_axioms :
    let ν : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ := fun _ ↦ 0
    IsOrientedKnotInvariant ν ∧
    IsConwayMutationInvariant ν ∧
    (∀ {ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
      {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (h₁ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₁)
      (h₂ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₂),
      ν (SmoothCircleEmbedding.connectedSum K₁ K₂ h₁ h₂) = ν K₁ + ν K₂) ∧
    (∀ {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (S : SmoothSliceSurface K), |ν K| ≤ (S.genus : ℝ)) :=
  ⟨isOrientedKnotInvariant_const 0, isConwayMutationInvariant_const 0,
    fun _ _ ↦ (add_zero 0).symm, fun S ↦ by simp⟩

end TauCeti

namespace PaperLib.KnotTheory.Slice

/-- The real vector subspace of `(SmoothCircleEmbedding (𝓡 3) (sphere 0 1) → ℝ)` spanned by all
smooth slice-torus invariants `TauCeti.IsSliceTorusInvariant`. -/
def sliceTorusSpan :
    Submodule ℝ
      (TauCeti.SmoothCircleEmbedding (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ) :=
  Submodule.span ℝ {ν | TauCeti.IsSliceTorusInvariant ν}

end PaperLib.KnotTheory.Slice

end
