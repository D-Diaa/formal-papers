module

public import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame
public import PaperLib.Topology.Grassmannian.SchubertRank

import Mathlib.Topology.Homotopy.Lifting

/-!
# Equal-Norm Grassmannian Locus, Moment Map, Hilbert--Mumford Polytope, and Descent

This module develops the torus moment map, energy functional, Hilbert--Mumford moment polytope
criterion, real descent, and covering-space homotopy lifting on finite real, complex, and oriented
Grassmannians (`TauCeti.finiteGrassmannian` and `TauCeti.finiteOrientedGrassmannian`):

1. **Moment map, energy functional, and equal-norm locus**: the torus moment map
   `momentMap V = (‖P_V e_0‖^2, ..., ‖P_V e_{N-1}‖^2)`, trace identity `∑ i, momentMap V i = r`,
   equal-norm target `equalNormTarget r N = (r / N, ..., r / N)`, closed equal-norm locus
   `equalNormLocus 𝕜 r N`, Schur--Horn exclusion
   `equalNormLocus 𝕜 r N ⊆ (unstableLocus 𝕜 r N)ᶜ`, shifted energy identity
   `momentEnergy V = ‖momentMap V - equalNormTarget r N‖^2 + r^2 / N` (for `0 < N`) with exact
   minimizer characterization, conjugation and complexification invariance, and the oriented
   equal-norm locus `orientedEqualNormLocus`.
2. **Unconditional Hilbert--Mumford polytope criterion**: for every `[RCLike 𝕜]`, `r : ℕ`, and
   `0 < N`, a plane `V : finiteGrassmannian 𝕜 r N` satisfies
   `equalNormTarget r N ∈ pluckerPolytope V` if and only if `V ∉ unstableLocus 𝕜 r N`, proved
   unconditionally via hyperplane separation, coordinate sorting, greedy basis extraction, and
   summation by parts.
3. **Real descent and covering-space homotopy lifting**: general covering-space lifting of strong
   deformation retractions (`isStrongDeformationRetract_preimage_of_isCoveringMap`), real descent
   from a conjugation-invariant complex strong deformation retraction
   (`HasConjInvariantComplexSDR`), and unconditional lifting to the oriented Grassmannian
   `finiteOrientedGrassmannian r N`.
4. **Base-case (under standard Lean axioms) witnesses**: explicit equal-norm and unstable lines in
   `finiteGrassmannian ℝ 1 2` together with an unconditional proof under standard Lean axioms of
   `HasConjInvariantComplexSDR 1 2` (and hence strong deformation retractions on real and oriented
   `Gr_1(ℝ^2)`).

## Main declarations

* `TauCeti.finiteGrassmannian.momentMap`
* `TauCeti.finiteGrassmannian.sum_momentMap`
* `TauCeti.finiteGrassmannian.equalNormTarget`
* `TauCeti.finiteGrassmannian.equalNormLocus`
* `TauCeti.finiteGrassmannian.isClosed_equalNormLocus`
* `TauCeti.finiteGrassmannian.mem_equalNormLocus_iff_momentMap_eq`
* `TauCeti.finiteGrassmannian.equalNormLocus_subset_compl_unstableLocus`
* `TauCeti.finiteGrassmannian.momentEnergy`
* `TauCeti.finiteGrassmannian.momentEnergy_eq_norm_sub_sq_add`
* `TauCeti.finiteGrassmannian.div_le_momentEnergy`
* `TauCeti.finiteGrassmannian.momentEnergy_eq_div_iff`
* `TauCeti.finiteGrassmannian.momentMap_conjMap`
* `TauCeti.finiteGrassmannian.momentMap_toComplex`
* `TauCeti.finiteOrientedGrassmannian.orientedEqualNormLocus`
* `TauCeti.finiteGrassmannian.basisIndicator`
* `TauCeti.finiteGrassmannian.pluckerPolytope`
* `TauCeti.finiteGrassmannian.IsHilbertMumfordSemistable`
* `TauCeti.finiteGrassmannian.isHilbertMumfordSemistable_iff_notMem_unstableLocus`
* `TauCeti.isStrongDeformationRetract_preimage_of_isCoveringMap`
* `TauCeti.finiteGrassmannian.HasConjInvariantComplexSDR`
* `TauCeti.finiteGrassmannian.HasConjInvariantComplexSDR.isStrongDeformationRetract_real`
* `TauCeti.finiteOrientedGrassmannian.isStrongDeformationRetract_orientedEqualNormLocus_of_real`
* `TauCeti.finiteOrientedGrassmannian.isStrongDeformationRetract_orientedEqualNormLocus_of_complex`
* `TauCeti.finiteGrassmannian.hasConjInvariantComplexSDR_one_two`
-/

@[expose] public section

noncomputable section

open Module Set Topology
open scoped ContinuousMap InnerProductSpace

namespace TauCeti

/-! ### 1. Moment map, energy functional, and equal-norm locus -/

namespace finiteGrassmannian

section MomentMapAndEqualNorm

/-- The equal-norm locus `equalNormLocus 𝕜 r N ⊆ finiteGrassmannian 𝕜 r N`, consisting of `r`-planes
whose Han--Larson projected Parseval frame is equal-norm. -/
def equalNormLocus (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) : Set (finiteGrassmannian 𝕜 r N) :=
  {V | FiniteFrame.IsEqualNorm (FiniteFrame.projFrame V.toEuclidean)}

/-- The equal-norm target vector `(r / N, ..., r / N) ∈ EuclideanSpace ℝ (Fin N)`. -/
def equalNormTarget (r N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun _ ↦ (r : ℝ) / (N : ℝ)

/-- Definitional formula for `equalNormTarget`. -/
theorem equalNormTarget_def (r N : ℕ) :
    equalNormTarget r N = WithLp.toLp 2 fun _ ↦ (r : ℝ) / (N : ℝ) :=
  rfl

/-- Coordinate evaluation of `equalNormTarget`. -/
@[simp, grind =]
theorem equalNormTarget_apply (r N : ℕ) (i : Fin N) :
    equalNormTarget r N i = (r : ℝ) / (N : ℝ) :=
  rfl

/-- When `0 < N`, the coordinates of `equalNormTarget r N` sum to `r`. -/
theorem sum_equalNormTarget {r N : ℕ} (hN : 0 < N) :
    ∑ i : Fin N, equalNormTarget r N i = (r : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Finset.sum_const, mul_div_cancel₀ _ hN']

/-- When `0 < N`, `‖equalNormTarget r N‖ ^ 2 = r ^ 2 / N`. -/
theorem norm_equalNormTarget_sq {r N : ℕ} (hN : 0 < N) :
    ‖equalNormTarget r N‖ ^ 2 = (r : ℝ) ^ 2 / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [EuclideanSpace.norm_sq_eq]
  simp only [equalNormTarget_apply, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- The torus moment map `μ(V) = (‖P_V e_0‖^2, ..., ‖P_V e_{N-1}‖^2) ∈ EuclideanSpace ℝ (Fin N)`
on `finiteGrassmannian 𝕜 r N`. -/
def momentMap (V : finiteGrassmannian 𝕜 r N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ ‖V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2

/-- Definitional formula for `momentMap`. -/
theorem momentMap_def (V : finiteGrassmannian 𝕜 r N) :
    momentMap V =
      WithLp.toLp 2 fun i ↦ ‖V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 :=
  rfl

/-- Coordinate evaluation of `momentMap`. -/
@[simp, grind =]
theorem momentMap_apply (V : finiteGrassmannian 𝕜 r N) (i : Fin N) :
    momentMap V i = ‖V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 :=
  rfl

/-- Every coordinate of `momentMap V` is nonnegative. -/
theorem momentMap_nonneg (V : finiteGrassmannian 𝕜 r N) (i : Fin N) : 0 ≤ momentMap V i :=
  sq_nonneg _

/-- Each coordinate `momentMap V i` equals the squared norm of
`FiniteFrame.projFrame V.toEuclidean i`. -/
theorem momentMap_apply_eq_norm_projFrame_sq (V : finiteGrassmannian 𝕜 r N) (i : Fin N) :
    momentMap V i = ‖FiniteFrame.projFrame V.toEuclidean i‖ ^ 2 :=
  (FiniteFrame.norm_projFrame_sq V.toEuclidean i).symm

/-- Continuity of the moment map `momentMap`. -/
@[fun_prop]
theorem continuous_momentMap : Continuous (momentMap (𝕜 := 𝕜) (r := r) (N := N)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp <|
    continuous_pi fun i ↦
      (continuous_norm.comp <|
        (continuous_eval_const (EuclideanSpace.single i (1 : 𝕜))).comp
          continuous_starProjection_toEuclidean).pow 2

/-- **Trace law for the moment map.** The coordinates of `momentMap V` sum to `r`. -/
theorem sum_momentMap (V : finiteGrassmannian 𝕜 r N) :
    ∑ i : Fin N, momentMap V i = (r : ℝ) := by
  simp_rw [momentMap_apply_eq_norm_projFrame_sq]
  rw [(FiniteFrame.isParseval_projFrame V.toEuclidean).sum_norm_sq_eq_finrank, finrank_toEuclidean]

/-- Complementary projection identity for the moment map: `μ(Vᗮ)_i = 1 - μ(V)_i`. -/
theorem momentMap_orthogonal (V : finiteGrassmannian 𝕜 r N) (i : Fin N) :
    momentMap V.orthogonal i = 1 - momentMap V i := by
  rw [momentMap_apply, toEuclidean_orthogonal,
    FiniteFrame.norm_starProjection_orthogonal_single_sq V.toEuclidean i, momentMap_apply]

/-- Definitional membership characterization for `equalNormLocus`. -/
theorem mem_equalNormLocus_iff (V : finiteGrassmannian 𝕜 r N) :
    V ∈ equalNormLocus 𝕜 r N ↔ FiniteFrame.IsEqualNorm (FiniteFrame.projFrame V.toEuclidean) :=
  Iff.rfl

/-- `V ∈ equalNormLocus 𝕜 r N` if and only if all coordinates of `momentMap V` are equal. -/
theorem mem_equalNormLocus_iff_forall_momentMap_eq (V : finiteGrassmannian 𝕜 r N) :
    V ∈ equalNormLocus 𝕜 r N ↔ ∀ i j : Fin N, momentMap V i = momentMap V j := by
  rw [mem_equalNormLocus_iff, FiniteFrame.isEqualNorm_iff_norm_sq]
  simp_rw [← momentMap_apply_eq_norm_projFrame_sq]

/-- When `0 < N`, `V ∈ equalNormLocus 𝕜 r N` if and only if `momentMap V = equalNormTarget r N`. -/
theorem mem_equalNormLocus_iff_momentMap_eq (hN : 0 < N) (V : finiteGrassmannian 𝕜 r N) :
    V ∈ equalNormLocus 𝕜 r N ↔ momentMap V = equalNormTarget r N := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [mem_equalNormLocus_iff, FiniteFrame.isEqualNorm_projFrame_iff_forall_norm_sq_eq,
    finrank_toEuclidean, Fintype.card_fin]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) h⟩

/-- The equal-norm locus `equalNormLocus 𝕜 r N` is closed in `finiteGrassmannian 𝕜 r N`. -/
theorem isClosed_equalNormLocus : IsClosed (equalNormLocus 𝕜 r N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have huniv : equalNormLocus 𝕜 r 0 = Set.univ := by
      ext V
      simp only [mem_equalNormLocus_iff_forall_momentMap_eq, Set.mem_univ, iff_true]
      exact fun i ↦ Fin.elim0 i
    rw [huniv]
    exact isClosed_univ
  · have hpre : equalNormLocus 𝕜 r N = momentMap ⁻¹' {equalNormTarget r N} := by
      ext V; exact mem_equalNormLocus_iff_momentMap_eq hN V
    rw [hpre]
    exact isClosed_singleton.preimage continuous_momentMap

/-- Complementary orthogonal planes preserve and reflect membership in `equalNormLocus`. -/
theorem orthogonal_mem_equalNormLocus_iff (V : finiteGrassmannian 𝕜 r N) :
    V.orthogonal ∈ equalNormLocus 𝕜 (N - r) N ↔ V ∈ equalNormLocus 𝕜 r N := by
  rw [mem_equalNormLocus_iff, mem_equalNormLocus_iff, toEuclidean_orthogonal]
  exact (FiniteFrame.isEqualNorm_projFrame_orthogonal_iff V.toEuclidean).symm

/-- **Schur--Horn exclusion.** Every equal-norm plane lies outside the unstable locus:
`equalNormLocus 𝕜 r N ⊆ (unstableLocus 𝕜 r N)ᶜ`. -/
theorem equalNormLocus_subset_compl_unstableLocus :
    equalNormLocus 𝕜 r N ⊆ (unstableLocus 𝕜 r N)ᶜ := by
  intro V hV hU
  rw [mem_unstableLocus_iff] at hU
  obtain ⟨ℓ, I, hpair, hrank⟩ := hU
  have hEP : FiniteFrame.IsEqualNormParseval 𝕜 (FiniteFrame.projFrame V.toEuclidean) :=
    ⟨FiniteFrame.isParseval_projFrame V.toEuclidean, hV⟩
  have hbound := hEP.card_mul_finrank_le_finrank_span_mul_card I
  have hmap : Submodule.map V.toEuclidean.subtype
      (Submodule.span 𝕜 (FiniteFrame.projFrame V.toEuclidean '' (I : Set (Fin N)))) =
      projCoordSpan V I := by
    rw [Submodule.map_span, Set.image_image, projCoordSpan_def]; rfl
  have hfin : Module.finrank 𝕜
      (Submodule.span 𝕜 (FiniteFrame.projFrame V.toEuclidean '' (I : Set (Fin N)))) =
      Module.finrank 𝕜 (projCoordSpan V I) := by
    rw [← Submodule.finrank_map_subtype_eq V.toEuclidean, hmap]
  rw [finrank_toEuclidean, hfin, Fintype.card_fin] at hbound
  have hle : (Module.finrank 𝕜 (projCoordSpan V I) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hrank
  have hlt : (ℓ : ℝ) * (N : ℝ) < (I.card : ℝ) * (r : ℝ) := by exact_mod_cast hpair.2
  linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- The moment energy functional `momentEnergy V = ∑ i, (momentMap V i) ^ 2 = ‖momentMap V‖ ^ 2`.
-/
def momentEnergy (V : finiteGrassmannian 𝕜 r N) : ℝ :=
  ∑ i : Fin N, (momentMap V i) ^ 2

/-- Definitional formula for `momentEnergy`. -/
theorem momentEnergy_def (V : finiteGrassmannian 𝕜 r N) :
    momentEnergy V = ∑ i : Fin N, (momentMap V i) ^ 2 :=
  rfl

/-- `momentEnergy V` equals the squared Euclidean norm `‖momentMap V‖ ^ 2`. -/
theorem momentEnergy_eq_norm_momentMap_sq (V : finiteGrassmannian 𝕜 r N) :
    momentEnergy V = ‖momentMap V‖ ^ 2 := by
  rw [momentEnergy_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Continuity of `momentEnergy`. -/
@[fun_prop]
theorem continuous_momentEnergy : Continuous (momentEnergy (𝕜 := 𝕜) (r := r) (N := N)) := by
  have heq : momentEnergy (𝕜 := 𝕜) (r := r) (N := N) = fun V ↦ ‖momentMap V‖ ^ 2 :=
    funext momentEnergy_eq_norm_momentMap_sq
  rw [heq]
  exact (continuous_norm.comp continuous_momentMap).pow 2

/-- **Shifted energy identity.** When `0 < N`,
`momentEnergy V = ‖momentMap V - equalNormTarget r N‖ ^ 2 + r ^ 2 / N`. -/
theorem momentEnergy_eq_norm_sub_sq_add (hN : 0 < N) (V : finiteGrassmannian 𝕜 r N) :
    momentEnergy V = ‖momentMap V - equalNormTarget r N‖ ^ 2 + (r : ℝ) ^ 2 / (N : ℝ) := by
  have hinner : ⟪momentMap V, equalNormTarget r N⟫_ℝ = (r : ℝ) ^ 2 / (N : ℝ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, equalNormTarget_apply, ← Finset.mul_sum,
      sum_momentMap]
    ring
  have hsub := norm_sub_sq_real (momentMap V) (equalNormTarget r N)
  rw [← momentEnergy_eq_norm_momentMap_sq, hinner, norm_equalNormTarget_sq hN] at hsub
  linarith

/-- **Global energy lower bound.** When `0 < N`, `r ^ 2 / N ≤ momentEnergy V` for all `V`. -/
theorem div_le_momentEnergy (hN : 0 < N) (V : finiteGrassmannian 𝕜 r N) :
    (r : ℝ) ^ 2 / (N : ℝ) ≤ momentEnergy V := by
  rw [momentEnergy_eq_norm_sub_sq_add hN V]
  linarith [sq_nonneg ‖momentMap V - equalNormTarget r N‖]

/-- **Minimizer characterization of the energy functional.** When `0 < N`, `momentEnergy V` attains
its global minimum `r ^ 2 / N` if and only if `V ∈ equalNormLocus 𝕜 r N`. -/
theorem momentEnergy_eq_div_iff (hN : 0 < N) (V : finiteGrassmannian 𝕜 r N) :
    momentEnergy V = (r : ℝ) ^ 2 / (N : ℝ) ↔ V ∈ equalNormLocus 𝕜 r N := by
  rw [momentEnergy_eq_norm_sub_sq_add hN V, mem_equalNormLocus_iff_momentMap_eq hN V]
  constructor
  · intro h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  · intro h
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]

end MomentMapAndEqualNorm

/-! ### 1b. Conjugation and complexification invariance -/

section ConjugationAndComplexification

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

private def conjVec (x : EuclideanSpace 𝕜 (Fin N)) : EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 (star x.ofLp)

private theorem norm_conjVec (x : EuclideanSpace 𝕜 (Fin N)) : ‖conjVec x‖ = ‖x‖ := by
  simp [conjVec, EuclideanSpace.norm_eq]

private theorem inner_conjVec (x y : EuclideanSpace 𝕜 (Fin N)) :
    ⟪conjVec x, conjVec y⟫_𝕜 = star ⟪x, y⟫_𝕜 := by
  simp [conjVec, PiLp.inner_apply, mul_comm]

private theorem conjVec_sub (x y : EuclideanSpace 𝕜 (Fin N)) :
    conjVec (x - y) = conjVec x - conjVec y := by
  ext j; simp [conjVec]

private theorem conjVec_single (i : Fin N) :
    conjVec (EuclideanSpace.single i (1 : 𝕜)) = EuclideanSpace.single i (1 : 𝕜) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [conjVec]
  · simp [conjVec, hji]

private theorem starProjection_conjMap_single (V : finiteGrassmannian 𝕜 r N) (i : Fin N) :
    (conjMap V).toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜)) =
      conjVec (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [mem_toEuclidean, mem_conjMap_iff]
    simpa [conjVec, star_star] using
      mem_toEuclidean.mp (V.toEuclidean.starProjection_apply_mem (EuclideanSpace.single i (1 : 𝕜)))
  · have hwc : conjVec w ∈ V.toEuclidean := by
      rw [mem_toEuclidean] at hw ⊢; rwa [mem_conjMap_iff] at hw
    have horth := (Submodule.mem_orthogonal V.toEuclidean _).mp
      (V.toEuclidean.sub_starProjection_mem_orthogonal (EuclideanSpace.single i (1 : 𝕜)))
      (conjVec w) hwc
    have hsub : EuclideanSpace.single i (1 : 𝕜) -
        conjVec (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))) =
        conjVec (EuclideanSpace.single i (1 : 𝕜) -
          V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))) := by
      rw [conjVec_sub, conjVec_single]
    have hwc2 : conjVec (conjVec w) = w := by ext j; simp [conjVec]
    rw [hsub, ← hwc2, inner_conjVec, ← inner_conj_symm, horth, map_zero, star_zero]

/-- Coordinatewise conjugation preserves the moment map. -/
@[simp, grind =]
theorem momentMap_conjMap (V : finiteGrassmannian 𝕜 r N) :
    momentMap (conjMap V) = momentMap V := by
  ext i
  rw [momentMap_apply, momentMap_apply, starProjection_conjMap_single, norm_conjVec]

private def ofRealVec (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j ↦ (x j : ℂ)

private theorem norm_ofRealVec_sq (x : EuclideanSpace ℝ (Fin N)) :
    ‖ofRealVec x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [ofRealVec]

private theorem starProjection_toComplex_single (V : finiteGrassmannian ℝ r N) (i : Fin N) :
    (toComplex V).toEuclidean.starProjection (EuclideanSpace.single i (1 : ℂ)) =
      ofRealVec (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : ℝ))) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [mem_toEuclidean, mem_toComplex_iff]
    have hmem := mem_toEuclidean.mp
      (V.toEuclidean.starProjection_apply_mem (EuclideanSpace.single i (1 : ℝ)))
    exact ⟨by simpa [ofRealVec] using hmem,
      by simp [ofRealVec, show (fun _ : Fin N ↦ (0 : ℝ)) = 0 from rfl]⟩
  · rw [mem_toEuclidean, mem_toComplex_iff] at hw
    have hre := V.toEuclidean.starProjection_inner_eq_zero
      (EuclideanSpace.single i (1 : ℝ)) (WithLp.toLp 2 fun j ↦ (w j).re)
      (mem_toEuclidean.mpr (by simpa using hw.1))
    have him := V.toEuclidean.starProjection_inner_eq_zero
      (EuclideanSpace.single i (1 : ℝ)) (WithLp.toLp 2 fun j ↦ (w j).im)
      (mem_toEuclidean.mpr (by simpa using hw.2))
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      PiLp.sub_apply] at hre him ⊢
    have hsum : ∑ j : Fin N, w j *
        star ((EuclideanSpace.single i (1 : ℂ)) j -
          ofRealVec (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : ℝ))) j) =
        ((∑ j : Fin N, (w j).re * ((EuclideanSpace.single i (1 : ℝ)) j -
          (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : ℝ))) j) : ℝ) : ℂ) +
        Complex.I * ((∑ j : Fin N, (w j).im * ((EuclideanSpace.single i (1 : ℝ)) j -
          (V.toEuclidean.starProjection (EuclideanSpace.single i (1 : ℝ))) j) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; apply Complex.ext <;> simp [ofRealVec]
      · apply Complex.ext <;> simp [ofRealVec, hj]
    rw [hsum, hre, him]; simp

/-- Complexification preserves the moment map. -/
@[simp, grind =]
theorem momentMap_toComplex (V : finiteGrassmannian ℝ r N) :
    momentMap (toComplex V) = momentMap V := by
  ext i
  rw [momentMap_apply, momentMap_apply, starProjection_toComplex_single, norm_ofRealVec_sq]

/-- Coordinatewise conjugation preserves and reflects membership in `equalNormLocus`. -/
@[simp]
theorem conjMap_mem_equalNormLocus_iff (V : finiteGrassmannian 𝕜 r N) :
    conjMap V ∈ equalNormLocus 𝕜 r N ↔ V ∈ equalNormLocus 𝕜 r N := by
  simp only [mem_equalNormLocus_iff_forall_momentMap_eq, momentMap_conjMap]

/-- Complexification preserves and reflects membership in `equalNormLocus`. -/
@[simp]
theorem toComplex_mem_equalNormLocus_iff (V : finiteGrassmannian ℝ r N) :
    toComplex V ∈ equalNormLocus ℂ r N ↔ V ∈ equalNormLocus ℝ r N := by
  simp only [mem_equalNormLocus_iff_forall_momentMap_eq, momentMap_toComplex]

/-- Coordinatewise conjugation preserves `momentEnergy`. -/
@[simp, grind =]
theorem momentEnergy_conjMap (V : finiteGrassmannian 𝕜 r N) :
    momentEnergy (conjMap V) = momentEnergy V := by
  simp only [momentEnergy_def, momentMap_conjMap]

/-- Complexification preserves `momentEnergy`. -/
@[simp, grind =]
theorem momentEnergy_toComplex (V : finiteGrassmannian ℝ r N) :
    momentEnergy (toComplex V) = momentEnergy V := by
  simp only [momentEnergy_def, momentMap_toComplex]

/-- Preimage of the complex equal-norm locus under `toComplex` is the real equal-norm locus. -/
theorem preimage_toComplex_equalNormLocus :
    toComplex ⁻¹' equalNormLocus ℂ r N = equalNormLocus ℝ r N := by
  ext V; exact toComplex_mem_equalNormLocus_iff V

/-- Preimage of `(unstableLocus ℂ r N)ᶜ` under `toComplex` is `(unstableLocus ℝ r N)ᶜ`. -/
theorem preimage_toComplex_compl_unstableLocus :
    toComplex ⁻¹' (unstableLocus ℂ r N)ᶜ = (unstableLocus ℝ r N)ᶜ := by
  ext V; simp [toComplex_mem_unstableLocus_iff]

end ConjugationAndComplexification

end finiteGrassmannian

namespace finiteOrientedGrassmannian

section OrientedEqualNormLocus

/-- The oriented equal-norm locus `orientedEqualNormLocus r N ⊆ finiteOrientedGrassmannian r N`,
defined as the preimage of `finiteGrassmannian.equalNormLocus ℝ r N` under orientation forgetting.
-/
def orientedEqualNormLocus (r : ℕ+) (N : ℕ) : Set (finiteOrientedGrassmannian r N) :=
  forget ⁻¹' finiteGrassmannian.equalNormLocus ℝ r N

/-- Membership characterization for `orientedEqualNormLocus`. -/
@[simp]
theorem mem_orientedEqualNormLocus_iff (r : ℕ+) {N : ℕ} (p : finiteOrientedGrassmannian r N) :
    p ∈ orientedEqualNormLocus r N ↔ p.proj ∈ finiteGrassmannian.equalNormLocus ℝ r N :=
  Iff.rfl

/-- `orientedEqualNormLocus r N` is closed in `finiteOrientedGrassmannian r N`. -/
theorem isClosed_orientedEqualNormLocus (r : ℕ+) (N : ℕ) :
    IsClosed (orientedEqualNormLocus r N) :=
  finiteGrassmannian.isClosed_equalNormLocus.preimage forget.continuous

/-- Every oriented equal-norm plane lies outside `orientedUnstableLocus r N`. -/
theorem orientedEqualNormLocus_subset_compl_orientedUnstableLocus (r : ℕ+) (N : ℕ) :
    orientedEqualNormLocus r N ⊆ (finiteGrassmannian.orientedUnstableLocus r N)ᶜ :=
  fun _ hp ↦ finiteGrassmannian.equalNormLocus_subset_compl_unstableLocus hp

end OrientedEqualNormLocus

end finiteOrientedGrassmannian

/-! ### 2. Unconditional Hilbert--Mumford polytope criterion -/

namespace finiteGrassmannian

section HilbertMumfordPolytope

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Indicator vector `1_B ∈ EuclideanSpace ℝ (Fin N)` of a subset `B : Finset (Fin N)`. -/
def basisIndicator (B : Finset (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ if i ∈ B then (1 : ℝ) else 0

/-- Definitional formula for `basisIndicator`. -/
theorem basisIndicator_def (B : Finset (Fin N)) :
    basisIndicator B = WithLp.toLp 2 fun i ↦ if i ∈ B then (1 : ℝ) else 0 :=
  rfl

/-- Coordinate evaluation of `basisIndicator`. -/
@[simp, grind =]
theorem basisIndicator_apply (B : Finset (Fin N)) (i : Fin N) :
    basisIndicator B i = if i ∈ B then (1 : ℝ) else 0 :=
  rfl

/-- Inner product of any vector `a` with `basisIndicator B` is `∑ i ∈ B, a i`. -/
theorem inner_basisIndicator (a : EuclideanSpace ℝ (Fin N)) (B : Finset (Fin N)) :
    ⟪a, basisIndicator B⟫_ℝ = ∑ i ∈ B, a i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, basisIndicator_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- The Hilbert--Mumford moment polytope of `V`: the convex hull of
`{basisIndicator B | B ∈ pluckerSupport V}` in `EuclideanSpace ℝ (Fin N)`. -/
def pluckerPolytope (V : finiteGrassmannian 𝕜 r N) : Set (EuclideanSpace ℝ (Fin N)) :=
  convexHull ℝ (basisIndicator '' pluckerSupport V)

/-- Definitional formula for `pluckerPolytope`. -/
theorem pluckerPolytope_def (V : finiteGrassmannian 𝕜 r N) :
    pluckerPolytope V = convexHull ℝ (basisIndicator '' pluckerSupport V) :=
  rfl

/-- `pluckerPolytope V` is convex. -/
theorem convex_pluckerPolytope (V : finiteGrassmannian 𝕜 r N) : Convex ℝ (pluckerPolytope V) :=
  convex_convexHull ℝ _

/-- `pluckerPolytope V` is compact. -/
theorem isCompact_pluckerPolytope (V : finiteGrassmannian 𝕜 r N) : IsCompact (pluckerPolytope V) :=
  (Set.toFinite (basisIndicator '' pluckerSupport V)).isCompact_convexHull ℝ

/-- `pluckerPolytope V` is closed. -/
theorem isClosed_pluckerPolytope (V : finiteGrassmannian 𝕜 r N) : IsClosed (pluckerPolytope V) :=
  (isCompact_pluckerPolytope V).isClosed

/-- `pluckerPolytope V` is nonempty. -/
theorem nonempty_pluckerPolytope (V : finiteGrassmannian 𝕜 r N) : (pluckerPolytope V).Nonempty := by
  obtain ⟨B, hB⟩ := nonempty_pluckerSupport V
  exact ⟨basisIndicator B, subset_convexHull ℝ _ ⟨B, hB, rfl⟩⟩

/-- Hilbert--Mumford polytope semistability: `equalNormTarget r N ∈ pluckerPolytope V`. -/
def IsHilbertMumfordSemistable (V : finiteGrassmannian 𝕜 r N) : Prop :=
  equalNormTarget r N ∈ pluckerPolytope V

/-- Definitional formula for `IsHilbertMumfordSemistable`. -/
theorem isHilbertMumfordSemistable_def (V : finiteGrassmannian 𝕜 r N) :
    IsHilbertMumfordSemistable V = (equalNormTarget r N ∈ pluckerPolytope V) :=
  rfl

/-- Characterization of `IsHilbertMumfordSemistable`. -/
@[simp, grind =]
theorem isHilbertMumfordSemistable_iff (V : finiteGrassmannian 𝕜 r N) :
    IsHilbertMumfordSemistable V ↔ equalNormTarget r N ∈ pluckerPolytope V :=
  Iff.rfl

private theorem sum_range_succ_mul_diff (g d : ℕ → ℝ) (hd0 : d 0 = 0) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), g j * (d (j + 1) - d j) =
      g m * d (m + 1) + ∑ k ∈ Finset.range m, d (k + 1) * (g k - g (k + 1))
  | 0 => by simp [hd0]
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_succ_mul_diff g d hd0 m, Finset.sum_range_succ]
      ring

private theorem projCoordSpan_insert (V : finiteGrassmannian 𝕜 r N) (i : Fin N)
    (I : Finset (Fin N)) :
    projCoordSpan V (insert i I) =
      projCoordSpan V I ⊔
        (𝕜 ∙ V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))) := by
  rw [projCoordSpan_def, projCoordSpan_def, Finset.coe_insert, Set.image_insert_eq,
    Submodule.span_insert, sup_comm]

private theorem finrank_sup_span_singleton_of_notMem {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (S : Submodule 𝕜 E) {v : E} (hv : v ∉ S) :
    Module.finrank 𝕜 ↥(S ⊔ (𝕜 ∙ v)) = Module.finrank 𝕜 S + 1 := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ S.zero_mem)
  have hinf : S ⊓ (𝕜 ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxS, hxv⟩ := Submodule.mem_inf.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using S.smul_mem c⁻¹ hxS) hv
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (𝕜 ∙ v)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum
  exact hsum

private theorem projCoordSpan_univ (V : finiteGrassmannian 𝕜 r N) :
    projCoordSpan V Finset.univ = V.toEuclidean := by
  have huniv : coordSubspace 𝕜 N Finset.univ = ⊤ := by ext x; simp [mem_coordSubspace_iff]
  rw [projCoordSpan_eq_map_coordSubspace, huniv, Submodule.map_top]
  exact Submodule.range_starProjection V.toEuclidean

private theorem strongDual_euclideanSpace_apply
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    f x = ∑ i : Fin N, x i * f (EuclideanSpace.single i (1 : ℝ)) := by
  have hx : x = ∑ i : Fin N, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  conv_lhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

private theorem notMem_pluckerPolytope_of_mem_unstableLocus {V : finiteGrassmannian 𝕜 r N}
    (hU : V ∈ unstableLocus 𝕜 r N) : equalNormTarget r N ∉ pluckerPolytope V := by
  classical
  intro hmem
  obtain ⟨ℓ, I, hpair, hrank⟩ := (mem_unstableLocus_iff V).mp hU
  let a : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ if i ∈ I then -((N : ℝ) - (I.card : ℝ)) else (I.card : ℝ)
  have ha_c : ⟪a, equalNormTarget r N⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, equalNormTarget_apply, ← Finset.mul_sum]
    have hsplit : ∑ i : Fin N, a i = (∑ i ∈ I, a i) + ∑ i ∈ Iᶜ, a i := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have h1 : ∑ i ∈ I, a i = (I.card : ℝ) * -((N : ℝ) - (I.card : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ show a i = -((N : ℝ) - (I.card : ℝ)) by simp [a, hi],
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Iᶜ, a i = ((N : ℝ) - (I.card : ℝ)) * (I.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ show a i = (I.card : ℝ) by
            simp [a, Finset.mem_compl.mp hi],
        Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub (by simpa using Finset.card_le_univ I)]
    rw [hsplit, h1, h2]; ring
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin N) | 0 < ⟪a, x⟫_ℝ} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [show t = 1 by linarith, zero_mul, one_mul, zero_add]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos hx) (mul_nonneg ht hy.le)
  have ha_pos : ∀ x ∈ pluckerPolytope V, 0 < ⟪a, x⟫_ℝ := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨B, hB, rfl⟩
    simp only [Set.mem_ofPred_eq, inner_basisIndicator]
    have hBI : (B ∩ I).card ≤ ℓ := (card_inter_le_finrank_projCoordSpan hB I).trans hrank
    have hdisj : Disjoint (B ∩ I) (B \ I) := Finset.disjoint_left.mpr fun _ hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
    have hsplit : ∑ i ∈ B, a i = (∑ i ∈ B ∩ I, a i) + ∑ i ∈ B \ I, a i := by
      rw [← Finset.sum_union hdisj, Finset.union_comm, Finset.sdiff_union_inter]
    have h1 : ∑ i ∈ B ∩ I, a i = ((B ∩ I).card : ℝ) * -((N : ℝ) - (I.card : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ show a i = -((N : ℝ) - (I.card : ℝ)) by
            simp [a, (Finset.mem_inter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have hcard : (B ∩ I).card + (B \ I).card = r := by
      rw [Finset.card_inter_add_card_sdiff, hB.1]
    have h2 : ∑ i ∈ B \ I, a i = ((r : ℝ) - ((B ∩ I).card : ℝ)) * (I.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ show a i = (I.card : ℝ) by
            simp [a, (Finset.mem_sdiff.mp hi).2],
        Finset.sum_const, nsmul_eq_mul,
        show (B \ I).card = r - (B ∩ I).card by omega, Nat.cast_sub (by omega)]
    rw [hsplit, h1, h2]
    have hBI_real : ((B ∩ I).card : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hBI
    have hlt : (ℓ : ℝ) * (N : ℝ) < (I.card : ℝ) * (r : ℝ) := by exact_mod_cast hpair.2
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  exact lt_irrefl 0 (ha_c ▸ ha_pos (equalNormTarget r N) hmem)

private theorem exists_greedy_pluckerSupport (V : finiteGrassmannian 𝕜 r N)
    (σ : Equiv.Perm (Fin N)) :
    let prefixSet : ℕ → Finset (Fin N) := fun k ↦
      (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < k).image σ
    let ℓ : ℕ → ℕ := fun k ↦ Module.finrank 𝕜 (projCoordSpan V (prefixSet k))
    ∃ B ∈ pluckerSupport V,
      (∀ {k : ℕ}, k ≤ N → (prefixSet k).card = k) ∧
      ℓ 0 = 0 ∧ ℓ N = r ∧
      ∀ {k : ℕ} (hk : k < N), ℓ (k + 1) = ℓ k + if σ ⟨k, hk⟩ ∈ B then 1 else 0 := by
  classical
  intro prefixSet ℓ
  let v : Fin N → EuclideanSpace 𝕜 (Fin N) := fun i ↦
    V.toEuclidean.starProjection (EuclideanSpace.single i (1 : 𝕜))
  let B : Finset (Fin N) :=
    (Finset.univ.filter fun j : Fin N ↦ v (σ j) ∉ projCoordSpan V (prefixSet j.1)).image σ
  have hprefix_zero : prefixSet 0 = ∅ := by ext i; simp [prefixSet]
  have hprefix_N : prefixSet N = Finset.univ := by
    ext i
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm i, (σ.symm i).isLt, σ.apply_symm_apply i⟩
  have hprefix_succ : ∀ {k : ℕ} (hk : k < N),
      prefixSet (k + 1) = insert (σ ⟨k, hk⟩) (prefixSet k) := fun {k} hk ↦ by
    ext i
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun hlt ↦ Or.inr ⟨j, hlt, hji⟩) (fun heq ↦ Or.inl (hji ▸ congrArg σ (Fin.ext heq))),
      fun h ↦ h.elim (fun hi ↦ ⟨⟨k, hk⟩, Nat.lt_succ_self k, hi.symm⟩)
        (fun ⟨j, hj, hji⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hji⟩)⟩
  have hnotMem_prefix : ∀ {k : ℕ} (hk : k < N), σ ⟨k, hk⟩ ∉ prefixSet k := fun {k} hk hmem ↦ by
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨j, hj, heq⟩ := hmem
    have hjk : j = ⟨k, hk⟩ := σ.injective heq
    rw [hjk] at hj
    exact Nat.lt_irrefl k hj
  have hprefix_card : ∀ {k : ℕ}, k ≤ N → (prefixSet k).card = k := fun {k} hk ↦ by
    induction k with
    | zero => simp [hprefix_zero]
    | succ k ih =>
        rw [hprefix_succ (Nat.lt_of_succ_le hk),
          Finset.card_insert_of_notMem (hnotMem_prefix (Nat.lt_of_succ_le hk)),
          ih (Nat.le_of_succ_le hk)]
  have hmem_B_iff : ∀ j : Fin N, σ j ∈ B ↔ v (σ j) ∉ projCoordSpan V (prefixSet j.1) := fun j ↦ by
    simp only [B, Finset.mem_image]
    constructor
    · rintro ⟨j', hj', heq⟩
      rw [← σ.injective heq]
      exact (Finset.mem_filter.mp hj').2
    · intro hj
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩
  have hℓ_step : ∀ {k : ℕ} (hk : k < N),
      ℓ (k + 1) = ℓ k + if σ ⟨k, hk⟩ ∈ B then 1 else 0 := fun {k} hk ↦ by
    dsimp only [ℓ]
    rw [hprefix_succ hk, projCoordSpan_insert]
    by_cases hmem : σ ⟨k, hk⟩ ∈ B
    · simp only [hmem, ↓reduceIte]
      exact finrank_sup_span_singleton_of_notMem _ ((hmem_B_iff ⟨k, hk⟩).mp hmem)
    · simp only [hmem, ↓reduceIte, add_zero]
      have hv_mem : v (σ ⟨k, hk⟩) ∈ projCoordSpan V (prefixSet k) :=
        not_not.mp ((not_iff_not.mpr (hmem_B_iff ⟨k, hk⟩)).mp hmem)
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem)]
  have hℓ0 : ℓ 0 = 0 := by
    dsimp only [ℓ]
    rw [hprefix_zero, projCoordSpan_def, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
      finrank_bot]
  have hB_prefix : ∀ {k : ℕ}, k ≤ N →
      (B ∩ prefixSet k).card = ℓ k ∧
        projCoordSpan V (B ∩ prefixSet k) = projCoordSpan V (prefixSet k) := fun {k} hk ↦ by
    induction k with
    | zero =>
        rw [hprefix_zero, Finset.inter_empty, Finset.card_empty, hℓ0]
        exact ⟨rfl, rfl⟩
    | succ k ih =>
        have hk' : k < N := Nat.lt_of_succ_le hk
        obtain ⟨hcard, hspan⟩ := ih (Nat.le_of_succ_le hk)
        rw [hprefix_succ hk', hℓ_step hk']
        by_cases hmem : σ ⟨k, hk'⟩ ∈ B
        · have hinter : B ∩ insert (σ ⟨k, hk'⟩) (prefixSet k) =
              insert (σ ⟨k, hk'⟩) (B ∩ prefixSet k) := by
            ext i; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl fun hp ↦ Or.inr ⟨h1, hp⟩,
              fun h ↦ h.elim (fun hi ↦ ⟨hi ▸ hmem, Or.inl hi⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
          rw [hinter, Finset.card_insert_of_notMem
            (fun h ↦ hnotMem_prefix hk' (Finset.mem_inter.mp h).2),
            hcard, projCoordSpan_insert, projCoordSpan_insert, hspan]
          simp [hmem]
        · have hinter : B ∩ insert (σ ⟨k, hk'⟩) (prefixSet k) = B ∩ prefixSet k := by
            ext i; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun hi ↦ absurd (hi ▸ h1) hmem) fun hp ↦ ⟨h1, hp⟩,
              fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
          have hv_mem : v (σ ⟨k, hk'⟩) ∈ projCoordSpan V (prefixSet k) :=
            not_not.mp ((not_iff_not.mpr (hmem_B_iff ⟨k, hk'⟩)).mp hmem)
          rw [hinter, hcard, projCoordSpan_insert,
            sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem), hspan]
          simp [hmem]
  have hℓN : ℓ N = r := by dsimp only [ℓ]; rw [hprefix_N, projCoordSpan_univ, finrank_toEuclidean]
  have hB_mem : B ∈ pluckerSupport V := by
    obtain ⟨hcard, hspan⟩ := hB_prefix le_rfl
    rw [hprefix_N, Finset.inter_univ, hℓN] at hcard
    rw [hprefix_N, Finset.inter_univ, projCoordSpan_univ] at hspan
    exact ⟨hcard, by rw [hspan, finrank_toEuclidean]⟩
  exact ⟨B, hB_mem, hprefix_card, hℓ0, hℓN, hℓ_step⟩

private theorem mem_unstableLocus_of_notMem_pluckerPolytope (hN : 0 < N)
    {V : finiteGrassmannian 𝕜 r N} (hnotMem : equalNormTarget r N ∉ pluckerPolytope V) :
    V ∈ unstableLocus 𝕜 r N := by
  classical
  obtain ⟨f, u, hfc, hfb⟩ := geometric_hahn_banach_point_closed
    (convex_pluckerPolytope V) (isClosed_pluckerPolytope V) hnotMem
  let a : Fin N → ℝ := fun i ↦ f (EuclideanSpace.single i (1 : ℝ))
  let σ : Equiv.Perm (Fin N) := Tuple.sort a
  have hσ_mono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  let prefixSet : ℕ → Finset (Fin N) := fun k ↦
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < k).image σ
  let ℓ : ℕ → ℕ := fun k ↦ Module.finrank 𝕜 (projCoordSpan V (prefixSet k))
  obtain ⟨B, hB_mem, hprefix_card, hℓ0, hℓN, hℓ_step⟩ := exists_greedy_pluckerSupport V σ
  have hdiff_pos : 0 < f (basisIndicator B) - f (equalNormTarget r N) :=
    sub_pos.mpr (hfc.trans (hfb _ (subset_convexHull ℝ _ ⟨B, hB_mem, rfl⟩)))
  let d : ℕ → ℝ := fun k ↦ (ℓ k : ℝ) - (r : ℝ) * (k : ℝ) / (N : ℝ)
  let g : ℕ → ℝ := fun k ↦ if hk : k < N then a (σ ⟨k, hk⟩) else 0
  have hd0 : d 0 = 0 := by
    dsimp only [d]
    rw [show (Module.finrank 𝕜 (projCoordSpan V (prefixSet 0)) : ℝ) = 0 by exact_mod_cast hℓ0]
    norm_num
  have hdN : d N = 0 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [d]
    rw [show (Module.finrank 𝕜 (projCoordSpan V (prefixSet N)) : ℝ) = r by exact_mod_cast hℓN,
      mul_div_cancel_right₀ _ hN0, sub_self]
  have hdiff_eq : f (basisIndicator B) - f (equalNormTarget r N) =
      ∑ j ∈ Finset.range N, g j * (d (j + 1) - d j) := by
    rw [strongDual_euclideanSpace_apply f (basisIndicator B),
      strongDual_euclideanSpace_apply f (equalNormTarget r N), ← Finset.sum_sub_distrib,
      ← Equiv.sum_comp σ (fun i ↦ basisIndicator B i * a i - equalNormTarget r N i * a i),
      ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ g j * (d (j + 1) - d j)) N]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : (j : ℕ) < N := j.isLt
    have hj_eq : (⟨(j : ℕ), hjN⟩ : Fin N) = j := Fin.eta j hjN
    simp only [g, hjN, ↓reduceDIte, hj_eq, basisIndicator_apply, equalNormTarget_apply, d]
    have hstep_nat := hℓ_step hjN
    rw [hj_eq] at hstep_nat
    have hstep : (Module.finrank 𝕜 (projCoordSpan V (prefixSet ((j : ℕ) + 1))) : ℝ) -
        (Module.finrank 𝕜 (projCoordSpan V (prefixSet (j : ℕ))) : ℝ) =
        if σ j ∈ B then 1 else 0 := by
      have hcast : (Module.finrank 𝕜 (projCoordSpan V (prefixSet ((j : ℕ) + 1))) : ℝ) =
          (Module.finrank 𝕜 (projCoordSpan V (prefixSet (j : ℕ))) : ℝ) +
            ((if σ j ∈ B then 1 else 0 : ℕ) : ℝ) := by
        exact_mod_cast hstep_nat
      rw [hcast]
      by_cases h : σ j ∈ B <;> simp [h]
    have hsub_d : ((Module.finrank 𝕜 (projCoordSpan V (prefixSet ((j : ℕ) + 1))) : ℝ) -
          (r : ℝ) * (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)) -
        ((Module.finrank 𝕜 (projCoordSpan V (prefixSet (j : ℕ))) : ℝ) -
          (r : ℝ) * ((j : ℕ) : ℝ) / (N : ℝ)) =
        (if σ j ∈ B then (1 : ℝ) else 0) - (r : ℝ) / (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : (r : ℝ) * (((j : ℕ) : ℝ) + 1) / (N : ℝ) =
          (r : ℝ) * ((j : ℕ) : ℝ) / (N : ℝ) + (r : ℝ) / (N : ℝ) := by
        rw [mul_add, mul_one, add_div]
      rw [h1]
      linarith [hstep]
    rw [hsub_d]
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, N = m + 1 := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hsum_pos : 0 < ∑ k ∈ Finset.range m, d (k + 1) * (g k - g (k + 1)) := by
    rw [hdiff_eq, hm, sum_range_succ_mul_diff g d hd0 m, ← hm, hdN, mul_zero, zero_add] at hdiff_pos
    exact hdiff_pos
  have hex : ∃ k ∈ Finset.range m, d (k + 1) < 0 := by
    by_contra hall
    push Not at hall
    have hle : ∑ k ∈ Finset.range m, d (k + 1) * (g k - g (k + 1)) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hgle : g k ≤ g (k + 1) := by
        simp only [g, show k < N by omega, show k + 1 < N by omega, ↓reduceDIte]
        exact hσ_mono (Fin.mk_le_mk.mpr (Nat.le_succ k))
      exact mul_nonpos_of_nonneg_of_nonpos (hall k hk) (sub_nonpos.mpr hgle)
    linarith
  obtain ⟨k, hk, hdk⟩ := hex
  have hkm : k < m := Finset.mem_range.mp hk
  have hk1N : k + 1 < N := by omega
  have hmul_real : (ℓ (k + 1) : ℝ) * (N : ℝ) < ((k + 1 : ℕ) : ℝ) * (r : ℝ) := by
    have h1 := sub_neg.mp hdk
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hN)] at h1
    linarith
  have hmul_nat : ℓ (k + 1) * N < (k + 1) * r := by exact_mod_cast hmul_real
  have hℓ_lt_r : ℓ (k + 1) < r := by
    have hr_pos : 0 < r := by
      by_contra hr0
      rw [show r = 0 by omega, mul_zero] at hmul_nat
      exact Nat.not_lt_zero _ hmul_nat
    have h1 := hmul_nat.trans (Nat.mul_lt_mul_of_pos_right hk1N hr_pos)
    rw [mul_comm N r] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  exact (mem_unstableLocus_iff V).mpr
    ⟨ℓ (k + 1), prefixSet (k + 1), ⟨hℓ_lt_r, (hprefix_card hk1N.le).symm ▸ hmul_nat⟩,
      (mem_rankLocus_iff _ _ _).mpr le_rfl⟩

/-- **Unconditional Hilbert--Mumford polytope criterion.** Over any `[RCLike 𝕜]` and for any `r : ℕ`
and `0 < N`, a plane `V : finiteGrassmannian 𝕜 r N` is Hilbert--Mumford semistable
(`equalNormTarget r N ∈ pluckerPolytope V`) if and only if `V ∉ unstableLocus 𝕜 r N`. -/
theorem isHilbertMumfordSemistable_iff_notMem_unstableLocus (hN : 0 < N)
    (V : finiteGrassmannian 𝕜 r N) :
    IsHilbertMumfordSemistable V ↔ V ∉ unstableLocus 𝕜 r N :=
  ⟨fun hmem hU ↦ notMem_pluckerPolytope_of_mem_unstableLocus hU hmem,
    fun hnotU ↦ by_contra fun hnotMem ↦
      hnotU (mem_unstableLocus_of_notMem_pluckerPolytope hN hnotMem)⟩

end HilbertMumfordPolytope

end finiteGrassmannian

/-! ### 3. Covering-space homotopy lifting and real descent -/

section CoveringSDRLift

private def subtypePreimageHomeomorph {X : Type*} [TopologicalSpace X] {A U : Set X}
    (hAU : A ⊆ U) : ↥(Subtype.val ⁻¹' A : Set U) ≃ₜ ↥A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun a := ⟨⟨a.1, hAU a.2⟩, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- **Covering-space lifting of strong deformation retractions.** If `p : E → B` is a covering map
and `Subtype.val ⁻¹' A` is a strong deformation retract of `U ⊆ B`, then `Subtype.val ⁻¹' (p ⁻¹' A)`
is a strong deformation retract of `p ⁻¹' U`. -/
theorem isStrongDeformationRetract_preimage_of_isCoveringMap
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsCoveringMap p) (U A : Set B)
    (hSDR : IsStrongDeformationRetract (Subtype.val ⁻¹' A : Set U)) :
    IsStrongDeformationRetract (Subtype.val ⁻¹' (p ⁻¹' A) : Set (p ⁻¹' U)) := by
  rw [isStrongDeformationRetract_iff_exists_homotopy] at hSDR ⊢
  obtain ⟨H, h0, h1, hfix⟩ := hSDR
  have hpU : IsCoveringMap (U.restrictPreimage p) := hp.restrictPreimage U
  let pU : C(↥(p ⁻¹' U), ↥U) := ⟨U.restrictPreimage p, hpU.continuous⟩
  let F : C(unitInterval × ↥(p ⁻¹' U), ↥U) :=
    H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) pU)
  have hF0 : ∀ x : ↥(p ⁻¹' U), F (0, x) = U.restrictPreimage p (ContinuousMap.id _ x) := fun x ↦
    h0 (pU x)
  let H' : C(unitInterval × ↥(p ⁻¹' U), ↥(p ⁻¹' U)) := hpU.liftHomotopy F (ContinuousMap.id _) hF0
  have hlifts : ∀ (t : unitInterval) (x : ↥(p ⁻¹' U)),
      U.restrictPreimage p (H' (t, x)) = H (t, pU x) :=
    fun t x ↦ congrFun (hpU.liftHomotopy_lifts F (ContinuousMap.id _) hF0) (t, x)
  refine ⟨H', fun x ↦ hpU.liftHomotopy_zero F (ContinuousMap.id _) hF0 x,
    fun x ↦ ?_, fun t x hx ↦ ?_⟩
  · change p (H' (1, x)).1 ∈ A
    have hval := congrArg Subtype.val (hlifts 1 x)
    change p (H' (1, x)).1 = (H (1, pU x)).1 at hval
    rw [hval]
    exact h1 (pU x)
  · have hpx : pU x ∈ (Subtype.val ⁻¹' A : Set U) := hx
    have hconst : ∀ t₁ t₂ : unitInterval,
        U.restrictPreimage p (H' (t₁, x)) = U.restrictPreimage p (H' (t₂, x)) := fun t₁ t₂ ↦ by
      rw [hlifts t₁ x, hlifts t₂ x, hfix t₁ (pU x) hpx, hfix t₂ (pU x) hpx]
    have hpath_cont : Continuous fun s : unitInterval ↦ H' (s, x) :=
      H'.continuous.comp (continuous_id.prodMk continuous_const)
    calc
      H' (t, x) = H' (0, x) := hpU.const_of_comp hpath_cont hconst t 0
      _ = x := hpU.liftHomotopy_zero F (ContinuousMap.id _) hF0 x

end CoveringSDRLift

namespace finiteGrassmannian

section RealDescent

/-- Existence of a conjugation-equivariant strong deformation retraction of
`(unstableLocus ℂ r N)ᶜ` onto `equalNormLocus ℂ r N`. -/
def HasConjInvariantComplexSDR (r N : ℕ) : Prop :=
  ∃ H : C(unitInterval × ↥(unstableLocus ℂ r N)ᶜ, ↥(unstableLocus ℂ r N)ᶜ),
    (∀ x : ↥(unstableLocus ℂ r N)ᶜ, H (0, x) = x) ∧
    (∀ x : ↥(unstableLocus ℂ r N)ᶜ, (H (1, x)).1 ∈ equalNormLocus ℂ r N) ∧
    (∀ (t : unitInterval) (x : ↥(unstableLocus ℂ r N)ᶜ),
      x.1 ∈ equalNormLocus ℂ r N → H (t, x) = x) ∧
    (∀ (t : unitInterval) (x : ↥(unstableLocus ℂ r N)ᶜ),
      (H (t, ⟨conjMap x.1, fun h ↦ x.2 ((conjMap_mem_unstableLocus_iff x.1).mp h)⟩)).1 =
        conjMap (H (t, x)).1)

/-- Definitional formula for `HasConjInvariantComplexSDR`. -/
theorem hasConjInvariantComplexSDR_def (r N : ℕ) :
    HasConjInvariantComplexSDR r N =
      ∃ H : C(unitInterval × ↥(unstableLocus ℂ r N)ᶜ, ↥(unstableLocus ℂ r N)ᶜ),
        (∀ x : ↥(unstableLocus ℂ r N)ᶜ, H (0, x) = x) ∧
        (∀ x : ↥(unstableLocus ℂ r N)ᶜ, (H (1, x)).1 ∈ equalNormLocus ℂ r N) ∧
        (∀ (t : unitInterval) (x : ↥(unstableLocus ℂ r N)ᶜ),
          x.1 ∈ equalNormLocus ℂ r N → H (t, x) = x) ∧
        (∀ (t : unitInterval) (x : ↥(unstableLocus ℂ r N)ᶜ),
          (H (t, ⟨conjMap x.1, fun h ↦ x.2 ((conjMap_mem_unstableLocus_iff x.1).mp h)⟩)).1 =
            conjMap (H (t, x)).1) :=
  rfl

/-- A conjugation-invariant complex strong deformation retraction restricts to a complex strong
deformation retraction of `(unstableLocus ℂ r N)ᶜ` onto `equalNormLocus ℂ r N`. -/
theorem HasConjInvariantComplexSDR.isStrongDeformationRetract_complex {r N : ℕ}
    (h : HasConjInvariantComplexSDR r N) :
    IsStrongDeformationRetract
      (Subtype.val ⁻¹' equalNormLocus ℂ r N : Set ↥(unstableLocus ℂ r N)ᶜ) := by
  obtain ⟨H, h0, h1, hfix, _⟩ := h
  exact (isStrongDeformationRetract_iff_exists_homotopy _).mpr ⟨H, h0, h1, hfix⟩

/-- **Real descent of conjugation-invariant strong deformation retractions.** Any
conjugation-invariant strong deformation retraction of `(unstableLocus ℂ r N)ᶜ` onto
`equalNormLocus ℂ r N` restricts along the real fixed-point locus to a strong deformation retraction
of `(unstableLocus ℝ r N)ᶜ` onto `equalNormLocus ℝ r N`. -/
theorem HasConjInvariantComplexSDR.isStrongDeformationRetract_real {r N : ℕ}
    (h : HasConjInvariantComplexSDR r N) :
    IsStrongDeformationRetract
      (Subtype.val ⁻¹' equalNormLocus ℝ r N : Set ↥(unstableLocus ℝ r N)ᶜ) := by
  obtain ⟨H, h0, h1, hfix, hconj⟩ := h
  rw [isStrongDeformationRetract_iff_exists_homotopy]
  let incl : C(↥(unstableLocus ℝ r N)ᶜ, ↥(unstableLocus ℂ r N)ᶜ) :=
    ⟨fun x ↦ ⟨toComplex x.1, fun h ↦ x.2 ((toComplex_mem_unstableLocus_iff x.1).mp h)⟩,
      (continuous_toComplex.comp continuous_subtype_val).subtype_mk _⟩
  have hfixed : ∀ p : unitInterval × ↥(unstableLocus ℝ r N)ᶜ,
      (H (p.1, incl p.2)).1 ∈ Function.fixedPoints (conjHomeomorph ℂ r N) := fun ⟨t, x⟩ ↦ by
    rw [Function.mem_fixedPoints]
    change conjHomeomorph ℂ r N (H (t, incl x)).1 = (H (t, incl x)).1
    rw [conjHomeomorph_apply]
    have hsub : (⟨conjMap (incl x).1,
        fun h ↦ (incl x).2 ((conjMap_mem_unstableLocus_iff (incl x).1).mp h)⟩ :
        ↥(unstableLocus ℂ r N)ᶜ) = incl x :=
      Subtype.ext (conjMap_toComplex x.1)
    have heq := hconj t (incl x)
    rw [hsub] at heq
    exact heq.symm
  let e := realHomeomorphFixedPointsConj r N
  let valR : C(unitInterval × ↥(unstableLocus ℝ r N)ᶜ, finiteGrassmannian ℝ r N) :=
    ⟨fun p ↦ e.symm ⟨(H (p.1, incl p.2)).1, hfixed p⟩,
      e.symm.continuous.comp <|
        (continuous_subtype_val.comp <| H.continuous.comp
          (continuous_fst.prodMk (incl.continuous.comp continuous_snd))).subtype_mk hfixed⟩
  have htoC : ∀ p : unitInterval × ↥(unstableLocus ℝ r N)ᶜ,
      toComplex (valR p) = (H (p.1, incl p.2)).1 := fun p ↦ by
    have happ := congrArg Subtype.val (e.apply_symm_apply ⟨(H (p.1, incl p.2)).1, hfixed p⟩)
    rw [coe_realHomeomorphFixedPointsConj_apply] at happ
    exact happ
  let HR : C(unitInterval × ↥(unstableLocus ℝ r N)ᶜ, ↥(unstableLocus ℝ r N)ᶜ) :=
    ⟨fun p ↦ ⟨valR p, fun h ↦ (H (p.1, incl p.2)).2
        (htoC p ▸ (toComplex_mem_unstableLocus_iff (valR p)).mpr h)⟩,
      valR.continuous.subtype_mk _⟩
  refine ⟨HR, fun x ↦ ?_, fun x ↦ ?_, fun t x hx ↦ ?_⟩
  · exact Subtype.ext <| toComplex_injective <| by
      change toComplex (valR (0, x)) = toComplex x.1
      rw [htoC (0, x), h0 (incl x)]
      rfl
  · change valR (1, x) ∈ equalNormLocus ℝ r N
    rw [← toComplex_mem_equalNormLocus_iff, htoC (1, x)]
    exact h1 (incl x)
  · exact Subtype.ext <| toComplex_injective <| by
      change toComplex (valR (t, x)) = toComplex x.1
      rw [htoC (t, x), hfix t (incl x) ((toComplex_mem_equalNormLocus_iff x.1).mpr hx)]
      rfl

/-- Real descent homotopy equivalence `↥(equalNormLocus ℝ r N) ≃ₕ ↥(unstableLocus ℝ r N)ᶜ`. -/
theorem HasConjInvariantComplexSDR.nonempty_homotopyEquiv_real {r N : ℕ}
    (h : HasConjInvariantComplexSDR r N) :
    Nonempty (↥(equalNormLocus ℝ r N) ≃ₕ ↥(unstableLocus ℝ r N)ᶜ) := by
  obtain ⟨e⟩ := h.isStrongDeformationRetract_real.nonempty_homotopyEquiv
  exact ⟨(subtypePreimageHomeomorph
    equalNormLocus_subset_compl_unstableLocus).symm.toHomotopyEquiv.trans e⟩

end RealDescent

end finiteGrassmannian

namespace finiteOrientedGrassmannian

section OrientedLifting

/-- Orientation forgetting `forget : finiteOrientedGrassmannian r N → finiteGrassmannian ℝ r N` is
a covering map. -/
theorem isCoveringMap_forget (r : ℕ+) (N : ℕ) : IsCoveringMap (forget (r := r) (N := N)) :=
  VectorBundleOrientationCover.isCoveringMap_proj (by simp)

/-- **Oriented covering-space lifting of the real strong deformation retraction.** Any strong
deformation retraction of `(unstableLocus ℝ r N)ᶜ` onto `equalNormLocus ℝ r N` lifts through the
orientation double cover to a strong deformation retraction of `(orientedUnstableLocus r N)ᶜ` onto
`orientedEqualNormLocus r N`. -/
theorem isStrongDeformationRetract_orientedEqualNormLocus_of_real {r : ℕ+} {N : ℕ}
    (hSDR : IsStrongDeformationRetract
      (Subtype.val ⁻¹' finiteGrassmannian.equalNormLocus ℝ r N :
        Set ↥(finiteGrassmannian.unstableLocus ℝ r N)ᶜ)) :
    IsStrongDeformationRetract
      (Subtype.val ⁻¹' orientedEqualNormLocus r N :
        Set ↥(finiteGrassmannian.orientedUnstableLocus r N)ᶜ) :=
  isStrongDeformationRetract_preimage_of_isCoveringMap (isCoveringMap_forget r N)
    (finiteGrassmannian.unstableLocus ℝ r N)ᶜ (finiteGrassmannian.equalNormLocus ℝ r N) hSDR

/-- Any conjugation-invariant complex strong deformation retraction descends and lifts to a strong
deformation retraction of `(orientedUnstableLocus r N)ᶜ` onto `orientedEqualNormLocus r N`. -/
theorem isStrongDeformationRetract_orientedEqualNormLocus_of_complex {r : ℕ+} {N : ℕ}
    (h : finiteGrassmannian.HasConjInvariantComplexSDR r N) :
    IsStrongDeformationRetract
      (Subtype.val ⁻¹' orientedEqualNormLocus r N :
        Set ↥(finiteGrassmannian.orientedUnstableLocus r N)ᶜ) :=
  isStrongDeformationRetract_orientedEqualNormLocus_of_real h.isStrongDeformationRetract_real

/-- Homotopy equivalence `↥(orientedEqualNormLocus r N) ≃ₕ ↥(orientedUnstableLocus r N)ᶜ` from a
real strong deformation retraction. -/
theorem nonempty_homotopyEquiv_orientedEqualNormLocus_of_real {r : ℕ+} {N : ℕ}
    (hSDR : IsStrongDeformationRetract
      (Subtype.val ⁻¹' finiteGrassmannian.equalNormLocus ℝ r N :
        Set ↥(finiteGrassmannian.unstableLocus ℝ r N)ᶜ)) :
    Nonempty (↥(orientedEqualNormLocus r N) ≃ₕ
      ↥(finiteGrassmannian.orientedUnstableLocus r N)ᶜ) := by
  obtain ⟨e⟩ :=
    (isStrongDeformationRetract_orientedEqualNormLocus_of_real hSDR).nonempty_homotopyEquiv
  exact ⟨(subtypePreimageHomeomorph
    (orientedEqualNormLocus_subset_compl_orientedUnstableLocus r N)).symm.toHomotopyEquiv.trans e⟩

/-- Homotopy equivalence `↥(orientedEqualNormLocus r N) ≃ₕ ↥(orientedUnstableLocus r N)ᶜ` from a
conjugation-invariant complex strong deformation retraction. -/
theorem nonempty_homotopyEquiv_orientedEqualNormLocus_of_complex {r : ℕ+} {N : ℕ}
    (h : finiteGrassmannian.HasConjInvariantComplexSDR r N) :
    Nonempty (↥(orientedEqualNormLocus r N) ≃ₕ
      ↥(finiteGrassmannian.orientedUnstableLocus r N)ᶜ) :=
  nonempty_homotopyEquiv_orientedEqualNormLocus_of_real h.isStrongDeformationRetract_real

end OrientedLifting

end finiteOrientedGrassmannian

/-! ### 4. Base-case (under standard Lean axioms) witnesses on `Gr_1(ℝ^2)` and `Gr_1(ℂ^2)` -/

namespace finiteGrassmannian

section BaseCaseWitnesses

private theorem mem_graph_one_one_iff {𝕜 : Type*} [Field 𝕜] (z : 𝕜) (v : Fin 2 → 𝕜) :
    v ∈ (graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z)).1 ↔ v 1 = v 0 * z := by
  rw [mem_graph_iff]
  exact ⟨fun hv ↦ by simpa [Matrix.vecMul, dotProduct] using congrFun hv 0,
    fun hv ↦ by ext j; fin_cases j; simpa [Matrix.vecMul, dotProduct] using hv⟩

private theorem starProjection_graph_one_one_e0 {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z)).toEuclidean.starProjection
        (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) =
      (((1 + ‖z‖ ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜) • WithLp.toLp 2 ![1, z] := by
  have hden_pos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [mem_toEuclidean, mem_graph_one_one_iff]; simp [mul_comm]
  · rw [mem_toEuclidean, mem_graph_one_one_iff] at hw
    rw [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      RCLike.conj_ofReal]
    have hinner : ⟪(WithLp.toLp 2 ![1, z] : EuclideanSpace 𝕜 (Fin 2)), w⟫_𝕜 =
        w 0 * ((1 + ‖z‖ ^ 2 : ℝ) : 𝕜) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one,
        hw]
      have hmul : z * (starRingEnd 𝕜) z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.mul_conj, ← RCLike.ofReal_pow]
      rw [mul_assoc, hmul]; push_cast; ring
    rw [hinner, ← mul_assoc, mul_comm ((((1 + ‖z‖ ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜)) (w 0), mul_assoc,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ hden_pos.ne', RCLike.ofReal_one, mul_one, sub_self]

private theorem momentMap_graph_one_one_zero {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    momentMap (graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z)) 0 = (1 + ‖z‖ ^ 2)⁻¹ := by
  have hden_pos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [momentMap_apply, starProjection_graph_one_one_e0, norm_smul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hden_pos), mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow]
  field_simp [hden_pos.ne']

private theorem momentMap_graph_one_one_one {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    momentMap (graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z)) 1 =
      ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2)⁻¹ := by
  have hden_pos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hsum := sum_momentMap (graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z))
  rw [Fin.sum_univ_two, momentMap_graph_one_one_zero, Nat.cast_one] at hsum
  have h1 : momentMap (graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z)) 1 =
      1 - (1 + ‖z‖ ^ 2)⁻¹ := by linarith
  rw [h1]; field_simp [hden_pos.ne']; ring

private theorem graph_one_one_mem_equalNormLocus_iff {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z) ∈ equalNormLocus 𝕜 1 2 ↔ ‖z‖ = 1 := by
  have hden_pos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [mem_equalNormLocus_iff_forall_momentMap_eq]
  constructor
  · intro h
    have h01 := h 0 1
    rw [momentMap_graph_one_one_zero, momentMap_graph_one_one_one] at h01
    have hmul := congrArg (· * (1 + ‖z‖ ^ 2)) h01
    rw [inv_mul_cancel₀ hden_pos.ne', mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one] at hmul
    nlinarith [norm_nonneg z]
  · intro hz i j
    fin_cases i <;> fin_cases j
    · rfl
    · change momentMap (graph (Matrix.single 0 0 z)) 0 = momentMap (graph (Matrix.single 0 0 z)) 1
      rw [momentMap_graph_one_one_zero, momentMap_graph_one_one_one, hz]; norm_num
    · change momentMap (graph (Matrix.single 0 0 z)) 1 = momentMap (graph (Matrix.single 0 0 z)) 0
      rw [momentMap_graph_one_one_zero, momentMap_graph_one_one_one, hz]; norm_num
    · rfl

private theorem graph_one_one_notMem_unstableLocus_iff {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z) ∉ unstableLocus 𝕜 1 2 ↔ z ≠ 0 := by
  let V := graph (Matrix.single (0 : Fin 1) (0 : Fin 1) z)
  constructor
  · intro hnot hz
    apply hnot
    refine (mem_unstableLocus_iff V).mpr ⟨0, {1}, ⟨by omega, by simp⟩, ?_⟩
    change V ∈ zeroCoordLocus 𝕜 1 2 1
    rw [mem_zeroCoordLocus_iff, Submodule.mem_orthogonal]
    intro u hu
    rw [mem_toEuclidean, mem_graph_one_one_iff] at hu
    rw [EuclideanSpace.inner_single_right, one_mul, hu, hz, mul_zero, map_zero]
  · intro hz hU
    obtain ⟨ℓ, I, hpair, hrank⟩ := (mem_unstableLocus_iff V).mp hU
    have hℓ0 : ℓ = 0 := by have := hpair.1; omega
    subst hℓ0
    obtain ⟨i, hi⟩ : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hE ↦ by
      have := hpair.2; simp [hE] at this
    have hzero : V ∈ zeroCoordLocus 𝕜 1 2 i :=
      (Submodule.finrank_mono (by
        rw [projCoordSpan_def, projCoordSpan_def]
        exact Submodule.span_mono (Set.image_mono (Finset.singleton_subset_iff.mpr hi)))).trans
        hrank
    rw [mem_zeroCoordLocus_iff, Submodule.mem_orthogonal] at hzero
    have hinner := hzero (WithLp.toLp 2 ![1, z])
      (by rw [mem_toEuclidean, mem_graph_one_one_iff]; simp)
    rw [EuclideanSpace.inner_single_right, one_mul] at hinner
    fin_cases i <;> simp [hz] at hinner

/-- Concrete equal-norm line `ℝ · (1, 1)` in `finiteGrassmannian ℝ 1 2`. -/
def diagLine : finiteGrassmannian ℝ 1 2 :=
  graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℝ))

/-- Concrete unstable coordinate axis `ℝ · (1, 0)` in `finiteGrassmannian ℝ 1 2`. -/
def axisLine : finiteGrassmannian ℝ 1 2 :=
  graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (0 : ℝ))

/-- Non-vacuity witness: `diagLine` lies in `equalNormLocus ℝ 1 2`. -/
theorem diagLine_mem_equalNormLocus : diagLine ∈ equalNormLocus ℝ 1 2 :=
  (graph_one_one_mem_equalNormLocus_iff (1 : ℝ)).mpr (by norm_num)

/-- Non-vacuity witness: `diagLine` lies outside `unstableLocus ℝ 1 2`. -/
theorem diagLine_notMem_unstableLocus : diagLine ∉ unstableLocus ℝ 1 2 :=
  equalNormLocus_subset_compl_unstableLocus diagLine_mem_equalNormLocus

/-- Non-vacuity witness: `diagLine` is Hilbert--Mumford semistable. -/
theorem isHilbertMumfordSemistable_diagLine : IsHilbertMumfordSemistable diagLine :=
  (isHilbertMumfordSemistable_iff_notMem_unstableLocus (by norm_num) diagLine).mpr
    diagLine_notMem_unstableLocus

/-- Energy computation on the equal-norm witness: `momentEnergy diagLine = 1 / 2`. -/
theorem momentEnergy_diagLine : momentEnergy diagLine = 1 / 2 := by
  have h := (momentEnergy_eq_div_iff (by norm_num) diagLine).mpr diagLine_mem_equalNormLocus
  norm_num at h; exact h

/-- Separation witness: `axisLine` does not lie in `equalNormLocus ℝ 1 2`. -/
theorem axisLine_notMem_equalNormLocus : axisLine ∉ equalNormLocus ℝ 1 2 := by
  rw [axisLine, graph_one_one_mem_equalNormLocus_iff]; norm_num

/-- Separation witness: `axisLine` lies in `unstableLocus ℝ 1 2`. -/
theorem axisLine_mem_unstableLocus : axisLine ∈ unstableLocus ℝ 1 2 :=
  by_contra fun hnot ↦ ((graph_one_one_notMem_unstableLocus_iff (0 : ℝ)).mp hnot) rfl

/-- Separation witness: `axisLine` is not Hilbert--Mumford semistable. -/
theorem not_isHilbertMumfordSemistable_axisLine : ¬ IsHilbertMumfordSemistable axisLine := by
  rw [isHilbertMumfordSemistable_iff_notMem_unstableLocus (by norm_num)]
  exact not_not.mpr axisLine_mem_unstableLocus

/-- Energy computation on the unstable witness: `momentEnergy axisLine = 1`. -/
theorem momentEnergy_axisLine : momentEnergy axisLine = 1 := by
  rw [momentEnergy_def, Fin.sum_univ_two, axisLine, momentMap_graph_one_one_zero,
    momentMap_graph_one_one_one]
  norm_num

private theorem graph_slope_eq_self {V : finiteGrassmannian ℂ 1 2}
    (hV : V ∉ unstableLocus ℂ 1 2) :
    let u := V.toEuclidean.starProjection (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    u 0 ≠ 0 ∧ u 1 / u 0 ≠ 0 ∧ V = graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (u 1 / u 0)) := by
  intro u
  have hu0_ne : u 0 ≠ 0 := fun hu0 ↦ by
    have hre := FiniteFrame.norm_projFrame_sq_eq_re_inner_starProjection V.toEuclidean (0 : Fin 2)
    rw [FiniteFrame.norm_projFrame_sq, EuclideanSpace.inner_single_left, map_one, one_mul] at hre
    have hu_zero : u = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hre, hu0, map_zero]))
    have hmem : V ∈ zeroCoordLocus ℂ 1 2 0 := by
      rw [mem_zeroCoordLocus_iff, ← Submodule.starProjection_apply_eq_zero_iff]; exact hu_zero
    exact hV ((mem_unstableLocus_iff V).mpr ⟨0, {0}, ⟨by omega, by simp⟩, hmem⟩)
  have hu_ne : u ≠ 0 := fun h ↦ hu0_ne (by rw [h]; rfl)
  have hspan_eq : ℂ ∙ u = V.toEuclidean :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (V.toEuclidean.starProjection_apply_mem _))
      (by rw [finrank_span_singleton hu_ne, finrank_toEuclidean])
  have hu1_ne : u 1 ≠ 0 := fun hu1 ↦ by
    have hmem : V ∈ zeroCoordLocus ℂ 1 2 1 := by
      rw [mem_zeroCoordLocus_iff, ← hspan_eq, Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [inner_smul_left, EuclideanSpace.inner_single_right, one_mul, hu1, map_zero, mul_zero]
    exact hV ((mem_unstableLocus_iff V).mpr ⟨0, {1}, ⟨by omega, by simp⟩, hmem⟩)
  refine ⟨hu0_ne, div_ne_zero hu1_ne hu0_ne, toEuclidean_injective <|
    Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_toEuclidean, finrank_toEuclidean])⟩
  rw [← hspan_eq, Submodule.span_singleton_le_iff_mem, mem_toEuclidean, mem_graph_one_one_iff]
  exact (mul_div_cancel₀ (u 1) hu0_ne).symm

/-- **Unconditional (under standard Lean axioms) base-case witness for `HasConjInvariantComplexSDR 1
2`.** On
`ℂP¹ \ {[1:0], [0:1]}`, radial scaling of the affine slope `z ↦ ((1 - t) + t / ‖z‖) • z` gives an
explicit conjugation-invariant strong deformation retraction onto `equalNormLocus ℂ 1 2`. -/
theorem hasConjInvariantComplexSDR_one_two : HasConjInvariantComplexSDR 1 2 := by
  let u : ↥(unstableLocus ℂ 1 2)ᶜ → EuclideanSpace ℂ (Fin 2) := fun x ↦
    x.1.toEuclidean.starProjection (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  let w : ↥(unstableLocus ℂ 1 2)ᶜ → ℂ := fun x ↦ u x 1 / u x 0
  have hu_cont : Continuous u :=
    (continuous_eval_const (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).comp <|
      continuous_starProjection_toEuclidean.comp continuous_subtype_val
  have hw_cont : Continuous w :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).comp hu_cont).div
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).comp hu_cont)
      fun x ↦ (graph_slope_eq_self x.2).1
  have hw_ne : ∀ x : ↥(unstableLocus ℂ 1 2)ᶜ, w x ≠ 0 := fun x ↦ (graph_slope_eq_self x.2).2.1
  have hV_eq : ∀ x : ↥(unstableLocus ℂ 1 2)ᶜ,
      x.1 = graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (w x)) :=
    fun x ↦ (graph_slope_eq_self x.2).2.2
  let coeff : unitInterval × ↥(unstableLocus ℂ 1 2)ᶜ → ℝ := fun p ↦
    (1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖w p.2‖
  have hcoeff_pos : ∀ p : unitInterval × ↥(unstableLocus ℂ 1 2)ᶜ, 0 < coeff p := fun ⟨t, x⟩ ↦ by
    rcases eq_or_lt_of_le t.2.1 with ht_zero | ht_pos
    · dsimp only [coeff]; rw [← ht_zero]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2)
        (div_pos ht_pos (norm_pos_iff.mpr (hw_ne x)))
  let ρ : unitInterval × ↥(unstableLocus ℂ 1 2)ᶜ → ℂ := fun p ↦ (coeff p : ℂ) * w p.2
  have hρ_cont : Continuous ρ :=
    (Complex.continuous_ofReal.comp <|
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add <|
        (continuous_subtype_val.comp continuous_fst).div
          (continuous_norm.comp (hw_cont.comp continuous_snd))
          fun p ↦ norm_ne_zero_iff.mpr (hw_ne p.2)).mul (hw_cont.comp continuous_snd)
  have hρ_ne : ∀ p : unitInterval × ↥(unstableLocus ℂ 1 2)ᶜ, ρ p ≠ 0 := fun p ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hcoeff_pos p).ne') (hw_ne p.2)
  have hHval_cont : Continuous fun p : unitInterval × ↥(unstableLocus ℂ 1 2)ᶜ ↦
      graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (ρ p)) :=
    continuous_graph.comp <| continuous_matrix fun i j ↦ by
      fin_cases i; fin_cases j; simpa [Matrix.single] using hρ_cont
  let H : C(unitInterval × ↥(unstableLocus ℂ 1 2)ᶜ, ↥(unstableLocus ℂ 1 2)ᶜ) :=
    ⟨fun p ↦ ⟨graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (ρ p)),
        (graph_one_one_notMem_unstableLocus_iff (ρ p)).mpr (hρ_ne p)⟩,
      hHval_cont.subtype_mk _⟩
  refine ⟨H, fun x ↦ ?_, fun x ↦ ?_, fun t x hx ↦ ?_, fun t x ↦ ?_⟩
  · exact Subtype.ext <| by
      change graph (Matrix.single (0 : Fin 1) (0 : Fin 1)
        (((1 - (0 : ℝ)) + (0 : ℝ) / ‖w x‖ : ℝ) * w x)) = x.1
      simp only [sub_zero, zero_div, add_zero, Complex.ofReal_one, one_mul]
      exact (hV_eq x).symm
  · change graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (ρ (1, x))) ∈ equalNormLocus ℂ 1 2
    rw [graph_one_one_mem_equalNormLocus_iff]
    have hnorm : 0 < ‖w x‖ := norm_pos_iff.mpr (hw_ne x)
    dsimp only [ρ, coeff]
    simp only [Set.Icc.coe_one, sub_self, zero_add, one_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
    exact inv_mul_cancel₀ hnorm.ne'
  · apply Subtype.ext
    have hw_norm : ‖w x‖ = 1 := by rwa [hV_eq x, graph_one_one_mem_equalNormLocus_iff] at hx
    change graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (ρ (t, x))) = x.1
    have hρ_eq : ρ (t, x) = w x := by
      dsimp only [ρ, coeff]; rw [hw_norm, div_one, sub_add_cancel, Complex.ofReal_one, one_mul]
    rw [hρ_eq]; exact (hV_eq x).symm
  · let xc : ↥(unstableLocus ℂ 1 2)ᶜ :=
      ⟨conjMap x.1, fun h ↦ x.2 ((conjMap_mem_unstableLocus_iff x.1).mp h)⟩
    have hw_conj : w xc = star (w x) := by
      have huc : u xc = conjVec (u x) := starProjection_conjMap_single x.1 0
      dsimp only [w]
      rw [huc]
      exact (map_div₀ (starRingEnd ℂ) ((u x).ofLp 1) ((u x).ofLp 0)).symm
    change graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (ρ (t, xc))) =
      conjMap (graph (Matrix.single (0 : Fin 1) (0 : Fin 1) (ρ (t, x))))
    rw [conjMap_graph]
    have hρ_conj : ρ (t, xc) = star (ρ (t, x)) := by
      dsimp only [ρ, coeff]
      rw [hw_conj, norm_star, star_mul, RCLike.star_def, Complex.conj_ofReal, mul_comm]
    congr 1
    rw [hρ_conj]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.single]

/-- Base-case (under standard Lean axioms) strong deformation retraction of `(unstableLocus ℝ 1 2)ᶜ`
onto
`equalNormLocus ℝ 1 2`. -/
theorem isStrongDeformationRetract_equalNormLocus_real_one_two :
    IsStrongDeformationRetract
      (Subtype.val ⁻¹' equalNormLocus ℝ 1 2 : Set ↥(unstableLocus ℝ 1 2)ᶜ) :=
  hasConjInvariantComplexSDR_one_two.isStrongDeformationRetract_real

end BaseCaseWitnesses

end finiteGrassmannian

namespace finiteOrientedGrassmannian

/-- Base-case (under standard Lean axioms) strong deformation retraction of `(orientedUnstableLocus
  1
2)ᶜ` onto
`orientedEqualNormLocus 1 2`. -/
theorem isStrongDeformationRetract_orientedEqualNormLocus_one_two :
    IsStrongDeformationRetract
      (Subtype.val ⁻¹' orientedEqualNormLocus 1 2 :
        Set ↥(finiteGrassmannian.orientedUnstableLocus 1 2)ᶜ) :=
  isStrongDeformationRetract_orientedEqualNormLocus_of_complex
    finiteGrassmannian.hasConjInvariantComplexSDR_one_two

end finiteOrientedGrassmannian

end TauCeti
