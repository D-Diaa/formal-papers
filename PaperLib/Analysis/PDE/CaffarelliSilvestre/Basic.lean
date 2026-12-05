module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Caffarelli–Silvestre Euclidean Splitting, Coincidence Sets, and Second Differences

Foundational geometric and algebraic infrastructure for the Caffarelli–Silvestre extension on
`EuclideanSpace ℝ (Fin (N + 1))` (under standard Lean axioms): the orthogonal splitting
`ℝ^{N+1} ≃ ℝ^N × ℝ`, vertical reflection across the thin hyperplane `{x_{N+1} = 0}`, vertically
even functions, thin-hyperplane coincidence sets and excised domains, and centered second
difference operators.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.horizontalProj`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.verticalCoord`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.splitVec`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinEmbed`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.reflectVertical`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinHyperplane`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsVerticallyEven`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.splitVecCLE`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.reflectVerticalLIE`:
  orthogonal splitting `ℝ^{N+1} ≃ ℝ^N × ℝ`, vertical reflection, and vertical evenness.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinCoincidenceSet`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.zeroCoincidenceSet`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.horizontalCoincidenceSet`:
  thin-hyperplane coincidence sets.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.secondDiff`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.secondDiffQuot`:
  centered second-difference and quotient operators.

## Main results

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.measurePreserving_splitVec`:
  Lebesgue measure preservation of the splitting map `(x', t) ↦ (x', t)`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.isOpen_sdiff_thinCoincidenceSet`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.frontier_sdiff_thinCoincidenceSet_subset`:
  openness and frontier inclusion for excised domains.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.secondDiffQuot_nonneg_iff`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.continuous_secondDiff`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.continuous_secondDiffQuot`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsVerticallyEven.secondDiff`:
  nonnegativity, continuity, and vertical-evenness preservation for second differences.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.not_isVerticallyEven_verticalCoord`:
  non-vacuity witness showing that the vertical coordinate is not vertically even.

## References

- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7–9, 1245–1260,
  `doi:10.1080/03605300600987306`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies in
  Mathematics 68, American Mathematical Society, 2005, `doi:10.1090/gsm/068`.
- E. Di Nezza, G. Palatucci, and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), no. 5, 521–573, `doi:10.1016/j.bulsci.2011.12.004`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics 136, American Mathematical Society, 2012,
  `doi:10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open MeasureTheory Metric Set

/-! ### Euclidean Splitting `ℝ^{N+1} ≃ ℝ^N × ℝ` -/

section EuclideanSplitting

variable {N : ℕ}

/-- Projection of `x ∈ ℝ^{N+1}` onto its first `N` (horizontal) coordinates. -/
@[expose] def horizontalProj (x : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ x i.castSucc

/-- The last (vertical) coordinate `x_{N+1}` of `x ∈ ℝ^{N+1}`. -/
@[expose] def verticalCoord (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ := x (Fin.last N)

/-- Recombination of `x' ∈ ℝ^N` and `t ∈ ℝ` into `(x', t) ∈ ℝ^{N+1}`. -/
@[expose] def splitVec (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases t fun i ↦ x' i)

/-- Embedding of `x' ∈ ℝ^N` into the thin hyperplane `{x_{N+1} = 0} ⊆ ℝ^{N+1}`. -/
@[expose] def thinEmbed (x' : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  splitVec x' 0

/-- Reflection across the thin hyperplane `{x_{N+1} = 0}`: `(x', t) ↦ (x', -t)`. -/
@[expose] def reflectVertical (x : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  splitVec (horizontalProj x) (-verticalCoord x)

/-- The thin hyperplane `{x ∈ ℝ^{N+1} | x_{N+1} = 0}`. -/
@[expose] def thinHyperplane (N : ℕ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {x | verticalCoord x = 0}

/-- A function `u : ℝ^{N+1} → ℝ` is vertically even if `u (x', -t) = u (x', t)` everywhere. -/
@[expose] def IsVerticallyEven (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  ∀ x, u (reflectVertical x) = u x

theorem horizontalProj_def (x : EuclideanSpace ℝ (Fin (N + 1))) :
    horizontalProj x = (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ x i.castSucc := rfl

theorem verticalCoord_def (x : EuclideanSpace ℝ (Fin (N + 1))) :
    verticalCoord x = x (Fin.last N) := rfl

theorem splitVec_def (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    splitVec x' t = (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases t fun i ↦ x' i) := rfl

theorem thinEmbed_def (x' : EuclideanSpace ℝ (Fin N)) : thinEmbed x' = splitVec x' 0 := rfl

theorem reflectVertical_def (x : EuclideanSpace ℝ (Fin (N + 1))) :
    reflectVertical x = splitVec (horizontalProj x) (-verticalCoord x) := rfl

theorem thinHyperplane_def :
    thinHyperplane N = {x : EuclideanSpace ℝ (Fin (N + 1)) | verticalCoord x = 0} := rfl

theorem isVerticallyEven_iff (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    IsVerticallyEven u ↔ ∀ x, u (reflectVertical x) = u x := Iff.rfl

@[simp, grind =] theorem horizontalProj_apply (x : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    horizontalProj x i = x i.castSucc := rfl

@[simp, grind =] theorem splitVec_castSucc (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) (i : Fin N) :
    splitVec x' t i.castSucc = x' i := by simp [splitVec_def]

@[simp, grind =] theorem splitVec_last (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    splitVec x' t (Fin.last N) = t := by simp [splitVec_def]

@[simp, grind =] theorem horizontalProj_splitVec (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    horizontalProj (splitVec x' t) = x' := by ext _i; simp

@[simp, grind =] theorem verticalCoord_splitVec (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    verticalCoord (splitVec x' t) = t := by simp [verticalCoord_def]

@[simp, grind =] theorem splitVec_horizontalProj_verticalCoord
    (x : EuclideanSpace ℝ (Fin (N + 1))) : splitVec (horizontalProj x) (verticalCoord x) = x := by
  ext j; exact Fin.lastCases (by simp [verticalCoord_def]) (fun _i ↦ by simp) j

@[simp, grind =] theorem horizontalProj_thinEmbed (x' : EuclideanSpace ℝ (Fin N)) :
    horizontalProj (thinEmbed x') = x' := by simp [thinEmbed_def]

@[simp, grind =] theorem verticalCoord_thinEmbed (x' : EuclideanSpace ℝ (Fin N)) :
    verticalCoord (thinEmbed x') = 0 := by simp [thinEmbed_def]

@[simp, grind =] theorem horizontalProj_reflectVertical (x : EuclideanSpace ℝ (Fin (N + 1))) :
    horizontalProj (reflectVertical x) = horizontalProj x := by simp [reflectVertical_def]

@[simp, grind =] theorem verticalCoord_reflectVertical (x : EuclideanSpace ℝ (Fin (N + 1))) :
    verticalCoord (reflectVertical x) = -verticalCoord x := by simp [reflectVertical_def]

@[simp, grind =] theorem reflectVertical_splitVec (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    reflectVertical (splitVec x' t) = splitVec x' (-t) := by simp [reflectVertical_def]

@[simp, grind =] theorem reflectVertical_thinEmbed (x' : EuclideanSpace ℝ (Fin N)) :
    reflectVertical (thinEmbed x') = thinEmbed x' := by simp [thinEmbed_def]

@[simp, grind =] theorem reflectVertical_reflectVertical (x : EuclideanSpace ℝ (Fin (N + 1))) :
    reflectVertical (reflectVertical x) = x := by simp [reflectVertical_def]

theorem reflectVertical_involutive : Function.Involutive (@reflectVertical N) :=
  reflectVertical_reflectVertical

@[simp, grind =] theorem horizontalProj_zero :
    horizontalProj (0 : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by ext _i; simp

@[simp, grind =] theorem verticalCoord_zero :
    verticalCoord (0 : EuclideanSpace ℝ (Fin (N + 1))) = 0 := rfl

@[simp, grind =] theorem splitVec_zero : splitVec (0 : EuclideanSpace ℝ (Fin N)) 0 = 0 := by
  rw [← horizontalProj_zero, ← verticalCoord_zero, splitVec_horizontalProj_verticalCoord]

@[simp, grind =] theorem thinEmbed_zero : thinEmbed (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [thinEmbed_def]

@[simp, grind =] theorem horizontalProj_add (x y : EuclideanSpace ℝ (Fin (N + 1))) :
    horizontalProj (x + y) = horizontalProj x + horizontalProj y := by ext _i; simp

@[simp, grind =] theorem verticalCoord_add (x y : EuclideanSpace ℝ (Fin (N + 1))) :
    verticalCoord (x + y) = verticalCoord x + verticalCoord y := rfl

@[simp, grind =] theorem splitVec_add (x' y' : EuclideanSpace ℝ (Fin N)) (s t : ℝ) :
    splitVec (x' + y') (s + t) = splitVec x' s + splitVec y' t := by
  ext j; exact Fin.lastCases (by simp) (fun _i ↦ by simp) j

@[simp, grind =] theorem thinEmbed_add (x' y' : EuclideanSpace ℝ (Fin N)) :
    thinEmbed (x' + y') = thinEmbed x' + thinEmbed y' := by
  simpa [thinEmbed_def] using splitVec_add x' y' 0 0

@[simp, grind =] theorem reflectVertical_add (x y : EuclideanSpace ℝ (Fin (N + 1))) :
    reflectVertical (x + y) = reflectVertical x + reflectVertical y := by
  ext j; exact Fin.lastCases (by simp [reflectVertical_def]; ring)
    (fun _i ↦ by simp [reflectVertical_def]) j

@[simp, grind =] theorem horizontalProj_sub (x y : EuclideanSpace ℝ (Fin (N + 1))) :
    horizontalProj (x - y) = horizontalProj x - horizontalProj y := by ext _i; simp

@[simp, grind =] theorem verticalCoord_sub (x y : EuclideanSpace ℝ (Fin (N + 1))) :
    verticalCoord (x - y) = verticalCoord x - verticalCoord y := rfl

@[simp, grind =] theorem splitVec_sub (x' y' : EuclideanSpace ℝ (Fin N)) (s t : ℝ) :
    splitVec (x' - y') (s - t) = splitVec x' s - splitVec y' t := by
  ext j; exact Fin.lastCases (by simp) (fun _i ↦ by simp) j

@[simp, grind =] theorem thinEmbed_sub (x' y' : EuclideanSpace ℝ (Fin N)) :
    thinEmbed (x' - y') = thinEmbed x' - thinEmbed y' := by
  simpa [thinEmbed_def] using splitVec_sub x' y' 0 0

@[simp, grind =] theorem reflectVertical_sub (x y : EuclideanSpace ℝ (Fin (N + 1))) :
    reflectVertical (x - y) = reflectVertical x - reflectVertical y := by
  ext j; exact Fin.lastCases (by simp [reflectVertical_def]; ring)
    (fun _i ↦ by simp [reflectVertical_def]) j

@[simp, grind =] theorem horizontalProj_neg (x : EuclideanSpace ℝ (Fin (N + 1))) :
    horizontalProj (-x) = -horizontalProj x := by ext _i; simp

@[simp, grind =] theorem verticalCoord_neg (x : EuclideanSpace ℝ (Fin (N + 1))) :
    verticalCoord (-x) = -verticalCoord x := rfl

@[simp, grind =] theorem horizontalProj_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    horizontalProj (c • x) = c • horizontalProj x := by ext _i; simp

@[simp, grind =] theorem verticalCoord_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    verticalCoord (c • x) = c * verticalCoord x := rfl

@[simp, grind =] theorem splitVec_smul (c : ℝ) (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    splitVec (c • x') (c * t) = c • splitVec x' t := by
  ext j; exact Fin.lastCases (by simp) (fun _i ↦ by simp) j

@[simp, grind =] theorem thinEmbed_smul (c : ℝ) (x' : EuclideanSpace ℝ (Fin N)) :
    thinEmbed (c • x') = c • thinEmbed x' := by
  simpa [thinEmbed_def] using splitVec_smul c x' 0

@[simp, grind =] theorem reflectVertical_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    reflectVertical (c • x) = c • reflectVertical x := by
  simp [reflectVertical_def, ← splitVec_smul]

/-- Pythagorean norm identity for `splitVec`: `‖(x', t)‖² = ‖x'‖² + t²`. -/
theorem norm_splitVec_sq (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    ‖splitVec x' t‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp

@[simp, grind =] theorem norm_thinEmbed (x' : EuclideanSpace ℝ (Fin N)) :
    ‖thinEmbed x'‖ = ‖x'‖ := by
  have hsq : ‖thinEmbed x'‖ ^ 2 = ‖x'‖ ^ 2 := by simpa [thinEmbed_def] using norm_splitVec_sq x' 0
  nlinarith [norm_nonneg (thinEmbed x'), norm_nonneg x']

@[simp, grind =] theorem norm_reflectVertical (x : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖reflectVertical x‖ = ‖x‖ := by
  have h1 := norm_splitVec_sq (horizontalProj x) (-verticalCoord x)
  have h2 := norm_splitVec_sq (horizontalProj x) (verticalCoord x)
  rw [splitVec_horizontalProj_verticalCoord] at h2; rw [← reflectVertical_def] at h1
  nlinarith [norm_nonneg (reflectVertical x), norm_nonneg x]

theorem abs_verticalCoord_le_norm (x : EuclideanSpace ℝ (Fin (N + 1))) :
    |verticalCoord x| ≤ ‖x‖ := by simpa [verticalCoord_def] using PiLp.norm_apply_le x (Fin.last N)

theorem norm_horizontalProj_le (x : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖horizontalProj x‖ ≤ ‖x‖ := by
  have h := norm_splitVec_sq (horizontalProj x) (verticalCoord x)
  rw [splitVec_horizontalProj_verticalCoord] at h
  nlinarith [norm_nonneg (horizontalProj x), norm_nonneg x, sq_nonneg (verticalCoord x)]

theorem continuous_horizontalProj : Continuous (@horizontalProj N) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)

theorem continuous_verticalCoord : Continuous (@verticalCoord N) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).continuous

theorem continuous_splitVec :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine Fin.lastCases (by simpa using continuous_snd) (fun i ↦ ?_) j
  simp only [Fin.lastCases_castSucc]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst

theorem continuous_thinEmbed : Continuous (@thinEmbed N) :=
  continuous_splitVec.comp (continuous_id.prodMk continuous_const)

theorem continuous_reflectVertical : Continuous (@reflectVertical N) :=
  continuous_splitVec.comp (continuous_horizontalProj.prodMk continuous_verticalCoord.neg)

/-- Continuous linear equivalence `(ℝ^N × ℝ) ≃L[ℝ] ℝ^{N+1}` given by `splitVec`. -/
@[expose] def splitVecCLE :
    (EuclideanSpace ℝ (Fin N) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) where
  toFun p := splitVec p.1 p.2
  invFun x := (horizontalProj x, verticalCoord x)
  left_inv p := Prod.ext (horizontalProj_splitVec p.1 p.2) (verticalCoord_splitVec p.1 p.2)
  right_inv x := splitVec_horizontalProj_verticalCoord x
  map_add' p q := splitVec_add p.1 q.1 p.2 q.2
  map_smul' c p := splitVec_smul c p.1 p.2
  continuous_toFun := continuous_splitVec
  continuous_invFun := continuous_horizontalProj.prodMk continuous_verticalCoord

@[simp, grind =] theorem splitVecCLE_apply (p : EuclideanSpace ℝ (Fin N) × ℝ) :
    splitVecCLE p = splitVec p.1 p.2 := rfl

@[simp, grind =] theorem splitVecCLE_symm_apply (x : EuclideanSpace ℝ (Fin (N + 1))) :
    splitVecCLE.symm x = (horizontalProj x, verticalCoord x) := rfl

/-- Linear isometry equivalence on `ℝ^{N+1}` given by vertical reflection across `{x_{N+1} = 0}`. -/
@[expose] def reflectVerticalLIE :
    EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) where
  toFun := reflectVertical
  invFun := reflectVertical
  left_inv := reflectVertical_reflectVertical
  right_inv := reflectVertical_reflectVertical
  map_add' := reflectVertical_add
  map_smul' := reflectVertical_smul
  norm_map' := norm_reflectVertical

@[simp, grind =] theorem reflectVerticalLIE_apply (x : EuclideanSpace ℝ (Fin (N + 1))) :
    reflectVerticalLIE x = reflectVertical x := rfl

@[simp, grind =] theorem reflectVerticalLIE_symm :
    (@reflectVerticalLIE N).symm = reflectVerticalLIE := rfl

/-- The splitting map `(x', t) ↦ splitVec x' t` preserves Lebesgue measure. -/
theorem measurePreserving_splitVec :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2)
      (volume.prod volume) volume := by
  let e : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    { toFun := fun p ↦ splitVec p.ofLp.1 p.ofLp.2
      invFun := fun x ↦ WithLp.toLp 2 (horizontalProj x, verticalCoord x)
      left_inv := fun p ↦ (WithLp.equiv 2 (EuclideanSpace ℝ (Fin N) × ℝ)).injective
        (Prod.ext (horizontalProj_splitVec p.ofLp.1 p.ofLp.2)
          (verticalCoord_splitVec p.ofLp.1 p.ofLp.2))
      right_inv := splitVec_horizontalProj_verticalCoord
      map_add' := fun p q ↦ splitVec_add p.ofLp.1 q.ofLp.1 p.ofLp.2 q.ofLp.2
      map_smul' := fun c p ↦ splitVec_smul c p.ofLp.1 p.ofLp.2
      norm_map' := fun p ↦ by
        change ‖splitVec p.ofLp.1 p.ofLp.2‖ = ‖p‖
        have hsq : ‖splitVec p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [norm_splitVec_sq, WithLp.prod_norm_sq_eq_of_L2]; simp
        nlinarith [norm_nonneg (splitVec p.ofLp.1 p.ofLp.2), norm_nonneg p] }
  exact e.measurePreserving.comp (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin N)) ℝ)

@[simp, grind =] theorem mem_thinHyperplane_iff {x : EuclideanSpace ℝ (Fin (N + 1))} :
    x ∈ thinHyperplane N ↔ verticalCoord x = 0 := Iff.rfl

theorem isClosed_thinHyperplane : IsClosed (thinHyperplane N) :=
  isClosed_eq continuous_verticalCoord continuous_const

theorem thinEmbed_mem_thinHyperplane (x' : EuclideanSpace ℝ (Fin N)) :
    thinEmbed x' ∈ thinHyperplane N := verticalCoord_thinEmbed x'

theorem thinEmbed_horizontalProj_of_mem_thinHyperplane {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x ∈ thinHyperplane N) : thinEmbed (horizontalProj x) = x := by
  rw [thinEmbed_def, ← mem_thinHyperplane_iff.mp hx, splitVec_horizontalProj_verticalCoord]

section EvenAPI
variable {u v : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
theorem isVerticallyEven_zero : IsVerticallyEven (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :=
  fun _ ↦ rfl

theorem isVerticallyEven_const (c : ℝ) :
    IsVerticallyEven (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ c) := fun _ ↦ rfl

theorem IsVerticallyEven.add (hu : IsVerticallyEven u) (hv : IsVerticallyEven v) :
    IsVerticallyEven (u + v) := fun x ↦ by simp [hu x, hv x]

theorem IsVerticallyEven.sub (hu : IsVerticallyEven u) (hv : IsVerticallyEven v) :
    IsVerticallyEven (u - v) := fun x ↦ by simp [hu x, hv x]

theorem IsVerticallyEven.neg (hu : IsVerticallyEven u) : IsVerticallyEven (-u) :=
  fun x ↦ by simp [hu x]

theorem IsVerticallyEven.smul (c : ℝ) (hu : IsVerticallyEven u) : IsVerticallyEven (c • u) :=
  fun x ↦ by simp [hu x]

theorem isVerticallyEven_sInf (S : Set (EuclideanSpace ℝ (Fin (N + 1)) → ℝ))
    (hS : ∀ u ∈ S, IsVerticallyEven u) :
    IsVerticallyEven (fun x ↦ sInf ((fun u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ ↦ u x) '' S)) := by
  intro x; dsimp only; congr 1; ext r
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, (hS w hw x).symm.trans h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨w, hw, (hS w hw x).trans h⟩⟩

theorem isVerticallyEven_iInf {ι : Type*} (w : ι → EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (hw : ∀ i, IsVerticallyEven (w i)) : IsVerticallyEven (fun x ↦ ⨅ i, w i x) :=
  fun x ↦ by simp_rw [fun i ↦ hw i x]
end EvenAPI

end EuclideanSplitting

/-! ### Coincidence Sets and Excised Domains -/

section CoincidenceSets

variable {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin (N + 1)))}
  {φ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}

/-- The thin-hyperplane coincidence set `{x ∈ ℝ^{N+1} | u x = φ x ∧ x_{N+1} = 0}`. -/
@[expose] def thinCoincidenceSet (φ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N + 1))) := {x | u x = φ x ∧ verticalCoord x = 0}

/-- The thin-hyperplane zero-obstacle coincidence set `{x ∈ ℝ^{N+1} | u x = 0 ∧ x_{N+1} = 0}`. -/
@[expose] def zeroCoincidenceSet (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N + 1))) := thinCoincidenceSet 0 u

/-- The horizontal projection `{x' ∈ ℝ^N | u (x', 0) = 0}` of the zero coincidence set. -/
@[expose] def horizontalCoincidenceSet (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) := {x' | u (thinEmbed x') = 0}

theorem thinCoincidenceSet_def (φ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    thinCoincidenceSet φ u = {x | u x = φ x ∧ verticalCoord x = 0} := rfl

theorem zeroCoincidenceSet_def (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    zeroCoincidenceSet u = thinCoincidenceSet 0 u := rfl

theorem horizontalCoincidenceSet_def (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    horizontalCoincidenceSet u = {x' | u (thinEmbed x') = 0} := rfl

@[simp, grind =] theorem mem_thinCoincidenceSet_iff {x : EuclideanSpace ℝ (Fin (N + 1))} :
    x ∈ thinCoincidenceSet φ u ↔ u x = φ x ∧ verticalCoord x = 0 := Iff.rfl

@[simp, grind =] theorem mem_zeroCoincidenceSet_iff {x : EuclideanSpace ℝ (Fin (N + 1))} :
    x ∈ zeroCoincidenceSet u ↔ u x = 0 ∧ verticalCoord x = 0 := Iff.rfl

@[simp, grind =] theorem mem_horizontalCoincidenceSet_iff {x' : EuclideanSpace ℝ (Fin N)} :
    x' ∈ horizontalCoincidenceSet u ↔ u (thinEmbed x') = 0 := Iff.rfl

theorem thinCoincidenceSet_neg_eq_zeroCoincidenceSet_add
    (φ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    thinCoincidenceSet (-φ) u = zeroCoincidenceSet (u + φ) := by
  ext x; simp [eq_neg_iff_add_eq_zero]

theorem image_thinEmbed_horizontalCoincidenceSet (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    thinEmbed '' horizontalCoincidenceSet u = zeroCoincidenceSet u := by
  ext x
  refine ⟨fun ⟨x', hx', h⟩ ↦ h ▸ ⟨hx', verticalCoord_thinEmbed x'⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  refine ⟨horizontalProj x, ?_, thinEmbed_horizontalProj_of_mem_thinHyperplane hv⟩
  rwa [mem_horizontalCoincidenceSet_iff, thinEmbed_horizontalProj_of_mem_thinHyperplane hv]

theorem isClosed_thinCoincidenceSet (hφ : Continuous φ) (hu : Continuous u) :
    IsClosed (thinCoincidenceSet φ u) := (isClosed_eq hu hφ).inter isClosed_thinHyperplane

theorem isClosed_zeroCoincidenceSet (hu : Continuous u) : IsClosed (zeroCoincidenceSet u) :=
  isClosed_thinCoincidenceSet continuous_const hu

theorem isCompact_zeroCoincidenceSet_iff_isBounded (hu : Continuous u) :
    IsCompact (zeroCoincidenceSet u) ↔ Bornology.IsBounded (zeroCoincidenceSet u) := by
  rw [Metric.isCompact_iff_isClosed_bounded]; exact and_iff_right (isClosed_zeroCoincidenceSet hu)

theorem isCompact_horizontalCoincidenceSet_iff (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    IsCompact (horizontalCoincidenceSet u) ↔ IsCompact (zeroCoincidenceSet u) := by
  refine ⟨fun h ↦ image_thinEmbed_horizontalCoincidenceSet u ▸ h.image continuous_thinEmbed,
    fun h ↦ ?_⟩
  have himg : horizontalProj '' zeroCoincidenceSet u = horizontalCoincidenceSet u := by
    rw [← image_thinEmbed_horizontalCoincidenceSet, ← Set.image_comp]; simp
  exact himg ▸ h.image continuous_horizontalProj

/-- Excising the closed coincidence set `thinCoincidenceSet φ u` from an open set `U` preserves
openness whenever `φ` and `u` are continuous on `U`. -/
theorem isOpen_sdiff_thinCoincidenceSet (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hu : ContinuousOn u U) : IsOpen (U \ thinCoincidenceSet φ u) := by
  have hEq : U \ thinCoincidenceSet φ u =
      (U ∩ {x | u x - φ x ≠ 0}) ∪ (U ∩ {x | verticalCoord x ≠ 0}) := by
    ext x; simp only [Set.mem_sdiff, mem_thinCoincidenceSet_iff, mem_union, mem_inter_iff,
      mem_ofPred_eq, ne_eq, sub_eq_zero]; tauto
  rw [hEq]
  exact ((hu.sub hφ).isOpen_inter_preimage hU isOpen_ne).union
    (hU.inter isClosed_thinHyperplane.isOpen_compl)

/-- The frontier of `U \ thinCoincidenceSet φ u` lies in
`frontier U ∪ (U ∩ thinCoincidenceSet φ u)`. -/
theorem frontier_sdiff_thinCoincidenceSet_subset (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hu : ContinuousOn u U) :
    frontier (U \ thinCoincidenceSet φ u) ⊆ frontier U ∪ (U ∩ thinCoincidenceSet φ u) := by
  intro x ⟨hxcl, hxnint⟩
  have hxnot : x ∉ U \ thinCoincidenceSet φ u := by
    rwa [(isOpen_sdiff_thinCoincidenceSet hU hφ hu).interior_eq] at hxnint
  by_cases hxU : x ∈ U
  · exact Or.inr ⟨hxU, by by_contra h; exact hxnot ⟨hxU, h⟩⟩
  · exact Or.inl ⟨closure_mono sdiff_subset hxcl, by rwa [hU.interior_eq]⟩

end CoincidenceSets

/-! ### Second Difference Operator -/

section SecondDifference

variable {E : Type*}

/-- Centered second difference `δ_h^2 u(x) = u(x + h) - 2 u(x) + u(x - h)`. -/
@[expose] def secondDiff [AddCommGroup E] (h : E) (u : E → ℝ) (x : E) : ℝ :=
  u (x + h) - 2 * u x + u (x - h)

/-- Centered second difference quotient `‖h‖⁻² (u(x + h) - 2 u(x) + u(x - h))`. -/
@[expose] def secondDiffQuot [SeminormedAddCommGroup E] (h : E) (u : E → ℝ) (x : E) : ℝ :=
  (‖h‖ ^ 2)⁻¹ * secondDiff h u x

section AddCommGroupAPI
variable [AddCommGroup E]
theorem secondDiff_def (h : E) (u : E → ℝ) (x : E) :
    secondDiff h u x = u (x + h) - 2 * u x + u (x - h) := rfl

@[simp, grind =] theorem secondDiff_zero_dir (u : E → ℝ) (x : E) :
    secondDiff (0 : E) u x = 0 := by simp [secondDiff_def]; ring

@[simp, grind =] theorem secondDiff_zero (h : E) (x : E) :
    secondDiff h (0 : E → ℝ) x = 0 := by simp [secondDiff_def]

@[simp] theorem secondDiff_const (h : E) (c : ℝ) (x : E) :
    secondDiff h (fun _ : E ↦ c) x = 0 := by simp [secondDiff_def]; ring

@[simp, grind =] theorem secondDiff_neg_dir (h : E) (u : E → ℝ) (x : E) :
    secondDiff (-h) u x = secondDiff h u x := by simp [secondDiff_def, sub_eq_add_neg]; ring

@[simp, grind =] theorem secondDiff_add (h : E) (u v : E → ℝ) (x : E) :
    secondDiff h (u + v) x = secondDiff h u x + secondDiff h v x := by simp [secondDiff_def]; ring

@[simp, grind =] theorem secondDiff_sub (h : E) (u v : E → ℝ) (x : E) :
    secondDiff h (u - v) x = secondDiff h u x - secondDiff h v x := by simp [secondDiff_def]; ring

@[simp, grind =] theorem secondDiff_neg (h : E) (u : E → ℝ) (x : E) :
    secondDiff h (-u) x = -secondDiff h u x := by simp [secondDiff_def]; ring

@[simp, grind =] theorem secondDiff_smul (h : E) (c : ℝ) (u : E → ℝ) (x : E) :
    secondDiff h (c • u) x = c * secondDiff h u x := by simp [secondDiff_def]; ring
end AddCommGroupAPI

section SeminormedAPI
variable [SeminormedAddCommGroup E]
theorem secondDiffQuot_def (h : E) (u : E → ℝ) (x : E) :
    secondDiffQuot h u x = (‖h‖ ^ 2)⁻¹ * secondDiff h u x := rfl

@[simp, grind =] theorem secondDiffQuot_zero_dir (u : E → ℝ) (x : E) :
    secondDiffQuot (0 : E) u x = 0 := by simp [secondDiffQuot_def]

@[simp, grind =] theorem secondDiffQuot_zero (h : E) (x : E) :
    secondDiffQuot h (0 : E → ℝ) x = 0 := by simp [secondDiffQuot_def]

@[simp] theorem secondDiffQuot_const (h : E) (c : ℝ) (x : E) :
    secondDiffQuot h (fun _ : E ↦ c) x = 0 := by simp [secondDiffQuot_def]

@[simp, grind =] theorem secondDiffQuot_neg_dir (h : E) (u : E → ℝ) (x : E) :
    secondDiffQuot (-h) u x = secondDiffQuot h u x := by simp [secondDiffQuot_def]

@[simp, grind =] theorem secondDiffQuot_add (h : E) (u v : E → ℝ) (x : E) :
    secondDiffQuot h (u + v) x = secondDiffQuot h u x + secondDiffQuot h v x := by
  simp [secondDiffQuot_def, mul_add]

@[simp, grind =] theorem secondDiffQuot_sub (h : E) (u v : E → ℝ) (x : E) :
    secondDiffQuot h (u - v) x = secondDiffQuot h u x - secondDiffQuot h v x := by
  simp [secondDiffQuot_def, mul_sub]

@[simp, grind =] theorem secondDiffQuot_smul (h : E) (c : ℝ) (u : E → ℝ) (x : E) :
    secondDiffQuot h (c • u) x = c * secondDiffQuot h u x := by simp [secondDiffQuot_def]; ring

/-- Centered second differences preserve continuity. -/
theorem continuous_secondDiff {u : E → ℝ} (hu : Continuous u) (h : E) :
    Continuous (secondDiff h u) :=
  ((hu.comp (continuous_id.add continuous_const)).sub (continuous_const.mul hu)).add
    (hu.comp (continuous_id.sub continuous_const))

/-- Centered second-difference quotients preserve continuity. -/
theorem continuous_secondDiffQuot {u : E → ℝ} (hu : Continuous u) (h : E) :
    Continuous (secondDiffQuot h u) := continuous_const.mul (continuous_secondDiff hu h)
end SeminormedAPI

/-- For a nonzero increment `h ≠ 0`, `secondDiffQuot h u x` is nonnegative iff `secondDiff h u x` is
nonnegative. -/
theorem secondDiffQuot_nonneg_iff [NormedAddCommGroup E] {h : E} (hh : h ≠ 0) (u : E → ℝ) (x : E) :
    0 ≤ secondDiffQuot h u x ↔ 0 ≤ secondDiff h u x :=
  mul_nonneg_iff_of_pos_left (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hh)))

/-- Horizontal centered second differences preserve vertical evenness. -/
theorem IsVerticallyEven.secondDiff {N : ℕ} {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {h : EuclideanSpace ℝ (Fin (N + 1))} (hu : IsVerticallyEven u) (hh : h ∈ thinHyperplane N) :
    IsVerticallyEven (secondDiff h u) := fun x ↦ by
  have hrefh : reflectVertical h = h := by
    rw [reflectVertical_def, mem_thinHyperplane_iff.mp hh, neg_zero]
    exact thinEmbed_horizontalProj_of_mem_thinHyperplane hh
  rw [secondDiff_def, secondDiff_def]; conv_lhs => rw [← hrefh]
  rw [← reflectVertical_add, ← reflectVertical_sub, hu, hu, hu]

end SecondDifference

/-! ### Non-Vacuity Witness -/

section Witnesses

variable {N : ℕ}

/-- The vertical coordinate function `x ↦ x_{N+1}` is not vertically even. -/
theorem not_isVerticallyEven_verticalCoord : ¬ IsVerticallyEven (@verticalCoord N) := fun heven ↦ by
  have h := heven (splitVec 0 1); simp at h; linarith

end Witnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
