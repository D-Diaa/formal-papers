module

public import PaperLib.AlgebraicTopology.Disk.Interior

/-!
# Products of Euclidean Disks, Open Balls, and Boundary Pairs

For arbitrary dimensions `m n : ℕ`, orthogonal block concatenation identifies
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` with `EuclideanSpace ℝ (Fin (m + n))` via
`TopCat.euclideanProdConcat m n` while satisfying the Pythagorean identity
`‖euclideanProdConcat m n p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2`. Rescaling each ray from the origin by the
ratio of the product supremum norm `max ‖x‖ ‖y‖` to the Euclidean concatenated norm yields an
explicit homeomorphism `TopCat.diskProdHomeomorph m n : TopCat.disk m × TopCat.disk n ≃ₜ
TopCat.disk (m + n)` that maps `max ‖p.1‖ ‖p.2‖` to the target Euclidean norm, restricts on open
unit balls to `TopCat.ballProdHomeomorph m n : TopCat.ball m × TopCat.ball n ≃ₜ
TopCat.ball (m + n)`, and restricts on the product boundary
`∂(Dᵐ × Dⁿ) = (∂Dᵐ × Dⁿ) ∪ (Dᵐ × ∂Dⁿ)` (`TopCat.diskProdBoundary m n`) to a homeomorphism
`TopCat.diskProdBoundaryHomeomorph m n` onto `TopCat.diskBoundary (m + n)`. Together these induce
an explicit isomorphism of topological pairs `TopCat.diskProdBoundaryPairIso m n` between
`TopCat.diskProdBoundaryPair m n` and `TauCeti.diskBoundaryPair (m + n)` for all `m n : ℕ`
(including `m = 0` and `n = 0`). All results are proved under standard Lean axioms.

## Main declarations

- `TopCat.euclideanProdConcat`, `TopCat.euclideanProdConcat_def`,
  `TopCat.euclideanProdConcat_apply_castAdd`, `TopCat.euclideanProdConcat_apply_natAdd`,
  `TopCat.euclideanProdConcat_symm_fst_apply`, `TopCat.euclideanProdConcat_symm_snd_apply`,
  `TopCat.norm_euclideanProdConcat_sq`, `TopCat.norm_euclideanProdConcat`,
  `TopCat.norm_euclideanProdConcat_symm_sq`, `TopCat.euclideanProdConcat_eq_zero_iff`:
  orthogonal block concatenation `(EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
  EuclideanSpace ℝ (Fin (m + n))` and its Pythagorean norm-squared identities.
- `TopCat.diskProdHomeomorph`, `TopCat.diskProdHomeomorph_def`,
  `TopCat.coe_diskProdHomeomorph_apply`, `TopCat.coe_diskProdHomeomorph_apply_of_ne_diskCenter`,
  `TopCat.coe_diskProdHomeomorph_symm_apply`, `TopCat.norm_diskProdHomeomorph`,
  `TopCat.norm_diskProdHomeomorph_symm`, `TopCat.diskProdHomeomorph_diskCenter`,
  `TopCat.diskProdHomeomorph_symm_diskCenter`: explicit radial product homeomorphism
  `TopCat.disk m × TopCat.disk n ≃ₜ TopCat.disk (m + n)` and norm/center identities.
- `TopCat.diskProdHomeomorph_mem_range_ballInclusion_iff`, `TopCat.ballProdHomeomorph`,
  `TopCat.ballProdHomeomorph_def`, `TopCat.coe_ballProdHomeomorph_apply`,
  `TopCat.coe_ballProdHomeomorph_symm_apply`, `TopCat.ballInclusion_ballProdHomeomorph`,
  `TopCat.ballInclusion_ballProdHomeomorph_symm_fst`,
  `TopCat.ballInclusion_ballProdHomeomorph_symm_snd`, `TopCat.norm_ballProdHomeomorph`,
  `TopCat.norm_ballProdHomeomorph_symm`, `TopCat.ballProdHomeomorph_ballCenter`,
  `TopCat.ballProdHomeomorph_symm_ballCenter`: open-ball product homeomorphism
  `TopCat.ball m × TopCat.ball n ≃ₜ TopCat.ball (m + n)` compatible with `TopCat.ballInclusion`
  and `TauCeti.ballCenter`.
- `TopCat.diskProdBoundary`, `TopCat.diskProdBoundary_def`, `TopCat.mem_diskProdBoundary_iff`,
  `TopCat.notMem_diskProdBoundary_iff_mem_range_ballInclusion`,
  `TopCat.diskProdHomeomorph_mem_range_diskBoundaryInclusion_iff`,
  `TopCat.diskProdBoundaryHomeomorph`, `TopCat.diskBoundaryInclusion_diskProdBoundaryHomeomorph`,
  `TopCat.coe_diskProdBoundaryHomeomorph_symm`, `TopCat.diskProdBoundaryPair`,
  `TopCat.diskProdBoundaryPairIso`, `TopCat.diskProdBoundaryPairIso_hom_fst_apply`,
  `TopCat.diskProdBoundaryPairIso_hom_snd_apply`, `TopCat.diskProdBoundaryPairIso_inv_fst_apply`,
  `TopCat.diskProdBoundaryPairIso_inv_snd_apply`: product boundary decomposition
  `(∂Dᵐ × Dⁿ) ∪ (Dᵐ × ∂Dⁿ)`, boundary homeomorphism, and `TopPair` isomorphism
  `(Dᵐ × Dⁿ, ∂(Dᵐ × Dⁿ)) ≅ (Dᵐ⁺ⁿ, ∂Dᵐ⁺ⁿ)`.
- `TopCat.exists_mem_diskProdBoundary_one`, `TopCat.exists_notMem_diskProdBoundary_one`,
  `TopCat.diskProdHomeomorph_one_one_offAxis_witness`: positive, negative, and off-axis
  `[Nontrivial]` witnesses on `TopCat.disk 1 × TopCat.disk 1` and `TopCat.ball 1 × TopCat.ball 1`.
-/

public section

noncomputable section

open CategoryTheory Metric
open TauCeti (diskCenter coe_diskCenter_down diskCenter_notMem_range_diskBoundaryInclusion
  ballCenter coe_ballCenter_down mem_range_ballInclusion_iff mem_range_diskBoundaryInclusion_iff
  nontrivial_disk_succ nontrivial_ball_succ)

universe u

namespace TopCat

section Concat

/-- Orthogonal block concatenation identifying the product
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` with `EuclideanSpace ℝ (Fin (m + n))` as a
continuous `ℝ`-linear equivalence via `EuclideanSpace.finAddEquivProd.symm`. -/
def euclideanProdConcat (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := n)).symm

/-- `TopCat.euclideanProdConcat m n` is the inverse of `EuclideanSpace.finAddEquivProd`. -/
theorem euclideanProdConcat_def (m n : ℕ) :
    euclideanProdConcat m n =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := n)).symm :=
  (rfl)

/-- Evaluating `TopCat.euclideanProdConcat m n p` at an index `Fin.castAdd n i` in the first block
recovers the `i`-th coordinate `p.1 i`. -/
@[simp, grind =]
theorem euclideanProdConcat_apply_castAdd {m n : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    euclideanProdConcat m n p (Fin.castAdd n i) = p.1 i := by
  simp [euclideanProdConcat, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- Evaluating `TopCat.euclideanProdConcat m n p` at an index `Fin.natAdd m j` in the second block
recovers the `j`-th coordinate `p.2 j`. -/
@[simp, grind =]
theorem euclideanProdConcat_apply_natAdd {m n : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    euclideanProdConcat m n p (Fin.natAdd m j) = p.2 j := by
  simp [euclideanProdConcat, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- The first block of `(TopCat.euclideanProdConcat m n).symm z` at index `i : Fin m` is
`z (Fin.castAdd n i)`. -/
@[simp, grind =]
theorem euclideanProdConcat_symm_fst_apply {m n : ℕ}
    (z : EuclideanSpace ℝ (Fin (m + n))) (i : Fin m) :
    ((euclideanProdConcat m n).symm z).1 i = z (Fin.castAdd n i) := by
  simp [euclideanProdConcat, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- The second block of `(TopCat.euclideanProdConcat m n).symm z` at index `j : Fin n` is
`z (Fin.natAdd m j)`. -/
@[simp, grind =]
theorem euclideanProdConcat_symm_snd_apply {m n : ℕ}
    (z : EuclideanSpace ℝ (Fin (m + n))) (j : Fin n) :
    ((euclideanProdConcat m n).symm z).2 j = z (Fin.natAdd m j) := by
  simp [euclideanProdConcat, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- Pythagorean identity for orthogonal block concatenation: the squared Euclidean norm of
`euclideanProdConcat m n p` is the sum of the squared Euclidean norms of `p.1` and `p.2`. -/
theorem norm_euclideanProdConcat_sq {m n : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ‖euclideanProdConcat m n p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h1 : ‖euclideanProdConcat m n p‖ = ‖WithLp.toLp 2 p‖ := by
    simp [euclideanProdConcat, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]
  rw [h1, WithLp.prod_norm_eq_add (by norm_num)]
  norm_num
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The Euclidean norm of `euclideanProdConcat m n p` is `√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)`. -/
@[simp, grind =]
theorem norm_euclideanProdConcat {m n : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ‖euclideanProdConcat m n p‖ = Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_euclideanProdConcat_sq]

/-- Pythagorean identity for block splitting `(euclideanProdConcat m n).symm`. -/
@[simp, grind =]
theorem norm_euclideanProdConcat_symm_sq {m n : ℕ}
    (z : EuclideanSpace ℝ (Fin (m + n))) :
    ‖((euclideanProdConcat m n).symm z).1‖ ^ 2 +
      ‖((euclideanProdConcat m n).symm z).2‖ ^ 2 = ‖z‖ ^ 2 := by
  have h := norm_euclideanProdConcat_sq ((euclideanProdConcat m n).symm z)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Orthogonal block concatenation vanishes if and only if the pair is zero. -/
@[grind =]
theorem euclideanProdConcat_eq_zero_iff {m n : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    euclideanProdConcat m n p = 0 ↔ p = 0 :=
  (euclideanProdConcat m n).map_eq_zero_iff

end Concat

section RadialHelpers

private lemma unitBallHomeomorph_eq_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (x : E) :
    L.unitBallHomeomorph x = (‖x‖ / ‖L x‖) • L x := by
  have h1 : gauge (L '' closedBall (0 : E) 1) (L x) = ‖x‖ := by
    have h : gauge (L '' closedBall (0 : E) 1) (L x) = gauge (closedBall (0 : E) 1) x := by
      simp_rw [gauge_def', ← map_smul, L.injective.mem_set_image]
    rw [h, gauge_closedBall zero_le_one, div_one]
  rw [L.unitBallHomeomorph_apply, gaugeRescale_def, h1, gauge_closedBall zero_le_one, div_one]

private lemma norm_unitBallHomeomorph_eq_norm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (x : E) :
    ‖L.unitBallHomeomorph x‖ = ‖x‖ := by
  rw [unitBallHomeomorph_eq_smul, norm_smul,
    Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact div_mul_cancel₀ ‖x‖ (norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hx))

private lemma unitBallHomeomorph_symm_eq_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (y : F) :
    L.unitBallHomeomorph.symm y = (‖y‖ / ‖L.symm y‖) • L.symm y := by
  have hy : y = L.unitBallHomeomorph (L.unitBallHomeomorph.symm y) :=
    (L.unitBallHomeomorph.apply_symm_apply y).symm
  set x := L.unitBallHomeomorph.symm y
  have hnorm : ‖y‖ = ‖x‖ := by rw [hy, norm_unitBallHomeomorph_eq_norm]
  rcases eq_or_ne x 0 with hx | hx
  · have hy0 : y = 0 := by
      rw [hy, hx, unitBallHomeomorph_eq_smul]
      simp
    simp [hx, hy0]
  · have hLx : ‖L x‖ ≠ 0 := norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hx)
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hLsymm : L.symm y = (‖x‖ / ‖L x‖) • x := by
      rw [hy, unitBallHomeomorph_eq_smul, map_smul, L.symm_apply_apply]
    have hnormLsymm : ‖L.symm y‖ = ‖x‖ ^ 2 / ‖L x‖ := by
      rw [hLsymm, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      ring
    rw [hnorm, hnormLsymm, hLsymm, smul_smul]
    have h1 : ‖x‖ / (‖x‖ ^ 2 / ‖L x‖) * (‖x‖ / ‖L x‖) = 1 := by field_simp
    rw [h1, one_smul]

end RadialHelpers

section DiskProduct

/-- The radial product homeomorphism `TopCat.disk m × TopCat.disk n ≃ₜ TopCat.disk (m + n)`
obtained by identifying `closedBall 0 1 ×ˢ closedBall 0 1` with the product unit ball under the
supremum norm `max ‖x‖ ‖y‖` and rescaling rays along `TopCat.euclideanProdConcat m n`. -/
def diskProdHomeomorph (m n : ℕ) :
    TopCat.disk.{u} m × TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} (m + n) :=
  let e1 : TopCat.disk.{u} m × TopCat.disk.{u} n ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) ×
        ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Homeomorph.ulift.prodCongr Homeomorph.ulift
  let e2 : ↥(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) ×
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
        ↥(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (Homeomorph.Set.prod _ _).symm
  let e3 : ↥(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
        ↥(closedBall (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) 1) :=
    Homeomorph.setCongr (closedBall_prod_same 0 0 1)
  let e4 : ↥(closedBall (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin (m + n))) 1) :=
    ((euclideanProdConcat m n).unitBallHomeomorph.image _).trans
      (Homeomorph.setCongr (euclideanProdConcat m n).image_unitBallHomeomorph_closedBall)
  e1.trans <| e2.trans <| e3.trans <| e4.trans Homeomorph.ulift.symm

/-- Definitional characterization of `TopCat.diskProdHomeomorph` on the underlying Euclidean
vector via `(euclideanProdConcat m n).unitBallHomeomorph`. -/
theorem diskProdHomeomorph_def {m n : ℕ}
    (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    (diskProdHomeomorph m n p).down.1 =
      (euclideanProdConcat m n).unitBallHomeomorph (p.1.down.1, p.2.down.1) :=
  (rfl)

/-- Explicit radial rescaling formula for `TopCat.diskProdHomeomorph m n`: every pair `(x, y)` is
sent to `(max ‖x‖ ‖y‖ / ‖concat (x, y)‖) • concat (x, y)` (which evaluates to `0` at `(0, 0)` by
`0 / 0 = 0`). -/
theorem coe_diskProdHomeomorph_apply {m n : ℕ}
    (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    (diskProdHomeomorph m n p).down.1 =
      (max ‖p.1.down.1‖ ‖p.2.down.1‖ /
        ‖euclideanProdConcat m n (p.1.down.1, p.2.down.1)‖) •
          euclideanProdConcat m n (p.1.down.1, p.2.down.1) := by
  rw [diskProdHomeomorph_def, unitBallHomeomorph_eq_smul, Prod.norm_mk]

/-- Away from `(TauCeti.diskCenter m, TauCeti.diskCenter n)`, `TopCat.diskProdHomeomorph m n`
rescales the nonzero concatenated vector `euclideanProdConcat m n (p.1.down.1, p.2.down.1)` by
the positive denominator `‖euclideanProdConcat m n (p.1.down.1, p.2.down.1)‖ ≠ 0`. -/
theorem coe_diskProdHomeomorph_apply_of_ne_diskCenter {m n : ℕ}
    {p : TopCat.disk.{u} m × TopCat.disk.{u} n}
    (hp : p ≠ (diskCenter.{u} m, diskCenter.{u} n)) :
    ‖euclideanProdConcat m n (p.1.down.1, p.2.down.1)‖ ≠ 0 ∧
      (diskProdHomeomorph m n p).down.1 =
        (max ‖p.1.down.1‖ ‖p.2.down.1‖ /
          ‖euclideanProdConcat m n (p.1.down.1, p.2.down.1)‖) •
            euclideanProdConcat m n (p.1.down.1, p.2.down.1) := by
  refine ⟨norm_ne_zero_iff.mpr ?_, coe_diskProdHomeomorph_apply p⟩
  rintro h0
  replace h0 := (euclideanProdConcat_eq_zero_iff _).mp h0
  apply hp
  rcases p with ⟨x, y⟩
  have hx : x = diskCenter.{u} m :=
    ULift.ext (Subtype.ext ((Prod.mk.inj h0).1.trans (coe_diskCenter_down m).symm))
  have hy : y = diskCenter.{u} n :=
    ULift.ext (Subtype.ext ((Prod.mk.inj h0).2.trans (coe_diskCenter_down n).symm))
  exact Prod.ext hx hy

/-- Explicit inverse radial rescaling formula for `(TopCat.diskProdHomeomorph m n).symm`: every
point `z` is sent to `(‖z‖ / max ‖split₁ z‖ ‖split₂ z‖) • split z`. -/
theorem coe_diskProdHomeomorph_symm_apply {m n : ℕ}
    (z : TopCat.disk.{u} (m + n)) :
    (((diskProdHomeomorph m n).symm z).1.down.1,
      ((diskProdHomeomorph m n).symm z).2.down.1) =
      (‖z.down.1‖ /
        max ‖((euclideanProdConcat m n).symm z.down.1).1‖
          ‖((euclideanProdConcat m n).symm z.down.1).2‖) •
        (euclideanProdConcat m n).symm z.down.1 := by
  change (euclideanProdConcat m n).unitBallHomeomorph.symm z.down.1 = _
  rw [unitBallHomeomorph_symm_eq_smul, Prod.norm_def]

/-- `TopCat.diskProdHomeomorph m n` sends the supremum of the factor norms `max ‖x‖ ‖y‖` to the
Euclidean norm on `TopCat.disk (m + n)`. -/
@[simp, grind =]
theorem norm_diskProdHomeomorph {m n : ℕ}
    (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    ‖(diskProdHomeomorph m n p).down.1‖ = max ‖p.1.down.1‖ ‖p.2.down.1‖ := by
  rw [diskProdHomeomorph_def, norm_unitBallHomeomorph_eq_norm, Prod.norm_mk]

/-- The inverse `(TopCat.diskProdHomeomorph m n).symm` sends the Euclidean norm on
`TopCat.disk (m + n)` to the supremum of the factor norms. -/
@[simp, grind =]
theorem norm_diskProdHomeomorph_symm {m n : ℕ}
    (z : TopCat.disk.{u} (m + n)) :
    max ‖((diskProdHomeomorph m n).symm z).1.down.1‖
      ‖((diskProdHomeomorph m n).symm z).2.down.1‖ = ‖z.down.1‖ := by
  have h := norm_diskProdHomeomorph ((diskProdHomeomorph m n).symm z)
  rwa [Homeomorph.apply_symm_apply, eq_comm] at h

/-- `TopCat.diskProdHomeomorph m n` maps the pair of disk centers to
`TauCeti.diskCenter (m + n)`. -/
@[simp, grind =]
theorem diskProdHomeomorph_diskCenter (m n : ℕ) :
    diskProdHomeomorph m n (diskCenter.{u} m, diskCenter.{u} n) = diskCenter.{u} (m + n) := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_diskProdHomeomorph_apply, coe_diskCenter_down, coe_diskCenter_down, coe_diskCenter_down]
  simp

/-- `(TopCat.diskProdHomeomorph m n).symm` maps `TauCeti.diskCenter (m + n)` to the pair of disk
centers. -/
@[simp, grind =]
theorem diskProdHomeomorph_symm_diskCenter (m n : ℕ) :
    (diskProdHomeomorph m n).symm (diskCenter.{u} (m + n)) =
      (diskCenter.{u} m, diskCenter.{u} n) := by
  rw [Homeomorph.symm_apply_eq, diskProdHomeomorph_diskCenter]

end DiskProduct

section BallProduct

/-- `TopCat.diskProdHomeomorph m n` carries the product of the open unit balls inside
`TopCat.disk m × TopCat.disk n` onto the open unit ball inside `TopCat.disk (m + n)`. -/
theorem diskProdHomeomorph_mem_range_ballInclusion_iff {m n : ℕ}
    (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    diskProdHomeomorph m n p ∈ Set.range (TopCat.ballInclusion.{u} (m + n)) ↔
      p.1 ∈ Set.range (TopCat.ballInclusion.{u} m) ∧
        p.2 ∈ Set.range (TopCat.ballInclusion.{u} n) := by
  rw [mem_range_ballInclusion_iff, mem_range_ballInclusion_iff, mem_range_ballInclusion_iff,
    norm_diskProdHomeomorph, max_lt_iff]

/-- The radial product homeomorphism `TopCat.ball m × TopCat.ball n ≃ₜ TopCat.ball (m + n)` on open
Euclidean unit balls, compatible with `TopCat.diskProdHomeomorph` under `TopCat.ballInclusion`. -/
def ballProdHomeomorph (m n : ℕ) :
    TopCat.ball.{u} m × TopCat.ball.{u} n ≃ₜ TopCat.ball.{u} (m + n) :=
  let e1 : TopCat.ball.{u} m × TopCat.ball.{u} n ≃ₜ
      ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) ×
        ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Homeomorph.ulift.prodCongr Homeomorph.ulift
  let e2 : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) ×
      ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
        ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (Homeomorph.Set.prod _ _).symm
  let e3 : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
        ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) 1) :=
    Homeomorph.setCongr (ball_prod_same 0 0 1)
  let e4 : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin (m + n))) 1) :=
    ((euclideanProdConcat m n).unitBallHomeomorph.image _).trans
      (Homeomorph.setCongr (euclideanProdConcat m n).image_unitBallHomeomorph_ball)
  e1.trans <| e2.trans <| e3.trans <| e4.trans Homeomorph.ulift.symm

/-- Definitional characterization of `TopCat.ballProdHomeomorph` on the underlying Euclidean
vector via `(euclideanProdConcat m n).unitBallHomeomorph`. -/
theorem ballProdHomeomorph_def {m n : ℕ}
    (q : TopCat.ball.{u} m × TopCat.ball.{u} n) :
    (ballProdHomeomorph m n q).down.1 =
      (euclideanProdConcat m n).unitBallHomeomorph (q.1.down.1, q.2.down.1) :=
  (rfl)

/-- Explicit radial rescaling formula for `TopCat.ballProdHomeomorph m n`. -/
theorem coe_ballProdHomeomorph_apply {m n : ℕ}
    (q : TopCat.ball.{u} m × TopCat.ball.{u} n) :
    (ballProdHomeomorph m n q).down.1 =
      (max ‖q.1.down.1‖ ‖q.2.down.1‖ /
        ‖euclideanProdConcat m n (q.1.down.1, q.2.down.1)‖) •
          euclideanProdConcat m n (q.1.down.1, q.2.down.1) := by
  rw [ballProdHomeomorph_def, unitBallHomeomorph_eq_smul, Prod.norm_mk]

/-- Explicit inverse radial rescaling formula for `(TopCat.ballProdHomeomorph m n).symm`. -/
theorem coe_ballProdHomeomorph_symm_apply {m n : ℕ}
    (w : TopCat.ball.{u} (m + n)) :
    (((ballProdHomeomorph m n).symm w).1.down.1,
      ((ballProdHomeomorph m n).symm w).2.down.1) =
      (‖w.down.1‖ /
        max ‖((euclideanProdConcat m n).symm w.down.1).1‖
          ‖((euclideanProdConcat m n).symm w.down.1).2‖) •
        (euclideanProdConcat m n).symm w.down.1 := by
  change (euclideanProdConcat m n).unitBallHomeomorph.symm w.down.1 = _
  rw [unitBallHomeomorph_symm_eq_smul, Prod.norm_def]

/-- `TopCat.ballProdHomeomorph m n` intertwines `TopCat.ballInclusion` with
`TopCat.diskProdHomeomorph m n`. -/
@[simp, grind =]
theorem ballInclusion_ballProdHomeomorph {m n : ℕ}
    (q : TopCat.ball.{u} m × TopCat.ball.{u} n) :
    TopCat.ballInclusion (m + n) (ballProdHomeomorph m n q) =
      diskProdHomeomorph m n (TopCat.ballInclusion m q.1, TopCat.ballInclusion n q.2) :=
  (rfl)

/-- The first coordinate of `(TopCat.ballProdHomeomorph m n).symm` commutes with
`TopCat.ballInclusion` and `(TopCat.diskProdHomeomorph m n).symm`. -/
@[simp, grind =]
theorem ballInclusion_ballProdHomeomorph_symm_fst {m n : ℕ}
    (w : TopCat.ball.{u} (m + n)) :
    TopCat.ballInclusion m ((ballProdHomeomorph m n).symm w).1 =
      ((diskProdHomeomorph m n).symm (TopCat.ballInclusion (m + n) w)).1 :=
  (rfl)

/-- The second coordinate of `(TopCat.ballProdHomeomorph m n).symm` commutes with
`TopCat.ballInclusion` and `(TopCat.diskProdHomeomorph m n).symm`. -/
@[simp, grind =]
theorem ballInclusion_ballProdHomeomorph_symm_snd {m n : ℕ}
    (w : TopCat.ball.{u} (m + n)) :
    TopCat.ballInclusion n ((ballProdHomeomorph m n).symm w).2 =
      ((diskProdHomeomorph m n).symm (TopCat.ballInclusion (m + n) w)).2 :=
  (rfl)

/-- `TopCat.ballProdHomeomorph m n` maps the supremum of the factor norms `max ‖x‖ ‖y‖` to the
Euclidean norm on `TopCat.ball (m + n)`. -/
@[simp, grind =]
theorem norm_ballProdHomeomorph {m n : ℕ}
    (q : TopCat.ball.{u} m × TopCat.ball.{u} n) :
    ‖(ballProdHomeomorph m n q).down.1‖ = max ‖q.1.down.1‖ ‖q.2.down.1‖ := by
  rw [ballProdHomeomorph_def, norm_unitBallHomeomorph_eq_norm, Prod.norm_mk]

/-- The inverse `(TopCat.ballProdHomeomorph m n).symm` sends the Euclidean norm on
`TopCat.ball (m + n)` to the supremum of the factor norms. -/
@[simp, grind =]
theorem norm_ballProdHomeomorph_symm {m n : ℕ}
    (w : TopCat.ball.{u} (m + n)) :
    max ‖((ballProdHomeomorph m n).symm w).1.down.1‖
      ‖((ballProdHomeomorph m n).symm w).2.down.1‖ = ‖w.down.1‖ := by
  have h := norm_ballProdHomeomorph ((ballProdHomeomorph m n).symm w)
  rwa [Homeomorph.apply_symm_apply, eq_comm] at h

/-- `TopCat.ballProdHomeomorph m n` maps the pair of open-ball centers to
`TauCeti.ballCenter (m + n)`. -/
@[simp, grind =]
theorem ballProdHomeomorph_ballCenter (m n : ℕ) :
    ballProdHomeomorph.{u} m n (ballCenter.{u} m, ballCenter.{u} n) = ballCenter.{u} (m + n) := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_ballProdHomeomorph_apply, coe_ballCenter_down, coe_ballCenter_down, coe_ballCenter_down]
  simp

/-- `(TopCat.ballProdHomeomorph m n).symm` maps `TauCeti.ballCenter (m + n)` to the pair of
open-ball centers. -/
@[simp, grind =]
theorem ballProdHomeomorph_symm_ballCenter (m n : ℕ) :
    (ballProdHomeomorph.{u} m n).symm (ballCenter.{u} (m + n)) =
      (ballCenter.{u} m, ballCenter.{u} n) := by
  rw [Homeomorph.symm_apply_eq, ballProdHomeomorph_ballCenter]

end BallProduct

section BoundaryPair

/-- The product boundary `(∂Dᵐ × Dⁿ) ∪ (Dᵐ × ∂Dⁿ)` inside `TopCat.disk m × TopCat.disk n`. -/
def diskProdBoundary (m n : ℕ) : Set (TopCat.disk.{u} m × TopCat.disk.{u} n) :=
  (Set.range (TopCat.diskBoundaryInclusion.{u} m) ×ˢ Set.univ) ∪
    (Set.univ ×ˢ Set.range (TopCat.diskBoundaryInclusion.{u} n))

/-- Definitional expansion of `TopCat.diskProdBoundary m n`. -/
theorem diskProdBoundary_def (m n : ℕ) :
    diskProdBoundary.{u} m n =
      (Set.range (TopCat.diskBoundaryInclusion.{u} m) ×ˢ Set.univ) ∪
        (Set.univ ×ˢ Set.range (TopCat.diskBoundaryInclusion.{u} n)) :=
  (rfl)

/-- A pair `p : TopCat.disk m × TopCat.disk n` lies in `TopCat.diskProdBoundary m n` if and only
if at least one of its coordinates lies on the boundary sphere of its factor disk. -/
@[grind =]
theorem mem_diskProdBoundary_iff {m n : ℕ} (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    p ∈ diskProdBoundary.{u} m n ↔
      p.1 ∈ Set.range (TopCat.diskBoundaryInclusion.{u} m) ∨
        p.2 ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  simp [diskProdBoundary]

/-- Complementarity of the product boundary and the product of open balls: a point of
`TopCat.disk m × TopCat.disk n` lies outside `TopCat.diskProdBoundary m n` if and only if both
coordinates lie in the open balls `Set.range (TopCat.ballInclusion _)`. -/
theorem notMem_diskProdBoundary_iff_mem_range_ballInclusion {m n : ℕ}
    (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    p ∉ diskProdBoundary.{u} m n ↔
      p.1 ∈ Set.range (TopCat.ballInclusion.{u} m) ∧
        p.2 ∈ Set.range (TopCat.ballInclusion.{u} n) := by
  rw [mem_diskProdBoundary_iff, not_or, mem_range_diskBoundaryInclusion_iff,
    mem_range_diskBoundaryInclusion_iff, mem_range_ballInclusion_iff, mem_range_ballInclusion_iff]
  have h1 : ‖p.1.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.down.2
  have h2 : ‖p.2.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.down.2
  exact ⟨fun ⟨hn1, hn2⟩ ↦ ⟨lt_of_le_of_ne h1 hn1, lt_of_le_of_ne h2 hn2⟩,
    fun ⟨hl1, hl2⟩ ↦ ⟨hl1.ne, hl2.ne⟩⟩

/-- For all `m n : ℕ` (including `m = 0` and `n = 0`), `TopCat.diskProdHomeomorph m n` carries
`TopCat.diskProdBoundary m n` onto the boundary sphere `Set.range (TopCat.diskBoundaryInclusion
(m + n))` of `TopCat.disk (m + n)`. -/
theorem diskProdHomeomorph_mem_range_diskBoundaryInclusion_iff {m n : ℕ}
    (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    diskProdHomeomorph m n p ∈ Set.range (TopCat.diskBoundaryInclusion.{u} (m + n)) ↔
      p ∈ diskProdBoundary.{u} m n := by
  rw [mem_range_diskBoundaryInclusion_iff, mem_diskProdBoundary_iff,
    mem_range_diskBoundaryInclusion_iff, mem_range_diskBoundaryInclusion_iff,
    norm_diskProdHomeomorph]
  have h1 : ‖p.1.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.down.2
  have h2 : ‖p.2.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.down.2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases max_choice ‖p.1.down.1‖ ‖p.2.down.1‖ with hm | hm
    · left; rw [← hm, h]
    · right; rw [← hm, h]
  · rcases h with h | h
    · exact le_antisymm (max_le h1 h2) (by rw [h]; exact le_max_left _ _)
    · exact le_antisymm (max_le h1 h2) (by rw [h]; exact le_max_right _ _)

/-- The explicit homeomorphism `↥(diskProdBoundary m n) ≃ₜ TopCat.diskBoundary (m + n)` obtained
by restricting `TopCat.diskProdHomeomorph m n` to `(∂Dᵐ × Dⁿ) ∪ (Dᵐ × ∂Dⁿ)`. -/
def diskProdBoundaryHomeomorph (m n : ℕ) :
    ↥(diskProdBoundary.{u} m n) ≃ₜ TopCat.diskBoundary.{u} (m + n) where
  toFun q := ULift.up ⟨(diskProdHomeomorph m n q.1).down.1, mem_sphere_zero_iff_norm.2 <|
    mem_range_diskBoundaryInclusion_iff _ |>.1
      ((diskProdHomeomorph_mem_range_diskBoundaryInclusion_iff q.1).2 q.2)⟩
  invFun s := ⟨(diskProdHomeomorph m n).symm (TopCat.diskBoundaryInclusion (m + n) s),
    (diskProdHomeomorph_mem_range_diskBoundaryInclusion_iff _).1 <| by
      rw [Homeomorph.apply_symm_apply]
      exact ⟨s, rfl⟩⟩
  left_inv q := Subtype.ext ((diskProdHomeomorph m n).symm_apply_apply q.1)
  right_inv s := by
    refine ULift.ext (Subtype.ext ?_)
    change (diskProdHomeomorph m n
      ((diskProdHomeomorph m n).symm (TopCat.diskBoundaryInclusion (m + n) s))).down.1 = s.down.1
    rw [Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun :=
    continuous_uliftUp.comp <| Continuous.subtype_mk
      (continuous_subtype_val.comp <| continuous_uliftDown.comp <|
        (diskProdHomeomorph m n).continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk
      ((diskProdHomeomorph m n).symm.continuous.comp
        (TopCat.diskBoundaryInclusion (m + n)).hom.continuous) _

/-- `TopCat.diskProdBoundaryHomeomorph m n` commutes with `TopCat.diskBoundaryInclusion (m + n)`
and the subtype coercion into `TopCat.disk m × TopCat.disk n`. -/
@[simp, grind =]
theorem diskBoundaryInclusion_diskProdBoundaryHomeomorph {m n : ℕ}
    (q : ↥(diskProdBoundary.{u} m n)) :
    TopCat.diskBoundaryInclusion (m + n) (diskProdBoundaryHomeomorph m n q) =
      diskProdHomeomorph m n q.1 :=
  (rfl)

/-- Underlying pair formula for `(TopCat.diskProdBoundaryHomeomorph m n).symm`. -/
@[simp, grind =]
theorem coe_diskProdBoundaryHomeomorph_symm {m n : ℕ}
    (s : TopCat.diskBoundary.{u} (m + n)) :
    ((diskProdBoundaryHomeomorph m n).symm s : TopCat.disk.{u} m × TopCat.disk.{u} n) =
      (diskProdHomeomorph m n).symm (TopCat.diskBoundaryInclusion (m + n) s) :=
  (rfl)

/-- The topological pair `(Dᵐ × Dⁿ, (∂Dᵐ × Dⁿ) ∪ (Dᵐ × ∂Dⁿ))` associated to the product of two
Euclidean closed disks. -/
abbrev diskProdBoundaryPair (m n : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (TopCat.disk.{u} m × TopCat.disk.{u} n))
    (diskProdBoundary.{u} m n)

/-- For all `m n : ℕ`, the product disk-boundary pair `(Dᵐ × Dⁿ, (∂Dᵐ × Dⁿ) ∪ (Dᵐ × ∂Dⁿ))` is
isomorphic in `TopPair` to the `(m + n)`-disk pair `(Dᵐ⁺ⁿ, ∂Dᵐ⁺ⁿ)` via
`TopCat.diskProdHomeomorph m n` on the ambient space and `TopCat.diskProdBoundaryHomeomorph m n`
on the subspace. -/
def diskProdBoundaryPairIso (m n : ℕ) :
    diskProdBoundaryPair.{u} m n ≅ TauCeti.diskBoundaryPair.{u} (m + n) where
  hom := TopPair.ofHom
    (X := diskProdBoundaryPair.{u} m n) (Y := TauCeti.diskBoundaryPair.{u} (m + n))
    (TopCat.isoOfHomeo (diskProdHomeomorph.{u} m n)).hom
    (TopCat.isoOfHomeo (diskProdBoundaryHomeomorph.{u} m n)).hom
    (by
      ext q
      exact diskBoundaryInclusion_diskProdBoundaryHomeomorph q)
  inv := TopPair.ofHom
    (X := TauCeti.diskBoundaryPair.{u} (m + n)) (Y := diskProdBoundaryPair.{u} m n)
    (TopCat.isoOfHomeo (diskProdHomeomorph.{u} m n)).inv
    (TopCat.isoOfHomeo (diskProdBoundaryHomeomorph.{u} m n)).inv
    (by
      ext s
      exact coe_diskProdBoundaryHomeomorph_symm s)
  hom_inv_id := by
    apply TopPair.hom_ext_of_fst
    ext p
    exact (diskProdHomeomorph.{u} m n).symm_apply_apply p
  inv_hom_id := by
    apply TopPair.hom_ext_of_fst
    ext z
    exact (diskProdHomeomorph.{u} m n).apply_symm_apply z

/-- On ambient spaces, `(diskProdBoundaryPairIso m n).hom` evaluates as
`diskProdHomeomorph m n`. -/
@[grind =]
theorem diskProdBoundaryPairIso_hom_fst_apply {m n : ℕ}
    (p : (diskProdBoundaryPair.{u} m n).fst) :
    TopPair.Hom.fst (diskProdBoundaryPairIso.{u} m n).hom p = diskProdHomeomorph m n p :=
  (rfl)

/-- On boundary subspaces, `(diskProdBoundaryPairIso m n).hom` evaluates as
`diskProdBoundaryHomeomorph m n`. -/
@[grind =]
theorem diskProdBoundaryPairIso_hom_snd_apply {m n : ℕ}
    (q : (diskProdBoundaryPair.{u} m n).snd) :
    TopPair.Hom.snd (diskProdBoundaryPairIso.{u} m n).hom q = diskProdBoundaryHomeomorph m n q :=
  (rfl)

/-- On ambient spaces, `(diskProdBoundaryPairIso m n).inv` evaluates as
`(diskProdHomeomorph m n).symm`. -/
@[grind =]
theorem diskProdBoundaryPairIso_inv_fst_apply {m n : ℕ}
    (z : (TauCeti.diskBoundaryPair.{u} (m + n)).fst) :
    TopPair.Hom.fst (diskProdBoundaryPairIso.{u} m n).inv z = (diskProdHomeomorph m n).symm z :=
  (rfl)

/-- On boundary subspaces, `(diskProdBoundaryPairIso m n).inv` evaluates as
`(diskProdBoundaryHomeomorph m n).symm`. -/
@[grind =]
theorem diskProdBoundaryPairIso_inv_snd_apply {m n : ℕ}
    (s : (TauCeti.diskBoundaryPair.{u} (m + n)).snd) :
    TopPair.Hom.snd (diskProdBoundaryPairIso.{u} m n).inv s =
      (diskProdBoundaryHomeomorph m n).symm s :=
  (rfl)

end BoundaryPair

section Witnesses

/-- Positive non-vacuity witness on the nontrivial product disk
`TopCat.disk 1 × TopCat.disk 1`: there exists a point lying in `diskProdBoundary 1 1` whose image
under `diskProdHomeomorph 1 1` has Euclidean norm `1`. -/
theorem exists_mem_diskProdBoundary_one :
    ∃ p : TopCat.disk.{u} 1 × TopCat.disk.{u} 1,
      p ∈ diskProdBoundary.{u} 1 1 ∧ ‖(diskProdHomeomorph 1 1 p).down.1‖ = 1 := by
  let s : TopCat.diskBoundary.{u} 1 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨(TopCat.diskBoundaryInclusion 1 s, diskCenter.{u} 1), ?_, ?_⟩
  · rw [mem_diskProdBoundary_iff]
    exact .inl ⟨s, rfl⟩
  · rw [norm_diskProdHomeomorph, TauCeti.TopCat.norm_diskBoundaryInclusion, coe_diskCenter_down,
      norm_zero, max_eq_left zero_le_one]

/-- Negative non-tautology witness on the nontrivial product disk
`TopCat.disk 1 × TopCat.disk 1`: the center pair `(TauCeti.diskCenter 1, TauCeti.diskCenter 1)`
does not lie in `TopCat.diskProdBoundary 1 1` and maps to `TauCeti.diskCenter 2` of Euclidean
norm `0`. -/
theorem exists_notMem_diskProdBoundary_one :
    ∃ q : TopCat.disk.{u} 1 × TopCat.disk.{u} 1,
      q ∉ diskProdBoundary.{u} 1 1 ∧ ‖(diskProdHomeomorph 1 1 q).down.1‖ = 0 := by
  refine ⟨(diskCenter.{u} 1, diskCenter.{u} 1), ?_, ?_⟩
  · rw [mem_diskProdBoundary_iff, not_or]
    exact ⟨diskCenter_notMem_range_diskBoundaryInclusion 1,
      diskCenter_notMem_range_diskBoundaryInclusion 1⟩
  · rw [diskProdHomeomorph_diskCenter, coe_diskCenter_down, norm_zero]

/-- Non-degenerate off-axis witness on the nontrivial product spaces
`TopCat.disk 1 × TopCat.disk 1` and `TopCat.ball 1 × TopCat.ball 1`: at the boundary corner
`(e₀, e₀)` with `‖e₀‖ = 1` in both factors, `TopCat.diskProdHomeomorph 1 1` sends `(e₀, e₀)` to a
unit-norm vector whose coordinates are strictly rescaled by `(√2)⁻¹ ≠ 1`, while at an off-axis
nonzero interior pair `(half, half)` of norm `1 / 2`, `TopCat.ballProdHomeomorph 1 1` preserves the
supremum norm `1 / 2`. -/
theorem diskProdHomeomorph_one_one_offAxis_witness :
    Nontrivial (TopCat.disk.{u} 1 × TopCat.disk.{u} 1) ∧
      Nontrivial (TopCat.ball.{u} 1 × TopCat.ball.{u} 1) ∧
      (∃ e : TopCat.disk.{u} 1,
        ‖e.down.1‖ = 1 ∧
          (e, e) ∈ diskProdBoundary.{u} 1 1 ∧
          ‖(diskProdHomeomorph.{u} 1 1 (e, e)).down.1‖ = 1 ∧
          (∀ i : Fin (1 + 1),
            (diskProdHomeomorph.{u} 1 1 (e, e)).down.1 i = (Real.sqrt 2)⁻¹) ∧
          (Real.sqrt 2)⁻¹ ≠ 1) ∧
      (∃ q : TopCat.ball.{u} 1,
        q ≠ ballCenter.{u} 1 ∧
          ‖q.down.1‖ = 1 / 2 ∧
          ‖(ballProdHomeomorph.{u} 1 1 (q, q)).down.1‖ = 1 / 2) := by
  have : Nontrivial (TopCat.disk.{u} 1) := nontrivial_disk_succ 0
  have : Nontrivial (TopCat.ball.{u} 1) := nontrivial_ball_succ 0
  let v₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁]
  let e : TopCat.disk.{u} 1 := ULift.up ⟨v₁, by rw [mem_closedBall_zero_iff, hv₁]⟩
  have hconcat_norm : ‖euclideanProdConcat 1 1 (e.down.1, e.down.1)‖ = Real.sqrt 2 := by
    rw [norm_euclideanProdConcat]
    change Real.sqrt (‖v₁‖ ^ 2 + ‖v₁‖ ^ 2) = Real.sqrt 2
    rw [hv₁]
    norm_num
  have hsqrt2_inv_ne : (Real.sqrt 2)⁻¹ ≠ 1 := by
    intro h
    have hsqrt : Real.sqrt 2 = 1 := by simpa using congrArg Inv.inv h
    have hsq : (Real.sqrt 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  let v₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hv₂ : ‖v₂‖ = 1 / 2 := by
    rw [PiLp.norm_single]
    norm_num
  let q : TopCat.ball.{u} 1 := ULift.up ⟨v₂, by rw [mem_ball_zero_iff, hv₂]; norm_num⟩
  have hq_ne : q ≠ ballCenter.{u} 1 := by
    intro h
    have hnorm : ‖q.down.1‖ = ‖(ballCenter.{u} 1).down.1‖ :=
      congrArg (fun x : TopCat.ball.{u} 1 ↦ ‖x.down.1‖) h
    rw [coe_ballCenter_down, norm_zero] at hnorm
    change ‖v₂‖ = 0 at hnorm
    linarith
  refine ⟨inferInstance, inferInstance, ⟨e, hv₁, ?_, ?_, ?_, hsqrt2_inv_ne⟩,
    ⟨q, hq_ne, hv₂, ?_⟩⟩
  · rw [mem_diskProdBoundary_iff]
    left
    rw [mem_range_diskBoundaryInclusion_iff]
    exact hv₁
  · rw [norm_diskProdHomeomorph]
    change max ‖v₁‖ ‖v₁‖ = 1
    rw [hv₁, max_self]
  · intro i
    rw [coe_diskProdHomeomorph_apply, hconcat_norm]
    have hmax : max ‖e.down.1‖ ‖e.down.1‖ = 1 := by
      change max ‖v₁‖ ‖v₁‖ = 1
      rw [hv₁, max_self]
    rw [hmax, one_div, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change (Real.sqrt 2)⁻¹ * euclideanProdConcat 1 1 (v₁, v₁) (Fin.castAdd 1 0) = _
      rw [euclideanProdConcat_apply_castAdd]
      simp [v₁]
    · change (Real.sqrt 2)⁻¹ * euclideanProdConcat 1 1 (v₁, v₁) (Fin.natAdd 1 0) = _
      rw [euclideanProdConcat_apply_natAdd]
      simp [v₁]
  · rw [norm_ballProdHomeomorph]
    change max ‖v₂‖ ‖v₂‖ = 1 / 2
    rw [hv₂, max_self]

end Witnesses

end TopCat

end
