module

public import PaperLib.AlgebraicGeometry.BridgelandStability.CoveringGroup
public import PaperLib.AlgebraicGeometry.BridgelandStability.Tilting
public import PaperLib.AlgebraicGeometry.TiltStability.ChernShift
public import PaperLib.AlgebraicGeometry.TiltStability.WeakStability
import PaperLib.AlgebraicGeometry.TiltStability.SlicingOrder

/-!
# BMT Double-Tilted Hearts, Rotated Central Charges, and Zero-Slope Equivalence

Domain-agnostic Bayer–Macrì–Toda (BMT) double-tilt construction on degree-truncated Chern vectors
`Fin 4 → ℝ` and on triangulated categories, establishing the Happel–Reiten–Smalø tilted heart at
phase `1 / 2` (slope `0`), the rotated central charge `bmtCentralCharge`, and the exact categorical
equivalence between zero-slope weak semistability and double-tilted Bridgeland semistability.

## Main declarations

- `AlgebraicGeometry.TiltStability.bmtCentralCharge`,
  `AlgebraicGeometry.TiltStability.im_bmtCentralCharge_eq_neg_re_tiltCentralCharge`,
  `AlgebraicGeometry.TiltStability.im_bmtCentralCharge_eq_zero_iff_tiltSlope_eq_zero`,
  `AlgebraicGeometry.TiltStability.re_bmtCentralCharge_pos_of_bmtQuadraticForm_nonneg`,
  `AlgebraicGeometry.TiltStability.bmtCentralCharge_sign_witness`.
- `WeakBridgelandPreStability.doubleTiltTStructure`,
  `WeakBridgelandPreStability.doubleTiltTStructure_eq_hrsTilt`,
  `WeakBridgelandPreStability.mem_heart_inter_doubleTiltHeart_iff`,
  `WeakBridgelandPreStability.mem_doubleTiltHeart_iff_heartTorsion`,
  `WeakBridgelandPreStability.mem_heart_inter_doubleTiltHeart_shift_one_iff`,
  `WeakBridgelandPreStability.mem_doubleTiltHeart_shift_one_iff_heartTorsionFree`,
  `WeakBridgelandPreStability.isZero_of_mem_heart_of_shift_mem_doubleTiltHeart`.
- `WeakBridgelandPreStability.isWeakSemistable_half_iff_isDoubleTiltSemistable_shift`,
  `WeakBridgelandPreStability.isWeakSemistable_half_iff_exists_doubleTiltSlice`.
- `CategoryTheory.Triangulated.boundedDerivedRatQuarterTurnWeakPreStability`,
  `CategoryTheory.Triangulated.boundedDerivedRatDoubleTiltPreStability`,
  `CategoryTheory.Triangulated.boundedDerivedRatDoubleTilt_witnesses`.
-/

@[expose] public section

namespace AlgebraicGeometry.TiltStability

/-! ### Section 1: BMT Rotated Central Charge on `Fin 4 → ℝ` -/

/-- The Bayer–Macrì–Toda rotated central charge on degree-truncated Chern vectors `Fin 4 → ℝ`:
`Z^c_{b, α}(v) = (-v₃^b + c α² v₁^b) + i (v₂^b - (α² / 2) v₀^b)` (giving classic BMT at `c = 1 / 6`
and the Feyzbakhsh–Thomas normalization at `c = 3 / 10`). -/
noncomputable def bmtCentralCharge (c α b : ℝ) (v : Fin 4 → ℝ) : ℂ :=
  ⟨-(tiltShift b v 3) + c * α ^ 2 * tiltShift b v 1,
    tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0⟩

/-- Unfolding identity for `bmtCentralCharge`. -/
theorem bmtCentralCharge_def (c α b : ℝ) (v : Fin 4 → ℝ) :
    bmtCentralCharge c α b v =
      ⟨-(tiltShift b v 3) + c * α ^ 2 * tiltShift b v 1,
        tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0⟩ := rfl

@[simp, grind =]
theorem bmtCentralCharge_re (c α b : ℝ) (v : Fin 4 → ℝ) :
    (bmtCentralCharge c α b v).re = -(tiltShift b v 3) + c * α ^ 2 * tiltShift b v 1 := rfl

@[simp, grind =]
theorem bmtCentralCharge_im (c α b : ℝ) (v : Fin 4 → ℝ) :
    (bmtCentralCharge c α b v).im = tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0 := rfl

@[simp]
theorem bmtCentralCharge_zero (c α b : ℝ) : bmtCentralCharge c α b 0 = 0 := by
  apply Complex.ext <;> simp

@[simp]
theorem bmtCentralCharge_add (c α b : ℝ) (u w : Fin 4 → ℝ) :
    bmtCentralCharge c α b (u + w) = bmtCentralCharge c α b u + bmtCentralCharge c α b w := by
  apply Complex.ext <;>
    simp only [bmtCentralCharge_re, bmtCentralCharge_im, Complex.add_re, Complex.add_im,
      tiltShift_add, Pi.add_apply] <;> ring

@[simp]
theorem bmtCentralCharge_neg (c α b : ℝ) (v : Fin 4 → ℝ) :
    bmtCentralCharge c α b (-v) = -bmtCentralCharge c α b v := by
  apply Complex.ext <;>
    simp only [bmtCentralCharge_re, bmtCentralCharge_im, Complex.neg_re, Complex.neg_im,
      tiltShift_neg, Pi.neg_apply] <;> ring

@[simp]
theorem bmtCentralCharge_sub (c α b : ℝ) (u w : Fin 4 → ℝ) :
    bmtCentralCharge c α b (u - w) = bmtCentralCharge c α b u - bmtCentralCharge c α b w := by
  rw [sub_eq_add_neg, bmtCentralCharge_add, bmtCentralCharge_neg, sub_eq_add_neg]

@[simp]
theorem bmtCentralCharge_smul (c α b r : ℝ) (v : Fin 4 → ℝ) :
    bmtCentralCharge c α b (r • v) = (r : ℂ) * bmtCentralCharge c α b v := by
  apply Complex.ext <;>
    simp only [bmtCentralCharge_re, bmtCentralCharge_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, tiltShift_smul, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Quarter-turn compatibility: `Im(Z^c_{b, α}(v)) = -Re(Z_{α, b}(v))`. -/
theorem im_bmtCentralCharge_eq_neg_re_tiltCentralCharge (c α b : ℝ) (v : Fin 4 → ℝ) :
    (bmtCentralCharge c α b v).im = -(tiltCentralCharge α b v).re := by
  rw [bmtCentralCharge_im, tiltCentralCharge_re, neg_neg]

/-- When `tiltShift b v 1 ≠ 0`, `Im(Z^c_{b, α}(v)) = 0` holds iff `tiltSlope α b v = 0`. -/
theorem im_bmtCentralCharge_eq_zero_iff_tiltSlope_eq_zero {c α b : ℝ} {v : Fin 4 → ℝ}
    (hv : tiltShift b v 1 ≠ 0) :
    (bmtCentralCharge c α b v).im = 0 ↔ tiltSlope α b v = 0 := by
  rw [bmtCentralCharge_im, sub_eq_zero, tiltSlope_eq_zero_iff hv]

/-- Strict positivity of `Re(Z^c_{b, α}(v))` along the zero-slope locus for `1 / 6 < c`: if
`0 < α`, `0 < tiltShift b v 1`, `(bmtCentralCharge c α b v).im = 0`, `1 / 6 < c`, and
`0 ≤ bmtQuadraticForm 0 α b v`, then `0 < (bmtCentralCharge c α b v).re` (so `-Z^c_{b, α}(v)` lies
strictly on the negative real ray `(-∞, 0) ⊆ ℍ`). -/
theorem re_bmtCentralCharge_pos_of_bmtQuadraticForm_nonneg {c α b : ℝ} {v : Fin 4 → ℝ}
    (hα : 0 < α) (hv₁ : 0 < tiltShift b v 1) (him : (bmtCentralCharge c α b v).im = 0)
    (hc : 1 / 6 < c) (hQ : 0 ≤ bmtQuadraticForm 0 α b v) :
    0 < (bmtCentralCharge c α b v).re := by
  have hv₂ : tiltShift b v 2 = (α ^ 2 / 2) * tiltShift b v 0 :=
    sub_eq_zero.mp (bmtCentralCharge_im c α b v ▸ him)
  have hdisc : bogomolovDisc v = (tiltShift b v 1) ^ 2 - α ^ 2 * (tiltShift b v 0) ^ 2 := by
    rw [← bogomolovDisc_tiltShift b v, bogomolovDisc_def, hv₂]; ring
  rw [bmtQuadraticForm_def, zero_mul, sub_zero, hdisc, hv₂] at hQ
  have hle : 6 * tiltShift b v 1 * tiltShift b v 3 ≤ α ^ 2 * (tiltShift b v 1) ^ 2 := by
    nlinarith
  have hv₃ : tiltShift b v 3 ≤ (1 / 6) * α ^ 2 * tiltShift b v 1 := by nlinarith
  rw [bmtCentralCharge_re]
  have hdiff : 0 < (c - 1 / 6) * α ^ 2 * tiltShift b v 1 :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos hα)) hv₁
  linarith

private def mkBMTVec (v0 v1 v2 v3 : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3

/-- Authentic positive and negative numeric witnesses for
`re_bmtCentralCharge_pos_of_bmtQuadraticForm_nonneg`: on a zero-slope vector `v = (0, 1, 0, 1 / 6)`
at `α = 1`, `b = 0` (`bmtQuadraticForm 0 1 0 v = 0`), `c = 3 / 10 > 1 / 6` yields
`0 < (bmtCentralCharge (3 / 10) 1 0 v).re` (and `(-bmtCentralCharge (3 / 10) 1 0 v) ∈ ℍ`), whereas
`c = 1 / 10 < 1 / 6` yields `(bmtCentralCharge (1 / 10) 1 0 v).re < 0`, demonstrating sharpness of
`1 / 6 < c`. -/
theorem bmtCentralCharge_sign_witness :
    ∃ v : Fin 4 → ℝ,
      0 < tiltShift 0 v 1 ∧
      (bmtCentralCharge (3 / 10) 1 0 v).im = 0 ∧
      bmtQuadraticForm 0 1 0 v = 0 ∧
      0 < (bmtCentralCharge (3 / 10) 1 0 v).re ∧
      (-bmtCentralCharge (3 / 10) 1 0 v).MemSemiClosedUpperHalfPlane ∧
      (bmtCentralCharge (1 / 10) 1 0 v).im = 0 ∧
      (bmtCentralCharge (1 / 10) 1 0 v).re < 0 := by
  let v := mkBMTVec 0 1 0 (1 / 6)
  have h1pos : 0 < tiltShift 0 v 1 := by rw [tiltShift_zero]; change (0 : ℝ) < 1; norm_num
  have him3 : (bmtCentralCharge (3 / 10) 1 0 v).im = 0 := by
    rw [bmtCentralCharge_im, tiltShift_zero]; change (0 : ℝ) - 1 ^ 2 / 2 * 0 = 0; norm_num
  have hΔ : bogomolovDisc v = 1 := by
    rw [bogomolovDisc_def]; change (1 : ℝ) ^ 2 - 2 * 0 * 0 = 1; norm_num
  have hQ : bmtQuadraticForm 0 1 0 v = 0 := by
    rw [bmtQuadraticForm_def, hΔ, tiltShift_zero]
    change (1 : ℝ) ^ 2 * 1 + 4 * (0 : ℝ) ^ 2 - 6 * 1 * (1 / 6 - 0 * Real.sqrt 1) = 0
    norm_num
  have hre3 : 0 < (bmtCentralCharge (3 / 10) 1 0 v).re :=
    re_bmtCentralCharge_pos_of_bmtQuadraticForm_nonneg zero_lt_one h1pos him3 (by norm_num) hQ.ge
  refine ⟨v, h1pos, him3, hQ, hre3, ?_, ?_, ?_⟩
  · rw [Complex.memSemiClosedUpperHalfPlane_iff, Complex.neg_im, him3, neg_zero, Complex.neg_re]
    exact Or.inr ⟨rfl, neg_lt_zero.mpr hre3⟩
  · rw [bmtCentralCharge_im, tiltShift_zero]; change (0 : ℝ) - 1 ^ 2 / 2 * 0 = 0; norm_num
  · rw [bmtCentralCharge_re, tiltShift_zero]
    change -(1 / 6 : ℝ) + 1 / 10 * 1 ^ 2 * 1 < 0; norm_num

end AlgebraicGeometry.TiltStability

namespace CategoryTheory
open Category Limits Preadditive Pretriangulated Triangulated ZeroObject
open TauCeti (AbelianK0 TriangulatedK0)
universe w v u

namespace Triangulated

/-! ### Section 2: Double-Tilted `t`-Structure and Heart Intersections -/

section DoubleTiltTStructure
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [EssentiallySmall.{w} D]

namespace WeakBridgelandPreStability

/-- The double-tilted `t`-structure `σ.slicing.tStructure (1 / 2)` of a weak Bridgeland
pre-stability condition `σ`, with heart `P((1 / 2, 3 / 2]) = ⟨F_{1/2}⟦1⟧, T_{1/2}⟩`. -/
noncomputable def doubleTiltTStructure (σ : WeakBridgelandPreStability D) : TStructure D :=
  σ.slicing.tStructure (1 / 2)

/-- Unfolding identity for `WeakBridgelandPreStability.doubleTiltTStructure`. -/
theorem doubleTiltTStructure_def (σ : WeakBridgelandPreStability D) :
    σ.doubleTiltTStructure = σ.slicing.tStructure (1 / 2) := rfl

@[simp, grind =]
theorem doubleTiltTStructure_le (σ : WeakBridgelandPreStability D) (n : ℤ) :
    σ.doubleTiltTStructure.le n = σ.slicing.sliceIoi (1 / 2 - n) := rfl

@[simp, grind =]
theorem doubleTiltTStructure_ge (σ : WeakBridgelandPreStability D) (n : ℤ) :
    σ.doubleTiltTStructure.ge n = σ.slicing.sliceIic (1 / 2 + 1 - n) := rfl

@[simp, grind =]
theorem doubleTiltTStructure_heart (σ : WeakBridgelandPreStability D) :
    σ.doubleTiltTStructure.heart = σ.slicing.sliceIoc (1 / 2) (3 / 2) := by
  rw [doubleTiltTStructure_def, σ.slicing.tStructure_heart,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]

/-- Identification of `σ.doubleTiltTStructure` with the Happel–Reiten–Smalø tilt of
`σ.slicing.tStructure 0` at `(σ.slicing.heartTorsion (1 / 2), σ.slicing.heartTorsionFree (1 / 2))`.
-/
theorem doubleTiltTStructure_eq_hrsTilt (σ : WeakBridgelandPreStability D) :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let _ := σ.slicing.hasTorsionDecomposition_heart hhalf
    σ.doubleTiltTStructure =
      (σ.slicing.tStructure 0).hrsTilt (σ.slicing.torsionTheory_heart hhalf) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  exact (σ.slicing.hrsTilt_tStructure_zero hhalf).symm

/-- Exact intersection of the base heart `(σ.slicing.tStructure 0).heart` with the double-tilted
heart `σ.doubleTiltTStructure.heart`: `E` lies in both hearts iff `E ∈ P((1 / 2, 1])` (i.e. `E`
belongs to the torsion class `σ.slicing.heartTorsion (1 / 2)`). -/
theorem mem_heart_inter_doubleTiltHeart_iff (σ : WeakBridgelandPreStability D) (E : D) :
    ((σ.slicing.tStructure 0).heart E ∧ σ.doubleTiltTStructure.heart E) ↔
      ∃ hE : (σ.slicing.tStructure 0).heart E, σ.slicing.heartTorsion (1 / 2) ⟨E, hE⟩ := by
  refine ⟨fun ⟨h0, hhalf⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hT⟩ ↦ ⟨h0, ?_⟩⟩
  · rw [Slicing.mem_heartTorsion_iff]
    rw [doubleTiltTStructure_heart, Slicing.mem_sliceIoc_iff] at hhalf
    exact hhalf.1
  · rw [Slicing.mem_heartTorsion_iff] at hT
    have h0' : σ.slicing.sliceIoc 0 (0 + 1) E := by rwa [← σ.slicing.tStructure_heart 0]
    rw [doubleTiltTStructure_heart, Slicing.mem_sliceIoc_iff]
    exact ⟨hT, σ.slicing.sliceIic_monotone (by norm_num) E h0'.2⟩

/-- For an object `E : (σ.slicing.tStructure 0).heart.FullSubcategory` in the base heart,
`E.obj ∈ σ.doubleTiltTStructure.heart` iff `E ∈ σ.slicing.heartTorsion (1 / 2)`. -/
@[simp]
theorem mem_doubleTiltHeart_iff_heartTorsion (σ : WeakBridgelandPreStability D)
    (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    σ.doubleTiltTStructure.heart E.obj ↔ σ.slicing.heartTorsion (1 / 2) E := by
  refine ⟨fun hhalf ↦ ?_, fun hT ↦ ?_⟩
  · obtain ⟨h0, hT⟩ := (σ.mem_heart_inter_doubleTiltHeart_iff E.obj).mp ⟨E.property, hhalf⟩
    exact hT
  · exact ((σ.mem_heart_inter_doubleTiltHeart_iff E.obj).mpr ⟨E.property, hT⟩).2

/-- Exact intersection of `(σ.slicing.tStructure 0).heart` with `E⟦1⟧ ∈ doubleTiltTStructure.heart`
(i.e. `E ∈ A_{b, α}⟦-1⟧`): `E ∈ heart(0)` and `E⟦1⟧ ∈ heart(1 / 2)` iff `E ∈ P((0, 1 / 2])` (i.e.
`E` belongs to the torsion-free class `σ.slicing.heartTorsionFree (1 / 2)`). -/
theorem mem_heart_inter_doubleTiltHeart_shift_one_iff (σ : WeakBridgelandPreStability D) (E : D) :
    ((σ.slicing.tStructure 0).heart E ∧ σ.doubleTiltTStructure.heart (E⟦(1 : ℤ)⟧)) ↔
      ∃ hE : (σ.slicing.tStructure 0).heart E, σ.slicing.heartTorsionFree (1 / 2) ⟨E, hE⟩ := by
  have h12 : (1 / 2 : ℝ) + ((1 : ℤ) : ℝ) = 3 / 2 := by push_cast; norm_num
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hF⟩ ↦ ⟨h0, ?_⟩⟩
  · rw [Slicing.mem_heartTorsionFree_iff]
    rw [doubleTiltTStructure_heart, Slicing.mem_sliceIoc_iff] at h1
    exact (σ.slicing.sliceIic_shift_iff (1 : ℤ) (1 / 2) E).mp (h12.symm ▸ h1.2)
  · rw [Slicing.mem_heartTorsionFree_iff] at hF
    have h0' : σ.slicing.sliceIoc 0 (0 + 1) E := by rwa [← σ.slicing.tStructure_heart 0]
    rw [doubleTiltTStructure_heart, Slicing.mem_sliceIoc_iff]
    refine ⟨?_, h12 ▸ (σ.slicing.sliceIic_shift_iff (1 : ℤ) (1 / 2) E).mpr hF⟩
    have hshift := (σ.slicing.sliceIoi_shift_iff (1 : ℤ) 0 E).mpr h0'.1
    exact σ.slicing.sliceIoi_antitone (by push_cast; norm_num) _ hshift

/-- For an object `E : (σ.slicing.tStructure 0).heart.FullSubcategory` in the base heart,
`E.obj⟦1⟧ ∈ σ.doubleTiltTStructure.heart` iff `E ∈ σ.slicing.heartTorsionFree (1 / 2)`. -/
@[simp]
theorem mem_doubleTiltHeart_shift_one_iff_heartTorsionFree (σ : WeakBridgelandPreStability D)
    (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    σ.doubleTiltTStructure.heart (E.obj⟦(1 : ℤ)⟧) ↔ σ.slicing.heartTorsionFree (1 / 2) E := by
  refine ⟨fun h1 ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨h0, hF⟩ := (σ.mem_heart_inter_doubleTiltHeart_shift_one_iff E.obj).mp ⟨E.property, h1⟩
    exact hF
  · exact ((σ.mem_heart_inter_doubleTiltHeart_shift_one_iff E.obj).mpr ⟨E.property, hF⟩).2

/-- Vanishing outside degrees `0` and `1`: if `E ∈ (σ.slicing.tStructure 0).heart` and
`E⟦k⟧ ∈ σ.doubleTiltTStructure.heart` for an integer `k` with `k ≠ 0` and `k ≠ 1`, then `IsZero E`.
-/
theorem isZero_of_mem_heart_of_shift_mem_doubleTiltHeart (σ : WeakBridgelandPreStability D)
    {E : D} {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (h0 : (σ.slicing.tStructure 0).heart E)
    (hk : σ.doubleTiltTStructure.heart (E⟦k⟧)) : IsZero E := by
  by_contra hE
  have h0' : σ.slicing.sliceIoc 0 (0 + 1) E := by rwa [← σ.slicing.tStructure_heart 0]
  rw [doubleTiltTStructure_heart, Slicing.mem_sliceIoc_iff] at hk
  have hgt0 : 0 < σ.slicing.botPhase E hE :=
    (σ.slicing.mem_sliceIoi_iff_lt_botPhase 0 E).mp h0'.1 hE
  have hle1 : σ.slicing.topPhase E hE ≤ 1 := by
    simpa using (σ.slicing.mem_sliceIic_iff_topPhase_le (0 + 1) E).mp h0'.2 hE
  have hbot_le_top : σ.slicing.botPhase E hE ≤ σ.slicing.topPhase E hE :=
    σ.slicing.botPhase_le_topPhase E hE
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hE_gt : σ.slicing.sliceIoi (1 / 2 - (k : ℝ)) E :=
      (σ.slicing.sliceIoi_shift_iff k (1 / 2 - (k : ℝ)) E).mp (by
        convert hk.1 using 1; ring)
    have hbot := (σ.slicing.mem_sliceIoi_iff_lt_botPhase (1 / 2 - (k : ℝ)) E).mp hE_gt hE
    linarith
  · have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hE_le : σ.slicing.sliceIic (3 / 2 - (k : ℝ)) E :=
      (σ.slicing.sliceIic_shift_iff k (3 / 2 - (k : ℝ)) E).mp (by
        convert hk.2 using 1; ring)
    have htop := (σ.slicing.mem_sliceIic_iff_topPhase_le (3 / 2 - (k : ℝ)) E).mp hE_le hE
    linarith

/-! ### Section 3: Zero-Slope Weak Semistability ↔ Double-Tilt Bridgeland Semistability -/

/-- **Zero-Slope Double-Tilt Semistability Equivalence (Shifted Phase-`1` Form)**: given a weak
Bridgeland pre-stability condition `σ` and a Bridgeland pre-stability condition `τ` on `D` whose
standard heart `(τ.slicing.tStructure 0).heart` agrees with `σ.doubleTiltTStructure.heart` and
whose central charges satisfy Quarter-Turn Rotation (`Im Z_τ = -Re Z_σ` on `heart(0)`, with
`0 < Re Z_τ` on `Re Z_σ = 0`, `0 < Im Z_σ`), any `E ∈ (σ.slicing.tStructure 0).heart` with
`(σ.charge [E]).re = 0` and `0 < (σ.charge [E]).im` satisfies
`σ.slicing.slice (1 / 2) E ↔ τ.slicing.slice 1 (E⟦1⟧)`. -/
theorem isWeakSemistable_half_iff_isDoubleTiltSemistable_shift (σ : WeakBridgelandPreStability D)
    (τ : BridgelandPreStability D)
    (hheart : (τ.slicing.tStructure 0).heart = σ.doubleTiltTStructure.heart)
    (hIm : ∀ X : D, (σ.slicing.tStructure 0).heart X →
      (τ.charge (TriangulatedK0.of X)).im = -(σ.charge (TriangulatedK0.of X)).re)
    (hRe : ∀ X : D, (σ.slicing.tStructure 0).heart X →
      (σ.charge (TriangulatedK0.of X)).re = 0 → 0 < (σ.charge (TriangulatedK0.of X)).im →
      0 < (τ.charge (TriangulatedK0.of X)).re)
    {E : D} (hE_heart : (σ.slicing.tStructure 0).heart E)
    (hE_re : (σ.charge (TriangulatedK0.of E)).re = 0)
    (hE_im : 0 < (σ.charge (TriangulatedK0.of E)).im) :
    σ.slicing.slice (1 / 2) E ↔ τ.slicing.slice 1 (E⟦(1 : ℤ)⟧) := by
  have hE_nz : ¬ IsZero E := fun hZ ↦ by
    rw [TriangulatedK0.of_eq_zero_of_isZero hZ, map_zero, Complex.zero_im] at hE_im
    exact lt_irrefl 0 hE_im
  have hτ_heart_iff : ∀ X : D, τ.slicing.sliceIoc 0 1 X ↔ σ.doubleTiltTStructure.heart X := by
    intro X
    have h0 := congr_fun (τ.slicing.tStructure_heart 0) X
    rw [zero_add, hheart] at h0
    exact h0.symm.to_iff
  have hph1 : (τ.charge (TriangulatedK0.of (E⟦(1 : ℤ)⟧))).bridgelandPhase = 1 := by
    have hK0 : τ.charge (TriangulatedK0.of (E⟦(1 : ℤ)⟧)) = -τ.charge (TriangulatedK0.of E) := by
      rw [TriangulatedK0.of_shift, show ((1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_smul,
        map_neg]
    rw [hK0, Complex.bridgelandPhase_def, div_eq_one_iff_eq Real.pi_ne_zero,
      Complex.arg_eq_pi_iff]
    simp [hIm E hE_heart, hE_re, hRe E hE_heart hE_re hE_im]
  refine ⟨fun hslice ↦ ?_, fun hslice1 ↦ ?_⟩
  · have hE_F : σ.slicing.heartTorsionFree (1 / 2) ⟨E, hE_heart⟩ :=
      σ.slicing.slice_le_sliceIic le_rfl E hslice
    have hE1_dt : σ.doubleTiltTStructure.heart (E⟦(1 : ℤ)⟧) :=
      ((σ.mem_heart_inter_doubleTiltHeart_shift_one_iff E).mpr ⟨hE_heart, hE_F⟩).2
    have hE1_Ioc : τ.slicing.sliceIoc 0 1 (E⟦(1 : ℤ)⟧) := (hτ_heart_iff _).mpr hE1_dt
    rw [τ.slice_iff_of_sliceIoc ⟨zero_lt_one, le_rfl⟩ hE1_Ioc]
    refine Or.inr ⟨hph1, fun F G _ _ _ _ hFIoc _ hF0 ↦ ?_⟩
    rw [hph1]
    exact (Complex.memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc.mp
      (τ.charge_mem_upperHalfPlane_of_sliceIoc hFIoc hF0)).2
  · have hE1_Ioc : τ.slicing.sliceIoc 0 1 (E⟦(1 : ℤ)⟧) :=
      ⟨τ.slicing.slice_le_sliceIoi zero_lt_one _ hslice1,
       τ.slicing.slice_le_sliceIic le_rfl _ hslice1⟩
    have hE1_dt : σ.doubleTiltTStructure.heart (E⟦(1 : ℤ)⟧) := (hτ_heart_iff _).mp hE1_Ioc
    obtain ⟨_, hE_F⟩ := (σ.mem_heart_inter_doubleTiltHeart_shift_one_iff E).mp ⟨hE_heart, hE1_dt⟩
    rw [Slicing.mem_heartTorsionFree_iff] at hE_F
    have htop_le : σ.slicing.topPhase E hE_nz ≤ 1 / 2 :=
      (σ.slicing.mem_sliceIic_iff_topPhase_le (1 / 2) E).mp hE_F hE_nz
    have hE_Ioc : σ.slicing.sliceIoc 0 1 E := by
      simpa using (show σ.slicing.sliceIoc 0 (0 + 1) E by rwa [← σ.slicing.tStructure_heart 0])
    have hphE : (σ.charge (TriangulatedK0.of E)).weakPhase = 1 / 2 := by
      have hz_ne : σ.charge (TriangulatedK0.of E) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_im] at hE_im; exact lt_irrefl 0 hE_im
      have hz_eq : σ.charge (TriangulatedK0.of E) =
          ((σ.charge (TriangulatedK0.of E)).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hE_re]
      rw [Complex.weakPhase_of_ne_zero hz_ne, hz_eq,
        Complex.bridgelandPhase_ofReal_mul hE_im, Complex.bridgelandPhase_def, Complex.arg_I]
      field_simp
    let T := (σ.slicing.exists_harderNarasimhan E).some
    have hm : 0 < T.length := (σ.slicing.tower_length_pos_iff T).mpr hE_nz
    have htop_T : T.phase ⟨0, hm⟩ = σ.slicing.topPhase E hE_nz :=
      (σ.slicing.topPhase_eq_tower_phase hE_nz T).symm
    have hbot_T : T.phase ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩ = σ.slicing.botPhase E hE_nz :=
      (σ.slicing.botPhase_eq_tower_phase hE_nz T).symm
    have hgt0 : 0 < σ.slicing.botPhase E hE_nz :=
      (σ.slicing.mem_sliceIoi_iff_lt_botPhase 0 E).mp hE_Ioc.1 hE_nz
    have hT_Ioc : ∀ i : Fin T.length, T.phase i ∈ Set.Ioc 0 1 := fun i ↦
      ⟨hgt0.trans_le (hbot_T ▸ T.phase_strictAnti.antitone
          (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))),
       (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans
          (htop_T.le.trans (htop_le.trans (by norm_num)))⟩
    have hgrade_weak : ∀ i : Fin T.length,
        (σ.charge (TriangulatedK0.of (T.grade i))).MemWeakUpperHalfPlane ∧
        (σ.charge (TriangulatedK0.of (T.grade i))).weakPhase = T.phase i := fun i ↦
      ⟨σ.charge_mem_weakUpperHalfPlane_of_slice (hT_Ioc i) (T.grade_mem i) (T.not_isZero_grade i),
       σ.weakPhase_charge_of_slice (hT_Ioc i) (T.grade_mem i) (T.not_isZero_grade i)⟩
    have hsum_le : ∀ (m : ℕ) (z : Fin m → ℂ), (∀ i, (z i).MemWeakUpperHalfPlane) →
        (StrictAnti fun i ↦ (z i).weakPhase) → ∀ (hm' : 0 < m),
          (∑ i, z i).MemWeakUpperHalfPlane ∧ (∑ i, z i).weakPhase ≤ (z ⟨0, hm'⟩).weakPhase ∧
            (1 < m → (∑ i, z i).weakPhase < (z ⟨0, hm'⟩).weakPhase) := by
      intro m; induction m with
      | zero => intro _ _ _ hm'; omega
      | succ n ih =>
        intro z hz hanti hm'; rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ⟨by simpa using hz 0, by simp, fun h1 ↦ by omega⟩
        · obtain ⟨hsum', hle', _⟩ := ih (fun j ↦ z j.succ) (fun j ↦ hz j.succ)
            (fun _ _ hij ↦ hanti (Fin.succ_lt_succ_iff.mpr hij)) hn
          have hlt : (z 0 + ∑ j : Fin n, z j.succ).weakPhase < (z 0).weakPhase := by
            rw [add_comm]; exact (Complex.weakPhase_add_lt_iff hsum' (hz 0)).mpr
              (hle'.trans_lt (hanti (Fin.mk_lt_mk.mpr zero_lt_one)))
          rw [Fin.sum_univ_succ]; exact ⟨(hz 0).add hsum', hlt.le, fun _ ↦ hlt⟩
    have hspec := hsum_le T.length (fun i ↦ σ.charge (TriangulatedK0.of (T.grade i)))
      (fun i ↦ (hgrade_weak i).1)
      (fun i j hij ↦ by dsimp only; rw [(hgrade_weak i).2, (hgrade_weak j).2]; exact
        T.phase_strictAnti hij) hm
    rw [← map_sum, ← BridgelandPreStability.triangulatedK0_of_tower T, hphE,
      (hgrade_weak ⟨0, hm⟩).2, htop_T] at hspec
    have hlen1 : T.length = 1 := by
      by_contra hne1; have hlt := hspec.2.2 (by omega); linarith
    have htop_eq : σ.slicing.topPhase E hE_nz = 1 / 2 := le_antisymm htop_le hspec.2.1
    have hbot_eq : σ.slicing.botPhase E hE_nz = σ.slicing.topPhase E hE_nz := by
      rw [← hbot_T, ← htop_T]
      exact congr_arg T.phase (Fin.ext (by omega))
    exact htop_eq ▸ (σ.slicing.botPhase_eq_topPhase_iff E hE_nz).mp hbot_eq

/-- **Zero-Slope Double-Tilt Semistability Equivalence (Unshifted `∃ φ` Form)**: under the same
hypotheses as `isWeakSemistable_half_iff_isDoubleTiltSemistable_shift`, an object
`E ∈ (σ.slicing.tStructure 0).heart` with `(σ.charge [E]).re = 0` and `0 < (σ.charge [E]).im` is
weak `σ`-semistable of phase `1 / 2` if and only if `E` is `τ`-semistable of some phase `φ : ℝ`
(which is then necessarily `φ = 0`). -/
theorem isWeakSemistable_half_iff_exists_doubleTiltSlice (σ : WeakBridgelandPreStability D)
    (τ : BridgelandPreStability D)
    (hheart : (τ.slicing.tStructure 0).heart = σ.doubleTiltTStructure.heart)
    (hIm : ∀ X : D, (σ.slicing.tStructure 0).heart X →
      (τ.charge (TriangulatedK0.of X)).im = -(σ.charge (TriangulatedK0.of X)).re)
    (hRe : ∀ X : D, (σ.slicing.tStructure 0).heart X →
      (σ.charge (TriangulatedK0.of X)).re = 0 → 0 < (σ.charge (TriangulatedK0.of X)).im →
      0 < (τ.charge (TriangulatedK0.of X)).re)
    {E : D} (hE_heart : (σ.slicing.tStructure 0).heart E)
    (hE_re : (σ.charge (TriangulatedK0.of E)).re = 0)
    (hE_im : 0 < (σ.charge (TriangulatedK0.of E)).im) :
    σ.slicing.slice (1 / 2) E ↔ ∃ φ : ℝ, τ.slicing.slice φ E := by
  rw [σ.isWeakSemistable_half_iff_isDoubleTiltSemistable_shift τ hheart hIm hRe hE_heart hE_re
    hE_im]
  refine ⟨fun h1 ↦ ⟨0, (τ.slicing.slice_shift (1 : ℤ) 0 E).mp (by simpa using h1)⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have hE_nz : ¬ IsZero E := fun hZ ↦ by
    rw [TriangulatedK0.of_eq_zero_of_isZero hZ, map_zero, Complex.zero_im] at hE_im
    exact lt_irrefl 0 hE_im
  set k : ℤ := 1 - ⌈φ⌉
  have hIoc : φ + (k : ℝ) ∈ Set.Ioc 0 1 := by
    dsimp [k]; push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one φ], by linarith [Int.le_ceil φ]⟩
  have hEk_slice : τ.slicing.slice (φ + (k : ℝ)) (E⟦k⟧) :=
    (τ.slicing.slice_shift k φ E).mpr hφ
  have hEk_Ioc : τ.slicing.sliceIoc 0 (0 + 1) (E⟦k⟧) := by
    rw [zero_add]
    exact ⟨τ.slicing.slice_le_sliceIoi hIoc.1 _ hEk_slice,
           τ.slicing.slice_le_sliceIic hIoc.2 _ hEk_slice⟩
  have hEk_dt : σ.doubleTiltTStructure.heart (E⟦k⟧) := by
    rwa [← hheart, τ.slicing.tStructure_heart 0]
  by_cases hk1 : k = 1
  · rw [hk1] at hIoc hEk_slice
    have hEk_nz : ¬ IsZero (E⟦(1 : ℤ)⟧) := fun hZ ↦
      hE_nz (((shiftFunctor D (-1 : ℤ)).map_isZero hZ).of_iso
        ((shiftEquiv D (1 : ℤ)).unitIso.app E))
    have hK0 : τ.charge (TriangulatedK0.of (E⟦(1 : ℤ)⟧)) = -τ.charge (TriangulatedK0.of E) := by
      rw [TriangulatedK0.of_shift, show ((1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_smul,
        map_neg]
    have hph1 : (τ.charge (TriangulatedK0.of (E⟦(1 : ℤ)⟧))).bridgelandPhase = 1 := by
      rw [hK0, Complex.bridgelandPhase_def, div_eq_one_iff_eq Real.pi_ne_zero,
        Complex.arg_eq_pi_iff]
      simp [hIm E hE_heart, hE_re, hRe E hE_heart hE_re hE_im]
    have hph_eq := τ.bridgelandPhase_charge_of_slice hIoc hEk_slice hEk_nz
    rw [hph1] at hph_eq
    exact hph_eq ▸ hEk_slice
  · by_cases hk0 : k = 0
    · rw [hk0] at hEk_dt
      obtain ⟨_, hT⟩ := (σ.mem_heart_inter_doubleTiltHeart_iff E).mp ⟨hE_heart,
        σ.doubleTiltTStructure.heart.prop_of_iso ((shiftFunctorZero D ℤ).app E) hEk_dt⟩
      rw [Slicing.mem_heartTorsion_iff] at hT
      have hbot_gt : 1 / 2 < σ.slicing.botPhase E hE_nz :=
        (σ.slicing.mem_sliceIoi_iff_lt_botPhase (1 / 2) E).mp hT hE_nz
      have h0' : σ.slicing.sliceIoc 0 (0 + 1) E := by rwa [← σ.slicing.tStructure_heart 0]
      let T := (σ.slicing.exists_harderNarasimhan E).some
      have hbot_T := σ.slicing.botPhase_eq_tower_phase hE_nz T
      have htop_T := σ.slicing.topPhase_eq_tower_phase hE_nz T
      have hle1 : σ.slicing.topPhase E hE_nz ≤ 1 := by
        simpa using (σ.slicing.mem_sliceIic_iff_topPhase_le (0 + 1) E).mp h0'.2 hE_nz
      have hT_gt : ∀ i : Fin T.length, 1 / 2 < T.phase i ∧ T.phase i ≤ 1 := fun i ↦
        ⟨hbot_gt.trans_le (hbot_T ▸ T.phase_strictAnti.antitone
            (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))),
         (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans
            (htop_T.symm.le.trans hle1)⟩
      have hre_neg : ∀ i : Fin T.length,
          (σ.charge (TriangulatedK0.of (T.grade i))).re ≤ 0 ∧
            (0 < (σ.charge (TriangulatedK0.of (T.grade i))).im →
              (σ.charge (TriangulatedK0.of (T.grade i))).re < 0) := fun i ↦ by
        have hIoc_i : T.phase i ∈ Set.Ioc 0 1 := ⟨by linarith [(hT_gt i).1], (hT_gt i).2⟩
        have hw := σ.charge_mem_weakUpperHalfPlane_of_slice hIoc_i (T.grade_mem i)
          (T.not_isZero_grade i)
        have hwp := σ.weakPhase_charge_of_slice hIoc_i (T.grade_mem i) (T.not_isZero_grade i)
        rcases Complex.memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hw with
          hz0 | hzH
        · rw [hz0]; simp
        · have hlt : Complex.I.bridgelandPhase <
              (σ.charge (TriangulatedK0.of (T.grade i))).bridgelandPhase := by
            rw [Complex.bridgelandPhase_def, Complex.arg_I,
              (div_eq_iff Real.pi_ne_zero).mpr (by ring : Real.pi / 2 = 1 / 2 * Real.pi),
              ← Complex.weakPhase_of_memSemiClosedUpperHalfPlane hzH, hwp]
            exact (hT_gt i).1
          rw [Complex.bridgelandPhase_lt_iff Complex.memSemiClosedUpperHalfPlane_I hzH,
            Complex.I_re, Complex.I_im, one_mul, mul_zero] at hlt
          exact ⟨hlt.le, fun _ ↦ hlt⟩
      have hsum_re : (σ.charge (TriangulatedK0.of E)).re =
          ∑ i : Fin T.length, (σ.charge (TriangulatedK0.of (T.grade i))).re := by
        rw [BridgelandPreStability.triangulatedK0_of_tower T, map_sum, Complex.re_sum]
      have hsum_im : (σ.charge (TriangulatedK0.of E)).im =
          ∑ i : Fin T.length, (σ.charge (TriangulatedK0.of (T.grade i))).im := by
        rw [BridgelandPreStability.triangulatedK0_of_tower T, map_sum, Complex.im_sum]
      obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ Finset.univ,
          0 < (σ.charge (TriangulatedK0.of (T.grade i))).im := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin T.length, (σ.charge (TriangulatedK0.of (T.grade i))).im ≤ 0 :=
          Finset.sum_nonpos hall
        linarith
      have hlt0 : ∑ i : Fin T.length, (σ.charge (TriangulatedK0.of (T.grade i))).re < 0 := by
        simpa using Finset.sum_lt_sum (fun i _ ↦ (hre_neg i).1)
          ⟨i₀, Finset.mem_univ i₀, (hre_neg i₀).2 hi₀⟩
      linarith
    · exact (hE_nz (σ.isZero_of_mem_heart_of_shift_mem_doubleTiltHeart hk0 hk1 hE_heart
        hEk_dt)).elim

end WeakBridgelandPreStability
end DoubleTiltTStructure

/-! ### Section 4: Concrete Nontrivial Categorical Witness -/

section ConcreteDoubleTiltWitness
attribute [local instance] HasDerivedCategory.standard

/-- Canonical `EssentiallySmall` instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatDoubleTilt :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- Quarter-turn weak Bridgeland pre-stability condition on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`, obtained by rotating `boundedDerivedRatPreStability`
by `-1 / 2` so that `boundedDerivedRatLineObj` (`ℚ[0]`) sits in `(σ.slicing.tStructure 0).heart` at
phase `1 / 2` with pure positive-imaginary charge `I`. -/
noncomputable def boundedDerivedRatQuarterTurnWeakPreStability :
    WeakBridgelandPreStability (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  WeakBridgelandPreStability.ofBridgelandPreStability
    (Complex.UniversalCoverGL2Pos.rotate (-1 / 2) • boundedDerivedRatPreStability)

/-- Unfolding identity for `boundedDerivedRatQuarterTurnWeakPreStability`. -/
theorem boundedDerivedRatQuarterTurnWeakPreStability_def :
    boundedDerivedRatQuarterTurnWeakPreStability =
      WeakBridgelandPreStability.ofBridgelandPreStability
        (Complex.UniversalCoverGL2Pos.rotate (-1 / 2) • boundedDerivedRatPreStability) := rfl

/-- Double-tilted Bridgeland pre-stability condition on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`, obtained by shifting `boundedDerivedRatPreStability`
by `-1`, with heart `boundedDerivedRatQuarterTurnWeakPreStability.doubleTiltTStructure.heart` and
quarter-turn rotated central charge `Z_τ = -i Z_σ`. -/
noncomputable def boundedDerivedRatDoubleTiltPreStability :
    BridgelandPreStability (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  boundedDerivedRatPreStability.shiftScale (-1) 1 zero_lt_one

/-- Unfolding identity for `boundedDerivedRatDoubleTiltPreStability`. -/
theorem boundedDerivedRatDoubleTiltPreStability_def :
    boundedDerivedRatDoubleTiltPreStability =
      boundedDerivedRatPreStability.shiftScale (-1) 1 zero_lt_one := rfl

private lemma exp_neg_half_pi_mul_I :
    Complex.exp (Real.pi * ((-1 / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have h : Real.pi * ((-1 / 2 : ℝ) : ℂ) * Complex.I = (-(Real.pi / 2) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma translate_sliceIoi_iff {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : Slicing C) (δ c : ℝ) (X : C) :
    (P.translate δ).sliceIoi c X ↔ P.sliceIoi (c - δ) X := by
  rw [Slicing.mem_sliceIoi_iff_lt_botPhase, Slicing.mem_sliceIoi_iff_lt_botPhase]
  refine forall_congr' fun hX ↦ ?_
  rw [P.botPhase_translate]; constructor <;> intro <;> linarith

private lemma translate_sliceIic_iff {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : Slicing C) (δ c : ℝ) (X : C) :
    (P.translate δ).sliceIic c X ↔ P.sliceIic (c - δ) X := by
  rw [Slicing.mem_sliceIic_iff_topPhase_le, Slicing.mem_sliceIic_iff_topPhase_le]
  refine forall_congr' fun hX ↦ ?_
  rw [P.topPhase_translate]; constructor <;> intro <;> linarith

/-- Concrete nontrivial categorical witness on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`
verifying `doubleTiltTStructure`, strict separation from `(σ.slicing.tStructure 0)`, and the
zero-slope equivalences `isWeakSemistable_half_iff_isDoubleTiltSemistable_shift` and
`isWeakSemistable_half_iff_exists_doubleTiltSlice` on `boundedDerivedRatLineObj` (`ℚ[0]`), together
with a negative witness showing `ℚ[0]⟦-1⟧` is not in `σ.slicing.slice (1 / 2)`. -/
theorem boundedDerivedRatDoubleTilt_witnesses :
    let σ := boundedDerivedRatQuarterTurnWeakPreStability
    let τ := boundedDerivedRatDoubleTiltPreStability
    let L₀ := boundedDerivedRatLineObj
    ¬ IsZero L₀ ∧
      (σ.slicing.tStructure 0).heart L₀ ∧
      ¬ σ.doubleTiltTStructure.heart L₀ ∧
      σ.doubleTiltTStructure.heart (L₀⟦(1 : ℤ)⟧) ∧
      σ.doubleTiltTStructure ≠ σ.slicing.tStructure 0 ∧
      (τ.slicing.tStructure 0).heart = σ.doubleTiltTStructure.heart ∧
      (σ.charge (TriangulatedK0.of L₀)).re = 0 ∧
      0 < (σ.charge (TriangulatedK0.of L₀)).im ∧
      σ.slicing.slice (1 / 2) L₀ ∧
      τ.slicing.slice 1 (L₀⟦(1 : ℤ)⟧) ∧
      (∃ φ : ℝ, τ.slicing.slice φ L₀) ∧
      ¬ σ.slicing.slice (1 / 2) (L₀⟦(-1 : ℤ)⟧) := by
  let P₀ := boundedDerivedRatPreStability.slicing
  obtain ⟨hL₀_nz, hL₀_s1, _, _⟩ := hasSupportProperty_boundedDerivedRatPreStability
  have hσ_slicing :
      boundedDerivedRatQuarterTurnWeakPreStability.slicing = P₀.translate (-1 / 2) := by
    rw [boundedDerivedRatQuarterTurnWeakPreStability_def,
      WeakBridgelandPreStability.ofBridgelandPreStability_slicing,
      BridgelandPreStability.smul_slicing, Slicing.rotate_smul]
  have hτ_slicing :
      boundedDerivedRatDoubleTiltPreStability.slicing = P₀.translate (-1 : ℤ) := by
    rw [boundedDerivedRatDoubleTiltPreStability_def, BridgelandPreStability.shiftScale_slicing]
  have hL₀_half :
      boundedDerivedRatQuarterTurnWeakPreStability.slicing.slice (1 / 2)
        boundedDerivedRatLineObj := by
    rw [hσ_slicing, Slicing.translate_slice]
    convert hL₀_s1 using 2; norm_num
  have hL₀_heart :
      (boundedDerivedRatQuarterTurnWeakPreStability.slicing.tStructure 0).heart
        boundedDerivedRatLineObj := by
    rw [boundedDerivedRatQuarterTurnWeakPreStability.slicing.tStructure_heart 0,
      Slicing.mem_sliceIoc_iff]
    exact ⟨boundedDerivedRatQuarterTurnWeakPreStability.slicing.slice_le_sliceIoi (by norm_num) _
             hL₀_half,
           boundedDerivedRatQuarterTurnWeakPreStability.slicing.slice_le_sliceIic (by norm_num) _
             hL₀_half⟩
  have hL₀_not_dt :
      ¬ boundedDerivedRatQuarterTurnWeakPreStability.doubleTiltTStructure.heart
          boundedDerivedRatLineObj := by
    rw [boundedDerivedRatQuarterTurnWeakPreStability.doubleTiltTStructure_heart,
      Slicing.mem_sliceIoc_iff]
    rintro ⟨hgt, _⟩
    have hbot :=
      (boundedDerivedRatQuarterTurnWeakPreStability.slicing.mem_sliceIoi_iff_lt_botPhase (1 / 2)
        boundedDerivedRatLineObj).mp hgt hL₀_nz
    linarith [boundedDerivedRatQuarterTurnWeakPreStability.slicing.botPhase_eq_of_slice hL₀_nz
      hL₀_half]
  have hL₀_shift_dt :
      boundedDerivedRatQuarterTurnWeakPreStability.doubleTiltTStructure.heart
        (boundedDerivedRatLineObj⟦(1 : ℤ)⟧) :=
    ((boundedDerivedRatQuarterTurnWeakPreStability.mem_heart_inter_doubleTiltHeart_shift_one_iff
      boundedDerivedRatLineObj).mpr ⟨hL₀_heart,
        boundedDerivedRatQuarterTurnWeakPreStability.slicing.slice_le_sliceIic le_rfl _
          hL₀_half⟩).2
  have h1eq : (0 : ℝ) - ((-1 : ℤ) : ℝ) = 1 / 2 - (-1 / 2 : ℝ) := by push_cast; norm_num
  have h2eq : (0 : ℝ) + 1 - ((-1 : ℤ) : ℝ) = 3 / 2 - (-1 / 2 : ℝ) := by push_cast; norm_num
  have hheart :
      (boundedDerivedRatDoubleTiltPreStability.slicing.tStructure 0).heart =
        boundedDerivedRatQuarterTurnWeakPreStability.doubleTiltTStructure.heart := by
    ext X
    rw [boundedDerivedRatDoubleTiltPreStability.slicing.tStructure_heart 0,
      boundedDerivedRatQuarterTurnWeakPreStability.doubleTiltTStructure_heart,
      Slicing.mem_sliceIoc_iff, Slicing.mem_sliceIoc_iff, hτ_slicing, hσ_slicing,
      translate_sliceIoi_iff, translate_sliceIic_iff, translate_sliceIoi_iff,
      translate_sliceIic_iff, h1eq, h2eq]
  have hcharge_rel : ∀ x,
      boundedDerivedRatDoubleTiltPreStability.charge x =
        -Complex.I * boundedDerivedRatQuarterTurnWeakPreStability.charge x := fun x ↦ by
    rw [boundedDerivedRatDoubleTiltPreStability_def,
      BridgelandPreStability.shiftScale_charge_apply,
      boundedDerivedRatQuarterTurnWeakPreStability_def,
      WeakBridgelandPreStability.ofBridgelandPreStability_charge,
      BridgelandPreStability.smul_charge_apply,
      Complex.UniversalCoverGL2Pos.rotate_linEquiv_apply,
      show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℝ) from rfl, exp_neg_half_pi_mul_I,
      show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]
    calc (1 : ℂ) * -1 * boundedDerivedRatPreStability.charge x
      _ = -1 * boundedDerivedRatPreStability.charge x := by ring
      _ = (-Complex.I * -Complex.I) * boundedDerivedRatPreStability.charge x := by simp
      _ = -Complex.I * (-Complex.I * boundedDerivedRatPreStability.charge x) := by ring
  have hIm : ∀ X : DerivedCategory.Bounded (FGModuleCat.{0} ℚ),
      (boundedDerivedRatQuarterTurnWeakPreStability.slicing.tStructure 0).heart X →
      (boundedDerivedRatDoubleTiltPreStability.charge (TriangulatedK0.of X)).im =
        -(boundedDerivedRatQuarterTurnWeakPreStability.charge (TriangulatedK0.of X)).re :=
    fun X _ ↦ by rw [hcharge_rel]; simp
  have hRe : ∀ X : DerivedCategory.Bounded (FGModuleCat.{0} ℚ),
      (boundedDerivedRatQuarterTurnWeakPreStability.slicing.tStructure 0).heart X →
      (boundedDerivedRatQuarterTurnWeakPreStability.charge (TriangulatedK0.of X)).re = 0 →
      0 < (boundedDerivedRatQuarterTurnWeakPreStability.charge (TriangulatedK0.of X)).im →
      0 < (boundedDerivedRatDoubleTiltPreStability.charge (TriangulatedK0.of X)).re :=
    fun X _ _ him ↦ by rw [hcharge_rel]; simpa using him
  obtain ⟨m, hm, hZ⟩ := boundedDerivedRatPreStability.exists_pos_charge_eq 1 hL₀_s1 hL₀_nz
  rw [show Real.pi * ((1 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I] at hZ
  have hσZ :
      boundedDerivedRatQuarterTurnWeakPreStability.charge
        (TriangulatedK0.of boundedDerivedRatLineObj) = (m : ℂ) * Complex.I := by
    rw [boundedDerivedRatQuarterTurnWeakPreStability_def,
      WeakBridgelandPreStability.ofBridgelandPreStability_charge,
      BridgelandPreStability.smul_charge_apply,
      Complex.UniversalCoverGL2Pos.rotate_linEquiv_apply, exp_neg_half_pi_mul_I, hZ]
    ring
  have hL₀_re :
      (boundedDerivedRatQuarterTurnWeakPreStability.charge
        (TriangulatedK0.of boundedDerivedRatLineObj)).re = 0 := by rw [hσZ]; simp
  have hL₀_im :
      0 < (boundedDerivedRatQuarterTurnWeakPreStability.charge
        (TriangulatedK0.of boundedDerivedRatLineObj)).im := by rw [hσZ]; simpa using hm
  have hτ1 :
      boundedDerivedRatDoubleTiltPreStability.slicing.slice 1
        (boundedDerivedRatLineObj⟦(1 : ℤ)⟧) :=
    (WeakBridgelandPreStability.isWeakSemistable_half_iff_isDoubleTiltSemistable_shift
      boundedDerivedRatQuarterTurnWeakPreStability boundedDerivedRatDoubleTiltPreStability hheart
      hIm hRe hL₀_heart hL₀_re hL₀_im).mp hL₀_half
  have hτex :
      ∃ φ : ℝ, boundedDerivedRatDoubleTiltPreStability.slicing.slice φ
        boundedDerivedRatLineObj :=
    (WeakBridgelandPreStability.isWeakSemistable_half_iff_exists_doubleTiltSlice
      boundedDerivedRatQuarterTurnWeakPreStability boundedDerivedRatDoubleTiltPreStability hheart
      hIm hRe hL₀_heart hL₀_re hL₀_im).mp hL₀_half
  have hnot_shift :
      ¬ boundedDerivedRatQuarterTurnWeakPreStability.slicing.slice (1 / 2)
          (boundedDerivedRatLineObj⟦(-1 : ℤ)⟧) := fun hbad ↦ by
    have hneg_slice :=
      (boundedDerivedRatQuarterTurnWeakPreStability.slicing.slice_shift (-1 : ℤ) (1 / 2)
        boundedDerivedRatLineObj).mpr hL₀_half
    have hnz_neg : ¬ IsZero (boundedDerivedRatLineObj⟦(-1 : ℤ)⟧) := fun hZ' ↦
      hL₀_nz (((shiftFunctor _ (-(-1 : ℤ))).map_isZero hZ').of_iso
        ((shiftEquiv _ (-1 : ℤ)).unitIso.app boundedDerivedRatLineObj))
    have h1 :=
      boundedDerivedRatQuarterTurnWeakPreStability.slicing.topPhase_eq_of_slice hnz_neg hbad
    have h2 :=
      boundedDerivedRatQuarterTurnWeakPreStability.slicing.topPhase_eq_of_slice hnz_neg hneg_slice
    push_cast at h2; linarith
  exact ⟨hL₀_nz, hL₀_heart, hL₀_not_dt, hL₀_shift_dt,
    fun heq ↦ hL₀_not_dt (heq ▸ hL₀_heart), hheart, hL₀_re, hL₀_im, hL₀_half, hτ1, hτex,
    hnot_shift⟩

end ConcreteDoubleTiltWitness
end Triangulated
end CategoryTheory
