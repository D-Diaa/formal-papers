module

public import PaperLib.Geometry.Hyperbolic.KleinCornerAngle

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Lorentz Isometries on the Beltrami–Klein Ball and Stellar Triangle Subdivision

Orthochronous Lorentz-isometry equivalences on `KleinBall E`, preservation of Euclidean
line segments, triangles, and affine independence, and interior-point stellar triangle-subdivision
corner-angle identities over any real inner product space `E` under standard Lean axioms.

## Main declarations

- `BeltramiKlein.lorentzIsometryEquiv`, `BeltramiKlein.lorentzIsometryEquiv_apply`,
  `BeltramiKlein.lorentzIsometryEquiv_symm_apply`,
  `BeltramiKlein.kleinCornerAngle_lorentzIsometryEquiv`.
- `BeltramiKlein.lorentzIsometryEquiv_image_segment`,
  `BeltramiKlein.lorentzIsometryEquiv_image_convexHull_triple`,
  `BeltramiKlein.affineIndependent_lorentzIsometryEquiv`,
  `BeltramiKlein.affineIndependent_subtriangles_of_interior`.
- `BeltramiKlein.kleinCornerAngle_interior_sum_eq_two_pi`,
  `BeltramiKlein.kleinCornerAngle_interior_split`.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Set TauCeti KleinBall
open scoped InnerProductSpace NNReal

namespace BeltramiKlein

section LorentzActionAndSubdivision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthochronous Lorentz linear bijection `(ℝ × E) →L[ℝ] ℝ × E` (with inverse `Li`) induces an
`IsometryEquiv (KleinBall E) (KleinBall E)` via `hyperboloidToKlein` conjugation. -/
@[expose] noncomputable def lorentzIsometryEquiv {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v) :
    KleinBall E ≃ᵢ KleinBall E where
  toFun u :=
    hyperboloidToKlein (HyperboloidSpace.lorentzIsometry hq hL (hyperboloidToKlein.symm u))
  invFun u :=
    hyperboloidToKlein (HyperboloidSpace.lorentzIsometry hqLi hLi (hyperboloidToKlein.symm u))
  left_inv u := by
    apply hyperboloidToKlein.symm.injective; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    simp only [IsometryEquiv.symm_apply_apply, HyperboloidSpace.val_lorentzIsometry, hLiL]
  right_inv u := by
    apply hyperboloidToKlein.symm.injective; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    simp only [IsometryEquiv.symm_apply_apply, HyperboloidSpace.val_lorentzIsometry, hLLi]
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    simp only [hyperboloidToKlein.isometry.dist_eq, HyperboloidSpace.dist_lorentzIsometry,
      hyperboloidToKlein.symm.isometry.dist_eq]

lemma lorentzIsometryEquiv_apply {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v) (u : KleinBall E) :
    lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi u =
      hyperboloidToKlein (HyperboloidSpace.lorentzIsometry hq hL (hyperboloidToKlein.symm u)) := rfl

lemma lorentzIsometryEquiv_symm_apply {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v) (u : KleinBall E) :
    (lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi).symm u =
      hyperboloidToKlein (HyperboloidSpace.lorentzIsometry hqLi hLi (hyperboloidToKlein.symm u)) :=
  rfl

/-- Every `BeltramiKlein.lorentzIsometryEquiv` preserves `kleinCornerAngle`. -/
theorem kleinCornerAngle_lorentzIsometryEquiv {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v) (u v w : KleinBall E) :
    let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
    kleinCornerAngle (g u).toBall.1 (g v).toBall.1 (g w).toBall.1 =
      kleinCornerAngle u.toBall.1 v.toBall.1 w.toBall.1 := by
  intro g
  rw [kleinCornerAngle_eq_hyperboloidAngle, kleinCornerAngle_eq_hyperboloidAngle]
  simp only [g, lorentzIsometryEquiv_apply, IsometryEquiv.symm_apply_apply,
    HyperboloidSpace.toHyperboloid_lorentzIsometry, Hyperboloid.hyperboloidAngle_hyperboloidMap]

private lemma val_lorentzIsometryEquiv_eq {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v) (u : KleinBall E) :
    let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
    (g u).toBall.1 = (L (1, u.toBall.1)).1⁻¹ • (L (1, u.toBall.1)).2 := by
  intro g
  let s : ℝ := (Real.sqrt (1 - ‖u.toBall.1‖ ^ 2))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr u.one_sub_norm_sq_pos)
  have hlhs : ((hyperboloidToKlein.symm u).toHyperboloid : ℝ × E) = s • (1, u.toBall.1) := by
    rw [val_hyperboloidToKlein_symm]; exact Prod.ext (by simp [s]) rfl
  have h1 : (L (1, u.toBall.1)).1 ≠ 0 := by
    have hm : (1, u.toBall.1) ∈ futureCone E := by simpa [mem_futureCone] using u.norm_lt_one
    linarith [mem_futureCone.mp (hL hm), norm_nonneg (L (1, u.toBall.1)).2]
  rw [lorentzIsometryEquiv_apply, val_hyperboloidToKlein, HyperboloidSpace.val_lorentzIsometry,
    hlhs, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
  congr 1; field_simp [hs_pos.ne', h1]

private lemma lorentzIsometryEquiv_combo {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v)
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {p : ι → KleinBall E}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
    let τ : ι → ℝ := fun i ↦ (L (1, (p i).toBall.1)).1
    let D : ℝ := ∑ i ∈ s, w i * τ i
    0 < D ∧ (∀ i ∈ s, 0 ≤ w i * τ i / D) ∧ ∑ i ∈ s, w i * τ i / D = 1 ∧
      ∀ (q : KleinBall E), q.toBall.1 = ∑ i ∈ s, w i • (p i).toBall.1 →
        (g q).toBall.1 = ∑ i ∈ s, (w i * τ i / D) • (g (p i)).toBall.1 := by
  intro g τ D
  have hτ_pos : ∀ i : ι, 0 < τ i := fun i ↦ by
    have hm : (1, (p i).toBall.1) ∈ futureCone E := by
      simpa [mem_futureCone] using (p i).norm_lt_one
    exact (norm_nonneg _).trans_lt (mem_futureCone.mp (hL hm))
  have hD_pos : 0 < D := by
    have hex : ∃ i ∈ s, 0 < w i := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ i ∈ s, w i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnone i hi) (hw_nn i hi)
      linarith
    obtain ⟨i₀, hi₀, hw₀⟩ := hex
    refine Finset.sum_pos' (fun i hi ↦ mul_nonneg (hw_nn i hi) (hτ_pos i).le)
      ⟨i₀, hi₀, mul_pos hw₀ (hτ_pos i₀)⟩
  refine ⟨hD_pos, fun i hi ↦ div_nonneg (mul_nonneg (hw_nn i hi) (hτ_pos i).le) hD_pos.le,
    ?_, fun q hq_eq ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hD_pos.ne']
  · have h1q : ((1 : ℝ), q.toBall.1) = ∑ i ∈ s, w i • ((1 : ℝ), (p i).toBall.1) := by
      rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]; simp [hw_sum, hq_eq]
    have hLq : L (1, q.toBall.1) = ∑ i ∈ s, w i • L (1, (p i).toBall.1) := by
      rw [h1q, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ map_smul L _ _
    have hfst : (L (1, q.toBall.1)).1 = D := by
      rw [hLq, Prod.fst_sum]; simp only [Prod.smul_fst, smul_eq_mul, D, τ]
    have hsnd : (L (1, q.toBall.1)).2 = ∑ i ∈ s, (w i * τ i) • (g (p i)).toBall.1 := by
      rw [hLq, Prod.snd_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Prod.smul_snd, val_lorentzIsometryEquiv_eq, smul_smul]; congr 1
      change w i = w i * (L (1, (p i).toBall.1)).1 * (L (1, (p i).toBall.1)).1⁻¹
      rw [mul_assoc, mul_inv_cancel₀ (hτ_pos i).ne', mul_one]
    rw [val_lorentzIsometryEquiv_eq, hfst, hsnd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; ring

/-- `BeltramiKlein.lorentzIsometryEquiv` maps Euclidean segments `segment ℝ u.toBall.1 v.toBall.1`
bijectively onto `segment ℝ (g u).toBall.1 (g v).toBall.1`. -/
theorem lorentzIsometryEquiv_image_segment {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v) (u v : KleinBall E) :
    let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
    (fun z : E ↦
      @dite _ (z ∈ Metric.ball (0 : E) 1) (Classical.propDecidable _)
        (fun hz ↦ (g (ofBall ⟨z, hz⟩)).toBall.1) (fun _ ↦ 0)) ''
        segment ℝ u.toBall.1 v.toBall.1 =
      segment ℝ (g u).toBall.1 (g v).toBall.1 := by
  classical
  intro g
  have hseg_sub : ∀ {a b : KleinBall E}, segment ℝ a.toBall.1 b.toBall.1 ⊆ Metric.ball (0 : E) 1 :=
    fun {a b} z hz ↦ (convex_ball (0 : E) 1).segment_subset a.toBall.2 b.toBall.2 hz
  have h_fwd : ∀ {L' : (ℝ × E) →L[ℝ] ℝ × E}
      (hq' : ∀ v, minkowskiNormSq (L' v) = minkowskiNormSq v)
      (hL' : MapsTo L' (futureCone E) (futureCone E))
      {Li' : (ℝ × E) →L[ℝ] ℝ × E}
      (hqLi' : ∀ v, minkowskiNormSq (Li' v) = minkowskiNormSq v)
      (hLi' : MapsTo Li' (futureCone E) (futureCone E))
      (hLiL' : ∀ v, Li' (L' v) = v) (hLLi' : ∀ v, L' (Li' v) = v)
      (a b : KleinBall E) {z : E} (hz : z ∈ segment ℝ a.toBall.1 b.toBall.1),
      (lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi'
        (ofBall ⟨z, hseg_sub hz⟩)).toBall.1 ∈
        segment ℝ
          (lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi' a).toBall.1
          (lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi' b).toBall.1 := by
    intro L' hq' hL' Li' hqLi' hLi' hLiL' hLLi' a b z hz
    have hz' := hz; rw [segment_eq_image] at hz' ⊢
    obtain ⟨t, ht, htz⟩ := hz'
    let p : Fin 2 → KleinBall E := ![a, b]; let w : Fin 2 → ℝ := ![1 - t, t]
    have hw_nn : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> [exact sub_nonneg.mpr ht.2; exact ht.1]
    have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [w, Fin.sum_univ_two]
    obtain ⟨_, hμ_nn, hμ_sum, hcomb⟩ := lorentzIsometryEquiv_combo hq' hL' hqLi' hLi' hLiL' hLLi'
      Finset.univ hw_nn hw_sum
    have hq_eq : (ofBall ⟨z, hseg_sub hz⟩).toBall.1 = ∑ i : Fin 2, w i • (p i).toBall.1 := by
      simp [w, p, Fin.sum_univ_two, htz.symm]
    have hgq := hcomb (ofBall ⟨z, hseg_sub hz⟩) hq_eq
    rw [Fin.sum_univ_two] at hgq
    refine ⟨w 1 * (L' (1, (p 1).toBall.1)).1 / ∑ i : Fin 2, w i * (L' (1, (p i).toBall.1)).1,
      ⟨hμ_nn 1 (Finset.mem_univ _), ?_⟩, ?_⟩
    · have h0 := hμ_nn 0 (Finset.mem_univ _); rw [Fin.sum_univ_two] at hμ_sum; linarith
    · rw [Fin.sum_univ_two] at hμ_sum
      have h0eq : w 0 * (L' (1, (p 0).toBall.1)).1 / ∑ i : Fin 2, w i * (L' (1, (p i).toBall.1)).1 =
          1 - w 1 * (L' (1, (p 1).toBall.1)).1 / ∑ i : Fin 2, w i * (L' (1, (p i).toBall.1)).1 := by
        linarith
      rw [hgq, h0eq]; rfl
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    dsimp only; rw [dite_eq_left (hseg_sub hz)]; exact h_fwd hq hL hqLi hLi hLiL hLLi u v hz
  · intro hw
    have hw_ball : w ∈ Metric.ball (0 : E) 1 := hseg_sub hw
    let z := (g.symm (ofBall ⟨w, hw_ball⟩)).toBall.1
    have hz_mem : z ∈ segment ℝ u.toBall.1 v.toBall.1 := by
      have hback := h_fwd hqLi hLi hq hL hLLi hLiL (g u) (g v) hw
      have hsymm_eq : ∀ q : KleinBall E,
          lorentzIsometryEquiv hqLi hLi hq hL hLLi hLiL q = g.symm q := fun _ ↦ rfl
      simpa only [hsymm_eq, g.symm_apply_apply] using hback
    refine ⟨z, hz_mem, ?_⟩
    dsimp only; rw [dite_eq_left (hseg_sub hz_mem)]
    have hsub : ofBall ⟨z, hseg_sub hz_mem⟩ = g.symm (ofBall ⟨w, hw_ball⟩) := ext rfl
    rw [hsub, g.apply_symm_apply]; rfl

/-- `BeltramiKlein.lorentzIsometryEquiv` maps Euclidean triangles `convexHull ℝ {u, v, w}`
bijectively onto `convexHull ℝ {g u, g v, g w}`. -/
theorem lorentzIsometryEquiv_image_convexHull_triple {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v) (u v w : KleinBall E) :
    let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
    (fun z : E ↦
      @dite _ (z ∈ Metric.ball (0 : E) 1) (Classical.propDecidable _)
        (fun hz ↦ (g (ofBall ⟨z, hz⟩)).toBall.1) (fun _ ↦ 0)) ''
        convexHull ℝ ({u.toBall.1, v.toBall.1, w.toBall.1} : Set E) =
      convexHull ℝ ({(g u).toBall.1, (g v).toBall.1, (g w).toBall.1} : Set E) := by
  classical
  intro g
  have hhull_sub : ∀ a b c : KleinBall E,
      convexHull ℝ ({a.toBall.1, b.toBall.1, c.toBall.1} : Set E) ⊆ Metric.ball (0 : E) 1 :=
    fun a b c ↦ convexHull_min
      (by rintro x (rfl | rfl | rfl) <;> exact Subtype.prop _) (convex_ball (0 : E) 1)
  have h_fwd : ∀ {L' : (ℝ × E) →L[ℝ] ℝ × E}
      (hq' : ∀ v, minkowskiNormSq (L' v) = minkowskiNormSq v)
      (hL' : MapsTo L' (futureCone E) (futureCone E))
      {Li' : (ℝ × E) →L[ℝ] ℝ × E}
      (hqLi' : ∀ v, minkowskiNormSq (Li' v) = minkowskiNormSq v)
      (hLi' : MapsTo Li' (futureCone E) (futureCone E))
      (hLiL' : ∀ v, Li' (L' v) = v) (hLLi' : ∀ v, L' (Li' v) = v)
      (a b c : KleinBall E) {z : E}
      (hz : z ∈ convexHull ℝ ({a.toBall.1, b.toBall.1, c.toBall.1} : Set E)),
      (lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi'
        (ofBall ⟨z, hhull_sub a b c hz⟩)).toBall.1 ∈
        convexHull ℝ
          ({(lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi' a).toBall.1,
            (lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi' b).toBall.1,
            (lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi' c).toBall.1} : Set E) := by
    intro L' hq' hL' Li' hqLi' hLi' hLiL' hLLi' a b c z hz
    let pts : Fin 3 → KleinBall E := ![a, b, c]
    have hrange : ({a.toBall.1, b.toBall.1, c.toBall.1} : Set E) =
        range (fun i : Fin 3 ↦ (pts i).toBall.1) := by
      ext x; simp only [pts, mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_succ,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
        IsEmpty.exists_iff, or_false]; tauto
    have hz' := hz
    rw [hrange, convexHull_range_eq_exists_affineCombination] at hz'
    obtain ⟨s', w', hw'_nn, hw'_sum, hzw⟩ := hz'
    obtain ⟨_, hμ_nn, hμ_sum, hcomb⟩ := lorentzIsometryEquiv_combo hq' hL' hqLi' hLi' hLiL' hLLi'
      s' hw'_nn hw'_sum
    have hq_eq : (ofBall ⟨z, hhull_sub a b c hz⟩).toBall.1 =
        ∑ i ∈ s', w' i • (pts i).toBall.1 := by
      change z = _
      rw [← hzw, s'.affineCombination_eq_linear_combination _ _ hw'_sum]
    have hgq := hcomb (ofBall ⟨z, hhull_sub a b c hz⟩) hq_eq
    let g' := lorentzIsometryEquiv hq' hL' hqLi' hLi' hLiL' hLLi'
    have hrange' : ({(g' a).toBall.1, (g' b).toBall.1, (g' c).toBall.1} : Set E) =
        range (fun i : Fin 3 ↦ (g' (pts i)).toBall.1) := by
      ext x; simp only [pts, mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_succ,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
        IsEmpty.exists_iff, or_false]; tauto
    rw [hrange', convexHull_range_eq_exists_affineCombination]
    let μ : Fin 3 → ℝ := fun i ↦
      w' i * (L' (1, (pts i).toBall.1)).1 / ∑ j ∈ s', w' j * (L' (1, (pts j).toBall.1)).1
    refine ⟨s', μ, fun i hi ↦ hμ_nn i hi, hμ_sum, ?_⟩
    rw [s'.affineCombination_eq_linear_combination _ _ hμ_sum]; exact hgq.symm
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩
    dsimp only; rw [dite_eq_left (hhull_sub u v w hz)]
    exact h_fwd hq hL hqLi hLi hLiL hLLi u v w hz
  · intro hy
    have hy_ball : y ∈ Metric.ball (0 : E) 1 := hhull_sub (g u) (g v) (g w) hy
    let z := (g.symm (ofBall ⟨y, hy_ball⟩)).toBall.1
    have hz_mem : z ∈ convexHull ℝ ({u.toBall.1, v.toBall.1, w.toBall.1} : Set E) := by
      have hback := h_fwd hqLi hLi hq hL hLLi hLiL (g u) (g v) (g w) hy
      have hsymm_eq : ∀ q : KleinBall E,
          lorentzIsometryEquiv hqLi hLi hq hL hLLi hLiL q = g.symm q := fun _ ↦ rfl
      simpa only [hsymm_eq, g.symm_apply_apply] using hback
    refine ⟨z, hz_mem, ?_⟩
    dsimp only; rw [dite_eq_left (hhull_sub u v w hz_mem)]
    have hsub : ofBall ⟨z, hhull_sub u v w hz_mem⟩ = g.symm (ofBall ⟨y, hy_ball⟩) := ext rfl
    rw [hsub, g.apply_symm_apply]; rfl

private noncomputable def boostToOriginCLM (t₀ : ℝ) (x₀ : E) : (ℝ × E) →L[ℝ] ℝ × E :=
  let fstCLM : (ℝ × E) →L[ℝ] ℝ :=
    t₀ • ContinuousLinearMap.fst ℝ ℝ E -
      (innerSL ℝ x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)
  let coeffCLM : (ℝ × E) →L[ℝ] ℝ :=
    (t₀ + 1)⁻¹ • ((innerSL ℝ x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)) -
      ContinuousLinearMap.fst ℝ ℝ E
  fstCLM.prod (ContinuousLinearMap.snd ℝ ℝ E + coeffCLM.smulRight x₀)

private lemma boostToOriginCLM_apply (t₀ : ℝ) (x₀ : E) (v : ℝ × E) :
    boostToOriginCLM t₀ x₀ v =
      (t₀ * v.1 - ⟪x₀, v.2⟫_ℝ, v.2 + ((t₀ + 1)⁻¹ * ⟪x₀, v.2⟫_ℝ - v.1) • x₀) := by
  simp [boostToOriginCLM]

private lemma boostToOriginCLM_minkowskiNormSq {t₀ : ℝ} {x₀ : E}
    (ht₀ : 0 < t₀) (hsq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2) (v : ℝ × E) :
    minkowskiNormSq (boostToOriginCLM t₀ x₀ v) = minkowskiNormSq v := by
  rw [boostToOriginCLM_apply, minkowskiNormSq_def, minkowskiNormSq_def]
  set α := ⟪x₀, v.2⟫_ℝ; set c := (t₀ + 1)⁻¹ * α - v.1
  have ht1 : t₀ + 1 ≠ 0 := by linarith
  have hnorm : ‖v.2 + c • x₀‖ ^ 2 = ‖v.2‖ ^ 2 + 2 * c * α + c ^ 2 * ‖x₀‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm x₀ v.2, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [α]; ring
  rw [hnorm, show ‖x₀‖ ^ 2 = t₀ ^ 2 - 1 by linarith]; simp only [c]; field_simp [ht1]; ring

private lemma boostToOriginCLM_futureCone {t₀ : ℝ} {x₀ : E}
    (ht₀ : 0 < t₀) (hsq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2) :
    MapsTo (boostToOriginCLM t₀ x₀) (futureCone E) (futureCone E) := by
  intro v hv
  have hmink : 0 < minkowskiNormSq (boostToOriginCLM t₀ x₀ v) := by
    rw [boostToOriginCLM_minkowskiNormSq ht₀ hsq v]; exact minkowskiNormSq_pos hv
  rw [mem_futureCone] at hv ⊢
  have hx0_lt : ‖x₀‖ < t₀ := (sq_lt_sq₀ (norm_nonneg x₀) ht₀.le).mp (by linarith)
  have hfst_pos : 0 < (boostToOriginCLM t₀ x₀ v).1 := by
    rw [boostToOriginCLM_apply]
    have hcs := abs_real_inner_le_norm x₀ v.2
    have hprod := mul_lt_mul'' hx0_lt hv (norm_nonneg x₀) (norm_nonneg v.2)
    linarith [le_abs_self ⟪x₀, v.2⟫_ℝ]
  rw [minkowskiNormSq_def, sub_pos] at hmink
  exact (sq_lt_sq₀ (norm_nonneg _) hfst_pos.le).mp hmink

private lemma boostToOriginCLM_comp_neg {t₀ : ℝ} {x₀ : E}
    (ht₀ : 0 < t₀) (hsq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2) (v : ℝ × E) :
    boostToOriginCLM t₀ (-x₀) (boostToOriginCLM t₀ x₀ v) = v := by
  rw [boostToOriginCLM_apply, boostToOriginCLM_apply]
  have ht1 : t₀ + 1 ≠ 0 := by linarith
  have hx0_sq : ‖x₀‖ ^ 2 = t₀ ^ 2 - 1 := by linarith
  have hinner_eval : ⟪-x₀, v.2 + ((t₀ + 1)⁻¹ * ⟪x₀, v.2⟫_ℝ - v.1) • x₀⟫_ℝ =
      -t₀ * ⟪x₀, v.2⟫_ℝ + (t₀ ^ 2 - 1) * v.1 := by
    rw [inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx0_sq]
    field_simp [ht1]; ring
  apply Prod.ext
  · simp only [hinner_eval]; ring
  · simp only [hinner_eval, smul_neg, ← sub_eq_add_neg]; rw [add_sub_assoc, ← sub_smul]
    have hzero : ((t₀ + 1)⁻¹ * ⟪x₀, v.2⟫_ℝ - v.1) -
        ((t₀ + 1)⁻¹ * (-t₀ * ⟪x₀, v.2⟫_ℝ + (t₀ ^ 2 - 1) * v.1) -
          (t₀ * v.1 - ⟪x₀, v.2⟫_ℝ)) = 0 := by field_simp [ht1]; ring
    rw [hzero, zero_smul, add_zero]

private lemma exists_boost_to_origin (p : KleinBall E) :
    ∃ (L : (ℝ × E) →L[ℝ] ℝ × E) (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
      (hL : MapsTo L (futureCone E) (futureCone E)) (Li : (ℝ × E) →L[ℝ] ℝ × E)
      (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
      (hLi : MapsTo Li (futureCone E) (futureCone E))
      (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v),
      lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi p = origin := by
  let pH := hyperboloidToKlein.symm p
  let t₀ := (pH.toHyperboloid : ℝ × E).1; let x₀ := (pH.toHyperboloid : ℝ × E).2
  have ht₀ := pH.time_pos; have hsq := pH.time_sq
  have hsq_neg : t₀ ^ 2 = 1 + ‖-x₀‖ ^ 2 := by simpa only [norm_neg] using hsq
  refine ⟨boostToOriginCLM t₀ x₀, boostToOriginCLM_minkowskiNormSq ht₀ hsq,
    boostToOriginCLM_futureCone ht₀ hsq, boostToOriginCLM t₀ (-x₀),
    boostToOriginCLM_minkowskiNormSq ht₀ hsq_neg, boostToOriginCLM_futureCone ht₀ hsq_neg,
    boostToOriginCLM_comp_neg ht₀ hsq,
    fun v ↦ by simpa only [neg_neg] using boostToOriginCLM_comp_neg ht₀ hsq_neg v, ?_⟩
  apply hyperboloidToKlein.symm.injective; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [lorentzIsometryEquiv_apply, IsometryEquiv.symm_apply_apply,
    HyperboloidSpace.val_lorentzIsometry, boostToOriginCLM_apply,
    show (hyperboloidToKlein.symm (origin : KleinBall E)).toHyperboloid =
      (HyperboloidSpace.origin : HyperboloidSpace E).toHyperboloid by
      rw [← hyperboloidToKlein_origin, IsometryEquiv.symm_apply_apply],
    HyperboloidSpace.val_origin]
  have ht1 : t₀ + 1 ≠ 0 := by linarith
  have hx0_sq : ‖x₀‖ ^ 2 = t₀ ^ 2 - 1 := by linarith
  rw [real_inner_self_eq_norm_sq]
  apply Prod.ext
  · dsimp only; linarith
  · dsimp only
    have h1 : (t₀ + 1)⁻¹ * ‖x₀‖ ^ 2 - t₀ = -1 := by rw [hx0_sq]; field_simp [ht1]; ring
    rw [h1, neg_one_smul, add_neg_cancel]

private lemma lorentzIsometryEquiv_interior_combo {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v)
    {u v w p : KleinBall E} {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hp : p.toBall.1 = c₀ • u.toBall.1 + c₁ • v.toBall.1 + c₂ • w.toBall.1) :
    let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
    ∃ d₀ d₁ d₂ : ℝ, 0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧ d₀ + d₁ + d₂ = 1 ∧
      (g p).toBall.1 = d₀ • (g u).toBall.1 + d₁ • (g v).toBall.1 + d₂ • (g w).toBall.1 := by
  intro g
  let pts : Fin 3 → KleinBall E := ![u, v, w]; let c : Fin 3 → ℝ := ![c₀, c₁, c₂]
  have hc_nn : ∀ i ∈ Finset.univ, 0 ≤ c i := fun i _ ↦ by
    fin_cases i <;> [exact hc₀.le; exact hc₁.le; exact hc₂.le]
  have hc_sum : ∑ i : Fin 3, c i = 1 := by simp [c, Fin.sum_univ_three, hsum]
  obtain ⟨hD_pos, _, hμ_sum, hcomb⟩ := lorentzIsometryEquiv_combo hq hL hqLi hLi hLiL hLLi
    Finset.univ hc_nn hc_sum
  have hp_eq : p.toBall.1 = ∑ i : Fin 3, c i • (pts i).toBall.1 := by
    simp [c, pts, Fin.sum_univ_three, hp, add_assoc]
  have hgp := hcomb p hp_eq
  let τ : Fin 3 → ℝ := fun i ↦ (L (1, (pts i).toBall.1)).1
  let D : ℝ := ∑ i : Fin 3, c i * τ i
  have hτ_pos : ∀ i : Fin 3, 0 < τ i := fun i ↦ by
    have hm : (1, (pts i).toBall.1) ∈ futureCone E := by
      simpa [mem_futureCone] using (pts i).norm_lt_one
    exact (norm_nonneg _).trans_lt (mem_futureCone.mp (hL hm))
  refine ⟨c 0 * τ 0 / D, c 1 * τ 1 / D, c 2 * τ 2 / D,
    div_pos (mul_pos hc₀ (hτ_pos 0)) hD_pos, div_pos (mul_pos hc₁ (hτ_pos 1)) hD_pos,
    div_pos (mul_pos hc₂ (hτ_pos 2)) hD_pos, ?_, ?_⟩
  · simpa [Fin.sum_univ_three, D, τ, add_assoc] using hμ_sum
  · simpa [Fin.sum_univ_three, pts, D, τ, add_assoc] using hgp

/-- Orthochronous Lorentz isometries preserve affine independence of triples in `KleinBall E`. -/
theorem affineIndependent_lorentzIsometryEquiv {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E))
    {Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLi : MapsTo Li (futureCone E) (futureCone E))
    (hLiL : ∀ v, Li (L v) = v) (hLLi : ∀ v, L (Li v) = v)
    {u v w : KleinBall E}
    (haff : AffineIndependent ℝ ![u.toBall.1, v.toBall.1, w.toBall.1]) :
    let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
    AffineIndependent ℝ ![(g u).toBall.1, (g v).toBall.1, (g w).toBall.1] := by
  intro g
  let pts : Fin 3 → KleinBall E := ![u, v, w]
  let τ : Fin 3 → ℝ := fun i ↦ (L (1, (pts i).toBall.1)).1
  have hτ_pos : ∀ i : Fin 3, 0 < τ i := fun i ↦ by
    have hm : (1, (pts i).toBall.1) ∈ futureCone E := by
      simpa [mem_futureCone] using (pts i).norm_lt_one
    exact (norm_nonneg _).trans_lt (mem_futureCone.mp (hL hm))
  have hL_inj : Function.Injective L := fun a b hab ↦ by
    have h := congrArg Li hab; rwa [hLiL, hLiL] at h
  have hlin_orig : LinearIndependent ℝ (fun i : Fin 3 ↦ ((1 : ℝ), (pts i).toBall.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : ∑ j : Fin 3, c j = 0 := by
      have h := congrArg Prod.fst hc; simpa [Prod.fst_sum] using h
    have h2 : ∑ j : Fin 3, c j • (pts j).toBall.1 = 0 := by
      have h := congrArg Prod.snd hc; simpa [Prod.snd_sum] using h
    have h2' : Finset.univ.weightedVSub (fun j : Fin 3 ↦ (pts j).toBall.1) c = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ h1]; exact h2
    have heq_pts :
        (fun j : Fin 3 ↦ (pts j).toBall.1) = ![u.toBall.1, v.toBall.1, w.toBall.1] := by
      ext j; fin_cases j <;> rfl
    rw [heq_pts] at h2'
    exact (_root_.affineIndependent_iff_of_fintype ℝ _).mp haff c h1 h2' i
  have hlin_img : LinearIndependent ℝ (fun i : Fin 3 ↦ L (1, (pts i).toBall.1)) :=
    hlin_orig.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hL_inj)
  have hlin_scaled : LinearIndependent ℝ (fun i : Fin 3 ↦ ((1 : ℝ), (g (pts i)).toBall.1)) := by
    have heq : (fun i : Fin 3 ↦ ((1 : ℝ), (g (pts i)).toBall.1)) =
        fun i : Fin 3 ↦ (τ i)⁻¹ • L (1, (pts i).toBall.1) := by
      funext i; ext
      · simp [τ, (hτ_pos i).ne']
      · exact val_lorentzIsometryEquiv_eq hq hL hqLi hLi hLiL hLLi (pts i)
    rw [heq]
    exact hlin_img.units_smul (fun i ↦ Units.mk0 (τ i)⁻¹ (inv_ne_zero (hτ_pos i).ne'))
  rw [_root_.affineIndependent_iff_of_fintype ℝ]
  intro c hc hsum i
  have hlin_c : ∑ j : Fin 3, c j • ((1 : ℝ), (g (pts j)).toBall.1) = 0 := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    refine ⟨by simp [hc], ?_⟩
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hc] at hsum
    have heq_g : ![(g u).toBall.1, (g v).toBall.1, (g w).toBall.1] =
        fun j : Fin 3 ↦ (g (pts j)).toBall.1 := by ext j; fin_cases j <;> rfl
    rw [heq_g] at hsum; simpa using hsum
  exact Fintype.linearIndependent_iff.mp hlin_scaled c hlin_c i

/-- If `u, v, w : KleinBall E` are affinely independent and `p.toBall.1` is a strict convex
combination `c₀ • u + c₁ • v + c₂ • w` (`c₀, c₁, c₂ > 0`, `c₀ + c₁ + c₂ = 1`), then the three
sub-triangles `![p, u, v]`, `![p, v, w]`, and `![p, w, u]` are each affinely independent. -/
theorem affineIndependent_subtriangles_of_interior {u v w p : KleinBall E}
    (haff : AffineIndependent ℝ ![u.toBall.1, v.toBall.1, w.toBall.1])
    {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hp : p.toBall.1 = c₀ • u.toBall.1 + c₁ • v.toBall.1 + c₂ • w.toBall.1) :
    AffineIndependent ℝ ![p.toBall.1, u.toBall.1, v.toBall.1] ∧
      AffineIndependent ℝ ![p.toBall.1, v.toBall.1, w.toBall.1] ∧
      AffineIndependent ℝ ![p.toBall.1, w.toBall.1, u.toBall.1] := by
  have helper : ∀ {x₀ x₁ x₂ : E} {a₀ a₁ a₂ : ℝ},
      AffineIndependent ℝ ![x₀, x₁, x₂] → a₂ ≠ 0 → a₀ + a₁ + a₂ = 1 →
      AffineIndependent ℝ ![a₀ • x₀ + a₁ • x₁ + a₂ • x₂, x₀, x₁] := by
    intro x₀ x₁ x₂ a₀ a₁ a₂ h ind_a2 h_sum
    rw [_root_.affineIndependent_iff_of_fintype ℝ]
    intro μ hμ_sum hμ_w i
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hμ_sum, Fin.sum_univ_three] at hμ_w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hμ_w
    let ν : Fin 3 → ℝ := ![μ 0 * a₀ + μ 1, μ 0 * a₁ + μ 2, μ 0 * a₂]
    have hν_sum : ∑ j : Fin 3, ν j = 0 := by
      simp only [ν, Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hμ_sum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hμ_sum + μ 0 * h_sum
    have hν_w : Finset.univ.weightedVSub ![x₀, x₁, x₂] ν = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hν_sum, Fin.sum_univ_three]
      simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_smul, mul_smul]
      rw [← hμ_w]; module
    have hν0 := (_root_.affineIndependent_iff_of_fintype ℝ _).mp h ν hν_sum hν_w
    have hμ0 : μ 0 = 0 := by
      have := hν0 2; simp only [ν, Matrix.cons_val] at this
      exact (mul_eq_zero.mp this).resolve_right ind_a2
    fin_cases i
    · exact hμ0
    · have := hν0 0
      simp only [ν, Matrix.cons_val_zero, hμ0, zero_mul, zero_add] at this; exact this
    · have := hν0 1
      simp only [ν, Matrix.cons_val_one, hμ0, zero_mul, zero_add] at this; exact this
  have h1 : AffineIndependent ℝ ![p.toBall.1, u.toBall.1, v.toBall.1] := by
    rw [hp]; exact helper haff hc₂.ne' hsum
  have h2 : AffineIndependent ℝ ![p.toBall.1, v.toBall.1, w.toBall.1] := by
    have hrot1 : AffineIndependent ℝ ![v.toBall.1, w.toBall.1, u.toBall.1] := by
      let σ : Fin 3 ≃ Fin 3 :=
        { toFun := ![1, 2, 0]
          invFun := ![2, 0, 1]
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      have hcomp : ![v.toBall.1, w.toBall.1, u.toBall.1] =
          ![u.toBall.1, v.toBall.1, w.toBall.1] ∘ σ := by ext i; fin_cases i <;> rfl
      rw [hcomp]; exact (affineIndependent_equiv σ).mpr haff
    have hp' : p.toBall.1 = c₁ • v.toBall.1 + c₂ • w.toBall.1 + c₀ • u.toBall.1 := by
      rw [hp]; abel
    rw [hp']; exact helper hrot1 hc₀.ne' (by linarith)
  have h3 : AffineIndependent ℝ ![p.toBall.1, w.toBall.1, u.toBall.1] := by
    have hrot2 : AffineIndependent ℝ ![w.toBall.1, u.toBall.1, v.toBall.1] := by
      let σ : Fin 3 ≃ Fin 3 :=
        { toFun := ![2, 0, 1]
          invFun := ![1, 2, 0]
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      have hcomp : ![w.toBall.1, u.toBall.1, v.toBall.1] =
          ![u.toBall.1, v.toBall.1, w.toBall.1] ∘ σ := by ext i; fin_cases i <;> rfl
      rw [hcomp]; exact (affineIndependent_equiv σ).mpr haff
    have hp' : p.toBall.1 = c₂ • w.toBall.1 + c₀ • u.toBall.1 + c₁ • v.toBall.1 := by
      rw [hp]; abel
    rw [hp']; exact helper hrot2 hc₁.ne' (by linarith)
  exact ⟨h1, h2, h3⟩

private lemma euclidean_interior_origin_angle_sum {a b c : E}
    {d₀ d₁ d₂ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hzero : d₀ • a + d₁ • b + d₂ • c = 0) (hc : c ≠ 0) :
    InnerProductGeometry.angle a b + InnerProductGeometry.angle b c +
      InnerProductGeometry.angle c a = 2 * Real.pi := by
  let x : E := -(d₀ / d₂) • a - (d₁ / d₂) • b
  have hcx : c = x := by
    have heq := congrArg (d₂⁻¹ • ·) hzero
    rw [smul_zero, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      inv_mul_cancel₀ hd₂.ne', one_smul] at heq
    have hc' : c = -(d₂⁻¹ * d₀) • a - (d₂⁻¹ * d₁) • b := by
      rw [neg_smul, sub_eq_add_neg, ← neg_add]
      apply eq_neg_of_add_eq_zero_left
      calc c + ((d₂⁻¹ * d₀) • a + (d₂⁻¹ * d₁) • b)
          = (d₂⁻¹ * d₀) • a + (d₂⁻¹ * d₁) • b + c := by abel
        _ = 0 := heq
    rw [hc']; simp only [x, div_eq_inv_mul]
  let m : E := (d₀ / (d₀ + d₁)) • a + (d₁ / (d₀ + d₁)) • b
  have hcm : c = (-((d₀ + d₁) / d₂)) • m := by
    rw [hcx]; simp only [m, x, smul_add, smul_smul]
    have hd01 : d₀ + d₁ ≠ 0 := by linarith
    have hc1 : (-((d₀ + d₁) / d₂)) * (d₀ / (d₀ + d₁)) = -(d₀ / d₂) := by
      field_simp [hd₂.ne', hd01]
    have hc2 : (-((d₀ + d₁) / d₂)) * (d₁ / (d₀ + d₁)) = -(d₁ / d₂) := by
      field_simp [hd₂.ne', hd01]
    rw [hc1, hc2]; module
  have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, smul_zero] at hcm; exact hc hcm
  have hneg_coef : -((d₀ + d₁) / d₂) < 0 := by
    have : 0 < (d₀ + d₁) / d₂ := div_pos (by linarith) hd₂
    linarith
  have hangle_cm : InnerProductGeometry.angle a c =
      Real.pi - InnerProductGeometry.angle a m := by
    rw [hcm, InnerProductGeometry.angle_smul_right_of_neg a m hneg_coef,
      InnerProductGeometry.angle_neg_right]
  have hangle_bm : InnerProductGeometry.angle b c =
      Real.pi - InnerProductGeometry.angle b m := by
    rw [hcm, InnerProductGeometry.angle_smul_right_of_neg b m hneg_coef,
      InnerProductGeometry.angle_neg_right]
  have hm_span : m ∈ Submodule.span ℝ≥0 ({a, b} : Set E) := by
    rw [Submodule.mem_span_pair]
    refine ⟨⟨d₀ / (d₀ + d₁), div_nonneg hd₀.le (by linarith)⟩,
      ⟨d₁ / (d₀ + d₁), div_nonneg hd₁.le (by linarith)⟩, rfl⟩
  have hsplit := InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hm_ne hm_span
  rw [InnerProductGeometry.angle_comm c a, hangle_cm, hangle_bm]
  linarith [InnerProductGeometry.angle_comm b m]

/-- **Interior-point triangle-subdivision angle sum**: if `u, v, w : KleinBall E` are affinely
independent and `p.toBall.1 = c₀ • u.toBall.1 + c₁ • v.toBall.1 + c₂ • w.toBall.1` with
`0 < c₀`, `0 < c₁`, `0 < c₂`, `c₀ + c₁ + c₂ = 1`, then the three corner angles around `p` sum to
`2 * π`: `kleinCornerAngle p u v + kleinCornerAngle p v w + kleinCornerAngle p w u = 2 * π`. -/
theorem kleinCornerAngle_interior_sum_eq_two_pi {u v w p : KleinBall E}
    (haff : AffineIndependent ℝ ![u.toBall.1, v.toBall.1, w.toBall.1])
    {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hp : p.toBall.1 = c₀ • u.toBall.1 + c₁ • v.toBall.1 + c₂ • w.toBall.1) :
    kleinCornerAngle p.toBall.1 u.toBall.1 v.toBall.1 +
        kleinCornerAngle p.toBall.1 v.toBall.1 w.toBall.1 +
        kleinCornerAngle p.toBall.1 w.toBall.1 u.toBall.1 =
      2 * Real.pi := by
  obtain ⟨L, hq, hL, Li, hqLi, hLi, hLiL, hLLi, hgp⟩ := exists_boost_to_origin p
  let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
  change g p = origin at hgp
  obtain ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂, _, hgp_comb⟩ :=
    lorentzIsometryEquiv_interior_combo hq hL hqLi hLi hLiL hLLi hc₀ hc₁ hc₂ hsum hp
  have haff_g : AffineIndependent ℝ ![(g u).toBall.1, (g v).toBall.1, (g w).toBall.1] :=
    affineIndependent_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi haff
  have hgp0 : (g p).toBall.1 = 0 := by rw [hgp, val_origin]
  rw [hgp0] at hgp_comb
  have hne_w : (g w).toBall.1 ≠ 0 := fun h0 ↦ by
    have hsum0 : ∑ j : Fin 3, ![d₀, d₁, d₂ - 1] j = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have hw0 : Finset.univ.weightedVSub ![(g u).toBall.1, (g v).toBall.1, (g w).toBall.1]
        ![d₀, d₁, d₂ - 1] = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum0, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, smul_zero,
        add_zero]
      have h := hgp_comb.symm; rwa [h0, smul_zero, add_zero] at h
    have hd0_zero := (_root_.affineIndependent_iff_of_fintype ℝ _).mp haff_g
      ![d₀, d₁, d₂ - 1] hsum0 hw0 0
    simp only [Matrix.cons_val_zero] at hd0_zero
    linarith
  rw [← kleinCornerAngle_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi p u v,
    ← kleinCornerAngle_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi p v w,
    ← kleinCornerAngle_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi p w u]
  change kleinCornerAngle (g p).toBall.1 (g u).toBall.1 (g v).toBall.1 +
      kleinCornerAngle (g p).toBall.1 (g v).toBall.1 (g w).toBall.1 +
      kleinCornerAngle (g p).toBall.1 (g w).toBall.1 (g u).toBall.1 = 2 * Real.pi
  rw [hgp0, kleinCornerAngle_zero_left, kleinCornerAngle_zero_left, kleinCornerAngle_zero_left]
  exact euclidean_interior_origin_angle_sum hd₀ hd₁ hd₂ hgp_comb.symm hne_w

/-- **Interior-point vertex angle splitting**: if `u, v, w : KleinBall E` are affinely independent
and `p.toBall.1 = c₀ • u.toBall.1 + c₁ • v.toBall.1 + c₂ • w.toBall.1` with `0 < c₀`, `0 < c₁`,
`0 < c₂`, `c₀ + c₁ + c₂ = 1`, then
`kleinCornerAngle u v p + kleinCornerAngle u p w = kleinCornerAngle u v w`. -/
theorem kleinCornerAngle_interior_split {u v w p : KleinBall E}
    (haff : AffineIndependent ℝ ![u.toBall.1, v.toBall.1, w.toBall.1])
    {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hp : p.toBall.1 = c₀ • u.toBall.1 + c₁ • v.toBall.1 + c₂ • w.toBall.1) :
    kleinCornerAngle u.toBall.1 v.toBall.1 p.toBall.1 +
        kleinCornerAngle u.toBall.1 p.toBall.1 w.toBall.1 =
      kleinCornerAngle u.toBall.1 v.toBall.1 w.toBall.1 := by
  obtain ⟨L, hq, hL, Li, hqLi, hLi, hLiL, hLLi, hgu⟩ := exists_boost_to_origin u
  let g := lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi
  change g u = origin at hgu
  obtain ⟨_, d₁, d₂, _, hd₁, hd₂, _, hgp_comb⟩ :=
    lorentzIsometryEquiv_interior_combo hq hL hqLi hLi hLiL hLLi hc₀ hc₁ hc₂ hsum hp
  have hgu0 : (g u).toBall.1 = 0 := by rw [hgu, val_origin]
  rw [hgu0, smul_zero, zero_add] at hgp_comb
  have hgp_ne : (g p).toBall.1 ≠ 0 := by
    have haff_g := affineIndependent_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi haff
    intro hp0
    rw [hp0] at hgp_comb
    have hsum0 : ∑ j : Fin 3, ![-d₁ - d₂, d₁, d₂] j = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hw0 : Finset.univ.weightedVSub ![(g u).toBall.1, (g v).toBall.1, (g w).toBall.1]
        ![-d₁ - d₂, d₁, d₂] = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum0, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hgu0, smul_zero,
        zero_add]
      exact hgp_comb.symm
    have hd1_zero := (_root_.affineIndependent_iff_of_fintype ℝ _).mp haff_g
      ![-d₁ - d₂, d₁, d₂] hsum0 hw0 1
    change d₁ = 0 at hd1_zero
    linarith
  have hspan : (g p).toBall.1 ∈ Submodule.span ℝ≥0 ({(g v).toBall.1, (g w).toBall.1} : Set E) := by
    rw [hgp_comb, Submodule.mem_span_pair]
    exact ⟨⟨d₁, hd₁.le⟩, ⟨d₂, hd₂.le⟩, rfl⟩
  rw [← kleinCornerAngle_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi u v p,
    ← kleinCornerAngle_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi u p w,
    ← kleinCornerAngle_lorentzIsometryEquiv hq hL hqLi hLi hLiL hLLi u v w]
  change kleinCornerAngle (g u).toBall.1 (g v).toBall.1 (g p).toBall.1 +
      kleinCornerAngle (g u).toBall.1 (g p).toBall.1 (g w).toBall.1 =
    kleinCornerAngle (g u).toBall.1 (g v).toBall.1 (g w).toBall.1
  rw [hgu0, kleinCornerAngle_zero_left, kleinCornerAngle_zero_left, kleinCornerAngle_zero_left]
  exact (InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hgp_ne hspan).symm

end LorentzActionAndSubdivision

end BeltramiKlein
