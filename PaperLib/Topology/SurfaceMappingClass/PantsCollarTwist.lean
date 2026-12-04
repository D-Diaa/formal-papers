module

public import PaperLib.Topology.SurfaceMappingClass.PantsTileHomeo

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Symmetric Collar Twists and Gluing Compatibility for Hyperbolic Pants Decompositions

This module supplies the hyperbolic collar-twist infrastructure needed to realize a
pants-preserving group isomorphism `φ : Γ ≃* Γ'` between hyperbolic pants decompositions
`P : PantsDecomposition Γ ι` and `P' : PantsDecomposition Γ' ι` as an equivariant
`TileRealization`:

* **Reflection and collar-twist symmetries**:
  - `TauCeti.UpperHalfPlane.geodesicReflection_mem_leftHalfPlane_of_areOrthogonal`:
    reflecting across an orthogonal geodesic preserves `leftHalfPlane` and its closure.
  - `TauCeti.UpperHalfPlane.symmCollarTwist_mul_dilation` and
    `TauCeti.UpperHalfPlane.symmCollarTwist_mul_pslS`: reparametrization and orientation reversal
    for `symmCollarTwist`.
  - `TauCeti.UpperHalfPlane.CompactConvexPolygon.exists_open_nhds_of_mem_side_only` and
    `TauCeti.UpperHalfPlane.CompactConvexPolygon.exists_open_nhds_of_mem_two_sides`:
    local half-plane neighborhood characterizations along polygon sides and vertices.
* **Pants seam reflections, cuff glue shifts, and uniform collar width**:
  - `TauCeti.UpperHalfPlane.PantsDecomposition.seamAxis` and
    `TauCeti.UpperHalfPlane.PantsDecomposition.seamShift_smul_geodesicReflection`:
    the three seam shifts conjugate `P.seam p` to the three seam reflections of `P.hex p`.
  - `TauCeti.UpperHalfPlane.PantsDecomposition.cuffGlueShift`,
    `TauCeti.UpperHalfPlane.PantsDecomposition.glueElt_smul_geodesicLine_partner`, and
    `TauCeti.UpperHalfPlane.PantsDecomposition.translationLength_partner`:
    exact arclength pairing across glued cuffs.
  - `TauCeti.UpperHalfPlane.PantsDecomposition.exists_uniform_collarWidth`:
    uniform positive collar width `w > 0` separating all pairs of cuff axes in each hexagon and
    each seam side from its opposite cuff axis.
* **Per-tile collar twists (`pantsCollarTwist`)**:
  - `TauCeti.UpperHalfPlane.PantsDecomposition.pantsCollarTwist`:
    composition of the three disjoint cuff collar twists on each tile `(p, b)`.
  - Local collapse along every seam (`pantsCollarTwist_seam_collapse`) and near every cuff
    (`pantsCollarTwist_cuff_collapse`), giving exact gluing compatibility.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise Real
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane

public section

noncomputable section

/-! ### 1. Orthogonal Reflections, Collar-Twist Symmetries, and Polygon Local Neighborhoods -/

/-- Reflecting across a geodesic orthogonal to `l` preserves `leftHalfPlane l`. -/
theorem geodesicReflection_mem_leftHalfPlane_of_areOrthogonal {m l : PSL(2, ℝ)}
    (h : AreOrthogonal m l) (z : ℍ) :
    geodesicReflection m z ∈ leftHalfPlane l ↔ z ∈ leftHalfPlane l := by
  have h1 : AreOrthogonal 1 (l⁻¹ * m) := by
    have := (areOrthogonal_mul_left l⁻¹ m l).2 h
    rw [inv_mul_cancel] at this
    exact this.symm
  obtain ⟨s, hs⟩ := (areOrthogonal_iff_exists_range_eq 1 (l⁻¹ * m)).1 h1
  rw [one_mul] at hs
  rw [mem_leftHalfPlane_iff, mem_leftHalfPlane_iff, smul_geodesicReflection,
    geodesicReflection_eq_of_range_eq hs]
  set w : ℍ := l⁻¹ • z
  have href : geodesicReflection (↑(dilation s) * ↑(rotation (π / 4))) w =
      ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) •
        (pslS • (UpperHalfPlane.J • (((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ • w))) := by
    have hrot : (↑(rotation (π / 4)) : PSL(2, ℝ)) * pslConjJ (↑(rotation (π / 4)) : PSL(2, ℝ))⁻¹ =
        pslS := by
      have hinv : (↑(rotation (π / 4)) : PSL(2, ℝ))⁻¹ = ↑(rotation (-(π / 4))) := by
        rw [← rotation_inv]; rfl
      rw [hinv, pslConjJ_rotation, neg_neg]
      have hadd : (↑(rotation (π / 4)) : PSL(2, ℝ)) * ↑(rotation (π / 4)) =
          ↑(rotation (π / 4 + π / 4)) := by
        rw [rotation_add]; rfl
      rw [hadd, show π / 4 + π / 4 = π / 2 by ring, pslMk_rotation_pi_div_two]
    rw [geodesicReflection_apply, mul_inv_rev, mul_smul, mul_smul, imaginaryAxisReflection_apply,
      J_smul_smul]
    exact congrArg (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • ·) (by rw [← mul_smul, hrot])
  rw [href]
  set u : ℍ := (((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ • w)
  have hu_re : u.re = Real.exp (-s) * w.re := by
    have hinv : (((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ : PSL(2, ℝ)) = ↑(dilation (-s)) := by
      rw [← dilation_inv]; rfl
    change ((((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ : PSL(2, ℝ)) • w).re = _
    rw [hinv, ← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul, coe_dilation_smul,
      Complex.re_ofReal_mul, UpperHalfPlane.coe_re]
  have hd_re : ((((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • (pslS • (UpperHalfPlane.J • u))).re) =
      Real.exp s * (pslS • (UpperHalfPlane.J • u)).re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul, coe_dilation_smul,
      Complex.re_ofReal_mul, UpperHalfPlane.coe_re]
  have hs_re : (pslS • (UpperHalfPlane.J • u)).re =
      u.re / Complex.normSq ((UpperHalfPlane.J • u : ℍ) : ℂ) := by
    rw [re_pslS_smul, ← imaginaryAxisReflection_apply, imaginaryAxisReflection_re, neg_neg]
  have hnorm_pos : 0 < Complex.normSq ((UpperHalfPlane.J • u : ℍ) : ℂ) :=
    Complex.normSq_pos.2 (UpperHalfPlane.ne_zero _)
  rw [hd_re, hs_re, hu_re]
  constructor <;> intro hlt
  · by_contra hge; push Not at hge
    have hnn : 0 ≤ Real.exp s *
        (Real.exp (-s) * w.re / Complex.normSq ((UpperHalfPlane.J • u : ℍ) : ℂ)) :=
      mul_nonneg (Real.exp_pos s).le
        (div_nonneg (mul_nonneg (Real.exp_pos (-s)).le hge) hnorm_pos.le)
    linarith
  · exact mul_neg_of_pos_of_neg (Real.exp_pos s)
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos (-s)) hlt) hnorm_pos)

/-- Reflecting across a geodesic orthogonal to `l` preserves `closure (leftHalfPlane l)`. -/
theorem geodesicReflection_mem_closure_leftHalfPlane_of_areOrthogonal {m l : PSL(2, ℝ)}
    (h : AreOrthogonal m l) (z : ℍ) :
    geodesicReflection m z ∈ closure (leftHalfPlane l) ↔ z ∈ closure (leftHalfPlane l) := by
  have hpre : (geodesicReflection m).toHomeomorph ⁻¹' leftHalfPlane l = leftHalfPlane l := by
    ext w; exact geodesicReflection_mem_leftHalfPlane_of_areOrthogonal h w
  have hcl : (geodesicReflection m).toHomeomorph ⁻¹' closure (leftHalfPlane l) =
      closure (leftHalfPlane l) := by
    rw [Homeomorph.preimage_closure, hpre]
  exact Set.ext_iff.1 hcl z

/-- Shifting the parametrization of `g` by `dilation d` leaves `symmCollarTwist g w α` unchanged.
-/
theorem symmCollarTwist_mul_dilation (g : PSL(2, ℝ)) (w α d : ℝ) (z : ℍ) :
    symmCollarTwist (g * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ))) w α z =
      symmCollarTwist g w α z := by
  have hfermi : ∀ t r : ℝ,
      fermiCoord (g * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ))) (t, r) = fermiCoord g (t + d, r) := by
    intro t r
    rw [fermiCoord_add_fst, fermiCoord_apply, fermiCoord_apply, mul_smul, mul_smul, mul_smul,
      inv_smul_smul]
  rcases hp : (fermiCoord (g * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)))).symm z with ⟨t, r⟩
  have hzeq : fermiCoord (g * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ))) (t, r) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, symmCollarTwist_fermiCoord, hfermi, hfermi, symmCollarTwist_fermiCoord]
  congr 1; ext <;> [ring; rfl]

/-- Reversing the orientation of `g` via `pslS` negates the shift of `symmCollarTwist`. -/
theorem symmCollarTwist_mul_pslS (g : PSL(2, ℝ)) (w α : ℝ) (z : ℍ) :
    symmCollarTwist (g * pslS) w α z = symmCollarTwist g w (-α) z := by
  have hfermiS : ∀ t r : ℝ, fermiCoord (g * pslS) (t, r) = fermiCoord g (-t, -r) := by
    intro t r
    rw [fermiCoord_apply, fermiCoord_apply, mul_smul]
    congr 1
    have h1 : fermiImag (t, r) =
        ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) • fermiImag (0, r) := by
      have := fermiCoord_add_fst 1 0 t r
      simpa [fermiCoord_apply] using this
    have h2 : fermiImag (-t, -r) =
        ((dilation (-t) : SL(2, ℝ)) : PSL(2, ℝ)) • fermiImag (0, -r) := by
      have := fermiCoord_add_fst 1 0 (-t) (-r)
      simpa [fermiCoord_apply] using this
    have hS0 : pslS • fermiImag (0, r) = fermiImag (0, -r) := by
      have hf1 : ∀ a b : ℝ, fermiCoord 1 (a, b) = fermiImag (a, b) := fun a b ↦ by
        rw [fermiCoord_apply, one_smul]
      set q := pslS • fermiCoord 1 (0, r)
      rcases hq : (fermiCoord 1).symm q with ⟨t', r'⟩
      have hq_eq : fermiCoord 1 (t', r') = q := by rw [← hq, Homeomorph.apply_symm_apply]
      have hdist_s : ∀ s : ℝ,
          Real.cosh (dist q (geodesicLine 1 s)) = Real.cosh s * Real.cosh r := by
        intro s
        have hpsl : pslS • geodesicLine 1 (-s) = geodesicLine 1 s := by
          rw [smul_geodesicLine, mul_one, ← one_mul pslS, geodesicLine_mul_pslS, neg_neg]
        have hd : dist q (geodesicLine 1 s) = dist (fermiCoord 1 (0, r)) (geodesicLine 1 (-s)) := by
          rw [← hpsl]; exact (isometry_smul ℍ pslS).dist_eq _ _
        rw [hd, cosh_dist_fermiCoord_geodesicLine, zero_sub, neg_neg]
      have hinf_eq : |r'| = |r| := by
        have hrange : pslS • Set.range (geodesicLine 1) = Set.range (geodesicLine 1) := by
          ext u; simp only [Set.mem_smul_set, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
            exact ⟨-s, by rw [smul_geodesicLine, mul_one, ← one_mul pslS, geodesicLine_mul_pslS]⟩
          · rintro ⟨s, rfl⟩
            exact ⟨geodesicLine 1 (-s), ⟨-s, rfl⟩, by
              rw [smul_geodesicLine, mul_one, ← one_mul pslS, geodesicLine_mul_pslS, neg_neg]⟩
        have h1 : Metric.infDist q (Set.range (geodesicLine 1)) =
            Metric.infDist (fermiCoord 1 (0, r)) (Set.range (geodesicLine 1)) := by
          conv_lhs => rw [← hrange]
          exact Metric.infDist_image (isometry_smul ℍ pslS)
        rw [← hq_eq, infDist_fermiCoord_range_geodesicLine,
          infDist_fermiCoord_range_geodesicLine] at h1
        exact h1
      have hr'_eq : r' = -r := by
        have hpos : 0 < r' ↔ r < 0 := by
          rw [← fermiCoord_mem_leftHalfPlane_iff 1 t' r', hq_eq]
          have hmem : q ∈ leftHalfPlane 1 ↔ fermiCoord 1 (0, r) ∈ rightHalfPlane 1 := by
            rw [← leftHalfPlane_mul_pslS, one_mul, mem_leftHalfPlane_iff, mem_leftHalfPlane_iff,
              inv_one, one_smul]
            have hinv : pslS⁻¹ = pslS := by
              rw [inv_eq_iff_mul_eq_one, pslS_mul_self]
            rw [hinv]
          rw [hmem]
          have hrf : fermiCoord 1 (0, r) ∈ rightHalfPlane 1 ↔ r < 0 := by
            rw [← geodesicReflection_mem_leftHalfPlane_iff 1, geodesicReflection_fermiCoord,
              fermiCoord_mem_leftHalfPlane_iff]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          exact hrf
        rcases abs_eq_abs.1 hinf_eq with h | h
        · by_cases hr0 : r = 0
          · subst hr0; linarith
          · rcases lt_or_gt_of_ne hr0 with hlt | hgt
            · have : 0 < r' := hpos.2 hlt; linarith
            · have : ¬ (0 < r') := mt hpos.1 (not_lt.2 hgt.le); linarith
        · exact h
      have ht'_eq : t' = 0 := by
        have h0 := hdist_s 0
        rw [← hq_eq, cosh_dist_fermiCoord_geodesicLine, sub_zero, Real.cosh_zero, one_mul, hr'_eq,
          Real.cosh_neg] at h0
        have hc1 : Real.cosh t' = 1 :=
          mul_right_cancel₀ (Real.cosh_pos r).ne' (by linarith)
        have hc2 : Real.cosh t' = Real.cosh 0 := by rwa [Real.cosh_zero]
        have habs : |t'| = |0| :=
          le_antisymm (Real.cosh_le_cosh.1 hc2.le) (Real.cosh_le_cosh.1 hc2.ge)
        simpa using habs
      rw [← hf1, ← hf1]
      change q = fermiCoord 1 (0, -r)
      rw [← hq_eq, ht'_eq, hr'_eq]
    rw [h1, h2, ← mul_smul]
    have hswap : pslS * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((dilation (-t) : SL(2, ℝ)) : PSL(2, ℝ)) * pslS := by
      rw [← pslS_mul_dilation_mul_pslS, mul_assoc, mul_assoc, pslS_mul_self, mul_one]
    rw [hswap, mul_smul, hS0]
  rcases hp : (fermiCoord (g * pslS)).symm z with ⟨t, r⟩
  have hzeq : fermiCoord (g * pslS) (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  have hcut : collarCutoff w (-r) = collarCutoff w r := by simp [collarCutoff_def]
  rw [← hzeq, symmCollarTwist_fermiCoord, hfermiS, hfermiS, symmCollarTwist_fermiCoord, hcut]
  congr 1; ext <;> [ring; rfl]

/-- Zero shift gives the identity map for `symmCollarTwist`. -/
@[simp]
theorem symmCollarTwist_zero (g : PSL(2, ℝ)) (w : ℝ) (z : ℍ) :
    symmCollarTwist g w 0 z = z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, symmCollarTwist_fermiCoord, zero_mul, add_zero]

/-- `symmCollarTwist g w α` preserves `rightHalfPlane g`. -/
theorem symmCollarTwist_mem_rightHalfPlane_iff (g : PSL(2, ℝ)) (w α : ℝ) (z : ℍ) :
    symmCollarTwist g w α z ∈ rightHalfPlane g ↔ z ∈ rightHalfPlane g := by
  rw [← leftHalfPlane_mul_pslS, ← symmCollarTwist_mem_leftHalfPlane_iff (g * pslS) w (-α) z,
    symmCollarTwist_mul_pslS, neg_neg]

/-- `symmCollarTwist g w α` preserves `Set.range (geodesicLine g)`. -/
theorem symmCollarTwist_mem_range_geodesicLine_iff (g : PSL(2, ℝ)) (w α : ℝ) (z : ℍ) :
    symmCollarTwist g w α z ∈ Set.range (geodesicLine g) ↔ z ∈ Set.range (geodesicLine g) := by
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := hz
    have h1 := symmCollarTwist_geodesicLine g w α (t - α)
    rw [sub_add_cancel] at h1
    have h2 : z = geodesicLine g (t - α) :=
      (symmCollarTwist g w α).injective (ht.symm.trans h1.symm)
    exact ⟨t - α, h2.symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t + α, (symmCollarTwist_geodesicLine g w α t).symm⟩

/-- `symmCollarTwist g w α` preserves `closure (leftHalfPlane g)`. -/
theorem symmCollarTwist_mem_closure_leftHalfPlane_iff (g : PSL(2, ℝ)) (w α : ℝ) (z : ℍ) :
    symmCollarTwist g w α z ∈ closure (leftHalfPlane g) ↔ z ∈ closure (leftHalfPlane g) := by
  have hpre : symmCollarTwist g w α ⁻¹' leftHalfPlane g = leftHalfPlane g := by
    ext u; exact symmCollarTwist_mem_leftHalfPlane_iff g w α u
  have hcl : symmCollarTwist g w α ⁻¹' closure (leftHalfPlane g) = closure (leftHalfPlane g) := by
    rw [Homeomorph.preimage_closure, hpre]
  exact Set.ext_iff.1 hcl z

/-- Local half-plane neighborhood of a point lying strictly on a single side `H.side i` of a
compact convex polygon. -/
theorem CompactConvexPolygon.exists_open_nhds_of_mem_side_only {n : ℕ} [NeZero n]
    (H : CompactConvexPolygon n) {i : Fin n} {y : ℍ} (hy : y ∈ H.side i)
    (honly : ∀ j : Fin n, j ≠ i → y ∉ H.side j) :
    ∃ W : Set ℍ, IsOpen W ∧ y ∈ W ∧
      W ∩ closure (leftHalfPlane (geodesicBetween (H.vertex i) (H.vertex (i + 1)))) ⊆
        H.carrier := by
  let S : Finset (Fin n) := Finset.univ.erase i
  let W : Set ℍ := ⋂ j ∈ S, leftHalfPlane (geodesicBetween (H.vertex j) (H.vertex (j + 1)))
  refine ⟨W, isOpen_biInter_finset fun j _ ↦ isOpen_leftHalfPlane _, ?_, ?_⟩
  · refine Set.mem_iInter₂.2 fun j hj ↦ ?_
    exact mem_leftHalfPlane_side_of_notMem_side H (H.side_subset_carrier i hy)
      (honly j (Finset.ne_of_mem_erase hj))
  · rintro w ⟨hwW, hwi⟩
    rw [H.mem_carrier_iff]
    intro j
    by_cases hji : j = i
    · subst hji; exact hwi
    · exact subset_closure (Set.mem_iInter₂.1 hwW j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩))

/-- Local two-half-plane neighborhood of a vertex lying on sides `i` and `k` (and no other sides)
of a compact convex polygon. -/
theorem CompactConvexPolygon.exists_open_nhds_of_mem_two_sides {n : ℕ} [NeZero n]
    (H : CompactConvexPolygon n) {i k : Fin n} {y : ℍ} (hy : y ∈ H.carrier)
    (honly : ∀ j : Fin n, j ≠ i → j ≠ k → y ∉ H.side j) :
    ∃ W : Set ℍ, IsOpen W ∧ y ∈ W ∧
      W ∩ closure (leftHalfPlane (geodesicBetween (H.vertex i) (H.vertex (i + 1)))) ∩
        closure (leftHalfPlane (geodesicBetween (H.vertex k) (H.vertex (k + 1)))) ⊆ H.carrier := by
  let S : Finset (Fin n) := (Finset.univ.erase i).erase k
  let W : Set ℍ := ⋂ j ∈ S, leftHalfPlane (geodesicBetween (H.vertex j) (H.vertex (j + 1)))
  refine ⟨W, isOpen_biInter_finset fun j _ ↦ isOpen_leftHalfPlane _, ?_, ?_⟩
  · refine Set.mem_iInter₂.2 fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    exact mem_leftHalfPlane_side_of_notMem_side H hy (honly j hji hjk)
  · rintro w ⟨⟨hwW, hwi⟩, hwk⟩
    rw [H.mem_carrier_iff]
    intro j
    by_cases hji : j = i
    · subst hji; exact hwi
    · by_cases hjk : j = k
      · subst hjk; exact hwk
      · exact subset_closure (Set.mem_iInter₂.1 hwW j
          (Finset.mem_erase.2 ⟨hjk, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩))

/-! ### 2. Seam Reflections, Cuff Glue Shifts, and Uniform Collar Width -/

namespace PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]
variable (P : PantsDecomposition Γ ι)

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

/-- The three common-perpendicular seam geodesics of `P.hex p`:
`0 => m₀₁`, `1 => m₁₂`, `2 => m₂₀`. -/
def seamAxis (p : ι) (k : Fin 3) : PSL(2, ℝ) :=
  match k with
  | ⟨0, _⟩ => commonPerpendicular (P.isCCW p).areUltraparallel_01
  | ⟨1, _⟩ => commonPerpendicular (P.isCCW p).areUltraparallel_12
  | ⟨2, _⟩ => commonPerpendicular (P.isCCW p).areUltraparallel_20

/-- Unfolding lemma for `PantsDecomposition.seamAxis`. -/
theorem seamAxis_def (p : ι) (k : Fin 3) :
    P.seamAxis p k =
      match k with
      | ⟨0, _⟩ => commonPerpendicular (P.isCCW p).areUltraparallel_01
      | ⟨1, _⟩ => commonPerpendicular (P.isCCW p).areUltraparallel_12
      | ⟨2, _⟩ => commonPerpendicular (P.isCCW p).areUltraparallel_20 := by rfl

/-- Seam axis `0` is `P.seam p`. -/
@[simp]
theorem seamAxis_zero (p : ι) : P.seamAxis p 0 = P.seam p := by
  rw [P.seamAxis_def, P.seam_def]

/-- Each odd seam side `seamSide k` of `P.hex p` lies on `P.seamAxis p k`. -/
theorem side_seamSide_subset_range (p : ι) (k : Fin 3) :
    (P.hex p).side (seamSide k) ⊆ Set.range (geodesicLine (P.seamAxis p k)) := by
  have hsub := rightAngledHexagon_side_subset (P.isCCW p)
  rcases fin3_cases k with rfl | rfl | rfl
  · simpa only [P.hex_def, P.seamAxis_def, seamSide_def] using hsub.2.1
  · simpa only [P.hex_def, P.seamAxis_def, seamSide_def] using hsub.2.2.2.1
  · simpa only [P.hex_def, P.seamAxis_def, seamSide_def] using hsub.2.2.2.2.2

/-- Left multiplication by `P.seamShift p k` turns reflection across `P.seam p` into reflection
across `P.seamAxis p k`. -/
theorem seamShift_smul_geodesicReflection (p : ι) (k : Fin 3) (z : ℍ) :
    (P.seamShift p k : PSL(2, ℝ)) • geodesicReflection (P.seam p) z =
      geodesicReflection (P.seamAxis p k) z := by
  have hinv_conj : ∀ s : Fin 3,
      ((P.gen p s)⁻¹ : PSL(2, ℝ)) =
        hyperbolicAxis (P.isHyperbolic p s) *
          ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) : PSL(2, ℝ)) *
          (hyperbolicAxis (P.isHyperbolic p s))⁻¹ := fun s ↦ by
    have h1 := eq_conj_dilation_translationLength (P.isHyperbolic p s)
    have h2 : (((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have hmul :
          ((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
        rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
          QuotientGroup.mk_one]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hinv := congrArg Inv.inv h1
    simpa [mul_inv_rev, mul_assoc, h2] using hinv
  have hprod : ((P.gen p 0)⁻¹ : PSL(2, ℝ)) * ((P.gen p 1)⁻¹ : PSL(2, ℝ)) *
      ((P.gen p 2)⁻¹ : PSL(2, ℝ)) = 1 := by
    exact_mod_cast congrArg Subtype.val (P.inv_mul_eq_one p)
  obtain ⟨h0, h1, _⟩ := reflection_factorization_of_mul_eq_one
    (neg_ne_zero.2 (translationLength_pos (P.isHyperbolic p 2)).ne')
    (hinv_conj 0) (hinv_conj 1) (hinv_conj 2) hprod
    (P.isCCW p).areUltraparallel_01 (P.isCCW p).areUltraparallel_12 (P.isCCW p).areUltraparallel_20
  rcases fin3_cases k with rfl | rfl | rfl
  · simp [seamShift_def, seamAxis_zero]
  · have hg1 : (P.gen p 1 : PSL(2, ℝ)) =
        geodesicReflectionComp (P.seamAxis p 1) (P.seam p) := by
      have := congrArg Inv.inv h1
      simpa [P.seamAxis_def, P.seam_def, geodesicReflectionComp_inv] using this
    rw [P.seamShift_def]
    change (P.gen p 1 : PSL(2, ℝ)) • geodesicReflection (P.seam p) z =
      geodesicReflection (P.seamAxis p 1) z
    rw [hg1, geodesicReflectionComp_smul, geodesicReflection_geodesicReflection]
  · rw [P.seamShift_def]
    change ((P.gen p 0)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) z =
      geodesicReflection (P.seamAxis p 2) z
    rw [P.seamAxis_def, P.seam_def, h0, geodesicReflectionComp_smul,
      geodesicReflection_geodesicReflection]

/-- The unique cuff slot opposite to seam `k`: `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`. -/
def oppCuff (k : Fin 3) : Fin 3 :=
  match k with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Unfolding lemma for `PantsDecomposition.oppCuff`. -/
@[simp]
theorem oppCuff_def (k : Fin 3) :
    oppCuff k = match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 := by rfl

/-- Seam `seamAxis p k` is orthogonal to `P.axis p s` whenever `s ≠ oppCuff k`. -/
theorem areOrthogonal_seamAxis_axis (p : ι) {k s : Fin 3} (hs : s ≠ oppCuff k) :
    AreOrthogonal (P.seamAxis p k) (P.axis p s) := by
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
  · rw [P.seamAxis_def, P.axis_def]
    exact (areOrthogonal_left_commonPerpendicular (P.isCCW p).areUltraparallel_01).symm
  · rw [P.seamAxis_def, P.axis_def]
    exact areOrthogonal_commonPerpendicular_right (P.isCCW p).areUltraparallel_01
  · exact absurd rfl hs
  · exact absurd rfl hs
  · rw [P.seamAxis_def, P.axis_def]
    exact (areOrthogonal_left_commonPerpendicular (P.isCCW p).areUltraparallel_12).symm
  · rw [P.seamAxis_def, P.axis_def]
    exact areOrthogonal_commonPerpendicular_right (P.isCCW p).areUltraparallel_12
  · rw [P.seamAxis_def, P.axis_def]
    exact areOrthogonal_commonPerpendicular_right (P.isCCW p).areUltraparallel_20
  · exact absurd rfl hs
  · rw [P.seamAxis_def, P.axis_def]
    exact (areOrthogonal_left_commonPerpendicular (P.isCCW p).areUltraparallel_20).symm

/-- Whenever `cuffSide s` and `seamSide k` of `P.hex p` intersect, `s ≠ oppCuff k`. -/
theorem ne_oppCuff_of_mem_cuff_and_seam (p : ι) {s k : Fin 3} {y : ℍ}
    (hc : y ∈ (P.hex p).side (cuffSide s)) (hs : y ∈ (P.hex p).side (seamSide k)) :
    s ≠ oppCuff k := by
  intro heq
  subst heq
  rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [oppCuff_def, cuffSide_def, seamSide_def] at hc hs
  · exact Set.disjoint_left.1
      (disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)) hc hs
  · exact Set.disjoint_left.1
      (disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)) hc hs
  · exact Set.disjoint_left.1
      (disjoint_nonadjacent_side (P.hex p) (by decide) (by decide) (by decide)) hc hs

/-- On every cuff slot `s : Fin 3`, `((P.cuffBase p s true)⁻¹) • geodesicReflection (P.seam p)`
equals reflection across a seam orthogonal to `P.axis p s`. -/
theorem cuffBase_inv_smul_reflection_eq (p : ι) (s : Fin 3) (z : ℍ) :
    ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) z =
      geodesicReflection (P.seamAxis p (if s = 2 then 2 else 0)) z := by
  rcases fin3_cases s with rfl | rfl | rfl
  · simp [cuffBase_def, seamAxis_zero]
  · simp [cuffBase_def, seamAxis_zero]
  · simpa [cuffBase_def, seamShift_def] using P.seamShift_smul_geodesicReflection p 2 z

/-- `((P.cuffBase p s true)⁻¹) • geodesicReflection (P.seam p)` preserves `leftHalfPlane` of
`P.axis p s`. -/
theorem cuffBase_inv_smul_reflection_mem_leftHalfPlane (p : ι) (s : Fin 3) (z : ℍ) :
    ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) z ∈
      leftHalfPlane (P.axis p s) ↔ z ∈ leftHalfPlane (P.axis p s) := by
  rw [P.cuffBase_inv_smul_reflection_eq p s z]
  refine geodesicReflection_mem_leftHalfPlane_of_areOrthogonal ?_ z
  rcases fin3_cases s with rfl | rfl | rfl
  · exact P.areOrthogonal_seamAxis_axis p (by decide)
  · exact P.areOrthogonal_seamAxis_axis p (by decide)
  · exact P.areOrthogonal_seamAxis_axis p (by decide)

/-- `((P.cuffBase p s true)⁻¹) • geodesicReflection (P.seam p)` preserves `closure (leftHalfPlane)`
of `P.axis p s`. -/
theorem cuffBase_inv_smul_reflection_mem_closure_leftHalfPlane (p : ι) (s : Fin 3) (z : ℍ) :
    ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) z ∈
      closure (leftHalfPlane (P.axis p s)) ↔ z ∈ closure (leftHalfPlane (P.axis p s)) := by
  rw [P.cuffBase_inv_smul_reflection_eq p s z]
  refine geodesicReflection_mem_closure_leftHalfPlane_of_areOrthogonal ?_ z
  rcases fin3_cases s with rfl | rfl | rfl
  · exact P.areOrthogonal_seamAxis_axis p (by decide)
  · exact P.areOrthogonal_seamAxis_axis p (by decide)
  · exact P.areOrthogonal_seamAxis_axis p (by decide)

/-- Distance from `geodesicReflection (P.seam p) z` to `(P.cuffBase p s true) * P.axis p s` equals
the distance from `z` to `P.axis p s`. -/
theorem infDist_geodesicReflection_cuffBase_axis (p : ι) (s : Fin 3) (z : ℍ) :
    Metric.infDist (geodesicReflection (P.seam p) z)
        (Set.range (geodesicLine ((P.cuffBase p s true : PSL(2, ℝ)) * P.axis p s))) =
      Metric.infDist z (Set.range (geodesicLine (P.axis p s))) := by
  have horth : AreOrthogonal (P.seamAxis p (if s = 2 then 2 else 0)) (P.axis p s) := by
    rcases fin3_cases s with rfl | rfl | rfl
    · exact P.areOrthogonal_seamAxis_axis p (by decide)
    · exact P.areOrthogonal_seamAxis_axis p (by decide)
    · exact P.areOrthogonal_seamAxis_axis p (by decide)
  have hrange :
      Set.range (geodesicLine ((P.cuffBase p s true : PSL(2, ℝ)) * P.axis p s)) =
        (P.cuffBase p s true : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) := by
    ext w; simp only [Set.mem_range, Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, ← smul_geodesicLine, inv_smul_smul]⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [← smul_geodesicLine, ht, smul_inv_smul]⟩⟩
  have h1 : Metric.infDist (geodesicReflection (P.seam p) z)
        (Set.range (geodesicLine ((P.cuffBase p s true : PSL(2, ℝ)) * P.axis p s))) =
      Metric.infDist (((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) • geodesicReflection (P.seam p) z)
        (Set.range (geodesicLine (P.axis p s))) := by
    rw [hrange]
    have hsm : ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)) •
        ((P.cuffBase p s true : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s))) =
        Set.range (geodesicLine (P.axis p s)) := by simp
    conv_rhs => rw [← hsm]
    exact (Metric.infDist_image (isometry_smul ℍ ((P.cuffBase p s true)⁻¹ : PSL(2, ℝ)))).symm
  rw [h1, P.cuffBase_inv_smul_reflection_eq p s z]
  have href_img : geodesicReflection (P.seamAxis p (if s = 2 then 2 else 0)) ''
      Set.range (geodesicLine (P.axis p s)) = Set.range (geodesicLine (P.axis p s)) :=
    ((areOrthogonal_iff_reflection_image_eq _ _).1 horth).2
  conv_lhs => rw [← href_img]
  exact Metric.infDist_image
    (geodesicReflection (P.seamAxis p (if s = 2 then 2 else 0))).isometry

/-- Existence of the exact arclength shift `d : ℝ` relating `(P.glueElt p s) * P.axis p' s'` to
`P.axis p s * pslS * dilation (-d)`. -/
theorem exists_cuffGlueShift (p : ι) (s : Fin 3) :
    ∃ d : ℝ, (P.glueElt p s : PSL(2, ℝ)) * P.axis (P.partner p s) (P.partnerSlot p s) =
      P.axis p s * pslS * ((dilation (-d) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  obtain ⟨hrange, hleft⟩ := P.glueElt_smul_axis_range p s
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hrange.symm with
    ⟨d, hd⟩ | ⟨d, hd⟩
  · exfalso
    rw [hd, leftHalfPlane_mul_dilation] at hleft
    have hne : (leftHalfPlane (P.axis p s)).Nonempty :=
      ⟨fermiCoord (P.axis p s) (0, 1), (fermiCoord_mem_leftHalfPlane_iff _ 0 1).2 one_pos⟩
    obtain ⟨z, hz⟩ := hne
    have hzr : z ∈ rightHalfPlane (P.axis p s) := hleft ▸ hz
    rw [mem_leftHalfPlane_iff] at hz
    rw [mem_rightHalfPlane_iff] at hzr
    linarith
  · exact ⟨-d, by simpa [neg_neg] using hd⟩

/-- The canonical arclength shift `P.cuffGlueShift p s : ℝ` across the glued cuff `(p, s)`. -/
def cuffGlueShift (p : ι) (s : Fin 3) : ℝ :=
  (P.exists_cuffGlueShift p s).choose

/-- Exact `PSL(2, ℝ)` identity for `P.cuffGlueShift p s`. -/
theorem glueElt_mul_axis_partner (p : ι) (s : Fin 3) :
    (P.glueElt p s : PSL(2, ℝ)) * P.axis (P.partner p s) (P.partnerSlot p s) =
      P.axis p s * pslS * ((dilation (-(P.cuffGlueShift p s)) : SL(2, ℝ)) : PSL(2, ℝ)) :=
  (P.exists_cuffGlueShift p s).choose_spec

/-- Action of `P.glueElt p s` on `geodesicLine` of the partner cuff axis. -/
theorem glueElt_smul_geodesicLine_partner (p : ι) (s : Fin 3) (u' : ℝ) :
    (P.glueElt p s : PSL(2, ℝ)) •
        geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) u' =
      geodesicLine (P.axis p s) (P.cuffGlueShift p s - u') := by
  rw [smul_geodesicLine, P.glueElt_mul_axis_partner p s, geodesicLine_mul_dilation,
    geodesicLine_mul_pslS]
  congr 1; ring

/-- `P.cuffGlueShift` is symmetric under swapping a cuff with its partner. -/
theorem cuffGlueShift_partner (p : ι) (s : Fin 3) :
    P.cuffGlueShift (P.partner p s) (P.partnerSlot p s) = P.cuffGlueShift p s := by
  have h1 := P.glueElt_smul_geodesicLine_partner p s 0
  rw [sub_zero] at h1
  have h2 := P.glueElt_smul_geodesicLine_partner (P.partner p s) (P.partnerSlot p s)
    (P.cuffGlueShift p s)
  rw [P.partner_partner p s, P.partnerSlot_partner p s, P.glueElt_partner p s] at h2
  have h3 : geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) 0 =
      geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s))
        (P.cuffGlueShift (P.partner p s) (P.partnerSlot p s) - P.cuffGlueShift p s) := by
    calc geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) 0
        = ((P.glueElt p s)⁻¹ : PSL(2, ℝ)) •
            ((P.glueElt p s : PSL(2, ℝ)) •
              geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) 0) := by simp
      _ = ((P.glueElt p s)⁻¹ : PSL(2, ℝ)) • geodesicLine (P.axis p s) (P.cuffGlueShift p s) := by
          rw [h1]
      _ = geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s))
            (P.cuffGlueShift (P.partner p s) (P.partnerSlot p s) - P.cuffGlueShift p s) := h2
  linarith [(isometry_geodesicLine _).injective h3]

/-- Partner cuffs have equal hyperbolic translation lengths. -/
theorem translationLength_partner (p : ι) (s : Fin 3) :
    translationLength (P.isHyperbolic (P.partner p s) (P.partnerSlot p s)) =
      translationLength (P.isHyperbolic p s) := by
  set p' := P.partner p s
  set s' := P.partnerSlot p s
  set c : PSL(2, ℝ) := (P.glueElt p s : PSL(2, ℝ))
  have hconj : c * (P.gen p' s' : PSL(2, ℝ)) * c⁻¹ = ((P.gen p s : PSL(2, ℝ)))⁻¹ := by
    simpa [c] using congrArg Subtype.val (P.glueElt_conj_gen p s)
  have hle1 : translationLength (P.isHyperbolic p s) ≤
      translationLength (P.isHyperbolic p' s') := by
    set z := geodesicLine (hyperbolicAxis (P.isHyperbolic p' s')) 0
    have h1 := translationLength_le_dist_smul (P.isHyperbolic p s) (c • z)
    have h2 : dist ((P.gen p s : PSL(2, ℝ)) • (c • z)) (c • z) =
        dist ((P.gen p' s' : PSL(2, ℝ)) • z) z := by
      calc dist ((P.gen p s : PSL(2, ℝ)) • (c • z)) (c • z)
          = dist (c • z) (((P.gen p s : PSL(2, ℝ)))⁻¹ • (c • z)) := by
            rw [← (isometry_smul ℍ ((P.gen p s : PSL(2, ℝ)))⁻¹).dist_eq, inv_smul_smul]
        _ = dist (c • z) (c • ((P.gen p' s' : PSL(2, ℝ)) • z)) := by
            rw [← hconj, mul_smul, mul_smul, inv_smul_smul]
        _ = dist z ((P.gen p' s' : PSL(2, ℝ)) • z) := (isometry_smul ℍ c).dist_eq _ _
        _ = dist ((P.gen p' s' : PSL(2, ℝ)) • z) z := dist_comm _ _
    have h3 : dist ((P.gen p' s' : PSL(2, ℝ)) • z) z =
        translationLength (P.isHyperbolic p' s') :=
      dist_smul_eq_translationLength_of_mem_axis (P.isHyperbolic p' s') ⟨0, rfl⟩
    linarith
  have hle2 : translationLength (P.isHyperbolic p' s') ≤
      translationLength (P.isHyperbolic p s) := by
    set w := geodesicLine (hyperbolicAxis (P.isHyperbolic p s)) 0
    have h1 := translationLength_le_dist_smul (P.isHyperbolic p' s') (c⁻¹ • w)
    have h2 : dist ((P.gen p' s' : PSL(2, ℝ)) • (c⁻¹ • w)) (c⁻¹ • w) =
        dist ((P.gen p s : PSL(2, ℝ)) • w) w := by
      calc dist ((P.gen p' s' : PSL(2, ℝ)) • (c⁻¹ • w)) (c⁻¹ • w)
          = dist (c • ((P.gen p' s' : PSL(2, ℝ)) • (c⁻¹ • w))) (c • (c⁻¹ • w)) :=
            ((isometry_smul ℍ c).dist_eq _ _).symm
        _ = dist (((P.gen p s : PSL(2, ℝ)))⁻¹ • w) w := by
            rw [smul_inv_smul, ← mul_smul, ← mul_smul, hconj]
        _ = dist w ((P.gen p s : PSL(2, ℝ)) • w) := by
            rw [← (isometry_smul ℍ (P.gen p s : PSL(2, ℝ))).dist_eq, smul_inv_smul]
        _ = dist ((P.gen p s : PSL(2, ℝ)) • w) w := dist_comm _ _
    have h3 : dist ((P.gen p s : PSL(2, ℝ)) • w) w = translationLength (P.isHyperbolic p s) :=
      dist_smul_eq_translationLength_of_mem_axis (P.isHyperbolic p s) ⟨0, rfl⟩
    linarith
  exact le_antisymm hle2 hle1

/-- Predicate stating that `w > 0` is a valid uniform collar width for `P`:
1. Every pair of distinct cuff axes of `P.hex p` is separated by at least `2 * w`.
2. Every seam side `seamSide k` of `P.hex p` is separated from its opposite cuff axis
   `P.axis p (oppCuff k)` by at least `2 * w`. -/
def IsCollarWidth (w : ℝ) : Prop :=
  0 < w ∧
  (∀ (p : ι) (s₁ s₂ : Fin 3), s₁ ≠ s₂ →
    ∀ z₁ ∈ Set.range (geodesicLine (P.axis p s₁)),
    ∀ z₂ ∈ Set.range (geodesicLine (P.axis p s₂)), 2 * w ≤ dist z₁ z₂) ∧
  (∀ (p : ι) (k : Fin 3), ∀ z ∈ (P.hex p).side (seamSide k),
    2 * w ≤ Metric.infDist z (Set.range (geodesicLine (P.axis p (oppCuff k)))))

/-- Unfolding lemma for `PantsDecomposition.IsCollarWidth`. -/
theorem isCollarWidth_def (w : ℝ) :
    P.IsCollarWidth w ↔
      0 < w ∧
      (∀ (p : ι) (s₁ s₂ : Fin 3), s₁ ≠ s₂ →
        ∀ z₁ ∈ Set.range (geodesicLine (P.axis p s₁)),
        ∀ z₂ ∈ Set.range (geodesicLine (P.axis p s₂)), 2 * w ≤ dist z₁ z₂) ∧
      (∀ (p : ι) (k : Fin 3), ∀ z ∈ (P.hex p).side (seamSide k),
        2 * w ≤ Metric.infDist z (Set.range (geodesicLine (P.axis p (oppCuff k))))) := by rfl

/-- Every pants decomposition admits a uniform positive collar width `w > 0`. -/
theorem exists_uniform_collarWidth : ∃ w : ℝ, P.IsCollarWidth w := by
  have hcuff_sep : ∀ (p : ι) (s₁ s₂ : Fin 3), s₁ ≠ s₂ →
      ∃ d : ℝ, 0 < d ∧ ∀ z₁ ∈ Set.range (geodesicLine (P.axis p s₁)),
        ∀ z₂ ∈ Set.range (geodesicLine (P.axis p s₂)), d ≤ dist z₁ z₂ := by
    intro p s₁ s₂ hne
    have hultra : AreUltraparallel (P.axis p s₁) (P.axis p s₂) := by
      rcases fin3_cases s₁ with rfl | rfl | rfl <;> rcases fin3_cases s₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [P.axis_def, P.axis_def]; exact (P.isCCW p).areUltraparallel_01
      · rw [P.axis_def, P.axis_def]; exact (P.isCCW p).areUltraparallel_20.symm
      · rw [P.axis_def, P.axis_def]; exact (P.isCCW p).areUltraparallel_01.symm
      · exact absurd rfl hne
      · rw [P.axis_def, P.axis_def]; exact (P.isCCW p).areUltraparallel_12
      · rw [P.axis_def, P.axis_def]; exact (P.isCCW p).areUltraparallel_20
      · rw [P.axis_def, P.axis_def]; exact (P.isCCW p).areUltraparallel_12.symm
      · exact absurd rfl hne
    obtain ⟨hpos, hle⟩ := dist_orthoInter_le_dist_of_areUltraparallel hultra
    exact ⟨_, hpos, hle⟩
  have hseam_sep : ∀ (p : ι) (k : Fin 3),
      ∃ d : ℝ, 0 < d ∧ ∀ z ∈ (P.hex p).side (seamSide k),
        d ≤ Metric.infDist z (Set.range (geodesicLine (P.axis p (oppCuff k)))) := by
    intro p k
    have hcomp : IsCompact ((P.hex p).side (seamSide k)) := by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.isCompact_geodesicSegment _ _
    have hne : ((P.hex p).side (seamSide k)).Nonempty :=
      ⟨(P.hex p).vertex (seamSide k), by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne
      (Metric.continuous_infDist_pt (Set.range (geodesicLine (P.axis p (oppCuff k))))).continuousOn
    have hpos : 0 < Metric.infDist z₀ (Set.range (geodesicLine (P.axis p (oppCuff k)))) := by
      refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm fun h0 ↦ ?_)
      have hcl : IsClosed (Set.range (geodesicLine (P.axis p (oppCuff k)))) :=
        (isometry_geodesicLine _).isClosedEmbedding.isClosed_range
      have hmem : z₀ ∈ Set.range (geodesicLine (P.axis p (oppCuff k))) :=
        (hcl.mem_iff_infDist_zero (Set.range_nonempty _)).2 h0
      have hside : z₀ ∈ (P.hex p).side (cuffSide (oppCuff k)) := by
        by_contra hnot
        have hleft := mem_leftHalfPlane_side_of_notMem_side (P.hex p)
          ((P.hex p).side_subset_carrier _ hz₀) hnot
        have hlhp : leftHalfPlane (geodesicBetween
              ((P.hex p).vertex (cuffSide (oppCuff k)))
              ((P.hex p).vertex (cuffSide (oppCuff k) + 1))) =
            leftHalfPlane (P.axis p (oppCuff k)) := by
          obtain ⟨hl0, hl1, hl2⟩ := leftHalfPlane_rightAngledHexagon_cuff (P.isCCW p)
          rcases fin3_cases k with rfl | rfl | rfl
          · simpa [P.hex_def, P.axis_def, oppCuff_def, cuffSide_def] using hl2
          · simpa [P.hex_def, P.axis_def, oppCuff_def, cuffSide_def] using hl0
          · simpa [P.hex_def, P.axis_def, oppCuff_def, cuffSide_def] using hl1
        rw [hlhp] at hleft
        obtain ⟨t, ht⟩ := hmem
        rw [← ht, ← fermiCoord_zero_snd, fermiCoord_mem_leftHalfPlane_iff] at hleft
        exact lt_irrefl 0 hleft
      exact P.ne_oppCuff_of_mem_cuff_and_seam p hside hz₀ rfl
    exact ⟨_, hpos, fun z hz ↦ hmin hz⟩
  classical
  let f1 : ι × Fin 3 × Fin 3 → ℝ := fun x ↦
    if h : x.2.1 ≠ x.2.2 then (hcuff_sep x.1 x.2.1 x.2.2 h).choose else 1
  let f2 : ι × Fin 3 → ℝ := fun x ↦ (hseam_sep x.1 x.2).choose
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_min_image Finset.univ f1 Finset.univ_nonempty
  obtain ⟨a₂, _, ha₂⟩ := Finset.exists_min_image Finset.univ f2 Finset.univ_nonempty
  have hf1_pos : ∀ x, 0 < f1 x := fun x ↦ by
    dsimp only [f1]; split_ifs with h
    · exact (hcuff_sep x.1 x.2.1 x.2.2 h).choose_spec.1
    · exact one_pos
  have hf2_pos : ∀ x, 0 < f2 x := fun x ↦ (hseam_sep x.1 x.2).choose_spec.1
  set w := min (f1 a₁) (f2 a₂) / 2
  have hw : 0 < w := half_pos (lt_min (hf1_pos a₁) (hf2_pos a₂))
  refine ⟨w, hw, fun p s₁ s₂ hne z₁ hz₁ z₂ hz₂ ↦ ?_, fun p k z hz ↦ ?_⟩
  · have h1 : 2 * w ≤ f1 (p, s₁, s₂) := by
      have : 2 * w = min (f1 a₁) (f2 a₂) := by dsimp only [w]; ring
      rw [this]
      exact (min_le_left _ _).trans (ha₁ (p, s₁, s₂) (Finset.mem_univ _))
    have h2 : f1 (p, s₁, s₂) ≤ dist z₁ z₂ := by
      dsimp only [f1]; rw [dite_eq_left hne]
      exact (hcuff_sep p s₁ s₂ hne).choose_spec.2 z₁ hz₁ z₂ hz₂
    exact h1.trans h2
  · have h1 : 2 * w ≤ f2 (p, k) := by
      have : 2 * w = min (f1 a₁) (f2 a₂) := by dsimp only [w]; ring
      rw [this]
      exact (min_le_right _ _).trans (ha₂ (p, k) (Finset.mem_univ _))
    have h2 : f2 (p, k) ≤ Metric.infDist z (Set.range (geodesicLine (P.axis p (oppCuff k)))) :=
      (hseam_sep p k).choose_spec.2 z hz
    exact h1.trans h2

/-! ### 3. Per-Tile Collar Twists and Local Collapse -/

/-- The single cuff collar twist on slot `s` of tile `(p, b)` with collar width `w` and
shift assignment `α : ι → Fin 3 → ℝ`. -/
def cuffTwist (w : ℝ) (α : ι → Fin 3 → ℝ) (p : ι) (b : Bool) (s : Fin 3) : ℍ ≃ₜ ℍ :=
  symmCollarTwist ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s) w (α p s)

/-- Unfolding lemma for `PantsDecomposition.cuffTwist`. -/
theorem cuffTwist_def (w : ℝ) (α : ι → Fin 3 → ℝ) (p : ι) (b : Bool) (s : Fin 3) :
    P.cuffTwist w α p b s =
      symmCollarTwist ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s) w (α p s) := by rfl

/-- The full per-tile collar twist on tile `(p, b)`: composition of the three disjoint cuff
collar twists `s = 0, 1, 2`. -/
def pantsCollarTwist (w : ℝ) (α : ι → Fin 3 → ℝ) (p : ι) (b : Bool) : ℍ ≃ₜ ℍ :=
  (P.cuffTwist w α p b 0).trans ((P.cuffTwist w α p b 1).trans (P.cuffTwist w α p b 2))

/-- Unfolding lemma for `PantsDecomposition.pantsCollarTwist`. -/
theorem pantsCollarTwist_def (w : ℝ) (α : ι → Fin 3 → ℝ) (p : ι) (b : Bool) :
    P.pantsCollarTwist w α p b =
      (P.cuffTwist w α p b 0).trans ((P.cuffTwist w α p b 1).trans (P.cuffTwist w α p b 2)) := by
  rfl

/-- The two-cuff local collar twist along seam `k` (omitting the opposite cuff `oppCuff k`). -/
def seamLocalTwist (w : ℝ) (α : ι → Fin 3 → ℝ) (p : ι) (k : Fin 3) : ℍ ≃ₜ ℍ :=
  match k with
  | ⟨0, _⟩ => (P.cuffTwist w α p false 0).trans (P.cuffTwist w α p false 1)
  | ⟨1, _⟩ => (P.cuffTwist w α p false 1).trans (P.cuffTwist w α p false 2)
  | ⟨2, _⟩ => (P.cuffTwist w α p false 0).trans (P.cuffTwist w α p false 2)

/-- Unfolding lemma for `PantsDecomposition.seamLocalTwist`. -/
theorem seamLocalTwist_def (w : ℝ) (α : ι → Fin 3 → ℝ) (p : ι) (k : Fin 3) :
    P.seamLocalTwist w α p k =
      match k with
      | ⟨0, _⟩ => (P.cuffTwist w α p false 0).trans (P.cuffTwist w α p false 1)
      | ⟨1, _⟩ => (P.cuffTwist w α p false 1).trans (P.cuffTwist w α p false 2)
      | ⟨2, _⟩ => (P.cuffTwist w α p false 0).trans (P.cuffTwist w α p false 2) := by rfl

/-- Distinct cuff axes of tile `(p, b)` are separated by at least `2 * w`. -/
theorem dist_ge_of_isCollarWidth {w : ℝ} (hw : P.IsCollarWidth w) (p : ι) (b : Bool)
    {s₁ s₂ : Fin 3} (hne : s₁ ≠ s₂) {z₁ z₂ : ℍ}
    (hz₁ : z₁ ∈ Set.range (geodesicLine ((P.cuffBase p s₁ b : PSL(2, ℝ)) * P.axis p s₁)))
    (hz₂ : z₂ ∈ Set.range (geodesicLine ((P.cuffBase p s₂ b : PSL(2, ℝ)) * P.axis p s₂))) :
    2 * w ≤ dist z₁ z₂ := by
  cases b
  · simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, Subgroup.coe_one,
      one_mul] at hz₁ hz₂
    exact hw.2.1 p s₁ s₂ hne z₁ hz₁ z₂ hz₂
  · have hmem : ∀ (s : Fin 3) (z : ℍ),
        z ∈ Set.range (geodesicLine ((P.cuffBase p s true : PSL(2, ℝ)) * P.axis p s)) →
        geodesicReflection (P.seam p) z ∈ Set.range (geodesicLine (P.axis p s)) := by
      intro s z hz
      have h0 : Metric.infDist z
          (Set.range (geodesicLine ((P.cuffBase p s true : PSL(2, ℝ)) * P.axis p s))) = 0 :=
        Metric.infDist_zero_of_mem hz
      have h1 := P.infDist_geodesicReflection_cuffBase_axis p s (geodesicReflection (P.seam p) z)
      rw [geodesicReflection_geodesicReflection] at h1
      have h2 : Metric.infDist (geodesicReflection (P.seam p) z)
          (Set.range (geodesicLine (P.axis p s))) = 0 := h1.symm.trans h0
      have hcl : IsClosed (Set.range (geodesicLine (P.axis p s))) :=
        (isometry_geodesicLine _).isClosedEmbedding.isClosed_range
      exact (hcl.mem_iff_infDist_zero (Set.range_nonempty _)).2 h2
    have hdist : dist z₁ z₂ =
        dist (geodesicReflection (P.seam p) z₁) (geodesicReflection (P.seam p) z₂) :=
      ((geodesicReflection (P.seam p)).dist_eq z₁ z₂).symm
    rw [hdist]
    exact hw.2.1 p s₁ s₂ hne _ (hmem s₁ z₁ hz₁) _ (hmem s₂ z₂ hz₂)

/-- If a point is at distance `< w` from cuff axis `s` of tile `(p, b)`, then it is at distance
`≥ w` from every other cuff axis `s' ≠ s` of tile `(p, b)`. -/
theorem le_infDist_other_cuff {w : ℝ} (hw : P.IsCollarWidth w) (p : ι) (b : Bool)
    {s s' : Fin 3} (hne : s ≠ s') {z : ℍ}
    (hz : Metric.infDist z
      (Set.range (geodesicLine ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s))) < w) :
    w ≤ Metric.infDist z
      (Set.range (geodesicLine ((P.cuffBase p s' b : PSL(2, ℝ)) * P.axis p s'))) := by
  have hex : ∃ z₁ ∈ Set.range (geodesicLine ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s)),
      dist z z₁ < w :=
    (Metric.infDist_lt_iff (Set.range_nonempty _)).1 hz
  obtain ⟨z₁, hz₁, hdz₁⟩ := hex
  refine (Metric.le_infDist (Set.range_nonempty _)).2 fun z₂ hz₂ ↦ ?_
  have hsep := P.dist_ge_of_isCollarWidth hw p b hne hz₁ hz₂
  have htri := dist_triangle z₁ z z₂
  rw [dist_comm z₁ z] at htri
  linarith

/-- Whenever `infDist z (cuff s') ≥ w`, the twist `cuffTwist w α p b s'` fixes `z`. -/
theorem cuffTwist_eq_self_of_le_infDist {w : ℝ} (hw : 0 < w) (α : ι → Fin 3 → ℝ)
    (p : ι) (b : Bool) (s : Fin 3) {z : ℍ}
    (hz : w ≤ Metric.infDist z
      (Set.range (geodesicLine ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s)))) :
    P.cuffTwist w α p b s z = z :=
  symmCollarTwist_eq_self_of_le_infDist _ hw _ hz

/-- Action of a deck element `g_ref * (gen p s)^n * (cuffBase p s b)⁻¹` conjugates
`cuffTwist w α p b s` to `symmCollarTwist (g_ref * axis p s) w (α p s)`. -/
theorem smul_cuffTwist_eq (w : ℝ) (α : ι → Fin 3 → ℝ) (g_ref : Γ) (p : ι) (s : Fin 3)
    (b : Bool) (n : ℤ) (z : ℍ) :
    ((g_ref * (P.gen p s) ^ n * (P.cuffBase p s b)⁻¹ : Γ) : PSL(2, ℝ)) •
        P.cuffTwist w α p b s z =
      symmCollarTwist ((g_ref : PSL(2, ℝ)) * P.axis p s) w (α p s)
        (((g_ref * (P.gen p s) ^ n * (P.cuffBase p s b)⁻¹ : Γ) : PSL(2, ℝ)) • z) := by
  set h : PSL(2, ℝ) := ((g_ref * (P.gen p s) ^ n * (P.cuffBase p s b)⁻¹ : Γ) : PSL(2, ℝ))
  have h1 : h • P.cuffTwist w α p b s z =
      symmCollarTwist (h * ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s)) w (α p s) (h • z) := by
    have := symmCollarTwist_mul_left h ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s) w (α p s)
      (h • z)
    simpa [cuffTwist_def] using this
  rw [h1]
  set τ := translationLength (P.isHyperbolic p s)
  have hgen_conj : (P.gen p s : PSL(2, ℝ)) =
      P.axis p s * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) * (P.axis p s)⁻¹ := by
    rw [P.axis_def]; exact eq_conj_dilation_translationLength (P.isHyperbolic p s)
  have hpow : (((P.gen p s) ^ n : Γ) : PSL(2, ℝ)) * P.axis p s =
      P.axis p s * ((dilation (n * τ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hstep : ∀ m : ℤ, (((P.gen p s) ^ m : Γ) : PSL(2, ℝ)) =
        P.axis p s * ((dilation (m * τ) : SL(2, ℝ)) : PSL(2, ℝ)) * (P.axis p s)⁻¹ := by
      intro m
      induction m using Int.induction_on with
      | zero => simp [dilation_zero]
      | succ k ih =>
        rw [zpow_add, zpow_one, Subgroup.coe_mul, ih, hgen_conj]
        have hadd : ((dilation ((k : ℝ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) =
            ((dilation (((k : ℤ) + 1 : ℤ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [← QuotientGroup.mk_mul, ← dilation_add]
          congr 2; push_cast; ring
        simp only [mul_assoc, inv_mul_cancel_left]
        rw [← mul_assoc ((dilation _ : SL(2, ℝ)) : PSL(2, ℝ)) ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))]
        simpa using congrArg (fun x ↦ P.axis p s * (x * (P.axis p s)⁻¹)) hadd
      | pred k ih =>
        rw [zpow_sub, zpow_one, Subgroup.coe_mul, ih]
        have hinv : (((P.gen p s : Γ)⁻¹ : Γ) : PSL(2, ℝ)) =
            P.axis p s * ((dilation (-τ) : SL(2, ℝ)) : PSL(2, ℝ)) * (P.axis p s)⁻¹ := by
          have hmul : ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation (-τ) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
            rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
              QuotientGroup.mk_one]
          have hd := (eq_inv_of_mul_eq_one_right hmul).symm
          simpa [mul_inv_rev, mul_assoc, hd] using congrArg Inv.inv hgen_conj
        rw [hinv]
        have hadd : ((dilation ((-(k : ℤ) : ℤ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((dilation (-τ) : SL(2, ℝ)) : PSL(2, ℝ)) =
            ((dilation (((-(k : ℤ) - 1 : ℤ) : ℝ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [← QuotientGroup.mk_mul, ← dilation_add]
          congr 2; push_cast; ring
        simp only [mul_assoc, inv_mul_cancel_left]
        rw [← mul_assoc ((dilation _ : SL(2, ℝ)) : PSL(2, ℝ))
          ((dilation (-τ) : SL(2, ℝ)) : PSL(2, ℝ))]
        simpa using congrArg (fun x ↦ P.axis p s * (x * (P.axis p s)⁻¹)) hadd
    rw [hstep n]; group
  have haxis : h * ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s) =
      (g_ref : PSL(2, ℝ)) * P.axis p s * ((dilation (n * τ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    simp only [h, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
    rw [hpow]
  rw [haxis, symmCollarTwist_mul_dilation]

/-- **Local collapse near a cuff**: whenever `infDist y (P.axis p s) < w`, `pantsCollarTwist`
collapses to the single cuff twist `cuffTwist w α p b s` on both `b = false` and `b = true`. -/
theorem pantsCollarTwist_cuff_collapse {w : ℝ} (hw : P.IsCollarWidth w) (α : ι → Fin 3 → ℝ)
    (p : ι) (b : Bool) (s : Fin 3) {y : ℍ}
    (hy : Metric.infDist y (Set.range (geodesicLine (P.axis p s))) < w) :
    let y' := if b then geodesicReflection (P.seam p) y else y
    P.pantsCollarTwist w α p b y' = P.cuffTwist w α p b s y' := by
  dsimp only
  set y' := if b then geodesicReflection (P.seam p) y else y
  have hy'_s : Metric.infDist y'
      (Set.range (geodesicLine ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s))) < w := by
    cases b
    · simpa [y', cuffBase_def] using hy
    · dsimp only [y']; rw [ite_eq_left rfl, P.infDist_geodesicReflection_cuffBase_axis p s y]
      exact hy
  have hfix : ∀ s' : Fin 3, s' ≠ s → P.cuffTwist w α p b s' y' = y' := fun s' hne ↦
    P.cuffTwist_eq_self_of_le_infDist hw.1 α p b s'
      (P.le_infDist_other_cuff hw p b hne.symm hy'_s)
  have hfix_after : ∀ s₁ : Fin 3, s₁ ≠ s →
      P.cuffTwist w α p b s₁ (P.cuffTwist w α p b s y') = P.cuffTwist w α p b s y' := by
    intro s₁ hne1
    have hinf : Metric.infDist (P.cuffTwist w α p b s y')
        (Set.range (geodesicLine ((P.cuffBase p s b : PSL(2, ℝ)) * P.axis p s))) < w := by
      rw [cuffTwist_def, infDist_symmCollarTwist]; exact hy'_s
    exact P.cuffTwist_eq_self_of_le_infDist hw.1 α p b s₁
      (P.le_infDist_other_cuff hw p b hne1.symm hinf)
  rw [pantsCollarTwist_def, Homeomorph.trans_apply, Homeomorph.trans_apply]
  rcases fin3_cases s with rfl | rfl | rfl
  · rw [hfix_after 1 (by decide), hfix_after 2 (by decide)]
  · rw [hfix 0 (by decide), hfix_after 2 (by decide)]
  · rw [hfix 0 (by decide), hfix 1 (by decide)]

/-- **Local collapse near a seam**: whenever `infDist y (P.axis p (oppCuff k)) ≥ w`, both
`pantsCollarTwist w α p false y` and `(P.seamShift p k) • pantsCollarTwist w α p true (R_{seam} y)`
collapse to the single two-cuff homeomorphism `P.seamLocalTwist w α p k`. -/
theorem pantsCollarTwist_seam_collapse {w : ℝ} (hw : P.IsCollarWidth w) (α : ι → Fin 3 → ℝ)
    (p : ι) (k : Fin 3) {y : ℍ}
    (hy : w ≤ Metric.infDist y (Set.range (geodesicLine (P.axis p (oppCuff k))))) :
    P.pantsCollarTwist w α p false y = P.seamLocalTwist w α p k y ∧
    (P.seamShift p k : PSL(2, ℝ)) •
        P.pantsCollarTwist w α p true (geodesicReflection (P.seam p) y) =
      P.seamLocalTwist w α p k (geodesicReflection (P.seamAxis p k) y) := by
  have hinf_pres : ∀ (b : Bool) (s₁ s₂ : Fin 3), s₁ ≠ s₂ → ∀ z : ℍ,
      w ≤ Metric.infDist z
        (Set.range (geodesicLine ((P.cuffBase p s₁ b : PSL(2, ℝ)) * P.axis p s₁))) →
      w ≤ Metric.infDist (P.cuffTwist w α p b s₂ z)
        (Set.range (geodesicLine ((P.cuffBase p s₁ b : PSL(2, ℝ)) * P.axis p s₁))) := by
    intro b s₁ s₂ hne z hz
    by_cases hlt : Metric.infDist z
        (Set.range (geodesicLine ((P.cuffBase p s₂ b : PSL(2, ℝ)) * P.axis p s₂))) < w
    · have hlt' : Metric.infDist (P.cuffTwist w α p b s₂ z)
          (Set.range (geodesicLine ((P.cuffBase p s₂ b : PSL(2, ℝ)) * P.axis p s₂))) < w := by
        rw [cuffTwist_def, infDist_symmCollarTwist]; exact hlt
      exact P.le_infDist_other_cuff hw p b hne.symm hlt'
    · push Not at hlt
      rw [P.cuffTwist_eq_self_of_le_infDist hw.1 α p b s₂ hlt]; exact hz
  have hy_true : w ≤ Metric.infDist (geodesicReflection (P.seam p) y)
      (Set.range (geodesicLine ((P.cuffBase p (oppCuff k) true : PSL(2, ℝ)) *
        P.axis p (oppCuff k)))) := by
    rwa [P.infDist_geodesicReflection_cuffBase_axis p (oppCuff k) y]
  have hy_false : w ≤ Metric.infDist y
      (Set.range (geodesicLine ((P.cuffBase p (oppCuff k) false : PSL(2, ℝ)) *
        P.axis p (oppCuff k)))) := by
    simpa [cuffBase_def] using hy
  have hconj_cuff : ∀ (s : Fin 3) (h : Γ) (n : ℤ),
      h * P.cuffBase p s true = (P.gen p s) ^ n →
      ∀ z : ℍ, (h : PSL(2, ℝ)) • P.cuffTwist w α p true s z =
        P.cuffTwist w α p false s ((h : PSL(2, ℝ)) • z) := by
    intro s h n hh z
    have hh' : h = 1 * (P.gen p s) ^ n * (P.cuffBase p s true)⁻¹ := by
      rw [one_mul, ← hh]; group
    rw [hh', P.smul_cuffTwist_eq w α 1 p s true n z]
    simp [cuffTwist_def, cuffBase_def]
  rcases fin3_cases k with rfl | rfl | rfl
  · constructor
    · rw [pantsCollarTwist_def, seamLocalTwist_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
        Homeomorph.trans_apply]
      have h2 := hinf_pres false 2 1 (by decide) (P.cuffTwist w α p false 0 y)
        (hinf_pres false 2 0 (by decide) y hy_false)
      exact P.cuffTwist_eq_self_of_le_infDist hw.1 α p false 2 h2
    · rw [pantsCollarTwist_def, seamLocalTwist_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
        Homeomorph.trans_apply, seamShift_def, Subgroup.coe_one, one_smul, seamAxis_zero]
      have h2 := hinf_pres true 2 1 (by decide)
        (P.cuffTwist w α p true 0 (geodesicReflection (P.seam p) y))
        (hinf_pres true 2 0 (by decide) _ hy_true)
      rw [P.cuffTwist_eq_self_of_le_infDist hw.1 α p true 2 h2]
      simp [cuffTwist_def, cuffBase_def]
  · constructor
    · rw [pantsCollarTwist_def, seamLocalTwist_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
        Homeomorph.trans_apply]
      rw [P.cuffTwist_eq_self_of_le_infDist hw.1 α p false 0 hy_false]
    · rw [pantsCollarTwist_def, seamLocalTwist_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
        Homeomorph.trans_apply, P.cuffTwist_eq_self_of_le_infDist hw.1 α p true 0 hy_true]
      have h1_rel : P.seamShift p 1 * P.cuffBase p 1 true = (P.gen p 1) ^ (1 : ℤ) := by
        simp [seamShift_def, cuffBase_def]
      have h2_rel : P.seamShift p 1 * P.cuffBase p 2 true = (P.gen p 2) ^ (-1 : ℤ) := by
        simp only [seamShift_def, cuffBase_def, and_self, ↓reduceIte, zpow_neg_one]
        have hm := P.mul_eq_one p
        calc P.gen p 1 * P.gen p 0
            = (P.gen p 2)⁻¹ * (P.gen p 2 * P.gen p 1 * P.gen p 0) := by group
          _ = (P.gen p 2)⁻¹ * 1 := by rw [hm]
          _ = (P.gen p 2)⁻¹ := mul_one _
      rw [hconj_cuff 2 (P.seamShift p 1) (-1) h2_rel,
        hconj_cuff 1 (P.seamShift p 1) 1 h1_rel, P.seamShift_smul_geodesicReflection p 1 y]
  · constructor
    · rw [pantsCollarTwist_def, seamLocalTwist_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
        Homeomorph.trans_apply]
      have h1 := hinf_pres false 1 0 (by decide) y hy_false
      rw [P.cuffTwist_eq_self_of_le_infDist hw.1 α p false 1 h1]
    · rw [pantsCollarTwist_def, seamLocalTwist_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
        Homeomorph.trans_apply]
      have h1 := hinf_pres true 1 0 (by decide) _ hy_true
      rw [P.cuffTwist_eq_self_of_le_infDist hw.1 α p true 1 h1]
      have h0_rel : P.seamShift p 2 * P.cuffBase p 0 true = (P.gen p 0) ^ (-1 : ℤ) := by
        simp [seamShift_def, cuffBase_def]
      have h2_rel : P.seamShift p 2 * P.cuffBase p 2 true = (P.gen p 2) ^ (0 : ℤ) := by
        simp [seamShift_def, cuffBase_def]
      rw [hconj_cuff 2 (P.seamShift p 2) 0 h2_rel,
        hconj_cuff 0 (P.seamShift p 2) (-1) h0_rel, P.seamShift_smul_geodesicReflection p 2 y]

end PantsDecomposition

end

end

end TauCeti.UpperHalfPlane
