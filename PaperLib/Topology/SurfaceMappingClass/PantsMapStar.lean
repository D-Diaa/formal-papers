module

public import PaperLib.Topology.SurfaceMappingClass.PantsCollarTwist

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides

/-!
# Pants Decomposition Pushforwards and Cuff-Side Star Dichotomy

This module establishes the combinatorial and half-plane infrastructure relating a
`PantsDecomposition Γ ι` to its pushforward along a group isomorphism `φ : Γ ≃* Γ'`:

* **Half-plane and side-line utilities**: `PantsDecomposition.smul_closure_leftHalfPlane_eq`,
  `PantsDecomposition.mem_closure_leftHalfPlane_mul_iff`,
  `PantsDecomposition.refl_mem_closure_leftHalfPlane_iff`,
  `PantsDecomposition.mem_side_of_carrier_and_range`,
  `PantsDecomposition.leftHalfPlane_cuffSide`,
  `PantsDecomposition.range_geodesicLine_seamSide`, and
  `PantsDecomposition.gen_zpow_closure_leftHalfPlane`.
* **Pushforward (`PantsDecomposition.map`)**: preserves all partner and gluing combinatorics
  definitionally, with `map_cuffBase` and `map_seamShift`.
* **Explicit cuff-side stars (`PantsDecomposition.cuffStarSide`)**:
  - `mem_cuffInterval_iff`: explicit interval inequalities for `P.cuffInterval`.
  - `cuffStarSide_dichotomy`: every single-side cuff star is either 1 tile at an interior point
    of `cuffSide sq`, or 2 tiles meeting at a vertex of `cuffSide sq ∩ seamSide k`.
  - `starTiles_cuff_union`: exact decomposition of `P.starTiles` at any cuff point into the union
    of the left and right `cuffStarSide`s.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise Real
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane

public section

noncomputable section

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

namespace PantsDecomposition

/-- Left multiplication by `h` maps `closure (leftHalfPlane g)` to
`closure (leftHalfPlane (h * g))`. -/
theorem smul_closure_leftHalfPlane_eq (h g : PSL(2, ℝ)) :
    h • closure (leftHalfPlane g) = closure (leftHalfPlane (h * g)) := by
  have heq : (h • · : ℍ → ℍ) = (Homeomorph.smul h : ℍ ≃ₜ ℍ) := rfl
  change (h • · : ℍ → ℍ) '' closure (leftHalfPlane g) = closure (leftHalfPlane (h * g))
  rw [heq, Homeomorph.image_closure, ← smul_leftHalfPlane h g]; rfl

/-- Membership characterization for `closure (leftHalfPlane (h * g))`. -/
theorem mem_closure_leftHalfPlane_mul_iff (h g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ closure (leftHalfPlane (h * g)) ↔ h⁻¹ • z ∈ closure (leftHalfPlane g) := by
  rw [← smul_closure_leftHalfPlane_eq h g, Set.mem_smul_set_iff_inv_smul_mem]

/-- `geodesicReflection g` exchanges `closure (leftHalfPlane g)` and
`closure (rightHalfPlane g)`. -/
theorem refl_mem_closure_leftHalfPlane_iff (g : PSL(2, ℝ)) (z : ℍ) :
    geodesicReflection g z ∈ closure (leftHalfPlane g) ↔ z ∈ closure (rightHalfPlane g) := by
  have hpre : (geodesicReflection g).toHomeomorph ⁻¹' leftHalfPlane g = rightHalfPlane g := by
    ext u; exact geodesicReflection_mem_leftHalfPlane_iff g u
  have hcl : (geodesicReflection g).toHomeomorph ⁻¹' closure (leftHalfPlane g) =
      closure (rightHalfPlane g) := by
    rw [Homeomorph.preimage_closure, hpre]
  exact Set.ext_iff.1 hcl z

/-- A point of `H.carrier` lying on the supporting geodesic of side `i` lies on `H.side i`. -/
theorem mem_side_of_carrier_and_range {H : CompactConvexPolygon 6} {i : Fin 6} {y : ℍ}
    (hy : y ∈ H.carrier)
    (hr : y ∈ Set.range (geodesicLine (geodesicBetween (H.vertex i) (H.vertex (i + 1))))) :
    y ∈ H.side i := by
  by_contra hnot
  have hleft := mem_leftHalfPlane_side_of_notMem_side H hy hnot
  obtain ⟨t, ht⟩ := hr
  rw [← ht, ← fermiCoord_zero_snd, fermiCoord_mem_leftHalfPlane_iff] at hleft
  exact lt_irrefl 0 hleft

variable {Γ Γ' : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The open left half-plane of cuff side `cuffSide s` equals `leftHalfPlane (P.axis p s)`. -/
theorem leftHalfPlane_cuffSide (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3) :
    leftHalfPlane (geodesicBetween ((P.hex p).vertex (cuffSide s))
        ((P.hex p).vertex (cuffSide s + 1))) = leftHalfPlane (P.axis p s) := by
  obtain ⟨hl0, hl1, hl2⟩ := leftHalfPlane_rightAngledHexagon_cuff (P.isCCW p)
  rcases fin3_cases s with rfl | rfl | rfl
  · simpa [P.hex_def, P.axis_def, cuffSide_def] using hl0
  · simpa [P.hex_def, P.axis_def, cuffSide_def] using hl1
  · simpa [P.hex_def, P.axis_def, cuffSide_def] using hl2

/-- The supporting geodesic line of `seamSide k` has the same range as `P.seamAxis p k`. -/
theorem range_geodesicLine_seamSide (P : PantsDecomposition Γ ι) (p : ι) (k : Fin 3) :
    Set.range (geodesicLine (geodesicBetween ((P.hex p).vertex (seamSide k))
        ((P.hex p).vertex (seamSide k + 1)))) =
      Set.range (geodesicLine (P.seamAxis p k)) := by
  have hsub := P.side_seamSide_subset_range p k
  refine range_geodesicLine_geodesicBetween_of_mem ?_ ?_ ((P.hex p).vertex_ne_vertex_add_one _)
  · exact hsub (by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _)
  · exact hsub (by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _)

/-- Integer powers of `P.gen p s` preserve `closure (leftHalfPlane (P.axis p s))`. -/
theorem gen_zpow_closure_leftHalfPlane (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3)
    (n : ℤ) :
    (((P.gen p s) ^ n : Γ) : PSL(2, ℝ)) • closure (leftHalfPlane (P.axis p s)) =
      closure (leftHalfPlane (P.axis p s)) := by
  rw [smul_closure_leftHalfPlane_eq]
  set τ := translationLength (P.isHyperbolic p s)
  have hconj : (P.gen p s : PSL(2, ℝ)) =
      P.axis p s * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) * (P.axis p s)⁻¹ := by
    rw [P.axis_def]; exact eq_conj_dilation_translationLength (P.isHyperbolic p s)
  have hstep : ∀ m : ℤ, (((P.gen p s) ^ m : Γ) : PSL(2, ℝ)) =
      P.axis p s * ((dilation (m * τ) : SL(2, ℝ)) : PSL(2, ℝ)) * (P.axis p s)⁻¹ := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [dilation_zero]
    | succ k ih =>
      rw [zpow_add, zpow_one, Subgroup.coe_mul, ih, hconj]
      have hadd : ((dilation ((k : ℝ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) =
          ((dilation (((k : ℤ) + 1 : ℤ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← QuotientGroup.mk_mul, ← dilation_add]; congr 2; push_cast; ring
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
        simpa [mul_inv_rev, mul_assoc, (eq_inv_of_mul_eq_one_right hmul).symm] using
          congrArg Inv.inv hconj
      rw [hinv]
      have hadd : ((dilation ((-(k : ℤ) : ℤ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((dilation (-τ) : SL(2, ℝ)) : PSL(2, ℝ)) =
          ((dilation (((-(k : ℤ) - 1 : ℤ) : ℝ) * τ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← QuotientGroup.mk_mul, ← dilation_add]; congr 2; push_cast; ring
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc ((dilation _ : SL(2, ℝ)) : PSL(2, ℝ))
        ((dilation (-τ) : SL(2, ℝ)) : PSL(2, ℝ))]
      simpa using congrArg (fun x ↦ P.axis p s * (x * (P.axis p s)⁻¹)) hadd
  have hpow : (((P.gen p s) ^ n : Γ) : PSL(2, ℝ)) * P.axis p s =
      P.axis p s * ((dilation (n * τ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [hstep n]; group
  rw [hpow, leftHalfPlane_mul_dilation]

/-! ### 1. Pushforward of `PantsDecomposition` -/

/-- Pushforward of `P : PantsDecomposition Γ ι` along `φ : Γ ≃* Γ'` preserving hyperbolicity and
counterclockwise inward triples. -/
def map (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2))) :
    PantsDecomposition Γ' ι where
  gen p s := φ (P.gen p s)
  isHyperbolic := hhyp
  mul_eq_one p := by rw [← map_mul, ← map_mul, P.mul_eq_one p, map_one]
  isCCW := hccw
  partner := P.partner
  partnerSlot := P.partnerSlot
  glueElt p s := φ (P.glueElt p s)
  partner_partner := P.partner_partner
  partnerSlot_partner := P.partnerSlot_partner
  glueElt_partner p s := by rw [P.glueElt_partner p s, map_inv]
  glueElt_conj_gen p s := by rw [← map_inv, ← map_mul, ← map_mul, P.glueElt_conj_gen p s, map_inv]
  connected γ' p q := by
    have hconn := P.connected (φ.symm γ') p q
    have hpush : ∀ a b : Γ × ι,
        Relation.EqvGen
          (fun x y : Γ × ι ↦
            (∃ s : Fin 3, y = (x.1 * P.gen x.2 s, x.2)) ∨
            (∃ s : Fin 3, y = (x.1 * P.glueElt x.2 s, P.partner x.2 s))) a b →
        Relation.EqvGen
          (fun x y : Γ' × ι ↦
            (∃ s : Fin 3, y = (x.1 * φ (P.gen x.2 s), x.2)) ∨
            (∃ s : Fin 3, y = (x.1 * φ (P.glueElt x.2 s), P.partner x.2 s)))
          (φ a.1, a.2) (φ b.1, b.2) := by
      intro a b h
      induction h with
      | rel x y hxy =>
        apply Relation.EqvGen.rel
        rcases hxy with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact Or.inl ⟨s, by simp⟩
        · exact Or.inr ⟨s, by simp⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    simpa using hpush (1, p) (φ.symm γ', q) hconn

/-- `gen` of `P.map φ hhyp hccw` is `φ (P.gen p s)`. -/
theorem map_gen (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) :
    (P.map φ hhyp hccw).gen p s = φ (P.gen p s) := by rfl

/-- `partner` of `P.map φ hhyp hccw` equals `P.partner`. -/
theorem map_partner (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) :
    (P.map φ hhyp hccw).partner p s = P.partner p s := by rfl

/-- `partnerSlot` of `P.map φ hhyp hccw` equals `P.partnerSlot`. -/
theorem map_partnerSlot (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) :
    (P.map φ hhyp hccw).partnerSlot p s = P.partnerSlot p s := by rfl

/-- `glueElt` of `P.map φ hhyp hccw` is `φ (P.glueElt p s)`. -/
theorem map_glueElt (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) :
    (P.map φ hhyp hccw).glueElt p s = φ (P.glueElt p s) := by rfl

/-- Pushing forward along `MulEquiv.refl Γ` recovers `P`. -/
theorem map_refl (P : PantsDecomposition Γ ι) :
    P.map (MulEquiv.refl Γ) P.isHyperbolic P.isCCW = P := by
  cases P; rfl

/-- `cuffBase` of `P.map φ hhyp hccw` is `φ` of `P.cuffBase`. -/
theorem map_cuffBase (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) (b : Bool) :
    (P.map φ hhyp hccw).cuffBase p s b = φ (P.cuffBase p s b) := by
  simp only [cuffBase_def]
  split_ifs <;> simp [map]

/-- `seamShift` of `P.map φ hhyp hccw` is `φ` of `P.seamShift`. -/
theorem map_seamShift (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (k : Fin 3) :
    (P.map φ hhyp hccw).seamShift p k = φ (P.seamShift p k) := by
  rcases fin3_cases k with rfl | rfl | rfl <;> simp [seamShift_def, map]

/-! ### 2. Explicit Cuff-Side Stars and Dichotomy -/

/-- The explicit set of tile indices `(g_ref * (gen q sq)^n * (cuffBase q sq b)⁻¹, q, b)` on the
`(g_ref, q, sq)` side of a cuff axis hitting parameter `w₀ : ℝ`. -/
def cuffStarSide (P : PantsDecomposition Γ ι) (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) :
    Set (Γ × ι × Bool) :=
  {idx | ∃ (n : ℤ) (b : Bool), w₀ ∈ P.cuffInterval q sq b n ∧
    idx = (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b)}

/-- Unfolding lemma for `PantsDecomposition.cuffStarSide`. -/
theorem mem_cuffStarSide_iff (P : PantsDecomposition Γ ι) (g_ref : Γ) (q : ι) (sq : Fin 3)
    (w₀ : ℝ) (idx : Γ × ι × Bool) :
    idx ∈ P.cuffStarSide g_ref q sq w₀ ↔
      ∃ (n : ℤ) (b : Bool), w₀ ∈ P.cuffInterval q sq b n ∧
        idx = (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b) := by rfl

/-- Explicit membership characterization for `P.cuffInterval q sq b n` via
`P.exists_mem_cuffSide_sourceMap_iff`. -/
theorem mem_cuffInterval_iff (P : PantsDecomposition Γ ι) (q : ι) (sq : Fin 3) (b : Bool)
    (n : ℤ) (u : ℝ) :
    u ∈ P.cuffInterval q sq b n ↔
      let t₀ := P.cuffOrigin q sq
      let τ := translationLength (P.isHyperbolic q sq)
      match b with
      | false => t₀ + n * τ ≤ u ∧ u ≤ t₀ + τ / 2 + n * τ
      | true =>
        if sq = 1 then t₀ - τ / 2 + n * τ ≤ u ∧ u ≤ t₀ + n * τ
        else t₀ + τ / 2 + n * τ ≤ u ∧ u ≤ t₀ + τ + n * τ := by
  rw [← P.exists_mem_cuffSide_sourceMap_iff 1 q sq b n u]
  set t₀ := P.cuffOrigin q sq
  set τ := translationLength (P.isHyperbolic q sq)
  constructor
  · rintro ⟨x, hx, hsm⟩
    rw [P.side_cuffSide_eq_image q sq] at hx
    obtain ⟨v, ⟨hv0, hv1⟩, hvx⟩ := hx
    cases b
    · rw [P.sourceMap_false] at hsm
      simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
        one_mul, Subgroup.coe_one, one_smul, ← hvx, P.gen_zpow_smul_geodesicLine_axis] at hsm
      have huv := (isometry_geodesicLine (P.axis q sq)).injective hsm
      exact ⟨by linarith, by linarith⟩
    · rw [P.sourceMap_true, one_mul, Subgroup.coe_mul, mul_smul, ← hvx, Subgroup.coe_one,
        one_smul] at hsm
      have hcb : (((P.cuffBase q sq true)⁻¹ : Γ) : PSL(2, ℝ)) =
          ((P.cuffBase q sq true : PSL(2, ℝ)))⁻¹ := rfl
      rw [hcb, P.sourceMap_cuffSide_true q sq v, P.gen_zpow_smul_geodesicLine_axis] at hsm
      have huv := (isometry_geodesicLine (P.axis q sq)).injective hsm
      split_ifs at huv ⊢ with hs1
      · subst hs1; exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  · intro hu
    cases b
    · rcases hu with ⟨hu0, hu1⟩
      have hx : geodesicLine (P.axis q sq) (u - n * τ) ∈ (P.hex q).side (cuffSide sq) := by
        rw [P.side_cuffSide_eq_image q sq]; exact ⟨u - n * τ, ⟨by linarith, by linarith⟩, rfl⟩
      refine ⟨⟨_, (P.hex q).side_subset_carrier _ hx⟩, hx, ?_⟩
      rw [P.sourceMap_false]
      simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
        one_mul, Subgroup.coe_one, one_smul, P.gen_zpow_smul_geodesicLine_axis]
      congr 1; ring
    · split_ifs at hu with hs1
      · subst hs1
        rcases hu with ⟨hu0, hu1⟩
        set v := 2 * t₀ - (u - n * τ)
        have hx : geodesicLine (P.axis q 1) v ∈ (P.hex q).side (cuffSide 1) := by
          rw [P.side_cuffSide_eq_image q 1]; exact ⟨v, ⟨by linarith, by linarith⟩, rfl⟩
        refine ⟨⟨_, (P.hex q).side_subset_carrier _ hx⟩, hx, ?_⟩
        rw [P.sourceMap_true, one_mul, Subgroup.coe_mul, mul_smul, Subgroup.coe_one, one_smul]
        have hcb : (((P.cuffBase q 1 true)⁻¹ : Γ) : PSL(2, ℝ)) =
            ((P.cuffBase q 1 true : PSL(2, ℝ)))⁻¹ := rfl
        rw [hcb, P.sourceMap_cuffSide_true q 1 v, ite_eq_left rfl,
          P.gen_zpow_smul_geodesicLine_axis]
        congr 1; dsimp only [v]; ring
      · rcases hu with ⟨hu0, hu1⟩
        set v := 2 * t₀ + τ - (u - n * τ)
        have hx : geodesicLine (P.axis q sq) v ∈ (P.hex q).side (cuffSide sq) := by
          rw [P.side_cuffSide_eq_image q sq]; exact ⟨v, ⟨by linarith, by linarith⟩, rfl⟩
        refine ⟨⟨_, (P.hex q).side_subset_carrier _ hx⟩, hx, ?_⟩
        rw [P.sourceMap_true, one_mul, Subgroup.coe_mul, mul_smul, Subgroup.coe_one, one_smul]
        have hcb : (((P.cuffBase q sq true)⁻¹ : Γ) : PSL(2, ℝ)) =
            ((P.cuffBase q sq true : PSL(2, ℝ)))⁻¹ := rfl
        rw [hcb, P.sourceMap_cuffSide_true q sq v, ite_eq_right hs1,
          P.gen_zpow_smul_geodesicLine_axis]
        congr 1; dsimp only [v]; ring

private theorem int_eq_of_interval_overlap' {τ a₁ a₂ b₁ b₂ u : ℝ} (hτ : 0 < τ) {m₁ m₂ : ℤ}
    (h1a : a₁ + m₁ * τ ≤ u) (h1b : u ≤ b₁ + m₁ * τ)
    (h2a : a₂ + m₂ * τ ≤ u) (h2b : u ≤ b₂ + m₂ * τ)
    (hle1 : b₁ - a₂ < τ) (hle2 : b₂ - a₁ < τ) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    nlinarith
  · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
    nlinarith

private theorem cuffStarSide_eq_pair (P : PantsDecomposition Γ ι) (g_ref : Γ) (q : ι)
    (sq : Fin 3) (w₀ : ℝ) {m nT : ℤ} {k : Fin 3}
    (hF : w₀ ∈ P.cuffInterval q sq false m) (hT : w₀ ∈ P.cuffInterval q sq true nT)
    (hshift : g_ref * (P.gen q sq) ^ m * P.seamShift q k =
      g_ref * (P.gen q sq) ^ nT * (P.cuffBase q sq true)⁻¹) :
    P.cuffStarSide g_ref q sq w₀ =
      {(g_ref * (P.gen q sq) ^ m, q, false),
        (g_ref * (P.gen q sq) ^ m * P.seamShift q k, q, true)} := by
  have hτ : 0 < translationLength (P.isHyperbolic q sq) := translationLength_pos _
  ext idx; rw [P.mem_cuffStarSide_iff]
  constructor
  · rintro ⟨n, b, hn, rfl⟩
    cases b
    · rw [P.mem_cuffInterval_iff] at hn hF
      have heq := int_eq_of_interval_overlap' hτ hn.1 hn.2 hF.1 hF.2 (by linarith) (by linarith)
      subst heq; left; simp [cuffBase_def]
    · rw [P.mem_cuffInterval_iff] at hn hT
      have heq : n = nT := by
        dsimp only at hn hT
        split_ifs at hn hT
        · exact int_eq_of_interval_overlap' hτ hn.1 hn.2 hT.1 hT.2 (by linarith) (by linarith)
        · exact int_eq_of_interval_overlap' hτ hn.1 hn.2 hT.1 hT.2 (by linarith) (by linarith)
      subst heq; exact Or.inr (Set.mem_singleton_iff.2 (Prod.ext hshift.symm rfl))
  · rintro (rfl | rfl)
    · exact ⟨m, false, hF, by simp [cuffBase_def]⟩
    · exact ⟨nT, true, hT, by rw [hshift]⟩

/-- **Exact dichotomy for `P.cuffStarSide g_ref q sq w₀`**: either a single tile at an interior
point of `cuffSide sq`, or a two-tile pair meeting at a vertex of `cuffSide sq ∩ seamSide k`. -/
theorem cuffStarSide_dichotomy (P : PantsDecomposition Γ ι) (g_ref : Γ) (q : ι)
    (sq : Fin 3) (w₀ : ℝ) :
    (∃ (n : ℤ) (b : Bool) (x₀ : (P.hex q).carrier),
      P.cuffStarSide g_ref q sq w₀ =
        {(g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b)} ∧
      (x₀ : ℍ) ∈ (P.hex q).side (cuffSide sq) ∧
      (∀ j : Fin 6, j ≠ cuffSide sq → (x₀ : ℍ) ∉ (P.hex q).side j) ∧
      P.sourceMap ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x₀⟩ =
        (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) ∨
    (∃ (nF nT : ℤ) (k : Fin 3) (x₀ : (P.hex q).carrier),
      g_ref * (P.gen q sq) ^ nF * P.seamShift q k =
        g_ref * (P.gen q sq) ^ nT * (P.cuffBase q sq true)⁻¹ ∧
      P.cuffStarSide g_ref q sq w₀ =
        {(g_ref * (P.gen q sq) ^ nF, q, false),
          (g_ref * (P.gen q sq) ^ nF * P.seamShift q k, q, true)} ∧
      (x₀ : ℍ) ∈ (P.hex q).side (cuffSide sq) ∧
      (x₀ : ℍ) ∈ (P.hex q).side (seamSide k) ∧
      (∀ j : Fin 6, j ≠ cuffSide sq → j ≠ seamSide k → (x₀ : ℍ) ∉ (P.hex q).side j) ∧
      P.sourceMap ⟨g_ref * (P.gen q sq) ^ nF, q, false, x₀⟩ =
        (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) := by
  set t₀ := P.cuffOrigin q sq
  set τ := translationLength (P.isHyperbolic q sq)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic q sq)
  set m : ℤ := ⌊(w₀ - t₀) / τ⌋
  set r : ℝ := w₀ - t₀ - m * τ
  have hr0 : 0 ≤ r := by
    have hfl : (m : ℝ) * τ ≤ w₀ - t₀ := (le_div_iff₀ hτ).1 (Int.floor_le _)
    dsimp only [r]; linarith
  have hr1 : r < τ := by
    have hfl : w₀ - t₀ < ((m : ℝ) + 1) * τ := (div_lt_iff₀ hτ).1 (Int.lt_floor_add_one _)
    dsimp only [r]; linarith
  have hw₀_eq : w₀ = t₀ + r + m * τ := by dsimp only [r]; ring
  have hopen_only : ∀ v : ℝ, t₀ < v → v < t₀ + τ / 2 →
      ∀ j : Fin 6, j ≠ cuffSide sq → geodesicLine (P.axis q sq) v ∉ (P.hex q).side j := by
    intro v hv0 hv1 j hj hmem
    have hcs : geodesicLine (P.axis q sq) v ∈ (P.hex q).side (cuffSide sq) := by
      rw [P.side_cuffSide_eq_image q sq]; exact ⟨v, ⟨hv0.le, hv1.le⟩, rfl⟩
    have hne_start : (P.hex q).vertex (cuffSide sq) ≠ geodesicLine (P.axis q sq) v := by
      rw [P.vertex_cuffSide_start q sq]
      exact fun heq ↦ hv0.ne ((isometry_geodesicLine _).injective heq)
    have hne_end : (P.hex q).vertex (cuffSide sq + 1) ≠ geodesicLine (P.axis q sq) v := by
      rw [P.vertex_cuffSide_end q sq]
      exact fun heq ↦ hv1.ne' ((isometry_geodesicLine _).injective heq)
    have h := (P.hex q).toConvexPolygon.eq_of_mem_side_of_mem_side (i := cuffSide sq) (k := j)
      (by simpa using hcs)
      (by simpa [(P.hex q).vertex_toConvexPolygon] using hne_start)
      (by simpa [(P.hex q).vertex_toConvexPolygon] using hne_end)
      (by simpa using hmem)
    exact hj h.symm
  have hvtx_only : ∀ (i₀ j : Fin 6), j ≠ i₀ → j ≠ i₀ - 1 →
      (P.hex q).vertex i₀ ∉ (P.hex q).side j := by
    intro i₀ j hj1 hj2 hmem
    have h_on_i : (P.hex q).vertex i₀ ∈ (P.hex q).side i₀ := by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
    have h_on_prev : (P.hex q).vertex i₀ ∈ (P.hex q).side (i₀ - 1) := by
      rw [CompactConvexPolygon.side_def, sub_add_cancel]
      exact UpperHalfPlane.right_mem_geodesicSegment _ _
    have hne2 : i₀ ≠ j + 1 := fun h ↦ hj2 (by rw [h, add_sub_cancel_right])
    have hne3 : i₀ + 1 ≠ j := by
      intro h
      have hdisj := disjoint_nonadjacent_side (P.hex q) (i := i₀ - 1) (j := j)
        (by rw [← h]; fin_cases i₀ <;> decide)
        (by rw [← h]; fin_cases i₀ <;> decide)
        (by rw [← h]; fin_cases i₀ <;> decide)
      exact Set.disjoint_left.1 hdisj h_on_prev hmem
    have hdisj := disjoint_nonadjacent_side (P.hex q) (i := i₀) (j := j) hj1.symm hne2 hne3
    exact Set.disjoint_left.1 hdisj h_on_i hmem
  by_cases hr_eq0 : r = 0
  · right
    have hw_m : w₀ = t₀ + m * τ := by linarith
    have hv_mem : (P.hex q).vertex (cuffSide sq) ∈ (P.hex q).side (cuffSide sq) := by
      rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.left_mem_geodesicSegment _ _
    let x₀ : (P.hex q).carrier := ⟨(P.hex q).vertex (cuffSide sq), (P.hex q).vertex_mem_carrier _⟩
    have hx₀_sm : P.sourceMap ⟨g_ref * (P.gen q sq) ^ m, q, false, x₀⟩ =
        (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ := by
      rw [P.sourceMap_false, Subgroup.coe_mul, mul_smul]
      change (g_ref : PSL(2, ℝ)) • (((P.gen q sq) ^ m : Γ) : PSL(2, ℝ)) •
        (P.hex q).vertex (cuffSide sq) = _
      rw [P.vertex_cuffSide_start, P.gen_zpow_smul_geodesicLine_axis, ← hw_m]
    have hF_mem : w₀ ∈ P.cuffInterval q sq false m := by
      rw [P.mem_cuffInterval_iff]; exact ⟨by linarith, by linarith⟩
    rcases fin3_cases sq with rfl | rfl | rfl
    · have hT_mem : w₀ ∈ P.cuffInterval q 0 true (m - 1) := by
        rw [P.mem_cuffInterval_iff]; dsimp only; rw [ite_eq_right (by decide)]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hshift : g_ref * (P.gen q 0) ^ m * P.seamShift q 2 =
          g_ref * (P.gen q 0) ^ (m - 1) * (P.cuffBase q 0 true)⁻¹ := by
        simp only [seamShift_def, cuffBase_def]
        rw [zpow_sub, zpow_one, mul_assoc]; simp
      refine ⟨m, m - 1, 2, x₀, hshift, P.cuffStarSide_eq_pair g_ref q 0 w₀ hF_mem hT_mem hshift,
        hv_mem, ?_, fun j hj1 hj2 ↦ ?_, hx₀_sm⟩
      · dsimp only [x₀]; rw [cuffSide_def, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.right_mem_geodesicSegment _ _
      · dsimp only [x₀]; rw [cuffSide_def] at hj1 ⊢; rw [seamSide_def] at hj2
        exact hvtx_only 0 j hj1 (by rwa [show (0 : Fin 6) - 1 = 5 by decide])
    · have hT_mem : w₀ ∈ P.cuffInterval q 1 true m := by
        rw [P.mem_cuffInterval_iff]; dsimp only; rw [ite_eq_left rfl]
        exact ⟨by linarith, by linarith⟩
      have hshift : g_ref * (P.gen q 1) ^ m * P.seamShift q 0 =
          g_ref * (P.gen q 1) ^ m * (P.cuffBase q 1 true)⁻¹ := by
        simp [seamShift_def, cuffBase_def]
      refine ⟨m, m, 0, x₀, hshift, P.cuffStarSide_eq_pair g_ref q 1 w₀ hF_mem hT_mem hshift,
        hv_mem, ?_, fun j hj1 hj2 ↦ ?_, hx₀_sm⟩
      · dsimp only [x₀]; rw [cuffSide_def, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.right_mem_geodesicSegment _ _
      · dsimp only [x₀]; rw [cuffSide_def] at hj1 ⊢; rw [seamSide_def] at hj2
        exact hvtx_only 2 j hj1 (by simpa using hj2)
    · have hT_mem : w₀ ∈ P.cuffInterval q 2 true (m - 1) := by
        rw [P.mem_cuffInterval_iff]; dsimp only; rw [ite_eq_right (by decide)]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hshift : g_ref * (P.gen q 2) ^ m * P.seamShift q 1 =
          g_ref * (P.gen q 2) ^ (m - 1) * (P.cuffBase q 2 true)⁻¹ := by
        have hrel : (P.gen q 2)⁻¹ * (P.gen q 0)⁻¹ = P.gen q 1 := by
          have hm := P.mul_eq_one q
          calc (P.gen q 2)⁻¹ * (P.gen q 0)⁻¹
              = (P.gen q 2)⁻¹ * (P.gen q 2 * P.gen q 1 * P.gen q 0) * (P.gen q 0)⁻¹ := by
                rw [hm, mul_one]
            _ = P.gen q 1 := by group
        simp only [seamShift_def, cuffBase_def, and_self, ↓reduceIte]
        rw [zpow_sub, zpow_one, ← hrel]; group
      refine ⟨m, m - 1, 1, x₀, hshift, P.cuffStarSide_eq_pair g_ref q 2 w₀ hF_mem hT_mem hshift,
        hv_mem, ?_, fun j hj1 hj2 ↦ ?_, hx₀_sm⟩
      · dsimp only [x₀]; rw [cuffSide_def, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.right_mem_geodesicSegment _ _
      · dsimp only [x₀]; rw [cuffSide_def] at hj1 ⊢; rw [seamSide_def] at hj2
        exact hvtx_only 4 j hj1 (by simpa using hj2)
  · by_cases hr_half : r = τ / 2
    · right
      have hw_m : w₀ = t₀ + τ / 2 + m * τ := by linarith
      have hv_mem : (P.hex q).vertex (cuffSide sq + 1) ∈ (P.hex q).side (cuffSide sq) := by
        rw [CompactConvexPolygon.side_def]; exact UpperHalfPlane.right_mem_geodesicSegment _ _
      let x₀ : (P.hex q).carrier :=
        ⟨(P.hex q).vertex (cuffSide sq + 1), (P.hex q).vertex_mem_carrier _⟩
      have hx₀_sm : P.sourceMap ⟨g_ref * (P.gen q sq) ^ m, q, false, x₀⟩ =
          (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ := by
        rw [P.sourceMap_false, Subgroup.coe_mul, mul_smul]
        change (g_ref : PSL(2, ℝ)) • (((P.gen q sq) ^ m : Γ) : PSL(2, ℝ)) •
          (P.hex q).vertex (cuffSide sq + 1) = _
        rw [P.vertex_cuffSide_end, P.gen_zpow_smul_geodesicLine_axis, ← hw_m]
      have hF_mem : w₀ ∈ P.cuffInterval q sq false m := by
        rw [P.mem_cuffInterval_iff]; exact ⟨by linarith, by linarith⟩
      rcases fin3_cases sq with rfl | rfl | rfl
      · have hT_mem : w₀ ∈ P.cuffInterval q 0 true m := by
          rw [P.mem_cuffInterval_iff]; dsimp only; rw [ite_eq_right (by decide)]
          exact ⟨by linarith, by linarith⟩
        have hshift : g_ref * (P.gen q 0) ^ m * P.seamShift q 0 =
            g_ref * (P.gen q 0) ^ m * (P.cuffBase q 0 true)⁻¹ := by
          simp [seamShift_def, cuffBase_def]
        refine ⟨m, m, 0, x₀, hshift, P.cuffStarSide_eq_pair g_ref q 0 w₀ hF_mem hT_mem hshift,
          hv_mem, ?_, fun j hj1 hj2 ↦ ?_, hx₀_sm⟩
        · dsimp only [x₀]; rw [cuffSide_def, seamSide_def, CompactConvexPolygon.side_def]
          exact UpperHalfPlane.left_mem_geodesicSegment _ _
        · dsimp only [x₀]; rw [cuffSide_def] at hj1 ⊢; rw [seamSide_def] at hj2
          exact hvtx_only 1 j hj2 (by simpa using hj1)
      · have hT_mem : w₀ ∈ P.cuffInterval q 1 true (m + 1) := by
          rw [P.mem_cuffInterval_iff]; dsimp only; rw [ite_eq_left rfl]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hshift : g_ref * (P.gen q 1) ^ m * P.seamShift q 1 =
            g_ref * (P.gen q 1) ^ (m + 1) * (P.cuffBase q 1 true)⁻¹ := by
          simp only [seamShift_def, cuffBase_def]
          rw [zpow_add, zpow_one, mul_assoc]; simp
        refine ⟨m, m + 1, 1, x₀, hshift, P.cuffStarSide_eq_pair g_ref q 1 w₀ hF_mem hT_mem hshift,
          hv_mem, ?_, fun j hj1 hj2 ↦ ?_, hx₀_sm⟩
        · dsimp only [x₀]; rw [cuffSide_def, seamSide_def, CompactConvexPolygon.side_def]
          exact UpperHalfPlane.left_mem_geodesicSegment _ _
        · dsimp only [x₀]; rw [cuffSide_def] at hj1 ⊢; rw [seamSide_def] at hj2
          exact hvtx_only 3 j hj2 (by simpa using hj1)
      · have hT_mem : w₀ ∈ P.cuffInterval q 2 true m := by
          rw [P.mem_cuffInterval_iff]; dsimp only; rw [ite_eq_right (by decide)]
          exact ⟨by linarith, by linarith⟩
        have hshift : g_ref * (P.gen q 2) ^ m * P.seamShift q 2 =
            g_ref * (P.gen q 2) ^ m * (P.cuffBase q 2 true)⁻¹ := by
          simp [seamShift_def, cuffBase_def]
        refine ⟨m, m, 2, x₀, hshift, P.cuffStarSide_eq_pair g_ref q 2 w₀ hF_mem hT_mem hshift,
          hv_mem, ?_, fun j hj1 hj2 ↦ ?_, hx₀_sm⟩
        · dsimp only [x₀]; rw [cuffSide_def, seamSide_def, CompactConvexPolygon.side_def]
          exact UpperHalfPlane.left_mem_geodesicSegment _ _
        · dsimp only [x₀]; rw [cuffSide_def] at hj1 ⊢; rw [seamSide_def] at hj2
          exact hvtx_only 5 j hj2 (by simpa using hj1)
    · left
      rcases lt_or_gt_of_ne hr_half with hr_lt | hr_gt
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq0)
        have hF_mem : w₀ ∈ P.cuffInterval q sq false m := by
          rw [P.mem_cuffInterval_iff]; exact ⟨by linarith, by linarith⟩
        have hx₀_side : geodesicLine (P.axis q sq) (t₀ + r) ∈ (P.hex q).side (cuffSide sq) := by
          rw [P.side_cuffSide_eq_image q sq]; exact ⟨t₀ + r, ⟨by linarith, by linarith⟩, rfl⟩
        let x₀ : (P.hex q).carrier := ⟨_, (P.hex q).side_subset_carrier _ hx₀_side⟩
        refine ⟨m, false, x₀, ?_, hx₀_side, hopen_only (t₀ + r) (by linarith) (by linarith), ?_⟩
        · ext idx; rw [P.mem_cuffStarSide_iff]
          constructor
          · rintro ⟨n, b, hn, rfl⟩
            rw [P.mem_cuffInterval_iff] at hn hF_mem
            cases b
            · have heq := int_eq_of_interval_overlap' hτ hn.1 hn.2 hF_mem.1 hF_mem.2
                (by linarith) (by linarith)
              subst heq; rfl
            · exfalso
              dsimp only at hn
              split_ifs at hn with hs1
              · have h1 : (n : ℝ) ≤ (m : ℝ) := by
                  have : (n : ℝ) < (m : ℝ) + 1 := by nlinarith
                  exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
                nlinarith
              · have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
                  have : (n : ℝ) < (m : ℝ) := by nlinarith
                  exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast this)
                nlinarith
          · rintro rfl; exact ⟨m, false, hF_mem, rfl⟩
        · rw [P.sourceMap_false]
          simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
            Subgroup.coe_mul, mul_smul]
          change (g_ref : PSL(2, ℝ)) • (((P.gen q sq) ^ m : Γ) : PSL(2, ℝ)) •
            geodesicLine (P.axis q sq) (t₀ + r) = _
          rw [P.gen_zpow_smul_geodesicLine_axis, ← hw₀_eq]
      · set nT : ℤ := if sq = 1 then m + 1 else m
        have hT_mem : w₀ ∈ P.cuffInterval q sq true nT := by
          rw [P.mem_cuffInterval_iff]; dsimp only [nT]
          split_ifs with hs1
          · exact ⟨by push_cast; linarith, by push_cast; linarith⟩
          · exact ⟨by linarith, by linarith⟩
        set v : ℝ := t₀ + τ - r
        have hv0 : t₀ < v := by dsimp only [v]; linarith
        have hv1 : v < t₀ + τ / 2 := by dsimp only [v]; linarith
        have hx₀_side : geodesicLine (P.axis q sq) v ∈ (P.hex q).side (cuffSide sq) := by
          rw [P.side_cuffSide_eq_image q sq]; exact ⟨v, ⟨hv0.le, hv1.le⟩, rfl⟩
        let x₀ : (P.hex q).carrier := ⟨_, (P.hex q).side_subset_carrier _ hx₀_side⟩
        refine ⟨nT, true, x₀, ?_, hx₀_side, hopen_only v hv0 hv1, ?_⟩
        · ext idx; rw [P.mem_cuffStarSide_iff]
          constructor
          · rintro ⟨n, b, hn, rfl⟩
            rw [P.mem_cuffInterval_iff] at hn hT_mem
            cases b
            · exfalso
              have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by
                have : (m : ℝ) < (n : ℝ) := by nlinarith [hn.2]
                exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast this)
              nlinarith [hn.1]
            · dsimp only at hn hT_mem
              split_ifs at hn hT_mem
              · have heq := int_eq_of_interval_overlap' hτ hn.1 hn.2 hT_mem.1 hT_mem.2
                  (by linarith) (by linarith)
                subst heq; rfl
              · have heq := int_eq_of_interval_overlap' hτ hn.1 hn.2 hT_mem.1 hT_mem.2
                  (by linarith) (by linarith)
                subst heq; rfl
          · rintro rfl; exact ⟨nT, true, hT_mem, rfl⟩
        · rw [P.sourceMap_true, Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul]
          have hcb : (((P.cuffBase q sq true)⁻¹ : Γ) : PSL(2, ℝ)) =
              ((P.cuffBase q sq true : PSL(2, ℝ)))⁻¹ := rfl
          change (g_ref : PSL(2, ℝ)) • (((P.gen q sq) ^ nT : Γ) : PSL(2, ℝ)) •
            (((P.cuffBase q sq true)⁻¹ : Γ) : PSL(2, ℝ)) •
              geodesicReflection (P.seam q) (geodesicLine (P.axis q sq) v) = _
          rw [hcb, P.sourceMap_cuffSide_true q sq v, P.gen_zpow_smul_geodesicLine_axis]
          congr 2; dsimp only [nT, v]
          split_ifs with hs1
          · subst hs1; push_cast; linarith
          · linarith

private theorem cuffStarSide_step (P : PantsDecomposition Γ ι) (g_ref : Γ) (q : ι) (sq : Fin 3)
    (w₀ : ℝ) (u v : P.Tile) (hu : P.tileIdx u ∈ P.cuffStarSide g_ref q sq w₀)
    (hsm : P.sourceMap u = (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀)
    (hstep : P.TileStep u v ∨ P.TileStep v u) :
    P.tileIdx v ∈ P.cuffStarSide g_ref q sq w₀ ∨
      P.tileIdx v ∈ P.cuffStarSide (g_ref * P.glueElt q sq) (P.partner q sq)
        (P.partnerSlot q sq) (P.cuffGlueShift q sq - w₀) := by
  have hstep' : P.TileStep u v ∨
      (∃ (γ₁ : Γ) (p₁ : ι) (k : Fin 3) (x₁ : (P.hex p₁).carrier),
        (x₁ : ℍ) ∈ (P.hex p₁).side (seamSide k) ∧
        u = ⟨γ₁ * P.seamShift p₁ k, p₁, true, x₁⟩ ∧ v = ⟨γ₁, p₁, false, x₁⟩) := by
    rcases hstep with h | h
    · exact Or.inl h
    · cases h with
      | seam1 γ₁ p₁ x₁ hx₁ =>
        exact Or.inr ⟨γ₁, p₁, 0, x₁, by rwa [seamSide_def], by simp [seamShift_def], rfl⟩
      | seam3 γ₁ p₁ x₁ hx₁ =>
        exact Or.inr ⟨γ₁, p₁, 1, x₁, by rwa [seamSide_def], by simp [seamShift_def], rfl⟩
      | seam5 γ₁ p₁ x₁ hx₁ =>
        exact Or.inr ⟨γ₁, p₁, 2, x₁, by rwa [seamSide_def], by simp [seamShift_def], rfl⟩
      | cuff _ _ _ _ _ _ _ _ hx₁ hx₂ n hγ hmap =>
        exact Or.inl (P.tileStep_cuff_symm hx₁ hx₂ n hγ hmap)
  have hseam_close : ∀ (γ₁ : Γ) (p₁ : ι) (k : Fin 3) (x₁ : (P.hex p₁).carrier) (b_u : Bool),
      (x₁ : ℍ) ∈ (P.hex p₁).side (seamSide k) →
      ((b_u = false ∧ u = ⟨γ₁, p₁, false, x₁⟩ ∧ v = ⟨γ₁ * P.seamShift p₁ k, p₁, true, x₁⟩) ∨
       (b_u = true ∧ u = ⟨γ₁ * P.seamShift p₁ k, p₁, true, x₁⟩ ∧ v = ⟨γ₁, p₁, false, x₁⟩)) →
      P.tileIdx v ∈ P.cuffStarSide g_ref q sq w₀ := by
    intro γ₁ p₁ k x₁ b_u hx₁ hpair
    have hne_cuff_seam : seamSide k ≠ cuffSide sq := by
      rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases sq with rfl | rfl | rfl <;>
        simp [seamSide_def, cuffSide_def]
    have hseam_inj : Function.Injective seamSide := fun a b h ↦ by
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [seamSide_def] at h ⊢
    rcases P.cuffStarSide_dichotomy g_ref q sq w₀ with
      ⟨n, b₀, x₀, hstar, _, hx₀_only, hx₀_sm⟩ |
      ⟨nF, nT, k₀, x₀, _, hstar, _, hx₀_seam, hx₀_only, hx₀_sm⟩
    · exfalso
      rw [hstar] at hu
      rcases hpair with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      · simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at hu
        obtain ⟨hγ_eq, hp_eq, hb_eq⟩ := hu
        subst hp_eq; subst hb_eq
        have hx_eq : x₁ = x₀ := P.sourceMap_injective_on_tile _ _ _
          (by rw [← hγ_eq] at hx₀_sm; exact hsm.trans hx₀_sm.symm)
        rw [hx_eq] at hx₁
        exact hx₀_only (seamSide k) hne_cuff_seam hx₁
    · rw [hstar] at hu ⊢
      rcases hpair with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · simp only [tileIdx_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu
        rcases hu with ⟨hγ_eq, hp_eq, _⟩ | ⟨_, _, hb⟩
        · subst hp_eq
          have hx_eq : x₁ = x₀ := P.sourceMap_injective_on_tile _ _ _
            (by rw [← hγ_eq] at hx₀_sm; exact hsm.trans hx₀_sm.symm)
          rw [hx_eq] at hx₁
          have hk_eq : k = k₀ := by
            by_contra hne
            exact hx₀_only (seamSide k) hne_cuff_seam (fun h ↦ hne (hseam_inj h)) hx₁
          subst hk_eq; subst hγ_eq
          exact Or.inr (Set.mem_singleton_iff.2 (P.tileIdx_mk _ _ _ _))
        · exact absurd hb (by decide)
      · simp only [tileIdx_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu
        rcases hu with ⟨_, _, hb⟩ | ⟨hγ_eq, hp_eq, _⟩
        · exact absurd hb (by decide)
        · subst hp_eq
          have hx₀_smT : P.sourceMap ⟨g_ref * (P.gen p₁ sq) ^ nF * P.seamShift p₁ k₀, p₁, true,
              x₀⟩ = (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis p₁ sq) w₀ := by
            rw [← P.sourceMap_eq_of_tileStep (P.tileStep_seam _ p₁ k₀ x₀ hx₀_seam)]; exact hx₀_sm
          have hx_eq : x₁ = x₀ := P.sourceMap_injective_on_tile _ _ _
            (by rw [← hγ_eq] at hx₀_smT; exact hsm.trans hx₀_smT.symm)
          rw [hx_eq] at hx₁
          have hk_eq : k = k₀ := by
            by_contra hne
            exact hx₀_only (seamSide k) hne_cuff_seam (fun h ↦ hne (hseam_inj h)) hx₁
          subst hk_eq
          have hγ₁_eq : γ₁ = g_ref * (P.gen p₁ sq) ^ nF := mul_right_cancel hγ_eq
          subst hγ₁_eq; exact Or.inl (P.tileIdx_mk _ _ _ _)
  rcases hstep' with h | ⟨γ₁, p₁, k, x₁, hx₁, rfl, rfl⟩
  · cases h with
    | seam1 γ₁ p₁ x₁ hx₁ =>
      exact Or.inl (hseam_close γ₁ p₁ 0 x₁ false (by rwa [seamSide_def])
        (Or.inl ⟨rfl, rfl, by simp [seamShift_def]⟩))
    | seam3 γ₁ p₁ x₁ hx₁ =>
      exact Or.inl (hseam_close γ₁ p₁ 1 x₁ false (by rwa [seamSide_def])
        (Or.inl ⟨rfl, rfl, by simp [seamShift_def]⟩))
    | seam5 γ₁ p₁ x₁ hx₁ =>
      exact Or.inl (hseam_close γ₁ p₁ 2 x₁ false (by rwa [seamSide_def])
        (Or.inl ⟨rfl, rfl, by simp [seamShift_def]⟩))
    | cuff γ₁ γ₂ p₁ s₁ b₁ b₂ x₁ x₂ hx₁ hx₂ n hγ hmap =>
      right
      obtain ⟨n₁, b₁', hn₁, hidx⟩ := (P.mem_cuffStarSide_iff g_ref q sq w₀ _).1 hu
      simp only [tileIdx_mk, Prod.mk.injEq] at hidx
      obtain ⟨hγ₁, hp₁, hb₁⟩ := hidx
      subst hp₁; subst hb₁
      obtain ⟨x₁', hx₁', hsm₁'⟩ :=
        (P.exists_mem_cuffSide_sourceMap_iff g_ref p₁ sq b₁ n₁ w₀).2 hn₁
      have hx_eq : x₁ = x₁' := P.sourceMap_injective_on_tile _ _ _
        (by rw [← hγ₁] at hsm₁'; exact hsm.trans hsm₁'.symm)
      have hs_eq : s₁ = sq := by
        by_contra hne
        exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex p₁) hne) hx₁ (hx_eq ▸ hx₁')
      subst hs_eq
      have hconj : (P.gen p₁ s₁) ^ (n₁ + n) * P.glueElt p₁ s₁ =
          P.glueElt p₁ s₁ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-(n₁ + n)) := by
        have hpow : P.glueElt p₁ s₁ *
            (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-(n₁ + n)) *
            (P.glueElt p₁ s₁)⁻¹ = (P.gen p₁ s₁) ^ (n₁ + n) := by
          simpa [conj_zpow, inv_zpow'] using
            congrArg (· ^ (-(n₁ + n))) (P.glueElt_conj_gen p₁ s₁)
        calc (P.gen p₁ s₁) ^ (n₁ + n) * P.glueElt p₁ s₁
            = (P.glueElt p₁ s₁ * (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-(n₁ + n)) *
                (P.glueElt p₁ s₁)⁻¹) * P.glueElt p₁ s₁ := by rw [hpow]
          _ = P.glueElt p₁ s₁ *
                (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-(n₁ + n)) := by group
      have hγ₂ : γ₂ = g_ref * P.glueElt p₁ s₁ *
          (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-(n₁ + n)) *
          (P.cuffBase (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) b₂)⁻¹ := by
        have h1 : γ₂ * P.cuffBase (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) b₂ =
            g_ref * P.glueElt p₁ s₁ *
              (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-(n₁ + n)) := by
          rw [hγ, hγ₁]
          simp only [mul_assoc, inv_mul_cancel_left]
          rw [← mul_assoc ((P.gen p₁ s₁) ^ n₁), ← zpow_add, ← mul_assoc _ (P.glueElt p₁ s₁),
            hconj, mul_assoc]
        exact eq_mul_inv_of_mul_eq h1
      have hsm₂ : P.sourceMap ⟨g_ref * P.glueElt p₁ s₁ *
          (P.gen (P.partner p₁ s₁) (P.partnerSlot p₁ s₁)) ^ (-(n₁ + n)) *
          (P.cuffBase (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) b₂)⁻¹,
          P.partner p₁ s₁, b₂, x₂⟩ =
          ((g_ref * P.glueElt p₁ s₁ : Γ) : PSL(2, ℝ)) •
            geodesicLine (P.axis (P.partner p₁ s₁) (P.partnerSlot p₁ s₁))
              (P.cuffGlueShift p₁ s₁ - w₀) := by
        rw [← hγ₂, ← hmap, hsm, Subgroup.coe_mul, mul_smul,
          P.glueElt_smul_geodesicLine_partner p₁ s₁, sub_sub_cancel]
      have hn₂ : P.cuffGlueShift p₁ s₁ - w₀ ∈
          P.cuffInterval (P.partner p₁ s₁) (P.partnerSlot p₁ s₁) b₂ (-(n₁ + n)) :=
        (P.exists_mem_cuffSide_sourceMap_iff _ _ _ _ _ _).1 ⟨x₂, hx₂, hsm₂⟩
      rw [P.mem_cuffStarSide_iff]
      exact ⟨-(n₁ + n), b₂, hn₂, by rw [P.tileIdx_mk, hγ₂]⟩
  · exact Or.inl (hseam_close γ₁ p₁ k x₁ true hx₁ (Or.inr ⟨rfl, rfl, rfl⟩))

/-- **Exact cuff-star identity**: for `⟨γ, p, b, x⟩` with `x ∈ (P.hex p).side (cuffSide s)`,
`P.starTiles ⟨γ, p, b, x⟩` equals the union of the explicit left and right `P.cuffStarSide`s. -/
theorem starTiles_cuff_union (P : PantsDecomposition Γ ι) (γ : Γ) (p : ι) (b : Bool)
    (x : (P.hex p).carrier) (s : Fin 3) (hcs : (x : ℍ) ∈ (P.hex p).side (cuffSide s)) :
    ∃ u₀ : ℝ,
      let g₀ := γ * P.cuffBase p s b
      P.sourceMap ⟨γ, p, b, x⟩ = (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u₀ ∧
      P.sourceMap ⟨γ, p, b, x⟩ = ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) •
        geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) (P.cuffGlueShift p s - u₀) ∧
      P.starTiles ⟨γ, p, b, x⟩ =
        P.cuffStarSide g₀ p s u₀ ∪
          P.cuffStarSide (g₀ * P.glueElt p s) (P.partner p s) (P.partnerSlot p s)
            (P.cuffGlueShift p s - u₀) := by
  set g₀ := γ * P.cuffBase p s b
  set p' := P.partner p s
  set s' := P.partnerSlot p s
  have hu₀_ex : ∃ u₀ : ℝ, P.sourceMap ⟨γ, p, b, x⟩ =
      (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u₀ := by
    have hcs' := hcs
    rw [P.side_cuffSide_eq_image p s] at hcs'
    obtain ⟨v, _, hvx⟩ := hcs'
    cases b
    · refine ⟨v, ?_⟩
      simp only [P.sourceMap_false, g₀, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
        mul_one, hvx]
    · refine ⟨if s = 1 then 2 * P.cuffOrigin p 1 - v
          else 2 * P.cuffOrigin p s + translationLength (P.isHyperbolic p s) - v, ?_⟩
      rw [P.sourceMap_true, ← hvx, ← P.sourceMap_cuffSide_true p s v]
      have hg : (g₀ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) * (P.cuffBase p s true : PSL(2, ℝ)) := rfl
      rw [hg, mul_smul, smul_inv_smul]
  obtain ⟨u₀, hu₀⟩ := hu₀_ex
  set u₀' := P.cuffGlueShift p s - u₀
  have hu₀' : P.sourceMap ⟨γ, p, b, x⟩ =
      ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) • geodesicLine (P.axis p' s') u₀' := by
    have hg : ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) =
        (g₀ : PSL(2, ℝ)) * (P.glueElt p s : PSL(2, ℝ)) := rfl
    rw [hu₀, hg, mul_smul, P.glueElt_smul_geodesicLine_partner p s, sub_sub_cancel]
  set S := P.cuffStarSide g₀ p s u₀ ∪ P.cuffStarSide (g₀ * P.glueElt p s) p' s' u₀'
  have hγ_self : g₀ * (P.gen p s) ^ (0 : ℤ) * (P.cuffBase p s b)⁻¹ = γ := by
    dsimp only [g₀]; group
  have hself : (γ, p, b) ∈ S := by
    left
    have hmem : u₀ ∈ P.cuffInterval p s b 0 :=
      (P.exists_mem_cuffSide_sourceMap_iff g₀ p s b 0 u₀).1 ⟨x, hcs, by rwa [hγ_self]⟩
    exact ⟨0, b, hmem, by rw [hγ_self]⟩
  have hSsub : S ⊆ P.starTiles ⟨γ, p, b, x⟩ := by
    rintro idx (⟨n, b', hn, rfl⟩ | ⟨m, b', hm, rfl⟩)
    · rw [P.mem_starTiles_iff]
      obtain ⟨x', hx', hsm'⟩ := (P.exists_mem_cuffSide_sourceMap_iff g₀ p s b' n u₀).2 hn
      refine ⟨x', ?_⟩
      have heq := P.mkGlued_eq_of_cuffInterval_overlap g₀ p s hx' hcs hsm' (by rwa [hγ_self])
      rwa [hγ_self] at heq
    · rw [P.mem_starTiles_iff]
      obtain ⟨x', hx', hsm'⟩ :=
        (P.exists_mem_cuffSide_sourceMap_iff (g₀ * P.glueElt p s) p' s' b' m u₀').2 hm
      refine ⟨x', ?_⟩
      have hconj : (P.gen p s) ^ (-m) * P.glueElt p s = P.glueElt p s * (P.gen p' s') ^ m := by
        have hpow : P.glueElt p s * (P.gen p' s') ^ m * (P.glueElt p s)⁻¹ = (P.gen p s) ^ (-m) := by
          simpa [conj_zpow, inv_zpow'] using congrArg (· ^ m) (P.glueElt_conj_gen p s)
        calc (P.gen p s) ^ (-m) * P.glueElt p s
            = (P.glueElt p s * (P.gen p' s') ^ m * (P.glueElt p s)⁻¹) * P.glueElt p s := by
              rw [hpow]
          _ = P.glueElt p s * (P.gen p' s') ^ m := by group
      have hγ_cuff : g₀ * P.glueElt p s * (P.gen p' s') ^ m * (P.cuffBase p' s' b')⁻¹ *
          P.cuffBase p' s' b' =
          γ * P.cuffBase p s b * (P.gen p s) ^ (-m) * P.glueElt p s := by
        simp only [g₀, mul_assoc, inv_mul_cancel, mul_one]
        rw [← mul_assoc _ (P.glueElt p s), hconj, mul_assoc]
      exact (P.mkGlued_sound (TileStep.cuff γ _ p s b b' x x' hcs hx' (-m) hγ_cuff
        (hu₀'.trans hsm'.symm))).symm
  have hS_closed : ∀ u v : P.Tile, P.tileIdx u ∈ S → P.sourceMap u = P.sourceMap ⟨γ, p, b, x⟩ →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ S := by
    intro u v hu hsm hstep
    rcases hu with huL | huR
    · exact P.cuffStarSide_step g₀ p s u₀ u v huL (hsm.trans hu₀) hstep
    · have h := P.cuffStarSide_step (g₀ * P.glueElt p s) p' s' u₀' u v huR (hsm.trans hu₀') hstep
      rcases h with hR | hL
      · exact Or.inr hR
      · left
        have hgl : g₀ * P.glueElt p s * P.glueElt p' s' = g₀ := by
          rw [P.glueElt_partner p s, mul_inv_cancel_right]
        have hsh : P.cuffGlueShift p' s' - u₀' = u₀ := by
          rw [P.cuffGlueShift_partner p s]; dsimp only [u₀']; ring
        have hp' : P.partner p' s' = p := P.partner_partner p s
        have hs' : P.partnerSlot p' s' = s := P.partnerSlot_partner p s
        rw [hgl, hsh] at hL
        simpa [hp', hs'] using hL
  refine ⟨u₀, hu₀, hu₀', Set.Subset.antisymm ?_ hSsub⟩
  intro idx hidx
  obtain ⟨x', hmk⟩ := (P.mem_starTiles_iff ⟨γ, p, b, x⟩ idx).1 hidx
  have heqv : Relation.EqvGen P.TileStep ⟨γ, p, b, x⟩ ⟨idx.1, idx.2.1, idx.2.2, x'⟩ :=
    P.mkGlued_eq_iff.1 hmk.symm
  have hwalk : ∀ a c : P.Tile, Relation.EqvGen P.TileStep a c →
      P.sourceMap a = P.sourceMap ⟨γ, p, b, x⟩ → (P.tileIdx a ∈ S ↔ P.tileIdx c ∈ S) := by
    intro a c hac
    have hsm_eq : ∀ u v : P.Tile, Relation.EqvGen P.TileStep u v → P.sourceMap u = P.sourceMap v :=
      fun u v huv ↦ by
        have hmk_uv : P.mkGlued u = P.mkGlued v := P.mkGlued_eq_iff.2 huv
        simpa [P.sourceProj_mk] using congrArg P.sourceProj hmk_uv
    induction hac with
    | rel u v hstep =>
      intro hsm
      exact ⟨fun hu ↦ hS_closed u v hu hsm (Or.inl hstep), fun hv ↦
        hS_closed v u hv ((P.sourceMap_eq_of_tileStep hstep).symm.trans hsm) (Or.inr hstep)⟩
    | refl _ => intro _; exact Iff.rfl
    | symm u v h ih =>
      intro hsm
      exact (ih ((hsm_eq u v h).trans hsm)).symm
    | trans u w v h1 h2 ih1 ih2 =>
      intro hsm
      exact (ih1 hsm).trans (ih2 ((hsm_eq u w h1).symm.trans hsm))
  have hres := (hwalk ⟨γ, p, b, x⟩ ⟨idx.1, idx.2.1, idx.2.2, x'⟩ heqv rfl).1
    (by rwa [P.tileIdx_mk])
  rw [P.tileIdx_mk] at hres
  exact hres

end PantsDecomposition

end

end

end TauCeti.UpperHalfPlane
