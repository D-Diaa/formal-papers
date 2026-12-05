module

public import PaperLib.Geometry.Polygon.InteriorSector

import Mathlib.Analysis.Complex.Convex
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Ear-Clipping, Internal Diagonals, and Generalized Angle Sums for Simple Polygons

Meisters' internal-diagonal existence theorem, polygon splitting along an internal diagonal into
two strictly smaller positively oriented simple polygons, the generalized additive sector-measure
angle-sum theorem `∑ i, Φ (poly.outVec i) (poly.inVec i) = (n - 2) * π`, the classical Euclidean
interior-angle sum theorem, and concrete convex, non-convex reflex, and clockwise witnesses.

## Main declarations

* `Polygon.IsInternalDiagonal`, `Polygon.IsPositivelyOriented.exists_internalDiagonal`.
* `Polygon.splitLeft`, `Polygon.splitRight`,
  `Polygon.IsPositivelyOriented.split_isPositivelyOriented`,
  `Polygon.IsPositivelyOriented.sum_sectorMeasure_split`.
* `Polygon.IsPositivelyOriented.sum_sectorMeasure_eq`,
  `Polygon.IsPositivelyOriented.sum_interiorAngle_eq`.
* `Polygon.unitSquareComplex`, `Polygon.dartComplex`,
  `Polygon.isPositivelyOriented_unitSquareComplex`,
  `Polygon.not_isPositivelyOriented_reverse_unitSquareComplex`,
  `Polygon.isPositivelyOriented_dartComplex`, `Polygon.pi_lt_interiorAngle_dartComplex_two`.
-/

public section

open Complex Filter Metric Set Topology TauCeti
open scoped Real

namespace Polygon

/-! ### Section 3: Meisters' Internal Diagonal Existence and Polygon Splitting -/

section EarClipping

variable {n : ℕ}

/-- A pair `(i, j)` of non-adjacent vertices of `poly : Polygon ℂ n` forms an **internal diagonal**
if `openSegment ℝ (poly i) (poly j) ⊆ poly.interiorRegion`. -/
def IsInternalDiagonal (poly : Polygon ℂ n) (i j : Fin n) : Prop :=
  i ≠ j ∧ j ≠ finRotate n i ∧ i ≠ finRotate n j ∧
    openSegment ℝ (poly i) (poly j) ⊆ poly.interiorRegion

/-- Definitional unfolding of `Polygon.IsInternalDiagonal`. -/
theorem isInternalDiagonal_def (poly : Polygon ℂ n) (i j : Fin n) :
    poly.IsInternalDiagonal i j ↔
      i ≠ j ∧ j ≠ finRotate n i ∧ i ≠ finRotate n j ∧
        openSegment ℝ (poly i) (poly j) ⊆ poly.interiorRegion := by rfl

/-- Characterization of `Polygon.IsInternalDiagonal`. -/
@[simp, grind =] theorem isInternalDiagonal_iff {poly : Polygon ℂ n} {i j : Fin n} :
    poly.IsInternalDiagonal i j ↔
      i ≠ j ∧ j ≠ finRotate n i ∧ i ≠ finRotate n j ∧
        openSegment ℝ (poly i) (poly j) ⊆ poly.interiorRegion := by rfl

/-- Internal diagonal symmetry. -/
theorem IsInternalDiagonal.symm {poly : Polygon ℂ n} {i j : Fin n}
    (h : poly.IsInternalDiagonal i j) : poly.IsInternalDiagonal j i :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [openSegment_symm]; exact h.2.2.2⟩

/-- Cyclic relabelling shifts internal-diagonal vertex indices by `finRotate n`. -/
theorem isInternalDiagonal_rotate_iff (poly : Polygon ℂ n) (i j : Fin n) :
    poly.rotate.IsInternalDiagonal i j ↔
      poly.IsInternalDiagonal (finRotate n i) (finRotate n j) := by
  simp only [isInternalDiagonal_iff, rotate_apply, interiorRegion_rotate,
    (finRotate n).injective.ne_iff]

private theorem finRotate_val_eq [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hxl : x = Fin.last m := Fin.ext (by have := x.isLt; simp; omega)
    rw [hxl, finRotate_last]; simp

private theorem iterate_finRotate_val [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih => rw [Function.iterate_succ_apply', finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]

private theorem iterate_rotate_apply (poly : Polygon ℂ n) (t : ℕ) (i : Fin n) :
    (Polygon.rotate^[t] poly) i = poly ((finRotate n)^[t] i) := by
  induction t generalizing poly with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']

private theorem finRotate_eq_add_one {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    finRotate m k = ⟨k.val + 1, hk⟩ := Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)

private theorem finRotate_symm_eq_sub_one {m : ℕ} (k : Fin m) (hk : 0 < k.val) :
    (finRotate m).symm k = ⟨k.val - 1, by omega⟩ :=
  (finRotate m).symm_apply_eq.mpr (Fin.ext (by
    have hk' := k.isLt; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]; dsimp; omega))

private theorem mem_segment_iff_open_or_end {x y z : ℂ} (hz : z ∈ segment ℝ x y) :
    z ∈ openSegment ℝ x y ∨ z = x ∨ z = y := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  rcases hs.eq_or_lt with rfl | hs'
  · exact Or.inr (Or.inr (by simp [show t = 1 by linarith]))
  · rcases ht.eq_or_lt with rfl | ht'
    · exact Or.inr (Or.inl (by simp [show s = 1 by linarith]))
    · exact Or.inl ⟨s, t, hs', ht', hst, rfl⟩

private theorem exists_lexMin_vertex [NeZero n] (poly : Polygon ℂ n) :
    ∃ i : Fin n, ∀ k : Fin n, (poly i).re ≤ (poly k).re ∧
      ((poly k).re = (poly i).re → (poly i).im ≤ (poly k).im) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin n => toLex ((poly k).re, (poly k).im)) Finset.univ_nonempty
  exact ⟨i, fun k => (Prod.Lex.le_iff.mp (hi k (Finset.mem_univ k))).elim
    (fun hlt => ⟨hlt.le, fun h => absurd h hlt.ne'⟩) (fun ⟨heq, him⟩ => ⟨heq.le, fun _ => him⟩)⟩

private noncomputable def triβ (p b a w : ℂ) : ℝ :=
  ((w - p).re * (a - p).im - (w - p).im * (a - p).re) /
    ((b - p).re * (a - p).im - (b - p).im * (a - p).re)

private noncomputable def triγ (p b a w : ℂ) : ℝ :=
  ((b - p).re * (w - p).im - (b - p).im * (w - p).re) /
    ((b - p).re * (a - p).im - (b - p).im * (a - p).re)

private noncomputable def triα (p b a w : ℂ) : ℝ := 1 - triβ p b a w - triγ p b a w

private theorem tri_bary_verts {p b a : ℂ}
    (hD : (b - p).re * (a - p).im - (b - p).im * (a - p).re ≠ 0) :
    (triβ p b a p = 0 ∧ triγ p b a p = 0 ∧ triα p b a p = 1) ∧
    (triβ p b a b = 1 ∧ triγ p b a b = 0 ∧ triα p b a b = 0) ∧
    (triβ p b a a = 0 ∧ triγ p b a a = 1 ∧ triα p b a a = 0) := by
  have hβb : triβ p b a b = 1 := div_self hD
  have hγb : triγ p b a b = 0 := by simp only [triγ]; ring
  have hβa : triβ p b a a = 0 := by simp only [triβ]; ring
  have hγa : triγ p b a a = 1 := div_self hD
  exact ⟨⟨by simp [triβ], by simp [triγ], by simp [triα, triβ, triγ]⟩,
    ⟨hβb, hγb, by simp [triα, hβb, hγb]⟩, ⟨hβa, hγa, by simp [triα, hβa, hγa]⟩⟩

private theorem tri_bary_rec {p b a : ℂ}
    (hD : (b - p).re * (a - p).im - (b - p).im * (a - p).re ≠ 0) (w : ℂ) :
    w = p + triβ p b a w • (b - p) + triγ p b a w • (a - p) := by
  set D := (b - p).re * (a - p).im - (b - p).im * (a - p).re
  have hβ : triβ p b a w * D = (w.re - p.re) * (a.im - p.im) - (w.im - p.im) * (a.re - p.re) := by
    rw [triβ, div_mul_cancel₀ _ hD]; simp [Complex.sub_re, Complex.sub_im]
  have hγ : triγ p b a w * D = (b.re - p.re) * (w.im - p.im) - (b.im - p.im) * (w.re - p.re) := by
    rw [triγ, div_mul_cancel₀ _ hD]; simp [Complex.sub_re, Complex.sub_im]
  have hD' : D = (b.re - p.re) * (a.im - p.im) - (b.im - p.im) * (a.re - p.re) := by
    simp [D, Complex.sub_re, Complex.sub_im]
  apply Complex.ext <;> apply mul_right_cancel₀ hD <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, add_mul]
  · rw [mul_right_comm (triβ p b a w) _ D, mul_right_comm (triγ p b a w) _ D, hβ, hγ, hD']; ring
  · rw [mul_right_comm (triβ p b a w) _ D, mul_right_comm (triγ p b a w) _ D, hβ, hγ, hD']; ring

private theorem tri_mem_seg_of_β_zero {p b a w : ℂ}
    (hD : (b - p).re * (a - p).im - (b - p).im * (a - p).re ≠ 0)
    (hα : 0 ≤ triα p b a w) (hγ : 0 ≤ triγ p b a w) (hβ0 : triβ p b a w = 0) :
    w ∈ segment ℝ p a := by
  refine ⟨1 - triγ p b a w, triγ p b a w, by simp only [triα, hβ0] at hα; linarith, hγ, by ring, ?_⟩
  conv_rhs => rw [tri_bary_rec hD w, hβ0, zero_smul, add_zero]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring

private theorem tri_mem_seg_of_γ_zero {p b a w : ℂ}
    (hD : (b - p).re * (a - p).im - (b - p).im * (a - p).re ≠ 0)
    (hα : 0 ≤ triα p b a w) (hβ : 0 ≤ triβ p b a w) (hγ0 : triγ p b a w = 0) :
    w ∈ segment ℝ p b := by
  refine ⟨1 - triβ p b a w, triβ p b a w, by simp only [triα, hγ0] at hα; linarith, hβ, by ring, ?_⟩
  conv_rhs => rw [tri_bary_rec hD w, hγ0, zero_smul, add_zero]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring

private theorem tri_bary_aff {p b a : ℂ} {s t : ℝ} (hst : s + t = 1) (u v : ℂ) :
    triβ p b a (s • u + t • v) = s * triβ p b a u + t * triβ p b a v ∧
    triγ p b a (s • u + t • v) = s * triγ p b a u + t * triγ p b a v ∧
    triα p b a (s • u + t • v) = s * triα p b a u + t * triα p b a v := by
  have hs : s = 1 - t := by linarith
  subst hs
  have hβ : triβ p b a ((1 - t) • u + t • v) = (1 - t) * triβ p b a u + t * triβ p b a v := by
    simp only [triβ, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]; ring
  have hγ : triγ p b a ((1 - t) • u + t • v) = (1 - t) * triγ p b a u + t * triγ p b a v := by
    simp only [triγ, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]; ring
  exact ⟨hβ, hγ, by simp only [triα, hβ, hγ]; ring⟩

private theorem exists_exit_on_sides {p b a z x : ℂ}
    (hD : 0 < (b - p).re * (a - p).im - (b - p).im * (a - p).re) {c : ℝ} (hc : 0 ≤ c)
    (hzα : c ≤ triα p b a z) (hzβ : 0 < triβ p b a z) (hzγ : 0 < triγ p b a z)
    (hxα : c < triα p b a x) (hxout : triβ p b a x < 0 ∨ triγ p b a x < 0) :
    ∃ w ∈ openSegment ℝ z x, c < triα p b a w ∧
      (w ∈ segment ℝ p b ∨ w ∈ segment ℝ p a) := by
  let tβ : ℝ := if triβ p b a x < 0 then triβ p b a z / (triβ p b a z - triβ p b a x) else 1
  let tγ : ℝ := if triγ p b a x < 0 then triγ p b a z / (triγ p b a z - triγ p b a x) else 1
  let t : ℝ := min tβ tγ
  have ht0 : 0 < t := lt_min
    (by dsimp [tβ]; split_ifs <;> [exact div_pos hzβ (by linarith); exact zero_lt_one])
    (by dsimp [tγ]; split_ifs <;> [exact div_pos hzγ (by linarith); exact zero_lt_one])
  have ht1 : t < 1 := hxout.elim
    (fun h => (min_le_left _ _).trans_lt (by simpa [tβ, h] using
      (div_lt_one (show 0 < triβ p b a z - triβ p b a x by linarith)).mpr (by linarith)))
    (fun h => (min_le_right _ _).trans_lt (by simpa [tγ, h] using
      (div_lt_one (show 0 < triγ p b a z - triγ p b a x by linarith)).mpr (by linarith)))
  set w := (1 - t) • z + t • x
  obtain ⟨hwβ, hwγ, hwα⟩ := tri_bary_aff (p := p) (b := b) (a := a) (by ring : (1 - t) + t = 1) z x
  have hwβ_nn : 0 ≤ triβ p b a w := by
    rw [hwβ]; by_cases h : triβ p b a x < 0
    · have h1 : t ≤ tβ := min_le_left tβ tγ; simp only [tβ, h, ↓reduceIte] at h1
      have := (le_div_iff₀ (show 0 < triβ p b a z - triβ p b a x by linarith)).mp h1; nlinarith
    · nlinarith
  have hwγ_nn : 0 ≤ triγ p b a w := by
    rw [hwγ]; by_cases h : triγ p b a x < 0
    · have h1 : t ≤ tγ := min_le_right tβ tγ; simp only [tγ, h, ↓reduceIte] at h1
      have := (le_div_iff₀ (show 0 < triγ p b a z - triγ p b a x by linarith)).mp h1; nlinarith
    · nlinarith
  have hwα_gt : c < triα p b a w := by rw [hwα]; nlinarith
  refine ⟨w, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, hwα_gt, ?_⟩
  rcases min_choice tβ tγ with ht_eq | ht_eq
  · right; have hbx : triβ p b a x < 0 := by_contra fun hge => by
      linarith [show t = 1 by simp [t, ht_eq, tβ, hge]]
    exact tri_mem_seg_of_β_zero hD.ne' (by linarith) hwγ_nn <| by
      rw [hwβ, show t = triβ p b a z / (triβ p b a z - triβ p b a x) by simp [t, ht_eq, tβ, hbx]]
      field_simp [show triβ p b a z - triβ p b a x ≠ 0 by linarith]; ring
  · left; have hgx : triγ p b a x < 0 := by_contra fun hge => by
      linarith [show t = 1 by simp [t, ht_eq, tγ, hge]]
    exact tri_mem_seg_of_γ_zero hD.ne' (by linarith) hwβ_nn <| by
      rw [hwγ, show t = triγ p b a z / (triγ p b a z - triγ p b a x) by simp [t, ht_eq, tγ, hgx]]
      field_simp [show triγ p b a z - triγ p b a x ≠ 0 by linarith]; ring

private theorem meisters_no_hit {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) (i : Fin n)
    (hD : 0 < (poly (finRotate n i) - poly i).re * (poly ((finRotate n).symm i) - poly i).im -
      (poly (finRotate n i) - poly i).im * (poly ((finRotate n).symm i) - poly i).re)
    {c : ℝ} (hc : 0 ≤ c)
    (hcap : ∀ k : Fin n, k ≠ i → k ≠ finRotate n i → k ≠ (finRotate n).symm i →
      c < triα (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly k) →
      triβ (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly k) < 0 ∨
      triγ (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly k) < 0)
    {z : ℂ} (hzα : c ≤ triα (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) z)
    (hzβ : 0 < triβ (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) z)
    (hzγ : 0 < triγ (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) z)
    {m : Fin n} (hzm : z ∈ poly.edgeSet ℝ m)
    (hmα : c < triα (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly m) ∨
      c < triα (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i))
        (poly (finRotate n m))) : False := by
  set p := poly i; set b := poly (finRotate n i); set a := poly ((finRotate n).symm i)
  obtain ⟨⟨hβp, hγp, _⟩, ⟨_, hγb, hαb⟩, ⟨hβa, _, hαa⟩⟩ := tri_bary_verts hD.ne'
  have hedge_i : poly.edgeSet ℝ i = segment ℝ p b := by rw [edgeSet, affineSegment_eq_segment]
  have hedge_prev : poly.edgeSet ℝ ((finRotate n).symm i) = segment ℝ p a := by
    rw [edgeSet, Equiv.apply_symm_apply, affineSegment_eq_segment, segment_symm]
  have hmi : m ≠ i := fun he => by
    subst he; obtain ⟨s, t, _, _, hst, rfl⟩ := hedge_i ▸ hzm
    have := (tri_bary_aff (p := p) (b := b) (a := a) hst p b).2.1; rw [hγp, hγb] at this; linarith
  have hmprev : m ≠ (finRotate n).symm i := fun he => by
    subst he; obtain ⟨s, t, _, _, hst, rfl⟩ := hedge_prev ▸ hzm
    have := (tri_bary_aff (p := p) (b := b) (a := a) hst p a).1; rw [hβp, hβa] at this; linarith
  obtain ⟨l, hl, hlα⟩ : ∃ l : Fin n, (l = m ∨ l = finRotate n m) ∧ c < triα p b a (poly l) :=
    hmα.elim (fun h1 => ⟨m, Or.inl rfl, h1⟩) (fun h2 => ⟨finRotate n m, Or.inr rfl, h2⟩)
  have hli : l ≠ i := fun he => hl.elim (fun h1 => hmi (h1 ▸ he))
    (fun h2 => hmprev ((finRotate n).symm_apply_eq.mpr (h2.symm.trans he).symm).symm)
  obtain ⟨w, hw_open, hwα, hwside⟩ := exists_exit_on_sides hD hc hzα hzβ hzγ hlα
    (hcap l hli (fun he => by rw [he] at hlα; linarith [hαb])
      (fun he => by rw [he] at hlα; linarith [hαa]) hlα)
  have hw_edge : w ∈ poly.edgeSet ℝ m := by
    rw [edgeSet, affineSegment_eq_segment] at hzm ⊢
    exact (convex_segment (poly m) (poly (finRotate n m))).segment_subset hzm
      (hl.elim (fun h1 => h1 ▸ left_mem_segment _ _ _) (fun h2 => h2 ▸ right_mem_segment _ _ _))
      (openSegment_subset_segment _ _ _ hw_open)
  have hwp : w ≠ p := fun he => h.apply_notMem_edgeSet hmi.symm
    (fun h2 => hmprev ((finRotate n).symm_apply_eq.mpr h2).symm)
    (show poly i ∈ poly.edgeSet ℝ m by rw [show poly i = w from he.symm]; exact hw_edge)
  rcases hwside with hwb | hwa
  · rcases h.eq_vertex_of_mem_edgeSet hmi hw_edge (hedge_i.symm ▸ hwb) with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact hwp h2
    · rw [h2, h1] at hwα; linarith [hαb]
  · rcases h.eq_vertex_of_mem_edgeSet hmprev hw_edge (hedge_prev.symm ▸ hwa) with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hwα; linarith [hαa]
    · exact hwp (h2.trans (congrArg poly (h1.trans (Equiv.apply_symm_apply _ _))))

private theorem meisters_collinear_edge_absurd {poly : Polygon ℂ n} (h : poly.IsSimple ℝ)
    (i : Fin n)
    (hD : 0 < (poly (finRotate n i) - poly i).re * (poly ((finRotate n).symm i) - poly i).im -
      (poly (finRotate n i) - poly i).im * (poly ((finRotate n).symm i) - poly i).re)
    (hne_n2p : (finRotate n).symm i ≠ finRotate n (finRotate n i))
    (hnotS : ∀ k : Fin n, k ≠ i → k ≠ finRotate n i → k ≠ (finRotate n).symm i →
      ¬ (0 ≤ triα (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly k) ∧
        0 ≤ triβ (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly k) ∧
        0 ≤ triγ (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly k)))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) {m : Fin n}
    (hm : s • poly (finRotate n i) + t • poly ((finRotate n).symm i) ∈ poly.edgeSet ℝ m)
    (hpe1 : triα (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i)) (poly m) ≤ 0)
    (hpe2 : triα (poly i) (poly (finRotate n i)) (poly ((finRotate n).symm i))
      (poly (finRotate n m)) ≤ 0) : False := by
  set p := poly i; set i_next := finRotate n i; set i_prev := (finRotate n).symm i
  set b := poly i_next; set a := poly i_prev
  obtain ⟨⟨_, _, hαp⟩, ⟨hβb, hγb, hαb⟩, ⟨hβa, hγa, hαa⟩⟩ := tri_bary_verts hD.ne'
  have hmi : m ≠ i := fun he => by subst he; linarith [hpe1, hαp]
  have hmprev : m ≠ i_prev := fun he => by
    subst he; rw [Equiv.apply_symm_apply] at hpe2; linarith [hpe2, hαp]
  have hcoord := tri_bary_aff (p := p) (b := b) (a := a) hst b a
  have hzα : triα p b a (s • b + t • a) = 0 := by rw [hcoord.2.2, hαb, hαa]; ring
  have hzβ : triβ p b a (s • b + t • a) = s := by rw [hcoord.1, hβb, hβa]; ring
  have hzγ : triγ p b a (s • b + t • a) = t := by rw [hcoord.2.1, hγb, hγa]; ring
  rw [edgeSet, affineSegment_eq_segment] at hm; obtain ⟨u, v, hu, hv, huv, heq⟩ := hm
  have hcomb := tri_bary_aff (p := p) (b := b) (a := a) huv (poly m) (poly (finRotate n m))
  rw [heq, hzα, hzβ] at hcomb
  have hne_end : ∀ k : Fin n, poly k ≠ s • b + t • a := fun k hk =>
    hnotS k (fun e => by subst e; linarith [congrArg (triα p b a) hk])
      (fun e => by subst e; linarith [congrArg (triβ p b a) hk])
      (fun e => by subst e; linarith [congrArg (triγ p b a) hk])
      ⟨by rw [hk, hzα], by rw [hk, hzβ]; exact hs.le, by rw [hk, hzγ]; exact ht.le⟩
  have hu0 : 0 < u := hu.lt_of_ne' fun h0 =>
    hne_end (finRotate n m) (by simpa [h0, show v = 1 by linarith] using heq)
  have hv0 : 0 < v := hv.lt_of_ne' fun h0 =>
    hne_end m (by simpa [h0, show u = 1 by linarith] using heq)
  have hαm0 : triα p b a (poly m) = 0 := by_contra fun h0 =>
    (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hu0 (hpe1.lt_of_ne h0))
      (mul_nonpos_of_nonneg_of_nonpos hv hpe2)).ne hcomb.2.2.symm
  have hαm1 : triα p b a (poly (finRotate n m)) = 0 := by_contra fun h0 =>
    (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu hpe1)
      (mul_neg_of_pos_of_neg hv0 (hpe2.lt_of_ne h0))).ne hcomb.2.2.symm
  have hnot_open : ∀ k : Fin n, triα p b a (poly k) = 0 →
      triβ p b a (poly k) ≤ 0 ∨ 1 ≤ triβ p b a (poly k) := fun k hαk => by
    by_contra hmid; push Not at hmid
    exact hnotS k (fun e => by subst e; linarith) (fun e => by subst e; linarith)
      (fun e => by subst e; linarith) ⟨hαk.ge, hmid.1.le, by simp only [triα] at hαk; linarith⟩
  have hspan : (triβ p b a (poly m) ≤ 0 ∧ 1 ≤ triβ p b a (poly (finRotate n m))) ∨
      (1 ≤ triβ p b a (poly m) ∧ triβ p b a (poly (finRotate n m)) ≤ 0) := by
    rcases hnot_open m hαm0 with h1 | h1 <;> rcases hnot_open (finRotate n m) hαm1 with h2 | h2
    · exfalso; linarith [hcomb.1, mul_nonpos_of_nonneg_of_nonpos hu h1,
        mul_nonpos_of_nonneg_of_nonpos hv h2]
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso; linarith [hcomb.1, mul_le_mul_of_nonneg_left h1 hu,
        mul_le_mul_of_nonneg_left h2 hv]
  have hseg_of : ∀ w : ℂ, triα p b a w = 0 → 0 ≤ triβ p b a w → triβ p b a w ≤ 1 →
      w ∈ poly.edgeSet ℝ m := fun w hαw hw0 hw1 => by
    set x₀ := triβ p b a (poly m); set x₁ := triβ p b a (poly (finRotate n m))
    set t₀ := (triβ p b a w - x₀) / (x₁ - x₀)
    have hne_β : x₁ - x₀ ≠ 0 := hspan.elim (fun ⟨_, _⟩ => by linarith) (fun ⟨_, _⟩ => by linarith)
    have ht0 : 0 ≤ t₀ := hspan.elim (fun ⟨_, _⟩ => div_nonneg (by linarith) (by linarith))
      (fun ⟨_, _⟩ => div_nonneg_of_nonpos (by linarith) (by linarith))
    have ht1 : t₀ ≤ 1 := hspan.elim (fun ⟨_, _⟩ => (div_le_one (by linarith)).mpr (by linarith))
      (fun ⟨_, _⟩ => by rw [div_le_iff_of_neg (by linarith)]; linarith)
    rw [edgeSet, affineSegment_eq_segment]; refine ⟨1 - t₀, t₀, by linarith, ht0, by ring, ?_⟩
    have hc := tri_bary_aff (p := p) (b := b) (a := a) (by ring : (1 - t₀) + t₀ = 1)
      (poly m) (poly (finRotate n m))
    have hβeq : triβ p b a ((1 - t₀) • poly m + t₀ • poly (finRotate n m)) = triβ p b a w := by
      rw [hc.1, show (1 - t₀) * x₀ + t₀ * x₁ = x₀ + t₀ * (x₁ - x₀) by ring,
        div_mul_cancel₀ _ hne_β]; ring
    have hαeq : triα p b a ((1 - t₀) • poly m + t₀ • poly (finRotate n m)) = 0 := by
      rw [hc.2.2, hαm0, hαm1]; ring
    have hγeq : triγ p b a ((1 - t₀) • poly m + t₀ • poly (finRotate n m)) = triγ p b a w := by
      simp only [triα] at hαw hαeq; linarith
    rw [tri_bary_rec hD.ne' ((1 - t₀) • poly m + t₀ • poly (finRotate n m)), hβeq, hγeq,
      ← tri_bary_rec hD.ne' w]
  have hm_eq : m = i_next := by_contra fun hne => h.apply_notMem_edgeSet (Ne.symm hne)
    (fun he => hmi ((finRotate n).injective he.symm)) (hseg_of b hαb (by linarith) (by linarith))
  have hrot_eq : i_prev = finRotate n m := by_contra fun hne =>
    h.apply_notMem_edgeSet (Ne.symm hmprev) hne (hseg_of a hαa (by linarith) (by linarith))
  exact hne_n2p (hm_eq ▸ hrot_eq)

/-- **Meisters' diagonal existence theorem**: every positively oriented simple polygon with at least
`4` vertices admits an internal diagonal `(i, j)`. -/
theorem IsPositivelyOriented.exists_internalDiagonal {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) (hn : 4 ≤ n) :
    ∃ i j : Fin n, poly.IsInternalDiagonal i j := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i, hmin⟩ := exists_lexMin_vertex poly
  set p := poly i; set i_next := finRotate n i; set i_prev := (finRotate n).symm i
  set b := poly i_next; set a := poly i_prev
  have him : 0 < (poly.inVec i / poly.outVec i).im := hpos.im_div_pos_of_lexMin hmin
  have hD : 0 < (b - p).re * (a - p).im - (b - p).im * (a - p).re := by
    have h1 := him; rw [inVec_def, outVec_def, Complex.div_im, ← sub_div] at h1
    have hne : b - p ≠ 0 := by
      have := hpos.isSimple.outVec_ne_zero i; rwa [outVec_def] at this
    linarith [(div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hne)).mp h1]
  obtain ⟨⟨hβp, hγp, hαp⟩, ⟨hβb, hγb, hαb⟩, ⟨hβa, hγa, hαa⟩⟩ := tri_bary_verts hD.ne'
  have hpos_end_of : ∀ {c : ℝ} {z : ℂ} {m : Fin n}, c < triα p b a z → z ∈ poly.edgeSet ℝ m →
      c < triα p b a (poly m) ∨ c < triα p b a (poly (finRotate n m)) := fun {c z m} hcz hzm => by
    rw [edgeSet, affineSegment_eq_segment] at hzm; obtain ⟨u, v, hu, hv, huv, rfl⟩ := hzm
    rw [(tri_bary_aff (p := p) (b := b) (a := a) huv (poly m) (poly (finRotate n m))).2.2] at hcz
    by_contra hle; push Not at hle
    linarith [mul_le_mul_of_nonneg_left hle.1 hu, mul_le_mul_of_nonneg_left hle.2 hv,
      show u * c + v * c = c by linear_combination c * huv]
  let S : Finset (Fin n) := Finset.univ.filter fun k => k ≠ i ∧ k ≠ i_next ∧ k ≠ i_prev ∧
    0 ≤ triα p b a (poly k) ∧ 0 ≤ triβ p b a (poly k) ∧ 0 ≤ triγ p b a (poly k)
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hnotS : ∀ k : Fin n, k ≠ i → k ≠ i_next → k ≠ i_prev →
        ¬ (0 ≤ triα p b a (poly k) ∧ 0 ≤ triβ p b a (poly k) ∧ 0 ≤ triγ p b a (poly k)) :=
      fun k h1 h2 h3 h4 => by
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1, h2, h3, h4⟩
        rw [hS_empty] at hkS; exact Finset.notMem_empty k hkS
    have hcap0 : ∀ k : Fin n, k ≠ i → k ≠ i_next → k ≠ i_prev →
        0 < triα p b a (poly k) → triβ p b a (poly k) < 0 ∨ triγ p b a (poly k) < 0 :=
      fun k h1 h2 h3 hα => by_contra fun hge => by
        push Not at hge; exact hnotS k h1 h2 h3 ⟨hα.le, hge.1, hge.2⟩
    have hstep_ne : ∀ r : ℕ, 0 < r → r < n → (finRotate n)^[r] i ≠ i := fun r hr0 hrn he => by
      have hval := congrArg Fin.val he; rw [iterate_finRotate_val] at hval; have hi := i.isLt
      by_cases hlt : i.val + r < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hne_np : i_next ≠ i_prev := fun h => hstep_ne 2 (by omega) (by omega) <| by
      simpa [i_next, i_prev, Function.iterate_succ_apply'] using
        (congrArg (finRotate n) h).trans (Equiv.apply_symm_apply _ _)
    have hne_n2p : i_prev ≠ finRotate n i_next := fun h => hstep_ne 3 (by omega) (by omega) <| by
      simpa [i_next, i_prev, Function.iterate_succ_apply'] using
        (congrArg (finRotate n) h.symm).trans (Equiv.apply_symm_apply _ _)
    have hne_p2n : i_next ≠ finRotate n i_prev := by
      rw [Equiv.apply_symm_apply]; exact fun h => hstep_ne 1 (by omega) (by omega) h
    have hba_disj : Disjoint (openSegment ℝ b a) (poly.boundary ℝ) := by
      rw [disjoint_left]; rintro _ ⟨s, t, hs, ht, hst, rfl⟩ hzb
      have hc := tri_bary_aff (p := p) (b := b) (a := a) hst b a
      obtain ⟨m, hm⟩ := mem_iUnion.mp hzb
      by_cases hpe : 0 < triα p b a (poly m) ∨ 0 < triα p b a (poly (finRotate n m))
      · exact meisters_no_hit hpos.isSimple i hD le_rfl hcap0 (by rw [hc.2.2, hαb, hαa]; linarith)
          (by rw [hc.1, hβb, hβa]; linarith) (by rw [hc.2.1, hγb, hγa]; linarith) hm hpe
      · push Not at hpe
        exact meisters_collinear_edge_absurd hpos.isSimple i hD hne_n2p hnotS
          hs ht hst hm hpe.1 hpe.2
    set mid := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • a
    have hmid_ba : mid ∈ openSegment ℝ b a :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmid_disj : Disjoint ((fun t : ℝ => (1 - t) • p + t • mid) '' Ioc 0 1)
        (poly.boundary ℝ) := by
      rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hzb
      rcases ht.2.eq_or_lt with rfl | ht1
      · exact disjoint_left.mp hba_disj hmid_ba (by simpa using hzb)
      · have hcm := tri_bary_aff (p := p) (b := b) (a := a)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) b a
        have hcz := tri_bary_aff (p := p) (b := b) (a := a) (by ring : (1 - t) + t = 1) p mid
        have hzα : 0 < triα p b a ((1 - t) • p + t • mid) := by
          rw [hcz.2.2, hαp, hcm.2.2, hαb, hαa]; linarith
        obtain ⟨m, hm⟩ := mem_iUnion.mp hzb
        exact meisters_no_hit hpos.isSimple i hD le_rfl hcap0 hzα.le
          (by rw [hcz.1, hβp, hcm.1, hβb, hβa]; linarith [ht.1])
          (by rw [hcz.2.1, hγp, hcm.2.1, hγb, hγa]; linarith [ht.1]) hm (hpos_end_of hzα hm)
    have hsec_mid : InOpenCCWSector (poly.outVec i) (poly.inVec i) (mid - p) := by
      rw [show mid - p = (1 / 2 : ℝ) • poly.outVec i + (1 / 2 : ℝ) • poly.inVec i by
        simp only [mid, outVec_def, inVec_def, p, b, a, i_next, i_prev, Complex.real_smul]
        push_cast; ring]
      exact inOpenCCWSector_of_pos_comb him (by norm_num) (by norm_num)
    obtain ⟨t₀, ht₀_in, ht₀_ioo⟩ := ((hpos.eventually_add_smul_mem_interiorRegion i hsec_mid).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hmid_in : mid ∈ poly.interiorRegion := by
      have hsub := (isPreconnected_Ioc.image _ (by fun_prop : Continuous fun t : ℝ =>
        (1 - t) • p + t • mid).continuousOn).subset_filledHull hmid_disj
        ⟨p + t₀ • (mid - p), ⟨t₀, ⟨ht₀_ioo.1, ht₀_ioo.2.le⟩, by
          simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring⟩,
          (mem_interiorRegion_iff.mp ht₀_in).1⟩
      exact mem_interiorRegion_iff.mpr
        ⟨hsub ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩, disjoint_left.mp hba_disj hmid_ba⟩
    exact ⟨i_next, i_prev, hne_np, hne_n2p, hne_p2n, fun z hz => mem_interiorRegion_iff.mpr
      ⟨(convex_openSegment b a).isPreconnected.subset_filledHull hba_disj
        ⟨mid, hmid_ba, (mem_interiorRegion_iff.mp hmid_in).1⟩ hz, disjoint_left.mp hba_disj hz⟩⟩
  · obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S (fun m => triα p b a (poly m)) hS_ne
    obtain ⟨_, hki, hkn, hkp, hkα, hkβ, hkγ⟩ := Finset.mem_filter.mp hkS
    have hkβ_pos : 0 < triβ p b a (poly k) := hkβ.lt_of_ne' fun h0 =>
      hpos.isSimple.apply_notMem_edgeSet hkp (by rw [Equiv.apply_symm_apply]; exact hki) <| by
        rw [edgeSet, Equiv.apply_symm_apply, affineSegment_eq_segment, segment_symm]
        exact tri_mem_seg_of_β_zero (b := b) hD.ne' hkα hkγ h0
    have hkγ_pos : 0 < triγ p b a (poly k) := hkγ.lt_of_ne' fun h0 =>
      hpos.isSimple.apply_notMem_edgeSet hki hkn <| by
        rw [edgeSet, affineSegment_eq_segment]
        exact tri_mem_seg_of_γ_zero (a := a) hD.ne' hkα hkβ h0
    have hcap_k : ∀ l : Fin n, l ≠ i → l ≠ i_next → l ≠ i_prev →
        triα p b a (poly k) < triα p b a (poly l) →
        triβ p b a (poly l) < 0 ∨ triγ p b a (poly l) < 0 := fun l h1 h2 h3 hα => by
      by_contra hge; push Not at hge
      linarith [hk_max l (Finset.mem_filter.mpr
        ⟨Finset.mem_univ l, h1, h2, h3, by linarith, hge.1, hge.2⟩)]
    have hpk_disj : Disjoint (openSegment ℝ p (poly k)) (poly.boundary ℝ) := by
      rw [disjoint_left]; rintro _ ⟨s, t, hs, ht, hst, rfl⟩ hzb
      have hc := tri_bary_aff (p := p) (b := b) (a := a) hst p (poly k)
      have hkα_lt : triα p b a (poly k) < 1 := by simp only [triα]; linarith
      have hzα : triα p b a (poly k) < triα p b a (s • p + t • poly k) := by
        rw [hc.2.2, hαp]; nlinarith
      obtain ⟨m, hm⟩ := mem_iUnion.mp hzb
      exact meisters_no_hit hpos.isSimple i hD hkα hcap_k hzα.le
        (by rw [hc.1, hβp]; nlinarith) (by rw [hc.2.1, hγp]; nlinarith) hm (hpos_end_of hzα hm)
    have hsec_k : InOpenCCWSector (poly.outVec i) (poly.inVec i) (poly k - p) := by
      rw [show poly k - p =
          triβ p b a (poly k) • poly.outVec i + triγ p b a (poly k) • poly.inVec i by
        conv_lhs => rw [tri_bary_rec hD.ne' (poly k)]
        simp only [outVec_def, inVec_def, p, b, a, i_next, i_prev]; abel]
      exact inOpenCCWSector_of_pos_comb him hkβ_pos hkγ_pos
    obtain ⟨t₀, ht₀_in, ht₀_ioo⟩ := ((hpos.eventually_add_smul_mem_interiorRegion i hsec_k).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
    refine ⟨i, k, hki.symm, hkn, fun he => hkp ((finRotate n).symm_apply_eq.mpr he).symm,
      fun z hz => mem_interiorRegion_iff.mpr
        ⟨(convex_openSegment p (poly k)).isPreconnected.subset_filledHull hpk_disj
          ⟨p + t₀ • (poly k - p), by rw [openSegment_eq_image']; exact ⟨t₀, ht₀_ioo, rfl⟩,
            (mem_interiorRegion_iff.mp ht₀_in).1⟩ hz, disjoint_left.mp hpk_disj hz⟩⟩

/-! ### Polygon Splitting along an Internal Diagonal -/

/-- Left subpolygon `(poly 0, poly 1, …, poly j)` obtained by cutting along `(0, j)`. -/
def splitLeft (poly : Polygon ℂ n) (j : Fin n) : Polygon ℂ (j.val + 1) :=
  ⟨fun k => poly ⟨k.val, by omega⟩⟩

/-- Definitional unfolding of `Polygon.splitLeft`. -/
theorem splitLeft_def (poly : Polygon ℂ n) (j : Fin n) :
    poly.splitLeft j = ⟨fun k => poly ⟨k.val, by omega⟩⟩ := by rfl

/-- Vertex evaluation of `Polygon.splitLeft`. -/
@[simp, grind =] theorem splitLeft_apply (poly : Polygon ℂ n) (j : Fin n) (k : Fin (j.val + 1)) :
    poly.splitLeft j k = poly ⟨k.val, by omega⟩ := by rfl

/-- Right subpolygon `(poly j, poly (j + 1), …, poly (n - 1), poly 0)` obtained by cutting along
`(0, j)`. -/
def splitRight (poly : Polygon ℂ n) (j : Fin n) : Polygon ℂ (n - j.val + 1) :=
  ⟨fun k => if h : k.val < n - j.val then poly ⟨j.val + k.val, by omega⟩
    else poly ⟨0, Nat.pos_of_ne_zero (by have := j.isLt; omega)⟩⟩

/-- Definitional unfolding of `Polygon.splitRight`. -/
theorem splitRight_def (poly : Polygon ℂ n) (j : Fin n) :
    poly.splitRight j =
      ⟨fun k => if h : k.val < n - j.val then poly ⟨j.val + k.val, by omega⟩
        else poly ⟨0, Nat.pos_of_ne_zero (by have := j.isLt; omega)⟩⟩ := by rfl

/-- Vertex evaluation of `Polygon.splitRight`. -/
@[simp, grind =] theorem splitRight_apply (poly : Polygon ℂ n) (j : Fin n)
    (k : Fin (n - j.val + 1)) :
    poly.splitRight j k = if h : k.val < n - j.val then poly ⟨j.val + k.val, by omega⟩
      else poly ⟨0, Nat.pos_of_ne_zero (by have := j.isLt; omega)⟩ := by rfl

private theorem splitRight_eq_splitLeft_iterate_rotate {poly : Polygon ℂ n} {j : Fin n}
    (hj0 : 0 < j.val) :
    poly.splitRight j = (Polygon.rotate^[j.val] poly).splitLeft ⟨n - j.val, by omega⟩ := by
  have : NeZero n := ⟨by have := j.isLt; omega⟩
  rw [splitRight_def, splitLeft_def]; congr 1; funext k
  rw [iterate_rotate_apply]
  split_ifs with hk
  · congr 1; ext; rw [iterate_finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hke : k.val = n - j.val := by have := k.isLt; omega
    congr 1; ext; rw [iterate_finRotate_val]; dsimp
    rw [show k.val + j.val = n by omega, Nat.mod_self]

private theorem interiorRegion_iterate_rotate (poly : Polygon ℂ n) (t : ℕ) :
    (Polygon.rotate^[t] poly).interiorRegion = poly.interiorRegion := by
  induction t generalizing poly with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, interiorRegion_rotate]

private theorem splitLeft_edgeSet_of_lt {poly : Polygon ℂ n} {j : Fin n}
    {k : Fin (j.val + 1)} (hk : k.val < j.val) :
    (poly.splitLeft j).edgeSet ℝ k = poly.edgeSet ℝ ⟨k.val, by omega⟩ := by
  have hjl := j.isLt
  have h1 := finRotate_eq_add_one k (by omega)
  have h2 := finRotate_eq_add_one (⟨k.val, by omega⟩ : Fin n) (by dsimp; omega)
  simp [edgeSet, h1, h2]

private theorem splitLeft_edgeSet_last (poly : Polygon ℂ n) (j : Fin n) :
    (poly.splitLeft j).edgeSet ℝ (Fin.last j.val) =
      affineSegment ℝ (poly j) (poly ⟨0, by have := j.isLt; omega⟩) := by
  rw [edgeSet, finRotate_last]; simp

private theorem splitLeft_isSimple {poly : Polygon ℂ n} (h : poly.IsSimple ℝ)
    {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) :
    (poly.splitLeft j).IsSimple ℝ := by
  have hjl := j.isLt; set p0 : Fin n := ⟨0, by omega⟩
  have hne0j : poly p0 ≠ poly j := fun he =>
    (fun h0 => by have := congrArg Fin.val h0; dsimp [p0] at this; omega) (h.injective he)
  have hdiag_last : ∀ {k : Fin (j.val + 1)} {x : ℂ}, k.val < j.val →
      x ∈ poly.edgeSet ℝ ⟨k.val, by omega⟩ → x ∈ affineSegment ℝ (poly p0) (poly j) →
      (Fin.last j.val = finRotate (j.val + 1) k ∧ x = (poly.splitLeft j) (Fin.last j.val)) ∨
        (k = finRotate (j.val + 1) (Fin.last j.val) ∧ x = (poly.splitLeft j) k) := by
    intro k x hk hxk hxd; rw [affineSegment_eq_segment] at hxd
    rcases mem_segment_iff_open_or_end hxd with ho | rfl | rfl
    · exact absurd (mem_iUnion.mpr ⟨_, hxk⟩) (mem_interiorRegion_iff.mp (hdiag ho)).2
    · right
      have hk0 : k = 0 := by_contra fun h0 => h.apply_notMem_edgeSet
        (fun e => h0 (Fin.ext (by simpa [p0] using congrArg Fin.val e.symm)))
        (fun e => by
          have := congrArg Fin.val e; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)] at this
          dsimp [p0] at this; omega) hxk
      subst hk0; exact ⟨finRotate_last.symm, rfl⟩
    · left
      have hkj : k.val + 1 = j.val := by_contra fun h0 => h.apply_notMem_edgeSet
        (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e => h0 (by
          have := congrArg Fin.val e; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)] at this
          dsimp at this; omega)) hxk
      exact ⟨Fin.ext (by rw [Fin.coe_finRotate_of_add_one_lt (by omega)]; simp [hkj]), rfl⟩
  refine ⟨fun k => ?_, fun k₁ k₂ x hne hx₁ hx₂ => ?_⟩
  · by_cases hk : k.val < j.val
    · have h1 := finRotate_eq_add_one k (by omega)
      have h2 := finRotate_eq_add_one (⟨k.val, by omega⟩ : Fin n) (by dsimp; omega)
      simpa [h1, h2] using h.hasNondegenerateEdges ⟨k.val, by omega⟩
    · have hkl : k = Fin.last j.val := Fin.ext (by have := k.isLt; simp; omega)
      subst hkl; rw [finRotate_last]; simpa using hne0j.symm
  · by_cases h1 : k₁.val < j.val <;> by_cases h2 : k₂.val < j.val
    · rw [splitLeft_edgeSet_of_lt h1] at hx₁; rw [splitLeft_edgeSet_of_lt h2] at hx₂
      rcases h.eq_vertex_of_mem_edgeSet
          (fun he => hne (Fin.ext (by simpa using congrArg Fin.val he))) hx₁ hx₂ with
          ⟨he, rfl⟩ | ⟨he, rfl⟩
      · left; rw [finRotate_eq_add_one (⟨k₁.val, by omega⟩ : Fin n) (by dsimp; omega)] at he
        exact ⟨Fin.ext (by
          rw [Fin.coe_finRotate_of_add_one_lt (by omega)]; exact congrArg Fin.val he), rfl⟩
      · right; rw [finRotate_eq_add_one (⟨k₂.val, by omega⟩ : Fin n) (by dsimp; omega)] at he
        exact ⟨Fin.ext (by
          rw [Fin.coe_finRotate_of_add_one_lt (by omega)]; exact congrArg Fin.val he), rfl⟩
    · have hk2 : k₂ = Fin.last j.val := Fin.ext (by have := k₂.isLt; simp; omega)
      subst hk2; rw [splitLeft_edgeSet_of_lt h1] at hx₁
      rw [splitLeft_edgeSet_last, affineSegment_comm] at hx₂; exact hdiag_last h1 hx₁ hx₂
    · have hk1 : k₁ = Fin.last j.val := Fin.ext (by have := k₁.isLt; simp; omega)
      subst hk1; rw [splitLeft_edgeSet_last, affineSegment_comm] at hx₁
      rw [splitLeft_edgeSet_of_lt h2] at hx₂; exact (hdiag_last h2 hx₂ hx₁).symm
    · exact absurd (Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)) hne

private theorem filledHull_idem {K : Set ℂ} :
    filledHull (filledHull K) ⊆ filledHull K := fun x hx => by
  by_contra hnot
  exact hnot (mem_filledHull_iff.mpr ((mem_filledHull_iff.mp hx).subset
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn fun h => hnot (subset_filledHull h))
      fun y hy hyf => hnot ((mem_filledHull_iff_of_mem_connectedComponentIn hy).mp hyf))))

private theorem splitLeft_isPositivelyOriented {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) :
    (poly.splitLeft j).IsPositivelyOriented := by
  have : NeZero n := ⟨by omega⟩; have hjl := j.isLt; set p0 : Fin n := ⟨0, by omega⟩
  have hsL : (poly.splitLeft j).IsSimple ℝ := splitLeft_isSimple hpos.isSimple hj2 hjn hdiag
  have hfh_sub : filledHull ((poly.splitLeft j).boundary ℝ) ⊆ filledHull (poly.boundary ℝ) := by
    refine (filledHull_mono ?_).trans filledHull_idem
    rintro z hz; obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hlt : k.val < j.val
    · rw [splitLeft_edgeSet_of_lt hlt] at hk; exact subset_filledHull (mem_iUnion.mpr ⟨_, hk⟩)
    · have hkl : k = Fin.last j.val := Fin.ext (by have := k.isLt; simp; omega)
      rw [hkl, splitLeft_edgeSet_last, affineSegment_eq_segment] at hk
      rcases mem_segment_iff_open_or_end hk with ho | rfl | rfl
      · exact (mem_interiorRegion_iff.mp
          (hdiag (openSegment_symm (𝕜 := ℝ) (poly j) (poly p0) ▸ ho))).1
      · exact subset_filledHull (poly.apply_mem_boundary ℝ j)
      · exact subset_filledHull (poly.apply_mem_boundary ℝ p0)
  by_contra hneg
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrotL : finRotate (j.val + 1) 0 = ⟨1, by omega⟩ :=
    finRotate_eq_add_one (0 : Fin (j.val + 1)) (by rw [Fin.val_zero]; omega)
  have hrotP : finRotate n p0 = ⟨1, by omega⟩ := finRotate_eq_add_one p0 (by dsimp [p0]; omega)
  have hed : (poly.splitLeft j).edgePath ℝ 0 (1 / 2) = poly.edgePath ℝ p0 (1 / 2) := by
    simp only [edgePath, hrotL, hrotP, splitLeft_apply]; rfl
  have hout : (poly.splitLeft j).outVec 0 = poly.outVec p0 := by
    simp only [outVec_def, hrotL, hrotP, splitLeft_apply]; rfl
  obtain ⟨ε, hL, hP⟩ := ((hsL.right_eventually_mem_interiorRegion_of_not_pos hneg 0 hhalf).and
    (hpos.right_eventually_notMem_filledHull p0 hhalf)).exists
  rw [hed, hout] at hL; exact hP (hfh_sub (mem_interiorRegion_iff.mp hL).1)

/-- Splitting a positively oriented simple polygon along an internal diagonal `(0, j)` yields two
strictly smaller positively oriented simple polygons. -/
theorem IsPositivelyOriented.split_isPositivelyOriented {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) :
    (poly.splitLeft j).IsPositivelyOriented ∧ (poly.splitRight j).IsPositivelyOriented := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨splitLeft_isPositivelyOriented hpos hj2 hjn hdiag, ?_⟩
  rw [splitRight_eq_splitLeft_iterate_rotate (by omega)]
  refine splitLeft_isPositivelyOriented (hpos.iterate_rotate j.val) (by dsimp; omega)
    (by dsimp; omega) ?_
  have hrot0 : (Polygon.rotate^[j.val] poly) ⟨0, by omega⟩ = poly j := by
    rw [iterate_rotate_apply]; congr 1; ext; rw [iterate_finRotate_val]; dsimp
    rw [zero_add, Nat.mod_eq_of_lt j.isLt]
  have hrotj : (Polygon.rotate^[j.val] poly) ⟨n - j.val, by omega⟩ = poly ⟨0, by omega⟩ := by
    rw [iterate_rotate_apply]; congr 1; ext; rw [iterate_finRotate_val]; dsimp
    rw [show n - j.val + j.val = n by omega, Nat.mod_self]
  rw [hrot0, hrotj, interiorRegion_iterate_rotate, openSegment_symm]; exact hdiag

private theorem splitLeft_sum_eq {poly : Polygon ℂ n} {j : Fin n} (hj2 : 2 ≤ j.val)
    (hjn : j.val + 2 ≤ n) (Φ : ℂ → ℂ → ℝ) :
    ∑ k : Fin (j.val + 1), Φ ((poly.splitLeft j).outVec k) ((poly.splitLeft j).inVec k) =
      Φ (poly.outVec ⟨0, by omega⟩) (poly j - poly ⟨0, by omega⟩) +
      Φ (poly ⟨0, by omega⟩ - poly j) (poly.inVec j) +
      ∑ k ∈ Finset.Ioo 0 j.val,
        if hk : k < n then Φ (poly.outVec ⟨k, hk⟩) (poly.inVec ⟨k, hk⟩) else 0 := by
  set p0 : Fin n := ⟨0, by omega⟩
  let fL : Fin (j.val + 1) → ℝ :=
    fun k => Φ ((poly.splitLeft j).outVec k) ((poly.splitLeft j).inVec k)
  let gL : ℕ → ℝ := fun m => if hm : m < j.val + 1 then fL ⟨m, hm⟩ else 0
  have h0_out : (poly.splitLeft j).outVec 0 = poly.outVec p0 := by
    have h1 := finRotate_eq_add_one (0 : Fin (j.val + 1)) (by simp; omega)
    have h2 := finRotate_eq_add_one p0 (by dsimp [p0]; omega)
    simp only [outVec_def, h1, h2, splitLeft_apply]; rfl
  have h0_in : (poly.splitLeft j).inVec 0 = poly j - poly p0 := by
    have hs : (finRotate (j.val + 1)).symm 0 = Fin.last j.val :=
      (finRotate (j.val + 1)).symm_apply_eq.mpr finRotate_last.symm
    simp only [inVec_def, hs, splitLeft_apply]; rfl
  have hl_out : (poly.splitLeft j).outVec (Fin.last j.val) = poly p0 - poly j := by
    simp only [outVec_def, finRotate_last, splitLeft_apply]; rfl
  have hl_in : (poly.splitLeft j).inVec (Fin.last j.val) = poly.inVec j := by
    simp [inVec_def, finRotate_symm_eq_sub_one (Fin.last j.val) (by simp; omega),
      finRotate_symm_eq_sub_one j (by omega)]
  have hrange : ∑ k : Fin (j.val + 1), fL k = ∑ m ∈ Finset.range (j.val + 1), gL m := by
    rw [← Fin.sum_univ_eq_sum_range gL (j.val + 1)]
    exact Finset.sum_congr rfl fun k _ => by simp only [gL, k.isLt, ↓reduceDIte]
  rw [hrange, Finset.sum_range_succ, show j.val = (j.val - 1) + 1 by omega, Finset.sum_range_succ']
  have hmid_eq : ∑ x ∈ Finset.range (j.val - 1), gL (x + 1) =
      ∑ k ∈ Finset.Ioo 0 j.val,
        if hk : k < n then Φ (poly.outVec ⟨k, hk⟩) (poly.inVec ⟨k, hk⟩) else 0 := by
    refine Finset.sum_bij (fun x _ => x + 1) (fun x hx => by simp at hx ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - 1, by simp at hk ⊢; omega, by simp at hk; omega⟩) (fun x hx => ?_)
    simp only [Finset.mem_range] at hx
    have hlt1 : x + 1 < j.val + 1 := by omega
    have hlt2 : x + 1 < n := by omega
    simp only [gL, hlt1, hlt2, ↓reduceDIte, fL, outVec_def, inVec_def,
      finRotate_eq_add_one (⟨x + 1, hlt1⟩ : Fin (j.val + 1)) (by dsimp; omega),
      finRotate_eq_add_one (⟨x + 1, hlt2⟩ : Fin n) (by dsimp; omega),
      finRotate_symm_eq_sub_one (⟨x + 1, hlt1⟩ : Fin (j.val + 1)) (by dsimp; omega),
      finRotate_symm_eq_sub_one (⟨x + 1, hlt2⟩ : Fin n) (by dsimp; omega), splitLeft_apply]
  rw [hmid_eq]
  simp only [gL, show (j.val - 1) + 1 = j.val by omega, lt_add_iff_pos_right,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [show (⟨j.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val from rfl,
    show (⟨0, by omega⟩ : Fin (j.val + 1)) = 0 from rfl]
  simp only [fL, h0_out, h0_in, hl_out, hl_in]; ring

/-- Additive splitting of a sector-measure sum across an internal diagonal `(0, j)`. -/
theorem IsPositivelyOriented.sum_sectorMeasure_split {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion)
    {Φ : ℂ → ℂ → ℝ}
    (h_add : ∀ u v w : ℂ, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      0 < ccwAngle u w → ccwAngle u w < ccwAngle u v → Φ u w + Φ w v = Φ u v) :
    ∑ k : Fin n, Φ (poly.outVec k) (poly.inVec k) =
      (∑ k : Fin (j.val + 1), Φ ((poly.splitLeft j).outVec k) ((poly.splitLeft j).inVec k)) +
      (∑ k : Fin (n - j.val + 1),
        Φ ((poly.splitRight j).outVec k) ((poly.splitRight j).inVec k)) := by
  have : NeZero n := ⟨by omega⟩; set p0 : Fin n := ⟨0, by omega⟩
  have hne0j : poly j ≠ poly p0 := fun he =>
    (fun h0 => by have := congrArg Fin.val h0; dsimp [p0] at this; omega)
      (hpos.isSimple.injective he)
  have hsec0 := hpos.inOpenCCWSector_of_openSegment_subset p0 hne0j hdiag
  have hsecj := hpos.inOpenCCWSector_of_openSegment_subset j hne0j.symm
    (openSegment_symm (𝕜 := ℝ) (poly p0) (poly j) ▸ hdiag)
  obtain ⟨h0_ne, h0_pos, h0_lt⟩ := inOpenCCWSector_iff.mp hsec0
  obtain ⟨hj_ne, hj_pos, hj_lt⟩ := inOpenCCWSector_iff.mp hsecj
  have hsplit0 := h_add _ _ _ (hpos.isSimple.outVec_ne_zero p0) (hpos.isSimple.inVec_ne_zero p0)
    h0_ne h0_pos h0_lt
  have hsplitj := h_add _ _ _ (hpos.isSimple.outVec_ne_zero j) (hpos.isSimple.inVec_ne_zero j)
    hj_ne hj_pos hj_lt
  let fP : Fin n → ℝ := fun k => Φ (poly.outVec k) (poly.inVec k)
  let gP : ℕ → ℝ := fun m => if hm : m < n then fP ⟨m, hm⟩ else 0
  have hsumL := splitLeft_sum_eq (poly := poly) hj2 hjn Φ
  have hsumR : ∑ k : Fin (n - j.val + 1),
      Φ ((poly.splitRight j).outVec k) ((poly.splitRight j).inVec k) =
      Φ (poly.outVec j) (poly p0 - poly j) + Φ (poly j - poly p0) (poly.inVec p0) +
      ∑ k ∈ Finset.Ioo j.val n, gP k := by
    rw [splitRight_eq_splitLeft_iterate_rotate (by omega),
      splitLeft_sum_eq (j := ⟨n - j.val, by omega⟩) (by dsimp; omega) (by dsimp; omega) Φ]
    have hiter_vecs : ∀ (t : ℕ) (P : Polygon ℂ n) (k : Fin n),
        (Polygon.rotate^[t] P).outVec k = P.outVec ((finRotate n)^[t] k) ∧
        (Polygon.rotate^[t] P).inVec k = P.inVec ((finRotate n)^[t] k) := fun t => by
      induction t with
      | zero => intro _ _; exact ⟨rfl, rfl⟩
      | succ t ih =>
        intro P k; rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
        simpa only [outVec_rotate, inVec_rotate] using ih P.rotate k
    have h0' : (finRotate n)^[j.val] ⟨0, by omega⟩ = j :=
      Fin.ext (by rw [iterate_finRotate_val]; dsimp; rw [zero_add, Nat.mod_eq_of_lt j.isLt])
    have hj' : (finRotate n)^[j.val] ⟨n - j.val, by omega⟩ = p0 :=
      Fin.ext (by
        rw [iterate_finRotate_val]; dsimp; rw [show n - j.val + j.val = n by omega, Nat.mod_self])
    rw [(hiter_vecs j.val poly _).1, (hiter_vecs j.val poly _).2,
      iterate_rotate_apply, iterate_rotate_apply, h0', hj']
    congr 1
    refine Finset.sum_bij (fun m _ => j.val + m) (fun m hm => by simp at hm ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - j.val, by simp at hk ⊢; omega, by simp at hk; omega⟩) (fun m hm => ?_)
    simp only [Finset.mem_Ioo] at hm
    have hm1 : m < n := by omega
    have hm2 : j.val + m < n := by omega
    simp only [hm1, hm2, ↓reduceDIte, gP, fP, (hiter_vecs j.val poly _).1,
      (hiter_vecs j.val poly _).2]
    rw [show (finRotate n)^[j.val] ⟨m, hm1⟩ = ⟨j.val + m, hm2⟩ from
      Fin.ext (by rw [iterate_finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
  have hsumP : ∑ k : Fin n, fP k =
      fP p0 + fP j + (∑ k ∈ Finset.Ioo 0 j.val, gP k) + ∑ k ∈ Finset.Ioo j.val n, gP k := by
    have hfr : ∑ k : Fin n, fP k = ∑ m ∈ Finset.range n, gP m := by
      rw [← Fin.sum_univ_eq_sum_range gP n]
      exact Finset.sum_congr rfl fun k _ => by simp only [gP, k.isLt, ↓reduceDIte]
    have hpart : Finset.range n = {0} ∪ ({j.val} ∪ (Finset.Ioo 0 j.val ∪ Finset.Ioo j.val n)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    rw [hfr, hpart, Finset.sum_union (by simp; omega), Finset.sum_union (by simp),
      Finset.sum_union (by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Ioo] at h1 h2; omega)]
    simp only [Finset.sum_singleton, gP, show 0 < n by omega, j.isLt, ↓reduceDIte]; ring
  change ∑ k, fP k = _
  rw [hsumP, hsumL, hsumR]; simp only [fP, gP] at hsplit0 hsplitj ⊢; linarith

end EarClipping

/-! ### Section 4: Generalized Polygon Angle-Sum Theorems and Planar Witnesses -/

section AngleSumsAndWitnesses

/-- **Generalized simple-polygon angle-sum theorem**: for any positively oriented simple `n`-gon
and any centrally symmetric additive sector measure `Φ : ℂ → ℂ → ℝ`, the sum of vertex `Φ`-angles
equals `(n - 2) * π`. -/
theorem IsPositivelyOriented.sum_sectorMeasure_eq {n : ℕ} {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {Φ : ℂ → ℂ → ℝ}
    (h_straight : ∀ u : ℂ, u ≠ 0 → Φ u (-u) = π)
    (h_add : ∀ u v w : ℂ, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      0 < ccwAngle u w → ccwAngle u w < ccwAngle u v → Φ u w + Φ w v = Φ u v)
    (h_neg : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 → Φ (-u) (-v) = Φ u v) :
    ∑ i : Fin n, Φ (poly.outVec i) (poly.inVec i) = ((n : ℝ) - 2) * π := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h3 : 3 ≤ n := hpos.three_le; have : NeZero n := ⟨by omega⟩
    have hsum_rot : ∀ (k : ℕ) (Q : Polygon ℂ n),
        ∑ i : Fin n, Φ ((Polygon.rotate^[k] Q).outVec i) ((Polygon.rotate^[k] Q).inVec i) =
          ∑ i : Fin n, Φ (Q.outVec i) (Q.inVec i) := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro Q; rw [Function.iterate_succ_apply, ihk Q.rotate]
        simp only [outVec_rotate, inVec_rotate]
        exact Equiv.sum_comp (finRotate n) (fun j => Φ (Q.outVec j) (Q.inVec j))
    rcases eq_or_lt_of_le h3 with rfl | h4
    · obtain ⟨i₀, hmin⟩ := exists_lexMin_vertex poly
      let Q : Polygon ℂ 3 := Polygon.rotate^[i₀.val] poly
      have hQ0 : Q 0 = poly i₀ := by
        rw [iterate_rotate_apply]; congr 1
        exact Fin.ext (by rw [iterate_finRotate_val]; simp [Nat.mod_eq_of_lt i₀.isLt])
      have him := (hpos.iterate_rotate i₀.val).im_div_pos_of_lexMin (i := 0) fun k => by
        rw [hQ0, iterate_rotate_apply]; exact hmin _
      have hrot : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 ∧
          (finRotate 3).symm 0 = 2 ∧ (finRotate 3).symm 1 = 0 ∧ (finRotate 3).symm 2 = 1 :=
        ⟨rfl, rfl, rfl, (finRotate 3).symm_apply_eq.mpr rfl,
          (finRotate 3).symm_apply_eq.mpr rfl, (finRotate 3).symm_apply_eq.mpr rfl⟩
      rw [← hsum_rot i₀.val poly, Fin.sum_univ_three]
      simp only [outVec_def, inVec_def, hrot] at him ⊢
      rw [triangle_sectorMeasure_sum h_straight h_add h_neg him]; norm_num
    · obtain ⟨i₀, j₀, hdiag0⟩ := hpos.exists_internalDiagonal h4
      let Q : Polygon ℂ n := Polygon.rotate^[i₀.val] poly
      have hQpos : Q.IsPositivelyOriented := hpos.iterate_rotate i₀.val
      have hiter_inv : ∀ (t : ℕ) (P : Polygon ℂ n) (a b : Fin n),
          P.IsInternalDiagonal ((finRotate n)^[t] a) ((finRotate n)^[t] b) →
          (Polygon.rotate^[t] P).IsInternalDiagonal a b := fun t => by
        induction t with
        | zero => intro _ _ _ h; exact h
        | succ t iht =>
          intro P a b h; rw [Function.iterate_succ_apply]
          refine iht P.rotate a b ?_; rw [isInternalDiagonal_rotate_iff]
          simpa [Function.iterate_succ_apply'] using h
      let j : Fin n := ((finRotate n).symm)^[i₀.val] j₀
      have hj_diag : Q.IsInternalDiagonal ⟨0, by omega⟩ j := by
        refine hiter_inv i₀.val poly ⟨0, by omega⟩ j ?_
        have h1 : (finRotate n)^[i₀.val] ⟨0, by omega⟩ = i₀ :=
          Fin.ext (by rw [iterate_finRotate_val]; dsimp; rw [zero_add, Nat.mod_eq_of_lt i₀.isLt])
        have h2 : (finRotate n)^[i₀.val] j = j₀ :=
          ((finRotate n).right_inv.iterate i₀.val) j₀
        rwa [h1, h2]
      have hj2 : 2 ≤ j.val := by
        have hne0 : j.val ≠ 0 := fun h => hj_diag.1.symm (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h => by
          have h1 := hj_diag.2.1; rw [finRotate_eq_add_one ⟨0, by omega⟩ (by dsimp; omega)] at h1
          exact h1 (Fin.ext h)
        omega
      have hjn : j.val + 2 ≤ n := by
        have hne_last : j.val ≠ n - 1 := fun h => hj_diag.2.2.1 <|
          (Fin.ext (by rw [finRotate_val_eq, h, show n - 1 + 1 = n by omega, Nat.mod_self])).symm
        have := j.isLt; omega
      obtain ⟨hLpos, hRpos⟩ := hQpos.split_isPositivelyOriented hj2 hjn hj_diag.2.2.2
      rw [← hsum_rot i₀.val poly, hQpos.sum_sectorMeasure_split hj2 hjn hj_diag.2.2.2 h_add,
        ih (j.val + 1) (by omega) hLpos, ih (n - j.val + 1) (by omega) hRpos]
      have hsub : ((n - j.val : ℕ) : ℝ) = (n : ℝ) - (j.val : ℝ) := Nat.cast_sub j.isLt.le
      push_cast; rw [hsub]; ring

/-- **Interior angle sum of a positively oriented simple polygon**:
`∑ i : Fin n, poly.interiorAngle i = (n - 2) * π`. -/
theorem IsPositivelyOriented.sum_interiorAngle_eq {n : ℕ} {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) :
    ∑ i : Fin n, poly.interiorAngle i = ((n : ℝ) - 2) * π := by
  simp only [interiorAngle_def]
  exact hpos.sum_sectorMeasure_eq (Φ := ccwAngle) (fun _ hu => ccwAngle_neg_right hu)
    (fun _ _ _ hu hv hw _ hlt => ccwAngle_add_ccwAngle hu hv hw hlt.le)
    (fun u v _ _ => ccwAngle_neg_neg u v)

/-! ### Planar Witnesses (Convex, Non-Convex Reflex, and Clockwise) -/

/-- Counterclockwise unit square `(0, 1, 1 + i, i)` in `ℂ`. -/
noncomputable def unitSquareComplex : Polygon ℂ 4 := ⟨![0, 1, 1 + I, I]⟩

/-- Definitional unfolding of `Polygon.unitSquareComplex`. -/
theorem unitSquareComplex_def : unitSquareComplex = ⟨![0, 1, 1 + I, I]⟩ := by rfl

@[simp, grind =] theorem unitSquareComplex_zero : unitSquareComplex 0 = 0 := by rfl

@[simp, grind =] theorem unitSquareComplex_one : unitSquareComplex 1 = 1 := by rfl

@[simp, grind =] theorem unitSquareComplex_two : unitSquareComplex 2 = 1 + I := by rfl

@[simp, grind =] theorem unitSquareComplex_three : unitSquareComplex 3 = I := by rfl

/-- The counterclockwise unit square in `ℂ` is simple. -/
theorem isSimple_unitSquareComplex : unitSquareComplex.IsSimple ℝ := by
  refine ⟨fun i => by fin_cases i <;> simp [finRotate_apply, Complex.ext_iff],
    fun i j x hij hi hj => ?_⟩
  rw [edgeSet, affineSegment_eq_segment] at hi hj
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi; obtain ⟨u, v, hu, hv, huv, heq⟩ := hj
  have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;> simp [finRotate_apply] at hij hre him
  all_goals first
    | linarith
    | (refine Or.inl ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)
    | (refine Or.inr ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)

/-- Positive convex witness: `unitSquareComplex` is positively oriented. -/
theorem isPositivelyOriented_unitSquareComplex : unitSquareComplex.IsPositivelyOriented := by
  refine (isSimple_unitSquareComplex.isPositivelyOriented_iff_im_div_pos_at_lexMin (i := 0)
    (fun k => by fin_cases k <;> simp)).mpr ?_
  have hrot : finRotate 4 0 = 1 ∧ (finRotate 4).symm 0 = 3 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  simp [inVec_def, outVec_def, hrot]

/-- Negative witness: the clockwise (reversed) unit square is not positively oriented. -/
theorem not_isPositivelyOriented_reverse_unitSquareComplex :
    ¬ unitSquareComplex.reverse.IsPositivelyOriented :=
  isPositivelyOriented_unitSquareComplex.not_reverse

/-- Sum of interior angles of `unitSquareComplex` equals `2π`. -/
theorem sum_interiorAngle_unitSquareComplex :
    ∑ i : Fin 4, unitSquareComplex.interiorAngle i = 2 * π := by
  rw [isPositivelyOriented_unitSquareComplex.sum_interiorAngle_eq]; norm_num

/-- Counterclockwise non-convex dart `(0, 3, 1 + i, 3i)` in `ℂ` with a reflex vertex at `1 + i`. -/
noncomputable def dartComplex : Polygon ℂ 4 := ⟨![0, 3, 1 + I, 3 * I]⟩

/-- Definitional unfolding of `Polygon.dartComplex`. -/
theorem dartComplex_def : dartComplex = ⟨![0, 3, 1 + I, 3 * I]⟩ := by rfl

@[simp, grind =] theorem dartComplex_zero : dartComplex 0 = 0 := by rfl

@[simp, grind =] theorem dartComplex_one : dartComplex 1 = 3 := by rfl

@[simp, grind =] theorem dartComplex_two : dartComplex 2 = 1 + I := by rfl

@[simp, grind =] theorem dartComplex_three : dartComplex 3 = 3 * I := by rfl

/-- The non-convex dart `dartComplex` is simple. -/
theorem isSimple_dartComplex : dartComplex.IsSimple ℝ := by
  refine ⟨fun i => by fin_cases i <;> simp [finRotate_apply, Complex.ext_iff],
    fun i j x hij hi hj => ?_⟩
  rw [edgeSet, affineSegment_eq_segment] at hi hj
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi; obtain ⟨u, v, hu, hv, huv, heq⟩ := hj
  have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;> simp [finRotate_apply] at hij hre him
  all_goals first
    | linarith
    | (refine Or.inl ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)
    | (refine Or.inr ⟨by decide, Complex.ext ?_ ?_⟩ <;> simp <;> linarith)

/-- Positive non-convex witness: `dartComplex` is positively oriented. -/
theorem isPositivelyOriented_dartComplex : dartComplex.IsPositivelyOriented := by
  refine (isSimple_dartComplex.isPositivelyOriented_iff_im_div_pos_at_lexMin (i := 0)
    (fun k => by fin_cases k <;> simp)).mpr ?_
  have hrot : finRotate 4 0 = 1 ∧ (finRotate 4).symm 0 = 3 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  simp [inVec_def, outVec_def, hrot]

/-- Vertex `2` (`1 + i`) of `dartComplex` is a strictly reflex vertex (interior angle `> π`). -/
theorem pi_lt_interiorAngle_dartComplex_two : π < dartComplex.interiorAngle 2 := by
  rw [interiorAngle_def, pi_lt_ccwAngle_iff]
  have hrot : finRotate 4 2 = 3 ∧ (finRotate 4).symm 2 = 1 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  simp only [inVec_def, outVec_def, hrot, dartComplex_one, dartComplex_two, dartComplex_three,
    Complex.div_im, Complex.normSq_apply]; norm_num

/-- Sum of interior angles of the non-convex dart `dartComplex` equals `2π`. -/
theorem sum_interiorAngle_dartComplex :
    ∑ i : Fin 4, dartComplex.interiorAngle i = 2 * π := by
  rw [isPositivelyOriented_dartComplex.sum_interiorAngle_eq]; norm_num

end AngleSumsAndWitnesses

end Polygon
