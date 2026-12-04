module

public import PaperLib.KnotTheory.Grid.Legendrian
public import TauCeti.KnotTheory.Grid.Homology.Tau

import TauCeti.KnotTheory.Grid.TorusLink.Tau

/-!
# Ozsváth–Szabó–Thurston Grading Formula and Parity-Protected Grid Bennequin Bounds

Building on the planar writhe, Legendrian corner cusp sets, and canonical northeast grid states in
`PaperLib.KnotTheory.Grid.Legendrian`, this module proves the Ozsváth–Szabó–Thurston grading
theorem for `G.X` and `G.xPlus`, establishes universal evenness of `G.doubleRotationNumber` to
define the integral rotation number `G.rotationNumber`, proves non-torsion criteria and
parity-protected grid Bennequin bounds against the concordance invariant `IsKnot.tau`, and evaluates
writhe, Thurston–Bennequin number, and rotation number on standard unknot and trefoil grids.

## Main declarations

- `TauCeti.GridDiagram.maslovXℤ_xPlus`, `TauCeti.GridDiagram.maslovOℤ_oPlus`,
  `TauCeti.GridDiagram.alexanderTwoℤ_X`, `TauCeti.GridDiagram.alexanderTwoℤ_xPlus`,
  `TauCeti.GridDiagram.maslovOℤ_X_eq`, `TauCeti.GridDiagram.maslovOℤ_xPlus_eq`,
  `TauCeti.GridDiagram.even_doubleRotationNumber`, `TauCeti.GridDiagram.rotationNumber`,
  `TauCeti.GridDiagram.two_mul_rotationNumber`,
  `TauCeti.GridDiagram.maslovOℤ_X_eq_thurstonBennequin_sub_rotationNumber`,
  `TauCeti.GridDiagram.maslovOℤ_xPlus_eq_thurstonBennequin_add_rotationNumber`: the
  Ozsváth–Szabó–Thurston grading theorem and integral rotation number.
- `TauCeti.GridDiagram.X_pow_smul_XPlusClass_ne_zero`,
  `TauCeti.GridDiagram.IsKnot.X_pow_smul_XPlusClass_ne_zero`,
  `TauCeti.GridDiagram.IsKnot.alexanderℤ_xPlus_mem_nonTorsionDegrees`,
  `IsKnot.thurstonBennequin_sub_rotationNumber_le_of_even_unblockedRectangles_X`,
  `IsKnot.thurstonBennequin_add_rotationNumber_le_of_even_unblockedRectangles_xPlus`,
  `TauCeti.GridDiagram.IsKnot.thurstonBennequin_add_abs_rotationNumber_le`: non-torsion criteria and
  parity-protected grid Bennequin bounds.
- `TauCeti.GridDiagram.writhe_unknot`, `TauCeti.GridDiagram.thurstonBennequin_unknot_zero`,
  `TauCeti.GridDiagram.rotationNumber_unknot_zero`, `TauCeti.GridDiagram.writhe_torusLink_one_two`,
  `TauCeti.GridDiagram.thurstonBennequin_torusLink_one_two`,
  `TauCeti.GridDiagram.rotationNumber_torusLink_one_two`,
  `TauCeti.GridDiagram.thurstonBennequin_add_abs_rotationNumber_torusLink_one_two`: concrete
  evaluations and Bennequin tightness on `torusLink 1 2`.
-/

public section

open Set Function MvPolynomial

namespace TauCeti.GridDiagram

variable {n : ℕ}

/-! ### Ozsváth–Szabó–Thurston grading formula and integral rotation number -/

section OSTGrading

/-- The integer $X$-Maslov grading of `G.xPlus` equals $1 - n$. -/
theorem maslovXℤ_xPlus (G : GridDiagram n) : G.maslovXℤ G.xPlus = 1 - (n : ℤ) := by
  rw [← G.maslovOℤ_swapMarkings, ← G.swapMarkings.maslovOℤ_rotate_halfTurn,
    swapMarkings_rotate, maslovOℤ_swapMarkings, G.halfTurn_xPlus, G.rotate.maslovXℤ_X]

/-- The integer $O$-Maslov grading of `G.oPlus` equals $1 - n$. -/
theorem maslovOℤ_oPlus (G : GridDiagram n) : G.maslovOℤ G.oPlus = 1 - (n : ℤ) := by
  simpa using G.swapMarkings.maslovXℤ_xPlus

/-- On `G.X`, twice the integer Alexander grading coincides with the integer $O$-Maslov grading. -/
theorem alexanderTwoℤ_X (G : GridDiagram n) : G.alexanderTwoℤ G.X = G.maslovOℤ G.X := by
  rw [alexanderTwoℤ_def, maslovXℤ_X]; ring

/-- On `G.xPlus`, twice the integer Alexander grading coincides with the integer $O$-Maslov
grading. -/
theorem alexanderTwoℤ_xPlus (G : GridDiagram n) :
    G.alexanderTwoℤ G.xPlus = G.maslovOℤ G.xPlus := by
  rw [alexanderTwoℤ_def, maslovXℤ_xPlus]; ring

private def vStep (G : GridDiagram n) (p : Fin n × Fin n) : ℤ :=
  (if p.2 < G.O p.1 then 1 else 0) - (if p.2 < G.X p.1 then 1 else 0)

private def hStep (G : GridDiagram n) (p : Fin n × Fin n) : ℤ :=
  (if p.1 < G.O.transpose p.2 then 1 else 0) - (if p.1 < G.X.transpose p.2 then 1 else 0)

private theorem step_eq_of_mem_uIoo {a b x : Fin n} (h : x ∈ uIoo a b) :
    (if x < a then (1 : ℤ) else 0) - (if x < b then 1 else 0) = if b < a then 1 else -1 := by
  rcases mem_uIoo.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [not_lt_of_gt h1, h2, not_lt_of_gt (h1.trans h2)]
  · simp [h2, not_lt_of_gt h1, h1.trans h2]

private theorem vStep_mul_hStep_of_isCrossing (G : GridDiagram n) {p : Fin n × Fin n}
    (hp : G.IsCrossing p) : vStep G p * hStep G p = (G.crossingSign p : ℤ) := by
  rcases p with ⟨c, r⟩; obtain ⟨h1, h2⟩ := G.isCrossing_iff.mp hp
  change ((if r < G.O c then (1 : ℤ) else 0) - (if r < G.X c then 1 else 0)) *
    ((if c < G.O.transpose r then (1 : ℤ) else 0) - (if c < G.X.transpose r then 1 else 0)) = _
  rw [step_eq_of_mem_uIoo h1, step_eq_of_mem_uIoo h2]
  by_cases hs : G.X c < G.O c ↔ G.X.transpose r < G.O.transpose r
  · rw [G.crossingSign_eq_one_iff.mpr hs]
    by_cases hv : G.X c < G.O c
    · rw [ite_eq_left hv, ite_eq_left (hs.mp hv)]; rfl
    · rw [ite_eq_right hv, ite_eq_right (mt hs.mpr hv)]; rfl
  · rw [G.crossingSign_eq_neg_one_iff.mpr hs]
    by_cases hv : G.X c < G.O c
    · rw [ite_eq_left hv, ite_eq_right fun h ↦ hs ⟨fun _ ↦ h, fun _ ↦ hv⟩]; rfl
    · rw [ite_eq_right hv, ite_eq_left (by tauto)]; rfl

private theorem step_eq_zero_of_not_mem_uIoo {a b x : Fin n} (ha : x ≠ a) (hb : x ≠ b)
    (h : x ∉ uIoo a b) : (if x < a then (1 : ℤ) else 0) - (if x < b then 1 else 0) = 0 := by
  rw [mem_uIoo, not_or, not_and, not_and] at h
  by_cases hxa : x < a
  · have hxb : x < b := by
      by_contra hnb; exact h.2 (lt_of_le_of_ne (not_lt.mp hnb) hb.symm) hxa
    simp [hxa, hxb]
  · simp [hxa, fun hxb ↦ h.1 (lt_of_le_of_ne (not_lt.mp hxa) ha.symm) hxb]

private theorem neg_mul_neg_ind_eq_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (-(if P then (1 : ℤ) else 0)) * (-(if Q then 1 else 0)) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left ⟨hP, hQ⟩]; rfl
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right fun h ↦ hQ h.2]; rfl
  · rw [ite_eq_right hP, neg_zero, zero_mul, ite_eq_right fun h ↦ hP h.1]
  · rw [ite_eq_right hP, neg_zero, zero_mul, ite_eq_right fun h ↦ hP h.1]

private theorem mul_ind_eq_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℤ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left ⟨hP, hQ⟩]; rfl
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right fun h ↦ hQ h.2]; rfl
  · rw [ite_eq_right hP, zero_mul, ite_eq_right fun h ↦ hP h.1]
  · rw [ite_eq_right hP, zero_mul, ite_eq_right fun h ↦ hP h.1]

private theorem vStep_mul_hStep_of_not_isCrossing (G : GridDiagram n) {p : Fin n × Fin n}
    (hp : ¬ G.IsCrossing p) : vStep G p * hStep G p =
      (if p.2 = G.O p.1 ∧ p.1 ∈ G.swOCorners then 1 else 0) +
        (if p.2 = G.X p.1 ∧ p.1 ∈ G.swXCorners then 1 else 0) := by
  rcases p with ⟨c, r⟩
  have hOeq : r = G.O c ↔ c = G.O.transpose r :=
    ⟨fun h ↦ by rw [h, G.O.transpose_apply_apply], fun h ↦ by rw [h, G.O.apply_transpose_apply]⟩
  have hXeq : r = G.X c ↔ c = G.X.transpose r :=
    ⟨fun h ↦ by rw [h, G.X.transpose_apply_apply], fun h ↦ by rw [h, G.X.apply_transpose_apply]⟩
  by_cases hrO : r = G.O c
  · have hrX : r ≠ G.X c := hrO ▸ G.disjoint c; subst hrO
    simp only [vStep, hStep, mem_swOCorners, mem_swXCorners, true_and, hrX, false_and, ite_false,
      add_zero, lt_irrefl, zero_sub, G.O.transpose_apply_apply]
    exact neg_mul_neg_ind_eq_and _ _
  · by_cases hrX : r = G.X c
    · subst hrX
      simp only [vStep, hStep, mem_swOCorners, mem_swXCorners, hrO, false_and, ite_false,
        zero_add, true_and, lt_irrefl, sub_zero, G.X.transpose_apply_apply]
      exact mul_ind_eq_and _ _
    · simp only [hrO, hrX, false_and, ite_false, add_zero]
      rcases not_and_or.mp (mt G.isCrossing_iff.mpr hp) with hp1 | hp2
      · rw [show vStep G (c, r) = 0 from step_eq_zero_of_not_mem_uIoo hrO hrX hp1, zero_mul]
      · rw [show hStep G (c, r) = 0 from
          step_eq_zero_of_not_mem_uIoo (mt hOeq.mpr hrO) (mt hXeq.mpr hrX) hp2, mul_zero]

private theorem sum_vStep_mul_hStep_eq_writhe_add (G : GridDiagram n) :
    (∑ p : Fin n × Fin n, vStep G p * hStep G p) =
      G.writhe + G.swOCorners.card + G.swXCorners.card := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) G.IsCrossing
    (fun p ↦ vStep G p * hStep G p)).symm
  have hcross : (∑ p ∈ Finset.univ.filter G.IsCrossing, vStep G p * hStep G p) = G.writhe := by
    rw [writhe_def, show Finset.univ.filter G.IsCrossing = G.crossings by ext p; simp]
    exact Finset.sum_congr rfl fun p hp ↦ vStep_mul_hStep_of_isCrossing G (G.mem_crossings.mp hp)
  have hncross : (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ G.IsCrossing p), vStep G p * hStep G p) =
      (G.swOCorners.card : ℤ) + G.swXCorners.card := by
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ G.IsCrossing p), vStep G p * hStep G p =
        ∑ p : Fin n × Fin n, ((if p.2 = G.O p.1 ∧ p.1 ∈ G.swOCorners then (1 : ℤ) else 0) +
          (if p.2 = G.X p.1 ∧ p.1 ∈ G.swXCorners then 1 else 0)) := by
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ ?_)]
      · exact Finset.sum_congr rfl fun p hp ↦
          vStep_mul_hStep_of_not_isCrossing G (Finset.mem_filter.mp hp).2
      · rcases p with ⟨c, r⟩
        have hpc : G.IsCrossing (c, r) := by rw [Finset.mem_filter] at hp; tauto
        rw [isCrossing_iff, mem_uIoo, mem_uIoo] at hpc
        have hrO : r ≠ G.O c := by rintro rfl; simp at hpc
        have hrX : r ≠ G.X c := by rintro rfl; simp at hpc
        simp [hrO, hrX]
    rw [hcongr, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [ite_and, Finset.sum_ite_eq_of_mem', Finset.mem_univ, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  linarith

private theorem sum_ind_lt_apply_lt_transpose (x y : GridState n) :
    (∑ p : Fin n × Fin n, (if p.2 < x p.1 then (1 : ℤ) else 0) *
        (if p.1 < y.transpose p.2 then 1 else 0)) =
      (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ y q.2 < x q.1).card := by
  rw [Fintype.sum_prod_type]
  have h1 : (∑ c : Fin n, ∑ r : Fin n,
        (if r < x c then (1 : ℤ) else 0) * (if c < y.transpose r then 1 else 0)) =
      ∑ c : Fin n, ∑ d : Fin n, if c < d ∧ y d < x c then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Equiv.sum_comp y.toPerm (fun r ↦ (if r < x c then (1 : ℤ) else 0) *
      (if c < y.transpose r then 1 else 0))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    change (if y d < x c then (1 : ℤ) else 0) * (if c < y.transpose (y d) then 1 else 0) = _
    rw [y.transpose_apply_apply]; split_ifs <;> tauto
  rw [h1, ← Fintype.sum_prod_type' (fun c d ↦ if c < d ∧ y d < x c then (1 : ℤ) else 0),
    Finset.sum_boole]

private theorem card_inversion_cross_add (x y : GridState n) :
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ y q.2 < x q.1).card +
      (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ x q.1 < y q.2).card +
      (Finset.univ.filter fun c : Fin n ↦ c < y.transpose (x c)).card =
      (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2).card := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2) fun q ↦ y q.2 < x q.1
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ ¬ y q.2 < x q.1)
    fun q ↦ x q.1 < y q.2
  rw [Finset.filter_filter, Finset.filter_filter] at h1 h2
  have heq1 : (Finset.univ.filter fun q : Fin n × Fin n ↦
        (q.1 < q.2 ∧ ¬ y q.2 < x q.1) ∧ x q.1 < y q.2) =
      Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ x q.1 < y q.2 :=
    Finset.filter_congr fun _ _ ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, not_lt_of_gt h.2⟩, h.2⟩⟩
  have heq2 : (Finset.univ.filter fun q : Fin n × Fin n ↦
        (q.1 < q.2 ∧ ¬ y q.2 < x q.1) ∧ ¬ x q.1 < y q.2).card =
      (Finset.univ.filter fun c : Fin n ↦ c < y.transpose (x c)).card := by
    refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ h ↦ ?_) (fun c hc ↦ ⟨(c, y.transpose (x c)), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [le_antisymm (not_lt.mp hq.1.2) (not_lt.mp hq.2), y.transpose_apply_apply]; exact hq.1.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      have h₁ : q₁.2 = y.transpose (x q₁.1) := by
        rw [le_antisymm (not_lt.mp hq₁.1.2) (not_lt.mp hq₁.2), y.transpose_apply_apply]
      have h₂ : q₂.2 = y.transpose (x q₂.1) := by
        rw [le_antisymm (not_lt.mp hq₂.1.2) (not_lt.mp hq₂.2), y.transpose_apply_apply]
      exact Prod.ext h (by rw [h₁, h₂, h])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [y.apply_transpose_apply]; exact ⟨⟨hc, lt_irrefl _⟩, lt_irrefl _⟩
  rw [heq1, heq2] at h2; omega

private theorem card_le_X_le_O_eq (G : GridDiagram n) :
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 ≤ q.2 ∧ G.X q.1 ≤ G.O q.2).card =
      (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ G.X q.1 < G.O q.2).card +
        (Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c).card +
        (Finset.univ.filter fun c : Fin n ↦ c < G.O.transpose (G.X c)).card := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 ≤ q.2 ∧ G.X q.1 ≤ G.O q.2)
    fun q ↦ q.1 = q.2
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Fin n × Fin n ↦
      (q.1 ≤ q.2 ∧ G.X q.1 ≤ G.O q.2) ∧ ¬ q.1 = q.2) fun q ↦ G.X q.1 = G.O q.2
  rw [Finset.filter_filter, Finset.filter_filter] at h1 h2
  have hd : (Finset.univ.filter fun q : Fin n × Fin n ↦
        (q.1 ≤ q.2 ∧ G.X q.1 ≤ G.O q.2) ∧ q.1 = q.2).card =
      (Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c).card := by
    refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ h ↦ ?_) (fun c hc ↦ ⟨(c, c), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact lt_of_le_of_ne (hq.1.2.trans_eq (congrArg G.O hq.2.symm)) (G.disjoint q.1).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      exact Prod.ext h (hq₁.2.symm.trans (h.trans hq₂.2))
    · rw [Finset.mem_filter] at hc ⊢; exact ⟨Finset.mem_univ _, ⟨le_rfl, hc.2.le⟩, rfl⟩
  have heq_row : (Finset.univ.filter fun q : Fin n × Fin n ↦
        ((q.1 ≤ q.2 ∧ G.X q.1 ≤ G.O q.2) ∧ ¬ q.1 = q.2) ∧ G.X q.1 = G.O q.2).card =
      (Finset.univ.filter fun c : Fin n ↦ c < G.O.transpose (G.X c)).card := by
    refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ h ↦ ?_) (fun c hc ↦ ⟨(c, G.O.transpose (G.X c)), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [hq.2, G.O.transpose_apply_apply]; exact lt_of_le_of_ne hq.1.1.1 hq.1.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      have hq1_2 : q₁.2 = G.O.transpose (G.X q₁.1) := by rw [hq₁.2, G.O.transpose_apply_apply]
      have hq2_2 : q₂.2 = G.O.transpose (G.X q₂.1) := by rw [hq₂.2, G.O.transpose_apply_apply]
      exact Prod.ext h (by rw [hq1_2, hq2_2, h])
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, ⟨⟨hc.2.le, (G.O.apply_transpose_apply _).symm.le⟩, ne_of_lt hc.2⟩,
        (G.O.apply_transpose_apply _).symm⟩
  have hstrict : (Finset.univ.filter fun q : Fin n × Fin n ↦
        ((q.1 ≤ q.2 ∧ G.X q.1 ≤ G.O q.2) ∧ ¬ q.1 = q.2) ∧ ¬ G.X q.1 = G.O q.2) =
      Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ G.X q.1 < G.O q.2 :=
    Finset.filter_congr fun _ _ ↦
      ⟨fun h ↦ ⟨lt_of_le_of_ne h.1.1.1 h.1.2, lt_of_le_of_ne h.1.1.2 h.2⟩,
        fun h ↦ ⟨⟨⟨h.1.le, h.2.le⟩, ne_of_lt h.1⟩, ne_of_lt h.2⟩⟩
  rw [hd] at h1; rw [heq_row, hstrict] at h2; omega

/-- **Ozsváth–Szabó–Thurston Combinatorial Maslov Identity for `G.X`**: the integer $O$-Maslov
grading of the southwest $X$-state equals $-w(G) - |\mathcal{K}_{\mathrm{NE}}^{O}(G)| -
|\mathcal{K}_{\mathrm{SW}}^{X}(G)| + 1$. -/
theorem maslovOℤ_X_eq (G : GridDiagram n) :
    G.maslovOℤ G.X = -G.writhe - (G.neOCorners.card : ℤ) - (G.swXCorners.card : ℤ) + 1 := by
  have hsum := sum_vStep_mul_hStep_eq_writhe_add G
  have hexp : (∑ p : Fin n × Fin n, vStep G p * hStep G p) =
      (∑ p : Fin n × Fin n, (if p.2 < G.O p.1 then (1 : ℤ) else 0) *
          (if p.1 < G.O.transpose p.2 then 1 else 0)) -
      (∑ p : Fin n × Fin n, (if p.2 < G.O p.1 then (1 : ℤ) else 0) *
          (if p.1 < G.X.transpose p.2 then 1 else 0)) -
      (∑ p : Fin n × Fin n, (if p.2 < G.X p.1 then (1 : ℤ) else 0) *
          (if p.1 < G.O.transpose p.2 then 1 else 0)) +
      (∑ p : Fin n × Fin n, (if p.2 < G.X p.1 then (1 : ℤ) else 0) *
          (if p.1 < G.X.transpose p.2 then 1 else 0)) := by
    simp only [vStep, hStep, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  rw [sum_ind_lt_apply_lt_transpose, sum_ind_lt_apply_lt_transpose,
    sum_ind_lt_apply_lt_transpose, sum_ind_lt_apply_lt_transpose] at hexp
  have hcOO := card_inversion_cross_add G.O G.O
  have hcXX := card_inversion_cross_add G.X G.X
  have hcOX := card_inversion_cross_add G.O G.X
  have hcXO := card_inversion_cross_add G.X G.O
  rw [show (Finset.univ.filter fun c : Fin n ↦ c < G.O.transpose (G.O c)).card = 0 by
    simp [G.O.transpose_apply_apply], add_zero] at hcOO
  rw [show (Finset.univ.filter fun c : Fin n ↦ c < G.X.transpose (G.X c)).card = 0 by
    simp [G.X.transpose_apply_apply], add_zero] at hcXX
  have hmas := G.maslovOℤ_eq_card G.X
  have hle := card_le_X_le_O_eq G
  have hO1 := card_XO_eq_neOCorners_add G
  have hO2 := card_lt_X_transpose_O_eq_add_swOCorners G
  omega

/-- **Ozsváth–Szabó–Thurston Combinatorial Maslov Identity for `G.xPlus`**: the integer
$O$-Maslov grading of the northeast $X$-state equals $-w(G) - |\mathcal{K}_{\mathrm{SW}}^{O}(G)| -
|\mathcal{K}_{\mathrm{NE}}^{X}(G)| + 1$. -/
theorem maslovOℤ_xPlus_eq (G : GridDiagram n) :
    G.maslovOℤ G.xPlus = -G.writhe - (G.swOCorners.card : ℤ) - (G.neXCorners.card : ℤ) + 1 := by
  rw [← G.maslovOℤ_rotate_halfTurn, G.halfTurn_xPlus, G.rotate.maslovOℤ_X_eq, writhe_rotate,
    card_neOCorners_rotate, card_swXCorners_rotate]

/-- Doubled $O$-Maslov grading formula for the southwest $X$-state `G.X`. -/
theorem two_mul_maslovOℤ_X (G : GridDiagram n) :
    2 * G.maslovOℤ G.X = 2 * G.thurstonBennequin - G.doubleRotationNumber + 2 := by
  have hbal := G.card_neOCorners_add_card_neXCorners
  rw [G.maslovOℤ_X_eq, thurstonBennequin_def, doubleRotationNumber_def]; omega

/-- Doubled $O$-Maslov grading formula for the northeast $X$-state `G.xPlus`. -/
theorem two_mul_maslovOℤ_xPlus (G : GridDiagram n) :
    2 * G.maslovOℤ G.xPlus = 2 * G.thurstonBennequin + G.doubleRotationNumber + 2 := by
  have hbal := G.card_neOCorners_add_card_neXCorners
  rw [G.maslovOℤ_xPlus_eq, thurstonBennequin_def, doubleRotationNumber_def]; omega

/-- For every grid diagram `G` (with any number of link components), `G.doubleRotationNumber` is
an even integer. -/
theorem even_doubleRotationNumber (G : GridDiagram n) : Even G.doubleRotationNumber :=
  ⟨G.thurstonBennequin - G.maslovOℤ G.X + 1, by have := G.two_mul_maslovOℤ_X; omega⟩

/-- The integral rotation number $\mathrm{rot}(G) = \rho_2(G) / 2 \in \mathbb{Z}$ of the
Legendrian front associated to `G`. Because `G.doubleRotationNumber` is always even
(`even_doubleRotationNumber`), integer division by $2$ is exact (`two_mul_rotationNumber`). -/
def rotationNumber (G : GridDiagram n) : ℤ := G.doubleRotationNumber / 2

/-- Definitional expansion of `GridDiagram.rotationNumber`. -/
theorem rotationNumber_def (G : GridDiagram n) :
    G.rotationNumber = G.doubleRotationNumber / 2 := (rfl)

/-- Twice the integral rotation number equals `G.doubleRotationNumber`. -/
@[simp] theorem two_mul_rotationNumber (G : GridDiagram n) :
    2 * G.rotationNumber = G.doubleRotationNumber := by
  obtain ⟨k, hk⟩ := G.even_doubleRotationNumber; rw [rotationNumber_def, hk]; omega

/-- Diagonal transposition preserves the integral rotation number. -/
@[simp] theorem rotationNumber_transpose (G : GridDiagram n) :
    G.transpose.rotationNumber = G.rotationNumber := by
  have h1 := G.transpose.two_mul_rotationNumber; have h2 := G.two_mul_rotationNumber
  rw [doubleRotationNumber_transpose] at h1; omega

/-- Marking exchange negates the integral rotation number. -/
@[simp] theorem rotationNumber_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.rotationNumber = -G.rotationNumber := by
  have h1 := G.swapMarkings.two_mul_rotationNumber; have h2 := G.two_mul_rotationNumber
  rw [doubleRotationNumber_swapMarkings] at h1; omega

/-- Coordinate half-turn rotation negates the integral rotation number. -/
@[simp] theorem rotationNumber_rotate (G : GridDiagram n) :
    G.rotate.rotationNumber = -G.rotationNumber := by
  have h1 := G.rotate.two_mul_rotationNumber; have h2 := G.two_mul_rotationNumber
  rw [doubleRotationNumber_rotate] at h1; omega

/-- **Ozsváth–Szabó–Thurston Grading Formula for `G.X`**:
$M_O(x^{-}(G)) = \mathrm{tb}(G) - \mathrm{rot}(G) + 1$. -/
theorem maslovOℤ_X_eq_thurstonBennequin_sub_rotationNumber (G : GridDiagram n) :
    G.maslovOℤ G.X = G.thurstonBennequin - G.rotationNumber + 1 := by
  have := G.two_mul_maslovOℤ_X; have := G.two_mul_rotationNumber; omega

/-- **Ozsváth–Szabó–Thurston Grading Formula for `G.xPlus`**:
$M_O(x^{+}(G)) = \mathrm{tb}(G) + \mathrm{rot}(G) + 1$. -/
theorem maslovOℤ_xPlus_eq_thurstonBennequin_add_rotationNumber (G : GridDiagram n) :
    G.maslovOℤ G.xPlus = G.thurstonBennequin + G.rotationNumber + 1 := by
  have := G.two_mul_maslovOℤ_xPlus; have := G.two_mul_rotationNumber; omega

/-- Doubled integer Alexander grading formula for `G.X`:
$2A(x^{-}(G)) = \mathrm{tb}(G) - \mathrm{rot}(G) + 1$. -/
theorem alexanderTwoℤ_X_eq_thurstonBennequin_sub_rotationNumber (G : GridDiagram n) :
    G.alexanderTwoℤ G.X = G.thurstonBennequin - G.rotationNumber + 1 := by
  rw [alexanderTwoℤ_X, maslovOℤ_X_eq_thurstonBennequin_sub_rotationNumber]

/-- Doubled integer Alexander grading formula for `G.xPlus`:
$2A(x^{+}(G)) = \mathrm{tb}(G) + \mathrm{rot}(G) + 1$. -/
theorem alexanderTwoℤ_xPlus_eq_thurstonBennequin_add_rotationNumber (G : GridDiagram n) :
    G.alexanderTwoℤ G.xPlus = G.thurstonBennequin + G.rotationNumber + 1 := by
  rw [alexanderTwoℤ_xPlus, maslovOℤ_xPlus_eq_thurstonBennequin_add_rotationNumber]

/-- Sum of the $O$-Maslov gradings of the canonical Legendrian states:
$M_O(x^{-}(G)) + M_O(x^{+}(G)) = 2\,\mathrm{tb}(G) + 2$. -/
theorem maslovOℤ_X_add_maslovOℤ_xPlus (G : GridDiagram n) :
    G.maslovOℤ G.X + G.maslovOℤ G.xPlus = 2 * G.thurstonBennequin + 2 := by
  rw [maslovOℤ_X_eq_thurstonBennequin_sub_rotationNumber,
    maslovOℤ_xPlus_eq_thurstonBennequin_add_rotationNumber]; ring

/-- Difference of the $O$-Maslov gradings of the canonical Legendrian states:
$M_O(x^{+}(G)) - M_O(x^{-}(G)) = 2\,\mathrm{rot}(G)$. -/
theorem maslovOℤ_xPlus_sub_maslovOℤ_X (G : GridDiagram n) :
    G.maslovOℤ G.xPlus - G.maslovOℤ G.X = 2 * G.rotationNumber := by
  rw [maslovOℤ_X_eq_thurstonBennequin_sub_rotationNumber,
    maslovOℤ_xPlus_eq_thurstonBennequin_add_rotationNumber]; ring

end OSTGrading

/-! ### Non-torsion of `XPlusClass`, parity-protected Bennequin bounds, and concrete evaluations -/

section BennequinBounds

/-- If every grid state admits an even number of counted rectangles into `G.xPlus`, then no
monomial in the grid variables annihilates `G.XPlusClass R` in `GH⁻(G; R)`. -/
theorem monomial_smul_XPlusClass_ne_zero (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]
    (hxPlus : ∀ x : GridState n, Even (G.unblockedRectangles x G.xPlus).card) (e : Fin n →₀ ℕ) :
    (monomial e (1 : R)) • G.XPlusClass R ≠ 0 := fun h ↦ by
  rw [XPlusClass_def, ← map_smul, unblockedHomologyClass_eq_zero_iff, Submodule.coe_smul,
    coe_XPlusCycle] at h
  exact G.monomial_smul_single_notMem_range R hxPlus e h

/-- If every grid state admits an even number of counted rectangles into `G.xPlus`, then no power
of a grid variable annihilates `G.XPlusClass R` in `GH⁻(G; R)`. -/
theorem X_pow_smul_XPlusClass_ne_zero (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]
    (hxPlus : ∀ x : GridState n, Even (G.unblockedRectangles x G.xPlus).card) (i : Fin n) (k : ℕ) :
    (MvPolynomial.X i ^ k : MvPolynomial (Fin n) R) • G.XPlusClass R ≠ 0 := by
  have h := G.monomial_smul_XPlusClass_ne_zero R hxPlus (Finsupp.single i k)
  rwa [← X_pow_eq_monomial] at h

/-- On a knot grid whose northeast $X$-state `G.xPlus` receives an even number of counted
rectangles from every grid state, no power of $U$ annihilates `G.XPlusClass R` in `GH⁻(G; R)`. -/
theorem IsKnot.X_pow_smul_XPlusClass_ne_zero {G : GridDiagram n} (hG : G.IsKnot)
    (R : Type*) [CommRing R] [CharP R 2]
    (hxPlus : ∀ x : GridState n, Even (G.unblockedRectangles x G.xPlus).card) (k : ℕ) :
    @SMul.smul (Polynomial R) (G.unblockedHomology R) (hG.unblockedHomologyModule R).toSMul
      (Polynomial.X ^ k : Polynomial R) (G.XPlusClass R) ≠ 0 := by
  let _ := hG.unblockedHomologyModule R
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩
  have h := hG.aeval_smul_unblockedHomology (R := R) (MvPolynomial.X i ^ k) (G.XPlusClass R)
  rw [map_pow, aeval_X] at h
  change (Polynomial.X ^ k : Polynomial R) • G.XPlusClass R ≠ 0
  rw [h]; exact G.X_pow_smul_XPlusClass_ne_zero R hxPlus i k

/-- On a knot grid, `G.XPlusClass R` is homogeneous of integral Alexander degree
`A_{\mathbb{Z}}(x^{+}(G))`. -/
theorem IsKnot.XPlusClass_mem_alexanderUnblockedHomologyGrading_piece {G : GridDiagram n}
    (hG : G.IsKnot) (R : Type*) [CommRing R] [CharP R 2] :
    G.XPlusClass R ∈ (hG.alexanderUnblockedHomologyGrading R).piece
      (hG.toOddComponentGridDiagram.alexanderℤ G.xPlus) := by
  rw [hG.mem_alexanderUnblockedHomologyGrading_piece_iff, XPlusClass_def,
    unblockedHomologyIso_hom_unblockedHomologyClass,
    OddComponentGridDiagram.mem_alexanderHomologyGrading_piece_iff]
  refine ⟨G.XPlusCycle R, ?_, rfl⟩; rw [coe_XPlusCycle]
  have h := OddComponentGridDiagram.single_one_mem_bigradedChainMinusPiece
    hG.toOddComponentGridDiagram R G.xPlus
  have hle := OddComponentGridDiagram.bigradedChainMinusPiece_le_alexanderChainMinusPiece
    hG.toOddComponentGridDiagram R (hG.toOddComponentGridDiagram.bidegree G.xPlus).1
    (hG.toOddComponentGridDiagram.bidegree G.xPlus).2
  have hmem := hle (by rw [Prod.mk.eta]; exact h)
  rwa [OddComponentGridDiagram.bidegree_snd] at hmem

/-- Over a field `K` of characteristic two, if every grid state of a knot grid admits an even
number of counted rectangles into `G.xPlus`, then the integral Alexander grading of `G.xPlus` is a
non-torsion degree of `GH⁻(G; K)`. -/
theorem IsKnot.alexanderℤ_xPlus_mem_nonTorsionDegrees {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2]
    (hxPlus : ∀ x : GridState n, Even (G.unblockedRectangles x G.xPlus).card) :
    hG.toOddComponentGridDiagram.alexanderℤ G.xPlus ∈
      (@InternalGrading.nonTorsionDegrees K (G.unblockedHomology K) _ _ _
        (hG.unblockedHomologyModule K) (hG.alexanderUnblockedHomologyGrading K)) := by
  let _ := hG.unblockedHomologyModule K
  have := hG.isScalarTower_unblockedHomology (R := K)
  change hG.toOddComponentGridDiagram.alexanderℤ G.xPlus ∈
    (hG.alexanderUnblockedHomologyGrading K).nonTorsionDegrees
  rw [InternalGrading.mem_nonTorsionDegrees_iff_forall_X_pow_smul_ne_zero (d := 1) one_ne_zero
    (fun p y hy ↦ by simpa using hG.X_smul_mem_alexanderUnblockedHomologyGrading_piece K hy)]
  exact ⟨G.XPlusClass K, hG.XPlusClass_mem_alexanderUnblockedHomologyGrading_piece K,
    fun k ↦ hG.X_pow_smul_XPlusClass_ne_zero K hxPlus k⟩

/-- **Parity-Protected Grid Bennequin Bound for `G.X`**: if every grid state of a knot grid `G`
admits an even number of empty $X$-avoiding rectangles into `G.X`, then
$\mathrm{tb}(G) - \mathrm{rot}(G) \le -2\,\tau_K(G) - 1$. -/
theorem IsKnot.thurstonBennequin_sub_rotationNumber_le_of_even_unblockedRectangles_X
    {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2]
    (hX : ∀ x : GridState n, Even (G.unblockedRectangles x G.X).card) :
    G.thurstonBennequin - G.rotationNumber ≤ -2 * hG.tau K - 1 := by
  have hle := hG.le_neg_tau K (hG.alexanderℤ_X_mem_nonTorsionDegrees hX)
  have h2 := hG.toOddComponentGridDiagram.two_mul_alexanderℤ G.X
  have host := G.alexanderTwoℤ_X_eq_thurstonBennequin_sub_rotationNumber
  change 2 * hG.toOddComponentGridDiagram.alexanderℤ G.X = G.alexanderTwoℤ G.X at h2; omega

/-- **Parity-Protected Grid Bennequin Bound for `G.xPlus`**: if every grid state of a knot grid
`G` admits an even number of empty $X$-avoiding rectangles into `G.xPlus`, then
$\mathrm{tb}(G) + \mathrm{rot}(G) \le -2\,\tau_K(G) - 1$. -/
theorem IsKnot.thurstonBennequin_add_rotationNumber_le_of_even_unblockedRectangles_xPlus
    {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2]
    (hxPlus : ∀ x : GridState n, Even (G.unblockedRectangles x G.xPlus).card) :
    G.thurstonBennequin + G.rotationNumber ≤ -2 * hG.tau K - 1 := by
  have hle := hG.le_neg_tau K (hG.alexanderℤ_xPlus_mem_nonTorsionDegrees K hxPlus)
  have h2 := hG.toOddComponentGridDiagram.two_mul_alexanderℤ G.xPlus
  have host := G.alexanderTwoℤ_xPlus_eq_thurstonBennequin_add_rotationNumber
  change 2 * hG.toOddComponentGridDiagram.alexanderℤ G.xPlus = G.alexanderTwoℤ G.xPlus at h2; omega

/-- **Two-Sided Parity-Protected Grid Bennequin Bound**: when both `G.X` and `G.xPlus` receive an
even number of empty $X$-avoiding rectangles from every grid state of a knot grid `G`,
$\mathrm{tb}(G) + |\mathrm{rot}(G)| \le -2\,\tau_K(G) - 1$. -/
theorem IsKnot.thurstonBennequin_add_abs_rotationNumber_le
    {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2]
    (hX : ∀ x : GridState n, Even (G.unblockedRectangles x G.X).card)
    (hxPlus : ∀ x : GridState n, Even (G.unblockedRectangles x G.xPlus).card) :
    G.thurstonBennequin + |G.rotationNumber| ≤ -2 * hG.tau K - 1 := by
  have hminus := hG.thurstonBennequin_sub_rotationNumber_le_of_even_unblockedRectangles_X K hX
  have hplus :=
    hG.thurstonBennequin_add_rotationNumber_le_of_even_unblockedRectangles_xPlus K hxPlus
  rcases le_or_gt 0 G.rotationNumber with hr | hr
  · rwa [abs_of_nonneg hr]
  · rw [abs_of_neg hr]; omega

end BennequinBounds

/-! ### Concrete Legendrian evaluations and non-vacuity witnesses -/

section ExamplesAndWitnesses

/-- Every standard unknot grid has zero planar writhe. -/
@[simp] theorem writhe_unknot (m : ℕ) : (unknot m).writhe = 0 := by simp [writhe_def]

/-- The planar writhe of any standard torus link grid is minus its crossing count. -/
theorem writhe_torusLink (p q : ℕ) :
    (torusLink p q).writhe = -((torusLink p q).crossings.card : ℤ) := by
  rw [writhe_def, Finset.sum_congr rfl fun x hx ↦ by rw [crossingSign_torusLink p q hx]]; simp

/-- The planar writhe of the standard $5 \times 5$ trefoil grid `torusLink 1 2` is $-3$. -/
@[simp] theorem writhe_torusLink_one_two : (torusLink 1 2).writhe = -3 := by
  rw [writhe_torusLink, card_crossings_torusLink_one_two]; norm_num

/-- The standard $2 \times 2$ unknot grid `unknot 0` has Thurston–Bennequin number $-1$. -/
@[simp] theorem thurstonBennequin_unknot_zero : (unknot 0).thurstonBennequin = -1 := by
  simp [thurstonBennequin_def]

/-- The standard $2 \times 2$ unknot grid `unknot 0` has integral rotation number $0$. -/
@[simp] theorem rotationNumber_unknot_zero : (unknot 0).rotationNumber = 0 := by
  simp [rotationNumber_def, doubleRotationNumber_def]

/-- The northeast $O$-corners of the standard $5 \times 5$ trefoil grid `torusLink 1 2` are
columns `3` and `4`. -/
@[simp] theorem neOCorners_torusLink_one_two : (torusLink 1 2).neOCorners = {3, 4} := by
  ext c
  simp only [mem_neOCorners, GridState.transpose_apply, torusLink_O_toPerm, torusLink_X_toPerm]
  revert c; decide

/-- The standard $5 \times 5$ trefoil grid `torusLink 1 2` has no northeast $X$-corners. -/
@[simp] theorem neXCorners_torusLink_one_two : (torusLink 1 2).neXCorners = ∅ := by
  ext c
  simp only [mem_neXCorners, GridState.transpose_apply, torusLink_O_toPerm, torusLink_X_toPerm]
  revert c; decide

/-- The southwest $O$-corners of the standard $5 \times 5$ trefoil grid `torusLink 1 2` are
columns `0` and `1`. -/
@[simp] theorem swOCorners_torusLink_one_two : (torusLink 1 2).swOCorners = {0, 1} := by
  ext c
  simp only [mem_swOCorners, GridState.transpose_apply, torusLink_O_toPerm, torusLink_X_toPerm]
  revert c; decide

/-- The standard $5 \times 5$ trefoil grid `torusLink 1 2` has no southwest $X$-corners. -/
@[simp] theorem swXCorners_torusLink_one_two : (torusLink 1 2).swXCorners = ∅ := by
  ext c
  simp only [mem_swXCorners, GridState.transpose_apply, torusLink_O_toPerm, torusLink_X_toPerm]
  revert c; decide

/-- The standard $5 \times 5$ trefoil grid `torusLink 1 2` (whose Legendrian front represents the
maximal Thurston–Bennequin right-handed trefoil) has Thurston–Bennequin number $+1$. -/
@[simp] theorem thurstonBennequin_torusLink_one_two : (torusLink 1 2).thurstonBennequin = 1 := by
  rw [thurstonBennequin_def, writhe_torusLink_one_two, neOCorners_torusLink_one_two,
    neXCorners_torusLink_one_two]; decide

/-- The standard $5 \times 5$ trefoil grid `torusLink 1 2` has integral rotation number $0$. -/
@[simp] theorem rotationNumber_torusLink_one_two : (torusLink 1 2).rotationNumber = 0 := by
  rw [rotationNumber_def, doubleRotationNumber_def, neOCorners_torusLink_one_two,
    swXCorners_torusLink_one_two, swOCorners_torusLink_one_two, neXCorners_torusLink_one_two]
  decide

/-- On the standard $5 \times 5$ trefoil grid `torusLink 1 2`, the Legendrian front attains
equality in the grid Bennequin bound:
$\mathrm{tb}(T_{2,3}) + |\mathrm{rot}(T_{2,3})| = -2\,\tau_K(T_{2,3}) - 1 = 1$. -/
theorem thurstonBennequin_add_abs_rotationNumber_torusLink_one_two
    (K : Type*) [Field K] [CharP K 2] :
    (torusLink 1 2).thurstonBennequin + |(torusLink 1 2).rotationNumber| =
      -2 * isKnot_torusLink_one_two.tau K - 1 := by
  have htau : isKnot_torusLink_one_two.tau K = -1 := by simp
  rw [thurstonBennequin_torusLink_one_two, rotationNumber_torusLink_one_two, htau]
  norm_num

end ExamplesAndWitnesses

end TauCeti.GridDiagram
