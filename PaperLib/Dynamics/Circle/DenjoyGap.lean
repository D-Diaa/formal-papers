module

public import PaperLib.Dynamics.Circle.OrderCocycle
public import PaperLib.Dynamics.Circle.ThreeDistance

import PaperLib.Dynamics.Circle.ExpandingMap

/-!
# Shorter Circle Arcs, Ravenstein Two-Gap Partitions, and Denjoy Recurrence Gaps

This module develops shorter open arcs `shorterCircleIoo` on `UnitAddCircle`, an open-arc hitting
criterion characterizing the maximal circular gap of any finite circle partition, Ravenstein's
two-gap theorem for `{0, {α}, …, {(q_n + q_{n+1} - 1) α}}`, the symmetric orbit partition
`{ {t α} : -N ≤ t ≤ N }` and its exact symmetric threshold equivalence
with the sharp `n = 0` boundary witness at `α = √3 - 1`, shifted, open-arc, and twice-hitting
corollaries, and partial-quotient cluster gap isolation.

## Main declarations

- **Shorter circle arcs**: `Dynamics.shorterCircleIoo`, `Dynamics.shorterCircleIoo_def`,
  `Dynamics.shorterCircleIoo_self`, `Dynamics.isOpen_shorterCircleIoo`,
  `Dynamics.shorterCircleIoo_eq_circleIoo_of_sub_le_half`,
  `Dynamics.shorterCircleIoo_eq_circleIoo_of_sub_lt_half`,
  `Dynamics.shorterCircleIoo_eq_circleIoo_of_dist_eq_half`, `Dynamics.shorterCircleIoo_comm`,
  `Dynamics.mem_shorterCircleIoo_add_left`, `Dynamics.mem_shorterCircleIoo_iff_dist`,
  `Dynamics.mem_shorterCircleIoo_quarter_zero_half`,
  `Dynamics.not_mem_shorterCircleIoo_three_quarters_zero_half`.
- **Open-arc hitting and symmetric orbit gaps**:
  `Dynamics.forall_circlePartitionGap_le_iff_arc_hit`,
  `Dynamics.exists_mem_circleIoo_of_forall_gap_le`,
  `Dynamics.exists_mem_shorterCircleIoo_of_forall_gap_le`, `Dynamics.symmOrbitPt`,
  `Dynamics.symmOrbitFinset`, `Dynamics.sortedSymmOrbitPt`, `Dynamics.symmOrbitGap`,
  `Dynamics.maxSymmOrbitGap`, `Dynamics.maxSymmOrbitGap_eq_sup'_orbitPartitionGap`.
- **Ravenstein two-gap partition and threshold equivalence**:
  `Dynamics.isOstrowskiRep_ravenstein`, `Dynamics.ravenstein_orbitPartitionGap_mem`,
  `Dynamics.card_ravenstein_orbitPartitionGap_eq_cfApproxDist`,
  `Dynamics.card_ravenstein_orbitPartitionGap_eq_cfApproxDist_succ`,
  `Dynamics.ravenstein_orbitPartitionGap_mem_distInt`,
  `Dynamics.card_ravenstein_orbitPartitionGap_eq_distInt`,
  `Dynamics.card_ravenstein_orbitPartitionGap_eq_distInt_succ`,
  `Dynamics.orbitPartitionGap_ravenstein_le_cfApproxDist`,
  `Dynamics.orbitPartitionGap_ravenstein_le_distInt`,
  `Dynamics.exists_cfApproxDist_lt_orbitPartitionGap_of_lt`,
  `Dynamics.maxSymmOrbitGap_le_cfApproxDist_iff`, `Dynamics.maxSymmOrbitGap_le_distInt_iff`,
  `Dynamics.maxSymmOrbitGap_le_distInt_iff_of_one_le`, `Dynamics.sqrtThreeSubOne`,
  `Dynamics.maxSymmOrbitGap_sqrtThreeSubOne_one_gt`.
- **Shifted, open-arc, and twice-hitting corollaries**:
  `Dynamics.exists_mem_Ico_hitting_circleIoo_of_lt`,
  `Dynamics.exists_mem_Ico_hitting_circleIoo_of_distInt_lt`,
  `Dynamics.exists_mem_Ico_hitting_circleIoo_of_le`,
  `Dynamics.exists_mem_Ico_hitting_circleIoo_of_distInt_eq`,
  `Dynamics.exists_mem_Ico_hitting_shorterCircleIoo`,
  `Dynamics.exists_mem_Ico_hitting_shorterCircleIoo_of_notMem_orbit`,
  `Dynamics.exists_mem_Icc_abs_le_hitting_shorterCircleIoo`,
  `Dynamics.exists_two_mem_Ico_hitting_shorterCircleIoo`.
- **Partial-quotient cluster gap isolation**:
  `Dynamics.two_mul_cfApproxDist_le_distInt_of_natAbs_le`,
  `Dynamics.cfApproxDist_lt_distInt_of_natAbs_le`,
  `Dynamics.distInt_convDen_lt_distInt_of_natAbs_le`,
  `Dynamics.clusterGapIsolation_sqrt_seventeen_witness`.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics
open Function Set

/-! ### Shorter Circle Arcs on `UnitAddCircle` -/

section ShorterCircleArc

/-- The shorter open arc connecting `x` and `y` on `UnitAddCircle`: it equals `∅` when `x = y`,
the open arc of metric length `dist x y` when `0 < dist x y < 1 / 2`, and the positively oriented
semicircle `circleIoo x₀ (x₀ + 1 / 2)` (for any real lift `x₀` of `x`) when `dist x y = 1 / 2`. -/
noncomputable def shorterCircleIoo (x y : UnitAddCircle) : Set UnitAddCircle :=
  let x₀ : ℝ := AddCircle.equivIco (1 : ℝ) 0 x
  let y₀ : ℝ := AddCircle.equivIco (1 : ℝ) x₀ y
  if y₀ - x₀ ≤ 1 / 2 then circleIoo x₀ y₀ else circleIoo y₀ (x₀ + 1)

/-- Definitional formula for `shorterCircleIoo`. -/
theorem shorterCircleIoo_def (x y : UnitAddCircle) :
    shorterCircleIoo x y =
      let x₀ : ℝ := AddCircle.equivIco (1 : ℝ) 0 x
      let y₀ : ℝ := AddCircle.equivIco (1 : ℝ) x₀ y
      if y₀ - x₀ ≤ 1 / 2 then circleIoo x₀ y₀ else circleIoo y₀ (x₀ + 1) :=
  rfl

private lemma injOn_coe_Ico_zero : InjOn ((↑) : ℝ → UnitAddCircle) (Ico 0 1) := by
  simpa only [zero_add] using UnitAddCircle.injOn_coe_Ico (0 : ℝ)

private lemma coe_add_one_eq (a : ℝ) : (a : UnitAddCircle) = ((a + 1 : ℝ) : UnitAddCircle) := by
  simp

private lemma shorterCircleIoo_of_sub_lt_one {a b : ℝ} (hab0 : 0 ≤ b - a) (hab1 : b - a < 1) :
    shorterCircleIoo (a : UnitAddCircle) (b : UnitAddCircle) =
      if b - a ≤ 1 / 2 then circleIoo a b else circleIoo b (a + 1) := by
  rw [shorterCircleIoo_def]; dsimp only
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub
    (AddCircle.equivIco (1 : ℝ) 0 (a : UnitAddCircle) : ℝ) a).mp AddCircle.coe_equivIco
  have hx₀ : (AddCircle.equivIco (1 : ℝ) 0 (a : UnitAddCircle) : ℝ) = a + k := by linarith
  have hy₀ : (AddCircle.equivIco (1 : ℝ)
      (AddCircle.equivIco (1 : ℝ) 0 (a : UnitAddCircle) : ℝ) (b : UnitAddCircle) : ℝ) =
      b + k := by
    symm; rw [UnitAddCircle.eq_equivIco_iff]
    exact ⟨⟨by linarith, by linarith⟩, UnitAddCircle.coe_add_int b k⟩
  rw [hy₀, hx₀, show b + (k : ℝ) - (a + k) = b - a by ring]
  split_ifs
  · exact circleIoo_add_int a b k
  · rw [show a + (k : ℝ) + 1 = (a + 1) + k by ring]; exact circleIoo_add_int b (a + 1) k

/-- For `a, b : ℝ` with `0 ≤ b - a ≤ 1 / 2`, `shorterCircleIoo a b = circleIoo a b`. -/
theorem shorterCircleIoo_eq_circleIoo_of_sub_le_half {a b : ℝ} (hab0 : 0 ≤ b - a)
    (hab1 : b - a ≤ 1 / 2) :
    shorterCircleIoo (a : UnitAddCircle) (b : UnitAddCircle) = circleIoo a b := by
  rw [shorterCircleIoo_of_sub_lt_one hab0 (hab1.trans_lt (by norm_num)), ite_eq_left hab1]

/-- For `a, b : ℝ` with `0 < b - a < 1 / 2`, `shorterCircleIoo a b = circleIoo a b`. -/
theorem shorterCircleIoo_eq_circleIoo_of_sub_lt_half {a b : ℝ} (hab0 : 0 < b - a)
    (hab1 : b - a < 1 / 2) :
    shorterCircleIoo (a : UnitAddCircle) (b : UnitAddCircle) = circleIoo a b :=
  shorterCircleIoo_eq_circleIoo_of_sub_le_half hab0.le hab1.le

/-- For `a, b : ℝ` with `1 / 2 < b - a < 1`, `shorterCircleIoo a b = circleIoo b (a + 1)`. -/
theorem shorterCircleIoo_eq_circleIoo_of_half_lt_sub {a b : ℝ} (hab0 : 1 / 2 < b - a)
    (hab1 : b - a < 1) :
    shorterCircleIoo (a : UnitAddCircle) (b : UnitAddCircle) = circleIoo b (a + 1) := by
  rw [shorterCircleIoo_of_sub_lt_one (by linarith) hab1, ite_eq_right (not_le_of_gt hab0)]

/-- The shorter open arc from a point `x : UnitAddCircle` to itself is empty. -/
@[simp, grind =]
theorem shorterCircleIoo_self (x : UnitAddCircle) : shorterCircleIoo x x = ∅ := by
  induction x using QuotientAddGroup.induction_on with | H a =>
  rw [shorterCircleIoo_eq_circleIoo_of_sub_le_half (sub_self a).ge (by linarith [sub_self a])]
  exact circleIoo_eq_empty_of_le le_rfl

/-- Every shorter open circle arc `shorterCircleIoo x y` is open in `UnitAddCircle`. -/
theorem isOpen_shorterCircleIoo (x y : UnitAddCircle) : IsOpen (shorterCircleIoo x y) := by
  rw [shorterCircleIoo_def]; dsimp only; split_ifs <;> exact isOpen_circleIoo _ _

private lemma dist_coe_eq_min_of_sub_mem {a b : ℝ} (hab0 : 0 ≤ b - a) (hab1 : b - a < 1) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) = min (b - a) (1 - (b - a)) := by
  have hshift : dist (a : UnitAddCircle) (b : UnitAddCircle) =
      dist ((0 : ℝ) : UnitAddCircle) ((b - a : ℝ) : UnitAddCircle) := by
    rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub]; congr 2; ring
  rw [hshift, UnitAddCircle.dist_coe_eq_min ⟨le_rfl, zero_lt_one⟩ ⟨hab0, hab1⟩,
    zero_sub, abs_neg, abs_of_nonneg hab0]

/-- When `dist x y = 1 / 2` and `(x₀ : UnitAddCircle) = x`, `shorterCircleIoo x y` is the
positively oriented semicircle `circleIoo x₀ (x₀ + 1 / 2)`. -/
theorem shorterCircleIoo_eq_circleIoo_of_dist_eq_half {x y : UnitAddCircle} (h : dist x y = 1 / 2)
    {x₀ : ℝ} (hx₀ : (x₀ : UnitAddCircle) = x) :
    shorterCircleIoo x y = circleIoo x₀ (x₀ + 1 / 2) := by
  let y₀ : ℝ := AddCircle.equivIco (1 : ℝ) x₀ y
  have hy₀_mem : y₀ ∈ Ico x₀ (x₀ + 1) := (AddCircle.equivIco (1 : ℝ) x₀ y).2
  have hy₀_coe : (y₀ : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hdist : dist (x₀ : UnitAddCircle) (y₀ : UnitAddCircle) = 1 / 2 := by rwa [hx₀, hy₀_coe]
  rw [dist_coe_eq_min_of_sub_mem (sub_nonneg.mpr hy₀_mem.1)
    (sub_lt_iff_lt_add'.mpr hy₀_mem.2)] at hdist
  have hy₀_eq : y₀ = x₀ + 1 / 2 := by
    rcases le_total (y₀ - x₀) (1 - (y₀ - x₀)) with hle | hge
    · rw [min_eq_left hle] at hdist; linarith
    · rw [min_eq_right hge] at hdist; linarith
  rw [← hx₀, ← hy₀_coe, hy₀_eq]
  exact shorterCircleIoo_eq_circleIoo_of_sub_le_half (by ring_nf; norm_num) (by ring_nf; norm_num)

/-- Symmetry of `shorterCircleIoo x y` whenever `dist x y < 1 / 2`. -/
theorem shorterCircleIoo_comm {x y : UnitAddCircle} (h : dist x y < 1 / 2) :
    shorterCircleIoo x y = shorterCircleIoo y x := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · induction x using QuotientAddGroup.induction_on with | H a =>
    let b : ℝ := AddCircle.equivIco (1 : ℝ) a y
    have hb_mem : b ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a y).2
    have hb_coe : (b : UnitAddCircle) = y := AddCircle.coe_equivIco
    have hsub0 : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hb_mem.1) fun h0 ↦
      hne (hb_coe ▸ congrArg ((↑) : ℝ → UnitAddCircle) (by linarith))
    have hsub1 : b - a < 1 := sub_lt_iff_lt_add'.mpr hb_mem.2
    rw [← hb_coe] at h ⊢
    rw [dist_coe_eq_min_of_sub_mem hsub0.le hsub1] at h
    have hne_half : b - a ≠ 1 / 2 := fun h0 ↦ by
      have : min (1 / 2 : ℝ) (1 - 1 / 2) < 1 / 2 := h0 ▸ h; norm_num at this
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · have hlt' : b - a < 1 / 2 := by
        rcases lt_or_ge (b - a) (1 / 2) with h1 | h2
        · exact h1
        · exfalso; rw [min_eq_right (by linarith)] at h; linarith
      rw [shorterCircleIoo_eq_circleIoo_of_sub_le_half hsub0.le hlt'.le, coe_add_one_eq a,
        shorterCircleIoo_eq_circleIoo_of_half_lt_sub (by linarith) (by linarith)]
      simpa using (circleIoo_add_int a b 1).symm
    · have hle' : (a + 1) - b ≤ 1 / 2 := by
        rcases lt_or_ge (1 / 2) (1 - (b - a)) with h1 | h2
        · exfalso; rw [min_eq_left (by linarith)] at h; linarith
        · linarith
      rw [shorterCircleIoo_eq_circleIoo_of_half_lt_sub hgt hsub1, coe_add_one_eq a,
        shorterCircleIoo_eq_circleIoo_of_sub_le_half (by linarith) hle']

private lemma mem_circleIoo_add_left (r a b : ℝ) (z : UnitAddCircle) :
    (r : UnitAddCircle) + z ∈ circleIoo (r + a) (r + b) ↔ z ∈ circleIoo a b := by
  simp only [mem_circleIoo_iff, mem_Ioo]
  refine ⟨fun ⟨t, ⟨h1, h2⟩, ht⟩ ↦ ⟨t - r, ⟨by linarith, by linarith⟩, ?_⟩,
    fun ⟨t, ⟨h1, h2⟩, ht⟩ ↦ ⟨r + t, ⟨by linarith, by linarith⟩, by rw [AddCircle.coe_add, ht]⟩⟩
  rw [AddCircle.coe_sub, ht, add_sub_cancel_left]

/-- Translation invariance of `shorterCircleIoo` on `UnitAddCircle`. -/
@[simp, grind =]
theorem mem_shorterCircleIoo_add_left (c x y z : UnitAddCircle) :
    c + z ∈ shorterCircleIoo (c + x) (c + y) ↔ z ∈ shorterCircleIoo x y := by
  induction c using QuotientAddGroup.induction_on with | H r =>
  induction x using QuotientAddGroup.induction_on with | H a =>
  let b : ℝ := AddCircle.equivIco (1 : ℝ) a y
  have hb_mem : b ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a y).2
  have hsub0 : 0 ≤ b - a := sub_nonneg.mpr hb_mem.1
  have hsub1 : b - a < 1 := sub_lt_iff_lt_add'.mpr hb_mem.2
  rw [← (AddCircle.coe_equivIco : (b : UnitAddCircle) = y), ← AddCircle.coe_add,
    ← AddCircle.coe_add, shorterCircleIoo_of_sub_lt_one hsub0 hsub1,
    shorterCircleIoo_of_sub_lt_one (by linarith : 0 ≤ (r + b) - (r + a))
      (by linarith : (r + b) - (r + a) < 1),
    show r + b - (r + a) = b - a by ring]
  split_ifs
  · exact mem_circleIoo_add_left r a b z
  · rw [show r + a + 1 = r + (a + 1) by ring]; exact mem_circleIoo_add_left r b (a + 1) z

private lemma not_mem_circleIoo_endpoints {a b : ℝ} (hba : b - a < 1) :
    (a : UnitAddCircle) ∉ circleIoo a b ∧ (b : UnitAddCircle) ∉ circleIoo a b := by
  refine ⟨fun ⟨t, ⟨hat, htb⟩, ht⟩ ↦ ?_, fun ⟨t, ⟨hat, htb⟩, ht⟩ ↦ ?_⟩ <;>
  · obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub t _).mp ht
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    have hk0 : (k : ℝ) = 0 := by exact_mod_cast (by omega : k = 0)
    linarith

/-- The left endpoint `x` does not lie in `shorterCircleIoo x y`. -/
theorem not_mem_shorterCircleIoo_left (x y : UnitAddCircle) : x ∉ shorterCircleIoo x y := by
  induction x using QuotientAddGroup.induction_on with | H a =>
  let b : ℝ := AddCircle.equivIco (1 : ℝ) a y
  have hb_mem : b ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a y).2
  have hsub1 : b - a < 1 := sub_lt_iff_lt_add'.mpr hb_mem.2
  rw [← (AddCircle.coe_equivIco : (b : UnitAddCircle) = y),
    shorterCircleIoo_of_sub_lt_one (sub_nonneg.mpr hb_mem.1) hsub1]
  split_ifs
  · exact (not_mem_circleIoo_endpoints hsub1).1
  · rw [coe_add_one_eq a]; exact (not_mem_circleIoo_endpoints (by linarith)).2

/-- The right endpoint `y` does not lie in `shorterCircleIoo x y`. -/
theorem not_mem_shorterCircleIoo_right (x y : UnitAddCircle) : y ∉ shorterCircleIoo x y := by
  induction x using QuotientAddGroup.induction_on with | H a =>
  let b : ℝ := AddCircle.equivIco (1 : ℝ) a y
  have hb_mem : b ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a y).2
  have hsub1 : b - a < 1 := sub_lt_iff_lt_add'.mpr hb_mem.2
  rw [← (AddCircle.coe_equivIco : (b : UnitAddCircle) = y),
    shorterCircleIoo_of_sub_lt_one (sub_nonneg.mpr hb_mem.1) hsub1]
  split_ifs
  · exact (not_mem_circleIoo_endpoints hsub1).2
  · exact (not_mem_circleIoo_endpoints (by linarith)).1

private lemma mem_circleIoo_iff_dist_of_sub_lt_half {a b : ℝ} (hab0 : 0 < b - a)
    (hab1 : b - a < 1 / 2) (z : UnitAddCircle) :
    z ∈ circleIoo a b ↔
      z ≠ (a : UnitAddCircle) ∧ z ≠ (b : UnitAddCircle) ∧
        dist (a : UnitAddCircle) z + dist z (b : UnitAddCircle) =
          dist (a : UnitAddCircle) (b : UnitAddCircle) := by
  have hdist_ab : dist (a : UnitAddCircle) (b : UnitAddCircle) = b - a := by
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]; ring
  rw [hdist_ab]
  refine ⟨fun ⟨t, ⟨hat, htb⟩, ht⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hza, hzb, hsum⟩ ↦ ?_⟩
  · exact fun h ↦ (not_mem_circleIoo_endpoints (by linarith)).1 ⟨t, ⟨hat, htb⟩, ht.trans h⟩
  · exact fun h ↦ (not_mem_circleIoo_endpoints (by linarith)).2 ⟨t, ⟨hat, htb⟩, ht.trans h⟩
  · rw [← ht, UnitAddCircle.dist_coe_eq_abs_of_le_half (by rw [abs_of_neg (by linarith)]; linarith),
      UnitAddCircle.dist_coe_eq_abs_of_le_half (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
  · let t : ℝ := AddCircle.equivIco (1 : ℝ) (a - 1 / 2) z
    have ht_mem : t ∈ Ico (a - 1 / 2) ((a - 1 / 2) + 1) :=
      (AddCircle.equivIco (1 : ℝ) (a - 1 / 2) z).2
    have ht_coe : (t : UnitAddCircle) = z := AddCircle.coe_equivIco
    have hdist_az : dist (a : UnitAddCircle) z = |a - t| := by
      rw [← ht_coe, UnitAddCircle.dist_coe_eq_abs_of_le_half
        (abs_sub_le_iff.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩)]
    have hta_lt : |a - t| < 1 / 2 := by have := dist_pos.mpr hzb; linarith
    have hat : a < t := by
      by_contra hle
      have hlt : t < a := lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hza (by rw [← ht_coe, h])
      rcases le_or_gt (b - t) (1 / 2) with hbt1 | hbt2
      · have hzb' : dist z (b : UnitAddCircle) = b - t := by
          rw [← ht_coe, UnitAddCircle.dist_coe_eq_abs_of_le_half
            (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]; ring
        rw [hdist_az, abs_of_pos (by linarith)] at hsum; linarith
      · have hzb' : dist z (b : UnitAddCircle) = 1 - (b - t) := by
          have hsh : dist z (b : UnitAddCircle) =
              dist ((t - (a - 1 / 2) : ℝ) : UnitAddCircle)
                ((b - (a - 1 / 2) : ℝ) : UnitAddCircle) := by
            rw [← ht_coe, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub]
            congr 2; ring
          rw [hsh, UnitAddCircle.dist_coe_eq_min ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
            ⟨by linarith, by linarith⟩,
            show (t - (a - 1 / 2)) - (b - (a - 1 / 2)) = t - b by ring,
            abs_of_neg (by linarith), neg_sub, min_eq_right (by linarith)]
        rw [hdist_az, abs_of_pos (by linarith)] at hsum; linarith
    have htb : t < b := by
      by_contra hle
      have hlt : b < t := lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hzb (by rw [← ht_coe, h])
      have hzb' : dist z (b : UnitAddCircle) = t - b := by
        rw [← ht_coe, UnitAddCircle.dist_coe_eq_abs_of_le_half
          (by rw [abs_of_pos (by linarith)]; linarith [ht_mem.2]), abs_of_pos (by linarith)]
      rw [hdist_az, abs_of_neg (by linarith)] at hsum; linarith
    exact ⟨t, ⟨hat, htb⟩, ht_coe⟩

/-- Metric triangle characterization of `shorterCircleIoo x y` when `0 < dist x y < 1 / 2`. -/
theorem mem_shorterCircleIoo_iff_dist {x y z : UnitAddCircle} (hpos : 0 < dist x y)
    (hlt : dist x y < 1 / 2) :
    z ∈ shorterCircleIoo x y ↔ z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y := by
  induction x using QuotientAddGroup.induction_on with | H a =>
  let b : ℝ := AddCircle.equivIco (1 : ℝ) a y
  have hb_mem : b ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a y).2
  have hb_coe : (b : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hsub0 : 0 ≤ b - a := sub_nonneg.mpr hb_mem.1
  have hsub1 : b - a < 1 := sub_lt_iff_lt_add'.mpr hb_mem.2
  rw [← hb_coe] at hpos hlt ⊢
  rw [dist_coe_eq_min_of_sub_mem hsub0 hsub1] at hpos hlt
  have hne : b - a ≠ 1 / 2 := fun h ↦ by
    have : min (1 / 2 : ℝ) (1 - 1 / 2) < 1 / 2 := h ▸ hlt; norm_num at this
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have hpos' : 0 < b - a := lt_of_le_of_ne hsub0 fun h ↦ by
      have : min (0 : ℝ) (1 - 0) > 0 := h ▸ hpos; norm_num at this
    rw [shorterCircleIoo_eq_circleIoo_of_sub_lt_half hpos' h1]
    exact mem_circleIoo_iff_dist_of_sub_lt_half hpos' h1 z
  · have h4 : (a + 1) - b < 1 / 2 := by
      rcases le_total (b - a) (1 - (b - a)) with hle | hge
      · linarith
      · rw [min_eq_right hge] at hlt; linarith
    rw [shorterCircleIoo_eq_circleIoo_of_half_lt_sub h2 hsub1, coe_add_one_eq a,
      mem_circleIoo_iff_dist_of_sub_lt_half (by linarith) h4 z]
    simp only [and_left_comm, dist_comm, add_comm]

/-- Whenever `x ≠ y`, `shorterCircleIoo x y` is nonempty. -/
theorem shorterCircleIoo_nonempty {x y : UnitAddCircle} (hne : x ≠ y) :
    (shorterCircleIoo x y).Nonempty := by
  induction x using QuotientAddGroup.induction_on with | H a =>
  let b : ℝ := AddCircle.equivIco (1 : ℝ) a y
  have hb_mem : b ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a y).2
  have hb_coe : (b : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hsub0 : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hb_mem.1) fun h ↦
    hne (hb_coe ▸ congrArg ((↑) : ℝ → UnitAddCircle) (by linarith))
  have hsub1 : b - a < 1 := sub_lt_iff_lt_add'.mpr hb_mem.2
  rw [← hb_coe, shorterCircleIoo_of_sub_lt_one hsub0.le hsub1]
  split_ifs <;> exact circleIoo_nonempty (by linarith)

/-- At antipodal distance `1 / 2`, `1 / 4` lies in the positively oriented semicircle
`shorterCircleIoo 0 (1 / 2)`. -/
theorem mem_shorterCircleIoo_quarter_zero_half :
    ((1 / 4 : ℝ) : UnitAddCircle) ∈
      shorterCircleIoo ((0 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [shorterCircleIoo_eq_circleIoo_of_sub_le_half (by norm_num) (by norm_num)]
  exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- At antipodal distance `1 / 2`, `3 / 4` does not lie in the positively oriented semicircle
`shorterCircleIoo 0 (1 / 2)`. -/
theorem not_mem_shorterCircleIoo_three_quarters_zero_half :
    ((3 / 4 : ℝ) : UnitAddCircle) ∉
      shorterCircleIoo ((0 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [shorterCircleIoo_eq_circleIoo_of_sub_le_half (by norm_num) (by norm_num)]
  rintro ⟨t, ⟨ht0, _⟩, ht⟩
  linarith [injOn_coe_Ico_zero ⟨ht0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht]

end ShorterCircleArc

/-! ### Open-Arc Hitting Criterion and Symmetric Orbit Partitions -/

section ArcHittingAndSymmOrbit

/-- Equivalence between all circular gaps of an injective family `x : Fin (m + 1) → ℝ` in `[0, 1)`
being at most `L` and every open circle arc of length strictly greater than `L` meeting `x`. -/
theorem forall_circlePartitionGap_le_iff_arc_hit {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1) (L : ℝ) :
    (∀ i : Fin (m + 1), circlePartitionGap (sortedPt x hx) i ≤ L) ↔
      ∀ a b : ℝ, L < b - a → ∃ j : Fin (m + 1), (x j : UnitAddCircle) ∈ circleIoo a b := by
  have hs := strictMono_sortedPt x hx
  have hs0 : ∀ i, 0 ≤ sortedPt x hx i := fun i ↦ (apply_sortPerm x hx i) ▸ hx0 _
  have hs1 : ∀ i, sortedPt x hx i < 1 := fun i ↦ (apply_sortPerm x hx i) ▸ hx1 _
  constructor
  · intro hgap a b hba
    have hL_pos : 0 < L := by
      have hle : (1 : ℝ) ≤ (m + 1 : ℕ) * L := by
        calc (1 : ℝ) = ∑ i : Fin (m + 1), circlePartitionGap (sortedPt x hx) i :=
              (sum_circlePartitionGap _).symm
          _ ≤ ∑ _i : Fin (m + 1), L := Finset.sum_le_sum fun i _ ↦ hgap i
          _ = (m + 1 : ℕ) * L := by simp [nsmul_eq_mul]
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      nlinarith
    rcases lt_or_ge 1 (b - a) with hgt1 | _
    · rw [circleIoo_eq_univ_of_one_lt hgt1]; exact ⟨0, mem_univ _⟩
    · let k : ℤ := ⌊a⌋
      let a' : ℝ := a - k
      let b' : ℝ := b - k
      have ha'0 : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le a)
      have ha'1 : a' < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
      have hba' : L < b' - a' := by dsimp [a', b']; linarith
      rw [show circleIoo a b = circleIoo a' b' by
        rw [show a = a' + k by dsimp [a']; ring, show b = b' + k by dsimp [b']; ring]
        exact circleIoo_add_int a' b' k]
      by_cases hlt0 : a' < sortedPt x hx 0
      · have hlast := circlePartitionGap_last (sortedPt x hx) ▸ hgap (Fin.last m)
        refine ⟨sortPerm x hx 0, ?_⟩; rw [apply_sortPerm x hx 0]
        exact ⟨sortedPt x hx 0, ⟨hlt0, by linarith [hs1 (Fin.last m)]⟩, rfl⟩
      · by_cases hge_last : sortedPt x hx (Fin.last m) ≤ a'
        · have hlast := circlePartitionGap_last (sortedPt x hx) ▸ hgap (Fin.last m)
          refine ⟨sortPerm x hx 0, ?_⟩; rw [apply_sortPerm x hx 0]
          exact ⟨1 + sortedPt x hx 0, ⟨by linarith [hs0 0], by linarith⟩, by simp⟩
        · let S := Finset.univ.filter fun i : Fin (m + 1) ↦ a' < sortedPt x hx i
          have hSne : S.Nonempty :=
            ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hge_last⟩⟩
          let i₁ := S.min' hSne
          have hi₁_mem : a' < sortedPt x hx i₁ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
          have hi₁_pos : 0 < i₁.val := Nat.pos_of_ne_zero fun h0 ↦
            hlt0 ((Fin.ext h0 : i₁ = 0) ▸ hi₁_mem)
          let i₀ : Fin (m + 1) := ⟨i₁.val - 1, by omega⟩
          have hi₀_lt : i₀.val < m := by have := i₁.isLt; dsimp [i₀]; omega
          have hi₀_succ : (⟨i₀.val + 1, Nat.succ_lt_succ hi₀_lt⟩ : Fin (m + 1)) = i₁ :=
            Fin.ext (by dsimp [i₀]; omega)
          have hi₀_le : sortedPt x hx i₀ ≤ a' := by
            have hn : i₀ ∉ S := fun hm ↦ by
              have hle : i₁.val ≤ i₀.val := Finset.min'_le S i₀ hm; dsimp [i₀] at hle; omega
            simpa [S] using hn
          have hgap0 := circlePartitionGap_of_lt (sortedPt x hx) hi₀_lt ▸ hgap i₀
          rw [hi₀_succ] at hgap0
          refine ⟨sortPerm x hx i₁, ?_⟩; rw [apply_sortPerm x hx i₁]
          exact ⟨sortedPt x hx i₁, ⟨hi₁_mem, by linarith⟩, rfl⟩
  · intro hhit i; by_contra hlt
    have hgt : L < circlePartitionGap (sortedPt x hx) i := lt_of_not_ge hlt
    by_cases hi : i.val < m
    · let i₁ : Fin (m + 1) := ⟨i.val + 1, Nat.succ_lt_succ hi⟩
      obtain ⟨j, ⟨t, ⟨h1, h2⟩, htj⟩⟩ :=
        hhit (sortedPt x hx i) (sortedPt x hx i₁) (circlePartitionGap_of_lt _ hi ▸ hgt)
      have hteq : t = x j :=
        injOn_coe_Ico_zero ⟨(hs0 i).trans h1.le, h2.trans (hs1 i₁)⟩ ⟨hx0 j, hx1 j⟩ htj
      let k := (sortPerm x hx).symm j
      have hsk : sortedPt x hx k = t := hteq ▸ sortedPt_symm_sortPerm x hx j
      have hik : i.val < k.val := hs.lt_iff_lt.mp (hsk ▸ h1)
      have hki₁ : k.val < i.val + 1 := hs.lt_iff_lt.mp (hsk ▸ h2)
      omega
    · have hilast : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      subst hilast
      obtain ⟨j, ⟨t, ⟨h1, h2⟩, htj⟩⟩ :=
        hhit (sortedPt x hx (Fin.last m)) (1 + sortedPt x hx 0)
          (circlePartitionGap_last (sortedPt x hx) ▸ hgt)
      let k := (sortPerm x hx).symm j
      have hsk_coe : (sortedPt x hx k : UnitAddCircle) = (t : UnitAddCircle) := by
        rw [sortedPt_symm_sortPerm]; exact htj.symm
      rcases lt_or_ge t 1 with ht1 | ht1
      · have hteq : t = sortedPt x hx k :=
          injOn_coe_Ico_zero ⟨(hs0 (Fin.last m)).trans h1.le, ht1⟩ ⟨hs0 k, hs1 k⟩ hsk_coe.symm
        linarith [hs.monotone (Fin.le_last k)]
      · have hteq : t - 1 = sortedPt x hx k := injOn_coe_Ico_zero
          ⟨by linarith, by linarith [hs0 0, hs1 0]⟩ ⟨hs0 k, hs1 k⟩
          (by simpa using (UnitAddCircle.coe_sub_int t 1).trans hsk_coe.symm)
        linarith [hs.monotone (Fin.zero_le k)]

/-- Translating and enlarging a circle partition cannot increase its gap lengths. -/
theorem forall_circlePartitionGap_le_of_translate_subset {m₁ m₂ : ℕ}
    {x : Fin (m₁ + 1) → ℝ} (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {y : Fin (m₂ + 1) → ℝ} (hy : Function.Injective y) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j < 1)
    (r : ℝ) (hsub : ∀ j₁, ∃ j₂, (x j₁ + r : UnitAddCircle) = (y j₂ : UnitAddCircle))
    {L : ℝ} (hgap : ∀ i₁ : Fin (m₁ + 1), circlePartitionGap (sortedPt x hx) i₁ ≤ L) :
    ∀ i₂ : Fin (m₂ + 1), circlePartitionGap (sortedPt y hy) i₂ ≤ L := by
  rw [forall_circlePartitionGap_le_iff_arc_hit hy hy0 hy1]
  intro a b hba
  obtain ⟨j₁, ⟨t, ⟨h1, h2⟩, ht⟩⟩ :=
    (forall_circlePartitionGap_le_iff_arc_hit hx hx0 hx1 L).mp hgap (a - r) (b - r) (by linarith)
  obtain ⟨j₂, hj₂⟩ := hsub j₁
  refine ⟨j₂, ⟨t + r, ⟨by linarith, by linarith⟩, ?_⟩⟩
  rw [AddCircle.coe_add, ht, hj₂]

/-- Translating all points on `UnitAddCircle` leaves the maximal circular gap invariant. -/
theorem sup'_circlePartitionGap_eq_of_translate_equiv {m : ℕ}
    {x : Fin (m + 1) → ℝ} (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {y : Fin (m + 1) → ℝ} (hy : Function.Injective y) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j < 1)
    (r : ℝ) (e : Fin (m + 1) ≃ Fin (m + 1))
    (heq : ∀ j, (x j + r : UnitAddCircle) = (y (e j) : UnitAddCircle)) :
    Finset.univ.sup' Finset.univ_nonempty (circlePartitionGap (sortedPt x hx)) =
      Finset.univ.sup' Finset.univ_nonempty (circlePartitionGap (sortedPt y hy)) := by
  refine le_antisymm ?_ ?_ <;> rw [Finset.sup'_le_iff] <;> intro i _
  · refine forall_circlePartitionGap_le_of_translate_subset hy hy0 hy1 hx hx0 hx1 (-r)
      (fun j₂ ↦ ⟨e.symm j₂, ?_⟩)
      (fun i₂ ↦ Finset.le_sup' (circlePartitionGap (sortedPt y hy)) (Finset.mem_univ i₂)) i
    have hj := heq (e.symm j₂); rw [Equiv.apply_symm_apply] at hj
    rw [← hj, AddCircle.coe_neg, add_neg_cancel_right]
  · exact forall_circlePartitionGap_le_of_translate_subset hx hx0 hx1 hy hy0 hy1 r
      (fun j₁ ↦ ⟨e j₁, heq j₁⟩)
      (fun i₁ ↦ Finset.le_sup' (circlePartitionGap (sortedPt x hx)) (Finset.mem_univ i₁)) i

private lemma shifted_fract_to_zero {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1) {L : ℝ}
    (hgap : ∀ i : Fin (m + 1), circlePartitionGap (sortedPt x hx) i ≤ L)
    (u₀ : ℝ) (hu : ∀ j : Fin (m + 1), (x j : UnitAddCircle) ≠ (u₀ : UnitAddCircle)) :
    ∃ (x' : Fin (m + 1) → ℝ) (hx' : Function.Injective x'),
      (∀ j, (x' j : UnitAddCircle) = (x j : UnitAddCircle) - (u₀ : UnitAddCircle)) ∧
      0 < sortedPt x' hx' 0 ∧ sortedPt x' hx' (Fin.last m) < 1 ∧
      1 + sortedPt x' hx' 0 - sortedPt x' hx' (Fin.last m) ≤ L := by
  let x' : Fin (m + 1) → ℝ := fun j ↦ Int.fract (x j - u₀)
  have hx'0 : ∀ j, 0 ≤ x' j := fun j ↦ Int.fract_nonneg _
  have hx'1 : ∀ j, x' j < 1 := fun j ↦ Int.fract_lt_one _
  have hx'_coe : ∀ j, (x' j : UnitAddCircle) = (x j : UnitAddCircle) - (u₀ : UnitAddCircle) := by
    intro j; rw [← AddCircle.coe_sub, UnitAddCircle.coe_eq_coe_iff_exists_int_sub]
    exact ⟨-⌊x j - u₀⌋, by dsimp [x']; rw [Int.fract]; push_cast; ring⟩
  have hx'_inj : Function.Injective x' := fun j₁ j₂ heq ↦ by
    have hcoe := congrArg ((↑) : ℝ → UnitAddCircle) heq
    rw [hx'_coe, hx'_coe, sub_left_inj] at hcoe
    exact hx (injOn_coe_Ico_zero ⟨hx0 j₁, hx1 j₁⟩ ⟨hx0 j₂, hx1 j₂⟩ hcoe)
  have hgap' : ∀ i : Fin (m + 1), circlePartitionGap (sortedPt x' hx'_inj) i ≤ L :=
    forall_circlePartitionGap_le_of_translate_subset hx hx0 hx1 hx'_inj hx'0 hx'1 (-u₀)
      (fun j ↦ ⟨j, by rw [AddCircle.coe_neg, ← sub_eq_add_neg, hx'_coe]⟩) hgap
  refine ⟨x', hx'_inj, hx'_coe, ?_, (apply_sortPerm x' hx'_inj _) ▸ hx'1 _,
    by simpa [circlePartitionGap_last] using hgap' (Fin.last m)⟩
  refine lt_of_le_of_ne ((apply_sortPerm x' hx'_inj 0) ▸ hx'0 _) fun h0 ↦ ?_
  have hcoe : (x' (sortPerm x' hx'_inj 0) : UnitAddCircle) = (0 : UnitAddCircle) := by
    rw [apply_sortPerm x' hx'_inj 0, ← h0]; rfl
  rw [hx'_coe, sub_eq_zero] at hcoe; exact hu _ hcoe

/-- General open-arc hitting lemma: if every circular gap of `x` is at most `L`, `L ≤ b - a`,
and `(a : UnitAddCircle)` does not lie in the image of `x`, then `circleIoo a b` contains
`(x j : UnitAddCircle)` for some `j`. -/
theorem exists_mem_circleIoo_of_forall_gap_le {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1) {L : ℝ}
    (hgap : ∀ i : Fin (m + 1), circlePartitionGap (sortedPt x hx) i ≤ L)
    {a b : ℝ} (hba : L ≤ b - a)
    (ha : ∀ j : Fin (m + 1), (x j : UnitAddCircle) ≠ (a : UnitAddCircle)) :
    ∃ j : Fin (m + 1), (x j : UnitAddCircle) ∈ circleIoo a b := by
  rcases lt_trichotomy (b - a) 1 with hlt1 | heq1 | hgt1
  · obtain ⟨x', hx', hx'_coe, hs0, hs1, hwrap⟩ := shifted_fract_to_zero hx hx0 hx1 hgap a ha
    refine ⟨sortPerm x' hx' 0, ?_⟩
    have hmem : ((sortedPt x' hx' 0 : ℝ) : UnitAddCircle) ∈ circleIoo 0 (b - a) :=
      ⟨sortedPt x' hx' 0, ⟨hs0, by linarith⟩, rfl⟩
    rw [← mem_circleIoo_add_left a 0 (b - a), add_zero, add_sub_cancel] at hmem
    rwa [← apply_sortPerm x' hx' 0, hx'_coe, add_sub_cancel] at hmem
  · refine ⟨0, ?_⟩
    rw [show b = a + 1 by linarith, circleIoo_eq_compl_singleton a]
    exact ha 0
  · rw [circleIoo_eq_univ_of_one_lt hgt1]; exact ⟨0, mem_univ _⟩

/-- If every circular gap of `x` is at most `L` (`0 < L < 1 / 2`) and `u` does not lie in the
image of `x`, then every shorter open arc `shorterCircleIoo u v` of length `dist u v = L`
contains `(x j : UnitAddCircle)` for some `j`. -/
theorem exists_mem_shorterCircleIoo_of_forall_gap_le {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1 / 2)
    (hgap : ∀ i : Fin (m + 1), circlePartitionGap (sortedPt x hx) i ≤ L)
    {u v : UnitAddCircle} (hdist : dist u v = L)
    (hu : ∀ j : Fin (m + 1), (x j : UnitAddCircle) ≠ u) :
    ∃ j : Fin (m + 1), (x j : UnitAddCircle) ∈ shorterCircleIoo u v := by
  induction u using QuotientAddGroup.induction_on with | H u₀ =>
  obtain ⟨x', hx', hx'_coe, hs0, hs1, hwrap⟩ := shifted_fract_to_zero hx hx0 hx1 hgap u₀ hu
  let w : ℝ := AddCircle.equivIco (1 : ℝ) (-1 / 2) (v - (u₀ : UnitAddCircle))
  have hw_mem : w ∈ Ico (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) :=
    (AddCircle.equivIco (1 : ℝ) (-1 / 2) (v - (u₀ : UnitAddCircle))).2
  have hw_coe : (w : UnitAddCircle) = v - (u₀ : UnitAddCircle) := AddCircle.coe_equivIco
  have hw_abs : |0 - w| ≤ 1 / 2 := by
    rw [zero_sub, abs_neg]
    exact abs_le.mpr ⟨by linarith [hw_mem.1], by linarith [hw_mem.2]⟩
  have hdist_w : dist (0 : UnitAddCircle) (w : UnitAddCircle) = |w| := by
    rw [← AddCircle.coe_zero (1 : ℝ), UnitAddCircle.dist_coe_eq_abs_of_le_half hw_abs,
      zero_sub, abs_neg]
  have hw_dist : |w| = L := by
    rw [← hdist_w, hw_coe, dist_zero_left, ← dist_eq_norm, dist_comm, hdist]
  have hv_shift : -(u₀ : UnitAddCircle) + v = (w : UnitAddCircle) := by
    rw [hw_coe, sub_eq_add_neg, add_comm]
  have hx_shift : ∀ j, -(u₀ : UnitAddCircle) + (x j : UnitAddCircle) = (x' j : UnitAddCircle) :=
    fun j ↦ by rw [hx'_coe, sub_eq_add_neg, add_comm]
  rcases eq_or_eq_neg_of_abs_eq hw_dist with hw_pos | hw_neg
  · refine ⟨sortPerm x' hx' 0, ?_⟩
    rw [← mem_shorterCircleIoo_add_left (-(u₀ : UnitAddCircle)) (u₀ : UnitAddCircle) v _,
      neg_add_cancel, hv_shift, hw_pos, hx_shift, apply_sortPerm x' hx' 0,
      show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl,
      shorterCircleIoo_eq_circleIoo_of_sub_lt_half (by linarith) (by linarith)]
    exact ⟨sortedPt x' hx' 0, ⟨hs0, by linarith⟩, rfl⟩
  · refine ⟨sortPerm x' hx' (Fin.last m), ?_⟩
    rw [← mem_shorterCircleIoo_add_left (-(u₀ : UnitAddCircle)) (u₀ : UnitAddCircle) v _,
      neg_add_cancel, hv_shift, hw_neg, hx_shift, apply_sortPerm x' hx' (Fin.last m),
      show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl,
      shorterCircleIoo_comm (by
        have hd0 : dist (0 : UnitAddCircle) ((-L : ℝ) : UnitAddCircle) = L := by
          rw [← AddCircle.coe_zero (1 : ℝ), UnitAddCircle.dist_coe_eq_abs_of_le_half
            (by rw [zero_sub, neg_neg, abs_of_pos hL0]; exact hL1.le),
            zero_sub, neg_neg, abs_of_pos hL0]
        rw [show ((0 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) from rfl, hd0]; exact hL1),
      shorterCircleIoo_eq_circleIoo_of_sub_lt_half (by linarith) (by linarith)]
    exact ⟨sortedPt x' hx' (Fin.last m) - 1, ⟨by linarith, by linarith⟩, by simp⟩

/-- The `j`-th point `{(j - N) * α} ∈ [0, 1)` of the symmetric orbit `{t * α : -N ≤ t ≤ N}`. -/
noncomputable def symmOrbitPt (α : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) : ℝ :=
  Int.fract ((((j : ℤ) - N : ℤ) : ℝ) * α)

theorem symmOrbitPt_def (α : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) :
    symmOrbitPt α N j = Int.fract ((((j : ℤ) - N : ℤ) : ℝ) * α) := rfl

theorem symmOrbitPt_nonneg (α : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) : 0 ≤ symmOrbitPt α N j :=
  Int.fract_nonneg _

theorem symmOrbitPt_lt_one (α : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) : symmOrbitPt α N j < 1 :=
  Int.fract_lt_one _

/-- For irrational `α`, the symmetric orbit enumeration `symmOrbitPt α N` is injective. -/
theorem injective_symmOrbitPt {α : ℝ} (hα : Irrational α) (N : ℕ) :
    Function.Injective (symmOrbitPt α N) := fun j₁ j₂ h ↦ by
  by_contra hne
  exact fract_intCast_mul_ne_of_ne hα
    (show (j₁ : ℤ) - N ≠ (j₂ : ℤ) - N from fun heq ↦ hne (Fin.ext (by omega))) h

/-- Finite set `{Int.fract (t * α) | -N ≤ t ≤ N}` in `[0, 1)`. -/
noncomputable def symmOrbitFinset (α : ℝ) (N : ℕ) : Finset ℝ :=
  Finset.univ.image (symmOrbitPt α N)

theorem symmOrbitFinset_def (α : ℝ) (N : ℕ) :
    symmOrbitFinset α N = Finset.univ.image (symmOrbitPt α N) := rfl

@[simp, grind =]
theorem mem_symmOrbitFinset {α : ℝ} {N : ℕ} {x : ℝ} :
    x ∈ symmOrbitFinset α N ↔ ∃ j : Fin (2 * N + 1), symmOrbitPt α N j = x := by
  simp [symmOrbitFinset_def]

/-- Characterization of membership in `symmOrbitFinset α N` via `-(N : ℤ) ≤ t ≤ N`. -/
theorem mem_symmOrbitFinset_iff {α : ℝ} {N : ℕ} {x : ℝ} :
    x ∈ symmOrbitFinset α N ↔
      ∃ t : ℤ, -(N : ℤ) ≤ t ∧ t ≤ N ∧ Int.fract ((t : ℝ) * α) = x := by
  rw [mem_symmOrbitFinset]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨(j : ℤ) - N, by omega, by have := j.isLt; omega, hj⟩
  · rintro ⟨t, ht1, ht2, rfl⟩
    refine ⟨⟨(t + N).toNat, by omega⟩, ?_⟩
    rw [symmOrbitPt_def]; congr 2; exact_mod_cast (by omega : (((t + N).toNat : ℤ) - N) = t)

/-- For irrational `α`, `symmOrbitFinset α N` has cardinality `2 * N + 1`. -/
theorem card_symmOrbitFinset {α : ℝ} (hα : Irrational α) (N : ℕ) :
    (symmOrbitFinset α N).card = 2 * N + 1 := by
  rw [symmOrbitFinset_def, Finset.card_image_of_injective _ (injective_symmOrbitPt hα N),
    Finset.card_fin]

/-- The `i`-th point in the strictly increasing enumeration of `symmOrbitFinset α N`. -/
noncomputable def sortedSymmOrbitPt {α : ℝ} (hα : Irrational α) (N : ℕ)
    (i : Fin (2 * N + 1)) : ℝ :=
  sortedPt (symmOrbitPt α N) (injective_symmOrbitPt hα N) i

theorem sortedSymmOrbitPt_def {α : ℝ} (hα : Irrational α) (N : ℕ) (i : Fin (2 * N + 1)) :
    sortedSymmOrbitPt hα N i = sortedPt (symmOrbitPt α N) (injective_symmOrbitPt hα N) i := rfl

/-- The `i`-th circular gap length of the symmetric orbit `{Int.fract (t * α) | -N ≤ t ≤ N}`. -/
noncomputable def symmOrbitGap {α : ℝ} (hα : Irrational α) (N : ℕ) (i : Fin (2 * N + 1)) : ℝ :=
  circlePartitionGap (sortedSymmOrbitPt hα N) i

theorem symmOrbitGap_def {α : ℝ} (hα : Irrational α) (N : ℕ) (i : Fin (2 * N + 1)) :
    symmOrbitGap hα N i = circlePartitionGap (sortedSymmOrbitPt hα N) i := rfl

/-- Maximal circular gap length of `{Int.fract (t * α) | -N ≤ t ≤ N}`. -/
noncomputable def maxSymmOrbitGap {α : ℝ} (hα : Irrational α) (N : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (symmOrbitGap hα N)

theorem maxSymmOrbitGap_def {α : ℝ} (hα : Irrational α) (N : ℕ) :
    maxSymmOrbitGap hα N = Finset.univ.sup' Finset.univ_nonempty (symmOrbitGap hα N) := rfl

/-- Characterization `maxSymmOrbitGap hα N ≤ L ↔ ∀ i, symmOrbitGap hα N i ≤ L`. -/
theorem maxSymmOrbitGap_le_iff {α : ℝ} (hα : Irrational α) (N : ℕ) (L : ℝ) :
    maxSymmOrbitGap hα N ≤ L ↔ ∀ i : Fin (2 * N + 1), symmOrbitGap hα N i ≤ L := by
  rw [maxSymmOrbitGap_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Characterization `L < maxSymmOrbitGap hα N ↔ ∃ i, L < symmOrbitGap hα N i`. -/
theorem lt_maxSymmOrbitGap_iff {α : ℝ} (hα : Irrational α) (N : ℕ) (L : ℝ) :
    L < maxSymmOrbitGap hα N ↔ ∃ i : Fin (2 * N + 1), L < symmOrbitGap hα N i := by
  rw [maxSymmOrbitGap_def, Finset.lt_sup'_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

/-- Rotation invariance: the maximal circular gap of `{t α : -N ≤ t ≤ N}` equals the maximal
circular gap of `{k α : 0 ≤ k ≤ 2 N}`. -/
theorem maxSymmOrbitGap_eq_sup'_orbitPartitionGap {α : ℝ} (hα : Irrational α) (N : ℕ) :
    maxSymmOrbitGap hα N =
      Finset.univ.sup' Finset.univ_nonempty (orbitPartitionGap hα (2 * N)) := by
  have hs1 : symmOrbitGap hα N =
      circlePartitionGap (sortedPt (symmOrbitPt α N) (injective_symmOrbitPt hα N)) :=
    funext fun i ↦ symmOrbitGap_def hα N i
  have hs2 : orbitPartitionGap hα (2 * N) =
      circlePartitionGap (sortedPt (fractOrbitPt α (2 * N)) (injective_fractOrbitPt hα (2 * N))) :=
    funext fun i ↦ orbitPartitionGap_def hα (2 * N) i
  rw [maxSymmOrbitGap_def, hs1, hs2]
  refine sup'_circlePartitionGap_eq_of_translate_equiv (injective_symmOrbitPt hα N)
    (symmOrbitPt_nonneg α N) (symmOrbitPt_lt_one α N) (injective_fractOrbitPt hα (2 * N))
    (fractOrbitPt_nonneg α (2 * N)) (fractOrbitPt_lt_one α (2 * N))
    ((N : ℝ) * α) (Equiv.refl _) fun j ↦ ?_
  rw [Equiv.refl_apply, symmOrbitPt_def, fractOrbitPt_def, ← AddCircle.coe_add,
    UnitAddCircle.coe_eq_coe_iff_exists_int_sub]
  refine ⟨-⌊(((j : ℤ) - N : ℤ) : ℝ) * α⌋ + ⌊(j : ℝ) * α⌋, ?_⟩
  rw [Int.fract, Int.fract]; push_cast; ring

end ArcHittingAndSymmOrbit

/-! ### Ravenstein Two-Gap Partition and Symmetric Orbit Threshold -/

section RavensteinThreshold

/-- Ravenstein Ostrowski representation of `q_n + q_{n+1} - 1` at level `n` with multiplier
`a_{n+1}(α)` and remainder `q_n(α) - 1`. -/
theorem isOstrowskiRep_ravenstein {α : ℝ} (hα : Irrational α) (n : ℕ) :
    IsOstrowskiRep α (convDen α n + convDen α (n + 1) - 1) n
      (cfPartQuotNat α (n + 1)) (convDen α n - 1) := by
  have hqn := one_le_convDen hα n
  have hrec := convDen_succ_eq α n
  have ha := one_le_cfPartQuotNat_succ hα n
  exact ⟨by omega, ha, le_rfl, by omega⟩

/-- Ravenstein two-gap theorem: every circular gap of `{0, {α}, …, {(q_n + q_{n+1} - 1) α}}`
equals `cfApproxDist α n` or `cfApproxDist α (n + 1)`. -/
theorem ravenstein_orbitPartitionGap_mem {α : ℝ} (hα : Irrational α) (n : ℕ)
    (i : Fin (convDen α n + convDen α (n + 1) - 1 + 1)) :
    orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i ∈
      ({cfApproxDist α n, cfApproxDist α (n + 1)} : Set ℝ) := by
  have hrep := isOstrowskiRep_ravenstein hα n
  have hcard0 := card_orbitPartitionGap_eq_threeDistGapThree hα hrep
  have hzero : convDen α n - (convDen α n - 1) - 1 = 0 := by
    have := one_le_convDen hα n; omega
  rw [hzero, Finset.card_eq_zero] at hcard0
  rcases orbitPartitionGap_mem_threeDist hα hrep i with h1 | h2 | h3
  · left; rwa [threeDistGapOne_def] at h1
  · right; rwa [threeDistGapTwo_eq_sub_mul_add hα, sub_self, zero_mul, add_zero] at h2
  · exfalso
    have hi : i ∈ Finset.univ.filter (fun j : Fin (convDen α n + convDen α (n + 1) - 1 + 1) ↦
        orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) j =
          threeDistGapThree α n (cfPartQuotNat α (n + 1))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h3⟩
    rw [hcard0] at hi; exact Finset.notMem_empty i hi

/-- Exact multiplicity of `cfApproxDist α n` in Ravenstein's partition: `convDen α (n + 1)`. -/
theorem card_ravenstein_orbitPartitionGap_eq_cfApproxDist {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (Finset.univ.filter fun i : Fin (convDen α n + convDen α (n + 1) - 1 + 1) ↦
      orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i = cfApproxDist α n).card =
      convDen α (n + 1) := by
  have hcard := card_orbitPartitionGap_eq_threeDistGapOne hα (isOstrowskiRep_ravenstein hα n)
  rw [threeDistGapOne_def] at hcard
  have hqn := one_le_convDen hα n; rw [hcard]; omega

/-- Exact multiplicity of `cfApproxDist α (n + 1)` in Ravenstein's partition: `convDen α n`. -/
theorem card_ravenstein_orbitPartitionGap_eq_cfApproxDist_succ {α : ℝ} (hα : Irrational α)
    (n : ℕ) :
    (Finset.univ.filter fun i : Fin (convDen α n + convDen α (n + 1) - 1 + 1) ↦
      orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i =
        cfApproxDist α (n + 1)).card =
      convDen α n := by
  have hcard := card_orbitPartitionGap_eq_threeDistGapTwo hα (isOstrowskiRep_ravenstein hα n)
  rw [threeDistGapTwo_eq_sub_mul_add hα, sub_self, zero_mul, add_zero] at hcard
  have hqn := one_le_convDen hα n; rw [hcard]; omega

/-- Sharp `Real.distInt` version of Ravenstein's two-gap theorem under `2 ≤ convDen α (n + 1)`. -/
theorem ravenstein_orbitPartitionGap_mem_distInt {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hq : 2 ≤ convDen α (n + 1)) (i : Fin (convDen α n + convDen α (n + 1) - 1 + 1)) :
    orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i ∈
      ({Real.distInt ((convDen α n : ℝ) * α),
        Real.distInt ((convDen α (n + 1) : ℝ) * α)} : Set ℝ) := by
  rw [distInt_convDen_eq_cfApproxDist hα hq, distInt_convDen_succ_eq_cfApproxDist hα n]
  exact ravenstein_orbitPartitionGap_mem hα n i

/-- Sharp `Real.distInt` multiplicity of `‖q_n α‖` in Ravenstein's partition. -/
theorem card_ravenstein_orbitPartitionGap_eq_distInt {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hq : 2 ≤ convDen α (n + 1)) :
    (Finset.univ.filter fun i : Fin (convDen α n + convDen α (n + 1) - 1 + 1) ↦
      orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i =
        Real.distInt ((convDen α n : ℝ) * α)).card =
      convDen α (n + 1) := by
  rw [distInt_convDen_eq_cfApproxDist hα hq]
  exact card_ravenstein_orbitPartitionGap_eq_cfApproxDist hα n

/-- Sharp `Real.distInt` multiplicity of `‖q_{n+1} α‖` in Ravenstein's partition. -/
theorem card_ravenstein_orbitPartitionGap_eq_distInt_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (Finset.univ.filter fun i : Fin (convDen α n + convDen α (n + 1) - 1 + 1) ↦
      orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i =
        Real.distInt ((convDen α (n + 1) : ℝ) * α)).card =
      convDen α n := by
  rw [distInt_convDen_succ_eq_cfApproxDist hα n]
  exact card_ravenstein_orbitPartitionGap_eq_cfApproxDist_succ hα n

/-- Every circular gap of Ravenstein's partition `{0, {α}, …, {(q_n + q_{n+1} - 1) α}}` is at most
`cfApproxDist α n`. -/
theorem orbitPartitionGap_ravenstein_le_cfApproxDist {α : ℝ} (hα : Irrational α) (n : ℕ)
    (i : Fin (convDen α n + convDen α (n + 1) - 1 + 1)) :
    orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i ≤ cfApproxDist α n := by
  rcases ravenstein_orbitPartitionGap_mem hα n i with h1 | h2
  · exact h1.le
  · exact h2 ▸ (cfApproxDist_succ_lt hα n).le

/-- Under `2 ≤ convDen α (n + 1)`, every circular gap of Ravenstein's partition is at most
`Real.distInt ((convDen α n : ℝ) * α)`. -/
theorem orbitPartitionGap_ravenstein_le_distInt {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hq : 2 ≤ convDen α (n + 1)) (i : Fin (convDen α n + convDen α (n + 1) - 1 + 1)) :
    orbitPartitionGap hα (convDen α n + convDen α (n + 1) - 1) i ≤
      Real.distInt ((convDen α n : ℝ) * α) := by
  rw [distInt_convDen_eq_cfApproxDist hα hq]
  exact orbitPartitionGap_ravenstein_le_cfApproxDist hα n i

/-- Whenever `(q_n + q_{n+1}) / 2 ≤ N`, every circular gap of `{t α : -N ≤ t ≤ N}` is at most
`cfApproxDist α n`. -/
theorem symmOrbitGap_le_cfApproxDist_of_le {α : ℝ} (hα : Irrational α) {n N : ℕ}
    (hN : (convDen α n + convDen α (n + 1)) / 2 ≤ N) (i : Fin (2 * N + 1)) :
    symmOrbitGap hα N i ≤ cfApproxDist α n := by
  have hqn := one_le_convDen hα n
  have hQ_le : convDen α n + convDen α (n + 1) ≤ 2 * N + 1 := by omega
  rw [symmOrbitGap_def,
    (funext fun j ↦ sortedSymmOrbitPt_def hα N j :
      sortedSymmOrbitPt hα N = sortedPt (symmOrbitPt α N) (injective_symmOrbitPt hα N))]
  refine forall_circlePartitionGap_le_of_translate_subset
    (injective_fractOrbitPt hα (convDen α n + convDen α (n + 1) - 1))
    (fractOrbitPt_nonneg α _) (fractOrbitPt_lt_one α _)
    (injective_symmOrbitPt hα N) (symmOrbitPt_nonneg α N) (symmOrbitPt_lt_one α N)
    (-((N : ℝ) * α)) (fun j₁ ↦ ⟨⟨j₁.val, by have := j₁.isLt; omega⟩, ?_⟩) (fun i₁ ↦ ?_) i
  · rw [fractOrbitPt_def, symmOrbitPt_def, ← AddCircle.coe_add,
      UnitAddCircle.coe_eq_coe_iff_exists_int_sub]
    refine ⟨-⌊(j₁.val : ℝ) * α⌋ + ⌊((((j₁.val : ℤ) - N : ℤ) : ℝ) * α)⌋, ?_⟩
    rw [Int.fract, Int.fract]; push_cast; ring
  · have hle := orbitPartitionGap_ravenstein_le_cfApproxDist hα n i₁
    rwa [orbitPartitionGap_def,
      (funext fun j ↦ sortedOrbitPt_def hα _ j :
        sortedOrbitPt hα _ = sortedPt (fractOrbitPt α _) (injective_fractOrbitPt hα _))] at hle

/-- Whenever `2 ≤ q_{n+1}` and `(q_n + q_{n+1}) / 2 ≤ N`, every circular gap of
`{t α : -N ≤ t ≤ N}` is at most `Real.distInt (q_n α)`. -/
theorem symmOrbitGap_le_distInt_of_le {α : ℝ} (hα : Irrational α) {n N : ℕ}
    (hq : 2 ≤ convDen α (n + 1)) (hN : (convDen α n + convDen α (n + 1)) / 2 ≤ N)
    (i : Fin (2 * N + 1)) :
    symmOrbitGap hα N i ≤ Real.distInt ((convDen α n : ℝ) * α) := by
  rw [distInt_convDen_eq_cfApproxDist hα hq]
  exact symmOrbitGap_le_cfApproxDist_of_le hα hN i

/-- Whenever `m + 1 < q_n + q_{n+1}`, the forward orbit `{0, {α}, …, {m α}}` has at least one
circular gap strictly larger than `cfApproxDist α n`. -/
theorem exists_cfApproxDist_lt_orbitPartitionGap_of_lt {α : ℝ} (hα : Irrational α) {m n : ℕ}
    (hm : m + 1 < convDen α n + convDen α (n + 1)) :
    ∃ i : Fin (m + 1), cfApproxDist α n < orbitPartitionGap hα m i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨0, ?_⟩
    have hsum := sum_circlePartitionGap (sortedOrbitPt hα 0)
    rw [Fin.sum_univ_one] at hsum; rw [orbitPartitionGap_def, hsum]
    exact threeDistGapOne_def α n ▸ threeDistGapOne_lt_one hα n
  · have hrep := isOstrowskiRep_ostrowskiLevel hα hm_pos
    set k := ostrowskiLevel α m; set μ := ostrowskiMul α m; set r := ostrowskiRem α m
    have hk_le : k ≤ n := by
      have hlo := hrep.ostrowskiThreshold_le
      have hth : ostrowskiThreshold α (n + 1) = convDen α (n + 1) + convDen α n := by
        rw [ostrowskiThreshold_def, convDenPred_succ]
      have hkn := (ostrowskiThreshold_strictMono hα).lt_iff_lt.mp (by omega :
        ostrowskiThreshold α k < ostrowskiThreshold α (n + 1))
      omega
    rcases lt_or_eq_of_le hk_le with hk_lt | rfl
    · have hpos : 0 < (Finset.univ.filter fun i : Fin (m + 1) ↦
          orbitPartitionGap hα m i = threeDistGapOne α k).card := by
        have := hrep.1
        have hqk : convDen α k ≤ μ * convDen α k := by simpa using Nat.mul_le_mul_right _ hrep.2.1
        rw [card_orbitPartitionGap_eq_threeDistGapOne hα hrep]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter, threeDistGapOne_def] at hi
      exact ⟨i, hi.2 ▸ strictAnti_nat_of_succ_lt (cfApproxDist_succ_lt hα) hk_lt⟩
    · rcases lt_or_eq_of_le hrep.2.2.1 with hμ_lt | hμ_eq
      · have hpos : 0 < (Finset.univ.filter fun i : Fin (m + 1) ↦
            orbitPartitionGap hα m i = threeDistGapTwo α k μ).card := by
          rw [card_orbitPartitionGap_eq_threeDistGapTwo hα hrep]; omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        refine ⟨i, (Finset.mem_filter.mp hi).2 ▸ ?_⟩
        rw [threeDistGapTwo_eq_sub_mul_add hα k μ]
        have ha : (1 : ℝ) ≤ (cfPartQuotNat α (k + 1) : ℝ) - μ := by
          have : μ + 1 ≤ cfPartQuotNat α (k + 1) := hμ_lt
          exact_mod_cast (by omega : (1 : ℤ) ≤ (cfPartQuotNat α (k + 1) : ℤ) - μ)
        nlinarith [cfApproxDist_pos hα (k + 1), cfApproxDist_pos hα k]
      · have hm_eq : m = convDen α (k + 1) + r := by
          have := hrep.1; rwa [hμ_eq, ← convDen_succ_eq] at this
        have hpos : 0 < (Finset.univ.filter fun i : Fin (m + 1) ↦
            orbitPartitionGap hα m i = threeDistGapThree α k μ).card := by
          rw [card_orbitPartitionGap_eq_threeDistGapThree hα hrep]; omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        refine ⟨i, (Finset.mem_filter.mp hi).2 ▸ ?_⟩
        rw [threeDistGapThree_eq_sub_mul_add hα k μ, hμ_eq, sub_self, zero_add, one_mul]
        linarith [cfApproxDist_pos hα (k + 1)]

/-- Whenever `N < (q_n + q_{n+1}) / 2`, the symmetric orbit `{t α : -N ≤ t ≤ N}` has a circular
gap strictly larger than `cfApproxDist α n`. -/
theorem exists_cfApproxDist_lt_symmOrbitGap_of_lt {α : ℝ} (hα : Irrational α) {n N : ℕ}
    (hN : N < (convDen α n + convDen α (n + 1)) / 2) :
    ∃ i : Fin (2 * N + 1), cfApproxDist α n < symmOrbitGap hα N i := by
  obtain ⟨j, hj⟩ := exists_cfApproxDist_lt_orbitPartitionGap_of_lt hα (by omega :
    2 * N + 1 < convDen α n + convDen α (n + 1))
  have hmax : cfApproxDist α n <
      Finset.univ.sup' Finset.univ_nonempty (orbitPartitionGap hα (2 * N)) :=
    hj.trans_le (Finset.le_sup' (orbitPartitionGap hα (2 * N)) (Finset.mem_univ j))
  rwa [← maxSymmOrbitGap_eq_sup'_orbitPartitionGap hα N, lt_maxSymmOrbitGap_iff] at hmax

/-- Symmetric orbit threshold equivalence (`cfApproxDist` form): for irrational `α` and all
`n N : ℕ`, the maximal circular gap of `{Int.fract (t * α) | -N ≤ t ≤ N}` is at most
`cfApproxDist α n` iff `(convDen α n + convDen α (n + 1)) / 2 ≤ N`. -/
theorem maxSymmOrbitGap_le_cfApproxDist_iff {α : ℝ} (hα : Irrational α) (n N : ℕ) :
    maxSymmOrbitGap hα N ≤ cfApproxDist α n ↔ (convDen α n + convDen α (n + 1)) / 2 ≤ N := by
  refine ⟨fun hle ↦ ?_, fun hN ↦ (maxSymmOrbitGap_le_iff hα N _).mpr
    (symmOrbitGap_le_cfApproxDist_of_le hα hN)⟩
  by_contra hlt
  obtain ⟨i, hi⟩ := exists_cfApproxDist_lt_symmOrbitGap_of_lt hα (not_le.mp hlt)
  exact absurd ((maxSymmOrbitGap_le_iff hα N _).mp hle i) (not_le_of_gt hi)

/-- Symmetric orbit threshold equivalence (`Real.distInt` form): for irrational `α` and
`2 ≤ convDen α (n + 1)`, the maximal circular gap of `{Int.fract (t * α) | -N ≤ t ≤ N}` is at
most `Real.distInt ((convDen α n : ℝ) * α)` iff `(convDen α n + convDen α (n + 1)) / 2 ≤ N`. -/
theorem maxSymmOrbitGap_le_distInt_iff {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hq : 2 ≤ convDen α (n + 1)) (N : ℕ) :
    maxSymmOrbitGap hα N ≤ Real.distInt ((convDen α n : ℝ) * α) ↔
      (convDen α n + convDen α (n + 1)) / 2 ≤ N := by
  rw [distInt_convDen_eq_cfApproxDist hα hq]
  exact maxSymmOrbitGap_le_cfApproxDist_iff hα n N

/-- Symmetric orbit threshold equivalence for all `1 ≤ n`: for irrational `α`, `1 ≤ n`, and
`N : ℕ`, the maximal circular gap of `{Int.fract (t * α) | -N ≤ t ≤ N}` is at most
`Real.distInt ((convDen α n : ℝ) * α)` iff `(convDen α n + convDen α (n + 1)) / 2 ≤ N`. -/
theorem maxSymmOrbitGap_le_distInt_iff_of_one_le {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : 1 ≤ n) (N : ℕ) :
    maxSymmOrbitGap hα N ≤ Real.distInt ((convDen α n : ℝ) * α) ↔
      (convDen α n + convDen α (n + 1)) / 2 ≤ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact maxSymmOrbitGap_le_distInt_iff hα (two_le_convDen_add_two hα m) N

/-! ### Sharp `n = 0` Boundary Witness at `α = √3 - 1` -/

/-- Boundary witness parameter `√3 - 1 ∈ (2 / 3, 3 / 4)` with `a₁ = 1`, `q₀ = q₁ = 1`, and
`N₀ = 1`. -/
noncomputable def sqrtThreeSubOne : ℝ := √3 - 1

theorem sqrtThreeSubOne_def : sqrtThreeSubOne = √3 - 1 := rfl

private lemma five_thirds_lt_sqrt_three : (5 / 3 : ℝ) < √3 :=
  Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 / 3) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt_three_lt_seven_fourths : √3 < (7 / 4 : ℝ) :=
  Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7 / 4) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- `√3 - 1` is irrational. -/
theorem irrational_sqrtThreeSubOne : Irrational sqrtThreeSubOne := by
  rw [sqrtThreeSubOne_def]
  simpa using ((by norm_num : Nat.Prime 3).irrational_sqrt).sub_intCast 1

/-- At `n = 0`, `convDen (√3 - 1) 0 = 1`. -/
theorem convDen_sqrtThreeSubOne_zero : convDen sqrtThreeSubOne 0 = 1 :=
  convDen_zero sqrtThreeSubOne

/-- At `n = 1`, `convDen (√3 - 1) 1 = 1`. -/
theorem convDen_sqrtThreeSubOne_one : convDen sqrtThreeSubOne 1 = 1 := by
  have hlo : (2 / 3 : ℝ) < sqrtThreeSubOne := by
    rw [sqrtThreeSubOne_def]; linarith [five_thirds_lt_sqrt_three]
  have hhi : sqrtThreeSubOne < (3 / 4 : ℝ) := by
    rw [sqrtThreeSubOne_def]; linarith [sqrt_three_lt_seven_fourths]
  have hpq : cfPartQuot sqrtThreeSubOne 1 = 1 := by
    rw [cfPartQuot_def, cfIter_succ, cfIter_zero,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, Int.floor_eq_iff]
    refine ⟨by push_cast; exact (one_le_inv₀ (by linarith)).mpr (by linarith), ?_⟩
    push_cast; rw [show (1 : ℝ) + 1 = 2 by norm_num, inv_lt_comm₀ (by linarith) two_pos]
    norm_num; linarith
  rw [convDen_one, cfPartQuotNat_def, hpq]; rfl

/-- Exact threshold `N₀ = (q₀ + q₁) / 2 = 1` for `√3 - 1`. -/
theorem threshold_sqrtThreeSubOne_zero :
    (convDen sqrtThreeSubOne 0 + convDen sqrtThreeSubOne 1) / 2 = 1 := by
  rw [convDen_sqrtThreeSubOne_zero, convDen_sqrtThreeSubOne_one]

/-- Exact nearest-integer distance `Real.distInt (q₀ (√3 - 1)) = 2 - √3`. -/
theorem distInt_convDen_sqrtThreeSubOne_zero :
    Real.distInt ((convDen sqrtThreeSubOne 0 : ℝ) * sqrtThreeSubOne) = 2 - √3 := by
  rw [convDen_sqrtThreeSubOne_zero, Nat.cast_one, one_mul, sqrtThreeSubOne_def]
  have hsub : |√3 - 1 - ((1 : ℤ) : ℝ)| = 2 - √3 := by
    rw [Int.cast_one, show √3 - 1 - 1 = -(2 - √3) by ring, abs_neg,
      abs_of_nonneg (by linarith [sqrt_three_lt_seven_fourths])]
  rw [PaperLib.Real.distInt_eq_abs_sub_int_of_le_half (m := 1), hsub]
  rw [hsub]; linarith [five_thirds_lt_sqrt_three]

/-- Sharp `n = 0` boundary witness: at `α = √3 - 1` and `N = 1 = N₀`, the maximal circular gap
of `{t α : -1 ≤ t ≤ 1}` strictly exceeds `Real.distInt (q₀ α)`. -/
theorem maxSymmOrbitGap_sqrtThreeSubOne_one_gt :
    Real.distInt ((convDen sqrtThreeSubOne 0 : ℝ) * sqrtThreeSubOne) <
      maxSymmOrbitGap irrational_sqrtThreeSubOne 1 := by
  rw [distInt_convDen_sqrtThreeSubOne_zero]
  by_contra hle
  have hgap : ∀ i : Fin (2 * 1 + 1),
      symmOrbitGap irrational_sqrtThreeSubOne 1 i ≤ 2 - √3 :=
    (maxSymmOrbitGap_le_iff irrational_sqrtThreeSubOne 1 (2 - √3)).mp (not_lt.mp hle)
  have hhit := (forall_circlePartitionGap_le_iff_arc_hit
    (injective_symmOrbitPt irrational_sqrtThreeSubOne 1)
    (symmOrbitPt_nonneg sqrtThreeSubOne 1) (symmOrbitPt_lt_one sqrtThreeSubOne 1) (2 - √3)).mp hgap
  obtain ⟨j, ⟨t, ⟨ht1, ht2⟩, htj⟩⟩ :=
    hhit (2 - √3) (√3 - 1) (by linarith [five_thirds_lt_sqrt_three])
  have hteq : t = symmOrbitPt sqrtThreeSubOne 1 j := injOn_coe_Ico_zero
    ⟨by linarith [sqrt_three_lt_seven_fourths], by linarith [sqrt_three_lt_seven_fourths]⟩
    ⟨symmOrbitPt_nonneg sqrtThreeSubOne 1 j, symmOrbitPt_lt_one sqrtThreeSubOne 1 j⟩ htj
  have hα0 : 0 < sqrtThreeSubOne := by
    rw [sqrtThreeSubOne_def]; linarith [five_thirds_lt_sqrt_three]
  have hα1 : sqrtThreeSubOne < 1 := by
    rw [sqrtThreeSubOne_def]; linarith [sqrt_three_lt_seven_fourths]
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · simp only [symmOrbitPt_def] at hteq
    rw [show (((((0 : ℕ) : ℤ) - (1 : ℕ) : ℤ) : ℝ) * sqrtThreeSubOne) = -sqrtThreeSubOne by norm_num,
      fract_neg_eq_one_sub hα0 hα1, sqrtThreeSubOne_def] at hteq; linarith
  · simp only [symmOrbitPt_def] at hteq
    rw [show (((((0 + 1 : ℕ) : ℤ) - (1 : ℕ) : ℤ) : ℝ) * sqrtThreeSubOne) = 0 by norm_num,
      Int.fract_zero] at hteq; linarith [sqrt_three_lt_seven_fourths]
  · simp only [symmOrbitPt_def] at hteq
    rw [show (((((0 + 1 + 1 : ℕ) : ℤ) - (1 : ℕ) : ℤ) : ℝ) * sqrtThreeSubOne) = sqrtThreeSubOne by
      norm_num, Int.fract_eq_self.mpr ⟨hα0.le, hα1⟩, sqrtThreeSubOne_def] at hteq; linarith
  · omega

end RavensteinThreshold

/-! ### Shifted, Open-Arc, and Twice-Hitting Corollaries -/

section ShiftedHitting

private lemma shifted_ravenstein_gaps {α : ℝ} (hα : Irrational α) (n : ℕ) (P : ℤ) :
    let Q := convDen α n + convDen α (n + 1)
    let x : Fin (Q - 1 + 1) → ℝ := fun j ↦ Int.fract (((P + j.val : ℤ) : ℝ) * α)
    ∃ hx : Function.Injective x, (∀ j, 0 ≤ x j) ∧ (∀ j, x j < 1) ∧
      (∀ j, (x j : UnitAddCircle) = (((P + j.val : ℤ) : ℝ) * α : UnitAddCircle)) ∧
      ∀ i : Fin (Q - 1 + 1), circlePartitionGap (sortedPt x hx) i ≤ cfApproxDist α n := by
  intro Q x
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ Int.fract_nonneg _
  have hx1 : ∀ j, x j < 1 := fun j ↦ Int.fract_lt_one _
  have hx_inj : Function.Injective x := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact fract_intCast_mul_ne_of_ne hα
      (show P + j₁.val ≠ P + j₂.val from fun h ↦ hne (Fin.ext (by omega))) heq
  have hx_coe : ∀ j, (x j : UnitAddCircle) = (((P + j.val : ℤ) : ℝ) * α : UnitAddCircle) := by
    intro j; rw [UnitAddCircle.coe_eq_coe_iff_exists_int_sub]
    exact ⟨-⌊((P + j.val : ℤ) : ℝ) * α⌋, by dsimp [x]; rw [Int.fract]; push_cast; ring⟩
  refine ⟨hx_inj, hx0, hx1, hx_coe, ?_⟩
  refine forall_circlePartitionGap_le_of_translate_subset
    (injective_fractOrbitPt hα (Q - 1)) (fractOrbitPt_nonneg α _) (fractOrbitPt_lt_one α _)
    hx_inj hx0 hx1 ((P : ℝ) * α) (fun j₁ ↦ ⟨j₁, ?_⟩) (fun i₁ ↦ ?_)
  · rw [fractOrbitPt_def, hx_coe, ← AddCircle.coe_add,
      UnitAddCircle.coe_eq_coe_iff_exists_int_sub]
    exact ⟨-⌊(j₁.val : ℝ) * α⌋, by rw [Int.fract]; push_cast; ring⟩
  · have hle := orbitPartitionGap_ravenstein_le_cfApproxDist hα n i₁
    rwa [orbitPartitionGap_def,
      (funext fun j ↦ sortedOrbitPt_def hα _ j :
        sortedOrbitPt hα _ = sortedPt (fractOrbitPt α _) (injective_fractOrbitPt hα _))] at hle

private lemma dist_coe_add_eq_distInt (a r : ℝ) :
    dist (a : UnitAddCircle) ((a + r : ℝ) : UnitAddCircle) = Real.distInt r := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, show a - (a + r) = -r by ring, AddCircle.coe_neg,
    norm_neg, UnitAddCircle.norm_eq]
  refine le_antisymm ?_ (Real.distInt_le_abs_sub_int r _)
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq r
  simpa [UnitAddCircle.norm_eq] using
    (UnitAddCircle.dist_coe_le_abs_add_int_sub r 0 (-k)).trans_eq
      (by rw [hk]; congr 1; push_cast; ring)

/-- Shifted open-arc hitting (strict gap): for irrational `α`, any `n : ℕ`, `P : ℤ`, and `x < y`
with `cfApproxDist α n < y - x`, some `k ∈ [P, P + Q_n)` hits `circleIoo x y`. -/
theorem exists_mem_Ico_hitting_circleIoo_of_lt {α : ℝ} (hα : Irrational α) (n : ℕ) (P : ℤ)
    {x y : ℝ} (hxy : cfApproxDist α n < y - x) :
    ∃ k : ℤ, P ≤ k ∧ k < P + (convDen α n + convDen α (n + 1) : ℕ) ∧
      ((k : ℝ) * α : UnitAddCircle) ∈ circleIoo x y := by
  obtain ⟨hx, hx0, hx1, hx_coe, hgap⟩ := shifted_ravenstein_gaps hα n P
  have hqn := one_le_convDen hα n
  obtain ⟨j, hj⟩ :=
    (forall_circlePartitionGap_le_iff_arc_hit hx hx0 hx1 (cfApproxDist α n)).mp hgap x y hxy
  rw [hx_coe] at hj; exact ⟨P + j.val, by omega, by have := j.isLt; omega, hj⟩

/-- Shifted open-arc hitting (`Real.distInt` strict form): under `2 ≤ convDen α (n + 1)` and
`Real.distInt (q_n α) < y - x`, some `k ∈ [P, P + Q_n)` hits `circleIoo x y`. -/
theorem exists_mem_Ico_hitting_circleIoo_of_distInt_lt {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hq : 2 ≤ convDen α (n + 1)) (P : ℤ) {x y : ℝ}
    (hxy : Real.distInt ((convDen α n : ℝ) * α) < y - x) :
    ∃ k : ℤ, P ≤ k ∧ k < P + (convDen α n + convDen α (n + 1) : ℕ) ∧
      ((k : ℝ) * α : UnitAddCircle) ∈ circleIoo x y :=
  exists_mem_Ico_hitting_circleIoo_of_lt hα n P
    ((distInt_convDen_eq_cfApproxDist hα hq) ▸ hxy)

/-- Shifted open-arc hitting (boundary length): if `cfApproxDist α n ≤ y - x` and `(x : 𝕊)`
avoids `{k α : P ≤ k < P + Q_n}`, some `k ∈ [P, P + Q_n)` hits `circleIoo x y`. -/
theorem exists_mem_Ico_hitting_circleIoo_of_le {α : ℝ} (hα : Irrational α) (n : ℕ) (P : ℤ)
    {x y : ℝ} (hxy : cfApproxDist α n ≤ y - x)
    (hx_avoid : ∀ k : ℤ, P ≤ k → k < P + (convDen α n + convDen α (n + 1) : ℕ) →
      ((k : ℝ) * α : UnitAddCircle) ≠ (x : UnitAddCircle)) :
    ∃ k : ℤ, P ≤ k ∧ k < P + (convDen α n + convDen α (n + 1) : ℕ) ∧
      ((k : ℝ) * α : UnitAddCircle) ∈ circleIoo x y := by
  obtain ⟨hx, hx0, hx1, hx_coe, hgap⟩ := shifted_ravenstein_gaps hα n P
  have hqn := one_le_convDen hα n
  obtain ⟨j, hj⟩ := exists_mem_circleIoo_of_forall_gap_le hx hx0 hx1 hgap hxy fun j ↦ by
    rw [hx_coe]; exact hx_avoid (P + j.val) (by omega) (by have := j.isLt; omega)
  rw [hx_coe] at hj; exact ⟨P + j.val, by omega, by have := j.isLt; omega, hj⟩

/-- Shifted open-arc hitting at exact length `y - x = Real.distInt (q_n α)` under
`2 ≤ convDen α (n + 1)` and `(x : 𝕊)` avoiding `{k α : P ≤ k < P + Q_n}`. -/
theorem exists_mem_Ico_hitting_circleIoo_of_distInt_eq {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hq : 2 ≤ convDen α (n + 1)) (P : ℤ) {x y : ℝ}
    (hxy : y - x = Real.distInt ((convDen α n : ℝ) * α))
    (hx_avoid : ∀ k : ℤ, P ≤ k → k < P + (convDen α n + convDen α (n + 1) : ℕ) →
      ((k : ℝ) * α : UnitAddCircle) ≠ (x : UnitAddCircle)) :
    ∃ k : ℤ, P ≤ k ∧ k < P + (convDen α n + convDen α (n + 1) : ℕ) ∧
      ((k : ℝ) * α : UnitAddCircle) ∈ circleIoo x y :=
  exists_mem_Ico_hitting_circleIoo_of_le hα n P
    ((distInt_convDen_eq_cfApproxDist hα hq ▸ hxy).ge) hx_avoid

/-- Shifted hitting lemma: for irrational `α`, `n ≥ 1`, `P : ℤ`, and `a : ℝ` whose circle
projection avoids `{k α : P ≤ k < P + Q_n}`, there exists `k ∈ [P, P + Q_n)` such that
`((k : ℝ) * α : UnitAddCircle) ∈ shorterCircleIoo (a : UnitAddCircle) ((a + q_n α : ℝ) : 𝕊)`. -/
theorem exists_mem_Ico_hitting_shorterCircleIoo {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : 1 ≤ n) (P : ℤ) (a : ℝ)
    (ha : ∀ k : ℤ, P ≤ k → k < P + (convDen α n + convDen α (n + 1) : ℕ) →
      ((k : ℝ) * α : UnitAddCircle) ≠ (a : UnitAddCircle)) :
    ∃ k : ℤ, P ≤ k ∧ k < P + (convDen α n + convDen α (n + 1) : ℕ) ∧
      ((k : ℝ) * α : UnitAddCircle) ∈
        shorterCircleIoo (a : UnitAddCircle)
          ((a + (convDen α n : ℝ) * α : ℝ) : UnitAddCircle) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hq2 : 2 ≤ convDen α (m + 2) := two_le_convDen_add_two hα m
  have hqm1 : 1 ≤ convDen α (m + 1) := one_le_convDen hα (m + 1)
  obtain ⟨hx, hx0, hx1, hx_coe, hgap⟩ := shifted_ravenstein_gaps hα (m + 1) P
  have hL1 : cfApproxDist α (m + 1) < 1 / 2 :=
    (cfApproxDist_lt_one_div_convDen hα (m + 1)).trans_le
      (one_div_le_one_div_of_le two_pos (by exact_mod_cast hq2))
  have hdist : dist (a : UnitAddCircle) ((a + (convDen α (m + 1) : ℝ) * α : ℝ) : UnitAddCircle) =
      cfApproxDist α (m + 1) := by
    rw [dist_coe_add_eq_distInt, distInt_convDen_eq_cfApproxDist hα hq2]
  obtain ⟨j, hj⟩ := exists_mem_shorterCircleIoo_of_forall_gap_le hx hx0 hx1
    (cfApproxDist_pos hα (m + 1)) hL1 hgap hdist fun j ↦ by
      rw [hx_coe]; exact ha (P + j.val) (by omega) (by have := j.isLt; omega)
  rw [hx_coe] at hj; exact ⟨P + j.val, by omega, by have := j.isLt; omega, hj⟩

/-- Shifted hitting lemma when `(a : UnitAddCircle)` lies outside the full `ℤ`-orbit of `α`. -/
theorem exists_mem_Ico_hitting_shorterCircleIoo_of_notMem_orbit {α : ℝ} (hα : Irrational α)
    {n : ℕ} (hn : 1 ≤ n) (P : ℤ) (a : ℝ)
    (ha : (a : UnitAddCircle) ∉ Set.range (fun k : ℤ ↦ ((k : ℝ) * α : UnitAddCircle))) :
    ∃ k : ℤ, P ≤ k ∧ k < P + (convDen α n + convDen α (n + 1) : ℕ) ∧
      ((k : ℝ) * α : UnitAddCircle) ∈
        shorterCircleIoo (a : UnitAddCircle)
          ((a + (convDen α n : ℝ) * α : ℝ) : UnitAddCircle) :=
  exists_mem_Ico_hitting_shorterCircleIoo hα hn P a fun k _ _ heq ↦ ha ⟨k, heq⟩

/-- Symmetric `N_n` hitting corollary: for `n ≥ 1` and `a` avoiding `{k α : -N_n ≤ k ≤ N_n}`,
there exists `k` with `-N_n ≤ k ≤ N_n` such that `((k : ℝ) * α : UnitAddCircle)` lies in
`shorterCircleIoo (a : UnitAddCircle) ((a + q_n α : ℝ) : UnitAddCircle)`. -/
theorem exists_mem_Icc_abs_le_hitting_shorterCircleIoo {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : 1 ≤ n) (a : ℝ)
    (ha : ∀ k : ℤ, -(((convDen α n + convDen α (n + 1)) / 2 : ℕ) : ℤ) ≤ k →
      k ≤ (((convDen α n + convDen α (n + 1)) / 2 : ℕ) : ℤ) →
      ((k : ℝ) * α : UnitAddCircle) ≠ (a : UnitAddCircle)) :
    ∃ k : ℤ, -(((convDen α n + convDen α (n + 1)) / 2 : ℕ) : ℤ) ≤ k ∧
      k ≤ (((convDen α n + convDen α (n + 1)) / 2 : ℕ) : ℤ) ∧
      ((k : ℝ) * α : UnitAddCircle) ∈
        shorterCircleIoo (a : UnitAddCircle)
          ((a + (convDen α n : ℝ) * α : ℝ) : UnitAddCircle) := by
  let N : ℕ := (convDen α n + convDen α (n + 1)) / 2
  have hQ_le : convDen α n + convDen α (n + 1) ≤ 2 * N + 1 := by dsimp [N]; omega
  obtain ⟨k, hk1, hk2, hhit⟩ := exists_mem_Ico_hitting_shorterCircleIoo hα hn (-(N : ℤ)) a
    fun k hk1 hk2 ↦ ha k hk1 (by omega)
  exact ⟨k, hk1, by omega, hhit⟩

/-- Twice-hitting corollary on disjoint `Q_n`-blocks `P₁ + Q_n ≤ P₂`: there exist distinct
`k₁ ∈ [P₁, P₁ + Q_n)` and `k₂ ∈ [P₂, P₂ + Q_n)` both hitting `shorterCircleIoo`. -/
theorem exists_two_mem_Ico_hitting_shorterCircleIoo {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : 1 ≤ n) {P₁ P₂ : ℤ}
    (hdisj : P₁ + (convDen α n + convDen α (n + 1) : ℕ) ≤ P₂) (a : ℝ)
    (ha₁ : ∀ k : ℤ, P₁ ≤ k → k < P₁ + (convDen α n + convDen α (n + 1) : ℕ) →
      ((k : ℝ) * α : UnitAddCircle) ≠ (a : UnitAddCircle))
    (ha₂ : ∀ k : ℤ, P₂ ≤ k → k < P₂ + (convDen α n + convDen α (n + 1) : ℕ) →
      ((k : ℝ) * α : UnitAddCircle) ≠ (a : UnitAddCircle)) :
    ∃ k₁ k₂ : ℤ, P₁ ≤ k₁ ∧ k₁ < P₁ + (convDen α n + convDen α (n + 1) : ℕ) ∧
      P₂ ≤ k₂ ∧ k₂ < P₂ + (convDen α n + convDen α (n + 1) : ℕ) ∧ k₁ ≠ k₂ ∧
      ((k₁ : ℝ) * α : UnitAddCircle) ∈
        shorterCircleIoo (a : UnitAddCircle)
          ((a + (convDen α n : ℝ) * α : ℝ) : UnitAddCircle) ∧
      ((k₂ : ℝ) * α : UnitAddCircle) ∈
        shorterCircleIoo (a : UnitAddCircle)
          ((a + (convDen α n : ℝ) * α : ℝ) : UnitAddCircle) := by
  obtain ⟨k₁, hk₁1, hk₁2, hh₁⟩ := exists_mem_Ico_hitting_shorterCircleIoo hα hn P₁ a ha₁
  obtain ⟨k₂, hk₂1, hk₂2, hh₂⟩ := exists_mem_Ico_hitting_shorterCircleIoo hα hn P₂ a ha₂
  exact ⟨k₁, k₂, hk₁1, hk₁2, hk₂1, hk₂2, by omega, hh₁, hh₂⟩

end ShiftedHitting

/-! ### Partial-Quotient Cluster Gap Isolation -/

section ClusterGapIsolation

private lemma distInt_abs_eq_min_of_lt_one {y x : ℝ} (hy : |y| = x) (hx1 : x < 1) :
    Real.distInt y = min x (1 - x) := by
  have hx0 : 0 ≤ x := hy ▸ abs_nonneg y
  rcases le_or_gt x (1 / 2) with hle | hgt
  · rw [min_eq_left (by linarith), PaperLib.Real.distInt_eq_abs_sub_int_of_le_half (m := 0)
      (by simpa [hy] using hle), Int.cast_zero, sub_zero, hy]
  · rw [min_eq_right (by linarith)]
    rcases eq_or_eq_neg_of_abs_eq hy with rfl | hy_neg
    · rw [PaperLib.Real.distInt_eq_abs_sub_int_of_le_half (m := 1), Int.cast_one,
        abs_of_neg (by linarith), neg_sub]
      rw [Int.cast_one, abs_of_neg (by linarith)]; linarith
    · subst hy_neg
      rw [PaperLib.Real.distInt_eq_abs_sub_int_of_le_half (m := -1), Int.cast_neg, Int.cast_one,
        sub_neg_eq_add, abs_of_pos (by linarith)]
      · ring
      · rw [Int.cast_neg, Int.cast_one, sub_neg_eq_add, abs_of_pos (by linarith)]; linarith

private lemma symmetric_euclidean_decomp {q : ℕ} (hq : 1 ≤ q) (d : ℤ) :
    ∃ l r : ℤ, d = l * (q : ℤ) + r ∧ 2 * r.natAbs ≤ q ∧ r.natAbs < q := by
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq
  let r₀ := d % (q : ℤ)
  have hr₀_0 : 0 ≤ r₀ := Int.emod_nonneg d hq_pos.ne'
  have hr₀_lt : r₀ < (q : ℤ) := Int.emod_lt_of_pos d hq_pos
  have hdiv : (q : ℤ) * (d / (q : ℤ)) + r₀ = d := Int.mul_ediv_add_emod d q
  by_cases hhalf : 2 * r₀ ≤ (q : ℤ)
  · exact ⟨d / (q : ℤ), r₀, by linarith,
      by exact_mod_cast (by omega : 2 * (r₀.natAbs : ℤ) ≤ q),
      by exact_mod_cast (by omega : (r₀.natAbs : ℤ) < q)⟩
  · exact ⟨d / (q : ℤ) + 1, r₀ - q, by linarith,
      by exact_mod_cast (by omega : 2 * ((r₀ - q).natAbs : ℤ) ≤ q),
      by exact_mod_cast (by omega : ((r₀ - q).natAbs : ℤ) < q)⟩

/-- Cluster gap isolation: for irrational `α`, any `n : ℕ`, and any nonzero integer `d` with
`d.natAbs ≠ convDen α n` and `d.natAbs ≤ (cfPartQuotNat α (n + 1) - 2) * convDen α n`, one has
`2 * cfApproxDist α n ≤ Real.distInt ((d : ℝ) * α)`. -/
theorem two_mul_cfApproxDist_le_distInt_of_natAbs_le {α : ℝ} (hα : Irrational α) (n : ℕ)
    {d : ℤ} (hd1 : 1 ≤ d.natAbs)
    (hd2 : d.natAbs ≤ (cfPartQuotNat α (n + 1) - 2) * convDen α n)
    (hdne : d.natAbs ≠ convDen α n) :
    2 * cfApproxDist α n ≤ Real.distInt ((d : ℝ) * α) := by
  set q := convDen α n; set a := cfPartQuotNat α (n + 1)
  have hq : 1 ≤ q := one_le_convDen hα n
  have ha3 : 3 ≤ a := by
    by_contra ha2; have : a - 2 = 0 := by omega
    rw [this, zero_mul] at hd2; omega
  obtain ⟨l, r, hdr, _, hr_lt⟩ := symmetric_euclidean_decomp hq d
  have hDn_pos : 0 < cfApproxDist α n := cfApproxDist_pos hα n
  have hrec : cfApproxDist α (n + 1) + (a : ℝ) * cfApproxDist α n = cfApproxDistPred α n :=
    cfApproxDist_succ_add_mul_eq hα n
  have hpred_le : cfApproxDistPred α n ≤ 1 := by
    cases n with
    | zero => simp
    | succ m => exact (threeDistGapOne_def α m ▸ threeDistGapOne_lt_one hα m).le
  have haDn_lt : (a : ℝ) * cfApproxDist α n < 1 := by linarith [cfApproxDist_pos hα (n + 1)]
  rcases eq_or_ne r 0 with rfl | hr_ne
  · rw [add_zero] at hdr
    have hd_abs : d.natAbs = l.natAbs * q := by rw [hdr, Int.natAbs_mul]; simp
    have hl_ge : 2 ≤ l.natAbs := by
      rcases (by omega : l.natAbs = 0 ∨ l.natAbs = 1 ∨ 2 ≤ l.natAbs) with h0 | h1 | h2
      · rw [h0, zero_mul] at hd_abs; omega
      · rw [h1, one_mul] at hd_abs; exact absurd hd_abs hdne
      · exact h2
    have hl_le : l.natAbs ≤ a - 2 := Nat.le_of_mul_le_mul_right (hd_abs ▸ hd2) hq
    let y : ℝ := (d : ℝ) * α - ((l * convNum α n : ℤ) : ℝ)
    have hy_abs : |y| = (l.natAbs : ℝ) * cfApproxDist α n := by
      have hmul : y = (l : ℝ) * ((q : ℝ) * α - (convNum α n : ℝ)) := by
        dsimp [y]; rw [hdr]; push_cast; ring
      rw [hmul, abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, cfApproxDist_def]
    have hlt1 : (l.natAbs : ℝ) * cfApproxDist α n < 1 := by
      have hle_a : (l.natAbs : ℝ) + 1 ≤ a := by exact_mod_cast (by omega : l.natAbs + 1 ≤ a)
      nlinarith
    have hdist_eq : Real.distInt ((d : ℝ) * α) =
        min ((l.natAbs : ℝ) * cfApproxDist α n) (1 - (l.natAbs : ℝ) * cfApproxDist α n) := by
      rw [show (d : ℝ) * α = y + ((l * convNum α n : ℤ) : ℝ) by dsimp [y]; ring,
        Real.distInt_add_intCast]
      exact distInt_abs_eq_min_of_lt_one hy_abs hlt1
    rw [hdist_eq]
    have hge2 : (2 : ℝ) ≤ l.natAbs := by exact_mod_cast hl_ge
    have hle_a2 : (l.natAbs : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : l.natAbs + 2 ≤ a)
    exact le_min (by nlinarith) (by nlinarith)
  · have hq2 : 2 ≤ q := by
      by_contra hq1; have : q = 1 := by omega
      rw [this] at hr_lt; exact hr_ne (Int.natAbs_eq_zero.mp (by omega))
    have hn_pos : 1 ≤ n := by
      by_contra hn0; have h0 : n = 0 := by omega
      dsimp [q] at hq2; rw [h0, convDen_zero] at hq2; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
    have hD_prev : cfApproxDist α m ≤ Real.distInt ((r : ℝ) * α) := by
      have hle := cfApproxDist_le_distInt_of_lt hα m (Int.natAbs_pos.mpr hr_ne) hr_lt
      rcases Int.natAbs_eq r with hr | hr
      · have hcast : (r.natAbs : ℝ) = (r : ℝ) := by rw [← Int.cast_natCast, ← hr]
        rwa [hcast] at hle
      · have hcast : (r.natAbs : ℝ) = -(r : ℝ) := by
          rw [← Int.cast_natCast, show (r.natAbs : ℤ) = -r by omega, Int.cast_neg]
        rwa [hcast, neg_mul, Real.distInt_neg] at hle
    have hl_le : l.natAbs ≤ a - 2 := by
      have hmul_le : l.natAbs * q ≤ d.natAbs + r.natAbs := by
        have hna := congrArg Int.natAbs (by linarith : l * (q : ℤ) = d - r)
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
        have htri := Int.natAbs_sub_le d r; omega
      have hlt_mul : l.natAbs * q < (a - 1) * q := by
        have hsub_mul : (a - 2) * q + q = (a - 1) * q := by
          calc (a - 2) * q + q = (a - 2 + 1) * q := by ring
            _ = (a - 1) * q := by congr 1; omega
        omega
      have hlt_l : l.natAbs < a - 1 := Nat.lt_of_mul_lt_mul_right hlt_mul
      omega
    have htri : Real.distInt ((r : ℝ) * α) ≤
        Real.distInt ((d : ℝ) * α) + Real.distInt ((((l * (q : ℤ) : ℤ) : ℝ)) * α) := by
      rw [show (r : ℝ) * α = (d : ℝ) * α + -((((l * (q : ℤ) : ℤ) : ℝ)) * α) by
        rw [hdr]; push_cast; ring]
      exact (Real.distInt_add_le _ _).trans_eq (by rw [Real.distInt_neg])
    have hlq_dist : Real.distInt ((((l * (q : ℤ) : ℤ) : ℝ)) * α) ≤
        (l.natAbs : ℝ) * cfApproxDist α (m + 1) := by
      have hle := Real.distInt_le_abs_sub_int ((((l * (q : ℤ) : ℤ) : ℝ)) * α)
        (l * convNum α (m + 1))
      have heq : ((((l * (q : ℤ) : ℤ) : ℝ)) * α - ((l * convNum α (m + 1) : ℤ) : ℝ)) =
          (l : ℝ) * ((q : ℝ) * α - (convNum α (m + 1) : ℝ)) := by push_cast; ring
      rwa [heq, abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
        ← cfApproxDist_def] at hle
    rw [cfApproxDistPred_succ] at hrec
    have ha_ge : ((l.natAbs : ℝ) + 2) * cfApproxDist α (m + 1) ≤ (a : ℝ) * cfApproxDist α (m + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : l.natAbs + 2 ≤ a)) hDn_pos.le
    linarith [cfApproxDist_pos hα (m + 2)]

/-- Strict cluster gap isolation (`cfApproxDist α n < Real.distInt ((d : ℝ) * α)`). -/
theorem cfApproxDist_lt_distInt_of_natAbs_le {α : ℝ} (hα : Irrational α) (n : ℕ) {d : ℤ}
    (hd1 : 1 ≤ d.natAbs)
    (hd2 : d.natAbs ≤ (cfPartQuotNat α (n + 1) - 2) * convDen α n)
    (hdne : d.natAbs ≠ convDen α n) :
    cfApproxDist α n < Real.distInt ((d : ℝ) * α) :=
  lt_of_lt_of_le (by linarith [cfApproxDist_pos hα n])
    (two_mul_cfApproxDist_le_distInt_of_natAbs_le hα n hd1 hd2 hdne)

/-- Strict cluster gap isolation in `Real.distInt` form:
`Real.distInt ((convDen α n : ℝ) * α) < Real.distInt ((d : ℝ) * α)`. -/
theorem distInt_convDen_lt_distInt_of_natAbs_le {α : ℝ} (hα : Irrational α) (n : ℕ) {d : ℤ}
    (hd1 : 1 ≤ d.natAbs)
    (hd2 : d.natAbs ≤ (cfPartQuotNat α (n + 1) - 2) * convDen α n)
    (hdne : d.natAbs ≠ convDen α n) :
    Real.distInt ((convDen α n : ℝ) * α) < Real.distInt ((d : ℝ) * α) :=
  (distInt_convDen_le_cfApproxDist α n).trans_lt
    (cfApproxDist_lt_distInt_of_natAbs_le hα n hd1 hd2 hdne)

/-- Concrete cluster-gap isolation witness at `α = √17`, `n = 0`, `d = 2`: since `a₁(√17) = 8` and
`q₀(√17) = 1`, `2 ≤ (8 - 2) * 1` gives `Real.distInt (q₀ √17) < Real.distInt (2 √17)`. -/
theorem clusterGapIsolation_sqrt_seventeen_witness :
    Irrational (√17) ∧ cfPartQuotNat (√17) 1 = 8 ∧
      Real.distInt ((convDen (√17) 0 : ℝ) * √17) < Real.distInt ((2 : ℤ) * √17) := by
  have hirr : Irrational (√17) := by simpa using (by norm_num : Nat.Prime 17).irrational_sqrt
  have hlo : (4.12 : ℝ) < √17 :=
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4.12) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hhi : √17 < (4.124 : ℝ) :=
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4.124) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hfl : ⌊√17⌋ = 4 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have ha1_z : cfPartQuot (√17) 1 = 8 := by
    rw [cfPartQuot_def, cfIter_succ, cfIter_zero, Int.fract, hfl, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast; rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
    · push_cast; rw [show (8 : ℝ) + 1 = 9 by norm_num, inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
  have ha1 : cfPartQuotNat (√17) 1 = 8 := by rw [cfPartQuotNat_def, ha1_z]; rfl
  refine ⟨hirr, ha1, ?_⟩
  simpa using distInt_convDen_lt_distInt_of_natAbs_le hirr 0 (d := 2)
    (by decide) (by rw [ha1, convDen_zero]; decide) (by rw [convDen_zero]; decide)

end ClusterGapIsolation

end Dynamics
