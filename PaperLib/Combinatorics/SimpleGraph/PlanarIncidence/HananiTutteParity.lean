module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Planar Orientation, Segment Crossing, and Triangle Mod-2 Parity

Establishes the elementary planar orientation determinant, proper open-segment crossing predicate,
open-triangle membership predicate, and the mod-$2$ triangle crossing parity identity in general
position under standard Lean axioms, forming the geometric parity kernel for the piecewise-linear
Strong Hanani–Tutte theorem.

## Main definitions

- `PaperLib.PlanarIncidence.orient2D`: signed twice-area orientation determinant in $\mathbb{R}^2$.
- `PaperLib.PlanarIncidence.SegCrosses`: proper open-segment crossing predicate in $\mathbb{R}^2$.
- `PaperLib.PlanarIncidence.InOpenTriangle`: strict open-triangle membership predicate.
- `PaperLib.PlanarIncidence.zmod2Ind`: mod-$2$ indicator of a proposition in `ZMod 2`.

## Main results

- `PaperLib.PlanarIncidence.segCrosses_imp_inter_segment_nonempty`: proper crossing implies
  nonempty closed-segment intersection.
- `PaperLib.PlanarIncidence.triangle_segCrosses_parity`: mod-$2$ triangle crossing parity in
  general position.

## References

- W. T. Tutte, *Toward a theory of crossing numbers*, J. Combinatorial Theory **8** (1970), 45–53.
-/

public section

namespace PaperLib.PlanarIncidence

section OrientationAndTriangle

/-- Signed twice-area orientation determinant of three points in $\mathbb{R}^2$. -/
def orient2D (a b c : Fin 2 → ℝ) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Proper open-segment crossing predicate for two segments $[a, b]$ and $[p, q]$ in
$\mathbb{R}^2$. -/
def SegCrosses (a b p q : Fin 2 → ℝ) : Prop :=
  orient2D a b p * orient2D a b q < 0 ∧ orient2D p q a * orient2D p q b < 0

/-- Strict membership of $x \in \mathbb{R}^2$ in the open triangle $\triangle(a, b, c)$. -/
def InOpenTriangle (a b c x : Fin 2 → ℝ) : Prop :=
  0 < orient2D a b x * orient2D a b c ∧
    0 < orient2D b c x * orient2D b c a ∧
    0 < orient2D c a x * orient2D c a b

/-- Cyclic symmetry of `orient2D`. -/
theorem orient2D_cyclic (a b c : Fin 2 → ℝ) : orient2D b c a = orient2D a b c := by
  unfold orient2D; ring

private lemma orient2D_swap_ab (a b c : Fin 2 → ℝ) : orient2D b a c = -orient2D a b c := by
  unfold orient2D; ring

private lemma orient2D_swap_bc (a b c : Fin 2 → ℝ) : orient2D a c b = -orient2D a b c := by
  unfold orient2D; ring

private lemma orient2D_barycentric (a b c x : Fin 2 → ℝ) :
    orient2D a b x + orient2D b c x + orient2D c a x = orient2D a b c := by
  unfold orient2D; ring

private lemma orient2D_lineMap (a b p q : Fin 2 → ℝ) (t : ℝ) :
    orient2D a b ((1 - t) • p + t • q) = (1 - t) * orient2D a b p + t * orient2D a b q := by
  unfold orient2D; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Symmetry of `SegCrosses` between the two segments. -/
theorem segCrosses_comm {a b p q : Fin 2 → ℝ} :
    SegCrosses a b p q ↔ SegCrosses p q a b := by
  unfold SegCrosses; exact and_comm

/-- Endpoint reversal symmetry on the first segment of `SegCrosses`. -/
theorem segCrosses_swap_left {a b p q : Fin 2 → ℝ} :
    SegCrosses b a p q ↔ SegCrosses a b p q := by
  unfold SegCrosses
  rw [orient2D_swap_ab a b p, orient2D_swap_ab a b q, neg_mul_neg, mul_comm (orient2D p q b)]

/-- Endpoint reversal symmetry on the second segment of `SegCrosses`. -/
theorem segCrosses_swap_right {a b p q : Fin 2 → ℝ} :
    SegCrosses a b q p ↔ SegCrosses a b p q := by
  rw [segCrosses_comm, segCrosses_swap_left, segCrosses_comm]

/-- Properly crossing segments have nonempty closed-segment intersection. -/
theorem segCrosses_imp_inter_segment_nonempty {a b p q : Fin 2 → ℝ}
    (h : SegCrosses a b p q) : (segment ℝ a b ∩ segment ℝ p q).Nonempty := by
  rcases h with ⟨hab, hpq⟩
  set u := orient2D p q a
  set v := orient2D p q b
  set w := orient2D a b p
  set z := orient2D a b q
  have huv_ne : u - v ≠ 0 := by
    intro h0; have : u = v := sub_eq_zero.mp h0; rw [this] at hpq; nlinarith [sq_nonneg v]
  have hwz_ne : w - z ≠ 0 := by
    intro h0; have : w = z := sub_eq_zero.mp h0; rw [this] at hab; nlinarith [sq_nonneg z]
  let s : ℝ := u / (u - v)
  let t : ℝ := w / (w - z)
  have hs0 : 0 ≤ s := by
    by_cases hu : 0 < u
    · have hv : v < 0 := by nlinarith
      exact div_nonneg hu.le (by linarith)
    · have hu' : u < 0 := lt_of_le_of_ne (le_of_not_gt hu) (fun h0 ↦ by simp [h0] at hpq)
      have hv : 0 < v := by nlinarith
      exact div_nonneg_of_nonpos hu'.le (by linarith)
  have hs1 : s ≤ 1 := by
    rw [show s = u / (u - v) from rfl]
    by_cases hu : 0 < u
    · have hv : v < 0 := by nlinarith
      exact (div_le_one (by linarith)).mpr (by linarith)
    · have hu' : u < 0 := lt_of_le_of_ne (le_of_not_gt hu) (fun h0 ↦ by simp [h0] at hpq)
      have hv : 0 < v := by nlinarith
      rw [div_le_one_of_neg (by linarith)]; linarith
  have ht0 : 0 ≤ t := by
    by_cases hw : 0 < w
    · have hz : z < 0 := by nlinarith
      exact div_nonneg hw.le (by linarith)
    · have hw' : w < 0 := lt_of_le_of_ne (le_of_not_gt hw) (fun h0 ↦ by simp [h0] at hab)
      have hz : 0 < z := by nlinarith
      exact div_nonneg_of_nonpos hw'.le (by linarith)
  have ht1 : t ≤ 1 := by
    by_cases hw : 0 < w
    · have hz : z < 0 := by nlinarith
      exact (div_le_one (by linarith)).mpr (by linarith)
    · have hw' : w < 0 := lt_of_le_of_ne (le_of_not_gt hw) (fun h0 ↦ by simp [h0] at hab)
      have hz : 0 < z := by nlinarith
      rw [div_le_one_of_neg (by linarith)]; linarith
  have hdet_eq : (u - v) = -(w - z) := by
    dsimp [u, v, w, z, orient2D]; ring
  have heq : (1 - s) • a + s • b = (1 - t) • p + t • q := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdenom : (u - v) ≠ 0 := huv_ne
    have h1 : 1 - s = -v / (u - v) := by dsimp [s]; field_simp; ring
    have h2 : 1 - t = -z / (w - z) := by dsimp [t]; field_simp; ring
    rw [h1, h2]
    dsimp only [s, t]
    have hsub : w - z = -(u - v) := by linarith
    rw [hsub]
    fin_cases i
    · field_simp [hdenom]; dsimp [u, v, w, z, orient2D]; ring
    · field_simp [hdenom]; dsimp [u, v, w, z, orient2D]; ring
  refine ⟨(1 - s) • a + s • b, ?_, ?_⟩
  · exact ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩
  · rw [heq]; exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

/-- Mod-$2$ indicator of a proposition in `ZMod 2`. -/
noncomputable def zmod2Ind (P : Prop) : ZMod 2 :=
  let _ := Classical.propDecidable P
  if P then 1 else 0

/-- Congruence of `zmod2Ind` under logical equivalence. -/
theorem zmod2Ind_congr {P Q : Prop} (h : P ↔ Q) : zmod2Ind P = zmod2Ind Q := by
  unfold zmod2Ind
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

/-- Evaluation of `zmod2Ind` on a true proposition. -/
theorem zmod2Ind_pos {P : Prop} (h : P) : zmod2Ind P = 1 := by
  unfold zmod2Ind; simp [h]

/-- Evaluation of `zmod2Ind` on a false proposition. -/
theorem zmod2Ind_neg {P : Prop} (h : ¬ P) : zmod2Ind P = 0 := by
  unfold zmod2Ind; simp [h]

/-- Self-cancellation in `ZMod 2`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma segCrosses_iff_bary {a b c p q : Fin 2 → ℝ}
    (habc : orient2D a b c ≠ 0) :
    SegCrosses a b p q ↔
      (orient2D a b q - orient2D a b p) * orient2D a b c ≠ 0 ∧
      0 < -(orient2D a b p * orient2D a b c) /
          ((orient2D a b q - orient2D a b p) * orient2D a b c) ∧
      -(orient2D a b p * orient2D a b c) /
          ((orient2D a b q - orient2D a b p) * orient2D a b c) < 1 ∧
      0 < orient2D b c p * orient2D a b c +
          (orient2D b c q - orient2D b c p) * orient2D a b c *
            (-(orient2D a b p * orient2D a b c) /
              ((orient2D a b q - orient2D a b p) * orient2D a b c)) ∧
      0 < orient2D c a p * orient2D a b c +
          (orient2D c a q - orient2D c a p) * orient2D a b c *
            (-(orient2D a b p * orient2D a b c) /
              ((orient2D a b q - orient2D a b p) * orient2D a b c)) := by
  set d := orient2D a b c
  set α₁ := orient2D a b p * d
  set β₁ := (orient2D a b q - orient2D a b p) * d
  set α₂ := orient2D b c p * d
  set β₂ := (orient2D b c q - orient2D b c p) * d
  set α₃ := orient2D c a p * d
  set β₃ := (orient2D c a q - orient2D c a p) * d
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero habc
  have hd4 : 0 < d ^ 4 := by positivity
  have hprod : α₁ * (α₁ + β₁) = orient2D a b p * orient2D a b q * d ^ 2 := by
    dsimp [α₁, β₁]; ring
  have hneg_iff : orient2D a b p * orient2D a b q < 0 ↔
      β₁ ≠ 0 ∧ 0 < -α₁ / β₁ ∧ -α₁ / β₁ < 1 := by
    constructor
    · intro hlt
      have hαβ : α₁ * (α₁ + β₁) < 0 := by
        rw [hprod]; exact mul_neg_of_neg_of_pos hlt hd2
      have hβ₁ : β₁ ≠ 0 := by
        intro h0; rw [h0, add_zero] at hαβ; nlinarith [sq_nonneg α₁]
      refine ⟨hβ₁, ?_, ?_⟩
      · by_cases hpos : 0 < β₁
        · have hαneg : α₁ < 0 := by nlinarith
          exact div_pos (neg_pos.mpr hαneg) hpos
        · have hβneg : β₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hβ₁
          have hαpos : 0 < α₁ := by nlinarith
          exact div_pos_of_neg_of_neg (neg_neg_of_pos hαpos) hβneg
      · by_cases hpos : 0 < β₁
        · rw [div_lt_one hpos]; nlinarith
        · have hβneg : β₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hβ₁
          rw [div_lt_one_of_neg hβneg]; nlinarith
    · rintro ⟨hβ₁, h0, h1⟩
      have hαβ : α₁ * (α₁ + β₁) < 0 := by
        by_cases hpos : 0 < β₁
        · have hαneg : α₁ < 0 := by have := (div_pos_iff_of_pos_right hpos).mp h0; linarith
          have hsum : 0 < α₁ + β₁ := by have := (div_lt_one hpos).mp h1; linarith
          exact mul_neg_of_neg_of_pos hαneg hsum
        · have hβneg : β₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hβ₁
          have hαpos : 0 < α₁ := by
            have := (div_pos_iff.mp h0).resolve_left (fun h ↦ lt_asymm h.2 hβneg); linarith
          have hsum : α₁ + β₁ < 0 := by
            have := (div_lt_one_of_neg hβneg).mp h1; linarith
          exact mul_neg_of_pos_of_neg hαpos hsum
      rw [hprod] at hαβ
      exact (mul_neg_iff.mp hαβ).elim (fun ⟨_, h⟩ ↦ (not_lt_of_ge hd2.le h).elim) And.left
  have hpl_bc : orient2D b c p * orient2D a b q - orient2D b c q * orient2D a b p =
      -(orient2D a b c * orient2D p q b) := by unfold orient2D; ring
  have hpl_ca : orient2D c a p * orient2D a b q - orient2D c a q * orient2D a b p =
      orient2D a b c * orient2D p q a := by unfold orient2D; ring
  have hcr : ∀ (hβ₁ : β₁ ≠ 0),
      let t := -α₁ / β₁
      (α₂ + β₂ * t) * (α₃ + β₃ * t) =
        -(orient2D p q a * orient2D p q b) * d ^ 4 / (orient2D a b q - orient2D a b p) ^ 2 ∧
      (α₂ + β₂ * t) + (α₃ + β₃ * t) = d ^ 2 := by
    intro hβ₁ t
    have hsub_ne : orient2D a b q - orient2D a b p ≠ 0 := left_ne_zero_of_mul hβ₁
    have ht : t = -orient2D a b p / (orient2D a b q - orient2D a b p) := by
      dsimp [t, α₁, β₁]; rw [← neg_mul, mul_div_mul_right _ _ habc]
    have hval2 : α₂ + β₂ * t =
        -(d ^ 2 * orient2D p q b) / (orient2D a b q - orient2D a b p) := by
      rw [ht]; dsimp [α₂, β₂, d]
      field_simp [hsub_ne]
      linear_combination orient2D a b c * hpl_bc
    have hval3 : α₃ + β₃ * t =
        d ^ 2 * orient2D p q a / (orient2D a b q - orient2D a b p) := by
      rw [ht]; dsimp [α₃, β₃, d]
      field_simp [hsub_ne]
      linear_combination orient2D a b c * hpl_ca
    have hsum : (α₂ + β₂ * t) + (α₃ + β₃ * t) = d ^ 2 := by
      rw [hval2, hval3, ← add_div]
      have hdiff : orient2D p q a - orient2D p q b = orient2D a b q - orient2D a b p := by
        unfold orient2D; ring
      rw [show -(d ^ 2 * orient2D p q b) + d ^ 2 * orient2D p q a =
          d ^ 2 * (orient2D p q a - orient2D p q b) by ring, hdiff,
        mul_div_cancel_right₀ _ hsub_ne]
    have hmul : (α₂ + β₂ * t) * (α₃ + β₃ * t) =
        -(orient2D p q a * orient2D p q b) * d ^ 4 / (orient2D a b q - orient2D a b p) ^ 2 := by
      rw [hval2, hval3]; field_simp [hsub_ne]
    exact ⟨hmul, hsum⟩
  unfold SegCrosses
  rw [hneg_iff]
  constructor
  · rintro ⟨⟨hβ₁, h0, h1⟩, hpq⟩
    obtain ⟨hmul, hsum⟩ := hcr hβ₁
    have hsub_sq : 0 < (orient2D a b q - orient2D a b p) ^ 2 :=
      sq_pos_of_ne_zero (left_ne_zero_of_mul hβ₁)
    have hprod_pos : 0 < (α₂ + β₂ * (-α₁ / β₁)) * (α₃ + β₃ * (-α₁ / β₁)) := by
      rw [hmul]; exact div_pos (mul_pos (neg_pos.mpr hpq) hd4) hsub_sq
    refine ⟨hβ₁, h0, h1, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hβ₁, h0, h1, h2, h3⟩
    refine ⟨⟨hβ₁, h0, h1⟩, ?_⟩
    obtain ⟨hmul, _⟩ := hcr hβ₁
    have hsub_sq : 0 < (orient2D a b q - orient2D a b p) ^ 2 :=
      sq_pos_of_ne_zero (left_ne_zero_of_mul hβ₁)
    have hprod_pos : 0 < -(orient2D p q a * orient2D p q b) * d ^ 4 /
        (orient2D a b q - orient2D a b p) ^ 2 := by rw [← hmul]; exact mul_pos h2 h3
    have hnum_pos : 0 < -(orient2D p q a * orient2D p q b) * d ^ 4 :=
      (div_pos_iff_of_pos_right hsub_sq).mp hprod_pos
    nlinarith

private lemma affine_three_parity (α β : Fin 3 → ℝ)
    (hα_ne : ∀ i, α i ≠ 0)
    (hαβ_ne : ∀ i, α i + β i ≠ 0)
    (hroots_ne : ∀ i j, i ≠ j → β i ≠ 0 → β j ≠ 0 → -α i / β i ≠ -α j / β j) :
    (∑ i : Fin 3, zmod2Ind
      (β i ≠ 0 ∧ 0 < -α i / β i ∧ -α i / β i < 1 ∧
        ∀ j : Fin 3, j ≠ i → 0 < α j + β j * (-α i / β i))) =
    zmod2Ind (∀ i : Fin 3, 0 < α i) + zmod2Ind (∀ i : Fin 3, 0 < α i + β i) := by
  classical
  let root : Fin 3 → ℝ := fun i ↦ -α i / β i
  let P_side : Fin 3 → Prop := fun i ↦
    β i ≠ 0 ∧ 0 < root i ∧ root i < 1 ∧ ∀ j : Fin 3, j ≠ i → 0 < α j + β j * root i
  have hroot_ne0 : ∀ i, β i ≠ 0 → root i ≠ 0 := fun i hβ h0 ↦
    hα_ne i (neg_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hβ))
  have hroot_ne1 : ∀ i, β i ≠ 0 → root i ≠ 1 := fun i hβ h1 ↦ by
    have : -α i = β i := (div_eq_one_iff_eq hβ).mp h1
    exact hαβ_ne i (by linarith)
  by_cases hflat : ∃ i : Fin 3, β i = 0 ∧ α i ≤ 0
  · obtain ⟨i₀, hβ0, hα0⟩ := hflat
    have hside0 : ∀ i : Fin 3, ¬ P_side i := fun i hP ↦ by
      have hi : i₀ ≠ i := fun h ↦ hP.1 (h ▸ hβ0)
      have := hP.2.2.2 i₀ hi; rw [hβ0, zero_mul, add_zero] at this; linarith
    have hp0 : ¬ ∀ i, 0 < α i := fun h ↦ not_lt_of_ge hα0 (h i₀)
    have hq0 : ¬ ∀ i, 0 < α i + β i := fun h ↦ by
      have := h i₀; rw [hβ0, add_zero] at this; linarith
    change ∑ i : Fin 3, zmod2Ind (P_side i) = _
    rw [Finset.sum_eq_zero (fun i _ ↦ zmod2Ind_neg (hside0 i)),
      zmod2Ind_neg hp0, zmod2Ind_neg hq0, add_zero]
  push Not at hflat
  have hpos_iff : ∀ (j : Fin 3) (t : ℝ), 0 < α j + β j * t ↔
      (0 < β j → root j < t) ∧ (β j < 0 → t < root j) := by
    intro j t
    rcases lt_trichotomy (β j) 0 with hneg | hzero | hpos
    · constructor
      · intro h; refine ⟨fun h' ↦ (lt_asymm hneg h').elim, fun _ ↦ ?_⟩
        dsimp [root]; rw [lt_div_iff_of_neg hneg]; linarith
      · intro h; have ht := h.2 hneg; dsimp [root] at ht
        have := (lt_div_iff_of_neg hneg).mp ht; linarith
    · rw [hzero, zero_mul, add_zero]
      exact ⟨fun _ ↦ ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (lt_irrefl 0 h).elim⟩,
        fun _ ↦ hflat j hzero⟩
    · constructor
      · intro h; refine ⟨fun _ ↦ ?_, fun h' ↦ (lt_asymm hpos h').elim⟩
        dsimp [root]; rw [div_lt_iff₀ hpos]; linarith
      · intro h; have ht := h.1 hpos; dsimp [root] at ht
        have := (div_lt_iff₀ hpos).mp ht; linarith
  let lowSet : Finset ℝ := insert 0 ((Finset.univ.filter fun i : Fin 3 ↦ 0 < β i).image root)
  let upSet : Finset ℝ := insert 1 ((Finset.univ.filter fun i : Fin 3 ↦ β i < 0).image root)
  let L : ℝ := lowSet.max' (Finset.insert_nonempty _ _)
  let U : ℝ := upSet.min' (Finset.insert_nonempty _ _)
  have h0_le_L : 0 ≤ L := Finset.le_max' lowSet 0 (Finset.mem_insert_self 0 _)
  have hU_le_1 : U ≤ 1 := Finset.min'_le upSet 1 (Finset.mem_insert_self 1 _)
  have hlow_le : ∀ i, 0 < β i → root i ≤ L := fun i hβ ↦
    Finset.le_max' lowSet (root i) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem root (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hβ⟩)))
  have hup_ge : ∀ i, β i < 0 → U ≤ root i := fun i hβ ↦
    Finset.min'_le upSet (root i) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem root (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hβ⟩)))
  have hp_iff : (∀ i, 0 < α i) ↔ L = 0 ∧ L < U := by
    have hα_pos : (∀ i, 0 < α i) ↔ (∀ i, 0 < β i → root i < 0) ∧ (∀ i, β i < 0 → 0 < root i) := by
      constructor
      · intro h; refine ⟨fun i hi ↦ ((hpos_iff i 0).mp (by simpa using h i)).1 hi,
          fun i hi ↦ ((hpos_iff i 0).mp (by simpa using h i)).2 hi⟩
      · intro ⟨h1, h2⟩ i; simpa using (hpos_iff i 0).mpr ⟨h1 i, h2 i⟩
    rw [hα_pos]
    constructor
    · rintro ⟨h1, h2⟩
      have hL0 : L = 0 := le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
          exact (h1 i (Finset.mem_filter.mp hi).2).le) h0_le_L
      have h0U : 0 < U := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact zero_lt_one
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
          exact h2 i (Finset.mem_filter.mp hi).2
      exact ⟨hL0, hL0 ▸ h0U⟩
    · rintro ⟨hL0, hLU⟩
      refine ⟨fun i hi ↦ lt_of_le_of_ne (hL0 ▸ hlow_le i hi) (hroot_ne0 i hi.ne'),
        fun i hi ↦ lt_of_lt_of_le (hL0 ▸ hLU) (hup_ge i hi)⟩
  have hq_iff : (∀ i, 0 < α i + β i) ↔ U = 1 ∧ L < U := by
    have hαβ_pos : (∀ i, 0 < α i + β i) ↔
        (∀ i, 0 < β i → root i < 1) ∧ (∀ i, β i < 0 → 1 < root i) := by
      constructor
      · intro h; refine ⟨fun i hi ↦ ((hpos_iff i 1).mp (by simpa using h i)).1 hi,
          fun i hi ↦ ((hpos_iff i 1).mp (by simpa using h i)).2 hi⟩
      · intro ⟨h1, h2⟩ i; simpa using (hpos_iff i 1).mpr ⟨h1 i, h2 i⟩
    rw [hαβ_pos]
    constructor
    · rintro ⟨h1, h2⟩
      have hU1 : U = 1 := le_antisymm hU_le_1 (Finset.le_min' _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
          exact (h2 i (Finset.mem_filter.mp hi).2).le)
      have hL1 : L < 1 := (Finset.max'_lt_iff _ _).mpr fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact zero_lt_one
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
          exact h1 i (Finset.mem_filter.mp hi).2
      exact ⟨hU1, hU1 ▸ hL1⟩
    · rintro ⟨hU1, hLU⟩
      refine ⟨fun i hi ↦ lt_of_le_of_lt (hlow_le i hi) (hU1 ▸ hLU),
        fun i hi ↦ lt_of_le_of_ne (hU1 ▸ hup_ge i hi) (hroot_ne1 i hi.ne).symm⟩
  have hside_iff : ∀ i : Fin 3, P_side i ↔
      ((0 < β i ∧ root i = L) ∨ (β i < 0 ∧ root i = U)) ∧ L < U := by
    intro i
    constructor
    · rintro ⟨hβi, h0, h1, hother⟩
      have hother' : ∀ j, j ≠ i → (0 < β j → root j < root i) ∧ (β j < 0 → root i < root j) :=
        fun j hj ↦ (hpos_iff j (root i)).mp (hother j hj)
      rcases lt_or_gt_of_ne hβi with hneg | hpos
      · have hUi : U = root i := le_antisymm (hup_ge i hneg) (Finset.le_min' _ _ _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1.le
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
            by_cases hji : j = i
            · rw [hji]
            · exact ((hother' j hji).2 (Finset.mem_filter.mp hj).2).le)
        have hLi : L < root i := (Finset.max'_lt_iff _ _).mpr fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
            have hji : j ≠ i := fun h ↦ lt_asymm hneg (h ▸ (Finset.mem_filter.mp hj).2)
            exact (hother' j hji).1 (Finset.mem_filter.mp hj).2
        exact ⟨Or.inr ⟨hneg, hUi.symm⟩, hUi ▸ hLi⟩
      · have hLi : L = root i := le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0.le
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
            by_cases hji : j = i
            · rw [hji]
            · exact ((hother' j hji).1 (Finset.mem_filter.mp hj).2).le) (hlow_le i hpos)
        have hUi : root i < U := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
            have hji : j ≠ i := fun h ↦ lt_asymm hpos (h ▸ (Finset.mem_filter.mp hj).2)
            exact (hother' j hji).2 (Finset.mem_filter.mp hj).2
        exact ⟨Or.inl ⟨hpos, hLi.symm⟩, hLi ▸ hUi⟩
    · rintro ⟨⟨hpos, hreq⟩ | ⟨hneg, hreq⟩, hLU⟩
      · refine ⟨hpos.ne', lt_of_le_of_ne (hreq ▸ h0_le_L) (hroot_ne0 i hpos.ne').symm,
          lt_of_lt_of_le (hreq ▸ hLU) hU_le_1, fun j hj ↦ (hpos_iff j (root i)).mpr ⟨?_, ?_⟩⟩
        · intro hβj; exact lt_of_le_of_ne (hreq ▸ hlow_le j hβj) (hroots_ne j i hj hβj.ne' hpos.ne')
        · intro hβj; exact lt_of_lt_of_le (hreq ▸ hLU) (hup_ge j hβj)
      · refine ⟨hneg.ne, lt_of_le_of_lt h0_le_L (hreq ▸ hLU),
          lt_of_le_of_ne (hreq ▸ hU_le_1) (hroot_ne1 i hneg.ne),
          fun j hj ↦ (hpos_iff j (root i)).mpr ⟨?_, ?_⟩⟩
        · intro hβj; exact lt_of_le_of_lt (hlow_le j hβj) (hreq ▸ hLU)
        · intro hβj
          exact lt_of_le_of_ne (hreq ▸ hup_ge j hβj) (hroots_ne i j hj.symm hneg.ne hβj.ne)
  change ∑ i : Fin 3, zmod2Ind (P_side i) = _
  rw [zmod2Ind_congr hp_iff, zmod2Ind_congr hq_iff]
  by_cases hLU : L < U
  · have hlow_sum : zmod2Ind (L = 0) + ∑ i : Fin 3, zmod2Ind (0 < β i ∧ root i = L) = 1 := by
      have hmem : L ∈ lowSet := Finset.max'_mem lowSet _
      rcases Finset.mem_insert.mp hmem with hL0 | hLimg
      · rw [zmod2Ind_pos hL0, Finset.sum_eq_zero fun i _ ↦ zmod2Ind_neg fun ⟨hβ, hr⟩ ↦
          hroot_ne0 i hβ.ne' (hr.trans hL0), add_zero]
      · obtain ⟨i₀, hi₀, hr₀⟩ := Finset.mem_image.mp hLimg
        have hβ₀ : 0 < β i₀ := (Finset.mem_filter.mp hi₀).2
        have hLne0 : L ≠ 0 := hr₀ ▸ hroot_ne0 i₀ hβ₀.ne'
        rw [zmod2Ind_neg hLne0, zero_add, Finset.sum_eq_single i₀]
        · exact zmod2Ind_pos ⟨hβ₀, hr₀⟩
        · intro j _ hji; exact zmod2Ind_neg fun ⟨hβj, hrj⟩ ↦
            hroots_ne j i₀ hji hβj.ne' hβ₀.ne' (hrj.trans hr₀.symm)
        · intro h; exact (h (Finset.mem_univ i₀)).elim
    have hup_sum : zmod2Ind (U = 1) + ∑ i : Fin 3, zmod2Ind (β i < 0 ∧ root i = U) = 1 := by
      have hmem : U ∈ upSet := Finset.min'_mem upSet _
      rcases Finset.mem_insert.mp hmem with hU1 | hUimg
      · rw [zmod2Ind_pos hU1, Finset.sum_eq_zero fun i _ ↦ zmod2Ind_neg fun ⟨hβ, hr⟩ ↦
          hroot_ne1 i hβ.ne (hr.trans hU1), add_zero]
      · obtain ⟨i₀, hi₀, hr₀⟩ := Finset.mem_image.mp hUimg
        have hβ₀ : β i₀ < 0 := (Finset.mem_filter.mp hi₀).2
        have hUne1 : U ≠ 1 := hr₀ ▸ hroot_ne1 i₀ hβ₀.ne
        rw [zmod2Ind_neg hUne1, zero_add, Finset.sum_eq_single i₀]
        · exact zmod2Ind_pos ⟨hβ₀, hr₀⟩
        · intro j _ hji; exact zmod2Ind_neg fun ⟨hβj, hrj⟩ ↦
            hroots_ne j i₀ hji hβj.ne hβ₀.ne (hrj.trans hr₀.symm)
        · intro h; exact (h (Finset.mem_univ i₀)).elim
    have hsplit : ∑ i : Fin 3, zmod2Ind (P_side i) =
        (∑ i : Fin 3, zmod2Ind (0 < β i ∧ root i = L)) +
        (∑ i : Fin 3, zmod2Ind (β i < 0 ∧ root i = U)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zmod2Ind_congr (hside_iff i)]
      by_cases h1 : 0 < β i ∧ root i = L
      · have h2 : ¬ (β i < 0 ∧ root i = U) := fun h ↦ lt_asymm h1.1 h.1
        rw [zmod2Ind_pos ⟨Or.inl h1, hLU⟩, zmod2Ind_pos h1, zmod2Ind_neg h2, add_zero]
      · by_cases h2 : β i < 0 ∧ root i = U
        · rw [zmod2Ind_pos ⟨Or.inr h2, hLU⟩, zmod2Ind_neg h1, zmod2Ind_pos h2, zero_add]
        · rw [zmod2Ind_neg (by tauto), zmod2Ind_neg h1, zmod2Ind_neg h2, add_zero]
    rw [hsplit, zmod2Ind_congr (and_iff_left hLU), zmod2Ind_congr (and_iff_left hLU)]
    have hadd : (zmod2Ind (L = 0) + zmod2Ind (U = 1)) +
        ((∑ i : Fin 3, zmod2Ind (0 < β i ∧ root i = L)) +
         (∑ i : Fin 3, zmod2Ind (β i < 0 ∧ root i = U))) = 0 := by
      calc _ = (zmod2Ind (L = 0) + ∑ i : Fin 3, zmod2Ind (0 < β i ∧ root i = L)) +
               (zmod2Ind (U = 1) + ∑ i : Fin 3, zmod2Ind (β i < 0 ∧ root i = U)) := by ring
        _ = 1 + 1 := by rw [hlow_sum, hup_sum]
        _ = 0 := by decide
    calc (∑ i : Fin 3, zmod2Ind (0 < β i ∧ root i = L)) +
          (∑ i : Fin 3, zmod2Ind (β i < 0 ∧ root i = U))
        = ((zmod2Ind (L = 0) + zmod2Ind (U = 1)) +
            ((∑ i : Fin 3, zmod2Ind (0 < β i ∧ root i = L)) +
             (∑ i : Fin 3, zmod2Ind (β i < 0 ∧ root i = U)))) +
          (zmod2Ind (L = 0) + zmod2Ind (U = 1)) := by
            rw [add_assoc, add_comm ((∑ i, _) + _), ← add_assoc, zmod2_add_self, zero_add]
      _ = 0 + (zmod2Ind (L = 0) + zmod2Ind (U = 1)) := by rw [hadd]
      _ = zmod2Ind (L = 0) + zmod2Ind (U = 1) := zero_add _
  · rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [zmod2Ind_congr (hside_iff i)]; exact zmod2Ind_neg fun h ↦ hLU h.2,
      zmod2Ind_neg fun h ↦ hLU h.2, zmod2Ind_neg fun h ↦ hLU h.2, add_zero]

/-- **Triangle Mod-$2$ Crossing Parity Lemma**: for five points `a, b, c, p, q` in general
position (no three collinear), the parity of the number of triangle sides properly crossed by
`[p, q]` equals the parity of how many of `p, q` lie in the open triangle `△(a, b, c)`. -/
theorem triangle_segCrosses_parity {a b c p q : Fin 2 → ℝ}
    (hgen : ∀ (x y z : Fin 5), x ≠ y → y ≠ z → x ≠ z →
      orient2D (![a, b, c, p, q] x) (![a, b, c, p, q] y) (![a, b, c, p, q] z) ≠ 0) :
    zmod2Ind (SegCrosses a b p q) + zmod2Ind (SegCrosses b c p q) +
      zmod2Ind (SegCrosses c a p q) =
    zmod2Ind (InOpenTriangle a b c p) + zmod2Ind (InOpenTriangle a b c q) := by
  have habc : orient2D a b c ≠ 0 := hgen 0 1 2 (by decide) (by decide) (by decide)
  have habp : orient2D a b p ≠ 0 := hgen 0 1 3 (by decide) (by decide) (by decide)
  have habq : orient2D a b q ≠ 0 := hgen 0 1 4 (by decide) (by decide) (by decide)
  have hbcp : orient2D b c p ≠ 0 := hgen 1 2 3 (by decide) (by decide) (by decide)
  have hbcq : orient2D b c q ≠ 0 := hgen 1 2 4 (by decide) (by decide) (by decide)
  have hcap : orient2D c a p ≠ 0 := hgen 2 0 3 (by decide) (by decide) (by decide)
  have hcaq : orient2D c a q ≠ 0 := hgen 2 0 4 (by decide) (by decide) (by decide)
  have hpqa : orient2D p q a ≠ 0 := hgen 3 4 0 (by decide) (by decide) (by decide)
  have hpqb : orient2D p q b ≠ 0 := hgen 3 4 1 (by decide) (by decide) (by decide)
  have hpqc : orient2D p q c ≠ 0 := hgen 3 4 2 (by decide) (by decide) (by decide)
  set d := orient2D a b c
  let α : Fin 3 → ℝ := fun
    | 0 => orient2D a b p * d
    | 1 => orient2D b c p * d
    | 2 => orient2D c a p * d
  let β : Fin 3 → ℝ := fun
    | 0 => (orient2D a b q - orient2D a b p) * d
    | 1 => (orient2D b c q - orient2D b c p) * d
    | 2 => (orient2D c a q - orient2D c a p) * d
  have hα_ne : ∀ i, α i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact mul_ne_zero habp habc
    · exact mul_ne_zero hbcp habc
    · exact mul_ne_zero hcap habc
  have hαβ_ne : ∀ i, α i + β i ≠ 0 := fun i ↦ by
    fin_cases i
    · have h0 : α 0 + β 0 = orient2D a b q * d := by dsimp [α, β]; ring
      rw [h0]; exact mul_ne_zero habq habc
    · have h1 : α 1 + β 1 = orient2D b c q * d := by dsimp [α, β]; ring
      rw [h1]; exact mul_ne_zero hbcq habc
    · have h2 : α 2 + β 2 = orient2D c a q * d := by dsimp [α, β]; ring
      rw [h2]; exact mul_ne_zero hcaq habc
  have hroots_ne : ∀ i j : Fin 3, i ≠ j → β i ≠ 0 → β j ≠ 0 → -α i / β i ≠ -α j / β j := by
    intro i j hij hβi hβj heq
    set t := -α i / β i
    have ht_i : α i + β i * t = 0 := by dsimp [t]; field_simp [hβi]; ring
    have ht_j : α j + β j * t = 0 := by
      have : t = -α j / β j := heq
      rw [this]; field_simp [hβj]; ring
    let x := (1 - t) • p + t • q
    have hval : ∀ k : Fin 3, α k + β k * t =
        (match k with | 0 => orient2D a b x | 1 => orient2D b c x | 2 => orient2D c a x) * d := by
      intro k; fin_cases k <;> simp [α, β, x, orient2D_lineMap] <;> ring
    have hkill : ∀ {u v w : Fin 2 → ℝ}, orient2D u v w ≠ 0 → orient2D u v x = 0 →
        orient2D v w x = 0 → orient2D p q v = 0 := by
      intro u v w huvw h1 h2
      have hx_eq : x = v := by
        have hlin : (v 0 - u 0) * (x 1 - v 1) - (v 1 - u 1) * (x 0 - v 0) = 0 := by
          unfold orient2D at h1; linarith
        have hlin2 : (w 0 - v 0) * (x 1 - v 1) - (w 1 - v 1) * (x 0 - v 0) = 0 := by
          unfold orient2D at h2; linarith
        have hdet : (v 0 - u 0) * (w 1 - v 1) - (v 1 - u 1) * (w 0 - v 0) ≠ 0 := by
          intro h0; apply huvw; unfold orient2D; linarith
        have hx0 : x 0 - v 0 = 0 := by
          have : ((v 0 - u 0) * (w 1 - v 1) - (v 1 - u 1) * (w 0 - v 0)) * (x 0 - v 0) = 0 := by
            linear_combination (w 0 - v 0) * hlin - (v 0 - u 0) * hlin2
          exact (mul_eq_zero.mp this).resolve_left hdet
        have hx1 : x 1 - v 1 = 0 := by
          have : ((v 0 - u 0) * (w 1 - v 1) - (v 1 - u 1) * (w 0 - v 0)) * (x 1 - v 1) = 0 := by
            linear_combination (w 1 - v 1) * hlin - (v 1 - u 1) * hlin2
          exact (mul_eq_zero.mp this).resolve_left hdet
        ext k; fin_cases k
        · exact sub_eq_zero.mp hx0
        · exact sub_eq_zero.mp hx1
      rw [← hx_eq]; dsimp [x]; rw [orient2D_lineMap]; unfold orient2D; ring
    have h01 : orient2D a b x = 0 → orient2D b c x = 0 → False := fun h0 h1 ↦
      hpqb (hkill habc h0 h1)
    have h12 : orient2D b c x = 0 → orient2D c a x = 0 → False := fun h1 h2 ↦
      hpqc (hkill (by rwa [orient2D_cyclic]) h1 h2)
    have h20 : orient2D c a x = 0 → orient2D a b x = 0 → False := fun h2 h0 ↦
      hpqa (hkill (by rwa [orient2D_cyclic, orient2D_cyclic]) h2 h0)
    rw [hval i] at ht_i; rw [hval j] at ht_j
    have hzi := (mul_eq_zero.mp ht_i).resolve_right habc
    have hzj := (mul_eq_zero.mp ht_j).resolve_right habc
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact h01 hzi hzj
    · exact h20 hzj hzi
    · exact h01 hzj hzi
    · exact hij rfl
    · exact h12 hzi hzj
    · exact h20 hzi hzj
    · exact h12 hzj hzi
    · exact hij rfl
  have hmain := affine_three_parity α β hα_ne hαβ_ne hroots_ne
  rw [Fin.sum_univ_three] at hmain
  have hside0 : SegCrosses a b p q ↔
      β 0 ≠ 0 ∧ 0 < -α 0 / β 0 ∧ -α 0 / β 0 < 1 ∧
        ∀ j : Fin 3, j ≠ 0 → 0 < α j + β j * (-α 0 / β 0) := by
    rw [segCrosses_iff_bary habc]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, fun j hj ↦ ?_⟩; fin_cases j
      · exact (hj rfl).elim
      · exact h4
      · exact h5
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4 1 (by decide), h4 2 (by decide)⟩
  have hside1 : SegCrosses b c p q ↔
      β 1 ≠ 0 ∧ 0 < -α 1 / β 1 ∧ -α 1 / β 1 < 1 ∧
        ∀ j : Fin 3, j ≠ 1 → 0 < α j + β j * (-α 1 / β 1) := by
    have hbc_a : orient2D b c a ≠ 0 := by rwa [orient2D_cyclic]
    have h1 := segCrosses_iff_bary (p := p) (q := q) hbc_a
    rw [orient2D_cyclic a b c] at h1
    rw [h1]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, fun j hj ↦ ?_⟩; fin_cases j
      · exact h5
      · exact (hj rfl).elim
      · exact h4
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4 2 (by decide), h4 0 (by decide)⟩
  have hside2 : SegCrosses c a p q ↔
      β 2 ≠ 0 ∧ 0 < -α 2 / β 2 ∧ -α 2 / β 2 < 1 ∧
        ∀ j : Fin 3, j ≠ 2 → 0 < α j + β j * (-α 2 / β 2) := by
    have hca_b : orient2D c a b ≠ 0 := by rwa [orient2D_cyclic, orient2D_cyclic]
    have h1 := segCrosses_iff_bary (p := p) (q := q) hca_b
    rw [orient2D_cyclic b c a, orient2D_cyclic a b c] at h1
    rw [h1]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, fun j hj ↦ ?_⟩; fin_cases j
      · exact h4
      · exact h5
      · exact (hj rfl).elim
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4 0 (by decide), h4 1 (by decide)⟩
  have hp_tri : InOpenTriangle a b c p ↔ ∀ i : Fin 3, 0 < α i := by
    unfold InOpenTriangle
    rw [orient2D_cyclic a b c, orient2D_cyclic b c a, orient2D_cyclic a b c]
    constructor
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  have hq_tri : InOpenTriangle a b c q ↔ ∀ i : Fin 3, 0 < α i + β i := by
    unfold InOpenTriangle
    rw [orient2D_cyclic a b c, orient2D_cyclic b c a, orient2D_cyclic a b c]
    have h0 : α 0 + β 0 = orient2D a b q * d := by dsimp [α, β]; ring
    have h1 : α 1 + β 1 = orient2D b c q * d := by dsimp [α, β]; ring
    have h2 : α 2 + β 2 = orient2D c a q * d := by dsimp [α, β]; ring
    constructor
    · rintro ⟨h0', h1', h2'⟩ i; fin_cases i
      · rwa [h0]
      · rwa [h1]
      · rwa [h2]
    · intro h; exact ⟨h0 ▸ h 0, h1 ▸ h 1, h2 ▸ h 2⟩
  rw [zmod2Ind_congr hside0, zmod2Ind_congr hside1, zmod2Ind_congr hside2,
    zmod2Ind_congr hp_tri, zmod2Ind_congr hq_tri]
  exact hmain

end OrientationAndTriangle

section PolygonalChainsAndPerturbation

/-- Closed polygonal trace of a point chain `c : List (Fin 2 → ℝ)`: the union of closed
segments joining consecutive entries. -/
@[expose] def plTrace : List (Fin 2 → ℝ) → Set (Fin 2 → ℝ)
  | [] => ∅
  | [_] => ∅
  | a :: b :: t => segment ℝ a b ∪ plTrace (b :: t)

/-- Consecutive segment pairs of a polygonal point chain. -/
@[expose] def plSegs : List (Fin 2 → ℝ) → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: plSegs (b :: t)

/-- `plTrace` of the empty chain is empty. -/
@[simp] theorem plTrace_nil : plTrace [] = ∅ := rfl

/-- `plTrace` of a singleton chain is empty. -/
@[simp] theorem plTrace_singleton (a : Fin 2 → ℝ) : plTrace [a] = ∅ := rfl

/-- `plSegs` of the empty chain is empty. -/
@[simp] theorem plSegs_nil : plSegs [] = [] := rfl

/-- `plSegs` of a singleton chain is empty. -/
@[simp] theorem plSegs_singleton (a : Fin 2 → ℝ) : plSegs [a] = [] := rfl

/-- `plSegs` step lemma on a chain of length at least two. -/
@[simp] theorem plSegs_cons_cons (a b : Fin 2 → ℝ) (t : List (Fin 2 → ℝ)) :
    plSegs (a :: b :: t) = (a, b) :: plSegs (b :: t) := rfl

/-- Membership in `plTrace c` is equivalent to membership in some segment of `plSegs c`. -/
theorem mem_plTrace_iff_exists_plSegs (c : List (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    x ∈ plTrace c ↔ ∃ s ∈ plSegs c, x ∈ segment ℝ s.1 s.2 := by
  induction c with
  | nil => simp [plTrace, plSegs]
  | cons a t ih =>
    cases t with
    | nil => simp [plTrace, plSegs]
    | cons b t' => simp [plTrace, plSegs, ih]

private lemma plSegs_append_cons (p : List (Fin 2 → ℝ)) (b : Fin 2 → ℝ) (t : List (Fin 2 → ℝ)) :
    plSegs (p ++ b :: t) = plSegs (p ++ [b]) ++ plSegs (b :: t) := by
  induction p with
  | nil => simp
  | cons a p' ih =>
    cases p' with
    | nil => simp [plSegs]
    | cons a' p'' =>
      change (a, a') :: plSegs (a' :: (p'' ++ b :: t)) =
        (a, a') :: (plSegs (a' :: (p'' ++ [b])) ++ plSegs (b :: t))
      exact congrArg ((a, a') :: ·) ih

private lemma plSegs_concat_of_last {p : List (Fin 2 → ℝ)} {b : Fin 2 → ℝ}
    (hb : p.getLast? = some b) (a : Fin 2 → ℝ) :
    plSegs (p ++ [a]) = plSegs p ++ [(b, a)] := by
  induction p with
  | nil => simp at hb
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb; simp [plSegs]
    | cons y t' =>
      have hb' : (y :: t').getLast? = some b := by simpa using hb
      change (x, y) :: plSegs ((y :: t') ++ [a]) = (x, y) :: (plSegs (y :: t') ++ [(b, a)])
      exact congrArg ((x, y) :: ·) (ih hb')

/-- Reversing a polygonal chain reverses and swaps its segment list. -/
theorem plSegs_reverse (c : List (Fin 2 → ℝ)) :
    plSegs c.reverse = (plSegs c).reverse.map Prod.swap := by
  induction c with
  | nil => simp [plSegs]
  | cons a t ih =>
    cases t with
    | nil => simp [plSegs]
    | cons b t' =>
      have hlast : (b :: t').reverse.getLast? = some b := by simp
      rw [List.reverse_cons, plSegs_concat_of_last hlast a, ih]
      simp [plSegs]

/-- Reversing a polygonal chain preserves its closed trace. -/
theorem plTrace_reverse (c : List (Fin 2 → ℝ)) : plTrace c.reverse = plTrace c := by
  ext x
  rw [mem_plTrace_iff_exists_plSegs, mem_plTrace_iff_exists_plSegs, plSegs_reverse]
  simp only [List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, huv, rfl⟩, hx⟩
    exact ⟨(u, v), huv, segment_symm ℝ u v ▸ hx⟩
  · rintro ⟨⟨u, v⟩, huv, hx⟩
    exact ⟨(v, u), ⟨(u, v), huv, rfl⟩, segment_symm ℝ u v ▸ hx⟩

/-- Every polygonal chain trace is compact in `ℝ²`. -/
theorem isCompact_plTrace (c : List (Fin 2 → ℝ)) : IsCompact (plTrace c) := by
  have hseg : ∀ a b : Fin 2 → ℝ, IsCompact (segment ℝ a b) := fun a b ↦ by
    have heq : segment ℝ a b = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
      ext z; constructor
      · rintro ⟨s, t, hs, ht, hst, rfl⟩
        refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
        have hs' : s = 1 - t := by linarith
        dsimp only
        rw [hs']
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  induction c with
  | nil => exact isCompact_empty
  | cons a t ih =>
    cases t with
    | nil => exact isCompact_empty
    | cons b t' => exact (hseg a b).union ih

/-- A polygonal chain of length at least `2` has a nonempty trace. -/
theorem nonempty_plTrace_of_two_le {c : List (Fin 2 → ℝ)} (hc : 2 ≤ c.length) :
    (plTrace c).Nonempty := by
  match c, hc with
  | a :: b :: _, _ => exact ⟨a, Or.inl (left_mem_segment ℝ a b)⟩

/-- Joining two polygonal chains at a shared endpoint unions their traces. -/
theorem plTrace_append_tail {c₁ c₂ : List (Fin 2 → ℝ)} {b : Fin 2 → ℝ}
    (h1 : c₁.getLast? = some b) (h2 : c₂.head? = some b) :
    plTrace (c₁ ++ c₂.tail) = plTrace c₁ ∪ plTrace c₂ := by
  have hc₁ : ∃ p, c₁ = p ++ [b] := by
    cases c₁ using List.reverseRecOn with
    | nil => simp at h1
    | append_singleton p x =>
      simp only [List.getLast?_concat, Option.some.injEq] at h1
      exact ⟨p, h1 ▸ rfl⟩
  have hc₂ : ∃ t, c₂ = b :: t := by
    cases c₂ with
    | nil => simp at h2
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at h2
      exact ⟨t, h2 ▸ rfl⟩
  rcases hc₁ with ⟨p, rfl⟩; rcases hc₂ with ⟨t, rfl⟩
  ext x
  rw [Set.mem_union, mem_plTrace_iff_exists_plSegs, mem_plTrace_iff_exists_plSegs,
    mem_plTrace_iff_exists_plSegs]
  have hcat : (p ++ [b]) ++ (b :: t).tail = p ++ b :: t := by simp
  rw [hcat, plSegs_append_cons]
  constructor
  · rintro ⟨s, hs, hxs⟩
    rcases List.mem_append.mp hs with hs1 | hs2
    · exact Or.inl ⟨s, hs1, hxs⟩
    · exact Or.inr ⟨s, hs2, hxs⟩
  · rintro (⟨s, hs, hxs⟩ | ⟨s, hs, hxs⟩)
    · exact ⟨s, List.mem_append_left _ hs, hxs⟩
    · exact ⟨s, List.mem_append_right _ hs, hxs⟩

/-- Every segment of `List.ofFn f` connects consecutive indices `i` and `i + 1`. -/
theorem plSegs_ofFn_mem {L : ℕ} (f : Fin L → Fin 2 → ℝ) {s : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hs : s ∈ plSegs (List.ofFn f)) :
    ∃ (i : ℕ) (hi : i + 1 < L), s = (f ⟨i, by omega⟩, f ⟨i + 1, hi⟩) := by
  induction L with
  | zero => simp at hs
  | succ m ih =>
    cases m with
    | zero => simp at hs
    | succ k =>
      rw [List.ofFn_succ, List.ofFn_succ] at hs
      simp only [plSegs, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact ⟨0, by omega, rfl⟩
      · have hsucc : f (Fin.succ 0) :: List.ofFn (fun i : Fin k ↦ f i.succ.succ) =
            List.ofFn (fun j : Fin (k + 1) ↦ f j.succ) :=
          (List.ofFn_succ (f := fun j : Fin (k + 1) ↦ f j.succ)).symm
        rw [hsucc] at hs'
        obtain ⟨i, hi, rfl⟩ := ih (fun j ↦ f j.succ) hs'
        exact ⟨i + 1, by omega, rfl⟩

/-- Consecutive indices `i` and `i + 1` form a segment in `plSegs (List.ofFn f)`. -/
theorem mem_plSegs_ofFn {L : ℕ} (f : Fin L → Fin 2 → ℝ) {i : ℕ} (hi : i + 1 < L) :
    (f ⟨i, by omega⟩, f ⟨i + 1, hi⟩) ∈ plSegs (List.ofFn f) := by
  induction L generalizing i with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [plSegs, List.mem_cons]
      cases i with
      | zero => exact Or.inl rfl
      | succ j =>
        right
        have hsucc : f (Fin.succ 0) :: List.ofFn (fun r : Fin k ↦ f r.succ.succ) =
            List.ofFn (fun r : Fin (k + 1) ↦ f r.succ) :=
          (List.ofFn_succ (f := fun r : Fin (k + 1) ↦ f r.succ)).symm
        rw [hsucc]
        exact ih (fun r ↦ f r.succ) (by omega)

/-- General position predicate for an indexed family of points in `ℝ²`: injectivity and no three
collinear points. -/
@[expose] def IsGeneralPosition {ι : Type*} (pts : ι → Fin 2 → ℝ) : Prop :=
  Function.Injective pts ∧
    ∀ i j k : ι, i ≠ j → j ≠ k → i ≠ k → orient2D (pts i) (pts j) (pts k) ≠ 0

/-- General position predicate for a finite set of points in `ℝ²`: no three distinct points are
collinear. -/
@[expose] def IsGPSet (S : Finset (Fin 2 → ℝ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → orient2D a b c ≠ 0

private lemma finite_quadratic_roots {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hScard
  have ht1 : a * t₁ ^ 2 + b * t₁ + c = 0 := hSsub (by simp)
  have ht2 : a * t₂ ^ 2 + b * t₂ + c = 0 := hSsub (by simp)
  have ht3 : a * t₃ ^ 2 + b * t₃ + c = 0 := hSsub (by simp)
  have hd12 : a * (t₁ + t₂) + b = 0 := by
    have : (t₁ - t₂) * (a * (t₁ + t₂) + b) = 0 := by linear_combination ht1 - ht2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have hd13 : a * (t₁ + t₃) + b = 0 := by
    have : (t₁ - t₃) * (a * (t₁ + t₃) + b) = 0 := by linear_combination ht1 - ht3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have ha0 : a = 0 := by
    have : a * (t₂ - t₃) = 0 := by linear_combination hd12 - hd13
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h23)
  have hb0 : b = 0 := by linear_combination hd12 - (t₁ + t₂) * ha0
  exact hab.elim (· ha0) (· hb0)

/-- Arbitrarily close to any point `p₀ ∈ ℝ²`, there exists a point avoiding any finite set of
points and any finite set of lines spanned by distinct pairs. -/
theorem exists_near_avoiding_lines (p₀ : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (pts : Finset (Fin 2 → ℝ)) (lines : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (hlines : ∀ l ∈ lines, l.1 ≠ l.2) :
    ∃ z : Fin 2 → ℝ, dist z p₀ < ε ∧
      (∀ p ∈ pts, z ≠ p) ∧ (∀ l ∈ lines, orient2D l.1 l.2 z ≠ 0) := by
  let curve : ℝ → Fin 2 → ℝ := fun t i ↦ match i with
    | 0 => p₀ 0 + t
    | 1 => p₀ 1 + t ^ 2
  let badPts : Set ℝ := ⋃ p ∈ pts, {t : ℝ | curve t = p}
  let badLines : Set ℝ := ⋃ l ∈ lines, {t : ℝ | orient2D l.1 l.2 (curve t) = 0}
  have hbadPts_fin : badPts.Finite :=
    pts.finite_toSet.biUnion fun p _ ↦ by
      refine (Set.finite_singleton (p 0 - p₀ 0)).subset fun t ht ↦ ?_
      have h0 : p₀ 0 + t = p 0 := congrFun ht 0
      exact Set.mem_singleton_iff.mpr (by linarith)
  have hbadLines_fin : badLines.Finite :=
    lines.finite_toSet.biUnion fun l hl ↦ by
      have hne := hlines l hl
      have hcoeff : l.2 0 - l.1 0 ≠ 0 ∨ -(l.2 1 - l.1 1) ≠ 0 := by
        by_contra h; push Not at h
        apply hne; ext i; fin_cases i
        · exact (sub_eq_zero.mp h.1).symm
        · exact (sub_eq_zero.mp (neg_eq_zero.mp h.2)).symm
      have heq : {t : ℝ | orient2D l.1 l.2 (curve t) = 0} =
          {t : ℝ | (l.2 0 - l.1 0) * t ^ 2 + (-(l.2 1 - l.1 1)) * t +
            orient2D l.1 l.2 p₀ = 0} := by
        ext t; simp only [Set.mem_ofPred_eq, orient2D, curve]; constructor <;> intro h <;> linarith
      rw [heq]
      exact finite_quadratic_roots hcoeff
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hinf : (Set.Ioo (0 : ℝ) r).Infinite := Set.Ioo_infinite hr
  obtain ⟨t, ht_mem, ht_good⟩ := (hinf.sdiff (hbadPts_fin.union hbadLines_fin)).nonempty
  refine ⟨curve t, ?_, fun p hp heq ↦ ht_good (Or.inl (Set.mem_biUnion hp heq)),
    fun l hl h0 ↦ ht_good (Or.inr (Set.mem_biUnion hl h0))⟩
  rw [dist_pi_lt_iff hε]
  intro i
  have ht0 : 0 < t := ht_mem.1
  have htr : t < r := ht_mem.2
  have htε : t < ε / 2 := lt_of_lt_of_le htr (min_le_left _ _)
  have ht1 : t < 1 / 2 := lt_of_lt_of_le htr (min_le_right _ _)
  fin_cases i
  · change |p₀ 0 + t - p₀ 0| < ε
    rw [add_sub_cancel_left, abs_of_pos ht0]; linarith
  · change |p₀ 1 + t ^ 2 - p₀ 1| < ε
    rw [add_sub_cancel_left, abs_of_pos (sq_pos_of_pos ht0)]
    nlinarith

/-- Every finite point configuration in `ℝ²` can be perturbed by less than `ε > 0` into general
position. -/
theorem exists_generalPosition_perturb {N : ℕ} (pts : Fin N → Fin 2 → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ pts' : Fin N → Fin 2 → ℝ,
      (∀ i, dist (pts' i) (pts i) < ε) ∧ IsGeneralPosition pts' := by
  classical
  induction N with
  | zero => exact ⟨pts, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q, hq_dist, hq_inj, hq_gen⟩ := ih (pts ∘ Fin.castSucc)
    let prevPts : Finset (Fin 2 → ℝ) := Finset.univ.image q
    let prevLines : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2).image
        fun p ↦ (q p.1, q p.2)
    have hlines : ∀ l ∈ prevLines, l.1 ≠ l.2 := by
      intro l hl
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hl
      exact hq_inj.ne (Finset.mem_filter.mp hij).2
    obtain ⟨z, hz_dist, hz_pts, hz_lines⟩ :=
      exists_near_avoiding_lines (pts (Fin.last n)) hε prevPts prevLines hlines
    let pts' : Fin (n + 1) → Fin 2 → ℝ := Fin.snoc q z
    refine ⟨pts', ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [pts'] using hz_dist
      · intro j; simpa [pts'] using hq_dist j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j
        refine Fin.lastCases (fun _ ↦ rfl) (fun b heq ↦ ?_) j
        simp only [pts', Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact (hz_pts (q b) (Finset.mem_image_of_mem q (Finset.mem_univ b)) heq).elim
      · intro a j
        refine Fin.lastCases (fun heq ↦ ?_) (fun b heq ↦ ?_) j
        · simp only [pts', Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact (hz_pts (q a) (Finset.mem_image_of_mem q (Finset.mem_univ a)) heq.symm).elim
        · simp only [pts', Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (hq_inj heq)
    · have hpair : ∀ (a b : Fin n), a ≠ b → orient2D (q a) (q b) z ≠ 0 := fun a b hab ↦
        hz_lines (q a, q b) (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)
      intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j
        refine Fin.lastCases (fun _ hij _ _ ↦ (hij rfl).elim) (fun b k ↦ ?_) j
        refine Fin.lastCases (fun _ _ hik ↦ (hik rfl).elim) (fun c _ hjk _ ↦ ?_) k
        simp only [pts', Fin.snoc_last, Fin.snoc_castSucc]
        rw [← orient2D_cyclic]; exact hpair b c (fun h ↦ hjk (congrArg Fin.castSucc h))
      · intro a j
        refine Fin.lastCases ?_ ?_ j
        · intro k
          refine Fin.lastCases (fun _ hjk _ ↦ (hjk rfl).elim) (fun c _ _ hik ↦ ?_) k
          simp only [pts', Fin.snoc_last, Fin.snoc_castSucc]
          rw [orient2D_cyclic]
          exact hpair c a (fun h ↦ hik (congrArg Fin.castSucc h.symm))
        · intro b k
          refine Fin.lastCases (fun hij _ _ ↦ ?_) (fun c hij hjk hik ↦ ?_) k
          · simp only [pts', Fin.snoc_last, Fin.snoc_castSucc]
            exact hpair a b (fun h ↦ hij (congrArg Fin.castSucc h))
          · simp only [pts', Fin.snoc_castSucc]
            exact hq_gen a b c (fun h ↦ hij (congrArg Fin.castSucc h))
              (fun h ↦ hjk (congrArg Fin.castSucc h)) (fun h ↦ hik (congrArg Fin.castSucc h))

/-- Given two general-position configurations `p₁, p₂ : Fin n → ℝ²`, there exists a third
configuration `pm` simultaneously in general position with both `p₁` and `p₂`. -/
theorem exists_common_generalPosition {n : ℕ} (p₁ p₂ : Fin n → Fin 2 → ℝ)
    (hp₁ : IsGeneralPosition p₁) (hp₂ : IsGeneralPosition p₂) :
    ∃ pm : Fin n → Fin 2 → ℝ,
      IsGeneralPosition (Sum.elim p₁ pm) ∧ IsGeneralPosition (Sum.elim p₂ pm) := by
  classical
  have haux : ∀ k : ℕ, k ≤ n →
      ∃ pm : Fin k → Fin 2 → ℝ,
        IsGeneralPosition (Sum.elim p₁ pm) ∧ IsGeneralPosition (Sum.elim p₂ pm) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Fin.elim0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro a b hab; cases a with
        | inl a => cases b with
          | inl b => exact congrArg Sum.inl (hp₁.1 hab)
          | inr b => exact Fin.elim0 b
        | inr a => exact Fin.elim0 a
      · intro a b c hab hbc hac
        cases a with | inr a => exact Fin.elim0 a | inl a =>
        cases b with | inr b => exact Fin.elim0 b | inl b =>
        cases c with | inr c => exact Fin.elim0 c | inl c =>
        exact hp₁.2 a b c (fun h ↦ hab (congrArg Sum.inl h))
          (fun h ↦ hbc (congrArg Sum.inl h)) (fun h ↦ hac (congrArg Sum.inl h))
      · intro a b hab; cases a with
        | inl a => cases b with
          | inl b => exact congrArg Sum.inl (hp₂.1 hab)
          | inr b => exact Fin.elim0 b
        | inr a => exact Fin.elim0 a
      · intro a b c hab hbc hac
        cases a with | inr a => exact Fin.elim0 a | inl a =>
        cases b with | inr b => exact Fin.elim0 b | inl b =>
        cases c with | inr c => exact Fin.elim0 c | inl c =>
        exact hp₂.2 a b c (fun h ↦ hab (congrArg Sum.inl h))
          (fun h ↦ hbc (congrArg Sum.inl h)) (fun h ↦ hac (congrArg Sum.inl h))
    | succ m ih =>
      obtain ⟨q, hq1, hq2⟩ := ih (Nat.le_of_succ_le hk)
      let allPts : Finset (Fin 2 → ℝ) :=
        (Finset.univ.image p₁) ∪ (Finset.univ.image p₂) ∪ (Finset.univ.image q)
      let allLines : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
        (allPts ×ˢ allPts).filter fun l ↦ l.1 ≠ l.2
      obtain ⟨z, -, hz_pts, hz_lines⟩ := exists_near_avoiding_lines 0 zero_lt_one allPts allLines
        (fun l hl ↦ (Finset.mem_filter.mp hl).2)
      let pm : Fin (m + 1) → Fin 2 → ℝ := Fin.snoc q z
      have hstep : ∀ (p : Fin n → Fin 2 → ℝ), IsGeneralPosition (Sum.elim p q) →
          (∀ i, p i ∈ allPts) → IsGeneralPosition (Sum.elim p pm) := by
        intro p hp hp_mem
        have hz_not_p : ∀ i, z ≠ p i := fun i ↦ hz_pts (p i) (hp_mem i)
        have hz_not_q : ∀ j, z ≠ q j := fun j ↦
          hz_pts (q j) (Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ j)))
        have hline_z : ∀ x y : Fin n ⊕ Fin m, x ≠ y →
            orient2D (Sum.elim p q x) (Sum.elim p q y) z ≠ 0 := fun x y hxy ↦ by
          have hx : Sum.elim p q x ∈ allPts := by
            cases x with
            | inl i => exact hp_mem i
            | inr j =>
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ j))
          have hy : Sum.elim p q y ∈ allPts := by
            cases y with
            | inl i => exact hp_mem i
            | inr j =>
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ j))
          exact hz_lines (Sum.elim p q x, Sum.elim p q y)
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hp.1.ne hxy⟩)
        let toOpt : Fin n ⊕ Fin (m + 1) → Option (Fin n ⊕ Fin m)
          | Sum.inl i => some (Sum.inl i)
          | Sum.inr j => Fin.lastCases none (fun j' ↦ some (Sum.inr j')) j
        have hval : ∀ u, Sum.elim p pm u = match toOpt u with
          | none => z | some x => Sum.elim p q x := fun u ↦ by
          cases u with
          | inl i => rfl
          | inr j => refine Fin.lastCases ?_ ?_ j <;> simp [toOpt, pm]
        have hopt_inj : Function.Injective toOpt := by
          intro u v huv
          cases u with
          | inl i =>
            cases v with
            | inl j => simpa [toOpt] using huv
            | inr j =>
              revert huv
              refine Fin.lastCases ?_ ?_ j <;> simp [toOpt]
          | inr i =>
            cases v with
            | inl j =>
              revert huv
              refine Fin.lastCases ?_ ?_ i <;> simp [toOpt]
            | inr j =>
              revert huv
              refine Fin.lastCases ?_ ?_ i
              · refine Fin.lastCases (fun _ ↦ rfl) (fun j' h ↦ by simp [toOpt] at h) j
              · intro i'
                refine Fin.lastCases (fun h ↦ by simp [toOpt] at h)
                  (fun j' h ↦ by
                    simp only [toOpt, Fin.lastCases_castSucc, Option.some.injEq,
                      Sum.inr.injEq] at h
                    rw [h]) j
        refine ⟨?_, ?_⟩
        · intro a b hab
          apply hopt_inj
          rw [hval a, hval b] at hab
          cases ha : toOpt a with
          | none =>
            cases hb : toOpt b with
            | none => rfl
            | some xb =>
              rw [ha, hb] at hab
              cases xb with
              | inl i => exact (hz_not_p i hab).elim
              | inr j => exact (hz_not_q j hab).elim
          | some xa =>
            cases hb : toOpt b with
            | none =>
              rw [ha, hb] at hab
              cases xa with
              | inl i => exact (hz_not_p i hab.symm).elim
              | inr j => exact (hz_not_q j hab.symm).elim
            | some xb =>
              rw [ha, hb] at hab
              exact congrArg some (hp.1 hab)
        · intro a b c hab hbc hac
          rw [hval a, hval b, hval c]
          have hab' : toOpt a ≠ toOpt b := hopt_inj.ne hab
          have hbc' : toOpt b ≠ toOpt c := hopt_inj.ne hbc
          have hac' : toOpt a ≠ toOpt c := hopt_inj.ne hac
          cases ha : toOpt a with
          | none =>
            cases hb : toOpt b with
            | none => exact (hab' (ha.trans hb.symm)).elim
            | some xb =>
              cases hc : toOpt c with
              | none => exact (hac' (ha.trans hc.symm)).elim
              | some xc =>
                rw [← orient2D_cyclic]
                exact hline_z xb xc (fun h ↦ hbc' (by rw [hb, hc, h]))
          | some xa =>
            cases hb : toOpt b with
            | none =>
              cases hc : toOpt c with
              | none => exact (hbc' (hb.trans hc.symm)).elim
              | some xc =>
                rw [orient2D_cyclic]
                exact hline_z xc xa (fun h ↦ hac' (by rw [ha, hc, h]))
            | some xb =>
              cases hc : toOpt c with
              | none => exact hline_z xa xb (fun h ↦ hab' (by rw [ha, hb, h]))
              | some xc =>
                exact hp.2 xa xb xc (fun h ↦ hab' (by rw [ha, hb, h]))
                  (fun h ↦ hbc' (by rw [hb, hc, h])) (fun h ↦ hac' (by rw [ha, hc, h]))
      refine ⟨pm, hstep p₁ hq1 (fun i ↦ Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem p₁ (Finset.mem_univ i)))),
        hstep p₂ hq2 (fun i ↦ Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem p₂ (Finset.mem_univ i))))⟩
  exact haux n le_rfl

/-- Two disjoint nonempty compact sets in `ℝ²` have positive mutual separation distance. -/
theorem exists_pos_dist_of_disjoint_isCompact {A B : Set (Fin 2 → ℝ)}
    (hAc : IsCompact A) (hBc : IsCompact B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hdisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y := by
  have hcomp : IsCompact (A ×ˢ B) := hAc.prod hBc
  have hcont : ContinuousOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ dist p.1 p.2) (A ×ˢ B) :=
    continuous_dist.continuousOn
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hcomp.exists_isMinOn (hAn.prod hBn) hcont
  have hne : x₀ ≠ y₀ := fun h ↦ Set.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  exact ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy ↦ hmin (a := (x, y)) ⟨hx, hy⟩⟩

/-- Perturbing the endpoints of two `δ`-separated segments by less than `δ / 2` cannot create a
proper crossing. -/
theorem not_segCrosses_of_perturb {a b p q a' b' p' q' : Fin 2 → ℝ} {δ : ℝ}
    (hsep : ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ p q, δ ≤ dist x y)
    (ha : dist a' a < δ / 2) (hb : dist b' b < δ / 2)
    (hp : dist p' p < δ / 2) (hq : dist q' q < δ / 2) :
    ¬ SegCrosses a' b' p' q' := by
  intro hcr
  have hδ2 : 0 < δ / 2 := lt_of_le_of_lt dist_nonneg ha
  obtain ⟨z, ⟨s₁, s₂, hs₁, hs₂, hs12, hzs⟩, ⟨t₁, t₂, ht₁, ht₂, ht12, hzt⟩⟩ :=
    segCrosses_imp_inter_segment_nonempty hcr
  have hconv : ∀ {u v u' v' : Fin 2 → ℝ} {c₁ c₂ : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ = 1 →
      dist u' u < δ / 2 → dist v' v < δ / 2 →
      dist (c₁ • u' + c₂ • v') (c₁ • u + c₂ • v) < δ / 2 := by
    intro u v u' v' c₁ c₂ hc₁ hc₂ hc12 hu hv
    rw [dist_pi_lt_iff hδ2] at hu hv ⊢
    intro i
    have hui : |u' i - u i| < δ / 2 := hu i
    have hvi : |v' i - v i| < δ / 2 := hv i
    change |(c₁ * u' i + c₂ * v' i) - (c₁ * u i + c₂ * v i)| < δ / 2
    have hrew : (c₁ * u' i + c₂ * v' i) - (c₁ * u i + c₂ * v i) =
        c₁ * (u' i - u i) + c₂ * (v' i - v i) := by ring
    rw [hrew]
    calc |c₁ * (u' i - u i) + c₂ * (v' i - v i)|
        ≤ |c₁ * (u' i - u i)| + |c₂ * (v' i - v i)| := abs_add_le _ _
      _ = c₁ * |u' i - u i| + c₂ * |v' i - v i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
      _ < c₁ * (δ / 2) + c₂ * (δ / 2) := by
            by_cases hc10 : c₁ = 0
            · subst hc10; have : c₂ = 1 := by linarith
              subst this; simpa using hvi
            · have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc10)
              have h1 : c₁ * |u' i - u i| < c₁ * (δ / 2) := mul_lt_mul_of_pos_left hui hc1p
              have h2 : c₂ * |v' i - v i| ≤ c₂ * (δ / 2) := mul_le_mul_of_nonneg_left hvi.le hc₂
              linarith
      _ = δ / 2 := by rw [← add_mul, hc12, one_mul]
  let x := s₁ • a + s₂ • b
  let y := t₁ • p + t₂ • q
  have hx : x ∈ segment ℝ a b := ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩
  have hy : y ∈ segment ℝ p q := ⟨t₁, t₂, ht₁, ht₂, ht12, rfl⟩
  have hxz : dist z x < δ / 2 := hzs ▸ hconv hs₁ hs₂ hs12 ha hb
  have hyz : dist z y < δ / 2 := hzt ▸ hconv ht₁ ht₂ ht12 hp hq
  have hxy : δ ≤ dist x y := hsep x hx y hy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri
  linarith

/-- Mod-2 crossing parity of a single segment `s` against a list of segments `ts`. -/
@[expose] noncomputable def listSegCrossParity (s : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ZMod 2
  | [] => 0
  | t :: ts => zmod2Ind (SegCrosses s.1 s.2 t.1 t.2) + listSegCrossParity s ts

/-- Mod-2 crossing parity between two polygonal chains `c₁` and `c₂`. -/
@[expose] noncomputable def chainCrossParity (c₁ c₂ : List (Fin 2 → ℝ)) : ZMod 2 :=
  ((plSegs c₁).map fun s ↦ listSegCrossParity s (plSegs c₂)).sum

/-- `listSegCrossParity` on the empty list is zero. -/
@[simp] theorem listSegCrossParity_nil (s : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    listSegCrossParity s [] = 0 := rfl

/-- `listSegCrossParity` step equation on a cons list. -/
@[simp] theorem listSegCrossParity_cons (s t : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (ts : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :
    listSegCrossParity s (t :: ts) =
      zmod2Ind (SegCrosses s.1 s.2 t.1 t.2) + listSegCrossParity s ts := rfl

/-- Definitional expansion of `chainCrossParity`. -/
theorem chainCrossParity_eq (c₁ c₂ : List (Fin 2 → ℝ)) :
    chainCrossParity c₁ c₂ = ((plSegs c₁).map fun s ↦ listSegCrossParity s (plSegs c₂)).sum := rfl

/-- Swapping endpoints of the first segment preserves `listSegCrossParity`. -/
theorem listSegCrossParity_swap (a b : Fin 2 → ℝ) (ts : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :
    listSegCrossParity (b, a) ts = listSegCrossParity (a, b) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [listSegCrossParity, zmod2Ind_congr segCrosses_swap_left, ih]

/-- Symmetry of `chainCrossParity`. -/
theorem chainCrossParity_comm (c₁ c₂ : List (Fin 2 → ℝ)) :
    chainCrossParity c₁ c₂ = chainCrossParity c₂ c₁ := by
  have hgen : ∀ l₁ l₂ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
      (l₁.map fun s ↦ listSegCrossParity s l₂).sum =
        (l₂.map fun t ↦ listSegCrossParity t l₁).sum := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂; induction l₂ with
      | nil => rfl
      | cons t l₂ ih =>
        simp only [List.map_nil, List.sum_nil] at ih ⊢
        simp only [List.map_cons, List.sum_cons, listSegCrossParity, zero_add]
        exact ih
    | cons s l₁ ih =>
      intro l₂
      have hstep : (l₂.map fun t ↦ listSegCrossParity t (s :: l₁)).sum =
          listSegCrossParity s l₂ + (l₂.map fun t ↦ listSegCrossParity t l₁).sum := by
        induction l₂ with
        | nil => simp [listSegCrossParity]
        | cons t l₂ ih2 =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih2]
          simp only [listSegCrossParity, zmod2Ind_congr segCrosses_comm]
          ring
      simp only [List.map_cons, List.sum_cons, ih l₂, hstep]
  exact hgen (plSegs c₁) (plSegs c₂)

/-- Reversing the first chain preserves `chainCrossParity`. -/
theorem chainCrossParity_reverse_left (c₁ c₂ : List (Fin 2 → ℝ)) :
    chainCrossParity c₁.reverse c₂ = chainCrossParity c₁ c₂ := by
  unfold chainCrossParity
  rw [plSegs_reverse, List.map_map, List.map_reverse, List.sum_reverse]
  congr 1; apply List.map_congr_left
  intro s _; exact listSegCrossParity_swap s.1 s.2 (plSegs c₂)

/-- Reversing the second chain preserves `chainCrossParity`. -/
theorem chainCrossParity_reverse_right (c₁ c₂ : List (Fin 2 → ℝ)) :
    chainCrossParity c₁ c₂.reverse = chainCrossParity c₁ c₂ := by
  rw [chainCrossParity_comm, chainCrossParity_reverse_left, chainCrossParity_comm]

private lemma isGPSet_five {S : Finset (Fin 2 → ℝ)} (hS : IsGPSet S)
    {a b c x y : Fin 2 → ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hxy : x ≠ y)
    (hxd : x ≠ a ∧ x ≠ b ∧ x ≠ c) (hyd : y ≠ a ∧ y ≠ b ∧ y ≠ c) :
    ∀ (i j k : Fin 5), i ≠ j → j ≠ k → i ≠ k →
      orient2D (![a, b, c, x, y] i) (![a, b, c, x, y] j) (![a, b, c, x, y] k) ≠ 0 := by
  have hmem : ∀ u : Fin 5, ![a, b, c, x, y] u ∈ S := fun u ↦ by
    fin_cases u <;> assumption
  have hne5 : ∀ u v : Fin 5, u ≠ v → ![a, b, c, x, y] u ≠ ![a, b, c, x, y] v := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;>
      first | exact (huv rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm |
        exact hac | exact hac.symm | exact hxy | exact hxy.symm | exact hxd.1 | exact hxd.1.symm |
        exact hxd.2.1 | exact hxd.2.1.symm | exact hxd.2.2 | exact hxd.2.2.symm | exact hyd.1 |
        exact hyd.1.symm | exact hyd.2.1 | exact hyd.2.1.symm | exact hyd.2.2 | exact hyd.2.2.symm
  intro i j k hij hjk hik
  exact hS _ (hmem i) _ (hmem j) _ (hmem k) (hne5 i j hij) (hne5 j k hjk) (hne5 i k hik)

/-- Telescoping mod-2 triangle crossing parity for a polygonal chain `d` in general position. -/
theorem triangle_chain_parity {S : Finset (Fin 2 → ℝ)} (hS : IsGPSet S)
    {a b c p₀ q₀ : Fin 2 → ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {d : List (Fin 2 → ℝ)} (hd_len : 2 ≤ d.length) (hd_nd : d.Nodup)
    (hd_sub : ∀ x ∈ d, x ∈ S) (hd_disj : ∀ x ∈ d, x ≠ a ∧ x ≠ b ∧ x ≠ c)
    (hd_head : d.head? = some p₀) (hd_last : d.getLast? = some q₀) :
    listSegCrossParity (a, b) (plSegs d) + listSegCrossParity (b, c) (plSegs d) +
      listSegCrossParity (c, a) (plSegs d) =
    zmod2Ind (InOpenTriangle a b c p₀) + zmod2Ind (InOpenTriangle a b c q₀) := by
  induction d generalizing p₀ with
  | nil => simp at hd_len
  | cons x t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hd_head; subst hd_head
    match t with
    | [] => simp at hd_len
    | [y] =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd_last
      subst hd_last
      simp only [plSegs, listSegCrossParity, add_zero]
      have hxy : x ≠ y := by simp only [List.nodup_cons, List.mem_singleton] at hd_nd; exact hd_nd.1
      exact triangle_segCrosses_parity (isGPSet_five hS ha hb hc (hd_sub x (by simp))
        (hd_sub y (by simp)) hab hbc hac hxy (hd_disj x (by simp)) (hd_disj y (by simp)))
    | y :: z :: rest =>
      simp only [plSegs, listSegCrossParity]
      have hnd_tail : (y :: z :: rest).Nodup := (List.nodup_cons.mp hd_nd).2
      have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hd_nd).1 (h ▸ by simp)
      have hstep : zmod2Ind (SegCrosses a b x y) + zmod2Ind (SegCrosses b c x y) +
          zmod2Ind (SegCrosses c a x y) =
          zmod2Ind (InOpenTriangle a b c x) + zmod2Ind (InOpenTriangle a b c y) :=
        triangle_segCrosses_parity (isGPSet_five hS ha hb hc (hd_sub x (by simp))
          (hd_sub y (by simp)) hab hbc hac hxy (hd_disj x (by simp)) (hd_disj y (by simp)))
      have htail := ih (p₀ := y) (by simp) hnd_tail
        (fun u hu ↦ hd_sub u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ hd_disj u (List.mem_cons_of_mem _ hu)) rfl (by simpa using hd_last)
      calc (zmod2Ind (SegCrosses a b x y) + listSegCrossParity (a, b) (plSegs (y :: z :: rest))) +
            (zmod2Ind (SegCrosses b c x y) + listSegCrossParity (b, c) (plSegs (y :: z :: rest))) +
            (zmod2Ind (SegCrosses c a x y) + listSegCrossParity (c, a) (plSegs (y :: z :: rest)))
          = (zmod2Ind (SegCrosses a b x y) + zmod2Ind (SegCrosses b c x y) +
              zmod2Ind (SegCrosses c a x y)) +
            (listSegCrossParity (a, b) (plSegs (y :: z :: rest)) +
              listSegCrossParity (b, c) (plSegs (y :: z :: rest)) +
              listSegCrossParity (c, a) (plSegs (y :: z :: rest))) := by ring
        _ = (zmod2Ind (InOpenTriangle a b c x) + zmod2Ind (InOpenTriangle a b c y)) +
            (zmod2Ind (InOpenTriangle a b c y) + zmod2Ind (InOpenTriangle a b c q₀)) := by
              rw [hstep, htail]
        _ = zmod2Ind (InOpenTriangle a b c x) +
            (zmod2Ind (InOpenTriangle a b c y) + zmod2Ind (InOpenTriangle a b c y)) +
            zmod2Ind (InOpenTriangle a b c q₀) := by ring
        _ = zmod2Ind (InOpenTriangle a b c x) + zmod2Ind (InOpenTriangle a b c q₀) := by
              rw [zmod2_add_self, add_zero]

/-- Moment-curve parabola point $t \mapsto (t, t^2)$ in $\mathbb{R}^2$. -/
def parabolaPt (t : ℝ) : Fin 2 → ℝ := ![t, t ^ 2]

/-- Vandermonde orientation identity along the parabola $t \mapsto (t, t^2)$. -/
theorem orient2D_parabola (a b c : ℝ) :
    orient2D (parabolaPt a) (parabolaPt b) (parabolaPt c) = (b - a) * (c - a) * (c - b) := by
  unfold orient2D parabolaPt; simp; ring

/-- Two chords on the parabola cross properly iff their parameter intervals interleave. -/
theorem segCrosses_parabola {a b p q : ℝ} (hab : a < b) (hpq : p < q) :
    SegCrosses (parabolaPt a) (parabolaPt b) (parabolaPt p) (parabolaPt q) ↔
      (a < p ∧ p < b ∧ b < q) ∨ (p < a ∧ a < q ∧ q < b) := by
  unfold SegCrosses
  rw [orient2D_parabola, orient2D_parabola, orient2D_parabola, orient2D_parabola]
  have h1 : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  have h2 : 0 < (q - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hpq)
  have hrew1 : ((b - a) * (p - a) * (p - b)) * ((b - a) * (q - a) * (q - b)) =
      (b - a) ^ 2 * (((p - a) * (p - b)) * ((q - a) * (q - b))) := by ring
  have hrew2 : ((q - p) * (a - p) * (a - q)) * ((q - p) * (b - p) * (b - q)) =
      (q - p) ^ 2 * (((a - p) * (a - q)) * ((b - p) * (b - q))) := by ring
  rw [hrew1, hrew2]
  have hcancel : ∀ {c x : ℝ}, 0 < c → (c * x < 0 ↔ x < 0) := fun hc ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  rw [hcancel h1, hcancel h2]
  constructor
  · rintro ⟨hA, hB⟩
    rcases lt_trichotomy p a with hpa | rfl | hap
    · have hp_pos : 0 < (p - a) * (p - b) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hq_neg : (q - a) * (q - b) < 0 := by nlinarith
      rcases mul_neg_iff.mp hq_neg with ⟨hqa, hqb⟩ | ⟨hqa, hqb⟩
      · exact Or.inr ⟨hpa, by linarith, by linarith⟩
      · linarith
    · simp at hA
    · rcases lt_trichotomy p b with hpb | rfl | hbp
      · have hp_neg : (p - a) * (p - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
        have hq_pos : 0 < (q - a) * (q - b) := by nlinarith
        have hqa : 0 < q - a := by linarith
        have hqb : 0 < q - b := by nlinarith
        exact Or.inl ⟨hap, hpb, by linarith⟩
      · simp at hA
      · have hp_pos : 0 < (p - a) * (p - b) := mul_pos (by linarith) (by linarith)
        have hq_pos : 0 < (q - a) * (q - b) := mul_pos (by linarith) (by linarith)
        nlinarith
  · rintro (⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩)
    · exact ⟨mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith)),
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (mul_neg_of_pos_of_neg (by linarith) (by linarith))⟩
    · exact ⟨mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)),
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith))⟩

/-- Any injective natural-number parametrization on the parabola is in general position. -/
theorem isGeneralPosition_parabola_nat {ι : Type*} (f : ι → ℕ) (hf : Function.Injective f) :
    IsGeneralPosition (fun i ↦ parabolaPt (f i : ℝ)) := by
  refine ⟨fun i j hij ↦ hf (Nat.cast_injective (congrFun hij 0)), fun i j k hij hjk hik ↦ ?_⟩
  rw [orient2D_parabola]
  have h1 : (f j : ℝ) - f i ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (hf.ne hij.symm))
  have h2 : (f k : ℝ) - f i ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (hf.ne hik.symm))
  have h3 : (f k : ℝ) - f j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (hf.ne hjk.symm))
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Decidable interleaving predicate for two natural-number pairs on the moment parabola. -/
@[expose] def natInterleave (a b p q : ℕ) : Bool :=
  (min a b < min p q && min p q < max a b && max a b < max p q) ||
  (min p q < min a b && min a b < max p q && max p q < max a b)

/-- Propositional characterization of `natInterleave a b p q = true`. -/
theorem natInterleave_eq_true (a b p q : ℕ) : natInterleave a b p q = true ↔
    ((min a b < min p q ∧ min p q < max a b) ∧ max a b < max p q) ∨
      ((min p q < min a b ∧ min a b < max p q) ∧ max p q < max a b) := by
  simp [natInterleave, Bool.or_eq_true, Bool.and_eq_true]

/-- Symmetry of `natInterleave` in its first pair. -/
theorem natInterleave_comm_left (a b p q : ℕ) :
    natInterleave b a p q = natInterleave a b p q := by
  simp [natInterleave, min_comm, max_comm]

/-- Symmetry of `natInterleave` in its second pair. -/
theorem natInterleave_comm_right (a b p q : ℕ) :
    natInterleave a b q p = natInterleave a b p q := by
  simp [natInterleave, min_comm, max_comm]

/-- Symmetry of `natInterleave` under swapping the two pairs. -/
theorem natInterleave_symm (a b p q : ℕ) :
    natInterleave p q a b = natInterleave a b p q := by
  simp [natInterleave, Bool.or_comm]

/-- Mod-2 crossing indicator for natural-number chords on the parabola equals `natInterleave`. -/
theorem zmod2Ind_segCrosses_parabola_nat {a b p q : ℕ} (hab : a ≠ b) (hpq : p ≠ q) :
    zmod2Ind (SegCrosses (parabolaPt (a : ℝ)) (parabolaPt (b : ℝ))
      (parabolaPt (p : ℝ)) (parabolaPt (q : ℝ))) =
    if natInterleave a b p q then (1 : ZMod 2) else 0 := by
  have hlt1 : ((min a b : ℕ) : ℝ) < ((max a b : ℕ) : ℝ) := by
    have hnat : min a b < max a b := by
      rcases lt_or_gt_of_ne hab with h | h
      · rwa [min_eq_left h.le, max_eq_right h.le]
      · rwa [min_eq_right h.le, max_eq_left h.le]
    exact_mod_cast hnat
  have hlt2 : ((min p q : ℕ) : ℝ) < ((max p q : ℕ) : ℝ) := by
    have hnat : min p q < max p q := by
      rcases lt_or_gt_of_ne hpq with h | h
      · rwa [min_eq_left h.le, max_eq_right h.le]
      · rwa [min_eq_right h.le, max_eq_left h.le]
    exact_mod_cast hnat
  have hsw1 : SegCrosses (parabolaPt (a : ℝ)) (parabolaPt (b : ℝ))
      (parabolaPt (p : ℝ)) (parabolaPt (q : ℝ)) ↔
      SegCrosses (parabolaPt ((min a b : ℕ) : ℝ)) (parabolaPt ((max a b : ℕ) : ℝ))
        (parabolaPt ((min p q : ℕ) : ℝ)) (parabolaPt ((max p q : ℕ) : ℝ)) := by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hpq with h2 | h2
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le, max_eq_right h2.le]
    · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_right h2.le, max_eq_left h2.le]
      exact segCrosses_swap_right.symm
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_left h2.le, max_eq_right h2.le]
      exact segCrosses_swap_left.symm
    · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_right h2.le, max_eq_left h2.le]
      exact segCrosses_swap_left.symm.trans segCrosses_swap_right.symm
  have hiff : SegCrosses (parabolaPt (a : ℝ)) (parabolaPt (b : ℝ))
      (parabolaPt (p : ℝ)) (parabolaPt (q : ℝ)) ↔ natInterleave a b p q = true := by
    rw [hsw1, segCrosses_parabola hlt1 hlt2]
    norm_cast
    simp [natInterleave, Bool.and_eq_true, Bool.or_eq_true, and_assoc]
  rw [zmod2Ind_congr hiff]
  cases h : natInterleave a b p q
  · simp [zmod2Ind_neg]
  · simp [zmod2Ind_pos]

end PolygonalChainsAndPerturbation

end PaperLib.PlanarIncidence
