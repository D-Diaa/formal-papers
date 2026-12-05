module

public import PaperLib.NumberTheory.BracketingCover.Basic

/-!
# Bracketing Covers: Extremal Brackets, Coordinate Scaling, and Unanchored Covers

Geometric foundations for axis-parallel bracketing covers of $[0, 1]^d$: exact characterization
of the volume-maximizing corner $\delta$-bracket containing a point $z \in [0, 1]^d$,
coordinatewise clamping and scaling invariance of `bracketingNumberOn` in $\mathbb{N}_\infty$,
and the quadratic comparison between anchored ($\mathcal{C}_d$) and unanchored ($\mathcal{R}_d$)
box bracketing numbers.

## Main declarations

* `optLowerCorner`, `cornerVolume_optLowerCorner`, `bracketWeight_optLowerCorner`,
  `isDeltaBracket_optLowerCorner`, `boxVolume_optLowerCorner`,
  `boxVolume_optLowerCorner_eq_rpow_sub`, `boxVolume_optLowerCorner_mul_le`,
  `boxVolume_le_bracketWeight`: extremal lower corner $x(z, \delta) = (1 - \delta / V_z)^{1/d} z$,
  weight/volume formulas, and power-product bounds.
* `boxVolume_rpow_inv_add_cornerVolume_rpow_inv_le`,
  `boxVolume_rpow_inv_add_cornerVolume_rpow_inv_eq_iff`, `boxVolume_le_boxVolume_optLowerCorner`,
  `boxVolume_le_optLowerCorner_of_mem_closedBox`, `boxVolume_eq_boxVolume_optLowerCorner_iff`,
  `boxVolume_eq_optLowerCorner_of_mem_closedBox_iff`, `eq_of_isDeltaBracket_zero_of_mem_closedBox`,
  `boxVolume_eq_zero_of_cornerVolume_zero`, `exists_nonunique_optBox_dim_one`,
  `exists_zero_isDeltaBracket_of_cornerVolume_le`: box Brunn--Minkowski inequality, maximality,
  sharp uniqueness ($\delta = 0$ and $0 < \delta \le V_z$), dimension-one non-uniqueness, and
  boundary regime $V_z \le \delta \le 1$.
* `coordScale`, `scaleFactor`, `coordScale_closedBox`, `cornerVolume_coordScale`,
  `bracketWeight_coordScale`, `boxVolume_coordScale`, `prod_min_sub_prod_min_le`,
  `bracketWeight_inf_le`, `exists_isBracketingCoverOn_coordScale`,
  `bracketingNumberOn_coordScale_le`, `bracketingNumberOn_coordScale`: diagonal scaling,
  clamping weight monotonicity, and exact `ENat` scaling invariance.
* `prod_sub_prod_le_prod_sub_prod_add`, `boxVolume_sub_boxVolume_le_bracketWeight_add`,
  `exists_isSetBracketingCover_anchoredBoxes_of_unanchoredBoxes`,
  `exists_isBracketingCover_of_isSetBracketingCover_unanchoredBoxes`,
  `exists_isSetBracketingCover_unanchoredBoxes_of_isBracketingCover`,
  `setBracketingNumber_anchoredBoxes_le_unanchoredBoxes`,
  `setBracketingNumber_unanchoredBoxes_le_bracketingNumber_sq`,
  `setBracketingNumber_unanchoredBoxes_le_sq`,
  `setBracketingNumber_unanchoredBoxes_ne_top_of_pos`: algebraic difference splitting and
  unconditional `ENat` comparison between $\mathcal{C}_d$ and $\mathcal{R}_d$.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace NumberTheory.BracketingCover

private lemma split_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} {P : ι → Prop}
    (h : ∀ j ∈ insert i s, P j) : P i ∧ ∀ j ∈ s, P j :=
  ⟨h i (Finset.mem_insert_self i s), fun j hj ↦ h j (Finset.mem_insert_of_mem hj)⟩

private lemma rpow_inv_pow {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((d : ℝ)⁻¹)) ^ d = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private lemma pow_rpow_inv {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ d) ^ ((d : ℝ)⁻¹) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private lemma cornerVolume_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    cornerVolume (c • x) = c ^ d * cornerVolume x := by
  rw [cornerVolume_def]; simp_rw [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← cornerVolume_def]

private lemma boxVolume_smul_left {d : ℕ} {c : ℝ} {x : Fin d → ℝ} (hx : c • x ≤ x) :
    boxVolume (c • x) x = (1 - c) ^ d * cornerVolume x := by
  rw [boxVolume_of_le hx, ← cornerVolume_smul (1 - c) x, cornerVolume_def]
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### 1. Extremal Volume-Maximizing Brackets -/

section OptBox
/-- The optimal lower corner $x(z, \delta) = (1 - \delta / V_z)^{1/d} z$ of the
volume-maximizing $\delta$-bracket containing $z$. -/
noncomputable def optLowerCorner {d : ℕ} (z : Fin d → ℝ) (δ : ℝ) : Fin d → ℝ :=
  (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹) • z

theorem optLowerCorner_def {d : ℕ} (z : Fin d → ℝ) (δ : ℝ) :
    optLowerCorner z δ = (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹) • z := rfl

@[simp, grind =] theorem optLowerCorner_apply {d : ℕ} (z : Fin d → ℝ) (δ : ℝ) (i : Fin d) :
    optLowerCorner z δ i = (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹) * z i := rfl

theorem optLowerCorner_zero_right {d : ℕ} (z : Fin d → ℝ) : optLowerCorner z 0 = z := by
  ext i; simp

section OptCornerAPI
variable {d : ℕ} {z : Fin d → ℝ} {δ : ℝ}
theorem one_sub_div_cornerVolume_nonneg (hz : 0 ≤ z) (hδ : δ ≤ cornerVolume z) :
    0 ≤ 1 - δ / cornerVolume z := by
  rcases (cornerVolume_nonneg hz).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, sub_zero]; exact zero_le_one
  · rw [sub_nonneg, div_le_one hpos]; exact hδ

theorem one_sub_div_cornerVolume_le_one (hz : 0 ≤ z) (hδ0 : 0 ≤ δ) :
    1 - δ / cornerVolume z ≤ 1 := sub_le_self _ (div_nonneg hδ0 (cornerVolume_nonneg hz))

theorem optLowerCorner_nonneg (hz : 0 ≤ z) (hδ : δ ≤ cornerVolume z) :
    0 ≤ optLowerCorner z δ := fun i ↦
  mul_nonneg (Real.rpow_nonneg (one_sub_div_cornerVolume_nonneg hz hδ) _) (hz i)

theorem optLowerCorner_le_self (hz : 0 ≤ z) (hδ0 : 0 ≤ δ) (hδ : δ ≤ cornerVolume z) :
    optLowerCorner z δ ≤ z := fun i ↦
  mul_le_of_le_one_left (hz i) (Real.rpow_le_one (one_sub_div_cornerVolume_nonneg hz hδ)
    (one_sub_div_cornerVolume_le_one hz hδ0) (by positivity))

theorem optLowerCorner_mem_closedUnitCube (hz : z ∈ closedUnitCube d) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ cornerVolume z) : optLowerCorner z δ ∈ closedUnitCube d :=
  mem_closedUnitCube_iff_le.mpr ⟨optLowerCorner_nonneg (mem_closedUnitCube_iff_le.mp hz).1 hδ,
    (optLowerCorner_le_self (mem_closedUnitCube_iff_le.mp hz).1 hδ0 hδ).trans
      (mem_closedUnitCube_iff_le.mp hz).2⟩

/-- For `d ≥ 1` and `0 ≤ δ ≤ V_z` (`0 ≤ z`), `cornerVolume (optLowerCorner z δ) = V_z - δ`. -/
theorem cornerVolume_optLowerCorner (hd : 1 ≤ d) (hz : 0 ≤ z) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ cornerVolume z) : cornerVolume (optLowerCorner z δ) = cornerVolume z - δ := by
  rcases (cornerVolume_nonneg hz).eq_or_lt with h0 | hpos
  · rw [le_antisymm (hδ.trans_eq h0.symm) hδ0, optLowerCorner_zero_right, sub_zero]
  · rw [optLowerCorner_def, cornerVolume_smul,
      rpow_inv_pow hd (one_sub_div_cornerVolume_nonneg hz hδ), sub_mul, one_mul,
      div_mul_cancel₀ _ hpos.ne']

/-- For `d ≥ 1` and `0 ≤ δ ≤ V_z` (`0 ≤ z`), `bracketWeight (optLowerCorner z δ) z = δ`. -/
theorem bracketWeight_optLowerCorner (hd : 1 ≤ d) (hz : 0 ≤ z) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ cornerVolume z) : bracketWeight (optLowerCorner z δ) z = δ := by
  rw [bracketWeight_def, cornerVolume_optLowerCorner hd hz hδ0 hδ]; ring

/-- For `d ≥ 1`, `z ∈ [0, 1]^d`, and `0 ≤ δ ≤ V_z`, `(optLowerCorner z δ, z)` is a
corner-space `δ`-bracket. -/
theorem isDeltaBracket_optLowerCorner (hd : 1 ≤ d) (hz : z ∈ closedUnitCube d) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ cornerVolume z) : IsDeltaBracket δ (optLowerCorner z δ) z :=
  isDeltaBracket_iff.mpr ⟨optLowerCorner_mem_closedUnitCube hz hδ0 hδ, hz,
    optLowerCorner_le_self (mem_closedUnitCube_iff_le.mp hz).1 hδ0 hδ,
    (bracketWeight_optLowerCorner hd (mem_closedUnitCube_iff_le.mp hz).1 hδ0 hδ).le⟩

/-- Exact volume formula $V_{x(z, \delta), z} = (1 - (1 - \delta / V_z)^{1/d})^d V_z$. -/
theorem boxVolume_optLowerCorner (hz : 0 ≤ z) (hδ0 : 0 ≤ δ) (hδ : δ ≤ cornerVolume z) :
    boxVolume (optLowerCorner z δ) z =
      (1 - (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹)) ^ d * cornerVolume z :=
  boxVolume_smul_left (optLowerCorner_le_self hz hδ0 hδ)

/-- Difference-of-roots volume formula $V_{x(z, \delta), z} = (V_z^{1/d} - (V_z - \delta)^{1/d})^d$
for `d ≥ 1`. -/
theorem boxVolume_optLowerCorner_eq_rpow_sub (hd : 1 ≤ d) (hz : 0 ≤ z) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ cornerVolume z) :
    boxVolume (optLowerCorner z δ) z =
      (cornerVolume z ^ ((d : ℝ)⁻¹) - (cornerVolume z - δ) ^ ((d : ℝ)⁻¹)) ^ d := by
  rw [boxVolume_optLowerCorner hz hδ0 hδ]
  rcases (cornerVolume_nonneg hz).eq_or_lt with h0 | hpos
  · rw [← h0, le_antisymm (hδ.trans_eq h0.symm) hδ0, sub_zero, mul_zero, sub_self,
      zero_pow (by omega)]
  · have hsub : (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹) * cornerVolume z ^ ((d : ℝ)⁻¹) =
        (cornerVolume z - δ) ^ ((d : ℝ)⁻¹) := by
      rw [← Real.mul_rpow (one_sub_div_cornerVolume_nonneg hz hδ) hpos.le, sub_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne']
    calc (1 - (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹)) ^ d * cornerVolume z
        = (1 - (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹)) ^ d *
            (cornerVolume z ^ ((d : ℝ)⁻¹)) ^ d := by rw [rpow_inv_pow hd hpos.le]
      _ = (cornerVolume z ^ ((d : ℝ)⁻¹) - (cornerVolume z - δ) ^ ((d : ℝ)⁻¹)) ^ d := by
          rw [← mul_pow, sub_mul, one_mul, hsub]

/-- Sharp power-product bound $V_{x(z, \delta), z} \cdot V_z^{d - 1} \le \delta^d$ for `d ≥ 1`
and `0 ≤ δ ≤ V_z`. -/
theorem boxVolume_optLowerCorner_mul_le (hd : 1 ≤ d) (hz : 0 ≤ z) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ cornerVolume z) :
    boxVolume (optLowerCorner z δ) z * cornerVolume z ^ (d - 1) ≤ δ ^ d := by
  rw [boxVolume_optLowerCorner hz hδ0 hδ]
  rcases (cornerVolume_nonneg hz).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_mul]; exact pow_nonneg hδ0 d
  · set a : ℝ := (1 - δ / cornerVolume z) ^ ((d : ℝ)⁻¹)
    have ha0 := Real.rpow_nonneg (one_sub_div_cornerVolume_nonneg hz hδ) ((d : ℝ)⁻¹)
    have ha1 := Real.rpow_le_one (one_sub_div_cornerVolume_nonneg hz hδ)
      (one_sub_div_cornerVolume_le_one hz hδ0) (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
    have hapow : a ^ d = 1 - δ / cornerVolume z :=
      rpow_inv_pow hd (one_sub_div_cornerVolume_nonneg hz hδ)
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ha1)
      (by linarith [pow_le_of_le_one ha0 ha1 (show d ≠ 0 by omega)] :
        1 - a ≤ δ / cornerVolume z) d
    calc (1 - a) ^ d * cornerVolume z * cornerVolume z ^ (d - 1)
        = (1 - a) ^ d * cornerVolume z ^ d := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
      _ ≤ (δ / cornerVolume z) ^ d * cornerVolume z ^ d :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hpos.le d)
      _ = δ ^ d := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hpos.ne')]
end OptCornerAPI

private lemma amgm_box_bounds {d : ℕ} {x y : Fin d → ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy_pos : 0 < cornerVolume y) :
    let r : Fin d → ℝ := fun i ↦ x i / y i
    (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ (∑ _ : Fin d, ((d : ℝ)⁻¹) = 1) ∧
    (cornerVolume x / cornerVolume y) ^ ((d : ℝ)⁻¹) = ∏ i : Fin d, r i ^ ((d : ℝ)⁻¹) ∧
    (boxVolume x y / cornerVolume y) ^ ((d : ℝ)⁻¹) = ∏ i : Fin d, (1 - r i) ^ ((d : ℝ)⁻¹) ∧
    (∏ i : Fin d, r i ^ ((d : ℝ)⁻¹) ≤ ∑ i : Fin d, (d : ℝ)⁻¹ * r i) ∧
    (∏ i : Fin d, (1 - r i) ^ ((d : ℝ)⁻¹) ≤ ∑ i : Fin d, (d : ℝ)⁻¹ * (1 - r i)) ∧
    ((∑ i : Fin d, (d : ℝ)⁻¹ * (1 - r i)) + (∑ i : Fin d, (d : ℝ)⁻¹ * r i) = 1) := by
  have hyi := pos_of_cornerVolume_pos (hx.trans hxy) hy_pos
  intro r
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := fun i ↦
    ⟨div_nonneg (hx i) (hyi i).le, (div_le_one (hyi i)).mpr (hxy i)⟩
  have hwsum : ∑ _ : Fin d, ((d : ℝ)⁻¹) = 1 := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [mul_inv_cancel₀ hd_ne]
  have hpr : ∏ i : Fin d, r i = cornerVolume x / cornerVolume y := by
    rw [cornerVolume_def, cornerVolume_def, ← Finset.prod_div_distrib]
  have hps : ∏ i : Fin d, (1 - r i) = boxVolume x y / cornerVolume y := by
    rw [boxVolume_of_le hxy, cornerVolume_def, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [sub_div, div_self (hyi i).ne']
  refine ⟨hr, hwsum,
    by rw [← hpr]; exact (Real.finsetProd_rpow Finset.univ r (fun i _ ↦ (hr i).1) _).symm,
    by rw [← hps]; exact (Real.finsetProd_rpow Finset.univ _
      (fun i _ ↦ sub_nonneg.mpr (hr i).2) _).symm,
    Real.geom_mean_le_arith_mean_weighted Finset.univ _ r (fun _ _ ↦ by positivity) hwsum
      (fun i _ ↦ (hr i).1),
    Real.geom_mean_le_arith_mean_weighted Finset.univ _ (fun i ↦ 1 - r i)
      (fun _ _ ↦ by positivity) hwsum (fun i _ ↦ sub_nonneg.mpr (hr i).2),
    by rw [← Finset.sum_add_distrib]; exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hwsum⟩

/-- Brunn--Minkowski / weighted AM--GM inequality for axis-aligned boxes:
$V_{x, y}^{1/d} + V_x^{1/d} \le V_y^{1/d}$ for `d ≥ 1` and `0 ≤ x ≤ y`. -/
theorem boxVolume_rpow_inv_add_cornerVolume_rpow_inv_le {d : ℕ} {x y : Fin d → ℝ}
    (hd : 1 ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    boxVolume x y ^ ((d : ℝ)⁻¹) + cornerVolume x ^ ((d : ℝ)⁻¹) ≤
      cornerVolume y ^ ((d : ℝ)⁻¹) := by
  have hy : 0 ≤ y := hx.trans hxy
  rcases (cornerVolume_nonneg hy).eq_or_lt with h0 | hy_pos
  · have hcvx : cornerVolume x = 0 :=
      le_antisymm ((cornerVolume_mono hx hxy).trans_eq h0.symm) (cornerVolume_nonneg hx)
    have hnot : ¬ ∀ i : Fin d, 0 < y i := fun hp ↦ (cornerVolume_pos_iff hy |>.mpr hp).ne h0
    push Not at hnot; rcases hnot with ⟨i₀, hi₀⟩
    have hy0 : y i₀ = 0 := le_antisymm hi₀ (hy i₀)
    have hbv : boxVolume x y = 0 := by
      rw [boxVolume_of_le hxy]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [hy0, le_antisymm ((hxy i₀).trans_eq hy0) (hx i₀), sub_zero])
    rw [hbv, hcvx, ← h0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))), add_zero]
  · obtain ⟨_, _, hpr, hps, h1, h2, hsum⟩ := amgm_box_bounds hd hx hxy hy_pos
    have hcomb : (boxVolume x y / cornerVolume y) ^ ((d : ℝ)⁻¹) +
        (cornerVolume x / cornerVolume y) ^ ((d : ℝ)⁻¹) ≤ 1 := by linarith
    rwa [Real.div_rpow (boxVolume_nonneg x y) hy_pos.le,
      Real.div_rpow (cornerVolume_nonneg hx) hy_pos.le, ← add_div,
      div_le_one (Real.rpow_pos_of_pos hy_pos _)] at hcomb

/-- Exact equality characterization in the box Brunn--Minkowski inequality for `d ≥ 1` and
`0 < V_y`: equality holds iff `x = r • y` for some `r ∈ [0, 1]`. -/
theorem boxVolume_rpow_inv_add_cornerVolume_rpow_inv_eq_iff {d : ℕ} {x y : Fin d → ℝ}
    (hd : 1 ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) (hy_pos : 0 < cornerVolume y) :
    boxVolume x y ^ ((d : ℝ)⁻¹) + cornerVolume x ^ ((d : ℝ)⁻¹) =
      cornerVolume y ^ ((d : ℝ)⁻¹) ↔ ∃ r ∈ Set.Icc (0 : ℝ) 1, x = r • y := by
  have hyi := pos_of_cornerVolume_pos (hx.trans hxy) hy_pos
  constructor
  · intro heq
    obtain ⟨hr, hwsum, hpr, hps, h1, h2, hsum⟩ := amgm_box_bounds hd hx hxy hy_pos
    have hdiv : (boxVolume x y / cornerVolume y) ^ ((d : ℝ)⁻¹) +
        (cornerVolume x / cornerVolume y) ^ ((d : ℝ)⁻¹) = 1 := by
      rw [Real.div_rpow (boxVolume_nonneg x y) hy_pos.le,
        Real.div_rpow (cornerVolume_nonneg hx) hy_pos.le, ← add_div, heq,
        div_self (Real.rpow_pos_of_pos hy_pos _).ne']
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
      (fun _ : Fin d ↦ (d : ℝ)⁻¹) (fun i ↦ x i / y i)
      (fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hd)) hwsum (fun i _ ↦ (hr i).1)).mp (by linarith)
    let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨x i₀ / y i₀, hr i₀, funext fun i ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, ← hall i (Finset.mem_univ i) i₀ (Finset.mem_univ i₀),
      div_mul_cancel₀ _ (hyi i).ne']
  · rintro ⟨c, hc, rfl⟩
    rw [boxVolume_smul_left hxy, cornerVolume_smul,
      Real.mul_rpow (pow_nonneg (sub_nonneg.mpr hc.2) d) hy_pos.le,
      Real.mul_rpow (pow_nonneg hc.1 d) hy_pos.le,
      pow_rpow_inv hd (sub_nonneg.mpr hc.2), pow_rpow_inv hd hc.1]; ring

/-- For `d ≥ 1` and `0 ≤ u ≤ v`, the box volume is bounded above by the bracket weight:
$V_{u, v} \le V_v - V_u$. -/
theorem boxVolume_le_bracketWeight {d : ℕ} {u v : Fin d → ℝ}
    (hd : 1 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v) : boxVolume u v ≤ bracketWeight u v := by
  have ha0 := Real.rpow_nonneg (boxVolume_nonneg u v) ((d : ℝ)⁻¹)
  have hb0 := Real.rpow_nonneg (cornerVolume_nonneg hu) ((d : ℝ)⁻¹)
  have hab := (add_pow_le_pow_add ha0 hb0 hd).trans (pow_le_pow_left₀ (add_nonneg ha0 hb0)
    (boxVolume_rpow_inv_add_cornerVolume_rpow_inv_le hd hu huv) d)
  rw [rpow_inv_pow hd (boxVolume_nonneg u v), rpow_inv_pow hd (cornerVolume_nonneg hu),
    rpow_inv_pow hd (cornerVolume_nonneg (hu.trans huv))] at hab
  rw [bracketWeight_def]; linarith
where
  add_pow_le_pow_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ {n : ℕ}, 1 ≤ n →
      a ^ n + b ^ n ≤ (a + b) ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := add_pow_le_pow_add ha hb (n := n + 1) (by omega)
    have := pow_nonneg ha (n + 1); have := pow_nonneg hb (n + 1)
    nlinarith [pow_succ (a + b) (n + 1), pow_succ a (n + 1), pow_succ b (n + 1)]

private lemma strictAntiOn_rpow_inv_sub {d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ) :
    StrictAntiOn (fun t : ℝ ↦ t ^ ((d : ℝ)⁻¹) - (t - δ) ^ ((d : ℝ)⁻¹)) (Set.Ici δ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hexp_neg : (d : ℝ)⁻¹ - 1 < 0 := sub_neg.mpr <|
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
  have hcont : Continuous fun t : ℝ ↦ t ^ ((d : ℝ)⁻¹) - (t - δ) ^ ((d : ℝ)⁻¹) :=
    (Real.continuous_rpow_const (by positivity)).sub
      ((Real.continuous_rpow_const (by positivity)).comp (continuous_id.sub continuous_const))
  refine strictAntiOn_of_deriv_neg (convex_Ici δ) hcont.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := hδ.trans ht; have hsub_pos : 0 < t - δ := sub_pos.mpr ht
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ((d : ℝ)⁻¹)) ((d : ℝ)⁻¹ * t ^ ((d : ℝ)⁻¹ - 1)) t := by
    simpa using Real.hasDerivAt_rpow_const (p := (d : ℝ)⁻¹) (Or.inl ht_pos.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ (s - δ) ^ ((d : ℝ)⁻¹))
      ((d : ℝ)⁻¹ * (t - δ) ^ ((d : ℝ)⁻¹ - 1)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := (d : ℝ)⁻¹) (x := t - δ)
      (Or.inl hsub_pos.ne')).comp t ((hasDerivAt_id' t).sub_const δ)
  have hsub : HasDerivAt (fun s : ℝ ↦ s ^ ((d : ℝ)⁻¹) - (s - δ) ^ ((d : ℝ)⁻¹)) _ t := hd1.sub hd2
  rw [hsub.deriv, ← mul_sub]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hd_pos) (sub_neg.mpr <|
    Real.strictAntiOn_rpow_Ioi_of_exponent_neg hexp_neg hsub_pos ht_pos (by linarith))

private lemma rpow_inv_sub_anti {d : ℕ} {δ s t : ℝ} (hd : 1 ≤ d) (hδ0 : 0 ≤ δ)
    (hs : δ ≤ s) (hst : s ≤ t) :
    t ^ ((d : ℝ)⁻¹) - (t - δ) ^ ((d : ℝ)⁻¹) ≤ s ^ ((d : ℝ)⁻¹) - (s - δ) ^ ((d : ℝ)⁻¹) := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp
  · by_cases hd1 : d = 1
    · subst hd1; simp
    · exact (strictAntiOn_rpow_inv_sub (by omega) hδ_pos).antitoneOn hs (hs.trans hst) hst

private lemma eq_of_le_of_cornerVolume_eq {d : ℕ} {x y : Fin d → ℝ}
    (hx_pos : 0 < cornerVolume x) (hx : 0 ≤ x) (hxy : x ≤ y)
    (heq : cornerVolume x = cornerVolume y) : x = y := by
  ext i; by_contra hne
  have hlt : x i < y i := lt_of_le_of_ne (hxy i) hne
  have hprod_lt : cornerVolume x < cornerVolume y := by
    rw [cornerVolume_def, cornerVolume_def,
      ← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ i)]
    exact (mul_lt_mul_of_pos_right hlt
        (Finset.prod_pos fun j _ ↦ pos_of_cornerVolume_pos hx hx_pos j)).trans_le
      (mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun j _ ↦ hx j) (fun j _ ↦ hxy j)) ((hx i).trans hlt.le))
  exact hprod_lt.ne heq

private lemma rpow_inv_chain {d : ℕ} {z u v : Fin d → ℝ} {δ : ℝ} (hd : 1 ≤ d)
    (hδ : δ ≤ cornerVolume z) (huv : IsDeltaBracket δ u v) (hz : z ∈ closedBox u v) :
    cornerVolume z ≤ cornerVolume v ∧
    boxVolume u v ^ ((d : ℝ)⁻¹) + cornerVolume u ^ ((d : ℝ)⁻¹) ≤ cornerVolume v ^ ((d : ℝ)⁻¹) ∧
    (cornerVolume v - δ) ^ ((d : ℝ)⁻¹) ≤ cornerVolume u ^ ((d : ℝ)⁻¹) ∧
    cornerVolume v ^ ((d : ℝ)⁻¹) - (cornerVolume v - δ) ^ ((d : ℝ)⁻¹) ≤
      cornerVolume z ^ ((d : ℝ)⁻¹) - (cornerVolume z - δ) ^ ((d : ℝ)⁻¹) := by
  have hu0 : 0 ≤ u := (mem_closedUnitCube_iff_le.mp huv.left_mem_closedUnitCube).1
  have hz0 : 0 ≤ z := hu0.trans (mem_closedBox_iff.mp hz).1
  have hcvz_le := cornerVolume_mono hz0 (mem_closedBox_iff.mp hz).2
  have hw : cornerVolume v - δ ≤ cornerVolume u := by
    have := huv.weight_le; rw [bracketWeight_def] at this; linarith
  exact ⟨hcvz_le, boxVolume_rpow_inv_add_cornerVolume_rpow_inv_le hd hu0 huv.le,
    Real.rpow_le_rpow (sub_nonneg.mpr (hδ.trans hcvz_le)) hw (by positivity),
    rpow_inv_sub_anti hd huv.delta_nonneg hδ hcvz_le⟩

/-- If `0 < V_z`, the only corner `0`-bracket containing `z` is `(z, z)`. -/
theorem eq_of_isDeltaBracket_zero_of_mem_closedBox {d : ℕ} {z u v : Fin d → ℝ}
    (hz_pos : 0 < cornerVolume z) (huv : IsDeltaBracket 0 u v) (hz : z ∈ closedBox u v) :
    u = z ∧ v = z := by
  have hu0 : 0 ≤ u := (mem_closedUnitCube_iff_le.mp huv.left_mem_closedUnitCube).1
  have huz := (mem_closedBox_iff.mp hz).1; have hzv := (mem_closedBox_iff.mp hz).2
  have hz0 : 0 ≤ z := hu0.trans huz
  have := cornerVolume_mono hu0 huz; have := cornerVolume_mono hz0 hzv
  have hw : cornerVolume v - cornerVolume u ≤ 0 := by simpa [bracketWeight_def] using huv.weight_le
  have hvu : cornerVolume v = cornerVolume z := by linarith
  have hu_eq : cornerVolume u = cornerVolume z := by linarith
  exact ⟨eq_of_le_of_cornerVolume_eq (hu_eq ▸ hz_pos) hu0 huz hu_eq,
    (eq_of_le_of_cornerVolume_eq hz_pos hz0 hzv hvu.symm).symm⟩

private lemma boxVolume_optLowerCorner_rpow_inv {d : ℕ} {z : Fin d → ℝ} {δ : ℝ}
    (hd : 1 ≤ d) (hz : 0 ≤ z) (hδ0 : 0 ≤ δ) (hδ : δ ≤ cornerVolume z) :
    boxVolume (optLowerCorner z δ) z ^ ((d : ℝ)⁻¹) =
      cornerVolume z ^ ((d : ℝ)⁻¹) - (cornerVolume z - δ) ^ ((d : ℝ)⁻¹) := by
  rw [boxVolume_optLowerCorner_eq_rpow_sub hd hz hδ0 hδ,
    pow_rpow_inv hd (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hδ)
      (by linarith) (by positivity)))]

/-- Volume maximality of `[optLowerCorner z δ, z]` among all corner `δ`-brackets containing `z`,
for arbitrary dimension `d : ℕ` and `δ ≤ V_z`. -/
theorem boxVolume_le_optLowerCorner_of_mem_closedBox {d : ℕ} {z u v : Fin d → ℝ} {δ : ℝ}
    (hδ : δ ≤ cornerVolume z) (huv : IsDeltaBracket δ u v) (hz : z ∈ closedBox u v) :
    boxVolume u v ≤ boxVolume (optLowerCorner z δ) z := by
  by_cases hd0 : d = 0
  · subst hd0; simp [boxVolume_def]
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hz0 : 0 ≤ z := (mem_closedUnitCube_iff_le.mp huv.left_mem_closedUnitCube).1.trans
    (mem_closedBox_iff.mp hz).1
  obtain ⟨_, hbm, hrpow_u, hanti⟩ := rpow_inv_chain hd hδ huv hz
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (boxVolume_nonneg u v) _)
    (show boxVolume u v ^ ((d : ℝ)⁻¹) ≤
      cornerVolume z ^ ((d : ℝ)⁻¹) - (cornerVolume z - δ) ^ ((d : ℝ)⁻¹) by linarith) d
  rw [rpow_inv_pow hd (boxVolume_nonneg u v)] at hpow
  rwa [boxVolume_optLowerCorner_eq_rpow_sub hd hz0 huv.delta_nonneg hδ]

/-- If `V_z = 0`, any corner `0`-bracket containing `z` has volume `0`. -/
theorem boxVolume_eq_zero_of_cornerVolume_zero {d : ℕ} {z u v : Fin d → ℝ}
    (hz0 : cornerVolume z = 0) (huv : IsDeltaBracket 0 u v) (hz : z ∈ closedBox u v) :
    boxVolume u v = 0 := by
  have hd : 1 ≤ d := by
    by_contra h; obtain rfl : d = 0 := by omega
    rw [cornerVolume_def, Finset.univ_eq_empty, Finset.prod_empty] at hz0; exact one_ne_zero hz0
  have hle := boxVolume_le_optLowerCorner_of_mem_closedBox (le_of_eq hz0.symm) huv hz
  rw [boxVolume_optLowerCorner_eq_rpow_sub hd
    ((mem_closedUnitCube_iff_le.mp huv.left_mem_closedUnitCube).1.trans (mem_closedBox_iff.mp hz).1)
    le_rfl (le_of_eq hz0.symm), hz0, sub_zero, sub_self, zero_pow (by omega)] at hle
  exact le_antisymm hle (boxVolume_nonneg u v)

/-- Volume maximality of `[optLowerCorner z δ, z]` among all corner `δ`-brackets with fixed upper
corner `z`. -/
theorem boxVolume_le_boxVolume_optLowerCorner {d : ℕ} {z u : Fin d → ℝ} {δ : ℝ}
    (hδ : δ ≤ cornerVolume z) (hu : IsDeltaBracket δ u z) :
    boxVolume u z ≤ boxVolume (optLowerCorner z δ) z :=
  boxVolume_le_optLowerCorner_of_mem_closedBox hδ hu (mem_closedBox_iff.mpr ⟨hu.le, le_rfl⟩)

/-- Exact uniqueness of `optLowerCorner z δ` at fixed upper corner `z` for all `d : ℕ`,
`0 < V_z`, and `δ ≤ V_z`. -/
theorem boxVolume_eq_boxVolume_optLowerCorner_iff {d : ℕ} {z u : Fin d → ℝ} {δ : ℝ}
    (hz_pos : 0 < cornerVolume z) (hδ : δ ≤ cornerVolume z) (hu : IsDeltaBracket δ u z) :
    boxVolume u z = boxVolume (optLowerCorner z δ) z ↔ u = optLowerCorner z δ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_cases hd0 : d = 0
  · subst hd0; exact Subsingleton.elim _ _
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hu0 : 0 ≤ u := (mem_closedUnitCube_iff_le.mp hu.left_mem_closedUnitCube).1
  have hz0 : 0 ≤ z := (mem_closedUnitCube_iff_le.mp hu.right_mem_closedUnitCube).1
  obtain ⟨_, hbm, hrpow_u, _⟩ := rpow_inv_chain hd hδ hu (mem_closedBox_iff.mpr ⟨hu.le, le_rfl⟩)
  have hbv_eq := heq ▸ boxVolume_optLowerCorner_rpow_inv hd hz0 hu.delta_nonneg hδ
  have hu_vol : cornerVolume u = cornerVolume z - δ := by
    simpa only [rpow_inv_pow hd (cornerVolume_nonneg hu0), rpow_inv_pow hd (sub_nonneg.mpr hδ)]
      using congrArg (· ^ d) (show cornerVolume u ^ ((d : ℝ)⁻¹) =
        (cornerVolume z - δ) ^ ((d : ℝ)⁻¹) by linarith)
  obtain ⟨r, hr, hru⟩ := (boxVolume_rpow_inv_add_cornerVolume_rpow_inv_eq_iff hd hu0 hu.le
    hz_pos).mp (by linarith)
  have hcvr : r ^ d * cornerVolume z = cornerVolume z - δ := by
    rw [← cornerVolume_smul, ← hru, hu_vol]
  have hr_pow : r ^ d = 1 - δ / cornerVolume z := by field_simp [hz_pos.ne'] at hcvr ⊢; linarith
  rw [hru, optLowerCorner_def, ← pow_rpow_inv hd hr.1, hr_pow]

/-- Sharp uniqueness of `[optLowerCorner z δ, z]` among all corner `δ`-brackets containing `z`,
for `d ≥ 2`, `0 < V_z`, and `0 ≤ δ ≤ V_z` (including the boundaries `δ = 0` and `δ = V_z`). -/
theorem boxVolume_eq_optLowerCorner_of_mem_closedBox_iff {d : ℕ} {z u v : Fin d → ℝ} {δ : ℝ}
    (hd : 2 ≤ d) (hz_pos : 0 < cornerVolume z) (hδ : δ ≤ cornerVolume z)
    (huv : IsDeltaBracket δ u v) (hz : z ∈ closedBox u v) :
    boxVolume u v = boxVolume (optLowerCorner z δ) z ↔ u = optLowerCorner z δ ∧ v = z := by
  refine ⟨fun heq ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
  rcases huv.delta_nonneg.eq_or_lt with h0 | hδ_pos
  · subst h0
    obtain ⟨hu_eq, hv_eq⟩ := eq_of_isDeltaBracket_zero_of_mem_closedBox hz_pos huv hz
    exact ⟨hu_eq.trans (optLowerCorner_zero_right z).symm, hv_eq⟩
  · have hd1 : 1 ≤ d := by omega
    have hz0 : 0 ≤ z := (mem_closedUnitCube_iff_le.mp huv.left_mem_closedUnitCube).1.trans
      (mem_closedBox_iff.mp hz).1
    obtain ⟨hcvz_le, hbm, hrpow_u, hanti⟩ := rpow_inv_chain hd1 hδ huv hz
    have hbv_eq := heq ▸ boxVolume_optLowerCorner_rpow_inv hd1 hz0 hδ_pos.le hδ
    have hcv_eq : cornerVolume v = cornerVolume z := by
      by_contra hne
      exact (strictAntiOn_rpow_inv_sub hd hδ_pos hδ (hδ.trans hcvz_le)
        (lt_of_le_of_ne hcvz_le (Ne.symm hne))).ne (by linarith)
    have hv_eq : v = z :=
      (eq_of_le_of_cornerVolume_eq hz_pos hz0 (mem_closedBox_iff.mp hz).2 hcv_eq.symm).symm
    subst hv_eq; exact ⟨(boxVolume_eq_boxVolume_optLowerCorner_iff hz_pos hδ huv).mp heq, rfl⟩

/-- Non-uniqueness counterexample in dimension `d = 1`: when `0 < δ < z < 1`, there exists a
`δ`-bracket `[u, v]` containing `z` with `v ≠ z` achieving the same maximal volume as
`[optLowerCorner z δ, z]`. -/
theorem exists_nonunique_optBox_dim_one :
    ∃ (z u v : Fin 1 → ℝ), z ∈ closedUnitCube 1 ∧ 0 < cornerVolume z ∧
      (1 / 4 : ℝ) ≤ cornerVolume z ∧ IsDeltaBracket (1 / 4 : ℝ) u v ∧
      z ∈ closedBox u v ∧ boxVolume u v = boxVolume (optLowerCorner z (1 / 4)) z ∧ v ≠ z := by
  have hcv : ∀ a : ℝ, cornerVolume (![a] : Fin 1 → ℝ) = a := fun a ↦ by
    rw [cornerVolume_def, Fin.prod_univ_one]; rfl
  refine ⟨![1 / 2], ![1 / 2], ![3 / 4],
    mem_closedUnitCube_iff.mpr fun i ↦ by fin_cases i; norm_num, by rw [hcv]; norm_num,
    by rw [hcv]; norm_num, isDeltaBracket_iff.mpr ⟨
      mem_closedUnitCube_iff.mpr fun i ↦ by fin_cases i; norm_num,
      mem_closedUnitCube_iff.mpr fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; norm_num, by rw [bracketWeight_def, hcv, hcv]; norm_num⟩,
    mem_closedBox_iff_forall.mpr fun i ↦ by fin_cases i; norm_num, ?_,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩
  rw [boxVolume_optLowerCorner (fun i ↦ by fin_cases i; norm_num) (by norm_num)
      (by rw [hcv]; norm_num), boxVolume_of_le (fun i ↦ by fin_cases i; norm_num),
    Fin.prod_univ_one, hcv]; norm_num

/-- Boundary regime $V_z \le \delta \le 1$: for any `z ∈ [0, 1]^d` and `V_z ≤ δ ≤ 1`, there
exists `ζ ∈ [0, 1]^d` such that `z ∈ [0, ζ]`, `(0, ζ)` is a corner `δ`-bracket, and
`V_ζ = δ`. -/
theorem exists_zero_isDeltaBracket_of_cornerVolume_le {d : ℕ} {z : Fin d → ℝ} {δ : ℝ}
    (hz : z ∈ closedUnitCube d) (hδ : cornerVolume z ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ ζ ∈ closedUnitCube d, z ∈ closedBox 0 ζ ∧ IsDeltaBracket δ 0 ζ ∧ cornerVolume ζ = δ := by
  let φ : ℝ → ℝ := fun t ↦ ∏ i : Fin d, ((1 - t) * z i + t)
  have hφ0 : φ 0 = cornerVolume z := by simp [φ, cornerVolume_def]
  have hφ1 : φ 1 = 1 := by simp [φ]
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (by fun_prop : Continuous φ).continuousOn (by rw [hφ0, hφ1]; exact ⟨hδ, hδ1⟩)
  let ζ : Fin d → ℝ := fun i ↦ (1 - t) * z i + t
  have hz' := mem_closedUnitCube_iff.mp hz
  have hζ_cube : ζ ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦
    ⟨by nlinarith [(hz' i).1, ht.1, ht.2], by nlinarith [(hz' i).2, ht.1, ht.2]⟩
  have hvol : cornerVolume ζ = δ := by rw [cornerVolume_def]; exact hφt
  exact ⟨ζ, hζ_cube, mem_closedBox_iff.mpr ⟨(mem_closedUnitCube_iff_le.mp hz).1,
      fun i ↦ by dsimp [ζ]; nlinarith [(hz' i).2, ht.1]⟩,
    isDeltaBracket_iff.mpr ⟨zero_mem_closedUnitCube d, hζ_cube,
      (mem_closedUnitCube_iff_le.mp hζ_cube).1, by
        rw [bracketWeight_def, hvol]
        linarith [cornerVolume_nonneg (x := (0 : Fin d → ℝ)) le_rfl]⟩, hvol⟩
end OptBox

/-! ### 2. Coordinatewise Clamping and Scaling Invariance -/

section Scaling
/-- Diagonal coordinatewise scaling map $\Phi(\lambda)(x)_i = \lambda_i x_i$. -/
def coordScale {d : ℕ} (lam x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ lam i * x i

theorem coordScale_def {d : ℕ} (lam x : Fin d → ℝ) :
    coordScale lam x = fun i ↦ lam i * x i := rfl

@[simp, grind =] theorem coordScale_apply {d : ℕ} (lam x : Fin d → ℝ) (i : Fin d) :
    coordScale lam x i = lam i * x i := rfl

/-- Determinant (volume scaling factor) $\Lambda = \prod_{i=1}^d \lambda_i$ of `coordScale`. -/
def scaleFactor {d : ℕ} (lam : Fin d → ℝ) : ℝ := ∏ i : Fin d, lam i

theorem scaleFactor_def {d : ℕ} (lam : Fin d → ℝ) : scaleFactor lam = ∏ i : Fin d, lam i := rfl

section ScalingAPI
variable {d : ℕ}
theorem scaleFactor_nonneg {lam : Fin d → ℝ} (h : ∀ i, 0 ≤ lam i) : 0 ≤ scaleFactor lam :=
  Finset.prod_nonneg fun i _ ↦ h i

theorem scaleFactor_pos {lam : Fin d → ℝ} (h : ∀ i, 0 < lam i) : 0 < scaleFactor lam :=
  Finset.prod_pos fun i _ ↦ h i

theorem scaleFactor_inv (lam : Fin d → ℝ) :
    scaleFactor (fun i ↦ (lam i)⁻¹) = (scaleFactor lam)⁻¹ := by
  rw [scaleFactor_def, scaleFactor_def, Finset.prod_inv_distrib]

theorem coordScale_one (x : Fin d → ℝ) : coordScale 1 x = x := by ext i; simp [coordScale_apply]

theorem coordScale_coordScale (lam μ x : Fin d → ℝ) :
    coordScale lam (coordScale μ x) = coordScale (fun i ↦ lam i * μ i) x := by
  ext i; simp [coordScale_apply, mul_assoc]

theorem coordScale_inv_coordScale {lam : Fin d → ℝ} (h : ∀ i, lam i ≠ 0) (x : Fin d → ℝ) :
    coordScale (fun i ↦ (lam i)⁻¹) (coordScale lam x) = x := by
  ext i; simp [coordScale_apply, inv_mul_cancel_left₀ (h i)]

theorem coordScale_coordScale_inv {lam : Fin d → ℝ} (h : ∀ i, lam i ≠ 0) (x : Fin d → ℝ) :
    coordScale lam (coordScale (fun i ↦ (lam i)⁻¹) x) = x := by
  ext i; simp [coordScale_apply, mul_inv_cancel_left₀ (h i)]

theorem coordScale_mono {lam x y : Fin d → ℝ} (h : ∀ i, 0 ≤ lam i) (hxy : x ≤ y) :
    coordScale lam x ≤ coordScale lam y := fun i ↦ mul_le_mul_of_nonneg_left (hxy i) (h i)

theorem coordScale_closedBox {lam : Fin d → ℝ} (h : ∀ i, 0 < lam i) (x y : Fin d → ℝ) :
    coordScale lam '' closedBox x y = closedBox (coordScale lam x) (coordScale lam y) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_closedBox_iff.mpr ⟨coordScale_mono (fun i ↦ (h i).le) (mem_closedBox_iff.mp hz).1,
      coordScale_mono (fun i ↦ (h i).le) (mem_closedBox_iff.mp hz).2⟩
  · intro hw
    refine ⟨coordScale (fun i ↦ (lam i)⁻¹) w, mem_closedBox_iff_forall.mpr fun i ↦ ?_,
      coordScale_coordScale_inv (fun i ↦ (h i).ne') w⟩
    have hi := mem_closedBox_iff_forall.mp hw i
    rw [coordScale_apply, coordScale_apply] at hi; rw [coordScale_apply]
    exact ⟨(inv_mul_cancel_left₀ (h i).ne' (x i)) ▸
        mul_le_mul_of_nonneg_left hi.1 (inv_nonneg.mpr (h i).le),
      (inv_mul_cancel_left₀ (h i).ne' (y i)) ▸
        mul_le_mul_of_nonneg_left hi.2 (inv_nonneg.mpr (h i).le)⟩

theorem cornerVolume_coordScale (lam x : Fin d → ℝ) :
    cornerVolume (coordScale lam x) = scaleFactor lam * cornerVolume x := by
  rw [cornerVolume_def, scaleFactor_def, cornerVolume_def, ← Finset.prod_mul_distrib]; rfl

theorem bracketWeight_coordScale (lam x y : Fin d → ℝ) :
    bracketWeight (coordScale lam x) (coordScale lam y) = scaleFactor lam * bracketWeight x y := by
  rw [bracketWeight_def, bracketWeight_def, cornerVolume_coordScale, cornerVolume_coordScale,
    mul_sub]

theorem boxVolume_coordScale {lam : Fin d → ℝ} (h : ∀ i, 0 ≤ lam i) (x y : Fin d → ℝ) :
    boxVolume (coordScale lam x) (coordScale lam y) = scaleFactor lam * boxVolume x y := by
  rw [boxVolume_def, scaleFactor_def, boxVolume_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [coordScale_apply, coordScale_apply, ← mul_sub, mul_max_of_nonneg _ _ (h i), mul_zero]
end ScalingAPI

/-- Weight monotonicity under coordinatewise clamping: for `0 ≤ a ≤ b` and `0 ≤ c` on `s`,
$\prod_{i \in s} \min(b_i, c_i) - \prod_{i \in s} \min(a_i, c_i) \le
\prod_{i \in s} b_i - \prod_{i \in s} a_i$. -/
theorem prod_min_sub_prod_min_le {ι : Type*} (s : Finset ι) {a b c : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∏ i ∈ s, min (b i) (c i)) - (∏ i ∈ s, min (a i) (c i)) ≤
      (∏ i ∈ s, b i) - ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    repeat rw [Finset.prod_insert hi]
    rcases split_insert ha with ⟨ha_i, ha_s⟩; rcases split_insert hab with ⟨hab_i, hab_s⟩
    rcases split_insert hc with ⟨hc_i, hc_s⟩
    set A := ∏ j ∈ s, a j; set B := ∏ j ∈ s, b j
    set A' := ∏ j ∈ s, min (a j) (c j); set B' := ∏ j ∈ s, min (b j) (c j)
    have hIH : B' - A' ≤ B - A := ih ha_s hab_s hc_s
    have hA'le : A' ≤ A := Finset.prod_le_prod₀
      (fun j hj ↦ le_min (ha_s j hj) (hc_s j hj)) (fun _ _ ↦ min_le_left _ _)
    have hmin_le := min_le_min_right (c i) hab_i
    have hsub_le : a i - min (a i) (c i) ≤ b i - min (b i) (c i) := by
      rcases le_total (a i) (c i) with h1 | h1
      · rw [min_eq_left h1, sub_self]; exact sub_nonneg.mpr (min_le_left _ _)
      · rw [min_eq_right h1, min_eq_right (h1.trans hab_i)]; linarith
    have h1 := mul_le_mul hsub_le (Finset.prod_le_prod₀ ha_s hab_s) (Finset.prod_nonneg ha_s)
      ((sub_nonneg.mpr (min_le_left _ _)).trans hsub_le)
    have h2 := mul_le_mul hmin_le (by linarith : A - A' ≤ B - B') (sub_nonneg.mpr hA'le)
      ((le_min ha_i hc_i).trans hmin_le)
    linarith

/-- Clamping both corners of a bracket coordinatewise by any `c ≥ 0` does not increase its
weight: `bracketWeight (x ⊓ c) (y ⊓ c) ≤ bracketWeight x y`. -/
theorem bracketWeight_inf_le {d : ℕ} {x y c : Fin d → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c) :
    bracketWeight (x ⊓ c) (y ⊓ c) ≤ bracketWeight x y := by
  rw [bracketWeight_def, bracketWeight_def, cornerVolume_def, cornerVolume_def,
    cornerVolume_def, cornerVolume_def]
  exact prod_min_sub_prod_min_le Finset.univ (fun i _ ↦ hx i) (fun i _ ↦ hxy i) (fun i _ ↦ hc i)

/-- Every finite corner `δ`-bracketing cover of `S` transfers via clamped diagonal scaling to a
`(scaleFactor lam * δ)`-bracketing cover of `coordScale lam '' S` of size at most `ℬ.card`. -/
theorem exists_isBracketingCoverOn_coordScale {d : ℕ} {S : Set (Fin d → ℝ)}
    {lam : Fin d → ℝ} {δ : ℝ} {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))}
    (hlam : ∀ i, 0 ≤ lam i) (himg : coordScale lam '' S ⊆ closedUnitCube d)
    (hℬ : IsBracketingCoverOn S δ ℬ) :
    ∃ ℬ' : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
      IsBracketingCoverOn (coordScale lam '' S) (scaleFactor lam * δ) ℬ' ∧
        ℬ'.card ≤ ℬ.card := by
  classical
  let φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun p ↦ (coordScale lam p.1 ⊓ 1, coordScale lam p.2 ⊓ 1)
  refine ⟨ℬ.image φ, isBracketingCoverOn_iff.mpr ⟨fun q hq ↦ ?_, fun w hw ↦ ?_⟩,
    Finset.card_image_le⟩
  · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp' := (isBracketingCoverOn_iff.mp hℬ).1 p hp
    have hx0 : 0 ≤ coordScale lam p.1 := fun i ↦
      mul_nonneg (hlam i) (mem_closedUnitCube_iff.mp hp'.left_mem_closedUnitCube i).1
    have hy0 : 0 ≤ coordScale lam p.2 := fun i ↦
      mul_nonneg (hlam i) (mem_closedUnitCube_iff.mp hp'.right_mem_closedUnitCube i).1
    have hle := coordScale_mono hlam hp'.le
    refine isDeltaBracket_iff.mpr
      ⟨mem_closedUnitCube_iff_le.mpr ⟨le_inf hx0 (fun _ ↦ zero_le_one), inf_le_right⟩,
       mem_closedUnitCube_iff_le.mpr ⟨le_inf hy0 (fun _ ↦ zero_le_one), inf_le_right⟩,
       inf_le_inf_right 1 hle, (bracketWeight_inf_le hx0 hle (fun _ ↦ zero_le_one)).trans <|
         (bracketWeight_coordScale lam p.1 p.2).le.trans
           (mul_le_mul_of_nonneg_left hp'.weight_le (scaleFactor_nonneg hlam))⟩
  · rcases hw with ⟨s, hs, rfl⟩
    rcases Set.mem_iUnion₂.mp ((isBracketingCoverOn_iff.mp hℬ).2 hs) with ⟨p, hp, hsp⟩
    exact Set.mem_iUnion₂.mpr ⟨φ p, Finset.mem_image_of_mem φ hp, mem_closedBox_iff.mpr
      ⟨inf_le_left.trans (coordScale_mono hlam (mem_closedBox_iff.mp hsp).1),
       le_inf (coordScale_mono hlam (mem_closedBox_iff.mp hsp).2)
         (mem_closedUnitCube_iff_le.mp (himg ⟨s, hs, rfl⟩)).2⟩⟩

/-- One-sided scaling inequality on `bracketingNumberOn` for nonnegative diagonal factors
`lam` and arbitrary `δ : ℝ`. -/
theorem bracketingNumberOn_coordScale_le {d : ℕ} {S : Set (Fin d → ℝ)}
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (himg : coordScale lam '' S ⊆ closedUnitCube d) (δ : ℝ) :
    bracketingNumberOn (coordScale lam '' S) (scaleFactor lam * δ) ≤
      bracketingNumberOn S δ := by
  rw [bracketingNumberOn_def S δ]
  refine le_sInf fun n ⟨_, hm, ℬ, hℬ, hcard⟩ ↦ ?_
  obtain ⟨ℬ', hℬ', hle⟩ := exists_isBracketingCoverOn_coordScale hlam himg hℬ
  exact (bracketingNumberOn_le_card hℬ').trans (hm ▸ hcard ▸ Nat.cast_le.mpr hle)

/-- Exact coordinate scaling invariance of `bracketingNumberOn` in `ℕ∞`: for `S ⊆ [0, 1]^d`,
strictly positive `lam`, `coordScale lam '' S ⊆ [0, 1]^d`, and arbitrary `δ : ℝ`,
`bracketingNumberOn (coordScale lam '' S) (scaleFactor lam * δ) = bracketingNumberOn S δ`. -/
theorem bracketingNumberOn_coordScale {d : ℕ} {S : Set (Fin d → ℝ)}
    {lam : Fin d → ℝ} (hS : S ⊆ closedUnitCube d) (hlam : ∀ i, 0 < lam i)
    (himg : coordScale lam '' S ⊆ closedUnitCube d) (δ : ℝ) :
    bracketingNumberOn (coordScale lam '' S) (scaleFactor lam * δ) = bracketingNumberOn S δ := by
  refine le_antisymm (bracketingNumberOn_coordScale_le (fun i ↦ (hlam i).le) himg δ) ?_
  have hinv_img : coordScale (fun i ↦ (lam i)⁻¹) '' (coordScale lam '' S) = S := by
    ext x; constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; rwa [coordScale_inv_coordScale (fun i ↦ (hlam i).ne')]
    · intro hx; exact ⟨coordScale lam x, ⟨x, hx, rfl⟩,
        coordScale_inv_coordScale (fun i ↦ (hlam i).ne') x⟩
  have hfac : scaleFactor (fun i ↦ (lam i)⁻¹) * (scaleFactor lam * δ) = δ := by
    rw [scaleFactor_inv, inv_mul_cancel_left₀ (scaleFactor_pos hlam).ne']
  have hle := bracketingNumberOn_coordScale_le (fun i ↦ inv_nonneg.mpr (hlam i).le)
    (hinv_img.symm ▸ hS) (scaleFactor lam * δ)
  rwa [hinv_img, hfac] at hle
end Scaling

/-! ### 3. Anchored vs. Unanchored Box Bracketing Numbers -/

section AnchoredUnanchored
/-- Algebraic difference-splitting bound for unanchored coordinate boxes: for `0 ≤ a ≤ b ≤ 1`
and `0 ≤ x ≤ y ≤ 1` on `s`,
$\prod_{i \in s} \max(y_i - a_i, 0) - \prod_{i \in s} \max(x_i - b_i, 0) \le
(\prod_{i \in s} (1 - a_i) - \prod_{i \in s} (1 - b_i)) +
(\prod_{i \in s} y_i - \prod_{i \in s} x_i)$. -/
theorem prod_sub_prod_le_prod_sub_prod_add {ι : Type*} (s : Finset ι) {a b x y : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb : ∀ i ∈ s, b i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y i) (hy : ∀ i ∈ s, y i ≤ 1) :
    (∏ i ∈ s, max (y i - a i) 0) - (∏ i ∈ s, max (x i - b i) 0) ≤
      ((∏ i ∈ s, (1 - a i)) - ∏ i ∈ s, (1 - b i)) + ((∏ i ∈ s, y i) - ∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    repeat rw [Finset.prod_insert hi]
    rcases split_insert ha with ⟨ha_i, ha_s⟩; rcases split_insert hab with ⟨hab_i, hab_s⟩
    rcases split_insert hb with ⟨hb_i, hb_s⟩; rcases split_insert hx with ⟨hx_i, hx_s⟩
    rcases split_insert hxy with ⟨hxy_i, hxy_s⟩; rcases split_insert hy with ⟨hy_i, hy_s⟩
    set L₂ := ∏ j ∈ s, max (y j - a j) 0
    have hIH := ih ha_s hab_s hb_s hx_s hxy_s hy_s
    have hL₂V : L₂ ≤ ∏ j ∈ s, (1 - a j) := Finset.prod_le_prod₀ (fun _ _ ↦ le_max_right _ _)
      fun j hj ↦ max_le (by linarith [hy_s j hj]) (by linarith [hab_s j hj, hb_s j hj])
    have hL₂Y : L₂ ≤ ∏ j ∈ s, y j := Finset.prod_le_prod₀ (fun _ _ ↦ le_max_right _ _)
      fun j hj ↦ max_le (by linarith [ha_s j hj]) (by linarith [hx_s j hj, hxy_s j hj])
    have hL₂0 : 0 ≤ L₂ := Finset.prod_nonneg fun _ _ ↦ le_max_right _ _
    have hUV : 0 ≤ (∏ j ∈ s, (1 - a j)) - ∏ j ∈ s, (1 - b j) := sub_nonneg.mpr <|
      Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (hb_s j hj))
        (fun j hj ↦ sub_le_sub_left (hab_s j hj) 1)
    have hXY := sub_nonneg.mpr (Finset.prod_le_prod₀ hx_s hxy_s)
    have h1d : max (y i - a i) 0 - max (x i - b i) 0 ≤ ((1 - a i) - (1 - b i)) + (y i - x i) := by
      rcases le_total (y i - a i) 0 with hya | hya
      · rw [max_eq_right hya, max_eq_right (by linarith : x i - b i ≤ 0)]; linarith
      · rw [max_eq_left hya]; linarith [le_max_left (x i - b i) 0]
    linarith [mul_le_mul_of_nonneg_right h1d hL₂0,
      mul_le_mul_of_nonneg_left hL₂V (by linarith : 0 ≤ (1 - a i) - (1 - b i)),
      mul_le_mul_of_nonneg_left hL₂Y (by linarith : 0 ≤ y i - x i),
      mul_le_mul_of_nonneg_left hIH (le_max_right (x i - b i) 0),
      mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith) :
        max (x i - b i) 0 ≤ 1 - b i) hUV,
      mul_le_mul_of_nonneg_right (max_le (by linarith) hx_i : max (x i - b i) 0 ≤ x i) hXY]

/-- Splitting an unanchored box volume difference into two anchored bracket weights:
`boxVolume a y - boxVolume b x ≤ bracketWeight (1 - b) (1 - a) + bracketWeight x y`. -/
theorem boxVolume_sub_boxVolume_le_bracketWeight_add {d : ℕ} {a b x y : Fin d → ℝ}
    (ha : a ∈ closedUnitCube d) (hb : b ∈ closedUnitCube d) (hab : a ≤ b)
    (hx : x ∈ closedUnitCube d) (hy : y ∈ closedUnitCube d) (hxy : x ≤ y) :
    boxVolume a y - boxVolume b x ≤ bracketWeight (1 - b) (1 - a) + bracketWeight x y := by
  rw [boxVolume_def, boxVolume_def, bracketWeight_def, bracketWeight_def,
    cornerVolume_def, cornerVolume_def, cornerVolume_def, cornerVolume_def]
  simp only [Pi.sub_apply, Pi.one_apply]
  exact prod_sub_prod_le_prod_sub_prod_add Finset.univ
    (fun i _ ↦ (mem_closedUnitCube_iff.mp ha i).1) (fun i _ ↦ hab i)
    (fun i _ ↦ (mem_closedUnitCube_iff.mp hb i).2) (fun i _ ↦ (mem_closedUnitCube_iff.mp hx i).1)
    (fun i _ ↦ hxy i) (fun i _ ↦ (mem_closedUnitCube_iff.mp hy i).2)

private lemma one_sub_mem_closedUnitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    1 - x ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
  have hi := mem_closedUnitCube_iff.mp hx i; simp only [Pi.sub_apply, Pi.one_apply]
  exact ⟨sub_nonneg.mpr hi.2, sub_le_self _ hi.1⟩

private lemma pos_of_not_nonempty_axisBox {d : ℕ} {a a' : Fin d → ℝ}
    (hemp : ¬ (Discrepancy.axisBox a a').Nonempty) : 0 < d := by
  by_contra h0; obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h0
  exact hemp (axisBox_nonempty_iff.mpr fun i ↦ Fin.elim0 i)

private noncomputable def anchorLeft {d : ℕ} (A : Set (Fin d → ℝ)) : Set (Fin d → ℝ) := by
  classical
  exact if h : ∃ a ∈ closedUnitCube d, ∃ a' ∈ closedUnitCube d,
      A = Discrepancy.axisBox a a' ∧ A.Nonempty
    then anchoredBox (Classical.choose (Classical.choose_spec h).2) else anchoredBox 0

private lemma anchorLeft_mem {d : ℕ} (A : Set (Fin d → ℝ)) : anchorLeft A ∈ anchoredBoxes d := by
  classical
  rw [anchorLeft]; split_ifs with h
  · exact mem_anchoredBoxes_iff.mpr ⟨_, (Classical.choose_spec (Classical.choose_spec h).2).1, rfl⟩
  · exact mem_anchoredBoxes_iff.mpr ⟨0, zero_mem_closedUnitCube d, rfl⟩

private lemma subset_anchorLeft {d : ℕ} {A : Set (Fin d → ℝ)} (hA : A ∈ unanchoredBoxes d) :
    A ⊆ anchorLeft A := by
  classical
  rw [anchorLeft]; split_ifs with h
  · rcases Classical.choose_spec (Classical.choose_spec h).2 with ⟨_, hA_eq, _⟩
    calc A = Discrepancy.axisBox (Classical.choose h) _ := hA_eq
      _ ⊆ anchoredBox _ := by
        rw [anchoredBox_def]
        exact axisBox_mono (mem_closedUnitCube_iff_le.mp (Classical.choose_spec h).1).1 le_rfl
  · rcases mem_unanchoredBoxes_iff.mp hA with ⟨a, ha, a', ha', rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp (fun hne ↦ h ⟨a, ha, a', ha', rfl, hne⟩)]
    exact Set.empty_subset _

private lemma anchorLeft_subset_anchoredBox {d : ℕ} {A : Set (Fin d → ℝ)} {w : Fin d → ℝ}
    (hA : A ∈ unanchoredBoxes d) (hsub : A ⊆ anchoredBox w) : anchorLeft A ⊆ anchoredBox w := by
  classical
  rw [anchorLeft]; split_ifs with h
  · rcases Classical.choose_spec (Classical.choose_spec h).2 with ⟨_, hA_eq, hne⟩
    exact anchoredBox_mono (le_of_axisBox_subset_anchoredBox (hA_eq ▸ hne) (hA_eq ▸ hsub))
  · rcases mem_unanchoredBoxes_iff.mp hA with ⟨a, ha, a', ha', rfl⟩
    rw [anchoredBox_zero (pos_of_not_nonempty_axisBox fun hne ↦ h ⟨a, ha, a', ha', rfl, hne⟩)]
    exact Set.empty_subset _

/-- Every finite $\delta$-bracketing cover of unanchored boxes $\mathcal{R}_d$ yields a finite
$\delta$-bracketing cover of anchored boxes $\mathcal{C}_d$ of cardinality at most `ℬ.card`. -/
theorem exists_isSetBracketingCover_anchoredBoxes_of_unanchoredBoxes {d : ℕ} {δ : ℝ}
    {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))}
    (hℬ : IsSetBracketingCover (unanchoredBoxes d) δ ℬ) :
    ∃ ℬ' : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
      IsSetBracketingCover (anchoredBoxes d) δ ℬ' ∧ ℬ'.card ≤ ℬ.card := by
  classical
  have hδ0 : 0 ≤ δ := by
    obtain ⟨p, hp, _⟩ := (isSetBracketingCover_iff.mp hℬ).2 (anchoredBox (0 : Fin d → ℝ))
      (anchoredBoxes_subset_unanchoredBoxes d ⟨0, zero_mem_closedUnitCube d, rfl⟩)
    have hp' := (isSetBracketingCover_iff.mp hℬ).1 p hp
    exact hp'.delta_nonneg (volume_ne_top_of_subset_closedUnitCube
      (subset_closedUnitCube_of_mem_unanchoredBoxes hp'.right_mem))
  let φ : Set (Fin d → ℝ) × Set (Fin d → ℝ) → Set (Fin d → ℝ) × Set (Fin d → ℝ) := fun p ↦
    if ∃ z ∈ closedUnitCube d, (anchoredBox z).Nonempty ∧ p.1 ⊆ anchoredBox z ∧
        anchoredBox z ⊆ p.2
    then (anchorLeft p.1, p.2)
    else (anchoredBox (0 : Fin d → ℝ), anchoredBox (0 : Fin d → ℝ))
  refine ⟨ℬ.image φ, isSetBracketingCover_iff.mpr ⟨fun q hq ↦ ?_, fun C hC ↦ ?_⟩,
    Finset.card_image_le⟩
  · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp' := (isSetBracketingCover_iff.mp hℬ).1 p hp
    dsimp only [φ]; split_ifs with h
    · rcases h with ⟨z, _, hzne, _, hzsub⟩
      rcases mem_unanchoredBoxes_iff.mp hp'.right_mem with ⟨b, hb, b', hb', hBp⟩
      have hb0 := eq_zero_of_anchoredBox_subset_axisBox hzne
        (mem_closedUnitCube_iff_le.mp hb).1 (hBp ▸ hzsub)
      have hBp_anc : p.2 = anchoredBox b' := by rw [hBp, hb0, anchoredBox_def]
      refine isSetDeltaBracket_iff.mpr ⟨anchorLeft_mem p.1,
        mem_anchoredBoxes_iff.mpr ⟨b', hb', hBp_anc⟩,
        by rw [hBp_anc]; exact anchorLeft_subset_anchoredBox hp'.left_mem (hBp_anc ▸ hp'.subset),
        ?_⟩
      have hvol_le := measureReal_mono (subset_anchorLeft hp'.left_mem)
        (volume_ne_top_of_subset_closedUnitCube
          (subset_closedUnitCube_of_mem_anchoredBoxes (anchorLeft_mem p.1)))
      have hw := hp'.weight_le; rw [setBracketWeight_def] at hw ⊢; linarith
    · exact isSetDeltaBracket_iff.mpr ⟨⟨0, zero_mem_closedUnitCube d, rfl⟩,
        ⟨0, zero_mem_closedUnitCube d, rfl⟩, Set.Subset.rfl, by
          rw [setBracketWeight_def, sub_self]; exact hδ0⟩
  · rcases (isSetBracketingCover_iff.mp hℬ).2 C (anchoredBoxes_subset_unanchoredBoxes d hC) with
      ⟨p, hp, hCp⟩
    have hp' := (isSetBracketingCover_iff.mp hℬ).1 p hp
    rcases mem_anchoredBoxes_iff.mp hC with ⟨w, hw, rfl⟩
    refine ⟨φ p, Finset.mem_image_of_mem φ hp, mem_setSystemBracket_iff.mpr ⟨hC, ?_⟩⟩
    dsimp only [φ]; split_ifs with h
    · exact ⟨anchorLeft_subset_anchoredBox hp'.left_mem (mem_setSystemBracket_iff.mp hCp).2.1,
        (mem_setSystemBracket_iff.mp hCp).2.2⟩
    · have hemp : ¬ (anchoredBox w).Nonempty := fun hne ↦
        h ⟨w, hw, hne, (mem_setSystemBracket_iff.mp hCp).2.1,
          (mem_setSystemBracket_iff.mp hCp).2.2⟩
      exact ⟨by rw [anchoredBox_zero (pos_of_not_nonempty_axisBox hemp)]; exact Set.empty_subset _,
        by rw [Set.not_nonempty_iff_eq_empty.mp hemp]; exact Set.empty_subset _⟩

/-- Every finite $\delta$-bracketing cover of unanchored boxes $\mathcal{R}_d$ yields a finite
corner-space $\delta$-bracketing cover of $[0, 1]^d$ of cardinality at most `ℬ.card`. -/
theorem exists_isBracketingCover_of_isSetBracketingCover_unanchoredBoxes {d : ℕ} {δ : ℝ}
    {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))}
    (hℬ : IsSetBracketingCover (unanchoredBoxes d) δ ℬ) :
    ∃ ℬ' : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
      IsBracketingCover d δ ℬ' ∧ ℬ'.card ≤ ℬ.card := by
  obtain ⟨ℬ₁, hℬ₁, hle₁⟩ := exists_isSetBracketingCover_anchoredBoxes_of_unanchoredBoxes hℬ
  obtain ⟨ℬ₂, hℬ₂, hle₂⟩ := exists_isBracketingCover_of_isSetBracketingCover_anchoredBoxes hℬ₁
  exact ⟨ℬ₂, hℬ₂, hle₂.trans hle₁⟩

/-- Given a finite corner-space $(\delta / 2)$-bracketing cover `ℬ` of $[0, 1]^d$, reflection
$x \mapsto \mathbf{1} - x$ produces a finite $\delta$-bracketing cover of unanchored boxes
$\mathcal{R}_d$ of cardinality at most `ℬ.card ^ 2`. -/
theorem exists_isSetBracketingCover_unanchoredBoxes_of_isBracketingCover {d : ℕ} {δ : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} (hℬ : IsBracketingCover d (δ / 2) ℬ) :
    ∃ ℬ' : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ)),
      IsSetBracketingCover (unanchoredBoxes d) δ ℬ' ∧ ℬ'.card ≤ ℬ.card ^ 2 := by
  classical
  let ψ : ((Fin d → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) →
      Set (Fin d → ℝ) × Set (Fin d → ℝ) :=
    fun pq ↦ (Discrepancy.axisBox (1 - pq.1.1) pq.2.1, Discrepancy.axisBox (1 - pq.1.2) pq.2.2)
  refine ⟨(ℬ ×ˢ ℬ).image ψ, isSetBracketingCover_iff.mpr ⟨fun r hr ↦ ?_, fun C hC ↦ ?_⟩,
    Finset.card_image_le.trans <| by rw [Finset.card_product, sq]⟩
  · rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    have hp' := (isBracketingCover_iff.mp hℬ).1 p hp
    have hq' := (isBracketingCover_iff.mp hℬ).1 q hq
    have ha := one_sub_mem_closedUnitCube hp'.right_mem_closedUnitCube
    have hb := one_sub_mem_closedUnitCube hp'.left_mem_closedUnitCube
    have hab : 1 - p.2 ≤ 1 - p.1 := fun i ↦ by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [hp'.le i]
    refine isSetDeltaBracket_iff.mpr
      ⟨⟨1 - p.1, hb, q.1, hq'.left_mem_closedUnitCube, rfl⟩,
       ⟨1 - p.2, ha, q.2, hq'.right_mem_closedUnitCube, rfl⟩, axisBox_mono hab hq'.le, ?_⟩
    rw [setBracketWeight_def, volume_real_axisBox_eq_boxVolume, volume_real_axisBox_eq_boxVolume]
    have hsplit := boxVolume_sub_boxVolume_le_bracketWeight_add ha hb hab
      hq'.left_mem_closedUnitCube hq'.right_mem_closedUnitCube hq'.le
    rw [sub_sub_cancel 1 p.1, sub_sub_cancel 1 p.2] at hsplit
    linarith [hp'.weight_le, hq'.weight_le]
  · rcases mem_unanchoredBoxes_iff.mp hC with ⟨u, hu, v, hv, rfl⟩
    rcases Set.mem_iUnion₂.mp ((isBracketingCover_iff.mp hℬ).2 (one_sub_mem_closedUnitCube hu)) with
      ⟨p, hp, hup⟩
    rcases Set.mem_iUnion₂.mp ((isBracketingCover_iff.mp hℬ).2 hv) with ⟨q, hq, hvq⟩
    have hup' := mem_closedBox_iff_forall.mp hup; have hvq' := mem_closedBox_iff.mp hvq
    exact ⟨ψ (p, q), Finset.mem_image_of_mem ψ (Finset.mem_product.mpr ⟨hp, hq⟩),
      mem_setSystemBracket_iff.mpr ⟨hC,
        axisBox_mono (fun i ↦ by
          have hi := (hup' i).1; simp only [Pi.sub_apply, Pi.one_apply] at hi ⊢; linarith) hvq'.1,
        axisBox_mono (fun i ↦ by
          have hi := (hup' i).2; simp only [Pi.sub_apply, Pi.one_apply] at hi ⊢; linarith) hvq'.2⟩⟩

/-- Lower bound $N_{[\,]}(\mathcal{C}_d, \delta) \le N_{[\,]}(\mathcal{R}_d, \delta)$ in `ℕ∞`,
unconditionally for all $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem setBracketingNumber_anchoredBoxes_le_unanchoredBoxes (d : ℕ) (δ : ℝ) :
    setBracketingNumber (anchoredBoxes d) δ ≤ setBracketingNumber (unanchoredBoxes d) δ := by
  rw [setBracketingNumber_def (unanchoredBoxes d) δ]
  refine le_sInf fun n ⟨_, hm, ℬ, hℬ, hcard⟩ ↦ ?_
  obtain ⟨ℬ', hℬ', hle⟩ := exists_isSetBracketingCover_anchoredBoxes_of_unanchoredBoxes hℬ
  exact (setBracketingNumber_le_card hℬ').trans (hm ▸ hcard ▸ Nat.cast_le.mpr hle)

/-- Upper bound $N_{[\,]}(\mathcal{R}_d, \delta) \le (N_{[\,]}([0, 1]^d, \delta / 2))^2$ in `ℕ∞`,
unconditionally for all $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem setBracketingNumber_unanchoredBoxes_le_bracketingNumber_sq (d : ℕ) (δ : ℝ) :
    setBracketingNumber (unanchoredBoxes d) δ ≤ (bracketingNumber d (δ / 2)) ^ 2 := by
  by_cases htop : bracketingNumber d (δ / 2) = ⊤
  · rw [htop, sq]; exact le_top
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isBracketingCover_card_eq htop
    obtain ⟨ℬ', hℬ', hle⟩ := exists_isSetBracketingCover_unanchoredBoxes_of_isBracketingCover hℬ
    calc setBracketingNumber (unanchoredBoxes d) δ
        ≤ (ℬ'.card : ℕ∞) := setBracketingNumber_le_card hℬ'
      _ ≤ ((ℬ.card ^ 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
      _ = (ℬ.card : ℕ∞) ^ 2 := by push_cast; rfl
      _ = (bracketingNumber d (δ / 2)) ^ 2 := by rw [hcard]

/-- Upper bound $N_{[\,]}(\mathcal{R}_d, \delta) \le (N_{[\,]}(\mathcal{C}_d, \delta / 2))^2$ in
`ℕ∞`, unconditionally for all $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem setBracketingNumber_unanchoredBoxes_le_sq (d : ℕ) (δ : ℝ) :
    setBracketingNumber (unanchoredBoxes d) δ ≤
      (setBracketingNumber (anchoredBoxes d) (δ / 2)) ^ 2 := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact setBracketingNumber_unanchoredBoxes_le_bracketingNumber_sq d δ

/-- For every `d : ℕ` and `δ > 0`, `setBracketingNumber (unanchoredBoxes d) δ` is finite. -/
theorem setBracketingNumber_unanchoredBoxes_ne_top_of_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    setBracketingNumber (unanchoredBoxes d) δ ≠ ⊤ :=
  ne_top_of_le_ne_top (WithTop.pow_ne_top (bracketingNumber_ne_top_of_pos d (half_pos hδ)))
    (setBracketingNumber_unanchoredBoxes_le_bracketingNumber_sq d δ)
end AnchoredUnanchored

end NumberTheory.BracketingCover
