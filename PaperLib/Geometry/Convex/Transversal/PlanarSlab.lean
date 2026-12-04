module

public import PaperLib.Geometry.Convex.Plank.TarskiBang

import PaperLib.Geometry.Convex.Plank.CubeSlice

/-!
# Twelve-Point Planar Slab Piercing Lemma

Planar piercing theory for compact convex sets and convex bodies in `EuclideanSpace ℝ (Fin 2)`
intersected by closed planks with preconnected complement (`IsPreconnected (P.closedSet \ K)`):

- **Slab normalization**: every planar convex body attains its minimal width at a unit vector
  (`Convex.exists_unit_minimalWidth_attained`) and maps isometrically into
  `{x | |x 1| ≤ K.minimalWidth / 2}` meeting `{x | x 1 = ±K.minimalWidth / 2}` and `{x | x 1 = 0}`
  (`Convex.exists_slab_isometry_of_minimalWidth`).
- **Twelve-Point Slab Piercing Lemma**: proved for normalized horizontal boxes
  (`Convex.exists_finset_pierce_plank_of_box`), arbitrary bodies of positive minimal width
  (`Convex.exists_finset_pierce_plank_of_minimalWidth_pos`), and zero-width bodies via `≤ 2`
  piercing points (`Convex.exists_finset_pierce_plank_of_minimalWidth_zero`).
- **Witnesses**: unit disk and unit horizontal segment `Convex.unitHorizSeg2`.

## Main declarations

- `Convex.exists_unit_minimalWidth_attained`, `Convex.exists_slab_isometry_of_minimalWidth`.
- `Convex.exists_finset_pierce_plank_of_box`,
  `Convex.exists_finset_pierce_plank_of_minimalWidth_pos`,
  `Convex.exists_finset_pierce_plank_of_minimalWidth_zero`.
- `Convex.unitHorizSeg2`, `Convex.unitHorizSeg2_def`, `Convex.coe_unitHorizSeg2`,
  `Convex.mem_unitHorizSeg2`, `Convex.minimalWidth_unitHorizSeg2`,
  `Convex.witness_pierce_unitBall_finTwo`, `Convex.witness_pierce_unitHorizSeg2`,
  `Convex.not_isPreconnected_midPlank_diff_unitHorizSeg2`.
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Minimal-width attainment and slab normalization -/

private lemma inner_finTwo_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma norm_sq_finTwo_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finTwo_eq]; ring

private lemma abs_coord_le_one_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (i : Fin 2) : |u i| ≤ 1 := by
  have h : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i; rwa [hu, Real.norm_eq_abs] at h

private lemma inner_planarOrthVec_planarOrthVec (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarOrthVec a, planarOrthVec b⟫ = ⟪a, b⟫ := by
  rw [inner_finTwo_eq, inner_finTwo_eq, planarOrthVec_apply_zero, planarOrthVec_apply_zero,
    planarOrthVec_apply_one, planarOrthVec_apply_one]; ring

private noncomputable def unitToSingleOneEquiv (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![⟪x, planarOrthVec u⟫, ⟪x, u⟫]
  invFun y := y 0 • planarOrthVec u + y 1 • u
  map_add' x y := by ext i; fin_cases i <;> simp [inner_add_left]
  map_smul' c x := by ext i; fin_cases i <;> simp [inner_smul_left]
  left_inv x := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_finTwo_eq, hu, one_pow]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, inner_finTwo_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      planarOrthVec_apply_zero, planarOrthVec_apply_one]
    · linear_combination (x 0) * hsq
    · linear_combination (x 1) * hsq
  right_inv y := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, inner_add_left, inner_smul_left, hu]
  norm_map' x := by
    change ‖WithLp.toLp 2 ![⟪x, planarOrthVec u⟫, ⟪x, u⟫]‖ = ‖x‖
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_finTwo_eq, hu, one_pow]
    have hnorm : ‖WithLp.toLp 2 ![⟪x, planarOrthVec u⟫, ⟪x, u⟫]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_finTwo_eq, norm_sq_finTwo_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_finTwo_eq,
        planarOrthVec_apply_zero, planarOrthVec_apply_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![⟪x, planarOrthVec u⟫, ⟪x, u⟫]), norm_nonneg x]

/-- Every planar convex body `K` attains its minimal width at some unit vector `u₀`
(`‖u₀‖ = 1` and `K.innerSupportFun u₀ + K.innerSupportFun (-u₀) = K.minimalWidth`). -/
theorem exists_unit_minimalWidth_attained (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2),
      ‖u₀‖ = 1 ∧ K.innerSupportFun u₀ + K.innerSupportFun (-u₀) = K.minimalWidth := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ K.innerSupportFun u + K.innerSupportFun (-u)
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin 2)))),
      K.sSup_norm_image_nonneg⟩ K.supportFun :=
    LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact K.abs_supportFun_sub_le f g
  have hcont_inner : Continuous K.innerSupportFun := by
    rw [show K.innerSupportFun = fun u ↦ K.supportFun (InnerProductSpace.toDual ℝ _ u) from
      funext K.innerSupportFun_eq_supportFun_toDual]
    exact hlip.continuous.comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous
  have hcont : Continuous φ := hcont_inner.add (hcont_inner.comp continuous_neg)
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨EuclideanSpace.single 1 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; norm_num⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hcont.continuousOn
  have hmin_eq : φ u₀ = sInf (φ '' Metric.sphere 0 1) :=
    le_antisymm (le_csInf (hS_ne.image φ) fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hu₀_min hv)
      (csInf_le ((isCompact_sphere 0 1).image hcont).bddBelow ⟨u₀, hu₀_mem, rfl⟩)
  exact ⟨u₀, mem_sphere_zero_iff_norm.mp hu₀_mem,
    hmin_eq.trans K.minimalWidth_eq_sInf_innerSupportFun.symm⟩

/-- Every planar convex body `K` can be mapped by a linear isometry equivalence and a translation
into the symmetric horizontal slab `{x | |x 1| ≤ K.minimalWidth / 2}` so that its image meets
both boundary lines `{x | x 1 = ±K.minimalWidth / 2}` and the centerline `{x | x 1 = 0}`. -/
theorem exists_slab_isometry_of_minimalWidth (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ∃ (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2)),
      let K' := (fun x ↦ e x + c) '' (K : Set (EuclideanSpace ℝ (Fin 2)))
      K' ⊆ {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ K.minimalWidth / 2} ∧
        (K' ∩ {x : EuclideanSpace ℝ (Fin 2) | x 1 = K.minimalWidth / 2}).Nonempty ∧
        (K' ∩ {x : EuclideanSpace ℝ (Fin 2) | x 1 = -K.minimalWidth / 2}).Nonempty ∧
        (K' ∩ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}).Nonempty := by
  obtain ⟨u₀, hu₀, hwidth⟩ := exists_unit_minimalWidth_attained K
  let e := unitToSingleOneEquiv u₀ hu₀
  let a := K.innerSupportFun u₀; let b := -K.innerSupportFun (-u₀); let m := (a + b) / 2
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (-m)
  have he1 : ∀ x, (e x + c) 1 = ⟪x, u₀⟫ - m := fun x ↦ by
    rw [PiLp.add_apply, show c 1 = -m by simp [c]]; change ⟪x, u₀⟫ + -m = ⟪x, u₀⟫ - m; ring
  obtain ⟨x_pos, hx_posK, hx_pos⟩ := K.exists_mem_inner_eq_innerSupportFun u₀
  obtain ⟨x_neg, hx_negK, hx_neg⟩ := K.exists_mem_inner_eq_innerSupportFun (-u₀)
  have hx_neg_pos : ⟪x_neg, u₀⟫ = b := by rw [inner_neg_right] at hx_neg; dsimp [b]; linarith
  refine ⟨e, c, ?_, ⟨e x_pos + c, ⟨x_pos, hx_posK, rfl⟩, ?_⟩,
    ⟨e x_neg + c, ⟨x_neg, hx_negK, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; change |(e x + c) 1| ≤ K.minimalWidth / 2
    have hle := K.inner_le_innerSupportFun u₀ hx
    have hneg := K.inner_le_innerSupportFun (-u₀) hx; rw [inner_neg_right] at hneg
    rw [he1, abs_le]; constructor <;> dsimp [a, b, m] at * <;> linarith
  · change (e x_pos + c) 1 = K.minimalWidth / 2; rw [he1, hx_pos]; dsimp [a, b, m]; linarith
  · change (e x_neg + c) 1 = -K.minimalWidth / 2; rw [he1, hx_neg_pos]; dsimp [a, b, m]; linarith
  · let x₀ := (1 / 2 : ℝ) • x_pos + (1 / 2 : ℝ) • x_neg
    refine ⟨e x₀ + c, ⟨x₀, K.convex hx_posK hx_negK (by norm_num) (by norm_num) (by norm_num),
      rfl⟩, ?_⟩
    rw [Set.mem_ofPred_eq, he1, show ⟪x₀, u₀⟫ = m by
      dsimp [x₀, m]; rw [inner_add_left, inner_smul_left, inner_smul_left, hx_pos, hx_neg_pos]
      simp; ring, sub_self]

/-! ### 2. Plank disconnection obstruction and Twelve-Point Box Piercing Lemma -/

private lemma planar_orth_vanish_eq_smul {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hw : ⟪w, planarOrthVec v⟫ = 0) : ∃ s : ℝ, w = s • v := by
  have hnorm_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_finTwo_eq v).symm
  have hperp : w 1 * v 0 - w 0 * v 1 = 0 := by
    rw [inner_finTwo_eq, planarOrthVec_apply_zero, planarOrthVec_apply_one] at hw; linarith
  refine ⟨⟪w, v⟫ / ‖v‖ ^ 2, ?_⟩
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, inner_finTwo_eq]
  · rw [div_mul_eq_mul_div, eq_div_iff hnorm_sq.ne', ← hsq]; linear_combination -(v 1) * hperp
  · rw [div_mul_eq_mul_div, eq_div_iff hnorm_sq.ne', ← hsq]; linear_combination (v 0) * hperp

private lemma eq_convex_combo_of_snd_zero {pL pR z : EuclideanSpace ℝ (Fin 2)}
    (hpL1 : pL 1 = 0) (hpR1 : pR 1 = 0) (hz1 : z 1 = 0) (hL : pL 0 ≤ z 0) (hR : z 0 ≤ pR 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, z = (1 - s) • pL + s • pR := by
  let s : ℝ := if pL 0 = pR 0 then 0 else (z 0 - pL 0) / (pR 0 - pL 0)
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    dsimp [s]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hd : 0 < pR 0 - pL 0 := sub_pos.mpr (lt_of_le_of_ne (hL.trans hR) h)
      exact ⟨div_nonneg (sub_nonneg.mpr hL) hd.le, (div_le_one hd).mpr (by linarith)⟩
  refine ⟨s, hs, ?_⟩
  ext i; fin_cases i
  · change z 0 = (1 - s) * pL 0 + s * pR 0; dsimp [s]; split_ifs with h
    · linarith
    · have hne : pR 0 - pL 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h); field_simp [hne]; ring
  · change z 1 = (1 - s) * pL 1 + s * pR 1; rw [hz1, hpL1, hpR1]; ring

private lemma lt_inner_convex_combo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u a b : E} {M s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : M < ⟪a, u⟫) (hb : M < ⟪b, u⟫) :
    M < ⟪(1 - s) • a + s • b, u⟫ := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simpa using ha
  · have h1 : (1 - s) * M ≤ (1 - s) * ⟪a, u⟫ := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hs1)
    have h2 : s * M < s * ⟪b, u⟫ := mul_lt_mul_of_pos_left hb hs_pos
    linarith only [h1, h2, show (1 - s) * M + s * M = M by ring]

private lemma not_mem_plank_cross_of_isPreconnected
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_bdd : Bornology.IsBounded K) (hK_conv : Convex ℝ K)
    {P : Plank (EuclideanSpace ℝ (Fin 2))} (hconn : IsPreconnected (P.closedSet \ K))
    {q₁ q₂ : EuclideanSpace ℝ (Fin 2)} (hq₁K : q₁ ∈ K) (hq₂K : q₂ ∈ K)
    (hq₁ : ⟪q₁, P.unitNormal⟫ ≤ P.shift - P.width / 2)
    (hq₂ : P.shift + P.width / 2 ≤ ⟪q₂, P.unitNormal⟫) : False := by
  have hq_lt : ⟪q₁, P.unitNormal⟫ < ⟪q₂, P.unitNormal⟫ := by linarith [P.width_pos]
  have hv_ne : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hq_lt; exact lt_irrefl _ hq_lt
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x - q₁, planarOrthVec (q₂ - q₁)⟫
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).inner continuous_const
  have hφ_ne : ∀ x ∈ P.closedSet \ K, φ x ≠ 0 := fun x ⟨hxP, hxK⟩ hφ0 ↦ by
    obtain ⟨s, hs⟩ := planar_orth_vanish_eq_smul hv_ne hφ0
    have hx_eq : x = (1 - s) • q₁ + s • q₂ := by
      rw [show x = q₁ + s • (q₂ - q₁) by rw [← hs]; abel]; module
    have hinner : ⟪x, P.unitNormal⟫ = ⟪q₁, P.unitNormal⟫ +
        s * (⟪q₂, P.unitNormal⟫ - ⟪q₁, P.unitNormal⟫) := by
      rw [hx_eq, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]; ring
    have hx_bounds := abs_le.mp ((Plank.mem_closedSet_iff P x).mp hxP)
    have hdiff_pos : 0 < ⟪q₂, P.unitNormal⟫ - ⟪q₁, P.unitNormal⟫ := sub_pos.mpr hq_lt
    exact hxK (hK_conv.segment_subset hq₁K hq₂K (hx_eq ▸ ⟨1 - s, s,
      sub_nonneg.mpr (by nlinarith only [hq₂, hx_bounds.2, hinner, hdiff_pos]),
      by nlinarith only [hq₁, hx_bounds.1, hinner, hdiff_pos], by ring, rfl⟩))
  obtain ⟨C, hC⟩ := hK_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let p₀ := P.shift • P.unitNormal; let v_perp := planarOrthVec P.unitNormal
  let δ := ⟪q₂ - q₁, P.unitNormal⟫
  have hδ_pos : 0 < δ := by dsimp [δ]; rw [inner_sub_left]; exact sub_pos.mpr hq_lt
  let R : ℝ := max C 0 + ‖p₀‖ + (|φ p₀| + 1) / δ + 1
  have hR_pos : 0 < R := by positivity
  have hR_bound : C < R - ‖p₀‖ := by
    linarith [le_max_left C 0, show 0 ≤ (|φ p₀| + 1) / δ by positivity]
  have hR_δ : |φ p₀| < R * δ := by
    have h : (|φ p₀| + 1) / δ < R := by linarith [le_max_right C 0, norm_nonneg p₀]
    linarith [(div_lt_iff₀ hδ_pos).mp h]
  have hmem_plank : ∀ t : ℝ, p₀ + t • v_perp ∈ P.closedSet := fun t ↦ by
    rw [Plank.mem_closedSet_iff, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, P.norm_unitNormal,
      one_pow, mul_one, show ⟪v_perp, P.unitNormal⟫ = 0 from inner_planarOrthVec_left _,
      mul_zero, add_zero, sub_self, abs_zero]
    exact (half_pos P.width_pos).le
  have hnot_K : ∀ t : ℝ, C < |t| - ‖p₀‖ → p₀ + t • v_perp ∉ K := fun t ht hmem ↦ by
    have hball : ‖p₀ + t • v_perp‖ ≤ C := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hC hmem
    have h1 : ‖t • v_perp‖ ≤ ‖p₀ + t • v_perp‖ + ‖p₀‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (p₀ + t • v_perp) p₀
    simp only [norm_smul, Real.norm_eq_abs, v_perp, norm_planarOrthVec, P.norm_unitNormal,
      mul_one] at h1; linarith
  have hφ_shift : ∀ t : ℝ, φ (p₀ + t • v_perp) = φ p₀ + t * δ := fun t ↦ by
    dsimp [φ, v_perp, δ]
    rw [show p₀ + t • planarOrthVec P.unitNormal - q₁ = (p₀ - q₁) + t • planarOrthVec P.unitNormal
      by abel, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_planarOrthVec_planarOrthVec, real_inner_comm (q₂ - q₁)]
  rcases hconn.subset_or_subset (isOpen_lt hφ_cont continuous_const)
      (isOpen_lt continuous_const hφ_cont)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp at h1 h2; linarith)
      (fun x hx ↦ lt_or_gt_of_ne (hφ_ne x hx)) with hsub₁ | hsub₂
  · have hpos := hsub₁ ⟨hmem_plank R, hnot_K R (by rwa [abs_of_pos hR_pos])⟩
    dsimp at hpos; rw [hφ_shift] at hpos; linarith [neg_abs_le (φ p₀)]
  · have hneg := hsub₂ ⟨hmem_plank (-R), hnot_K (-R) (by rwa [abs_neg, abs_of_pos hR_pos])⟩
    dsimp at hneg; rw [hφ_shift] at hneg; linarith [le_abs_self (φ p₀)]

private lemma contradiction_of_convex_combo_above
    {P : Plank (EuclideanSpace ℝ (Fin 2))} (hPw : 1 ≤ P.width)
    {p₁ p₂ w₀ : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw₀ : w₀ = (1 - s) • p₁ + s • p₂) (hw₀_le : ⟪w₀, P.unitNormal⟫ ≤ P.shift + P.width / 2)
    (hp₁_not : p₁ ∉ P.closedSet) (hp₂_not : p₂ ∉ P.closedSet)
    (hp₁_gt : P.shift + P.width / 2 - 1 < ⟪p₁, P.unitNormal⟫)
    (hp₂_gt : P.shift + P.width / 2 - 1 < ⟪p₂, P.unitNormal⟫) : False := by
  have hgt : ∀ p, p ∉ P.closedSet → P.shift + P.width / 2 - 1 < ⟪p, P.unitNormal⟫ →
      P.shift + P.width / 2 < ⟪p, P.unitNormal⟫ := fun p hp hlo ↦ by
    rw [Plank.mem_closedSet_iff, not_le, lt_abs] at hp; rcases hp with h | h <;> linarith
  have hlt := lt_inner_convex_combo hs0 hs1 (hgt p₁ hp₁_not hp₁_gt) (hgt p₂ hp₂_not hp₂_gt)
  rw [← hw₀] at hlt; linarith only [hw₀_le, hlt]

private lemma box_pierce_upper_contradiction
    {P : Plank (EuclideanSpace ℝ (Fin 2))} (hPw : 1 ≤ P.width)
    {p_a p_b z : EuclideanSpace ℝ (Fin 2)} {s σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hpa_sgn : 0 ≤ σ * p_a 1) (hpa_abs : |p_a 1| ≤ 1 / 2)
    (hpb_sgn : 0 ≤ σ * p_b 1) (hpb_abs : |p_b 1| ≤ 1 / 2)
    (hz_le : ⟪z, P.unitNormal⟫ ≤ P.shift + P.width / 2)
    (hz_sgn : 0 < σ * z 1) (hz_abs : |z 1| ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hz0 : z 0 = (1 - s) * p_a 0 + s * p_b 0)
    (hpa_gt : P.shift + P.width / 2 < ⟪p_a, P.unitNormal⟫)
    (hpb_gt : P.shift + P.width / 2 < ⟪p_b, P.unitNormal⟫) (hsu_neg : σ * P.unitNormal 1 < 0)
    (hpa_not : WithLp.toLp 2 ![p_a 0, σ / 2] ∉ P.closedSet)
    (hpb_not : WithLp.toLp 2 ![p_b 0, σ / 2] ∉ P.closedSet) : False := by
  have habs_le : ∀ y : ℝ, |y| ≤ 1 / 2 → σ * y ≤ 1 / 2 := fun y hy ↦ by
    rcases hσ with rfl | rfl <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]
  have hu1_lo : -1 ≤ σ * P.unitNormal 1 := by
    have h1 := abs_le.mp (abs_coord_le_one_of_norm_eq_one P.norm_unitNormal 1)
    rcases hσ with rfl | rfl <;> linarith [h1.1, h1.2]
  have hdiff_pt : ∀ q : EuclideanSpace ℝ (Fin 2),
      ⟪WithLp.toLp 2 ![q 0, σ / 2] - q, P.unitNormal⟫ = (1 / 2 - σ * q 1) * (σ * P.unitNormal 1) :=
    fun q ↦ by
      rw [inner_finTwo_eq]; simp only [PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, zero_mul, zero_add]; rcases hσ with rfl | rfl <;> ring
  let w₀ : EuclideanSpace ℝ (Fin 2) :=
    (1 - s) • WithLp.toLp 2 ![p_a 0, σ / 2] + s • WithLp.toLp 2 ![p_b 0, σ / 2]
  have hw₀_eq : w₀ = WithLp.toLp 2 ![z 0, σ / 2] := by
    ext i; fin_cases i
    · exact hz0.symm
    · change (1 - s) * (σ / 2) + s * (σ / 2) = σ / 2; ring
  have hw₀_le : ⟪w₀, P.unitNormal⟫ ≤ P.shift + P.width / 2 := by
    have hnp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (habs_le _ hz_abs)) hsu_neg.le
    have hdiff := hw₀_eq ▸ hdiff_pt z; rw [inner_sub_left] at hdiff
    linarith only [hz_le, hdiff, hnp]
  have hpt_gt : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ σ * q 1 → |q 1| ≤ 1 / 2 →
      P.shift + P.width / 2 < ⟪q, P.unitNormal⟫ →
      P.shift + P.width / 2 - 1 < ⟪WithLp.toLp 2 ![q 0, σ / 2], P.unitNormal⟫ :=
    fun q hqsgn hqabs hqgt ↦ by
      have hge : -(1 / 2 : ℝ) ≤ (1 / 2 - σ * q 1) * (σ * P.unitNormal 1) := by
        nlinarith only [sub_nonneg.mpr (habs_le _ hqabs),
          show 1 / 2 - σ * q 1 ≤ 1 / 2 by linarith only [hqsgn], hu1_lo, hsu_neg]
      have hdiff := hdiff_pt q; rw [inner_sub_left] at hdiff; linarith only [hqgt, hdiff, hge]
  exact contradiction_of_convex_combo_above hPw hs0 hs1 rfl hw₀_le hpa_not hpb_not
    (hpt_gt p_a hpa_sgn hpa_abs hpa_gt) (hpt_gt p_b hpb_sgn hpb_abs hpb_gt)

private lemma box_pierce_wing_of_no_cross
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_conv : Convex ℝ K)
    (hK_slab : K ⊆ {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1 / 2})
    {P : Plank (EuclideanSpace ℝ (Fin 2))} (hPw : 1 ≤ P.width)
    {p_out p_axis z : EuclideanSpace ℝ (Fin 2)} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hp_outK : p_out ∈ K) (hp_axis1 : p_axis 1 = 0) (hzK : z ∈ K)
    (hz_le : ⟪z, P.unitNormal⟫ ≤ P.shift + P.width / 2) (hz_sgn : 0 < σ * z 1)
    (h_ord : p_out 0 ≤ z 0 ∧ z 0 < p_axis 0 ∨ p_axis 0 < z 0 ∧ z 0 ≤ p_out 0)
    (hno_cross : ∀ q ∈ K, q 1 = 0 → ∀ t ∈ Icc (0 : ℝ) 1, q 0 ≠ (1 - t) * p_out 0 + t * z 0)
    (hp_out_gt : P.shift + P.width / 2 < ⟪p_out, P.unitNormal⟫)
    (hp_axis_gt : P.shift + P.width / 2 < ⟪p_axis, P.unitNormal⟫)
    (h_out_zero_not : WithLp.toLp 2 ![p_out 0, 0] ∉ P.closedSet)
    (h_out_sig_not : WithLp.toLp 2 ![p_out 0, if 0 ≤ p_out 1 then 1 / 2 else -1 / 2] ∉ P.closedSet)
    (h_axis_not : p_axis ∉ P.closedSet)
    (h_axis_half_not : WithLp.toLp 2 ![p_axis 0, σ / 2] ∉ P.closedSet) : False := by
  have hp_out_sgn : 0 < σ * p_out 1 := by
    by_contra hle; push Not at hle
    have hdenom : 0 < σ * z 1 - σ * p_out 1 := sub_pos.mpr (lt_of_le_of_lt hle hz_sgn)
    have hne : z 1 - p_out 1 ≠ 0 := fun h ↦ by
      have : σ * z 1 - σ * p_out 1 = σ * (z 1 - p_out 1) := by ring
      rw [h, mul_zero] at this; linarith
    let t : ℝ := (-p_out 1) / (z 1 - p_out 1)
    have ht_eq : t = (-σ * p_out 1) / (σ * z 1 - σ * p_out 1) := by
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      dsimp [t]; field_simp [hσ_ne, hne]
    have ht0 : 0 ≤ t := by rw [ht_eq]; exact div_nonneg (by linarith) hdenom.le
    have ht1 : t ≤ 1 := by rw [ht_eq, div_le_one hdenom]; linarith
    let q : EuclideanSpace ℝ (Fin 2) := (1 - t) • p_out + t • z
    have hq1 : q 1 = 0 := by
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]; field_simp [hne]; ring
    exact hno_cross q (hK_conv hp_outK hzK (sub_nonneg.mpr ht1) ht0 (by ring)) hq1 t
      ⟨ht0, ht1⟩ rfl
  have h_out_half_not : WithLp.toLp 2 ![p_out 0, σ / 2] ∉ P.closedSet := by
    have hif : (if 0 ≤ p_out 1 then (1 / 2 : ℝ) else -1 / 2) = σ / 2 := by
      rcases hσ with rfl | rfl
      · simp [show 0 ≤ p_out 1 by linarith]
      · simp [show ¬ (0 ≤ p_out 1) by linarith]
    rw [← hif]; exact h_out_sig_not
  let s : ℝ := (z 0 - p_out 0) / (p_axis 0 - p_out 0)
  have hpa_ne : p_axis 0 - p_out 0 ≠ 0 := by rcases h_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hs01 : 0 ≤ s ∧ s < 1 := by
    rcases h_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_lt_iff_of_neg (by linarith)).mpr (by linarith)⟩
  have hz0 : z 0 = (1 - s) * p_out 0 + s * p_axis 0 := by dsimp [s]; field_simp [hpa_ne]; ring
  have hprod_neg : (z 1 - ((1 - s) • p_out + s • p_axis) 1) * P.unitNormal 1 < 0 := by
    have hdiff : ⟪z - ((1 - s) • p_out + s • p_axis), P.unitNormal⟫ < 0 := by
      have hlt := lt_inner_convex_combo hs01.1 hs01.2.le hp_out_gt hp_axis_gt
      rw [inner_sub_left]; linarith only [hz_le, hlt]
    have hc0 : ((1 - s) • p_out + s • p_axis) 0 = z 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact hz0.symm
    rw [inner_finTwo_eq] at hdiff
    simp only [PiLp.sub_apply, hc0, sub_self, zero_mul, zero_add] at hdiff; exact hdiff
  have hsu_ne : σ * P.unitNormal 1 ≠ 0 := fun h ↦ by
    have hu1 : P.unitNormal 1 = 0 := by rcases hσ with rfl | rfl <;> linarith
    rw [hu1, mul_zero] at hprod_neg; exact lt_irrefl 0 hprod_neg
  rcases lt_or_gt_of_ne hsu_ne with hsu_neg | hsu_pos
  · exact box_pierce_upper_contradiction hPw hσ hp_out_sgn.le (hK_slab hp_outK)
      (by rw [hp_axis1, mul_zero]) (by rw [hp_axis1, abs_zero]; norm_num) hz_le hz_sgn
      (hK_slab hzK) hs01.1 hs01.2.le hz0 hp_out_gt hp_axis_gt hsu_neg h_out_half_not h_axis_half_not
  · have hu1_hi : σ * P.unitNormal 1 ≤ 1 := by
      have h1 := abs_le.mp (abs_coord_le_one_of_norm_eq_one P.norm_unitNormal 1)
      rcases hσ with rfl | rfl <;> linarith [h1.1, h1.2]
    have hsp_le : σ * p_out 1 ≤ 1 / 2 := by
      have h1 := abs_le.mp (show |p_out 1| ≤ 1 / 2 from hK_slab hp_outK)
      rcases hσ with rfl | rfl <;> linarith [h1.1, h1.2]
    have hdiff_zero : ∀ q : EuclideanSpace ℝ (Fin 2),
        ⟪WithLp.toLp 2 ![q 0, 0] - q, P.unitNormal⟫ = -(σ * q 1) * (σ * P.unitNormal 1) :=
      fun q ↦ by
        rw [inner_finTwo_eq]; simp only [PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_self, zero_mul, zero_sub, zero_add]
        rcases hσ with rfl | rfl <;> ring
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p_out 0, 0]
    let w₀ : EuclideanSpace ℝ (Fin 2) := (1 - s) • p₁ + s • p_axis
    have hw₀_eq : w₀ = WithLp.toLp 2 ![z 0, 0] := by
      ext i; fin_cases i
      · exact hz0.symm
      · simp [w₀, p₁, hp_axis1]
    have hw₀_le : ⟪w₀, P.unitNormal⟫ ≤ P.shift + P.width / 2 := by
      have hdiff := hw₀_eq ▸ hdiff_zero z; rw [inner_sub_left] at hdiff
      linarith only [hz_le, hdiff, show -(σ * z 1) * (σ * P.unitNormal 1) < 0 by
        nlinarith only [hz_sgn, hsu_pos]]
    have hp₁_gt : P.shift + P.width / 2 - 1 < ⟪p₁, P.unitNormal⟫ := by
      have hdiff := hdiff_zero p_out; rw [inner_sub_left] at hdiff
      linarith only [hp_out_gt, hdiff, show -(1 / 2 : ℝ) ≤ -(σ * p_out 1) * (σ * P.unitNormal 1) by
        nlinarith only [hp_out_sgn, hsp_le, hsu_pos, hu1_hi]]
    exact contradiction_of_convex_combo_above hPw hs01.1 hs01.2.le rfl hw₀_le
      h_out_zero_not h_axis_not hp₁_gt (by linarith)

private noncomputable def boxPierceSet (pL pR b d : EuclideanSpace ℝ (Fin 2)) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact ([ pL, pR, WithLp.toLp 2 ![pL 0, 1 / 2], WithLp.toLp 2 ![pR 0, 1 / 2],
      WithLp.toLp 2 ![pL 0, -1 / 2], WithLp.toLp 2 ![pR 0, -1 / 2],
      b, WithLp.toLp 2 ![b 0, 0], WithLp.toLp 2 ![b 0, if 0 ≤ b 1 then 1 / 2 else -1 / 2],
      d, WithLp.toLp 2 ![d 0, 0], WithLp.toLp 2 ![d 0, if 0 ≤ d 1 then 1 / 2 else -1 / 2] ] :
    List (EuclideanSpace ℝ (Fin 2))).toFinset

private lemma box_pierce_oriented
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_slab : K ⊆ {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1 / 2})
    {pL pR b d : EuclideanSpace ℝ (Fin 2)}
    (hpLK : pL ∈ K) (hpL1 : pL 1 = 0) (hpRK : pR ∈ K) (hpR1 : pR 1 = 0)
    (hpL_min : ∀ x ∈ K, x 1 = 0 → pL 0 ≤ x 0) (hpR_max : ∀ x ∈ K, x 1 = 0 → x 0 ≤ pR 0)
    (hbK : b ∈ K) (hb_min : ∀ x ∈ K, b 0 ≤ x 0) (hdK : d ∈ K) (hd_max : ∀ x ∈ K, x 0 ≤ d 0)
    (Q : Plank (EuclideanSpace ℝ (Fin 2))) (hQw : 1 ≤ Q.width)
    (hQK : (Q.closedSet ∩ K).Nonempty) (hQconn : IsPreconnected (Q.closedSet \ K))
    (hpL_hi : Q.shift + Q.width / 2 < ⟪pL, Q.unitNormal⟫)
    (hQdisj : ∀ p ∈ boxPierceSet pL pR b d, p ∉ Q.closedSet) : False := by
  classical
  have hK_above : ∀ q ∈ K, Q.shift - Q.width / 2 < ⟪q, Q.unitNormal⟫ := fun q hqK ↦ by
    by_contra hle; push Not at hle
    exact not_mem_plank_cross_of_isPreconnected hK_cpt.isBounded hK_conv hQconn hqK hpLK hle
      hpL_hi.le
  have hTK_above : ∀ q ∈ K, q ∈ boxPierceSet pL pR b d →
      Q.shift + Q.width / 2 < ⟪q, Q.unitNormal⟫ := fun q hqK hqT ↦ by
    have hlo := hK_above q hqK; have hnot := hQdisj q hqT
    rw [Plank.mem_closedSet_iff, not_le, lt_abs] at hnot; rcases hnot with h | h <;> linarith
  have hpLT : pL ∈ boxPierceSet pL pR b d := by simp [boxPierceSet]
  have hpRT : pR ∈ boxPierceSet pL pR b d := by simp [boxPierceSet]
  have hpL_gt := hTK_above pL hpLK hpLT; have hpR_gt := hTK_above pR hpRK hpRT
  have hb_gt := hTK_above b hbK (by simp [boxPierceSet])
  have hd_gt := hTK_above d hdK (by simp [boxPierceSet])
  obtain ⟨z, hzQ, hzK⟩ := hQK
  have hz_le : ⟪z, Q.unitNormal⟫ ≤ Q.shift + Q.width / 2 :=
    (abs_le.mp ((Plank.mem_closedSet_iff Q z).mp hzQ)).2 |> fun h ↦ by linarith only [h]
  have hz1_ne : z 1 ≠ 0 := fun hz1 ↦ by
    obtain ⟨s, ⟨hs0, hs1⟩, hz_eq⟩ := eq_convex_combo_of_snd_zero hpL1 hpR1 hz1
      (hpL_min z hzK hz1) (hpR_max z hzK hz1)
    linarith only [hz_le, hz_eq ▸ lt_inner_convex_combo hs0 hs1 hpL_gt hpR_gt]
  have hrun : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 0 < σ * z 1 →
      WithLp.toLp 2 ![pL 0, σ / 2] ∈ boxPierceSet pL pR b d →
      WithLp.toLp 2 ![pR 0, σ / 2] ∈ boxPierceSet pL pR b d → False :=
    fun σ hσ hz_sgn hLT hRT ↦ by
      by_cases hL : z 0 < pL 0
      · exact box_pierce_wing_of_no_cross hK_conv hK_slab hQw hσ hbK hpL1 hzK hz_le hz_sgn
          (Or.inl ⟨hb_min z hzK, hL⟩) (fun q hqK hq1 t ⟨_, ht1⟩ heq ↦ by
            have h2 : (1 - t) * b 0 + t * z 0 ≤ z 0 := by
              have hb := hb_min z hzK; nlinarith only [hb, ht1]
            linarith only [hL, hpL_min q hqK hq1, h2, heq])
          hb_gt hpL_gt (hQdisj _ (by simp [boxPierceSet]))
          (hQdisj _ (by simp [boxPierceSet])) (hQdisj _ hpLT) (hQdisj _ hLT)
      · push Not at hL
        by_cases hR : z 0 ≤ pR 0
        · let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z 0, 0]
          obtain ⟨s, ⟨hs0, hs1⟩, hz₀_eq⟩ :=
            eq_convex_combo_of_snd_zero (z := z₀) hpL1 hpR1 rfl hL hR
          have hsu_neg : σ * Q.unitNormal 1 < 0 := by
            have hdiff : ⟪z - z₀, Q.unitNormal⟫ < 0 := by
              rw [inner_sub_left]
              linarith only [hz_le, hz₀_eq ▸ lt_inner_convex_combo hs0 hs1 hpL_gt hpR_gt]
            rw [inner_finTwo_eq] at hdiff; simp only [z₀, PiLp.sub_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, sub_self, zero_mul, sub_zero, zero_add] at hdiff
            rcases hσ with rfl | rfl <;> nlinarith only [hz_sgn, hdiff]
          have hz0_eq : z 0 = (1 - s) * pL 0 + s * pR 0 := by
            simpa [z₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz₀_eq
          exact box_pierce_upper_contradiction hQw hσ (by rw [hpL1, mul_zero]) (hK_slab hpLK)
            (by rw [hpR1, mul_zero]) (hK_slab hpRK) hz_le hz_sgn (hK_slab hzK) hs0 hs1 hz0_eq
            hpL_gt hpR_gt hsu_neg (hQdisj _ hLT) (hQdisj _ hRT)
        · push Not at hR
          exact box_pierce_wing_of_no_cross hK_conv hK_slab hQw hσ hdK hpR1 hzK hz_le hz_sgn
            (Or.inr ⟨hR, hd_max z hzK⟩) (fun q hqK hq1 t ⟨_, ht1⟩ heq ↦ by
              have h2 : z 0 ≤ (1 - t) * d 0 + t * z 0 := by
                have hd := hd_max z hzK; nlinarith only [hd, ht1]
              linarith only [hR, hpR_max q hqK hq1, h2, heq])
            hd_gt hpR_gt (hQdisj _ (by simp [boxPierceSet]))
            (hQdisj _ (by simp [boxPierceSet])) (hQdisj _ hpRT) (hQdisj _ hRT)
  rcases lt_or_gt_of_ne hz1_ne with hz1_neg | hz1_pos
  · exact hrun (-1) (Or.inr rfl) (by linarith only [hz1_neg]) (by simp [boxPierceSet])
      (by simp [boxPierceSet])
  · exact hrun 1 (Or.inl rfl) (by linarith only [hz1_pos]) (by simp [boxPierceSet])
      (by simp [boxPierceSet])

/-- **Twelve-Point Planar Slab Piercing Lemma** (normalized horizontal box): if `K` is a compact
convex set in `EuclideanSpace ℝ (Fin 2)` contained in `{x | |x 1| ≤ 1 / 2}` and meeting
`{x | x 1 = 0}`, then there exists a finite set `T` of at most `12` points, each within distance
`1 / 2` of `K`, such that every closed plank `P` with `1 ≤ P.width`, `(P.closedSet ∩ K).Nonempty`,
and `IsPreconnected (P.closedSet \ K)` intersects `T`. -/
theorem exists_finset_pierce_plank_of_box
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (K ∩ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}).Nonempty)
    (hK_slab : K ⊆ {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1 / 2}) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      T.card ≤ 12 ∧
      (∀ p ∈ T, ∃ q ∈ K, dist p q ≤ 1 / 2) ∧
      ∀ P : Plank (EuclideanSpace ℝ (Fin 2)),
        1 ≤ P.width →
        (P.closedSet ∩ K).Nonempty →
        IsPreconnected (P.closedSet \ K) →
        (P.closedSet ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  classical
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := K ∩ {x | x 1 = 0}
  have hK₀_cpt : IsCompact K₀ :=
    hK_cpt.inter_right (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hcont0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  obtain ⟨pL, hpLK₀, hpL_min⟩ := hK₀_cpt.exists_isMinOn hK_zero hcont0.continuousOn
  obtain ⟨pR, hpRK₀, hpR_max⟩ := hK₀_cpt.exists_isMaxOn hK_zero hcont0.continuousOn
  obtain ⟨b, hbK, hb_min⟩ := hK_cpt.exists_isMinOn ⟨pL, hpLK₀.1⟩ hcont0.continuousOn
  obtain ⟨d, hdK, hd_max⟩ := hK_cpt.exists_isMaxOn ⟨pL, hpLK₀.1⟩ hcont0.continuousOn
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := boxPierceSet pL pR b d
  have hdist_vert : ∀ {q : EuclideanSpace ℝ (Fin 2)} {y : ℝ}, |y - q 1| ≤ 1 / 2 →
      dist (WithLp.toLp 2 ![q 0, y]) q ≤ 1 / 2 := fun {q y} hy ↦ by
    have hsq : ‖WithLp.toLp 2 ![q 0, y] - q‖ ^ 2 = (y - q 1) ^ 2 := by
      rw [norm_sq_finTwo_eq]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]; ring
    have h_abs := abs_le.mp hy
    rw [dist_eq_norm]; nlinarith only [hsq, h_abs.1, h_abs.2,
      norm_nonneg (WithLp.toLp 2 ![q 0, y] - q)]
  have hdist_sig : ∀ {q : EuclideanSpace ℝ (Fin 2)}, q ∈ K →
      |(if 0 ≤ q 1 then (1 / 2 : ℝ) else -1 / 2) - q 1| ≤ 1 / 2 := fun {q} hqK ↦ by
    have hq_abs := abs_le.mp (show |q 1| ≤ 1 / 2 from hK_slab hqK)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨T, List.toFinset_card_le _ |>.trans (by simp), ?_, ?_⟩
  · intro p hp
    simp only [T, boxPierceSet, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨p, hpLK₀.1, by simp⟩
    · exact ⟨p, hpRK₀.1, by simp⟩
    · exact ⟨pL, hpLK₀.1, hdist_vert (by rw [hpLK₀.2]; norm_num)⟩
    · exact ⟨pR, hpRK₀.1, hdist_vert (by rw [hpRK₀.2]; norm_num)⟩
    · exact ⟨pL, hpLK₀.1, hdist_vert (by rw [hpLK₀.2]; norm_num)⟩
    · exact ⟨pR, hpRK₀.1, hdist_vert (by rw [hpRK₀.2]; norm_num)⟩
    · exact ⟨p, hbK, by simp⟩
    · exact ⟨b, hbK, hdist_vert (by simpa using hK_slab hbK)⟩
    · exact ⟨b, hbK, hdist_vert (hdist_sig hbK)⟩
    · exact ⟨p, hdK, by simp⟩
    · exact ⟨d, hdK, hdist_vert (by simpa using hK_slab hdK)⟩
    · exact ⟨d, hdK, hdist_vert (hdist_sig hdK)⟩
  · intro P hPw hPK hconn
    by_contra hnone
    have hdisj : ∀ p ∈ T, p ∉ P.closedSet := fun p hpT hpP ↦ hnone ⟨p, hpP, hpT⟩
    have hpL_not := hdisj pL (by simp [T, boxPierceSet])
    rw [Plank.mem_closedSet_iff, not_le, lt_abs] at hpL_not
    have horient := box_pierce_oriented hK_cpt hK_conv hK_slab hpLK₀.1 hpLK₀.2 hpRK₀.1 hpRK₀.2
      (fun x hx0 hx1 ↦ hpL_min ⟨hx0, hx1⟩) (fun x hx0 hx1 ↦ hpR_max ⟨hx0, hx1⟩)
      hbK (fun x hx ↦ hb_min hx) hdK (fun x hx ↦ hd_max hx)
    rcases hpL_not with hhi | hlo
    · exact horient P hPw hPK hconn (by linarith) hdisj
    · exact horient P.negNormal (by simpa using hPw) (by simpa using hPK) (by simpa using hconn)
        (by simp [Plank.unitNormal_negNormal, Plank.shift_negNormal, Plank.width_negNormal]
            linarith) (by simpa using hdisj)

/-! ### 3. General positive-width and zero-width planar piercing theorems -/

private lemma closedSet_scale_ofUnitNormal (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {r : ℝ} (hr : 0 < r) :
    (Plank.ofUnitNormal P.unitNormal P.norm_unitNormal (r * P.width) (mul_pos hr P.width_pos)
      (r * P.shift)).closedSet = (fun x ↦ r • x) '' P.closedSet := by
  ext y; constructor
  · intro hy
    refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
    simp only [Plank.mem_closedSet_iff, Plank.unitNormal_ofUnitNormal, Plank.width_ofUnitNormal,
      Plank.shift_ofUnitNormal] at hy
    rw [Plank.mem_closedSet_iff, inner_smul_left, RCLike.conj_to_real,
      show r⁻¹ * ⟪y, P.unitNormal⟫ - P.shift = r⁻¹ * (⟪y, P.unitNormal⟫ - r * P.shift) by
        field_simp [hr.ne'], abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    linarith
  · rintro ⟨x, hx, rfl⟩
    rw [Plank.mem_closedSet_iff, Plank.unitNormal_ofUnitNormal, Plank.width_ofUnitNormal,
      Plank.shift_ofUnitNormal, inner_smul_left, RCLike.conj_to_real,
      show r * ⟪x, P.unitNormal⟫ - r * P.shift = r * (⟪x, P.unitNormal⟫ - P.shift) by ring,
      abs_mul, abs_of_pos hr]
    rw [Plank.mem_closedSet_iff] at hx; nlinarith only [hr, hx]

private lemma convex_image_add_linearIsometryEquiv (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ ((fun x ↦ e x + c) '' (K : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [show (fun x ↦ e x + c) '' (K : Set (EuclideanSpace ℝ (Fin 2))) =
      c +ᵥ (e.toLinearMap '' (K : Set (EuclideanSpace ℝ (Fin 2)))) from by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, h ▸ add_comm c (e x)⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h ▸ add_comm (e x) c⟩⟩]
  exact (K.convex.linear_image e.toLinearMap).vadd c

private lemma isPreconnected_image_diff {E : Type*} [TopologicalSpace E]
    {A B C : Set E} {φ ψ : E → E} (hφ : Continuous φ) (hψφ : ∀ x, ψ (φ x) = x)
    (hC : C = φ '' A) (hconn : IsPreconnected (A \ B)) : IsPreconnected (C \ (φ '' B)) := by
  have himg : C \ (φ '' B) = φ '' (A \ B) := by
    rw [hC]; ext y; refine ⟨fun ⟨⟨x, hxA, hx⟩, hyB⟩ ↦ ⟨x, ⟨hxA, fun hxB ↦ hyB ⟨x, hxB, hx⟩⟩, hx⟩,
      fun ⟨x, ⟨hxA, hxB⟩, hx⟩ ↦ ⟨⟨x, hxA, hx⟩, fun ⟨x', hx'B, hxx'⟩ ↦ ?_⟩⟩
    have heq : x' = x := by have := congrArg ψ (hxx'.trans hx.symm); rwa [hψφ, hψφ] at this
    exact hxB (heq ▸ hx'B)
  rw [himg]; exact hconn.image φ hφ.continuousOn

private lemma closedSet_translate_linearIsometryEquiv (P : Plank (EuclideanSpace ℝ (Fin 2)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ((P.mapLinearIsometryEquiv e).translate c).closedSet = (fun x ↦ e x + c) '' P.closedSet := by
  rw [Plank.closedSet_translate, Plank.closedSet_mapLinearIsometryEquiv]
  ext y; exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h ▸ add_comm (e x) c⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, h ▸ add_comm c (e x)⟩⟩

/-- **Twelve-Point Planar Slab Piercing Lemma** (positive minimal width): for any planar convex
body `K` with `0 < K.minimalWidth`, there exists a finset `T` of at most `12` points, each within
distance `K.minimalWidth / 2` of `K`, such that every closed plank `P` with
`K.minimalWidth ≤ P.width`, `(P.closedSet ∩ (K : Set _)).Nonempty`, and
`IsPreconnected (P.closedSet \ (K : Set _))` intersects `T`. -/
theorem exists_finset_pierce_plank_of_minimalWidth_pos
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hK : 0 < K.minimalWidth) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      T.card ≤ 12 ∧
      (∀ p ∈ T, ∃ q ∈ (K : Set (EuclideanSpace ℝ (Fin 2))), dist p q ≤ K.minimalWidth / 2) ∧
      ∀ P : Plank (EuclideanSpace ℝ (Fin 2)),
        K.minimalWidth ≤ P.width →
        (P.closedSet ∩ (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty →
        IsPreconnected (P.closedSet \ (K : Set (EuclideanSpace ℝ (Fin 2)))) →
        (P.closedSet ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  classical
  obtain ⟨e, c, hslab, _, _, hzero⟩ := exists_slab_isometry_of_minimalWidth K
  let r := K.minimalWidth⁻¹; have hr : 0 < r := inv_pos.mpr hK
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ r • (e x + c)
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ e.symm (K.minimalWidth • y - c)
  have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ by
    dsimp [φ, ψ, r]
    rw [smul_smul, mul_inv_cancel₀ hK.ne', one_smul, add_sub_cancel_right, e.symm_apply_apply]
  have hφ_cont : Continuous φ := (e.continuous.add continuous_const).const_smul r
  let K_box : Set (EuclideanSpace ℝ (Fin 2)) := φ '' (K : Set (EuclideanSpace ℝ (Fin 2)))
  have hK_box_conv : Convex ℝ K_box := by
    rw [show K_box = r • ((fun x ↦ e x + c) '' (K : Set (EuclideanSpace ℝ (Fin 2)))) by
      ext y; simp [K_box, φ, Set.mem_smul_set]]
    exact (convex_image_add_linearIsometryEquiv K e c).smul r
  have hK_box_zero : (K_box ∩ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}).Nonempty := by
    rcases hzero with ⟨_, ⟨x, hxK, rfl⟩, hx1⟩
    exact ⟨φ x, ⟨x, hxK, rfl⟩, by change r * (e x + c) 1 = 0; rw [hx1, mul_zero]⟩
  have hK_box_slab : K_box ⊆ {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1 / 2} := by
    rintro _ ⟨x, hxK, rfl⟩; change |(r • (e x + c)) 1| ≤ 1 / 2
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, show r = K.minimalWidth⁻¹ from rfl,
      inv_mul_le_iff₀ hK]
    exact (hslab ⟨x, hxK, rfl⟩).trans_eq (by ring)
  obtain ⟨T_box, hT_card, hT_dist, hT_pierce⟩ := exists_finset_pierce_plank_of_box
    (K.isCompact.image hφ_cont) hK_box_conv hK_box_zero hK_box_slab
  refine ⟨T_box.image ψ, Finset.card_image_le.trans hT_card, ?_, ?_⟩
  · intro p hpT
    rcases Finset.mem_image.mp hpT with ⟨p_box, hp_boxT, rfl⟩
    obtain ⟨q_box, ⟨q, hqK, rfl⟩, hdist⟩ := hT_dist p_box hp_boxT
    have hdiff : ψ p_box - q = e.symm (K.minimalWidth • (p_box - φ q)) := by
      conv_lhs => rw [← hψφ q]
      dsimp [ψ]; rw [← map_sub]; congr 1; module
    refine ⟨q, hqK, ?_⟩
    rw [dist_eq_norm, hdiff, e.symm.norm_map, norm_smul, Real.norm_of_nonneg hK.le, ← dist_eq_norm]
    nlinarith only [hK, hdist]
  · intro P hPw hPK hconn
    let P₁ := (P.mapLinearIsometryEquiv e).translate c
    let P_box := Plank.ofUnitNormal P₁.unitNormal P₁.norm_unitNormal (r * P₁.width)
      (mul_pos hr P₁.width_pos) (r * P₁.shift)
    have hP_box_set : P_box.closedSet = φ '' P.closedSet := by
      rw [closedSet_scale_ofUnitNormal P₁ hr, closedSet_translate_linearIsometryEquiv,
        ← Set.image_comp]; rfl
    have hP_box_w : 1 ≤ P_box.width := by
      rw [Plank.width_ofUnitNormal, show P₁.width = P.width by simp [P₁],
        show r = K.minimalWidth⁻¹ from rfl, one_le_inv_mul₀ hK]; exact hPw
    obtain ⟨p_box, hp_boxP, hp_boxT⟩ := hT_pierce P_box hP_box_w
      (let ⟨x, hxP, hxK⟩ := hPK; ⟨φ x, hP_box_set ▸ ⟨x, hxP, rfl⟩, ⟨x, hxK, rfl⟩⟩)
      (isPreconnected_image_diff hφ_cont hψφ hP_box_set hconn)
    rw [hP_box_set] at hp_boxP; rcases hp_boxP with ⟨x, hxP, hfx⟩
    exact ⟨ψ p_box, by rwa [← hfx, hψφ], Finset.mem_image_of_mem ψ hp_boxT⟩

/-- **Planar Slab Piercing Lemma** (zero minimal width): for any planar convex body `K` with
`K.minimalWidth = 0`, there exists a finset `T ⊆ K` of at most `2` points such that every closed
plank `P` meeting `K` with `IsPreconnected (P.closedSet \ K)` intersects `T`. -/
theorem exists_finset_pierce_plank_of_minimalWidth_zero
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hK : K.minimalWidth = 0) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      T.card ≤ 2 ∧
      (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ P : Plank (EuclideanSpace ℝ (Fin 2)),
        (P.closedSet ∩ (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty →
        IsPreconnected (P.closedSet \ (K : Set (EuclideanSpace ℝ (Fin 2)))) →
        (P.closedSet ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  classical
  obtain ⟨e, c, hslab, _, _, _⟩ := exists_slab_isometry_of_minimalWidth K
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ e x + c
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ e.symm (y - c)
  have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ by simp [φ, ψ]
  have hφ_cont : Continuous φ := e.continuous.add continuous_const
  let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := φ '' (K : Set (EuclideanSpace ℝ (Fin 2)))
  have hK₁_cpt : IsCompact K₁ := K.isCompact.image hφ_cont
  have hK₁_conv : Convex ℝ K₁ := convex_image_add_linearIsometryEquiv K e c
  have hK₁_zero : ∀ y ∈ K₁, y 1 = 0 := fun y hy ↦ by
    have h1 := hslab hy; rw [hK, zero_div] at h1; exact abs_nonpos_iff.mp h1
  obtain ⟨pL, hpLK₁, hpL_min⟩ :=
    hK₁_cpt.exists_isMinOn (K.nonempty.image φ) (PiLp.continuous_apply 2 _ 0).continuousOn
  obtain ⟨pR, hpRK₁, hpR_max⟩ :=
    hK₁_cpt.exists_isMaxOn (K.nonempty.image φ) (PiLp.continuous_apply 2 _ 0).continuousOn
  let T₁ : Finset (EuclideanSpace ℝ (Fin 2)) := {pL, pR}
  refine ⟨T₁.image ψ, Finset.card_image_le.trans Finset.card_le_two, ?_, ?_⟩
  · intro p hpT
    rcases Finset.mem_image.mp hpT with ⟨q, hqT₁, rfl⟩
    simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hqT₁
    rcases (by rcases hqT₁ with rfl | rfl <;> assumption : q ∈ K₁) with ⟨x, hxK, hfx⟩
    rwa [← hfx, hψφ]
  · intro P hPK hconn
    let P₁ := (P.mapLinearIsometryEquiv e).translate c
    have hP₁_set : P₁.closedSet = φ '' P.closedSet :=
      closedSet_translate_linearIsometryEquiv P e c
    have hP₁_K₁ : (P₁.closedSet ∩ K₁).Nonempty :=
      let ⟨x, hxP, hxK⟩ := hPK; ⟨φ x, hP₁_set ▸ ⟨x, hxP, rfl⟩, ⟨x, hxK, rfl⟩⟩
    have hT₁_hit : (P₁.closedSet ∩ (T₁ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
      by_contra hnone
      have hpL_not : pL ∉ P₁.closedSet := fun h ↦ hnone ⟨pL, h, by simp [T₁]⟩
      have hpR_not : pR ∉ P₁.closedSet := fun h ↦ hnone ⟨pR, h, by simp [T₁]⟩
      rw [Plank.mem_closedSet_iff, not_le, lt_abs] at hpL_not hpR_not
      rcases hP₁_K₁ with ⟨y, hyP, hyK₁⟩
      have hy_bounds := abs_le.mp ((Plank.mem_closedSet_iff P₁ y).mp hyP)
      obtain ⟨s, ⟨hs0, hs1⟩, hy_eq⟩ := eq_convex_combo_of_snd_zero (hK₁_zero pL hpLK₁)
        (hK₁_zero pR hpRK₁) (hK₁_zero y hyK₁) (hpL_min hyK₁) (hpR_max hyK₁)
      have hP₁_conn := isPreconnected_image_diff hφ_cont hψφ hP₁_set hconn
      rcases hpL_not with hL_hi | hL_lo <;> rcases hpR_not with hR_hi | hR_lo
      · linarith only [hy_bounds.2, hy_eq ▸ lt_inner_convex_combo (u := P₁.unitNormal)
          (M := P₁.shift + P₁.width / 2) hs0 hs1 (by linarith) (by linarith)]
      · exact not_mem_plank_cross_of_isPreconnected hK₁_cpt.isBounded hK₁_conv hP₁_conn
          hpRK₁ hpLK₁ (by linarith) (by linarith)
      · exact not_mem_plank_cross_of_isPreconnected hK₁_cpt.isBounded hK₁_conv hP₁_conn
          hpLK₁ hpRK₁ (by linarith) (by linarith)
      · have hgt := hy_eq ▸ lt_inner_convex_combo (u := -P₁.unitNormal)
          (M := -(P₁.shift - P₁.width / 2)) hs0 hs1
          (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
        rw [inner_neg_right] at hgt; linarith only [hy_bounds.1, hgt]
    rcases hT₁_hit with ⟨q, hqP, hqT₁⟩; rw [hP₁_set] at hqP; rcases hqP with ⟨x, hxP, hfx⟩
    exact ⟨ψ q, by rwa [← hfx, hψφ], Finset.mem_image_of_mem ψ hqT₁⟩

/-! ### 4. Concrete witnesses on the unit disk and unit horizontal segment -/

/-- The unit horizontal line segment `[0, 1] × {0}` in `EuclideanSpace ℝ (Fin 2)` bundled as a
convex body. -/
def unitHorizSeg2 : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 = 0}
  convex' := fun x hx y hy a b ha hb hab ↦
    ⟨⟨by change 0 ≤ a * x 0 + b * y 0; nlinarith [hx.1.1, hy.1.1],
      by change a * x 0 + b * y 0 ≤ 1; nlinarith [hx.1.2, hy.1.2]⟩,
      by change a * x 1 + b * y 1 = 0; rw [hx.2, hy.2]; ring⟩
  isCompact' := by
    rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 = 0} =
        (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) '' Icc 0 1 by
      ext x; exact ⟨fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, by ext i; fin_cases i <;> simp [hx1]⟩,
        fun ⟨t, ht, hx⟩ ↦ hx ▸ ⟨by simpa using ht, by simp⟩⟩]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  nonempty' := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- Definitional unfolding of `Convex.unitHorizSeg2`. -/
lemma unitHorizSeg2_def :
    (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 = 0} := rfl

/-- The underlying carrier set of `Convex.unitHorizSeg2`. -/
@[simp, grind =]
theorem coe_unitHorizSeg2 :
    (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 = 0} := rfl

/-- Membership criterion for `Convex.unitHorizSeg2`. -/
@[simp, grind =]
theorem mem_unitHorizSeg2 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitHorizSeg2 ↔ x 0 ∈ Icc 0 1 ∧ x 1 = 0 := Iff.rfl

/-- The unit horizontal segment `unitHorizSeg2` has minimal width `0`. -/
theorem minimalWidth_unitHorizSeg2 : unitHorizSeg2.minimalWidth = 0 := by
  refine le_antisymm ?_ unitHorizSeg2.minimalWidth_nonneg
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hle := unitHorizSeg2.minimalWidth_le_width (by simp [e₁, PiLp.norm_single] :
    ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁‖ = 1)
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitHorizSeg2 := by rw [mem_unitHorizSeg2]; simp
  have hsupp : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 → unitHorizSeg2.innerSupportFun v = 0 :=
    fun v hv0 ↦ le_antisymm (unitHorizSeg2.innerSupportFun_le_iff.mpr fun x hx ↦ by
      rw [mem_unitHorizSeg2] at hx; rw [inner_finTwo_eq, hv0, hx.2]; simp)
      (by simpa using unitHorizSeg2.inner_le_innerSupportFun v h0mem)
  rw [ConvexBody.width_def, ← unitHorizSeg2.innerSupportFun_eq_supportFun_toDual, ← map_neg,
    ← unitHorizSeg2.innerSupportFun_eq_supportFun_toDual, hsupp e₁ (by simp [e₁]),
    hsupp (-e₁) (by simp [e₁]), add_zero] at hle
  exact hle

private lemma mem_closedSet_ofUnitNormal_e0 {w : ℝ} (hw : 0 < w)
    (hu : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (Plank.ofUnitNormal (EuclideanSpace.single 0 1) hu w hw t).closedSet ↔
      t - w / 2 ≤ x 0 ∧ x 0 ≤ t + w / 2 := by
  rw [Plank.mem_closedSet_iff, Plank.unitNormal_ofUnitNormal, Plank.width_ofUnitNormal,
    Plank.shift_ofUnitNormal, show ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = x 0 by
      simp [EuclideanSpace.inner_single_right], abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma isPreconnected_plank_diff_of_free_line
    {S : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ} (ha : a ≤ 1) (hb : 5 / 4 ≤ b)
    (hS_bound : ∀ x ∈ S, x 0 ≤ 1)
    (hS_axis : ∀ x : EuclideanSpace ℝ (Fin 2), a ≤ x 0 → x 0 ≤ 1 → x 1 = 0 → x ∈ S)
    (hS_vert : ∀ x : EuclideanSpace ℝ (Fin 2), x ∉ S → x 0 ≤ 1 → x 1 ≠ 0 →
      ∀ y : ℝ, min |x 1| 2 ≤ |y| → 0 < x 1 * y → (WithLp.toLp 2 ![x 0, y] :
        EuclideanSpace ℝ (Fin 2)) ∉ S)
    (hS_two : ∀ x : EuclideanSpace ℝ (Fin 2), |x 1| = 2 → x ∉ S) :
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P := Plank.ofUnitNormal u₀ (by simp [u₀, PiLp.norm_single]) (b - a)
      (by linarith) ((a + b) / 2)
    IsPreconnected (P.closedSet \ S) := by
  intro u₀ P U V hU hV hcov hUne hVne
  have hP_iff : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ P.closedSet ↔ a ≤ x 0 ∧ x 0 ≤ b := fun x ↦ by
    rw [mem_closedSet_ofUnitNormal_e0]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  let W : Set (EuclideanSpace ℝ (Fin 2)) := P.closedSet \ S
  by_contra hdisj
  have hUV_not : ∀ x ∈ W, ¬ (x ∈ U ∧ x ∈ V) := fun x hx h ↦ hdisj ⟨x, hx, h.1, h.2⟩
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 5 / 4}
  have hL_sub : L ⊆ W := fun x (hx : x 0 = 5 / 4) ↦
    ⟨(hP_iff x).mpr ⟨by linarith, by linarith⟩, fun hxS ↦ by linarith [hS_bound x hxS]⟩
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 4, 0]
  have hw₀W : w₀ ∈ W := hL_sub rfl
  have h_all_in : ∀ O : Set (EuclideanSpace ℝ (Fin 2)),
      (∀ {p q}, segment ℝ p q ⊆ W → p ∈ O → q ∈ O) → w₀ ∈ O → W ⊆ O := fun O hseg hw₀O x hxW ↦ by
    have hL_in : ∀ y ∈ L, y ∈ O := fun y hyL ↦ hseg (fun z ⟨s, t, _, _, hst, hz⟩ ↦ hL_sub <| by
      rw [← hz]; change s * w₀ 0 + t * y 0 = 5 / 4
      rw [show w₀ 0 = 5 / 4 from rfl, show y 0 = 5 / 4 from hyL]
      linear_combination (5 / 4 : ℝ) * hst) hw₀O
    have hxP := (hP_iff x).mp hxW.1
    by_cases hx1 : 1 < x 0
    · refine hseg (fun z ⟨s, t, hs, ht, hst, hz⟩ ↦ ?_) (hL_in (WithLp.toLp 2 ![5 / 4, x 1]) rfl)
      have hz0_gt : 1 < z 0 := by
        rw [← hz]; change 1 < s * (5 / 4) + t * x 0
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · rw [show t = 1 by linarith]; linarith
        · nlinarith only [hs_pos, ht, hst, hx1]
      have hz0_b : a ≤ z 0 ∧ z 0 ≤ b := by
        rw [← hz]; change a ≤ s * (5 / 4) + t * x 0 ∧ s * (5 / 4) + t * x 0 ≤ b
        constructor <;> nlinarith only [hs, ht, hst, hxP.1, hxP.2, ha, hb]
      exact ⟨(hP_iff z).mpr hz0_b, fun hzS ↦ by linarith [hS_bound z hzS]⟩
    · push Not at hx1
      have hx_ne : x 1 ≠ 0 := fun h0 ↦ hxW.2 (hS_axis x hxP.1 hx1 h0)
      let y₀ : ℝ := if 0 < x 1 then 2 else -2
      have hp₁O : WithLp.toLp 2 ![x 0, y₀] ∈ O := hseg (fun z ⟨s, t, hs, ht, hst, hz⟩ ↦ by
        have hz0_b : a ≤ z 0 ∧ z 0 ≤ b := by
          rw [← hz]; change a ≤ s * (5 / 4) + t * x 0 ∧ s * (5 / 4) + t * x 0 ≤ b
          constructor <;> nlinarith only [hs, ht, hst, hxP.1, hxP.2, ha, hb]
        have hz1_abs : |z 1| = 2 := by
          rw [← hz]; change |s * y₀ + t * y₀| = 2
          rw [show s * y₀ + t * y₀ = y₀ by linear_combination y₀ * hst]
          dsimp [y₀]; split_ifs <;> norm_num
        exact ⟨(hP_iff z).mpr hz0_b, hS_two z hz1_abs⟩) (hL_in (WithLp.toLp 2 ![5 / 4, y₀]) rfl)
      refine hseg (fun z ⟨s, t, hs, ht, hst, hz⟩ ↦ ?_) hp₁O
      have hz_eq : z = WithLp.toLp 2 ![x 0, s * y₀ + t * x 1] := by
        ext i; fin_cases i
        · rw [← hz]; change s * x 0 + t * x 0 = x 0; linear_combination x 0 * hst
        · rw [← hz]; rfl
      have hpos_x : 0 < |x 1| := abs_pos.mpr hx_ne
      have hxy0 : x 1 * y₀ = 2 * |x 1| := by
        dsimp [y₀]; split_ifs with hp
        · rw [abs_of_pos hp]; ring
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hx_ne)]; ring
      have hprod_eq : x 1 * (s * y₀ + t * x 1) = |x 1| * (s * 2 + t * |x 1|) := by
        rw [mul_add, mul_left_comm (x 1) s y₀, hxy0, mul_left_comm (x 1) t (x 1), ← sq,
          ← sq_abs (x 1)]; ring
      have hm_le : min |x 1| 2 ≤ s * 2 + t * |x 1| := by
        nlinarith only [hs, ht, hst, min_le_left |x 1| 2, min_le_right |x 1| 2]
      have hpos_prod : 0 < x 1 * (s * y₀ + t * x 1) := by
        rw [hprod_eq]; exact mul_pos hpos_x ((lt_min hpos_x (by norm_num)).trans_le hm_le)
      have habs_le : min |x 1| 2 ≤ |s * y₀ + t * x 1| := (mul_le_mul_iff_right₀ hpos_x).mp <| by
        rw [← abs_mul, abs_of_pos hpos_prod, hprod_eq]
        exact mul_le_mul_of_nonneg_left hm_le hpos_x.le
      rw [hz_eq]; exact ⟨(hP_iff _).mpr hxP, hS_vert x hxW.2 hx1 hx_ne _ habs_le hpos_prod⟩
  have hcontra : ∀ {O₁ O₂ : Set (EuclideanSpace ℝ (Fin 2))}, IsOpen O₁ → IsOpen O₂ →
      W ⊆ O₁ ∪ O₂ → (∀ x ∈ W, ¬ (x ∈ O₁ ∧ x ∈ O₂)) → w₀ ∈ O₁ → (W ∩ O₂).Nonempty → False :=
    fun {O₁ O₂} hO₁ hO₂ hWc hWd hw₀O ⟨v, hvW, hvO₂⟩ ↦ hWd v hvW ⟨h_all_in _ (fun {p q} hseg hp ↦ by
      by_contra hq; obtain ⟨z, hz, hz1, hz2⟩ := (convex_segment p q).isPreconnected O₁ O₂
        hO₁ hO₂ (hseg.trans hWc) ⟨p, left_mem_segment ℝ p q, hp⟩
        ⟨q, right_mem_segment ℝ p q, (hWc (hseg (right_mem_segment ℝ p q))).resolve_left hq⟩
      exact hWd z (hseg hz) ⟨hz1, hz2⟩) hw₀O hvW, hvO₂⟩
  rcases hcov hw₀W with hw₀U | hw₀V
  · exact hcontra hU hV hcov hUV_not hw₀U hVne
  · exact hcontra hV hU (fun x hx ↦ (hcov hx).symm) (fun x hx h ↦ hUV_not x hx ⟨h.2, h.1⟩)
      hw₀V hUne

/-- Positive witness on the closed unit disk `closedBall 0 1` (`minimalWidth = 2`): there exists
a `≤ 12`-point piercing set within distance `1` of the disk, and the plank `[-1/2, 3/2] × ℝ` of
width `2` meets the disk with connected complement and therefore hits the piercing set. -/
theorem witness_pierce_unitBall_finTwo :
    let B := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P := Plank.ofUnitNormal u₀ (by simp [u₀, PiLp.norm_single]) 2 (by norm_num) (1 / 2)
    B.minimalWidth = 2 ∧
      (∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
        T.card ≤ 12 ∧
        (∀ p ∈ T, ∃ q ∈ (B : Set (EuclideanSpace ℝ (Fin 2))), dist p q ≤ 1) ∧
        (P.closedSet ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) := by
  dsimp only
  set B := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  let P := Plank.ofUnitNormal u₀ hu₀ 2 (by norm_num) (1 / 2)
  have hmw : B.minimalWidth = 2 := by rw [ConvexBody.minimalWidth_closedBall]; norm_num
  have hball_sq : ∀ x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))), x 0 ^ 2 + x 1 ^ 2 ≤ 1 := fun x hx ↦ by
    rw [← norm_sq_finTwo_eq]; have hn : ‖x‖ ≤ 1 := by simpa [B, dist_eq_norm] using hx
    nlinarith only [hn, norm_nonneg x]
  refine ⟨hmw, ?_⟩
  obtain ⟨T, hT_card, hT_dist, hT_pierce⟩ :=
    exists_finset_pierce_plank_of_minimalWidth_pos B (by rw [hmw]; norm_num)
  have hPK : (P.closedSet ∩ (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨0, (mem_closedSet_ofUnitNormal_e0 (by norm_num) hu₀ (1 / 2) 0).mpr (by norm_num), by simp [B]⟩
  have hconn : IsPreconnected (P.closedSet \ (B : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [show P = Plank.ofUnitNormal u₀ hu₀ (3 / 2 - -(1 / 2)) (by norm_num)
        ((-(1 / 2) + 3 / 2) / 2) by ext <;> simp [P] <;> norm_num]
    refine isPreconnected_plank_diff_of_free_line (by norm_num) (by norm_num)
      (fun x hx ↦ by nlinarith only [hball_sq x hx])
      (fun x _ _ h1 ↦ by
        change x ∈ B; rw [ConvexBody.mem_closedBall, dist_eq_norm, sub_zero]
        have hsq : ‖x‖ ^ 2 ≤ 1 := by rw [norm_sq_finTwo_eq, h1]; nlinarith
        nlinarith only [hsq, norm_nonneg x])
      (fun x hx _ _ y hy _ hyB ↦ by
        have hx_gt : 1 < x 0 ^ 2 + x 1 ^ 2 := by
          rw [← norm_sq_finTwo_eq]; have hn : 1 < ‖x‖ := by
            by_contra h; push Not at h; exact hx (by simpa [B, dist_eq_norm] using h)
          nlinarith only [hn, norm_nonneg x]
        have hy_sq : min |x 1| 2 ^ 2 ≤ y ^ 2 := by
          simpa [sq_abs] using sq_le_sq'
            (by linarith [le_min (abs_nonneg (x 1)) (by norm_num : (0 : ℝ) ≤ 2), abs_nonneg y]) hy
        have hly : x 0 ^ 2 + y ^ 2 ≤ 1 := by simpa using hball_sq _ hyB
        rcases le_total |x 1| 2 with h2 | h2
        · rw [min_eq_left h2, sq_abs] at hy_sq; linarith only [hx_gt, hy_sq, hly]
        · rw [min_eq_right h2] at hy_sq; nlinarith only [hy_sq, hly])
      (fun x hx hxB ↦ by
        nlinarith only [hball_sq x hxB, show x 1 ^ 2 = 4 by rw [← sq_abs (x 1), hx]; norm_num])
  refine ⟨T, hT_card, fun p hp ↦ ?_,
    hT_pierce P (by rw [hmw, Plank.width_ofUnitNormal]) hPK hconn⟩
  obtain ⟨q, hqB, hdist⟩ := hT_dist p hp; rw [hmw] at hdist; exact ⟨q, hqB, by linarith⟩

/-- Positive witness on `unitHorizSeg2` (`minimalWidth = 0`): there exists a `≤ 2`-point piercing
subset `T ⊆ unitHorizSeg2`, and the plank `[1/2, 3/2] × ℝ` meets `unitHorizSeg2` with
preconnected complement and therefore hits `T`. -/
theorem witness_pierce_unitHorizSeg2 :
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P := Plank.ofUnitNormal u₀ (by simp [u₀, PiLp.norm_single]) 1 (by norm_num) 1
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      T.card ≤ 2 ∧
      (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (P.closedSet ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  dsimp only
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  let P := Plank.ofUnitNormal u₀ hu₀ 1 (by norm_num) 1
  obtain ⟨T, hT_card, hT_sub, hT_pierce⟩ :=
    exists_finset_pierce_plank_of_minimalWidth_zero unitHorizSeg2 minimalWidth_unitHorizSeg2
  have hPK : (P.closedSet ∩ (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨EuclideanSpace.single 0 (1 / 2),
      (mem_closedSet_ofUnitNormal_e0 (by norm_num) hu₀ 1 _).mpr (by simp; norm_num),
      by rw [coe_unitHorizSeg2]; simp; norm_num⟩
  have hconn : IsPreconnected (P.closedSet \ (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [show P = Plank.ofUnitNormal u₀ hu₀ (3 / 2 - 1 / 2) (by norm_num) ((1 / 2 + 3 / 2) / 2) by
      ext <;> simp [P] <;> norm_num]
    refine isPreconnected_plank_diff_of_free_line (by norm_num) (by norm_num) (fun x hx ↦ hx.1.2)
      (fun x _ hb h1 ↦ ⟨⟨by linarith, hb⟩, h1⟩)
      (fun x _ _ _ y _ hprod hyS ↦ by
        rw [show y = 0 by simpa using hyS.2, mul_zero] at hprod; exact lt_irrefl 0 hprod)
      (fun x hx hxS ↦ by rw [hxS.2, abs_zero] at hx; norm_num at hx)
  exact ⟨T, hT_card, hT_sub, hT_pierce P hPK hconn⟩

/-- Negative sharpness witness: the centered plank `[1/4, 3/4] × ℝ` meets `unitHorizSeg2` and
avoids both endpoints `(0, 0)` and `(1, 0)`, because `P.closedSet \ unitHorizSeg2` is not
preconnected. -/
theorem not_isPreconnected_midPlank_diff_unitHorizSeg2 :
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P := Plank.ofUnitNormal u₀ (by simp [u₀, PiLp.norm_single]) (1 / 2) (by norm_num) (1 / 2)
    (P.closedSet ∩ (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ¬ IsPreconnected (P.closedSet \ (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  dsimp only
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  let P := Plank.ofUnitNormal u₀ hu₀ (1 / 2) (by norm_num) (1 / 2)
  refine ⟨⟨EuclideanSpace.single 0 (1 / 2),
    (mem_closedSet_ofUnitNormal_e0 (by norm_num) hu₀ (1 / 2) _).mpr (by simp; norm_num),
    by rw [coe_unitHorizSeg2]; simp; norm_num⟩, fun hconn ↦ ?_⟩
  have hcov : P.closedSet \ (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x | 0 < x 1} ∪ {x | x 1 < 0} := fun x ⟨hxP, hxS⟩ ↦ by
    have hbounds := (mem_closedSet_ofUnitNormal_e0 (by norm_num) hu₀ (1 / 2) x).mp hxP
    exact (lt_or_gt_of_ne (fun h1 ↦ hxS ⟨⟨by linarith, by linarith⟩, h1⟩)).symm
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} {x | x 1 < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp at h1 h2; linarith
  have hmem : ∀ y : ℝ, y ≠ 0 → (WithLp.toLp 2 ![1 / 2, y] : EuclideanSpace ℝ (Fin 2)) ∈
      P.closedSet \ (unitHorizSeg2 : Set (EuclideanSpace ℝ (Fin 2))) := fun y hy ↦
    ⟨(mem_closedSet_ofUnitNormal_e0 (by norm_num) hu₀ (1 / 2) _).mpr (by simp; norm_num),
      fun h ↦ hy (by simpa using h.2)⟩
  rcases hconn.subset_or_subset (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
      (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const) hdisj hcov with hsub₁ | hsub₂
  · exact absurd (hsub₁ (hmem (-1) (by norm_num))) (by simp)
  · exact absurd (hsub₂ (hmem 1 one_ne_zero)) (by simp)

end Convex
