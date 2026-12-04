module

public import PaperLib.Geometry.Euclidean.CompassConstructible
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.FieldTheory.IntermediateField.RadicalTower
public import Mathlib.FieldTheory.IsRealClosed.Real

import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Quadratic-Tower Characterization of Constructibility and Regular Polygons

Wantzel's quadratic-tower characterization of straightedge-and-compass constructible real numbers,
constructibility equivalences for regular `n`-gons, and classical constructibility and
impossibility witnesses:

* **Quadratic-tower characterization**: `isConstructibleReal_iff_isQuadraticallySolvable`,
  `isConstructiblePoint_iff_isQuadraticallySolvable`, and `isConstructibleReal_finrank_dvd_two_pow`
  via 2×2 determinants, line-circle quadratic equations, and circle-circle radical axes.
* **Regular `n`-gon constructibility**: `regular_polygon_constructible_iff`,
  `regular_constructible_iff_cos`, `regular_constructible_iff_complex`, and
  `regular_constructible_iff_isQuadraticallySolvable`.
* **Classical witnesses**: constructibility of `Real.sqrt 2`, regular triangles, and squares,
  together with `not_isConstructibleReal_cubeRootTwo` and `not_isConstructible_regular_nine`.

## Main declarations

* `EuclideanGeometry.isConstructibleReal_of_isQuadraticallySolvable`,
  `EuclideanGeometry.isQuadraticallySolvable_of_isConstructibleFrom`,
  `EuclideanGeometry.isConstructibleReal_iff_isQuadraticallySolvable`,
  `EuclideanGeometry.isConstructiblePoint_iff_isQuadraticallySolvable`,
  `EuclideanGeometry.isConstructibleReal_finrank_dvd_two_pow`.
* `EuclideanGeometry.regular_polygon_constructible_iff`,
  `EuclideanGeometry.regular_constructible_iff_cos`,
  `EuclideanGeometry.regular_constructible_iff_complex`,
  `EuclideanGeometry.regular_constructible_iff_isQuadraticallySolvable`.
* `EuclideanGeometry.isConstructibleReal_sqrt_two`,
  `EuclideanGeometry.not_isConstructibleReal_cubeRootTwo`,
  `EuclideanGeometry.isConstructible_regular_three`,
  `EuclideanGeometry.isConstructible_regular_four`,
  `EuclideanGeometry.not_isConstructible_regular_nine`.
-/

@[expose] public section

namespace EuclideanGeometry

open scoped EuclideanGeometry Real RealInnerProductSpace IntermediateField

/-! ### Private coordinate helpers -/

private lemma fin2_dist_sq_tower (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

private lemma fin2_ext_tower {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma mem_sup_l {K L : IntermediateField ℚ ℝ} {x : ℝ} (hx : x ∈ K) : x ∈ K ⊔ L :=
  (le_sup_left : K ≤ K ⊔ L) hx

private lemma mem_sup_r {K L : IntermediateField ℚ ℝ} {x : ℝ} (hx : x ∈ L) : x ∈ K ⊔ L :=
  (le_sup_right : L ≤ K ⊔ L) hx

/-! ### Section 1: Quadratic-Tower Characterization -/

section QuadraticTowerCharacterization

private lemma isQuadraticTower_le_constructibleReals {M : IntermediateField ℚ ℝ}
    (hM : IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M) :
    M.toSubfield ≤ constructibleReals := by
  induction hM with
  | refl =>
    rintro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact mem_constructibleReals_iff.mpr (isConstructibleReal_ratCast q)
  | @step N x hx2 _ ih =>
    have hx2_c : IsConstructibleReal (x ^ 2) := ih hx2
    have hsqrt_c : IsConstructibleReal (Real.sqrt (x ^ 2)) :=
      isConstructibleReal_sqrt (sq_nonneg x) hx2_c
    have hx_c : IsConstructibleReal x := by
      rw [Real.sqrt_sq_eq_abs] at hsqrt_c
      rcases abs_choice x with h | h
      · exact h ▸ hsqrt_c
      · have hxneg : x = -|x| := by linarith
        exact hxneg ▸ isConstructibleReal_neg hsqrt_c
    have hle : N ⊔ ℚ⟮x⟯ ≤ constructibleReals.toIntermediateField fun q ↦
        mem_constructibleReals_iff.mpr (isConstructibleReal_ratCast q) :=
      sup_le (fun y hy ↦ ih hy) (IntermediateField.adjoin_simple_le_iff.mpr hx_c)
    exact fun y hy ↦ hle hy

/-- Every real number lying in a quadratic tower over `ℚ` is constructible. -/
theorem isConstructibleReal_of_isQuadraticallySolvable {x : ℝ}
    (hx : IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮x⟯) :
    IsConstructibleReal x := by
  rw [IntermediateField.isQuadraticallySolvable_iff] at hx
  rcases hx with ⟨M, hxM, hM⟩
  exact isQuadraticTower_le_constructibleReals hM
    (hxM (IntermediateField.mem_adjoin_simple_self ℚ x))

private lemma planarCross_ne_zero_of_ne_affineSpan {a b c d p : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hcd : c ≠ d) (hspan : affineSpan ℝ {a, b} ≠ affineSpan ℝ {c, d})
    (hp1 : p ∈ affineSpan ℝ {a, b}) (hp2 : p ∈ affineSpan ℝ {c, d}) :
    planarCross (b - a) (d - c) ≠ 0 := by
  intro hcross
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
  have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdc0 : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  have hk_eq : ∃ k : ℝ, d - c = k • (b - a) := by
    rw [planarCross_def] at hcross
    by_cases hx : (b - a) 0 ≠ 0
    · refine ⟨(d - c) 0 / (b - a) 0, fin2_ext_tower ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hx]
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hx]; linarith
    · have hy : (b - a) 1 ≠ 0 := fun hy ↦
        hba0 (fin2_ext_tower (by simpa using hx) (by simpa using hy))
      refine ⟨(d - c) 1 / (b - a) 1, fin2_ext_tower ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hy]; linarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hy]
  rcases hk_eq with ⟨k, hk⟩
  have hk0 : k ≠ 0 := fun h ↦ hdc0 (by rw [hk, h, zero_smul])
  have hp1_eq : p = a + t₁ • (b - a) := by
    rw [← ht₁, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]
  have hp2_eq : p = c + t₂ • (d - c) := by
    rw [← ht₂, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]
  have hab_sub : b - a = k⁻¹ • (d - c) := by rw [hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  have hc_mem : c ∈ affineSpan ℝ {a, b} := by
    have : c = AffineMap.lineMap a b (t₁ - t₂ * k) := by
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      have hvec : (t₁ - t₂ * k) • (b - a) + a = p - t₂ • (d - c) := by
        rw [hp1_eq, hk, smul_smul]; module
      rw [hvec, hp2_eq]; abel
    exact this ▸ AffineMap.lineMap_mem_affineSpan_pair _ a b
  have hd_mem : d ∈ affineSpan ℝ {a, b} := by
    have : d = AffineMap.lineMap a b (t₁ + (1 - t₂) * k) := by
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      have hvec : (t₁ + (1 - t₂) * k) • (b - a) + a = p + (1 - t₂) • (d - c) := by
        rw [hp1_eq, hk, smul_smul]; module
      rw [hvec, hp2_eq]; module
    exact this ▸ AffineMap.lineMap_mem_affineSpan_pair _ a b
  have ha_mem : a ∈ affineSpan ℝ {c, d} := by
    have : a = AffineMap.lineMap c d (t₂ - t₁ * k⁻¹) := by
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      have hvec : (t₂ - t₁ * k⁻¹) • (d - c) + c = p - t₁ • (b - a) := by
        rw [hp2_eq, hab_sub, smul_smul]; module
      rw [hvec, hp1_eq]; abel
    exact this ▸ AffineMap.lineMap_mem_affineSpan_pair _ c d
  have hb_mem : b ∈ affineSpan ℝ {c, d} := by
    have : b = AffineMap.lineMap c d (t₂ + (1 - t₁) * k⁻¹) := by
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      have hvec : (t₂ + (1 - t₁) * k⁻¹) • (d - c) + c = p + (1 - t₁) • (b - a) := by
        rw [hp2_eq, hab_sub, smul_smul]; module
      rw [hvec, hp1_eq]; module
    exact this ▸ AffineMap.lineMap_mem_affineSpan_pair _ c d
  exact hspan (le_antisymm (affineSpan_le.mpr (Set.insert_subset_iff.mpr
    ⟨ha_mem, Set.singleton_subset_iff.mpr hb_mem⟩))
    (affineSpan_le.mpr (Set.insert_subset_iff.mpr
      ⟨hc_mem, Set.singleton_subset_iff.mpr hd_mem⟩)))

private lemma line_line_mem_tower {M : IntermediateField ℚ ℝ}
    {a b c d p : EuclideanSpace ℝ (Fin 2)}
    (ha0 : a 0 ∈ M) (ha1 : a 1 ∈ M) (hb0 : b 0 ∈ M) (hb1 : b 1 ∈ M)
    (hc0 : c 0 ∈ M) (hc1 : c 1 ∈ M) (hd0 : d 0 ∈ M) (hd1 : d 1 ∈ M)
    (hab : a ≠ b) (hcd : c ≠ d) (hspan : affineSpan ℝ {a, b} ≠ affineSpan ℝ {c, d})
    (hp1 : p ∈ affineSpan ℝ {a, b}) (hp2 : p ∈ affineSpan ℝ {c, d}) :
    p 0 ∈ M ∧ p 1 ∈ M := by
  have hcross := planarCross_ne_zero_of_ne_affineSpan hab hcd hspan hp1 hp2
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
  have hp0a := congr_arg (fun z ↦ z 0) ht₁
  have hp1a := congr_arg (fun z ↦ z 1) ht₁
  have hp0b := congr_arg (fun z ↦ z 0) ht₂
  have hp1b := congr_arg (fun z ↦ z 1) ht₂
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at hp0a hp1a hp0b hp1b
  have hdet : t₁ * planarCross (b - a) (d - c) = planarCross (c - a) (d - c) := by
    rw [planarCross_def, planarCross_def]
    simp only [PiLp.sub_apply]
    calc t₁ * ((b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0))
        = (d 1 - c 1) * (t₁ * (b 0 - a 0) + a 0 - a 0) -
            (d 0 - c 0) * (t₁ * (b 1 - a 1) + a 1 - a 1) := by ring
      _ = (d 1 - c 1) * (t₂ * (d 0 - c 0) + c 0 - a 0) -
            (d 0 - c 0) * (t₂ * (d 1 - c 1) + c 1 - a 1) := by rw [hp0a, hp1a, ← hp0b, ← hp1b]
      _ = (c 0 - a 0) * (d 1 - c 1) - (c 1 - a 1) * (d 0 - c 0) := by ring
  have ht₁_eq : t₁ = planarCross (c - a) (d - c) / planarCross (b - a) (d - c) := by
    rw [← hdet, mul_div_cancel_right₀ _ hcross]
  have ht₁_mem : t₁ ∈ M := by
    rw [ht₁_eq, planarCross_def, planarCross_def]
    simp only [PiLp.sub_apply]
    exact M.div_mem
      (M.sub_mem (M.mul_mem (M.sub_mem hc0 ha0) (M.sub_mem hd1 hc1))
        (M.mul_mem (M.sub_mem hc1 ha1) (M.sub_mem hd0 hc0)))
      (M.sub_mem (M.mul_mem (M.sub_mem hb0 ha0) (M.sub_mem hd1 hc1))
        (M.mul_mem (M.sub_mem hb1 ha1) (M.sub_mem hd0 hc0)))
  rw [← hp0a, ← hp1a]
  exact ⟨M.add_mem (M.mul_mem ht₁_mem (M.sub_mem hb0 ha0)) ha0,
    M.add_mem (M.mul_mem ht₁_mem (M.sub_mem hb1 ha1)) ha1⟩

private lemma line_circle_exists_tower {M : IntermediateField ℚ ℝ}
    (hM : IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M)
    {a b c r p : EuclideanSpace ℝ (Fin 2)}
    (ha0 : a 0 ∈ M) (ha1 : a 1 ∈ M) (hb0 : b 0 ∈ M) (hb1 : b 1 ∈ M)
    (hc0 : c 0 ∈ M) (hc1 : c 1 ∈ M) (hr0 : r 0 ∈ M) (hr1 : r 1 ∈ M)
    (hab : a ≠ b) (hp1 : p ∈ affineSpan ℝ {a, b}) (hp2 : p ∈ Metric.sphere c (dist c r)) :
    ∃ M' : IntermediateField ℚ ℝ,
      IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M' ∧ p 0 ∈ M' ∧ p 1 ∈ M' := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
  have hp0 := congr_arg (fun z ↦ z 0) ht
  have hp1' := congr_arg (fun z ↦ z 1) ht
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at hp0 hp1'
  set A := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2
  set B := 2 * ((a 0 - c 0) * (b 0 - a 0) + (a 1 - c 1) * (b 1 - a 1))
  set C := (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 - ((c 0 - r 0) ^ 2 + (c 1 - r 1) ^ 2)
  have hA_ne : A ≠ 0 := fun h ↦ hab (fin2_ext_tower
    (by have : (b 0 - a 0) ^ 2 = 0 := by nlinarith [sq_nonneg (b 1 - a 1)]
        linarith [sq_eq_zero_iff.mp this])
    (by have : (b 1 - a 1) ^ 2 = 0 := by nlinarith [sq_nonneg (b 0 - a 0)]
        linarith [sq_eq_zero_iff.mp this]))
  have hquad : A * t ^ 2 + B * t + C = 0 := by
    have hsq : dist p c ^ 2 = dist c r ^ 2 := by rw [Metric.mem_sphere.mp hp2]
    rw [fin2_dist_sq_tower, fin2_dist_sq_tower, ← hp0, ← hp1'] at hsq
    dsimp [A, B, C]; linarith
  set δ := 2 * A * t + B
  have hδ2 : δ ^ 2 = B ^ 2 - 4 * A * C := by
    dsimp [δ]; linear_combination 4 * A * hquad
  have h2M : (2 : ℝ) ∈ M := by simp
  have h4M : (4 : ℝ) ∈ M := by simp
  have hA_mem : A ∈ M := M.add_mem (M.pow_mem (M.sub_mem hb0 ha0) 2)
    (M.pow_mem (M.sub_mem hb1 ha1) 2)
  have hB_mem : B ∈ M := M.mul_mem h2M (M.add_mem
    (M.mul_mem (M.sub_mem ha0 hc0) (M.sub_mem hb0 ha0))
    (M.mul_mem (M.sub_mem ha1 hc1) (M.sub_mem hb1 ha1)))
  have hC_mem : C ∈ M := M.sub_mem
    (M.add_mem (M.pow_mem (M.sub_mem ha0 hc0) 2) (M.pow_mem (M.sub_mem ha1 hc1) 2))
    (M.add_mem (M.pow_mem (M.sub_mem hc0 hr0) 2) (M.pow_mem (M.sub_mem hc1 hr1) 2))
  have hδ2_mem : δ ^ 2 ∈ M := by
    rw [hδ2]; exact M.sub_mem (M.pow_mem hB_mem 2) (M.mul_mem (M.mul_mem h4M hA_mem) hC_mem)
  refine ⟨M ⊔ ℚ⟮δ⟯, hM.snoc hδ2_mem, ?_, ?_⟩
  · have ht_eq : t = (δ - B) / (2 * A) := by dsimp [δ]; field_simp [hA_ne]; ring
    have ht_mem : t ∈ M ⊔ ℚ⟮δ⟯ := by
      rw [ht_eq]
      exact (M ⊔ ℚ⟮δ⟯).div_mem
        ((M ⊔ ℚ⟮δ⟯).sub_mem (mem_sup_r (IntermediateField.mem_adjoin_simple_self ℚ δ))
          (mem_sup_l hB_mem))
        ((M ⊔ ℚ⟮δ⟯).mul_mem (mem_sup_l h2M) (mem_sup_l hA_mem))
    rw [← hp0]
    exact (M ⊔ ℚ⟮δ⟯).add_mem ((M ⊔ ℚ⟮δ⟯).mul_mem ht_mem
      ((M ⊔ ℚ⟮δ⟯).sub_mem (mem_sup_l hb0) (mem_sup_l ha0))) (mem_sup_l ha0)
  · have ht_eq : t = (δ - B) / (2 * A) := by dsimp [δ]; field_simp [hA_ne]; ring
    have ht_mem : t ∈ M ⊔ ℚ⟮δ⟯ := by
      rw [ht_eq]
      exact (M ⊔ ℚ⟮δ⟯).div_mem
        ((M ⊔ ℚ⟮δ⟯).sub_mem (mem_sup_r (IntermediateField.mem_adjoin_simple_self ℚ δ))
          (mem_sup_l hB_mem))
        ((M ⊔ ℚ⟮δ⟯).mul_mem (mem_sup_l h2M) (mem_sup_l hA_mem))
    rw [← hp1']
    exact (M ⊔ ℚ⟮δ⟯).add_mem ((M ⊔ ℚ⟮δ⟯).mul_mem ht_mem
      ((M ⊔ ℚ⟮δ⟯).sub_mem (mem_sup_l hb1) (mem_sup_l ha1))) (mem_sup_l ha1)

private lemma circle_circle_exists_tower {M : IntermediateField ℚ ℝ}
    (hM : IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M)
    {c₁ r₁ c₂ r₂ p : EuclideanSpace ℝ (Fin 2)}
    (hc10 : c₁ 0 ∈ M) (hc11 : c₁ 1 ∈ M) (hr10 : r₁ 0 ∈ M) (hr11 : r₁ 1 ∈ M)
    (hc20 : c₂ 0 ∈ M) (hc21 : c₂ 1 ∈ M) (hr20 : r₂ 0 ∈ M) (hr21 : r₂ 1 ∈ M)
    (hne : c₁ ≠ c₂) (hp1 : p ∈ Metric.sphere c₁ (dist c₁ r₁))
    (hp2 : p ∈ Metric.sphere c₂ (dist c₂ r₂)) :
    ∃ M' : IntermediateField ℚ ℝ,
      IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M' ∧ p 0 ∈ M' ∧ p 1 ∈ M' := by
  set u0 := c₂ 0 - c₁ 0
  set u1 := c₂ 1 - c₁ 1
  set d2 := u0 ^ 2 + u1 ^ 2
  have hd2_ne : d2 ≠ 0 := fun h ↦ hne (fin2_ext_tower
    (by have : u0 ^ 2 = 0 := by nlinarith [sq_nonneg u1]
        linarith [sq_eq_zero_iff.mp this])
    (by have : u1 ^ 2 = 0 := by nlinarith [sq_nonneg u0]
        linarith [sq_eq_zero_iff.mp this]))
  set r1sq := (c₁ 0 - r₁ 0) ^ 2 + (c₁ 1 - r₁ 1) ^ 2
  set r2sq := (c₂ 0 - r₂ 0) ^ 2 + (c₂ 1 - r₂ 1) ^ 2
  set α := (d2 + r1sq - r2sq) / (2 * d2)
  set β := (-u1 * (p 0 - c₁ 0) + u0 * (p 1 - c₁ 1)) / d2
  have hsp1 : (p 0 - c₁ 0) ^ 2 + (p 1 - c₁ 1) ^ 2 = r1sq := by
    have h := congr_arg (· ^ 2) (Metric.mem_sphere.mp hp1)
    rwa [fin2_dist_sq_tower, fin2_dist_sq_tower] at h
  have hsp2 : (p 0 - c₁ 0 - u0) ^ 2 + (p 1 - c₁ 1 - u1) ^ 2 = r2sq := by
    have h := congr_arg (· ^ 2) (Metric.mem_sphere.mp hp2)
    rw [fin2_dist_sq_tower, fin2_dist_sq_tower] at h
    convert h using 2 <;> [ring; ring]
  have hrad : (p 0 - c₁ 0) * u0 + (p 1 - c₁ 1) * u1 = α * d2 := by
    have : 2 * ((p 0 - c₁ 0) * u0 + (p 1 - c₁ 1) * u1) = d2 + r1sq - r2sq := by
      dsimp [d2]; linarith
    dsimp [α]; field_simp [hd2_ne]; linarith
  have hβd2 : -u1 * (p 0 - c₁ 0) + u0 * (p 1 - c₁ 1) = β * d2 := by
    dsimp [β]; field_simp [hd2_ne]
  have hp0_eq : p 0 = c₁ 0 + α * u0 - β * u1 := by
    apply mul_right_cancel₀ hd2_ne
    linear_combination u0 * hrad - u1 * hβd2
  have hp1_eq : p 1 = c₁ 1 + α * u1 + β * u0 := by
    apply mul_right_cancel₀ hd2_ne
    linear_combination u1 * hrad + u0 * hβd2
  have hβ2 : β ^ 2 = r1sq / d2 - α ^ 2 := by
    have hsum : (α * d2) ^ 2 + (β * d2) ^ 2 = r1sq * d2 := by
      rw [← hrad, ← hβd2]
      calc ((p 0 - c₁ 0) * u0 + (p 1 - c₁ 1) * u1) ^ 2 +
              (-u1 * (p 0 - c₁ 0) + u0 * (p 1 - c₁ 1)) ^ 2
        _ = (u0 ^ 2 + u1 ^ 2) * ((p 0 - c₁ 0) ^ 2 + (p 1 - c₁ 1) ^ 2) := by ring
        _ = r1sq * d2 := by rw [hsp1]; dsimp [d2]; ring
    have hmul : β ^ 2 * d2 ^ 2 = (r1sq - α ^ 2 * d2) * d2 := by linear_combination hsum
    calc β ^ 2 = (β ^ 2 * d2 ^ 2) / d2 ^ 2 := by field_simp [hd2_ne]
      _ = ((r1sq - α ^ 2 * d2) * d2) / d2 ^ 2 := by rw [hmul]
      _ = r1sq / d2 - α ^ 2 := by field_simp [hd2_ne]
  have h2M : (2 : ℝ) ∈ M := by simp
  have hu0_mem : u0 ∈ M := M.sub_mem hc20 hc10
  have hu1_mem : u1 ∈ M := M.sub_mem hc21 hc11
  have hd2_mem : d2 ∈ M := M.add_mem (M.pow_mem hu0_mem 2) (M.pow_mem hu1_mem 2)
  have hr1_mem : r1sq ∈ M :=
    M.add_mem (M.pow_mem (M.sub_mem hc10 hr10) 2) (M.pow_mem (M.sub_mem hc11 hr11) 2)
  have hr2_mem : r2sq ∈ M :=
    M.add_mem (M.pow_mem (M.sub_mem hc20 hr20) 2) (M.pow_mem (M.sub_mem hc21 hr21) 2)
  have hα_mem : α ∈ M :=
    M.div_mem (M.sub_mem (M.add_mem hd2_mem hr1_mem) hr2_mem) (M.mul_mem h2M hd2_mem)
  have hβ2_mem : β ^ 2 ∈ M := by
    rw [hβ2]; exact M.sub_mem (M.div_mem hr1_mem hd2_mem) (M.pow_mem hα_mem 2)
  refine ⟨M ⊔ ℚ⟮β⟯, hM.snoc hβ2_mem, ?_, ?_⟩
  · rw [hp0_eq]
    exact (M ⊔ ℚ⟮β⟯).sub_mem
      ((M ⊔ ℚ⟮β⟯).add_mem (mem_sup_l hc10) ((M ⊔ ℚ⟮β⟯).mul_mem (mem_sup_l hα_mem)
        (mem_sup_l hu0_mem)))
      ((M ⊔ ℚ⟮β⟯).mul_mem (mem_sup_r (IntermediateField.mem_adjoin_simple_self ℚ β))
        (mem_sup_l hu1_mem))
  · rw [hp1_eq]
    exact (M ⊔ ℚ⟮β⟯).add_mem
      ((M ⊔ ℚ⟮β⟯).add_mem (mem_sup_l hc11) ((M ⊔ ℚ⟮β⟯).mul_mem (mem_sup_l hα_mem)
        (mem_sup_l hu1_mem)))
      ((M ⊔ ℚ⟮β⟯).mul_mem (mem_sup_r (IntermediateField.mem_adjoin_simple_self ℚ β))
        (mem_sup_l hu0_mem))

private lemma exists_quadraticTower_of_isConstructibleFrom
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ q ∈ S, IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮q 0⟯ ∧
      IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮q 1⟯)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsConstructibleFrom S p) :
    ∃ M : IntermediateField ℚ ℝ,
      IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M ∧ p 0 ∈ M ∧ p 1 ∈ M := by
  induction hp with
  | mem hq =>
    obtain ⟨h0, h1⟩ := hS _ hq
    rw [IntermediateField.isQuadraticallySolvable_iff] at h0 h1
    rcases h0 with ⟨M₀, hM₀, hT₀⟩
    rcases h1 with ⟨M₁, hM₁, hT₁⟩
    exact ⟨M₀ ⊔ M₁, hT₀.sup hT₁,
      mem_sup_l (hM₀ (IntermediateField.mem_adjoin_simple_self ℚ _)),
      mem_sup_r (hM₁ (IntermediateField.mem_adjoin_simple_self ℚ _))⟩
  | @line_line a b c d p _ _ _ _ hab hcd hspan hp1 hp2 iha ihb ihc ihd =>
    rcases iha with ⟨Ma, hTa, ha0, ha1⟩
    rcases ihb with ⟨Mb, hTb, hb0, hb1⟩
    rcases ihc with ⟨Mc, hTc, hc0, hc1⟩
    rcases ihd with ⟨Md, hTd, hd0, hd1⟩
    set M := (Ma ⊔ Mb) ⊔ (Mc ⊔ Md)
    have hM : IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M :=
      (hTa.sup hTb).sup (hTc.sup hTd)
    obtain ⟨hp0, hp1'⟩ := line_line_mem_tower
      (mem_sup_l (mem_sup_l ha0)) (mem_sup_l (mem_sup_l ha1))
      (mem_sup_l (mem_sup_r hb0)) (mem_sup_l (mem_sup_r hb1))
      (mem_sup_r (mem_sup_l hc0)) (mem_sup_r (mem_sup_l hc1))
      (mem_sup_r (mem_sup_r hd0)) (mem_sup_r (mem_sup_r hd1))
      hab hcd hspan hp1 hp2
    exact ⟨M, hM, hp0, hp1'⟩
  | @line_circle a b c r p _ _ _ _ hab hp1 hp2 iha ihb ihc ihr =>
    rcases iha with ⟨Ma, hTa, ha0, ha1⟩
    rcases ihb with ⟨Mb, hTb, hb0, hb1⟩
    rcases ihc with ⟨Mc, hTc, hc0, hc1⟩
    rcases ihr with ⟨Mr, hTr, hr0, hr1⟩
    set M := (Ma ⊔ Mb) ⊔ (Mc ⊔ Mr)
    have hM : IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M :=
      (hTa.sup hTb).sup (hTc.sup hTr)
    exact line_circle_exists_tower hM
      (mem_sup_l (mem_sup_l ha0)) (mem_sup_l (mem_sup_l ha1))
      (mem_sup_l (mem_sup_r hb0)) (mem_sup_l (mem_sup_r hb1))
      (mem_sup_r (mem_sup_l hc0)) (mem_sup_r (mem_sup_l hc1))
      (mem_sup_r (mem_sup_r hr0)) (mem_sup_r (mem_sup_r hr1))
      hab hp1 hp2
  | @circle_circle c₁ r₁ c₂ r₂ p _ _ _ _ hne hp1 hp2 ihc1 ihr1 ihc2 ihr2 =>
    rcases ihc1 with ⟨Mc1, hTc1, hc10, hc11⟩
    rcases ihr1 with ⟨Mr1, hTr1, hr10, hr11⟩
    rcases ihc2 with ⟨Mc2, hTc2, hc20, hc21⟩
    rcases ihr2 with ⟨Mr2, hTr2, hr20, hr21⟩
    set M := (Mc1 ⊔ Mr1) ⊔ (Mc2 ⊔ Mr2)
    have hM : IntermediateField.IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) M :=
      (hTc1.sup hTr1).sup (hTc2.sup hTr2)
    exact circle_circle_exists_tower hM
      (mem_sup_l (mem_sup_l hc10)) (mem_sup_l (mem_sup_l hc11))
      (mem_sup_l (mem_sup_r hr10)) (mem_sup_l (mem_sup_r hr11))
      (mem_sup_r (mem_sup_l hc20)) (mem_sup_r (mem_sup_l hc21))
      (mem_sup_r (mem_sup_r hr20)) (mem_sup_r (mem_sup_r hr21))
      hne hp1 hp2

/-- Any point constructible from seeds whose coordinates are quadratically solvable over `ℚ`
also has quadratically solvable coordinates over `ℚ`. -/
theorem isQuadraticallySolvable_of_isConstructibleFrom
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ q ∈ S, IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮q 0⟯ ∧
      IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮q 1⟯)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsConstructibleFrom S p) :
    IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮p 0⟯ ∧
      IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮p 1⟯ := by
  obtain ⟨M, hM, hp0, hp1⟩ := exists_quadraticTower_of_isConstructibleFrom hS hp
  rw [IntermediateField.isQuadraticallySolvable_iff]
  exact ⟨⟨M, IntermediateField.adjoin_simple_le_iff.mpr hp0, hM⟩,
    ⟨M, IntermediateField.adjoin_simple_le_iff.mpr hp1, hM⟩⟩

/-- Wantzel's theorem: a real number `x` is straightedge-and-compass constructible iff `ℚ⟮x⟯`
is quadratically solvable over `ℚ`. -/
theorem isConstructibleReal_iff_isQuadraticallySolvable (x : ℝ) :
    IsConstructibleReal x ↔
      IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮x⟯ := by
  refine ⟨fun hx ↦ ?_, isConstructibleReal_of_isQuadraticallySolvable⟩
  have hS : ∀ q ∈ ({0, WithLp.toLp 2 ![(1 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))),
      IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮q 0⟯ ∧
        IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮q 1⟯ := by
    rintro q (rfl | rfl)
    · simp only [PiLp.zero_apply]
      exact ⟨⟨⊥, IntermediateField.adjoin_simple_le_iff.mpr (zero_mem _), .refl⟩,
        ⟨⊥, IntermediateField.adjoin_simple_le_iff.mpr (zero_mem _), .refl⟩⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨⊥, IntermediateField.adjoin_simple_le_iff.mpr (one_mem _), .refl⟩,
        ⟨⊥, IntermediateField.adjoin_simple_le_iff.mpr (zero_mem _), .refl⟩⟩
  simpa using (isQuadraticallySolvable_of_isConstructibleFrom hS hx).1

/-- A planar point `p` is constructible iff both coordinates generate quadratically solvable
extensions over `ℚ`. -/
theorem isConstructiblePoint_iff_isQuadraticallySolvable (p : EuclideanSpace ℝ (Fin 2)) :
    IsConstructiblePoint p ↔
      IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮p 0⟯ ∧
        IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮p 1⟯ := by
  rw [isConstructiblePoint_iff_coord, isConstructibleReal_iff_isQuadraticallySolvable,
    isConstructibleReal_iff_isQuadraticallySolvable]

/-- Degree criterion: every constructible real number `x` satisfies `[ℚ⟮x⟯ : ℚ] ∣ 2 ^ k` for
some `k : ℕ`. -/
theorem isConstructibleReal_finrank_dvd_two_pow {x : ℝ} (hx : IsConstructibleReal x) :
    ∃ k : ℕ, Module.finrank ℚ ↥ℚ⟮x⟯ ∣ 2 ^ k := by
  have hsolv := (isConstructibleReal_iff_isQuadraticallySolvable x).mp hx
  obtain ⟨k, hk⟩ := hsolv.exists_finrank_dvd_two_pow (bot_le : ⊥ ≤ ℚ⟮x⟯)
  have hmul := Module.finrank_mul_finrank ℚ
    ↥(⊥ : IntermediateField ℚ ℝ) ↥(IntermediateField.extendScalars (bot_le (a := ℚ⟮x⟯)))
  rw [IntermediateField.finrank_bot, one_mul] at hmul
  have heq : Module.finrank ℚ ↥(IntermediateField.extendScalars (bot_le (a := ℚ⟮x⟯))) =
      Module.finrank ℚ ↥ℚ⟮x⟯ :=
    (IntermediateField.equivOfEq
      (IntermediateField.extendScalars_restrictScalars
        (bot_le : ⊥ ≤ ℚ⟮x⟯))).toLinearEquiv.finrank_eq
  exact ⟨k, heq ▸ hmul ▸ hk⟩

end QuadraticTowerCharacterization

/-! ### Section 2: Regular Polygon Constructibility Equivalences -/

section RegularPolygons

private lemma regular_edge_cos_identity (r θ₀ φ : ℝ) :
    let e0x := r * (Real.cos (θ₀ + φ) - Real.cos θ₀)
    let e0y := r * (Real.sin (θ₀ + φ) - Real.sin θ₀)
    let e1x := r * (Real.cos (θ₀ + 2 * φ) - Real.cos (θ₀ + φ))
    let e1y := r * (Real.sin (θ₀ + 2 * φ) - Real.sin (θ₀ + φ))
    e0x * e1x + e0y * e1y = Real.cos φ * (e0x ^ 2 + e0y ^ 2) := by
  intro e0x e0y e1x e1y
  dsimp only [e0x, e0y, e1x, e1y]
  have hcos2 : Real.cos (θ₀ + 2 * φ) =
      Real.cos (θ₀ + φ) * Real.cos φ - Real.sin (θ₀ + φ) * Real.sin φ := by
    rw [show θ₀ + 2 * φ = (θ₀ + φ) + φ by ring, Real.cos_add]
  have hsin2 : Real.sin (θ₀ + 2 * φ) =
      Real.sin (θ₀ + φ) * Real.cos φ + Real.cos (θ₀ + φ) * Real.sin φ := by
    rw [show θ₀ + 2 * φ = (θ₀ + φ) + φ by ring, Real.sin_add]
  have hcos1 : Real.cos (θ₀ + φ) = Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ :=
    Real.cos_add θ₀ φ
  have hsin1 : Real.sin (θ₀ + φ) = Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ :=
    Real.sin_add θ₀ φ
  rw [hcos2, hsin2, hcos1, hsin1]
  ring

private lemma cos_two_pi_div_of_regular_step {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ s : ℝ) (hs : s = 1 ∨ s = -1)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hp : ∀ k : Fin n, IsConstructiblePoint (poly.vertices k))
    (hne : poly.vertices ⟨0, by omega⟩ ≠ poly.vertices ⟨1, by omega⟩)
    (h0 : poly.vertices ⟨0, by omega⟩ =
      WithLp.toLp 2 ![c 0 + r * Real.cos θ₀, c 1 + r * Real.sin θ₀])
    (h1 : poly.vertices ⟨1, by omega⟩ = WithLp.toLp 2
      ![c 0 + r * Real.cos (θ₀ + s * (2 * Real.pi / n)),
        c 1 + r * Real.sin (θ₀ + s * (2 * Real.pi / n))])
    (h2 : poly.vertices ⟨2, by omega⟩ = WithLp.toLp 2
      ![c 0 + r * Real.cos (θ₀ + 2 * (s * (2 * Real.pi / n))),
        c 1 + r * Real.sin (θ₀ + 2 * (s * (2 * Real.pi / n)))]) :
    IsConstructibleReal (Real.cos (2 * Real.pi / n)) := by
  set e₀ := poly.vertices ⟨1, by omega⟩ - poly.vertices ⟨0, by omega⟩
  set e₁ := poly.vertices ⟨2, by omega⟩ - poly.vertices ⟨1, by omega⟩
  have he₀ : IsConstructiblePoint e₀ :=
    isConstructiblePoint_sub (hp ⟨1, by omega⟩) (hp ⟨0, by omega⟩)
  have he₁ : IsConstructiblePoint e₁ :=
    isConstructiblePoint_sub (hp ⟨2, by omega⟩) (hp ⟨1, by omega⟩)
  have he₀_c := (isConstructiblePoint_iff_coord e₀).mp he₀
  have he₁_c := (isConstructiblePoint_iff_coord e₁).mp he₁
  have hden_ne : e₀ 0 ^ 2 + e₀ 1 ^ 2 ≠ 0 := by
    intro h0_sq
    apply hne
    have hx : e₀ 0 = 0 := by
      have : e₀ 0 ^ 2 = 0 := by nlinarith [sq_nonneg (e₀ 1)]
      exact sq_eq_zero_iff.mp this
    have hy : e₀ 1 = 0 := by
      have : e₀ 1 ^ 2 = 0 := by nlinarith [sq_nonneg (e₀ 0)]
      exact sq_eq_zero_iff.mp this
    exact (sub_eq_zero.mp (fin2_ext_tower (by simpa [e₀] using hx) (by simpa [e₀] using hy))).symm
  set φ := s * (2 * Real.pi / n)
  have hid := regular_edge_cos_identity r θ₀ φ
  dsimp only at hid
  have he₀0 : e₀ 0 = r * (Real.cos (θ₀ + φ) - Real.cos θ₀) := by
    simp only [e₀, PiLp.sub_apply, h1, h0, Matrix.cons_val_zero]; ring
  have he₀1 : e₀ 1 = r * (Real.sin (θ₀ + φ) - Real.sin θ₀) := by
    simp only [e₀, PiLp.sub_apply, h1, h0, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have he₁0 : e₁ 0 = r * (Real.cos (θ₀ + 2 * φ) - Real.cos (θ₀ + φ)) := by
    simp only [e₁, PiLp.sub_apply, h2, h1, Matrix.cons_val_zero]; ring
  have he₁1 : e₁ 1 = r * (Real.sin (θ₀ + 2 * φ) - Real.sin (θ₀ + φ)) := by
    simp only [e₁, PiLp.sub_apply, h2, h1, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  rw [← he₀0, ← he₀1, ← he₁0, ← he₁1] at hid
  have hcos_φ : Real.cos φ = Real.cos (2 * Real.pi / n) := by
    rcases hs with rfl | rfl
    · simp [φ]
    · simp [φ, Real.cos_neg]
  have hcos_eq : Real.cos (2 * Real.pi / n) =
      (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1) / (e₀ 0 ^ 2 + e₀ 1 ^ 2) := by
    rw [← hcos_φ, hid, mul_div_cancel_right₀ _ hden_ne]
  rw [hcos_eq]; simp only [sq]
  exact isConstructibleReal_div
    (isConstructibleReal_add (isConstructibleReal_mul he₀_c.1 he₁_c.1)
      (isConstructibleReal_mul he₀_c.2 he₁_c.2))
    (isConstructibleReal_add (isConstructibleReal_mul he₀_c.1 he₀_c.1)
      (isConstructibleReal_mul he₀_c.2 he₀_c.2))

private lemma regular_neg_index_coord {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) {m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    (Polygon.regular n c r θ₀).vertices (-⟨m, hmn⟩) = WithLp.toLp 2
      ![c 0 + r * Real.cos (θ₀ + (-(m : ℝ)) * (2 * Real.pi / n)),
        c 1 + r * Real.sin (θ₀ + (-(m : ℝ)) * (2 * Real.pi / n))] := by
  have : NeZero n := ⟨by omega⟩
  have hk_ne : (⟨m, hmn⟩ : Fin n) ≠ 0 := by
    intro h; have := congr_arg Fin.val h; simp at this; omega
  have hval : ((-⟨m, hmn⟩ : Fin n) : ℕ) = n - m := by
    rw [Fin.val_neg]; simp [hk_ne]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hangle : θ₀ + 2 * Real.pi * ((n - m : ℕ) : ℝ) / n =
      (θ₀ + (-(m : ℝ)) * (2 * Real.pi / n)) + 2 * Real.pi := by
    rw [Nat.cast_sub hmn.le]; field_simp [hn0]; ring
  refine fin2_ext_tower ?_ ?_
  · simp [Polygon.regular_apply, hval, hangle, Real.cos_add_two_pi]
  · simp [Polygon.regular_apply, hval, hangle, Real.sin_add_two_pi]

/-- A regular `n`-gon (`3 ≤ n`) in standard position has constructible vertices iff
`Real.cos (2 * π / n)` is a constructible real number. -/
theorem regular_constructible_iff_cos {n : ℕ} (hn : 3 ≤ n) :
    (∀ k : Fin n, IsConstructiblePoint ((Polygon.regular n 0 1 0).vertices k)) ↔
      IsConstructibleReal (Real.cos (2 * Real.pi / n)) := by
  refine ⟨fun hp ↦ ?_, fun hc k ↦ ?_⟩
  · have h1 := hp ⟨1, by omega⟩
    have heq : ((Polygon.regular n 0 1 0).vertices ⟨1, by omega⟩) 0 =
        Real.cos (2 * Real.pi / n) := by
      simp [Polygon.regular_apply]
    exact heq ▸ ((isConstructiblePoint_iff_coord _).mp h1).1
  · set θ := 2 * Real.pi / n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
    have hθπ : θ < Real.pi := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hs : IsConstructibleReal (Real.sin θ) := by
      have hnonneg : 0 ≤ 1 - Real.cos θ ^ 2 := by rw [← hsin_sq]; exact sq_nonneg _
      have hrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
        rw [← hsin_sq, Real.sqrt_sq hsin_pos.le]
      rw [← hrt]
      exact isConstructibleReal_sqrt hnonneg
        (isConstructibleReal_sub isConstructibleReal_one
          (by rw [sq]; exact isConstructibleReal_mul hc hc))
    set ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_re : ζ.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have hζ_im : ζ.im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    have hζ : IsConstructibleComplex ζ :=
      (isConstructibleComplex_iff_re_im ζ).mpr ⟨hζ_re ▸ hc, hζ_im ▸ hs⟩
    have hζk := isConstructibleComplex_pow hζ k
    have hpow : ζ ^ (k : ℕ) =
        Complex.exp (((2 * Real.pi * (k : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
      dsimp [ζ, θ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have heq : (Polygon.regular n 0 1 0).vertices k =
        WithLp.toLp 2 ![(ζ ^ (k : ℕ)).re, (ζ ^ (k : ℕ)).im] := by
      refine fin2_ext_tower ?_ ?_
      · rw [hpow, Complex.exp_ofReal_mul_I_re]; simp [Polygon.regular_apply]
      · rw [hpow, Complex.exp_ofReal_mul_I_im]; simp [Polygon.regular_apply]
    exact heq ▸ hζk

/-- A regular `n`-gon (`3 ≤ n`) in standard position has constructible vertices iff the primitive
`n`-th root of unity `Complex.exp (2 * π * I / n)` is constructible. -/
theorem regular_constructible_iff_complex {n : ℕ} (hn : 3 ≤ n) :
    (∀ k : Fin n, IsConstructiblePoint ((Polygon.regular n 0 1 0).vertices k)) ↔
      IsConstructibleComplex (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  have hexp : 2 * Real.pi * Complex.I / (n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hre : (Complex.exp (2 * Real.pi * Complex.I / n)).re = Real.cos (2 * Real.pi / n) := by
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (2 * Real.pi * Complex.I / n)).im = Real.sin (2 * Real.pi / n) := by
    rw [hexp, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun hp ↦ ?_, fun hc ↦ (regular_constructible_iff_cos hn).mpr ?_⟩
  · have h1 := hp ⟨1, by omega⟩
    have heq : (Polygon.regular n 0 1 0).vertices ⟨1, by omega⟩ = WithLp.toLp 2
        ![(Complex.exp (2 * Real.pi * Complex.I / n)).re,
          (Complex.exp (2 * Real.pi * Complex.I / n)).im] := by
      refine fin2_ext_tower ?_ ?_
      · simp [Polygon.regular_apply, hre]
      · simp [Polygon.regular_apply, him]
    exact isConstructibleComplex_iff.mpr (heq ▸ h1)
  · exact hre ▸ ((isConstructibleComplex_iff_re_im _).mp hc).1

/-- Standard-position regular `n`-gon constructibility holds iff some nondegenerate regular
`n`-gon in the plane has all vertices constructible. -/
theorem regular_polygon_constructible_iff (n : ℕ) (hn : 3 ≤ n) :
    (∀ k : Fin n, IsConstructiblePoint ((Polygon.regular n 0 1 0).vertices k)) ↔
      (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        poly.IsRegular stdPlaneOrientation ∧
          poly.vertices ⟨0, by omega⟩ ≠ poly.vertices ⟨1, by omega⟩ ∧
          ∀ k : Fin n, IsConstructiblePoint (poly.vertices k)) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hp ↦ ⟨Polygon.regular n 0 1 0, Polygon.isRegular_regular n 0 zero_le_one 0, ?_, hp⟩,
    fun ⟨poly, hreg, hne, hp⟩ ↦ ?_⟩
  · intro heq
    have h0 : ((Polygon.regular n 0 1 0).vertices ⟨0, by omega⟩) 0 =
        ((Polygon.regular n 0 1 0).vertices ⟨1, by omega⟩) 0 :=
      congr_arg (fun z ↦ z 0) heq
    have h0_eq : ((Polygon.regular n 0 1 0).vertices ⟨0, by omega⟩) 0 = 1 := by
      simp [Polygon.regular_apply]
    have h1_eq : ((Polygon.regular n 0 1 0).vertices ⟨1, by omega⟩) 0 =
        Real.cos (2 * Real.pi / n) := by
      simp [Polygon.regular_apply]
    rw [h0_eq, h1_eq] at h0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hθ0 : 0 < 2 * Real.pi / n := div_pos (by positivity) hn_pos
    have hθπ : 2 * Real.pi / n < Real.pi := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / n) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ0.le, hθπ.le⟩ hθ0
    linarith
  · rw [regular_constructible_iff_cos hn]
    rcases Polygon.isRegular_iff_exists_regular.mp hreg with
      ⟨c, r, θ₀, _, rfl⟩ | ⟨c, r, θ₀, _, hrev⟩
    · refine cos_two_pi_div_of_regular_step hn c r θ₀ 1 (Or.inl rfl) hp hne ?_ ?_ ?_
      · refine fin2_ext_tower ?_ ?_ <;> simp [Polygon.regular_apply]
      · refine fin2_ext_tower ?_ ?_ <;> simp [Polygon.regular_apply]
      · refine fin2_ext_tower ?_ ?_
        · simp only [Fin.isValue, Polygon.regular_apply, ↓reduceIte, Nat.cast_ofNat,
            Nat.succ_eq_add_one, Nat.reduceAdd, one_mul, Matrix.cons_val_zero, add_right_inj,
            mul_eq_mul_left_iff]
          left; congr 1; ring
        · simp only [Fin.isValue, Polygon.regular_apply, one_ne_zero, ↓reduceIte, Nat.cast_ofNat,
            Nat.succ_eq_add_one, Nat.reduceAdd, one_mul, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, add_right_inj, mul_eq_mul_left_iff]
          left; congr 1; ring
    · have hpoly : ∀ k : Fin n, poly.vertices k = (Polygon.regular n c r θ₀).vertices (-k) :=
        fun k ↦ by
          have := congr_arg (fun p : Polygon _ n ↦ p.vertices (-k)) hrev
          simpa [Polygon.reverse_apply] using this
      have h0eq : poly.vertices ⟨0, by omega⟩ =
          WithLp.toLp 2 ![c 0 + r * Real.cos θ₀, c 1 + r * Real.sin θ₀] := by
        rw [hpoly ⟨0, by omega⟩, show -(⟨0, by omega⟩ : Fin n) = 0 from Fin.ext (by simp)]
        refine fin2_ext_tower ?_ ?_ <;> simp [Polygon.regular_apply]
      have h1eq : poly.vertices ⟨1, by omega⟩ = WithLp.toLp 2
          ![c 0 + r * Real.cos (θ₀ + (-1) * (2 * Real.pi / n)),
            c 1 + r * Real.sin (θ₀ + (-1) * (2 * Real.pi / n))] := by
        rw [hpoly ⟨1, by omega⟩]
        simpa using regular_neg_index_coord hn c r θ₀ (m := 1) one_pos (by omega)
      have h2eq : poly.vertices ⟨2, by omega⟩ = WithLp.toLp 2
          ![c 0 + r * Real.cos (θ₀ + 2 * ((-1) * (2 * Real.pi / n))),
            c 1 + r * Real.sin (θ₀ + 2 * ((-1) * (2 * Real.pi / n)))] := by
        rw [hpoly ⟨2, by omega⟩]
        simpa [show (-(2 : ℝ)) * (2 * Real.pi / n) = 2 * ((-1) * (2 * Real.pi / n)) by ring] using
          regular_neg_index_coord hn c r θ₀ (m := 2) two_pos (by omega)
      exact cos_two_pi_div_of_regular_step hn c r θ₀ (-1) (Or.inr rfl) hp hne h0eq h1eq h2eq

/-- A regular `n`-gon (`3 ≤ n`) is constructible iff `ℚ⟮Real.cos (2 * π / n)⟯` is
quadratically solvable over `ℚ`. -/
theorem regular_constructible_iff_isQuadraticallySolvable {n : ℕ} (hn : 3 ≤ n) :
    (∀ k : Fin n, IsConstructiblePoint ((Polygon.regular n 0 1 0).vertices k)) ↔
      IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ)
        ℚ⟮Real.cos (2 * Real.pi / n)⟯ :=
  (regular_constructible_iff_cos hn).trans (isConstructibleReal_iff_isQuadraticallySolvable _)

end RegularPolygons

/-! ### Section 3: Positive and Negative Witnesses -/

section Witnesses

open Polynomial

private lemma not_isConstructibleReal_of_cubic_minpoly {x : ℝ} {q : ℚ[X]}
    (hx : IsConstructibleReal x) (hq_irr : Irreducible q) (hq_mon : q.Monic)
    (hq_deg : q.natDegree = 3) (hq_root : aeval x q = 0) : False := by
  have hint : IsIntegral ℚ x := ⟨q, hq_mon, hq_root⟩
  have hmin : minpoly ℚ x = q := (minpoly.eq_of_irreducible_of_monic hq_irr hq_root hq_mon).symm
  have hfin : Module.finrank ℚ ↥ℚ⟮x⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hq_deg]
  obtain ⟨k, hk⟩ := isConstructibleReal_finrank_dvd_two_pow hx
  rw [hfin] at hk
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hk
  omega

/-- `Real.sqrt 2` is constructible. -/
theorem isConstructibleReal_sqrt_two : IsConstructibleReal (Real.sqrt 2) :=
  isConstructibleReal_sqrt (by norm_num) (isConstructibleReal_natCast 2)

/-- No real cube root of `2` (`x ^ 3 = 2`) is constructible (impossibility of doubling the
cube). -/
theorem not_isConstructibleReal_cubeRootTwo :
    ∀ x : ℝ, x ^ 3 = 2 → ¬ IsConstructibleReal x := by
  intro x hx3 hx
  let pZ : ℤ[X] := X ^ 3 - C 2
  have hpZ_mon : pZ.Monic := monic_X_pow_sub_C (2 : ℤ) (by decide)
  have hpZ_deg : pZ.natDegree = 3 := by
    dsimp [pZ]; compute_degree!
  have hpZ_lead : pZ.leadingCoeff = 1 := hpZ_mon.leadingCoeff
  let 𝓟 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hprime : 𝓟.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  have heis : pZ.IsEisensteinAt 𝓟 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hpZ_lead, Ideal.mem_span_singleton]; norm_num
    · intro k hk
      rw [hpZ_deg] at hk
      interval_cases k <;> simp [pZ, 𝓟]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [pZ, coeff_sub, coeff_X_pow, coeff_C_zero]
      norm_num
  have hirrZ : Irreducible pZ :=
    heis.irreducible hprime hpZ_mon.isPrimitive (by omega)
  let pQ : ℚ[X] := X ^ 3 - 2
  have hirrQ : Irreducible pQ := by
    have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hpZ_mon.isPrimitive).mp hirrZ
    simpa [pZ, pQ] using h
  have hmonQ : pQ.Monic := monic_X_pow_sub_C (2 : ℚ) (by decide)
  have hdegQ : pQ.natDegree = 3 := by dsimp [pQ]; compute_degree!
  have hroot : aeval x pQ = 0 := by
    simp only [pQ, map_sub, map_pow, aeval_X, map_ofNat]
    rw [hx3]; norm_num
  exact not_isConstructibleReal_of_cubic_minpoly hx hirrQ hmonQ hdegQ hroot

/-- The regular triangle (`3`-gon) in standard position is constructible. -/
theorem isConstructible_regular_three :
    ∀ k : Fin 3, IsConstructiblePoint ((Polygon.regular 3 0 1 0).vertices k) := by
  rw [regular_constructible_iff_cos (by decide)]
  have hcos : Real.cos (2 * Real.pi / 3) = ((-1 / 2 : ℚ) : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  simpa [hcos] using isConstructibleReal_ratCast (-1 / 2)

/-- The regular quadrilateral (square, `4`-gon) in standard position is constructible. -/
theorem isConstructible_regular_four :
    ∀ k : Fin 4, IsConstructiblePoint ((Polygon.regular 4 0 1 0).vertices k) := by
  rw [regular_constructible_iff_cos (by decide)]
  have hcos : Real.cos (2 * Real.pi / 4) = 0 := by
    rw [show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  simp [hcos]

/-- The regular `9`-gon (nonagon) is not constructible (impossibility of trisecting `60°`). -/
theorem not_isConstructible_regular_nine :
    ¬ ∀ k : Fin 9, IsConstructiblePoint ((Polygon.regular 9 0 1 0).vertices k) := by
  rw [regular_constructible_iff_cos (by decide)]
  intro hcos
  set u := 2 * Real.cos (2 * Real.pi / 9)
  have hu : IsConstructibleReal u := isConstructibleReal_mul (isConstructibleReal_natCast 2) hcos
  have h3 : Real.cos (3 * (2 * Real.pi / 9)) = -(1 / 2) := by
    rw [show 3 * (2 * Real.pi / 9 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have htriple : u ^ 3 - 3 * u + 1 = 0 := by
    have hct := Real.cos_three_mul (2 * Real.pi / 9)
    dsimp [u]
    nlinarith
  let qZ : ℤ[X] := X ^ 3 - C 3 * X ^ 2 + C 3
  have hqZ_deg : qZ.natDegree = 3 := by dsimp [qZ]; compute_degree!
  have hqZ_mon : qZ.Monic := by
    rw [Monic, leadingCoeff, hqZ_deg]; simp [qZ]
  let 𝓟 : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hprime : 𝓟.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  have heis : qZ.IsEisensteinAt 𝓟 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hqZ_mon.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro k hk
      rw [hqZ_deg] at hk
      interval_cases k <;> simp [qZ, 𝓟]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [qZ, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C_zero]
      norm_num
  have hqZ_irr : Irreducible qZ :=
    heis.irreducible hprime hqZ_mon.isPrimitive (by omega)
  let qQ : ℚ[X] := X ^ 3 - 3 * X ^ 2 + 3
  have hqQ_irr : Irreducible qQ := by
    have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hqZ_mon.isPrimitive).mp hqZ_irr
    simpa [qZ, qQ] using h
  let pQ : ℚ[X] := X ^ 3 - 3 * X + 1
  have hpQ_comp : pQ.comp (X - 1) = qQ := by
    simp only [pQ, qQ, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
    ring
  have hpQ_deg : pQ.natDegree = 3 := by dsimp [pQ]; compute_degree!
  have hpQ_mon : pQ.Monic := by
    rw [Monic, leadingCoeff, hpQ_deg]; simp [pQ, coeff_one, coeff_X]
  have hpQ_irr : Irreducible pQ := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have hd := natDegree_eq_zero_of_isUnit hu
      omega
    · have hcomp : qQ = a.comp (X - 1) * b.comp (X - 1) := by
        rw [← hpQ_comp, hab, mul_comp]
      rcases hqQ_irr.isUnit_or_isUnit hcomp with ha | hb
      · left
        have hback : (a.comp (X - 1)).comp (X + 1) = a := by
          rw [comp_assoc]; simp
        exact hback ▸ ha.map (compRingHom (X + 1))
      · right
        have hback : (b.comp (X - 1)).comp (X + 1) = b := by
          rw [comp_assoc]; simp
        exact hback ▸ hb.map (compRingHom (X + 1))
  have hroot : aeval u pQ = 0 := by
    simp only [pQ, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    exact htriple
  exact not_isConstructibleReal_of_cubic_minpoly hu hpQ_irr hpQ_mon hpQ_deg hroot

end Witnesses

end EuclideanGeometry
