module

public import PaperLib.Combinatorics.PlanarDistance.Fourier

import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Zygmund Circle Extension and Spherical Average Restriction

This module establishes the finite-field analogue of Zygmund's `L^2 → L^4` circle extension
estimate over finite fields of odd characteristic and derives, by duality and Hölder's
`(4/3, 4)` inequality, the Chapman–Erdoğan–Hart–Iosevich–Koh `L^{4/3} → L^2` circle restriction
and spherical average bounds for planar functions and finite point sets.

## Main declarations

- **Zygmund `L^4` circle extension bound**:
  - `PlanarDistance.sum_norm_circleExtension_pow_four_le`: for `ringChar F ≠ 2`, primitive
    `e : AddChar F ℂ`, nonzero quadratic radius `t ≠ 0`, and any `h : F × F → ℂ`,
    `∑ x, ‖∑ η ∈ planarCircle t, h η * e (-planarDot x η)‖ ^ 4 ≤`
    `3 * |F| ^ 2 * (∑ η ∈ planarCircle t, ‖h η‖ ^ 2) ^ 2`.
- **Spherical average and `L^{4/3} → L^2` circle restriction**:
  - `PlanarDistance.sum_norm_planarFourier_sq_planarCircle_le`: for `ringChar F ≠ 2`, primitive
    `e : AddChar F ℂ`, `f : F × F → ℂ`, and `t ≠ 0`,
    `∑ η ∈ planarCircle t, ‖planarFourier e f η‖ ^ 2 ≤`
    `√3 / |F| ^ 3 * (∑ x, ‖f x‖ ^ (4 / 3)) ^ (3 / 2)`.
  - `PlanarDistance.sum_norm_planarFourier_setIndicator_sq_planarCircle_le`,
    `PlanarDistance.sup_sum_norm_planarFourier_setIndicator_sq_planarCircle_le`: specialization to
    characteristic functions `setIndicator E` giving `√3 * |E| ^ (3 / 2) / |F| ^ 3` at each
    `t ≠ 0` and uniformly across `Finset.univ.erase 0`.
- **Concrete evaluations and zero-radius sharpness on `ZMod 5`**:
  - `PlanarDistance.sum_norm_planarFourier_horizontalLine_sq_planarCircle_one_zmod_five`,
    `PlanarDistance.exists_isPrimitive_planarFourier_planarCircle_one_zmod_five`: exact `2 / 25`
    unit-circle Fourier energy and joint non-vacuity witness for the horizontal line in
    `ZMod 5 × ZMod 5`.
  - `PlanarDistance.sum_norm_planarFourier_isotropicLine_sq_planarCircle_zero_zmod_five`,
    `PlanarDistance.lt_sum_norm_planarFourier_isotropicLine_sq_planarCircle_zero_zmod_five`: exact
    `1 / 5` zero-circle Fourier energy for the isotropic line
    `{(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}` over `ZMod 5`, strictly exceeding
    `√3 * |E| ^ (3 / 2) / 5 ^ 3 = √15 / 25` and proving `t ≠ 0` cannot be omitted.
-/

public section

namespace PlanarDistance

/-! ### Zygmund `L^4` circle extension bound -/

section Extension

/-- **Zygmund `L^4` circle extension bound**: over a finite field `F` of characteristic `≠ 2`
with primitive additive character `e : AddChar F ℂ` and nonzero quadratic radius `t ≠ 0`, the
fourth-moment sum of the circle extension of any `h : F × F → ℂ` satisfies
`∑ x, ‖∑ η ∈ planarCircle t, h η * e (-planarDot x η)‖ ^ 4 ≤`
`3 * |F| ^ 2 * (∑ η ∈ planarCircle t, ‖h η‖ ^ 2) ^ 2`. -/
theorem sum_norm_circleExtension_pow_four_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {t : F} (ht : t ≠ 0)
    (h : F × F → ℂ) :
    ∑ x : F × F, ‖∑ η ∈ planarCircle t, h η * e (-planarDot x η)‖ ^ 4 ≤
      3 * (Fintype.card F : ℝ) ^ 2 * (∑ η ∈ planarCircle t, ‖h η‖ ^ 2) ^ 2 := by
  let fiber : F × F → Finset ((F × F) × (F × F)) :=
    fun ξ ↦ (planarCircle t ×ˢ planarCircle t).filter (fun p ↦ p.1 + p.2 = ξ)
  let G : F × F → ℂ := fun ξ ↦ ∑ p ∈ fiber ξ, h p.1 * h p.2
  have hqC : ((Fintype.card F : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsq (x : F × F) :
      (∑ η ∈ planarCircle t, h η * e (-planarDot x η)) ^ 2 =
        (Fintype.card F : ℂ) ^ 2 * planarFourier e G x := by
    calc (∑ η ∈ planarCircle t, h η * e (-planarDot x η)) ^ 2
        = ∑ p ∈ planarCircle t ×ˢ planarCircle t,
            (h p.1 * h p.2) * e (-planarDot (p.1 + p.2) x) := by
          rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [planarDot_comm (p.1 + p.2) x, planarDot_add_right, neg_add, e.map_add_eq_mul]
          ring
      _ = ∑ ξ : F × F, ∑ p ∈ fiber ξ, (h p.1 * h p.2) * e (-planarDot (p.1 + p.2) x) :=
          (Finset.sum_fiberwise_of_maps_to
            (s := planarCircle t ×ˢ planarCircle t) (t := Finset.univ)
            (g := fun p ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _)
            (fun p ↦ (h p.1 * h p.2) * e (-planarDot (p.1 + p.2) x))).symm
      _ = ∑ ξ : F × F, G ξ * e (-planarDot ξ x) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          have hcongr :
              ∑ p ∈ fiber ξ, (h p.1 * h p.2) * e (-planarDot (p.1 + p.2) x) =
                ∑ p ∈ fiber ξ, (h p.1 * h p.2) * e (-planarDot ξ x) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [(Finset.mem_filter.mp hp).2]
          rw [hcongr, ← Finset.sum_mul]
      _ = (Fintype.card F : ℂ) ^ 2 * planarFourier e G x := by
          rw [planarFourier_def e G x, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
  have hnorm4 (x : F × F) :
      ‖∑ η ∈ planarCircle t, h η * e (-planarDot x η)‖ ^ 4 =
        (Fintype.card F : ℝ) ^ 4 * ‖planarFourier e G x‖ ^ 2 := by
    calc ‖∑ η ∈ planarCircle t, h η * e (-planarDot x η)‖ ^ 4
        = ‖(∑ η ∈ planarCircle t, h η * e (-planarDot x η)) ^ 2‖ ^ 2 := by
          rw [norm_pow]
          ring
      _ = ‖(Fintype.card F : ℂ) ^ 2 * planarFourier e G x‖ ^ 2 := by
          rw [hsq x]
      _ = (Fintype.card F : ℝ) ^ 4 * ‖planarFourier e G x‖ ^ 2 := by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          ring
  have hlhs :
      ∑ x : F × F, ‖∑ η ∈ planarCircle t, h η * e (-planarDot x η)‖ ^ 4 =
        (Fintype.card F : ℝ) ^ 2 * ∑ ξ : F × F, ‖G ξ‖ ^ 2 := by
    simp_rw [hnorm4, ← Finset.mul_sum, sum_norm_planarFourier_sq he G]
    have hqR : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hqR]
  have hG0_eq : G 0 = ∑ η ∈ planarCircle t, h η * h (-η) := by
    refine (Finset.sum_bij (fun η _ ↦ (η, -η)) ?_ ?_ ?_ ?_).symm
    · intro η hη
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hη, neg_mem_planarCircle_iff.mpr hη⟩, add_neg_cancel η⟩
    · intro η₁ _ η₂ _ hpair
      exact (Prod.mk.inj hpair).1
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_sum⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, _⟩
      exact ⟨p.1, hp1, Prod.ext rfl (eq_neg_of_add_eq_zero_right hp_sum).symm⟩
    · intro _ _
      rfl
  have hG0_le : ‖G 0‖ ^ 2 ≤ (∑ η ∈ planarCircle t, ‖h η‖ ^ 2) ^ 2 := by
    rw [hG0_eq]
    have htri :
        ‖∑ η ∈ planarCircle t, h η * h (-η)‖ ≤ ∑ η ∈ planarCircle t, ‖h η‖ * ‖h (-η)‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    have hsq_le :
        ‖∑ η ∈ planarCircle t, h η * h (-η)‖ ^ 2 ≤
          (∑ η ∈ planarCircle t, ‖h η‖ * ‖h (-η)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (planarCircle t)
      (fun η ↦ ‖h η‖) (fun η ↦ ‖h (-η)‖)
    have hneg_sum :
        ∑ η ∈ planarCircle t, ‖h (-η)‖ ^ 2 = ∑ η ∈ planarCircle t, ‖h η‖ ^ 2 := by
      refine Finset.sum_bij (fun η _ ↦ -η)
        (fun _ hη ↦ neg_mem_planarCircle_iff.mpr hη)
        (fun _ _ _ _ hneg ↦ neg_inj.mp hneg)
        (fun η hη ↦ ⟨-η, neg_mem_planarCircle_iff.mpr hη, neg_neg η⟩)
        (fun _ _ ↦ rfl)
    rw [hneg_sum, ← sq] at hcs
    exact hsq_le.trans hcs
  have hfiber_card {ξ : F × F} (hξ : ξ ≠ 0) : (fiber ξ).card ≤ 2 := by
    have hmaps :
        ∀ p ∈ fiber ξ, p.1 ∈ planarCircleAt 0 t ∩ planarCircleAt ξ t := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_sum⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      rw [Finset.mem_inter, planarCircleAt_zero, mem_planarCircleAt_iff]
      refine ⟨hp1, ?_⟩
      have hsub : p.1 - ξ = -p.2 := by
        rw [← hp_sum]
        abel
      rw [hsub, planarNormSq_neg]
      exact mem_planarCircle_iff.mp hp2
    have hinj : Set.InjOn Prod.fst (fiber ξ : Set ((F × F) × (F × F))) := by
      intro p hp q hq hpq
      have hp_sum : p.1 + p.2 = ξ := (Finset.mem_filter.mp hp).2
      have hq_sum : q.1 + q.2 = ξ := (Finset.mem_filter.mp hq).2
      have hpq2 : p.2 = q.2 := by
        apply add_left_cancel (a := p.1)
        rw [hp_sum, ← hq_sum, hpq]
      exact Prod.ext hpq hpq2
    exact (Finset.card_le_card_of_injOn Prod.fst hmaps hinj).trans
      (card_inter_planarCircleAt_le_two hchar ht (Ne.symm hξ))
  have hGξ_le {ξ : F × F} (hξ : ξ ≠ 0) :
      ‖G ξ‖ ^ 2 ≤ 2 * ∑ p ∈ fiber ξ, ‖h p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
    have htri : ‖G ξ‖ ≤ ∑ p ∈ fiber ξ, 1 * (‖h p.1‖ * ‖h p.2‖) := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
      rw [one_mul, norm_mul]
    have hsq_le : ‖G ξ‖ ^ 2 ≤ (∑ p ∈ fiber ξ, 1 * (‖h p.1‖ * ‖h p.2‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fiber ξ)
      (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖h p.1‖ * ‖h p.2‖)
    have hones : ∑ _ ∈ fiber ξ, (1 : ℝ) ^ 2 = ((fiber ξ).card : ℝ) := by
      simp
    have hcardR : ((fiber ξ).card : ℝ) ≤ 2 := by
      exact_mod_cast hfiber_card hξ
    have hprod_sq :
        ∑ p ∈ fiber ξ, (‖h p.1‖ * ‖h p.2‖) ^ 2 =
          ∑ p ∈ fiber ξ, ‖h p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
    rw [hones, hprod_sq] at hcs
    exact (hsq_le.trans hcs).trans
      (mul_le_mul_of_nonneg_right hcardR
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hnonzero_le :
      ∑ ξ ∈ Finset.univ.erase (0 : F × F), ‖G ξ‖ ^ 2 ≤
        2 * (∑ η ∈ planarCircle t, ‖h η‖ ^ 2) ^ 2 := by
    calc ∑ ξ ∈ Finset.univ.erase (0 : F × F), ‖G ξ‖ ^ 2
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : F × F),
            2 * ∑ p ∈ fiber ξ, ‖h p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
          Finset.sum_le_sum fun ξ hξ ↦ hGξ_le (Finset.ne_of_mem_erase hξ)
      _ = 2 * ∑ ξ ∈ Finset.univ.erase (0 : F × F),
            ∑ p ∈ fiber ξ, ‖h p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ ξ : F × F, ∑ p ∈ fiber ξ, ‖h p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = 2 * ∑ p ∈ planarCircle t ×ˢ planarCircle t, ‖h p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
          congr 1
          exact Finset.sum_fiberwise_of_maps_to
            (s := planarCircle t ×ˢ planarCircle t) (t := Finset.univ)
            (g := fun p ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _)
            (fun p ↦ ‖h p.1‖ ^ 2 * ‖h p.2‖ ^ 2)
      _ = 2 * (∑ η ∈ planarCircle t, ‖h η‖ ^ 2) ^ 2 := by
          congr 1
          rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hsumG_le : ∑ ξ : F × F, ‖G ξ‖ ^ 2 ≤ 3 * (∑ η ∈ planarCircle t, ‖h η‖ ^ 2) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F × F))]
    linarith [hG0_le, hnonzero_le]
  rw [hlhs]
  nlinarith [hsumG_le, sq_nonneg (Fintype.card F : ℝ)]

end Extension

/-! ### Spherical average and `L^{4/3} → L^2` circle restriction -/

section Restriction

/-- **`L^{4/3} → L^2` planar circle restriction (Chapman–Erdoğan–Hart–Iosevich–Koh)**: over a
finite field `F` of characteristic `≠ 2` with primitive additive character `e : AddChar F ℂ`,
for every `f : F × F → ℂ` and nonzero quadratic radius `t ≠ 0`,
`∑ η ∈ planarCircle t, ‖planarFourier e f η‖ ^ 2 ≤`
`√3 / |F| ^ 3 * (∑ x, ‖f x‖ ^ (4 / 3)) ^ (3 / 2)`. -/
theorem sum_norm_planarFourier_sq_planarCircle_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : F × F → ℂ) {t : F} (ht : t ≠ 0) :
    ∑ η ∈ planarCircle t, ‖planarFourier e f η‖ ^ 2 ≤
      Real.sqrt 3 / (Fintype.card F : ℝ) ^ 3 *
        (∑ x : F × F, ‖f x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set S : ℝ := ∑ η ∈ planarCircle t, ‖planarFourier e f η‖ ^ 2
  set M : ℝ := ∑ x : F × F, ‖f x‖ ^ (4 / 3 : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    positivity
  let h : F × F → ℂ := fun η ↦ star (planarFourier e f η)
  let a : F × F → ℝ := fun x ↦ ‖∑ η ∈ planarCircle t, h η * e (-planarDot x η)‖
  have hdual_eq :
      (S : ℂ) =
        ((Fintype.card F : ℂ) ^ 2)⁻¹ *
          ∑ x : F × F, f x * ∑ η ∈ planarCircle t, h η * e (-planarDot x η) := by
    have hconj (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj']
    calc (S : ℂ)
        = ∑ η ∈ planarCircle t, h η * planarFourier e f η := by
          simp only [S, h, Complex.ofReal_sum, Complex.ofReal_pow]
          refine Finset.sum_congr rfl fun η _ ↦ (hconj _).symm
      _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ η ∈ planarCircle t, ∑ x : F × F, f x * (h η * e (-planarDot x η)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [planarFourier_def, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ x : F × F, f x * ∑ η ∈ planarCircle t, h η * e (-planarDot x η) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hq2S_le : q ^ 2 * S ≤ ∑ x : F × F, ‖f x‖ * a x := by
    have hnorm_S : S = ‖(S : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
    have hS_le : S ≤ (q ^ 2)⁻¹ * ∑ x : F × F, ‖f x‖ * a x := by
      rw [hnorm_S, hdual_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ norm_mul _ _)
    calc q ^ 2 * S
        ≤ q ^ 2 * ((q ^ 2)⁻¹ * ∑ x : F × F, ‖f x‖ * a x) :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
      _ = ∑ x : F × F, ‖f x‖ * a x := by
          field_simp [hq_pos.ne']
  have hsplit (x : F × F) :
      ‖f x‖ * a x = ‖f x‖ ^ (2 / 3 : ℝ) * (‖f x‖ ^ (1 / 3 : ℝ) * a x) := by
    rw [← mul_assoc, ← Real.rpow_add' (norm_nonneg _) (by norm_num),
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hrpow_sq1 (x : F × F) : (‖f x‖ ^ (2 / 3 : ℝ)) ^ 2 = ‖f x‖ ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (‖f x‖ ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hrpow_sq2 (x : F × F) :
      (‖f x‖ ^ (1 / 3 : ℝ) * a x) ^ 2 = ‖f x‖ ^ (2 / 3 : ℝ) * a x ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (‖f x‖ ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hcs1 :
      (∑ x : F × F, ‖f x‖ * a x) ^ 2 ≤ M * ∑ x : F × F, ‖f x‖ ^ (2 / 3 : ℝ) * a x ^ 2 := by
    simp_rw [hsplit]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : F × F ↦ ‖f x‖ ^ (2 / 3 : ℝ))
      (fun x : F × F ↦ ‖f x‖ ^ (1 / 3 : ℝ) * a x)
    simp_rw [hrpow_sq1, hrpow_sq2] at h1
    exact h1
  have hcs2 :
      (∑ x : F × F, ‖f x‖ ^ (2 / 3 : ℝ) * a x ^ 2) ^ 2 ≤ M * ∑ x : F × F, a x ^ 4 := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : F × F ↦ ‖f x‖ ^ (2 / 3 : ℝ))
      (fun x : F × F ↦ a x ^ 2)
    have ha4 (x : F × F) : (a x ^ 2) ^ 2 = a x ^ 4 := by ring
    simp_rw [hrpow_sq1, ha4] at h2
    exact h2
  have hholder : (q ^ 2 * S) ^ 4 ≤ M ^ 3 * ∑ x : F × F, a x ^ 4 := by
    have hpow4 : (q ^ 2 * S) ^ 4 ≤ (∑ x : F × F, ‖f x‖ * a x) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hq2S_le 4
    calc (q ^ 2 * S) ^ 4
        ≤ ((∑ x : F × F, ‖f x‖ * a x) ^ 2) ^ 2 := by
          calc (q ^ 2 * S) ^ 4 ≤ (∑ x : F × F, ‖f x‖ * a x) ^ 4 := hpow4
            _ = ((∑ x : F × F, ‖f x‖ * a x) ^ 2) ^ 2 := by ring
      _ ≤ (M * ∑ x : F × F, ‖f x‖ ^ (2 / 3 : ℝ) * a x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = M ^ 2 * (∑ x : F × F, ‖f x‖ ^ (2 / 3 : ℝ) * a x ^ 2) ^ 2 := by ring
      _ ≤ M ^ 2 * (M * ∑ x : F × F, a x ^ 4) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = M ^ 3 * ∑ x : F × F, a x ^ 4 := by ring
  have hext : ∑ x : F × F, a x ^ 4 ≤ 3 * q ^ 2 * S ^ 2 := by
    have hh_norm : ∑ η ∈ planarCircle t, ‖h η‖ ^ 2 = S :=
      Finset.sum_congr rfl fun η _ ↦ by simp [h]
    simpa [a, q, hh_norm] using sum_norm_circleExtension_pow_four_le hchar he ht h
  have hpoly : (q ^ 3 * S) ^ 2 * (q ^ 2 * S ^ 2) ≤ (3 * M ^ 3) * (q ^ 2 * S ^ 2) := by
    have hstep : (q ^ 2 * S) ^ 4 ≤ M ^ 3 * (3 * q ^ 2 * S ^ 2) :=
      hholder.trans (mul_le_mul_of_nonneg_left hext (pow_nonneg hM_nn 3))
    linarith
  have hsq_final : (q ^ 3 * S) ^ 2 ≤ (Real.sqrt 3 * M ^ (3 / 2 : ℝ)) ^ 2 := by
    have hcancel : (q ^ 3 * S) ^ 2 ≤ 3 * M ^ 3 :=
      le_of_mul_le_mul_right hpoly (by positivity)
    have hrhs_sq : (Real.sqrt 3 * M ^ (3 / 2 : ℝ)) ^ 2 = 3 * M ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num),
        ← Real.rpow_natCast (M ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hM_nn]
      norm_num
    rwa [hrhs_sq]
  have hlin : q ^ 3 * S ≤ Real.sqrt 3 * M ^ (3 / 2 : ℝ) := by
    have hnn_lhs : 0 ≤ q ^ 3 * S := by positivity
    have hnn_rhs : 0 ≤ Real.sqrt 3 * M ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hlin

/-- **Spherical average bound for finite point sets**: over a finite field `F` of characteristic
`≠ 2` with primitive additive character `e : AddChar F ℂ`, for every finite subset
`E : Finset (F × F)` and nonzero quadratic radius `t ≠ 0`,
`∑ η ∈ planarCircle t, ‖planarFourier e (setIndicator E) η‖ ^ 2 ≤`
`√3 * |E| ^ (3 / 2) / |F| ^ 3`. -/
theorem sum_norm_planarFourier_setIndicator_sq_planarCircle_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (E : Finset (F × F)) {t : F} (ht : t ≠ 0) :
    ∑ η ∈ planarCircle t, ‖planarFourier e (setIndicator E) η‖ ^ 2 ≤
      Real.sqrt 3 * (E.card : ℝ) ^ (3 / 2 : ℝ) / (Fintype.card F : ℝ) ^ 3 := by
  have h := sum_norm_planarFourier_sq_planarCircle_le hchar he (setIndicator E) ht
  have hsum : ∑ x : F × F, ‖setIndicator E x‖ ^ (4 / 3 : ℝ) = (E.card : ℝ) := by
    have hterm (x : F × F) : ‖setIndicator E x‖ ^ (4 / 3 : ℝ) = if x ∈ E then 1 else 0 := by
      by_cases hx : x ∈ E <;> simp [setIndicator_apply, hx]
    simp_rw [hterm]
    simp
  rw [hsum, div_mul_eq_mul_div] at h
  exact h

/-- **Uniform spherical average bound over all nonzero radii**: over a finite field `F` of
characteristic `≠ 2` with primitive additive character `e : AddChar F ℂ`, the maximum over
`t ∈ Finset.univ.erase 0` of `∑ η ∈ planarCircle t, ‖planarFourier e (setIndicator E) η‖ ^ 2` is
at most `√3 * |E| ^ (3 / 2) / |F| ^ 3`. -/
theorem sup_sum_norm_planarFourier_setIndicator_sq_planarCircle_le {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (E : Finset (F × F)) :
    (Finset.univ.erase (0 : F)).sup'
        ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩⟩
        (fun t ↦ ∑ η ∈ planarCircle t, ‖planarFourier e (setIndicator E) η‖ ^ 2) ≤
      Real.sqrt 3 * (E.card : ℝ) ^ (3 / 2 : ℝ) / (Fintype.card F : ℝ) ^ 3 := by
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  exact sum_norm_planarFourier_setIndicator_sq_planarCircle_le hchar he E
    (Finset.ne_of_mem_erase ht)

end Restriction

/-! ### Concrete evaluations and zero-radius sharpness on `ZMod 5` -/

section Witnesses

/-- Over `ZMod 5`, for every primitive additive character `e : AddChar (ZMod 5) ℂ`, the horizontal
line `{(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}` has unit-circle Fourier energy `2 / 25`. -/
theorem sum_norm_planarFourier_horizontalLine_sq_planarCircle_one_zmod_five
    {e : AddChar (ZMod 5) ℂ} (he : e.IsPrimitive) :
    ∑ η ∈ planarCircle (1 : ZMod 5),
        ‖planarFourier e
          (setIndicator {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}) η‖ ^ 2 =
      2 / 25 := by
  let H : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}
  have hH_img : H = Finset.univ.image (fun k : ZMod 5 ↦ (k, (0 : ZMod 5))) := by decide
  have hfour (η : ZMod 5 × ZMod 5) :
      ‖planarFourier e (setIndicator H) η‖ ^ 2 = if η.1 = 0 then (1 / 25 : ℝ) else 0 := by
    have hsum :
        ∑ x : ZMod 5 × ZMod 5, setIndicator H x * e (-planarDot x η) =
          if η.1 = 0 then (5 : ℂ) else 0 := by
      calc ∑ x : ZMod 5 × ZMod 5, setIndicator H x * e (-planarDot x η)
          = ∑ x ∈ H, e (-planarDot x η) := by
            simp [setIndicator_apply]
        _ = ∑ k : ZMod 5, e (k * (-η.1)) := by
            rw [hH_img, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [planarDot_apply]
            congr 1
            ring
        _ = if η.1 = 0 then (5 : ℂ) else 0 := by
            rw [AddChar.sum_mulShift (-η.1) he]
            simp [neg_eq_zero, ZMod.card]
    rw [planarFourier_def, hsum, ZMod.card]
    by_cases hη1 : η.1 = 0
    · simp only [hη1, ↓reduceIte, Nat.cast_ofNat]
      norm_num
    · simp [hη1]
  change ∑ η ∈ planarCircle (1 : ZMod 5), ‖planarFourier e (setIndicator H) η‖ ^ 2 = 2 / 25
  simp_rw [hfour]
  have hcard : ((planarCircle (1 : ZMod 5)).filter (fun η ↦ η.1 = 0)).card = 2 := by decide
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  norm_num

/-- Non-vacuity witness on `ZMod 5`: there exists a primitive additive character
`e : AddChar (ZMod 5) ℂ` for which the `5`-element horizontal line has strictly positive
unit-circle Fourier energy (`2 / 25`) satisfying the spherical average restriction bound. -/
theorem exists_isPrimitive_planarFourier_planarCircle_one_zmod_five :
    ∃ e : AddChar (ZMod 5) ℂ, e.IsPrimitive ∧
      let H : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}
      0 < ∑ η ∈ planarCircle (1 : ZMod 5), ‖planarFourier e (setIndicator H) η‖ ^ 2 ∧
        ∑ η ∈ planarCircle (1 : ZMod 5), ‖planarFourier e (setIndicator H) η‖ ^ 2 ≤
          Real.sqrt 3 * (H.card : ℝ) ^ (3 / 2 : ℝ) / (Fintype.card (ZMod 5) : ℝ) ^ 3 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 5
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  refine ⟨ZMod.stdAddChar, he, ?_,
    sum_norm_planarFourier_setIndicator_sq_planarCircle_le hchar he _ one_ne_zero⟩
  rw [sum_norm_planarFourier_horizontalLine_sq_planarCircle_one_zmod_five he]
  norm_num

/-- Over `ZMod 5`, for every primitive additive character `e : AddChar (ZMod 5) ℂ`, the isotropic
line `{(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}` has zero-circle Fourier energy `1 / 5`. -/
theorem sum_norm_planarFourier_isotropicLine_sq_planarCircle_zero_zmod_five
    {e : AddChar (ZMod 5) ℂ} (he : e.IsPrimitive) :
    ∑ η ∈ planarCircle (0 : ZMod 5),
        ‖planarFourier e
          (setIndicator {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}) η‖ ^ 2 =
      1 / 5 := by
  let E : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}
  have hE_img : E = Finset.univ.image (fun k : ZMod 5 ↦ (k, 2 * k)) := by decide
  have hfour (η : ZMod 5 × ZMod 5) :
      ‖planarFourier e (setIndicator E) η‖ ^ 2 =
        if η.1 + 2 * η.2 = 0 then (1 / 25 : ℝ) else 0 := by
    have hsum :
        ∑ x : ZMod 5 × ZMod 5, setIndicator E x * e (-planarDot x η) =
          if η.1 + 2 * η.2 = 0 then (5 : ℂ) else 0 := by
      calc ∑ x : ZMod 5 × ZMod 5, setIndicator E x * e (-planarDot x η)
          = ∑ x ∈ E, e (-planarDot x η) := by
            simp [setIndicator_apply]
        _ = ∑ k : ZMod 5, e (k * -(η.1 + 2 * η.2)) := by
            rw [hE_img, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [planarDot_apply]
            congr 1
            ring
        _ = if η.1 + 2 * η.2 = 0 then (5 : ℂ) else 0 := by
            rw [AddChar.sum_mulShift (-(η.1 + 2 * η.2)) he]
            simp only [neg_eq_zero, ZMod.card]
            norm_cast
    rw [planarFourier_def, hsum, ZMod.card]
    by_cases hη : η.1 + 2 * η.2 = 0
    · simp only [hη, ↓reduceIte, Nat.cast_ofNat]
      norm_num
    · simp [hη]
  change ∑ η ∈ planarCircle (0 : ZMod 5), ‖planarFourier e (setIndicator E) η‖ ^ 2 = 1 / 5
  simp_rw [hfour]
  have hcard : ((planarCircle (0 : ZMod 5)).filter (fun η ↦ η.1 + 2 * η.2 = 0)).card = 5 := by
    decide
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  norm_num

/-- Sharpness witness showing the `t ≠ 0` hypothesis in
`sum_norm_planarFourier_setIndicator_sq_planarCircle_le` cannot be omitted: over `ZMod 5`, for
every primitive additive character `e : AddChar (ZMod 5) ℂ` and the `5`-element isotropic line
`E = {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}`, the zero-circle Fourier energy is `1 / 5`, which
strictly exceeds `√3 * |E| ^ (3 / 2) / 5 ^ 3 = √15 / 25`. -/
theorem lt_sum_norm_planarFourier_isotropicLine_sq_planarCircle_zero_zmod_five
    {e : AddChar (ZMod 5) ℂ} (he : e.IsPrimitive) :
    let E : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}
    Real.sqrt 3 * (E.card : ℝ) ^ (3 / 2 : ℝ) / (Fintype.card (ZMod 5) : ℝ) ^ 3 <
      ∑ η ∈ planarCircle (0 : ZMod 5), ‖planarFourier e (setIndicator E) η‖ ^ 2 := by
  intro E
  have hcard : E.card = 5 := by decide
  rw [sum_norm_planarFourier_isotropicLine_sq_planarCircle_zero_zmod_five he, hcard, ZMod.card]
  simp only [Nat.cast_ofNat]
  have hrhs_sq :
      (Real.sqrt 3 * (5 : ℝ) ^ (3 / 2 : ℝ) / (5 : ℝ) ^ 3) ^ 2 = 3 / 125 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast ((5 : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hnn : 0 ≤ Real.sqrt 3 * (5 : ℝ) ^ (3 / 2 : ℝ) / (5 : ℝ) ^ 3 := by positivity
  nlinarith [hrhs_sq]

end Witnesses

end PlanarDistance
