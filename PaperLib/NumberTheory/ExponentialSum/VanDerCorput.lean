module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import Mathlib.Algebra.Order.Chebyshev

/-!
# Weyl--van der Corput Differencing and Bilinear Linear-Phase Exponential Sums

This module develops two foundational analytic-number-theoretic tools in `CircleMethod`, built on
`CircleMethod.stdExp` and the rational-approximation sum bounds from
`PaperLib.NumberTheory.Analytic.FareyArcs`:

- **Weyl--van der Corput inequality** (Graham--Kolesnik Lemma 2.5) in symmetric, folded real-part,
  and support-free $\mathbb{N}$-indexed forms (`CircleMethod.norm_sum_sq_le_weylVanDerCorput`,
  `CircleMethod.norm_sum_sq_le_weylVanDerCorput_re`,
  `CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput`).
- **Bilinear linear-phase exponential sum bounds** on dyadic hyperbolic and rectangular regions
  (`CircleMethod.norm_bilinear_hyp_stdExp_sq_le`,
  `CircleMethod.norm_bilinear_hyp_stdExp_le_half_pow`,
  `CircleMethod.norm_bilinear_hyp_stdExp_le_quarter_pow`,
  `CircleMethod.norm_bilinear_stdExp_le_quarter_pow`).

For smooth derivative-scale conditions, Graham--Kolesnik $s$-monomial phase classes, the
Kusmin--Landau inequality, van der Corput's $(1/2, 1/2)$ theorem, and exponent pairs, see
`PaperLib.NumberTheory.ExponentialSum.ExponentPair`.

## Main declarations

- `CircleMethod.norm_sum_sq_le_weylVanDerCorput`,
  `CircleMethod.norm_sum_sq_le_weylVanDerCorput_re`,
  `CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput`: Weyl--van der Corput inequalities.
- `CircleMethod.norm_bilinear_hyp_stdExp_sq_le`,
  `CircleMethod.norm_bilinear_hyp_stdExp_le_half_pow`,
  `CircleMethod.norm_bilinear_hyp_stdExp_le_quarter_pow`,
  `CircleMethod.norm_bilinear_stdExp_le_quarter_pow`: bilinear linear-phase exponential sum bounds.
-/

public section

namespace CircleMethod

/-! ### Weyl--van der Corput inequality -/

private lemma norm_sq_sum_eq_re_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * star (f j)).re := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 = ((∑ i ∈ s, f i) * star (∑ i ∈ s, f i)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, star_sum, Finset.sum_mul]; simp only [Finset.mul_sum, Complex.re_sum]

private lemma sum_Ioc_shift_eq {a : ℤ} {M H r : ℕ} {f : ℤ → ℂ} (hr : r < H)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → f m = 0) :
    ∑ n ∈ Finset.Ioc a (a + (M + H : ℕ)), f (n - r) = ∑ m ∈ Finset.Ioc a (a + M), f m := by
  have hsub : (Finset.Ioc a (a + (M + H : ℕ))).filter (fun n ↦ n - (r : ℤ) ∈ Finset.Ioc a (a + M)) =
      (Finset.Ioc a (a + M)).image (fun m ↦ m + (r : ℤ)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨n - r, ⟨h1, h2⟩, sub_add_cancel n r⟩,
      fun ⟨m, ⟨h1, h2⟩, heq⟩ ↦ ⟨⟨by omega, by omega⟩, by omega, by omega⟩⟩
  rw [← Finset.sum_filter_of_ne (p := fun n ↦ n - (r : ℤ) ∈ Finset.Ioc a (a + M))]
  · rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_sub_cancel_right]
  · intro n _ hne; by_contra hnot; exact hne (hsupp (n - r) hnot)

private lemma card_filter_sub_eq (H : ℕ) {h : ℤ} (hh : h ∈ Finset.Ioo (-(H : ℤ)) H) :
    (((Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h)).card : ℝ) =
      (H : ℝ) - |(h : ℝ)| := by
  rw [Finset.mem_Ioo] at hh
  set k : ℕ := h.natAbs
  have hcard : ((Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h)).card =
      H - k := by
    by_cases h0 : 0 ≤ h
    · have hk : (k : ℤ) = h := Int.natAbs_of_nonneg h0
      have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h) =
          (Finset.range (H - k)).image (fun r₁ ↦ (r₁, r₁ + k)) := by
        ext ⟨r₁, r₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨r₁, by omega, rfl, by omega⟩,
          fun ⟨_, _, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj e).1), Finset.card_range]
    · have hk : (k : ℤ) = -h := by omega
      have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h) =
          (Finset.range (H - k)).image (fun r₂ ↦ (r₂ + k, r₂)) := by
        ext ⟨r₁, r₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨r₂, by omega, by omega, rfl⟩,
          fun ⟨_, _, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj e).2), Finset.card_range]
  rw [hcard, Nat.cast_sub (by omega : k ≤ H)]
  have hkR : (k : ℝ) = |(h : ℝ)| := by
    dsimp [k]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hkR]

/-- Weyl--van der Corput inequality (symmetric form): for any complex sequence $\xi$ supported on
$(a, a + M] \cap \mathbb{Z}$ and any shift parameter $H \ge 1$,
$$\Bigl|\sum_{a < m \le a + M} \xi(m)\Bigr|^2 \le \frac{M + H}{H} \sum_{|h| < H}
\Bigl(1 - \frac{|h|}{H}\Bigr) \mathrm{Re} \sum_{a < m \le a + M} \xi(m)\,\overline{\xi(m - h)}.$$ -/
theorem norm_sum_sq_le_weylVanDerCorput {a : ℤ} {M H : ℕ} {ξ : ℤ → ℂ} (hH : 1 ≤ H)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → ξ m = 0) :
    ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2 ≤
      ((M + H : ℝ) / H) *
        ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  set J : Finset ℤ := Finset.Ioc a (a + (M + H : ℕ))
  have hJ_card : (J.card : ℝ) = (M : ℝ) + H := by
    rw [show J.card = M + H by rw [Int.card_Ioc]; omega, Nat.cast_add]
  have havg : (H : ℂ) * ∑ m ∈ Finset.Ioc a (a + M), ξ m =
      ∑ n ∈ J, ∑ r ∈ Finset.range H, ξ (n - r) := by
    rw [Finset.sum_comm]
    calc (H : ℂ) * ∑ m ∈ Finset.Ioc a (a + M), ξ m
        = ∑ _r ∈ Finset.range H, ∑ m ∈ Finset.Ioc a (a + M), ξ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun _ hr ↦
          (sum_Ioc_shift_eq (Finset.mem_range.mp hr) hsupp).symm
  have hcs : (H : ℝ) ^ 2 * ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2 ≤
      ((M : ℝ) + H) * ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 := by
    calc (H : ℝ) ^ 2 * ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2
        = ‖∑ n ∈ J, ∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 := by
          rw [← havg, norm_mul, Complex.norm_natCast, mul_pow]
      _ ≤ (∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (J.card : ℝ) * ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [hJ_card]
  let F : ℤ → ℝ := fun h ↦ (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re
  have hexpand : ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 =
      (H : ℝ) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, (1 - |(h : ℝ)| / H) * F h := by
    have h1 : ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 =
        ∑ p ∈ Finset.range H ×ˢ Finset.range H, F ((p.2 : ℤ) - p.1) := by
      calc ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2
          = ∑ n ∈ J, ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
              (ξ (n - r₁) * star (ξ (n - r₂))).re :=
            Finset.sum_congr rfl fun n _ ↦ norm_sq_sum_eq_re_double_sum _ _
        _ = ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
              ∑ n ∈ J, (ξ (n - r₁) * star (ξ (n - r₂))).re := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H, F ((r₂ : ℤ) - r₁) := by
            refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
            rw [← Complex.re_sum]
            have hsh := sum_Ioc_shift_eq (r := r₁)
              (f := fun m ↦ ξ m * star (ξ (m - ((r₂ : ℤ) - r₁))))
              (Finset.mem_range.mp hr₁) (fun m hm ↦ by rw [hsupp m hm, zero_mul])
            have hprod : ∑ n ∈ J, ξ (n - r₁) * star (ξ (n - r₂)) =
                ∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - ((r₂ : ℤ) - r₁))) :=
              (Finset.sum_congr rfl fun _ _ ↦ by rw [sub_sub_sub_cancel_right]).trans hsh
            rw [hprod]
        _ = _ := by rw [Finset.sum_product]
    have hmaps : ∀ p ∈ Finset.range H ×ˢ Finset.range H,
        ((p.2 : ℤ) - p.1) ∈ Finset.Ioo (-(H : ℤ)) H := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; rw [Finset.mem_Ioo]; omega
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
      nsmul_eq_mul, card_filter_sub_eq H hh, ← mul_assoc,
      show (H : ℝ) * (1 - |(h : ℝ)| / H) = (H : ℝ) - |(h : ℝ)| by field_simp]
  rw [hexpand] at hcs
  exact ((le_div_iff₀' (sq_pos_of_pos hH_pos)).mpr hcs).trans_eq (by dsimp [F]; field_simp)

private lemma sum_Ioc_shift_sub_eq_add {a : ℤ} {M : ℕ} {ξ : ℤ → ℂ} (h : ℤ)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → ξ m = 0) :
    ∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h)) =
      ∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m) := by
  have h1 := (Finset.sum_filter_of_ne (s := Finset.Ioc a (a + M))
    (p := fun m ↦ m - h ∈ Finset.Ioc a (a + M)) (f := fun m ↦ ξ m * star (ξ (m - h))) fun m _ e ↦ by
      by_contra hnot; exact e (by rw [hsupp (m - h) hnot, star_zero, mul_zero])).symm
  have h2 := (Finset.sum_filter_of_ne (s := Finset.Ioc a (a + M))
    (p := fun m ↦ m + h ∈ Finset.Ioc a (a + M)) (f := fun m ↦ ξ (m + h) * star (ξ m)) fun m _ e ↦ by
      by_contra hnot; exact e (by rw [hsupp (m + h) hnot, zero_mul])).symm
  rw [h1, h2]
  refine Finset.sum_nbij (fun m ↦ m - h) ?_ (fun _ _ _ _ e ↦ sub_left_inj.mp e) ?_
    (fun _ _ ↦ by rw [sub_add_cancel])
  · intro m hm; rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.2, by simpa [sub_add_cancel] using hm.1⟩
  · intro m' hm'
    rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_filter] at hm'
    exact ⟨m' + h, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm'.2, by simpa using hm'.1⟩),
      add_sub_cancel_right m' h⟩

/-- Weyl--van der Corput inequality (folded real-part form): separating the diagonal $h = 0$ and
pairing $\pm h$ for $1 \le h < H$ gives
$$\Bigl|\sum_{a < m \le a + M} \xi(m)\Bigr|^2 \le \frac{M + H}{H} \sum_{a < m \le a + M} |\xi(m)|^2
+ \frac{2(M + H)}{H} \sum_{1 \le h < H} \Bigl(1 - \frac{h}{H}\Bigr)
\mathrm{Re} \sum_{a < m \le a + M} \xi(m + h)\,\overline{\xi(m)}.$$ -/
theorem norm_sum_sq_le_weylVanDerCorput_re {a : ℤ} {M H : ℕ} {ξ : ℤ → ℂ} (hH : 1 ≤ H)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → ξ m = 0) :
    ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2 ≤
      ((M + H : ℝ) / H) * ∑ m ∈ Finset.Ioc a (a + M), ‖ξ m‖ ^ 2 +
        (2 * (M + H : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re := by
  refine (norm_sum_sq_le_weylVanDerCorput hH hsupp).trans_eq ?_
  let G : ℤ → ℝ := fun h ↦
    (1 - |(h : ℝ)| / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re
  have hpart : Finset.Ioo (-(H : ℤ)) H =
      insert 0 ((Finset.Ico 1 H).image (fun h : ℕ ↦ (h : ℤ)) ∪
        (Finset.Ico 1 H).image (fun h : ℕ ↦ -(h : ℤ))) := by
    ext z; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, by rintro (rfl | ⟨_, ⟨_, _⟩, rfl⟩ | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega⟩
    rcases lt_trichotomy z 0 with _ | rfl | _
    · exact Or.inr (Or.inr ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩)
  have hsum_eq : ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, G h =
      G 0 + ∑ h ∈ Finset.Ico 1 H, (G (h : ℤ) + G (-(h : ℤ))) := by
    rw [hpart, Finset.sum_insert (by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or, not_exists, not_and]
        exact ⟨fun _ ⟨_, _⟩ _ ↦ by omega, fun _ ⟨_, _⟩ _ ↦ by omega⟩),
      Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        simp only [Finset.mem_image, Finset.mem_Ico] at h1 h2
        rcases h1 with ⟨_, ⟨_, _⟩, rfl⟩; rcases h2 with ⟨_, ⟨_, _⟩, _⟩; omega),
      Finset.sum_image (f := G) (g := fun h : ℕ ↦ (h : ℤ)) (fun _ _ _ _ e ↦ Int.ofNat.inj e),
      Finset.sum_image (f := G) (g := fun h : ℕ ↦ -(h : ℤ))
        (fun _ _ _ _ e ↦ Int.ofNat.inj (neg_inj.mp e)), ← Finset.sum_add_distrib]
  have hG0 : G 0 = ∑ m ∈ Finset.Ioc a (a + M), ‖ξ m‖ ^ 2 := by
    change (1 - |((0 : ℤ) : ℝ)| / H) *
      (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - 0))).re = _
    simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, one_mul, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpair : ∀ h : ℕ, G (h : ℤ) + G (-(h : ℤ)) =
      2 * ((1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re) := by
    intro h
    have hpos : (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re =
        (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re := by
      rw [sum_Ioc_shift_sub_eq_add (h : ℤ) hsupp]
    have hneg : (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - -(h : ℤ)))).re =
        (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re := by
      simp only [sub_neg_eq_add, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← show star (ξ (m + h) * star (ξ m)) = ξ m * star (ξ (m + h)) by
        rw [star_mul, star_star, mul_comm], Complex.star_def, Complex.conj_re]
    change (1 - |((h : ℤ) : ℝ)| / H) *
        (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re +
      (1 - |((-(h : ℤ) : ℤ) : ℝ)| / H) *
        (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - -(h : ℤ)))).re = _
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h), hpos, hneg]
    ring
  change ((M + H : ℝ) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, G h = _
  rw [hsum_eq, hG0, Finset.sum_congr rfl (fun h _ ↦ hpair h), ← Finset.mul_sum]; ring

private lemma sum_Ioc_nat_eq_sum_Ioc_int {α : Type*} [AddCommMonoid α] (M₁ M₂ : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.Ioc M₁ M₂, f m =
      ∑ z ∈ Finset.Ioc (M₁ : ℤ) ((M₁ : ℤ) + (M₂ - M₁ : ℕ)), f z.toNat := by
  refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) (fun m hm ↦ by rw [Finset.mem_Ioc] at hm ⊢; omega)
    (fun _ _ _ _ e ↦ Int.ofNat.inj e) (fun z hz ↦ ?_) (fun _ _ ↦ by simp)
  rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hz
  exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
    Int.toNat_of_nonneg (by omega)⟩

/-- Weyl--van der Corput inequality on a natural-number interval $(M_1, M_2]$ without any external
support assumption: for any $\xi : \mathbb{N} \to \mathbb{C}$ and $H \ge 1$,
$$\Bigl|\sum_{M_1 < m \le M_2} \xi(m)\Bigr|^2 \le \frac{(M_2 - M_1) + H}{H}
\sum_{M_1 < m \le M_2} |\xi(m)|^2 + \frac{2((M_2 - M_1) + H)}{H} \sum_{1 \le h < H}
\Bigl(1 - \frac{h}{H}\Bigr) \mathrm{Re}
\sum_{M_1 < m \le M_2 - h} \xi(m + h)\,\overline{\xi(m)}.$$ -/
theorem norm_sum_Ioc_nat_sq_le_weylVanDerCorput {M₁ M₂ H : ℕ} {ξ : ℕ → ℂ} (hH : 1 ≤ H) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, ξ m‖ ^ 2 ≤
      (((M₂ - M₁ : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M₁ M₂, ‖ξ m‖ ^ 2 +
        (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M₁ (M₂ - h), ξ (m + h) * star (ξ m)).re := by
  let I : Finset ℤ := Finset.Ioc (M₁ : ℤ) ((M₁ : ℤ) + (M₂ - M₁ : ℕ))
  let ξZ : ℤ → ℂ := fun m ↦ if m ∈ I then ξ m.toNat else 0
  have hsum_eq : ∑ m ∈ Finset.Ioc M₁ M₂, ξ m = ∑ m ∈ I, ξZ m :=
    (sum_Ioc_nat_eq_sum_Ioc_int M₁ M₂ ξ).trans (Finset.sum_congr rfl fun _ hz ↦ by simp [ξZ, hz])
  have hnorm_eq : ∑ m ∈ Finset.Ioc M₁ M₂, ‖ξ m‖ ^ 2 = ∑ m ∈ I, ‖ξZ m‖ ^ 2 :=
    (sum_Ioc_nat_eq_sum_Ioc_int M₁ M₂ (‖ξ ·‖ ^ 2)).trans
      (Finset.sum_congr rfl fun _ hz ↦ by simp [ξZ, hz])
  have hshift_eq : ∀ h ∈ Finset.Ico 1 H,
      ∑ m ∈ Finset.Ioc M₁ (M₂ - h), ξ (m + h) * star (ξ m) =
        ∑ m ∈ I, ξZ (m + h) * star (ξZ m) := by
    intro h _
    rw [(Finset.sum_filter_of_ne (s := I) (p := fun m ↦ m + (h : ℤ) ∈ I) fun m _ e ↦ by
      by_contra hnot; exact e (by simp [ξZ, hnot])).symm]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun _ hm ↦ by rw [Finset.mem_Ioc] at hm; simp only [I, Finset.mem_filter, Finset.mem_Ioc]
                     omega)
      (fun _ _ _ _ e ↦ Int.ofNat.inj e) (fun z hz ↦ ?_) (fun m hm ↦ ?_)
    · rw [Set.mem_image]; simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · rw [Finset.mem_Ioc] at hm
      have hm1 : (m : ℤ) ∈ I := by simp only [I, Finset.mem_Ioc]; omega
      have hm2 : (m : ℤ) + (h : ℤ) ∈ I := by simp only [I, Finset.mem_Ioc]; omega
      simp [ξZ, hm1, hm2, show ((m : ℤ) + (h : ℤ)).toNat = m + h by omega]
  rw [hsum_eq, hnorm_eq]
  refine (norm_sum_sq_le_weylVanDerCorput_re (a := (M₁ : ℤ)) (M := M₂ - M₁) (ξ := ξZ) hH
    fun _ hm ↦ by simp only [ξZ, I, hm, ↓reduceIte]).trans_eq ?_
  congr 2; exact Finset.sum_congr rfl fun h hh ↦ by rw [hshift_eq h hh]

/-! ### Bilinear linear-phase exponential sum bounds -/

private lemma filter_hyp_eq_Ioc {N m₁ m₂ : ℕ} {X : ℝ} (hm₁ : 1 ≤ m₁) :
    (Finset.Ioc N (2 * N)).filter
        (fun n ↦ ((m₁ * n : ℕ) : ℝ) ≤ X ∧ ((m₂ * n : ℕ) : ℝ) ≤ X) =
      Finset.Ioc N (max N (min (2 * N) ⌊X / (max m₁ m₂ : ℕ)⌋₊)) := by
  set d : ℕ := max m₁ m₂
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le hm₁ (le_max_left m₁ m₂))
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hn1, hn2⟩, hm1X, hm2X⟩
    refine ⟨hn1, Or.inr ⟨hn2, Nat.le_floor ((le_div_iff₀ hd_pos).mpr ?_)⟩⟩
    rcases le_total m₁ m₂ with hle | hle
    · simpa [d, max_eq_right hle, Nat.cast_mul, mul_comm] using hm2X
    · simpa [d, max_eq_left hle, Nat.cast_mul, mul_comm] using hm1X
  · rintro ⟨hn1, hle | ⟨hn2, hfl⟩⟩
    · omega
    · have hX0 : 0 ≤ X / d := by
        by_contra hneg; push Not at hneg
        have := Nat.floor_of_nonpos hneg.le; omega
      have hdn : (d : ℝ) * n ≤ X := by
        linarith [(le_div_iff₀ hd_pos).mp ((Nat.cast_le.mpr hfl).trans (Nat.floor_le hX0))]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hm1d : (m₁ : ℝ) ≤ d := Nat.cast_le.mpr (le_max_left m₁ m₂)
      have hm2d : (m₂ : ℝ) ≤ d := Nat.cast_le.mpr (le_max_right m₁ m₂)
      exact ⟨⟨hn1, hn2⟩, by rw [Nat.cast_mul]; nlinarith, by rw [Nat.cast_mul]; nlinarith⟩

private lemma norm_sum_Ioc_nat_stdExp_le {N K : ℕ} (hNK : N ≤ K) (hKN : K ≤ 2 * N) (β : ℝ) :
    ‖∑ n ∈ Finset.Ioc N K, stdExp ((n : ℝ) * β)‖ ≤ Real.expSumCap (N : ℝ) β := by
  have hbij : ∑ n ∈ Finset.Ioc N K, stdExp ((n : ℝ) * β) =
      ∑ z ∈ Finset.Ioc (N : ℤ) (K : ℤ), stdExp ((z : ℝ) * β) := by
    rw [sum_Ioc_nat_eq_sum_Ioc_int, show (N : ℤ) + (K - N : ℕ) = (K : ℤ) by omega]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_Ioc] at hz
    rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
  rw [hbij]
  refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) β).trans (Real.expSumCap_mono_left ?_ β)
  exact_mod_cast (show (K : ℤ) - N ≤ N by omega)

private lemma sum_Ioc_expSumCap_all_le {M N : ℕ} (α : ℝ) {m₁ : ℕ}
    (hm₁ : m₁ ∈ Finset.Ioc M (2 * M)) :
    ∑ m₂ ∈ Finset.Ioc M (2 * M),
        Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α) ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (N : ℝ) ((h : ℝ) * α) := by
  rw [← Finset.add_sum_erase _ _ hm₁,
    show Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₁ : ℤ) : ℝ) * α) = (N : ℝ) by simp]
  have hsplit : (Finset.Ioc M (2 * M)).erase m₁ =
      (Finset.Ioc M (2 * M)).filter (· < m₁) ∪ (Finset.Ioc M (2 * M)).filter (m₁ < ·) := by
    ext m₂; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]; omega
  rw [Finset.mem_Ioc] at hm₁
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; omega)]
  have hside : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ m₂ ∈ S, f m₂ ∈ Finset.Icc 1 M ∧
        Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α) =
          Real.expSumCap (N : ℝ) ((f m₂ : ℝ) * α)) → Set.InjOn f S →
      ∑ m₂ ∈ S, Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α) ≤
        ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (N : ℝ) ((h : ℝ) * α) := fun S f hf hinj ↦
    calc _ = ∑ m₂ ∈ S, Real.expSumCap (N : ℝ) ((f m₂ : ℝ) * α) :=
            Finset.sum_congr rfl fun m₂ hm₂ ↦ (hf m₂ hm₂).2
      _ = ∑ h ∈ S.image f, Real.expSumCap (N : ℝ) ((h : ℝ) * α) := by rw [Finset.sum_image hinj]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hh ↦ by rcases Finset.mem_image.mp hh with ⟨m₂, hm₂, rfl⟩; exact (hf m₂ hm₂).1)
          (fun _ _ _ ↦ Real.expSumCap_nonneg (Nat.cast_nonneg N) _)
  have hleft := hside ((Finset.Ioc M (2 * M)).filter (· < m₁)) (fun m₂ ↦ m₁ - m₂)
    (fun m₂ hm₂ ↦ by
      rw [Finset.mem_filter, Finset.mem_Ioc] at hm₂
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show (((m₁ : ℤ) - m₂ : ℤ) : ℝ) = ((m₁ - m₂ : ℕ) : ℝ) by
        exact_mod_cast (show (m₁ : ℤ) - m₂ = ((m₁ - m₂ : ℕ) : ℤ) by omega)])
    (fun _ hx _ hy e ↦ by rw [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at e; omega)
  have hright := hside ((Finset.Ioc M (2 * M)).filter (m₁ < ·)) (fun m₂ ↦ m₂ - m₁)
    (fun m₂ hm₂ ↦ by
      rw [Finset.mem_filter, Finset.mem_Ioc] at hm₂
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show (((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α = -(((m₂ - m₁ : ℕ) : ℝ) * α) by
        have hR : (((m₁ : ℤ) - m₂ : ℤ) : ℝ) = -((m₂ - m₁ : ℕ) : ℝ) := by
          exact_mod_cast (show (m₁ : ℤ) - m₂ = -((m₂ - m₁ : ℕ) : ℤ) by omega)
        rw [hR, neg_mul], Real.expSumCap_neg_right])
    (fun _ hx _ hy e ↦ by rw [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at e; omega)
  linarith

private lemma expand_bilinear_sq_sum (IM IN : Finset ℕ) (X α : ℝ) (a : ℕ → ℂ) :
    ∑ n ∈ IN, ‖∑ m ∈ IM.filter (fun m ↦ ((m * n : ℕ) : ℝ) ≤ X),
        a m * stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2 =
      ∑ m₁ ∈ IM, ∑ m₂ ∈ IM,
        (a m₁ * star (a m₂) *
          ∑ n ∈ IN.filter (fun n ↦ ((m₁ * n : ℕ) : ℝ) ≤ X ∧ ((m₂ * n : ℕ) : ℝ) ≤ X),
            stdExp ((n : ℝ) * ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α))).re := by
  have hterm : ∀ n ∈ IN,
      ‖∑ m ∈ IM.filter (fun m ↦ ((m * n : ℕ) : ℝ) ≤ X),
        a m * stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2 =
      ∑ m₁ ∈ IM, ∑ m₂ ∈ IM,
        if ((m₁ * n : ℕ) : ℝ) ≤ X ∧ ((m₂ * n : ℕ) : ℝ) ≤ X then
          (a m₁ * star (a m₂) * stdExp ((n : ℝ) * ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α))).re
        else 0 := by
    intro n _; rw [norm_sq_sum_eq_re_double_sum]; simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    by_cases h1 : ((m₁ * n : ℕ) : ℝ) ≤ X
    · simp only [h1, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      by_cases h2 : ((m₂ * n : ℕ) : ℝ) ≤ X
      · simp only [h2, ↓reduceIte]; congr 1
        have hph : stdExp (α * ((m₁ * n : ℕ) : ℝ)) * stdExp (-(α * ((m₂ * n : ℕ) : ℝ))) =
            stdExp ((n : ℝ) * ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α)) := by
          rw [← stdExp_add]; congr 1; push_cast; ring
        rw [star_mul, star_stdExp, ← hph]; ring
      · simp only [h2, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Complex.re_sum, Finset.sum_filter]

/-- Squared bilinear exponential sum bound over a dyadic hyperbolic region: if
$\gcd(a_{\mathrm{rat}}, q) = 1$ and $|\alpha - a_{\mathrm{rat}}/q| \le q^{-2}$, then
$$\Bigl|\sum_{M < m \le 2M} \sum_{\substack{N < n \le 2N \\ mn \le X}}
a(m) b(n) e(\alpha m n)\Bigr|^2 \le
\Bigl(\sum_{N < n \le 2N} |b(n)|^2\Bigr)\Bigl(\sum_{M < m \le 2M} |a(m)|^2\Bigr)
\Bigl(N + 2\Bigl(\frac{3M}{q} + 1\Bigr)\bigl(2N + 4q(1 + \log q)\bigr)\Bigr).$$ -/
theorem norm_bilinear_hyp_stdExp_sq_le {M N q : ℕ} {X α : ℝ} {a b : ℕ → ℂ} {a_rat : ℤ}
    (hq : 1 ≤ q) (hcop : IsCoprime a_rat (q : ℤ))
    (hα : |α - (a_rat : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ ((m * n : ℕ) : ℝ) ≤ X),
          a m * b n * stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2 ≤
      (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) *
        (∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2) *
        ((N : ℝ) + 2 * (3 * (M : ℝ) / q + 1) * (2 * (N : ℝ) + 4 * (q : ℝ) * (1 + Real.log q))) := by
  by_cases hM : M = 0
  · subst hM; simp
  by_cases hN : N = 0
  · subst hN; simp
  set IM : Finset ℕ := Finset.Ioc M (2 * M)
  set IN : Finset ℕ := Finset.Ioc N (2 * N)
  have hswap : ∑ m ∈ IM, ∑ n ∈ IN.filter (fun n ↦ ((m * n : ℕ) : ℝ) ≤ X),
      a m * b n * stdExp (α * ((m * n : ℕ) : ℝ)) =
      ∑ n ∈ IN, b n * ∑ m ∈ IM.filter (fun m ↦ ((m * n : ℕ) : ℝ) ≤ X),
        a m * stdExp (α * ((m * n : ℕ) : ℝ)) := by
    calc _ = ∑ m ∈ IM, ∑ n ∈ IN,
              if ((m * n : ℕ) : ℝ) ≤ X then a m * b n * stdExp (α * ((m * n : ℕ) : ℝ)) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hcs : ‖∑ n ∈ IN, b n * ∑ m ∈ IM.filter (fun m ↦ ((m * n : ℕ) : ℝ) ≤ X),
        a m * stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2 ≤
      (∑ n ∈ IN, ‖b n‖ ^ 2) * ∑ n ∈ IN, ‖∑ m ∈ IM.filter (fun m ↦ ((m * n : ℕ) : ℝ) ≤ X),
          a m * stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq IN _ _)
  have hT_bound : ∑ n ∈ IN, ‖∑ m ∈ IM.filter (fun m ↦ ((m * n : ℕ) : ℝ) ≤ X),
        a m * stdExp (α * ((m * n : ℕ) : ℝ))‖ ^ 2 ≤
      (∑ m ∈ IM, ‖a m‖ ^ 2) *
        ((N : ℝ) + 2 * (3 * (M : ℝ) / q + 1) * (2 * (N : ℝ) + 4 * (q : ℝ) * (1 + Real.log q))) := by
    rw [expand_bilinear_sq_sum]
    have hstep1 : ∑ m₁ ∈ IM, ∑ m₂ ∈ IM,
          (a m₁ * star (a m₂) *
            ∑ n ∈ IN.filter (fun n ↦ ((m₁ * n : ℕ) : ℝ) ≤ X ∧ ((m₂ * n : ℕ) : ℝ) ≤ X),
              stdExp ((n : ℝ) * ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α))).re ≤
        ∑ m₁ ∈ IM, ∑ m₂ ∈ IM,
          ‖a m₁‖ * ‖a m₂‖ * Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α) := by
      refine Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_star]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [Finset.mem_Ioc] at hm₁; rw [filter_hyp_eq_Ioc (by omega)]
      exact norm_sum_Ioc_nat_stdExp_le (le_max_left _ _) (max_le (by omega) (min_le_left _ _)) _
    have hsymm : ∑ m₁ ∈ IM, ∑ m₂ ∈ IM,
          ‖a m₁‖ * ‖a m₂‖ * Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α) ≤
        ∑ m₁ ∈ IM, ‖a m₁‖ ^ 2 *
          ∑ m₂ ∈ IM, Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α) := by
      let K : ℕ → ℕ → ℝ := fun m₁ m₂ ↦ Real.expSumCap (N : ℝ) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α)
      have hK_symm : ∀ m₁ m₂, K m₂ m₁ = K m₁ m₂ := fun m₁ m₂ ↦ by
        dsimp [K]; rw [← Real.expSumCap_neg_right]; congr 1; push_cast; ring
      have hamgm : ∑ m₁ ∈ IM, ∑ m₂ ∈ IM, ‖a m₁‖ * ‖a m₂‖ * K m₁ m₂ ≤
          (∑ m₁ ∈ IM, ∑ m₂ ∈ IM, (‖a m₁‖ ^ 2 / 2) * K m₁ m₂) +
          (∑ m₁ ∈ IM, ∑ m₂ ∈ IM, (‖a m₂‖ ^ 2 / 2) * K m₁ m₂) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun m₁ _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun m₂ _ ↦ ?_
        have hcap := Real.expSumCap_nonneg (Nat.cast_nonneg N) ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α)
        nlinarith [sq_nonneg (‖a m₁‖ - ‖a m₂‖)]
      have hswap2 : ∑ m₁ ∈ IM, ∑ m₂ ∈ IM, (‖a m₂‖ ^ 2 / 2) * K m₁ m₂ =
          ∑ m₁ ∈ IM, ∑ m₂ ∈ IM, (‖a m₁‖ ^ 2 / 2) * K m₁ m₂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by rw [hK_symm]
      refine hamgm.trans_eq ?_
      rw [hswap2, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrec := sum_Icc_expSumCap_const_le hq (Nat.pos_of_ne_zero hM) (Nat.cast_nonneg N) hcop hα
    calc _ ≤ ∑ m₁ ∈ IM, ‖a m₁‖ ^ 2 *
              ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (N : ℝ) ((h : ℝ) * α)) :=
            (hstep1.trans hsymm).trans (Finset.sum_le_sum fun _ hm₁ ↦
              mul_le_mul_of_nonneg_left (sum_Ioc_expSumCap_all_le α hm₁) (sq_nonneg _))
      _ = (∑ m₁ ∈ IM, ‖a m₁‖ ^ 2) *
            ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, Real.expSumCap (N : ℝ) ((h : ℝ) * α)) := by
          rw [← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hswap]
  exact hcs.trans ((mul_le_mul_of_nonneg_left hT_bound
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring))

/-- Explicit $1/2$-power bilinear exponential sum bound over a dyadic hyperbolic region: if
$M, N, q \ge 1$, $\gcd(a_{\mathrm{rat}}, q) = 1$, and $|\alpha - a_{\mathrm{rat}}/q| \le q^{-2}$,
then
$$\Bigl|\sum_{M < m \le 2M} \sum_{\substack{N < n \le 2N \\ mn \le X}}
a(m) b(n) e(\alpha m n)\Bigr| \le 5 \|b\|_2 \|a\|_2 \sqrt{M N}\,(1 + \log q)^{1/2}
\Bigl(\frac{1}{M} + \frac{1}{N} + \frac{1}{q} + \frac{q}{M N}\Bigr)^{1/2}.$$ -/
theorem norm_bilinear_hyp_stdExp_le_half_pow {M N q : ℕ} {X α : ℝ} {a b : ℕ → ℂ} {a_rat : ℤ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hq : 1 ≤ q) (hcop : IsCoprime a_rat (q : ℤ))
    (hα : |α - (a_rat : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ ((m * n : ℕ) : ℝ) ≤ X),
          a m * b n * stdExp (α * ((m * n : ℕ) : ℝ))‖ ≤
      5 * Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2) *
        Real.sqrt ((M : ℝ) * N) *
        (1 + Real.log q) ^ (1 / 2 : ℝ) *
        ((M : ℝ)⁻¹ + (N : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / ((M : ℝ) * N)) ^ (1 / 2 : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  set A₂ : ℝ := ∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2
  set B₂ : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2
  have hA₂ : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set L : ℝ := (M : ℝ)⁻¹ + (N : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / ((M : ℝ) * N)
  have hL_nn : 0 ≤ L := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq_rhs : (5 * Real.sqrt B₂ * Real.sqrt A₂ * Real.sqrt ((M : ℝ) * N) *
      (1 + Real.log q) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) ^ 2 =
      B₂ * A₂ * (25 * (1 + Real.log q) * ((M : ℝ) * N * L)) := by
    rw [← Real.sqrt_eq_rpow (1 + Real.log q), ← Real.sqrt_eq_rpow L]
    simp only [mul_pow, Real.sq_sqrt hB₂, Real.sq_sqrt hA₂,
      Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) * N by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.log q by linarith), Real.sq_sqrt hL_nn]
    ring
  have hfac_le : (N : ℝ) + 2 * (3 * (M : ℝ) / q + 1) *
      (2 * (N : ℝ) + 4 * (q : ℝ) * (1 + Real.log q)) ≤
      25 * (1 + Real.log q) * ((M : ℝ) * N * L) := by
    rw [show (M : ℝ) * N * L = (N : ℝ) + M + (M : ℝ) * N / q + q by
        dsimp [L]; field_simp [hM_pos.ne', hN_pos.ne', hq_pos.ne'],
      show (N : ℝ) + 2 * (3 * (M : ℝ) / q + 1) * (2 * (N : ℝ) + 4 * (q : ℝ) * (1 + Real.log q)) =
        5 * (N : ℝ) + 24 * (M : ℝ) * (1 + Real.log q) + 12 * ((M : ℝ) * N / q) +
          8 * (q : ℝ) * (1 + Real.log q) by field_simp [hq_pos.ne']; ring]
    have hMNq_nn : 0 ≤ (M : ℝ) * N / q := by positivity
    nlinarith [mul_nonneg hN_pos.le hlogq, mul_nonneg hMNq_nn hlogq,
      mul_nonneg hM_pos.le hlogq, mul_nonneg hq_pos.le hlogq]
  rw [hsq_rhs]
  exact (norm_bilinear_hyp_stdExp_sq_le hq hcop hα).trans
    (mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hB₂ hA₂))

private lemma sqrt_sum_sq_and_l1_le {K : ℕ} {C c₀ : ℝ} {f : ℕ → ℂ} (hK : 2 ≤ K)
    (hf : ∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2 ≤ C * K * (Real.log K) ^ c₀) :
    0 ≤ C ∧
      Real.sqrt (∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2) ≤
        Real.sqrt C * Real.sqrt K * (Real.log K) ^ (c₀ / 2) ∧
      ∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ≤ Real.sqrt C * K * (Real.log K) ^ (c₀ / 2) := by
  have hK_pos : (0 : ℝ) < K := by positivity
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    (by linarith [(Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖f k‖).trans hf])
    (mul_pos hK_pos (Real.rpow_pos_of_pos hlogK_pos c₀))
  have hsqrt : Real.sqrt (∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2) ≤
      Real.sqrt C * Real.sqrt K * (Real.log K) ^ (c₀ / 2) := by
    calc _ ≤ Real.sqrt (C * K * (Real.log K) ^ c₀) := Real.sqrt_le_sqrt hf
      _ = Real.sqrt C * Real.sqrt K * Real.sqrt ((Real.log K) ^ c₀) := by
          rw [Real.sqrt_mul (mul_nonneg hC hK_pos.le), Real.sqrt_mul hC]
      _ = _ := by
          rw [Real.sqrt_eq_rpow ((Real.log K) ^ c₀), ← Real.rpow_mul hlogK_pos.le,
            show c₀ * (1 / 2 : ℝ) = c₀ / 2 by ring]
  have hcs : ∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ≤
      Real.sqrt K * Real.sqrt (∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hcard : ((Finset.Ioc K (2 * K)).card : ℝ) = K := by
      rw [Nat.card_Ioc]; exact_mod_cast (show 2 * K - K = K by omega)
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc K (2 * K)) (f := fun k ↦ ‖f k‖)
    rwa [hcard] at h
  refine ⟨hC, hsqrt, (hcs.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))).trans_eq ?_⟩
  calc Real.sqrt K * (Real.sqrt C * Real.sqrt K * (Real.log K) ^ (c₀ / 2))
      = Real.sqrt C * (Real.sqrt K * Real.sqrt K) * (Real.log K) ^ (c₀ / 2) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hK_pos.le]

/-- Explicit $1/4$-power bilinear exponential sum bound over a dyadic hyperbolic region under
mean-square bounds $\sum_{M < m \le 2M} |a(m)|^2 \le C_a M (\log M)^{c_0}$ and
$\sum_{N < n \le 2N} |b(n)|^2 \le C_b N (\log N)^{c_0}$ ($M, N \ge 2$, $q \ge 1$). -/
theorem norm_bilinear_hyp_stdExp_le_quarter_pow {M N q : ℕ} {X α C_a C_b c₀ : ℝ}
    {a b : ℕ → ℂ} {a_rat : ℤ}
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hq : 1 ≤ q)
    (hcop : IsCoprime a_rat (q : ℤ))
    (hα : |α - (a_rat : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (ha : ∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2 ≤ C_a * M * (Real.log M) ^ c₀)
    (hb : ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 ≤ C_b * N * (Real.log N) ^ c₀) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ ((m * n : ℕ) : ℝ) ≤ X),
          a m * b n * stdExp (α * ((m * n : ℕ) : ℝ))‖ ≤
      10 * Real.sqrt (C_a * C_b) * (M * N : ℝ) *
        ((Real.log M) ^ (c₀ / 2) * (Real.log N) ^ (c₀ / 2)) *
        (1 + Real.log (min q (M * N))) ^ (1 / 2 : ℝ) *
        ((M : ℝ)⁻¹ + (N : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / ((M : ℝ) * N)) ^ (1 / 4 : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  have hq_pos : (0 : ℝ) < q := by positivity
  obtain ⟨hCa, hsqrt_a, hl1_a⟩ := sqrt_sum_sq_and_l1_le hM ha
  obtain ⟨hCb, hsqrt_b, hl1_b⟩ := sqrt_sum_sq_and_l1_le hN hb
  set L : ℝ := (M : ℝ)⁻¹ + (N : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / ((M : ℝ) * N)
  have hL_nn : 0 ≤ L := by positivity
  by_cases hqMN : q ≤ M * N
  · have hL_le : L ≤ 3 := by
      have h1 : (M : ℝ)⁻¹ ≤ 1 / 2 := inv_eq_one_div (M : ℝ) ▸
        one_div_le_one_div_of_le two_pos (by exact_mod_cast hM)
      have h2 : (N : ℝ)⁻¹ ≤ 1 / 2 := inv_eq_one_div (N : ℝ) ▸
        one_div_le_one_div_of_le two_pos (by exact_mod_cast hN)
      have h3 : (q : ℝ)⁻¹ ≤ 1 := inv_eq_one_div (q : ℝ) ▸
        div_le_one_of_le₀ (by exact_mod_cast hq) hq_pos.le
      have h4 : (q : ℝ) / ((M : ℝ) * N) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hqMN) (by positivity)
      dsimp [L]; linarith
    have hL_half : L ^ (1 / 2 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
      have hq4 : L ^ (1 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow hL_nn (hL_le.trans (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ)))
          (by norm_num)).trans_eq (by rw [← Real.rpow_mul zero_le_two]; norm_num)
      rw [show L ^ (1 / 2 : ℝ) = L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) by
        rw [← Real.rpow_add' hL_nn (by norm_num)]; norm_num]
      exact mul_le_mul_of_nonneg_right hq4 (Real.rpow_nonneg hL_nn _)
    have hlogq_nn : 0 ≤ 1 + Real.log q := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hq)]
    have hMN : Real.sqrt N * Real.sqrt M * Real.sqrt ((M : ℝ) * N) = (M : ℝ) * N := by
      rw [mul_comm (Real.sqrt N) (Real.sqrt M), ← Real.sqrt_mul hM_pos.le,
        Real.mul_self_sqrt (by positivity)]
    rw [min_eq_left (show (q : ℝ) ≤ (M : ℝ) * N by exact_mod_cast hqMN)]
    calc _ ≤ 5 * Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) *
              Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2) *
              Real.sqrt ((M : ℝ) * N) *
              (1 + Real.log q) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
            norm_bilinear_hyp_stdExp_le_half_pow (X := X) hM1 hN1 hq hcop hα
      _ ≤ 5 * (Real.sqrt C_b * Real.sqrt N * (Real.log N) ^ (c₀ / 2)) *
            (Real.sqrt C_a * Real.sqrt M * (Real.log M) ^ (c₀ / 2)) *
            Real.sqrt ((M : ℝ) * N) *
            (1 + Real.log q) ^ (1 / 2 : ℝ) * (2 * L ^ (1 / 4 : ℝ)) := by gcongr
      _ = 10 * (Real.sqrt C_a * Real.sqrt C_b) *
            (Real.sqrt N * Real.sqrt M * Real.sqrt ((M : ℝ) * N)) *
            ((Real.log M) ^ (c₀ / 2) * (Real.log N) ^ (c₀ / 2)) *
            (1 + Real.log q) ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ) := by ring
      _ = _ := by rw [← Real.sqrt_mul hCa, hMN]
  · push Not at hqMN
    have htriv : ‖∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ ((m * n : ℕ) : ℝ) ≤ X),
            a m * b n * stdExp (α * ((m * n : ℕ) : ℝ))‖ ≤
        Real.sqrt (C_a * C_b) * (M * N : ℝ) *
          ((Real.log M) ^ (c₀ / 2) * (Real.log N) ^ (c₀ / 2)) := by
      calc _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ‖a m‖ * ‖b n‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
                ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
                  rw [norm_mul, norm_mul, norm_stdExp, mul_one])).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))))
        _ = (∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖) * (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ (Real.sqrt C_a * M * (Real.log M) ^ (c₀ / 2)) *
              (Real.sqrt C_b * N * (Real.log N) ^ (c₀ / 2)) :=
            mul_le_mul hl1_a hl1_b (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = _ := by rw [Real.sqrt_mul hCa]; ring
    have hlog_ge1 : 1 ≤ (1 + Real.log (min (q : ℝ) ((M : ℝ) * N))) ^ (1 / 2 : ℝ) := by
      rw [min_eq_right (show (M : ℝ) * N ≤ q by exact_mod_cast hqMN.le)]
      have hMN1 : (1 : ℝ) ≤ (M : ℝ) * N := by exact_mod_cast (show 1 ≤ M * N by nlinarith)
      exact Real.one_le_rpow (by linarith [Real.log_nonneg hMN1]) (by norm_num)
    have hL_ge1 : 1 ≤ L ^ (1 / 4 : ℝ) := by
      have hq_gt : 1 ≤ (q : ℝ) / ((M : ℝ) * N) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hqMN.le)
      exact Real.one_le_rpow
        (by dsimp [L]; linarith [show 0 ≤ (M : ℝ)⁻¹ + (N : ℝ)⁻¹ + (q : ℝ)⁻¹ by positivity])
        (by norm_num)
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have hmain_nn : 0 ≤ Real.sqrt (C_a * C_b) * (M * N : ℝ) *
        ((Real.log M) ^ (c₀ / 2) * (Real.log N) ^ (c₀ / 2)) := by positivity
    have h10 : 1 ≤ 10 * (1 + Real.log (min (q : ℝ) ((M : ℝ) * N))) ^ (1 / 2 : ℝ) *
        L ^ (1 / 4 : ℝ) := by
      linarith [mul_le_mul hlog_ge1 hL_ge1 zero_le_one (by positivity)]
    exact htriv.trans (by linarith [mul_le_mul_of_nonneg_left h10 hmain_nn])

/-- Explicit $1/4$-power bilinear exponential sum bound over the full dyadic rectangle
$(M, 2M] \times (N, 2N]$, obtained by specializing
`CircleMethod.norm_bilinear_hyp_stdExp_le_quarter_pow` to $X = 4 M N$. -/
theorem norm_bilinear_stdExp_le_quarter_pow {M N q : ℕ} {α C_a C_b c₀ : ℝ}
    {a b : ℕ → ℂ} {a_rat : ℤ}
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hq : 1 ≤ q)
    (hcop : IsCoprime a_rat (q : ℤ))
    (hα : |α - (a_rat : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (ha : ∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2 ≤ C_a * M * (Real.log M) ^ c₀)
    (hb : ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 ≤ C_b * N * (Real.log N) ^ c₀) :
    ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * stdExp (α * ((m * n : ℕ) : ℝ))‖ ≤
      10 * Real.sqrt (C_a * C_b) * (M * N : ℝ) *
        ((Real.log M) ^ (c₀ / 2) * (Real.log N) ^ (c₀ / 2)) *
        (1 + Real.log (min q (M * N))) ^ (1 / 2 : ℝ) *
        ((M : ℝ)⁻¹ + (N : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / ((M : ℝ) * N)) ^ (1 / 4 : ℝ) := by
  have hfilt : ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        a m * b n * stdExp (α * ((m * n : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ ((m * n : ℕ) : ℝ) ≤ (4 * M * N : ℝ)),
          a m * b n * stdExp (α * ((m * n : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm
      rw [Finset.filter_eq_self.mpr fun n hn ↦ by
        rw [Finset.mem_Ioc] at hn
        simpa [Nat.cast_mul] using
          (Nat.cast_le (α := ℝ)).mpr (show m * n ≤ 4 * M * N by nlinarith)]
  rw [hfilt]
  exact norm_bilinear_hyp_stdExp_le_quarter_pow (X := (4 * M * N : ℝ)) hM hN hq hcop hα ha hb

end CircleMethod
