/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronChart

/-!
# Extreme-Vertex Survival under `z`-Re-Preparation

This module proves the general extreme-vertex survival theorem for Hironaka polyhedra in a
3-dimensional regular local ring:

1. `exists_strict_weight_leftmostVertex`: strict supporting weights `(α, β)` separating the
   leftmost vertex `(a₀, b₀)` from all other points of `polyhedronPoints`.
2. `lt_of_inNewtonPolyhedron_ne_extreme`: strict separation extends to the entire Newton
   polyhedron `inNewtonPolyhedron`.
3. `isVertexSolvable_of_not_inNewtonPolyhedron_extreme`: if an extreme vertex `(a₀, b₀)` of
   `Δ(f; u, v; z)` disappears under a `z`-change `z ↦ z'` with `Δ(z') ⊆ Δ(z)`, then
   `(a₀, b₀)` has integer coordinates and is vertex-solvable.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

variable {S : Type u} [CommRing S]

/-! ### 2. Extreme-Vertex Survival Theorem under `z`-Re-Preparation -/

section ExtremeVertexSurvival

/-- Whenever `f ∈ 𝔪^m` and `polyhedronPoints` is nonempty, the leftmost vertex `(a₀, b₀)`
admits positive supporting weights `(α, β)` strictly separating `(a₀, b₀)` from every other
point of `polyhedronPoints`. -/
theorem exists_strict_weight_leftmostVertex [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hf_m : f ∈ maximalIdeal S ^ m)
    {a₀ b₀ : ℚ} (hA : leftmostA hdim hspan f m = (a₀ : WithTop ℚ))
    (hB : leftmostB hdim hspan f m = (b₀ : WithTop ℚ)) :
    ∃ α β : ℚ, 0 < α ∧ 0 < β ∧ a₀ * α + b₀ * β = 1 ∧
      f ∈ weightedIdeal u v z α β m ∧
      ∀ p ∈ polyhedronPoints hdim hspan f m, p ≠ (a₀, b₀) → 1 < p.1 * α + p.2 * β := by
  have hne : (polyhedronPoints hdim hspan f m).Nonempty := by
    by_contra hemp
    have htop := (leftmostA_eq_top_iff hdim hspan f m).mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
    rw [htop] at hA; exact WithTop.top_ne_coe hA
  obtain ⟨a₁, b₁, ha₁, hb₁, hA₁, hB₁, hab₁, ⟨ka, hka⟩, _⟩ :=
    exists_leftmostVertex hdim hspan f m hne
  have ha_eq : a₁ = a₀ := WithTop.coe_injective (hA₁.symm.trans hA)
  have hb_eq : b₁ = b₀ := WithTop.coe_injective (hB₁.symm.trans hB)
  subst ha_eq; subst hb_eq
  have hsum1 : 1 ≤ a₁ + b₁ := by
    have hΔ := projPoint_mem_inNewtonPolyhedron hdim hspan f m hab₁
    have := hΔ.2.2 1 1 zero_lt_one zero_lt_one (by rwa [weightedIdeal_one_one_eq_pow, hspan])
    linarith
  have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hgap : ∀ s : Fin 3 →₀ ℕ, s 2 < m → taylorCoeff hdim hspan f s ≠ 0 →
      a₁ < (projPoint m s).1 → a₁ + 1 / (m.factorial : ℚ) ≤ (projPoint m s).1 := by
    intro s hs hcs hgt
    rw [projPoint_fst_eq_nat_div hs, hka] at hgt ⊢
    have hlt_nat : ka < s 0 * (m.factorial / (m - s 2)) :=
      Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hfac_pos).mp hgt)
    have hle_q : ((ka : ℚ) + 1) / (m.factorial : ℚ) ≤
        ((s 0 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show ka + 1 ≤ _ from hlt_nat)) hfac_pos.le
    rw [add_div] at hle_q; exact hle_q
  by_cases ha0 : a₁ = 0
  · have hb_pos : 0 < b₁ := by linarith
    let α : ℚ := (m.factorial : ℚ) + 1
    let β : ℚ := b₁⁻¹
    have hα : 0 < α := by positivity
    have hβ : 0 < β := inv_pos.mpr hb_pos
    have hwt : a₁ * α + b₁ * β = 1 := by
      rw [ha0, zero_mul, zero_add]; dsimp only [β]; exact mul_inv_cancel₀ hb_pos.ne'
    have hstrict : ∀ p ∈ polyhedronPoints hdim hspan f m, p ≠ (a₁, b₁) → 1 < p.1 * α + p.2 * β := by
      rintro p ⟨s, hs, hcs, rfl⟩ hne_p
      have hpa : a₁ ≤ (projPoint m s).1 := WithTop.coe_le_coe.mp
        (hA₁ ▸ leftmostA_le_projPoint hdim hspan f m ⟨s, hs, hcs, rfl⟩)
      by_cases heq : (projPoint m s).1 = a₁
      · have hpb : b₁ ≤ (projPoint m s).2 := WithTop.coe_le_coe.mp
          (hB₁ ▸ leftmostB_le_projPoint hdim hspan f m ⟨s, hs, hcs, rfl⟩ (by rw [heq, hA₁]))
        have hpb_lt : b₁ < (projPoint m s).2 :=
          lt_of_le_of_ne hpb (fun h ↦ hne_p (Prod.ext heq h.symm))
        rw [heq, ha0, zero_mul, zero_add]
        have := mul_lt_mul_of_pos_right hpb_lt hβ
        dsimp only [β] at this ⊢; rwa [mul_inv_cancel₀ hb_pos.ne'] at this
      · have h1 := hgap s hs hcs (lt_of_le_of_ne hpa (Ne.symm heq))
        rw [ha0, zero_add] at h1
        have hpb0 : 0 ≤ (projPoint m s).2 := by
          rw [projPoint_snd_eq]
          exact div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (Nat.cast_lt.mpr hs)).le
        have hmul : 1 < (1 / (m.factorial : ℚ)) * α := by
          dsimp only [α]; field_simp [hfac_pos.ne']; linarith
        nlinarith [mul_nonneg hpb0 hβ.le]
    refine ⟨α, β, hα, hβ, hwt, ?_, hstrict⟩
    rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f]
    intro s hcs; rw [monomialWeight_def]
    by_cases hs : s 2 < m
    · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hlin : 1 ≤ (projPoint m s).1 * α + (projPoint m s).2 * β := by
        by_cases heq : projPoint m s = (a₁, b₁)
        · rw [heq]; exact hwt.ge
        · exact (hstrict _ ⟨s, hs, hcs, rfl⟩ heq).le
      rw [projPoint_fst_eq, projPoint_snd_eq] at hlin
      have hmul := mul_le_mul_of_nonneg_right hlin hden.le
      have hrhs : ((s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * α +
          (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * β) * ((m : ℚ) - (s 2 : ℚ)) =
          (s 0 : ℚ) * α + (s 1 : ℚ) * β := by field_simp [hden.ne']
      linarith
    · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
      have h0 : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα.le
      have h1 : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
      linarith
  · have ha_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm ha0)
    let β : ℚ := (2 + 2 * a₁ * (m.factorial : ℚ) * b₁ + 2 * b₁)⁻¹
    have hdenβ : 0 < 2 + 2 * a₁ * (m.factorial : ℚ) * b₁ + 2 * b₁ := by positivity
    have hβ : 0 < β := inv_pos.mpr hdenβ
    have hb₁β_lt : b₁ * β < 1 := by
      dsimp only [β]; rw [← div_eq_mul_inv, div_lt_one hdenβ]
      have : 0 ≤ 2 * a₁ * (m.factorial : ℚ) * b₁ := by positivity
      linarith
    let α : ℚ := (1 - b₁ * β) / a₁
    have hα : 0 < α := div_pos (sub_pos.mpr hb₁β_lt) ha_pos
    have hwt : a₁ * α + b₁ * β = 1 := by dsimp only [α]; field_simp [ha_pos.ne']; ring
    have hstrict : ∀ p ∈ polyhedronPoints hdim hspan f m, p ≠ (a₁, b₁) → 1 < p.1 * α + p.2 * β := by
      rintro p ⟨s, hs, hcs, rfl⟩ hne_p
      have hpa : a₁ ≤ (projPoint m s).1 := WithTop.coe_le_coe.mp
        (hA₁ ▸ leftmostA_le_projPoint hdim hspan f m ⟨s, hs, hcs, rfl⟩)
      by_cases heq : (projPoint m s).1 = a₁
      · have hpb : b₁ ≤ (projPoint m s).2 := WithTop.coe_le_coe.mp
          (hB₁ ▸ leftmostB_le_projPoint hdim hspan f m ⟨s, hs, hcs, rfl⟩ (by rw [heq, hA₁]))
        have hpb_lt : b₁ < (projPoint m s).2 :=
          lt_of_le_of_ne hpb (fun h ↦ hne_p (Prod.ext heq h.symm))
        rw [heq]; nlinarith
      · have h1 := hgap s hs hcs (lt_of_le_of_ne hpa (Ne.symm heq))
        have hpb0 : 0 ≤ (projPoint m s).2 := by
          rw [projPoint_snd_eq]
          exact div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (Nat.cast_lt.mpr hs)).le
        have hprod : (a₁ + 1 / (m.factorial : ℚ)) * α =
            (1 - b₁ * β) + (1 - b₁ * β) / (a₁ * (m.factorial : ℚ)) := by
          dsimp only [α]; field_simp [ha_pos.ne', hfac_pos.ne']
        have hsmall : b₁ * β * (a₁ * (m.factorial : ℚ)) < 1 - b₁ * β := by
          have hmul : (b₁ * (a₁ * (m.factorial : ℚ)) + b₁) * β < 1 := by
            dsimp only [β]; rw [← div_eq_mul_inv, div_lt_one hdenβ]
            have : 0 ≤ a₁ * (m.factorial : ℚ) * b₁ := by positivity
            linarith
          linarith
        have hdiv : b₁ * β < (1 - b₁ * β) / (a₁ * (m.factorial : ℚ)) :=
          (lt_div_iff₀ (mul_pos ha_pos hfac_pos)).mpr hsmall
        have h2 : 1 < (a₁ + 1 / (m.factorial : ℚ)) * α := by linarith
        nlinarith [mul_nonneg hpb0 hβ.le]
    refine ⟨α, β, hα, hβ, hwt, ?_, hstrict⟩
    rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f]
    intro s hcs; rw [monomialWeight_def]
    by_cases hs : s 2 < m
    · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hlin : 1 ≤ (projPoint m s).1 * α + (projPoint m s).2 * β := by
        by_cases heq : projPoint m s = (a₁, b₁)
        · rw [heq]; exact hwt.ge
        · exact (hstrict _ ⟨s, hs, hcs, rfl⟩ heq).le
      rw [projPoint_fst_eq, projPoint_snd_eq] at hlin
      have hmul := mul_le_mul_of_nonneg_right hlin hden.le
      have hrhs : ((s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * α +
          (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * β) * ((m : ℚ) - (s 2 : ℚ)) =
          (s 0 : ℚ) * α + (s 1 : ℚ) * β := by field_simp [hden.ne']
      linarith
    · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
      have h0 : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα.le
      have h1 : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
      linarith

/-- If `(α, β)` strictly separates `(a₀, b₀)` from every other point of `polyhedronPoints`,
then `(α, β)` also strictly separates `(a₀, b₀)` from every other point of `inNewtonPolyhedron`. -/
theorem lt_of_inNewtonPolyhedron_ne_extreme [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {a₀ b₀ α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hwt : a₀ * α + b₀ * β = 1)
    (hf_w : f ∈ weightedIdeal u v z α β m)
    (hstrict : ∀ q ∈ polyhedronPoints hdim hspan f m, q ≠ (a₀, b₀) → 1 < q.1 * α + q.2 * β)
    {p : ℚ × ℚ} (hp : inNewtonPolyhedron u v z f m p) (hne : p ≠ (a₀, b₀)) :
    1 < p.1 * α + p.2 * β := by
  have hge : 1 ≤ p.1 * α + p.2 * β := hp.2.2 α β hα hβ hf_w
  by_contra hnot; push Not at hnot
  have heq : p.1 * α + p.2 * β = 1 := le_antisymm hnot hge
  -- Compute a uniform positive gap `δ₁ > 0` for all `q ∈ polyhedronPoints \ {(a₀, b₀)}`.
  have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdα_pos : (0 : ℚ) < (α.den : ℚ) := Nat.cast_pos.mpr α.pos
  have hdβ_pos : (0 : ℚ) < (β.den : ℚ) := Nat.cast_pos.mpr β.pos
  let D : ℚ := (m.factorial : ℚ) * (α.den : ℚ) * (β.den : ℚ)
  have hD_pos : 0 < D := by positivity
  have hgap : ∀ q ∈ polyhedronPoints hdim hspan f m,
      q ≠ (a₀, b₀) → 1 + D⁻¹ ≤ q.1 * α + q.2 * β := by
    rintro q ⟨s, hs, hcs, rfl⟩ hne_q
    have hgt := hstrict _ ⟨s, hs, hcs, rfl⟩ hne_q
    rw [projPoint_fst_eq_nat_div hs, projPoint_snd_eq_nat_div hs] at hgt ⊢
    have hα_mul : α * (α.den : ℚ) = (α.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den α]
      exact div_mul_cancel₀ _ hdα_pos.ne'
    have hβ_mul : β * (β.den : ℚ) = (β.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den β]
      exact div_mul_cancel₀ _ hdβ_pos.ne'
    let N_int : ℤ :=
      (s 0 * (m.factorial / (m - s 2)) : ℕ) * α.num * (β.den : ℕ) +
      (s 1 * (m.factorial / (m - s 2)) : ℕ) * β.num * (α.den : ℕ)
    have hmul_D : ((s 0 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) * α +
        ((s 1 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) * β =
        (N_int : ℚ) / D := by
      rw [eq_div_iff hD_pos.ne']; dsimp only [D, N_int]
      have h1 : ((s 0 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) * α *
          ((m.factorial : ℚ) * (α.den : ℚ) * (β.den : ℚ)) =
          ((s 0 * (m.factorial / (m - s 2)) : ℕ) : ℚ) * (α * (α.den : ℚ)) * (β.den : ℚ) := by
        field_simp [hfac_pos.ne']
      have h2 : ((s 1 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) * β *
          ((m.factorial : ℚ) * (α.den : ℚ) * (β.den : ℚ)) =
          ((s 1 * (m.factorial / (m - s 2)) : ℕ) : ℚ) * (β * (β.den : ℚ)) * (α.den : ℚ) := by
        field_simp [hfac_pos.ne']
      rw [add_mul, h1, h2, hα_mul, hβ_mul]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [hmul_D] at hgt ⊢
    have hD_int : (D : ℚ) = ((m.factorial * α.den * β.den : ℕ) : ℚ) := by
      dsimp only [D]; push_cast; rfl
    have hlt_int : ((m.factorial * α.den * β.den : ℕ) : ℤ) < N_int := by
      have h1 : (D : ℚ) < (N_int : ℚ) := (one_lt_div hD_pos).mp hgt
      rw [hD_int] at h1; exact_mod_cast h1
    have hle_int : ((m.factorial * α.den * β.den : ℕ) : ℤ) + 1 ≤ N_int := by omega
    have hle_q : D + 1 ≤ (N_int : ℚ) := by rw [hD_int]; exact_mod_cast hle_int
    have hdiv := div_le_div_of_nonneg_right hle_q hD_pos.le
    rw [add_div, div_self hD_pos.ne', one_div] at hdiv; exact hdiv
  -- Tilt `(α, β)` slightly in the direction making `p.1 * α' + p.2 * β' < 1`:
  have hne_coord : p.1 ≠ a₀ := fun h1 ↦ hne (Prod.ext h1 (by
    rw [h1] at heq; nlinarith))
  rcases lt_or_gt_of_ne hne_coord with hlt_x | hgt_x
  · -- `p.1 < a₀`, hence `b₀ < p.2` and `0 < a₀`:
    have hb_lt : b₀ < p.2 := by nlinarith
    have ha_pos : 0 < a₀ := by linarith [hp.1]
    let ε : ℚ := min (β / (2 * a₀)) (D⁻¹ * β / (2 * (2 * a₀ + 1)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    let α' : ℚ := α + ε * b₀
    let β' : ℚ := β - ε * a₀
    have hε_le1 : ε ≤ β / (2 * a₀) := min_le_left _ _
    have hε_le2 : ε ≤ D⁻¹ * β / (2 * (2 * a₀ + 1)) := min_le_right _ _
    have hα' : 0 < α' := by dsimp only [α']; positivity
    have hβ' : 0 < β' := by
      dsimp only [β']
      have h1 : ε * a₀ ≤ β / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le1 ha_pos.le
        have h2 : β / (2 * a₀) * a₀ = β / 2 := by field_simp [ha_pos.ne']
        linarith
      linarith
    have hf'_w : f ∈ weightedIdeal u v z α' β' m := by
      rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα' hβ' (m : ℚ) f]
      intro s hcs; rw [monomialWeight_def]
      by_cases hs : s 2 < m
      · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        have hlin : 1 ≤ (projPoint m s).1 * α' + (projPoint m s).2 * β' := by
          by_cases hq : projPoint m s = (a₀, b₀)
          · rw [hq]; dsimp only [α', β']; linarith
          · have hq_gap := hgap _ ⟨s, hs, hcs, rfl⟩ hq
            have hq1 : 0 ≤ (projPoint m s).1 := by
              rw [projPoint_fst_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
            have hq2 : 0 ≤ (projPoint m s).2 := by
              rw [projPoint_snd_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
            by_cases hbig : 2 ≤ (projPoint m s).2 * β
            · have hβ'_half : β / 2 ≤ β' := by
                dsimp only [β']
                have := mul_le_mul_of_nonneg_right hε_le1 ha_pos.le
                have h2 : β / (2 * a₀) * a₀ = β / 2 := by field_simp [ha_pos.ne']
                linarith
              nlinarith [mul_nonneg hq1 hα'.le]
            · push Not at hbig
              have hq2_lt : (projPoint m s).2 < 2 / β := (lt_div_iff₀ hβ).mpr hbig
              have hsub : ε * a₀ * (projPoint m s).2 ≤ D⁻¹ := by
                have h1 : ε * (2 * a₀ + 1) ≤ D⁻¹ * β / 2 := by
                  have := mul_le_mul_of_nonneg_right hε_le2 (by positivity : (0 : ℚ) ≤ 2 * a₀ + 1)
                  have h2 : D⁻¹ * β / (2 * (2 * a₀ + 1)) * (2 * a₀ + 1) = D⁻¹ * β / 2 := by
                    field_simp
                  linarith
                have h2 : ε * a₀ ≤ D⁻¹ * β / 2 := by nlinarith
                have h3 : ε * a₀ * (projPoint m s).2 ≤ (D⁻¹ * β / 2) * (2 / β) :=
                  mul_le_mul h2 hq2_lt.le hq2 (by positivity)
                have h4 : (D⁻¹ * β / 2) * (2 / β) = D⁻¹ := by field_simp [hβ.ne']
                linarith
              dsimp only [α', β']; nlinarith [mul_nonneg hq1 (mul_nonneg hε.le hb₀)]
        rw [projPoint_fst_eq, projPoint_snd_eq] at hlin
        have hmul := mul_le_mul_of_nonneg_right hlin hden.le
        have hrhs : ((s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * α' +
            (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * β') * ((m : ℚ) - (s 2 : ℚ)) =
            (s 0 : ℚ) * α' + (s 1 : ℚ) * β' := by field_simp [hden.ne']
        linarith
      · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
        have h0 : 0 ≤ (s 0 : ℚ) * α' := mul_nonneg (Nat.cast_nonneg _) hα'.le
        have h1 : 0 ≤ (s 1 : ℚ) * β' := mul_nonneg (Nat.cast_nonneg _) hβ'.le
        linarith
    have hp_ge := hp.2.2 α' β' hα' hβ' hf'_w
    have hp_lt : p.1 * α' + p.2 * β' < 1 := by
      dsimp only [α', β']
      have : p.1 * b₀ - p.2 * a₀ < 0 := by nlinarith
      nlinarith
    linarith
  · -- `a₀ < p.1`, hence `p.2 < b₀` and `0 < b₀`:
    have hb_gt : p.2 < b₀ := by nlinarith
    have hb_pos : 0 < b₀ := by linarith [hp.2.1]
    let ε : ℚ := min (α / (2 * b₀)) (D⁻¹ * α / (2 * (2 * b₀ + 1)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    let α' : ℚ := α - ε * b₀
    let β' : ℚ := β + ε * a₀
    have hε_le1 : ε ≤ α / (2 * b₀) := min_le_left _ _
    have hε_le2 : ε ≤ D⁻¹ * α / (2 * (2 * b₀ + 1)) := min_le_right _ _
    have hβ' : 0 < β' := by dsimp only [β']; positivity
    have hα' : 0 < α' := by
      dsimp only [α']
      have h1 : ε * b₀ ≤ α / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le1 hb_pos.le
        have h2 : α / (2 * b₀) * b₀ = α / 2 := by field_simp [hb_pos.ne']
        linarith
      linarith
    have hf'_w : f ∈ weightedIdeal u v z α' β' m := by
      rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα' hβ' (m : ℚ) f]
      intro s hcs; rw [monomialWeight_def]
      by_cases hs : s 2 < m
      · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        have hlin : 1 ≤ (projPoint m s).1 * α' + (projPoint m s).2 * β' := by
          by_cases hq : projPoint m s = (a₀, b₀)
          · rw [hq]; dsimp only [α', β']; linarith
          · have hq_gap := hgap _ ⟨s, hs, hcs, rfl⟩ hq
            have hq1 : 0 ≤ (projPoint m s).1 := by
              rw [projPoint_fst_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
            have hq2 : 0 ≤ (projPoint m s).2 := by
              rw [projPoint_snd_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
            by_cases hbig : 2 ≤ (projPoint m s).1 * α
            · have hα'_half : α / 2 ≤ α' := by
                dsimp only [α']
                have := mul_le_mul_of_nonneg_right hε_le1 hb_pos.le
                have h2 : α / (2 * b₀) * b₀ = α / 2 := by field_simp [hb_pos.ne']
                linarith
              nlinarith [mul_nonneg hq2 hβ'.le]
            · push Not at hbig
              have hq1_lt : (projPoint m s).1 < 2 / α := (lt_div_iff₀ hα).mpr hbig
              have hsub : ε * b₀ * (projPoint m s).1 ≤ D⁻¹ := by
                have h1 : ε * (2 * b₀ + 1) ≤ D⁻¹ * α / 2 := by
                  have := mul_le_mul_of_nonneg_right hε_le2 (by positivity : (0 : ℚ) ≤ 2 * b₀ + 1)
                  have h2 : D⁻¹ * α / (2 * (2 * b₀ + 1)) * (2 * b₀ + 1) = D⁻¹ * α / 2 := by
                    field_simp
                  linarith
                have h2 : ε * b₀ ≤ D⁻¹ * α / 2 := by nlinarith
                have h3 : ε * b₀ * (projPoint m s).1 ≤ (D⁻¹ * α / 2) * (2 / α) :=
                  mul_le_mul h2 hq1_lt.le hq1 (by positivity)
                have h4 : (D⁻¹ * α / 2) * (2 / α) = D⁻¹ := by field_simp [hα.ne']
                linarith
              dsimp only [α', β']; nlinarith [mul_nonneg hq2 (mul_nonneg hε.le ha₀)]
        rw [projPoint_fst_eq, projPoint_snd_eq] at hlin
        have hmul := mul_le_mul_of_nonneg_right hlin hden.le
        have hrhs : ((s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * α' +
            (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * β') * ((m : ℚ) - (s 2 : ℚ)) =
            (s 0 : ℚ) * α' + (s 1 : ℚ) * β' := by field_simp [hden.ne']
        linarith
      · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
        have h0 : 0 ≤ (s 0 : ℚ) * α' := mul_nonneg (Nat.cast_nonneg _) hα'.le
        have h1 : 0 ≤ (s 1 : ℚ) * β' := mul_nonneg (Nat.cast_nonneg _) hβ'.le
        linarith
    have hp_ge := hp.2.2 α' β' hα' hβ' hf'_w
    have hp_lt : p.1 * α' + p.2 * β' < 1 := by
      have hcross_mul : (p.2 * a₀ - p.1 * b₀) * β = a₀ - p.1 := by
        linear_combination a₀ * heq - p.1 * hwt
      have h1 : p.2 * a₀ - p.1 * b₀ < 0 := by
        by_contra hge0; push Not at hge0
        have := mul_nonneg hge0 hβ.le; linarith
      have h2 : p.1 * α' + p.2 * β' = (p.1 * α + p.2 * β) + ε * (p.2 * a₀ - p.1 * b₀) := by
        dsimp only [α', β']; ring
      have h3 : ε * (p.2 * a₀ - p.1 * b₀) < 0 := mul_neg_of_pos_of_neg hε h1
      linarith
    linarith

/-- Helper: shifting `z` by a finite sum `∑ p ∈ F, r p * u^p.1 * v^p.2` of `(α, β)`-weight-1
monomials shifts `weightedInitialForm` at `(α, β)` by
`X 2 ↦ X 2 - ∑ C (residue (r p)) X₀^p.1 X₁^p.2`. -/
private lemma weightedInitialForm_param_change_z_finset [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {m : ℕ}
    (r : ℕ × ℕ → S) (F : Finset (ℕ × ℕ))
    (hwt : ∀ p ∈ F, (p.1 : ℚ) * α + (p.2 : ℚ) * β = 1)
    (hf : f ∈ weightedIdeal u v z α β m) :
    ∃ (hspan' : Ideal.span {u, v, z + ∑ p ∈ F, r p * u ^ p.1 * v ^ p.2} = maximalIdeal S)
      (hf' : f ∈ weightedIdeal u v (z + ∑ p ∈ F, r p * u ^ p.1 * v ^ p.2) α β m),
      weightedInitialForm hdim hspan' hα hβ m hf' =
        aeval ![X 0, X 1, X 2 - ∑ p ∈ F, C (residue S (r p)) * X 0 ^ p.1 * X 1 ^ p.2]
          (weightedInitialForm hdim hspan hα hβ m hf) := by
  classical
  have hcast : ∀ {z1 z2 : S} (_ : z1 = z2)
      (h1 : Ideal.span {u, v, z1} = maximalIdeal S) (h2 : Ideal.span {u, v, z2} = maximalIdeal S)
      (hf1 : f ∈ weightedIdeal u v z1 α β m) (hf2 : f ∈ weightedIdeal u v z2 α β m),
      weightedInitialForm hdim h1 hα hβ m hf1 = weightedInitialForm hdim h2 hα hβ m hf2 := by
    intro _ _ hz; subst hz; intro _ _ _ _; rfl
  induction F using Finset.induction_on with
  | empty =>
    have hz0 : z + ∑ p ∈ (∅ : Finset (ℕ × ℕ)), r p * u ^ p.1 * v ^ p.2 = z := by simp
    refine ⟨by simpa using hspan, by simpa using hf, ?_⟩
    rw [hcast hz0 _ hspan _ hf, Finset.sum_empty]
    have hid : aeval ![X 0, X 1, (X 2 : MvPolynomial (Fin 3) (ResidueField S)) - 0] =
        AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    rw [hid, AlgHom.id_apply]
  | insert p F hpF ih =>
    obtain ⟨hspan_F, hf_F, hwin_F⟩ := ih (fun q hq ↦ hwt q (Finset.mem_insert_of_mem hq))
    have hwp : (p.1 : ℚ) * α + (p.2 : ℚ) * β = 1 := hwt p (Finset.mem_insert_self p F)
    have hp_pos : 1 ≤ p.1 + p.2 := by
      by_contra h0; push Not at h0
      have h1 : p.1 = 0 := by omega
      have h2 : p.2 = 0 := by omega
      rw [h1, h2] at hwp; simp at hwp
    let h_F : S := ∑ q ∈ F, r q * u ^ q.1 * v ^ q.2
    have hsum_eq : z + ∑ q ∈ insert p F, r q * u ^ q.1 * v ^ q.2 =
        (z + h_F) + r p * u ^ p.1 * v ^ p.2 := by
      rw [Finset.sum_insert hpF]; dsimp only [h_F]; ring
    have hspan_ins : Ideal.span {u, v, z + ∑ q ∈ insert p F, r q * u ^ q.1 * v ^ q.2} =
        maximalIdeal S := by
      rw [hsum_eq]; exact (span_param_change_z hp_pos).trans hspan_F
    have hf_ins : f ∈ weightedIdeal u v (z + ∑ q ∈ insert p F, r q * u ^ q.1 * v ^ q.2) α β m := by
      rw [hsum_eq]; rwa [weightedIdeal_param_change_z hwp]
    refine ⟨hspan_ins, hf_ins, ?_⟩
    have hstep := weightedInitialForm_param_change_z hdim hspan_F hα hβ hp_pos hwp (m : ℚ)
      (r := r p) hf_F
    rw [hcast hsum_eq hspan_ins ((span_param_change_z hp_pos).trans hspan_F) hf_ins
      ((weightedIdeal_param_change_z (u := u) (v := v) (z := z + h_F) (r := r p)
        (q := (m : ℚ)) hwp).symm ▸ hf_F), hstep, hwin_F, ← AlgHom.comp_apply]
    congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · simp
    · simp
    · simp [Finset.sum_insert hpF, sub_sub]

/-- Helper: if `Ideal.span {u, v, z} = maximalIdeal S` and `Ideal.span {u, v, z'} = maximalIdeal S`
in a 3-dimensional regular local ring, writing `z' = a u + b v + w z` forces `IsUnit w`. -/
private lemma isUnit_coeff_z_of_span_eq [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z' a b w : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u, v, z'} = maximalIdeal S)
    (hz' : a * u + b * v + w * z = z') : IsUnit w := by
  by_contra hnu
  have hw_m : w ∈ maximalIdeal S := (mem_maximalIdeal _).mpr hnu
  have hz_in : z ∈ Ideal.span ({u, v, z'} : Set S) := by
    rw [hspan', ← hspan]; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_span_insert] at hz_in
  obtain ⟨a', y, hy, hy_eq⟩ := hz_in
  rw [Ideal.mem_span_pair] at hy
  obtain ⟨b', w', rfl⟩ := hy
  have h1 : (1 - w' * w) * z = (a' + w' * a) * u + (b' + w' * b) * v := by
    linear_combination hy_eq - w' * hz'
  have hu1 : IsUnit (1 - w' * w) := by
    apply notMem_maximalIdeal.mp; intro hmem
    have h1m : (1 : S) ∈ maximalIdeal S := by
      have := add_mem hmem (Ideal.mul_mem_left _ w' hw_m); rwa [sub_add_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
  obtain ⟨u1, hu1_eq⟩ := hu1
  have hz_uv : z = (↑u1⁻¹ * (a' + w' * a)) * u + (↑u1⁻¹ * (b' + w' * b)) * v := by
    have hinv : (↑u1⁻¹ : S) * (1 - w' * w) = 1 := by simp [← hu1_eq]
    linear_combination -z * hinv + ↑u1⁻¹ * h1
  have hz1 : z ∈ maximalIdeal S ^ 1 := by rw [pow_one, ← hspan]; exact Ideal.subset_span (by simp)
  have h1_in := initialForm_eq_of_sub_eval_mem hdim hspan hz1
    (P := C (↑u1⁻¹ * (a' + w' * a)) * X 0 + C (↑u1⁻¹ * (b' + w' * b)) * X 1)
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ 0) |>.add
      ((isHomogeneous_C _ _).mul (isHomogeneous_X _ 1)))
    (by simp [hz_uv])
  have h2_in := initialForm_eq_of_sub_eval_mem hdim hspan hz1 (P := X 2)
    (isHomogeneous_X _ 2) (by simp)
  have heq := h2_in.symm.trans h1_in
  have hc := congrArg (eval ![0, 0, (1 : ResidueField S)]) heq
  simp at hc

private lemma extreme_vertex_of_initial_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) {a₀ b₀ α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (hwt : a₀ * α + b₀ * β = 1) (hf_w : f ∈ weightedIdeal u v z α β m)
    (hpt : (a₀, b₀) ∈ polyhedronPoints hdim hspan f m)
    (hstrict : ∀ q ∈ polyhedronPoints hdim hspan f m, q ≠ (a₀, b₀) → 1 < q.1 * α + q.2 * β)
    {c1 : ResidueField S} {P0 : MvPolynomial (Fin 2) (ResidueField S)}
    (hP0_support_wt : ∀ t ∈ P0.support, (t 0 : ℚ) * α + (t 1 : ℚ) * β = 1)
    (hP0_ne : P0 ≠ 0)
    (hwin_eq_ab : weightedInitialForm hdim hspan hα hβ m hf_w =
      C c1 * (X 2 + rename Fin.castSucc P0) ^ m) :
    ∃ a b : ℕ, (a : ℚ) = a₀ ∧ (b : ℚ) = b₀ ∧ 1 ≤ a + b ∧
      IsVertexSolvable hdim hspan f m a b := by
  classical
  have hc1_ne : c1 ≠ 0 := fun h0 ↦ by
    obtain ⟨s0, hs0_lt, hs0_ne, hs0_proj⟩ := hpt
    have hws0 : monomialWeight α β s0 = (m : ℚ) := by
      have h1 := congrArg Prod.fst hs0_proj
      have h2 := congrArg Prod.snd hs0_proj
      rw [projPoint_fst_eq] at h1; rw [projPoint_snd_eq] at h2
      have hden : (0 : ℚ) < (m : ℚ) - (s0 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs0_lt)
      rw [monomialWeight_def, (div_eq_iff hden.ne').mp h1.symm,
        (div_eq_iff hden.ne').mp h2.symm]
      linear_combination ((m : ℚ) - (s0 2 : ℚ)) * hwt
    have hc := congrArg (fun p ↦ p.coeff s0) hwin_eq_ab
    rw [h0, map_zero, zero_mul, coeff_weightedInitialForm] at hc
    simp only [hws0, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact hs0_ne hc
  have hP0_supp_ne : P0.support.Nonempty := by
    by_contra h; exact hP0_ne (support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨t_min, ht_min, ht_min_le⟩ := P0.support.exists_min_image (fun t ↦ t 0) hP0_supp_ne
  obtain ⟨t_max, ht_max, ht_max_ge⟩ := P0.support.exists_max_image (fun t ↦ t 0) hP0_supp_ne
  have hpow_ext : ∀ t_e ∈ P0.support,
      ((∀ t ∈ P0.support, t_e 0 ≤ t 0) ∨ (∀ t ∈ P0.support, t 0 ≤ t_e 0)) →
      (t_e 0 : ℚ) = a₀ ∧ (t_e 1 : ℚ) = b₀ := by
    intro t_e ht_e hext
    have hcoeff_pow : ∀ k : ℕ,
        (P0 ^ k).coeff (k • t_e) = (P0.coeff t_e) ^ k ∧
        ∀ u ∈ (P0 ^ k).support,
          ((∀ t ∈ P0.support, t_e 0 ≤ t 0) → k * t_e 0 ≤ u 0) ∧
          ((∀ t ∈ P0.support, t 0 ≤ t_e 0) → u 0 ≤ k * t_e 0) ∧
          (u 0 : ℚ) * α + (u 1 : ℚ) * β = (k : ℚ) := by
      intro k; induction k with
      | zero =>
        refine ⟨by simp, fun u hu ↦ ?_⟩
        have hu0 : u = 0 := by
          rw [pow_zero] at hu; rw [mem_support_iff, coeff_one] at hu
          by_contra hne; exact hu (by simp [Ne.symm hne])
        subst hu0; simp
      | succ k ih =>
        have hsupp_succ : ∀ u ∈ (P0 ^ (k + 1)).support,
            ((∀ t ∈ P0.support, t_e 0 ≤ t 0) → (k + 1) * t_e 0 ≤ u 0) ∧
            ((∀ t ∈ P0.support, t 0 ≤ t_e 0) → u 0 ≤ (k + 1) * t_e 0) ∧
            (u 0 : ℚ) * α + (u 1 : ℚ) * β = ((k + 1 : ℕ) : ℚ) := by
          intro u hu; rw [pow_succ, mem_support_iff, coeff_mul] at hu
          obtain ⟨⟨u1, u2⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
          have hsum : u1 + u2 = u := Finset.mem_antidiagonal.mp hmem
          have hu1 : u1 ∈ (P0 ^ k).support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hu2 : u2 ∈ P0.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
          have hu0 : u 0 = u1 0 + u2 0 := by rw [← hsum]; rfl
          have hu1' : u 1 = u1 1 + u2 1 := by rw [← hsum]; rfl
          refine ⟨fun hmin ↦ ?_, fun hmax ↦ ?_, ?_⟩
          · have := (ih.2 u1 hu1).1 hmin; have := hmin u2 hu2; rw [hu0, add_mul, one_mul]; omega
          · have := (ih.2 u1 hu1).2.1 hmax; have := hmax u2 hu2; rw [hu0, add_mul, one_mul]; omega
          · have h1 := (ih.2 u1 hu1).2.2; have h2 := hP0_support_wt u2 hu2
            rw [hu0, hu1']; push_cast; linarith
        refine ⟨?_, hsupp_succ⟩
        rw [pow_succ, coeff_mul, Finset.sum_eq_single (k • t_e, t_e)]
        · rw [ih.1, pow_succ]
        · rintro ⟨u1, u2⟩ hmem hne
          by_cases hu1 : u1 ∈ (P0 ^ k).support
          · by_cases hu2 : u2 ∈ P0.support
            · exfalso; apply hne
              have hsum : u1 + u2 = (k + 1) • t_e := Finset.mem_antidiagonal.mp hmem
              have hsum0 : u1 0 + u2 0 = k * t_e 0 + t_e 0 := by
                have := congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) hsum
                simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, add_mul, one_mul] at this
                exact this
              have hu2_0 : u2 0 = t_e 0 := by
                rcases hext with hmin | hmax
                · have := (ih.2 u1 hu1).1 hmin; have := hmin u2 hu2; omega
                · have := (ih.2 u1 hu1).2.1 hmax; have := hmax u2 hu2; omega
              have hu2_1 : u2 1 = t_e 1 := by
                have h1 := hP0_support_wt u2 hu2
                have h2 := hP0_support_wt t_e ht_e
                rw [hu2_0] at h1
                exact Nat.cast_injective (mul_right_cancel₀ hβ.ne' (by linarith))
              have hu2_eq : u2 = t_e := by ext i; fin_cases i <;> assumption
              have hu1_eq : u1 = k • t_e := by
                ext i; have := congrArg (fun q : Fin 2 →₀ ℕ ↦ q i) hsum
                rw [hu2_eq] at this
                simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, add_mul, one_mul] at this ⊢; omega
              exact Prod.ext hu1_eq hu2_eq
            · rw [notMem_support_iff.mp hu2, mul_zero]
          · rw [notMem_support_iff.mp hu1, zero_mul]
        · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal, succ_nsmul]
    have hpm_ne : (P0 ^ m).coeff (m • t_e) ≠ 0 := by
      rw [(hcoeff_pow m).1]; exact pow_ne_zero m (mem_support_iff.mp ht_e)
    let s_e : Fin 3 →₀ ℕ := Finsupp.single 0 (m * t_e 0) + Finsupp.single 1 (m * t_e 1)
    have hs_e0 : s_e 0 = m * t_e 0 := by simp [s_e]
    have hs_e1 : s_e 1 = m * t_e 1 := by simp [s_e]
    have hs_e2 : s_e 2 = 0 := by simp [s_e]
    have hws_e : monomialWeight α β s_e = (m : ℚ) := by
      rw [monomialWeight_def, hs_e0, hs_e1, hs_e2, Nat.cast_zero, add_zero, Nat.cast_mul,
        Nat.cast_mul]
      have := hP0_support_wt t_e ht_e; linear_combination (m : ℚ) * this
    have hcoeff_s_e : (weightedInitialForm hdim hspan hα hβ m hf_w).coeff s_e =
        c1 * (P0 ^ m).coeff (m • t_e) := by
      rw [hwin_eq_ab, coeff_C_mul, add_pow, coeff_sum]
      rw [Finset.sum_eq_single 0]
      · rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          ← map_pow]
        have hdom : Finsupp.mapDomain Fin.castSucc (m • t_e) = s_e := by
          ext i; fin_cases i
          · change (Finsupp.mapDomain Fin.castSucc (m • t_e)) (Fin.castSucc 0) = s_e 0
            rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2)]
            simp [s_e]
          · change (Finsupp.mapDomain Fin.castSucc (m • t_e)) (Fin.castSucc 1) = s_e 1
            rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2)]
            simp [s_e]
          · change (Finsupp.mapDomain Fin.castSucc (m • t_e)) 2 = s_e 2
            rw [hs_e2]; apply Finsupp.mapDomain_of_notMem_range; rintro ⟨j, hj⟩
            fin_cases j <;> simp at hj
        rw [← hdom, coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 2)]
      · intro k hk hk0
        have hX2_k : ((X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ k *
            (rename Fin.castSucc P0) ^ (m - k) * ↑(m.choose k)).coeff s_e = 0 := by
          have hnotle : ¬ Finsupp.single (2 : Fin 3) k ≤ s_e := by
            intro hle; have := hle 2
            rw [Finsupp.single_eq_same, hs_e2] at this
            exact hk0 (Nat.eq_zero_of_le_zero this)
          rw [mul_assoc, show (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ k =
            monomial (Finsupp.single 2 k) 1 by rw [monomial_eq]; simp,
            coeff_monomial_mul']
          simp only [hnotle, ↓reduceIte]
        exact hX2_k
      · intro h; exfalso; apply h; exact Finset.mem_range.mpr (by omega)
    have ht_ne : taylorCoeff hdim hspan f s_e ≠ 0 := by
      rw [coeff_weightedInitialForm] at hcoeff_s_e
      simp only [hws_e, ↓reduceIte] at hcoeff_s_e
      rw [hcoeff_s_e]; exact mul_ne_zero hc1_ne hpm_ne
    have hp_e : projPoint m s_e = ((t_e 0 : ℚ), (t_e 1 : ℚ)) := by
      have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      ext
      · rw [projPoint_fst_eq, hs_e0, hs_e2, Nat.cast_zero, sub_zero, Nat.cast_mul]; field_simp
      · rw [projPoint_snd_eq, hs_e1, hs_e2, Nat.cast_zero, sub_zero, Nat.cast_mul]; field_simp
    have hp_mem : ((t_e 0 : ℚ), (t_e 1 : ℚ)) ∈ polyhedronPoints hdim hspan f m :=
      ⟨s_e, by rw [hs_e2]; omega, ht_ne, hp_e.symm⟩
    by_contra hne_ab
    have hne_pt : ((t_e 0 : ℚ), (t_e 1 : ℚ)) ≠ (a₀, b₀) :=
      fun h ↦ hne_ab ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hlt := hstrict _ hp_mem hne_pt
    have heq := hP0_support_wt t_e ht_e; linarith
  obtain ⟨hmin0, hmin1⟩ := hpow_ext t_min ht_min (Or.inl ht_min_le)
  obtain ⟨hmax0, hmax1⟩ := hpow_ext t_max ht_max (Or.inr ht_max_ge)
  have ht_all : ∀ t ∈ P0.support, t = t_min := by
    intro t ht
    have h0_le : t_min 0 ≤ t 0 := ht_min_le t ht
    have h0_ge : t 0 ≤ t_max 0 := ht_max_ge t ht
    have h0_eq : t 0 = t_min 0 := by
      have : (t_min 0 : ℚ) = (t_max 0 : ℚ) := hmin0.trans hmax0.symm
      have : t_min 0 = t_max 0 := Nat.cast_injective this
      omega
    have h1_eq : t 1 = t_min 1 := by
      have h1 := hP0_support_wt t ht
      have h2 := hP0_support_wt t_min ht_min
      rw [h0_eq] at h1
      exact Nat.cast_injective (mul_right_cancel₀ hβ.ne' (by linarith))
    ext i; fin_cases i <;> assumption
  have hP0_eq : P0 = C (P0.coeff t_min) * X 0 ^ t_min 0 * X 1 ^ t_min 1 := by
    conv_lhs => rw [P0.as_sum]
    rw [Finset.sum_eq_single t_min (fun t ht hne ↦ absurd (ht_all t ht) hne)
      (fun h ↦ absurd ht_min h), monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    ring
  have hren_P0 : rename Fin.castSucc P0 =
      C (P0.coeff t_min) * X 0 ^ t_min 0 * X 1 ^ t_min 1 := by
    conv_lhs => rw [hP0_eq]
    simp [map_mul, map_pow]
  have hpos_ab : 1 ≤ t_min 0 + t_min 1 := by
    by_contra h0; push Not at h0
    have h1 : t_min 0 = 0 := by omega
    have h2 : t_min 1 = 0 := by omega
    have := hP0_support_wt t_min ht_min; rw [h1, h2] at this; simp at this
  exact ⟨t_min 0, t_min 1, hmin0, hmin1, hpos_ab,
    α, β, hα, hβ, by rw [hmin0, hmin1]; exact hwt, hf_w,
    c1, P0.coeff t_min, hc1_ne, mem_support_iff.mp ht_min, by rw [hwin_eq_ab, hren_P0]⟩

private lemma absurd_initial_pow_of_lt_one [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0)
    {α β w0 : ℚ} (hα : 0 < α) (hβ : 0 < β) (hw0_pos : 0 < w0) (hw0_lt1 : w0 < 1)
    (hf_w : f ∈ weightedIdeal u v z α β m)
    (hf_w1 : f ∈ weightedIdeal u v z (α / w0) (β / w0) m)
    {c1 : ResidueField S} {P0 : MvPolynomial (Fin 2) (ResidueField S)} (hP0_ne : P0 ≠ 0)
    (hwin_orig : weightedInitialForm hdim hspan (div_pos hα hw0_pos) (div_pos hβ hw0_pos) m hf_w1 =
      C c1 * (X 2 + rename Fin.castSucc P0) ^ m) : False := by
  have hα1 : 0 < α / w0 := div_pos hα hw0_pos
  have hβ1 : 0 < β / w0 := div_pos hβ hw0_pos
  have hwin_z_pure : weightedInitialForm hdim hspan hα1 hβ1 m hf_w1 =
      C (taylorCoeff hdim hspan f (Finsupp.single 2 m)) * X 2 ^ m := by
    ext s; rw [coeff_weightedInitialForm]
    have hmon : (C (taylorCoeff hdim hspan f (Finsupp.single 2 m)) *
        (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s =
        if Finsupp.single 2 m = s then taylorCoeff hdim hspan f (Finsupp.single 2 m) else 0 := by
      rw [show C (taylorCoeff hdim hspan f (Finsupp.single 2 m)) *
          (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
          monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan f (Finsupp.single 2 m)) by
        rw [monomial_eq]; simp, coeff_monomial]
    rw [hmon]; split_ifs with hw hse hse
    · subst hse; rfl
    · by_cases hs : s 2 < m
      · by_contra hcs
        have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f).mp hf_w s hcs
        rw [monomialWeight_def] at hge hw
        have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        have h1 : ((s 0 : ℚ) * α + (s 1 : ℚ) * β) / w0 = (m : ℚ) - (s 2 : ℚ) := by
          rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
        have h2 : (s 0 : ℚ) * α + (s 1 : ℚ) * β = ((m : ℚ) - (s 2 : ℚ)) * w0 :=
          (div_eq_iff hw0_pos.ne').mp h1
        nlinarith
      · exfalso; apply hse; ext i; fin_cases i
        · by_contra h0; push Not at h0
          have hs0 : (0 : ℚ) < (s 0 : ℚ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using Ne.symm h0))
          rw [monomialWeight_def] at hw
          have : 0 ≤ (s 1 : ℚ) * (β / w0) := mul_nonneg (Nat.cast_nonneg _) hβ1.le
          have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
          nlinarith
        · by_contra h1; push Not at h1
          have hs1 : (0 : ℚ) < (s 1 : ℚ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using Ne.symm h1))
          rw [monomialWeight_def] at hw
          have : 0 ≤ (s 0 : ℚ) * (α / w0) := mul_nonneg (Nat.cast_nonneg _) hα1.le
          have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
          nlinarith
        · have : s 2 = m := by
            by_contra h2; have hgt : m < s 2 := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm h2)
            rw [monomialWeight_def] at hw
            have : 0 ≤ (s 0 : ℚ) * (α / w0) := mul_nonneg (Nat.cast_nonneg _) hα1.le
            have : 0 ≤ (s 1 : ℚ) * (β / w0) := mul_nonneg (Nat.cast_nonneg _) hβ1.le
            have : (m : ℚ) < (s 2 : ℚ) := Nat.cast_lt.mpr hgt
            linarith
          simpa using this.symm
    · subst hse; exfalso; apply hw; rw [monomialWeight_def]; simp
    · rfl
  have heq_p := hwin_z_pure.symm.trans hwin_orig
  have hc1_ne : c1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at heq_p
    have hc := congrArg (fun p ↦ p.coeff (Finsupp.single 2 m)) heq_p
    rw [show C (taylorCoeff hdim hspan f (Finsupp.single 2 m)) *
        (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
        monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan f (Finsupp.single 2 m)) by
      rw [monomial_eq]; simp, coeff_monomial] at hc
    simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact hreg hc
  let ev0 : MvPolynomial (Fin 3) (ResidueField S) →ₐ[ResidueField S]
      MvPolynomial (Fin 2) (ResidueField S) := aeval ![X 0, X 1, 0]
  have hev := congrArg ev0 heq_p
  have hren : ev0 (rename Fin.castSucc P0) = P0 := by
    rw [← AlgHom.comp_apply]
    have hcomp : ev0.comp (rename Fin.castSucc) = AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [ev0]
    rw [hcomp, AlgHom.id_apply]
  simp only [map_mul, map_pow, map_add, aeval_C, algebraMap_eq, aeval_X,
    Matrix.cons_val, ev0, zero_pow (by omega : m ≠ 0), mul_zero, zero_add] at hev
  rw [show aeval ![X 0, X 1, (0 : MvPolynomial (Fin 2) (ResidueField S))]
    (rename Fin.castSucc P0) = P0 from hren] at hev
  have h1 := (mul_eq_zero.mp hev.symm).resolve_left (fun hC ↦
    hc1_ne (MvPolynomial.C_injective (Fin 2) (ResidueField S) (by simpa using hC)))
  exact hP0_ne (eq_zero_of_pow_eq_zero h1)

/-- **General Extreme-Vertex Survival Theorem**:
if `(a₀, b₀) ∈ polyhedronPoints (u, v, z) f m` is a strict extreme vertex for weights `(α, β)`,
`1 ≤ m`, `f` is `z`-regular of order `m` (`taylorCoeff f (0, 0, m) ≠ 0`), and `z'` is any
parameter (`Ideal.span {u, v, z'} = maximalIdeal S`) whose polyhedron satisfies `Δ(z') ⊆ Δ(z)`
and `(a₀, b₀) ∉ Δ(z')`, then `a₀, b₀ ∈ ℕ`, `1 ≤ a₀ + b₀`, and
`IsVertexSolvable (u, v, z) f m a₀ b₀`! -/
theorem isVertexSolvable_of_not_inNewtonPolyhedron_extreme [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z' f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u, v, z'} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m)
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0)
    {a₀ b₀ α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hwt : a₀ * α + b₀ * β = 1)
    (hf_w : f ∈ weightedIdeal u v z α β m)
    (hpt : (a₀, b₀) ∈ polyhedronPoints hdim hspan f m)
    (hstrict : ∀ q ∈ polyhedronPoints hdim hspan f m, q ≠ (a₀, b₀) → 1 < q.1 * α + q.2 * β)
    (hsub_Δ : ∀ p, inNewtonPolyhedron u v z' f m p → inNewtonPolyhedron u v z f m p)
    (hnot_mem : ¬ inNewtonPolyhedron u v z' f m (a₀, b₀)) :
    ∃ a b : ℕ, (a : ℚ) = a₀ ∧ (b : ℚ) = b₀ ∧ 1 ≤ a + b ∧
      IsVertexSolvable hdim hspan f m a b := by
  classical
  -- Step 1: Every point of `polyhedronPoints (u, v, z') f m` has `p.1 * α + p.2 * β > 1`, so
  -- `weightedInitialForm (u, v, z') α β m = C _ * X 2 ^ m`.
  have hgt_z' : ∀ s : Fin 3 →₀ ℕ, s 2 < m → taylorCoeff hdim hspan' f s ≠ 0 →
      (m : ℚ) < monomialWeight α β s := by
    intro s hs hcs
    have hp' : inNewtonPolyhedron u v z' f m (projPoint m s) :=
      projPoint_mem_inNewtonPolyhedron hdim hspan' f m ⟨s, hs, hcs, rfl⟩
    have hp_ne : projPoint m s ≠ (a₀, b₀) := fun heq ↦ hnot_mem (heq ▸ hp')
    have h1 := lt_of_inNewtonPolyhedron_ne_extreme hdim hspan hα hβ ha₀ hb₀ hwt hf_w hstrict
      (hsub_Δ _ hp') hp_ne
    have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
    rw [projPoint_fst_eq, projPoint_snd_eq] at h1
    have hmul := mul_lt_mul_of_pos_right h1 hden
    have hrhs : ((s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * α +
        (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * β) * ((m : ℚ) - (s 2 : ℚ)) =
        (s 0 : ℚ) * α + (s 1 : ℚ) * β := by field_simp [hden.ne']
    rw [monomialWeight_def]; linarith
  have hf'_w : f ∈ weightedIdeal u v z' α β m := by
    rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan' hα hβ (m : ℚ) f]
    intro s hcs
    by_cases hs : s 2 < m
    · exact (hgt_z' s hs hcs).le
    · rw [monomialWeight_def]
      have : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα.le
      have : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
      have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
      linarith
  -- Step 2: Write `z' = a_u u + b_v v + w z` with `w` a unit; normalize `z1 := w⁻¹ z' = z + g`.
  have hz'_in : z' ∈ Ideal.span ({u, v, z} : Set S) := by
    rw [hspan, ← hspan']; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_span_insert] at hz'_in
  obtain ⟨a_u, y, hy, hy_eq⟩ := hz'_in
  rw [Ideal.mem_span_pair] at hy
  obtain ⟨b_v, w, rfl⟩ := hy
  have hw_eq : a_u * u + b_v * v + w * z = z' := by linear_combination -hy_eq
  obtain ⟨uw, huw⟩ := isUnit_coeff_z_of_span_eq hdim hspan hspan' hw_eq
  let z1 : S := ↑uw⁻¹ * z'
  let g : S := ↑uw⁻¹ * (a_u * u + b_v * v)
  have hz1_eq : z1 = z + g := by
    dsimp only [z1, g]; have h1 : (↑uw⁻¹ : S) * w = 1 := by simp [← huw]
    linear_combination z * h1 - ↑uw⁻¹ * hw_eq
  have hspan1 : Ideal.span {u, v, z1} = maximalIdeal S := by
    rw [← hspan']; apply le_antisymm <;> rw [Ideal.span_le]
    · rintro x (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rintro x (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · rw [show x = ↑uw * z1 by dsimp only [z1]; simp [← mul_assoc]]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hf1_w : f ∈ weightedIdeal u v z1 α β m := by
    have := (weightedIdeal_unit_z (u := u) (v := v) (z := z') (uw⁻¹) α β m).1
    exact this ▸ hf'_w
  have hgt_z1 : ∀ s : Fin 3 →₀ ℕ, s 2 < m → taylorCoeff hdim hspan1 f s ≠ 0 →
      (m : ℚ) < monomialWeight α β s := by
    intro s hs hcs
    have hΔ1 : inNewtonPolyhedron u v z1 f m (projPoint m s) :=
      projPoint_mem_inNewtonPolyhedron hdim hspan1 f m ⟨s, hs, hcs, rfl⟩
    have hΔ' : inNewtonPolyhedron u v z' f m (projPoint m s) := by
      refine ⟨hΔ1.1, hΔ1.2.1, fun α' β' hα' hβ' hf' ↦ hΔ1.2.2 α' β' hα' hβ' ?_⟩
      exact (weightedIdeal_unit_z (u := u) (v := v) (z := z') (uw⁻¹) α' β' m).1 ▸ hf'
    have hp_ne : projPoint m s ≠ (a₀, b₀) := fun heq ↦ hnot_mem (heq ▸ hΔ')
    have h1 := lt_of_inNewtonPolyhedron_ne_extreme hdim hspan hα hβ ha₀ hb₀ hwt hf_w hstrict
      (hsub_Δ _ hΔ') hp_ne
    have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
    rw [projPoint_fst_eq, projPoint_snd_eq] at h1
    have hmul := mul_lt_mul_of_pos_right h1 hden
    have hrhs : ((s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * α +
        (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) * β) * ((m : ℚ) - (s 2 : ℚ)) =
        (s 0 : ℚ) * α + (s 1 : ℚ) * β := by field_simp [hden.ne']
    rw [monomialWeight_def]; linarith
  have hwin1_pure (α' β' : ℚ) (hα' : 0 < α') (hβ' : 0 < β') (hα_le : α ≤ α') (hβ_le : β ≤ β') :
      ∃ hf1' : f ∈ weightedIdeal u v z1 α' β' m,
        weightedInitialForm hdim hspan1 hα' hβ' m hf1' =
          C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) * X 2 ^ m := by
    have hle : weightedIdeal u v z1 α β m ≤ weightedIdeal u v z1 α' β' m := by
      refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
      exact monomial_mem_weightedIdeal u v z1 (by
        nlinarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j])
    have hf1' : f ∈ weightedIdeal u v z1 α' β' m := hle hf1_w
    refine ⟨hf1', ?_⟩
    ext s; rw [coeff_weightedInitialForm]
    have hmon : (C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
        (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s =
        if Finsupp.single 2 m = s then taylorCoeff hdim hspan1 f (Finsupp.single 2 m) else 0 := by
      rw [show C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
          (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
          monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) by
        rw [monomial_eq]; simp, coeff_monomial]
    rw [hmon]; split_ifs with hw hse hse
    · subst hse; rfl
    · by_cases hs : s 2 < m
      · by_contra hne0
        have hlt := hgt_z1 s hs hne0
        rw [monomialWeight_def] at hlt hw
        nlinarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1)]
      · exfalso; apply hse; ext i; fin_cases i
        · by_contra h0; push Not at h0
          have hs0 : (0 : ℚ) < (s 0 : ℚ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using Ne.symm h0))
          rw [monomialWeight_def] at hw
          have : 0 ≤ (s 1 : ℚ) * β' := mul_nonneg (Nat.cast_nonneg _) hβ'.le
          have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
          nlinarith
        · by_contra h1; push Not at h1
          have hs1 : (0 : ℚ) < (s 1 : ℚ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using Ne.symm h1))
          rw [monomialWeight_def] at hw
          have : 0 ≤ (s 0 : ℚ) * α' := mul_nonneg (Nat.cast_nonneg _) hα'.le
          have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
          nlinarith
        · have : s 2 = m := by
            by_contra h2; have hgt : m < s 2 := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm h2)
            rw [monomialWeight_def] at hw
            have : 0 ≤ (s 0 : ℚ) * α' := mul_nonneg (Nat.cast_nonneg _) hα'.le
            have : 0 ≤ (s 1 : ℚ) * β' := mul_nonneg (Nat.cast_nonneg _) hβ'.le
            have : (m : ℚ) < (s 2 : ℚ) := Nat.cast_lt.mpr hgt
            linarith
          simpa using this.symm
    · subst hse; exfalso; apply hw; rw [monomialWeight_def]; simp
    · rfl
  -- Step 3: Expand `g` mod `weightedIdealGT u v z α β 1` and analyze its min-weight `z`-free part.
  have hg_m : g ∈ maximalIdeal S := by
    dsimp only [g]; rw [← hspan]
    exact Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  obtain ⟨Ng, hNg⟩ := span_pow_le_weightedIdealGT u v z hα hβ 1
  let Pg := taylorPoly hdim hspan g Ng
  let Sg : Finset (Fin 3 →₀ ℕ) := Pg.support.filter (fun s ↦ s 2 = 0 ∧ monomialWeight α β s ≤ 1)
  have hg_pos : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan g s ≠ 0 → 1 ≤ s 0 + s 1 + s 2 := by
    intro s hcs
    have hg_w1 : g ∈ weightedIdeal u v z 1 1 1 := by
      have h1 := weightedIdeal_one_one_eq_pow u v z 1
      rw [pow_one, hspan, Nat.cast_one] at h1
      rw [h1]; exact hg_m
    have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one 1 g).mp
      hg_w1 s hcs
    rw [monomialWeight_def] at hge
    have : (1 : ℚ) ≤ ((s 0 + s 1 + s 2 : ℕ) : ℚ) := by push_cast at hge ⊢; linarith
    exact Nat.cast_le.mp this
  have hgt_rem (w : ℚ) (hw : 0 < w) (hw1 : w ≤ 1) :
      (taylorRemainder hdim hspan g Ng).1 ∈ weightedIdealGT u v z (α / w) (β / w) 1 := by
    have hle_gt : weightedIdealGT u v z α β 1 ≤ weightedIdealGT u v z (α / w) (β / w) 1 := by
      refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hlt1, rfl⟩
      have hα_le : α ≤ α / w := (le_div_iff₀ hw).mpr (by nlinarith)
      have hβ_le : β ≤ β / w := (le_div_iff₀ hw).mpr (by nlinarith)
      exact monomial_mem_weightedIdealGT u v z (by
        nlinarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j])
    rw [hspan] at hNg; exact hle_gt (hNg (taylorRemainder hdim hspan g Ng).2)
  by_cases hSg : Sg.Nonempty
  · obtain ⟨s_min, hs_min, hmin_le⟩ :=
      Sg.exists_min_image (fun s ↦ monomialWeight α β s) hSg
    set w0 : ℚ := monomialWeight α β s_min
    have hs_min_f := Finset.mem_filter.mp hs_min
    have hcs_min : taylorCoeff hdim hspan g s_min ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp hs_min_f.1; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    have hs_min_pos : 1 ≤ s_min 0 + s_min 1 := by
      have := hg_pos s_min hcs_min; omega
    have hw0_pos : 0 < w0 := by
      dsimp only [w0]; rw [monomialWeight_def, hs_min_f.2.1, Nat.cast_zero, add_zero]
      rcases (show 1 ≤ s_min 0 ∨ 1 ≤ s_min 1 by omega) with h0 | h1
      · have : (0 : ℚ) < (s_min 0 : ℚ) := Nat.cast_pos.mpr (by omega)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s_min 1)) hβ.le]
      · have : (0 : ℚ) < (s_min 1 : ℚ) := Nat.cast_pos.mpr (by omega)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s_min 0)) hα.le]
    have hw0_le1 : w0 ≤ 1 := hs_min_f.2.2
    let α1 : ℚ := α / w0
    let β1 : ℚ := β / w0
    have hα1 : 0 < α1 := div_pos hα hw0_pos
    have hβ1 : 0 < β1 := div_pos hβ hw0_pos
    have hα_le1 : α ≤ α1 := (le_div_iff₀ hw0_pos).mpr (by nlinarith)
    have hβ_le1 : β ≤ β1 := (le_div_iff₀ hw0_pos).mpr (by nlinarith)
    let F0 : Finset (ℕ × ℕ) := (Sg.filter (fun s ↦ monomialWeight α β s = w0)).image
      (fun s ↦ (s 0, s 1))
    let r0 : ℕ × ℕ → S := fun p ↦ Pg.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
    have hF0_wt : ∀ p ∈ F0, (p.1 : ℚ) * α1 + (p.2 : ℚ) * β1 = 1 := by
      intro p hp; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      have hsf := Finset.mem_filter.mp hs
      have hsf2 := Finset.mem_filter.mp hsf.1
      have hws : (s 0 : ℚ) * α + (s 1 : ℚ) * β = w0 := by
        have := hsf.2; rw [monomialWeight_def, hsf2.2.1, Nat.cast_zero, add_zero] at this
        exact this
      dsimp only [α1, β1]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hws,
        div_self hw0_pos.ne']
    have hf_w1 : f ∈ weightedIdeal u v z α1 β1 m := by
      have hle : weightedIdeal u v z α β m ≤ weightedIdeal u v z α1 β1 m := by
        refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
        exact monomial_mem_weightedIdeal u v z (by
          nlinarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j])
      exact hle hf_w
    let h0_sum : S := ∑ p ∈ F0, r0 p * u ^ p.1 * v ^ p.2
    have hg_sub_gt : g - h0_sum ∈ weightedIdealGT u v z α1 β1 1 := by
      have hsub_Pg : eval (paramTuple u v z) Pg - h0_sum =
          ∑ s ∈ Pg.support.filter (fun s ↦ ¬ (s 2 = 0 ∧ monomialWeight α β s = w0)),
            Pg.coeff s * (u ^ s 0 * v ^ s 1 * z ^ s 2) := by
        conv_lhs => rw [Pg.as_sum]
        rw [map_sum,
          ← Finset.sum_filter_add_sum_filter_not Pg.support
            (fun s ↦ s 2 = 0 ∧ monomialWeight α β s = w0)]
        have hpart : ∑ s ∈ Pg.support.filter (fun s ↦ s 2 = 0 ∧ monomialWeight α β s = w0),
            eval (paramTuple u v z) (monomial s (Pg.coeff s)) = h0_sum := by
          have hfilt_eq : Pg.support.filter (fun s ↦ s 2 = 0 ∧ monomialWeight α β s = w0) =
              Sg.filter (fun s ↦ monomialWeight α β s = w0) := by
            ext s; simp only [Sg, Finset.mem_filter]; constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3 ▸ hw0_le1⟩, h3⟩
            · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
          rw [hfilt_eq]; dsimp only [h0_sum, F0]
          rw [Finset.sum_image (by
            intro s₁ hs₁ s₂ hs₂ heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).2.1
            have hc0 : s₁ 0 = s₂ 0 := congrArg Prod.fst heq
            have hc1 : s₁ 1 = s₂ 1 := congrArg Prod.snd heq
            ext i; fin_cases i
            · exact hc0
            · exact hc1
            · change s₁ 2 = s₂ 2; omega)]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs2 : s 2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
          have hs_eq : Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single 1 (s 1) = s := by
            ext i; fin_cases i <;> simp [hs2]
          rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
            paramTuple_zero, paramTuple_one, paramTuple_two, hs2, pow_zero, mul_one]
          dsimp only [r0]; rw [hs_eq]; ring
        rw [hpart, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          paramTuple_zero, paramTuple_one, paramTuple_two]
      rw [show g - h0_sum = (eval (paramTuple u v z) Pg - h0_sum) +
          (taylorRemainder hdim hspan g Ng).1 by
        have := sub_eval_taylorPoly_eq_remainder hdim hspan g Ng; linear_combination this]
      refine add_mem ?_ (hgt_rem w0 hw0_pos hw0_le1)
      rw [hsub_Pg]; refine Ideal.sum_mem _ fun s hs ↦ ?_
      have hsf := Finset.mem_filter.mp hs
      have hcs : taylorCoeff hdim hspan g s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp hsf.1; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z ?_)
      by_cases hs2 : s 2 = 0
      · have hne_w0 : monomialWeight α β s ≠ w0 := fun hw ↦ hsf.2 ⟨hs2, hw⟩
        have hgt_w0 : w0 < monomialWeight α β s := by
          by_cases hle1 : monomialWeight α β s ≤ 1
          · exact lt_of_le_of_ne (hmin_le s (Finset.mem_filter.mpr ⟨hsf.1, hs2, hle1⟩)) hne_w0.symm
          · push Not at hle1; linarith
        rw [monomialWeight_def, hs2, Nat.cast_zero, add_zero] at hgt_w0
        rw [hs2, Nat.cast_zero, add_zero]
        dsimp only [α1, β1]
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
        exact (one_lt_div hw0_pos).mpr hgt_w0
      · have hs2_pos : 1 ≤ s 2 := Nat.pos_of_ne_zero hs2
        by_cases hgt2 : 2 ≤ s 2
        · have : (2 : ℚ) ≤ (s 2 : ℚ) := by exact_mod_cast hgt2
          have : 0 ≤ (s 0 : ℚ) * α1 := mul_nonneg (Nat.cast_nonneg _) hα1.le
          have : 0 ≤ (s 1 : ℚ) * β1 := mul_nonneg (Nat.cast_nonneg _) hβ1.le
          linarith
        · have hs2_eq1 : s 2 = 1 := by omega
          have h01 : 1 ≤ s 0 + s 1 := by
            by_contra h0; push Not at h0
            have hs0 : s 0 = 0 := by omega
            have hs1 : s 1 = 0 := by omega
            have hs_eq : s = Finsupp.single 2 1 := by
              ext i; fin_cases i <;> simp [hs0, hs1, hs2_eq1]
            have hg_uv : g ∈ Ideal.span ({u, v} : Set S) := by
              dsimp only [g]
              exact Ideal.mul_mem_left _ _
                (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
                  (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
            have hu_gt : u ∈ weightedIdealGT u v z 2 2 1 := by
              simpa using monomial_mem_weightedIdealGT u v z (α := 2) (β := 2) (r := 1)
                (i := 1) (j := 0) (l := 0) (by norm_num)
            have hv_gt : v ∈ weightedIdealGT u v z 2 2 1 := by
              simpa using monomial_mem_weightedIdealGT u v z (α := 2) (β := 2) (r := 1)
                (i := 0) (j := 1) (l := 0) (by norm_num)
            have huv_in : g ∈ weightedIdealGT u v z 2 2 1 := by
              have hle : Ideal.span ({u, v} : Set S) ≤ weightedIdealGT u v z 2 2 1 := by
                rw [Ideal.span_le]; rintro x (rfl | rfl)
                · exact hu_gt
                · exact hv_gt
              exact hle hg_uv
            have hlt1 := (mem_weightedIdealGT_iff_taylorCoeff hdim hspan (by norm_num) (by norm_num)
              1 g).mp huv_in s hcs
            rw [hs_eq, monomialWeight_def] at hlt1; simp at hlt1
          rw [hs2_eq1, Nat.cast_one]
          rcases (show 1 ≤ s 0 ∨ 1 ≤ s 1 by omega) with h0 | h1
          · have : (0 : ℚ) < (s 0 : ℚ) := Nat.cast_pos.mpr (by omega)
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 1)) hβ1.le]
          · have : (0 : ℚ) < (s 1 : ℚ) := Nat.cast_pos.mpr (by omega)
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 0)) hα1.le]
    obtain ⟨hspan_h0, hf_h0, hwin_h0⟩ :=
      weightedInitialForm_param_change_z_finset hdim hspan hα1 hβ1 r0 F0 hF0_wt hf_w1
    have hsub_z1 : z1 - (z + h0_sum) ∈ weightedIdealGT u v (z + h0_sum) α1 β1 1 := by
      have hgt_eq : weightedIdealGT u v (z + h0_sum) α1 β1 1 = weightedIdealGT u v z α1 β1 1 := by
        have hstep : ∀ (G : Finset (ℕ × ℕ)), (∀ p ∈ G, (p.1 : ℚ) * α1 + (p.2 : ℚ) * β1 = 1) →
            weightedIdealGT u v (z + ∑ p ∈ G, r0 p * u ^ p.1 * v ^ p.2) α1 β1 1 =
              weightedIdealGT u v z α1 β1 1 := fun G hG ↦ by
          induction G using Finset.induction_on with
          | empty => simp
          | insert p G hpG ihG =>
            rw [Finset.sum_insert hpG,
              show z + (r0 p * u ^ p.1 * v ^ p.2 + ∑ x ∈ G, r0 x * u ^ x.1 * v ^ x.2) =
                (z + ∑ x ∈ G, r0 x * u ^ x.1 * v ^ x.2) + r0 p * u ^ p.1 * v ^ p.2 by ring,
              weightedIdealGT_param_change_z (hG p (Finset.mem_insert_self p G)),
              ihG (fun q hq ↦ hG q (Finset.mem_insert_of_mem hq))]
        exact hstep F0 hF0_wt
      rw [hgt_eq, hz1_eq, add_sub_add_left_eq_sub]; exact hg_sub_gt
    have hsame := (weightedInitialForm_eq_of_sub_mem_gt hdim hspan_h0 hspan1 hα1 hβ1
      hsub_z1 hf_h0).2
    obtain ⟨hf1_1, hwin1_eq⟩ := hwin1_pure α1 β1 hα1 hβ1 hα_le1 hβ_le1
    have hwin_rel : C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
          (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
        aeval ![X 0, X 1, X 2 - ∑ p ∈ F0, C (residue S (r0 p)) * X 0 ^ p.1 * X 1 ^ p.2]
          (weightedInitialForm hdim hspan hα1 hβ1 m hf_w1) :=
      hwin1_eq.symm.trans ((hsame hf1_1).trans hwin_h0)
    let P0 : MvPolynomial (Fin 2) (ResidueField S) :=
      ∑ p ∈ F0, C (residue S (r0 p)) * X 0 ^ p.1 * X 1 ^ p.2
    have hP0_ren : rename Fin.castSucc P0 =
        ∑ p ∈ F0, C (residue S (r0 p)) * X 0 ^ p.1 * X 1 ^ p.2 := by
      dsimp only [P0]; simp [map_sum, map_mul, map_pow]
    have hP0_ne : P0 ≠ 0 := by
      intro h0
      let t_min : Fin 2 →₀ ℕ := Finsupp.single 0 (s_min 0) + Finsupp.single 1 (s_min 1)
      have hp_mem : (s_min 0, s_min 1) ∈ F0 :=
        Finset.mem_image.mpr ⟨s_min, Finset.mem_filter.mpr ⟨hs_min, rfl⟩, rfl⟩
      have hcoeff : P0.coeff t_min = residue S (r0 (s_min 0, s_min 1)) := by
        have hmon (p : ℕ × ℕ) : C (residue S (r0 p)) *
            (X 0 : MvPolynomial (Fin 2) (ResidueField S)) ^ p.1 * X 1 ^ p.2 =
            monomial (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) (residue S (r0 p)) := by
          rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
            (fun _ _ _ ↦ pow_add _ _ _)]; simp [mul_assoc]
        dsimp only [P0]; rw [coeff_sum, Finset.sum_eq_single (s_min 0, s_min 1)]
        · rw [hmon, coeff_monomial]; simp [t_min]
        · intro p _ hne; rw [hmon, coeff_monomial]
          have hne_t : Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 ≠ t_min :=
            fun heq ↦ hne (Prod.ext
              (by have := congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) heq; simpa [t_min] using this)
              (by have := congrArg (fun q : Fin 2 →₀ ℕ ↦ q 1) heq; simpa [t_min] using this))
          simp [hne_t]
        · intro h; exact absurd hp_mem h
      have hdeg_lt : s_min 0 + s_min 1 + s_min 2 < Ng := by
        by_contra hge; apply mem_support_iff.mp hs_min_f.1
        rw [coeff_taylorPoly]; simp [hge]
      have hs_eq : Finsupp.single (0 : Fin 3) (s_min 0) + Finsupp.single 1 (s_min 1) = s_min := by
        ext i; fin_cases i <;> simp [hs_min_f.2.1]
      have hr_val : residue S (r0 (s_min 0, s_min 1)) = taylorCoeff hdim hspan g s_min := by
        dsimp only [r0]; rw [hs_eq, coeff_taylorPoly]; simp [hdeg_lt, residue_residueSection]
      have := congrArg (fun q ↦ q.coeff t_min) h0
      rw [hcoeff, hr_val, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact hcs_min this
    -- Invert the shift to express `weightedInitialForm (u, v, z) α1 β1 m`:
    have hwin_orig : weightedInitialForm hdim hspan hα1 hβ1 m hf_w1 =
        C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
          (X 2 + rename Fin.castSucc P0) ^ m := by
      have hinv := congrArg (aeval (R := ResidueField S)
        ![X 0, X 1, X 2 + rename Fin.castSucc P0]) hwin_rel
      rw [← AlgHom.comp_apply] at hinv
      have hcomp : (aeval ![X 0, X 1, X 2 + rename Fin.castSucc P0]).comp
          (aeval ![X 0, X 1, X 2 - ∑ p ∈ F0, C (residue S (r0 p)) * X 0 ^ p.1 * X 1 ^ p.2]) =
          AlgHom.id _ _ := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i
        · simp
        · simp
        · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, ← hP0_ren]
          have hfix : aeval ![X 0, X 1, X 2 + rename Fin.castSucc P0] (rename Fin.castSucc P0) =
              rename Fin.castSucc P0 := by
            rw [← AlgHom.comp_apply]
            have h1 : (aeval ![X 0, X 1, X 2 + rename Fin.castSucc P0]).comp
                (rename Fin.castSucc) = rename Fin.castSucc := by
              apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp
            rw [h1]
          change aeval ![X 0, X 1, X 2 + rename Fin.castSucc P0]
            (X 2 - rename Fin.castSucc P0) = X 2
          rw [map_sub, aeval_X, hfix]; simp
      rw [hcomp, AlgHom.id_apply] at hinv
      rw [← hinv]; simp [map_mul, map_pow, algebraMap_eq]
    by_cases hw0_eq1 : w0 = 1
    · have hα1_eq : α1 = α := by dsimp only [α1]; rw [hw0_eq1, div_one]
      have hβ1_eq : β1 = β := by dsimp only [β1]; rw [hw0_eq1, div_one]
      have hwin_eq_ab : weightedInitialForm hdim hspan hα hβ m hf_w =
          C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
            (X 2 + rename Fin.castSucc P0) ^ m := by
        rw [← hwin_orig]; ext s
        simp only [coeff_weightedInitialForm, monomialWeight_def, hα1_eq, hβ1_eq]
      have hP0_support_wt : ∀ t ∈ P0.support, (t 0 : ℚ) * α + (t 1 : ℚ) * β = 1 := by
        intro t ht; rw [mem_support_iff] at ht
        dsimp only [P0] at ht; rw [coeff_sum] at ht
        obtain ⟨p, hp, hpt'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
        have hmon : C (residue S (r0 p)) *
            (X 0 : MvPolynomial (Fin 2) (ResidueField S)) ^ p.1 * X 1 ^ p.2 =
            monomial (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) (residue S (r0 p)) := by
          rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
            (fun _ _ _ ↦ pow_add _ _ _)]; simp [mul_assoc]
        rw [hmon, coeff_monomial] at hpt'; split_ifs at hpt' with heq
        · subst heq; have h1 := hF0_wt p hp; rw [hα1_eq, hβ1_eq] at h1; simpa using h1
        · exact absurd rfl hpt'
      exact extreme_vertex_of_initial_pow hdim hspan hm hα hβ hwt hf_w hpt hstrict
        hP0_support_wt hP0_ne hwin_eq_ab
    · exact False.elim (absurd_initial_pow_of_lt_one hdim hspan hm hreg hα hβ hw0_pos
        (lt_of_le_of_ne hw0_le1 hw0_eq1) hf_w hf_w1 hP0_ne hwin_orig)
  · -- `Sg = ∅`: then `g ∈ weightedIdealGT u v z α β 1`, so `weightedInitialForm (u, v, z)` equals
    -- `C c1 * X 2 ^ m`, contradicting `(a₀, b₀) ∈ polyhedronPoints (u, v, z) f m`!
    exfalso
    have hg_gt : g ∈ weightedIdealGT u v z α β 1 := by
      rw [show g = eval (paramTuple u v z) Pg + (taylorRemainder hdim hspan g Ng).1 by
        have := sub_eval_taylorPoly_eq_remainder hdim hspan g Ng; linear_combination this]
      refine add_mem ?_ (by rw [hspan] at hNg; exact hNg (taylorRemainder hdim hspan g Ng).2)
      rw [Pg.as_sum, map_sum]; refine Ideal.sum_mem _ fun s hs ↦ ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        paramTuple_zero, paramTuple_one, paramTuple_two]
      have hcs : taylorCoeff hdim hspan g s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp hs; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z ?_)
      by_cases hs2 : s 2 = 0
      · by_contra hle; push Not at hle
        exact hSg ⟨s, Finset.mem_filter.mpr ⟨hs, hs2, by rwa [monomialWeight_def]⟩⟩
      · have hs2_pos : 1 ≤ s 2 := Nat.pos_of_ne_zero hs2
        by_cases hgt2 : 2 ≤ s 2
        · have : (2 : ℚ) ≤ (s 2 : ℚ) := by exact_mod_cast hgt2
          have : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα.le
          have : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
          linarith
        · have hs2_eq1 : s 2 = 1 := by omega
          have h01 : 1 ≤ s 0 + s 1 := by
            by_contra h0; push Not at h0
            have hs0 : s 0 = 0 := by omega
            have hs1 : s 1 = 0 := by omega
            have hs_eq : s = Finsupp.single 2 1 := by
              ext i; fin_cases i <;> simp [hs0, hs1, hs2_eq1]
            have hg_uv : g ∈ Ideal.span ({u, v} : Set S) := by
              dsimp only [g]
              exact Ideal.mul_mem_left _ _
                (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
                  (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
            have hu_gt : u ∈ weightedIdealGT u v z 2 2 1 := by
              simpa using monomial_mem_weightedIdealGT u v z (α := 2) (β := 2) (r := 1)
                (i := 1) (j := 0) (l := 0) (by norm_num)
            have hv_gt : v ∈ weightedIdealGT u v z 2 2 1 := by
              simpa using monomial_mem_weightedIdealGT u v z (α := 2) (β := 2) (r := 1)
                (i := 0) (j := 1) (l := 0) (by norm_num)
            have huv_in : g ∈ weightedIdealGT u v z 2 2 1 := by
              have hle : Ideal.span ({u, v} : Set S) ≤ weightedIdealGT u v z 2 2 1 := by
                rw [Ideal.span_le]; rintro x (rfl | rfl)
                · exact hu_gt
                · exact hv_gt
              exact hle hg_uv
            have hlt1 := (mem_weightedIdealGT_iff_taylorCoeff hdim hspan (by norm_num) (by norm_num)
              1 g).mp huv_in s hcs
            rw [hs_eq, monomialWeight_def] at hlt1; simp at hlt1
          rw [hs2_eq1, Nat.cast_one]
          rcases (show 1 ≤ s 0 ∨ 1 ≤ s 1 by omega) with h0 | h1
          · have : (0 : ℚ) < (s 0 : ℚ) := Nat.cast_pos.mpr (by omega)
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 1)) hβ.le]
          · have : (0 : ℚ) < (s 1 : ℚ) := Nat.cast_pos.mpr (by omega)
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 0)) hα.le]
    have hsame := (weightedInitialForm_eq_of_sub_mem_gt hdim hspan hspan1 hα hβ
      (by rwa [hz1_eq, add_sub_cancel_left]) hf_w).2
    obtain ⟨hf1_0, hwin1_0⟩ := hwin1_pure α β hα hβ le_rfl le_rfl
    have hwin_eq := (hsame hf1_0).symm.trans hwin1_0
    obtain ⟨s0, hs0_lt, hs0_ne, hs0_proj⟩ := hpt
    have hws0 : monomialWeight α β s0 = (m : ℚ) := by
      have h1 := congrArg Prod.fst hs0_proj
      have h2 := congrArg Prod.snd hs0_proj
      rw [projPoint_fst_eq] at h1; rw [projPoint_snd_eq] at h2
      have hden : (0 : ℚ) < (m : ℚ) - (s0 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs0_lt)
      rw [monomialWeight_def, (div_eq_iff hden.ne').mp h1.symm, (div_eq_iff hden.ne').mp h2.symm]
      linear_combination ((m : ℚ) - (s0 2 : ℚ)) * hwt
    have hc := congrArg (fun p ↦ p.coeff s0) hwin_eq
    have hne_s0 : Finsupp.single (2 : Fin 3) m ≠ s0 := by
      intro heq; have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 2) heq; simp at this; omega
    rw [coeff_weightedInitialForm,
      show C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
        (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
        monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) by
      rw [monomial_eq]; simp, coeff_monomial] at hc
    simp only [hws0, hne_s0, ↓reduceIte] at hc
    exact hs0_ne hc

end ExtremeVertexSurvival


end AlgebraicGeometry
