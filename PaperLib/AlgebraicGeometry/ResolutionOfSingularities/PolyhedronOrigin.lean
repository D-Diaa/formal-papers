/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronVertex

/-!
# Origin Point Blowups (Rows 3 & 4) and Extreme-Vertex Survival under Re-Preparation

This module proves the exact transformation laws for origin point blowups in the `u`-chart
(Row 3) and `v`-chart (Row 4), both before and after Hironaka re-preparation of `z'`:

1. **Raw Origin Blowup Pushforwards**: `pointBlowup_u_leftmostVertex` and
   `pointBlowup_v_leftmostVertex`.
2. **General Extreme-Vertex Survival Theorem**: `exists_strict_weight_leftmostVertex`,
   `lt_of_inNewtonPolyhedron_ne_extreme`, and `isVertexSolvable_of_not_inNewtonPolyhedron_extreme`
   — any strict extreme vertex `(a₀, b₀)` of `Δ(f; u, v; z)` that disappears under a `z`-change
   `z ↦ z'` with `Δ(z') ⊆ Δ(z)` must have integer coordinates `(a, b)` and be vertex-solvable!
3. **Rows 3 & 4 Hironaka-Prepared Survival & Strict Drop**: `blowup_taylorCoeff_zpow`,
   `pointBlowup_u_prepared_drop`, and `pointBlowup_v_prepared_drop`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

variable {S S' : Type u} [CommRing S] [CommRing S']

/-! ### 1. Raw Origin Point Blowup Vertex Pushforwards (Rows 3 & 4) -/

section RawOriginBlowup

private lemma bottomB_eq_leftmostA_swap [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    bottomB hdim hspan f m = leftmostA hdim (span_swap_uv hspan) f m := rfl

private lemma bottomA_eq_leftmostB_swap [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    bottomA hdim hspan f m = leftmostB hdim (span_swap_uv hspan) f m := rfl

private lemma pointBlowup_u_leftmostA_B [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f') :
    leftmostA hdim' hspan' f' m + 1 = deltaInv hdim hspan f m ∧
    ((polyhedronPoints hdim' hspan' f' m).Nonempty ↔ (polyhedronPoints hdim hspan f m).Nonempty) ∧
    leftmostB hdim' hspan' f' m ≤ leftmostB hdim hspan f m := by
  have h1δ : ((1 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    rw [le_deltaInv_iff_mem_weightedIdeal hdim hspan f m zero_lt_one, inv_one,
      weightedIdeal_one_one_eq_pow, hspan]
    exact hf
  have hleA_iff (a' : ℚ) (ha' : 0 < a') :
      (a' : WithTop ℚ) ≤ leftmostA hdim' hspan' f' m ↔
        ((a' + 1 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    have ha1 : 0 < a' + 1 := by linarith
    rw [le_leftmostA_iff_mem_weightedIdeal hdim' hspan' f' m ha',
      le_deltaInv_iff_mem_weightedIdeal hdim hspan f m ha1]
    have hα_eq : a'⁻¹ / (1 + a'⁻¹) = (a' + 1)⁻¹ := by field_simp
    constructor
    · intro hall
      rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan (inv_pos.mpr ha1) (inv_pos.mpr ha1)
        (m : ℚ) f]
      intro s hcs; rw [monomialWeight_def]
      by_contra hlt; push Not at hlt
      by_cases hs1 : s 1 = 0
      · have hmem := (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
          hf_eq (inv_pos.mpr ha') zero_lt_one).mpr (hall 1 zero_lt_one)
        have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan (div_pos (inv_pos.mpr ha')
          (by positivity)) (div_pos (by positivity) (by positivity)) (m : ℚ) f).mp hmem s hcs
        rw [monomialWeight_def, hα_eq, hs1, Nat.cast_zero, zero_mul, add_zero] at hge
        rw [hs1, Nat.cast_zero, zero_mul, add_zero] at hlt; linarith
      · have hs1_pos : (0 : ℚ) < (s 1 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs1)
        let ε : ℚ := ((m : ℚ) - ((s 0 : ℚ) * (a' + 1)⁻¹ + (s 1 : ℚ) * (a' + 1)⁻¹ + (s 2 : ℚ))) /
          (2 * (s 1 : ℚ))
        have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
        let β' : ℚ := ε * (1 + a'⁻¹)
        have hβ' : 0 < β' := mul_pos hε (by positivity)
        have hmem := (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
          hf_eq (inv_pos.mpr ha') hβ').mpr (hall β' hβ')
        have hβ_eq : (a'⁻¹ + β') / (1 + a'⁻¹) = (a' + 1)⁻¹ + ε := by
          dsimp only [β']; field_simp
        have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan (div_pos (inv_pos.mpr ha')
          (by positivity)) (div_pos (by positivity) (by positivity)) (m : ℚ) f).mp hmem s hcs
        rw [monomialWeight_def, hα_eq, hβ_eq] at hge
        have hmul : (s 1 : ℚ) * ε =
            ((m : ℚ) - ((s 0 : ℚ) * (a' + 1)⁻¹ + (s 1 : ℚ) * (a' + 1)⁻¹ + (s 2 : ℚ))) / 2 := by
          dsimp only [ε]; field_simp
        linarith
    · intro hfw β' hβ'
      refine (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
        (inv_pos.mpr ha') hβ').mp ?_
      have hle : weightedIdeal u v z (a' + 1)⁻¹ (a' + 1)⁻¹ m ≤
          weightedIdeal u v z (a'⁻¹ / (1 + a'⁻¹)) ((a'⁻¹ + β') / (1 + a'⁻¹)) m := by
        refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
        refine monomial_mem_weightedIdeal u v z ?_
        have hβ_ge : (a' + 1)⁻¹ ≤ (a'⁻¹ + β') / (1 + a'⁻¹) := by
          have : (a'⁻¹ + β') / (1 + a'⁻¹) = (a' + 1)⁻¹ + β' / (1 + a'⁻¹) := by field_simp
          rw [this]; linarith [div_pos hβ' (by positivity : (0 : ℚ) < 1 + a'⁻¹)]
        rw [hα_eq]; nlinarith [Nat.cast_nonneg (α := ℚ) j]
      exact hle hfw
  have hA_eq : leftmostA hdim' hspan' f' m + 1 = deltaInv hdim hspan f m := by
    cases hA' : leftmostA hdim' hspan' f' m with
    | top =>
      cases hδ : deltaInv hdim hspan f m with
      | top => rfl
      | coe d =>
        have ha' : 0 < max d 0 + 1 := by positivity
        have hge := (hleA_iff (max d 0 + 1) ha').mp (by rw [hA']; exact le_top)
        rw [hδ, WithTop.coe_le_coe] at hge; linarith [le_max_left d 0]
    | coe a' =>
      cases hδ : deltaInv hdim hspan f m with
      | top =>
        have ha' : 0 < max a' 0 + 1 := by positivity
        have hge := (hleA_iff (max a' 0 + 1) ha').mpr (by rw [hδ]; exact le_top)
        rw [hA', WithTop.coe_le_coe] at hge; linarith [le_max_left a' 0]
      | coe d =>
        have ha'_nn : 0 ≤ a' := by
          have hne' : (polyhedronPoints hdim' hspan' f' m).Nonempty := by
            by_contra hemp
            have htop := (leftmostA_eq_top_iff hdim' hspan' f' m).mpr
              (Set.not_nonempty_iff_eq_empty.mp hemp)
            rw [htop] at hA'; exact WithTop.top_ne_coe hA'
          obtain ⟨a₀, _, ha₀, _, hA₀, _, _, _, _⟩ := exists_leftmostVertex hdim' hspan' f' m hne'
          exact WithTop.coe_injective (hA₀.symm.trans hA') ▸ ha₀
        have hd_ge1 : 1 ≤ d := WithTop.coe_le_coe.mp (hδ ▸ h1δ)
        change ((a' + 1 : ℚ) : WithTop ℚ) = (d : WithTop ℚ)
        congr 1; apply le_antisymm
        · by_cases ha'0 : a' = 0
          · linarith
          · exact WithTop.coe_le_coe.mp
              (hδ ▸ (hleA_iff a' (lt_of_le_of_ne ha'_nn (Ne.symm ha'0))).mp (by rw [hA']))
        · by_cases hd1 : d = 1
          · linarith
          · have h1 := (hleA_iff (d - 1) (sub_pos.mpr (lt_of_le_of_ne hd_ge1 (Ne.symm hd1)))).mpr
              (by rw [hδ, sub_add_cancel])
            rw [hA', WithTop.coe_le_coe] at h1; linarith
  have hne_iff : (polyhedronPoints hdim' hspan' f' m).Nonempty ↔
      (polyhedronPoints hdim hspan f m).Nonempty := by
    have h1 := leftmostA_eq_top_iff hdim' hspan' f' m
    have h2 := deltaInv_eq_top_iff hdim hspan f m
    simp only [Set.nonempty_iff_ne_empty, ne_eq, ← h1, ← h2]
    constructor <;> intro hne htop
    · rw [htop] at hA_eq; cases h' : leftmostA hdim' hspan' f' m with
      | top => exact hne h'
      | coe a' => rw [h'] at hA_eq; exact WithTop.coe_ne_top hA_eq
    · rw [htop, WithTop.top_add] at hA_eq; exact hne hA_eq.symm
  have hB_le : leftmostB hdim' hspan' f' m ≤ leftmostB hdim hspan f m := by
    by_cases hne : (polyhedronPoints hdim hspan f m).Nonempty
    · obtain ⟨a, b, _, _, hA, hB, _, _, _⟩ := exists_leftmostVertex hdim hspan f m hne
      have hδ_ne : deltaInv hdim hspan f m ≠ ⊤ := fun htop ↦
        (Set.not_nonempty_iff_eq_empty.mpr ((deltaInv_eq_top_iff hdim hspan f m).mp htop)) hne
      cases hδ : deltaInv hdim hspan f m with
      | top => exact absurd hδ hδ_ne
      | coe d =>
        obtain ⟨p_d, hp_d, hsum_d⟩ := exists_min_sum_point hdim hspan f m hδ
        have hpd1_ge : a ≤ p_d.1 := WithTop.coe_le_coe.mp
          (hA ▸ leftmostA_le_projPoint hdim hspan f m hp_d)
        have hd_le : d ≤ a + b := by
          have := deltaInv_le_leftmostA_add_leftmostB hdim hspan f m hne
          rw [hδ, hA, hB] at this; exact WithTop.coe_le_coe.mp this
        have hpd2_le : p_d.2 ≤ b := by linarith
        have hpd_sum1 : 1 ≤ p_d.1 + p_d.2 := by
          have := WithTop.coe_le_coe.mp (hδ ▸ h1δ); linarith
        have hΔ' : inNewtonPolyhedron u' v' z' f' m (d - 1, p_d.2) := by
          rw [← hsum_d]
          exact pointBlowup_inNewtonPolyhedron hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
            (projPoint_mem_inNewtonPolyhedron hdim hspan f m hp_d)
        have hA' : leftmostA hdim' hspan' f' m = ((d - 1 : ℚ) : WithTop ℚ) := by
          cases h' : leftmostA hdim' hspan' f' m with
          | top =>
            rw [h', WithTop.top_add] at hA_eq
            exact absurd (hA_eq.trans hδ) WithTop.top_ne_coe
          | coe a' =>
            rw [h', hδ] at hA_eq
            have := WithTop.coe_injective
              (show ((a' + 1 : ℚ) : WithTop ℚ) = (d : WithTop ℚ) from hA_eq)
            congr 1; linarith
        calc leftmostB hdim' hspan' f' m
            ≤ (p_d.2 : WithTop ℚ) := leftmostB_le_of_inNewtonPolyhedron hdim' hspan' f' m hA' hΔ'
          _ ≤ (b : WithTop ℚ) := WithTop.coe_le_coe.mpr hpd2_le
          _ = leftmostB hdim hspan f m := hB.symm
    · rw [leftmostB_eq_top_of_empty _ _ _ _ hne]; exact le_top
  exact ⟨hA_eq, hne_iff, hB_le⟩

private lemma pointBlowup_u_bottomB [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    (hne_iff : (polyhedronPoints hdim' hspan' f' m).Nonempty ↔
      (polyhedronPoints hdim hspan f m).Nonempty) :
    bottomB hdim' hspan' f' m = bottomB hdim hspan f m := by
  have hbotB_eq : bottomB hdim' hspan' f' m = bottomB hdim hspan f m := by
    have hleB_iff (b : ℚ) (hb : 0 < b) :
        (b : WithTop ℚ) ≤ bottomB hdim' hspan' f' m ↔
          (b : WithTop ℚ) ≤ bottomB hdim hspan f m := by
      rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap]
      rw [le_leftmostA_iff_mem_weightedIdeal hdim' (span_swap_uv hspan') f' m hb,
        le_leftmostA_iff_mem_weightedIdeal hdim (span_swap_uv hspan) f m hb]
      have hbinv : 0 < b⁻¹ := inv_pos.mpr hb
      constructor
      · intro hall α hα
        rw [weightedIdeal_swap_uv, mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hbinv (m : ℚ) f]
        intro s hcs; rw [monomialWeight_def]
        by_contra hlt; push Not at hlt
        let g : ℚ := (m : ℚ) - ((s 0 : ℚ) * α + (s 1 : ℚ) * b⁻¹ + (s 2 : ℚ))
        have hg : 0 < g := sub_pos.mpr hlt
        let α' : ℚ := g / (2 * ((s 0 : ℚ) + (s 1 : ℚ) + (m : ℚ) + 1))
        have hden_pos : 0 < 2 * ((s 0 : ℚ) + (s 1 : ℚ) + (m : ℚ) + 1) := by positivity
        have hα' : 0 < α' := div_pos hg hden_pos
        have hmem' := hall α' hα'; rw [weightedIdeal_swap_uv] at hmem'
        have hmem := (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
          hf_eq hα' hbinv).mpr hmem'
        have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan (div_pos hα' (by linarith))
          (div_pos (by positivity) (by linarith)) (m : ℚ) f).mp hmem s hcs
        rw [monomialWeight_def] at hge
        have h1a : (0 : ℚ) < 1 + α' := by linarith
        have hmul := mul_le_mul_of_nonneg_right hge h1a.le
        have hsimp : ((s 0 : ℚ) * (α' / (1 + α')) + (s 1 : ℚ) * ((α' + b⁻¹) / (1 + α')) +
            (s 2 : ℚ)) * (1 + α') =
            ((s 0 : ℚ) + (s 1 : ℚ) + (s 2 : ℚ)) * α' + (s 1 : ℚ) * b⁻¹ + (s 2 : ℚ) := by
          field_simp [h1a.ne']; ring
        rw [hsimp] at hmul
        have hs0_nn : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα.le
        have hα'_bound : ((s 0 : ℚ) + (s 1 : ℚ) + (m : ℚ)) * α' ≤ g / 2 := by
          dsimp only [α']
          have h1 : ((s 0 : ℚ) + (s 1 : ℚ) + (m : ℚ)) ≤
              (s 0 : ℚ) + (s 1 : ℚ) + (m : ℚ) + 1 := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hα'.le
          have h3 : ((s 0 : ℚ) + (s 1 : ℚ) + (m : ℚ) + 1) *
              (g / (2 * ((s 0 : ℚ) + (s 1 : ℚ) + (m : ℚ) + 1))) = g / 2 := by
            field_simp [hden_pos.ne']
          linarith
        have hs2_le : (s 2 : ℚ) * α' ≤ (m : ℚ) * α' := by
          by_cases hs2m : (s 2 : ℚ) ≤ (m : ℚ)
          · exact mul_le_mul_of_nonneg_right hs2m hα'.le
          · exfalso; push Not at hs2m
            have : 0 ≤ (s 1 : ℚ) * b⁻¹ := mul_nonneg (Nat.cast_nonneg _) hbinv.le
            linarith
        have h0_le : 0 ≤ (m : ℚ) * α' := mul_nonneg (Nat.cast_nonneg _) hα'.le
        linarith
      · intro hall α' hα'
        rw [weightedIdeal_swap_uv]
        refine (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
          hα' hbinv).mp ?_
        have h1a : (0 : ℚ) < 1 + α' := by linarith
        rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan (div_pos hα' h1a)
          (div_pos (by positivity) h1a) (m : ℚ) f]
        intro s hcs; rw [monomialWeight_def]
        have hdeg : (m : ℚ) ≤ (s 0 : ℚ) + (s 1 : ℚ) + (s 2 : ℚ) := by
          have h1 := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one
            (m : ℚ) f).mp (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
          rw [monomialWeight_def] at h1; linarith
        have hs1_ge : (m : ℚ) - (s 2 : ℚ) ≤ (s 1 : ℚ) * b⁻¹ := by
          by_cases hs : s 2 < m
          · by_contra hlt; push Not at hlt
            by_cases hs0 : s 0 = 0
            · have hmem := hall 1 zero_lt_one; rw [weightedIdeal_swap_uv] at hmem
              have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one hbinv
                (m : ℚ) f).mp hmem s hcs
              rw [monomialWeight_def, hs0, Nat.cast_zero, zero_mul, zero_add] at hge; linarith
            · have hs0_pos : (0 : ℚ) < (s 0 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
              let α : ℚ := ((m : ℚ) - (s 2 : ℚ) - (s 1 : ℚ) * b⁻¹) / (2 * (s 0 : ℚ))
              have hα : 0 < α := div_pos (sub_pos.mpr hlt) (by linarith)
              have hmem := hall α hα; rw [weightedIdeal_swap_uv] at hmem
              have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hbinv (m : ℚ) f).mp
                hmem s hcs
              rw [monomialWeight_def] at hge
              have hmul : (s 0 : ℚ) * α = ((m : ℚ) - (s 2 : ℚ) - (s 1 : ℚ) * b⁻¹) / 2 := by
                dsimp only [α]; field_simp
              linarith
          · have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
            have : 0 ≤ (s 1 : ℚ) * b⁻¹ := mul_nonneg (Nat.cast_nonneg _) hbinv.le
            linarith
        have hrew : (s 0 : ℚ) * (α' / (1 + α')) + (s 1 : ℚ) * ((α' + b⁻¹) / (1 + α')) + (s 2 : ℚ) =
            (((s 0 : ℚ) + (s 1 : ℚ) + (s 2 : ℚ)) * α' + (s 1 : ℚ) * b⁻¹ + (s 2 : ℚ)) /
              (1 + α') := by
          field_simp [h1a.ne']; ring
        rw [hrew, le_div_iff₀ h1a]; nlinarith
    by_cases hne : (polyhedronPoints hdim hspan f m).Nonempty
    · have hne_sw := (nonempty_polyhedronPoints_swap_uv hdim hspan f m).mpr hne
      have hne'_sw := (nonempty_polyhedronPoints_swap_uv hdim' hspan' f' m).mpr (hne_iff.mpr hne)
      obtain ⟨b₀, _, hb₀, _, hB, _, _, _, _⟩ :=
        exists_leftmostVertex hdim (span_swap_uv hspan) f m hne_sw
      obtain ⟨b₀', _, hb₀', _, hB', _, _, _, _⟩ :=
        exists_leftmostVertex hdim' (span_swap_uv hspan') f' m hne'_sw
      rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap, hB', hB]
      congr 1; apply le_antisymm
      · by_cases hb'0 : b₀' = 0
        · linarith
        · exact WithTop.coe_le_coe.mp (hB ▸ (hleB_iff b₀' (lt_of_le_of_ne hb₀' (Ne.symm hb'0))).mp
            (by rw [bottomB_eq_leftmostA_swap, hB']))
      · by_cases hb0 : b₀ = 0
        · linarith
        · exact WithTop.coe_le_coe.mp (hB' ▸ (hleB_iff b₀ (lt_of_le_of_ne hb₀ (Ne.symm hb0))).mpr
            (by rw [bottomB_eq_leftmostA_swap, hB]))
    · have hne' : ¬ (polyhedronPoints hdim' hspan' f' m).Nonempty := fun h ↦ hne (hne_iff.mp h)
      have h1 := (leftmostA_eq_top_iff hdim (span_swap_uv hspan) f m).mpr
        (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne
          ((nonempty_polyhedronPoints_swap_uv hdim hspan f m).mp h))
      have h2 := (leftmostA_eq_top_iff hdim' (span_swap_uv hspan') f' m).mpr
        (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne'
          ((nonempty_polyhedronPoints_swap_uv hdim' hspan' f' m).mp h))
      rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap, h1, h2]
  exact hbotB_eq

private lemma pointBlowup_u_bottomA [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    (hne_iff : (polyhedronPoints hdim' hspan' f' m).Nonempty ↔
      (polyhedronPoints hdim hspan f m).Nonempty)
    (hbotB_eq : bottomB hdim' hspan' f' m = bottomB hdim hspan f m) :
    bottomA hdim' hspan' f' m + 1 = bottomA hdim hspan f m + bottomB hdim hspan f m := by
  have hbotA_eq : bottomA hdim' hspan' f' m + 1 =
      bottomA hdim hspan f m + bottomB hdim hspan f m := by
    by_cases hne : (polyhedronPoints hdim hspan f m).Nonempty
    · have hne_sw := (nonempty_polyhedronPoints_swap_uv hdim hspan f m).mpr hne
      have hne'_sw := (nonempty_polyhedronPoints_swap_uv hdim' hspan' f' m).mpr (hne_iff.mpr hne)
      obtain ⟨b₀, a₀, hb₀, _, hB, hA, hba₀, ⟨kb, hkb⟩, _⟩ :=
        exists_leftmostVertex hdim (span_swap_uv hspan) f m hne_sw
      obtain ⟨b₀', a₀', _, _, hB', hA', hba₀', _, _⟩ :=
        exists_leftmostVertex hdim' (span_swap_uv hspan') f' m hne'_sw
      have hb_eq : b₀' = b₀ := WithTop.coe_injective (by
        rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap] at hbotB_eq
        rw [← hB', ← hB]; exact hbotB_eq)
      subst b₀'
      have hsum1 : 1 ≤ a₀ + b₀ := by
        have hΔ := (inNewtonPolyhedron_swap_uv u v z f m a₀ b₀).mp
          (projPoint_mem_inNewtonPolyhedron hdim (span_swap_uv hspan) f m hba₀)
        have := hΔ.2.2 1 1 zero_lt_one zero_lt_one (by rwa [weightedIdeal_one_one_eq_pow, hspan])
        linarith
      have hle1 : a₀' ≤ a₀ + b₀ - 1 := by
        have hΔ' : inNewtonPolyhedron v' u' z' f' m (b₀, a₀ + b₀ - 1) :=
          (inNewtonPolyhedron_swap_uv u' v' z' f' m (a₀ + b₀ - 1) b₀).mpr
            (pointBlowup_inNewtonPolyhedron hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
              ((inNewtonPolyhedron_swap_uv u v z f m a₀ b₀).mp
                (projPoint_mem_inNewtonPolyhedron hdim (span_swap_uv hspan) f m hba₀)))
        exact WithTop.coe_le_coe.mp
          (hA' ▸ leftmostB_le_of_inNewtonPolyhedron hdim' (span_swap_uv hspan') f' m hB' hΔ')
      have hge1 : a₀ + b₀ - 1 ≤ a₀' := by
        by_contra hlt; push Not at hlt
        have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hΔ'_pt : inNewtonPolyhedron u' v' z' f' m (a₀', b₀) :=
          (inNewtonPolyhedron_swap_uv u' v' z' f' m a₀' b₀).mp
            (projPoint_mem_inNewtonPolyhedron hdim' (span_swap_uv hspan') f' m hba₀')
        have hgap : ∀ s : Fin 3 →₀ ℕ, s 2 < m → taylorCoeff hdim hspan f s ≠ 0 →
            b₀ < (projPoint m s).2 → b₀ + 1 / (m.factorial : ℚ) ≤ (projPoint m s).2 := by
          intro s hs hcs hgt
          rw [projPoint_snd_eq_nat_div hs, hkb] at hgt ⊢
          have hlt_nat : kb < s 1 * (m.factorial / (m - s 2)) :=
            Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hfac_pos).mp hgt)
          have hle_q : ((kb : ℚ) + 1) / (m.factorial : ℚ) ≤
              ((s 1 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (show kb + 1 ≤ _ from hlt_nat))
              hfac_pos.le
          rw [add_div] at hle_q; exact hle_q
        have hpt_bound : ∀ s : Fin 3 →₀ ℕ, s 2 < m → taylorCoeff hdim hspan f s ≠ 0 →
            b₀ ≤ (projPoint m s).2 ∧
            ((projPoint m s).2 = b₀ → a₀ ≤ (projPoint m s).1) ∧
            1 ≤ (projPoint m s).1 + (projPoint m s).2 := by
          intro s hs hcs
          have hΔs : inNewtonPolyhedron v u z f m ((projPoint m s).2, (projPoint m s).1) :=
            (inNewtonPolyhedron_swap_uv u v z f m _ _).mpr
              (projPoint_mem_inNewtonPolyhedron hdim hspan f m ⟨s, hs, hcs, rfl⟩)
          have hb_le : b₀ ≤ (projPoint m s).2 := WithTop.coe_le_coe.mp
            (hB ▸ leftmostA_le_of_inNewtonPolyhedron hdim (span_swap_uv hspan) hΔs hne_sw)
          have hsum_s : 1 ≤ (projPoint m s).1 + (projPoint m s).2 := by
            have := (projPoint_mem_inNewtonPolyhedron hdim hspan f m ⟨s, hs, hcs, rfl⟩).2.2
              1 1 zero_lt_one zero_lt_one (by rwa [weightedIdeal_one_one_eq_pow, hspan])
            linarith
          refine ⟨hb_le, fun heq ↦ ?_, hsum_s⟩
          exact WithTop.coe_le_coe.mp (hA ▸ leftmostB_le_of_inNewtonPolyhedron hdim
            (span_swap_uv hspan) f m hB (by rwa [heq] at hΔs))
        by_cases hb0 : b₀ = 0
        · have ha_gt1 : 0 < a₀ + b₀ - 1 := by linarith
          let α' : ℚ := (a₀ + b₀ - 1)⁻¹
          let β' : ℚ := (m.factorial : ℚ)
          have hα' : 0 < α' := inv_pos.mpr ha_gt1
          have hβ' : 0 < β' := hfac_pos
          have hf'_w : f' ∈ weightedIdeal u' v' z' α' β' m := by
            refine (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
              hf_eq hα' hβ').mp ?_
            have h1a : (0 : ℚ) < 1 + α' := by linarith
            rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan (div_pos hα' h1a)
              (div_pos (by positivity) h1a) (m : ℚ) f]
            intro s hcs; rw [monomialWeight_def]
            by_cases hs : s 2 < m
            · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
              obtain ⟨hb_le, ha_le, hsum_s⟩ := hpt_bound s hs hcs
              have hlin : 1 ≤ ((projPoint m s).1 + (projPoint m s).2 - 1) * α' +
                  (projPoint m s).2 * β' := by
                by_cases heq : (projPoint m s).2 = b₀
                · have ha_ge := ha_le heq
                  have : 1 ≤ (a₀ + b₀ - 1) * α' := by
                    dsimp only [α']; rw [mul_inv_cancel₀ ha_gt1.ne']
                  nlinarith [mul_nonneg (hb0 ▸ hb_le) hβ'.le]
                · have h2 := hgap s hs hcs (lt_of_le_of_ne hb_le (Ne.symm heq))
                  rw [hb0, zero_add] at h2
                  have : 1 ≤ (projPoint m s).2 * β' := by
                    have := mul_le_mul_of_nonneg_right h2 hβ'.le
                    dsimp only [β'] at this ⊢; field_simp [hfac_pos.ne'] at this; linarith
                  nlinarith [mul_nonneg (sub_nonneg.mpr hsum_s) hα'.le]
              have hrew : (s 0 : ℚ) * (α' / (1 + α')) + (s 1 : ℚ) * ((α' + β') / (1 + α')) +
                  (s 2 : ℚ) = (s 2 : ℚ) + ((m : ℚ) - (s 2 : ℚ)) *
                    (((projPoint m s).1 + (projPoint m s).2) * α' + (projPoint m s).2 * β') /
                      (1 + α') := by
                rw [projPoint_fst_eq, projPoint_snd_eq]; field_simp [h1a.ne', hden.ne']; ring
              rw [hrew, mul_div_assoc]
              have hdiv : 1 ≤ (((projPoint m s).1 + (projPoint m s).2) * α' +
                  (projPoint m s).2 * β') / (1 + α') := (one_le_div h1a).mpr (by linarith)
              have := mul_le_mul_of_nonneg_left hdiv hden.le; linarith
            · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
              have h0 : 0 ≤ (s 0 : ℚ) * (α' / (1 + α')) := by positivity
              have h1 : 0 ≤ (s 1 : ℚ) * ((α' + β') / (1 + α')) := by positivity
              linarith
          have h1 := hΔ'_pt.2.2 α' β' hα' hβ' hf'_w
          rw [hb0, zero_mul, add_zero] at h1
          have hlt1 : a₀' * α' < 1 := by
            dsimp only [α']; rw [← div_eq_mul_inv, div_lt_one ha_gt1]; exact hlt
          linarith
        · have hb_pos : 0 < b₀ := lt_of_le_of_ne hb₀ (Ne.symm hb0)
          let c : ℚ := a₀ + b₀ - 1
          have hc_nn : 0 ≤ c := by dsimp only [c]; linarith
          let α' : ℚ := (1 + (b₀ + 1 / (m.factorial : ℚ)) * c * (m.factorial : ℚ) + 2 * c)⁻¹
          have hdenα : 0 < 1 + (b₀ + 1 / (m.factorial : ℚ)) * c * (m.factorial : ℚ) + 2 * c := by
            positivity
          have hα' : 0 < α' := inv_pos.mpr hdenα
          have hcα_lt : c * α' < 1 := by
            dsimp only [α']; rw [← div_eq_mul_inv, div_lt_one hdenα]
            have : 0 ≤ (b₀ + 1 / (m.factorial : ℚ)) * c * (m.factorial : ℚ) := by positivity
            linarith
          let β' : ℚ := (1 - c * α') / b₀
          have hβ' : 0 < β' := div_pos (sub_pos.mpr hcα_lt) hb_pos
          have hf'_w : f' ∈ weightedIdeal u' v' z' α' β' m := by
            refine (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
              hf_eq hα' hβ').mp ?_
            have h1a : (0 : ℚ) < 1 + α' := by linarith
            rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan (div_pos hα' h1a)
              (div_pos (by positivity) h1a) (m : ℚ) f]
            intro s hcs; rw [monomialWeight_def]
            by_cases hs : s 2 < m
            · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
              obtain ⟨hb_le, ha_le, hsum_s⟩ := hpt_bound s hs hcs
              have hlin : 1 ≤ ((projPoint m s).1 + (projPoint m s).2 - 1) * α' +
                  (projPoint m s).2 * β' := by
                by_cases heq : (projPoint m s).2 = b₀
                · have ha_ge := ha_le heq
                  have hbβ : b₀ * β' = 1 - c * α' := by dsimp only [β']; field_simp [hb_pos.ne']
                  rw [heq]; dsimp only [c] at hbβ; nlinarith
                · have h2 := hgap s hs hcs (lt_of_le_of_ne hb_le (Ne.symm heq))
                  have hprod : (b₀ + 1 / (m.factorial : ℚ)) * β' =
                      (1 - c * α') + (1 - c * α') / (b₀ * (m.factorial : ℚ)) := by
                    dsimp only [β']; field_simp [hb_pos.ne', hfac_pos.ne']
                  have hsmall : c * α' * (b₀ * (m.factorial : ℚ)) ≤ 1 - c * α' := by
                    have hmul : (c * (b₀ * (m.factorial : ℚ)) + c) * α' ≤ 1 := by
                      dsimp only [α']; rw [← div_eq_mul_inv, div_le_one hdenα]
                      have hfac_inv : 1 / (m.factorial : ℚ) * c * (m.factorial : ℚ) = c := by
                        field_simp [hfac_pos.ne']
                      have hexp : (b₀ + 1 / (m.factorial : ℚ)) * c * (m.factorial : ℚ) =
                          c * (b₀ * (m.factorial : ℚ)) + c := by
                        rw [add_mul, add_mul, hfac_inv]; ring
                      linarith
                    linarith
                  have hdiv : c * α' ≤ (1 - c * α') / (b₀ * (m.factorial : ℚ)) :=
                    (le_div_iff₀ (mul_pos hb_pos hfac_pos)).mpr hsmall
                  have h3 : 1 ≤ (b₀ + 1 / (m.factorial : ℚ)) * β' := by linarith
                  nlinarith [mul_nonneg (sub_nonneg.mpr hsum_s) hα'.le]
              have hrew : (s 0 : ℚ) * (α' / (1 + α')) + (s 1 : ℚ) * ((α' + β') / (1 + α')) +
                  (s 2 : ℚ) = (s 2 : ℚ) + ((m : ℚ) - (s 2 : ℚ)) *
                    (((projPoint m s).1 + (projPoint m s).2) * α' + (projPoint m s).2 * β') /
                      (1 + α') := by
                rw [projPoint_fst_eq, projPoint_snd_eq]; field_simp [h1a.ne', hden.ne']; ring
              rw [hrew, mul_div_assoc]
              have hdiv : 1 ≤ (((projPoint m s).1 + (projPoint m s).2) * α' +
                  (projPoint m s).2 * β') / (1 + α') := (one_le_div h1a).mpr (by linarith)
              have := mul_le_mul_of_nonneg_left hdiv hden.le; linarith
            · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
              have h0 : 0 ≤ (s 0 : ℚ) * (α' / (1 + α')) := by positivity
              have h1 : 0 ≤ (s 1 : ℚ) * ((α' + β') / (1 + α')) := by positivity
              linarith
          have h1 := hΔ'_pt.2.2 α' β' hα' hβ' hf'_w
          have hbβ : b₀ * β' = 1 - c * α' := by dsimp only [β']; field_simp [hb_pos.ne']
          dsimp only [c] at hbβ; nlinarith
      rw [bottomA_eq_leftmostB_swap, bottomA_eq_leftmostB_swap, bottomB_eq_leftmostA_swap,
        hA', hA, hB]
      change ((a₀' + 1 : ℚ) : WithTop ℚ) = ((a₀ + b₀ : ℚ) : WithTop ℚ)
      congr 1; linarith
    · have hne' : ¬ (polyhedronPoints hdim' hspan' f' m).Nonempty := fun h ↦ hne (hne_iff.mp h)
      have hne_sw : ¬ (polyhedronPoints hdim (span_swap_uv hspan) f m).Nonempty :=
        fun h ↦ hne ((nonempty_polyhedronPoints_swap_uv hdim hspan f m).mp h)
      have hne'_sw : ¬ (polyhedronPoints hdim' (span_swap_uv hspan') f' m).Nonempty :=
        fun h ↦ hne' ((nonempty_polyhedronPoints_swap_uv hdim' hspan' f' m).mp h)
      rw [bottomA_eq_leftmostB_swap, bottomA_eq_leftmostB_swap, bottomB_eq_leftmostA_swap]
      rw [leftmostB_eq_top_of_empty _ _ _ _ hne_sw, leftmostB_eq_top_of_empty _ _ _ _ hne'_sw,
        (leftmostA_eq_top_iff _ _ _ _).mpr (Set.not_nonempty_iff_eq_empty.mp hne_sw)]
      rfl
  exact hbotA_eq

/-- **Row 3 — Exact Vertex Pushforward under `u`-Chart Origin Point Blowup**:
for `φ u = u'`, `φ v = u' * v'`, `φ z = u' * z'`, `f ∈ 𝔪^m`, `φ f = u'^m * f'`:
1. `leftmostA f' + 1 = deltaInv f`,
2. `leftmostB f' ≤ leftmostB f`,
3. `bottomB f' = bottomB f`,
4. `bottomA f' + 1 = bottomA f + bottomB f`. -/
theorem pointBlowup_u_leftmostVertex [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f') :
    leftmostA hdim' hspan' f' m + 1 = deltaInv hdim hspan f m ∧
    leftmostB hdim' hspan' f' m ≤ leftmostB hdim hspan f m ∧
    bottomB hdim' hspan' f' m = bottomB hdim hspan f m ∧
    bottomA hdim' hspan' f' m + 1 = bottomA hdim hspan f m + bottomB hdim hspan f m := by
  obtain ⟨hA_eq, hne_iff, hB_le⟩ :=
    pointBlowup_u_leftmostA_B hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
  have hbotB_eq :=
    pointBlowup_u_bottomB hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq hne_iff
  have hbotA_eq :=
    pointBlowup_u_bottomA hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq hne_iff hbotB_eq
  exact ⟨hA_eq, hB_le, hbotB_eq, hbotA_eq⟩

/-- **Row 4 — Exact Vertex Pushforward under `v`-Chart Origin Point Blowup**. -/
theorem pointBlowup_v_leftmostVertex [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = v' * u') (hφv : φ v = v') (hφz : φ z = v' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = v' ^ m * f') :
    leftmostA hdim' hspan' f' m = leftmostA hdim hspan f m ∧
    leftmostB hdim' hspan' f' m + 1 = leftmostA hdim hspan f m + leftmostB hdim hspan f m ∧
    bottomB hdim' hspan' f' m + 1 = deltaInv hdim hspan f m ∧
    bottomA hdim' hspan' f' m ≤ bottomA hdim hspan f m := by
  have h := pointBlowup_u_leftmostVertex hdim hdim' (span_swap_uv hspan) (span_swap_uv hspan')
    φ hφv hφu hφz hf hf_eq
  refine ⟨h.2.2.1, ?_, ?_, h.2.1⟩
  · have h2 : leftmostB hdim' hspan' f' m + 1 =
        leftmostB hdim hspan f m + leftmostA hdim hspan f m := h.2.2.2
    rw [h2, add_comm]
  · have h1 : bottomB hdim' hspan' f' m + 1 = deltaInv hdim (span_swap_uv hspan) f m := h.1
    rw [h1, deltaInv_swap_uv]

end RawOriginBlowup


/-! ### 3. Rows 3 & 4 Hironaka-Prepared Survival and Strict Drops -/

section PreparedOriginDrop

/-- Blowup preserves the `z^m` Taylor coefficient: `taylorCoeff f' (0, 0, m)` is the image of
`taylorCoeff f (0, 0, m)` under `ResidueField.map φ`. -/
theorem blowup_taylorCoeff_zpow [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (e m : ℕ)
    (hφu : φ u = u') (hφv : φ v = u' ^ e * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf_eq : φ f = u' ^ m * f')
    (hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2)
    (hf_w : f ∈ weightedIdeal u v z ((1 : ℚ) / (1 + 1))
      (((e : ℕ) * (1 : ℚ) + 1) / (1 + 1)) m)
    (hf' : f' ∈ maximalIdeal S' ^ m) :
    taylorCoeff hdim' hspan' f' (Finsupp.single 2 m) =
      ResidueField.map φ (taylorCoeff hdim hspan f (Finsupp.single 2 m)) := by
  have hf'_w : f' ∈ weightedIdeal u' v' z' 1 1 m := by rwa [weightedIdeal_one_one_eq_pow, hspan']
  have hc := blowup_weightedInitialForm_coeff hdim hdim' hspan hspan' φ e m hφu hφv hφz hf_eq
    hdom zero_lt_one zero_lt_one hf_w hf'_w (Finsupp.single 2 m)
  have hmw1 : monomialWeight (1 : ℚ) 1 (Finsupp.single (2 : Fin 3) m) = (m : ℚ) := by
    rw [monomialWeight_def]; simp
  have hmw2 : monomialWeight ((1 : ℚ) / (1 + 1)) (((e : ℕ) * (1 : ℚ) + 1) / (1 + 1))
      (Finsupp.single (2 : Fin 3) m) = (m : ℚ) := by
    rw [monomialWeight_def]; simp
  have hle_t : e * (Finsupp.single (2 : Fin 3) m) 1 + (Finsupp.single (2 : Fin 3) m) 2 ≤
      (Finsupp.single (2 : Fin 3) m) 0 + m := by simp
  rw [coeff_weightedInitialForm] at hc
  simp only [hmw1, hle_t, ↓reduceIte] at hc
  have hs_eq : Finsupp.single (0 : Fin 3) ((Finsupp.single (2 : Fin 3) m) 0 + m -
      e * (Finsupp.single (2 : Fin 3) m) 1 - (Finsupp.single (2 : Fin 3) m) 2) +
      Finsupp.single 1 ((Finsupp.single (2 : Fin 3) m) 1) +
      Finsupp.single 2 ((Finsupp.single (2 : Fin 3) m) 2) = Finsupp.single 2 m := by
    ext i; fin_cases i <;> simp
  rw [hc, hs_eq, coeff_weightedInitialForm]
  simp only [hmw2, ↓reduceIte]

/-- **Row 3 — Hironaka-Prepared Survival & Strict Drop under `u`-Chart Origin Point Blowup**:
starting from `IsHironakaPrepared (u, v, z) f m` (`1 ≤ m`, `z`-regular of order `m`, `f ∈ 𝔪^m`),
after blowing up the origin in the `u`-chart (`f' ∈ 𝔪'^m`, `ResidueField.map φ` surjective), for
ANY re-prepared parameter `z''` satisfying `Δ(f'; u', v'; z'') ⊆ Δ(f'; u', v'; z')`:
1. The leftmost vertex survives: `leftmostA (u', v', z'') f' m + 1 = deltaInv (u, v, z) f m` and
   `leftmostB (u', v', z'') f' m = leftmostB (u', v', z') f' m ≤ leftmostB (u, v, z) f m`.
2. Whenever `bottomB (u, v, z) f m < 1`, the bottommost vertex survives:
   `bottomB (u', v', z'') f' m = bottomB (u, v, z) f m` and
   `bottomA (u', v', z'') f' m + 1 = bottomA (u, v, z) f m + bottomB (u, v, z) f m`. -/
theorem pointBlowup_u_prepared_drop [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' z'' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (hspan'' : Ideal.span {u', v', z''} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (hsurj : Function.Surjective (ResidueField.map φ))
    {m : ℕ} (hm : 1 ≤ m)
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf' : f' ∈ maximalIdeal S' ^ m)
    (hf_eq : φ f = u' ^ m * f')
    (hprep : IsHironakaPrepared hdim hspan f m)
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0)
    (hsub_Δ : ∀ p, inNewtonPolyhedron u' v' z'' f' m p → inNewtonPolyhedron u' v' z' f' m p) :
    (leftmostA hdim' hspan'' f' m + 1 = deltaInv hdim hspan f m ∧
      leftmostB hdim' hspan'' f' m = leftmostB hdim' hspan' f' m ∧
      leftmostB hdim' hspan'' f' m ≤ leftmostB hdim hspan f m) ∧
    (bottomB hdim hspan f m < 1 →
      bottomB hdim' hspan'' f' m = bottomB hdim hspan f m ∧
      bottomA hdim' hspan'' f' m + 1 = bottomA hdim hspan f m + bottomB hdim hspan f m) := by
  have hraw := pointBlowup_u_leftmostVertex hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + 1 * s 1 + s 2 := by
    intro s hcs; simp only [one_mul]
    have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one (m : ℚ) f).mp
      (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
    rw [monomialWeight_def] at hge
    have : (m : ℚ) ≤ ((s 0 + s 1 + s 2 : ℕ) : ℚ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  have hreg' : taylorCoeff hdim' hspan' f' (Finsupp.single 2 m) ≠ 0 := by
    have hf_w11 : f ∈ weightedIdeal u v z ((1 : ℚ) / (1 + 1))
        (((1 : ℕ) * (1 : ℚ) + 1) / (1 + 1)) m := by
      simpa using (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
        hf_eq zero_lt_one zero_lt_one).mpr (by rwa [weightedIdeal_one_one_eq_pow, hspan'])
    rw [blowup_taylorCoeff_zpow hdim hdim' hspan hspan' φ 1 m hφu (by simpa using hφv) hφz hf_eq
      hdom hf_w11 hf']
    intro h0; exact hreg ((ResidueField.map φ).injective (by rwa [map_zero]))
  have hpull_vert : ∀ a' b' : ℕ, b' ≤ a' + 1 →
      ¬ IsVertexSolvable hdim' hspan' f' m a' b' := by
    rintro a' b' hba ⟨α', β', hα', hβ', hw', hf'_w, c', lam', hc', hlam', hwin'⟩
    have h1a : (0 : ℚ) < 1 + α' := by linarith
    have hα : 0 < α' / (1 + α') := div_pos hα' h1a
    have hβ : 0 < ((1 : ℕ) * α' + β') / (1 + α') := div_pos (by positivity) h1a
    have hf_w : f ∈ weightedIdeal u v z (α' / (1 + α')) (((1 : ℕ) * α' + β') / (1 + α')) m := by
      simpa using (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
        hf_eq hα' hβ').mpr hf'_w
    obtain ⟨c, lam, rfl, rfl, hwin⟩ := blowup_weightedInitialForm_pow_pullback hdim hdim' hspan
      hspan' φ hsurj 1 m hφu (by simpa using hφv) hφz hf_eq hdom hα' hβ' hf_w hf'_w
      (by simpa using hba) hwin'
    have hw : ((a' + 1 - 1 * b' : ℕ) : ℚ) * (α' / (1 + α')) +
        (b' : ℚ) * (((1 : ℕ) * α' + β') / (1 + α')) = 1 := by
      rw [one_mul, Nat.cast_sub hba]; push_cast; field_simp [h1a.ne']; linarith
    have hc : c ≠ 0 := fun h0 ↦ hc' (by rw [h0, map_zero])
    have hlam : lam ≠ 0 := fun h0 ↦ hlam' (by rw [h0, map_zero])
    exact hprep.2 (a' + 1 - 1 * b') b' (by omega)
      ⟨_, _, hα, hβ, hw, hf_w, c, lam, hc, hlam, hwin⟩
  -- Part 1: Leftmost vertex survives!
  have hpart1 : leftmostA hdim' hspan'' f' m + 1 = deltaInv hdim hspan f m ∧
      leftmostB hdim' hspan'' f' m = leftmostB hdim' hspan' f' m ∧
      leftmostB hdim' hspan'' f' m ≤ leftmostB hdim hspan f m := by
    by_cases hne' : (polyhedronPoints hdim' hspan' f' m).Nonempty
    · obtain ⟨a', b', ha', hb', hA', hB', hab', _, _⟩ :=
        exists_leftmostVertex hdim' hspan' f' m hne'
      obtain ⟨α', β', hα', hβ', hwt', hf'_w, hstrict'⟩ :=
        exists_strict_weight_leftmostVertex hdim' hspan' hf' hA' hB'
      have hba' : b' ≤ a' + 1 := by
        have hδ_eq : deltaInv hdim hspan f m = ((a' + 1 : ℚ) : WithTop ℚ) := by
          rw [← hraw.1, hA']; rfl
        obtain ⟨p_d, hp_d, hsum_d⟩ := exists_min_sum_point hdim hspan f m hδ_eq
        have hp_d_Δ := projPoint_mem_inNewtonPolyhedron hdim hspan f m hp_d
        have h1δ : ((1 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
          rw [le_deltaInv_iff_mem_weightedIdeal hdim hspan f m zero_lt_one, inv_one,
            weightedIdeal_one_one_eq_pow, hspan]; exact hf
        have hpd_sum1 : 1 ≤ p_d.1 + p_d.2 := by
          rw [hsum_d]; exact WithTop.coe_le_coe.mp (hδ_eq ▸ h1δ)
        have hΔ' : inNewtonPolyhedron u' v' z' f' m (a', p_d.2) := by
          have := pointBlowup_inNewtonPolyhedron hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
            hp_d_Δ
          rwa [hsum_d, add_sub_cancel_right] at this
        have hb'_le : b' ≤ p_d.2 := WithTop.coe_le_coe.mp
          (hB' ▸ leftmostB_le_of_inNewtonPolyhedron hdim' hspan' f' m hA' hΔ')
        linarith [hp_d_Δ.1]
      have hmem'' : inNewtonPolyhedron u' v' z'' f' m (a', b') := by
        by_contra hnot
        obtain ⟨na, nb, hna, hnb, _, hsolv⟩ :=
          isVertexSolvable_of_not_inNewtonPolyhedron_extreme hdim' hspan' hspan'' hm hreg' hα' hβ'
            ha' hb' hwt' hf'_w hab' hstrict' hsub_Δ hnot
        have hle_nat : nb ≤ na + 1 := by
          have : (nb : ℚ) ≤ ((na + 1 : ℕ) : ℚ) := by push_cast; linarith
          exact Nat.cast_le.mp this
        exact hpull_vert na nb hle_nat hsolv
      have hne'' : (polyhedronPoints hdim' hspan'' f' m).Nonempty := by
        by_contra hemp
        have hf_w2 : f' ∈ weightedIdeal u' v' z'' (2 * (a' + 1))⁻¹ (2 * (b' + 1))⁻¹ m := by
          rw [mem_weightedIdeal_iff_polyhedronPoints hdim' hspan'' (inv_pos.mpr (by linarith))
            (inv_pos.mpr (by linarith)) m f']
          intro q hq; exact absurd ⟨q, hq⟩ hemp
        have h2 := hmem''.2.2 (2 * (a' + 1))⁻¹ (2 * (b' + 1))⁻¹ (inv_pos.mpr (by linarith))
          (inv_pos.mpr (by linarith)) hf_w2
        have ha_half : a' * (2 * (a' + 1))⁻¹ < 1 / 2 := by
          rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hb_half : b' * (2 * (b' + 1))⁻¹ < 1 / 2 := by
          rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hA_le : leftmostA hdim' hspan' f' m ≤ leftmostA hdim' hspan'' f' m := by
        obtain ⟨a'', b'', _, _, hA'', _, hab'', _, _⟩ :=
          exists_leftmostVertex hdim' hspan'' f' m hne''
        rw [hA'']
        exact leftmostA_le_of_inNewtonPolyhedron hdim' hspan'
          (hsub_Δ _ (projPoint_mem_inNewtonPolyhedron hdim' hspan'' f' m hab'')) hne'
      have hA_ge : leftmostA hdim' hspan'' f' m ≤ leftmostA hdim' hspan' f' m := by
        rw [hA']; exact leftmostA_le_of_inNewtonPolyhedron hdim' hspan'' hmem'' hne''
      have hA''_eq : leftmostA hdim' hspan'' f' m = leftmostA hdim' hspan' f' m :=
        le_antisymm hA_ge hA_le
      have hB_le : leftmostB hdim' hspan' f' m ≤ leftmostB hdim' hspan'' f' m := by
        obtain ⟨a'', b'', _, _, hA'', hB'', hab'', _, _⟩ :=
          exists_leftmostVertex hdim' hspan'' f' m hne''
        have ha_eq : a'' = a' := WithTop.coe_injective (hA''.symm.trans (hA''_eq.trans hA'))
        subst ha_eq; rw [hB'']
        exact leftmostB_le_of_inNewtonPolyhedron hdim' hspan' f' m hA'
          (hsub_Δ _ (projPoint_mem_inNewtonPolyhedron hdim' hspan'' f' m hab''))
      have hB_ge : leftmostB hdim' hspan'' f' m ≤ leftmostB hdim' hspan' f' m := by
        rw [hB']
        exact leftmostB_le_of_inNewtonPolyhedron hdim' hspan'' f' m (hA''_eq.trans hA') hmem''
      have hB''_eq : leftmostB hdim' hspan'' f' m = leftmostB hdim' hspan' f' m :=
        le_antisymm hB_ge hB_le
      exact ⟨by rw [hA''_eq, hraw.1], hB''_eq, hB''_eq ▸ hraw.2.1⟩
    · have hne'' : ¬ (polyhedronPoints hdim' hspan'' f' m).Nonempty := by
        rintro ⟨p, hp⟩
        have hΔ' := hsub_Δ p (projPoint_mem_inNewtonPolyhedron hdim' hspan'' f' m hp)
        have hf_w2 : f' ∈ weightedIdeal u' v' z' (2 * (p.1 + 1))⁻¹ (2 * (p.2 + 1))⁻¹ m := by
          rw [mem_weightedIdeal_iff_polyhedronPoints hdim' hspan'
            (inv_pos.mpr (by linarith [hΔ'.1]))
            (inv_pos.mpr (by linarith [hΔ'.2.1])) m f']
          intro q hq; exact absurd ⟨q, hq⟩ hne'
        have h2 := hΔ'.2.2 (2 * (p.1 + 1))⁻¹ (2 * (p.2 + 1))⁻¹
          (inv_pos.mpr (by linarith [hΔ'.1])) (inv_pos.mpr (by linarith [hΔ'.2.1])) hf_w2
        have hp1 : p.1 * (2 * (p.1 + 1))⁻¹ < 1 / 2 := by
          rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith [hΔ'.1]) (by norm_num)]
          linarith [hΔ'.1]
        have hp2 : p.2 * (2 * (p.2 + 1))⁻¹ < 1 / 2 := by
          rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith [hΔ'.2.1]) (by norm_num)]
          linarith [hΔ'.2.1]
        linarith
      have h1 := (leftmostA_eq_top_iff hdim' hspan' f' m).mpr
        (Set.not_nonempty_iff_eq_empty.mp hne')
      have h2 := (leftmostA_eq_top_iff hdim' hspan'' f' m).mpr
        (Set.not_nonempty_iff_eq_empty.mp hne'')
      refine ⟨by rw [h2, ← h1, hraw.1],
        by rw [leftmostB_eq_top_of_empty _ _ _ _ hne'', leftmostB_eq_top_of_empty _ _ _ _ hne'],
        (by rw [leftmostB_eq_top_of_empty _ _ _ _ hne'', ← leftmostB_eq_top_of_empty _ _ _ _ hne']
            exact hraw.2.1)⟩
  -- Part 2: Bottommost vertex survives when `bottomB < 1`!
  refine ⟨hpart1, fun hbot_lt1 ↦ ?_⟩
  have hne_sw : (polyhedronPoints hdim (span_swap_uv hspan) f m).Nonempty := by
    by_contra hemp
    have htop := (leftmostA_eq_top_iff hdim (span_swap_uv hspan) f m).mpr
      (Set.not_nonempty_iff_eq_empty.mp hemp)
    rw [bottomB_eq_leftmostA_swap] at hbot_lt1; rw [htop] at hbot_lt1
    exact not_lt_of_ge le_top hbot_lt1
  have hne'_sw : (polyhedronPoints hdim' (span_swap_uv hspan') f' m).Nonempty := by
    by_contra hemp
    have htop := (leftmostA_eq_top_iff hdim' (span_swap_uv hspan') f' m).mpr
      (Set.not_nonempty_iff_eq_empty.mp hemp)
    have hbot_eq : bottomB hdim' hspan' f' m = bottomB hdim hspan f m := hraw.2.2.1
    rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap] at hbot_eq
    rw [bottomB_eq_leftmostA_swap] at hbot_lt1
    rw [htop] at hbot_eq; rw [← hbot_eq] at hbot_lt1; exact not_lt_of_ge le_top hbot_lt1
  obtain ⟨b₀', a₀', hb₀', ha₀', hB_sw', hA_sw', hba_sw', _, _⟩ :=
    exists_leftmostVertex hdim' (span_swap_uv hspan') f' m hne'_sw
  have hb₀'_lt1 : b₀' < 1 := by
    have hbot_eq : bottomB hdim' hspan' f' m = bottomB hdim hspan f m := hraw.2.2.1
    rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap] at hbot_eq
    rw [bottomB_eq_leftmostA_swap] at hbot_lt1
    rw [← hbot_eq, hB_sw'] at hbot_lt1; exact WithTop.coe_lt_coe.mp hbot_lt1
  obtain ⟨β', α', hβ', hα', hwt_sw', hf'_w_sw, hstrict_sw'⟩ :=
    exists_strict_weight_leftmostVertex hdim' (span_swap_uv hspan') hf' hB_sw' hA_sw'
  have hreg'_sw : taylorCoeff hdim' (span_swap_uv hspan') f' (Finsupp.single 2 m) ≠ 0 := by
    have h1 := weightedInitialForm_swap_uv hdim' hspan' zero_lt_one zero_lt_one (m : ℚ)
      (by rwa [weightedIdeal_one_one_eq_pow, hspan'])
      (by rwa [weightedIdeal_one_one_eq_pow, span_swap_uv hspan'])
    intro h0; apply hreg'
    have hpt_z : (weightedInitialForm hdim' (span_swap_uv hspan') zero_lt_one zero_lt_one (m : ℚ)
        (by rwa [weightedIdeal_one_one_eq_pow, span_swap_uv hspan'])).coeff (Finsupp.single 2 m) =
        (weightedInitialForm hdim' hspan' zero_lt_one zero_lt_one (m : ℚ)
          (by rwa [weightedIdeal_one_one_eq_pow, hspan'])).coeff (Finsupp.single 2 m) := by
      rw [h1]
      have hmap : ∀ (e : Fin 3 ≃ Fin 3), e 2 = 2 →
          (rename e (weightedInitialForm hdim' hspan' zero_lt_one zero_lt_one (m : ℚ)
            (by rwa [weightedIdeal_one_one_eq_pow, hspan']))).coeff (Finsupp.single 2 m) =
            (weightedInitialForm hdim' hspan' zero_lt_one zero_lt_one (m : ℚ)
              (by rwa [weightedIdeal_one_one_eq_pow, hspan'])).coeff (Finsupp.single 2 m) := by
        intro e he
        have hdom_e : Finsupp.mapDomain e (Finsupp.single 2 m) = Finsupp.single 2 m := by
          rw [Finsupp.mapDomain_single, he]
        conv_lhs => rw [← hdom_e]
        exact coeff_rename_mapDomain e e.injective _ _
      exact hmap _ rfl
    have hmw1 : monomialWeight (1 : ℚ) 1 (Finsupp.single (2 : Fin 3) m) = (m : ℚ) := by
      rw [monomialWeight_def]; simp
    rw [coeff_weightedInitialForm, coeff_weightedInitialForm] at hpt_z
    simp only [hmw1, ↓reduceIte, h0] at hpt_z
    exact hpt_z.symm
  have hmem''_sw : inNewtonPolyhedron v' u' z'' f' m (b₀', a₀') := by
    by_contra hnot
    have hsub_sw : ∀ p, inNewtonPolyhedron v' u' z'' f' m p → inNewtonPolyhedron v' u' z' f' m p :=
      fun p hp ↦ (inNewtonPolyhedron_swap_uv u' v' z' f' m p.2 p.1).mpr
        (hsub_Δ (p.2, p.1) ((inNewtonPolyhedron_swap_uv u' v' z'' f' m p.2 p.1).mp hp))
    obtain ⟨nb, na, hnb, hna, _, hsolv_sw⟩ :=
      isVertexSolvable_of_not_inNewtonPolyhedron_extreme hdim' (span_swap_uv hspan')
        (span_swap_uv hspan'') hm hreg'_sw hβ' hα' hb₀' ha₀' hwt_sw' hf'_w_sw hba_sw'
        hstrict_sw' hsub_sw hnot
    have hnb0 : nb = 0 := by
      have : (nb : ℚ) < 1 := hnb.symm ▸ hb₀'_lt1
      have : nb < 1 := Nat.cast_lt.mp this; omega
    have hsolv := (isVertexSolvable_swap_uv hdim' hspan' f' m na nb).mp hsolv_sw
    exact hpull_vert na nb (by omega) hsolv
  have hne''_sw : (polyhedronPoints hdim' (span_swap_uv hspan'') f' m).Nonempty := by
    by_contra hemp
    have hf_w2 : f' ∈ weightedIdeal v' u' z'' (2 * (b₀' + 1))⁻¹ (2 * (a₀' + 1))⁻¹ m := by
      rw [mem_weightedIdeal_iff_polyhedronPoints hdim' (span_swap_uv hspan'')
        (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)) m f']
      intro q hq; exact absurd ⟨q, hq⟩ hemp
    have h2 := hmem''_sw.2.2 (2 * (b₀' + 1))⁻¹ (2 * (a₀' + 1))⁻¹ (inv_pos.mpr (by linarith))
      (inv_pos.mpr (by linarith)) hf_w2
    have hb_half : b₀' * (2 * (b₀' + 1))⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have ha_half : a₀' * (2 * (a₀' + 1))⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hbotB_eq : bottomB hdim' hspan'' f' m = bottomB hdim' hspan' f' m := by
    rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap]; apply le_antisymm
    · rw [hB_sw']; exact leftmostA_le_of_inNewtonPolyhedron hdim' (span_swap_uv hspan'')
        hmem''_sw hne''_sw
    · obtain ⟨b'', a'', _, _, hB'', _, hba'', _, _⟩ :=
        exists_leftmostVertex hdim' (span_swap_uv hspan'') f' m hne''_sw
      rw [hB'']
      exact leftmostA_le_of_inNewtonPolyhedron hdim' (span_swap_uv hspan')
        ((inNewtonPolyhedron_swap_uv u' v' z' f' m a'' b'').mpr
          (hsub_Δ (a'', b'') ((inNewtonPolyhedron_swap_uv u' v' z'' f' m a'' b'').mp
            (projPoint_mem_inNewtonPolyhedron hdim' (span_swap_uv hspan'') f' m hba'')))) hne'_sw
  have hbotA_eq : bottomA hdim' hspan'' f' m = bottomA hdim' hspan' f' m := by
    rw [bottomA_eq_leftmostB_swap, bottomA_eq_leftmostB_swap]; apply le_antisymm
    · rw [hA_sw']
      exact leftmostB_le_of_inNewtonPolyhedron hdim' (span_swap_uv hspan'') f' m
        (by rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap] at hbotB_eq
            rw [hbotB_eq, hB_sw']) hmem''_sw
    · obtain ⟨b'', a'', _, _, hB'', hA'', hba'', _, _⟩ :=
        exists_leftmostVertex hdim' (span_swap_uv hspan'') f' m hne''_sw
      have hb_eq : b'' = b₀' := WithTop.coe_injective (by
        rw [bottomB_eq_leftmostA_swap, bottomB_eq_leftmostA_swap] at hbotB_eq
        rw [← hB'', hbotB_eq, hB_sw'])
      subst hb_eq; rw [hA'']
      exact leftmostB_le_of_inNewtonPolyhedron hdim' (span_swap_uv hspan') f' m hB_sw'
        ((inNewtonPolyhedron_swap_uv u' v' z' f' m a'' b'').mpr
          (hsub_Δ (a'', b'') ((inNewtonPolyhedron_swap_uv u' v' z'' f' m a'' b'').mp
            (projPoint_mem_inNewtonPolyhedron hdim' (span_swap_uv hspan'') f' m hba''))))
  exact ⟨hbotB_eq.trans hraw.2.2.1, by rw [hbotA_eq, hraw.2.2.2]⟩

/-- **Row 4 — Hironaka-Prepared Survival & Strict Drop under `v`-Chart Origin Point Blowup**:
starting from `IsHironakaPrepared (u, v, z) f m` (`1 ≤ m`, `z`-regular of order `m`, `f ∈ 𝔪^m`),
after blowing up the origin in the `v`-chart (`f' ∈ 𝔪'^m`, `ResidueField.map φ` surjective), for
ANY re-prepared parameter `z''` satisfying `Δ(f'; u', v'; z'') ⊆ Δ(f'; u', v'; z')`:
1. `bottomB (u', v', z'') f' m + 1 = deltaInv (u, v, z) f m` and
   `bottomA (u', v', z'') f' m ≤ bottomA (u, v, z) f m`.
2. Whenever `leftmostA (u, v, z) f m < 1`:
   `leftmostA (u', v', z'') f' m = leftmostA (u, v, z) f m` and
   `leftmostB (u', v', z'') f' m + 1 = leftmostA (u, v, z) f m + leftmostB (u, v, z) f m`. -/
theorem pointBlowup_v_prepared_drop [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' z'' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (hspan'' : Ideal.span {u', v', z''} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (hsurj : Function.Surjective (ResidueField.map φ))
    {m : ℕ} (hm : 1 ≤ m)
    (hφu : φ u = v' * u') (hφv : φ v = v') (hφz : φ z = v' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf' : f' ∈ maximalIdeal S' ^ m)
    (hf_eq : φ f = v' ^ m * f')
    (hprep : IsHironakaPrepared hdim hspan f m)
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0)
    (hsub_Δ : ∀ p, inNewtonPolyhedron u' v' z'' f' m p → inNewtonPolyhedron u' v' z' f' m p) :
    (bottomB hdim' hspan'' f' m + 1 = deltaInv hdim hspan f m ∧
      bottomA hdim' hspan'' f' m ≤ bottomA hdim hspan f m) ∧
    (leftmostA hdim hspan f m < 1 →
      leftmostA hdim' hspan'' f' m = leftmostA hdim hspan f m ∧
      leftmostB hdim' hspan'' f' m + 1 = leftmostA hdim hspan f m + leftmostB hdim hspan f m) := by
  have hreg_sw : taylorCoeff hdim (span_swap_uv hspan) f (Finsupp.single 2 m) ≠ 0 := by
    have h1 := weightedInitialForm_swap_uv hdim hspan zero_lt_one zero_lt_one (m : ℚ)
      (by rwa [weightedIdeal_one_one_eq_pow, hspan])
      (by rwa [weightedIdeal_one_one_eq_pow, span_swap_uv hspan])
    intro h0; apply hreg
    have hpt_z : (weightedInitialForm hdim (span_swap_uv hspan) zero_lt_one zero_lt_one (m : ℚ)
        (by rwa [weightedIdeal_one_one_eq_pow, span_swap_uv hspan])).coeff (Finsupp.single 2 m) =
        (weightedInitialForm hdim hspan zero_lt_one zero_lt_one (m : ℚ)
          (by rwa [weightedIdeal_one_one_eq_pow, hspan])).coeff (Finsupp.single 2 m) := by
      rw [h1]
      have hmap : ∀ (e : Fin 3 ≃ Fin 3), e 2 = 2 →
          (rename e (weightedInitialForm hdim hspan zero_lt_one zero_lt_one (m : ℚ)
            (by rwa [weightedIdeal_one_one_eq_pow, hspan]))).coeff (Finsupp.single 2 m) =
            (weightedInitialForm hdim hspan zero_lt_one zero_lt_one (m : ℚ)
              (by rwa [weightedIdeal_one_one_eq_pow, hspan])).coeff (Finsupp.single 2 m) := by
        intro e he
        have hdom_e : Finsupp.mapDomain e (Finsupp.single 2 m) = Finsupp.single 2 m := by
          rw [Finsupp.mapDomain_single, he]
        conv_lhs => rw [← hdom_e]
        exact coeff_rename_mapDomain e e.injective _ _
      exact hmap _ rfl
    have hmw1 : monomialWeight (1 : ℚ) 1 (Finsupp.single (2 : Fin 3) m) = (m : ℚ) := by
      rw [monomialWeight_def]; simp
    rw [coeff_weightedInitialForm, coeff_weightedInitialForm] at hpt_z
    simp only [hmw1, ↓reduceIte, h0] at hpt_z
    exact hpt_z.symm
  have hsub_sw : ∀ p, inNewtonPolyhedron v' u' z'' f' m p → inNewtonPolyhedron v' u' z' f' m p :=
    fun p hp ↦ (inNewtonPolyhedron_swap_uv u' v' z' f' m p.2 p.1).mpr
      (hsub_Δ (p.2, p.1) ((inNewtonPolyhedron_swap_uv u' v' z'' f' m p.2 p.1).mp hp))
  have h := pointBlowup_u_prepared_drop hdim hdim' (span_swap_uv hspan) (span_swap_uv hspan')
    (span_swap_uv hspan'') φ hsurj hm hφv hφu hφz hf hf' hf_eq
    ((isHironakaPrepared_swap_uv hdim hspan f m).mpr hprep) hreg_sw hsub_sw
  refine ⟨⟨?_, h.1.2.2⟩, fun hlt ↦ ?_⟩
  · have h1 : bottomB hdim' hspan'' f' m + 1 = deltaInv hdim (span_swap_uv hspan) f m := h.1.1
    rw [h1, deltaInv_swap_uv]
  · have h2 := h.2 hlt
    have h2b : leftmostB hdim' hspan'' f' m + 1 =
        leftmostB hdim hspan f m + leftmostA hdim hspan f m := h2.2
    exact ⟨h2.1, by rw [h2b, add_comm]⟩

end PreparedOriginDrop

end AlgebraicGeometry
