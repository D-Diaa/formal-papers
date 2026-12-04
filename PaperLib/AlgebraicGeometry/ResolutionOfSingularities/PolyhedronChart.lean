/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronBlowup

/-!
# Canonical Blowup Chart Transformation Laws (Rows 1–4)

This module proves the canonical weighted-ideal and weighted-initial-form pushforward laws for
permissible curve blowups (`e = 0`) and origin point blowups (`e = 1`) of 3-dimensional regular
local rings, together with `(u, v)`-swap symmetry and the exact transformation laws for Rows 1–4:

1. **Canonical weighted characterizations of `(leftmostA, leftmostB)`**:
   `le_leftmostA_iff_mem_weightedIdeal`, `leftmostB_le_of_inNewtonPolyhedron`.
2. **Exact weighted initial form pushforward** (`blowup_weightedInitialForm_coeff`,
   `blowup_weightedInitialForm_eval₂`) and its algebraic pullbacks
   (`blowup_weightedInitialForm_pow_pullback`, `curveBlowup_isDiagonalSolvable_pullback`).
3. **`(u, v)`-swap symmetry** (`weightedIdeal_swap_uv`, `inNewtonPolyhedron_swap_uv`,
   `weightedInitialForm_swap_uv`, `deltaInv_swap_uv`, `isHironakaPrepared_swap_uv`) and the
   bottommost vertex `(bottomB, bottomA)`.
4. **Row 1 (`V(u, z)` curve blowup) & Row 2 (`V(v, z)` curve blowup)**:
   exact shifts of `(leftmostA, leftmostB, bottomB, bottomA, deltaInv)` and direct preservation
   of `IsHironakaPrepared` without re-preparation.
5. **Row 3 (`u`-chart origin point blowup) & Row 4 (`v`-chart origin point blowup)**:
   exact vertex pushforwards (`pointBlowup_u_leftmostVertex`, `pointBlowup_v_leftmostVertex`).
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial
open TauCeti

namespace AlgebraicGeometry

variable {S S' : Type u} [CommRing S] [CommRing S']

/-! ### 1. Canonical Weighted Characterizations of `leftmostA` and `leftmostB` -/

section CanonicalLeftmost

/-- For `a > 0`, `a ≤ leftmostA` iff `f ∈ weightedIdeal u v z a⁻¹ β m` for every `β > 0`. -/
theorem le_leftmostA_iff_mem_weightedIdeal [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) {a : ℚ} (ha : 0 < a) :
    (a : WithTop ℚ) ≤ leftmostA hdim hspan f m ↔
      ∀ β : ℚ, 0 < β → f ∈ weightedIdeal u v z a⁻¹ β m := by
  have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
  constructor
  · intro hle β hβ
    rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan ha_inv hβ (m : ℚ) f]
    intro s hcs; rw [monomialWeight_def]
    by_cases hs : s 2 < m
    · have hpA := hle.trans (leftmostA_le_projPoint hdim hspan f m ⟨s, hs, hcs, rfl⟩)
      have ha_le : a ≤ (s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) := by
        simpa [projPoint_fst_eq] using WithTop.coe_le_coe.mp hpA
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hmul : a * ((m : ℚ) - (s 2 : ℚ)) ≤ (s 0 : ℚ) := (le_div_iff₀ hden).mp ha_le
      have h1 : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) * a⁻¹ := by
        have := mul_le_mul_of_nonneg_right hmul ha_inv.le
        rwa [mul_comm a, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one] at this
      have h2 : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
      linarith
    · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
      have h0 : 0 ≤ (s 0 : ℚ) * a⁻¹ := mul_nonneg (Nat.cast_nonneg _) ha_inv.le
      have h1 : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
      linarith
  · intro hall
    by_cases hemp : polyhedronPoints hdim hspan f m = ∅
    · rw [(leftmostA_eq_top_iff hdim hspan f m).mpr hemp]; exact le_top
    · obtain ⟨a₀, b₀, _, _, hA, _, ⟨s, hs, hcs, hp⟩, _, _⟩ :=
        exists_leftmostVertex hdim hspan f m (Set.nonempty_iff_ne_empty.mpr hemp)
      rw [hA, WithTop.coe_le_coe]
      have ha₀_eq : a₀ = (s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) := by
        have := congrArg Prod.fst hp; simpa [projPoint_fst_eq] using this
      rw [ha₀_eq]
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hle_inv : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) * a⁻¹ := by
        by_contra hlt; push Not at hlt
        by_cases hs1 : s 1 = 0
        · have hmem := (mem_weightedIdeal_iff_taylorCoeff hdim hspan ha_inv zero_lt_one
            (m : ℚ) f).mp (hall 1 zero_lt_one) s hcs
          rw [monomialWeight_def, hs1, Nat.cast_zero, zero_mul, add_zero] at hmem
          linarith
        · have hs1_pos : (0 : ℚ) < (s 1 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs1)
          let β : ℚ := ((m : ℚ) - (s 2 : ℚ) - (s 0 : ℚ) * a⁻¹) / (2 * (s 1 : ℚ))
          have hβ : 0 < β := div_pos (sub_pos.mpr hlt) (by linarith)
          have hmem := (mem_weightedIdeal_iff_taylorCoeff hdim hspan ha_inv hβ (m : ℚ) f).mp
            (hall β hβ) s hcs
          rw [monomialWeight_def] at hmem
          have hmul : (s 1 : ℚ) * β = ((m : ℚ) - (s 2 : ℚ) - (s 0 : ℚ) * a⁻¹) / 2 := by
            dsimp only [β]; field_simp
          linarith
      rw [le_div_iff₀ hden]
      have := mul_le_mul_of_nonneg_left hle_inv ha.le
      rwa [mul_comm (s 0 : ℚ), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this

theorem projPoint_fst_eq_nat_div {m : ℕ} {s : Fin 3 →₀ ℕ} (hs : s 2 < m) :
    (projPoint m s).1 = ((s 0 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) := by
  have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
  have hfac : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdvd : (m - s 2) ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [projPoint_fst_eq, div_eq_div_iff hden.ne' hfac.ne', Nat.cast_mul]
  have hmul : ((m.factorial / (m - s 2) : ℕ) : ℚ) * ((m : ℚ) - (s 2 : ℚ)) = (m.factorial : ℚ) := by
    rw [← Nat.cast_sub hs.le, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  linear_combination -(s 0 : ℚ) * hmul

theorem projPoint_snd_eq_nat_div {m : ℕ} {s : Fin 3 →₀ ℕ} (hs : s 2 < m) :
    (projPoint m s).2 = ((s 1 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) := by
  have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
  have hfac : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdvd : (m - s 2) ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [projPoint_snd_eq, div_eq_div_iff hden.ne' hfac.ne', Nat.cast_mul]
  have hmul : ((m.factorial / (m - s 2) : ℕ) : ℚ) * ((m : ℚ) - (s 2 : ℚ)) = (m.factorial : ℚ) := by
    rw [← Nat.cast_sub hs.le, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  linear_combination -(s 1 : ℚ) * hmul

theorem projPoint_mem_inNewtonPolyhedron [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) {p : ℚ × ℚ} (hp : p ∈ polyhedronPoints hdim hspan f m) :
    inNewtonPolyhedron u v z f m p := by
  obtain ⟨s, hs, hcs, rfl⟩ := hp
  have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
  refine ⟨by rw [projPoint_fst_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le,
    by rw [projPoint_snd_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le,
    fun α β hα hβ hf ↦
      (mem_weightedIdeal_iff_polyhedronPoints hdim hspan hα hβ m f).mp hf _ ⟨s, hs, hcs, rfl⟩⟩

/-- Supporting-hyperplane bound for `leftmostB`: if `leftmostA = a` and `(a, b) ∈ Δ(f; u, v; z)`,
then `leftmostB ≤ b`. -/
theorem leftmostB_le_of_inNewtonPolyhedron [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) {a b : ℚ} (hA : leftmostA hdim hspan f m = (a : WithTop ℚ))
    (hp : inNewtonPolyhedron u v z f m (a, b)) :
    leftmostB hdim hspan f m ≤ (b : WithTop ℚ) := by
  have hne : (polyhedronPoints hdim hspan f m).Nonempty := by
    by_contra hemp
    have htop := (leftmostA_eq_top_iff hdim hspan f m).mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
    rw [htop] at hA; exact WithTop.top_ne_coe hA
  obtain ⟨a₀, b₀, ha₀, hb₀, hA₀, hB₀, _, ⟨ka, hka⟩, _⟩ :=
    exists_leftmostVertex hdim hspan f m hne
  have ha_eq : a₀ = a := WithTop.coe_injective (hA₀.symm.trans hA)
  subst ha_eq
  rw [hB₀, WithTop.coe_le_coe]
  by_contra hlt; push Not at hlt
  have hb₀_pos : 0 < b₀ := lt_of_le_of_lt hp.2.1 hlt
  have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hgap : ∀ s : Fin 3 →₀ ℕ, s 2 < m → taylorCoeff hdim hspan f s ≠ 0 →
      a₀ < (projPoint m s).1 → a₀ + 1 / (m.factorial : ℚ) ≤ (projPoint m s).1 := by
    intro s hs hcs hgt
    rw [projPoint_fst_eq_nat_div hs, hka] at hgt ⊢
    have hlt_nat : ka < s 0 * (m.factorial / (m - s 2)) :=
      Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hfac_pos).mp hgt)
    have hle_q : ((ka : ℚ) + 1) / (m.factorial : ℚ) ≤
        ((s 0 * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show ka + 1 ≤ _ from hlt_nat)) hfac_pos.le
    rw [add_div] at hle_q; exact hle_q
  by_cases ha0 : a₀ = 0
  · let α : ℚ := (m.factorial : ℚ)
    let β : ℚ := b₀⁻¹
    have hα : 0 < α := hfac_pos
    have hβ : 0 < β := inv_pos.mpr hb₀_pos
    have hf_w : f ∈ weightedIdeal u v z α β m := by
      rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f]
      intro s hcs; rw [monomialWeight_def]
      by_cases hs : s 2 < m
      · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        have hpa : a₀ ≤ (projPoint m s).1 :=
          WithTop.coe_le_coe.mp (hA₀ ▸ leftmostA_le_projPoint hdim hspan f m ⟨s, hs, hcs, rfl⟩)
        by_cases heq : (projPoint m s).1 = a₀
        · have hpb : b₀ ≤ (projPoint m s).2 :=
            WithTop.coe_le_coe.mp (hB₀ ▸ leftmostB_le_projPoint hdim hspan f m
              ⟨s, hs, hcs, rfl⟩ (by rw [heq, hA₀]))
          rw [projPoint_snd_eq] at hpb
          have hmul : b₀ * ((m : ℚ) - (s 2 : ℚ)) ≤ (s 1 : ℚ) := (le_div_iff₀ hden).mp hpb
          have h1 : (m : ℚ) - (s 2 : ℚ) ≤ (s 1 : ℚ) * β := by
            have := mul_le_mul_of_nonneg_right hmul hβ.le
            dsimp only [β] at this ⊢
            rwa [mul_comm b₀, mul_assoc, mul_inv_cancel₀ hb₀_pos.ne', mul_one] at this
          have h0 : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα.le
          linarith
        · have hgt : a₀ < (projPoint m s).1 := lt_of_le_of_ne hpa (Ne.symm heq)
          have h1 := hgap s hs hcs hgt
          rw [ha0, zero_add, projPoint_fst_eq] at h1
          have hmul : (1 / (m.factorial : ℚ)) * ((m : ℚ) - (s 2 : ℚ)) ≤ (s 0 : ℚ) :=
            (le_div_iff₀ hden).mp h1
          have h2 : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) * α := by
            have := mul_le_mul_of_nonneg_right hmul hα.le
            dsimp only [α] at this ⊢; field_simp [hfac_pos.ne'] at this; linarith
          have h3 : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
          linarith
      · have hm_le : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
        have h0 : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα.le
        have h1 : 0 ≤ (s 1 : ℚ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
        linarith
    have h1 := hp.2.2 α β hα hβ hf_w
    rw [ha0, zero_mul, zero_add] at h1
    have hlt1 : b * β < 1 := by
      dsimp only [β]; rw [← div_eq_mul_inv, div_lt_one hb₀_pos]; exact hlt
    linarith
  · have ha_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm ha0)
    let β : ℚ := (1 + a₀ * (m.factorial : ℚ) * b₀ + 2 * b₀)⁻¹
    have hdenβ : 0 < 1 + a₀ * (m.factorial : ℚ) * b₀ + 2 * b₀ := by positivity
    have hβ : 0 < β := inv_pos.mpr hdenβ
    have hb₀β_lt : b₀ * β < 1 := by
      dsimp only [β]; rw [← div_eq_mul_inv, div_lt_one hdenβ]
      have : 0 ≤ a₀ * (m.factorial : ℚ) * b₀ := by positivity
      linarith
    let α : ℚ := (1 - b₀ * β) / a₀
    have hα : 0 < α := div_pos (sub_pos.mpr hb₀β_lt) ha_pos
    have hf_w : f ∈ weightedIdeal u v z α β m := by
      rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f]
      intro s hcs; rw [monomialWeight_def]
      by_cases hs : s 2 < m
      · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        have hpa : a₀ ≤ (projPoint m s).1 :=
          WithTop.coe_le_coe.mp (hA₀ ▸ leftmostA_le_projPoint hdim hspan f m ⟨s, hs, hcs, rfl⟩)
        have hlin : 1 ≤ (projPoint m s).1 * α + (projPoint m s).2 * β := by
          by_cases heq : (projPoint m s).1 = a₀
          · have hpb : b₀ ≤ (projPoint m s).2 :=
              WithTop.coe_le_coe.mp (hB₀ ▸ leftmostB_le_projPoint hdim hspan f m
                ⟨s, hs, hcs, rfl⟩ (by rw [heq, hA₀]))
            rw [heq]; have haα : a₀ * α = 1 - b₀ * β := by dsimp only [α]; field_simp [ha_pos.ne']
            nlinarith
          · have hgt : a₀ < (projPoint m s).1 := lt_of_le_of_ne hpa (Ne.symm heq)
            have h1 := hgap s hs hcs hgt
            have hpb0 : 0 ≤ (projPoint m s).2 := by
              rw [projPoint_snd_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
            have h2 : 1 ≤ (a₀ + 1 / (m.factorial : ℚ)) * α := by
              have hprod : (a₀ + 1 / (m.factorial : ℚ)) * α =
                  (1 - b₀ * β) + (1 - b₀ * β) / (a₀ * (m.factorial : ℚ)) := by
                dsimp only [α]; field_simp [ha_pos.ne', hfac_pos.ne']
              rw [hprod]
              have hsmall : b₀ * β * (a₀ * (m.factorial : ℚ)) ≤ 1 - b₀ * β := by
                have hmul : (b₀ * (a₀ * (m.factorial : ℚ)) + b₀) * β ≤ 1 := by
                  dsimp only [β]; rw [← div_eq_mul_inv, div_le_one hdenβ]; nlinarith
                linarith
              have hdiv : b₀ * β ≤ (1 - b₀ * β) / (a₀ * (m.factorial : ℚ)) :=
                (le_div_iff₀ (mul_pos ha_pos hfac_pos)).mpr hsmall
              linarith
            nlinarith [mul_nonneg hpb0 hβ.le]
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
    have h1 := hp.2.2 α β hα hβ hf_w
    have haα : a₀ * α = 1 - b₀ * β := by dsimp only [α]; field_simp [ha_pos.ne']
    nlinarith

end CanonicalLeftmost

/-! ### 2. Exact Weighted Initial Form Pushforward and Algebraic Pullbacks -/

section BlowupInitialForm

private lemma ordMax_param_zero' [IsRegularLocalRing S'] (hdim' : ringKrullDim S' = 3)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S') :
    u' ≠ 0 ∧ ordMax u' = 1 := by
  have hu1 : u' ∈ maximalIdeal S' ^ 1 := by
    rw [pow_one, ← hspan']; exact Ideal.subset_span (by simp)
  have hX0 : initialForm hdim' hspan' 1 hu1 = X 0 := by
    have := initialForm_eq_of_sub_eval_mem hdim' hspan' hu1 (P := X 0)
      (isHomogeneous_X S' 0) (by simp)
    simpa using this
  have hnot2 : u' ∉ maximalIdeal S' ^ 2 := fun hu2 ↦ by
    have h0 := (initialForm_eq_zero_iff hdim' hspan' 1 hu1).mpr hu2
    rw [hX0] at h0; exact X_ne_zero 0 h0
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hnot2 (h0 ▸ zero_mem _)
  exact ⟨hu'_ne, (ordMax_eq_iff hu'_ne 1).mpr ⟨hu1, hnot2⟩⟩

/-- **Exact Weighted Initial Form Coefficient Pushforward under Blowup (`e = 0` or `e = 1`)**:
for `φ u = u'`, `φ v = u'^e * v'`, `φ z = u' * z'`, `φ f = u'^m * f'`, and
`hdom : ∀ s, taylorCoeff f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2`, the coefficients of
`weightedInitialForm f'` at `(α', β')` are the exact `ResidueField.map φ` images of the shifted
coefficients of `weightedInitialForm f` at `(α' / (1 + α'), (e * α' + β') / (1 + α'))`. -/
theorem blowup_weightedInitialForm_coeff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (e m : ℕ)
    (hφu : φ u = u') (hφv : φ v = u' ^ e * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf_eq : φ f = u' ^ m * f')
    (hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2)
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β')
    (hf : f ∈ weightedIdeal u v z (α' / (1 + α')) (((e : ℚ) * α' + β') / (1 + α')) m)
    (hf' : f' ∈ weightedIdeal u' v' z' α' β' m) (t : Fin 3 →₀ ℕ) :
    (weightedInitialForm hdim' hspan' hα' hβ' m hf').coeff t =
      if e * t 1 + t 2 ≤ t 0 + m then
        ResidueField.map φ
          ((weightedInitialForm hdim hspan (div_pos hα' (by linarith))
            (div_pos (by positivity) (by linarith)) m hf).coeff
            (Finsupp.single 0 (t 0 + m - e * t 1 - t 2) +
              Finsupp.single 1 (t 1) + Finsupp.single 2 (t 2)))
      else 0 := by
  classical
  have h1a : (0 : ℚ) < 1 + α' := by linarith
  set α : ℚ := α' / (1 + α')
  set β : ℚ := ((e : ℚ) * α' + β') / (1 + α')
  have hα : 0 < α := div_pos hα' h1a
  have hβ : 0 < β := div_pos (by positivity) h1a
  have hshift_wt (s : Fin 3 →₀ ℕ) (hs : m ≤ s 0 + e * s 1 + s 2) :
      ((s 0 + e * s 1 + s 2 - m : ℕ) : ℚ) * α' + (s 1 : ℚ) * β' + (s 2 : ℚ) =
        (1 + α') * monomialWeight α β s - (m : ℚ) * α' := by
    rw [Nat.cast_sub hs, monomialWeight_def]
    dsimp only [α, β]; push_cast; field_simp [h1a.ne']; ring
  obtain ⟨N₀, hN₀⟩ := span_pow_le_weightedIdealGT u' v' z' hα' hβ' (m : ℚ)
  rw [hspan'] at hN₀
  let N : ℕ := N₀ + m + (t 0 + t 1 + t 2 + 1)
  let P : MvPolynomial (Fin 3) S := taylorPoly hdim hspan f N
  have hP_ge : ∀ s ∈ P.support, (m : ℚ) ≤ monomialWeight α β s := fun s hs ↦ by
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp hs; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    exact (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f).mp hf s hcs
  let sh : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun s ↦
    Finsupp.single 0 (s 0 + e * s 1 + s 2 - m) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2)
  have hsh0 (s) : sh s 0 = s 0 + e * s 1 + s 2 - m := by simp [sh]
  have hsh1 (s) : sh s 1 = s 1 := by simp [sh]
  have hsh2 (s) : sh s 2 = s 2 := by simp [sh]
  let F' : MvPolynomial (Fin 3) S' :=
    ∑ s ∈ P.support.filter (fun s ↦ monomialWeight α β s = (m : ℚ)),
      monomial (sh s) (φ (P.coeff s))
  let R' : S' :=
    ∑ s ∈ P.support.filter (fun s ↦ monomialWeight α β s ≠ (m : ℚ)),
      φ (P.coeff s) * (u' ^ (s 0 + e * s 1 + s 2 - m) * v' ^ (s 1) * z' ^ (s 2))
  have hterm_φ (s : Fin 3 →₀ ℕ) (hs : m ≤ s 0 + e * s 1 + s 2) :
      φ (u ^ s 0 * v ^ s 1 * z ^ s 2) =
        u' ^ m * (u' ^ (s 0 + e * s 1 + s 2 - m) * v' ^ s 1 * z' ^ s 2) := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, hφu, hφv, hφz, mul_pow, mul_pow, ← pow_mul]
    have h1 : u' ^ s 0 * (u' ^ (e * s 1) * v' ^ s 1) * (u' ^ s 2 * z' ^ s 2) =
        u' ^ (s 0 + e * s 1 + s 2) * v' ^ s 1 * z' ^ s 2 := by
      rw [pow_add, pow_add]; ring
    have h2 : u' ^ (s 0 + e * s 1 + s 2) = u' ^ m * u' ^ (s 0 + e * s 1 + s 2 - m) := by
      rw [← pow_add, Nat.add_sub_of_le hs]
    rw [h1, h2]; ring
  have hφP : φ (eval (paramTuple u v z) P) = u' ^ m * (eval (paramTuple u' v' z') F' + R') := by
    rw [P.as_sum, map_sum, map_sum,
      ← Finset.sum_filter_add_sum_filter_not P.support (fun s ↦ monomialWeight α β s = (m : ℚ)),
      mul_add, Finset.mul_sum]
    congr 1
    · dsimp only [F']; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
        rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [paramTuple_zero, paramTuple_one, paramTuple_two, hsh0, hsh1, hsh2]
      rw [map_mul, hterm_φ s (hdom s hcs)]; ring
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
        rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
      rw [map_mul, hterm_φ s (hdom s hcs)]; ring
  let rem' : S' := f' - (eval (paramTuple u' v' z') F' + R')
  have hrem_mul : u' ^ m * rem' = φ (taylorRemainder hdim hspan f N).1 := by
    have hdec := sub_eval_taylorPoly_eq_remainder hdim hspan f N
    have h1 := congrArg φ hdec
    rw [map_sub, hf_eq, hφP] at h1
    dsimp only [rem']; linear_combination h1
  have hrem_pow : u' ^ m * rem' ∈ maximalIdeal S' ^ N := by
    rw [hrem_mul]
    have hle1 : Ideal.map φ (maximalIdeal S) ≤ maximalIdeal S' := by
      rw [Ideal.map_le_iff_le_comap]; intro x hx
      by_contra hnu; exact (mem_maximalIdeal _).mp hx (isUnit_of_map_unit φ x
        (notMem_maximalIdeal.mp hnu))
    have hle : Ideal.map φ (maximalIdeal S ^ N) ≤ maximalIdeal S' ^ N := by
      rw [Ideal.map_pow]
      induction N with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hle1
    exact hle (Ideal.mem_map_of_mem φ (taylorRemainder hdim hspan f N).2)
  have hrem_gt : rem' ∈ weightedIdealGT u' v' z' α' β' (m : ℚ) := by
    by_cases hr0 : rem' = 0
    · rw [hr0]; exact zero_mem _
    · obtain ⟨hu'_ne, hu'_ord⟩ := ordMax_param_zero' hdim' hspan'
      have hum_ne : u' ^ m ≠ 0 := pow_ne_zero m hu'_ne
      have hum_ord : ∀ k : ℕ, ordMax (u' ^ k) = k := fun k ↦ by
        induction k with
        | zero =>
          rw [pow_zero]; exact (ordMax_eq_iff one_ne_zero 0).mpr
            ⟨by simp, fun h ↦ (IsLocalRing.maximalIdeal.isMaximal S').ne_top
              ((Ideal.eq_top_iff_one _).mpr (by simp at h))⟩
        | succ k ih =>
          rw [pow_succ, ordMax_mul (pow_ne_zero k hu'_ne) hu'_ne, ih, hu'_ord]
      have hord_mul : N ≤ ordMax (u' ^ m * rem') :=
        (le_ordMax_iff (mul_ne_zero hum_ne hr0) N).mpr hrem_pow
      rw [ordMax_mul hum_ne hr0, hum_ord m] at hord_mul
      exact hN₀ ((le_ordMax_iff hr0 N₀).mp (by omega))
  have hR'_gt : R' ∈ weightedIdealGT u' v' z' α' β' (m : ℚ) := by
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    have hsf := Finset.mem_filter.mp hs
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp hsf.1; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    have hgt : (m : ℚ) < monomialWeight α β s := lt_of_le_of_ne (hP_ge s hsf.1) (Ne.symm hsf.2)
    refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u' v' z' ?_)
    rw [hshift_wt s (hdom s hcs)]; nlinarith
  have hF'_hom : ∀ w ∈ F'.support, monomialWeight α' β' w = (m : ℚ) := by
    intro w hw; rw [mem_support_iff] at hw
    dsimp only [F'] at hw; rw [coeff_sum] at hw
    obtain ⟨s, hs, hsw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [coeff_monomial] at hsw; split_ifs at hsw with hsw_eq
    · subst hsw_eq
      have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
        rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      rw [monomialWeight_def, hsh0, hsh1, hsh2, hshift_wt s (hdom s hcs),
        (Finset.mem_filter.mp hs).2]
      ring
    · exact absurd rfl hsw
  have hwin' : weightedInitialForm hdim' hspan' hα' hβ' m hf' =
      MvPolynomial.map (residue S') F' :=
    weightedInitialForm_eq_of_sub_mem hdim' hspan' hα' hβ' (m : ℚ) hf' hF'_hom
      (by
        have hsub : f' - eval (paramTuple u' v' z') F' = R' + rem' := by dsimp only [rem']; ring
        rw [hsub]; exact add_mem hR'_gt hrem_gt)
  rw [hwin', coeff_map]; dsimp only [F']; rw [coeff_sum, map_sum]
  have hsh_inj (s₁ s₂ : Fin 3 →₀ ℕ) (h1 : m ≤ s₁ 0 + e * s₁ 1 + s₁ 2)
      (h2 : m ≤ s₂ 0 + e * s₂ 1 + s₂ 2) (heq : sh s₁ = sh s₂) : s₁ = s₂ := by
    have hc0 : s₁ 0 + e * s₁ 1 + s₁ 2 - m = s₂ 0 + e * s₂ 1 + s₂ 2 - m := by
      have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 0) heq; rwa [hsh0, hsh0] at this
    have hc1 : s₁ 1 = s₂ 1 := by
      have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 1) heq; rwa [hsh1, hsh1] at this
    have hc2 : s₁ 2 = s₂ 2 := by
      have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 2) heq; rwa [hsh2, hsh2] at this
    ext i; fin_cases i
    · change s₁ 0 = s₂ 0; rw [hc1, hc2] at hc0 h1; omega
    · exact hc1
    · exact hc2
  split_ifs with hle
  · let s₀ : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (t 0 + m - e * t 1 - t 2) + Finsupp.single 1 (t 1) + Finsupp.single 2 (t 2)
    have hs₀0 : s₀ 0 = t 0 + m - e * t 1 - t 2 := by simp [s₀]
    have hs₀1 : s₀ 1 = t 1 := by simp [s₀]
    have hs₀2 : s₀ 2 = t 2 := by simp [s₀]
    have hs₀_dom : m ≤ s₀ 0 + e * s₀ 1 + s₀ 2 := by rw [hs₀0, hs₀1, hs₀2]; omega
    have hsh_s₀ : sh s₀ = t := by
      ext i; fin_cases i
      · change sh s₀ 0 = t 0; rw [hsh0, hs₀0, hs₀1, hs₀2]; omega
      · change sh s₀ 1 = t 1; rw [hsh1, hs₀1]
      · change sh s₀ 2 = t 2; rw [hsh2, hs₀2]
    have hs₀_deg : s₀ 0 + s₀ 1 + s₀ 2 < N := by
      rw [hs₀0, hs₀1, hs₀2]; dsimp only [N]; omega
    rw [coeff_weightedInitialForm]
    by_cases hmem : s₀ ∈ P.support.filter (fun s ↦ monomialWeight α β s = (m : ℚ))
    · have hws₀ : monomialWeight α β s₀ = (m : ℚ) := (Finset.mem_filter.mp hmem).2
      rw [Finset.sum_eq_single s₀
        (fun s hs hne ↦ by
          have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
            apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
            rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
          rw [coeff_monomial]; split_ifs with heq
          · exact absurd (hsh_inj s s₀ (hdom s hcs) hs₀_dom (heq.trans hsh_s₀.symm)) hne
          · rw [map_zero])
        (fun h ↦ absurd hmem h)]
      rw [hsh_s₀, coeff_monomial]
      simp only [↓reduceIte]
      split_ifs with hw
      · rw [← ResidueField.map_residue φ]
        dsimp only [P]; rw [coeff_taylorPoly]
        simp only [hs₀_deg, ↓reduceIte, residue_residueSection]; rfl
      · exact absurd hws₀ hw
    · rw [Finset.sum_eq_zero fun s hs ↦ ?_]
      · split_ifs with hws₀
        · have hcs0 : taylorCoeff hdim hspan f s₀ = 0 := by
            by_contra hcs
            apply hmem; refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr ?_, hws₀⟩
            dsimp only [P]; rw [coeff_taylorPoly]; simp only [hs₀_deg, ↓reduceIte]
            intro h0; have := congrArg (residue S) h0
            rw [residue_residueSection, map_zero] at this; exact hcs this
          rw [hcs0, map_zero]
        · rw [map_zero]
      · have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
          apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
          rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
        rw [coeff_monomial]; split_ifs with heq
        · exfalso; apply hmem
          rwa [← hsh_inj s s₀ (hdom s hcs) hs₀_dom (heq.trans hsh_s₀.symm)]
        · rw [map_zero]
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
      rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    rw [coeff_monomial]; split_ifs with heq
    · exfalso; apply hle
      have hc0 := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 0) heq
      have hc1 := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 1) heq
      have hc2 := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 2) heq
      rw [hsh0] at hc0; rw [hsh1] at hc1; rw [hsh2] at hc2
      have := hdom s hcs; rw [← hc1, ← hc2]; omega
    · rw [map_zero]

/-- The polynomial substitution `X 0 ↦ X 0, X 1 ↦ X 0^e * X 1, X 2 ↦ X 0 * X 2` along
`ResidueField.map φ`. -/
noncomputable def blowupEval₂ [IsLocalRing S] [IsLocalRing S'] (φ : S →+* S') [IsLocalHom φ]
    (e : ℕ) : MvPolynomial (Fin 3) (ResidueField S) →+* MvPolynomial (Fin 3) (ResidueField S') :=
  eval₂Hom (C.comp (ResidueField.map φ)) ![X 0, X 0 ^ e * X 1, X 0 * X 2]

private lemma blowupEval₂_monomial [IsLocalRing S] [IsLocalRing S'] (φ : S →+* S') [IsLocalHom φ]
    (e : ℕ) (s : Fin 3 →₀ ℕ) (c : ResidueField S) :
    blowupEval₂ φ e (monomial s c) =
      monomial (Finsupp.single 0 (s 0 + e * s 1 + s 2) + Finsupp.single 1 (s 1) +
        Finsupp.single 2 (s 2)) (ResidueField.map φ c) := by
  dsimp only [blowupEval₂]
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]
  rw [mul_pow, mul_pow, ← pow_mul, monomial_eq,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
  have hz01 : (Finsupp.single (0 : Fin 3) (s 0 + e * s 1 + s 2)) 1 = 0 := by simp
  have hz02 : (Finsupp.single (0 : Fin 3) (s 0 + e * s 1 + s 2)) 2 = 0 := by simp
  have hz10 : (Finsupp.single (1 : Fin 3) (s 1)) 0 = 0 := by simp
  have hz12 : (Finsupp.single (1 : Fin 3) (s 1)) 2 = 0 := by simp
  have hz20 : (Finsupp.single (2 : Fin 3) (s 2)) 0 = 0 := by simp
  have hz21 : (Finsupp.single (2 : Fin 3) (s 2)) 1 = 0 := by simp
  simp only [Finsupp.single_eq_same, hz01, hz02, hz10, hz12, hz20, hz21, pow_zero, pow_add]
  ring

theorem blowupEval₂_coeff [IsLocalRing S] [IsLocalRing S'] (φ : S →+* S') [IsLocalHom φ]
    (e : ℕ) (P : MvPolynomial (Fin 3) (ResidueField S)) (w : Fin 3 →₀ ℕ) :
    (blowupEval₂ φ e P).coeff w =
      if e * w 1 + w 2 ≤ w 0 then
        ResidueField.map φ (P.coeff (Finsupp.single 0 (w 0 - e * w 1 - w 2) +
          Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2)))
      else 0 := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
  let g : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun s ↦
    Finsupp.single 0 (s 0 + e * s 1 + s 2) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2)
  have hg_inj : Function.Injective g := fun s₁ s₂ heq ↦ by
    have h0 : s₁ 0 + e * s₁ 1 + s₁ 2 = s₂ 0 + e * s₂ 1 + s₂ 2 := by
      have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 0) heq; simpa [g] using this
    have h1 : s₁ 1 = s₂ 1 := by
      have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 1) heq; simpa [g] using this
    have h2 : s₁ 2 = s₂ 2 := by
      have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 2) heq; simpa [g] using this
    ext i; fin_cases i
    · change s₁ 0 = s₂ 0; rw [h1, h2] at h0; omega
    · exact h1
    · exact h2
  have hsum : ∑ s ∈ P.support, (blowupEval₂ φ e (monomial s (P.coeff s))).coeff w =
      ∑ s ∈ P.support, (monomial (g s) (ResidueField.map φ (P.coeff s))).coeff w :=
    Finset.sum_congr rfl fun s _ ↦ by rw [blowupEval₂_monomial]
  rw [hsum]
  split_ifs with hle
  · let s₀ : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (w 0 - e * w 1 - w 2) + Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2)
    have hgs₀ : g s₀ = w := by ext i; fin_cases i <;> simp [g, s₀]; omega
    by_cases hs₀ : s₀ ∈ P.support
    · rw [Finset.sum_eq_single s₀
        (fun s _ hne ↦ by
          rw [coeff_monomial]; split_ifs with heq
          · exact absurd (hg_inj (heq.trans hgs₀.symm)) hne
          · rfl)
        (fun h ↦ absurd hs₀ h), hgs₀, coeff_monomial]
      simp only [↓reduceIte]; rfl
    · rw [notMem_support_iff.mp hs₀, map_zero]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [coeff_monomial]; split_ifs with heq
      · exact absurd (hg_inj (heq.trans hgs₀.symm) ▸ hs) hs₀
      · rfl
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [coeff_monomial]; split_ifs with heq
    · exfalso; apply hle
      have h0 : s 0 + e * s 1 + s 2 = w 0 := by
        have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 0) heq; simpa [g] using this
      have h1 : s 1 = w 1 := by
        have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 1) heq; simpa [g] using this
      have h2 : s 2 = w 2 := by
        have := congrArg (fun q : Fin 3 →₀ ℕ ↦ q 2) heq; simpa [g] using this
      rw [← h1, ← h2]; omega
    · rfl

theorem blowupEval₂_injective [IsLocalRing S] [IsLocalRing S'] (φ : S →+* S') [IsLocalHom φ]
    (e : ℕ) : Function.Injective (blowupEval₂ φ e) := by
  intro P₁ P₂ hEq; ext s
  let w : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (s 0 + e * s 1 + s 2) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2)
  have hle : e * w 1 + w 2 ≤ w 0 := by simp [w]
  have hs_back : Finsupp.single 0 (w 0 - e * w 1 - w 2) + Finsupp.single 1 (w 1) +
      Finsupp.single 2 (w 2) = s := by
    ext i; fin_cases i
    · simp [w]; omega
    · simp [w]
    · simp [w]
  have hc := congrArg (fun q ↦ q.coeff w) hEq
  rw [blowupEval₂_coeff, blowupEval₂_coeff] at hc
  simp only [hle, ↓reduceIte, hs_back] at hc
  exact (ResidueField.map φ).injective hc

/-- **Exact Polynomial Pushforward Identity**:
`blowupEval₂ φ e (weightedInitialForm f) = X 0 ^ m * weightedInitialForm f'`. -/
theorem blowup_weightedInitialForm_eval₂ [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (e m : ℕ)
    (hφu : φ u = u') (hφv : φ v = u' ^ e * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf_eq : φ f = u' ^ m * f')
    (hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2)
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β')
    (hf : f ∈ weightedIdeal u v z (α' / (1 + α')) (((e : ℚ) * α' + β') / (1 + α')) m)
    (hf' : f' ∈ weightedIdeal u' v' z' α' β' m) :
    blowupEval₂ φ e (weightedInitialForm hdim hspan (div_pos hα' (by linarith))
      (div_pos (by positivity) (by linarith)) m hf) =
      X 0 ^ m * weightedInitialForm hdim' hspan' hα' hβ' m hf' := by
  ext w
  rw [blowupEval₂_coeff]
  have hX0m : (X 0 : MvPolynomial (Fin 3) (ResidueField S')) ^ m =
      monomial (Finsupp.single 0 m) 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    have h1 : (Finsupp.single (0 : Fin 3) m) 1 = 0 := by simp
    have h2 : (Finsupp.single (0 : Fin 3) m) 2 = 0 := by simp
    simp only [Finsupp.single_eq_same, h1, h2, pow_zero, map_one, one_mul, mul_one]
  rw [hX0m, coeff_monomial_mul']
  by_cases hmw : Finsupp.single (0 : Fin 3) m ≤ w
  · have hmw0 : m ≤ w 0 := by simpa using hmw 0
    simp only [hmw, ↓reduceIte, one_mul]
    rw [blowup_weightedInitialForm_coeff hdim hdim' hspan hspan' φ e m
      hφu hφv hφz hf_eq hdom hα' hβ' hf hf']
    have ht0 : (w - Finsupp.single (0 : Fin 3) m) 0 = w 0 - m := by simp
    have ht1 : (w - Finsupp.single (0 : Fin 3) m) 1 = w 1 := by simp
    have ht2 : (w - Finsupp.single (0 : Fin 3) m) 2 = w 2 := by simp
    rw [ht0, ht1, ht2, Nat.sub_add_cancel hmw0]
  · simp only [hmw, ↓reduceIte]
    have hw0_lt : w 0 < m := by
      by_contra hge; apply hmw; intro i; fin_cases i <;> simp; omega
    split_ifs with hle
    · rw [coeff_weightedInitialForm]
      split_ifs with hwt
      · have hcs0 : taylorCoeff hdim hspan f
            (Finsupp.single 0 (w 0 - e * w 1 - w 2) + Finsupp.single 1 (w 1) +
              Finsupp.single 2 (w 2)) = 0 := by
          by_contra hcs
          have h1 := hdom _ hcs; simp at h1; omega
        rw [hcs0, map_zero]
      · rw [map_zero]
    · rfl

/-- **Pure-Power Pullback under Blowup (`e = 0` or `e = 1`)**: if `ResidueField.map φ` is
surjective and `weightedInitialForm f'` at `(α', β')` is `C c' * (X 2 + C lam' * X 0^a' * X 1^b')^m`
with `e * b' ≤ a' + 1`, then `weightedInitialForm f` at `(α'/(1+α'), (e*α'+β')/(1+α'))` is
`C c * (X 2 + C lam * X 0^(a' + 1 - e * b') * X 1^b')^m`. -/
theorem blowup_weightedInitialForm_pow_pullback [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (hsurj : Function.Surjective (ResidueField.map φ))
    (e m : ℕ) (hφu : φ u = u') (hφv : φ v = u' ^ e * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf_eq : φ f = u' ^ m * f')
    (hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2)
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β')
    (hf : f ∈ weightedIdeal u v z (α' / (1 + α')) (((e : ℚ) * α' + β') / (1 + α')) m)
    (hf' : f' ∈ weightedIdeal u' v' z' α' β' m)
    {a' b' : ℕ} (hle_eb : e * b' ≤ a' + 1)
    {c' lam' : ResidueField S'}
    (hwin' : weightedInitialForm hdim' hspan' hα' hβ' m hf' =
      C c' * (X 2 + C lam' * X 0 ^ a' * X 1 ^ b') ^ m) :
    ∃ c lam : ResidueField S,
      ResidueField.map φ c = c' ∧ ResidueField.map φ lam = lam' ∧
      weightedInitialForm hdim hspan (div_pos hα' (by linarith))
        (div_pos (by positivity) (by linarith)) m hf =
        C c * (X 2 + C lam * X 0 ^ (a' + 1 - e * b') * X 1 ^ b') ^ m := by
  obtain ⟨c, rfl⟩ := hsurj c'
  obtain ⟨lam, rfl⟩ := hsurj lam'
  refine ⟨c, lam, rfl, rfl, blowupEval₂_injective φ e ?_⟩
  rw [blowup_weightedInitialForm_eval₂ hdim hdim' hspan hspan' φ e m hφu hφv hφz hf_eq hdom
    hα' hβ' hf hf', hwin']
  simp only [blowupEval₂, map_mul, map_pow, map_add, eval₂Hom_C, RingHom.comp_apply,
    eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val]
  have hterm : C (ResidueField.map φ lam) * X 0 ^ (a' + 1 - e * b') *
      ((X 0 : MvPolynomial (Fin 3) (ResidueField S')) ^ e * X 1) ^ b' =
      X 0 * (C (ResidueField.map φ lam) * X 0 ^ a' * X 1 ^ b') := by
    rw [mul_pow, ← pow_mul]
    have hpow : X 0 ^ (a' + 1 - e * b') * (X 0 : MvPolynomial (Fin 3) (ResidueField S')) ^
        (e * b') = X 0 * X 0 ^ a' := by
      rw [← pow_add, Nat.sub_add_cancel hle_eb, pow_succ']
    linear_combination C (ResidueField.map φ lam) * X 1 ^ b' * hpow
  rw [hterm, ← mul_add, mul_pow]; ring

/-- **Diagonal-Solvability Pullback under `V(u, z)` Curve Blowup (`e = 0`)**:
if `ResidueField.map φ` is surjective and `IsDiagonalSolvable f'`, then `IsDiagonalSolvable f`. -/
theorem curveBlowup_isDiagonalSolvable_pullback [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (hsurj : Function.Surjective (ResidueField.map φ))
    {m : ℕ} (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f')
    (hsolv' : IsDiagonalSolvable hdim' hspan' f' m) :
    IsDiagonalSolvable hdim hspan f m := by
  classical
  obtain ⟨n', hn', hδ', P', c', hP'hom, hwin'⟩ := hsolv'
  have hn'_pos : (0 : ℚ) < (n' : ℚ) := Nat.cast_pos.mpr (by omega)
  have hinv' : 0 < (n' : ℚ)⁻¹ := inv_pos.mpr hn'_pos
  have hδ : deltaInv hdim hspan f m = (((n' + 1 : ℕ) : ℚ) : WithTop ℚ) := by
    have hadd := curveBlowup_deltaInv_add_one hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
    rw [hδ'] at hadd; simpa [Nat.cast_add] using hadd.symm
  have hn1_pos : (0 : ℚ) < ((n' + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hinv1 : 0 < ((n' + 1 : ℕ) : ℚ)⁻¹ := inv_pos.mpr hn1_pos
  have hmap_surj : Function.Surjective (MvPolynomial.map (ResidueField.map φ) :
      MvPolynomial (Fin 2) (ResidueField S) →+* MvPolynomial (Fin 2) (ResidueField S')) :=
    MvPolynomial.map_surjective _ hsurj
  obtain ⟨P, hP_map⟩ := hmap_surj P'
  obtain ⟨c, rfl⟩ := hsurj c'
  have hPhom : P.IsHomogeneous n' := by
    intro s hs; apply hP'hom
    rw [← hP_map, coeff_map]
    exact fun h0 ↦ hs ((ResidueField.map φ).injective (by rwa [map_zero]))
  have hXP_hom : (X 0 * P).IsHomogeneous (n' + 1) := by
    simpa [add_comm] using (isHomogeneous_X (ResidueField S) (0 : Fin 2)).mul hPhom
  refine ⟨n' + 1, by omega, hδ, X 0 * P, c, hXP_hom, ?_⟩
  have hinv_eq : (n' : ℚ)⁻¹ / (1 + (n' : ℚ)⁻¹) = ((n' + 1 : ℕ) : ℚ)⁻¹ := by
    push_cast; field_simp
  have hinv_eq2 : ((0 : ℕ) * (n' : ℚ)⁻¹ + (n' : ℚ)⁻¹) / (1 + (n' : ℚ)⁻¹) =
      ((n' + 1 : ℕ) : ℚ)⁻¹ := by
    simpa using hinv_eq
  have hf_n1 : f ∈ weightedIdeal u v z ((n' + 1 : ℕ) : ℚ)⁻¹ ((n' + 1 : ℕ) : ℚ)⁻¹ m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hn1_pos).mp (le_of_eq hδ.symm)
  have hf_shift : f ∈ weightedIdeal u v z ((n' : ℚ)⁻¹ / (1 + (n' : ℚ)⁻¹))
      (((0 : ℕ) * (n' : ℚ)⁻¹ + (n' : ℚ)⁻¹) / (1 + (n' : ℚ)⁻¹)) m := by
    rwa [hinv_eq, hinv_eq2]
  have hf'_n' : f' ∈ weightedIdeal u' v' z' (n' : ℚ)⁻¹ (n' : ℚ)⁻¹ m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim' hspan' f' m hn'_pos).mp (le_of_eq hδ'.symm)
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + 0 * s 1 + s 2 := by
    intro s hcs; simp only [zero_mul, add_zero]
    by_cases hs : s 2 < m
    · have h1 := (permissible_curve_iff_polyhedronPoints hdim hspan f m).mp hf _ ⟨s, hs, hcs, rfl⟩
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hq : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) := (one_le_div hden).mp h1
      exact Nat.cast_le.mp (show (m : ℚ) ≤ ((s 0 + s 2 : ℕ) : ℚ) by push_cast; linarith)
    · omega
  have hev := blowup_weightedInitialForm_eval₂ hdim hdim' hspan hspan' φ 0 m hφu
    (by simpa using hφv) hφz hf_eq hdom hinv' hinv' hf_shift hf'_n'
  have hcast : weightedInitialForm hdim hspan hinv1 hinv1 m hf_n1 =
      weightedInitialForm hdim hspan (div_pos hinv' (by linarith))
        (div_pos (by positivity) (by linarith)) m hf_shift := by
    ext s; simp only [coeff_weightedInitialForm, monomialWeight_def, hinv_eq, hinv_eq2]
  apply blowupEval₂_injective φ 0
  rw [hcast, hev, hwin']
  have hren_eval : blowupEval₂ φ 0 (rename Fin.castSucc P) = rename Fin.castSucc P' := by
    rw [← hP_map]
    have hcomp : (blowupEval₂ φ 0).comp (rename Fin.castSucc).toRingHom =
        (rename Fin.castSucc).toRingHom.comp (MvPolynomial.map (ResidueField.map φ)) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [blowupEval₂]
      · intro i; fin_cases i <;> simp [blowupEval₂]
    exact RingHom.congr_fun hcomp P
  rw [map_mul, map_pow, map_add, map_mul, rename_X, map_mul]
  have hc_eval : blowupEval₂ φ 0 (C c) = C (ResidueField.map φ c) := by
    simp [blowupEval₂]
  have hx0_eval : blowupEval₂ φ 0 (X (Fin.castSucc (0 : Fin 2))) = X 0 := by
    simp [blowupEval₂]
  have hx2_eval : blowupEval₂ φ 0 (X 2) = X 0 * X 2 := by simp [blowupEval₂]
  rw [hc_eval, hx0_eval, hx2_eval, hren_eval, ← mul_add, mul_pow]; ring

end BlowupInitialForm

/-! ### 3. `(u, v)`-Swap Symmetry and Bottommost Vertex `(bottomB, bottomA)` -/

section SwapUV

/-- Coordinate swap `0 ↔ 1` on `Fin 3` fixing index `2`. -/
def swap01 : Fin 3 ≃ Fin 3 where
  toFun | 0 => 1 | 1 => 0 | 2 => 2
  invFun | 0 => 1 | 1 => 0 | 2 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem swap01_zero : swap01 0 = 1 := rfl
@[simp] theorem swap01_one : swap01 1 = 0 := rfl
@[simp] theorem swap01_two : swap01 2 = 2 := rfl
@[simp] theorem swap01_symm : swap01.symm = swap01 := by ext i; fin_cases i <;> rfl

theorem span_swap_uv [IsLocalRing S] {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    Ideal.span {v, u, z} = maximalIdeal S := by
  rwa [show ({v, u, z} : Set S) = {u, v, z} by ext x; simp; tauto]

theorem weightedIdeal_swap_uv (u v z : S) (α β r : ℚ) :
    weightedIdeal v u z β α r = weightedIdeal u v z α β r := by
  apply le_antisymm <;> (refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩)
  · rw [show v ^ i * u ^ j * z ^ l = u ^ j * v ^ i * z ^ l by ring]
    exact monomial_mem_weightedIdeal u v z (by linarith)
  · rw [show u ^ i * v ^ j * z ^ l = v ^ j * u ^ i * z ^ l by ring]
    exact monomial_mem_weightedIdeal v u z (by linarith)

theorem weightedIdealGT_swap_uv (u v z : S) (α β r : ℚ) :
    weightedIdealGT v u z β α r = weightedIdealGT u v z α β r := by
  apply le_antisymm <;> (refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hlt, rfl⟩)
  · rw [show v ^ i * u ^ j * z ^ l = u ^ j * v ^ i * z ^ l by ring]
    exact monomial_mem_weightedIdealGT u v z (by linarith)
  · rw [show u ^ i * v ^ j * z ^ l = v ^ j * u ^ i * z ^ l by ring]
    exact monomial_mem_weightedIdealGT v u z (by linarith)

theorem inNewtonPolyhedron_swap_uv (u v z f : S) (m : ℕ) (a b : ℚ) :
    inNewtonPolyhedron v u z f m (b, a) ↔ inNewtonPolyhedron u v z f m (a, b) := by
  constructor
  · rintro ⟨hb, ha, h⟩
    refine ⟨ha, hb, fun α β hα hβ hf ↦ ?_⟩
    have := h β α hβ hα (by rwa [weightedIdeal_swap_uv])
    linarith
  · rintro ⟨ha, hb, h⟩
    refine ⟨hb, ha, fun β α hβ hα hf ↦ ?_⟩
    have := h α β hα hβ (by rwa [← weightedIdeal_swap_uv])
    linarith

theorem deltaInv_swap_uv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    deltaInv hdim (span_swap_uv hspan) f m = deltaInv hdim hspan f m := by
  have hiff (d : ℚ) (hd : 0 < d) :
      (d : WithTop ℚ) ≤ deltaInv hdim (span_swap_uv hspan) f m ↔
        (d : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    rw [le_deltaInv_iff_mem_weightedIdeal hdim (span_swap_uv hspan) f m hd,
      le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd, weightedIdeal_swap_uv]
  cases h1 : deltaInv hdim (span_swap_uv hspan) f m with
  | top =>
    cases h2 : deltaInv hdim hspan f m with
    | top => rfl
    | coe d2 =>
      have hd : 0 < max d2 0 + 1 := by positivity
      have hge := (hiff (max d2 0 + 1) hd).mp (by rw [h1]; exact le_top)
      rw [h2, WithTop.coe_le_coe] at hge; linarith [le_max_left d2 0]
  | coe d1 =>
    cases h2 : deltaInv hdim hspan f m with
    | top =>
      have hd : 0 < max d1 0 + 1 := by positivity
      have hge := (hiff (max d1 0 + 1) hd).mpr (by rw [h2]; exact le_top)
      rw [h1, WithTop.coe_le_coe] at hge; linarith [le_max_left d1 0]
    | coe d2 =>
      congr 1; apply le_antisymm
      · by_contra hlt; push Not at hlt
        have hd2_nn : 0 ≤ d2 := by
          obtain ⟨p, ⟨s, hs, _, rfl⟩, hsum⟩ := exists_min_sum_point hdim hspan f m h2
          have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
          have hp1 : 0 ≤ (projPoint m s).1 := by
            rw [projPoint_fst_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
          have hp2 : 0 ≤ (projPoint m s).2 := by
            rw [projPoint_snd_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
          linarith
        have hge := (hiff d1 (by linarith)).mp (by rw [h1])
        rw [h2, WithTop.coe_le_coe] at hge; linarith
      · by_contra hlt; push Not at hlt
        have hd1_nn : 0 ≤ d1 := by
          obtain ⟨p, ⟨s, hs, _, rfl⟩, hsum⟩ := exists_min_sum_point hdim (span_swap_uv hspan) f m h1
          have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
          have hp1 : 0 ≤ (projPoint m s).1 := by
            rw [projPoint_fst_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
          have hp2 : 0 ≤ (projPoint m s).2 := by
            rw [projPoint_snd_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
          linarith
        have hge := (hiff d2 (by linarith)).mpr (by rw [h2])
        rw [h1, WithTop.coe_le_coe] at hge; linarith

theorem weightedInitialForm_swap_uv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (r : ℚ) {f : S}
    (hf : f ∈ weightedIdeal u v z α β r)
    (hf' : f ∈ weightedIdeal v u z β α r) :
    weightedInitialForm hdim (span_swap_uv hspan) hβ hα r hf' =
      rename swap01 (weightedInitialForm hdim hspan hα hβ r hf) := by
  classical
  let W := weightedInitialForm hdim hspan hα hβ r hf
  obtain ⟨N₀, hN₀⟩ := span_pow_le_weightedIdealGT u v z hα hβ r
  rw [hspan] at hN₀
  let N : ℕ := N₀ + (W.support.sup fun s ↦ s 0 + s 1 + s 2) + 1
  let PN : MvPolynomial (Fin 3) S := taylorPoly hdim hspan f N
  let P : MvPolynomial (Fin 3) S :=
    ∑ s ∈ PN.support with monomialWeight α β s = r, monomial s (PN.coeff s)
  have hP_c : ∀ s : Fin 3 →₀ ℕ, P.coeff s = if monomialWeight α β s = r then PN.coeff s else 0 := by
    intro s; dsimp only [P]; rw [coeff_sum]
    by_cases hmem : s ∈ PN.support.filter (fun t ↦ monomialWeight α β t = r)
    · have hw : monomialWeight α β s = r := (Finset.mem_filter.mp hmem).2
      rw [Finset.sum_eq_single s
        (fun t _ hne ↦ by rw [coeff_monomial]; simp [hne])
        (fun h ↦ absurd hmem h), coeff_monomial]
      simp [hw]
    · rw [Finset.sum_eq_zero fun t ht ↦ ?_]
      · split_ifs with hw
        · have hs_not : s ∉ PN.support := fun hs ↦ hmem (Finset.mem_filter.mpr ⟨hs, hw⟩)
          exact (notMem_support_iff.mp hs_not).symm
        · rfl
      · rw [coeff_monomial]; simp [show t ≠ s from fun heq ↦ hmem (heq ▸ ht)]
  have hPN_ge : ∀ s ∈ PN.support, r ≤ monomialWeight α β s := fun s hs ↦ by
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp hs; dsimp only [PN]; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    exact (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r f).mp hf s hcs
  have hsub : f - eval (paramTuple u v z) P ∈ weightedIdealGT u v z α β r := by
    have hdec := sub_eval_taylorPoly_eq_remainder hdim hspan f N
    have hsplit : eval (paramTuple u v z) PN = eval (paramTuple u v z) P +
        ∑ s ∈ PN.support with ¬ monomialWeight α β s = r,
          eval (paramTuple u v z) (monomial s (PN.coeff s)) := by
      conv_lhs => rw [PN.as_sum]
      rw [map_sum,
        ← Finset.sum_filter_add_sum_filter_not PN.support (fun s ↦ monomialWeight α β s = r)]
      dsimp only [P]; rw [map_sum]
    have hgt_sum : (∑ s ∈ PN.support with ¬ monomialWeight α β s = r,
        eval (paramTuple u v z) (monomial s (PN.coeff s))) ∈ weightedIdealGT u v z α β r := by
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      have hsf := Finset.mem_filter.mp hs
      have hgt : r < monomialWeight α β s := lt_of_le_of_ne (hPN_ge s hsf.1) (Ne.symm hsf.2)
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        paramTuple_zero, paramTuple_one, paramTuple_two]
      exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z hgt)
    have hrem : (taylorRemainder hdim hspan f N).1 ∈ weightedIdealGT u v z α β r :=
      hN₀ (Ideal.pow_le_pow_right (show N₀ ≤ N by dsimp only [N]; omega)
        (taylorRemainder hdim hspan f N).2)
    have heq : f - eval (paramTuple u v z) P =
        (∑ s ∈ PN.support with ¬ monomialWeight α β s = r,
          eval (paramTuple u v z) (monomial s (PN.coeff s))) +
          (taylorRemainder hdim hspan f N).1 := by
      linear_combination hdec + hsplit
    rw [heq]; exact add_mem hgt_sum hrem
  let Q : MvPolynomial (Fin 3) S := rename swap01 P
  have hQ_eval : eval (paramTuple v u z) Q = eval (paramTuple u v z) P := by
    have hpt : paramTuple v u z ∘ swap01 = paramTuple u v z :=
      funext fun i ↦ by fin_cases i <;> simp [swap01]
    dsimp only [Q]; rw [eval_rename, hpt]
  have hQ_hom : ∀ s ∈ Q.support, monomialWeight β α s = r := by
    intro s hs
    have hcoeff : Q.coeff s = P.coeff (Finsupp.equivMapDomain swap01.symm s) := by
      dsimp only [Q]
      have h1 := coeff_rename_mapDomain swap01 swap01.injective P
        (Finsupp.equivMapDomain swap01.symm s)
      have hdom : Finsupp.mapDomain swap01 (Finsupp.equivMapDomain swap01.symm s) = s := by
        rw [← Finsupp.equivMapDomain_eq_mapDomain]; ext i; fin_cases i <;> simp [swap01]
      rwa [hdom] at h1
    have hne : P.coeff (Finsupp.equivMapDomain swap01.symm s) ≠ 0 := by
      rw [← hcoeff]; exact mem_support_iff.mp hs
    rw [hP_c] at hne
    have hw : monomialWeight α β (Finsupp.equivMapDomain swap01.symm s) = r := by
      by_contra hno; exact hne (by simp only [hno, ↓reduceIte])
    rw [monomialWeight_def] at hw ⊢
    have h0 : (Finsupp.equivMapDomain swap01.symm s) 0 = s 1 := by simp [swap01]
    have h1 : (Finsupp.equivMapDomain swap01.symm s) 1 = s 0 := by simp [swap01]
    have h2 : (Finsupp.equivMapDomain swap01.symm s) 2 = s 2 := by simp [swap01]
    rw [h0, h1, h2] at hw; linarith
  have hsub' : f - eval (paramTuple v u z) Q ∈ weightedIdealGT v u z β α r := by
    rw [hQ_eval, weightedIdealGT_swap_uv]; exact hsub
  have hwin := weightedInitialForm_eq_of_sub_mem hdim (span_swap_uv hspan) hβ hα r hf' hQ_hom hsub'
  rw [hwin]; dsimp only [Q]; rw [map_rename]
  have hmapP : MvPolynomial.map (residue S) P = W := by
    ext s; rw [coeff_map, hP_c]; dsimp only [W]; rw [coeff_weightedInitialForm]
    split_ifs with hw
    · dsimp only [PN]; rw [coeff_taylorPoly]
      by_cases hdeg : s 0 + s 1 + s 2 < N
      · simp only [hdeg, ↓reduceIte, residue_residueSection]
      · simp only [hdeg, ↓reduceIte, map_zero]
        by_contra hcs
        have hmemW : s ∈ W.support := by
          rw [mem_support_iff]; dsimp only [W]; rw [coeff_weightedInitialForm]
          simp only [hw, ↓reduceIte]; exact Ne.symm hcs
        have hle := Finset.le_sup (f := fun t : Fin 3 →₀ ℕ ↦ t 0 + t 1 + t 2) hmemW
        exact hdeg (by dsimp only [N]; omega)
    · rw [map_zero]
  rw [hmapP]

theorem isDiagonalSolvable_swap_uv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    IsDiagonalSolvable hdim (span_swap_uv hspan) f m ↔ IsDiagonalSolvable hdim hspan f m := by
  let sw2 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hdir : ∀ (u₀ v₀ : S) (hsp₀ : Ideal.span {u₀, v₀, z} = maximalIdeal S),
      IsDiagonalSolvable hdim hsp₀ f m →
      IsDiagonalSolvable hdim (span_swap_uv hsp₀) f m := by
    rintro u₀ v₀ hsp₀ ⟨n, hn, hδ, P, c, hPhom, hwin⟩
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have hinv : 0 < (n : ℚ)⁻¹ := inv_pos.mpr hn_pos
    have hδ' : deltaInv hdim (span_swap_uv hsp₀) f m = ((n : ℚ) : WithTop ℚ) := by
      rw [deltaInv_swap_uv hdim hsp₀, hδ]
    refine ⟨n, hn, hδ', rename sw2 P, c, ?_, ?_⟩
    · intro s hs
      have hs' : P.coeff (Finsupp.equivMapDomain sw2.symm s) ≠ 0 := by
        intro h0; apply hs
        have h1 := coeff_rename_mapDomain sw2 sw2.injective P
          (Finsupp.equivMapDomain sw2.symm s)
        have hdom : Finsupp.mapDomain sw2 (Finsupp.equivMapDomain sw2.symm s) = s := by
          rw [← Finsupp.equivMapDomain_eq_mapDomain]; ext i; fin_cases i <;> simp [sw2]
        rw [hdom] at h1; rw [h1, h0]
      have hdeg := hPhom hs'
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg ⊢
      simp only [Fin.sum_univ_two, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
      have h0 : (Finsupp.equivMapDomain sw2.symm s) 0 = s 1 := by simp [sw2]
      have h1 : (Finsupp.equivMapDomain sw2.symm s) 1 = s 0 := by simp [sw2]
      rw [h0, h1] at hdeg; omega
    · have hf0 := (le_deltaInv_iff_mem_weightedIdeal hdim hsp₀ f m hn_pos).mp (le_of_eq hδ.symm)
      have hswap := weightedInitialForm_swap_uv hdim hsp₀ hinv hinv m hf0
        ((le_deltaInv_iff_mem_weightedIdeal hdim (span_swap_uv hsp₀) f m hn_pos).mp
          (le_of_eq hδ'.symm))
      rw [hswap, hwin, map_mul, map_pow, map_add, rename_C, rename_X]
      have hren : rename swap01 (rename Fin.castSucc P) = rename Fin.castSucc (rename sw2 P) := by
        rw [rename_rename, rename_rename]
        exact congrArg (fun g ↦ rename g P) (funext fun i ↦ by fin_cases i <;> rfl)
      rw [hren]; rfl
  exact ⟨fun h ↦ hdir v u (span_swap_uv hspan) h, fun h ↦ hdir u v hspan h⟩

theorem isVertexSolvable_swap_uv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m a b : ℕ) :
    IsVertexSolvable hdim (span_swap_uv hspan) f m b a ↔
      IsVertexSolvable hdim hspan f m a b := by
  have hdir : ∀ (u₀ v₀ : S) (hsp₀ : Ideal.span {u₀, v₀, z} = maximalIdeal S) (a₀ b₀ : ℕ),
      IsVertexSolvable hdim hsp₀ f m a₀ b₀ →
      IsVertexSolvable hdim (span_swap_uv hsp₀) f m b₀ a₀ := by
    rintro u₀ v₀ hsp₀ a₀ b₀ ⟨α, β, hα, hβ, hw, hf, c, lam, hc, hlam, hwin⟩
    have hf' : f ∈ weightedIdeal v₀ u₀ z β α m := by rwa [weightedIdeal_swap_uv]
    refine ⟨β, α, hβ, hα, by linarith, hf', c, lam, hc, hlam, ?_⟩
    rw [weightedInitialForm_swap_uv hdim hsp₀ hα hβ m hf hf', hwin]
    simp only [map_mul, map_pow, map_add, rename_C, rename_X]
    change C c * (X 2 + C lam * X 1 ^ a₀ * X 0 ^ b₀) ^ m =
      C c * (X 2 + C lam * X 0 ^ b₀ * X 1 ^ a₀) ^ m
    ring
  exact ⟨fun h ↦ hdir v u (span_swap_uv hspan) b a h, fun h ↦ hdir u v hspan a b h⟩

theorem isHironakaPrepared_swap_uv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    IsHironakaPrepared hdim (span_swap_uv hspan) f m ↔ IsHironakaPrepared hdim hspan f m := by
  constructor
  · rintro ⟨hnd, hnv⟩
    exact ⟨fun h ↦ hnd ((isDiagonalSolvable_swap_uv hdim hspan f m).mpr h),
      fun a b hab h ↦ hnv b a (by omega) ((isVertexSolvable_swap_uv hdim hspan f m a b).mpr h)⟩
  · rintro ⟨hnd, hnv⟩
    exact ⟨fun h ↦ hnd ((isDiagonalSolvable_swap_uv hdim hspan f m).mp h),
      fun b a hba h ↦ hnv a b (by omega) ((isVertexSolvable_swap_uv hdim hspan f m a b).mp h)⟩

/-- The minimum `b`-coordinate of `polyhedronPoints (u, v, z) f m` (equivalently, `leftmostA`
of `(v, u, z)`). -/
noncomputable def bottomB [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) : WithTop ℚ :=
  leftmostA hdim (span_swap_uv hspan) f m

/-- The minimum `a`-coordinate among points on the `b = bottomB` edge (equivalently, `leftmostB`
of `(v, u, z)`). -/
noncomputable def bottomA [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) : WithTop ℚ :=
  leftmostB hdim (span_swap_uv hspan) f m

/-- `V(v, z)` is permissible of multiplicity `m` iff `1 ≤ bottomB`. -/
theorem one_le_bottomB_iff_mem_span_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    (1 : WithTop ℚ) ≤ bottomB hdim hspan f m ↔ f ∈ Ideal.span ({v, z} : Set S) ^ m :=
  one_le_leftmostA_iff_mem_span_pow hdim (span_swap_uv hspan) f m

theorem nonempty_polyhedronPoints_swap_uv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    (polyhedronPoints hdim (span_swap_uv hspan) f m).Nonempty ↔
      (polyhedronPoints hdim hspan f m).Nonempty := by
  have h1 := deltaInv_eq_top_iff hdim (span_swap_uv hspan) f m
  have h2 := deltaInv_eq_top_iff hdim hspan f m
  rw [deltaInv_swap_uv] at h1
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, ne_eq, ne_eq, ← h1, ← h2]

end SwapUV

/-! ### 4. Row 1 (`V(u, z)` Curve Blowup) and Row 2 (`V(v, z)` Curve Blowup) -/

section CurveBlowupRows

theorem leftmostB_eq_top_of_empty [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) (hemp : ¬ (polyhedronPoints hdim hspan f m).Nonempty) :
    leftmostB hdim hspan f m = ⊤ := by
  classical
  change (if h : ∃ n : ℕ, ∃ s : Fin 3 →₀ ℕ, s 2 < m ∧ taylorCoeff hdim hspan f s ≠ 0 ∧
      ((projPoint m s).1 : WithTop ℚ) = leftmostA hdim hspan f m ∧
      s 1 * (m.factorial / (m - s 2)) = n
    then ((Nat.find h : ℚ) / (m.factorial : ℚ) : WithTop ℚ) else ⊤) = ⊤
  rw [dite_eq_right_iff]
  rintro ⟨_, s, hs, hcs, _, _⟩
  exact absurd ⟨projPoint m s, s, hs, hcs, rfl⟩ hemp

/-- **Row 1 — Exact Leftmost & Bottommost Vertex Shift under Curve Blowup along `V(u, z)`**:
for `φ u = u'`, `φ v = v'`, `φ z = u' * z'`, `f ∈ ⟨u, z⟩^m`, `φ f = u'^m * f'`:
`leftmostA f' + 1 = leftmostA f`, `leftmostB f' = leftmostB f`, `bottomB f' = bottomB f`,
`bottomA f' + 1 = bottomA f`, and `deltaInv f' + 1 = deltaInv f`. -/
theorem curveBlowup_u_leftmostVertex [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f') :
    leftmostA hdim' hspan' f' m + 1 = leftmostA hdim hspan f m ∧
    leftmostB hdim' hspan' f' m = leftmostB hdim hspan f m ∧
    bottomB hdim' hspan' f' m = bottomB hdim hspan f m ∧
    bottomA hdim' hspan' f' m + 1 = bottomA hdim hspan f m ∧
    deltaInv hdim' hspan' f' m + 1 = deltaInv hdim hspan f m := by
  have hδ := curveBlowup_deltaInv_add_one hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
  have h1A : (1 : WithTop ℚ) ≤ leftmostA hdim hspan f m :=
    (one_le_leftmostA_iff_mem_span_pow hdim hspan f m).mpr hf
  have hne_iff : (polyhedronPoints hdim' hspan' f' m).Nonempty ↔
      (polyhedronPoints hdim hspan f m).Nonempty := by
    have h1 := deltaInv_eq_top_iff hdim' hspan' f' m
    have h2 := deltaInv_eq_top_iff hdim hspan f m
    simp only [Set.nonempty_iff_ne_empty, ne_eq, ← h1, ← h2]
    constructor <;> intro hne htop
    · rw [htop] at hδ; cases h' : deltaInv hdim' hspan' f' m with
      | top => exact hne h'
      | coe d' => rw [h'] at hδ; exact WithTop.coe_ne_top hδ
    · rw [htop, WithTop.top_add] at hδ; exact hne hδ.symm
  by_cases hne : (polyhedronPoints hdim hspan f m).Nonempty
  · have hne' := hne_iff.mpr hne
    have hne_sw := (nonempty_polyhedronPoints_swap_uv hdim hspan f m).mpr hne
    have hne'_sw := (nonempty_polyhedronPoints_swap_uv hdim' hspan' f' m).mpr hne'
    obtain ⟨a, b, ha, hb, hA, hB, hab, _, _⟩ := exists_leftmostVertex hdim hspan f m hne
    obtain ⟨a', b', ha', hb', hA', hB', hab', _, _⟩ := exists_leftmostVertex hdim' hspan' f' m hne'
    have ha_ge1 : 1 ≤ a := WithTop.coe_le_coe.mp (hA ▸ h1A)
    have hΔ_ab : inNewtonPolyhedron u' v' z' f' m (a - 1, b) :=
      (curveBlowup_inNewtonPolyhedron_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
        ha_ge1 hb).mpr (projPoint_mem_inNewtonPolyhedron hdim hspan f m hab)
    have hΔ_ab' : inNewtonPolyhedron u v z f m (a' + 1, b') := by
      have h1 := (curveBlowup_inNewtonPolyhedron_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
        hf_eq (a := a' + 1) (by linarith) hb').mp (by
          rw [add_sub_cancel_right]
          exact projPoint_mem_inNewtonPolyhedron hdim' hspan' f' m hab')
      exact h1
    have ha'_eq : a' + 1 = a := by
      have h1 : a' ≤ a - 1 := WithTop.coe_le_coe.mp
        (hA' ▸ leftmostA_le_of_inNewtonPolyhedron hdim' hspan' hΔ_ab hne')
      have h2 : a ≤ a' + 1 := WithTop.coe_le_coe.mp
        (hA ▸ leftmostA_le_of_inNewtonPolyhedron hdim hspan hΔ_ab' hne)
      linarith
    have hA_eq : leftmostA hdim' hspan' f' m + 1 = leftmostA hdim hspan f m := by
      rw [hA, hA']
      change ((a' + 1 : ℚ) : WithTop ℚ) = (a : WithTop ℚ)
      rw [ha'_eq]
    have hB_eq : leftmostB hdim' hspan' f' m = leftmostB hdim hspan f m := by
      apply le_antisymm
      · rw [hB]
        exact leftmostB_le_of_inNewtonPolyhedron hdim' hspan' f' m hA'
          (show inNewtonPolyhedron u' v' z' f' m (a', b) by
            rwa [show a' = a - 1 by linarith])
      · rw [hB']
        exact leftmostB_le_of_inNewtonPolyhedron hdim hspan f m hA
          (show inNewtonPolyhedron u v z f m (a, b') by rwa [← ha'_eq])
    -- Bottommost vertex `(bottomB, bottomA)`:
    obtain ⟨b₀, a₀, hb₀, ha₀, hbotB, hbotA, hba₀, _, _⟩ :=
      exists_leftmostVertex hdim (span_swap_uv hspan) f m hne_sw
    obtain ⟨b₀', a₀', hb₀', ha₀', hbotB', hbotA', hba₀', _, _⟩ :=
      exists_leftmostVertex hdim' (span_swap_uv hspan') f' m hne'_sw
    have ha₀_ge1 : 1 ≤ a₀ := by
      have hΔ : inNewtonPolyhedron u v z f m (a₀, b₀) :=
        (inNewtonPolyhedron_swap_uv u v z f m a₀ b₀).mp
          (projPoint_mem_inNewtonPolyhedron hdim (span_swap_uv hspan) f m hba₀)
      have h1 := h1A.trans (leftmostA_le_of_inNewtonPolyhedron hdim hspan hΔ hne)
      exact WithTop.coe_le_coe.mp h1
    have hΔ_bot : inNewtonPolyhedron v' u' z' f' m (b₀, a₀ - 1) :=
      (inNewtonPolyhedron_swap_uv u' v' z' f' m (a₀ - 1) b₀).mpr
        ((curveBlowup_inNewtonPolyhedron_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
          ha₀_ge1 hb₀).mpr ((inNewtonPolyhedron_swap_uv u v z f m a₀ b₀).mp
            (projPoint_mem_inNewtonPolyhedron hdim (span_swap_uv hspan) f m hba₀)))
    have hΔ_bot' : inNewtonPolyhedron v u z f m (b₀', a₀' + 1) :=
      (inNewtonPolyhedron_swap_uv u v z f m (a₀' + 1) b₀').mpr
        ((curveBlowup_inNewtonPolyhedron_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
          (a := a₀' + 1) (by linarith) hb₀').mp (by
            rw [add_sub_cancel_right]
            exact (inNewtonPolyhedron_swap_uv u' v' z' f' m a₀' b₀').mp
              (projPoint_mem_inNewtonPolyhedron hdim' (span_swap_uv hspan') f' m hba₀')))
    have hb₀_eq : b₀' = b₀ := le_antisymm
      (WithTop.coe_le_coe.mp (hbotB' ▸ leftmostA_le_of_inNewtonPolyhedron hdim'
        (span_swap_uv hspan') hΔ_bot hne'_sw))
      (WithTop.coe_le_coe.mp (hbotB ▸ leftmostA_le_of_inNewtonPolyhedron hdim
        (span_swap_uv hspan) hΔ_bot' hne_sw))
    have hbotB_eq : bottomB hdim' hspan' f' m = bottomB hdim hspan f m := by
      dsimp only [bottomB]; rw [hbotB', hbotB, hb₀_eq]
    have ha₀'_eq : a₀' + 1 = a₀ := by
      have h1 : a₀' ≤ a₀ - 1 := WithTop.coe_le_coe.mp (hbotA' ▸
        leftmostB_le_of_inNewtonPolyhedron hdim' (span_swap_uv hspan') f' m hbotB'
          (by rwa [hb₀_eq]))
      have h2 : a₀ ≤ a₀' + 1 := WithTop.coe_le_coe.mp (hbotA ▸
        leftmostB_le_of_inNewtonPolyhedron hdim (span_swap_uv hspan) f m hbotB
          (by rwa [← hb₀_eq]))
      linarith
    have hbotA_eq : bottomA hdim' hspan' f' m + 1 = bottomA hdim hspan f m := by
      dsimp only [bottomA]; rw [hbotA', hbotA]
      change ((a₀' + 1 : ℚ) : WithTop ℚ) = (a₀ : WithTop ℚ)
      rw [ha₀'_eq]
    exact ⟨hA_eq, hB_eq, hbotB_eq, hbotA_eq, hδ⟩
  · have hne' : ¬ (polyhedronPoints hdim' hspan' f' m).Nonempty := fun h ↦ hne (hne_iff.mp h)
    have hne_sw : ¬ (polyhedronPoints hdim (span_swap_uv hspan) f m).Nonempty :=
      fun h ↦ hne ((nonempty_polyhedronPoints_swap_uv hdim hspan f m).mp h)
    have hne'_sw : ¬ (polyhedronPoints hdim' (span_swap_uv hspan') f' m).Nonempty :=
      fun h ↦ hne' ((nonempty_polyhedronPoints_swap_uv hdim' hspan' f' m).mp h)
    have h1 := (leftmostA_eq_top_iff hdim hspan f m).mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    have h2 := (leftmostA_eq_top_iff hdim' hspan' f' m).mpr (Set.not_nonempty_iff_eq_empty.mp hne')
    have h3 := (leftmostA_eq_top_iff hdim (span_swap_uv hspan) f m).mpr
      (Set.not_nonempty_iff_eq_empty.mp hne_sw)
    have h4 := (leftmostA_eq_top_iff hdim' (span_swap_uv hspan') f' m).mpr
      (Set.not_nonempty_iff_eq_empty.mp hne'_sw)
    refine ⟨by rw [h1, h2]; rfl,
      by rw [leftmostB_eq_top_of_empty _ _ _ _ hne, leftmostB_eq_top_of_empty _ _ _ _ hne'],
      by dsimp only [bottomB]; rw [h3, h4],
      by dsimp only [bottomA]; rw [leftmostB_eq_top_of_empty _ _ _ _ hne_sw,
        leftmostB_eq_top_of_empty _ _ _ _ hne'_sw]; rfl,
      hδ⟩

/-- **Row 1 — Direct Preservation of `IsHironakaPrepared` under `V(u, z)` Curve Blowup**:
when `ResidueField.map φ` is surjective, `IsHironakaPrepared (u, v, z) f m` transfers directly
to `IsHironakaPrepared (u', v', z') f' m` without any re-preparation of `z'`. -/
theorem curveBlowup_u_isHironakaPrepared [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (hsurj : Function.Surjective (ResidueField.map φ))
    {m : ℕ} (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f')
    (hprep : IsHironakaPrepared hdim hspan f m) :
    IsHironakaPrepared hdim' hspan' f' m := by
  refine ⟨fun hsolv' ↦ hprep.1 (curveBlowup_isDiagonalSolvable_pullback hdim hdim' hspan hspan'
    φ hsurj hφu hφv hφz hf hf_eq hsolv'), ?_⟩
  rintro a' b' hab' ⟨α', β', hα', hβ', hw', hf'_w, c', lam', hc', hlam', hwin'⟩
  have h1a : (0 : ℚ) < 1 + α' := by linarith
  have hα : 0 < α' / (1 + α') := div_pos hα' h1a
  have hβ : 0 < ((0 : ℕ) * α' + β') / (1 + α') := div_pos (by positivity) h1a
  have hf_w : f ∈ weightedIdeal u v z (α' / (1 + α')) (((0 : ℕ) * α' + β') / (1 + α')) m := by
    simpa using (curveBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
      hα' hβ').mpr hf'_w
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + 0 * s 1 + s 2 := by
    intro s hcs; simp only [zero_mul, add_zero]
    by_cases hs : s 2 < m
    · have h1 := (permissible_curve_iff_polyhedronPoints hdim hspan f m).mp hf _ ⟨s, hs, hcs, rfl⟩
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hq : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) := (one_le_div hden).mp h1
      exact Nat.cast_le.mp (show (m : ℚ) ≤ ((s 0 + s 2 : ℕ) : ℚ) by push_cast; linarith)
    · omega
  obtain ⟨c, lam, rfl, rfl, hwin⟩ := blowup_weightedInitialForm_pow_pullback hdim hdim' hspan hspan'
    φ hsurj 0 m hφu (by simpa using hφv) hφz hf_eq hdom hα' hβ' hf_w hf'_w (by simp) hwin'
  have hw : ((a' + 1 : ℕ) : ℚ) * (α' / (1 + α')) +
      (b' : ℚ) * (((0 : ℕ) * α' + β') / (1 + α')) = 1 := by
    push_cast; field_simp [h1a.ne']; linarith
  have hc : c ≠ 0 := fun h0 ↦ hc' (by rw [h0, map_zero])
  have hlam : lam ≠ 0 := fun h0 ↦ hlam' (by rw [h0, map_zero])
  exact hprep.2 (a' + 1) b' (by omega)
    ⟨_, _, hα, hβ, hw, hf_w, c, lam, hc, hlam, by simpa using hwin⟩

/-- **Row 2 — Exact Leftmost & Bottommost Vertex Shift under Curve Blowup along `V(v, z)`**:
for `φ u = u'`, `φ v = v'`, `φ z = v' * z'`, `f ∈ ⟨v, z⟩^m`, `φ f = v'^m * f'`:
`leftmostA f' = leftmostA f`, `leftmostB f' + 1 = leftmostB f`, `bottomB f' + 1 = bottomB f`,
`bottomA f' = bottomA f`, and `deltaInv f' + 1 = deltaInv f`. -/
theorem curveBlowup_v_leftmostVertex [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = v' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({v, z} : Set S) ^ m) (hf_eq : φ f = v' ^ m * f') :
    leftmostA hdim' hspan' f' m = leftmostA hdim hspan f m ∧
    leftmostB hdim' hspan' f' m + 1 = leftmostB hdim hspan f m ∧
    bottomB hdim' hspan' f' m + 1 = bottomB hdim hspan f m ∧
    bottomA hdim' hspan' f' m = bottomA hdim hspan f m ∧
    deltaInv hdim' hspan' f' m + 1 = deltaInv hdim hspan f m := by
  have h := curveBlowup_u_leftmostVertex hdim hdim' (span_swap_uv hspan) (span_swap_uv hspan')
    φ hφv hφu hφz hf hf_eq
  refine ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, ?_⟩
  have hδ := h.2.2.2.2
  rw [deltaInv_swap_uv hdim' hspan', deltaInv_swap_uv hdim hspan] at hδ
  exact hδ

/-- **Row 2 — Direct Preservation of `IsHironakaPrepared` under `V(v, z)` Curve Blowup**. -/
theorem curveBlowup_v_isHironakaPrepared [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (hsurj : Function.Surjective (ResidueField.map φ))
    {m : ℕ} (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = v' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({v, z} : Set S) ^ m) (hf_eq : φ f = v' ^ m * f')
    (hprep : IsHironakaPrepared hdim hspan f m) :
    IsHironakaPrepared hdim' hspan' f' m :=
  (isHironakaPrepared_swap_uv hdim' hspan' f' m).mp
    (curveBlowup_u_isHironakaPrepared hdim hdim' (span_swap_uv hspan) (span_swap_uv hspan')
      φ hsurj hφv hφu hφz hf hf_eq ((isHironakaPrepared_swap_uv hdim hspan f m).mpr hprep))

end CurveBlowupRows

end AlgebraicGeometry
