/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronOrigin

/-!
# Rows 5 & 6 Chart Laws and Well-Founded Polyhedron Termination

This module completes the 6-row Hironaka/Cossart polyhedron chart transformation table and
assembles the well-founded termination theorem for permissible blowup sequences in a
3-dimensional regular local ring:

1. **Row 5 (`u`-Chart Translated Point Blowup)**:
   - `pointBlowup_u_translate_mem_weightedIdeal` and `pointBlowup_u_translate_leftmostA_ge`:
     for ANY `c : S'`, `deltaInv (u, v, z) f m ≤ leftmostA (u', v', z') f' m + 1` (and this
     persists under ANY re-preparation `z''` with `Δ'' ⊆ Δ'`).
   - `pointBlowup_u_translate_leftmostVertex`: for a `k`-rational point translation
     `φ v = u' * (v' + φ c₀)` (`c₀ : S`), we obtain the exact equality
     `leftmostA (u', v', z') f' m + 1 = deltaInv (u, v, z) f m` and the sharp upper bound
     `leftmostB (u', v', z') f' m ≤ deltaInv (u, v, z) f m`.
2. **Row 6 (`z`-Chart Origin Point Blowup)**:
   - `pointBlowup_z_isUnit`: when `f ∈ 𝔪^m` is `z`-regular of order `m`
     (`taylorCoeff f (0, 0, m) ≠ 0`), its strict transform `f'` in the `z`-chart
     (`φ u = z' * u'`, `φ v = z' * v'`, `φ z = z'`, `φ f = z'^m * f'`) is a unit in `S'`
     (multiplicity drops immediately to `0 < m`).
3. **Well-Founded Termination Theorem**:
   - `leftmostBNat`, `bottomANat`, `polyhedronSumMeasure : ℕ`,
   - `PermissiblePolyhedronStep` (packaging Rows 1–4 with Hironaka re-preparation),
   - `permissibleStep_measure_lt`, `permissibleStep_lex_lt`, and
     `no_infinite_permissible_polyhedron_chain`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

variable {S S' : Type u} [CommRing S] [CommRing S']

/-! ### 1. Row 5 — `u`-Chart Translated Point Blowup -/

section TranslatedPointBlowup

private lemma ordMax_param_u' [IsRegularLocalRing S'] (hdim' : ringKrullDim S' = 3)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S') :
    u' ≠ 0 ∧ ordMax u' = 1 := by
  have hu'1 : u' ∈ maximalIdeal S' ^ 1 := by
    rw [pow_one, ← hspan']; exact Ideal.subset_span (by simp)
  have hu'_not2 : u' ∉ maximalIdeal S' ^ 2 := by
    intro h2
    have h0 := (initialForm_eq_zero_iff hdim' hspan' 1 hu'1).mpr h2
    have hX := initialForm_eq_of_sub_eval_mem hdim' hspan' hu'1 (P := X 0)
      (isHomogeneous_X _ 0) (by simp)
    have hX0 : (X 0 : MvPolynomial (Fin 3) (ResidueField S')) = 0 := by
      simpa [map_X] using hX.symm.trans h0
    have hc := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField S') ↦
      p.coeff (Finsupp.single 0 1)) hX0
    simp [coeff_X] at hc
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hu'_not2 (h0 ▸ zero_mem _)
  exact ⟨hu'_ne, (ordMax_eq_iff hu'_ne 1).mpr ⟨hu'1, hu'_not2⟩⟩

private lemma ordMax_pow_param_u' [IsRegularLocalRing S'] (hdim' : ringKrullDim S' = 3)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S') (k : ℕ) :
    u' ^ k ≠ 0 ∧ ordMax (u' ^ k) = k := by
  obtain ⟨hu'_ne, hu'_ord⟩ := ordMax_param_u' hdim' hspan'
  refine ⟨pow_ne_zero k hu'_ne, ?_⟩
  induction k with
  | zero =>
    rw [pow_zero]; exact (ordMax_eq_iff one_ne_zero 0).mpr
      ⟨by simp, fun h ↦ (IsLocalRing.maximalIdeal.isMaximal S').ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simp at h))⟩
  | succ k ih =>
    rw [pow_succ, ordMax_mul (pow_ne_zero k hu'_ne) hu'_ne, ih, hu'_ord]

/-- **Row 5 — Weighted-Ideal Pushforward for Arbitrary Translation**:
if `φ u = u'`, `φ v = u' * (v' + c)`, `φ z = u' * z'`, `f ∈ 𝔪^m`, `φ f = u'^m * f'`, and
`f ∈ weightedIdeal u v z (α' / (1 + α')) (α' / (1 + α')) m` for `α', β' > 0`, then
`f' ∈ weightedIdeal u' v' z' α' β' m`. -/
theorem pointBlowup_u_translate_mem_weightedIdeal [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' c : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * (v' + c)) (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β')
    (hf_w : f ∈ weightedIdeal u v z (α' / (1 + α')) (α' / (1 + α')) m) :
    f' ∈ weightedIdeal u' v' z' α' β' m := by
  classical
  have h1a : (0 : ℚ) < 1 + α' := by linarith
  have hα : 0 < α' / (1 + α') := div_pos hα' h1a
  obtain ⟨N₀, hN₀⟩ := span_pow_le_weightedIdealGT u' v' z' hα' hβ' (m : ℚ)
  rw [hspan'] at hN₀
  let N : ℕ := N₀ + m
  let P : MvPolynomial (Fin 3) S := taylorPoly hdim hspan f N
  have hdom : ∀ s ∈ P.support, m ≤ s 0 + s 1 + s 2 := fun s hs ↦ by
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp hs; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one (m : ℚ) f).mp
      (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
    rw [monomialWeight_def] at hge
    exact Nat.cast_le.mp (show (m : ℚ) ≤ ((s 0 + s 1 + s 2 : ℕ) : ℚ) by push_cast; linarith)
  have hwt_s : ∀ s ∈ P.support, (m : ℚ) ≤ monomialWeight (α' / (1 + α')) (α' / (1 + α')) s :=
    fun s hs ↦ by
      have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp hs; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      exact (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hα (m : ℚ) f).mp hf_w s hcs
  let main' : S' := ∑ s ∈ P.support,
    φ (P.coeff s) * (u' ^ (s 0 + s 1 + s 2 - m) * (v' + c) ^ s 1 * z' ^ s 2)
  have hφP : φ (eval (paramTuple u v z) P) = u' ^ m * main' := by
    rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      paramTuple_zero, paramTuple_one, paramTuple_two, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, hφu, hφv, hφz, mul_pow, mul_pow]
    have h1 : u' ^ s 0 * (u' ^ s 1 * (v' + c) ^ s 1) * (u' ^ s 2 * z' ^ s 2) =
        u' ^ (s 0 + s 1 + s 2) * (v' + c) ^ s 1 * z' ^ s 2 := by
      rw [pow_add, pow_add]; ring
    have h2 : u' ^ (s 0 + s 1 + s 2) = u' ^ m * u' ^ (s 0 + s 1 + s 2 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (hdom s hs)]
    rw [h1, h2]; ring
  let rem' : S' := f' - main'
  have hrem_mul : u' ^ m * rem' = φ (taylorRemainder hdim hspan f N).1 := by
    have h1 := congrArg φ (sub_eval_taylorPoly_eq_remainder hdim hspan f N)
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
  have hrem_w : rem' ∈ weightedIdeal u' v' z' α' β' m := by
    by_cases hr0 : rem' = 0
    · rw [hr0]; exact zero_mem _
    · obtain ⟨hum_ne, hum_ord⟩ := ordMax_pow_param_u' hdim' hspan' m
      have hord_mul : N ≤ ordMax (u' ^ m * rem') :=
        (le_ordMax_iff (mul_ne_zero hum_ne hr0) N).mpr hrem_pow
      rw [ordMax_mul hum_ne hr0, hum_ord] at hord_mul
      exact weightedIdealGT_le_weightedIdeal _ _ _ _ _ _
        (hN₀ ((le_ordMax_iff hr0 N₀).mp (by omega)))
  have hmain_w : main' ∈ weightedIdeal u' v' z' α' β' m := by
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    have hge := hwt_s s hs; rw [monomialWeight_def] at hge
    have hshift : ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) * α' + (s 2 : ℚ) =
        (1 + α') * ((s 0 : ℚ) * (α' / (1 + α')) + (s 1 : ℚ) * (α' / (1 + α')) + (s 2 : ℚ)) -
          (m : ℚ) * α' := by
      rw [Nat.cast_sub (hdom s hs)]; push_cast; field_simp [h1a.ne']; ring
    have hge' : (m : ℚ) ≤ ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) * α' + (0 : ℕ) * β' + (s 2 : ℚ) := by
      rw [Nat.cast_zero, zero_mul, add_zero, hshift]; nlinarith
    have hmon := monomial_mem_weightedIdeal u' v' z' hge'
    rw [pow_zero, mul_one] at hmon
    rw [show φ (P.coeff s) * (u' ^ (s 0 + s 1 + s 2 - m) * (v' + c) ^ s 1 * z' ^ s 2) =
      (φ (P.coeff s) * (v' + c) ^ s 1) * (u' ^ (s 0 + s 1 + s 2 - m) * z' ^ s 2) by ring]
    exact Ideal.mul_mem_left _ _ hmon
  rw [show f' = main' + rem' by dsimp only [rem']; ring]
  exact add_mem hmain_w hrem_w

/-- **Row 5 — Lower Bound on `leftmostA` for Arbitrary Translation (and under Re-Preparation)**:
for ANY `c : S'`, `deltaInv (u, v, z) f m ≤ leftmostA (u', v', z') f' m + 1`, and for ANY
re-prepared parameter `z''` with `Δ(z'') ⊆ Δ(z')`,
`deltaInv (u, v, z) f m ≤ leftmostA (u', v', z'') f' m + 1`. -/
theorem pointBlowup_u_translate_leftmostA_ge [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' z'' c : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (hspan'' : Ideal.span {u', v', z''} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * (v' + c)) (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    (hsub_Δ : ∀ p, inNewtonPolyhedron u' v' z'' f' m p → inNewtonPolyhedron u' v' z' f' m p) :
    deltaInv hdim hspan f m ≤ leftmostA hdim' hspan' f' m + 1 ∧
    deltaInv hdim hspan f m ≤ leftmostA hdim' hspan'' f' m + 1 := by
  have h1δ : ((1 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    rw [le_deltaInv_iff_mem_weightedIdeal hdim hspan f m zero_lt_one, inv_one,
      weightedIdeal_one_one_eq_pow, hspan]
    exact hf
  have hge' : deltaInv hdim hspan f m ≤ leftmostA hdim' hspan' f' m + 1 := by
    cases hA' : leftmostA hdim' hspan' f' m with
    | top => rw [WithTop.top_add]; exact le_top
    | coe a' =>
      cases hδ : deltaInv hdim hspan f m with
      | top =>
        have ha'_pos : 0 < max a' 0 + 1 := by positivity
        have hfw : f ∈ weightedIdeal u v z ((max a' 0 + 1) + 1)⁻¹ ((max a' 0 + 1) + 1)⁻¹ m :=
          (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m (by linarith)).mp
            (by rw [hδ]; exact le_top)
        have hα_eq : (max a' 0 + 1)⁻¹ / (1 + (max a' 0 + 1)⁻¹) = (max a' 0 + 1 + 1)⁻¹ := by
          field_simp
        have hle := (le_leftmostA_iff_mem_weightedIdeal hdim' hspan' f' m ha'_pos).mpr
          (fun β' hβ' ↦ pointBlowup_u_translate_mem_weightedIdeal hdim hdim' hspan hspan' φ
            hφu hφv hφz hf hf_eq (inv_pos.mpr ha'_pos) hβ' (by rwa [hα_eq]))
        rw [hA', WithTop.coe_le_coe] at hle; linarith [le_max_left a' 0]
      | coe d =>
        have hd_ge1 : 1 ≤ d := WithTop.coe_le_coe.mp (hδ ▸ h1δ)
        have ha'_nn : 0 ≤ a' := by
          have hne' : (polyhedronPoints hdim' hspan' f' m).Nonempty := by
            by_contra hemp
            have htop := (leftmostA_eq_top_iff hdim' hspan' f' m).mpr
              (Set.not_nonempty_iff_eq_empty.mp hemp)
            rw [htop] at hA'; exact WithTop.top_ne_coe hA'
          obtain ⟨a₀, _, ha₀, _, hA₀, _, _, _, _⟩ := exists_leftmostVertex hdim' hspan' f' m hne'
          exact WithTop.coe_injective (hA₀.symm.trans hA') ▸ ha₀
        change (d : WithTop ℚ) ≤ ((a' + 1 : ℚ) : WithTop ℚ)
        rw [WithTop.coe_le_coe]
        by_cases hd1 : d = 1
        · linarith
        · have hd1_pos : 0 < d - 1 := sub_pos.mpr (lt_of_le_of_ne hd_ge1 (Ne.symm hd1))
          have hfw : f ∈ weightedIdeal u v z d⁻¹ d⁻¹ m :=
            (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m (by linarith)).mp (by rw [hδ])
          have hα_eq : (d - 1)⁻¹ / (1 + (d - 1)⁻¹) = d⁻¹ := by
            have hd0 : d ≠ 0 := by linarith
            have hd1_ne : d - 1 ≠ 0 := hd1_pos.ne'
            have h1 : 1 + (d - 1)⁻¹ = d / (d - 1) := by field_simp [hd1_ne]; ring
            rw [h1]; field_simp [hd0, hd1_ne]
          have hle := (le_leftmostA_iff_mem_weightedIdeal hdim' hspan' f' m hd1_pos).mpr
            (fun β' hβ' ↦ pointBlowup_u_translate_mem_weightedIdeal hdim hdim' hspan hspan' φ
              hφu hφv hφz hf hf_eq (inv_pos.mpr hd1_pos) hβ' (by rwa [hα_eq]))
          rw [hA', WithTop.coe_le_coe] at hle; linarith
  have hle_sub : leftmostA hdim' hspan' f' m ≤ leftmostA hdim' hspan'' f' m :=
    leftmostA_le_of_inNewtonPolyhedron_subset hdim' hspan' hspan'' f' m hsub_Δ
  exact ⟨hge', hge'.trans (add_le_add hle_sub le_rfl)⟩

/-- **Row 5 — Exact Vertex Pushforward for Rational-Point Translation (`φ v = u' * (v' + φ c₀)`)**:
for a `k`-rational translation point `c₀ : S` (`φ u = u'`, `φ v = u' * (v' + φ c₀)`,
`φ z = u' * z'`,
`f ∈ 𝔪^m`, `φ f = u'^m * f'`):
1. `leftmostA (u', v', z') f' m + 1 = deltaInv (u, v, z) f m`,
2. `leftmostB (u', v', z') f' m ≤ deltaInv (u, v, z) f m`. -/
theorem pointBlowup_u_translate_leftmostVertex [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z c₀ : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * (v' + φ c₀)) (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f') :
    leftmostA hdim' hspan' f' m + 1 = deltaInv hdim hspan f m ∧
    leftmostB hdim' hspan' f' m ≤ deltaInv hdim hspan f m := by
  let v₁ : S := v - c₀ * u
  have hspan_uv : Ideal.span ({u, v₁} : Set S) = Ideal.span ({u, v} : Set S) := by
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro x (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₀ (Ideal.subset_span (by simp)))
    · rintro x (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · rw [show x = v₁ + c₀ * u by dsimp only [v₁]; ring]
        exact add_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₀ (Ideal.subset_span (by simp)))
  have hspan₁ : Ideal.span {u, v₁, z} = maximalIdeal S := by
    rw [← hspan]; apply le_antisymm <;> rw [Ideal.span_le]
    · rintro x (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₀ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
    · rintro x (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · rw [show x = v₁ + c₀ * u by dsimp only [v₁]; ring]
        exact add_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c₀ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
  have hφv₁ : φ v₁ = u' * v' := by
    dsimp only [v₁]; rw [map_sub, map_mul, hφv, hφu]; ring
  have hδ_eq : deltaInv hdim hspan₁ f m = deltaInv hdim hspan f m := by
    have hshear_le : ∀ (v_a v_b c_s : S) (α : ℚ), v_a = v_b + c_s * u →
        weightedIdeal u v_a z α α m ≤ weightedIdeal u v_b z α α m := by
      intro v_a v_b c_s α hv_eq
      refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
      rw [hv_eq, add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Ideal.sum_mem _ fun k hk ↦ ?_
      have hk_le : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mul_pow, show u ^ i * (v_b ^ k * (c_s ^ (j - k) * u ^ (j - k)) * ↑(j.choose k)) * z ^ l =
        (c_s ^ (j - k) * ↑(j.choose k)) * (u ^ (i + (j - k)) * v_b ^ k * z ^ l) by
          rw [pow_add]; ring]
      refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdeal u v_b z ?_)
      have hsum : ((i + (j - k) : ℕ) : ℚ) + (k : ℚ) = (i : ℚ) + (j : ℚ) := by
        exact_mod_cast (show i + (j - k) + k = i + j by omega)
      have hmul : ((i + (j - k) : ℕ) : ℚ) * α + (k : ℚ) * α = (i : ℚ) * α + (j : ℚ) * α := by
        linear_combination hsum * α
      linarith
    have hiff (d : ℚ) (hd : 0 < d) :
        (d : WithTop ℚ) ≤ deltaInv hdim hspan₁ f m ↔ (d : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
      have hw_eq : weightedIdeal u v₁ z d⁻¹ d⁻¹ m = weightedIdeal u v z d⁻¹ d⁻¹ m :=
        le_antisymm (hshear_le v₁ v (-c₀) d⁻¹ (by dsimp only [v₁]; ring))
          (hshear_le v v₁ c₀ d⁻¹ (by dsimp only [v₁]; ring))
      rw [le_deltaInv_iff_mem_weightedIdeal hdim hspan₁ f m hd,
        le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd, hw_eq]
    cases h1 : deltaInv hdim hspan₁ f m with
    | top =>
      cases h2 : deltaInv hdim hspan f m with
      | top => rfl
      | coe d2 =>
        have hge := (hiff (max d2 0 + 1) (by positivity)).mp (by rw [h1]; exact le_top)
        rw [h2, WithTop.coe_le_coe] at hge; linarith [le_max_left d2 0]
    | coe d1 =>
      cases h2 : deltaInv hdim hspan f m with
      | top =>
        have hge := (hiff (max d1 0 + 1) (by positivity)).mpr (by rw [h2]; exact le_top)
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
            obtain ⟨p, ⟨s, hs, _, rfl⟩, hsum⟩ := exists_min_sum_point hdim hspan₁ f m h1
            have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
            have hp1 : 0 ≤ (projPoint m s).1 := by
              rw [projPoint_fst_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
            have hp2 : 0 ≤ (projPoint m s).2 := by
              rw [projPoint_snd_eq]; exact div_nonneg (Nat.cast_nonneg _) hden.le
            linarith
          have hge := (hiff d2 (by linarith)).mpr (by rw [h2])
          rw [h1, WithTop.coe_le_coe] at hge; linarith
  have hraw := pointBlowup_u_leftmostVertex hdim hdim' hspan₁ hspan' φ hφu hφv₁ hφz hf hf_eq
  refine ⟨hraw.1.trans hδ_eq, ?_⟩
  cases hδ : deltaInv hdim hspan₁ f m with
  | top => rw [← hδ_eq, hδ]; exact le_top
  | coe d =>
    rw [← hδ_eq, hδ]
    obtain ⟨p_d, hp_d, hsum_d⟩ := exists_min_sum_point hdim hspan₁ f m hδ
    have hp_d_Δ := projPoint_mem_inNewtonPolyhedron hdim hspan₁ f m hp_d
    have hΔ' : inNewtonPolyhedron u' v' z' f' m (d - 1, p_d.2) := by
      rw [← hsum_d]
      exact pointBlowup_inNewtonPolyhedron hdim hdim' hspan₁ hspan' φ hφu hφv₁ hφz hf hf_eq hp_d_Δ
    have hA' : leftmostA hdim' hspan' f' m = ((d - 1 : ℚ) : WithTop ℚ) := by
      cases h' : leftmostA hdim' hspan' f' m with
      | top => rw [h', WithTop.top_add] at hraw; exact absurd (hraw.1.trans hδ) WithTop.top_ne_coe
      | coe a' =>
        rw [h', hδ] at hraw
        have := WithTop.coe_injective
          (show ((a' + 1 : ℚ) : WithTop ℚ) = (d : WithTop ℚ) from hraw.1)
        congr 1; linarith
    calc leftmostB hdim' hspan' f' m
        ≤ (p_d.2 : WithTop ℚ) := leftmostB_le_of_inNewtonPolyhedron hdim' hspan' f' m hA' hΔ'
      _ ≤ (d : WithTop ℚ) := WithTop.coe_le_coe.mpr (by linarith [hp_d_Δ.1])

end TranslatedPointBlowup

/-! ### 2. Row 6 — `z`-Chart Origin Point Blowup -/

section ZChartBlowup

/-- **Row 6 — Immediate Multiplicity Drop in the `z`-Chart**:
if `f ∈ 𝔪^m` is `z`-regular of order `m` (`taylorCoeff f (0, 0, m) ≠ 0`), then in the `z`-chart
of the origin point blowup (`φ u = z' * u'`, `φ v = z' * v'`, `φ z = z'`, `φ f = z'^m * f'`),
`f'` is a **unit** in `S'` (`residue S' f' = ResidueField.map φ (taylorCoeff f (0, 0, m)) ≠ 0`),
so the strict transform misses the `z`-chart origin (multiplicity drops to `0 < m`). -/
theorem pointBlowup_z_isUnit [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = z' * u') (hφv : φ v = z' * v') (hφz : φ z = z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = z' ^ m * f')
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0) :
    IsUnit f' ∧ (1 ≤ m → f' ∉ maximalIdeal S' ^ m) := by
  classical
  let P : MvPolynomial (Fin 3) S := taylorPoly hdim hspan f (m + 1)
  have hdom : ∀ s ∈ P.support, m ≤ s 0 + s 1 + s 2 := fun s hs ↦ by
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp hs; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one (m : ℚ) f).mp
      (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
    rw [monomialWeight_def] at hge
    exact Nat.cast_le.mp (show (m : ℚ) ≤ ((s 0 + s 1 + s 2 : ℕ) : ℚ) by push_cast; linarith)
  let main' : S' := ∑ s ∈ P.support,
    φ (P.coeff s) * (z' ^ (s 0 + s 1 + s 2 - m) * u' ^ s 0 * v' ^ s 1)
  have hφP : φ (eval (paramTuple u v z) P) = z' ^ m * main' := by
    rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      paramTuple_zero, paramTuple_one, paramTuple_two, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, hφu, hφv, hφz, mul_pow, mul_pow]
    have h1 : z' ^ s 0 * u' ^ s 0 * (z' ^ s 1 * v' ^ s 1) * z' ^ s 2 =
        z' ^ (s 0 + s 1 + s 2) * u' ^ s 0 * v' ^ s 1 := by
      rw [pow_add, pow_add]; ring
    have h2 : z' ^ (s 0 + s 1 + s 2) = z' ^ m * z' ^ (s 0 + s 1 + s 2 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (hdom s hs)]
    rw [h1, h2]; ring
  let rem' : S' := f' - main'
  have hrem_mul : z' ^ m * rem' = φ (taylorRemainder hdim hspan f (m + 1)).1 := by
    have h1 := congrArg φ (sub_eval_taylorPoly_eq_remainder hdim hspan f (m + 1))
    rw [map_sub, hf_eq, hφP] at h1
    dsimp only [rem']; linear_combination h1
  have hrem_pow : z' ^ m * rem' ∈ maximalIdeal S' ^ (m + 1) := by
    rw [hrem_mul]
    have hle1 : Ideal.map φ (maximalIdeal S) ≤ maximalIdeal S' := by
      rw [Ideal.map_le_iff_le_comap]; intro x hx
      by_contra hnu; exact (mem_maximalIdeal _).mp hx (isUnit_of_map_unit φ x
        (notMem_maximalIdeal.mp hnu))
    have hle : Ideal.map φ (maximalIdeal S ^ (m + 1)) ≤ maximalIdeal S' ^ (m + 1) := by
      rw [Ideal.map_pow]
      induction (m + 1) with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hle1
    exact hle (Ideal.mem_map_of_mem φ (taylorRemainder hdim hspan f (m + 1)).2)
  have hspan'_z : Ideal.span {z', u', v'} = maximalIdeal S' := by
    rw [← hspan']; congr 1; ext x; simp; tauto
  have hrem_m : rem' ∈ maximalIdeal S' := by
    by_cases hr0 : rem' = 0
    · rw [hr0]; exact zero_mem _
    · obtain ⟨hzm_ne, hzm_ord⟩ := ordMax_pow_param_u' hdim' hspan'_z m
      have hord_mul : m + 1 ≤ ordMax (z' ^ m * rem') :=
        (le_ordMax_iff (mul_ne_zero hzm_ne hr0) (m + 1)).mpr hrem_pow
      rw [ordMax_mul hzm_ne hr0, hzm_ord] at hord_mul
      simpa using (le_ordMax_iff hr0 1).mp (by omega)
  have hs2m_mem : Finsupp.single (2 : Fin 3) m ∈ P.support := by
    rw [mem_support_iff]; dsimp only [P]; rw [coeff_taylorPoly]
    have hdeg : (Finsupp.single (2 : Fin 3) m) 0 + (Finsupp.single (2 : Fin 3) m) 1 +
        (Finsupp.single (2 : Fin 3) m) 2 < m + 1 := by simp
    simp only [hdeg, ↓reduceIte]
    intro h0; have := congrArg (residue S) h0
    rw [residue_residueSection, map_zero] at this; exact hreg this
  have hres_main : residue S' main' =
      ResidueField.map φ (taylorCoeff hdim hspan f (Finsupp.single 2 m)) := by
    dsimp only [main']; rw [map_sum, Finset.sum_eq_single (Finsupp.single 2 m)]
    · have hdeg : (Finsupp.single (2 : Fin 3) m) 0 + (Finsupp.single (2 : Fin 3) m) 1 +
          (Finsupp.single (2 : Fin 3) m) 2 < m + 1 := by simp
      have hsub0 : (Finsupp.single (2 : Fin 3) m) 0 + (Finsupp.single (2 : Fin 3) m) 1 +
          (Finsupp.single (2 : Fin 3) m) 2 - m = 0 := by simp
      rw [hsub0, Finsupp.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        Finsupp.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide),
        pow_zero, pow_zero, pow_zero, mul_one, mul_one, mul_one, ← ResidueField.map_residue φ]
      dsimp only [P]; rw [coeff_taylorPoly]; simp only [hdeg, ↓reduceIte, residue_residueSection]
    · intro s hs hne
      have hdeg_lt : s 0 + s 1 + s 2 < m + 1 := by
        by_contra hge; apply mem_support_iff.mp hs; dsimp only [P]; rw [coeff_taylorPoly]
        simp [hge]
      have hsum_eq : s 0 + s 1 + s 2 = m := by have := hdom s hs; omega
      have h01 : 1 ≤ s 0 + s 1 := by
        by_contra h0; push Not at h0
        apply hne; ext i; fin_cases i
        · simp; omega
        · simp; omega
        · simp; omega
      have hmem_m : z' ^ (s 0 + s 1 + s 2 - m) * u' ^ s 0 * v' ^ s 1 ∈ maximalIdeal S' := by
        rw [← hspan']
        rcases (show 1 ≤ s 0 ∨ 1 ≤ s 1 by omega) with h0 | h1
        · rw [show u' ^ s 0 = u' * u' ^ (s 0 - 1) by rw [← pow_succ', Nat.sub_add_cancel h0],
            show z' ^ (s 0 + s 1 + s 2 - m) * (u' * u' ^ (s 0 - 1)) * v' ^ s 1 =
              (z' ^ (s 0 + s 1 + s 2 - m) * u' ^ (s 0 - 1) * v' ^ s 1) * u' by ring]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · rw [show v' ^ s 1 = v' * v' ^ (s 1 - 1) by rw [← pow_succ', Nat.sub_add_cancel h1],
            show z' ^ (s 0 + s 1 + s 2 - m) * u' ^ s 0 * (v' * v' ^ (s 1 - 1)) =
              (z' ^ (s 0 + s 1 + s 2 - m) * u' ^ s 0 * v' ^ (s 1 - 1)) * v' by ring]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      rw [map_mul, (residue_eq_zero_iff _).mpr hmem_m, mul_zero]
    · intro h; exact absurd hs2m_mem h
  have hres_f' : residue S' f' ≠ 0 := by
    rw [show f' = main' + rem' by dsimp only [rem']; ring, map_add, hres_main,
      (residue_eq_zero_iff _).mpr hrem_m, add_zero]
    intro h0; exact hreg ((ResidueField.map φ).injective (by rwa [map_zero]))
  have hu : IsUnit f' := notMem_maximalIdeal.mp (fun hm ↦ hres_f' ((residue_eq_zero_iff _).mpr hm))
  refine ⟨hu, fun hm1 hpow ↦ ?_⟩
  have hle : maximalIdeal S' ^ m ≤ maximalIdeal S' := by
    simpa [pow_one] using Ideal.pow_le_pow_right (I := maximalIdeal S') hm1
  exact notMem_maximalIdeal.mpr hu (hle hpow)

end ZChartBlowup

/-! ### 3. Well-Founded Hironaka Polyhedron Measure and Termination Theorem -/

section WellFoundedTermination

/-- Integer-scaled `b`-coordinate of the leftmost vertex: `m! * b₁` when `polyhedronPoints` is
nonempty, and `0` otherwise. -/
noncomputable def leftmostBNat [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) : ℕ :=
  match leftmostB hdim hspan f m with
  | ⊤ => 0
  | (b : ℚ) => (b * (m.factorial : ℚ)).num.toNat

/-- Integer-scaled `a`-coordinate of the bottommost vertex: `m! * a₂` when `polyhedronPoints` is
nonempty, and `0` otherwise. -/
noncomputable def bottomANat [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) : ℕ :=
  leftmostBNat hdim (span_swap_uv hspan) f m

/-- Total integer-scaled polyhedron measure `m! * b₁ + m! * a₂ ∈ ℕ`. -/
noncomputable def polyhedronSumMeasure [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) : ℕ :=
  leftmostBNat hdim hspan f m + bottomANat hdim hspan f m

@[simp] theorem bottomANat_def [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    bottomANat hdim hspan f m = leftmostBNat hdim (span_swap_uv hspan) f m := rfl

@[simp] theorem polyhedronSumMeasure_def [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    polyhedronSumMeasure hdim hspan f m =
      leftmostBNat hdim hspan f m + bottomANat hdim hspan f m := rfl

private lemma bottomA_eq_leftmostB_swap' [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    bottomA hdim hspan f m = leftmostB hdim (span_swap_uv hspan) f m := rfl

private lemma bottomB_eq_leftmostA_swap' [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    bottomB hdim hspan f m = leftmostA hdim (span_swap_uv hspan) f m := rfl

theorem leftmostBNat_cast_eq [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) (hne : (polyhedronPoints hdim hspan f m).Nonempty)
    {b : ℚ} (hB : leftmostB hdim hspan f m = (b : WithTop ℚ)) :
    (leftmostBNat hdim hspan f m : ℚ) = b * (m.factorial : ℚ) := by
  obtain ⟨_, b₀, _, _, _, hB₀, _, _, ⟨l, hl⟩⟩ := exists_leftmostVertex hdim hspan f m hne
  have hb_eq : b = b₀ := WithTop.coe_injective (hB.symm.trans hB₀)
  subst hb_eq
  have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmul : b * (m.factorial : ℚ) = (l : ℚ) := by rw [hl]; field_simp [hfac]
  dsimp only [leftmostBNat]; rw [hB]; dsimp only
  rw [hmul, show ((l : ℚ).num) = (l : ℤ) from Rat.num_natCast l, Int.toNat_natCast]

theorem bottomANat_cast_eq [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) (hne : (polyhedronPoints hdim hspan f m).Nonempty)
    {a : ℚ} (hA : bottomA hdim hspan f m = (a : WithTop ℚ)) :
    (bottomANat hdim hspan f m : ℚ) = a * (m.factorial : ℚ) :=
  leftmostBNat_cast_eq hdim (span_swap_uv hspan) f m
    ((nonempty_polyhedronPoints_swap_uv hdim hspan f m).mpr hne) hA

/-- A state in Hironaka's polyhedron resolution algorithm for a fixed multiplicity `m ≥ 1`:
a 3-dimensional regular local ring `S`, regular system of parameters `(u, v, z)`, and a
`z`-regular element `f ∈ 𝔪^m` that is Hironaka-prepared with nonempty polyhedron. -/
structure PolyhedronState (m : ℕ) : Type (u + 1) where
  /-- The 3-dimensional regular local ring at the current point. -/
  ring : Type u
  [commRing : CommRing ring]
  [regLocal : IsRegularLocalRing ring]
  hdim : ringKrullDim ring = 3
  /-- First horizontal regular parameter `u`. -/
  u : ring
  /-- Second horizontal regular parameter `v`. -/
  v : ring
  /-- Vertical Hironaka-prepared regular parameter `z`. -/
  z : ring
  hspan : Ideal.span {u, v, z} = maximalIdeal ring
  /-- The local hypersurface equation `f ∈ 𝔪^m`. -/
  f : ring
  hf_m : f ∈ maximalIdeal ring ^ m
  hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0
  hprep : IsHironakaPrepared hdim hspan f m
  hne : (polyhedronPoints hdim hspan f m).Nonempty

attribute [instance] PolyhedronState.commRing PolyhedronState.regLocal

/-- One permissible blowup chart transition (Rows 1–4) preserving multiplicity `m` and
re-preparing `z' ↦ z''` (`Δ'' ⊆ Δ'`). -/
inductive PermissiblePolyhedronStep {m : ℕ} (hm : 1 ≤ m) :
    PolyhedronState.{u} m → PolyhedronState.{u} m → Prop
  | curveU (s s' : PolyhedronState.{u} m) (φ : s.ring →+* s'.ring) [IsLocalHom φ]
      (hsurj : Function.Surjective (ResidueField.map φ))
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.v) (hφz : φ s.z = s'.u * s'.z)
      (hperm : s.f ∈ Ideal.span ({s.u, s.z} : Set s.ring) ^ m)
      (hf_eq : φ s.f = s'.u ^ m * s'.f) :
      PermissiblePolyhedronStep hm s s'
  | curveV (s s' : PolyhedronState.{u} m) (φ : s.ring →+* s'.ring) [IsLocalHom φ]
      (hsurj : Function.Surjective (ResidueField.map φ))
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.v) (hφz : φ s.z = s'.v * s'.z)
      (hperm : s.f ∈ Ideal.span ({s.v, s.z} : Set s.ring) ^ m)
      (hf_eq : φ s.f = s'.v ^ m * s'.f) :
      PermissiblePolyhedronStep hm s s'
  | pointU (s s' : PolyhedronState.{u} m) (φ : s.ring →+* s'.ring) [IsLocalHom φ]
      (hsurj : Function.Surjective (ResidueField.map φ))
      (z' : s'.ring) (hspan' : Ideal.span {s'.u, s'.v, z'} = maximalIdeal s'.ring)
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.u * s'.v) (hφz : φ s.z = s'.u * z')
      (hf_eq : φ s.f = s'.u ^ m * s'.f)
      (hbot_lt1 : bottomB s.hdim s.hspan s.f m < 1)
      (hsub_Δ : ∀ p, inNewtonPolyhedron s'.u s'.v s'.z s'.f m p →
        inNewtonPolyhedron s'.u s'.v z' s'.f m p) :
      PermissiblePolyhedronStep hm s s'
  | pointV (s s' : PolyhedronState.{u} m) (φ : s.ring →+* s'.ring) [IsLocalHom φ]
      (hsurj : Function.Surjective (ResidueField.map φ))
      (z' : s'.ring) (hspan' : Ideal.span {s'.u, s'.v, z'} = maximalIdeal s'.ring)
      (hφu : φ s.u = s'.v * s'.u) (hφv : φ s.v = s'.v) (hφz : φ s.z = s'.v * z')
      (hf_eq : φ s.f = s'.v ^ m * s'.f)
      (hleft_lt1 : leftmostA s.hdim s.hspan s.f m < 1)
      (hsub_Δ : ∀ p, inNewtonPolyhedron s'.u s'.v s'.z s'.f m p →
        inNewtonPolyhedron s'.u s'.v z' s'.f m p) :
      PermissiblePolyhedronStep hm s s'

/-- Every permissible polyhedron transition (Rows 1–4) strictly decreases BOTH the
lexicographic invariant `(leftmostBNat, bottomANat)` AND the total integer measure
`polyhedronSumMeasure = leftmostBNat + bottomANat`. -/
theorem permissibleStep_measure_lt {m : ℕ} {hm : 1 ≤ m} {s s' : PolyhedronState.{u} m}
    (hstep : PermissiblePolyhedronStep hm s s') :
    polyhedronSumMeasure s'.hdim s'.hspan s'.f m < polyhedronSumMeasure s.hdim s.hspan s.f m ∧
    Prod.Lex (· < ·) (· < ·)
      (leftmostBNat s'.hdim s'.hspan s'.f m, bottomANat s'.hdim s'.hspan s'.f m)
      (leftmostBNat s.hdim s.hspan s.f m, bottomANat s.hdim s.hspan s.f m) := by
  have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  obtain ⟨a, b, _, _, hA, hB, _, _, _⟩ := exists_leftmostVertex s.hdim s.hspan s.f m s.hne
  obtain ⟨a', b', _, _, hA', hB', _, _, _⟩ := exists_leftmostVertex s'.hdim s'.hspan s'.f m s'.hne
  obtain ⟨b₀, a₀, _, _, hbotB, hbotA, _, _, _⟩ :=
    exists_leftmostVertex s.hdim (span_swap_uv s.hspan) s.f m
      ((nonempty_polyhedronPoints_swap_uv s.hdim s.hspan s.f m).mpr s.hne)
  obtain ⟨b₀', a₀', _, _, hbotB', hbotA', _, _, _⟩ :=
    exists_leftmostVertex s'.hdim (span_swap_uv s'.hspan) s'.f m
      ((nonempty_polyhedronPoints_swap_uv s'.hdim s'.hspan s'.f m).mpr s'.hne)
  have hNb := leftmostBNat_cast_eq s.hdim s.hspan s.f m s.hne hB
  have hNb' := leftmostBNat_cast_eq s'.hdim s'.hspan s'.f m s'.hne hB'
  have hNa := bottomANat_cast_eq s.hdim s.hspan s.f m s.hne hbotA
  have hNa' := bottomANat_cast_eq s'.hdim s'.hspan s'.f m s'.hne hbotA'
  cases hstep with
  | curveU φ _ hφu hφv hφz hperm hf_eq =>
    have h := curveBlowup_u_leftmostVertex s.hdim s'.hdim s.hspan s'.hspan φ
      hφu hφv hφz hperm hf_eq
    have hb_eq : b' = b := WithTop.coe_injective (by rw [← hB', h.2.1, hB])
    have ha_eq : a₀' + 1 = a₀ := WithTop.coe_injective (by
      have h1 := h.2.2.2.1
      rw [bottomA_eq_leftmostB_swap', bottomA_eq_leftmostB_swap', hbotA', hbotA] at h1; exact h1)
    have hNb_eq : leftmostBNat s'.hdim s'.hspan s'.f m = leftmostBNat s.hdim s.hspan s.f m :=
      Nat.cast_injective (by rw [hNb', hNb, hb_eq])
    have hNa_lt : bottomANat s'.hdim s'.hspan s'.f m < bottomANat s.hdim s.hspan s.f m :=
      Nat.cast_lt.mp (by rw [hNa', hNa]; nlinarith)
    refine ⟨by simp only [polyhedronSumMeasure_def]; omega, ?_⟩
    rw [hNb_eq]; exact Prod.Lex.right _ hNa_lt
  | curveV φ _ hφu hφv hφz hperm hf_eq =>
    have h := curveBlowup_v_leftmostVertex s.hdim s'.hdim s.hspan s'.hspan φ
      hφu hφv hφz hperm hf_eq
    have hb_eq : b' + 1 = b := WithTop.coe_injective (by
      have h1 := h.2.1; rw [hB', hB] at h1; exact h1)
    have ha_eq : a₀' = a₀ := WithTop.coe_injective (by
      have h1 := h.2.2.2.1
      rw [bottomA_eq_leftmostB_swap', bottomA_eq_leftmostB_swap', hbotA', hbotA] at h1; exact h1)
    have hNb_lt : leftmostBNat s'.hdim s'.hspan s'.f m < leftmostBNat s.hdim s.hspan s.f m :=
      Nat.cast_lt.mp (by rw [hNb', hNb]; nlinarith)
    have hNa_eq : bottomANat s'.hdim s'.hspan s'.f m = bottomANat s.hdim s.hspan s.f m :=
      Nat.cast_injective (by rw [hNa', hNa, ha_eq])
    refine ⟨by simp only [polyhedronSumMeasure_def]; omega, Prod.Lex.left _ _ hNb_lt⟩
  | pointU φ hsurj z' hspan' hφu hφv hφz hf_eq hbot_lt1 hsub_Δ =>
    have h := pointBlowup_u_prepared_drop s.hdim s'.hdim s.hspan hspan' s'.hspan φ hsurj hm
      hφu hφv hφz s.hf_m s'.hf_m hf_eq s.hprep s.hreg hsub_Δ
    have hb_le : b' ≤ b := WithTop.coe_le_coe.mp (by rw [← hB', ← hB]; exact h.1.2.2)
    have hbot := h.2 hbot_lt1
    have hb₀_lt1 : b₀ < 1 := WithTop.coe_lt_coe.mp (by
      rw [bottomB_eq_leftmostA_swap'] at hbot_lt1; rwa [hbotB] at hbot_lt1)
    have ha₀_eq : a₀' + 1 = a₀ + b₀ := WithTop.coe_injective (by
      have h1 := hbot.2
      rw [bottomA_eq_leftmostB_swap', bottomA_eq_leftmostB_swap', bottomB_eq_leftmostA_swap',
        hbotA', hbotA, hbotB] at h1; exact h1)
    have hNb_le : leftmostBNat s'.hdim s'.hspan s'.f m ≤ leftmostBNat s.hdim s.hspan s.f m :=
      Nat.cast_le.mp (by rw [hNb', hNb]; nlinarith)
    have hNa_lt : bottomANat s'.hdim s'.hspan s'.f m < bottomANat s.hdim s.hspan s.f m :=
      Nat.cast_lt.mp (by rw [hNa', hNa]; nlinarith)
    refine ⟨by simp only [polyhedronSumMeasure_def]; omega, ?_⟩
    rcases lt_or_eq_of_le hNb_le with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ hNa_lt
  | pointV φ hsurj z' hspan' hφu hφv hφz hf_eq hleft_lt1 hsub_Δ =>
    have h := pointBlowup_v_prepared_drop s.hdim s'.hdim s.hspan hspan' s'.hspan φ hsurj hm
      hφu hφv hφz s.hf_m s'.hf_m hf_eq s.hprep s.hreg hsub_Δ
    have ha_le : a₀' ≤ a₀ := WithTop.coe_le_coe.mp (by
      have h1 := h.1.2
      rw [bottomA_eq_leftmostB_swap', bottomA_eq_leftmostB_swap', hbotA', hbotA] at h1; exact h1)
    have hleft := h.2 hleft_lt1
    have ha_lt1 : a < 1 := WithTop.coe_lt_coe.mp (by rwa [hA] at hleft_lt1)
    have hb_eq : b' + 1 = a + b := WithTop.coe_injective (by
      have h1 := hleft.2; rw [hB', hA, hB] at h1; exact h1)
    have hNb_lt : leftmostBNat s'.hdim s'.hspan s'.f m < leftmostBNat s.hdim s.hspan s.f m :=
      Nat.cast_lt.mp (by rw [hNb', hNb]; nlinarith)
    have hNa_le : bottomANat s'.hdim s'.hspan s'.f m ≤ bottomANat s.hdim s.hspan s.f m :=
      Nat.cast_le.mp (by rw [hNa', hNa]; nlinarith)
    exact ⟨by simp only [polyhedronSumMeasure_def]; omega, Prod.Lex.left _ _ hNb_lt⟩

/-- **Well-Founded Termination Theorem for Hironaka's Polyhedron Game**:
there is NO infinite sequence of permissible curve/origin blowups (Rows 1–4) with Hironaka
re-preparation preserving a fixed multiplicity `m ≥ 1`. Every chain must terminate in finitely
many steps (either the multiplicity strictly drops below `m`, or the polyhedron becomes empty
so `f ∈ ⟨z⟩^m`, or the strict transform exits to a translated chart). -/
theorem no_infinite_permissible_polyhedron_chain {m : ℕ} (hm : 1 ≤ m)
    (seq : ℕ → PolyhedronState.{u} m) :
    ¬ ∀ k : ℕ, PermissiblePolyhedronStep hm (seq k) (seq (k + 1)) := by
  intro hall
  let M : ℕ → ℕ := fun k ↦ polyhedronSumMeasure (seq k).hdim (seq k).hspan (seq k).f m
  have hdec : ∀ k : ℕ, M (k + 1) < M k := fun k ↦ (permissibleStep_measure_lt (hall k)).1
  have hbound : ∀ k : ℕ, M k + k ≤ M 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have := hdec k; omega
  have := hbound (M 0 + 1); omega

end WellFoundedTermination

end AlgebraicGeometry
