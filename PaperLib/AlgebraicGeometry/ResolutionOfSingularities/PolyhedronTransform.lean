module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CharacteristicPolyhedron

/-!
# Blowup Transformation Laws for Hironaka's Characteristic Polyhedron

This module proves the exact local transformation laws of Hironaka's weighted filtration,
Newton polyhedron `Δ(f; u, v; z)`, and `δ`-invariant under the two fundamental permissible
blowups of 3-dimensional regular local rings over arbitrary fields:

1. **Transformation T1 — Point Blowup (`u`-chart)**:
   `φ u = u'`, `φ v = u' * v'`, `φ z = u' * z'`, `φ f = u'^m * f'`:
   - `pointBlowup_mem_weightedIdeal_iff` & `pointBlowup_mem_weightedIdealGT_iff`
   - `pointBlowup_inNewtonPolyhedron` (pushforward `(a, b) ↦ (a + b - 1, b)`)
   - `pointBlowup_ordMax_lt_of_not_mem` (multiplicity drop when `f ∉ weightedIdeal u v z (1/2) 1 m`)

2. **Transformation T2 — Permissible Curve Blowup along `V(u, z)`**:
   - `u`-chart (`φ u = u'`, `φ v = v'`, `φ z = u' * z'`, `φ f = u'^m * f'`):
     - `curveBlowup_mem_weightedIdeal_iff` & `curveBlowup_mem_weightedIdealGT_iff`
     - `curveBlowup_inNewtonPolyhedron_iff` (exact horizontal shift `(a - 1, b) ∈ Δ' ↔ (a, b) ∈ Δ`)
     - `curveBlowup_deltaInv_add_one` (**`deltaInv f' + 1 = deltaInv f`**)
     - `curveBlowup_ordMax_lt_of_deltaInv_lt_two` (multiplicity drop when `deltaInv < 2`)
   - `z`-chart (`φ u = z' * u'`, `φ v = v'`, `φ z = z'`, `φ f = z'^m * f'`):
     - `curveBlowup_zChart_isUnit` (`f'` is a unit whenever `f` is `z`-regular of order `m`)
-/

universe u

namespace AlgebraicGeometry

open IsLocalRing MvPolynomial

public section

section BlowupTransform

variable {S S' : Type u} [CommRing S] [CommRing S']

private lemma exists_min_weight_lt [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {r : ℚ} {f : S}
    (hf : f ∉ weightedIdeal u v z α β r) :
    ∃ r₀ : ℚ, r₀ < r ∧ f ∈ weightedIdeal u v z α β r₀ ∧ f ∉ weightedIdealGT u v z α β r₀ := by
  classical
  have hnot := mt (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r f).mpr hf
  push Not at hnot
  obtain ⟨s₀, hcs₀, hlt₀⟩ := hnot
  obtain ⟨N, hN⟩ := span_pow_le_weightedIdeal u v z hα hβ r
  rw [hspan] at hN
  have hdeg_lt (s : Fin 3 →₀ ℕ) (hlt : monomialWeight α β s < r) : s 0 + s 1 + s 2 < N := by
    by_contra hge
    have hmem : u ^ s 0 * v ^ s 1 * z ^ s 2 ∈ weightedIdeal u v z α β r := by
      apply hN
      have hpow : u ^ s 0 * v ^ s 1 * z ^ s 2 ∈ maximalIdeal S ^ (s 0 + s 1 + s 2) := by
        rw [← hspan, pow_add, pow_add]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
      exact Ideal.pow_le_pow_right (not_lt.mp hge) hpow
    have hge_r := (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r _).mp hmem s
      (taylorCoeff_monomial_ne_zero hdim hspan s)
    linarith
  let Sfin : Finset (Fin 3 →₀ ℕ) :=
    (taylorPoly hdim hspan f N).support.filter (fun s ↦ monomialWeight α β s < r)
  have hs₀_mem : s₀ ∈ Sfin := by
    refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr ?_, hlt₀⟩
    rw [coeff_taylorPoly]; simp only [hdeg_lt s₀ hlt₀, ↓reduceIte]
    intro h0; have := congrArg (residue S) h0; rw [residue_residueSection, map_zero] at this
    exact hcs₀ this
  obtain ⟨s_min, hs_min, hmin⟩ := Sfin.exists_min_image (monomialWeight α β) ⟨s₀, hs₀_mem⟩
  have hcs_min : taylorCoeff hdim hspan f s_min ≠ 0 := fun h0 ↦ by
    have hmem := (Finset.mem_filter.mp hs_min).1
    apply mem_support_iff.mp hmem; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
  refine ⟨monomialWeight α β s_min, (Finset.mem_filter.mp hs_min).2, ?_, ?_⟩
  · rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ _ f]
    intro s hcs
    by_cases hlt : monomialWeight α β s < r
    · apply hmin s
      refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr ?_, hlt⟩
      rw [coeff_taylorPoly]; simp only [hdeg_lt s hlt, ↓reduceIte]
      intro h0; have := congrArg (residue S) h0; rw [residue_residueSection, map_zero] at this
      exact hcs this
    · exact ((Finset.mem_filter.mp hs_min).2.trans_le (not_lt.mp hlt)).le
  · intro hgt
    exact lt_irrefl _ ((mem_weightedIdealGT_iff_taylorCoeff hdim hspan hα hβ _ f).mp hgt s_min
      hcs_min)

private lemma ordMax_param_zero [IsRegularLocalRing S'] (hdim' : ringKrullDim S' = 3)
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

/-- Unified monomial-shift engine for both point blowups (`e = 1`) and curve blowups (`e = 0`). -/
private lemma blowup_weighted_shift [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (e m : ℕ)
    (hφu : φ u = u') (hφv : φ v = u' ^ e * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf_eq : φ f = u' ^ m * f')
    (hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2)
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β') :
    let α : ℚ := α' / (1 + α')
    let β : ℚ := ((e : ℚ) * α' + β') / (1 + α')
    ∀ r : ℚ,
      (f ∈ weightedIdeal u v z α β r →
        f' ∈ weightedIdeal u' v' z' α' β' ((1 + α') * r - (m : ℚ) * α') ∧
        (f ∈ weightedIdealGT u v z α β r ↔
          f' ∈ weightedIdealGT u' v' z' α' β' ((1 + α') * r - (m : ℚ) * α'))) := by
  intro α β r hf
  classical
  have h1a : (0 : ℚ) < 1 + α' := by linarith
  have hα : 0 < α := div_pos hα' h1a
  have hβ : 0 < β := div_pos (by positivity) h1a
  set r' : ℚ := (1 + α') * r - (m : ℚ) * α'
  have hshift_wt (s : Fin 3 →₀ ℕ) (hs : m ≤ s 0 + e * s 1 + s 2) :
      ((s 0 + e * s 1 + s 2 - m : ℕ) : ℚ) * α' + (s 1 : ℚ) * β' + (s 2 : ℚ) =
        (1 + α') * monomialWeight α β s - (m : ℚ) * α' := by
    rw [Nat.cast_sub hs]; push_cast
    rw [monomialWeight_def]; dsimp only [α, β]
    field_simp; ring
  obtain ⟨hu'_ne, hu'_ord⟩ := ordMax_param_zero hdim' hspan'
  have hφ_mon (s : Fin 3 →₀ ℕ) (hs : m ≤ s 0 + e * s 1 + s 2) :
      φ (u ^ s 0 * v ^ s 1 * z ^ s 2) =
        u' ^ m * (u' ^ (s 0 + e * s 1 + s 2 - m) * v' ^ s 1 * z' ^ s 2) := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, hφu, hφv, hφz, mul_pow, mul_pow, ← pow_mul]
    have hexp : m + (s 0 + e * s 1 + s 2 - m) = s 0 + e * s 1 + s 2 := Nat.add_sub_cancel' hs
    calc u' ^ s 0 * (u' ^ (e * s 1) * v' ^ s 1) * (u' ^ s 2 * z' ^ s 2)
        = u' ^ (s 0 + e * s 1 + s 2) * v' ^ s 1 * z' ^ s 2 := by
          rw [pow_add, pow_add]; ring
      _ = u' ^ (m + (s 0 + e * s 1 + s 2 - m)) * v' ^ s 1 * z' ^ s 2 := by rw [hexp]
      _ = u' ^ m * (u' ^ (s 0 + e * s 1 + s 2 - m) * v' ^ s 1 * z' ^ s 2) := by
          rw [pow_add]; ring
  obtain ⟨N₀, hN₀⟩ := span_pow_le_weightedIdealGT u' v' z' hα' hβ' r'
  rw [hspan'] at hN₀
  let N : ℕ := m + N₀
  have hrem_div : ∃ rem' : S', φ (taylorRemainder hdim hspan f N).1 = u' ^ m * rem' ∧
      rem' ∈ weightedIdealGT u' v' z' α' β' r' := by
    have hpoly_div : ∃ p' : S',
        φ (eval (paramTuple u v z) (taylorPoly hdim hspan f N)) = u' ^ m * p' := by
      rw [(taylorPoly hdim hspan f N).as_sum, map_sum, map_sum]
      refine ⟨∑ s ∈ (taylorPoly hdim hspan f N).support,
        φ ((taylorPoly hdim hspan f N).coeff s) *
          (u' ^ (s 0 + e * s 1 + s 2 - m) * v' ^ s 1 * z' ^ s 2), ?_⟩
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp hs; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        map_mul, paramTuple_zero, paramTuple_one, paramTuple_two, hφ_mon s (hdom s hcs)]
      ring
    obtain ⟨p', hp'⟩ := hpoly_div
    have hrem_eq : φ (taylorRemainder hdim hspan f N).1 = u' ^ m * (f' - p') := by
      have hsub := sub_eval_taylorPoly_eq_remainder hdim hspan f N
      have hφsub := congrArg φ hsub
      rw [map_sub, hf_eq, hp'] at hφsub
      linear_combination -hφsub
    refine ⟨f' - p', hrem_eq, hN₀ ?_⟩
    by_cases hfp : f' - p' = 0
    · rw [hfp]; exact zero_mem _
    · have hmap_pow : φ (taylorRemainder hdim hspan f N).1 ∈ maximalIdeal S' ^ N := by
        have h1 : Ideal.map φ (maximalIdeal S) ≤ maximalIdeal S' :=
          Ideal.map_le_iff_le_comap.mpr fun x hx ↦
            (mem_maximalIdeal _).mpr fun hu ↦
              (mem_maximalIdeal _).mp hx (IsLocalHom.map_nonunit x hu)
        have h2 := Ideal.mem_map_of_mem φ (taylorRemainder hdim hspan f N).2
        rw [Ideal.map_pow] at h2
        exact pow_le_pow_left' h1 N h2
      rw [hrem_eq] at hmap_pow
      have hord_le : N ≤ ordMax (u' ^ m * (f' - p')) :=
        (le_ordMax_iff (mul_ne_zero (pow_ne_zero m hu'_ne) hfp) N).mpr hmap_pow
      have hpow_ord : ∀ k : ℕ, ordMax (u' ^ k) = k := fun k ↦ by
        induction k with
        | zero =>
          rw [pow_zero]; exact (ordMax_eq_iff one_ne_zero 0).mpr
            ⟨by simp, fun h1 ↦ (IsLocalRing.maximalIdeal.isMaximal S').ne_top
              ((Ideal.eq_top_iff_one _).mpr (by rwa [pow_one] at h1))⟩
        | succ k ih =>
          rw [pow_succ, ordMax_mul (pow_ne_zero k hu'_ne) hu'_ne, ih, hu'_ord]
      rw [ordMax_mul (pow_ne_zero m hu'_ne) hfp, hpow_ord] at hord_le
      exact (le_ordMax_iff hfp N₀).mp (by omega)
  obtain ⟨rem', hrem_eq, hrem_gt⟩ := hrem_div
  let P := taylorPoly hdim hspan f N
  let sh (s : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![s 0 + e * s 1 + s 2 - m, s 1, s 2]
  have hsh0 (s : Fin 3 →₀ ℕ) : sh s 0 = s 0 + e * s 1 + s 2 - m := rfl
  have hsh1 (s : Fin 3 →₀ ℕ) : sh s 1 = s 1 := rfl
  have hsh2 (s : Fin 3 →₀ ℕ) : sh s 2 = s 2 := rfl
  let F' : MvPolynomial (Fin 3) S' :=
    ∑ s ∈ P.support.filter (fun s ↦ monomialWeight α β s = r), monomial (sh s) (φ (P.coeff s))
  let R' : S' :=
    ∑ s ∈ P.support.filter (fun s ↦ monomialWeight α β s ≠ r),
      φ (P.coeff s) * (u' ^ (s 0 + e * s 1 + s 2 - m) * v' ^ s 1 * z' ^ s 2)
  have hf'_decomp : f' = eval (paramTuple u' v' z') F' + R' + rem' := by
    have hsub := sub_eval_taylorPoly_eq_remainder hdim hspan f N
    have hφsub := congrArg φ hsub
    rw [map_sub, hf_eq, hrem_eq] at hφsub
    have hP_eval : φ (eval (paramTuple u v z) P) =
        u' ^ m * (eval (paramTuple u' v' z') F' + R') := by
      conv_lhs => rw [P.as_sum, map_sum, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not P.support (fun s ↦ monomialWeight α β s = r),
        mul_add]
      congr 1
      · dsimp only [F']; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
          apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
          rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
        rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three,
          map_mul]
        simp only [paramTuple_zero, paramTuple_one, paramTuple_two, hsh0, hsh1, hsh2]
        rw [hφ_mon s (hdom s hcs)]; ring
      · dsimp only [R']; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
          apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
          rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          map_mul, paramTuple_zero, paramTuple_one, paramTuple_two, hφ_mon s (hdom s hcs)]
        ring
    rw [hP_eval] at hφsub
    have hmul : u' ^ m * (f' - (eval (paramTuple u' v' z') F' + R' + rem')) = 0 := by
      linear_combination hφsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hu'_ne))
  have hR'_gt : R' ∈ weightedIdealGT u' v' z' α' β' r' := by
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
      rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    have hge : r ≤ monomialWeight α β s :=
      (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r f).mp hf s hcs
    have hgt : r < monomialWeight α β s := lt_of_le_of_ne hge (Ne.symm (Finset.mem_filter.mp hs).2)
    refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u' v' z' ?_)
    rw [hshift_wt s (hdom s hcs)]; dsimp only [r']; nlinarith
  have hF'_hom : IsWeightedHomogeneous3 α' β' r' F' := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := Finset.mem_biUnion.mp (support_sum ht)
    rw [mem_support_iff, coeff_monomial] at hst
    split_ifs at hst with hts
    · subst hts
      have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
        rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      rw [monomialWeight_def]
      rw [hsh0, hsh1, hsh2, hshift_wt s (hdom s hcs), (Finset.mem_filter.mp hs).2]
    · exact absurd rfl hst
  have hF'_mem : eval (paramTuple u' v' z') F' ∈ weightedIdeal u' v' z' α' β' r' := by
    rw [F'.as_sum, map_sum]; refine Ideal.sum_mem _ fun t ht ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
    exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdeal u' v' z' (hF'_hom t ht).ge)
  have hf'_mem : f' ∈ weightedIdeal u' v' z' α' β' r' := by
    rw [hf'_decomp]
    exact add_mem (add_mem hF'_mem (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hR'_gt))
      (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hrem_gt)
  have hwin' : weightedInitialForm hdim' hspan' hα' hβ' r' hf'_mem =
      MvPolynomial.map (residue S') F' :=
    weightedInitialForm_eq_of_sub_mem hdim' hspan' hα' hβ' r' hf'_mem hF'_hom
      (by rw [hf'_decomp, show eval (paramTuple u' v' z') F' + R' + rem' -
        eval (paramTuple u' v' z') F' = R' + rem' by ring]; exact add_mem hR'_gt hrem_gt)
  refine ⟨hf'_mem, ?_⟩
  rw [← weightedInitialForm_eq_zero_iff hdim hspan hα hβ r hf,
    ← weightedInitialForm_eq_zero_iff hdim' hspan' hα' hβ' r' hf'_mem, hwin']
  have hshift_inj (s₁ s₂ : Fin 3 →₀ ℕ) (h1 : m ≤ s₁ 0 + e * s₁ 1 + s₁ 2)
      (h2 : m ≤ s₂ 0 + e * s₂ 1 + s₂ 2) (heq : sh s₁ = sh s₂) : s₁ = s₂ := by
    have hc0 : s₁ 0 + e * s₁ 1 + s₁ 2 - m = s₂ 0 + e * s₂ 1 + s₂ 2 - m := by
      have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 0) heq; rwa [hsh0, hsh0] at this
    have hc1 : s₁ 1 = s₂ 1 := by
      have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 1) heq; rwa [hsh1, hsh1] at this
    have hc2 : s₁ 2 = s₂ 2 := by
      have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) heq; rwa [hsh2, hsh2] at this
    have h0' : s₁ 0 = s₂ 0 := by rw [hc1, hc2] at hc0 h1; omega
    ext i; fin_cases i
    · exact h0'
    · exact hc1
    · exact hc2
  have hmap_coeff (s : Fin 3 →₀ ℕ) (hs : s ∈ P.support.filter (fun s ↦ monomialWeight α β s = r)) :
      (MvPolynomial.map (residue S') F').coeff (sh s) = residue S' (φ (P.coeff s)) := by
    have hcs_ne : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ by
      apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
      rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
    rw [coeff_map]; dsimp only [F']; rw [coeff_sum]
    rw [Finset.sum_eq_single s
      (fun t ht hts ↦ by
        have hct_ne : taylorCoeff hdim hspan f t ≠ 0 := fun h0 ↦ by
          apply mem_support_iff.mp (Finset.mem_filter.mp ht).1
          rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
        rw [coeff_monomial]; split_ifs with heq
        · exact absurd (hshift_inj t s (hdom t hct_ne) (hdom s hcs_ne) heq) hts
        · rfl)
      (fun h ↦ absurd hs h), coeff_monomial]
    simp only [↓reduceIte]
  constructor
  · intro h0
    ext t; change (MvPolynomial.map (residue S') F').coeff t = 0
    rw [coeff_map]; dsimp only [F']; rw [coeff_sum]
    rw [Finset.sum_eq_zero fun s hs ↦ ?_, map_zero]
    have hcs : taylorCoeff hdim hspan f s = 0 := by
      have hc := congrArg (fun q ↦ q.coeff s) h0
      rw [coeff_weightedInitialForm] at hc
      simpa [(Finset.mem_filter.mp hs).2] using hc
    exfalso; apply mem_support_iff.mp (Finset.mem_filter.mp hs).1
    rw [coeff_taylorPoly]; split_ifs <;> simp [hcs]
  · intro h0
    ext s; change (weightedInitialForm hdim hspan hα hβ r hf).coeff s = 0
    rw [coeff_weightedInitialForm]
    split_ifs with hws
    · by_contra hcs
      have hsN : s 0 + s 1 + s 2 < N := by
        by_contra hge
        have hs'_ge : N₀ ≤ sh s 0 + sh s 1 + sh s 2 := by
          rw [hsh0, hsh1, hsh2]; have := hdom s hcs; omega
        have hmem : u' ^ (sh s 0) * v' ^ (sh s 1) * z' ^ (sh s 2) ∈
            weightedIdealGT u' v' z' α' β' r' := by
          apply hN₀
          have hpow : u' ^ (sh s 0) * v' ^ (sh s 1) * z' ^ (sh s 2) ∈
              maximalIdeal S' ^ (sh s 0 + sh s 1 + sh s 2) := by
            rw [← hspan', pow_add, pow_add]
            exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
              (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
              (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))
              (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
          exact Ideal.pow_le_pow_right hs'_ge hpow
        have hgt := (mem_weightedIdealGT_iff_taylorCoeff hdim' hspan' hα' hβ' r' _).mp hmem (sh s)
          (taylorCoeff_monomial_ne_zero hdim' hspan' (sh s))
        have hws' : monomialWeight α' β' (sh s) = r' := by
          rw [monomialWeight_def]; rw [hsh0, hsh1, hsh2, hshift_wt s (hdom s hcs), hws]
        linarith
      have hs_mem : s ∈ P.support.filter (fun s ↦ monomialWeight α β s = r) := by
        refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr ?_, hws⟩
        dsimp only [P]; rw [coeff_taylorPoly]; simp only [hsN, ↓reduceIte]
        intro hc0; have := congrArg (residue S) hc0; rw [residue_residueSection, map_zero] at this
        exact hcs this
      have hmap0 : (MvPolynomial.map (residue S') F').coeff (sh s) = 0 := by
        simpa using congrArg (fun q ↦ q.coeff (sh s)) h0
      rw [hmap_coeff s hs_mem] at hmap0
      have hmem' : φ (P.coeff s) ∈ maximalIdeal S' :=
        Ideal.Quotient.eq_zero_iff_mem.mp hmap0
      have hnu : ¬ IsUnit (P.coeff s) := fun hu ↦
        (mem_maximalIdeal _).mp hmem' (hu.map φ)
      have hres0 : residue S (P.coeff s) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal _).mpr hnu)
      dsimp only [P] at hres0
      rw [coeff_taylorPoly] at hres0
      simp only [hsN, ↓reduceIte, residue_residueSection] at hres0
      exact hcs hres0
    · rfl

private lemma blowup_mem_weightedIdeal_iff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (e m : ℕ)
    (hφu : φ u = u') (hφv : φ v = u' ^ e * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf_eq : φ f = u' ^ m * f')
    (hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2)
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β') (r : ℚ) :
    let α : ℚ := α' / (1 + α')
    let β : ℚ := ((e : ℚ) * α' + β') / (1 + α')
    f ∈ weightedIdeal u v z α β r ↔
      f' ∈ weightedIdeal u' v' z' α' β' ((1 + α') * r - (m : ℚ) * α') := by
  intro α β
  have hα : 0 < α := div_pos hα' (by linarith)
  have hβ : 0 < β := div_pos (by positivity) (by linarith)
  constructor
  · exact fun hf ↦ (blowup_weighted_shift hdim hdim' hspan hspan' φ e m hφu hφv hφz hf_eq hdom
      hα' hβ' r hf).1
  · intro hf'
    by_contra hf_not
    obtain ⟨r₀, hr₀_lt, hf₀, hf₀_not_gt⟩ :=
      exists_min_weight_lt hdim hspan hα hβ hf_not
    have hshift := blowup_weighted_shift hdim hdim' hspan hspan' φ e m hφu hφv hφz hf_eq hdom
      hα' hβ' r₀ hf₀
    have hlt' : (1 + α') * r₀ - (m : ℚ) * α' < (1 + α') * r - (m : ℚ) * α' := by nlinarith
    have hf'_gt : f' ∈ weightedIdealGT u' v' z' α' β' ((1 + α') * r₀ - (m : ℚ) * α') :=
      weightedIdeal_le_weightedIdealGT_of_lt u' v' z' α' β' hlt' hf'
    exact hf₀_not_gt (hshift.2.mpr hf'_gt)

private lemma blowup_mem_weightedIdealGT_iff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] (e m : ℕ)
    (hφu : φ u = u') (hφv : φ v = u' ^ e * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf_eq : φ f = u' ^ m * f')
    (hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + e * s 1 + s 2)
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β') (r : ℚ) :
    let α : ℚ := α' / (1 + α')
    let β : ℚ := ((e : ℚ) * α' + β') / (1 + α')
    f ∈ weightedIdealGT u v z α β r ↔
      f' ∈ weightedIdealGT u' v' z' α' β' ((1 + α') * r - (m : ℚ) * α') := by
  intro α β
  constructor
  · intro hgt
    have hf := weightedIdealGT_le_weightedIdeal u v z α β r hgt
    exact (blowup_weighted_shift hdim hdim' hspan hspan' φ e m hφu hφv hφz hf_eq hdom
      hα' hβ' r hf).2.mp hgt
  · intro hgt'
    have hf' := weightedIdealGT_le_weightedIdeal u' v' z' α' β' _ hgt'
    have hf := (blowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ e m hφu hφv hφz hf_eq hdom
      hα' hβ' r).mpr hf'
    exact (blowup_weighted_shift hdim hdim' hspan hspan' φ e m hφu hφv hφz hf_eq hdom
      hα' hβ' r hf).2.mpr hgt'

/-- **Blowup Transformation Law T1 (Point Blowup, `u`-chart)**:
For `φ : S →+* S'` local with `φ u = u'`, `φ v = u' * v'`, `φ z = u' * z'`, `f ∈ 𝔪^m`, and
strict transform `φ f = u'^m * f'`, we have the exact weighted-ideal equivalence for `α', β' > 0`.
-/
theorem pointBlowup_mem_weightedIdeal_iff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β') :
    f ∈ weightedIdeal u v z (α' / (1 + α')) ((α' + β') / (1 + α')) m ↔
      f' ∈ weightedIdeal u' v' z' α' β' m := by
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + 1 * s 1 + s 2 := by
    intro s hcs
    have hmw := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one (m : ℚ) f).mp
      (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
    have hq : (m : ℚ) ≤ ((s 0 + 1 * s 1 + s 2 : ℕ) : ℚ) := by
      rw [monomialWeight_def] at hmw; push_cast; linarith
    exact Nat.cast_le.mp hq
  have h := blowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ 1 m hφu (by simpa using hφv)
    hφz hf_eq hdom hα' hβ' (m : ℚ)
  have hr : (1 + α') * (m : ℚ) - (m : ℚ) * α' = (m : ℚ) := by ring
  simpa [hr] using h

theorem pointBlowup_mem_weightedIdealGT_iff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β') :
    f ∈ weightedIdealGT u v z (α' / (1 + α')) ((α' + β') / (1 + α')) m ↔
      f' ∈ weightedIdealGT u' v' z' α' β' m := by
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + 1 * s 1 + s 2 := by
    intro s hcs
    have hmw := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one (m : ℚ) f).mp
      (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
    have hq : (m : ℚ) ≤ ((s 0 + 1 * s 1 + s 2 : ℕ) : ℚ) := by
      rw [monomialWeight_def] at hmw; push_cast; linarith
    exact Nat.cast_le.mp hq
  have h := blowup_mem_weightedIdealGT_iff hdim hdim' hspan hspan' φ 1 m hφu (by simpa using hφv)
    hφz hf_eq hdom hα' hβ' (m : ℚ)
  have hr : (1 + α') * (m : ℚ) - (m : ℚ) * α' = (m : ℚ) := by ring
  simpa [hr] using h

/-- **Newton Polyhedron Pushforward under Point Blowup T1**:
The affine map `(a, b) ↦ (a + b - 1, b)` sends `Δ(f; u, v; z)` into `Δ(f'; u', v'; z')`. -/
theorem pointBlowup_inNewtonPolyhedron [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    {p : ℚ × ℚ} (hp : inNewtonPolyhedron u v z f m p) :
    inNewtonPolyhedron u' v' z' f' m (p.1 + p.2 - 1, p.2) := by
  have hsum : 1 ≤ p.1 + p.2 := one_le_add_of_inNewtonPolyhedron hspan hf hp
  refine ⟨by linarith, hp.2.1, fun α' β' hα' hβ' hf' ↦ ?_⟩
  have h1a : (0 : ℚ) < 1 + α' := by linarith
  have hα : 0 < α' / (1 + α') := div_pos hα' h1a
  have hβ : 0 < (α' + β') / (1 + α') := div_pos (by linarith) h1a
  have hf_w := (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
    hα' hβ').mpr hf'
  have h1 := hp.2.2 _ _ hα hβ hf_w
  have h2 : 1 + α' ≤ p.1 * α' + p.2 * (α' + β') := by
    have := mul_le_mul_of_nonneg_right h1 h1a.le
    have hmul : (p.1 * (α' / (1 + α')) + p.2 * ((α' + β') / (1 + α'))) * (1 + α') =
        p.1 * α' + p.2 * (α' + β') := by field_simp
    linarith
  linarith

/-- **Point Blowup Multiplicity-Drop Criterion**: if `f ∉ weightedIdeal u v z (1/2) 1 m`
(equivalently, some support point `(a, b)` satisfies `a + 2b < 2`), then `ordMax f' < m`. -/
theorem pointBlowup_ordMax_lt_of_not_mem [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    (hf'0 : f' ≠ 0) (hnot : f ∉ weightedIdeal u v z (1 / 2) 1 m) :
    ordMax f' < m := by
  by_contra hge
  have hf'm : f' ∈ maximalIdeal S' ^ m := (le_ordMax_iff hf'0 m).mp (not_lt.mp hge)
  rw [← hspan', ← weightedIdeal_one_one_eq_pow] at hf'm
  have h1 := (pointBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
    zero_lt_one zero_lt_one).mpr hf'm
  norm_num at h1; exact hnot h1

/-- **Blowup Transformation Law T2 (Permissible Curve Blowup along `V(u, z)`, `u`-chart)**:
For `φ : S →+* S'` local with `φ u = u'`, `φ v = v'`, `φ z = u' * z'`, `f ∈ ⟨u, z⟩^m`, and
strict transform `φ f = u'^m * f'`, we have the exact weighted-ideal equivalence for `α', β' > 0`.
-/
theorem curveBlowup_mem_weightedIdeal_iff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f')
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β') :
    f ∈ weightedIdeal u v z (α' / (1 + α')) (β' / (1 + α')) m ↔
      f' ∈ weightedIdeal u' v' z' α' β' m := by
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + 0 * s 1 + s 2 := by
    intro s hcs; simp only [zero_mul, add_zero]
    by_cases hs : s 2 < m
    · have h1 := (permissible_curve_iff_polyhedronPoints hdim hspan f m).mp hf _ ⟨s, hs, hcs, rfl⟩
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hq : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) := (one_le_div hden).mp h1
      have hq2 : (m : ℚ) ≤ ((s 0 + s 2 : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_le.mp hq2
    · omega
  have h := blowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ 0 m hφu (by simpa using hφv)
    hφz hf_eq hdom hα' hβ' (m : ℚ)
  have hr : (1 + α') * (m : ℚ) - (m : ℚ) * α' = (m : ℚ) := by ring
  simpa [hr] using h

theorem curveBlowup_mem_weightedIdealGT_iff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f')
    {α' β' : ℚ} (hα' : 0 < α') (hβ' : 0 < β') :
    f ∈ weightedIdealGT u v z (α' / (1 + α')) (β' / (1 + α')) m ↔
      f' ∈ weightedIdealGT u' v' z' α' β' m := by
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → m ≤ s 0 + 0 * s 1 + s 2 := by
    intro s hcs; simp only [zero_mul, add_zero]
    by_cases hs : s 2 < m
    · have h1 := (permissible_curve_iff_polyhedronPoints hdim hspan f m).mp hf _ ⟨s, hs, hcs, rfl⟩
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hq : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) := (one_le_div hden).mp h1
      have hq2 : (m : ℚ) ≤ ((s 0 + s 2 : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_le.mp hq2
    · omega
  have h := blowup_mem_weightedIdealGT_iff hdim hdim' hspan hspan' φ 0 m hφu (by simpa using hφv)
    hφz hf_eq hdom hα' hβ' (m : ℚ)
  have hr : (1 + α') * (m : ℚ) - (m : ℚ) * α' = (m : ℚ) := by ring
  simpa [hr] using h

/-- **Exact Horizontal Shift of the Newton Polyhedron under Curve Blowup T2**:
For `1 ≤ a` and `0 ≤ b`, `(a - 1, b) ∈ Δ(f'; u', v'; z') ↔ (a, b) ∈ Δ(f; u, v; z)`. -/
theorem curveBlowup_inNewtonPolyhedron_iff [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f')
    {a b : ℚ} (ha : 1 ≤ a) (hb : 0 ≤ b) :
    inNewtonPolyhedron u' v' z' f' m (a - 1, b) ↔ inNewtonPolyhedron u v z f m (a, b) := by
  constructor
  · intro hp'
    refine ⟨by linarith, hb, fun α β hα hβ hfw ↦ ?_⟩
    by_cases hα1 : 1 ≤ α
    · nlinarith
    · have h1m : 0 < 1 - α := sub_pos.mpr (not_le.mp hα1)
      let α' : ℚ := α / (1 - α)
      let β' : ℚ := β / (1 - α)
      have hα' : 0 < α' := div_pos hα h1m
      have hβ' : 0 < β' := div_pos hβ h1m
      have hα_eq : α' / (1 + α') = α := by dsimp only [α']; field_simp; ring
      have hβ_eq : β' / (1 + α') = β := by dsimp only [α', β']; field_simp; ring
      have hf'w := (curveBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
        hf_eq hα' hβ').mp (by rwa [hα_eq, hβ_eq])
      have h1 := hp'.2.2 α' β' hα' hβ' hf'w
      have hmul : ((a - 1) * α' + b * β') * (1 - α) = (a - 1) * α + b * β := by
        dsimp only [α', β']; field_simp
      have h2 := mul_le_mul_of_nonneg_right h1 h1m.le
      linarith
  · intro hp
    refine ⟨by linarith, hb, fun α' β' hα' hβ' hf'w ↦ ?_⟩
    have h1a : (0 : ℚ) < 1 + α' := by linarith
    have hfw := (curveBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz hf
      hf_eq hα' hβ').mpr hf'w
    have h1 := hp.2.2 _ _ (div_pos hα' h1a) (div_pos hβ' h1a) hfw
    have hmul : (a * (α' / (1 + α')) + b * (β' / (1 + α'))) * (1 + α') = a * α' + b * β' := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_right h1 h1a.le
    linarith

/-- **Exact Drop of Hironaka's `δ`-Invariant under Curve Blowup T2**:
`deltaInv (u', v', z') f' m + 1 = deltaInv (u, v, z) f m`. -/
theorem curveBlowup_deltaInv_add_one [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f') :
    deltaInv hdim' hspan' f' m + 1 = deltaInv hdim hspan f m := by
  have hle_iff (d : ℚ) (hd : 0 < d) :
      (d : WithTop ℚ) ≤ deltaInv hdim' hspan' f' m ↔
        ((d + 1 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    have hd1 : 0 < d + 1 := by linarith
    rw [le_deltaInv_iff_mem_weightedIdeal hdim' hspan' f' m hd,
      le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd1]
    have hinv : d⁻¹ / (1 + d⁻¹) = (d + 1)⁻¹ := by field_simp
    simpa [hinv] using (curveBlowup_mem_weightedIdeal_iff hdim hdim' hspan hspan' φ hφu hφv hφz
      hf hf_eq (inv_pos.mpr hd) (inv_pos.mpr hd)).symm
  have h1_le : (1 : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    change ((1 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m
    rw [le_deltaInv_iff_mem_weightedIdeal hdim hspan f m zero_lt_one, inv_one,
      weightedIdeal_one_one_eq_pow]
    have hle : Ideal.span ({u, z} : Set S) ≤ Ideal.span ({u, v, z} : Set S) :=
      Ideal.span_le.mpr (by rintro w (hw | hw) <;> rw [hw] <;> exact Ideal.subset_span (by simp))
    exact pow_le_pow_left' hle m hf
  cases hδ' : deltaInv hdim' hspan' f' m with
  | top =>
    rw [WithTop.top_add]
    cases hδ : deltaInv hdim hspan f m with
    | top => rfl
    | coe q =>
      have hq1 : 1 ≤ q := WithTop.coe_le_coe.mp (hδ ▸ h1_le)
      have hle := (hle_iff q (by linarith)).mp (by rw [hδ']; exact le_top)
      rw [hδ, WithTop.coe_le_coe] at hle; linarith
  | coe q' =>
    have hq'0 : 0 ≤ q' := by
      obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdim' hspan' f' m hδ'
      obtain ⟨h1p, h2p⟩ := polyhedronPoints_subset_newtonPolyhedron hdim' hspan' f' m hp
      linarith
    cases hδ : deltaInv hdim hspan f m with
    | top =>
      have hle := (hle_iff (q' + 1) (by linarith)).mpr (by rw [hδ]; exact le_top)
      rw [hδ', WithTop.coe_le_coe] at hle; linarith
    | coe q =>
      change ((q' + 1 : ℚ) : WithTop ℚ) = (q : WithTop ℚ)
      congr 1; apply le_antisymm
      · by_cases hq'pos : 0 < q'
        · exact WithTop.coe_le_coe.mp (hδ ▸ (hle_iff q' hq'pos).mp (by rw [hδ']))
        · have hq'z : q' = 0 := by linarith
          rw [hq'z, zero_add]; exact WithTop.coe_le_coe.mp (hδ ▸ h1_le)
      · by_contra hgt; push Not at hgt
        have hpos : 0 < q - 1 := by linarith
        have hle := (hle_iff (q - 1) hpos).mpr (by rw [hδ]; norm_num)
        rw [hδ', WithTop.coe_le_coe] at hle; linarith

/-- **Curve Blowup Multiplicity-Drop Criterion**: if `deltaInv (u, v, z) f m < 2`, then
the strict transform `f'` along `V(u, z)` has strictly smaller multiplicity `ordMax f' < m`. -/
theorem curveBlowup_ordMax_lt_of_deltaInv_lt_two [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f')
    (hf'0 : f' ≠ 0) (hlt : deltaInv hdim hspan f m < 2) :
    ordMax f' < m := by
  by_contra hge
  have hf'm : f' ∈ maximalIdeal S' ^ m := (le_ordMax_iff hf'0 m).mp (not_lt.mp hge)
  have h1 : (1 : WithTop ℚ) ≤ deltaInv hdim' hspan' f' m := one_le_deltaInv hdim' hspan' hf'm
  have h2 : (2 : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    rw [← curveBlowup_deltaInv_add_one hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq]
    simpa [one_add_one_eq_two] using add_le_add h1 (le_refl (1 : WithTop ℚ))
  exact absurd (h2.trans_lt hlt) (lt_irrefl _)

/-- **`z`-Chart Unit Theorem under Curve Blowup T2**:
In the `z`-chart (`φ u = z' * u'`, `φ v = v'`, `φ z = z'`, `φ f = z'^m * f'`) of blowing up
`V(u, z)`, if `f ∈ ⟨u, z⟩^m` is `z`-regular of order `m` (`taylorCoeff f (0, 0, m) ≠ 0`),
then `f'` is a **unit** in `S'` (so the strict transform does not meet the `z`-chart origin). -/
theorem curveBlowup_zChart_isUnit [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = z' * u') (hφv : φ v = v') (hφz : φ z = z')
    {f : S} {f' : S'} (hf : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = z' ^ m * f')
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0) :
    IsUnit f' := by
  have hspan_sw : Ideal.span ({z, v, u} : Set S) = maximalIdeal S := by
    rw [← hspan]; congr 1; ext x; simp; tauto
  have hspan'_sw : Ideal.span ({z', v', u'} : Set S') = maximalIdeal S' := by
    rw [← hspan']; congr 1; ext x; simp; tauto
  have hf_sw : f ∈ Ideal.span ({z, u} : Set S) ^ m := by rwa [Set.pair_comm]
  have hgt_eq : weightedIdealGT z' v' u' 1 1 0 = maximalIdeal S' := by
    rw [← hspan'_sw]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, j, l, hw, rfl⟩
      have hpos : 1 ≤ i + j + l := by
        have : (0 : ℚ) < ((i + j + l : ℕ) : ℚ) := by push_cast; linarith
        exact Nat.cast_pos.mp this
      have hmem : z' ^ i * v' ^ j * u' ^ l ∈
          Ideal.span ({z', v', u'} : Set S') ^ (i + j + l) := by
        rw [pow_add, pow_add]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
      have h1 : z' ^ i * v' ^ j * u' ^ l ∈ Ideal.span ({z', v', u'} : Set S') ^ 1 :=
        Ideal.pow_le_pow_right hpos hmem
      rwa [pow_one] at h1
    · rintro w (hw | hw | hw)
      · rw [hw]
        simpa using monomial_mem_weightedIdealGT z' v' u' (α := 1) (β := 1) (r := 0)
          (i := 1) (j := 0) (l := 0) (by norm_num)
      · rw [hw]
        simpa using monomial_mem_weightedIdealGT z' v' u' (α := 1) (β := 1) (r := 0)
          (i := 0) (j := 1) (l := 0) (by norm_num)
      · rw [hw]
        simpa using monomial_mem_weightedIdealGT z' v' u' (α := 1) (β := 1) (r := 0)
          (i := 0) (j := 0) (l := 1) (by norm_num)
  by_contra hnu
  have hf'_mem : f' ∈ weightedIdealGT z' v' u' 1 1 0 := hgt_eq.symm ▸ (mem_maximalIdeal _).mpr hnu
  have hdom_sw : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan_sw f s ≠ 0 → m ≤ s 0 + 0 * s 1 + s 2 := by
    intro s hcs; simp only [zero_mul, add_zero]
    by_cases hs : s 2 < m
    · have h1 := (permissible_curve_iff_polyhedronPoints hdim hspan_sw f m).mp hf_sw _
        ⟨s, hs, hcs, rfl⟩
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      have hq : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) := (one_le_div hden).mp h1
      have hq2 : (m : ℚ) ≤ ((s 0 + s 2 : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_le.mp hq2
    · omega
  have hf_gt_sw : f ∈ weightedIdealGT z v u (1 / 2) (1 / 2) ((m : ℚ) / 2) := by
    have h := (blowup_mem_weightedIdealGT_iff hdim hdim' hspan_sw hspan'_sw φ 0 m hφz
      (by simpa using hφv) hφu hf_eq hdom_sw zero_lt_one zero_lt_one ((m : ℚ) / 2)).mpr
    have hr : (1 + (1 : ℚ)) * ((m : ℚ) / 2) - (m : ℚ) * 1 = 0 := by ring
    have hhalf : (1 : ℚ) / (1 + 1) = 1 / 2 := by norm_num
    have hhalf0 : ((0 : ℕ) * (1 : ℚ) + 1) / (1 + 1) = 1 / 2 := by norm_num
    rw [hr, hhalf, hhalf0] at h
    exact h hf'_mem
  have hgt_eq2 : weightedIdealGT z v u (1 / 2) (1 / 2) ((m : ℚ) / 2) =
      weightedIdealGT u v z 2 1 m := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨l, j, i, hw, rfl⟩
      rw [show z ^ l * v ^ j * u ^ i = u ^ i * v ^ j * z ^ l by ring]
      exact monomial_mem_weightedIdealGT u v z (by linarith)
    · rintro _ ⟨i, j, l, hw, rfl⟩
      rw [show u ^ i * v ^ j * z ^ l = z ^ l * v ^ j * u ^ i by ring]
      exact monomial_mem_weightedIdealGT z v u (by linarith)
  rw [hgt_eq2] at hf_gt_sw
  exact hreg
    ((mem_weightedIdealGT_iff_polyhedronPoints hdim hspan (by norm_num) zero_lt_one m f).mp
      hf_gt_sw).1

end BlowupTransform

end

end AlgebraicGeometry
