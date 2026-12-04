/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronAlign
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FrobeniusPoly
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TauMonotonicity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronTermination

/-!
# Universal Row 5 Translated Blowup (All Characteristics & Arbitrary Residue Degrees)

This module proves the characteristic-free universal translated blowup law (Row 5)
`pointBlowup_u_translate_prepared_leftmostB_le` for arbitrary monic irreducible polynomials
`q ∈ k[X]` of degree `d ≥ 1` and arbitrary re-preparation `z' ↦ z''` (`Δ(z'') ⊆ Δ(z')`):

- `polyhedronPoints (u', v', z'') f' m` is nonempty,
- `leftmostA (u', v', z'') f' m + 1 = deltaInv (u, v, z) f m`,
- `leftmostB (u', v', z'') f' m ≤ leftmostB (u, v, z) f m` and
  `leftmostBNat (u', v', z'') f' m ≤ leftmostBNat (u, v, z) f m`,
- If `2 ≤ d`, BOTH `leftmostB` and `leftmostBNat` **strictly decrease**.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

section UniversalRow5

variable {S S' : Type u} [CommRing S] [CommRing S']

/-- Face decomposition of `f'` modulo `strictUZIdeal u' z'' a' m` after
`z' = lam * z'' + gam * u'^q_ceil`. -/
private lemma translate_u_face_mod_strictUZIdeal [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' z'' w' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = u' * w') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf_eq : φ f = u' ^ m * f')
    {δ a' : ℚ} (hδ_pos : 0 < δ) (hδ : deltaInv hdim hspan f m = (δ : WithTop ℚ))
    (ha'_def : a' = δ - 1) (ha'_pos : 0 < a')
    {lam : S'ˣ} {gam : S'} {q_ceil : ℕ}
    (hz'_eq : z' = (lam : S') * z'' + gam * u' ^ q_ceil) (hq_ceil_ge : a' ≤ (q_ceil : ℚ))
    (K : Finset ℕ) (i_of d_of : ℕ → ℕ)
    (hK_mem : ∀ k, k ∈ K ↔ k ≤ m ∧ ∃ i : ℕ, (i : ℚ) = a' * ((m - k : ℕ) : ℚ))
    (hK_spec : ∀ k ∈ K, k ≤ m ∧ (i_of k : ℚ) = a' * ((m - k : ℕ) : ℚ))
    (hd_of_def : ∀ k, d_of k = i_of k + (m - k))
    (P_poly : ℕ → Polynomial (ResidueField S))
    (hP_coeff : ∀ k j, (P_poly k).coeff j =
      if j ≤ d_of k then
        taylorCoeff hdim hspan f
          (Finsupp.single 0 (d_of k - j) + Finsupp.single 1 j + Finsupp.single 2 k)
      else 0)
    (P_lift A : ℕ → S')
    (hP_lift : ∀ k, P_lift k =
      ∑ j ∈ Finset.range (d_of k + 1), φ (residueSection S ((P_poly k).coeff j)) * w' ^ j)
    (hA : ∀ k, A k =
      if (q_ceil : ℚ) = a' then
        ∑ l ∈ K.filter (fun l ↦ k ≤ l),
          ((l.choose k : ℕ) : S') * (lam : S') ^ k * gam ^ (l - k) * P_lift l
      else (lam : S') ^ k * P_lift k) :
    f' - ∑ k ∈ K, A k * u' ^ (i_of k) * z'' ^ k ∈ strictUZIdeal u' z'' a' m := by
  classical
  let Nf : ℕ := m + Nat.ceil (a' * (m : ℚ)) + 1
  have hrem_f := sub_eval_taylorPoly_eq_remainder hdim hspan f Nf
  have hrem_mem := (taylorRemainder hdim hspan f Nf).2
  have hφm : (maximalIdeal S).map φ ≤ Ideal.span {u'} := by
    rw [← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, (rfl | rfl | rfl), rfl⟩
    · rw [hφu]; exact Ideal.subset_span rfl
    · rw [hφv]; exact Ideal.mul_mem_right w' _ (Ideal.subset_span rfl)
    · rw [hφz]; exact Ideal.mul_mem_right z' _ (Ideal.subset_span rfl)
  have hφrem : φ (taylorRemainder hdim hspan f Nf).1 ∈ Ideal.span {u'} ^ Nf :=
    pow_le_pow_left' hφm Nf (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ hrem_mem)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hφrem
  obtain ⟨r_rem, hr_rem⟩ := hφrem
  have hu'_ne : u' ≠ 0 := by
    have hsp : Ideal.span ({v', z', u'} : Set S') = maximalIdeal S' := by
      have hs : ({v', z', u'} : Set S') = {u', v', z'} := by ext x; simp [or_comm, or_left_comm]
      rw [hs, hspan']
    exact (prime_param_of_span_eq_maximalIdeal hdim' hsp).ne_zero
  let P_f := taylorPoly hdim hspan f Nf
  have hPf_deg (s : Fin 3 →₀ ℕ) (hs : s ∈ P_f.support) : m ≤ s 0 + s 1 + s 2 := by
    have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦
      mem_support_iff.mp hs (by dsimp only [P_f]; rw [coeff_taylorPoly]; split_ifs <;> simp [h0])
    have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one (m : ℚ) f).mp
      (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
    rw [monomialWeight_def] at hge
    exact Nat.cast_le.mp (show (m : ℚ) ≤ ((s 0 + s 1 + s 2 : ℕ) : ℚ) by push_cast; linarith)
  have hf'_expand : f' =
      (∑ s ∈ P_f.support,
        φ (P_f.coeff s) * u' ^ (s 0 + s 1 + s 2 - m) * w' ^ s 1 * z' ^ s 2) +
      u' ^ (Nf - m) * r_rem := by
    apply mul_left_cancel₀ (pow_ne_zero m hu'_ne)
    have hsub : φ f = φ (eval (paramTuple u v z) P_f) + u' ^ Nf * r_rem := by
      rw [← hr_rem, ← hrem_f, map_sub]; ring
    rw [← hf_eq, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : m ≤ Nf),
      hsub, add_right_cancel_iff, Finset.mul_sum]
    conv_lhs => rw [P_f.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      paramTuple_zero, paramTuple_one, paramTuple_two, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, hφu, hφv, hφz, mul_pow, mul_pow]
    have hdeg := hPf_deg s hs
    have hpow : u' ^ m * u' ^ (s 0 + s 1 + s 2 - m) = u' ^ s 0 * u' ^ s 1 * u' ^ s 2 := by
      rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hdeg]
    linear_combination φ (P_f.coeff s) * w' ^ s 1 * z' ^ s 2 * hpow.symm
  let S_face : Finset (Fin 3 →₀ ℕ) :=
    P_f.support.filter fun s ↦ s 2 ≤ m ∧ ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) =
      a' * ((m - s 2 : ℕ) : ℚ)
  have hterm_ge (s : Fin 3 →₀ ℕ) (hs : s ∈ P_f.support) :
      (m : ℚ) ≤ ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) * a'⁻¹ + (s 2 : ℚ) := by
    have hdeg := hPf_deg s hs
    by_cases hs2 : s 2 < m
    · have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦
        mem_support_iff.mp hs (by dsimp only [P_f]; rw [coeff_taylorPoly]; split_ifs <;> simp [h0])
      have hmem_δ := (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hδ_pos).mp
        (le_of_eq hδ.symm)
      have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan (inv_pos.mpr hδ_pos)
        (inv_pos.mpr hδ_pos) (m : ℚ) f).mp hmem_δ s hcs
      rw [monomialWeight_def] at hge
      have h1 : δ * ((m : ℚ) - (s 2 : ℚ)) ≤ (s 0 : ℚ) + (s 1 : ℚ) := by
        have := mul_le_mul_of_nonneg_right hge hδ_pos.le
        field_simp [hδ_pos.ne'] at this; linarith
      have h2 : a' * ((m : ℚ) - (s 2 : ℚ)) ≤ ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) := by
        rw [Nat.cast_sub hdeg]; push_cast; rw [ha'_def]; linarith
      have h3 := div_le_div_of_nonneg_right h2 ha'_pos.le
      rw [mul_div_cancel_left₀ _ ha'_pos.ne', div_eq_mul_inv] at h3; linarith
    · have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs2)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 0 + s 1 + s 2 - m))
        (inv_pos.mpr ha'_pos).le]
  have hrem_in : u' ^ (Nf - m) * r_rem ∈ strictUZIdeal u' z'' a' m := by
    rw [mul_comm]; refine Ideal.mul_mem_left _ _ ?_
    have hmon : u' ^ (Nf - m) = u' ^ (Nf - m) * z'' ^ 0 := by simp
    rw [hmon]; refine monomial_mem_strictUZIdeal ?_
    rw [Nat.cast_zero, add_zero, ← div_eq_mul_inv, lt_div_iff₀ ha'_pos]
    have h1 : (a' * (m : ℚ)) ≤ (Nat.ceil (a' * (m : ℚ)) : ℚ) := Nat.le_ceil _
    have h2 : Nf - m = Nat.ceil (a' * (m : ℚ)) + 1 := by dsimp only [Nf]; omega
    rw [h2]; push_cast; linarith
  have hnonface_in : ∀ s ∈ P_f.support.filter (fun s ↦ ¬ (s 2 ≤ m ∧
        ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) = a' * ((m - s 2 : ℕ) : ℚ))),
      φ (P_f.coeff s) * u' ^ (s 0 + s 1 + s 2 - m) * w' ^ s 1 * z' ^ s 2 ∈
        strictUZIdeal u' z'' a' m := by
    intro s hs; have hsf := Finset.mem_filter.mp hs
    have hgt_s : (m : ℚ) < ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) * a'⁻¹ + (s 2 : ℚ) := by
      refine lt_of_le_of_ne (hterm_ge s hsf.1) fun heq ↦ hsf.2 ?_
      have hs2_le : s 2 ≤ m := Nat.cast_le.mp (show (s 2 : ℚ) ≤ (m : ℚ) by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 0 + s 1 + s 2 - m))
          (inv_pos.mpr ha'_pos).le])
      refine ⟨hs2_le, ?_⟩
      rw [Nat.cast_sub hs2_le]
      have h1 : ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) * a'⁻¹ = (m : ℚ) - (s 2 : ℚ) := by linarith
      have h2 := congrArg (· * a') h1
      rw [mul_assoc, inv_mul_cancel₀ ha'_pos.ne', mul_one] at h2; linarith
    rw [hz'_eq, add_pow, Finset.mul_sum]
    refine Ideal.sum_mem _ fun j hj ↦ ?_
    have hj_le : j ≤ s 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, mul_pow, ← pow_mul,
      show φ (P_f.coeff s) * u' ^ (s 0 + s 1 + s 2 - m) * w' ^ s 1 *
        ((lam : S') ^ j * z'' ^ j * (gam ^ (s 2 - j) * u' ^ (q_ceil * (s 2 - j))) *
          ((s 2).choose j : S')) =
        (φ (P_f.coeff s) * w' ^ s 1 * (lam : S') ^ j * gam ^ (s 2 - j) *
          ((s 2).choose j : S')) *
        (u' ^ (s 0 + s 1 + s 2 - m + q_ceil * (s 2 - j)) * z'' ^ j) by
      rw [pow_add]; ring]
    refine Ideal.mul_mem_left _ _ (monomial_mem_strictUZIdeal ?_)
    push_cast; rw [Nat.cast_sub hj_le, add_mul]
    have hq1 : (1 : ℚ) ≤ (q_ceil : ℚ) * a'⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div ha'_pos]; exact hq_ceil_ge
    have hdiff_nn : (0 : ℚ) ≤ (s 2 : ℚ) - (j : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hj_le)
    nlinarith
  have hface_eq :
      ∑ s ∈ S_face, φ (P_f.coeff s) * u' ^ (s 0 + s 1 + s 2 - m) * w' ^ s 1 * z' ^ s 2 =
      ∑ l ∈ K, P_lift l * u' ^ (i_of l) * z' ^ l := by
    have hK_deg (l : ℕ) (hl : l ∈ K) : d_of l + l < Nf := by
      have hlm := (hK_spec l hl).1
      have hi_le : i_of l ≤ Nat.ceil (a' * (m : ℚ)) := Nat.cast_le.mp (by
        rw [(hK_spec l hl).2]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le m l)) ha'_pos.le).trans
          (Nat.le_ceil _))
      have hd := hd_of_def l; dsimp only [Nf]; omega
    let idx : (l : ℕ) × ℕ → Fin 3 →₀ ℕ := fun p ↦
      Finsupp.single 0 (d_of p.1 - p.2) + Finsupp.single 1 p.2 + Finsupp.single 2 p.1
    let Dom : Finset ((l : ℕ) × ℕ) := K.sigma (fun l ↦ Finset.range (d_of l + 1))
    have hrhs : ∑ l ∈ K, P_lift l * u' ^ (i_of l) * z' ^ l =
        ∑ p ∈ Dom, φ (P_f.coeff (idx p)) * u' ^ (i_of p.1) * w' ^ p.2 * z' ^ p.1 := by
      simp_rw [hP_lift, Finset.sum_mul]; dsimp only [Dom]
      rw [Finset.sum_sigma']
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hl : p.1 ∈ K := (Finset.mem_sigma.mp hp).1
      have hj : p.2 ≤ d_of p.1 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
      have hdeg_lt : (idx p) 0 + (idx p) 1 + (idx p) 2 < Nf := by
        have h0 : (idx p) 0 = d_of p.1 - p.2 := by simp [idx]
        have h1 : (idx p) 1 = p.2 := by simp [idx]
        have h2 : (idx p) 2 = p.1 := by simp [idx]
        rw [h0, h1, h2, Nat.sub_add_cancel hj]; exact hK_deg p.1 hl
      have hc_eq : P_f.coeff (idx p) = residueSection S ((P_poly p.1).coeff p.2) := by
        dsimp only [P_f]
        rw [coeff_taylorPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hdeg_lt h), hP_coeff,
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      rw [hc_eq]; ring
    rw [hrhs]; symm
    rw [← Finset.sum_subset (Finset.filter_subset (fun p ↦ P_f.coeff (idx p) ≠ 0) Dom)
      fun p _ hnot ↦ by
        have h0 : P_f.coeff (idx p) = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
        rw [h0, map_zero, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_bij (fun p _ ↦ idx p) ?_ ?_ ?_ ?_
    · intro p hp
      have hpf := Finset.mem_filter.mp hp
      have hl : p.1 ∈ K := (Finset.mem_sigma.mp hpf.1).1
      have hj : p.2 ≤ d_of p.1 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hpf.1).2)
      have h0 : (idx p) 0 = d_of p.1 - p.2 := by simp [idx]
      have h1 : (idx p) 1 = p.2 := by simp [idx]
      have h2 : (idx p) 2 = p.1 := by simp [idx]
      refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr hpf.2, h2.symm ▸ (hK_spec p.1 hl).1, ?_⟩
      rw [h0, h1, h2, Nat.sub_add_cancel hj]
      have hsub : d_of p.1 + p.1 - m = i_of p.1 := by
        have hd := hd_of_def p.1; have := (hK_spec p.1 hl).1; omega
      rw [hsub, (hK_spec p.1 hl).2]
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := by
        have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) heq; simpa [idx] using this
      have h2 : p₁.2 = p₂.2 := by
        have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 1) heq; simpa [idx] using this
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro s hs
      have hsf := Finset.mem_filter.mp hs
      have hs2_in : s 2 ∈ K :=
        (hK_mem (s 2)).mpr ⟨hsf.2.1, s 0 + s 1 + s 2 - m, hsf.2.2⟩
      have hi_eq : i_of (s 2) = s 0 + s 1 + s 2 - m :=
        Nat.cast_injective (by rw [(hK_spec (s 2) hs2_in).2, hsf.2.2])
      have hd_eq : d_of (s 2) = s 0 + s 1 := by
        have hdeg := hPf_deg s hsf.1; have hd := hd_of_def (s 2); omega
      have hidx_eq : idx ⟨s 2, s 1⟩ = s := by
        ext i; fin_cases i <;> simp [idx, hd_eq]
      have hs1_lt : s 1 < d_of (s 2) + 1 := by omega
      refine ⟨⟨s 2, s 1⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨hs2_in, Finset.mem_range.mpr hs1_lt⟩,
        by rw [hidx_eq]; exact mem_support_iff.mp hsf.1⟩,
        hidx_eq⟩
    · intro p hp
      have hpf := Finset.mem_filter.mp hp
      have hl : p.1 ∈ K := (Finset.mem_sigma.mp hpf.1).1
      have hj : p.2 ≤ d_of p.1 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hpf.1).2)
      have h0 : (idx p) 0 = d_of p.1 - p.2 := by simp [idx]
      have h1 : (idx p) 1 = p.2 := by simp [idx]
      have h2 : (idx p) 2 = p.1 := by simp [idx]
      have hsub : d_of p.1 + p.1 - m = i_of p.1 := by
        have hd := hd_of_def p.1; have := (hK_spec p.1 hl).1; omega
      rw [h0, h1, h2, Nat.sub_add_cancel hj, hsub]
  have hface_sub :
      (∑ l ∈ K, P_lift l * u' ^ (i_of l) * z' ^ l) -
        (∑ k ∈ K, A k * u' ^ (i_of k) * z'' ^ k) ∈ strictUZIdeal u' z'' a' m := by
    by_cases hqa : (q_ceil : ℚ) = a'
    · have hK_all : K = Finset.range (m + 1) := by
        ext k; rw [hK_mem, Finset.mem_range, Nat.lt_succ_iff, and_iff_left_iff_imp]
        intro hk; exact ⟨q_ceil * (m - k), by push_cast; rw [hqa]⟩
      have hi_nat (k : ℕ) (hk : k ∈ K) : i_of k = q_ceil * (m - k) :=
        Nat.cast_injective (by rw [(hK_spec k hk).2, ← hqa]; push_cast; rfl)
      have heq_sum : ∑ l ∈ K, P_lift l * u' ^ (i_of l) * z' ^ l =
          ∑ k ∈ K, A k * u' ^ (i_of k) * z'' ^ k := by
        have h1 : ∑ l ∈ K, P_lift l * u' ^ (i_of l) * z' ^ l =
            ∑ l ∈ K, ∑ k ∈ Finset.range (l + 1),
              ((l.choose k : ℕ) : S') * (lam : S') ^ k * gam ^ (l - k) * P_lift l *
                u' ^ (i_of k) * z'' ^ k := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [hz'_eq, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hk_in : k ∈ K := by
            rw [hK_all]; exact Finset.mem_range.mpr (by have := (hK_spec l hl).1; omega)
          have hpow : u' ^ (i_of l) * u' ^ (q_ceil * (l - k)) = u' ^ (i_of k) := by
            rw [← pow_add, hi_nat l hl, hi_nat k hk_in, ← Nat.mul_add]
            congr 1; have := (hK_spec l hl).1; rw [show m - l + (l - k) = m - k by omega]
          rw [mul_pow, mul_pow, ← pow_mul]
          linear_combination ((l.choose k : ℕ) : S') * (lam : S') ^ k * gam ^ (l - k) *
            P_lift l * z'' ^ k * hpow
        rw [h1]
        let T : ℕ → ℕ → S' := fun l k ↦
          ((l.choose k : ℕ) : S') * (lam : S') ^ k * gam ^ (l - k) * P_lift l *
            u' ^ (i_of k) * z'' ^ k
        change ∑ l ∈ K, ∑ k ∈ Finset.range (l + 1), T l k = _
        have hswap : ∑ l ∈ K, ∑ k ∈ Finset.range (l + 1), T l k =
            ∑ k ∈ K, ∑ l ∈ K.filter (fun l ↦ k ≤ l), T l k := by
          have hL : ∀ l ∈ K, ∑ k ∈ Finset.range (l + 1), T l k =
              ∑ k ∈ K, if k ≤ l then T l k else 0 := fun l hl ↦ by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k; rw [hK_all]; simp only [Finset.mem_filter, Finset.mem_range]
            have := (hK_spec l hl).1; omega
          rw [Finset.sum_congr rfl hL, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter]
        rw [hswap]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hA k, ite_eq_left_iff.mpr (fun h ↦ absurd hqa h), Finset.sum_mul, Finset.sum_mul]
      rw [heq_sum, sub_self]; exact zero_mem _
    · have hqa_gt : a' < (q_ceil : ℚ) := lt_of_le_of_ne hq_ceil_ge (Ne.symm hqa)
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun l hl ↦ ?_
      rw [hA l, ite_eq_right_iff.mpr (fun h ↦ absurd h hqa)]
      rw [hz'_eq, add_pow, Finset.mul_sum, Finset.sum_range_succ, Nat.choose_self,
        Nat.sub_self, pow_zero, mul_one, Nat.cast_one, mul_one, mul_pow,
        show P_lift l * u' ^ (i_of l) * ((lam : S') ^ l * z'' ^ l) =
          (lam : S') ^ l * P_lift l * u' ^ (i_of l) * z'' ^ l by ring,
        add_sub_cancel_right]
      refine Ideal.sum_mem _ fun k hk ↦ ?_
      have hkl : k < l := Finset.mem_range.mp hk
      rw [mul_pow, mul_pow, ← pow_mul,
        show P_lift l * u' ^ (i_of l) *
          ((lam : S') ^ k * z'' ^ k * (gam ^ (l - k) * u' ^ (q_ceil * (l - k))) *
            ((l.choose k : ℕ) : S')) =
          (P_lift l * (lam : S') ^ k * gam ^ (l - k) * ((l.choose k : ℕ) : S')) *
          (u' ^ (i_of l + q_ceil * (l - k)) * z'' ^ k) by rw [pow_add]; ring]
      refine Ideal.mul_mem_left _ _ (monomial_mem_strictUZIdeal ?_)
      push_cast; rw [Nat.cast_sub hkl.le, add_mul, (hK_spec l hl).2,
        mul_right_comm a', mul_inv_cancel₀ ha'_pos.ne', one_mul,
        Nat.cast_sub (hK_spec l hl).1]
      have hq1 : (1 : ℚ) < (q_ceil : ℚ) * a'⁻¹ := by
        rw [← div_eq_mul_inv, one_lt_div ha'_pos]; exact hqa_gt
      have hpos : (0 : ℚ) < (l : ℚ) - (k : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hkl)
      nlinarith
  rw [hf'_expand, ← Finset.sum_filter_add_sum_filter_not P_f.support
    (fun s ↦ s 2 ≤ m ∧ ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) = a' * ((m - s 2 : ℕ) : ℚ)),
    show ((∑ s ∈ S_face, φ (P_f.coeff s) * u' ^ (s 0 + s 1 + s 2 - m) * w' ^ s 1 * z' ^ s 2) +
      (∑ s ∈ P_f.support.filter (fun s ↦ ¬ (s 2 ≤ m ∧
        ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) = a' * ((m - s 2 : ℕ) : ℚ))),
        φ (P_f.coeff s) * u' ^ (s 0 + s 1 + s 2 - m) * w' ^ s 1 * z' ^ s 2)) +
      u' ^ (Nf - m) * r_rem - ∑ k ∈ K, A k * u' ^ (i_of k) * z'' ^ k =
      ((∑ l ∈ K, P_lift l * u' ^ (i_of l) * z' ^ l) -
        ∑ k ∈ K, A k * u' ^ (i_of k) * z'' ^ k) +
      (∑ s ∈ P_f.support.filter (fun s ↦ ¬ (s 2 ≤ m ∧
        ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) = a' * ((m - s 2 : ℕ) : ℚ))),
        φ (P_f.coeff s) * u' ^ (s 0 + s 1 + s 2 - m) * w' ^ s 1 * z' ^ s 2) +
      u' ^ (Nf - m) * r_rem by rw [hface_eq]; ring]
  exact add_mem (add_mem hface_sub (Ideal.sum_mem _ hnonface_in)) hrem_in

/-- Case B2b (shift by `h` when `P_star = h ^ q_pow`): using `IsHironakaPrepared`, produces
`(k₀ < m, ν)` with `A_bar k₀ ∉ (v_bar)^{ν + 1}` and `ν / (m - k₀) ≤ b₁` (strict when `2 ≤ deg q`).
-/
private lemma translate_u_caseB_shift_exists [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m q_ceil : ℕ} (hq_pos : 1 ≤ q_ceil)
    (hδ : deltaInv hdim hspan f m = (((q_ceil + 1 : ℕ) : ℚ) : WithTop ℚ))
    (hprep : IsHironakaPrepared hdim hspan f m)
    {b₁ : ℚ} (hb₁_nn : 0 ≤ b₁) (hb₁_pos : 0 < b₁)
    {D : Type u} [CommRing D] [IsDomain D] [IsLocalRing D]
    (ι_k : ResidueField S →+* D) {v_bar w_bar lam_bar gam_bar : D}
    (hv_bar_ne : v_bar ≠ 0) (hv_bar_span : Ideal.span {v_bar} = maximalIdeal D)
    {q : Polynomial (ResidueField S)} (hq_irr : Irreducible q)
    (hd_pos : 1 ≤ q.natDegree) (hπ_v' : v_bar = (q.map ι_k).eval w_bar)
    (hlam_u : IsUnit lam_bar)
    {q_pow m₀ : ℕ} (hqp_pos : 1 ≤ q_pow) (hqp_le_m : q_pow ≤ m)
    (hm₀_ne : (m₀ : ResidueField S) ≠ 0)
    (hfrob : ∀ x y : D, (x - y) ^ q_pow = x ^ q_pow - y ^ q_pow)
    (hchoose_zero : ∀ l : ℕ, m - q_pow < l → l < m → ((m.choose l : ℕ) : ResidueField S) = 0)
    (hchoose_top : ((m.choose (m - q_pow) : ℕ) : ResidueField S) = (m₀ : ResidueField S))
    (P_poly : ℕ → Polynomial (ResidueField S))
    (hP_coeff : ∀ k ≤ m, ∀ j : ℕ, (P_poly k).coeff j =
      if j ≤ (q_ceil + 1) * (m - k) then
        taylorCoeff hdim hspan f (Finsupp.single 0 ((q_ceil + 1) * (m - k) - j) +
          Finsupp.single 1 j + Finsupp.single 2 k)
      else 0)
    (hP_deg : ∀ k ≤ m, ((P_poly k).natDegree : ℚ) ≤ ((m - k : ℕ) : ℚ) * b₁)
    {c₀ : ResidueField S} (hreg : c₀ ≠ 0) (hP_m : P_poly m = Polynomial.C c₀)
    (A_bar : ℕ → D)
    (hπA : ∀ k ≤ m, A_bar k = lam_bar ^ k * ∑ l ∈ Finset.Icc k m,
      ((l.choose k : ℕ) : D) * gam_bar ^ (l - k) * ((P_poly l).map ι_k).eval w_bar)
    (hP_top_zero : ∀ l : ℕ, m - q_pow < l → l < m → P_poly l = 0)
    (h : Polynomial (ResidueField S))
    (hP_star_eq : Polynomial.C (-((m₀ : ResidueField S) * c₀)⁻¹) * P_poly (m - q_pow) = h ^ q_pow)
    (hπA_k₁ : A_bar (m - q_pow) = -lam_bar ^ (m - q_pow) * ι_k ((m₀ : ResidueField S) * c₀) *
      (((Polynomial.C (-((m₀ : ResidueField S) * c₀)⁻¹) * P_poly (m - q_pow)).map ι_k).eval w_bar -
        gam_bar ^ q_pow)) :
    ∃ k₀ < m, ∃ ν : ℕ,
      A_bar k₀ ∉ Ideal.span {v_bar} ^ (ν + 1) ∧
      (ν : ℚ) / ((m - k₀ : ℕ) : ℚ) ≤ b₁ ∧
      (2 ≤ q.natDegree → (ν : ℚ) / ((m - k₀ : ℕ) : ℚ) < b₁) := by
  classical
  set d := q.natDegree
  set k₁ := m - q_pow
  have hk₁_lt : k₁ < m := by omega
  have hsub_k₁ : m - k₁ = q_pow := by dsimp only [k₁]; omega
  have hm₀c₀_ne : (m₀ : ResidueField S) * c₀ ≠ 0 := mul_ne_zero hm₀_ne hreg
  let P_star : Polynomial (ResidueField S) :=
    Polynomial.C (-((m₀ : ResidueField S) * c₀)⁻¹) * P_poly k₁
  have hP_star_deg : (P_star.natDegree : ℚ) ≤ (q_pow : ℚ) * b₁ := by
    have hle1 : P_star.natDegree ≤ (P_poly k₁).natDegree := Polynomial.natDegree_C_mul_le _ _
    have hle2 := hP_deg k₁ hk₁_lt.le; rw [hsub_k₁] at hle2
    exact (Nat.cast_le.mpr hle1).trans hle2
  have hh_deg_b : (h.natDegree : ℚ) ≤ b₁ := by
    have hdeg_eq : P_star.natDegree = q_pow * h.natDegree := by
      rw [show P_star = h ^ q_pow from hP_star_eq, Polynomial.natDegree_pow]
    rw [hdeg_eq, Nat.cast_mul] at hP_star_deg
    exact le_of_mul_le_mul_left hP_star_deg (Nat.cast_pos.mpr (by omega))
  have hh_deg_n : h.natDegree ≤ q_ceil + 1 := by
    by_cases hh0 : h = 0
    · rw [hh0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hP0 : P_poly k₁ ≠ 0 := fun h0 ↦ by
        have : P_star = 0 := by dsimp only [P_star]; rw [h0, mul_zero]
        rw [show P_star = h ^ q_pow from hP_star_eq] at this
        exact hh0 (eq_zero_of_pow_eq_zero this)
      have hdeg_P : (P_poly k₁).natDegree ≤ (q_ceil + 1) * q_pow := by
        by_contra hgt; push Not at hgt
        have hne := Polynomial.leadingCoeff_ne_zero.mpr hP0
        rw [Polynomial.leadingCoeff, hP_coeff k₁ hk₁_lt.le, hsub_k₁,
          ite_eq_right_iff.mpr (fun h ↦ by omega)] at hne
        exact hne rfl
      have h1 : q_pow * h.natDegree ≤ (q_ceil + 1) * q_pow := by
        calc q_pow * h.natDegree = P_star.natDegree := by
              rw [show P_star = h ^ q_pow from hP_star_eq, Polynomial.natDegree_pow]
          _ ≤ (P_poly k₁).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ (q_ceil + 1) * q_pow := hdeg_P
      rw [mul_comm (q_ceil + 1)] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
  let Q_shift : ℕ → Polynomial (ResidueField S) := fun k ↦
    ∑ l ∈ Finset.Icc k m,
      ((l.choose k : ℕ) : Polynomial (ResidueField S)) * P_poly l * h ^ (l - k)
  have hQ_m : Q_shift m = Polynomial.C c₀ := by dsimp only [Q_shift]; simp [hP_m]
  have hex_Q : ∃ k < m, Q_shift k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprep.1 (isDiagonalSolvable_of_poly_shift_zero hdim hspan hq_pos hδ P_poly hP_coeff
      h hh_deg_n c₀ (fun k hk ↦ by
        split_ifs with hkm
        · subst hkm; exact hQ_m
        · exact hall k (by omega)))
  let nzQ : Finset ℕ := (Finset.range m).filter (fun k ↦ Q_shift k ≠ 0)
  have hnzQ : nzQ.Nonempty := by
    obtain ⟨k, hk_lt, hQk⟩ := hex_Q
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hQk⟩⟩
  set k₀ := nzQ.max' hnzQ
  have hk₀_mem_f := nzQ.max'_mem hnzQ
  have hk₀_lt : k₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem_f).1
  have hQk₀_ne : Q_shift k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem_f).2
  have hQ_above (j : ℕ) (h1 : k₀ < j) (h2 : j < m) : Q_shift j = 0 := by
    by_contra hne
    have hle := nzQ.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hne⟩)
    omega
  have hQ_deg : ((Q_shift k₀).natDegree : ℚ) ≤ ((m - k₀ : ℕ) : ℚ) * b₁ := by
    dsimp only [Q_shift]
    have hle_sum : ∀ S_f : Finset ℕ, (∀ l ∈ S_f, l ≤ m ∧ k₀ ≤ l) →
        ((∑ l ∈ S_f, ((l.choose k₀ : ℕ) : Polynomial (ResidueField S)) *
          P_poly l * h ^ (l - k₀)).natDegree : ℚ) ≤ ((m - k₀ : ℕ) : ℚ) * b₁ := by
      intro S_f; induction S_f using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty, Polynomial.natDegree_zero, Nat.cast_zero]
                 positivity
      | insert l S_f hl ih =>
        intro hS; rw [Finset.sum_insert hl]
        have hl_m := (hS l (Finset.mem_insert_self l S_f)).1
        have hl_k := (hS l (Finset.mem_insert_self l S_f)).2
        have hterm_deg : ((((l.choose k₀ : ℕ) : Polynomial (ResidueField S)) *
            P_poly l * h ^ (l - k₀)).natDegree : ℚ) ≤ ((m - k₀ : ℕ) : ℚ) * b₁ := by
          have h1 : (((l.choose k₀ : ℕ) : Polynomial (ResidueField S)) * P_poly l *
              h ^ (l - k₀)).natDegree ≤ (P_poly l).natDegree + (l - k₀) * h.natDegree := by
            calc _ ≤ (((l.choose k₀ : ℕ) : Polynomial (ResidueField S)) * P_poly l).natDegree +
                    (h ^ (l - k₀)).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (P_poly l).natDegree + (l - k₀) * h.natDegree := by
                have hc := Polynomial.natDegree_C_mul_le ((l.choose k₀ : ℕ) : ResidueField S)
                  (P_poly l)
                rw [Polynomial.C_eq_natCast] at hc
                exact Nat.add_le_add hc Polynomial.natDegree_pow_le
          have h1q : ((((l.choose k₀ : ℕ) : Polynomial (ResidueField S)) * P_poly l *
              h ^ (l - k₀)).natDegree : ℚ) ≤
              ((P_poly l).natDegree : ℚ) + ((l - k₀ : ℕ) : ℚ) * (h.natDegree : ℚ) := by
            exact_mod_cast h1
          have h2 := hP_deg l hl_m
          have h3 : ((l - k₀ : ℕ) : ℚ) * (h.natDegree : ℚ) ≤ ((l - k₀ : ℕ) : ℚ) * b₁ :=
            mul_le_mul_of_nonneg_left hh_deg_b (Nat.cast_nonneg _)
          have hsum_q : ((m - l : ℕ) : ℚ) + ((l - k₀ : ℕ) : ℚ) = ((m - k₀ : ℕ) : ℚ) := by
            exact_mod_cast (show (m - l) + (l - k₀) = m - k₀ by omega)
          linarith [show ((m - l : ℕ) : ℚ) * b₁ + ((l - k₀ : ℕ) : ℚ) * b₁ =
            ((m - k₀ : ℕ) : ℚ) * b₁ by rw [← add_mul, hsum_q]]
        have hrest := ih (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
        exact (Nat.cast_le.mpr (Polynomial.natDegree_add_le _ _)).trans (by
          rw [Nat.cast_max]; exact max_le hterm_deg hrest)
    exact hle_sum (Finset.Icc k₀ m) fun l hl ↦
      ⟨(Finset.mem_Icc.mp hl).2, (Finset.mem_Icc.mp hl).1⟩
  set γ' : D := gam_bar - (h.map ι_k).eval w_bar
  set s_g : ℕ := Nat.floor (b₁ / (d : ℚ)) + 1
  by_cases hγ_mem : γ' ∈ Ideal.span {v_bar} ^ s_g
  · set ν₂ : ℕ := Nat.floor (((m - k₀ : ℕ) : ℚ) * b₁ / (d : ℚ))
    have hν₂_le_sg : ν₂ + 1 ≤ (m - k₀) * s_g := by
      have hlt1 : b₁ / (d : ℚ) < (s_g : ℚ) := by
        dsimp only [s_g]; exact_mod_cast Nat.lt_floor_add_one (b₁ / (d : ℚ))
      have hlt2 : ((m - k₀ : ℕ) : ℚ) * b₁ / (d : ℚ) < (((m - k₀) * s_g : ℕ) : ℚ) := by
        rw [mul_div_assoc, Nat.cast_mul]
        exact mul_lt_mul_of_pos_left hlt1 (Nat.cast_pos.mpr (by omega))
      have hlt3 : ν₂ < (m - k₀) * s_g :=
        Nat.cast_lt.mp ((Nat.floor_le (by positivity)).trans_lt hlt2)
      omega
    have hγ_pow_mem : γ' ^ (m - k₀) ∈ Ideal.span {v_bar} ^ (ν₂ + 1) := by
      have h1 : γ' ^ (m - k₀) ∈ (Ideal.span {v_bar} ^ s_g) ^ (m - k₀) :=
        Ideal.pow_mem_pow hγ_mem (m - k₀)
      rw [← pow_mul, mul_comm s_g] at h1
      exact Ideal.pow_le_pow_right hν₂_le_sg h1
    have hπA_k₀ : A_bar k₀ = lam_bar ^ k₀ *
        (((Q_shift k₀).map ι_k).eval w_bar +
          ((m.choose k₀ : ℕ) : D) * ι_k c₀ * γ' ^ (m - k₀)) := by
      rw [hπA k₀ hk₀_lt.le]; congr 1
      have hgam_eq : gam_bar = γ' + (h.map ι_k).eval w_bar := by dsimp only [γ']; ring
      have hexp : ∑ l ∈ Finset.Icc k₀ m,
          ((l.choose k₀ : ℕ) : D) * gam_bar ^ (l - k₀) * ((P_poly l).map ι_k).eval w_bar =
          ∑ j ∈ Finset.Icc k₀ m,
            ((j.choose k₀ : ℕ) : D) * γ' ^ (j - k₀) * ((Q_shift j).map ι_k).eval w_bar := by
        have hL (l : ℕ) (hl : l ∈ Finset.Icc k₀ m) :
            ((l.choose k₀ : ℕ) : D) * gam_bar ^ (l - k₀) * ((P_poly l).map ι_k).eval w_bar =
            ∑ j ∈ Finset.Icc k₀ l,
              ((j.choose k₀ : ℕ) : D) * ((l.choose j : ℕ) : D) *
                γ' ^ (j - k₀) * ((h.map ι_k).eval w_bar) ^ (l - j) *
                ((P_poly l).map ι_k).eval w_bar := by
          have hlk : k₀ ≤ l := (Finset.mem_Icc.mp hl).1
          rw [hgam_eq, add_pow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_bij (fun r _ ↦ k₀ + r) ?_ ?_ ?_ ?_
          · intro r hr; have := Finset.mem_range.mp hr
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro r₁ _ r₂ _ h; omega
          · intro j hj; have := Finset.mem_Icc.mp hj
            exact ⟨j - k₀, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r hr
            have hr_le : r ≤ l - k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsub1 : k₀ + r - k₀ = r := by omega
            have hsub2 : l - (k₀ + r) = l - k₀ - r := by omega
            have hch : l.choose k₀ * (l - k₀).choose r =
                (k₀ + r).choose k₀ * l.choose (k₀ + r) := by
              have h1 := Nat.choose_mul (n := l) (by omega : k₀ ≤ k₀ + r)
              rw [hsub1] at h1; rw [← h1, mul_comm]
            rw [hsub1, hsub2]
            have hchD : ((l.choose k₀ : ℕ) : D) * (((l - k₀).choose r : ℕ) : D) =
                (((k₀ + r).choose k₀ : ℕ) : D) * ((l.choose (k₀ + r) : ℕ) : D) := by
              rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
            linear_combination γ' ^ r * ((h.map ι_k).eval w_bar) ^ (l - k₀ - r) *
              ((P_poly l).map ι_k).eval w_bar * hchD
        rw [Finset.sum_congr rfl hL]
        let Term : ℕ → ℕ → D := fun l j ↦
          ((j.choose k₀ : ℕ) : D) * ((l.choose j : ℕ) : D) *
            γ' ^ (j - k₀) * ((h.map ι_k).eval w_bar) ^ (l - j) *
            ((P_poly l).map ι_k).eval w_bar
        change ∑ l ∈ Finset.Icc k₀ m, ∑ j ∈ Finset.Icc k₀ l, Term l j = _
        have hL' : ∀ l ∈ Finset.Icc k₀ m, ∑ j ∈ Finset.Icc k₀ l, Term l j =
            ∑ j ∈ Finset.Icc k₀ m, if j ≤ l then Term l j else 0 := fun l hl ↦ by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
          have := (Finset.mem_Icc.mp hl).2; omega
        rw [Finset.sum_congr rfl hL', Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc k₀ m).filter (fun l ↦ j ≤ l) = Finset.Icc j m := by
          ext l; simp only [Finset.mem_filter, Finset.mem_Icc]
          have := (Finset.mem_Icc.mp hj).1; omega
        rw [hfilt]; dsimp only [Q_shift]
        rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [Term]; simp only [Polynomial.coe_evalRingHom]
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.map_natCast, Polynomial.eval_natCast]; ring
      rw [hexp]
      have hIcc : Finset.Icc k₀ m = insert k₀ (insert m (Finset.Ioo k₀ m)) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hIoo0 : ∑ j ∈ Finset.Ioo k₀ m,
          ((j.choose k₀ : ℕ) : D) * γ' ^ (j - k₀) * ((Q_shift j).map ι_k).eval w_bar = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_Ioo.mp hj
          rw [hQ_above j this.1 this.2, Polynomial.map_zero, Polynomial.eval_zero, mul_zero]
      rw [hIoo0, add_zero, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
        one_mul, hQ_m, Polynomial.map_C, Polynomial.eval_C]; ring
    have hQ_not : ((Q_shift k₀).map ι_k).eval w_bar ∉ Ideal.span {v_bar} ^ (ν₂ + 1) := by
      intro hmem
      have hdvd := dvd_pow_of_eval_mem_span_pow ι_k hv_bar_ne hv_bar_span hq_irr hπ_v'
        (Q_shift k₀) (ν₂ + 1) hmem
      have hle := Polynomial.natDegree_le_of_dvd hdvd hQk₀_ne
      rw [Polynomial.natDegree_pow] at hle
      have hlt_q : ((Q_shift k₀).natDegree : ℚ) < (((ν₂ + 1) * d : ℕ) : ℚ) := by
        have hfl : ((m - k₀ : ℕ) : ℚ) * b₁ / (d : ℚ) < ((ν₂ + 1 : ℕ) : ℚ) := by
          dsimp only [ν₂]; exact_mod_cast Nat.lt_floor_add_one _
        have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_iff₀ hd_q] at hfl
        have h1 : ((m - k₀ : ℕ) : ℚ) * b₁ < (((ν₂ + 1) * d : ℕ) : ℚ) := by
          rw [Nat.cast_mul]; exact hfl
        exact hQ_deg.trans_lt h1
      have hlt_nat : (Q_shift k₀).natDegree < (ν₂ + 1) * d := Nat.cast_lt.mp hlt_q
      change (ν₂ + 1) * d ≤ (Q_shift k₀).natDegree at hle
      omega
    have hA_not : A_bar k₀ ∉ Ideal.span {v_bar} ^ (ν₂ + 1) := by
      intro hmem; apply hQ_not
      rw [hπA_k₀] at hmem
      obtain ⟨u_l, hu_l⟩ := hlam_u.pow k₀
      have h1 := Ideal.mul_mem_left _ (↑u_l⁻¹ : D) hmem
      rw [← hu_l, ← mul_assoc, Units.inv_mul, one_mul] at h1
      have h2 := sub_mem h1 (Ideal.mul_mem_left _ (((m.choose k₀ : ℕ) : D) * ι_k c₀) hγ_pow_mem)
      simpa using h2
    have hpos : (0 : ℚ) < ((m - k₀ : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hν₂_bound : (ν₂ : ℚ) / ((m - k₀ : ℕ) : ℚ) ≤ b₁ / (d : ℚ) := by
      rw [div_le_iff₀ hpos]
      have hfl : (ν₂ : ℚ) ≤ ((m - k₀ : ℕ) : ℚ) * b₁ / (d : ℚ) := Nat.floor_le (by positivity)
      linarith [show b₁ / (d : ℚ) * ((m - k₀ : ℕ) : ℚ) =
        ((m - k₀ : ℕ) : ℚ) * b₁ / (d : ℚ) by ring]
    exact ⟨k₀, hk₀_lt, ν₂, hA_not,
      hν₂_bound.trans (div_le_self hb₁_nn (by exact_mod_cast hd_pos)),
      fun hd2 ↦ hν₂_bound.trans_lt (div_lt_self hb₁_pos (by exact_mod_cast hd2))⟩
  · have hπA_k₁_pow : A_bar k₁ = lam_bar ^ k₁ * ι_k ((m₀ : ResidueField S) * c₀) * γ' ^ q_pow := by
      rw [hπA_k₁, hP_star_eq, Polynomial.map_pow, Polynomial.eval_pow,
        ← hfrob ((h.map ι_k).eval w_bar) gam_bar]
      have hneg : ((h.map ι_k).eval w_bar - gam_bar) ^ q_pow = -(γ' ^ q_pow) := by
        have hsub := hfrob ((h.map ι_k).eval w_bar) gam_bar
        have hsub' := hfrob gam_bar ((h.map ι_k).eval w_bar)
        dsimp only [γ']; rw [hsub, hsub']; ring
      rw [hneg]; ring
    set ν₁ : ℕ := q_pow * (s_g - 1)
    have hγ_pow_not : γ' ^ q_pow ∉ Ideal.span {v_bar} ^ (ν₁ + 1) := by
      intro hmem; apply hγ_mem
      have hstep : ∀ (t : ℕ) (x : D), x ^ q_pow ∈ Ideal.span {v_bar} ^ (q_pow * t + 1) →
          x ∈ Ideal.span {v_bar} ^ (t + 1) := by
        intro t; induction t with
        | zero =>
          intro x hx; rw [mul_zero] at hx; rw [zero_add, pow_one] at hx ⊢
          rw [hv_bar_span] at hx ⊢
          exact (IsLocalRing.maximalIdeal.isMaximal D).isPrime.mem_of_pow_mem q_pow hx
        | succ t iht =>
          intro x hx
          have hx1 : x ∈ Ideal.span {v_bar} := by
            rw [hv_bar_span]
            exact (IsLocalRing.maximalIdeal.isMaximal D).isPrime.mem_of_pow_mem q_pow
              (hv_bar_span ▸ Ideal.pow_le_self (by omega) hx)
          rw [Ideal.mem_span_singleton] at hx1
          obtain ⟨y, rfl⟩ := hx1
          rw [mul_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
          obtain ⟨r, hr⟩ := hx
          have hy_pow : y ^ q_pow ∈ Ideal.span {v_bar} ^ (q_pow * t + 1) := by
            rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
            refine ⟨r, mul_left_cancel₀ (pow_ne_zero q_pow hv_bar_ne) ?_⟩
            rw [hr, ← mul_assoc, ← pow_add]; congr 2; ring
          have hy_mem := iht y hy_pow
          rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hy_mem
      have hsg_eq : (s_g - 1) + 1 = s_g := by dsimp only [s_g]; omega
      rw [← hsg_eq]; exact hstep (s_g - 1) γ' hmem
    have hA_not : A_bar k₁ ∉ Ideal.span {v_bar} ^ (ν₁ + 1) := by
      intro hmem; apply hγ_pow_not
      rw [hπA_k₁_pow] at hmem
      obtain ⟨u_1, hu_1⟩ := (hlam_u.pow k₁).mul ((isUnit_iff_ne_zero.mpr hm₀c₀_ne).map ι_k)
      have h1 := Ideal.mul_mem_left _ (↑u_1⁻¹ : D) hmem
      rwa [← hu_1, ← mul_assoc, Units.inv_mul, one_mul] at h1
    have hratio : (ν₁ : ℚ) / ((m - k₁ : ℕ) : ℚ) = (Nat.floor (b₁ / (d : ℚ)) : ℚ) := by
      rw [hsub_k₁]; dsimp only [ν₁, s_g]
      rw [Nat.add_sub_cancel, Nat.cast_mul,
        mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (by omega : 0 < q_pow)).ne']
    have hfl_le : (Nat.floor (b₁ / (d : ℚ)) : ℚ) ≤ b₁ / (d : ℚ) :=
      Nat.floor_le (div_nonneg hb₁_nn (Nat.cast_nonneg d))
    exact ⟨k₁, hk₁_lt, ν₁, hA_not,
      by rw [hratio]; exact hfl_le.trans (div_le_self hb₁_nn (by exact_mod_cast hd_pos)),
      fun hd2 ↦ by rw [hratio]; exact hfl_le.trans_lt (div_lt_self hb₁_pos (by exact_mod_cast hd2))⟩

/-- Case B2a (`P_star` is not a `q_pow`-th power): apply the Frobenius polynomial lemmas to obtain
`ν` with `A_bar k₁ ∉ (v_bar)^{ν + 1}` and `ν / q_pow ≤ b₁` (strict when `2 ≤ deg q`). -/
private lemma translate_u_caseB_frob_exists {k : Type*} [Field k]
    {D : Type*} [CommRing D] [IsDomain D] [IsLocalRing D]
    (ι_k : k →+* D) {v_bar w_bar gam_bar A_k₁ u_k₁ : D}
    (hv_bar_ne : v_bar ≠ 0) (hv_bar_span : Ideal.span {v_bar} = maximalIdeal D)
    {q : Polynomial k} (hq_monic : q.Monic) (hq_irr : Irreducible q)
    (hd_pos : 1 ≤ q.natDegree) (hπ_v' : v_bar = (q.map ι_k).eval w_bar)
    (hres_gen_D : ∀ y : ResidueField D, ∃ h : Polynomial k,
      (h.map ((residue D).comp ι_k)).eval (residue D w_bar) = y)
    {q_pow : ℕ} (hqp_pos : 1 ≤ q_pow)
    (hfrob : ∀ x y : D, (x - y) ^ q_pow = x ^ q_pow - y ^ q_pow)
    {P_star : Polynomial k} (hpow : ∀ h : Polynomial k, P_star ≠ h ^ q_pow)
    {b₁ : ℚ} (hb₁_nn : 0 ≤ b₁) (hb₁_gt1 : 1 < b₁)
    (hP_star_deg : (P_star.natDegree : ℚ) ≤ (q_pow : ℚ) * b₁)
    (hA_eq : A_k₁ = u_k₁ * ((P_star.map ι_k).eval w_bar - gam_bar ^ q_pow))
    (hu_k₁ : IsUnit u_k₁) :
    ∃ ν : ℕ, A_k₁ ∉ Ideal.span {v_bar} ^ (ν + 1) ∧
      (ν : ℚ) / (q_pow : ℚ) ≤ b₁ ∧
      (2 ≤ q.natDegree → (ν : ℚ) / (q_pow : ℚ) < b₁) := by
  set d := q.natDegree
  by_cases hd1 : d = 1
  · set ν := Nat.floor ((q_pow : ℚ) * b₁)
    have hdeg_lt : P_star.natDegree < ν + 1 :=
      Nat.cast_lt.mp (hP_star_deg.trans_lt (by
        dsimp only [ν]; exact_mod_cast Nat.lt_floor_add_one ((q_pow : ℚ) * b₁)))
    have hnot_frob := frobenius_poly_not_mem_span_pow_deg_one ι_k hv_bar_ne hv_bar_span
      hq_monic hq_irr hd1 hπ_v' hres_gen_D hqp_pos hfrob hpow hdeg_lt gam_bar
    have hA_not : A_k₁ ∉ Ideal.span {v_bar} ^ (ν + 1) := by
      intro hmem; apply hnot_frob
      rw [hA_eq] at hmem; obtain ⟨u_1, hu_1⟩ := hu_k₁
      have h1 := Ideal.mul_mem_left _ (↑u_1⁻¹ : D) hmem
      rwa [← hu_1, ← mul_assoc, Units.inv_mul, one_mul] at h1
    have hle : (ν : ℚ) / (q_pow : ℚ) ≤ b₁ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < q_pow)), mul_comm]
      exact Nat.floor_le (by positivity)
    exact ⟨ν, hA_not, hle, fun hd2 ↦ by omega⟩
  · have hd2 : 2 ≤ d := by omega
    set r := Nat.floor (b₁ / (d : ℚ))
    set s := r + 1
    have hs_pos : 1 ≤ s := Nat.succ_pos r
    have hdeg_lt : P_star.natDegree < q_pow * d * s := by
      have hlt1 : b₁ / (d : ℚ) < (s : ℚ) := by
        dsimp only [s, r]; exact_mod_cast Nat.lt_floor_add_one (b₁ / (d : ℚ))
      have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
      have hlt2 : b₁ < (s : ℚ) * (d : ℚ) := (div_lt_iff₀ hd_q).mp hlt1
      have hlt3 : (q_pow : ℚ) * b₁ < ((q_pow * d * s : ℕ) : ℚ) := by
        have hqp_pos_q : (0 : ℚ) < (q_pow : ℚ) := Nat.cast_pos.mpr (by omega)
        push_cast; nlinarith
      exact Nat.cast_lt.mp (hP_star_deg.trans_lt hlt3)
    have hnot_frob := frobenius_poly_not_mem_span_pow ι_k hv_bar_ne hv_bar_span
      hq_monic hq_irr hπ_v' hres_gen_D hqp_pos hfrob hpow hs_pos hdeg_lt gam_bar
    set ν := q_pow * s - 1
    have hν_succ : ν + 1 = q_pow * s := Nat.sub_add_cancel (by nlinarith)
    have hA_not : A_k₁ ∉ Ideal.span {v_bar} ^ (ν + 1) := by
      intro hmem; apply hnot_frob
      rw [hA_eq, hν_succ] at hmem; obtain ⟨u_1, hu_1⟩ := hu_k₁
      have h1 := Ideal.mul_mem_left _ (↑u_1⁻¹ : D) hmem
      rwa [← hu_1, ← mul_assoc, Units.inv_mul, one_mul] at h1
    have hstrict : (ν : ℚ) / (q_pow : ℚ) < b₁ := by
      have hqp_q : (0 : ℚ) < (q_pow : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ hqp_q]
      have hν_q : (ν : ℚ) = (q_pow : ℚ) * (s : ℚ) - 1 := by
        have h1 : 1 ≤ q_pow * s := by nlinarith
        dsimp only [ν]; rw [Nat.cast_sub h1]; push_cast; rfl
      rw [hν_q]
      have hr_le : (2 : ℚ) * (r : ℚ) ≤ b₁ := by
        have hfl : (r : ℚ) ≤ b₁ / (d : ℚ) := Nat.floor_le (div_nonneg hb₁_nn (Nat.cast_nonneg d))
        have hd_q : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2
        have h1 : (r : ℚ) * (d : ℚ) ≤ b₁ :=
          (le_div_iff₀ (by linarith : (0 : ℚ) < (d : ℚ))).mp hfl
        nlinarith [Nat.cast_nonneg (α := ℚ) r]
      by_cases hr0 : r = 0
      · have hs1 : (s : ℚ) = 1 := by dsimp only [s]; rw [hr0]; simp
        rw [hs1]; nlinarith
      · have hs_le : (s : ℚ) ≤ b₁ := by
          have hr1 : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hr0)
          dsimp only [s]; push_cast; linarith
        nlinarith
    exact ⟨ν, hA_not, hstrict.le, fun _ ↦ hstrict⟩

/-- **Universal Row 5 Theorem (`u`-Chart Translated Blowup with Arbitrary Irreducible `q`)**:
Under `φ u = u'`, `φ v = u' * w'`, `φ z = u' * z'`, `v' = Q(w')` with `q = Q mod 𝔪` monic
irreducible of degree `d ≥ 1`, `ResidueField S'` generated over `ResidueField S` by `w'`,
`IsHironakaPrepared (u, v, z) f m`, `initialForm f = C c * X 2 ^ m`, `leftmostA < 1`, and ANY
re-preparation `z' ↦ z''` (`Δ(z'') ⊆ Δ(z')`):
1. `polyhedronPoints (u', v', z'') f' m` is nonempty,
2. `leftmostA (u', v', z'') f' m + 1 = deltaInv (u, v, z) f m`,
3. `leftmostB (u', v', z'') f' m ≤ leftmostB (u, v, z) f m` (and `leftmostBNat` is non-increasing),
4. If `2 ≤ q.natDegree`, BOTH `leftmostB` and `leftmostBNat` **strictly decrease**. -/
theorem pointBlowup_u_translate_prepared_leftmostB_le
    [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' z'' w' : S'}
    (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (hspan'' : Ideal.span {u', v', z''} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ]
    (hres_gen : ∀ y : ResidueField S', ∃ h : Polynomial (ResidueField S),
      (h.map (ResidueField.map φ)).eval (residue S' w') = y)
    {m : ℕ} (hm : 1 ≤ m)
    {Q : Polynomial S} (hQ_monic : Q.Monic)
    (hq_irr : Irreducible (Q.map (residue S)))
    (hφu : φ u = u') (hφv : φ v = u' * w') (hφz : φ z = u' * z')
    (hv'_eq : v' = (Q.map φ).eval w')
    {f : S} {f' : S'} (hf : f ∈ maximalIdeal S ^ m) (hf' : f' ∈ maximalIdeal S' ^ m)
    (hf_eq : φ f = u' ^ m * f')
    (hprep : IsHironakaPrepared hdim hspan f m)
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0)
    {c : ResidueField S} (hinit : initialForm hdim hspan m hf = C c * X 2 ^ m)
    (hleft_lt1 : leftmostA hdim hspan f m < 1)
    (hsub_Δ : ∀ p, inNewtonPolyhedron u' v' z'' f' m p →
      inNewtonPolyhedron u' v' z' f' m p) :
    (polyhedronPoints hdim' hspan'' f' m).Nonempty ∧
    leftmostA hdim' hspan'' f' m + 1 = deltaInv hdim hspan f m ∧
    leftmostB hdim' hspan'' f' m ≤ leftmostB hdim hspan f m ∧
    leftmostBNat hdim' hspan'' f' m ≤ leftmostBNat hdim hspan f m ∧
    (2 ≤ (Q.map (residue S)).natDegree →
      leftmostB hdim' hspan'' f' m < leftmostB hdim hspan f m ∧
      leftmostBNat hdim' hspan'' f' m < leftmostBNat hdim hspan f m) := by
  classical
  set q : Polynomial (ResidueField S) := Q.map (residue S)
  have hq_monic : q.Monic := hQ_monic.map (residue S)
  set d : ℕ := q.natDegree
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    hq_irr.not_isUnit ((Polynomial.eq_one_of_monic_natDegree_zero hq_monic h0) ▸ isUnit_one)
  have hne : (polyhedronPoints hdim hspan f m).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun he ↦ by
      rw [(leftmostA_eq_top_iff hdim hspan f m).mpr he] at hleft_lt1
      exact not_lt_of_ge le_top hleft_lt1
  obtain ⟨a₁, b₁, ha₁_nn, hb₁_nn, hA₁, hB₁, _, _, _⟩ := exists_leftmostVertex hdim hspan f m hne
  have ha₁_lt1 : a₁ < 1 := WithTop.coe_lt_coe.mp (hA₁ ▸ hleft_lt1)
  have h1lt_δ := one_lt_deltaInv_of_initialForm_X2 hdim hspan hf hinit
  cases hδ : deltaInv hdim hspan f m with
  | top => exact absurd hδ ((deltaInv_eq_top_iff hdim hspan f m).not.mpr
      (Set.nonempty_iff_ne_empty.mp hne))
  | coe δ =>
    have hδ_gt1 : 1 < δ := WithTop.coe_lt_coe.mp (hδ ▸ h1lt_δ)
    have hδ_pos : 0 < δ := by linarith
    have hδ_le_ab : δ ≤ a₁ + b₁ := by
      have h1 := deltaInv_le_leftmostA_add_leftmostB hdim hspan f m hne
      rw [hδ, hA₁, hB₁] at h1; exact WithTop.coe_le_coe.mp h1
    have hb₁_pos : 0 < b₁ := by linarith
    set a' : ℚ := δ - 1
    have ha'_pos : 0 < a' := by dsimp only [a']; linarith
    have hφv' : φ v = u' * (v' + (w' - v')) := by rw [hφv]; ring
    obtain ⟨hge_z', hge_z''⟩ := pointBlowup_u_translate_leftmostA_ge hdim hdim' hspan hspan'
      hspan'' φ hφu hφv' hφz hf hf_eq hsub_Δ
    have hfw_both : ∀ (z_c : S') (hsp_c : Ideal.span {u', v', z_c} = maximalIdeal S'),
        deltaInv hdim hspan f m ≤ leftmostA hdim' hsp_c f' m + 1 →
        ∀ β' : ℚ, 0 < β' → f' ∈ weightedIdeal u' v' z_c a'⁻¹ β' m := by
      intro z_c hsp_c hge β' hβ'
      rw [mem_weightedIdeal_iff_polyhedronPoints hdim' hsp_c (inv_pos.mpr ha'_pos) hβ' m f']
      intro p hp
      have hp_nn := (polyhedronPoints_subset_newtonPolyhedron hdim' hsp_c f' m hp).2.1
      have ha_le : a' ≤ p.1 := by
        have h1 : (δ : WithTop ℚ) ≤ (p.1 : WithTop ℚ) + 1 :=
          (hδ ▸ hge).trans (add_le_add (leftmostA_le_projPoint hdim' hsp_c f' m hp) le_rfl)
        have h2 : δ ≤ p.1 + 1 := WithTop.coe_le_coe.mp h1
        dsimp only [a']; linarith
      have h1 : (1 : ℚ) ≤ p.1 * a'⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div ha'_pos]; exact ha_le
      nlinarith
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have hf_not : f ∉ maximalIdeal S ^ (m + 1) := fun hmem ↦ by
        have hgt := (mem_weightedIdealGT_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one
          (m : ℚ) f).mp (by
            have hle : maximalIdeal S ^ (m + 1) ≤ weightedIdealGT u v z 1 1 m := by
              rw [← hspan, ← weightedIdeal_one_one_eq_pow]
              exact weightedIdeal_le_weightedIdealGT_of_lt u v z 1 1
                (by exact_mod_cast Nat.lt_succ_self m)
            exact hle hmem) (Finsupp.single 2 m) hreg
        rw [monomialWeight_def] at hgt; simp at hgt
      rw [hc0, map_zero, zero_mul] at hinit
      exact hf_not ((initialForm_eq_zero_iff hdim hspan m hf).mp hinit)
    have hreg' := translate_taylorCoeff_zpow_ne_zero hdim hdim' hspan hspan' φ hφu hφv hφz
      hf hf' hf_eq hc_ne hinit
    have hreg'' := taylorCoeff_zpow_ne_zero_of_param_change hdim' hspan' hspan'' hf' hreg'
    obtain ⟨lam, gam, hz'_eq⟩ := exists_unit_mul_add_pow_ceil hdim' hspan' hspan'' hm ha'_pos
      (hfw_both z' hspan' hge_z') (hfw_both z'' hspan'' hge_z'') hreg''
    set q_ceil : ℕ := Nat.ceil a'
    have hq_ceil_ge : a' ≤ (q_ceil : ℚ) := Nat.le_ceil a'
    let K : Finset ℕ :=
      (Finset.range (m + 1)).filter fun k ↦ ∃ i : ℕ, (i : ℚ) = a' * ((m - k : ℕ) : ℚ)
    let i_of : ℕ → ℕ := fun k ↦ Nat.floor (a' * ((m - k : ℕ) : ℚ))
    have hK_spec : ∀ k ∈ K, k ≤ m ∧ (i_of k : ℚ) = a' * ((m - k : ℕ) : ℚ) := by
      intro k hk; have hkf := Finset.mem_filter.mp hk
      refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hkf.1), ?_⟩
      obtain ⟨i, hi⟩ := hkf.2; dsimp only [i_of]; rw [← hi, Nat.floor_natCast]
    have hm_in_K : m ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), ⟨0, by simp⟩⟩
    let d_of : ℕ → ℕ := fun k ↦ i_of k + (m - k)
    have hd_of_eq (k : ℕ) (hk : k ∈ K) : (d_of k : ℚ) = δ * ((m - k : ℕ) : ℚ) := by
      dsimp only [d_of]; push_cast; rw [(hK_spec k hk).2]; dsimp only [a']; ring
    let P_poly : ℕ → Polynomial (ResidueField S) := fun k ↦
      ∑ j ∈ Finset.range (d_of k + 1),
        Polynomial.C (taylorCoeff hdim hspan f
          (Finsupp.single 0 (d_of k - j) + Finsupp.single 1 j + Finsupp.single 2 k)) *
          Polynomial.X ^ j
    have hP_coeff (k j : ℕ) : (P_poly k).coeff j =
        if j ≤ d_of k then
          taylorCoeff hdim hspan f
            (Finsupp.single 0 (d_of k - j) + Finsupp.single 1 j + Finsupp.single 2 k)
        else 0 := by
      dsimp only [P_poly]; rw [Polynomial.finsetSum_coeff]
      split_ifs with hle
      · rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hrj
          rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hrj
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      · exact Finset.sum_eq_zero fun r hr ↦ by
          have := Finset.mem_range.mp hr
          rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hP_deg (k : ℕ) (hk : k ∈ K) :
        ((P_poly k).natDegree : ℚ) ≤ ((m - k : ℕ) : ℚ) * b₁ := by
      by_cases hPk0 : P_poly k = 0
      · rw [hPk0, Polynomial.natDegree_zero, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hb₁_nn
      · have hne_lead : (P_poly k).coeff (P_poly k).natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hPk0
        rw [hP_coeff] at hne_lead
        split_ifs at hne_lead with hle
        · by_cases hkm : k < m
          · set s_l : Fin 3 →₀ ℕ := Finsupp.single 0 (d_of k - (P_poly k).natDegree) +
              Finsupp.single 1 (P_poly k).natDegree + Finsupp.single 2 k
            have hs_mem : projPoint m s_l ∈ polyhedronPoints hdim hspan f m :=
              ⟨s_l, by simpa [s_l] using hkm, hne_lead, rfl⟩
            have hA_le : a₁ ≤ (projPoint m s_l).1 :=
              WithTop.coe_le_coe.mp (hA₁ ▸ leftmostA_le_projPoint hdim hspan f m hs_mem)
            have hsum_eq : (projPoint m s_l).1 + (projPoint m s_l).2 = δ := by
              rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div]
              have h0 : s_l 0 = d_of k - (P_poly k).natDegree := by simp [s_l]
              have h1 : s_l 1 = (P_poly k).natDegree := by simp [s_l]
              have h2 : s_l 2 = k := by simp [s_l]
              rw [h0, h1, h2, ← Nat.cast_add, Nat.sub_add_cancel hle, hd_of_eq k hk,
                ← Nat.cast_sub hkm.le,
                mul_div_cancel_right₀ δ (Nat.cast_pos.mpr (by omega : 0 < m - k)).ne']
            have hB_le : (projPoint m s_l).2 ≤ b₁ := by linarith
            rw [projPoint_snd_eq] at hB_le
            have h1 : s_l 1 = (P_poly k).natDegree := by simp [s_l]
            have h2 : s_l 2 = k := by simp [s_l]
            rw [h1, h2, ← Nat.cast_sub hkm.le] at hB_le
            have hpos : (0 : ℚ) < ((m - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
            have := (div_le_iff₀ hpos).mp hB_le; linarith
          · have hkeq : k = m := by have := (hK_spec k hk).1; omega
            have hd0 : d_of k = 0 := by
              have hthis := hd_of_eq k hk
              rw [hkeq, Nat.sub_self, Nat.cast_zero, mul_zero] at hthis
              exact Nat.cast_eq_zero.mp (hkeq ▸ hthis)
            have hdeg0 : (P_poly k).natDegree = 0 := by omega
            rw [hdeg0, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) hb₁_nn
        · exact absurd rfl hne_lead
    have hP_m : P_poly m = Polynomial.C (taylorCoeff hdim hspan f (Finsupp.single 2 m)) := by
      have hd0 : d_of m = 0 := by
        have := hd_of_eq m hm_in_K; rw [Nat.sub_self, Nat.cast_zero, mul_zero] at this
        exact Nat.cast_eq_zero.mp this
      ext j; rw [hP_coeff, hd0, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · omega
      · subst h2; omega
      · rfl
    have hex_P_ne : ∃ k ∈ K, k < m ∧ P_poly k ≠ 0 := by
      obtain ⟨p, hp, hp_sum⟩ := exists_min_sum_point hdim hspan f m hδ
      obtain ⟨s, hs_lt, hcs, hp_eq⟩ := hp
      rw [hp_eq, projPoint_fst_eq, projPoint_snd_eq, ← add_div] at hp_sum
      have hpos : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs_lt)
      have hsum_q : (s 0 : ℚ) + (s 1 : ℚ) = δ * ((m - s 2 : ℕ) : ℚ) := by
        rw [Nat.cast_sub hs_lt.le]; exact (div_eq_iff hpos.ne').mp hp_sum
      have ha'_q : ((s 0 + s 1 + s 2 - m : ℕ) : ℚ) = a' * ((m - s 2 : ℕ) : ℚ) := by
        have hge_m : m ≤ s 0 + s 1 + s 2 := by
          have : ((m : ℚ) : ℚ) < ((s 0 + s 1 + s 2 : ℕ) : ℚ) := by
            push_cast; rw [hsum_q, Nat.cast_sub hs_lt.le]; nlinarith
          exact Nat.le_of_lt (Nat.cast_lt.mp this)
        rw [Nat.cast_sub hge_m]; push_cast; rw [hsum_q, Nat.cast_sub hs_lt.le]
        dsimp only [a']; ring
      have hs2_in : s 2 ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs_lt.le), ⟨s 0 + s 1 + s 2 - m, ha'_q⟩⟩
      refine ⟨s 2, hs2_in, hs_lt, fun h0 ↦ hcs ?_⟩
      have hc0 := congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff (s 1)) h0
      rw [hP_coeff, Polynomial.coeff_zero] at hc0
      have hd_eq : d_of (s 2) = s 0 + s 1 := by
        have := hd_of_eq (s 2) hs2_in; rw [← hsum_q] at this
        exact Nat.cast_injective (by exact_mod_cast this)
      rw [ite_eq_left_iff.mpr (fun h ↦ by omega)] at hc0
      have hs_eq : Finsupp.single (0 : Fin 3) (d_of (s 2) - s 1) + Finsupp.single 1 (s 1) +
          Finsupp.single 2 (s 2) = s := by ext i; fin_cases i <;> simp [hd_eq]
      rwa [hs_eq] at hc0
    let P_lift : ℕ → S' := fun k ↦
      ∑ j ∈ Finset.range (d_of k + 1), φ (residueSection S ((P_poly k).coeff j)) * w' ^ j
    let A : ℕ → S' := fun k ↦
      if (q_ceil : ℚ) = a' then
        ∑ l ∈ K.filter (fun l ↦ k ≤ l),
          ((l.choose k : ℕ) : S') * (lam : S') ^ k * gam ^ (l - k) * P_lift l
      else
        (lam : S') ^ k * P_lift k
    have hmod_f' : f' - ∑ k ∈ K, A k * u' ^ (i_of k) * z'' ^ k ∈ strictUZIdeal u' z'' a' m :=
      translate_u_face_mod_strictUZIdeal hdim hdim' hspan hspan' φ hφu hφv hφz hf hf_eq
        hδ_pos hδ rfl ha'_pos hz'_eq hq_ceil_ge K i_of d_of
        (fun k ↦ by simp [K, a']) hK_spec (fun _ ↦ rfl)
        P_poly hP_coeff P_lift A (fun _ ↦ rfl) (fun _ ↦ rfl)
    -- Pass to the DVR `D := S' ⧸ Ideal.span {u', z''}` with uniformizer `v̄ = q(w̄)`.
    let I_uz : Ideal S' := Ideal.span {u', z''}
    have hspan_uzv : Ideal.span ({u', z'', v'} : Set S') = maximalIdeal S' := by
      have hset : ({u', z'', v'} : Set S') = {u', v', z''} := by ext x; simp [or_comm]
      rw [hset, hspan'']
    obtain ⟨hregD, hv_bar_ne, hv_bar_span⟩ := quotient_pair_regular_dvr hdim' hspan_uzv
    let D := S' ⧸ I_uz
    let π : S' →+* D := Ideal.Quotient.mk I_uz
    have hker_φ : maximalIdeal S ≤ RingHom.ker (π.comp φ) := by
      rw [← hspan, Ideal.span_le]
      rintro x (rfl | rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφu]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφv]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right w' _ (Ideal.subset_span (by simp)))
      · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφz]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right z' _ (Ideal.subset_span (by simp)))
    let ι_k : ResidueField S →+* D := Ideal.Quotient.lift (maximalIdeal S) (π.comp φ) hker_φ
    have hι_res (s : S) : ι_k (residue S s) = π (φ s) := rfl
    have hπ_Plift (l : ℕ) : π (P_lift l) = ((P_poly l).map ι_k).eval (π w') := by
      dsimp only [P_lift]; rw [map_sum]
      have hdeg_le : (P_poly l).natDegree ≤ d_of l := by
        by_cases h0 : P_poly l = 0
        · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · by_contra hgt; push Not at hgt
          have hne := Polynomial.leadingCoeff_ne_zero.mpr h0
          rw [Polynomial.leadingCoeff, hP_coeff, ite_eq_right_iff.mpr (fun h ↦ by omega)] at hne
          exact hne rfl
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' ι_k (Nat.lt_succ_of_le hdeg_le)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, ← hι_res, residue_residueSection]
    have hπ_v' : π v' = (q.map ι_k).eval (π w') := by
      rw [hv'_eq, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
      dsimp only [q]; rw [Polynomial.eval₂_map]
      congr 1
    have hres_gen_D : ∀ y : ResidueField D,
        ∃ h : Polynomial (ResidueField S),
          (h.map ((residue D).comp ι_k)).eval (residue D (π w')) = y := by
      intro y
      obtain ⟨d0, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective d0
      obtain ⟨h, hh⟩ := hres_gen (residue S' s')
      refine ⟨h, ?_⟩
      have hI_le : I_uz ≤ maximalIdeal S' :=
        Ideal.span_le.mpr (by
          rintro x (rfl | rfl) <;> exact hspan'' ▸ Ideal.subset_span (by simp))
      have hker_res : maximalIdeal S' ≤ RingHom.ker ((residue D).comp π) := fun x hx ↦ by
        rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, ← hv_bar_span]
        rw [← hspan'', mem_span_triple_iff] at hx
        obtain ⟨r₁, r₂, r₃, rfl⟩ := hx
        have h13 : π (r₁ * u' + r₃ * z'') = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (add_mem
            (Ideal.mul_mem_left _ r₁ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ r₃ (Ideal.subset_span (by simp))))
        rw [show r₁ * u' + r₂ * v' + r₃ * z'' = (r₁ * u' + r₃ * z'') + r₂ * v' by ring,
          map_add, h13, zero_add, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      let ψ : ResidueField S' →+* ResidueField D :=
        Ideal.Quotient.lift (maximalIdeal S') ((residue D).comp π) hker_res
      have hψ_comp : ψ.comp (ResidueField.map φ) = (residue D).comp ι_k := by
        ext x; obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      have := congrArg ψ hh
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, ← RingHom.comp_apply, hψ_comp,
        ← Polynomial.eval_map] at this
      exact this
    have hπ_not_mem (x : S') (ν : ℕ) (hnot : π x ∉ Ideal.span {π v'} ^ (ν + 1)) :
        x ∉ Ideal.span {u', v' ^ (ν + 1), z''} := by
      intro hmem; apply hnot
      rw [mem_span_triple_iff] at hmem
      obtain ⟨r₁, r₂, r₃, rfl⟩ := hmem
      have h13 : π (r₁ * u' + r₃ * z'') = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (add_mem
          (Ideal.mul_mem_left _ r₁ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ r₃ (Ideal.subset_span (by simp))))
      rw [show r₁ * u' + r₂ * v' ^ (ν + 1) + r₃ * z'' =
          (r₁ * u' + r₃ * z'') + r₂ * v' ^ (ν + 1) by ring,
        map_add, h13, zero_add, map_mul, map_pow, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact ⟨π r₂, mul_comm _ _⟩
    -- Common finish given `(k₀, ν)` with `π (A k₀) ∉ (π v')^{ν + 1}` and bound `ν/(m - k₀) ≤ b₁`.
    have hfinish : ∀ {k₀ : ℕ}, k₀ ∈ K → k₀ < m → ∀ {ν : ℕ},
        π (A k₀) ∉ Ideal.span {π v'} ^ (ν + 1) →
        (ν : ℚ) / ((m - k₀ : ℕ) : ℚ) ≤ b₁ →
        (2 ≤ d → (ν : ℚ) / ((m - k₀ : ℕ) : ℚ) < b₁) →
        (polyhedronPoints hdim' hspan'' f' m).Nonempty ∧
        leftmostA hdim' hspan'' f' m + 1 = (δ : WithTop ℚ) ∧
        leftmostB hdim' hspan'' f' m ≤ leftmostB hdim hspan f m ∧
        leftmostBNat hdim' hspan'' f' m ≤ leftmostBNat hdim hspan f m ∧
        (2 ≤ d →
          leftmostB hdim' hspan'' f' m < leftmostB hdim hspan f m ∧
          leftmostBNat hdim' hspan'' f' m < leftmostBNat hdim hspan f m) := by
      intro k₀ hk₀_mem hk₀_lt ν hnot hle hstrict
      obtain ⟨s, hs_lt, hcs, hs_a, hs_b⟩ := exists_projPoint_of_not_mem_span_v_pow
        hdim' hspan'' ha'_pos K i_of hK_spec A hmod_f' hk₀_mem hk₀_lt (hπ_not_mem _ ν hnot)
      have hs_mem : projPoint m s ∈ polyhedronPoints hdim' hspan'' f' m := ⟨s, hs_lt, hcs, rfl⟩
      have hne'' : (polyhedronPoints hdim' hspan'' f' m).Nonempty := ⟨projPoint m s, hs_mem⟩
      have hA_le : leftmostA hdim' hspan'' f' m ≤ (a' : WithTop ℚ) :=
        hs_a ▸ leftmostA_le_projPoint hdim' hspan'' f' m hs_mem
      have hA_eq_a' : leftmostA hdim' hspan'' f' m = (a' : WithTop ℚ) := by
        refine le_antisymm hA_le ?_
        have h1 : ((a' + 1 : ℚ) : WithTop ℚ) ≤ leftmostA hdim' hspan'' f' m + 1 := by
          have : a' + 1 = δ := by dsimp only [a']; ring
          rw [this, ← hδ]; exact hge_z''
        cases hL : leftmostA hdim' hspan'' f' m with
        | top => exact le_top
        | coe q' =>
          rw [hL] at h1; exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp h1])
      have hA_add1 : leftmostA hdim' hspan'' f' m + 1 = (δ : WithTop ℚ) := by
        rw [hA_eq_a']; exact_mod_cast (show a' + 1 = δ by dsimp only [a']; ring)
      have hB_le_s : leftmostB hdim' hspan'' f' m ≤ ((projPoint m s).2 : WithTop ℚ) :=
        leftmostB_le_projPoint hdim' hspan'' f' m hs_mem (by rw [hs_a, hA_eq_a'])
      have hB_le : leftmostB hdim' hspan'' f' m ≤ leftmostB hdim hspan f m := by
        rw [hB₁]; exact hB_le_s.trans (WithTop.coe_le_coe.mpr (hs_b.trans hle))
      obtain ⟨_, b'', _, _, _, hB'', _, _, _⟩ := exists_leftmostVertex hdim' hspan'' f' m hne''
      have hNb := leftmostBNat_cast_eq hdim hspan f m hne hB₁
      have hNb'' := leftmostBNat_cast_eq hdim' hspan'' f' m hne'' hB''
      have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hNb_le : leftmostBNat hdim' hspan'' f' m ≤ leftmostBNat hdim hspan f m := by
        have hb_le : b'' ≤ b₁ := WithTop.coe_le_coe.mp (by rwa [← hB'', ← hB₁])
        have hq : (leftmostBNat hdim' hspan'' f' m : ℚ) ≤ (leftmostBNat hdim hspan f m : ℚ) := by
          rw [hNb, hNb'']; exact mul_le_mul_of_nonneg_right hb_le hfac_pos.le
        exact Nat.cast_le.mp hq
      refine ⟨hne'', hA_add1, hB_le, hNb_le, fun hd2 ↦ ?_⟩
      have hB_lt : leftmostB hdim' hspan'' f' m < leftmostB hdim hspan f m := by
        rw [hB₁]; exact hB_le_s.trans_lt (WithTop.coe_lt_coe.mpr (hs_b.trans_lt (hstrict hd2)))
      have hb_lt : b'' < b₁ := WithTop.coe_lt_coe.mp (by rwa [← hB'', ← hB₁])
      have hNb_lt : leftmostBNat hdim' hspan'' f' m < leftmostBNat hdim hspan f m :=
        Nat.cast_lt.mp (by rw [hNb, hNb'']; exact mul_lt_mul_of_pos_right hb_lt hfac_pos)
      exact ⟨hB_lt, hNb_lt⟩
    -- Helper: for any nonzero `R ∈ k[X]` with `R.natDegree ≤ (m - k₀) * b₁`, `R(w̄) ∉ (v̄)^{ν+1}`.
    have hpoly_not_mem (R : Polynomial (ResidueField S)) (hR0 : R ≠ 0) (k₀ : ℕ) (hk₀_lt : k₀ < m)
        (hRdeg : (R.natDegree : ℚ) ≤ ((m - k₀ : ℕ) : ℚ) * b₁) :
        let ν := R.natDegree / d
        (R.map ι_k).eval (π w') ∉ Ideal.span {π v'} ^ (ν + 1) ∧
        (ν : ℚ) / ((m - k₀ : ℕ) : ℚ) ≤ b₁ ∧
        (2 ≤ d → (ν : ℚ) / ((m - k₀ : ℕ) : ℚ) < b₁) := by
      intro ν
      have hnot : (R.map ι_k).eval (π w') ∉ Ideal.span {π v'} ^ (ν + 1) := fun hmem ↦ by
        have hdvd := dvd_pow_of_eval_mem_span_pow ι_k hv_bar_ne hv_bar_span hq_irr hπ_v' R (ν + 1)
          hmem
        have hle := Polynomial.natDegree_le_of_dvd hdvd hR0
        rw [Polynomial.natDegree_pow] at hle
        have hgt : R.natDegree < (ν + 1) * d := by
          dsimp only [ν]; have hmod := Nat.div_add_mod R.natDegree d
          have hlt := Nat.mod_lt R.natDegree (by omega : 0 < d); nlinarith
        change (ν + 1) * d ≤ R.natDegree at hle
        omega
      have hpos : (0 : ℚ) < ((m - k₀ : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hν_le : (ν : ℚ) * (d : ℚ) ≤ (R.natDegree : ℚ) := by
        exact_mod_cast (show ν * d ≤ R.natDegree by rw [mul_comm]; exact Nat.mul_div_le _ _)
      have hdiv_le : (ν : ℚ) / ((m - k₀ : ℕ) : ℚ) ≤ b₁ / (d : ℚ) := by
        rw [div_le_div_iff₀ hpos (Nat.cast_pos.mpr (by omega : 0 < d))]
        nlinarith
      refine ⟨hnot, hdiv_le.trans (div_le_self hb₁_nn (by exact_mod_cast hd_pos)), fun hd2 ↦ ?_⟩
      exact hdiv_le.trans_lt (div_lt_self hb₁_pos (by exact_mod_cast hd2))
    -- Case split: Case A (`q_ceil ≠ a'`) vs Case B (`q_ceil = a' = n ∈ ℕ`).
    by_cases hqa : (q_ceil : ℚ) = a'
    · -- CASE B: `a' = q_ceil ∈ ℕ`, `δ = q_ceil + 1 ∈ ℕ`, `b₁ > 1`.
      have hq_pos : 1 ≤ q_ceil := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        have : a' = 0 := by rw [← hqa, h0, Nat.cast_zero]
        linarith
      have hδ_nat : δ = ((q_ceil + 1 : ℕ) : ℚ) := by push_cast; rw [hqa]; dsimp only [a']; ring
      have hb₁_gt1 : 1 < b₁ := by
        have : (2 : ℚ) ≤ δ := by rw [hδ_nat]; exact_mod_cast (by omega : 2 ≤ q_ceil + 1)
        linarith
      have hK_all : K = Finset.range (m + 1) := by
        ext k; simp only [K, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hk; exact ⟨q_ceil * (m - k), by push_cast; rw [hqa]⟩
      have hd_nat (k : ℕ) (hk : k ≤ m) : d_of k = (q_ceil + 1) * (m - k) :=
        Nat.cast_injective (by
          rw [hd_of_eq k (by rw [hK_all]; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
            hδ_nat]; push_cast; rfl)
      obtain ⟨q_pow, m₀, hqp_pos, hm_eq, hm₀_ne, hfrob, hchoose_zero, hchoose_top⟩ :=
        char_frobenius_decomp (ResidueField S) hm
      have hqp_le_m : q_pow ≤ m := by
        have hm₀_pos : 1 ≤ m₀ := by
          by_contra h0; push Not at h0
          have : m₀ = 0 := by omega
          rw [this, mul_zero] at hm_eq; omega
        calc q_pow = q_pow * 1 := (mul_one _).symm
          _ ≤ q_pow * m₀ := Nat.mul_le_mul_left q_pow hm₀_pos
          _ = m := hm_eq.symm
      have hπA (k : ℕ) (hkm : k ≤ m) :
          π (A k) = (π lam) ^ k * ∑ l ∈ Finset.Icc k m,
            ((l.choose k : ℕ) : D) * (π gam) ^ (l - k) * ((P_poly l).map ι_k).eval (π w') := by
        dsimp only [A]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqa h)]
        have hfilt : K.filter (fun l ↦ k ≤ l) = Finset.Icc k m := by
          ext l; rw [hK_all]; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        rw [hfilt, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, map_mul, map_mul, map_natCast, map_pow, map_pow, hπ_Plift]; ring
      have hlam_u : IsUnit (π lam) := (Units.isUnit lam).map π
      -- Pick the highest `k < m` with `P_poly k ≠ 0`.
      let nzK : Finset ℕ := (Finset.range m).filter (fun k ↦ P_poly k ≠ 0)
      have hnzK : nzK.Nonempty := by
        obtain ⟨k, _, hk_lt, hPk⟩ := hex_P_ne
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hPk⟩⟩
      set k_hi := nzK.max' hnzK
      have hk_hi_mem := nzK.max'_mem hnzK
      have hk_hi_lt : k_hi < m := Finset.mem_range.mp (Finset.mem_filter.mp hk_hi_mem).1
      have hP_hi_ne : P_poly k_hi ≠ 0 := (Finset.mem_filter.mp hk_hi_mem).2
      have hP_above_zero (l : ℕ) (h1 : k_hi < l) (h2 : l < m) : P_poly l = 0 := by
        by_contra hne
        have hle := nzK.le_max' l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hne⟩)
        omega
      by_cases hhi_gt : m - q_pow < k_hi
      · -- Subcase B1: `m - q_pow < k_hi < m`, so `C(m, k_hi) = 0` and `π (A k_hi)` has NO `γ`!
        have hπA_hi : π (A k_hi) = (π lam) ^ k_hi * ((P_poly k_hi).map ι_k).eval (π w') := by
          rw [hπA k_hi hk_hi_lt.le]; congr 1
          rw [Finset.sum_eq_single k_hi]
          · simp
          · intro l hl hne
            have hI := Finset.mem_Icc.mp hl
            by_cases hlm : l = m
            · rw [hlm]
              have hc0 : ((m.choose k_hi : ℕ) : D) = 0 := by
                rw [← map_natCast ι_k, hchoose_zero k_hi hhi_gt hk_hi_lt, map_zero]
              rw [hc0, zero_mul, zero_mul]
            · rw [hP_above_zero l (by omega) (by omega), Polynomial.map_zero,
                Polynomial.eval_zero, mul_zero]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hk_hi_lt.le⟩) hnot
        have hk_hi_inK : k_hi ∈ K := by
          rw [hK_all]; exact Finset.mem_range.mpr (by omega)
        obtain ⟨hnot, hle, hstr⟩ := hpoly_not_mem (P_poly k_hi) hP_hi_ne k_hi hk_hi_lt
          (hP_deg k_hi hk_hi_inK)
        refine hfinish hk_hi_inK hk_hi_lt ?_ hle hstr
        intro hmem; apply hnot
        rw [hπA_hi] at hmem
        obtain ⟨u_l, hu_l⟩ := hlam_u.pow k_hi
        have h1 := Ideal.mul_mem_left _ (↑u_l⁻¹ : D) hmem
        rwa [← hu_l, ← mul_assoc, Units.inv_mul, one_mul] at h1
      · -- Subcase B2: `P_poly l = 0` for all `m - q_pow < l < m`.
        have hP_top_zero (l : ℕ) (h1 : m - q_pow < l) (h2 : l < m) : P_poly l = 0 :=
          hP_above_zero l (by omega) h2
        set k₁ : ℕ := m - q_pow
        have hk₁_lt : k₁ < m := by omega
        have hk₁_inK : k₁ ∈ K := by rw [hK_all]; exact Finset.mem_range.mpr (by omega)
        have hsub_k₁ : m - k₁ = q_pow := by dsimp only [k₁]; omega
        set c₀ : ResidueField S := taylorCoeff hdim hspan f (Finsupp.single 2 m)
        have hm₀c₀_ne : (m₀ : ResidueField S) * c₀ ≠ 0 := mul_ne_zero hm₀_ne hreg
        let P_star : Polynomial (ResidueField S) :=
          Polynomial.C (-((m₀ : ResidueField S) * c₀)⁻¹) * P_poly k₁
        have hπA_k₁ : π (A k₁) =
            -(π lam) ^ k₁ * ι_k ((m₀ : ResidueField S) * c₀) *
              ((P_star.map ι_k).eval (π w') - (π gam) ^ q_pow) := by
          rw [hπA k₁ hk₁_lt.le]
          have hsum2 : ∑ l ∈ Finset.Icc k₁ m,
              ((l.choose k₁ : ℕ) : D) * (π gam) ^ (l - k₁) * ((P_poly l).map ι_k).eval (π w') =
              ((P_poly k₁).map ι_k).eval (π w') +
                ι_k ((m₀ : ResidueField S) * c₀) * (π gam) ^ q_pow := by
            have hIcc : Finset.Icc k₁ m = insert k₁ (insert m (Finset.Ioo k₁ m)) := by
              ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
            rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
            have hIoo0 : ∑ l ∈ Finset.Ioo k₁ m,
                ((l.choose k₁ : ℕ) : D) * (π gam) ^ (l - k₁) * ((P_poly l).map ι_k).eval (π w') =
                0 := Finset.sum_eq_zero fun l hl ↦ by
              have := Finset.mem_Ioo.mp hl
              rw [hP_top_zero l this.1 this.2, Polynomial.map_zero, Polynomial.eval_zero, mul_zero]
            rw [hIoo0, add_zero, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
              one_mul, hsub_k₁, hP_m, Polynomial.map_C, Polynomial.eval_C,
              ← map_natCast ι_k (m.choose k₁), hchoose_top, map_mul]
            ring
          rw [hsum2]; dsimp only [P_star]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, map_neg]
          have hmul1 : ι_k ((m₀ : ResidueField S) * c₀) * ι_k (((m₀ : ResidueField S) * c₀)⁻¹) =
              1 := by rw [← map_mul, mul_inv_cancel₀ hm₀c₀_ne, map_one]
          linear_combination -(π lam) ^ k₁ * ((P_poly k₁).map ι_k).eval (π w') * hmul1
        have hu_k₁ : IsUnit (-(π lam) ^ k₁ * ι_k ((m₀ : ResidueField S) * c₀)) :=
          ((hlam_u.pow k₁).neg).mul ((isUnit_iff_ne_zero.mpr hm₀c₀_ne).map ι_k)
        have hP_star_deg : (P_star.natDegree : ℚ) ≤ (q_pow : ℚ) * b₁ := by
          have hle1 : P_star.natDegree ≤ (P_poly k₁).natDegree := Polynomial.natDegree_C_mul_le _ _
          have hle2 := hP_deg k₁ hk₁_inK
          rw [hsub_k₁] at hle2
          exact (Nat.cast_le.mpr hle1).trans hle2
        by_cases hpow : ∃ h : Polynomial (ResidueField S), P_star = h ^ q_pow
        · -- Subcase B2b: `P_star = h ^ q_pow`; delegate to `translate_u_caseB_shift_exists`.
          obtain ⟨h, hP_star_eq⟩ := hpow
          obtain ⟨k₀, hk₀_lt, ν, hA_not, hle, hstr⟩ :=
            translate_u_caseB_shift_exists hdim hspan hq_pos (by rw [hδ, hδ_nat]) hprep
              hb₁_nn hb₁_pos ι_k hv_bar_ne hv_bar_span hq_irr hd_pos hπ_v' hlam_u
              hqp_pos hqp_le_m hm₀_ne (hfrob ι_k) hchoose_zero hchoose_top P_poly
              (fun k hk j ↦ by rw [hP_coeff, hd_nat k hk])
              (fun k hk ↦ hP_deg k
                (by rw [hK_all]; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
              hreg hP_m (fun k ↦ π (A k)) hπA hP_top_zero h hP_star_eq hπA_k₁
          exact hfinish (by rw [hK_all]; exact Finset.mem_range.mpr (by omega)) hk₀_lt hA_not hle
            hstr
        · -- Subcase B2a: `P_star` is not a `q_pow`-th power; use `translate_u_caseB_frob_exists`.
          push Not at hpow
          obtain ⟨ν, hA_not, hle, hstr⟩ :=
            translate_u_caseB_frob_exists ι_k hv_bar_ne hv_bar_span hq_monic hq_irr hd_pos hπ_v'
              hres_gen_D hqp_pos (hfrob ι_k) hpow hb₁_nn hb₁_gt1 hP_star_deg hπA_k₁ hu_k₁
          exact hfinish hk₁_inK hk₁_lt hA_not (by rwa [hsub_k₁])
            (fun hd2 ↦ by rw [hsub_k₁]; exact hstr hd2)
    · -- CASE A: `q_ceil ≠ a'`, so `A k = lam^k * P_lift k` for every `k ∈ K` (zero `γ`!).
      obtain ⟨k₀, hk₀_mem, hk₀_lt, hPk₀_ne⟩ := hex_P_ne
      obtain ⟨hnot, hle, hstr⟩ := hpoly_not_mem (P_poly k₀) hPk₀_ne k₀ hk₀_lt (hP_deg k₀ hk₀_mem)
      refine hfinish hk₀_mem hk₀_lt ?_ hle hstr
      intro hmem; apply hnot
      dsimp only [A] at hmem
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqa), map_mul, map_pow, hπ_Plift] at hmem
      obtain ⟨u_l, hu_l⟩ := ((Units.isUnit lam).map π).pow k₀
      have h1 := Ideal.mul_mem_left _ (↑u_l⁻¹ : D) hmem
      rwa [← hu_l, ← mul_assoc, Units.inv_mul, one_mul] at h1

end UniversalRow5

end AlgebraicGeometry
