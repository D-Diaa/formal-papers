/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Affine Equidistribution on Restricted Alphabets

This module establishes the 1D cosine-pairing bound for finite-field additive characters on
subsets of size at least `2` with bounded fiber multiplicity, together with the coordinatewise
factorization and restricted-alphabet equidistribution theorem for affine polynomials over
`ZMod p`.

## Main declarations

* `ZMod.norm_stdAddChar_add_stdAddChar_le`: sharp pairing bound
  `‖stdAddChar a + stdAddChar b‖ ≤ 2 * (1 - 2 / p ^ 2)` for distinct `a, b : ZMod p`.
* `ZMod.norm_finset_avg_stdAddChar_le_of_fiber_le`,
  `ZMod.norm_finset_avg_stdAddChar_le_exp_of_fiber_le`: 1D average cancellation bound
  `1 - 4 / (3 * p ^ 2) ≤ exp (-4 / (3 * p ^ 2))` for functions `ZMod p → ZMod p` whose fibers in
  `S` have size at most `2` (and at most `1` when `#S = 2`).
* `ZMod.norm_polyBoxAvg_affine_eq`: coordinatewise product factorization of `‖polyBoxAvg S s L‖`
  for affine polynomials `L` over nonempty product boxes `S ^ n`.
* `ZMod.norm_polyBoxAvg_affine_le_pow`, `ZMod.norm_polyBoxAvg_affine_le_exp`: exponential
  equidistribution decay of affine box averages in the number of active variables `#L.vars`.
* `ZMod.affineThreshold`, `ZMod.affineThreshold_def`, `ZMod.card_vars_le_of_affine_bias`,
  `ZMod.polyRank_zero_le_card_vars_add_one`, `ZMod.relPolyRank_zero_affine_eq`,
  `ZMod.relPolyRank_zero_affine_le_of_bias`, `ZMod.affineThreshold_poly_bound`: coordinate-count
  and relative degree-`0` rank bounds from a non-negligible affine Fourier bias, together with the
  polynomial upper bound at quadratic-step thresholds.
-/

@[expose] public section

open MvPolynomial Finset

namespace ZMod

section CosinePairing

private lemma norm_stdAddChar_eq_one {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖(stdAddChar (N := p) x : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

/-- Sharp two-point pairing bound for the canonical additive character on `ZMod p`: for any
distinct `a ≠ b`, `‖stdAddChar a + stdAddChar b‖ ≤ 2 * (1 - 2 / p ^ 2)`. -/
theorem norm_stdAddChar_add_stdAddChar_le {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : a ≠ b) :
    ‖(stdAddChar (N := p) a : ℂ) + stdAddChar (N := p) b‖ ≤ 2 * (1 - 2 / (p : ℝ) ^ 2) := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  let d : ZMod p := b - a
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd_ne (by
    rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero])
  have hd_lt : d.val < p := ZMod.val_lt d
  have hfactor :
      ‖(stdAddChar (N := p) a : ℂ) + stdAddChar (N := p) b‖ =
        ‖(1 : ℂ) + stdAddChar (N := p) d‖ := by
    have hb_eq : b = a + d := by simp [d]
    rw [hb_eq, AddChar.map_add_eq_mul,
      show (stdAddChar (N := p) a : ℂ) + stdAddChar (N := p) a * stdAddChar (N := p) d =
        (stdAddChar (N := p) a : ℂ) * (1 + stdAddChar (N := p) d) by ring,
      norm_mul, norm_stdAddChar_eq_one, one_mul]
  let θ : ℝ := 2 * Real.pi * (d.val : ℝ) / (p : ℝ)
  have hchar_d : (stdAddChar (N := p) d : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hcoe := stdAddChar_coe (N := p) (d.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hcoe
    rw [hcoe]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hsq_norm :
      ‖(1 : ℂ) + stdAddChar (N := p) d‖ ^ 2 = 4 * (1 - Real.sin (θ / 2) ^ 2) := by
    rw [hchar_d, Complex.exp_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul_eq_one_sub (θ / 2)
      rwa [mul_div_cancel₀ _ two_ne_zero] at h2
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  let k : ℕ := min d.val (p - d.val)
  have hk_pos : 1 ≤ k := Nat.le_min.mpr ⟨hd_pos, by omega⟩
  have hk_half : 2 * k ≤ p := by omega
  have hsin_sq : Real.sin (θ / 2) ^ 2 = Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 := by
    have hθ2 : θ / 2 = Real.pi * (d.val : ℝ) / (p : ℝ) := by simp only [θ]; ring
    rw [hθ2]
    rcases le_total d.val (p - d.val) with hle | hge
    · have hk_eq : k = d.val := min_eq_left hle
      rw [hk_eq]
    · have hk_eq : k = p - d.val := min_eq_right hge
      have hkd : (d.val : ℝ) = (p : ℝ) - (k : ℝ) := by
        have hcast : (k : ℝ) = (p : ℝ) - (d.val : ℝ) := by
          rw [hk_eq, Nat.cast_sub hd_lt.le]
        linarith
      have hsub :
          Real.pi * (d.val : ℝ) / (p : ℝ) = Real.pi - Real.pi * (k : ℝ) / (p : ℝ) := by
        rw [hkd]
        field_simp [hp_pos.ne']
      rw [hsub, Real.sin_pi_sub]
  have hsin_lb : 2 / (p : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
    have hx0 : 0 ≤ Real.pi * (k : ℝ) / (p : ℝ) := by positivity
    have hx_le : Real.pi * (k : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hp_pos two_pos]
      have hk_real : (2 : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hk_half
      nlinarith [Real.pi_pos]
    have hjordan := Real.mul_le_sin hx0 hx_le
    have hsimp : 2 / Real.pi * (Real.pi * (k : ℝ) / (p : ℝ)) = 2 * (k : ℝ) / (p : ℝ) := by
      field_simp [Real.pi_pos.ne']
    rw [hsimp] at hjordan
    have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have h1 : 2 / (p : ℝ) ≤ 2 * (k : ℝ) / (p : ℝ) := by gcongr; linarith
    exact h1.trans hjordan
  have hsin_sq_lb : 4 / (p : ℝ) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [hsin_sq]
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ)) hsin_lb 2
    ring_nf at hsq ⊢
    exact hsq
  have hsq_ub :
      ‖(stdAddChar (N := p) a : ℂ) + stdAddChar (N := p) b‖ ^ 2 ≤
        (2 * (1 - 2 / (p : ℝ) ^ 2)) ^ 2 := by
    rw [hfactor, hsq_norm]
    have h1 : 4 * (1 - Real.sin (θ / 2) ^ 2) ≤ 4 * (1 - 4 / (p : ℝ) ^ 2) := by linarith
    have h2 : 4 * (1 - 4 / (p : ℝ) ^ 2) ≤ (2 * (1 - 2 / (p : ℝ) ^ 2)) ^ 2 := by
      have hdiff :
          (2 * (1 - 2 / (p : ℝ) ^ 2)) ^ 2 - 4 * (1 - 4 / (p : ℝ) ^ 2) = 16 / (p : ℝ) ^ 4 := by
        ring
      have hnonneg : 0 ≤ 16 / (p : ℝ) ^ 4 := by positivity
      linarith
    exact h1.trans h2
  have hrhs_nonneg : 0 ≤ 2 * (1 - 2 / (p : ℝ) ^ 2) := by
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
    have hp_sq : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hdiv : 2 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hp_sq
    linarith
  exact le_of_sq_le_sq hsq_ub hrhs_nonneg

private lemma exists_ne_on_of_fiber_lt {p : ℕ} {S : Finset (ZMod p)} (f : ZMod p → ZMod p)
    {a : ZMod p} (hlt : #{t ∈ S | f t = f a} < #S) :
    ∃ b ∈ S, f b ≠ f a := by
  by_contra hall
  push Not at hall
  have hcard_eq : #{t ∈ S | f t = f a} = #S :=
    congrArg Finset.card (Finset.filter_eq_self.mpr fun t ht ↦ hall t ht)
  omega

private lemma exists_erase_pair_of_fiber_le {p : ℕ} {S : Finset (ZMod p)} (hS : 4 ≤ #S)
    (f : ZMod p → ZMod p) (hf2 : ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 2) :
    ∃ a ∈ S, ∃ b ∈ S, f b ≠ f a ∧
      (#((S.erase a).erase b) = 2 → ∀ v : ZMod p, #{t ∈ (S.erase a).erase b | f t = v} ≤ 1) := by
  obtain ⟨a, haS, ha_opt⟩ :
      ∃ a ∈ S, (∃ v : ZMod p, #{t ∈ S | f t = v} = 2) → #{t ∈ S | f t = f a} = 2 := by
    by_cases hv : ∃ v : ZMod p, #{t ∈ S | f t = v} = 2
    · obtain ⟨v, hv2⟩ := hv
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #{t ∈ S | f t = v})
      rw [Finset.mem_filter] at ha
      exact ⟨a, ha.1, fun _ ↦ by simpa [ha.2] using hv2⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      exact ⟨a, ha, fun h ↦ absurd h hv⟩
  obtain ⟨b, hbS, hfab⟩ := exists_ne_on_of_fiber_lt f ((hf2 (f a)).trans_lt (by omega))
  refine ⟨a, haS, b, hbS, hfab, fun hS'2 v ↦ ?_⟩
  let S' : Finset (ZMod p) := (S.erase a).erase b
  have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hf2' : ∀ w : ZMod p, #{t ∈ S' | f t = w} ≤ 2 := fun w ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans (hf2 w)
  have hba : b ≠ a := fun h ↦ hfab (by rw [h])
  have hbS' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hbS⟩
  have hS'card : #S' = #S - 2 := by
    simp only [S', Finset.card_erase_of_mem hbS', Finset.card_erase_of_mem haS]
    omega
  have hS_eq4 : #S = 4 := by
    change #S' = 2 at hS'2
    omega
  by_contra hnot
  have hvS'2 : #{t ∈ S' | f t = v} = 2 := by
    have h1 := hf2' v
    change ¬ #{t ∈ S' | f t = v} ≤ 1 at hnot
    omega
  have ha_not : a ∉ S' := fun h ↦ (Finset.erase_subset _ _ h |> Finset.mem_erase.mp).1 rfl
  have hb_not : b ∉ S' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hv_ne : v ≠ f a := by
    intro heqv
    have hsub : insert a {t ∈ S' | f t = f a} ⊆ {t ∈ S | f t = f a} := fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter] at ht ⊢
      rcases ht with rfl | ⟨htS', hft⟩
      · exact ⟨haS, rfl⟩
      · exact ⟨hS'_sub htS', hft⟩
    have ha_not_flt : a ∉ {t ∈ S' | f t = f a} := fun h ↦ ha_not (Finset.mem_filter.mp h).1
    have hvS'2' : #{t ∈ S' | f t = f a} = 2 := by simpa [heqv] using hvS'2
    have h3 : 3 ≤ #{t ∈ S | f t = f a} := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha_not_flt, hvS'2'] at hle
      exact hle
    have := hf2 (f a)
    omega
  have hvS2 : #{t ∈ S | f t = v} = 2 := by
    have := hf2 v
    have hle : #{t ∈ S' | f t = v} ≤ #{t ∈ S | f t = v} :=
      Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)
    omega
  have haS2 : #{t ∈ S | f t = f a} = 2 := ha_opt ⟨v, hvS2⟩
  have hdisj : Disjoint {t ∈ S | f t = v} {t ∈ S | f t = f a} := by
    rw [Finset.disjoint_left]
    intro t htv hta
    rw [Finset.mem_filter] at htv hta
    exact hv_ne (htv.2.symm.trans hta.2)
  have hunion_eq : {t ∈ S | f t = v} ∪ {t ∈ S | f t = f a} = S :=
    Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (by rw [Finset.card_union_of_disjoint hdisj, hvS2, haS2, hS_eq4])
  have hb_mem : b ∈ {t ∈ S | f t = v} ∪ {t ∈ S | f t = f a} := by
    rw [hunion_eq]
    exact hbS
  have hbv : f b = v := by
    simp only [Finset.mem_union, Finset.mem_filter] at hb_mem
    rcases hb_mem with h1 | h2
    · exact h1.2
    · exact absurd h2.2 hfab
  have hsub_b : insert b {t ∈ S' | f t = v} ⊆ {t ∈ S | f t = v} := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter] at ht ⊢
    rcases ht with rfl | ⟨htS', hft⟩
    · exact ⟨hbS, hbv⟩
    · exact ⟨hS'_sub htS', hft⟩
  have hb_not_flt : b ∉ {t ∈ S' | f t = v} := fun h ↦ hb_not (Finset.mem_filter.mp h).1
  have h3 : 3 ≤ #{t ∈ S | f t = v} := by
    have := Finset.card_le_card hsub_b
    rw [Finset.card_insert_of_notMem hb_not_flt, hvS'2] at this
    exact this
  have := hf2 v
  omega

private lemma norm_sum_stdAddChar_le_of_fiber_le {p : ℕ} [Fact p.Prime] :
    ∀ (m : ℕ) (S : Finset (ZMod p)), #S = m → 2 ≤ m → ∀ (f : ZMod p → ZMod p),
      (∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 2) →
      (#S = 2 → ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 1) →
      ‖∑ t ∈ S, (stdAddChar (N := p) (f t) : ℂ)‖ ≤
        (m : ℝ) - 4 * ((m / 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hm hS2 f hf2 hf1
    rcases lt_or_ge m 4 with hm4 | hm4
    · interval_cases m
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hm
        have hfab : f a ≠ f b := by
          intro heq
          have hcard := hf1 hm (f a)
          have hsub :
              ({a, b} : Finset (ZMod p)) ⊆ {t ∈ ({a, b} : Finset (ZMod p)) | f t = f a} :=
            fun t ht ↦ by
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
              rcases ht with rfl | rfl
              · exact ⟨Or.inl rfl, rfl⟩
              · exact ⟨Or.inr rfl, heq.symm⟩
          have h2 : 2 ≤ #{t ∈ ({a, b} : Finset (ZMod p)) | f t = f a} :=
            (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
          omega
        rw [Finset.sum_pair hab]
        calc
          ‖(stdAddChar (N := p) (f a) : ℂ) + stdAddChar (N := p) (f b)‖
            ≤ 2 * (1 - 2 / (p : ℝ) ^ 2) := norm_stdAddChar_add_stdAddChar_le hfab
          _ = (2 : ℝ) - 4 * ((2 / 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by norm_num; ring
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #S)
        obtain ⟨b, hb, hfab⟩ := exists_ne_on_of_fiber_lt f ((hf2 (f a)).trans_lt (by omega))
        have hba : b ≠ a := fun h ↦ hfab (by rw [h])
        have hbS' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
        let S' : Finset (ZMod p) := (S.erase a).erase b
        have hS'card : #S' = 1 := by
          simp [S', Finset.card_erase_of_mem hbS', Finset.card_erase_of_mem ha, hm]
        have hsum :
            ∑ t ∈ S, (stdAddChar (N := p) (f t) : ℂ) =
              ((stdAddChar (N := p) (f a) : ℂ) + stdAddChar (N := p) (f b)) +
                ∑ t ∈ S', (stdAddChar (N := p) (f t) : ℂ) := by
          rw [← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase (S.erase a) _ hbS']
          ring
        have hrem : ‖∑ t ∈ S', (stdAddChar (N := p) (f t) : ℂ)‖ ≤ 1 :=
          (norm_sum_le _ _).trans (by simp [hS'card])
        have hpair := norm_stdAddChar_add_stdAddChar_le (Ne.symm hfab)
        rw [hsum]
        have hle := (norm_add_le _ _).trans (add_le_add hpair hrem)
        have hrhs :
            2 * (1 - 2 / (p : ℝ) ^ 2) + 1 = (3 : ℝ) - 4 * ((3 / 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
          norm_num
          ring
        linarith
    · obtain ⟨a, haS, b, hbS, hfab, hf1'⟩ := exists_erase_pair_of_fiber_le (hm.symm ▸ hm4) f hf2
      have hba : b ≠ a := fun h ↦ hfab (by rw [h])
      have hbS' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hbS⟩
      let S' : Finset (ZMod p) := (S.erase a).erase b
      have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hS'card : #S' = m - 2 := by
        simp only [S', Finset.card_erase_of_mem hbS', Finset.card_erase_of_mem haS, hm]
        omega
      have hf2' : ∀ v : ZMod p, #{t ∈ S' | f t = v} ≤ 2 := fun v ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans (hf2 v)
      have hih := ih (m - 2) (by omega) S' hS'card (by omega) f hf2' hf1'
      have hpair := norm_stdAddChar_add_stdAddChar_le (Ne.symm hfab)
      have hsum :
          ∑ t ∈ S, (stdAddChar (N := p) (f t) : ℂ) =
            ((stdAddChar (N := p) (f a) : ℂ) + stdAddChar (N := p) (f b)) +
              ∑ t ∈ S', (stdAddChar (N := p) (f t) : ℂ) := by
        rw [← Finset.add_sum_erase S _ haS, ← Finset.add_sum_erase (S.erase a) _ hbS']
        ring
      have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hdiv_eq : ((m / 2 : ℕ) : ℝ) = (((m - 2) / 2 : ℕ) : ℝ) + 1 := by
        have : m / 2 = (m - 2) / 2 + 1 := by omega
        exact_mod_cast this
      rw [hsum]
      calc
        ‖((stdAddChar (N := p) (f a) : ℂ) + stdAddChar (N := p) (f b)) +
            ∑ t ∈ S', (stdAddChar (N := p) (f t) : ℂ)‖
          ≤ ‖(stdAddChar (N := p) (f a) : ℂ) + stdAddChar (N := p) (f b)‖ +
              ‖∑ t ∈ S', (stdAddChar (N := p) (f t) : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * (1 - 2 / (p : ℝ) ^ 2) +
              (((m - 2 : ℕ) : ℝ) - 4 * (((m - 2) / 2 : ℕ) : ℝ) / (p : ℝ) ^ 2) :=
            add_le_add hpair hih
        _ = (m : ℝ) - 4 * ((m / 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
            rw [hm_sub, hdiv_eq]
            ring

/-- Reusable 1D cosine-pairing average bound: if `2 ≤ #S` and every fiber of `f : ZMod p → ZMod p`
on `S` has cardinality at most `2` (and at most `1` when `#S = 2`), then the normalized average of
`stdAddChar (f t)` over `t ∈ S` has norm at most `1 - 4 / (3 * p ^ 2)`. -/
theorem norm_finset_avg_stdAddChar_le_of_fiber_le {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) (f : ZMod p → ZMod p)
    (hf2 : ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 2)
    (hf1 : #S = 2 → ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 1) :
    ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (f t) : ℂ)‖ ≤ 1 - 4 / (3 * (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum := norm_sum_stdAddChar_le_of_fiber_le (#S) S rfl hS f hf2 hf1
  have hq : #S ≤ 3 * (#S / 2) := by omega
  have hq_real : (#S : ℝ) ≤ 3 * ((#S / 2 : ℕ) : ℝ) := by exact_mod_cast hq
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (#S : ℝ)⁻¹ * ‖∑ t ∈ S, (stdAddChar (N := p) (f t) : ℂ)‖
      ≤ (#S : ℝ)⁻¹ * ((#S : ℝ) - 4 * ((#S / 2 : ℕ) : ℝ) / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 - 4 * ((#S / 2 : ℕ) : ℝ) / ((#S : ℝ) * (p : ℝ) ^ 2) := by
        field_simp [hS_pos.ne']
    _ ≤ 1 - 4 / (3 * (p : ℝ) ^ 2) := by
        have hcmp :
            4 / (3 * (p : ℝ) ^ 2) ≤ 4 * ((#S / 2 : ℕ) : ℝ) / ((#S : ℝ) * (p : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (p : ℝ)]
        linarith

/-- Exponential form of `ZMod.norm_finset_avg_stdAddChar_le_of_fiber_le`. -/
theorem norm_finset_avg_stdAddChar_le_exp_of_fiber_le {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) (f : ZMod p → ZMod p)
    (hf2 : ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 2)
    (hf1 : #S = 2 → ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 1) :
    ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (f t) : ℂ)‖ ≤
      Real.exp (-4 / (3 * (p : ℝ) ^ 2)) := by
  have hexp1 : 1 - 4 / (3 * (p : ℝ) ^ 2) ≤ Real.exp (-4 / (3 * (p : ℝ) ^ 2)) := by
    have h := Real.add_one_le_exp (-4 / (3 * (p : ℝ) ^ 2))
    rw [neg_div] at h ⊢
    linarith
  exact (norm_finset_avg_stdAddChar_le_of_fiber_le hS f hf2 hf1).trans hexp1

end CosinePairing

section AffineEquidist

private lemma mem_support_of_totalDegree_le_one {σ R : Type*} [CommSemiring R]
    {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) {m : σ →₀ ℕ} (hm : m ∈ L.support) :
    m = 0 ∨ ∃ i ∈ L.vars, m = Finsupp.single i 1 := by
  classical
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · right
    have hdeg_le : m.degree ≤ 1 := (le_totalDegree hm).trans hL
    have hdeg_pos : 0 < m.degree := Nat.pos_of_ne_zero fun h ↦ hm0 (by
      ext i
      exact Nat.eq_zero_of_le_zero ((m.le_degree i).trans_eq h))
    have hdeg1 : m.degree = 1 := by omega
    obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one m).mpr hdeg1
    exact ⟨i, (mem_vars_iff_mem_support i).mpr ⟨Finsupp.single i 1, hm, by simp⟩, rfl⟩

private lemma mem_vars_iff_coeff_single_one_ne_zero {σ R : Type*} [CommSemiring R]
    {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (i : σ) :
    i ∈ L.vars ↔ L.coeff (Finsupp.single i 1) ≠ 0 := by
  classical
  constructor
  · intro hi
    obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).mp hi
    rcases mem_support_of_totalDegree_le_one hL hm with rfl | ⟨j, _, rfl⟩
    · simp at him
    · have hij : i = j := by simpa using him
      subst hij
      exact mem_support_iff.mp hm
  · intro hi
    exact (mem_vars_iff_mem_support i).mpr ⟨Finsupp.single i 1, mem_support_iff.mpr hi, by simp⟩

private lemma eval_of_totalDegree_le_one {n : ℕ} {R : Type*} [CommSemiring R]
    {L : MvPolynomial (Fin n) R} (hL : L.totalDegree ≤ 1) (x : Fin n → R) :
    eval x L = L.coeff 0 + ∑ i : Fin n, L.coeff (Finsupp.single i 1) * x i := by
  classical
  let T : Finset (Fin n →₀ ℕ) := insert 0 (Finset.univ.image fun i : Fin n ↦ Finsupp.single i 1)
  have hsub : L.support ⊆ T := fun m hm ↦ by
    rcases mem_support_of_totalDegree_le_one hL hm with rfl | ⟨i, _, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hL_sum : L = ∑ m ∈ T, monomial m (L.coeff m) := by
    rw [← Finset.sum_subset hsub fun m _ hm ↦ by simp [notMem_support_iff.mp hm]]
    exact L.as_sum
  have h0_not : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image (fun i : Fin n ↦ Finsupp.single i 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact Nat.one_ne_zero (by simpa using congrArg (fun f ↦ f i) hi)
  have hinj : Function.Injective (fun i : Fin n ↦ Finsupp.single i 1) :=
    fun _ _ h ↦ Finsupp.single_left_inj Nat.one_ne_zero |>.mp h
  nth_rw 1 [hL_sum]
  rw [eval_sum, Finset.sum_insert h0_not, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
  simp [eval_monomial]

private lemma stdAddChar_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    (stdAddChar (N := p) (∑ i ∈ s, f i) : ℂ) =
      ∏ i ∈ s, (stdAddChar (N := p) (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Coordinatewise factorization of the box-averaged Fourier bias of an affine polynomial `L` on
a nonempty product box `S ^ n`. -/
theorem norm_polyBoxAvg_affine_eq {p n : ℕ} [NeZero p] {S : Finset (ZMod p)} (hS : S.Nonempty)
    (s : ZMod p) {L : MvPolynomial (Fin n) (ZMod p)} (hL : L.totalDegree ≤ 1) :
    ‖polyBoxAvg S s L‖ =
      ∏ i ∈ L.vars,
        ‖(#S : ℂ)⁻¹ *
          ∑ t ∈ S, (stdAddChar (N := p) (s * L.coeff (Finsupp.single i 1) * t) : ℂ)‖ := by
  classical
  have hS_ne : (#S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  let c₀ : ZMod p := L.coeff 0
  let c : Fin n → ZMod p := fun i ↦ L.coeff (Finsupp.single i 1)
  have hsum_eval (x : Fin n → ZMod p) :
      (stdAddChar (N := p) (s * eval x L) : ℂ) =
        (stdAddChar (N := p) (s * c₀) : ℂ) *
          ∏ i : Fin n, (stdAddChar (N := p) (s * c i * x i) : ℂ) := by
    rw [eval_of_totalDegree_le_one hL x, mul_add, AddChar.map_add_eq_mul, Finset.mul_sum]
    congr 1
    rw [← stdAddChar_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have havg_eq :
      polyBoxAvg S s L =
        (stdAddChar (N := p) (s * c₀) : ℂ) *
          ∏ i : Fin n, ((#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (s * c i * t) : ℂ)) := by
    have hprod_sum :
        ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
            ∏ i : Fin n, (stdAddChar (N := p) (s * c i * x i) : ℂ) =
          ∏ i : Fin n, ∑ t ∈ S, (stdAddChar (N := p) (s * c i * t) : ℂ) :=
      Finset.sum_prod_piFinset S fun i t ↦ (stdAddChar (N := p) (s * c i * t) : ℂ)
    rw [polyBoxAvg_def]
    simp_rw [hsum_eval]
    rw [← Finset.mul_sum, hprod_sum, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [havg_eq, norm_mul, norm_stdAddChar_eq_one, one_mul, norm_prod]
  refine (Finset.prod_subset (Finset.subset_univ L.vars) fun i _ hi ↦ ?_).symm
  have hci : c i = 0 := by
    by_contra hne
    exact hi ((mem_vars_iff_coeff_single_one_ne_zero hL i).mpr hne)
  simp [hci, hS_ne]

/-- Restricted-alphabet affine equidistribution (power bound): for `2 ≤ #S`, `s ≠ 0`, and
`L.totalDegree ≤ 1`, `‖polyBoxAvg S s L‖ ≤ (1 - 4 / (3 * p ^ 2)) ^ #L.vars`. -/
theorem norm_polyBoxAvg_affine_le_pow {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ #S) {s : ZMod p} (hs : s ≠ 0) {L : MvPolynomial (Fin n) (ZMod p)}
    (hL : L.totalDegree ≤ 1) :
    ‖polyBoxAvg S s L‖ ≤ (1 - 4 / (3 * (p : ℝ) ^ 2)) ^ #L.vars := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [norm_polyBoxAvg_affine_eq hS_ne s hL]
  have hprod :
      ∏ i ∈ L.vars,
          ‖(#S : ℂ)⁻¹ *
            ∑ t ∈ S, (stdAddChar (N := p) (s * L.coeff (Finsupp.single i 1) * t) : ℂ)‖ ≤
        ∏ _i ∈ L.vars, (1 - 4 / (3 * (p : ℝ) ^ 2)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    have hci : L.coeff (Finsupp.single i 1) ≠ 0 :=
      (mem_vars_iff_coeff_single_one_ne_zero hL i).mp hi
    let f : ZMod p → ZMod p := fun t ↦ s * L.coeff (Finsupp.single i 1) * t
    have hf_inj : Function.Injective f := mul_right_injective₀ (mul_ne_zero hs hci)
    have hf1 : ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 1 := fun v ↦
      Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦
        hf_inj ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)
    exact norm_finset_avg_stdAddChar_le_of_fiber_le hS f
      (fun v ↦ (hf1 v).trans (by omega)) (fun _ ↦ hf1)
  simpa using hprod

/-- Restricted-alphabet affine equidistribution (exponential bound): for `2 ≤ #S`, `s ≠ 0`, and
`L.totalDegree ≤ 1`, `‖polyBoxAvg S s L‖ ≤ Real.exp (-4 * #L.vars / (3 * p ^ 2))`. -/
theorem norm_polyBoxAvg_affine_le_exp {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ #S) {s : ZMod p} (hs : s ≠ 0) {L : MvPolynomial (Fin n) (ZMod p)}
    (hL : L.totalDegree ≤ 1) :
    ‖polyBoxAvg S s L‖ ≤ Real.exp (-4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2)) := by
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hbase_nonneg : 0 ≤ 1 - 4 / (3 * (p : ℝ) ^ 2) := by
    have hden : (4 : ℝ) ≤ 3 * (p : ℝ) ^ 2 := by nlinarith
    have hle : 4 / (3 * (p : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hden
    linarith
  have hbase_exp : 1 - 4 / (3 * (p : ℝ) ^ 2) ≤ Real.exp (-4 / (3 * (p : ℝ) ^ 2)) := by
    have h := Real.add_one_le_exp (-4 / (3 * (p : ℝ) ^ 2))
    rw [neg_div] at h ⊢
    linarith
  calc
    ‖polyBoxAvg S s L‖ ≤ (1 - 4 / (3 * (p : ℝ) ^ 2)) ^ #L.vars :=
      norm_polyBoxAvg_affine_le_pow hS hs hL
    _ ≤ (Real.exp (-4 / (3 * (p : ℝ) ^ 2))) ^ #L.vars :=
      pow_le_pow_left₀ hbase_nonneg hbase_exp _
    _ = Real.exp (-4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Explicit coordinate-rank threshold `⌈(3 / 4) * p ^ 2 * log (1 / ε)⌉ + 1` in the
restricted-alphabet affine equidistribution theorem. -/
noncomputable def affineThreshold (p : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ε)) + 1

/-- Definitional unfolding of `ZMod.affineThreshold`. -/
theorem affineThreshold_def (p : ℕ) (ε : ℝ) :
    affineThreshold p ε = Nat.ceil (3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ε)) + 1 :=
  rfl

/-- Active-variable bound from affine bias: if `2 ≤ #S`, `L.totalDegree ≤ 1`, `s ≠ 0`, `0 < ε`,
and `ε ≤ ‖polyBoxAvg S s L‖`, then `#L.vars ≤ Nat.ceil (3 / 4 * p ^ 2 * Real.log (1 / ε))`. -/
theorem card_vars_le_of_affine_bias {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ #S) {s : ZMod p} (hs : s ≠ 0) {L : MvPolynomial (Fin n) (ZMod p)}
    (hL : L.totalDegree ≤ 1) {ε : ℝ} (hε : 0 < ε) (hbias : ε ≤ ‖polyBoxAvg S s L‖) :
    #L.vars ≤ Nat.ceil (3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ε)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hexp : ε ≤ Real.exp (-4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2)) :=
    hbias.trans (norm_polyBoxAvg_affine_le_exp hS hs hL)
  have hlog : Real.log ε ≤ -4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2) := by
    simpa [Real.log_exp] using Real.log_le_log hε hexp
  have hlog_inv : 4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2) ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have hneg :
        -4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2) = -(4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2)) := by
      ring
    rw [hneg] at hlog
    linarith
  have hreal : (#L.vars : ℝ) ≤ 3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ε) := by
    calc
      (#L.vars : ℝ) = 3 / 4 * (p : ℝ) ^ 2 * (4 * (#L.vars : ℝ) / (3 * (p : ℝ) ^ 2)) := by
        field_simp [hp_pos.ne']
      _ ≤ 3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ε) := by gcongr
  exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))

/-- Every affine polynomial `L` has degree-`0` rank at most `#L.vars + 1`. -/
theorem polyRank_zero_le_card_vars_add_one {σ R : Type*} [CommSemiring R]
    {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) :
    polyRank 0 L ≤ #L.vars + 1 := by
  classical
  have hsub : L.support ⊆ insert (0 : σ →₀ ℕ) (L.vars.image fun i ↦ Finsupp.single i 1) := by
    intro m hm
    rcases mem_support_of_totalDegree_le_one hL hm with rfl | ⟨i, hi, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  rw [polyRank_eq_card_support]
  calc
    #L.support ≤ #(insert (0 : σ →₀ ℕ) (L.vars.image fun i ↦ Finsupp.single i 1)) :=
      Finset.card_le_card hsub
    _ ≤ #(L.vars.image fun i ↦ Finsupp.single i 1) + 1 := Finset.card_insert_le _ _
    _ ≤ #L.vars + 1 := Nat.add_le_add_right Finset.card_image_le 1

/-- Over `ZMod p` for prime `p`, on any alphabet `S` with `2 ≤ #S`, the relative degree-`0` rank
of an affine polynomial `L` equals its absolute degree-`0` rank. -/
theorem relPolyRank_zero_affine_eq {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ]
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) {L : MvPolynomial σ (ZMod p)} (hL : L.totalDegree ≤ 1) :
    relPolyRank 0 (S : Set (ZMod p)) L = polyRank 0 L := by
  refine le_antisymm (relPolyRank_le_polyRank 0 (S : Set (ZMod p)) L) ?_
  obtain ⟨P₀, hP₀deg, hP₀van, hP₀rk⟩ := hasRelPolyRankLe_relPolyRank 0 (S : Set (ZMod p)) L
  have hP₀_zero : P₀ = 0 :=
    eq_zero_of_vanishesOnPi_finset
      (fun i ↦ (degreeOf_le_totalDegree P₀ i).trans_lt (hP₀deg.trans_lt (hL.trans_lt hS)))
      hP₀van
  rw [hP₀_zero, sub_zero] at hP₀rk
  exact polyRank_le_iff.mpr hP₀rk

/-- Restricted-alphabet affine equidistribution (relative rank bound): if `2 ≤ #S`,
`L.totalDegree ≤ 1`, `s ≠ 0`, `0 < ε`, and `ε ≤ ‖polyBoxAvg S s L‖`, then
`relPolyRank 0 (S : Set (ZMod p)) L ≤ affineThreshold p ε`. -/
theorem relPolyRank_zero_affine_le_of_bias {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ #S) {s : ZMod p} (hs : s ≠ 0) {L : MvPolynomial (Fin n) (ZMod p)}
    (hL : L.totalDegree ≤ 1) {ε : ℝ} (hε : 0 < ε) (hbias : ε ≤ ‖polyBoxAvg S s L‖) :
    relPolyRank 0 (S : Set (ZMod p)) L ≤ affineThreshold p ε := by
  rw [relPolyRank_zero_affine_eq hS hL, affineThreshold_def]
  exact (polyRank_zero_le_card_vars_add_one hL).trans
    (Nat.add_le_add_right (card_vars_le_of_affine_bias hS hs hL hε hbias) 1)

/-- Polynomial bound for `ZMod.affineThreshold` at the quadratic-step threshold
`ε = (#S : ℝ)⁻¹ ^ ((p - 1) * k) / (2 * p)` when `k ≤ 44 * p ^ 5`. -/
theorem affineThreshold_poly_bound {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ #S) {k : ℕ} (hk : k ≤ 44 * p ^ 5) :
    affineThreshold p ((#S : ℝ)⁻¹ ^ ((p - 1) * k) / (2 * p)) ≤ 35 * p ^ 10 := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hS_le : #S ≤ p := by simpa [ZMod.card] using Finset.card_le_univ S
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hlogp : Real.log (p : ℝ) ≤ (p : ℝ) - 1 := Real.log_le_sub_one_of_pos hp_pos
  have hlogS : Real.log (#S : ℝ) ≤ (p : ℝ) - 1 :=
    (Real.log_le_log hS_pos (by exact_mod_cast hS_le)).trans hlogp
  have hlog_inv :
      Real.log (1 / ((#S : ℝ)⁻¹ ^ ((p - 1) * k) / (2 * p))) ≤
        44 * (p : ℝ) ^ 7 + (p : ℝ) := by
    have hinv_eq :
        1 / ((#S : ℝ)⁻¹ ^ ((p - 1) * k) / (2 * p)) =
          (2 * (p : ℝ)) * (#S : ℝ) ^ ((p - 1) * k) := by
      rw [one_div_div, inv_pow, div_inv_eq_mul, mul_comm]
    rw [hinv_eq, Real.log_mul (by positivity) (by positivity), Real.log_mul zero_lt_two.ne'
      hp_pos.ne', Real.log_pow]
    have hpk : ((p - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (p : ℝ) * (44 * (p : ℝ) ^ 5) := by
      have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      have hk_real : (k : ℝ) ≤ 44 * (p : ℝ) ^ 5 := by exact_mod_cast hk
      exact mul_le_mul hp1_le hk_real (Nat.cast_nonneg k) (by positivity)
    have hlogS_nonneg : 0 ≤ Real.log (#S : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ #S))
    have hprod_le : (((p - 1) * k : ℕ) : ℝ) * Real.log (#S : ℝ) ≤ 44 * (p : ℝ) ^ 7 := by
      rw [Nat.cast_mul]
      calc
        ((p - 1 : ℕ) : ℝ) * (k : ℝ) * Real.log (#S : ℝ)
          ≤ ((p : ℝ) * (44 * (p : ℝ) ^ 5)) * ((p : ℝ) - 1) :=
            mul_le_mul hpk hlogS hlogS_nonneg (by positivity)
        _ ≤ ((p : ℝ) * (44 * (p : ℝ) ^ 5)) * (p : ℝ) := by gcongr; linarith
        _ = 44 * (p : ℝ) ^ 7 := by ring
    linarith
  have hbound :
      3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ((#S : ℝ)⁻¹ ^ ((p - 1) * k) / (2 * p))) + 1 ≤
        35 * (p : ℝ) ^ 10 := by
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
    have hp_one : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hp_p3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ 9 := by
      have : (p : ℝ) ^ 3 * 1 ≤ (p : ℝ) ^ 3 * (p : ℝ) ^ 6 := by
        gcongr
        exact one_le_pow₀ hp_one
      nlinarith
    have hp_1 : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ hp_one
    have hp_9_10 : (p : ℝ) ^ 9 ≤ (p : ℝ) ^ 10 := by
      nlinarith [pow_pos (by positivity : (0 : ℝ) < p) 9]
    calc
      3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ((#S : ℝ)⁻¹ ^ ((p - 1) * k) / (2 * p))) + 1
        ≤ 3 / 4 * (p : ℝ) ^ 2 * (44 * (p : ℝ) ^ 7 + (p : ℝ)) + 1 := by gcongr
      _ = 33 * (p : ℝ) ^ 9 + 3 / 4 * (p : ℝ) ^ 3 + 1 := by ring
      _ ≤ 33 * (p : ℝ) ^ 9 + (p : ℝ) ^ 9 + (p : ℝ) ^ 9 := by nlinarith
      _ = 35 * (p : ℝ) ^ 9 := by ring
      _ ≤ 35 * (p : ℝ) ^ 10 := by linarith
  have h1_le : 1 ≤ 35 * p ^ 10 := by
    have : 1 ≤ p ^ 10 := Nat.one_le_pow 10 p (by omega)
    omega
  rw [affineThreshold_def]
  have hceil :
      Nat.ceil (3 / 4 * (p : ℝ) ^ 2 * Real.log (1 / ((#S : ℝ)⁻¹ ^ ((p - 1) * k) / (2 * p)))) ≤
        35 * p ^ 10 - 1 := by
    rw [Nat.ceil_le, Nat.cast_sub h1_le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one]
    linarith
  omega

end AffineEquidist

section Witnesses

/-- Concrete joint non-vacuity witness on `ZMod 3` and `S = {0, 1}`: `L = X 0` satisfies
`‖polyBoxAvg {0, 1} 1 (X 0)‖ = 1 / 2` and
`relPolyRank 0 {0, 1} (X 0) = 1 ≤ affineThreshold 3 (1 / 2)`. -/
theorem relPolyRank_zero_X0_zmod3_witness :
    relPolyRank 0 ({0, 1} : Set (ZMod 3)) (X 0 : MvPolynomial (Fin 1) (ZMod 3)) = 1 ∧
      ‖polyBoxAvg ({0, 1} : Finset (ZMod 3)) 1 (X 0 : MvPolynomial (Fin 1) (ZMod 3))‖ =
        1 / 2 ∧
      relPolyRank 0 ({0, 1} : Set (ZMod 3)) (X 0 : MvPolynomial (Fin 1) (ZMod 3)) ≤
        affineThreshold 3 (1 / 2) := by
  let S : Finset (ZMod 3) := {0, 1}
  let L : MvPolynomial (Fin 1) (ZMod 3) := X 0
  have hS : 2 ≤ #S := by decide
  have hL : L.totalDegree ≤ 1 := by simp [L]
  have hs : (1 : ZMod 3) ≠ 0 := by decide
  have hrk : relPolyRank 0 (S : Set (ZMod 3)) L = 1 := by
    rw [relPolyRank_zero_affine_eq hS hL, polyRank_eq_card_support]
    have hL_mon : L = monomial (Finsupp.single (0 : Fin 1) 1) (1 : ZMod 3) := by simp [L, X]
    rw [hL_mon, support_monomial]
    simp
  have hbias_eq : ‖polyBoxAvg S 1 L‖ = 1 / 2 := by
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hvars : L.vars = {0} := by
      ext i
      rw [mem_vars_iff_coeff_single_one_ne_zero hL i, Finset.mem_singleton]
      fin_cases i
      simp [L]
    have hne1 : (stdAddChar (N := 3)) ≠ 1 := fun h ↦
      injective_stdAddChar.ne (by decide : (1 : ZMod 3) ≠ 0)
        (by simpa using DFunLike.congr_fun h 1)
    have hsum3 :
        (stdAddChar (N := 3) 0 : ℂ) + stdAddChar (N := 3) 1 + stdAddChar (N := 3) 2 = 0 := by
      have h0 : ∑ i : ZMod 3, (stdAddChar (N := 3) i : ℂ) = 0 :=
        AddChar.sum_eq_zero_of_ne_one hne1
      have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      have h01' : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
      have h12' : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
      rw [huniv, Finset.sum_insert h01', Finset.sum_insert h12', Finset.sum_singleton,
        ← add_assoc] at h0
      exact h0
    have hpair_norm : ‖(stdAddChar (N := 3) 0 : ℂ) + stdAddChar (N := 3) 1‖ = 1 := by
      have heq : (stdAddChar (N := 3) 0 : ℂ) + stdAddChar (N := 3) 1 = -stdAddChar (N := 3) 2 :=
        eq_neg_of_add_eq_zero_left hsum3
      rw [heq, norm_neg, norm_stdAddChar_eq_one]
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have hcardS : #S = 2 := by decide
    rw [norm_polyBoxAvg_affine_eq hS_ne 1 hL, hvars, Finset.prod_singleton]
    have hsumS :
        ∑ t ∈ S, (stdAddChar (N := 3) (1 * L.coeff (Finsupp.single 0 1) * t) : ℂ) =
          (stdAddChar (N := 3) 0 : ℂ) + stdAddChar (N := 3) 1 := by
      simp [S, Finset.sum_pair h01, L]
    rw [hsumS, hcardS, norm_mul, hpair_norm, mul_one, norm_inv]
    norm_num
  exact ⟨by simpa [S, L] using hrk, by simpa [S, L] using hbias_eq,
    by simpa [S, L] using relPolyRank_zero_affine_le_of_bias hS hs hL (by norm_num) hbias_eq.ge⟩

end Witnesses

end ZMod
