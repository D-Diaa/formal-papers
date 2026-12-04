module

public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Exceptional Modulus `2p³` and Prime-Factorization Zero-Divisor Graph Classifications

This module establishes the cograph, pseudo-cograph, and polar structure of the exceptional
dyadic-cubic zero-divisor graph family `SimpleGraph.zeroDivisorGraph (ZMod (2 * p ^ 3))` for odd
primes `p` and of three-prime squarefree moduli `ZMod (p * q * r)`, and proves the complete
prime-factorization classifications of cograph and pseudo-cograph zero-divisor graphs over `ZMod n`
for all natural numbers `n : ℕ`.

## Main declarations

* `SimpleGraph.not_zeroDivisorGraph_zmod_two_mul_cube_isCograph`,
  `SimpleGraph.zeroDivisorGraph_zmod_two_mul_cube_isPseudoCograph`,
  `SimpleGraph.zeroDivisorGraph_zmod_two_mul_cube_isPolar`: the exceptional modulus `2 * p ^ 3`.
* `SimpleGraph.zeroDivisorGraph_zmod_mul_three_primes_isPolar`,
  `SimpleGraph.not_zeroDivisorGraph_zmod_mul_three_primes_isPseudoCograph`: polarity and
  non-pseudo-cograph obstruction for `p * q * r`.
* `SimpleGraph.zeroDivisorGraph_zmod_isCograph_iff`,
  `SimpleGraph.zeroDivisorGraph_zmod_isPseudoCograph_iff`: complete prime-factorization
  classifications over `ZMod n` for all `n : ℕ`.
-/

public section

namespace SimpleGraph

/-! ### 4. Exceptional Modulus `2p³` and Three Distinct Primes `pqr` -/

/-- For every odd prime `p`, `SimpleGraph.zeroDivisorGraph (ZMod (2 * p ^ 3))` is not a cograph. -/
theorem not_zeroDivisorGraph_zmod_two_mul_cube_isCograph {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (zeroDivisorGraph (ZMod (2 * p ^ 3))).IsCograph := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_sq : p ^ 2 = p * p := sq p; have hp_cb : p ^ 3 = p * p * p := by ring
  refine not_zeroDivisorGraph_zmod_isCograph_of_four_divisors
    (d₁ := p ^ 2) (d₂ := 2 * p) (d₃ := p ^ 3) (d₄ := 2)
    ⟨2 * p, by ring⟩ (by nlinarith) (by nlinarith) ⟨p ^ 2, by ring⟩ (by nlinarith) (by nlinarith)
    ⟨2, by ring⟩ (by nlinarith) (by nlinarith) ⟨p ^ 3, by ring⟩ (by omega) (by nlinarith)
    ⟨1, by ring⟩ ⟨p, by ring⟩ ⟨1, by ring⟩ ?_
    (Nat.not_dvd_of_pos_of_lt (by positivity) (by nlinarith))
    (Nat.not_dvd_of_pos_of_lt (by positivity) (by nlinarith))
  intro h
  have h2_p5 : 2 ∣ p ^ 5 := by convert dvd_trans ⟨p ^ 3, rfl⟩ h using 1; ring
  exact hp2 ((hp.eq_one_or_self_of_dvd 2
    (Nat.prime_two.dvd_of_dvd_pow h2_p5)).resolve_left (by decide)).symm

private lemma finFive_isCograph_of_isolated_zero_universal_four {H : SimpleGraph (Fin 5)}
    (h0 : ∀ j : Fin 5, ¬ H.Adj 0 j) (h4 : ∀ j : Fin 5, j ≠ 0 → j ≠ 4 → H.Adj 4 j) :
    H.IsCograph := by
  rw [isCograph_iff_forall_not_isInducedP4]; intro a b c d hp
  have hp_iff := isInducedP4_iff.mp hp
  have hne0 : ∀ {x y : Fin 5}, H.Adj x y → x ≠ 0 := fun hxy hx0 ↦ h0 _ (hx0 ▸ hxy)
  have ha0 := hne0 hp_iff.1; have hb0 := hne0 hp_iff.1.symm
  have hc0 := hne0 hp_iff.2.2.1; have hd0 := hne0 hp_iff.2.2.1.symm
  have hne4 : ∀ {x y : Fin 5}, x ≠ y → y ≠ 0 → ¬ H.Adj x y → x ≠ 4 :=
    fun hxy hy0 hn hx4 ↦ hn (hx4 ▸ h4 _ hy0 (hx4 ▸ hxy.symm))
  have ha4 := hne4 hp.ne_13 hc0 hp_iff.2.2.2.1; have hb4 := hne4 hp.ne_24 hd0 hp_iff.2.2.2.2.1
  have hc4 := hne4 hp.ne_13.symm ha0 fun h ↦ hp_iff.2.2.2.1 h.symm
  have hd4 := hne4 hp.ne_24.symm hb0 fun h ↦ hp_iff.2.2.2.2.1 h.symm
  let toThree (x : Fin 5) : Fin 3 := ⟨min (x.val - 1) 2, by omega⟩
  have hval_inj : ∀ {x y : Fin 5}, x ≠ 0 → x ≠ 4 → y ≠ 0 → y ≠ 4 →
      toThree x = toThree y → x = y := fun hx0 hx4 hy0 hy4 heq ↦ by
    have := congrArg Fin.val heq
    have := Fin.val_ne_of_ne hx0; have := Fin.val_ne_of_ne hx4
    have := Fin.val_ne_of_ne hy0; have := Fin.val_ne_of_ne hy4
    exact Fin.ext (by dsimp [toThree] at *; omega)
  have h12 := hp.ne_12; have h13 := hp.ne_13; have h14 := hp.ne_14
  have h23 := hp.ne_23; have h24 := hp.ne_24; have h34 := hp.ne_34
  let g : Fin 4 → Fin 3 := ![toThree a, toThree b, toThree c, toThree d]
  have hinj : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [g] at hij <;> try rfl
    all_goals exact absurd (hval_inj (by assumption) (by assumption)
      (by assumption) (by assumption) hij) (by first | assumption | exact Ne.symm ‹_›)
  have hle := Fintype.card_le_of_injective g hinj; simp only [Fintype.card_fin] at hle; omega

private lemma mem_proper_divisors_two_mul_cube {p d : ℕ} (hp : p.Prime)
    (hd : d ∣ 2 * p ^ 3) (hd1 : 1 < d) (hdlt : d < 2 * p ^ 3) :
    d = 2 ∨ d = p ∨ d = 2 * p ∨ d = p ^ 2 ∨ d = 2 * p ^ 2 ∨ d = p ^ 3 := by
  by_cases h2d : 2 ∣ d
  · obtain ⟨c, rfl⟩ := h2d
    obtain ⟨k, hk_le, rfl⟩ :=
      (Nat.dvd_prime_pow hp).mp ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl (mul_one 2)
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd rfl (ne_of_lt hdlt)
  · obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left hd)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · rw [pow_zero] at hd1; omega
    · exact Or.inr (Or.inl (pow_one p))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- For every odd prime `p`, `zeroDivisorGraph (ZMod (2 * p ^ 3))` is a pseudo-cograph. -/
theorem zeroDivisorGraph_zmod_two_mul_cube_isPseudoCograph {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (zeroDivisorGraph (ZMod (2 * p ^ 3))).IsPseudoCograph := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_sq : p ^ 2 = p * p := sq p; have hp_cb : p ^ 3 = p * p * p := by ring
  have : NeZero (2 * p ^ 3) := ⟨by positivity⟩
  have h2_dvd : 2 ∣ 2 * p ^ 3 := ⟨p ^ 3, rfl⟩; have hn_gt : 2 < 2 * p ^ 3 := by nlinarith
  let v₀ : Ring.nonZeroZeroDivisors (ZMod (2 * p ^ 3)) :=
    ⟨(((2 * p ^ 3) / 2 : ℕ) : ZMod (2 * p ^ 3)), ZMod.half_mem_nonZeroZeroDivisors h2_dvd hn_gt⟩
  let d : Fin 5 → ℕ := ![2, p, 2 * p, p ^ 2, 2 * p ^ 2]
  have hH : (divisorQuotientGraph (2 * p ^ 3) d).IsCograph := by
    refine finFive_isCograph_of_isolated_zero_universal_four (fun j ⟨_, hdvd⟩ ↦
      Nat.not_dvd_of_pos_of_lt (by fin_cases j <;> dsimp [d] <;> positivity)
        (by fin_cases j <;> dsimp [d] <;> nlinarith) hdvd) (fun j hj0 hj4 ↦ ⟨hj4.symm, ?_⟩)
    fin_cases j
    · exact absurd rfl hj0
    · exact ⟨1, by dsimp [d]; ring⟩
    · exact ⟨2, by dsimp [d]; ring⟩
    · exact ⟨p, by dsimp [d]; ring⟩
    · exact absurd rfl hj4
  refine IsPseudoCograph.of_induce_compl_singleton
    (induce_compl_singleton_isCograph_of_divisorQuotient v₀ d hH fun w ↦ ?_)
  obtain ⟨hd, hd1, hdlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor w.1
  rcases mem_proper_divisors_two_mul_cube hp hd hd1 hdlt with h | h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exfalso
    have hw : w.1 ∈ ZMod.zeroDivisorStratum (2 * p ^ 3) ((2 * p ^ 3) / 2) := by
      rw [ZMod.mem_zeroDivisorStratum_iff, Nat.mul_div_right (p ^ 3) (by decide)]; exact h
    rw [ZMod.zeroDivisorStratum_half_eq_singleton h2_dvd hn_gt, Set.mem_singleton_iff] at hw
    exact w.2 (Set.mem_singleton_iff.mpr hw)

/-- For every odd prime `p`, `SimpleGraph.zeroDivisorGraph (ZMod (2 * p ^ 3))` is polar. -/
theorem zeroDivisorGraph_zmod_two_mul_cube_isPolar {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (zeroDivisorGraph (ZMod (2 * p ^ 3))).IsPolar := by
  have : NeZero (2 * p ^ 3) := ⟨mul_ne_zero (by decide) (pow_ne_zero 3 hp.ne_zero)⟩
  let A : Set (Ring.nonZeroZeroDivisors (ZMod (2 * p ^ 3))) :=
    {x | 2 * p ∣ x.1.val ∨ p ^ 3 ∣ x.1.val}
  have hcop2p : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  refine isPolar_iff.mpr ⟨A, ⟨fun u v w huv hvw huw ↦ ?_⟩,
    IsIndepSet.isClusterGraph_induce fun x hx y hy hxy hadj ↦ ?_⟩
  · have heavy_adj : ∀ {s t : A}, s ≠ t → (2 * p ^ 2 ∣ s.1.1.val ∨ p ^ 3 ∣ s.1.1.val) →
        (zeroDivisorGraph (ZMod (2 * p ^ 3))).Adj s.1 t.1 := fun {s t} hst hheavy ↦ by
      rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Subtype.coe_ne_coe.mpr hst)]
      rcases hheavy with hs2p2 | hsp3
      · exact t.2.elim (fun ht ↦ dvd_trans ⟨2, by ring⟩ (mul_dvd_mul hs2p2 ht))
          (fun ht ↦ dvd_trans ⟨p ^ 2, by ring⟩ (mul_dvd_mul hs2p2 ht))
      · rcases t.2 with ht2p | htp3
        · exact dvd_trans ⟨p, by ring⟩ (mul_dvd_mul hsp3 ht2p)
        · exfalso
          have val_eq : ∀ {z : Ring.nonZeroZeroDivisors (ZMod (2 * p ^ 3))},
              p ^ 3 ∣ z.1.val → z.1 = ((p ^ 3 : ℕ) : ZMod (2 * p ^ 3)) := fun {z} ⟨k, hk⟩ ↦ by
            have hz0 : 0 < z.1.val := Nat.pos_of_ne_zero fun h ↦ z.2.1 ((ZMod.val_eq_zero _).mp h)
            have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hk; omega
            have hlt : p ^ 3 * k < p ^ 3 * 2 := hk.symm.trans_lt (mul_comm 2 _ ▸ ZMod.val_lt z.1)
            have hk1 : k = 1 := by have := lt_of_mul_lt_mul_left hlt (Nat.zero_le _); omega
            rw [← ZMod.natCast_zmod_val z.1, hk, hk1, mul_one]
          exact hst (Subtype.ext (Subtype.ext ((val_eq hsp3).trans (val_eq htp3).symm)))
    by_cases huv_eq : u = v
    · subst huv_eq; exact hvw huw
    · by_cases hvw_eq : v = w
      · subst hvw_eq; exact huv huw
      · have not_p2 : ∀ {s : A}, ¬ (2 * p ^ 2 ∣ s.1.1.val ∨ p ^ 3 ∣ s.1.1.val) →
            ¬ p ^ 2 ∣ s.1.1.val := fun {s} hns hp2s ↦ s.2.elim
          (fun hs2p ↦ hns (Or.inl ((hcop2p.pow_right 2).mul_dvd_of_dvd_of_dvd
            (dvd_trans ⟨p, rfl⟩ hs2p) hp2s))) (fun hsp3 ↦ hns (Or.inr hsp3))
        have hu0 : u.1.1.val ≠ 0 := fun h0 ↦ u.1.2.1 ((ZMod.val_eq_zero u.1.1).mp h0)
        have hw0 : w.1.1.val ≠ 0 := fun h0 ↦ w.1.2.1 ((ZMod.val_eq_zero w.1.1).mp h0)
        have hfu := Nat.lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hu0).mpr
          (not_p2 fun hh ↦ huv (heavy_adj huv_eq hh)))
        have hfw := Nat.lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hw0).mpr
          (not_p2 fun hh ↦ hvw (heavy_adj (Ne.symm hvw_eq) hh).symm))
        have hf_uw := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hu0 hw0)).mp
          (dvd_trans ⟨2, mul_comm _ _⟩
            ((ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Subtype.coe_ne_coe.mpr huw.ne)).mp huw))
        rw [Nat.factorization_mul hu0 hw0, Finsupp.add_apply] at hf_uw; omega
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, A] at hx hy
    have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hxy).mp hadj
    have hp3_xy : p ^ 3 ∣ x.1.val * y.1.val := dvd_trans ⟨2, mul_comm _ _⟩ hdvd
    rcases Nat.prime_two.dvd_mul.mp (dvd_trans ⟨p ^ 3, rfl⟩ hdvd) with h2x | h2y
    · exact hy.2 (((hp.coprime_iff_not_dvd.mpr fun hpx ↦
        hx.1 (hcop2p.mul_dvd_of_dvd_of_dvd h2x hpx)).pow_left 3).dvd_of_dvd_mul_left hp3_xy)
    · exact hx.2 (((hp.coprime_iff_not_dvd.mpr fun hpy ↦
        hy.1 (hcop2p.mul_dvd_of_dvd_of_dvd h2y hpy)).pow_left 3).dvd_of_dvd_mul_right hp3_xy)

/-- For any three pairwise distinct primes `p, q, r`,
`SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))` is polar. -/
theorem zeroDivisorGraph_zmod_mul_three_primes_isPolar {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (zeroDivisorGraph (ZMod (p * q * r))).IsPolar := by
  have : NeZero (p * q * r) := ⟨mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have hcpq := (Nat.coprime_primes hp hq).mpr hpq; have hcpr := (Nat.coprime_primes hp hr).mpr hpr
  have hcqr := (Nat.coprime_primes hq hr).mpr hqr
  have hcpqr : (p * q).Coprime r := hcpr.mul_left hcqr
  let A : Set (Ring.nonZeroZeroDivisors (ZMod (p * q * r))) :=
    {x | p * q ∣ x.1.val ∨ p * r ∣ x.1.val ∨ q * r ∣ x.1.val}
  refine isPolar_iff.mpr ⟨A, ?_, IsIndepSet.isClusterGraph_induce fun x hx y hy hxy hadj ↦ ?_⟩
  · let part : A → Fin 3 := fun u ↦
      if ¬ p ∣ u.1.1.val then 0 else if ¬ q ∣ u.1.1.val then 1 else 2
    have hna : ∀ u : A, ¬ (p ∣ u.1.1.val ∧ q ∣ u.1.1.val ∧ r ∣ u.1.1.val) := fun u ⟨h1, h2, h3⟩ ↦
      not_le_of_gt (ZMod.val_lt u.1.1) (Nat.le_of_dvd
        (Nat.pos_of_ne_zero fun h0 ↦ u.1.2.1 ((ZMod.val_eq_zero _).mp h0))
        (hcpqr.mul_dvd_of_dvd_of_dvd (hcpq.mul_dvd_of_dvd_of_dvd h1 h2) h3))
    have hmiss : ∀ u : A, (¬ p ∣ u.1.1.val ↔ part u = 0) ∧ (¬ q ∣ u.1.1.val ↔ part u = 1) ∧
        (¬ r ∣ u.1.1.val ↔ part u = 2) := fun u ↦ by
      have hn := hna u
      rcases u.2 with hpqu | hpru | hqru
      · have h1 := dvd_of_mul_right_dvd hpqu; have h2 := dvd_of_mul_left_dvd hpqu
        have h3 : ¬ r ∣ u.1.1.val := fun h ↦ hn ⟨h1, h2, h⟩; simp [part, h1, h2, h3]
      · have h1 := dvd_of_mul_right_dvd hpru; have h3 := dvd_of_mul_left_dvd hpru
        have h2 : ¬ q ∣ u.1.1.val := fun h ↦ hn ⟨h1, h, h3⟩; simp [part, h1, h2, h3]
      · have h2 := dvd_of_mul_right_dvd hqru; have h3 := dvd_of_mul_left_dvd hqru
        have h1 : ¬ p ∣ u.1.1.val := fun h ↦ hn ⟨h, h2, h3⟩; simp [part, h1, h2, h3]
    have hadj_part : ∀ u v : A,
        ((zeroDivisorGraph (ZMod (p * q * r))).induce A).Adj u v ↔ part u ≠ part v := by
      intro u v; constructor
      · intro hadj heq
        have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul
          (Subtype.coe_ne_coe.mpr hadj.ne)).mp hadj
        obtain ⟨c, hc⟩ : ∃ c : Fin 3, part u = c := ⟨part u, rfl⟩
        fin_cases c
        · exact (hp.dvd_mul.mp (dvd_trans ⟨q * r, by ring⟩ hdvd)).elim
            ((hmiss u).1.mpr hc) ((hmiss v).1.mpr (heq.symm.trans hc))
        · exact (hq.dvd_mul.mp (dvd_trans ⟨p * r, by ring⟩ hdvd)).elim
            ((hmiss u).2.1.mpr hc) ((hmiss v).2.1.mpr (heq.symm.trans hc))
        · exact (hr.dvd_mul.mp (dvd_trans ⟨p * q, by ring⟩ hdvd)).elim
            ((hmiss u).2.2.mpr hc) ((hmiss v).2.2.mpr (heq.symm.trans hc))
      · intro hne_p
        change (zeroDivisorGraph (ZMod (p * q * r))).Adj u.1 v.1
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul
          (fun h ↦ hne_p (congrArg part (Subtype.ext h)))]
        have hor : ∀ {s : ℕ} {i : Fin 3}, (¬ s ∣ u.1.1.val ↔ part u = i) →
            (¬ s ∣ v.1.1.val ↔ part v = i) → s ∣ u.1.1.val * v.1.1.val := fun {s _} hu_i hv_i ↦ by
          by_cases hsu : s ∣ u.1.1.val
          · exact dvd_mul_of_dvd_left hsu _
          · exact dvd_mul_of_dvd_right
              (by by_contra hnv; exact hne_p ((hu_i.mp hsu).trans (hv_i.mp hnv).symm)) _
        exact hcpqr.mul_dvd_of_dvd_of_dvd (hcpq.mul_dvd_of_dvd_of_dvd
          (hor (hmiss u).1 (hmiss v).1) (hor (hmiss u).2.1 (hmiss v).2.1))
          (hor (hmiss u).2.2 (hmiss v).2.2)
    exact ⟨fun u v w huv hvw huw ↦ by
      rw [hadj_part] at huv hvw huw; push Not at huv hvw; exact huw (huv.trans hvw)⟩
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, A] at hx hy
    have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hxy).mp hadj
    rcases hp.dvd_mul.mp (dvd_trans ⟨q * r, by ring⟩ hdvd) with hpx | hpy <;>
      rcases hq.dvd_mul.mp (dvd_trans ⟨p * r, by ring⟩ hdvd) with hqx | hqy
    · exact hx.1 (hcpq.mul_dvd_of_dvd_of_dvd hpx hqx)
    · exact (hr.dvd_mul.mp (dvd_trans ⟨p * q, by ring⟩ hdvd)).elim
        (fun hrx ↦ hx.2.1 (hcpr.mul_dvd_of_dvd_of_dvd hpx hrx))
        (fun hry ↦ hy.2.2 (hcqr.mul_dvd_of_dvd_of_dvd hqy hry))
    · exact (hr.dvd_mul.mp (dvd_trans ⟨p * q, by ring⟩ hdvd)).elim
        (fun hrx ↦ hx.2.2 (hcqr.mul_dvd_of_dvd_of_dvd hqx hrx))
        (fun hry ↦ hy.2.1 (hcpr.mul_dvd_of_dvd_of_dvd hpy hry))
    · exact hy.1 (hcpq.mul_dvd_of_dvd_of_dvd hpy hqy)

private lemma not_dvd_of_pow_dvd_gt_factorization {p n M : ℕ} (hp : p.Prime) (k : ℕ) (hn0 : n ≠ 0)
    (hM : p ^ k ∣ M) (hk : n.factorization p < k) : ¬ M ∣ n :=
  fun h ↦ not_le_of_gt hk ((hp.pow_dvd_iff_le_factorization hn0).mp (dvd_trans hM h))

private lemma not_isPseudoCograph_of_three_primeFactors {n : ℕ} (hn0 : n ≠ 0)
    (hcard : 3 ≤ n.primeFactors.card) : ¬ (zeroDivisorGraph (ZMod n)).IsPseudoCograph := by
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.le_card_iff_exists_subset_card.mp hcard
  obtain ⟨p₀, q₀, r₀, hpq₀, hpr₀, hqr₀, rfl⟩ := Finset.card_eq_three.mp hs_card
  have ⟨hp₀, hp₀n, _⟩ := Nat.mem_primeFactors.mp (hs_sub (by simp : p₀ ∈ {p₀, q₀, r₀}))
  have ⟨hq₀, hq₀n, _⟩ := Nat.mem_primeFactors.mp (hs_sub (by simp : q₀ ∈ {p₀, q₀, r₀}))
  have ⟨hr₀, hr₀n, _⟩ := Nat.mem_primeFactors.mp (hs_sub (by simp : r₀ ∈ {p₀, q₀, r₀}))
  have ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hpn, hqn, hrn, hp2, hq2⟩ :
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        p ∣ n ∧ q ∣ n ∧ r ∣ n ∧ p ≠ 2 ∧ q ≠ 2 := by
    by_cases h1 : p₀ = 2
    · exact ⟨q₀, r₀, p₀, hq₀, hr₀, hp₀, hqr₀, hpq₀.symm, hpr₀.symm,
        hq₀n, hr₀n, hp₀n, h1 ▸ hpq₀.symm, h1 ▸ hpr₀.symm⟩
    · by_cases h2 : q₀ = 2
      · exact ⟨p₀, r₀, q₀, hp₀, hr₀, hq₀, hpr₀, hpq₀, hqr₀.symm,
          hp₀n, hr₀n, hq₀n, h1, h2 ▸ hqr₀.symm⟩
      · exact ⟨p₀, q₀, r₀, hp₀, hq₀, hr₀, hpq₀, hpr₀, hqr₀, hp₀n, hq₀n, hr₀n, h1, h2⟩
  let a := n.factorization p; let b := n.factorization q; let c := n.factorization r
  have ha := hp.factorization_pos_of_dvd hn0 hpn; have hb := hq.factorization_pos_of_dvd hn0 hqn
  have hc := hr.factorization_pos_of_dvd hn0 hrn
  have hpa : 3 ≤ p ^ a := le_trans (by have := hp.two_le; omega) (Nat.le_self_pow (by omega) p)
  have hqb : 3 ≤ q ^ b := le_trans (by have := hq.two_le; omega) (Nat.le_self_pow (by omega) q)
  have hrc : 2 ≤ r ^ c := le_trans hr.two_le (Nat.le_self_pow (by omega) r)
  have hdvd_pq : p ^ a * q ^ b ∣ n :=
    ((((Nat.coprime_primes hp hq).mpr hpq).pow_left a).pow_right b).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd n p) (Nat.ordProj_dvd n q)
  have hdvd_pqr : p ^ a * q ^ b * r ^ c ∣ n :=
    (((((Nat.coprime_primes hp hr).mpr hpr).pow_left a).pow_right c).mul_left
      ((((Nat.coprime_primes hq hr).mpr hqr).pow_left b).pow_right c)).mul_dvd_of_dvd_of_dvd
      hdvd_pq (Nat.ordProj_dvd n r)
  exact not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_quotients hn0
    (A₁ := p ^ a * r ^ c) (A₂ := q ^ b) (A₃ := p ^ a) (A₄ := q ^ b * r ^ c)
    (by nlinarith) hqb hpa (by nlinarith)
    (by convert hdvd_pqr using 1; ring) (by convert hdvd_pq using 1; ring)
    (by convert hdvd_pqr using 1; ring)
    (not_dvd_of_pow_dvd_gt_factorization hp (a + a) hn0 ⟨r ^ c, by rw [pow_add]; ring⟩ (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hq (b + b) hn0 ⟨r ^ c, by rw [pow_add]; ring⟩ (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hr (c + c) hn0
      ⟨p ^ a * q ^ b, by rw [pow_add]; ring⟩ (by omega))

/-- For any three pairwise distinct primes `p, q, r`,
`SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))` is not a pseudo-cograph. -/
theorem not_zeroDivisorGraph_zmod_mul_three_primes_isPseudoCograph {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (zeroDivisorGraph (ZMod (p * q * r))).IsPseudoCograph := by
  have hn0 : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have hsub : ({p, q, r} : Finset ℕ) ⊆ (p * q * r).primeFactors := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, ⟨q * r, by ring⟩, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, ⟨p * r, by ring⟩, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, ⟨p * q, by ring⟩, hn0⟩
  have hcard3 : ({p, q, r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  exact not_isPseudoCograph_of_three_primeFactors hn0 (hcard3 ▸ Finset.card_le_card hsub)

/-! ### 5. Complete Prime-Factorization Classifications and Concrete Witnesses -/

private lemma factorization_mul_prime_pow_left {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a b : ℕ) : (p ^ a * q ^ b).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
    Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, add_zero]

private lemma factorization_mul_prime_pow_right {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a b : ℕ) : (p ^ a * q ^ b).factorization q = b := by
  rw [mul_comm]; exact factorization_mul_prime_pow_left hq hp hpq.symm b a

private lemma not_isPseudoCograph_regime_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : p ≠ 2) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ (zeroDivisorGraph (ZMod (p ^ a * q ^ b))).IsPseudoCograph := by
  have hn0 : p ^ a * q ^ b ≠ 0 := mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpa1 : 3 ≤ p ^ (a - 1) := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hp_split : p ^ a = p * p ^ (a - 1) := (mul_pow_sub_one (by omega) p).symm
  have hqb : 4 ≤ q ^ b :=
    le_trans (Nat.pow_le_pow_left hq.two_le 2) (Nat.pow_le_pow_right hq.pos hb)
  have hfp := factorization_mul_prime_pow_left hp hq hpq a b
  have hfq := factorization_mul_prime_pow_right hp hq hpq a b
  exact not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_quotients hn0
    (A₁ := p * q ^ b) (A₂ := p ^ (a - 1)) (A₃ := q ^ b) (A₄ := p ^ a)
    (by nlinarith) hpa1 (by omega) (by rw [hp_split]; nlinarith)
    ⟨1, by rw [hp_split]; ring⟩ ⟨p, by rw [hp_split]; ring⟩ ⟨1, by ring⟩
    (not_dvd_of_pow_dvd_gt_factorization hq (b + b) hn0 ⟨p, by rw [pow_add]; ring⟩ (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hp (a - 1 + a) hn0
      (dvd_of_eq (pow_add p (a - 1) a)) (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hp (a + 1) hn0 ⟨q ^ b, by rw [pow_succ]; ring⟩ (by omega))

private lemma not_isPseudoCograph_regime_three {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ha : 2 ≤ a) :
    ¬ (zeroDivisorGraph (ZMod (p ^ a * q))).IsPseudoCograph := by
  have hn0 : p ^ a * q ≠ 0 := mul_ne_zero (pow_ne_zero a hp.ne_zero) hq.ne_zero
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hfp : (p ^ a * q).factorization p = a := by
    simpa only [pow_one] using factorization_mul_prime_pow_left hp hq hpq a 1
  have hfq : (p ^ a * q).factorization q = 1 := by
    simpa only [pow_one] using factorization_mul_prime_pow_right hp hq hpq a 1
  exact not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_quotients hn0
    (A₁ := p ^ a) (A₂ := q) (A₃ := p) (A₄ := p * q)
    (le_trans hp3 (Nat.le_self_pow (by omega) p)) hq3 hp3 (by nlinarith) dvd_rfl
    (dvd_trans (dvd_of_eq (mul_comm q p)) (mul_dvd_mul_right (dvd_pow_self p (by omega)) q))
    (dvd_trans (dvd_of_eq (by ring : p * (p * q) = p ^ 2 * q))
      (mul_dvd_mul_right (Nat.pow_dvd_pow p ha) q))
    (not_dvd_of_pow_dvd_gt_factorization hp (a + 1) hn0 (dvd_of_eq (pow_succ p a)) (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hq 2 hn0 ⟨p, by ring⟩ (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hp (a + 1) hn0 ⟨q, by rw [pow_succ]; ring⟩ (by omega))

private lemma not_isPseudoCograph_regime_four {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : 3 ≤ a) : ¬ (zeroDivisorGraph (ZMod (2 ^ a * q))).IsPseudoCograph := by
  have hn0 : 2 ^ a * q ≠ 0 := mul_ne_zero (pow_ne_zero a (by decide)) hq.ne_zero
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h8_dvd : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
  have hf2 : (2 ^ a * q).factorization 2 = a := by
    simpa only [pow_one] using factorization_mul_prime_pow_left Nat.prime_two hq hq2.symm a 1
  have hfq : (2 ^ a * q).factorization q = 1 := by
    simpa only [pow_one] using factorization_mul_prime_pow_right Nat.prime_two hq hq2.symm a 1
  exact not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_quotients hn0
    (A₁ := 2 ^ a) (A₂ := q) (A₃ := 4) (A₄ := 2 * q)
    (le_trans (by decide : 3 ≤ 8) (Nat.le_of_dvd (by positivity) h8_dvd)) hq3 (by decide) (by omega)
    dvd_rfl
    (dvd_trans (dvd_of_eq (by ring : q * 4 = 2 ^ 2 * q))
      (mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega : 2 ≤ a)) q))
    (dvd_trans (dvd_of_eq (by ring : 4 * (2 * q) = 2 ^ 3 * q)) (mul_dvd_mul_right h8_dvd q))
    (not_dvd_of_pow_dvd_gt_factorization Nat.prime_two (a + 2) hn0
      (dvd_of_eq (pow_add 2 a 2)) (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hq 2 hn0 ⟨2, by ring⟩ (by omega))
    (not_dvd_of_pow_dvd_gt_factorization Nat.prime_two (a + 1) hn0
      ⟨q, by rw [pow_succ]; ring⟩ (by omega))

private lemma not_isPseudoCograph_regime_five {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 4 ≤ a) : ¬ (zeroDivisorGraph (ZMod (2 * p ^ a))).IsPseudoCograph := by
  have hn0 : 2 * p ^ a ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hs1 : p ^ a = p * p ^ (a - 1) := (mul_pow_sub_one (by omega) p).symm
  have hs2 : p ^ (a - 1) = p * p ^ (a - 2) := by
    simpa only [show a - 1 - 1 = a - 2 by omega] using
      (mul_pow_sub_one (by omega : a - 1 ≠ 0) p).symm
  have hf2 : (2 * p ^ a).factorization 2 = 1 := by
    simpa only [pow_one] using factorization_mul_prime_pow_left Nat.prime_two hp hp2.symm 1 a
  have hfp : (2 * p ^ a).factorization p = a := by
    simpa only [pow_one] using factorization_mul_prime_pow_right Nat.prime_two hp hp2.symm 1 a
  exact not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_quotients hn0
    (A₁ := p ^ (a - 1)) (A₂ := 2 * p) (A₃ := p ^ (a - 2)) (A₄ := 2 * p ^ 2)
    (le_trans hp3 (Nat.le_self_pow (by omega) p)) (by omega)
    (le_trans hp3 (Nat.le_self_pow (by omega) p)) (by rw [sq]; nlinarith)
    ⟨1, by rw [hs1]; ring⟩ ⟨p, by rw [hs1, hs2]; ring⟩ ⟨1, by rw [hs1, hs2]; ring⟩
    (not_dvd_of_pow_dvd_gt_factorization hp (a + 1) hn0
      (by rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega : a + 1 ≤ a - 1 + (a - 2))) (by omega))
    (not_dvd_of_pow_dvd_gt_factorization Nat.prime_two 2 hn0 ⟨p ^ 3, by ring⟩ (by omega))
    (not_dvd_of_pow_dvd_gt_factorization hp (a + 1) hn0
      ⟨2, by calc p ^ (a - 1) * (2 * p ^ 2) = p ^ (a - 1 + 2) * 2 := by rw [pow_add]; ring
        _ = p ^ (a + 1) * 2 := by rw [show a - 1 + 2 = a + 1 by omega]⟩ (by omega))

private lemma two_prime_one_exp_dichotomy {n p q : ℕ} (a : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 2 ≤ a) (hn_eq : n = p ^ a * q)
    (hps : (zeroDivisorGraph (ZMod n)).IsPseudoCograph) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ (n = 4 * r ∨ n = 2 * r ^ 2 ∨ n = 2 * r ^ 3) := by
  by_cases hp2 : p = 2
  · have hq2 : q ≠ 2 := hp2 ▸ hpq.symm
    by_cases ha2 : a = 2
    · exact ⟨q, hq, hq2, Or.inl (by rw [hn_eq, hp2, ha2]; ring)⟩
    · have hn_2 : n = 2 ^ a * q := by rw [hn_eq, hp2]
      exact absurd (hn_2 ▸ hps) (not_isPseudoCograph_regime_four hq hq2 (by omega))
  · by_cases hq2 : q = 2
    · have hn_2p : n = 2 * p ^ a := by rw [hn_eq, hq2, mul_comm]
      by_cases ha2 : a = 2
      · exact ⟨p, hp, hp2, Or.inr (Or.inl (by rw [hn_2p, ha2]))⟩
      · by_cases ha3 : a = 3
        · exact ⟨p, hp, hp2, Or.inr (Or.inr (by rw [hn_2p, ha3]))⟩
        · exact absurd (hn_2p ▸ hps) (not_isPseudoCograph_regime_five hp hp2 (by omega))
    · exact absurd (hn_eq ▸ hps) (not_isPseudoCograph_regime_three hp hq hpq hp2 hq2 ha)

private lemma zmod_pseudoCograph_classification_aux {n : ℕ}
    (hps : (zeroDivisorGraph (ZMod n)).IsPseudoCograph) :
    (n ≤ 1 ∨ IsPrimePow n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) ∨
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (n = 4 * p ∨ n = 2 * p ^ 2 ∨ n = 2 * p ^ 3) := by
  by_cases hn1 : n ≤ 1
  · exact Or.inl (Or.inl hn1)
  · have hn0 : n ≠ 0 := by omega
    by_cases hcard3 : 3 ≤ n.primeFactors.card
    · exact absurd hps (not_isPseudoCograph_of_three_primeFactors hn0 hcard3)
    · have hcard_pos : 0 < n.primeFactors.card := by
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩
      rcases (by omega : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2) with hcard1 | hcard2
      · exact Or.inl (Or.inr (Or.inl (isPrimePow_iff_card_primeFactors_eq_one.mpr hcard1)))
      · obtain ⟨p₀, q₀, hpq₀, hpf⟩ := Finset.card_eq_two.mp hcard2
        obtain ⟨hp₀, hp₀n, _⟩ := Nat.mem_primeFactors.mp (by simp [hpf] : p₀ ∈ n.primeFactors)
        obtain ⟨hq₀, hq₀n, _⟩ := Nat.mem_primeFactors.mp (by simp [hpf] : q₀ ∈ n.primeFactors)
        let a₀ := n.factorization p₀; let b₀ := n.factorization q₀
        have ha₀ := hp₀.factorization_pos_of_dvd hn0 hp₀n
        have hb₀ := hq₀.factorization_pos_of_dvd hn0 hq₀n
        have hn_eq : n = p₀ ^ a₀ * q₀ ^ b₀ := by
          calc n = n.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hn0).symm
            _ = ∏ x ∈ n.primeFactors, x ^ n.factorization x :=
              Nat.prod_factorization_eq_prod_primeFactors (· ^ ·)
            _ = p₀ ^ a₀ * q₀ ^ b₀ := by rw [hpf, Finset.prod_pair hpq₀]
        by_cases ha1 : a₀ = 1
        · by_cases hb1 : b₀ = 1
          · exact Or.inl (Or.inr (Or.inr ⟨p₀, q₀, hp₀, hq₀, hpq₀,
              by rw [hn_eq, ha1, hb1, pow_one, pow_one]⟩))
          · exact Or.inr (two_prime_one_exp_dichotomy b₀ hq₀ hp₀ hpq₀.symm (by omega)
              (by rw [hn_eq, ha1, pow_one, mul_comm]) hps)
        · by_cases hb1 : b₀ = 1
          · exact Or.inr (two_prime_one_exp_dichotomy a₀ hp₀ hq₀ hpq₀ (by omega)
              (by rw [hn_eq, hb1, pow_one]) hps)
          · by_cases hp2 : p₀ = 2
            · have hn_swap : n = q₀ ^ b₀ * p₀ ^ a₀ := by rw [hn_eq, mul_comm]
              exact absurd (hn_swap ▸ hps) (not_isPseudoCograph_regime_two hq₀ hp₀ hpq₀.symm
                (hp2 ▸ hpq₀.symm) (by omega) (by omega))
            · exact absurd (hn_eq ▸ hps)
                (not_isPseudoCograph_regime_two hp₀ hq₀ hpq₀ hp2 (by omega) (by omega))

/-- **Complete prime-factorization classification of cograph zero-divisor graphs of `ℤ/nℤ`**:
for every `n : ℕ`, `SimpleGraph.zeroDivisorGraph (ZMod n)` is a cograph iff `n ≤ 1`,
`IsPrimePow n`, or `n = p * q` for distinct primes `p ≠ q`. -/
theorem zeroDivisorGraph_zmod_isCograph_iff {n : ℕ} :
    (zeroDivisorGraph (ZMod n)).IsCograph ↔
      n ≤ 1 ∨ IsPrimePow n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q := by
  refine ⟨fun hcog ↦ ?_, ?_⟩
  · rcases zmod_pseudoCograph_classification_aux hcog.isPseudoCograph with h | ⟨p, hp, hp2, hfam⟩
    · exact h
    · exfalso; rcases hfam with rfl | rfl | rfl
      · exact not_zeroDivisorGraph_zmod_sq_mul_prime_isCograph Nat.prime_two hp hp2.symm
          ((by ring : 4 * p = 2 ^ 2 * p) ▸ hcog)
      · exact not_zeroDivisorGraph_zmod_sq_mul_prime_isCograph hp Nat.prime_two hp2
          (mul_comm 2 (p ^ 2) ▸ hcog)
      · exact not_zeroDivisorGraph_zmod_two_mul_cube_isCograph hp hp2 hcog
  · rintro (hn1 | hpp | ⟨p, q, hp, hq, hpq, rfl⟩)
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact zeroDivisorGraph_isCograph_of_noZeroDivisors (ZMod 0)
      · exact isCograph_of_subsingleton
    · obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      exact zeroDivisorGraph_zmod_prime_pow_isCograph hp k
    · exact zeroDivisorGraph_zmod_mul_primes_isCograph hp hq hpq

/-- **Complete prime-factorization classification of pseudo-cograph zero-divisor graphs of `ℤ/nℤ`**:
for every `n : ℕ`, `SimpleGraph.zeroDivisorGraph (ZMod n)` is a pseudo-cograph iff it is a cograph
or `n ∈ {4p, 2p², 2p³}` for an odd prime `p`. -/
theorem zeroDivisorGraph_zmod_isPseudoCograph_iff {n : ℕ} :
    (zeroDivisorGraph (ZMod n)).IsPseudoCograph ↔
      (zeroDivisorGraph (ZMod n)).IsCograph ∨
        ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (n = 4 * p ∨ n = 2 * p ^ 2 ∨ n = 2 * p ^ 3) := by
  refine ⟨fun hps ↦ (zmod_pseudoCograph_classification_aux hps).imp_left
    zeroDivisorGraph_zmod_isCograph_iff.mpr, ?_⟩
  rintro (hcog | ⟨p, hp, hp2, rfl | rfl | rfl⟩)
  · exact hcog.isPseudoCograph
  · exact (by ring : 4 * p = 2 ^ 2 * p) ▸ (zeroDivisorGraph_zmod_sq_mul_prime_isPseudoCograph_iff
      Nat.prime_two hp hp2.symm).mpr (Or.inl rfl)
  · exact mul_comm 2 (p ^ 2) ▸ (zeroDivisorGraph_zmod_sq_mul_prime_isPseudoCograph_iff
      hp Nat.prime_two hp2).mpr (Or.inr rfl)
  · exact zeroDivisorGraph_zmod_two_mul_cube_isPseudoCograph hp hp2


/-- Concrete witness (`12 = 4 * 3`): `zeroDivisorGraph (ZMod 12)` is a pseudo-cograph. -/
theorem zeroDivisorGraph_zmod_twelve_isPseudoCograph :
    (zeroDivisorGraph (ZMod 12)).IsPseudoCograph :=
  zeroDivisorGraph_zmod_isPseudoCograph_iff.mpr
    (Or.inr ⟨3, Nat.prime_three, by decide, Or.inl rfl⟩)

/-- Concrete witness (`12 = 2² * 3`): `SimpleGraph.zeroDivisorGraph (ZMod 12)` is not a cograph. -/
theorem not_zeroDivisorGraph_zmod_twelve_isCograph : ¬ (zeroDivisorGraph (ZMod 12)).IsCograph :=
  not_zeroDivisorGraph_zmod_sq_mul_prime_isCograph (p := 2) (q := 3) Nat.prime_two Nat.prime_three
    (by decide)

/-- Concrete witness (`12 = 2² * 3`): `SimpleGraph.zeroDivisorGraph (ZMod 12)` is monopolar. -/
theorem zeroDivisorGraph_zmod_twelve_isMonopolar : (zeroDivisorGraph (ZMod 12)).IsMonopolar :=
  zeroDivisorGraph_zmod_sq_mul_prime_isMonopolar (p := 2) (q := 3) Nat.prime_two Nat.prime_three
    (by decide)

/-- Concrete witness (`54 = 2 * 3³`): `zeroDivisorGraph (ZMod 54)` is a pseudo-cograph. -/
theorem zeroDivisorGraph_zmod_fiftyFour_isPseudoCograph :
    (zeroDivisorGraph (ZMod 54)).IsPseudoCograph :=
  zeroDivisorGraph_zmod_two_mul_cube_isPseudoCograph (p := 3) Nat.prime_three (by decide)

/-- Concrete witness (`54 = 2 * 3³`): `SimpleGraph.zeroDivisorGraph (ZMod 54)` is not a cograph. -/
theorem not_zeroDivisorGraph_zmod_fiftyFour_isCograph : ¬ (zeroDivisorGraph (ZMod 54)).IsCograph :=
  not_zeroDivisorGraph_zmod_two_mul_cube_isCograph (p := 3) Nat.prime_three (by decide)

/-- Concrete witness (`54 = 2 * 3³`): `SimpleGraph.zeroDivisorGraph (ZMod 54)` is polar. -/
theorem zeroDivisorGraph_zmod_fiftyFour_isPolar : (zeroDivisorGraph (ZMod 54)).IsPolar :=
  zeroDivisorGraph_zmod_two_mul_cube_isPolar (p := 3) Nat.prime_three (by decide)

/-- Concrete witness (`30 = 2 * 3 * 5`): `SimpleGraph.zeroDivisorGraph (ZMod 30)` is polar. -/
theorem zeroDivisorGraph_zmod_thirty_isPolar : (zeroDivisorGraph (ZMod 30)).IsPolar :=
  zeroDivisorGraph_zmod_mul_three_primes_isPolar (p := 2) (q := 3) (r := 5)
    Nat.prime_two Nat.prime_three Nat.prime_five (by decide) (by decide) (by decide)

/-- Concrete witness (`30 = 2 * 3 * 5`): `zeroDivisorGraph (ZMod 30)` is not a pseudo-cograph. -/
theorem not_zeroDivisorGraph_zmod_thirty_isPseudoCograph :
    ¬ (zeroDivisorGraph (ZMod 30)).IsPseudoCograph :=
  not_zeroDivisorGraph_zmod_mul_three_primes_isPseudoCograph (p := 2) (q := 3) (r := 5)
    Nat.prime_two Nat.prime_three Nat.prime_five (by decide) (by decide) (by decide)

end SimpleGraph
