module

public import PaperLib.NumberTheory.Analytic.SquarefreeExpSum.Basic
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Modular Square-Root Counting and Small-Divisor Squarefree Exponential Bounds

This module develops the small-divisor bound `CircleMethod.norm_S1_le` (the range
$1 \le d \le \lfloor \sqrt{X / (4Q)} \rfloor_+$) for the Brüdern–Perelli squarefree exponential
sum estimate, together with the helper `CircleMethod.log_add_one_le_rpow`:

- **Half-ceiling radical (`ceilHalfRad`)**: characterizes square-divisibility $g \mid d^2$ by
  `ceilHalfRad g ∣ d` and gives $g \le (\mathrm{ceilHalfRad}(g))^2$.
- **Modular square-root counting**: bounds the number of solutions to $x^2 = c$ in
  $(\mathbb{Z}/q'\mathbb{Z})^\times$ by $2 \tau(q')$ via odd prime powers, powers of $2$, and
  the Chinese Remainder Theorem `ZMod.chineseRemainder`.
- **Small-divisor estimate (`CircleMethod.norm_S1_le`)**: splits into $q \mid d^2$ (bounded by
  $3X/Q$) and $q \nmid d^2$ (grouped by $g = \gcd(j, q)$ to achieve
  $O_\varepsilon(X^{1+\varepsilon}/Q)$).

## Main declarations

- `CircleMethod.log_add_one_le_rpow`: elementary bound $1 + \log X \le (1 + \delta^{-1}) X^\delta$.
- `CircleMethod.norm_S1_le`: small-divisor bound on $\sum_{1 \le d \le \sqrt{X/(4Q)}} \mu(d)
  \sum_{1 \le m \le X/d^2} e(d^2 m \theta)$.
-/

public section

namespace CircleMethod

/-! ### Square-divisibility radical and modular square-root counting -/

private def ceilHalfRad (g : ℕ) : ℕ :=
  ∏ p ∈ g.primeFactors, p ^ ((g.factorization p + 1) / 2)

private lemma ceilHalfRad_pos (g : ℕ) : 1 ≤ ceilHalfRad g :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma factorization_ceilHalfRad (g p : ℕ) :
    (ceilHalfRad g).factorization p = (g.factorization p + 1) / 2 := by
  rw [ceilHalfRad, Nat.factorization_prod_apply (fun q hq ↦
    pow_ne_zero ((g.factorization q + 1) / 2) (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have hterm : ∀ q ∈ g.primeFactors,
      (q ^ ((g.factorization q + 1) / 2)).factorization p =
        if q = p then (g.factorization q + 1) / 2 else 0 := by
    intro q hq
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hp : p ∈ g.primeFactors
  · simp [hp]
  · have h0 : g.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    simp [hp, h0]

private lemma dvd_sq_iff_ceilHalfRad_dvd {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) :
    g ∣ d ^ 2 ↔ ceilHalfRad g ∣ d := by
  have hg0 : g ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  have hrad0 : ceilHalfRad g ≠ 0 := Nat.ne_of_gt (ceilHalfRad_pos g)
  rw [← Nat.factorization_le_iff_dvd hg0 (pow_ne_zero 2 hd0),
    ← Nat.factorization_le_iff_dvd hrad0 hd0, Finsupp.le_def, Finsupp.le_def]
  refine forall_congr' fun p ↦ ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_ceilHalfRad g p]
  omega

private lemma le_ceilHalfRad_sq {g : ℕ} (hg : 1 ≤ g) : g ≤ (ceilHalfRad g) ^ 2 :=
  Nat.le_of_dvd (pow_pos (ceilHalfRad_pos g) 2)
    ((dvd_sq_iff_ceilHalfRad_dvd hg (ceilHalfRad_pos g)).mpr dvd_rfl)

private lemma card_sq_eq_odd_prime_pow {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (c : ZMod (p ^ e)) (hc : IsUnit c) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter (fun x ↦ x ^ 2 = c)).card ≤ 2 := by
  set S := (Finset.univ : Finset (ZMod (p ^ e))).filter (fun x ↦ x ^ 2 = c)
  rcases S.eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
  · rw [h_empty]; simp
  · rw [Finset.mem_filter] at hx₀
    have hx₀_unit : IsUnit x₀ := by
      have hsq : IsUnit (x₀ ^ 2) := hx₀.2 ▸ hc
      exact isUnit_of_mul_isUnit_left (sq x₀ ▸ hsq)
    have hcop_x₀ : x₀.val.Coprime (p ^ e) := by
      have h1 : IsUnit (x₀.val : ZMod (p ^ e)) := by simpa [ZMod.natCast_zmod_val] using hx₀_unit
      exact (ZMod.isUnit_iff_coprime _ _).mp h1
    have hp_ndvd_x₀ : ¬ p ∣ x₀.val := fun h ↦ by
      have hdvd : p ∣ x₀.val.gcd (p ^ e) := Nat.dvd_gcd h (dvd_pow_self p (by omega))
      rw [hcop_x₀.gcd_eq_one] at hdvd
      exact hp.ne_one (Nat.dvd_one.mp hdvd)
    have hsub : S ⊆ {x₀, -x₀} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hdiff : (x - x₀) * (x + x₀) = 0 := by linear_combination hx.2 - hx₀.2
      have hdvdZ : ((p ^ e : ℕ) : ℤ) ∣ ((x.val : ℤ) - x₀.val) * ((x.val : ℤ) + x₀.val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hdiff
      have hnot_both : ¬ ((p : ℤ) ∣ (x.val : ℤ) - x₀.val ∧ (p : ℤ) ∣ (x.val : ℤ) + x₀.val) := by
        rintro ⟨h1, h2⟩
        have h2x₀ : (p : ℤ) ∣ 2 * (x₀.val : ℤ) := by
          convert Int.dvd_sub h2 h1 using 1
          ring
        have h2x₀_nat : p ∣ 2 * x₀.val := by exact_mod_cast h2x₀
        have hp_cop2 : p.Coprime 2 := (hp.coprime_iff_not_dvd).mpr fun hd ↦ by
          rcases (Nat.dvd_prime Nat.prime_two).mp hd with rfl | rfl
          · exact hp.ne_one rfl
          · exact hp2 rfl
        exact hp_ndvd_x₀ (hp_cop2.dvd_of_dvd_mul_left h2x₀_nat)
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : (p : ℤ) ∣ (x.val : ℤ) - x₀.val
      · have h2 : ¬ (p : ℤ) ∣ (x.val : ℤ) + x₀.val := fun h ↦ hnot_both ⟨h1, h⟩
        have hcop_p : IsCoprime (p : ℤ) ((x.val : ℤ) + x₀.val) :=
          Int.isCoprime_iff_nat_coprime.mpr ((hp.coprime_iff_not_dvd).mpr fun hd ↦
            h2 (Int.natCast_dvd.mpr hd))
        have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣ (x.val : ℤ) - x₀.val := by
          push_cast at hdvdZ ⊢
          exact (hcop_p.pow_left).dvd_of_dvd_mul_right hdvdZ
        left
        have hcast : (((x.val : ℤ) - x₀.val : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_pe
        push_cast at hcast
        simp only [ZMod.natCast_zmod_val] at hcast
        exact sub_eq_zero.mp hcast
      · have hcop_p : IsCoprime (p : ℤ) ((x.val : ℤ) - x₀.val) :=
          Int.isCoprime_iff_nat_coprime.mpr ((hp.coprime_iff_not_dvd).mpr fun hd ↦
            h1 (Int.natCast_dvd.mpr hd))
        have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣ (x.val : ℤ) + x₀.val := by
          push_cast at hdvdZ ⊢
          exact (hcop_p.pow_left).dvd_of_dvd_mul_left hdvdZ
        right
        have hcast : (((x.val : ℤ) + x₀.val : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_pe
        push_cast at hcast
        simp only [ZMod.natCast_zmod_val] at hcast
        exact eq_neg_of_add_eq_zero_left hcast
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma zmod_two_pow_eq_or_add {e : ℕ} (he : 1 ≤ e) {y : ℤ}
    (hy : (2 : ℤ) ^ (e - 1) ∣ y) :
    (y : ZMod (2 ^ e)) = 0 ∨ (y : ZMod (2 ^ e)) = (2 : ZMod (2 ^ e)) ^ (e - 1) := by
  rcases hy with ⟨t, rfl⟩
  have hmod := Int.emod_two_eq_zero_or_one t
  have hpow : (2 : ℤ) ^ (e - 1) * 2 = (2 : ℤ) ^ e := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rcases hmod with ht | ht
  · left
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases Int.dvd_of_emod_eq_zero ht with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    push_cast
    linear_combination q * hpow
  · right
    have ht1 : t = 2 * (t / 2) + 1 := by omega
    rw [← sub_eq_zero]
    have hcast : (((2 : ℤ) ^ (e - 1) * t - (2 : ℤ) ^ (e - 1) : ℤ) : ZMod (2 ^ e)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨t / 2, ?_⟩
      push_cast
      calc (2 : ℤ) ^ (e - 1) * t - (2 : ℤ) ^ (e - 1)
          = (2 : ℤ) ^ (e - 1) * (2 * (t / 2) + 1) - (2 : ℤ) ^ (e - 1) := by rw [← ht1]
        _ = ((2 : ℤ) ^ (e - 1) * 2) * (t / 2) := by ring
        _ = ((2 ^ e : ℕ) : ℤ) * (t / 2) := by push_cast; rw [hpow]
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow] using hcast

private lemma two_pow_sub_one_dvd_of_mul_dvd {e : ℕ} (he : 1 ≤ e) {A B : ℤ}
    (hdvd : (2 : ℤ) ^ e ∣ A * B) (h2 : (2 : ℤ) ∣ A) (h4 : ¬ (4 : ℤ) ∣ A) :
    (2 : ℤ) ^ (e - 1) ∣ B := by
  rcases h2 with ⟨m, rfl⟩
  have hm_odd : ¬ (2 : ℤ) ∣ m := fun ⟨k, hk⟩ ↦ h4 ⟨k, by linarith⟩
  have hcop : IsCoprime (2 : ℤ) m :=
    Int.isCoprime_iff_nat_coprime.mpr ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hd ↦
      hm_odd (Int.natCast_dvd.mpr hd))
  have hpow : (2 : ℤ) ^ e = 2 * (2 : ℤ) ^ (e - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he]
  rw [hpow] at hdvd
  have h1 : (2 : ℤ) ^ (e - 1) ∣ m * B := Int.dvd_of_mul_dvd_mul_left (by norm_num : (2 : ℤ) ≠ 0)
    (by simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd)
  exact (hcop.pow_left).dvd_of_dvd_mul_left h1

private lemma card_sq_eq_two_pow {e : ℕ} [NeZero (2 ^ e)] (he : 1 ≤ e) (c : ZMod (2 ^ e))
    (hc : IsUnit c) :
    ((Finset.univ : Finset (ZMod (2 ^ e))).filter (fun x ↦ x ^ 2 = c)).card ≤ 4 := by
  rcases eq_or_lt_of_le he with rfl | he2
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · set S := (Finset.univ : Finset (ZMod (2 ^ e))).filter (fun x ↦ x ^ 2 = c)
    rcases S.eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
    · rw [h_empty]; simp
    · rw [Finset.mem_filter] at hx₀
      let h : ZMod (2 ^ e) := (2 : ZMod (2 ^ e)) ^ (e - 1)
      have hodd_of_sq : ∀ x : ZMod (2 ^ e), x ^ 2 = c → ¬ (2 : ℤ) ∣ (x.val : ℤ) := by
        intro x hsq hd
        have hunit : IsUnit (x.val : ZMod (2 ^ e)) := by
          have hx_sq : IsUnit (x ^ 2) := hsq ▸ hc
          simpa [ZMod.natCast_zmod_val] using isUnit_of_mul_isUnit_left (sq x ▸ hx_sq)
        have hcop := (ZMod.isUnit_iff_coprime _ _).mp hunit
        have hd_gcd : 2 ∣ x.val.gcd (2 ^ e) :=
          Nat.dvd_gcd (by exact_mod_cast hd) (dvd_pow_self 2 (by omega))
        rw [hcop.gcd_eq_one] at hd_gcd
        omega
      have hx₀_odd : ¬ (2 : ℤ) ∣ (x₀.val : ℤ) := hodd_of_sq x₀ hx₀.2
      have hsub : S ⊆ {x₀, x₀ + h, -x₀, -x₀ + h} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hx_odd : ¬ (2 : ℤ) ∣ (x.val : ℤ) := hodd_of_sq x hx.2
        have hdiff : (x - x₀) * (x + x₀) = 0 := by linear_combination hx.2 - hx₀.2
        have hdvdZ : (2 : ℤ) ^ e ∣ ((x.val : ℤ) - x₀.val) * ((x.val : ℤ) + x₀.val) := by
          rw [show (2 : ℤ) ^ e = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl,
            ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simpa [ZMod.natCast_zmod_val] using hdiff
        have hnot4 : ¬ ((4 : ℤ) ∣ (x.val : ℤ) - x₀.val ∧ (4 : ℤ) ∣ (x.val : ℤ) + x₀.val) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact hx₀_odd ⟨b - a, by linarith⟩
        have hpow_dvd : (2 : ℤ) ^ (e - 1) ∣ (x.val : ℤ) - x₀.val ∨
            (2 : ℤ) ^ (e - 1) ∣ (x.val : ℤ) + x₀.val := by
          by_cases h4_sub : (4 : ℤ) ∣ (x.val : ℤ) - x₀.val
          · exact Or.inl (two_pow_sub_one_dvd_of_mul_dvd he
              (mul_comm ((x.val : ℤ) - x₀.val) _ ▸ hdvdZ)
              (by omega) (fun h1 ↦ hnot4 ⟨h4_sub, h1⟩))
          · exact Or.inr (two_pow_sub_one_dvd_of_mul_dvd he hdvdZ (by omega) h4_sub)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hpow_dvd with hd | hd
        · rcases zmod_two_pow_eq_or_add he hd with h0 | hh
          · push_cast at h0; simp only [ZMod.natCast_zmod_val] at h0
            left; exact sub_eq_zero.mp h0
          · push_cast at hh; simp only [ZMod.natCast_zmod_val] at hh
            right; left; exact eq_add_of_sub_eq (by linear_combination hh)
        · rcases zmod_two_pow_eq_or_add he hd with h0 | hh
          · push_cast at h0; simp only [ZMod.natCast_zmod_val] at h0
            right; right; left; exact eq_neg_of_add_eq_zero_left h0
          · push_cast at hh; simp only [ZMod.natCast_zmod_val] at hh
            right; right; right; exact eq_add_of_sub_eq (by linear_combination hh)
      calc S.card ≤ ({x₀, x₀ + h, -x₀, -x₀ + h} : Finset (ZMod (2 ^ e))).card :=
            Finset.card_le_card hsub
        _ ≤ 4 := by
            have := Finset.card_insert_le x₀ {x₀ + h, -x₀, -x₀ + h}
            have := Finset.card_insert_le (x₀ + h) {-x₀, -x₀ + h}
            have := Finset.card_insert_le (-x₀) {-x₀ + h}
            simp only [Finset.card_singleton] at *
            omega

private lemma card_sq_eq_aux :
    ∀ (n : ℕ), 1 ≤ n → ∀ [NeZero n] (c : ZMod n), IsUnit c →
      ((Finset.univ : Finset (ZMod n)).filter (fun x ↦ x ^ 2 = c)).card ≤
        (if 2 ∣ n then 2 else 1) * 2 ^ n.primeFactors.card := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; omega
  | one =>
    intro _ _ c _
    exact (Finset.card_filter_le _ _).trans (by simp)
  | prime_pow p e hp he =>
    intro _ _ c hc
    have hp_fac : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow he.ne' hp
    rw [hp_fac, Finset.card_singleton, pow_one]
    by_cases hp2 : p = 2
    · subst hp2
      have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
      simp only [h2dvd, ↓reduceIte]
      exact (card_sq_eq_two_pow he c hc).trans (by norm_num)
    · have h2ndvd : ¬ 2 ∣ p ^ e := fun hd ↦ hp2 ((Nat.dvd_prime hp).mp
        (Nat.prime_two.dvd_of_dvd_pow hd) |>.resolve_left Nat.prime_two.ne_one).symm
      simp only [h2ndvd, ↓reduceIte, one_mul]
      exact card_sq_eq_odd_prime_pow hp hp2 he c hc
  | coprime a b ha hb hab iha ihb =>
    intro _ _ c hc
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    let e := ZMod.chineseRemainder hab
    have hc1 : IsUnit (e c).1 :=
      hc.map ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom)
    have hc2 : IsUnit (e c).2 :=
      hc.map ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom)
    let Sa := (Finset.univ : Finset (ZMod a)).filter (fun y ↦ y ^ 2 = (e c).1)
    let Sb := (Finset.univ : Finset (ZMod b)).filter (fun z ↦ z ^ 2 = (e c).2)
    have hbij : ((Finset.univ : Finset (ZMod (a * b))).filter (fun x ↦ x ^ 2 = c)).card =
        (Sa ×ˢ Sb).card := by
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        have hesq : e (x ^ 2) = e c := congrArg e hx.2
        rw [map_pow] at hesq
        exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hesq⟩,
          ⟨Finset.mem_univ _, congrArg Prod.snd hesq⟩⟩
      · intro x₁ _ x₂ _ h
        exact e.injective h
      · rintro ⟨y, z⟩ hyz
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hyz
        refine ⟨e.symm (y, z), ?_, e.apply_symm_apply _⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, e.injective ?_⟩
        rw [map_pow, e.apply_symm_apply]
        ext <;> simp [hyz.1.2, hyz.2.2]
    rw [hbij, Finset.card_product]
    have hpf : (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
      rw [hab.primeFactors_mul, Finset.card_union_of_disjoint
        (Nat.Coprime.disjoint_primeFactors hab)]
    have h2mul : (if 2 ∣ a * b then 2 else 1) =
        (if 2 ∣ a then 2 else 1) * (if 2 ∣ b then 2 else 1) := by
      have hnot_both : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨h1, h2⟩ ↦ by
        have hd := Nat.dvd_gcd h1 h2
        rw [hab.gcd_eq_one] at hd
        omega
      by_cases h1 : 2 ∣ a <;> by_cases h2 : 2 ∣ b <;>
        simp [h1, h2, Nat.prime_two.dvd_mul] at hnot_both ⊢
    rw [hpf, pow_add, h2mul]
    calc Sa.card * Sb.card
        ≤ ((if 2 ∣ a then 2 else 1) * 2 ^ a.primeFactors.card) *
            ((if 2 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card) :=
          Nat.mul_le_mul (iha ha.le _ hc1) (ihb hb.le _ hc2)
      _ = (if 2 ∣ a then 2 else 1) * (if 2 ∣ b then 2 else 1) *
            (2 ^ a.primeFactors.card * 2 ^ b.primeFactors.card) := by ring

private lemma card_sq_eq_le {q' : ℕ} [NeZero q'] (hq' : 1 ≤ q') (c : ZMod q') (hc : IsUnit c) :
    ((Finset.univ : Finset (ZMod q')).filter (fun x ↦ x ^ 2 = c)).card ≤ 2 * q'.divisors.card := by
  have h1 := card_sq_eq_aux q' hq' c hc
  have h2 : (if 2 ∣ q' then 2 else 1) ≤ 2 := by split_ifs <;> omega
  have h3 := Nat.two_pow_card_primeFactors_le_card_divisors (by omega : q' ≠ 0)
  exact h1.trans (Nat.mul_le_mul h2 h3)

private lemma card_filter_Icc_zmod_eq_le (M q' : ℕ) (x : ZMod q') :
    ((Finset.Icc 1 M).filter (fun u : ℕ ↦ (u : ZMod q') = x)).card ≤ M / q' + 1 := by
  have hmap : Set.MapsTo (fun u : ℕ ↦ u / q')
      ((Finset.Icc 1 M).filter (fun u : ℕ ↦ (u : ZMod q') = x)) (Finset.range (M / q' + 1)) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hu.1.2)
  have hinj : Set.InjOn (fun u : ℕ ↦ u / q')
      ((Finset.Icc 1 M).filter (fun u : ℕ ↦ (u : ZMod q') = x)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    have hmod₁ : u₁ % q' = x.val := by rw [← ZMod.val_natCast (n := q') u₁, hu₁.2]
    have hmod₂ : u₂ % q' = x.val := by rw [← ZMod.val_natCast (n := q') u₂, hu₂.2]
    rw [← Nat.div_add_mod u₁ q', ← Nat.div_add_mod u₂ q', heq, hmod₁, hmod₂]
  calc ((Finset.Icc 1 M).filter (fun u : ℕ ↦ (u : ZMod q') = x)).card
      ≤ (Finset.range (M / q' + 1)).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = M / q' + 1 := Finset.card_range _

private lemma card_filter_sq_mod_sign_le {q j M : ℕ} {a s : ℤ} {D : ℝ}
    (hq : 2 ≤ q) (hcop : IsCoprime a (q : ℤ)) (hj1 : 1 ≤ j) (hj2 : j ≤ q / 2)
    (hs : s = 1 ∨ s = -1) (hM : (M : ℝ) ≤ D) :
    (((Finset.Icc 1 M).filter (fun d : ℕ ↦
        (a * (d : ℤ) ^ 2 : ZMod q) = (s * (j : ℤ) : ZMod q))).card : ℝ) ≤
      2 * (q.divisors.card : ℝ) * (D * Real.sqrt (Nat.gcd j q) / q + 1) := by
  set g : ℕ := Nat.gcd j q
  set k : ℕ := j / g
  set q' : ℕ := q / g
  have hg_dvd_j : g ∣ j := Nat.gcd_dvd_left j q
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right j q
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q hj1
  have hgk : g * k = j := Nat.mul_div_cancel' hg_dvd_j
  have hgq' : g * q' = q := Nat.mul_div_cancel' hg_dvd_q
  have hq'_pos : 1 ≤ q' := by
    have hg_le_j : g ≤ j := Nat.le_of_dvd hj1 hg_dvd_j
    have h2j : 2 * j ≤ q := by omega
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
  have hcop_kq' : k.Coprime q' := Nat.coprime_div_gcd_div_gcd hg_pos
  set rg : ℕ := ceilHalfRad g
  have hrg_pos : 1 ≤ rg := ceilHalfRad_pos g
  have hg_le_rg2 : g ≤ rg ^ 2 := le_ceilHalfRad_sq hg_pos
  have hg_dvd_rg2 : g ∣ rg ^ 2 := (dvd_sq_iff_ceilHalfRad_dvd hg_pos hrg_pos).mpr dvd_rfl
  set tg : ℕ := rg ^ 2 / g
  have hgtg : g * tg = rg ^ 2 := Nat.mul_div_cancel' hg_dvd_rg2
  have hcop_ag : IsCoprime a (g : ℤ) := by
    rcases hcop with ⟨u, v, huv⟩
    exact ⟨u, v * q', by
      have hgqZ : (q : ℤ) = g * q' := by exact_mod_cast hgq'.symm
      linear_combination huv - v * hgqZ⟩
  let Sd := (Finset.Icc 1 M).filter (fun d : ℕ ↦
    (a * (d : ℤ) ^ 2 : ZMod q) = (s * (j : ℤ) : ZMod q))
  by_cases h_ne : Sd.Nonempty
  swap
  · change (Sd.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h_ne, Finset.card_empty, Nat.cast_zero]
    have hD_nn : 0 ≤ D := (Nat.cast_nonneg M).trans hM
    positivity
  · obtain ⟨d₀, hd₀⟩ := h_ne
    have : NeZero q' := ⟨by omega⟩
    have hd_mod_q' : ∀ d ∈ Sd,
        (a : ZMod q') * (tg : ZMod q') * ((d / rg : ℕ) : ZMod q') ^ 2 =
          (s : ZMod q') * (k : ZMod q') ∧ rg ∣ d := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      have hdiff_q : ((q : ℕ) : ℤ) ∣ a * (d : ℤ) ^ 2 - s * (j : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hsub0 : (a * (d : ℤ) ^ 2 : ZMod q) - (s * (j : ℤ) : ZMod q) = 0 := sub_eq_zero.mpr hd.2
        simpa [Int.cast_sub] using hsub0
      have hdiff_g : (g : ℤ) ∣ a * (d : ℤ) ^ 2 - s * (j : ℤ) :=
        dvd_trans (by exact_mod_cast hg_dvd_q) hdiff_q
      have hg_dvd_ad2 : (g : ℤ) ∣ a * (d : ℤ) ^ 2 := by
        have hj_g : (g : ℤ) ∣ s * (j : ℤ) := ⟨s * k, by
          have hgkZ : (j : ℤ) = g * k := by exact_mod_cast hgk.symm
          rw [hgkZ]; ring⟩
        simpa using Int.dvd_add hdiff_g hj_g
      have hg_dvd_d2 : g ∣ d ^ 2 := by
        have hdvdZ : (g : ℤ) ∣ ((d ^ 2 : ℕ) : ℤ) := by
          simpa [mul_comm] using hcop_ag.symm.dvd_of_dvd_mul_left hg_dvd_ad2
        exact Int.ofNat_dvd.mp hdvdZ
      have hrg_dvd_d : rg ∣ d := (dvd_sq_iff_ceilHalfRad_dvd hg_pos hd.1.1).mp hg_dvd_d2
      refine ⟨?_, hrg_dvd_d⟩
      have hdu : d = rg * (d / rg) := (Nat.mul_div_cancel' hrg_dvd_d).symm
      rw [← sub_eq_zero]
      have hcast_diff : (((a * (tg : ℤ) * ((d / rg : ℕ) : ℤ) ^ 2 - s * (k : ℤ) : ℤ)) :
          ZMod q') = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        rcases hdiff_q with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (g : ℤ) ≠ 0)
        have hgtgZ : (g : ℤ) * tg = (rg : ℤ) ^ 2 := by exact_mod_cast hgtg
        have hgkZ : (g : ℤ) * k = j := by exact_mod_cast hgk
        have hdZ : (d : ℤ) = rg * ((d / rg : ℕ) : ℤ) := by exact_mod_cast hdu
        have hgqZ : (g : ℤ) * q' = q := by exact_mod_cast hgq'
        calc (g : ℤ) * (a * (tg : ℤ) * ((d / rg : ℕ) : ℤ) ^ 2 - s * (k : ℤ))
            = a * ((g : ℤ) * tg) * ((d / rg : ℕ) : ℤ) ^ 2 - s * ((g : ℤ) * k) := by ring
          _ = a * ((rg : ℤ) * ((d / rg : ℕ) : ℤ)) ^ 2 - s * j := by rw [hgtgZ, hgkZ]; ring
          _ = a * (d : ℤ) ^ 2 - s * j := by rw [← hdZ]
          _ = (q : ℤ) * t := ht
          _ = (g : ℤ) * ((q' : ℤ) * t) := by rw [← hgqZ]; ring
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hcast_diff
    set rhs : ZMod q' := (s : ZMod q') * (k : ZMod q')
    have hk_unit : IsUnit rhs := by
      have hkU : IsUnit (k : ZMod q') := (ZMod.isUnit_iff_coprime k q').mpr hcop_kq'
      have hsU : IsUnit (s : ZMod q') := by rcases hs with rfl | rfl <;> simp
      exact hsU.mul hkU
    obtain ⟨h0_eq, _⟩ := hd_mod_q' d₀ hd₀
    have hatg_unit : IsUnit ((a : ZMod q') * (tg : ZMod q')) := by
      have hprod_unit :
          IsUnit (((a : ZMod q') * (tg : ZMod q')) * ((d₀ / rg : ℕ) : ZMod q') ^ 2) :=
        h0_eq ▸ hk_unit
      exact isUnit_of_mul_isUnit_left hprod_unit
    obtain ⟨u_coeff, hu_coeff⟩ := hatg_unit
    set c : ZMod q' := (u_coeff⁻¹ : (ZMod q')ˣ) * rhs
    have hc_unit : IsUnit c := u_coeff⁻¹.isUnit.mul hk_unit
    set Su := (Finset.Icc 1 (M / rg)).filter (fun u : ℕ ↦ (u : ZMod q') ^ 2 = c)
    have hcard_d_le : Sd.card ≤ Su.card := by
      refine Finset.card_le_card_of_injOn (fun d : ℕ ↦ d / rg) ?_ ?_
      · intro d hd
        obtain ⟨hd_mod, hrg_dvd⟩ := hd_mod_q' d hd
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        have hu1 : 1 ≤ d / rg := Nat.div_pos (Nat.le_of_dvd hd.1.1 hrg_dvd) hrg_pos
        have huM : d / rg ≤ M / rg := Nat.div_le_div_right hd.1.2
        refine ⟨⟨hu1, huM⟩, ?_⟩
        have hmul_eq : (u_coeff : ZMod q') * ((d / rg : ℕ) : ZMod q') ^ 2 = rhs := by
          rw [hu_coeff]
          exact hd_mod
        calc ((d / rg : ℕ) : ZMod q') ^ 2
            = (u_coeff⁻¹ : (ZMod q')ˣ) *
                ((u_coeff : ZMod q') * ((d / rg : ℕ) : ZMod q') ^ 2) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = c := by rw [hmul_eq]
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        rw [Finset.mem_coe] at hd₁ hd₂
        have h1 := (hd_mod_q' d₁ hd₁).2
        have h2 := (hd_mod_q' d₂ hd₂).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    set Sx := (Finset.univ : Finset (ZMod q')).filter (fun x ↦ x ^ 2 = c)
    have hcov : Su ⊆
        Sx.biUnion (fun x ↦ (Finset.Icc 1 (M / rg)).filter (fun u : ℕ ↦ (u : ZMod q') = x)) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_biUnion]
      exact ⟨(u : ZMod q'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩,
        Finset.mem_filter.mpr ⟨hu.1, rfl⟩⟩
    have hSu_le : Su.card ≤ Sx.card * ((M / rg) / q' + 1) := by
      calc Su.card
          ≤ (Sx.biUnion (fun x ↦
              (Finset.Icc 1 (M / rg)).filter (fun u : ℕ ↦ (u : ZMod q') = x))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ x ∈ Sx, ((Finset.Icc 1 (M / rg)).filter (fun u : ℕ ↦ (u : ZMod q') = x)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Sx, ((M / rg) / q' + 1) :=
            Finset.sum_le_sum fun x _ ↦ card_filter_Icc_zmod_eq_le (M / rg) q' x
        _ = Sx.card * ((M / rg) / q' + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hSx_le : Sx.card ≤ 2 * q.divisors.card := by
      refine (card_sq_eq_le hq'_pos c hc_unit).trans ?_
      exact Nat.mul_le_mul_left 2 (Finset.card_le_card
        (Nat.divisors_subset_of_dvd (by omega) ⟨g, by rw [← hgq', mul_comm]⟩))
    have hdiv_le : (((M / rg) / q' : ℕ) : ℝ) ≤ D * Real.sqrt g / q := by
      have hrg_posR : (0 : ℝ) < rg := Nat.cast_pos.mpr hrg_pos
      have hq'_posR : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'_pos
      have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      have h1 : (((M / rg) / q' : ℕ) : ℝ) = ((M / (rg * q') : ℕ) : ℝ) := by
        rw [Nat.div_div_eq_div_mul]
      have h2 : ((M / (rg * q') : ℕ) : ℝ) ≤ (M : ℝ) / ((rg : ℝ) * q') := by
        rw [le_div_iff₀ (mul_pos hrg_posR hq'_posR)]
        exact_mod_cast Nat.div_mul_le_self M (rg * q')
      have h3 : (M : ℝ) / ((rg : ℝ) * q') ≤ D / (Real.sqrt g * q') := by
        have hsqrt_le : Real.sqrt g ≤ rg := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg rg)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hg_le_rg2)
        have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        have hD_nn : 0 ≤ D := hM_nn.trans hM
        exact div_le_div₀ hD_nn hM (mul_pos (Real.sqrt_pos.mpr hg_posR) hq'_posR)
          (mul_le_mul_of_nonneg_right hsqrt_le hq'_posR.le)
      have h4 : D / (Real.sqrt g * q') = D * Real.sqrt g / q := by
        have hqR : (q : ℝ) = (g : ℝ) * q' := by exact_mod_cast hgq'.symm
        have hsqg : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg_posR.le
        rw [hqR]
        field_simp [(Real.sqrt_pos.mpr hg_posR).ne', hq'_posR.ne', hg_posR.ne']
        nlinarith [hsqg]
      exact h1 ▸ h2.trans (h3.trans_eq h4)
    have hcast_le : (Sd.card : ℝ) ≤ (Sx.card : ℝ) * ((((M / rg) / q' : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard_d_le.trans hSu_le
    calc (((Finset.Icc 1 M).filter (fun d : ℕ ↦
            (a * (d : ℤ) ^ 2 : ZMod q) = (s * (j : ℤ) : ZMod q))).card : ℝ)
        = (Sd.card : ℝ) := rfl
      _ ≤ (2 * (q.divisors.card : ℝ)) * (D * Real.sqrt g / q + 1) := by
          refine hcast_le.trans
            (mul_le_mul (by exact_mod_cast hSx_le) ?_ (by positivity) (by positivity))
          linarith
      _ = 2 * (q.divisors.card : ℝ) * (D * Real.sqrt g / q + 1) := by ring

/-! ### Logarithmic bound and small-divisor estimate `S₁` -/

/-- Elementary sub-polynomial bound on $1 + \log X$: for all $X \ge 1$ and $\delta > 0$,
$1 + \log X \le (1 + \delta^{-1}) X^\delta$. -/
theorem log_add_one_le_rpow {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) :
    1 + Real.log X ≤ (1 + 1 / δ) * X ^ δ := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos δ)
  rw [Real.log_rpow hX_pos] at hlog
  have h1 : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
  have h2 : Real.log X ≤ (1 / δ) * X ^ δ := by
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]
    linarith
  linarith

private lemma distInt_intCast_div_eq {q : ℕ} (hq : 2 ≤ q) (z : ℤ) :
    let r : ℕ := (z % (q : ℤ)).toNat
    let j : ℕ := min r (q - r)
    Real.distInt ((z : ℝ) / q) = (j : ℝ) / q ∧
      ((z : ZMod q) = (j : ZMod q) ∨ (z : ZMod q) = -(j : ZMod q)) ∧
      j ≤ q / 2 ∧ (¬ (q : ℤ) ∣ z → 1 ≤ j) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  set r : ℕ := (z % (q : ℤ)).toNat
  set j : ℕ := min r (q - r)
  have hr_mod : (r : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hqZ.ne')
  have hr_lt : r < q := by
    have := Int.emod_lt_of_pos z hqZ
    omega
  have hdiv_add : z = (q : ℤ) * (z / (q : ℤ)) + r := by
    rw [hr_mod]
    exact (Int.mul_ediv_add_emod z (q : ℤ)).symm
  have hdist : Real.distInt ((z : ℝ) / q) = (j : ℝ) / q := by
    have hsplit : (z : ℝ) / q = (r : ℝ) / q + ((z / (q : ℤ) : ℤ) : ℝ) := by
      have hzR : (z : ℝ) = (q : ℝ) * (z / (q : ℤ) : ℤ) + r := by exact_mod_cast hdiv_add
      rw [hzR]
      field_simp [hqR.ne']
      ring
    rw [hsplit, Real.distInt_add_intCast, Real.distInt_def, abs_sub_round_eq_min]
    have hx_nn : 0 ≤ (r : ℝ) / q := by positivity
    have hx_lt1 : (r : ℝ) / q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hr_lt)
    rw [Int.fract_eq_self.mpr ⟨hx_nn, hx_lt1⟩]
    have hsub_eq : 1 - (r : ℝ) / q = ((q - r : ℕ) : ℝ) / q := by
      have hqr : ((q - r : ℕ) : ℝ) + r = q := by exact_mod_cast Nat.sub_add_cancel hr_lt.le
      field_simp [hqR.ne']
      linarith
    rw [hsub_eq]
    rcases le_total r (q - r) with hle | hle
    · have hj_eq : j = r := min_eq_left hle
      rw [hj_eq, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqR.le)]
    · have hj_eq : j = q - r := min_eq_right hle
      rw [hj_eq, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqR.le)]
  have hzmod : (z : ZMod q) = (j : ZMod q) ∨ (z : ZMod q) = -(j : ZMod q) := by
    have hzr : (z : ZMod q) = (r : ZMod q) := by
      rw [← sub_eq_zero]
      have hdiff : ((z - r : ℤ) : ZMod q) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨z / (q : ℤ), by linarith⟩
      simpa using hdiff
    rcases le_total r (q - r) with hle | hle
    · left; rw [hzr]; simp [j, min_eq_left hle]
    · right; rw [hzr]
      have hj_eq : j = q - r := min_eq_right hle
      have hjr : ((j + r : ℕ) : ZMod q) = 0 := by
        rw [hj_eq, Nat.sub_add_cancel hr_lt.le, ZMod.natCast_self]
      push_cast at hjr
      exact eq_neg_of_add_eq_zero_right hjr
  refine ⟨hdist, hzmod, by omega, fun hndvd ↦ ?_⟩
  have hmod_ne : z % (q : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
  have hr_pos : 1 ≤ r := by omega
  omega

private lemma norm_S1_dvd_le {X Q θ : ℝ} {q : ℕ}
    (hX_pos : 0 < X) (hQ_pos : 0 < Q) (hq2 : 2 ≤ q) (hQq : Q < (q : ℝ)) :
    ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (X / (4 * Q))⌋₊).filter (fun d ↦ q ∣ d ^ 2),
        Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) ≤
      3 * X / Q := by
  set D : ℝ := Real.sqrt (X / (4 * Q))
  set rq := ceilHalfRad q
  have hrq_pos : 1 ≤ rq := ceilHalfRad_pos q
  have hrq_ne : rq ≠ 0 := by omega
  have hq_le_rq2 : q ≤ rq ^ 2 := le_ceilHalfRad_sq (by omega)
  have hsub : (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ q ∣ d ^ 2) ⊆
      (Finset.Icc 1 (⌊D⌋₊ / rq)).image (rq * ·) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    have hdvd_d : rq ∣ d := (dvd_sq_iff_ceilHalfRad_dvd (by omega) hd.1.1).mp hd.2
    rw [Finset.mem_image]
    refine ⟨d / rq, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd.1.1 hdvd_d) hrq_pos,
      Nat.div_le_div_right hd.1.2⟩, Nat.mul_div_cancel' hdvd_d⟩
  calc ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ q ∣ d ^ 2),
          Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ)
      ≤ ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ q ∣ d ^ 2), X / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum fun d _ ↦ Real.expSumCap_le_left _ _
    _ ≤ ∑ d ∈ (Finset.Icc 1 (⌊D⌋₊ / rq)).image (rq * ·), X / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.Icc 1 (⌊D⌋₊ / rq), X / ((rq * k : ℕ) : ℝ) ^ 2 :=
        Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hrq_ne h)
    _ ≤ ∑ k ∈ Finset.Icc 1 (⌊D⌋₊ / rq), (X / q) * (1 / ((k : ℝ) * Real.sqrt k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hsq_k : Real.sqrt k ≤ k := by
          calc Real.sqrt k ≤ Real.sqrt ((k : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by
                  rw [sq]
                  exact le_mul_of_one_le_left hk_pos.le (by exact_mod_cast hk1))
            _ = k := Real.sqrt_sq hk_pos.le
        have hdenom : (q : ℝ) * ((k : ℝ) * Real.sqrt k) ≤ ((rq * k : ℕ) : ℝ) ^ 2 := by
          have hq_rq : (q : ℝ) ≤ (rq : ℝ) ^ 2 := by exact_mod_cast hq_le_rq2
          have hk_le : (k : ℝ) * Real.sqrt k ≤ (k : ℝ) ^ 2 :=
            (sq (k : ℝ)).symm ▸ mul_le_mul_of_nonneg_left hsq_k hk_pos.le
          calc (q : ℝ) * ((k : ℝ) * Real.sqrt k)
              ≤ (rq : ℝ) ^ 2 * (k : ℝ) ^ 2 :=
                mul_le_mul hq_rq hk_le (by positivity) (by positivity)
            _ = ((rq * k : ℕ) : ℝ) ^ 2 := by push_cast; ring
        rw [show (X / q) * (1 / ((k : ℝ) * Real.sqrt k)) =
          X / ((q : ℝ) * ((k : ℝ) * Real.sqrt k)) by ring]
        exact div_le_div_of_nonneg_left hX_pos.le (by positivity) hdenom
    _ = (X / q) * ∑ k ∈ Finset.Icc 1 (⌊D⌋₊ / rq), 1 / ((k : ℝ) * Real.sqrt k) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (X / q) * 3 :=
        mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le _) (by positivity)
    _ ≤ (X / Q) * 3 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hX_pos.le hQ_pos hQq.le) (by norm_num)
    _ = 3 * X / Q := by ring

private def modDistNum (q : ℕ) (a : ℤ) (d : ℕ) : ℕ :=
  let r := (((d : ℤ) ^ 2 * a) % (q : ℤ)).toNat
  min r (q - r)

private lemma norm_S1_nd_pointwise {X Q θ : ℝ} {q : ℕ} {a : ℤ}
    (hX_pos : 0 < X) (hQ_pos : 0 < Q) (hq2 : 2 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hθ : |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X))
    {d : ℕ} (hd : d ∈ (Finset.Icc 1 ⌊Real.sqrt (X / (4 * Q))⌋₊).filter (fun d ↦ ¬ q ∣ d ^ 2)) :
    Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) ≤
      (4 / 3 : ℝ) * ((q : ℝ) / modDistNum q a d) ∧
      modDistNum q a d ∈ Finset.Icc 1 (q / 2) ∧
      ((a * (d : ℤ) ^ 2 : ZMod q) = (modDistNum q a d : ZMod q) ∨
        (a * (d : ℤ) ^ 2 : ZMod q) = -(modDistNum q a d : ZMod q)) := by
  set D : ℝ := Real.sqrt (X / (4 * Q))
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = X / (4 * Q) := Real.sq_sqrt (by positivity)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  have hd_le_D : (d : ℝ) ≤ D := (Nat.cast_le.mpr hd.1.2).trans (Nat.floor_le hD_nn)
  have hnot_dvd : ¬ (q : ℤ) ∣ (d : ℤ) ^ 2 * a := fun hdvd ↦
    hd.2 (by exact_mod_cast hcop.symm.dvd_of_dvd_mul_right hdvd)
  obtain ⟨hdist_eq, hzmod, hj2, hj1⟩ := distInt_intCast_div_eq hq2 ((d : ℤ) ^ 2 * a)
  have hj_eq : modDistNum q a d =
      min (((d : ℤ) ^ 2 * a % (q : ℤ)).toNat) (q - ((d : ℤ) ^ 2 * a % (q : ℤ)).toNat) := rfl
  rw [← hj_eq] at hdist_eq hzmod hj2 hj1
  have hj1' : 1 ≤ modDistNum q a d := hj1 hnot_dvd
  have hj_posR : (0 : ℝ) < modDistNum q a d := Nat.cast_pos.mpr hj1'
  have hrat_lb : 1 / (q : ℝ) ≤ Real.distInt ((((d : ℤ) ^ 2 * a : ℤ) : ℝ) / q) := by
    rw [hdist_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj1') hq_pos.le
  have herr_ub : |((d : ℝ) ^ 2 * θ) - (((d : ℤ) ^ 2 * a : ℤ) : ℝ) / q| ≤
      1 / (4 * (q : ℝ)) := by
    have hdiff : (d : ℝ) ^ 2 * θ - (((d : ℤ) ^ 2 * a : ℤ) : ℝ) / q =
        (d : ℝ) ^ 2 * (θ - (a : ℝ) / q) := by push_cast; ring
    rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg (d : ℝ))]
    have hd2_le : (d : ℝ) ^ 2 ≤ X / (4 * Q) :=
      hD_sq ▸ pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_D 2
    calc (d : ℝ) ^ 2 * |θ - (a : ℝ) / q|
        ≤ (X / (4 * Q)) * (Q / ((q : ℝ) * X)) :=
          mul_le_mul hd2_le hθ (abs_nonneg _) (by positivity)
      _ = 1 / (4 * (q : ℝ)) := by field_simp [hX_pos.ne', hQ_pos.ne', hq_pos.ne']
  have htri : Real.distInt ((((d : ℤ) ^ 2 * a : ℤ) : ℝ) / q) ≤
      Real.distInt ((d : ℝ) ^ 2 * θ) + 1 / (4 * (q : ℝ)) := by
    have hsub := Real.distInt_sub_le ((((d : ℤ) ^ 2 * a : ℤ) : ℝ) / q) ((d : ℝ) ^ 2 * θ) 0
    simp only [sub_zero] at hsub
    rw [Real.distInt_sub_comm] at hsub
    have herr' : Real.distInt ((d : ℝ) ^ 2 * θ - (((d : ℤ) ^ 2 * a : ℤ) : ℝ) / q) ≤
        1 / (4 * (q : ℝ)) := by
      refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
      simpa [Int.cast_zero, sub_zero, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using herr_ub
    linarith
  have hdist_θ : (3 / 4 : ℝ) * ((modDistNum q a d : ℝ) / q) ≤ Real.distInt ((d : ℝ) ^ 2 * θ) := by
    rw [← hdist_eq]
    have h14 : 1 / (4 * (q : ℝ)) = (1 / 4 : ℝ) * (1 / (q : ℝ)) := by ring
    linarith
  have hdist_θ_pos : 0 < Real.distInt ((d : ℝ) ^ 2 * θ) := lt_of_lt_of_le (by positivity) hdist_θ
  have hcap_le : Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) ≤
      (4 / 3 : ℝ) * ((q : ℝ) / modDistNum q a d) := by
    refine (Real.expSumCap_le_inv_distInt hdist_θ_pos).trans ?_
    rw [← one_div]
    calc (1 : ℝ) / Real.distInt ((d : ℝ) ^ 2 * θ)
        ≤ 1 / ((3 / 4 : ℝ) * ((modDistNum q a d : ℝ) / q)) :=
          one_div_le_one_div_of_le (by positivity) hdist_θ
      _ = (4 / 3 : ℝ) * ((q : ℝ) / modDistNum q a d) := by
          field_simp [hj_posR.ne', hq_pos.ne']
  have hmul_z : (((d : ℤ) ^ 2 * a : ℤ) : ZMod q) = (a * (d : ℤ) ^ 2 : ZMod q) := by
    push_cast; ring
  rw [hmul_z] at hzmod
  exact ⟨hcap_le, Finset.mem_Icc.mpr ⟨hj1', hj2⟩, hzmod⟩

private lemma norm_S1_nd_sum_le {X Q θ : ℝ} {q : ℕ} {a : ℤ}
    (hX_pos : 0 < X) (hQ_pos : 0 < Q) (hq2 : 2 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hθ : |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X)) :
    ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (X / (4 * Q))⌋₊).filter (fun d ↦ ¬ q ∣ d ^ 2),
        Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) ≤
      (16 / 3 : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) *
        (Real.sqrt (X / (4 * Q)) + q) := by
  set D : ℝ := Real.sqrt (X / (4 * Q))
  set Sd_nd := (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ ¬ q ∣ d ^ 2)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hnd_pt : ∀ d ∈ Sd_nd,
      Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) ≤
        (4 / 3 : ℝ) * ((q : ℝ) / modDistNum q a d) ∧
        modDistNum q a d ∈ Finset.Icc 1 (q / 2) ∧
        ((a * (d : ℤ) ^ 2 : ZMod q) = (modDistNum q a d : ZMod q) ∨
          (a * (d : ℤ) ^ 2 : ZMod q) = -(modDistNum q a d : ZMod q)) :=
    fun d hd ↦ norm_S1_nd_pointwise hX_pos hQ_pos hq2 hcop hθ hd
  have hnd_fib : ∑ d ∈ Sd_nd, Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) ≤
      (4 / 3 : ℝ) * ∑ j ∈ Finset.Icc 1 (q / 2),
        ((Sd_nd.filter (fun d ↦ modDistNum q a d = j)).card : ℝ) * ((q : ℝ) / j) := by
    calc ∑ d ∈ Sd_nd, Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ)
        ≤ ∑ d ∈ Sd_nd, (4 / 3 : ℝ) * ((q : ℝ) / modDistNum q a d) :=
          Finset.sum_le_sum fun d hd ↦ (hnd_pt d hd).1
      _ = (4 / 3 : ℝ) * ∑ d ∈ Sd_nd, ((q : ℝ) / modDistNum q a d) := (Finset.mul_sum _ _ _).symm
      _ = (4 / 3 : ℝ) *
            ∑ j ∈ Finset.Icc 1 (q / 2),
              ∑ d ∈ Sd_nd with modDistNum q a d = j, ((q : ℝ) / modDistNum q a d) := by
          congr 1
          exact (Finset.sum_fiberwise_of_maps_to (fun d hd ↦ (hnd_pt d hd).2.1) _).symm
      _ = (4 / 3 : ℝ) * ∑ j ∈ Finset.Icc 1 (q / 2),
            ((Sd_nd.filter (fun d ↦ modDistNum q a d = j)).card : ℝ) * ((q : ℝ) / j) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]),
            Finset.sum_const, nsmul_eq_mul]
  have hj_cnt : ∀ j ∈ Finset.Icc 1 (q / 2),
      ((Sd_nd.filter (fun d ↦ modDistNum q a d = j)).card : ℝ) ≤
        4 * (q.divisors.card : ℝ) * (D * Real.sqrt (Nat.gcd j q) / q + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let Spos := (Finset.Icc 1 ⌊D⌋₊).filter (fun d : ℕ ↦
      (a * (d : ℤ) ^ 2 : ZMod q) = ((1 : ℤ) * (j : ℤ) : ZMod q))
    let Sneg := (Finset.Icc 1 ⌊D⌋₊).filter (fun d : ℕ ↦
      (a * (d : ℤ) ^ 2 : ZMod q) = ((-1 : ℤ) * (j : ℤ) : ZMod q))
    have hsub : Sd_nd.filter (fun d ↦ modDistNum q a d = j) ⊆ Spos ∪ Sneg := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hd_icc : d ∈ Finset.Icc 1 ⌊D⌋₊ := (Finset.mem_filter.mp hd.1).1
      rcases (hnd_pt d hd.1).2.2 with hz | hz <;> rw [hd.2] at hz
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hd_icc, by simpa using hz⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hd_icc, by simpa using hz⟩)
    have hcard_le : ((Sd_nd.filter (fun d ↦ modDistNum q a d = j)).card : ℝ) ≤
        (Spos.card : ℝ) + (Sneg.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Spos Sneg)
    dsimp only [Spos, Sneg] at hcard_le
    have hp := card_filter_sq_mod_sign_le hq2 hcop hj.1 hj.2 (Or.inl rfl) (Nat.floor_le hD_nn)
    have hn := card_filter_sq_mod_sign_le hq2 hcop hj.1 hj.2 (Or.inr rfl) (Nat.floor_le hD_nn)
    exact hcard_le.trans ((add_le_add hp hn).trans_eq (by ring))
  have h1 : ∑ j ∈ Finset.Icc 1 (q / 2),
        ((Sd_nd.filter (fun d ↦ modDistNum q a d = j)).card : ℝ) * ((q : ℝ) / j) ≤
      ∑ j ∈ Finset.Icc 1 (q / 2),
        4 * (q.divisors.card : ℝ) * (D * Real.sqrt (Nat.gcd j q) / q + 1) * ((q : ℝ) / j) :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hj_cnt j hj) (by positivity)
  have hmaps : ∀ j ∈ Finset.Icc 1 (q / 2), Nat.gcd j q ∈ q.divisors :=
    fun j _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right j q, by omega⟩
  have hg_bound : ∀ g ∈ q.divisors,
      ∑ j ∈ (Finset.Icc 1 (q / 2)).filter (fun j ↦ Nat.gcd j q = g),
        4 * (q.divisors.card : ℝ) * (D * Real.sqrt (Nat.gcd j q) / q + 1) * ((q : ℝ) / j) ≤
      4 * (q.divisors.card : ℝ) * (D + q) * (Real.log q + 1) := by
    intro g hg
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hg_ne : g ≠ 0 := by omega
    have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
    have hsub_g : (Finset.Icc 1 (q / 2)).filter (fun j ↦ Nat.gcd j q = g) ⊆
        (Finset.Icc 1 (q / (2 * g))).image (g * ·) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hgd : g ∣ j := hj.2 ▸ Nat.gcd_dvd_left j q
      rw [Finset.mem_image]
      refine ⟨j / g, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj.1.1 hgd) hg1, ?_⟩,
        Nat.mul_div_cancel' hgd⟩
      rw [Nat.le_div_iff_mul_le (by positivity), ← mul_assoc, mul_comm (j / g) 2, mul_assoc,
        Nat.div_mul_cancel hgd]
      exact (Nat.mul_le_mul_left 2 hj.1.2).trans (Nat.mul_div_le q 2)
    calc ∑ j ∈ (Finset.Icc 1 (q / 2)).filter (fun j ↦ Nat.gcd j q = g),
          4 * (q.divisors.card : ℝ) * (D * Real.sqrt (Nat.gcd j q) / q + 1) * ((q : ℝ) / j)
        ≤ ∑ j ∈ (Finset.Icc 1 (q / (2 * g))).image (g * ·),
            4 * (q.divisors.card : ℝ) * (D * Real.sqrt g / q + 1) * ((q : ℝ) / j) := by
          refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_g fun _ _ _ ↦ by positivity)
          rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ k ∈ Finset.Icc 1 (q / (2 * g)),
            4 * (q.divisors.card : ℝ) * (D * Real.sqrt g / q + 1) *
              ((q : ℝ) / ((g * k : ℕ) : ℝ)) :=
          Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hg_ne h)
      _ ≤ ∑ k ∈ Finset.Icc 1 (q / (2 * g)),
            4 * (q.divisors.card : ℝ) * (D + q) * (k : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
          have hsqrt_ge : 1 ≤ Real.sqrt g := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hg1)
          have hg_ge : (1 : ℝ) ≤ g := by exact_mod_cast hg1
          have hterm : (D * Real.sqrt g / q + 1) * ((q : ℝ) / ((g * k : ℕ) : ℝ)) =
              (D / Real.sqrt g + q / g) * (k : ℝ)⁻¹ := by
            have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg_posR.le
            push_cast
            field_simp [hq_pos.ne', hg_posR.ne', hk_pos.ne', (Real.sqrt_pos.mpr hg_posR).ne']
            nlinarith [hsq]
          rw [mul_assoc (4 * (q.divisors.card : ℝ)), hterm,
            ← mul_assoc (4 * (q.divisors.card : ℝ))]
          have hDq : D / Real.sqrt g + q / g ≤ D + q :=
            add_le_add (div_le_self hD_nn hsqrt_ge) (div_le_self hq_pos.le hg_ge)
          gcongr
      _ = 4 * (q.divisors.card : ℝ) * (D + q) *
            ∑ k ∈ Finset.Icc 1 (q / (2 * g)), (k : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (q.divisors.card : ℝ) * (D + q) * (Real.log q + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases eq_zero_or_pos (q / (2 * g)) with h0 | hpos
          · rw [h0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
            have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
            linarith [Real.log_nonneg hq_ge1]
          · refine (Nat.sum_Icc_inv_le_log_add_one hpos).trans ?_
            have hle : ((q / (2 * g) : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q (2 * g)
            linarith [Real.log_le_log (Nat.cast_pos.mpr hpos) hle]
  have hj_sum : ∑ j ∈ Finset.Icc 1 (q / 2),
      ((Sd_nd.filter (fun d ↦ modDistNum q a d = j)).card : ℝ) * ((q : ℝ) / j) ≤
      4 * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) * (D + q) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 (q / 2),
            4 * (q.divisors.card : ℝ) * (D * Real.sqrt (Nat.gcd j q) / q + 1) * ((q : ℝ) / j) := h1
      _ = ∑ g ∈ q.divisors, ∑ j ∈ (Finset.Icc 1 (q / 2)).filter (fun j ↦ Nat.gcd j q = g),
            4 * (q.divisors.card : ℝ) * (D * Real.sqrt (Nat.gcd j q) / q + 1) * ((q : ℝ) / j) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ _g ∈ q.divisors, 4 * (q.divisors.card : ℝ) * (D + q) * (Real.log q + 1) :=
          Finset.sum_le_sum hg_bound
      _ = 4 * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) * (D + q) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∑ d ∈ Sd_nd, Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ)
      ≤ (4 / 3 : ℝ) * ∑ j ∈ Finset.Icc 1 (q / 2),
          ((Sd_nd.filter (fun d ↦ modDistNum q a d = j)).card : ℝ) * ((q : ℝ) / j) := hnd_fib
    _ ≤ (4 / 3 : ℝ) * (4 * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) * (D + q)) :=
        mul_le_mul_of_nonneg_left hj_sum (by norm_num)
    _ = (16 / 3 : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) * (D + q) := by ring

/-- Small-divisor bound (`S₁`): for $X \ge 16$, $1 \le Q \le X^{3/7}$, $Q < q \le X/Q$,
$\gcd(a, q) = 1$, and $|\theta - a/q| \le Q/(q X)$, the contribution of $1 \le d \le \sqrt{X/(4Q)}$
satisfies the Brüdern–Perelli estimate $O_\varepsilon(X^{1+\varepsilon} / Q)$. -/
theorem norm_S1_le {ε X Q θ : ℝ} {q : ℕ} {a : ℤ}
    (hε : 0 < ε) (hX : 16 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X ^ (3 / 7 : ℝ))
    (hcop : IsCoprime a (q : ℤ)) (hQq : Q < (q : ℝ)) (hqXQ : (q : ℝ) ≤ X / Q)
    (hθ : |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X)) :
    ‖∑ d ∈ Finset.Icc 1 ⌊Real.sqrt (X / (4 * Q))⌋₊,
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ ≤
      (3 + 16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε)) *
        X ^ (1 + ε) / Q := by
  set D : ℝ := Real.sqrt (X / (4 * Q))
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hq2 : 2 ≤ q := by
    have h1 : (1 : ℝ) < q := hQ.trans_lt hQq
    by_contra! h
    have hq_le : q ≤ 1 := by omega
    have : (q : ℝ) ≤ 1 := by exact_mod_cast hq_le
    linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hS1_cap :
      ‖∑ d ∈ Finset.Icc 1 ⌊D⌋₊, (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ ≤
        ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [Finset.mem_Icc] at hd
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hbij : ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ) =
        ∑ m ∈ Finset.Ioc (0 : ℤ) (⌊X / (d : ℝ) ^ 2⌋₊ : ℤ), stdExp (m * ((d : ℝ) ^ 2 * θ)) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc]; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro z hz
        rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · intro m _; congr 1; rw [Int.cast_natCast]; ring
    have hinner : ‖∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ ≤
        Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) := by
      rw [hbij]
      refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) _).trans (Real.expSumCap_mono_left ?_ _)
      simpa using Nat.floor_le (div_nonneg hX_pos.le (sq_nonneg (d : ℝ)))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hmu).trans hinner
  have hdvd_bound := norm_S1_dvd_le (θ := θ) hX_pos hQ_pos hq2 hQq
  have hnd_bound := norm_S1_nd_sum_le (θ := θ) hX_pos hQ_pos hq2 hcop hθ
  have hQ_le_X : Q ≤ X := hQX.trans (by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3 / 7 : ℝ) ≤ 1))
  have hD_le_XQ : D ≤ X / Q := by
    have h4Q : Q ≤ 4 * Q := by linarith
    have h1 : D ≤ Real.sqrt (X / Q) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hX_pos.le hQ_pos h4Q)
    have h2 : Real.sqrt (X / Q) ≤ X / Q := by
      conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ X / Q)]
      exact Real.sqrt_le_sqrt (le_self_pow₀ ((one_le_div hQ_pos).mpr hQ_le_X)
        (by norm_num : (2 : ℕ) ≠ 0))
    exact h1.trans h2
  have hq_le_X : (q : ℝ) ≤ X := hqXQ.trans (div_le_self hX_pos.le hQ)
  have htau : (q.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst (ε / 4) * X ^ (ε / 4) :=
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (ε := ε / 4) (by linarith) q).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq_pos.le hq_le_X (by linarith))
        (Nat.divisorRpowBoundConst_pos (ε := ε / 4) (by linarith)).le)
  have htau2 : (q.divisors.card : ℝ) ^ 2 ≤
      (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * X ^ (ε / 2) := by
    calc (q.divisors.card : ℝ) ^ 2
        ≤ (Nat.divisorRpowBoundConst (ε / 4) * X ^ (ε / 4)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
      _ = (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * X ^ (ε / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (X ^ (ε / 4)) 2, ← Real.rpow_mul hX_pos.le]
          congr 2; ring
  have hlog_q : Real.log q + 1 ≤ (1 + 2 / ε) * X ^ (ε / 2) := by
    have h1 : Real.log q + 1 ≤ 1 + Real.log X := by linarith [Real.log_le_log hq_pos hq_le_X]
    exact h1.trans (by
      simpa [show 1 / (ε / 2) = 2 / ε by ring] using
        log_add_one_le_rpow hX1 (by linarith : 0 < ε / 2))
  have hX_eps : X ^ ε * (X / Q) = X ^ (1 + ε) / Q := by
    rw [Real.rpow_add hX_pos, Real.rpow_one]; ring
  have hXe_split : X ^ (ε / 2) * X ^ (ε / 2) = X ^ ε := by
    rw [← Real.rpow_add hX_pos, add_halves]
  have hnd_final :
      ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ ¬ q ∣ d ^ 2),
          Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) ≤
        16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) * X ^ (1 + ε) / Q := by
    have hDq : D + q ≤ 2 * (X / Q) := by linarith
    have hlog_nn : 0 ≤ Real.log q + 1 := add_nonneg (Real.log_natCast_nonneg q) zero_le_one
    have hC_nn : 0 ≤ (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * X ^ (ε / 2) := by positivity
    have hL_nn : 0 ≤ (1 + 2 / ε) * X ^ (ε / 2) := by positivity
    have h2 : (16 / 3 : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) * (D + q) ≤
        (32 / 3 : ℝ) * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) *
          (X ^ (1 + ε) / Q) := by
      calc (16 / 3 : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) * (D + q)
          ≤ (16 / 3 : ℝ) * ((Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * X ^ (ε / 2)) *
              ((1 + 2 / ε) * X ^ (ε / 2)) * (2 * (X / Q)) := by gcongr
        _ = (32 / 3 : ℝ) * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) *
              (X ^ (1 + ε) / Q) := by rw [← hX_eps, ← hXe_split]; ring
    have hnn : 0 ≤ (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) * (X ^ (1 + ε) / Q) := by
      positivity
    calc _ ≤ (16 / 3 : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log q + 1) * (D + q) := hnd_bound
      _ ≤ _ := h2
      _ ≤ 16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) * (X ^ (1 + ε) / Q) := by
          nlinarith
      _ = 16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) * X ^ (1 + ε) / Q := by ring
  have h3_le : 3 * X / Q ≤ 3 * X ^ (1 + ε) / Q := by
    calc 3 * X / Q ≤ (3 * X / Q) * X ^ ε :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX1 hε.le)
      _ = 3 * (X ^ ε * (X / Q)) := by ring
      _ = 3 * X ^ (1 + ε) / Q := by rw [hX_eps]; ring
  calc ‖∑ d ∈ Finset.Icc 1 ⌊D⌋₊, (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖
      ≤ ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) := hS1_cap
    _ = (∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ q ∣ d ^ 2),
            Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ)) +
          ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ ¬ q ∣ d ^ 2),
            Real.expSumCap (X / (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * θ) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊D⌋₊) (fun d ↦ q ∣ d ^ 2) _).symm
    _ ≤ 3 * X / Q +
          16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) * X ^ (1 + ε) / Q :=
        add_le_add hdvd_bound hnd_final
    _ ≤ 3 * X ^ (1 + ε) / Q +
          16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε) * X ^ (1 + ε) / Q :=
        add_le_add_left h3_le _
    _ = (3 + 16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε)) * X ^ (1 + ε) / Q := by
        ring

end CircleMethod
