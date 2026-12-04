module

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion
public import PaperLib.NumberTheory.Sieve.BombieriVinogradov

/-!
# Admissible Modulus Lifting, Divisor-Tuple CRT, and Composite-Sieve Progressions

This module develops Chinese Remainder Theorem modulus-lifting, progression-counting, and
intermediate-composite sieving tools for prime-admissible shift sets and multidimensional Selberg
sieve supports under standard Lean axioms:

1. **$W$-trick CRT residue lifting** (`Nat.exists_wtrick_modulus_and_residue`): given a
   prime-admissible shift set $H \subseteq \mathbb{N}$ and a base modulus $W_0 \le B_0$ ($B_0 \ge
   9$) with residue $b_0$ satisfying $\gcd(b_0 + h, W_0) = 1$ for all $h \in H$, constructs a
   lifted modulus $W \ge 2$ divisible by $W_0$ and by every prime $p \le B_0$, together with a
   residue $\nu_0 \equiv b_0 \pmod{W_0}$ satisfying $\gcd(\nu_0 + h, W) = 1$ for all $h \in H$.
2. **Cross-coprimality obstruction and divisor-tuple CRT**
   (`Nat.not_exists_modEq_dvd_of_not_crossCoprime`, `Nat.exists_crossCoprime_crt_residue`):
   characterizes when two Selberg support tuples $v_1, v_2 \in
   \mathrm{selbergSupportFinset}\,r\,W\,R$ admit simultaneous solutions $n \equiv \nu_0 \pmod W$
   with $v_1(i) \mid n + h_i$ and $v_2(i) \mid n + h_i$ across distinct shifts $h_i < B_0$,
   packaging the joint system into a single congruence class modulo
   $W \prod_i \mathrm{lcm}(v_1(i), v_2(i))$ and preserving coprimality at external shifts
   $h_{\mathrm{ext}} < B_0$.
3. **Progression counting and prime-log Chebyshev difference**
   (`Nat.abs_card_Ico_modEq_sub_le`, `Nat.sum_Ico_modEq_prime_log_eq_thetaIntMod_sub`): bounds the
   discrepancy between the count of $n \in [A, B)$ with $n \equiv c \pmod q$ and $(B - A)/q$ by
   $2$, and identifies the prime-logarithm sum over $n \in [N, 4N)$ with $n \equiv c \pmod q$ and
   $n + h_0$ prime as a difference of `Chebyshev.thetaIntMod` values.
4. **Admissible $q$-multiple tuples and intermediate-composite sieving**
   (`Nat.exists_admissible_mul_finset_zero_mem`, `Nat.exists_bftb_composite_sieve_modulus`):
   following Maynard (2015) and Banks, Freiberg, and Turnage-Butterbaugh (2015), constructs
   prime-admissible $K$-tuples of multiples of $q$ containing $0$, and lifts a coprime residue $a
   \pmod q$ to $(W_0, b_0, P_{\max})$ forcing every prime $y \in [x, x + \max H]$ along $x \equiv
   b_0 \pmod{W_0}$ ($x \ge P_{\max}$) to lie at a shift $y - x \in H$.

## Main declarations

- `Nat.exists_wtrick_modulus_and_residue`: $W$-trick modulus and coprime residue lift across all
  primes $p \le B_0$.
- `Nat.not_exists_modEq_dvd_of_not_crossCoprime`, `Nat.exists_crossCoprime_crt_residue`:
  cross-coprimality local obstruction and simultaneous divisor-tuple CRT consolidation.
- `Nat.abs_card_Ico_modEq_sub_le`, `Nat.sum_Ico_modEq_prime_log_eq_thetaIntMod_sub`: progression
  counting in half-open intervals and `Chebyshev.thetaIntMod` difference identity on $[N, 4N)$.
- `Nat.exists_admissible_mul_finset_zero_mem`, `Nat.exists_bftb_composite_sieve_modulus`:
  prime-admissible $q$-multiple shift sets containing $0$ and CRT composite-sieving progressions.
- `Nat.card_Ico_two_ten_modEq_one_mod_three`, `Nat.isPrimeAdmissible_zero_eight_twentyfour`,
  `Nat.exists_wtrick_lift_zero_eight_twentyfour`,
  `Nat.exists_crossCoprime_crt_residue_two_thirty_twelve`: concrete evaluation and non-vacuity
  witnesses.
-/

public section

namespace Nat

/-! ### 1. Modular and coprimality preliminaries -/

private lemma coprime_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) (hc : y.Coprime m) :
    x.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
  have hmod : x % m = y % m := h
  rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm, hc]

private lemma dvd_of_modEq_of_dvd {x y d m : ℕ} (hxy : x ≡ y [MOD m]) (hdm : d ∣ m)
    (hdy : d ∣ y) : d ∣ x := by
  have hmod : x ≡ y [MOD d] := hxy.of_dvd hdm
  have hy0 : y % d = 0 := Nat.mod_eq_zero_of_dvd hdy
  exact Nat.dvd_of_mod_eq_zero (Eq.trans hmod hy0)

private lemma dvd_add_iff_modEq {m a n : ℕ} (hm : 1 ≤ m) :
    m ∣ n + a ↔ n ≡ (m - a % m) % m [MOD m] := by
  have ham_lt : a % m < m := Nat.mod_lt a hm
  have hsum : (m - a % m) + a % m = m := by omega
  have hr_add : (m - a % m) % m + a ≡ 0 [MOD m] := by
    calc (m - a % m) % m + a
        ≡ (m - a % m) + a % m [MOD m] := (Nat.mod_modEq _ m).add (Nat.mod_modEq a m).symm
      _ = m := hsum
      _ ≡ 0 [MOD m] := by simp [Nat.ModEq]
  constructor
  · intro hdvd
    have hn0 : n + a ≡ 0 [MOD m] := Nat.mod_eq_zero_of_dvd hdvd
    exact Nat.ModEq.add_right_cancel' a (hn0.trans hr_add.symm)
  · intro hmod
    have hna : n + a ≡ 0 [MOD m] := (hmod.add_right a).trans hr_add
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hna)

private lemma not_dvd_add_and_dvd_add_of_le {d M n a b : ℕ} (hd : M < d)
    (ha : a ≤ M) (hb : b ≤ M) (hne : a ≠ b) (hda : d ∣ n + a) (hdb : d ∣ n + b) : False := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub_eq : (n + b) - (n + a) = b - a := by omega
    have hd_sub : d ∣ b - a := hsub_eq ▸ Nat.dvd_sub hdb hda
    have hd_le : d ≤ b - a := Nat.le_of_dvd (by omega) hd_sub
    omega
  · exact hne rfl
  · have hsub_eq : (n + a) - (n + b) = a - b := by omega
    have hd_sub : d ∣ a - b := hsub_eq ▸ Nat.dvd_sub hda hdb
    have hd_le : d ≤ a - b := Nat.le_of_dvd (by omega) hd_sub
    omega

/-! ### 2. $W$-trick CRT residue lifting -/

private lemma exists_omitted_residue_of_isPrimeAdmissible {H : Finset ℕ}
    (hadm : H.IsPrimeAdmissible) {p : ℕ} (hp : p.Prime) :
    ∃ r < p, r ∉ H.image (· % p) := by
  by_contra hall
  push Not at hall
  have hsub : Finset.range p ⊆ H.image (· % p) := fun r hr ↦ hall r (Finset.mem_range.mp hr)
  have hle : p ≤ (H.image (· % p)).card := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  exact (hadm p hp).not_ge hle

private lemma exists_crt_lift_prime_not_dvd {H : Finset ℕ} (hadm : H.IsPrimeAdmissible)
    {W ν p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W) (hcopH : ∀ h ∈ H, (ν + h).Coprime W) :
    ∃ ν' : ℕ, ν' ≡ ν [MOD W] ∧ ∀ h ∈ H, (ν' + h).Coprime (W * p) := by
  have hWp : W.Coprime p := (hp.coprime_iff_not_dvd.mpr hpW).symm
  obtain ⟨r, hr_lt, hr_notMem⟩ := exists_omitted_residue_of_isPrimeAdmissible hadm hp
  let crt := Nat.chineseRemainder hWp ν ((p - r) % p)
  refine ⟨crt.val, crt.prop.1, fun h hh ↦ Nat.Coprime.mul_right ?_ ?_⟩
  · exact coprime_of_modEq (crt.prop.1.add_right h) (hcopH h hh)
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hsum_p : (p - r) + r = p := by omega
    have hνr_zero : crt.val + r ≡ 0 [MOD p] := by
      calc crt.val + r
          ≡ (p - r) % p + r [MOD p] := crt.prop.2.add_right r
        _ ≡ (p - r) + r [MOD p] := (Nat.mod_modEq (p - r) p).add_right r
        _ = p := hsum_p
        _ ≡ 0 [MOD p] := by simp [Nat.ModEq]
    have hνh_zero : crt.val + h ≡ 0 [MOD p] := Nat.mod_eq_zero_of_dvd hdvd
    have hhr : h ≡ r [MOD p] :=
      Nat.ModEq.add_left_cancel' crt.val (hνh_zero.trans hνr_zero.symm)
    have hmod_eq : h % p = r := Eq.trans hhr (Nat.mod_eq_of_lt hr_lt)
    exact hr_notMem (Finset.mem_image.mpr ⟨h, hh, hmod_eq⟩)

private lemma exists_wtrick_lift_on_prime_finset {H : Finset ℕ} (hadm : H.IsPrimeAdmissible)
    {W₀ b₀ B₀ : ℕ} (hW₀ : 1 ≤ W₀) (hb₀ : ∀ h ∈ H, (b₀ + h).Coprime W₀) (hW₀_le : W₀ ≤ B₀) :
    ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≤ B₀) →
      ∃ W ν₀ : ℕ, 1 ≤ W ∧ W₀ ∣ W ∧ (∀ p ∈ S, p ∣ W) ∧
        (∀ q : ℕ, q.Prime → q ∣ W → q ≤ B₀) ∧
        ν₀ ≡ b₀ [MOD W₀] ∧ (∀ h ∈ H, (ν₀ + h).Coprime W) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨W₀, b₀, hW₀, dvd_rfl, by simp, fun q _ hqW₀ ↦ ?_, Nat.ModEq.rfl, hb₀⟩
    exact (Nat.le_of_dvd hW₀ hqW₀).trans hW₀_le
  | @insert p S hp_notMem ih =>
    intro hS
    have hp : p.Prime ∧ p ≤ B₀ := hS p (Finset.mem_insert_self p S)
    obtain ⟨W, ν₀, hW, hW₀W, hdvdS, hsmooth, hν₀b₀, hcopW⟩ :=
      ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
    by_cases hpW : p ∣ W
    · refine ⟨W, ν₀, hW, hW₀W, fun q hq ↦ ?_, hsmooth, hν₀b₀, hcopW⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact hpW
      · exact hdvdS q hqS
    · obtain ⟨ν', hν'W, hcopWp⟩ := exists_crt_lift_prime_not_dvd hadm hp.1 hpW hcopW
      refine ⟨W * p, ν', Nat.mul_pos hW hp.1.pos, dvd_mul_of_dvd_left hW₀W p,
        fun q hq ↦ ?_, fun q hq_pr hqWp ↦ ?_, (hν'W.of_dvd hW₀W).trans hν₀b₀, hcopWp⟩
      · rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact dvd_mul_left q W
        · exact dvd_mul_of_dvd_left (hdvdS q hqS) p
      · rcases hq_pr.dvd_mul.mp hqWp with hqW | hqp
        · exact hsmooth q hq_pr hqW
        · exact (Nat.le_of_dvd hp.1.pos hqp).trans hp.2

/-- **$W$-trick CRT residue lifting**: for a prime-admissible finite set $H \subseteq \mathbb{N}$,
base modulus $1 \le W_0 \le B_0$ ($9 \le B_0$), and residue $b_0$ with $\gcd(b_0 + h, W_0) = 1$
for all $h \in H$, there exist $W \ge 2$ and $\nu_0 \in \mathbb{N}$ such that $W_0 \mid W$, every
prime $p \le B_0$ divides $W$, $\nu_0 \equiv b_0 \pmod{W_0}$, and $\gcd(\nu_0 + h, W) = 1$ for all
$h \in H$. -/
theorem exists_wtrick_modulus_and_residue {H : Finset ℕ} (hadm : H.IsPrimeAdmissible)
    {W₀ b₀ B₀ : ℕ} (hW₀ : 1 ≤ W₀) (hb₀ : ∀ h ∈ H, (b₀ + h).Coprime W₀)
    (hB₀ : 9 ≤ B₀) (hW₀_le : W₀ ≤ B₀) :
    ∃ W ν₀ : ℕ, 2 ≤ W ∧ W₀ ∣ W ∧ (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) ∧
      ν₀ ≡ b₀ [MOD W₀] ∧ (∀ h ∈ H, (ν₀ + h).Coprime W) := by
  let S := (Finset.Icc 2 B₀).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ B₀ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
    exact ⟨hpr, (Finset.mem_Icc.mp hpI).2⟩
  obtain ⟨W, ν₀, hW, hW₀W, hdvdS, _, hν₀b₀, hcopW⟩ :=
    exists_wtrick_lift_on_prime_finset hadm hW₀ hb₀ hW₀_le S hS
  have hp_all : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W := fun p hp hp_le ↦
    hdvdS p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩)
  have h2W : 2 ≤ W :=
    Nat.le_of_dvd hW (hp_all 2 Nat.prime_two (by omega))
  exact ⟨W, ν₀, h2W, hW₀W, hp_all, hν₀b₀, hcopW⟩

/-! ### 3. Cross-coprimality obstruction and simultaneous divisor-tuple CRT -/

private lemma pos_and_coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) :
    1 ≤ v i ∧ (v i).Coprime W := by
  obtain ⟨_, hsq, hcop⟩ := mem_selbergSupportFinset_iff.mp hv
  have hdvd : v i ∣ ∏ j, v j := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  have hvi_sq : Squarefree (v i) := hsq.squarefree_of_dvd hdvd
  exact ⟨Nat.pos_of_ne_zero hvi_sq.ne_zero, hcop.coprime_dvd_left hdvd⟩

private lemma coprime_coords_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂) :
    (v i₁).Coprime (v i₂) := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  refine Nat.coprime_of_dvd fun p hp hp₁ hp₂ ↦ ?_
  have hsub : ({i₁, i₂} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
  have hdvd_pair : v i₁ * v i₂ ∣ ∏ j, v j := by
    simpa only [Finset.prod_pair hne] using Finset.prod_dvd_prod_of_subset _ _ v hsub
  exact hp.not_isUnit (hsq p ((mul_dvd_mul hp₁ hp₂).trans hdvd_pair))

/-- **Cross-coprimality local obstruction**: if $h : \mathrm{Fin}\,r \to \mathbb{N}$ is injective
with $h_i < B_0$, every prime $p \le B_0$ divides $W$, and $v_1, v_2 \in
\mathrm{selbergSupportFinset}\,r\,W\,R$ fail cross-coprimality $\gcd(v_1(i_1), v_2(i_2)) = 1$ at
some $i_1 \ne i_2$, then no $n \in \mathbb{N}$ satisfies $n \equiv \nu_0 \pmod W$ together with
$v_1(i) \mid n + h_i$ and $v_2(i) \mid n + h_i$ for all $i$. -/
theorem not_exists_modEq_dvd_of_not_crossCoprime {r B₀ W R ν₀ : ℕ} {h : Fin r → ℕ}
    (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {v₁ v₂ : Fin r → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset r W R)
    (hv₂ : v₂ ∈ selbergSupportFinset r W R)
    (hnot : ¬ ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)) :
    ¬ ∃ n : ℕ, n ≡ ν₀ [MOD W] ∧ ∀ i : Fin r, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i) := by
  push Not at hnot
  obtain ⟨i₁, i₂, hi_ne, hncop⟩ := hnot
  obtain ⟨p, hp, hp_gcd⟩ := Nat.exists_prime_and_dvd hncop
  have hp₁ : p ∣ v₁ i₁ := hp_gcd.trans (Nat.gcd_dvd_left _ _)
  have hp₂ : p ∣ v₂ i₂ := hp_gcd.trans (Nat.gcd_dvd_right _ _)
  have hcop₁ : (v₁ i₁).Coprime W := (pos_and_coprime_of_mem_selbergSupportFinset hv₁ i₁).2
  have hcop₂ : (v₂ i₂).Coprime W := (pos_and_coprime_of_mem_selbergSupportFinset hv₂ i₂).2
  have hp_cop_W : p.Coprime W :=
    (hcop₁.mul_left hcop₂).coprime_dvd_left (dvd_mul_of_dvd_left hp₁ (v₂ i₂))
  have hp_not_W : ¬ p ∣ W := hp.coprime_iff_not_dvd.mp hp_cop_W
  have hp_gt : B₀ < p := not_le.mp fun hle ↦ hp_not_W (hW_primes p hp hle)
  rintro ⟨n, _, hndvd⟩
  exact not_dvd_add_and_dvd_add_of_le hp_gt (h_lt i₁).le (h_lt i₂).le
    (fun heq ↦ hi_ne (h_inj heq)) (hp₁.trans (hndvd i₁).1) (hp₂.trans (hndvd i₂).2)

private lemma exists_crt_shift_finset {W ν₀ : ℕ} (hW : 1 ≤ W) (M : ℕ → ℕ) (T : Finset ℕ)
    (hM_pos : ∀ t ∈ T, 1 ≤ M t) (hM_W : ∀ t ∈ T, (M t).Coprime W)
    (hM_pair : (T : Set ℕ).Pairwise fun t₁ t₂ ↦ (M t₁).Coprime (M t₂)) :
    ∃ c : ℕ, c < W * (∏ t ∈ T, M t) ∧
      ∀ n : ℕ, (n ≡ ν₀ [MOD W] ∧ ∀ t ∈ T, M t ∣ (n + t)) ↔
        n ≡ c [MOD W * ∏ t ∈ T, M t] := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨ν₀ % W, ?_, fun n ↦ ?_⟩
    · simpa only [Finset.prod_empty, mul_one] using Nat.mod_lt ν₀ hW
    · simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
        Finset.prod_empty, mul_one]
      exact ⟨fun h ↦ h.trans (Nat.mod_modEq ν₀ W).symm,
        fun h ↦ h.trans (Nat.mod_modEq ν₀ W)⟩
  | @insert a T ha_notMem ih =>
    have hT_sub : (T : Set ℕ) ⊆ (insert a T : Finset ℕ) := Finset.subset_insert a T
    obtain ⟨c₀, _, hc₀_iff⟩ := ih
      (fun t ht ↦ hM_pos t (Finset.mem_insert_of_mem ht))
      (fun t ht ↦ hM_W t (Finset.mem_insert_of_mem ht))
      (hM_pair.mono hT_sub)
    let Q := W * ∏ t ∈ T, M t
    let ma := M a
    have ha_mem : a ∈ insert a T := Finset.mem_insert_self a T
    have hma_pos : 1 ≤ ma := hM_pos a ha_mem
    have hQ_pos : 1 ≤ Q :=
      Nat.mul_pos hW (Finset.prod_pos fun t ht ↦ hM_pos t (Finset.mem_insert_of_mem ht))
    have hQ_cop_ma : Q.Coprime ma := by
      refine Nat.Coprime.mul_left (hM_W a ha_mem).symm (Nat.Coprime.prod_left fun t ht ↦ ?_)
      exact hM_pair (Finset.mem_insert_of_mem ht) ha_mem (fun hta ↦ ha_notMem (hta ▸ ht))
    let ra := (ma - a % ma) % ma
    let crt := Nat.chineseRemainder hQ_cop_ma c₀ ra
    have hQma_eq : Q * ma = W * ∏ t ∈ insert a T, M t := by
      rw [Finset.prod_insert ha_notMem]
      dsimp [Q, ma]
      ring
    refine ⟨crt.val, ?_, fun n ↦ ?_⟩
    · rw [← hQma_eq]
      exact Nat.chineseRemainder_lt_mul hQ_cop_ma c₀ ra
        (Nat.ne_of_gt hQ_pos) (Nat.ne_of_gt hma_pos)
    · rw [← hQma_eq, Finset.forall_mem_insert]
      constructor
      · rintro ⟨hnW, hna, hnT⟩
        have hnQ : n ≡ c₀ [MOD Q] := (hc₀_iff n).mp ⟨hnW, hnT⟩
        have hnma : n ≡ ra [MOD ma] := (dvd_add_iff_modEq hma_pos).mp hna
        exact Nat.chineseRemainder_modEq_unique hQ_cop_ma hnQ hnma
      · intro hnc
        have hnQ : n ≡ c₀ [MOD Q] := (hnc.of_dvd (dvd_mul_right Q ma)).trans crt.prop.1
        have hnma : n ≡ ra [MOD ma] := (hnc.of_dvd (dvd_mul_left ma Q)).trans crt.prop.2
        rcases (hc₀_iff n).mpr hnQ with ⟨hnW, hnT⟩
        exact ⟨hnW, (dvd_add_iff_modEq hma_pos).mpr hnma, hnT⟩

/-- **Simultaneous divisor-tuple CRT consolidation**: when $v_1, v_2 \in
\mathrm{selbergSupportFinset}\,r\,W\,R$ are cross-coprime ($\gcd(v_1(i_1), v_2(i_2)) = 1$ for
$i_1 \ne i_2$), the joint divisibility conditions $n \equiv \nu_0 \pmod W$ and $v_1(i) \mid n +
h_i$, $v_2(i) \mid n + h_i$ across injective shifts $h_i < B_0$ are equivalent to a single
congruence $n \equiv c \pmod{W \prod_i \mathrm{lcm}(v_1(i), v_2(i))}$ with $c$ strictly below the
modulus, and $\gcd(c + h_{\mathrm{ext}}, W \prod_i \mathrm{lcm}(v_1(i), v_2(i))) = 1$ for every
external shift $h_{\mathrm{ext}} < B_0$ coprime to $W$ after adding $\nu_0$. -/
theorem exists_crossCoprime_crt_residue {r B₀ W R ν₀ : ℕ} (hW : 1 ≤ W) {h : Fin r → ℕ}
    (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {v₁ v₂ : Fin r → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset r W R)
    (hv₂ : v₂ ∈ selbergSupportFinset r W R)
    (hcross : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)) :
    ∃ c : ℕ, c < W * ∏ i : Fin r, Nat.lcm (v₁ i) (v₂ i) ∧
      (∀ n : ℕ, (n ≡ ν₀ [MOD W] ∧ ∀ i : Fin r, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) ↔
        n ≡ c [MOD W * ∏ i : Fin r, Nat.lcm (v₁ i) (v₂ i)]) ∧
      (∀ {h_ext : ℕ}, h_ext < B₀ → (∀ i : Fin r, h_ext ≠ h i) → (ν₀ + h_ext).Coprime W →
        (c + h_ext).Coprime (W * ∏ i : Fin r, Nat.lcm (v₁ i) (v₂ i))) := by
  let m : Fin r → ℕ := fun i ↦ Nat.lcm (v₁ i) (v₂ i)
  let M : ℕ → ℕ := Function.extend h m (fun _ ↦ 1)
  have hM_apply : ∀ i : Fin r, M (h i) = m i := fun i ↦ h_inj.extend_apply m (fun _ ↦ 1) i
  let T : Finset ℕ := Finset.univ.image h
  have hprod_eq : (∏ t ∈ T, M t) = ∏ i : Fin r, m i := by
    rw [Finset.prod_image (fun i _ j _ hij ↦ h_inj hij)]
    exact Finset.prod_congr rfl fun i _ ↦ hM_apply i
  have hm_pos : ∀ i : Fin r, 1 ≤ m i := fun i ↦
    Nat.lcm_pos (pos_and_coprime_of_mem_selbergSupportFinset hv₁ i).1
      (pos_and_coprime_of_mem_selbergSupportFinset hv₂ i).1
  have hm_cop_W : ∀ i : Fin r, (m i).Coprime W := fun i ↦ by
    have hc₁ := (pos_and_coprime_of_mem_selbergSupportFinset hv₁ i).2
    have hc₂ := (pos_and_coprime_of_mem_selbergSupportFinset hv₂ i).2
    exact (hc₁.mul_left hc₂).coprime_dvd_left (Nat.lcm_dvd_mul (v₁ i) (v₂ i))
  have hm_pair : ∀ {i₁ i₂ : Fin r}, i₁ ≠ i₂ → (m i₁).Coprime (m i₂) := fun {i₁ i₂} hne ↦ by
    have hc11 : (v₁ i₁).Coprime (v₁ i₂) := coprime_coords_of_mem_selbergSupportFinset hv₁ hne
    have hc12 : (v₁ i₁).Coprime (v₂ i₂) := hcross i₁ i₂ hne
    have hc21 : (v₂ i₁).Coprime (v₁ i₂) := (hcross i₂ i₁ hne.symm).symm
    have hc22 : (v₂ i₁).Coprime (v₂ i₂) := coprime_coords_of_mem_selbergSupportFinset hv₂ hne
    have hmul : (v₁ i₁ * v₂ i₁).Coprime (v₁ i₂ * v₂ i₂) :=
      (hc11.mul_right hc12).mul_left (hc21.mul_right hc22)
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  have hT_pos : ∀ t ∈ T, 1 ≤ M t := by
    rw [Finset.forall_mem_image]
    intro i _; rw [hM_apply i]; exact hm_pos i
  have hT_W : ∀ t ∈ T, (M t).Coprime W := by
    rw [Finset.forall_mem_image]
    intro i _; rw [hM_apply i]; exact hm_cop_W i
  have hT_pair : (T : Set ℕ).Pairwise fun t₁ t₂ ↦ (M t₁).Coprime (M t₂) := by
    intro t₁ ht₁ t₂ ht₂ ht_ne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp ht₂
    rw [hM_apply i₁, hM_apply i₂]
    exact hm_pair fun hi_eq ↦ ht_ne (congr_arg h hi_eq)
  obtain ⟨c, hc_lt, hc_iff⟩ := exists_crt_shift_finset hW M T hT_pos hT_W hT_pair
  rw [hprod_eq] at hc_lt hc_iff
  have hdvd_iff : ∀ n : ℕ, (∀ t ∈ T, M t ∣ (n + t)) ↔
      ∀ i : Fin r, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i) := fun n ↦ by
    rw [Finset.forall_mem_image]
    refine ⟨fun ht i ↦ ?_, fun hi i _ ↦ ?_⟩
    · have ht' := ht (Finset.mem_univ i)
      rw [hM_apply i] at ht'
      exact Nat.lcm_dvd_iff.mp ht'
    · rw [hM_apply i]
      exact Nat.lcm_dvd (hi i).1 (hi i).2
  have hc_equiv : ∀ n : ℕ,
      (n ≡ ν₀ [MOD W] ∧ ∀ i : Fin r, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) ↔
        n ≡ c [MOD W * ∏ i : Fin r, m i] := fun n ↦ by
    rw [← hdvd_iff n, hc_iff n]
  obtain ⟨hc_modW, hc_dvd⟩ := (hc_equiv c).mpr Nat.ModEq.rfl
  refine ⟨c, hc_lt, hc_equiv, fun {h_ext} hh_lt hh_ne hν_cop ↦ ?_⟩
  refine Nat.Coprime.mul_right (coprime_of_modEq (hc_modW.add_right h_ext) hν_cop) ?_
  refine Nat.Coprime.prod_right fun i _ ↦ Nat.coprime_of_dvd fun p hp hp_ext hp_mi ↦ ?_
  have hp_cop_W : p.Coprime W := (hm_cop_W i).coprime_dvd_left hp_mi
  have hp_not_W : ¬ p ∣ W := hp.coprime_iff_not_dvd.mp hp_cop_W
  have hp_gt : B₀ < p := not_le.mp fun hle ↦ hp_not_W (hW_primes p hp hle)
  have hmi_ci : m i ∣ c + h i := Nat.lcm_dvd (hc_dvd i).1 (hc_dvd i).2
  exact not_dvd_add_and_dvd_add_of_le hp_gt hh_lt.le (h_lt i).le (hh_ne i)
    hp_ext (hp_mi.trans hmi_ci)

/-! ### 4. Progression counting in intervals and prime-log `thetaIntMod` identity -/

private lemma card_range_filter_modEq (M c : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.range M).filter (fun n ↦ n ≡ c [MOD q])).card =
      M / q + if c % q < M % q then 1 else 0 := by
  let r := c % q
  let K := M / q + if r < M % q then 1 else 0
  have hr_lt : r < q := Nat.mod_lt c hq
  have hM_lt : M % q < q := Nat.mod_lt M hq
  have hM_div : q * (M / q) + M % q = M := Nat.div_add_mod M q
  have himg : (Finset.range M).filter (fun n ↦ n ≡ c [MOD q]) =
      (Finset.range K).image (fun k ↦ q * k + r) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.ModEq]
    constructor
    · rintro ⟨hn_lt, hn_mod⟩
      have hn_eq : q * (n / q) + r = n := by dsimp [r]; rw [← hn_mod, Nat.div_add_mod]
      refine ⟨n / q, Finset.mem_range.mpr ?_, hn_eq⟩
      dsimp [K]
      split_ifs with hlt
      · by_contra hge
        have hle : M / q + 1 ≤ n / q := by omega
        have hmul : q * (M / q + 1) ≤ q * (n / q) := Nat.mul_le_mul_left q hle
        rw [Nat.mul_add, mul_one] at hmul
        omega
      · by_contra hge
        have hle : M / q ≤ n / q := by omega
        have hmul : q * (M / q) ≤ q * (n / q) := Nat.mul_le_mul_left q hle
        omega
    · rintro ⟨k, hk_mem, rfl⟩
      have hk_lt : k < K := Finset.mem_range.mp hk_mem
      refine ⟨?_, ?_⟩
      · dsimp [K] at hk_lt
        split_ifs at hk_lt with hlt
        · have hmul : q * k ≤ q * (M / q) := Nat.mul_le_mul_left q (by omega)
          omega
        · have hmul : q * (k + 1) ≤ q * (M / q) := Nat.mul_le_mul_left q (by omega)
          rw [Nat.mul_add, mul_one] at hmul
          omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  rw [himg, Finset.card_image_of_injOn (fun k₁ _ k₂ _ heq ↦
    Nat.mul_left_cancel hq (Nat.add_right_cancel heq)), Finset.card_range]

private lemma abs_card_range_modEq_sub_le (M c : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    |(((Finset.range M).filter (fun n ↦ n ≡ c [MOD q])).card : ℝ) -
      (M : ℝ) / (q : ℝ)| ≤ 1 := by
  rw [card_range_filter_modEq M c hq]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv_mod : (M : ℝ) = (q : ℝ) * ((M / q : ℕ) : ℝ) + ((M % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod M q).symm
  have hquot : (M : ℝ) / (q : ℝ) = ((M / q : ℕ) : ℝ) + ((M % q : ℕ) : ℝ) / (q : ℝ) := by
    rw [hdiv_mod, add_div, mul_div_cancel_left₀ _ hq_pos.ne']
  have hrem_nn : 0 ≤ ((M % q : ℕ) : ℝ) / (q : ℝ) := by positivity
  have hrem_le : ((M % q : ℕ) : ℝ) / (q : ℝ) ≤ 1 :=
    (div_le_one hq_pos).mpr (Nat.cast_le.mpr (Nat.mod_lt M hq).le)
  let δ : ℝ := if c % q < M % q then 1 else 0
  have hcard_cast : (((M / q + if c % q < M % q then 1 else 0 : ℕ) : ℝ)) =
      ((M / q : ℕ) : ℝ) + δ := by
    dsimp [δ]; split_ifs <;> push_cast <;> ring
  have hδ_bounds : 0 ≤ δ ∧ δ ≤ 1 := by
    dsimp [δ]; split_ifs <;> constructor <;> norm_num
  rw [hcard_cast, hquot, abs_le]
  constructor <;> linarith [hδ_bounds.1, hδ_bounds.2]

/-- **Progression counting in half-open intervals**: for any $A \le B$, $c \in \mathbb{N}$, and
modulus $q \ge 1$, the number of $n \in [A, B)$ with $n \equiv c \pmod q$ differs from
$(B - A)/q$ by at most $2$. -/
theorem abs_card_Ico_modEq_sub_le (A B c : ℕ) {q : ℕ} (hq : 1 ≤ q) (hAB : A ≤ B) :
    |(((Finset.Ico A B).filter (fun n ↦ n ≡ c [MOD q])).card : ℝ) -
      ((B - A : ℕ) : ℝ) / (q : ℝ)| ≤ 2 := by
  let P : ℕ → Prop := fun n ↦ n ≡ c [MOD q]
  have hIco_eq : (Finset.Ico A B).filter P =
      (Finset.range B).filter P \ (Finset.range A).filter P := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨fun ⟨⟨hAn, hnB⟩, hP⟩ ↦ ⟨⟨hnB, hP⟩, fun ⟨hnA, _⟩ ↦ by omega⟩,
      fun ⟨⟨hnB, hP⟩, hnot⟩ ↦ ⟨⟨not_lt.mp fun hnA ↦ hnot ⟨hnA, hP⟩, hnB⟩, hP⟩⟩
  have hsub : (Finset.range A).filter P ⊆ (Finset.range B).filter P :=
    Finset.filter_subset_filter P (Finset.range_mono hAB)
  have hcard_add : (((Finset.Ico A B).filter P).card : ℝ) +
      (((Finset.range A).filter P).card : ℝ) = (((Finset.range B).filter P).card : ℝ) := by
    rw [hIco_eq]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hlen_div : ((B - A : ℕ) : ℝ) / (q : ℝ) = (B : ℝ) / (q : ℝ) - (A : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub hAB, sub_div]
  have hdiff_eq : (((Finset.Ico A B).filter P).card : ℝ) - ((B - A : ℕ) : ℝ) / (q : ℝ) =
      ((((Finset.range B).filter P).card : ℝ) - (B : ℝ) / (q : ℝ)) -
        ((((Finset.range A).filter P).card : ℝ) - (A : ℝ) / (q : ℝ)) := by
    rw [hlen_div]; linarith
  rw [hdiff_eq]
  exact (abs_sub _ _).trans (by
    linarith [abs_card_range_modEq_sub_le B c hq, abs_card_range_modEq_sub_le A c hq])

private lemma Ioc_sdiff_Ioc_shift_eq_image {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (h₀ : ℕ) :
    Finset.Ioc 0 (B + h₀ - 1) \ Finset.Ioc 0 (A + h₀ - 1) =
      (Finset.Ico A B).image (· + h₀) := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hp_pos, hp_le⟩, hp_not⟩
    refine ⟨p - h₀, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨n, ⟨hAn, hnB⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- **Prime-logarithm interval sum via `Chebyshev.thetaIntMod`**: for $N \ge 1$ and $c, q, h_0 \in
\mathbb{N}$, summing $\log(n + h_0)$ over $n \in [N, 4N)$ with $n \equiv c \pmod q$ and $n + h_0$
prime equals $\vartheta(4N + h_0 - 1; q, c + h_0) - \vartheta(N + h_0 - 1; q, c + h_0)$. -/
theorem sum_Ico_modEq_prime_log_eq_thetaIntMod_sub {N : ℕ} (hN : 1 ≤ N) (c q h₀ : ℕ) :
    (∑ n ∈ (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ c [MOD q] ∧ (n + h₀).Prime),
      Real.log ((n + h₀ : ℕ) : ℝ)) =
    Chebyshev.thetaIntMod ((4 * N + h₀ - 1 : ℕ) : ℝ) q ((c + h₀ : ℕ) : ℤ) -
      Chebyshev.thetaIntMod ((N + h₀ - 1 : ℕ) : ℝ) q ((c + h₀ : ℕ) : ℤ) := by
  rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def,
    Nat.floor_natCast, Nat.floor_natCast]
  let Q : ℕ → Prop := fun p ↦ p.Prime ∧ (p : ℤ) ≡ ((c + h₀ : ℕ) : ℤ) [ZMOD q]
  have hM_le : N + h₀ - 1 ≤ 4 * N + h₀ - 1 := by omega
  have hsub : (Finset.Ioc 0 (N + h₀ - 1)).filter Q ⊆ (Finset.Ioc 0 (4 * N + h₀ - 1)).filter Q :=
    Finset.filter_subset_filter Q (Finset.Ioc_subset_Ioc_right hM_le)
  have hsdiff_sum :
      (∑ p ∈ (Finset.Ioc 0 (4 * N + h₀ - 1)).filter Q, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.Ioc 0 (N + h₀ - 1)).filter Q, Real.log (p : ℝ)) =
      ∑ p ∈ (Finset.Ioc 0 (4 * N + h₀ - 1)).filter Q \
        (Finset.Ioc 0 (N + h₀ - 1)).filter Q, Real.log (p : ℝ) := by
    linarith [Finset.sum_sdiff (f := fun p : ℕ ↦ Real.log (p : ℝ)) hsub]
  rw [hsdiff_sum]
  have hdom : (Finset.Ioc 0 (4 * N + h₀ - 1)).filter Q \ (Finset.Ioc 0 (N + h₀ - 1)).filter Q =
      ((Finset.Ico N (4 * N)).filter
        (fun n ↦ n ≡ c [MOD q] ∧ (n + h₀).Prime)).image (· + h₀) := by
    have h1 : (Finset.Ioc 0 (4 * N + h₀ - 1)).filter Q \ (Finset.Ioc 0 (N + h₀ - 1)).filter Q =
        (Finset.Ioc 0 (4 * N + h₀ - 1) \ Finset.Ioc 0 (N + h₀ - 1)).filter Q := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [h1, Ioc_sdiff_Ioc_shift_eq_image hN (by omega) h₀, Finset.filter_image]
    refine congr_arg (Finset.image (· + h₀)) (Finset.filter_congr fun n _ ↦ ?_)
    dsimp [Q]
    have hmod_iff : (n : ℤ) + (h₀ : ℤ) ≡ (c : ℤ) + (h₀ : ℤ) [ZMOD q] ↔ n ≡ c [MOD q] :=
      ⟨fun hz ↦ Int.natCast_modEq_iff.mp (by simpa using hz.sub_right (h₀ : ℤ)),
        fun hn ↦ (Int.natCast_modEq_iff.mpr hn).add_right (h₀ : ℤ)⟩
    simp only [hmod_iff, and_comm]
  rw [hdom, Finset.sum_image (fun _ _ _ _ heq ↦ Nat.add_right_cancel heq)]

/-! ### 5. Admissible $q$-multiple tuples and BFTB intermediate-composite sieving -/

private lemma exists_finset_primes_gt_bound (B : ℕ) :
    ∀ m : ℕ, ∃ S : Finset ℕ, S.card = m ∧ ∀ r ∈ S, r.Prime ∧ B < r
  | 0 => ⟨∅, Finset.card_empty, by simp⟩
  | m + 1 => by
    obtain ⟨S, hcard, hS⟩ := exists_finset_primes_gt_bound B m
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max B (S.sup id) + 1)
    have hBp : B < p := lt_of_le_of_lt (le_max_left B (S.sup id)) (by omega)
    have hp_notMem : p ∉ S := fun hpS ↦ by
      have hp_le : p ≤ max B (S.sup id) :=
        (Finset.le_sup (f := id) hpS).trans (le_max_right B _)
      omega
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hp_notMem, hcard], fun r hr ↦ ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hrS
    · exact ⟨hp, hBp⟩
    · exact hS r hrS

/-- **Existence of prime-admissible $q$-multiple tuples containing $0$**: for every modulus
$q \ge 1$ and cardinality $K \ge 2$, there exists a prime-admissible finite set $H \subseteq
\mathbb{N}$ with $|H| = K$, $0 \in H$, and $q \mid h$ for every $h \in H$. -/
theorem exists_admissible_mul_finset_zero_mem {q K : ℕ} (hq : 1 ≤ q) (hK : 2 ≤ K) :
    ∃ H : Finset ℕ, H.card = K ∧ H.IsPrimeAdmissible ∧ 0 ∈ H ∧ ∀ h ∈ H, q ∣ h := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_primes_gt_bound K K
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) hK
  have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hK_pos)
  let r₀ := S.min' hSne
  have hr₀_mem : r₀ ∈ S := S.min'_mem hSne
  let H := S.image (fun r ↦ q * (r - r₀))
  have hinj : Set.InjOn (fun r ↦ q * (r - r₀)) (S : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hsub_eq : r₁ - r₀ = r₂ - r₀ := Nat.mul_left_cancel hq heq
    have hle₁ : r₀ ≤ r₁ := S.min'_le r₁ hr₁
    have hle₂ : r₀ ≤ r₂ := S.min'_le r₂ hr₂
    omega
  have hHcard : H.card = K := (Finset.card_image_of_injOn hinj).trans hScard
  have h0H : 0 ∈ H := Finset.mem_image.mpr ⟨r₀, hr₀_mem, by simp⟩
  have hdvdH : ∀ h ∈ H, q ∣ h := by
    intro h hh
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hh
    exact dvd_mul_right q (r - r₀)
  refine ⟨H, hHcard, (Finset.isPrimeAdmissible_iff_le_card H).mpr fun p hpI hp ↦ ?_, h0H, hdvdH⟩
  have hp_le_K : p ≤ K := hHcard ▸ (Finset.mem_Icc.mp hpI).2
  by_cases hpq : p ∣ q
  · have hsub_zero : H.image (· % p) ⊆ {0} := by
      intro u hu
      obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_singleton.mpr (Nat.mod_eq_zero_of_dvd (hpq.trans (hdvdH h hhH)))
    exact (Finset.card_le_card hsub_zero).trans_lt (by simpa using hp.one_lt)
  · let u := (p - (q * r₀) % p) % p
    have hu_mem : u ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hsub_erase : H.image (· % p) ⊆ (Finset.range p).erase u := by
      intro v hv
      obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hhH
      refine Finset.mem_erase.mpr ⟨fun hv_eq ↦ ?_, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
      have hle_r : r₀ ≤ r := S.min'_le r hrS
      have hqr_eq : q * (r - r₀) + q * r₀ = q * r := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle_r]
      have hmod_u : q * (r - r₀) ≡ p - (q * r₀) % p [MOD p] := hv_eq
      have hsum_p : (p - (q * r₀) % p) + (q * r₀) % p = p := by
        have := Nat.mod_lt (q * r₀) hp.pos; omega
      have hqr_zero : q * r ≡ 0 [MOD p] := by
        calc q * r
            = q * (r - r₀) + q * r₀ := hqr_eq.symm
          _ ≡ (p - (q * r₀) % p) + (q * r₀) % p [MOD p] :=
              hmod_u.add (Nat.mod_modEq (q * r₀) p).symm
          _ = p := hsum_p
          _ ≡ 0 [MOD p] := by simp [Nat.ModEq]
      have hp_dvd_qr : p ∣ q * r := Nat.dvd_of_mod_eq_zero hqr_zero
      rcases hp.dvd_mul.mp hp_dvd_qr with hp_q | hp_r
      · exact hpq hp_q
      · obtain ⟨hr_pr, hKr⟩ := hS r hrS
        have hr_eq_p : p = r := ((hr_pr.dvd_iff_eq hp.ne_one).mp hp_r).symm
        omega
    exact (Finset.card_le_card hsub_erase).trans_lt
      ((Finset.card_erase_lt_of_mem hu_mem).trans_eq (Finset.card_range p))

private lemma one_le_max'_of_two_le_card {H : Finset ℕ} (h0 : 0 ∈ H) (hcard : 2 ≤ H.card) :
    1 ≤ H.max' ⟨0, h0⟩ := by
  obtain ⟨h, hh, hne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide : 1 < 2) hcard) 0
  exact Nat.le_trans (Nat.pos_of_ne_zero hne) (H.le_max' h hh)

private lemma exists_composite_sieve_on_finset {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q)
    {H : Finset ℕ} (h0 : 0 ∈ H) (hcard : 2 ≤ H.card) (hdvd : ∀ h ∈ H, q ∣ h) :
    let h_max := H.max' ⟨0, h0⟩
    ∀ (T : Finset ℕ), T ⊆ Finset.Ioo 0 h_max \ H →
      ∃ W b P : ℕ, 1 ≤ W ∧ q ∣ W ∧ b ≡ a [MOD q] ∧ 2 * h_max ≤ P ∧
        (∀ h ∈ H, (b + h).Coprime W) ∧
        (∀ t ∈ T, ∃ p : ℕ, p.Prime ∧ p < P ∧ p ∣ W ∧ p ∣ (b + t)) := by
  dsimp only
  set h_max := H.max' ⟨0, h0⟩
  have hh_pos : 1 ≤ h_max := one_le_max'_of_two_le_card h0 hcard
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨q, a, 2 * h_max, hq, dvd_rfl, Nat.ModEq.rfl, le_rfl, fun h hh ↦ ?_, by simp⟩
    have hah_mod : a + h ≡ a [MOD q] := by
      have hh0 : h ≡ 0 [MOD q] := by simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd (hdvd h hh)]
      calc a + h
          ≡ a + 0 [MOD q] := Nat.ModEq.add_left a hh0
        _ = a := Nat.add_zero a
    exact coprime_of_modEq hah_mod hcop
  | @insert t₀ T ht₀_notMem ih =>
    intro hT_sub
    have ht₀_sdiff : t₀ ∈ Finset.Ioo 0 h_max \ H := hT_sub (Finset.mem_insert_self t₀ T)
    obtain ⟨ht₀_Ioo, ht₀_notH⟩ := Finset.mem_sdiff.mp ht₀_sdiff
    obtain ⟨_, ht₀_lt⟩ := Finset.mem_Ioo.mp ht₀_Ioo
    obtain ⟨W, b, P, hW, hqW, hba, hP_ge, hcopW, hsieve⟩ :=
      ih ((Finset.subset_insert t₀ T).trans hT_sub)
    obtain ⟨p₀, hp₀_ge, hp₀⟩ := Nat.exists_infinite_primes (max P (W + 1))
    have hP_le_p₀ : P ≤ p₀ := (le_max_left P (W + 1)).trans hp₀_ge
    have hW_lt_p₀ : W < p₀ := (le_max_right P (W + 1)).trans hp₀_ge
    have hp₀_not_W : ¬ p₀ ∣ W := fun hd ↦ (Nat.le_of_dvd hW hd).not_gt hW_lt_p₀
    have hWp₀ : W.Coprime p₀ := (hp₀.coprime_iff_not_dvd.mpr hp₀_not_W).symm
    have hhmax_lt_p₀ : h_max < p₀ := by omega
    let crt := Nat.chineseRemainder hWp₀ b (p₀ - t₀)
    have hp₀_bt₀ : p₀ ∣ crt.val + t₀ := by
      have hsum : (p₀ - t₀) + t₀ = p₀ := by omega
      have hmod : crt.val + t₀ ≡ 0 [MOD p₀] := by
        calc crt.val + t₀
            ≡ (p₀ - t₀) + t₀ [MOD p₀] := crt.prop.2.add_right t₀
          _ = p₀ := hsum
          _ ≡ 0 [MOD p₀] := by simp [Nat.ModEq]
      exact Nat.dvd_of_mod_eq_zero hmod
    refine ⟨W * p₀, crt.val, p₀ + 1, Nat.mul_pos hW hp₀.pos, dvd_mul_of_dvd_left hqW p₀,
      (crt.prop.1.of_dvd hqW).trans hba, by omega, fun h hh ↦ Nat.Coprime.mul_right ?_ ?_,
      fun t ht ↦ ?_⟩
    · exact coprime_of_modEq (crt.prop.1.add_right h) (hcopW h hh)
    · rw [Nat.coprime_comm, hp₀.coprime_iff_not_dvd]
      intro hp₀_bh
      exact not_dvd_add_and_dvd_add_of_le hhmax_lt_p₀ (H.le_max' h hh) ht₀_lt.le
        (fun h_eq ↦ ht₀_notH (h_eq ▸ hh)) hp₀_bh hp₀_bt₀
    · rcases Finset.mem_insert.mp ht with rfl | htT
      · exact ⟨p₀, hp₀, Nat.lt_succ_self p₀, dvd_mul_left p₀ W, hp₀_bt₀⟩
      · obtain ⟨p, hp, hp_lt_P, hpW, hp_bt⟩ := hsieve t htT
        exact ⟨p, hp, hp_lt_P.trans (Nat.lt_succ_of_le hP_le_p₀), dvd_mul_of_dvd_left hpW p₀,
          dvd_of_modEq_of_dvd (crt.prop.1.add_right t) hpW hp_bt⟩

/-- **Banks–Freiberg–Turnage-Butterbaugh intermediate-composite sieving modulus**: given a coprime
residue class $a \pmod q$ ($q \ge 1$) and a finite set $H \subseteq \mathbb{N}$ of multiples of
$q$ with $0 \in H$ and $|H| \ge 2$, there exist $W_0 \ge 1$, $b_0 \in \mathbb{N}$, and $P_{\max}
\in \mathbb{N}$ such that $q \mid W_0$, $b_0 \equiv a \pmod q$, $\gcd(b_0 + h, W_0) = 1$ for all
$h \in H$, and whenever $x \ge P_{\max}$ satisfies $x \equiv b_0 \pmod{W_0}$, every prime $y \in
[x, x + \max H]$ satisfies $y - x \in H$. -/
theorem exists_bftb_composite_sieve_modulus {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q)
    {H : Finset ℕ} (h0 : 0 ∈ H) (hcard : 2 ≤ H.card) (hdvd : ∀ h ∈ H, q ∣ h) :
    ∃ W₀ b₀ P_max : ℕ, 1 ≤ W₀ ∧ q ∣ W₀ ∧ b₀ ≡ a [MOD q] ∧
      (∀ h ∈ H, (b₀ + h).Coprime W₀) ∧
      ∀ {x y : ℕ}, P_max ≤ x → x ≡ b₀ [MOD W₀] →
        y ∈ Finset.Icc x (x + H.max' ⟨0, h0⟩) → y.Prime → y - x ∈ H := by
  let h_max := H.max' ⟨0, h0⟩
  let T_comp := Finset.Ioo 0 h_max \ H
  obtain ⟨W₀, b₀, P_max, hW₀, hqW₀, hb₀a, _, hcopW₀, hsieve⟩ :=
    exists_composite_sieve_on_finset hq hcop h0 hcard hdvd T_comp Finset.Subset.rfl
  refine ⟨W₀, b₀, P_max, hW₀, hqW₀, hb₀a, hcopW₀, fun {x y} hx hx_mod hy_Icc hy_pr ↦ ?_⟩
  obtain ⟨hxy, hy_le⟩ := Finset.mem_Icc.mp hy_Icc
  set t := y - x
  have hy_eq : y = x + t := by omega
  rcases eq_or_ne t 0 with ht0 | ht_ne0
  · rwa [ht0]
  · rcases eq_or_ne t h_max with hth | ht_neh
    · rw [hth]; exact H.max'_mem ⟨0, h0⟩
    · by_contra ht_notH
      have ht_mem : t ∈ T_comp :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ht_notH⟩
      obtain ⟨p, hp, hp_lt, hpW₀, hp_bt⟩ := hsieve t ht_mem
      have hp_y : p ∣ y :=
        hy_eq ▸ dvd_of_modEq_of_dvd (hx_mod.add_right t) hpW₀ hp_bt
      have hp_eq_y : p = y := ((hy_pr.dvd_iff_eq hp.ne_one).mp hp_y).symm
      omega

/-! ### 6. Concrete evaluation and non-vacuity witnesses -/

/-- Explicit interval progression count: in $[2, 10)$, the integers $n \equiv 1 \pmod 3$ are $4$
and $7$ (`card = 2`), with approximation error $|2 - 8/3| = 2/3 \le 2$. -/
theorem card_Ico_two_ten_modEq_one_mod_three :
    ((Finset.Ico 2 10).filter (fun n ↦ n ≡ 1 [MOD 3])).card = 2 ∧
      |(((Finset.Ico 2 10).filter (fun n ↦ n ≡ 1 [MOD 3])).card : ℝ) -
        ((10 - 2 : ℕ) : ℝ) / (3 : ℝ)| = 2 / 3 := by
  have hcard : ((Finset.Ico 2 10).filter (fun n ↦ n ≡ 1 [MOD 3])).card = 2 := by decide
  refine ⟨hcard, ?_⟩
  rw [hcard]
  norm_num

/-- Explicit admissible $4$-multiple shift tuple:
$\{0, 8, 24\} = \{4(5 - 5), 4(7 - 5), 4(11 - 5)\}$ has cardinality $3$, contains $0$, consists of
multiples of $4$, and is prime-admissible. -/
theorem isPrimeAdmissible_zero_eight_twentyfour :
    ({0, 8, 24} : Finset ℕ).card = 3 ∧
      ({0, 8, 24} : Finset ℕ).IsPrimeAdmissible ∧
      0 ∈ ({0, 8, 24} : Finset ℕ) ∧
      ∀ h ∈ ({0, 8, 24} : Finset ℕ), 4 ∣ h := by
  decide

/-- Explicit $W$-trick non-vacuity witness on $H = \{0, 8, 24\}$, $W_0 = 4$, $b_0 = 1$, and
$B_0 = 9$. -/
theorem exists_wtrick_lift_zero_eight_twentyfour :
    ∃ W ν₀ : ℕ, 2 ≤ W ∧ 4 ∣ W ∧ (∀ p : ℕ, p.Prime → p ≤ 9 → p ∣ W) ∧
      ν₀ ≡ 1 [MOD 4] ∧ ∀ h ∈ ({0, 8, 24} : Finset ℕ), (ν₀ + h).Coprime W :=
  exists_wtrick_modulus_and_residue isPrimeAdmissible_zero_eight_twentyfour.2.1
    (by decide : 1 ≤ 4) (by decide : ∀ h ∈ ({0, 8, 24} : Finset ℕ), (1 + h).Coprime 4)
    (by decide : 9 ≤ 9) (by decide : 4 ≤ 9)

/-- Explicit divisor-tuple CRT non-vacuity witness on `Nat.selbergSupportFinset 2 30 12` for
$v_1 = ![1, 7]$, $v_2 = ![11, 1]$, shifts $h = ![0, 2]$, cutoff $B_0 = 5$, and external shift
$h_{\mathrm{ext}} = 4$. -/
theorem exists_crossCoprime_crt_residue_two_thirty_twelve :
    ∃ c : ℕ, c < 30 * 77 ∧
      (∀ n : ℕ, (n ≡ 7 [MOD 30] ∧ 7 ∣ (n + 2) ∧ 11 ∣ n) ↔ n ≡ c [MOD 30 * 77]) ∧
      (c + 4).Coprime (30 * 77) := by
  let v₁ : Fin 2 → ℕ := ![1, 7]
  let v₂ : Fin 2 → ℕ := ![11, 1]
  let h : Fin 2 → ℕ := ![0, 2]
  have hv₁ : v₁ ∈ selbergSupportFinset 2 30 12 := by
    rw [mem_selbergSupportFinset_iff, Fin.prod_univ_two]
    exact ⟨by decide, (by decide : Nat.Prime 7).squarefree, by decide⟩
  have hv₂ : v₂ ∈ selbergSupportFinset 2 30 12 := by
    rw [mem_selbergSupportFinset_iff, Fin.prod_univ_two]
    exact ⟨by decide, (by decide : Nat.Prime 11).squarefree, by decide⟩
  have hinj : Function.Injective h := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [h] at hij ⊢
  have hlt : ∀ i : Fin 2, h i < 5 := by
    intro i; fin_cases i <;> decide
  have hW_pr : ∀ p : ℕ, p.Prime → p ≤ 5 → p ∣ 30 := by
    intro p hp hle
    have : p = 2 ∨ p = 3 ∨ p = 5 := by
      have := hp.two_le
      have hnot4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
      omega
    rcases this with rfl | rfl | rfl <;> decide
  have hcross : ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) := by
    intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  obtain ⟨c, hc_lt, hc_iff, hc_ext⟩ :=
    exists_crossCoprime_crt_residue (ν₀ := 7) (by decide : 1 ≤ 30) hinj hlt hW_pr hv₁ hv₂ hcross
  have hprod : (∏ i : Fin 2, Nat.lcm (v₁ i) (v₂ i)) = 77 := by
    rw [Fin.prod_univ_two]; decide
  rw [hprod] at hc_lt hc_iff hc_ext
  refine ⟨c, hc_lt, fun n ↦ ?_, hc_ext (by decide : 4 < 5)
    (fun i ↦ by fin_cases i <;> decide) (by decide : (7 + 4).Coprime 30)⟩
  rw [← hc_iff n, Fin.forall_fin_two]
  simp only [v₁, v₂, h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.add_zero, one_dvd, true_and, and_true]
  tauto

end Nat
