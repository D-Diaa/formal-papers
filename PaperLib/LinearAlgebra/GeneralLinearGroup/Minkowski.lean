module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Int

/-!
# Minkowski's Congruence Kernel Theorem for Integral General Linear Groups

This module develops the reduction-modulo-$m$ homomorphism on integral matrix general linear groups
$\mathrm{GL}_n(\mathbb{Z})$, its principal congruence subgroup kernels, and Minkowski's classical
theorem (1887) that principal congruence subgroups of level $m \ge 3$ are torsion-free, together
with the resulting faithful-reduction embeddings for finite subgroups of $\mathrm{GL}_n(\mathbb{Z})$
and sharpness witnesses at level $m = 2$:

1. **Reduction modulo $m$ and principal congruence subgroups**:
   - `Matrix.GeneralLinearGroup.modHom`: the group homomorphism
     $\mathrm{GL}_n(\mathbb{Z}) \to \mathrm{GL}_n(\mathbb{Z}/m\mathbb{Z})$ obtained by entrywise
     reduction along the canonical ring homomorphism $\mathbb{Z} \to \mathbb{Z}/m\mathbb{Z}$.
   - `Matrix.GeneralLinearGroup.principalCongruenceSubgroup`: the normal subgroup
     $\Gamma_n(m) = \ker(\mathrm{modHom}\; n\; m) \trianglelefteq \mathrm{GL}_n(\mathbb{Z})$,
     with finite index for $m \ne 0$, entrywise congruence and divisibility characterizations
     (`mem_principalCongruenceSubgroup_iff_modEq`,
     `mem_principalCongruenceSubgroup_iff_dvd_sub`), boundary values at $m = 0$ and $m = 1$, and
     antitonicity under divisibility (`principalCongruenceSubgroup_le_of_dvd`).
2. **Minkowski's congruence kernel theorem**:
   - `Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one`,
     `Matrix.GeneralLinearGroup.not_isOfFinOrder_of_mem_principalCongruenceSubgroup`, and
     `Matrix.GeneralLinearGroup.isMulTorsionFree_principalCongruenceSubgroup`: for every finite
     index type $n$ and every $m \ge 3$, $\Gamma_n(m)$ contains no nontrivial element of finite
     order, hence is torsion-free (`IsMulTorsionFree`).
3. **Faithful reduction of finite subgroups of $\mathrm{GL}_n(\mathbb{Z})$**:
   - `Matrix.GeneralLinearGroup.inf_principalCongruenceSubgroup_eq_bot_of_finite`,
     `Matrix.GeneralLinearGroup.injective_modHom_restrict_of_finite`,
     `Matrix.GeneralLinearGroup.mulEquivMapModHomOfFinite`, and
     `Matrix.GeneralLinearGroup.natCard_dvd_natCard_zmod_of_finite`: for every finite subgroup
     $H \le \mathrm{GL}_n(\mathbb{Z})$ and every $m \ge 3$, reduction modulo $m$ restricts to an
     injective group homomorphism $H \hookrightarrow \mathrm{GL}_n(\mathbb{Z}/m\mathbb{Z})$,
     inducing $H \simeq^* \mathrm{modHom}(H)$ and
     $|H| \mid |\mathrm{GL}_n(\mathbb{Z}/m\mathbb{Z})|$.
   - Specializations to odd primes $p$ (`injective_modHom_restrict_of_odd_prime`,
     `mulEquivMapModHomOfOddPrime`) and to level $m = 4$
     (`injective_modHom_four_restrict_of_finite`, `mulEquivMapModHomFourOfFinite`).
4. **Sharpness at $m = 2$ and nontrivial witnesses**:
   - At $m = 2$, $-I_n \in \Gamma_n(2)$ has order $2$ whenever $n$ is nonempty, proving
     `¬ IsMulTorsionFree ↥(principalCongruenceSubgroup n 2)` and in particular
     `¬ IsMulTorsionFree ↥(principalCongruenceSubgroup (Fin 1) 2)`.
   - The finite sign subgroup `Matrix.GeneralLinearGroup.signSubgroup n` ($\{\pm I_n\}$) on `Fin 2`
     embeds injectively modulo $3$ and modulo $4$ while failing injectivity modulo $2$.

## Main declarations

- `Matrix.GeneralLinearGroup.modHom`: reduction-modulo-$m$ homomorphism
  `GeneralLinearGroup n ℤ →* GeneralLinearGroup n (ZMod m)`.
- `Matrix.GeneralLinearGroup.principalCongruenceSubgroup`: the level-$m$ principal congruence
  subgroup $\Gamma_n(m) \trianglelefteq \mathrm{GL}_n(\mathbb{Z})$.
- `Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one`,
  `Matrix.GeneralLinearGroup.not_isOfFinOrder_of_mem_principalCongruenceSubgroup`,
  `Matrix.GeneralLinearGroup.isMulTorsionFree_principalCongruenceSubgroup`: Minkowski's congruence
  kernel theorem for $m \ge 3$.
- `Matrix.GeneralLinearGroup.inf_principalCongruenceSubgroup_eq_bot_of_finite`,
  `Matrix.GeneralLinearGroup.injective_modHom_restrict_of_finite`,
  `Matrix.GeneralLinearGroup.mulEquivMapModHomOfFinite`,
  `Matrix.GeneralLinearGroup.natCard_dvd_natCard_zmod_of_finite`,
  `Matrix.GeneralLinearGroup.injective_modHom_restrict_of_odd_prime`,
  `Matrix.GeneralLinearGroup.mulEquivMapModHomOfOddPrime`,
  `Matrix.GeneralLinearGroup.injective_modHom_four_restrict_of_finite`,
  `Matrix.GeneralLinearGroup.mulEquivMapModHomFourOfFinite`: faithful reduction of finite subgroups
  of $\mathrm{GL}_n(\mathbb{Z})$ modulo $m \ge 3$, odd primes $p$, and $4$.
- `Matrix.GeneralLinearGroup.not_isMulTorsionFree_principalCongruenceSubgroup_two`,
  `Matrix.GeneralLinearGroup.not_isMulTorsionFree_principalCongruenceSubgroup_finOne_two`,
  `Matrix.GeneralLinearGroup.signSubgroup`,
  `Matrix.GeneralLinearGroup.injective_modHom_three_signSubgroup_finTwo`,
  `Matrix.GeneralLinearGroup.injective_modHom_four_signSubgroup_finTwo`,
  `Matrix.GeneralLinearGroup.not_injective_modHom_two_signSubgroup_finTwo`: sharpness at $m = 2$
  and nontrivial positive and negative finite-subgroup witnesses.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

/-! ### 1. Reduction Modulo `m` and Principal Congruence Subgroups -/

section CongruenceSubgroup

variable (n : Type*) [DecidableEq n] [Fintype n]

/-- Entrywise reduction modulo `m` as a group homomorphism from `GL n ℤ` to `GL n (ZMod m)`. -/
def modHom (m : ℕ) : GeneralLinearGroup n ℤ →* GeneralLinearGroup n (ZMod m) :=
  map (Int.castRingHom (ZMod m))

lemma modHom_def (m : ℕ) : modHom n m = map (Int.castRingHom (ZMod m)) := rfl

@[simp, grind =]
lemma modHom_apply (m : ℕ) (g : GeneralLinearGroup n ℤ) (i j : n) :
    modHom n m g i j = ((g i j : ℤ) : ZMod m) := rfl

lemma coe_modHom (m : ℕ) (g : GeneralLinearGroup n ℤ) :
    (modHom n m g : Matrix n n (ZMod m)) = (g : Matrix n n ℤ).map (Int.castRingHom (ZMod m)) :=
  rfl

/-- Reduction modulo `0` is injective on `GL n ℤ`, since `ZMod 0 = ℤ`. -/
theorem modHom_zero_injective : Function.Injective (modHom n 0) := by
  intro g h hgh
  apply ext
  intro i j
  have hij := congrArg (fun x : GeneralLinearGroup n (ZMod 0) ↦ x i j) hgh
  simpa [modHom_apply] using hij

/-- The level-`m` principal congruence subgroup of `GL n ℤ`, defined as the kernel of entrywise
reduction modulo `m`. -/
def principalCongruenceSubgroup (m : ℕ) : Subgroup (GeneralLinearGroup n ℤ) :=
  (modHom n m).ker

lemma principalCongruenceSubgroup_def (m : ℕ) :
    principalCongruenceSubgroup n m = (modHom n m).ker := rfl

/-- Every principal congruence subgroup is normal in `GL n ℤ`. -/
instance instNormalPrincipalCongruenceSubgroup (m : ℕ) :
    (principalCongruenceSubgroup n m).Normal :=
  (modHom n m).normal_ker

/-- For `m ≠ 0`, the level-`m` principal congruence subgroup has finite index in `GL n ℤ`. -/
instance instFiniteIndexPrincipalCongruenceSubgroup (m : ℕ) [NeZero m] :
    (principalCongruenceSubgroup n m).FiniteIndex :=
  Subgroup.finiteIndex_ker (modHom n m)

variable {n}

@[simp, grind =]
lemma mem_principalCongruenceSubgroup_iff {m : ℕ} {g : GeneralLinearGroup n ℤ} :
    g ∈ principalCongruenceSubgroup n m ↔ modHom n m g = 1 :=
  Iff.rfl

/-- An integral invertible matrix lies in the level-`m` principal congruence subgroup iff each
entry reduces to the corresponding entry of the identity matrix in `ZMod m`. -/
theorem mem_principalCongruenceSubgroup_iff_entry {m : ℕ} {g : GeneralLinearGroup n ℤ} :
    g ∈ principalCongruenceSubgroup n m ↔
      ∀ i j : n, ((g : Matrix n n ℤ) i j : ZMod m) = ((1 : Matrix n n ℤ) i j : ZMod m) := by
  rw [mem_principalCongruenceSubgroup_iff, ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  change ((g : Matrix n n ℤ) i j : ZMod m) = (1 : Matrix n n (ZMod m)) i j ↔ _
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- An integral invertible matrix lies in the level-`m` principal congruence subgroup iff `(m : ℤ)`
divides every entry of `g - 1`. -/
theorem mem_principalCongruenceSubgroup_iff_dvd_sub {m : ℕ} {g : GeneralLinearGroup n ℤ} :
    g ∈ principalCongruenceSubgroup n m ↔
      ∀ i j : n, (m : ℤ) ∣ (g : Matrix n n ℤ) i j - (1 : Matrix n n ℤ) i j := by
  rw [mem_principalCongruenceSubgroup_iff_entry]
  refine forall₂_congr fun i j ↦ ?_
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]

/-- An integral invertible matrix lies in the level-`m` principal congruence subgroup iff every
entry is congruent to the corresponding entry of the identity matrix modulo `m`. -/
theorem mem_principalCongruenceSubgroup_iff_modEq {m : ℕ} {g : GeneralLinearGroup n ℤ} :
    g ∈ principalCongruenceSubgroup n m ↔
      ∀ i j : n, (g : Matrix n n ℤ) i j ≡ (1 : Matrix n n ℤ) i j [ZMOD (m : ℤ)] := by
  rw [mem_principalCongruenceSubgroup_iff_entry]
  refine forall₂_congr fun i j ↦ ?_
  exact ZMod.intCast_eq_intCast_iff _ _ _

/-- The level-`0` principal congruence subgroup is trivial. -/
@[simp]
theorem principalCongruenceSubgroup_zero :
    principalCongruenceSubgroup n 0 = ⊥ := by
  ext g
  rw [mem_principalCongruenceSubgroup_iff, Subgroup.mem_bot, ← map_one (modHom n 0),
    (modHom_zero_injective n).eq_iff]

/-- The level-`1` principal congruence subgroup is the full group `GL n ℤ`. -/
@[simp]
theorem principalCongruenceSubgroup_one :
    principalCongruenceSubgroup n 1 = ⊤ := by
  ext g
  simp [mem_principalCongruenceSubgroup_iff,
    Subsingleton.elim _ (1 : GeneralLinearGroup n (ZMod 1))]

/-- Principal congruence subgroups are antitone with respect to divisibility of the level. -/
theorem principalCongruenceSubgroup_le_of_dvd {d m : ℕ} (hdm : d ∣ m) :
    principalCongruenceSubgroup n m ≤ principalCongruenceSubgroup n d := by
  intro g hg
  rw [mem_principalCongruenceSubgroup_iff_dvd_sub] at hg ⊢
  intro i j
  exact dvd_trans (Int.ofNat_dvd.mpr hdm) (hg i j)

end CongruenceSubgroup

/-! ### 2. Minkowski's Congruence Kernel Theorem -/

section MinkowskiTheorem

/-- Every natural number `m ≥ 3` is divisible by a prime power `q ^ r ≥ 3` (either `4 ∣ m` or an
odd prime `q ∣ m`). -/
private lemma exists_prime_pow_dvd_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ q r : ℕ, q.Prime ∧ 3 ≤ q ^ r ∧ q ^ r ∣ m := by
  by_cases h4 : 4 ∣ m
  · exact ⟨2, 2, Nat.prime_two, by decide, h4⟩
  · by_cases h2 : 2 ∣ m
    · obtain ⟨t, rfl⟩ := h2
      have ht_ne_one : t ≠ 1 := by omega
      obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht_ne_one
      have hq2 : q ≠ 2 := by
        intro hq2
        subst hq2
        obtain ⟨s, rfl⟩ := hqt
        exact h4 ⟨s, by ring⟩
      have hq3 : 3 ≤ q := by
        have := hq.two_le
        omega
      exact ⟨q, 1, hq, by simpa using hq3, by simpa using dvd_mul_of_dvd_right hqt 2⟩
    · have hm1 : m ≠ 1 := by omega
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
      have hq2 : q ≠ 2 := by
        intro hq2
        subst hq2
        exact h2 hqm
      have hq3 : 3 ≤ q := by
        have := hq.two_le
        omega
      exact ⟨q, 1, hq, by simpa using hq3, by simpa using hqm⟩

/-- Given a nonzero integer matrix `A` whose entries are all divisible by `q ^ r` for a prime `q`,
extract the largest exponent `k ≥ r` such that `q ^ k` divides every entry of `A`, yielding
`A = q ^ k • B` with some entry of `B` indivisible by `q`. -/
private lemma exists_max_prime_pow_factor {n : Type*} {q r : ℕ} (hq : q.Prime) {A : Matrix n n ℤ}
    (hA_ne : A ≠ 0) (hr_dvd : ∀ i j : n, (q : ℤ) ^ r ∣ A i j) :
    ∃ (k : ℕ) (B : Matrix n n ℤ) (i₁ j₁ : n),
      r ≤ k ∧ A = (q : ℤ) ^ k • B ∧ ¬ ((q : ℤ) ∣ B i₁ j₁) := by
  have hex_ne : ∃ i j : n, A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA_ne (Matrix.ext hall)
  obtain ⟨i₀, j₀, hA₀⟩ := hex_ne
  have hbound : ∀ t : ℕ, (∀ i j : n, (q : ℤ) ^ t ∣ A i j) → t ≤ (A i₀ j₀).natAbs := by
    intro t ht
    have hdvd_nat : q ^ t ∣ (A i₀ j₀).natAbs := by
      have h1 : ((q ^ t : ℕ) : ℤ) ∣ A i₀ j₀ := by simpa [Nat.cast_pow] using ht i₀ j₀
      exact Int.ofNat_dvd_left.mp h1
    have hpos : 0 < (A i₀ j₀).natAbs := Int.natAbs_pos.mpr hA₀
    have hle1 : q ^ t ≤ (A i₀ j₀).natAbs := Nat.le_of_dvd hpos hdvd_nat
    have hle2 : 2 ^ t ≤ q ^ t := Nat.pow_le_pow_left hq.two_le t
    have hlt : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  classical
  let P : ℕ → Prop := fun t ↦ ∀ i j : n, (q : ℤ) ^ t ∣ A i j
  let N : ℕ := (A i₀ j₀).natAbs
  let k : ℕ := Nat.findGreatest P N
  have hr_le_N : r ≤ N := hbound r hr_dvd
  have hr_le_k : r ≤ k := Nat.le_findGreatest hr_le_N hr_dvd
  have hk_dvd : P k := Nat.findGreatest_spec (Nat.zero_le N) (by simp [P])
  have hk_not_succ : ¬ P (k + 1) := by
    intro hk1
    have hk1_le : k + 1 ≤ N := hbound (k + 1) hk1
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hk1_le hk1
  let B : Matrix n n ℤ := Matrix.of fun i j ↦ A i j / (q : ℤ) ^ k
  have hAB : A = (q : ℤ) ^ k • B := by
    ext i j
    simp [B, Int.mul_ediv_cancel' (hk_dvd i j)]
  have hex_not_dvd : ∃ i j : n, ¬ ((q : ℤ) ∣ B i j) := by
    by_contra hall
    push Not at hall
    apply hk_not_succ
    intro i j
    obtain ⟨c, hc⟩ := hall i j
    refine ⟨c, ?_⟩
    have hAij : A i j = (q : ℤ) ^ k * B i j := by
      simpa using congrArg (fun M : Matrix n n ℤ ↦ M i j) hAB
    rw [hAij, hc, pow_succ]
    ring
  obtain ⟨i₁, j₁, hB_ndvd⟩ := hex_not_dvd
  exact ⟨k, B, i₁, j₁, hr_le_k, hAB, hB_ndvd⟩

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- Core prime-power, prime-order step of Minkowski's theorem: no nontrivial element of prime order
`p` lies in `principalCongruenceSubgroup n (q ^ r)` when `q` is prime and `3 ≤ q ^ r`. -/
private lemma eq_one_of_mem_prime_pow_of_pow_prime_eq_one {q r p : ℕ}
    (hq : q.Prime) (hqr : 3 ≤ q ^ r) (hp : p.Prime) {g : GeneralLinearGroup n ℤ}
    (hg : g ∈ principalCongruenceSubgroup n (q ^ r)) (hgp : g ^ p = 1) : g = 1 := by
  by_contra hg1
  set A : Matrix n n ℤ := (g : Matrix n n ℤ) - 1
  have hA_ne : A ≠ 0 := by
    intro h0
    apply hg1
    apply ext
    intro i j
    have hij := congrArg (fun M : Matrix n n ℤ ↦ M i j) h0
    simpa [A, sub_eq_zero] using hij
  have hr_dvd : ∀ i j : n, (q : ℤ) ^ r ∣ A i j := by
    rw [mem_principalCongruenceSubgroup_iff_dvd_sub] at hg
    intro i j
    simpa [A, Nat.cast_pow] using hg i j
  obtain ⟨k, B, i₁, j₁, hr_le_k, hAB, hB_ndvd⟩ := exists_max_prime_pow_factor hq hA_ne hr_dvd
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    norm_num at hqr
  have hk_pos : 1 ≤ k := le_trans hr_pos hr_le_k
  have hg_eq : (g : Matrix n n ℤ) = A + 1 := by
    simp [A]
  have hpow : (A + 1) ^ p = 1 := by
    rw [← hg_eq]
    have hval : ((g ^ p : GeneralLinearGroup n ℤ) : Matrix n n ℤ) = 1 := by
      rw [hgp, coe_one]
    simpa [Units.val_pow_eq_pow_val] using hval
  have hbin : (A + 1) ^ p =
      ∑ j ∈ Finset.range (p + 1), ((p.choose j : ℕ) : ℤ) • A ^ j := by
    rw [(Commute.one_right A).add_pow p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, zsmul_eq_mul, Int.cast_natCast, Nat.cast_commute (p.choose j) (A ^ j)]
  have hsum_zero :
      ((p : ℤ) * (q : ℤ) ^ k) • B +
        ∑ j ∈ Finset.Ico 2 (p + 1),
          (((p.choose j : ℕ) : ℤ) * (q : ℤ) ^ (j * k)) • B ^ j = 0 := by
    have hsplit : ∑ j ∈ Finset.range (p + 1), ((p.choose j : ℕ) : ℤ) • A ^ j =
        1 + (p : ℤ) • A + ∑ j ∈ Finset.Ico 2 (p + 1), ((p.choose j : ℕ) : ℤ) • A ^ j := by
      have hp2 : 2 ≤ p := hp.two_le
      rw [← Nat.Ico_zero_eq_range]
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : 0 < p + 1),
        Finset.sum_insert (by simp), zero_add]
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : 1 < p + 1),
        Finset.sum_insert (by simp)]
      simp [Nat.choose_zero_right, Nat.choose_one_right, add_assoc]
    have h1 : 1 + (p : ℤ) • A +
        ∑ j ∈ Finset.Ico 2 (p + 1), ((p.choose j : ℕ) : ℤ) • A ^ j = 1 := by
      rw [← hsplit, ← hbin, hpow]
    have h2 : (p : ℤ) • A +
        ∑ j ∈ Finset.Ico 2 (p + 1), ((p.choose j : ℕ) : ℤ) • A ^ j = 0 := by
      have h1' : 1 + ((p : ℤ) • A +
          ∑ j ∈ Finset.Ico 2 (p + 1), ((p.choose j : ℕ) : ℤ) • A ^ j) = 1 + 0 := by
        simpa [add_assoc] using h1
      exact add_left_cancel h1'
    have hterm1 : (p : ℤ) • A = ((p : ℤ) * (q : ℤ) ^ k) • B := by
      rw [hAB, smul_smul]
    have htail : ∑ j ∈ Finset.Ico 2 (p + 1), ((p.choose j : ℕ) : ℤ) • A ^ j =
        ∑ j ∈ Finset.Ico 2 (p + 1),
          (((p.choose j : ℕ) : ℤ) * (q : ℤ) ^ (j * k)) • B ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hAB, smul_pow, smul_smul, ← pow_mul, mul_comm k j]
    rw [hterm1, htail] at h2
    exact h2
  have hentry :
      (p : ℤ) * (q : ℤ) ^ k * B i₁ j₁ +
        ∑ j ∈ Finset.Ico 2 (p + 1),
          ((p.choose j : ℕ) : ℤ) * (q : ℤ) ^ (j * k) * (B ^ j) i₁ j₁ = 0 := by
    have h0 := congrArg (fun M : Matrix n n ℤ ↦ M i₁ j₁) hsum_zero
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at h0
    exact h0
  have hq_ne_zero : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  by_cases hpq : p = q
  · subst hpq
    have htail_dvd : (p : ℤ) ^ (k + 2) ∣
        ∑ j ∈ Finset.Ico 2 (p + 1),
          ((p.choose j : ℕ) : ℤ) * (p : ℤ) ^ (j * k) * (B ^ j) i₁ j₁ := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      have hj2 : 2 ≤ j := hj.1
      have hjp : j ≤ p := Nat.lt_succ_iff.mp hj.2
      by_cases hjeq : j = p
      · rw [hjeq]
        have hexp : k + 2 ≤ p * k := by
          by_cases hp2 : p = 2
          · subst hp2
            have hr2 : 2 ≤ r := by
              by_contra hr1
              have hr_eq : r = 1 := by omega
              subst hr_eq
              norm_num at hqr
            omega
          · have hp3 : 3 ≤ p := by
              have := hp.two_le
              omega
            nlinarith
        have hdvd_pow : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) ^ (p * k) := pow_dvd_pow (p : ℤ) hexp
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_pow _) _
      · have hjlt : j < p := lt_of_le_of_ne hjp hjeq
        have hchoose : (p : ℤ) ∣ ((p.choose j : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) hjlt)
        have hexp : k + 1 ≤ j * k := by nlinarith
        have hpow_dvd : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (j * k) := pow_dvd_pow (p : ℤ) hexp
        have hmul : (p : ℤ) ^ (k + 2) ∣ ((p.choose j : ℕ) : ℤ) * (p : ℤ) ^ (j * k) := by
          have hpow_eq : (p : ℤ) ^ (k + 2) = (p : ℤ) * (p : ℤ) ^ (k + 1) := by
            rw [← pow_succ']
          rw [hpow_eq]
          exact mul_dvd_mul hchoose hpow_dvd
        exact dvd_mul_of_dvd_left hmul _
    have hlead_dvd : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) * (p : ℤ) ^ k * B i₁ j₁ := by
      have heq : (p : ℤ) * (p : ℤ) ^ k * B i₁ j₁ =
          -(∑ j ∈ Finset.Ico 2 (p + 1),
            ((p.choose j : ℕ) : ℤ) * (p : ℤ) ^ (j * k) * (B ^ j) i₁ j₁) := by
        linarith
      rw [heq]
      exact dvd_neg.mpr htail_dvd
    have hcancel : (p : ℤ) ^ (k + 1) * (p : ℤ) ∣ (p : ℤ) ^ (k + 1) * B i₁ j₁ := by
      have h1 : (p : ℤ) ^ (k + 2) = (p : ℤ) ^ (k + 1) * (p : ℤ) := by rw [pow_succ]
      have h2 : (p : ℤ) * (p : ℤ) ^ k * B i₁ j₁ = (p : ℤ) ^ (k + 1) * B i₁ j₁ := by
        rw [pow_succ']
      rwa [h1, h2] at hlead_dvd
    exact hB_ndvd ((mul_dvd_mul_iff_left (pow_ne_zero (k + 1) hq_ne_zero)).mp hcancel)
  · have htail_dvd : (q : ℤ) ^ (k + 1) ∣
        ∑ j ∈ Finset.Ico 2 (p + 1),
          ((p.choose j : ℕ) : ℤ) * (q : ℤ) ^ (j * k) * (B ^ j) i₁ j₁ := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      have hexp : k + 1 ≤ j * k := by nlinarith
      have hdvd_pow : (q : ℤ) ^ (k + 1) ∣ (q : ℤ) ^ (j * k) := pow_dvd_pow (q : ℤ) hexp
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_pow _) _
    have hlead_dvd : (q : ℤ) ^ (k + 1) ∣ (p : ℤ) * (q : ℤ) ^ k * B i₁ j₁ := by
      have heq : (p : ℤ) * (q : ℤ) ^ k * B i₁ j₁ =
          -(∑ j ∈ Finset.Ico 2 (p + 1),
            ((p.choose j : ℕ) : ℤ) * (q : ℤ) ^ (j * k) * (B ^ j) i₁ j₁) := by
        linarith
      rw [heq]
      exact dvd_neg.mpr htail_dvd
    have hcancel : (q : ℤ) ^ k * (q : ℤ) ∣ (q : ℤ) ^ k * ((p : ℤ) * B i₁ j₁) := by
      have h1 : (q : ℤ) ^ (k + 1) = (q : ℤ) ^ k * (q : ℤ) := by rw [pow_succ]
      have h2 : (p : ℤ) * (q : ℤ) ^ k * B i₁ j₁ = (q : ℤ) ^ k * ((p : ℤ) * B i₁ j₁) := by ring
      rwa [h1, h2] at hlead_dvd
    have hq_dvd_prod : (q : ℤ) ∣ (p : ℤ) * B i₁ j₁ :=
      (mul_dvd_mul_iff_left (pow_ne_zero k hq_ne_zero)).mp hcancel
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hq_int_prime.dvd_or_dvd hq_dvd_prod with hqp | hqB
    · have hqp_nat : q ∣ p := Int.ofNat_dvd.mp hqp
      have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_nat
      exact hpq hqp_eq.symm
    · exact hB_ndvd hqB

/-- **Minkowski's congruence kernel theorem (elementwise form)**: for every finite index type `n`
and every modulus `m ≥ 3`, any element `g ∈ principalCongruenceSubgroup n m` satisfying `g ^ k = 1`
with `k ≠ 0` must equal `1`. -/
theorem eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one {m k : ℕ} (hm : 3 ≤ m)
    {g : GeneralLinearGroup n ℤ} (hg : g ∈ principalCongruenceSubgroup n m)
    (hk : k ≠ 0) (hgk : g ^ k = 1) : g = 1 := by
  by_contra hg1
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, Nat.pos_of_ne_zero hk, hgk⟩
  have hord_pos : 0 < orderOf g := hfin.orderOf_pos
  have hord_ne_one : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hord_ne_one
  obtain ⟨t, ht⟩ := hp_dvd
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht_eq : t = 0 := by omega
    rw [ht_eq, mul_zero] at ht
    omega
  set h : GeneralLinearGroup n ℤ := g ^ t
  have hh_mem : h ∈ principalCongruenceSubgroup n m := Subgroup.pow_mem _ hg t
  have hhp : h ^ p = 1 := by
    change (g ^ t) ^ p = 1
    rw [← pow_mul, mul_comm t p, ← ht, pow_orderOf_eq_one]
  have hh_ne_one : h ≠ 1 := by
    intro hh1
    have hdvd : orderOf g ∣ t := orderOf_dvd_of_pow_eq_one hh1
    have hle : orderOf g ≤ t := Nat.le_of_dvd ht_pos hdvd
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  obtain ⟨q, r, hq, hqr, hqrm⟩ := exists_prime_pow_dvd_of_three_le hm
  have hh_mem' : h ∈ principalCongruenceSubgroup n (q ^ r) :=
    principalCongruenceSubgroup_le_of_dvd hqrm hh_mem
  exact hh_ne_one (eq_one_of_mem_prime_pow_of_pow_prime_eq_one hq hqr hp hh_mem' hhp)

/-- No nontrivial element of the level-`m` principal congruence subgroup (`m ≥ 3`) has finite
order. -/
theorem not_isOfFinOrder_of_mem_principalCongruenceSubgroup {m : ℕ} (hm : 3 ≤ m)
    {g : GeneralLinearGroup n ℤ} (hg : g ∈ principalCongruenceSubgroup n m) (hg1 : g ≠ 1) :
    ¬ IsOfFinOrder g := by
  intro hfin
  obtain ⟨k, hk_pos, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact hg1 (eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one hm hg
    (Nat.ne_of_gt hk_pos) hgk)

/-- **Minkowski's congruence kernel theorem**: for every finite index type `n` and every `m ≥ 3`,
the principal congruence subgroup `principalCongruenceSubgroup n m` of `GL n ℤ` is torsion-free. -/
theorem isMulTorsionFree_principalCongruenceSubgroup {m : ℕ} (hm : 3 ≤ m) :
    IsMulTorsionFree ↥(principalCongruenceSubgroup n m) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg1 hfin ↦ ?_
  have hg1' : (g : GeneralLinearGroup n ℤ) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
  have hfin' : IsOfFinOrder (g : GeneralLinearGroup n ℤ) := by
    obtain ⟨k, hk_pos, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, congrArg Subtype.val hgk⟩
  exact not_isOfFinOrder_of_mem_principalCongruenceSubgroup hm g.2 hg1' hfin'

end MinkowskiTheorem

/-! ### 3. Faithful Reduction of Finite Subgroups of `GL n ℤ` -/

section FiniteSubgroups

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- Every finite subgroup of `GL n ℤ` intersects the level-`m` principal congruence subgroup
trivially whenever `m ≥ 3`. -/
theorem inf_principalCongruenceSubgroup_eq_bot_of_finite
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {m : ℕ} (hm : 3 ≤ m) :
    H ⊓ principalCongruenceSubgroup n m = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hfin : IsOfFinOrder (⟨g, hg.1⟩ : H) := isOfFinOrder_of_finite (⟨g, hg.1⟩ : H)
  obtain ⟨k, hk_pos, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hgk' : g ^ k = 1 := congrArg Subtype.val hgk
  exact eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one hm hg.2 (Nat.ne_of_gt hk_pos) hgk'

/-- For every finite subgroup `H ≤ GL n ℤ` and every `m ≥ 3`, the restriction of reduction
modulo `m` to `H` is injective. -/
theorem injective_modHom_restrict_of_finite
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective ((modHom n m).domRestrict H) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : (x : GeneralLinearGroup n ℤ) ∈ H ⊓ principalCongruenceSubgroup n m := ⟨x.2, hx⟩
  rw [inf_principalCongruenceSubgroup_eq_bot_of_finite H hm, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

/-- For every finite subgroup `H ≤ GL n ℤ` and every `m ≥ 3`, reduction modulo `m` induces a group
isomorphism from `H` onto its image `H.map (modHom n m) ≤ GL n (ZMod m)`. -/
noncomputable def mulEquivMapModHomOfFinite
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {m : ℕ} (hm : 3 ≤ m) :
    H ≃* H.map (modHom n m) :=
  let f : H →* H.map (modHom n m) :=
    { toFun := fun x ↦ ⟨modHom n m x.1, x.1, x.2, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  MulEquiv.ofBijective f
    ⟨fun _ _ h ↦ injective_modHom_restrict_of_finite H hm (congrArg Subtype.val h),
     fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩

@[simp, grind =]
lemma coe_mulEquivMapModHomOfFinite_apply
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {m : ℕ} (hm : 3 ≤ m) (x : H) :
    ((mulEquivMapModHomOfFinite H hm x : H.map (modHom n m)) : GeneralLinearGroup n (ZMod m)) =
      modHom n m x :=
  rfl

@[simp]
lemma modHom_mulEquivMapModHomOfFinite_symm
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {m : ℕ} (hm : 3 ≤ m)
    (y : H.map (modHom n m)) :
    modHom n m ((mulEquivMapModHomOfFinite H hm).symm y : GeneralLinearGroup n ℤ) = y := by
  have h := (mulEquivMapModHomOfFinite H hm).apply_symm_apply y
  exact congrArg Subtype.val h

/-- For every finite subgroup `H ≤ GL n ℤ` and every `m ≥ 3`, reduction modulo `m` preserves
cardinality. -/
theorem natCard_map_modHom_eq_of_finite
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {m : ℕ} (hm : 3 ≤ m) :
    Nat.card ↥(H.map (modHom n m)) = Nat.card H :=
  (Nat.card_congr (mulEquivMapModHomOfFinite H hm).toEquiv).symm

/-- For every finite subgroup `H ≤ GL n ℤ` and every `m ≥ 3`, the order of `H` divides the order
of `GL n (ZMod m)`. -/
theorem natCard_dvd_natCard_zmod_of_finite
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {m : ℕ} (hm : 3 ≤ m) :
    Nat.card H ∣ Nat.card (GeneralLinearGroup n (ZMod m)) := by
  rw [← natCard_map_modHom_eq_of_finite H hm]
  exact Subgroup.card_subgroup_dvd_card (H.map (modHom n m))

/-- For every finite subgroup `H ≤ GL n ℤ` and every odd prime `p`, reduction modulo `p` restricts
injectively to `H`. -/
theorem injective_modHom_restrict_of_odd_prime
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Injective ((modHom n p).domRestrict H) :=
  injective_modHom_restrict_of_finite H (by have := hp.two_le; omega)

/-- For every finite subgroup `H ≤ GL n ℤ` and every odd prime `p`, reduction modulo `p` induces
a group isomorphism `H ≃* H.map (modHom n p)`. -/
noncomputable def mulEquivMapModHomOfOddPrime
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    H ≃* H.map (modHom n p) :=
  mulEquivMapModHomOfFinite H (by have := hp.two_le; omega)

lemma mulEquivMapModHomOfOddPrime_def
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    mulEquivMapModHomOfOddPrime H hp hp2 =
      mulEquivMapModHomOfFinite H (by have := hp.two_le; omega) :=
  rfl

@[simp, grind =]
lemma coe_mulEquivMapModHomOfOddPrime_apply
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x : H) :
    ((mulEquivMapModHomOfOddPrime H hp hp2 x : H.map (modHom n p)) :
        GeneralLinearGroup n (ZMod p)) =
      modHom n p x :=
  rfl

@[simp]
lemma modHom_mulEquivMapModHomOfOddPrime_symm
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (y : H.map (modHom n p)) :
    modHom n p ((mulEquivMapModHomOfOddPrime H hp hp2).symm y : GeneralLinearGroup n ℤ) = y :=
  modHom_mulEquivMapModHomOfFinite_symm H (by have := hp.two_le; omega) y

/-- For every finite subgroup `H ≤ GL n ℤ`, reduction modulo `4` restricts injectively to `H`. -/
theorem injective_modHom_four_restrict_of_finite
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] :
    Function.Injective ((modHom n 4).domRestrict H) :=
  injective_modHom_restrict_of_finite H (by decide)

/-- For every finite subgroup `H ≤ GL n ℤ`, reduction modulo `4` induces a group isomorphism
`H ≃* H.map (modHom n 4)`. -/
noncomputable def mulEquivMapModHomFourOfFinite
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] :
    H ≃* H.map (modHom n 4) :=
  mulEquivMapModHomOfFinite H (by decide)

lemma mulEquivMapModHomFourOfFinite_def
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] :
    mulEquivMapModHomFourOfFinite H = mulEquivMapModHomOfFinite H (by decide) :=
  rfl

@[simp, grind =]
lemma coe_mulEquivMapModHomFourOfFinite_apply
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] (x : H) :
    ((mulEquivMapModHomFourOfFinite H x : H.map (modHom n 4)) :
        GeneralLinearGroup n (ZMod 4)) =
      modHom n 4 x :=
  rfl

@[simp]
lemma modHom_mulEquivMapModHomFourOfFinite_symm
    (H : Subgroup (GeneralLinearGroup n ℤ)) [Finite H] (y : H.map (modHom n 4)) :
    modHom n 4 ((mulEquivMapModHomFourOfFinite H).symm y : GeneralLinearGroup n ℤ) = y :=
  modHom_mulEquivMapModHomOfFinite_symm H (by decide) y

end FiniteSubgroups

/-! ### 4. Sharpness at `m = 2` and Nontrivial Finite-Subgroup Witnesses -/

section SharpnessWitnesses

variable {n : Type*} [DecidableEq n] [Fintype n]

private lemma neg_one_ne_one_of_nonempty [Nonempty n] :
    (-1 : GeneralLinearGroup n ℤ) ≠ 1 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  intro h
  have hii := congrArg (fun g : GeneralLinearGroup n ℤ ↦ (g : Matrix n n ℤ) i i) h
  simp at hii

/-- The scalar involution `-1 : GL n ℤ` lies in the level-`2` principal congruence subgroup. -/
theorem neg_one_mem_principalCongruenceSubgroup_two :
    (-1 : GeneralLinearGroup n ℤ) ∈ principalCongruenceSubgroup n 2 := by
  rw [mem_principalCongruenceSubgroup_iff_dvd_sub]
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨-1, ?_⟩
    simp
  · simp [hij]

/-- Whenever `n` is nonempty, `-1` has exact order `2` in `principalCongruenceSubgroup n 2`. -/
theorem orderOf_neg_one_principalCongruenceSubgroup_two [Nonempty n] :
    orderOf (⟨-1, neg_one_mem_principalCongruenceSubgroup_two⟩ :
      principalCongruenceSubgroup n 2) = 2 := by
  set u : principalCongruenceSubgroup n 2 := ⟨-1, neg_one_mem_principalCongruenceSubgroup_two⟩
  have hu1 : u ≠ 1 := fun h ↦ neg_one_ne_one_of_nonempty (congrArg Subtype.val h)
  have hu2 : u ^ 2 = 1 := Subtype.ext (by simp [u])
  have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
  have hne1 : orderOf u ≠ 1 := fun h1 ↦ hu1 (orderOf_eq_one_iff.mp h1)
  exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hne1

/-- Sharpness at level `m = 2`: for every nonempty finite index type `n`, the level-`2` principal
congruence subgroup of `GL n ℤ` is not torsion-free. -/
theorem not_isMulTorsionFree_principalCongruenceSubgroup_two [Nonempty n] :
    ¬ IsMulTorsionFree ↥(principalCongruenceSubgroup n 2) := by
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  refine ⟨⟨-1, neg_one_mem_principalCongruenceSubgroup_two⟩, ?_, ?_⟩
  · intro h
    exact neg_one_ne_one_of_nonempty (congrArg Subtype.val h)
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, Subtype.ext (by simp)⟩

/-- Sharpness specialization at `n = Fin 1` and `m = 2`: `principalCongruenceSubgroup (Fin 1) 2`
is not torsion-free. -/
theorem not_isMulTorsionFree_principalCongruenceSubgroup_finOne_two :
    ¬ IsMulTorsionFree ↥(principalCongruenceSubgroup (Fin 1) 2) :=
  not_isMulTorsionFree_principalCongruenceSubgroup_two

variable (n) in
/-- The finite sign subgroup `{1, -1} ≤ GL n ℤ`, defined as `Subgroup.zpowers (-1)`. -/
def signSubgroup : Subgroup (GeneralLinearGroup n ℤ) :=
  Subgroup.zpowers (-1)

lemma signSubgroup_def : signSubgroup n = Subgroup.zpowers (-1) := rfl

@[simp, grind =]
lemma mem_signSubgroup_iff {g : GeneralLinearGroup n ℤ} :
    g ∈ signSubgroup n ↔ g = 1 ∨ g = -1 := by
  rw [signSubgroup_def, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul]
      simp
    · right
      rw [zpow_add, zpow_mul]
      simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- The sign subgroup `{1, -1} ≤ GL n ℤ` is finite (of order at most `2`). -/
instance instFiniteSignSubgroup : Finite (signSubgroup n) := by
  have hset : (signSubgroup n : Set (GeneralLinearGroup n ℤ)) = {1, -1} := by
    ext g
    simp [mem_signSubgroup_iff]
  have hfin : (signSubgroup n : Set (GeneralLinearGroup n ℤ)).Finite := by
    rw [hset]
    exact Set.toFinite _
  exact hfin.to_subtype

/-- Whenever `n` is nonempty, the sign subgroup `signSubgroup n` is nontrivial. -/
theorem nontrivial_signSubgroup [Nonempty n] : Nontrivial (signSubgroup n) :=
  ⟨⟨⟨-1, by simp⟩, ⟨1, by simp⟩, fun h ↦ neg_one_ne_one_of_nonempty (congrArg Subtype.val h)⟩⟩

/-- For every nonempty finite index type `n`, reduction modulo `2` fails to be injective on the
finite subgroup `signSubgroup n`. -/
theorem not_injective_modHom_two_signSubgroup [Nonempty n] :
    ¬ Function.Injective ((modHom n 2).domRestrict (signSubgroup n)) := by
  intro hinj
  have heq : (modHom n 2).domRestrict (signSubgroup n) ⟨-1, by simp⟩ =
      (modHom n 2).domRestrict (signSubgroup n) ⟨1, by simp⟩ := by
    change modHom n 2 (-1) = modHom n 2 1
    rw [map_one]
    exact neg_one_mem_principalCongruenceSubgroup_two
  exact neg_one_ne_one_of_nonempty (congrArg Subtype.val (hinj heq))

/-- Positive nontrivial witness: the finite sign subgroup `{1, -1} ≤ GL (Fin 2) ℤ` embeds
injectively into `GL (Fin 2) (ZMod 3)`. -/
theorem injective_modHom_three_signSubgroup_finTwo :
    Function.Injective ((modHom (Fin 2) 3).domRestrict (signSubgroup (Fin 2))) :=
  injective_modHom_restrict_of_odd_prime (signSubgroup (Fin 2)) Nat.prime_three (by decide)

/-- Positive nontrivial witness: the finite sign subgroup `{1, -1} ≤ GL (Fin 2) ℤ` embeds
injectively into `GL (Fin 2) (ZMod 4)`. -/
theorem injective_modHom_four_signSubgroup_finTwo :
    Function.Injective ((modHom (Fin 2) 4).domRestrict (signSubgroup (Fin 2))) :=
  injective_modHom_four_restrict_of_finite (signSubgroup (Fin 2))

/-- Negative witness on `Fin 2`: reduction modulo `2` fails to be injective on
`signSubgroup (Fin 2)`. -/
theorem not_injective_modHom_two_signSubgroup_finTwo :
    ¬ Function.Injective ((modHom (Fin 2) 2).domRestrict (signSubgroup (Fin 2))) :=
  not_injective_modHom_two_signSubgroup

end SharpnessWitnesses

end Matrix.GeneralLinearGroup
