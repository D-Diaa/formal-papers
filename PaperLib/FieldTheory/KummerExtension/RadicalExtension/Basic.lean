module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radical Extensions, Coherent Roots of Unity, and Exact Index Identities

This module develops foundational infrastructure for radical field extensions `K(G) / K` inside
an ambient extension `Kbar / K`, where `G ≤ Kbarˣ` is a subgroup of units whose `n`-th powers
lie in `Kˣ`:

1. **Coherent systems of primitive roots of unity (`PaperLib.Algebra.CoherentRootsOfUnity`)**:
   bundles `zeta : ℕ → Kbarˣ` assigning to each `m > 0` coprime to `ringExpChar K` a primitive
   `m`-th root of unity with `zeta M ^ (M / m) = zeta m` for `m ∣ M`, plus basic arithmetic
   lemmas and existence over algebraically closed fields
   (`PaperLib.Algebra.CoherentRootsOfUnity.nonempty`).
2. **Radical groups, root-of-unity subgroups, radical exponents, and radical adjunctions**:
   `PaperLib.Algebra.baseUnitsSubgroup`, `PaperLib.Algebra.baseUnitsEquiv`,
   `PaperLib.Algebra.radicalGroup` (`GKˣ`), `PaperLib.Algebra.rootsOfUnitySubgroup` (`μ_m(H)`),
   `PaperLib.Algebra.radicalExponent`, and `PaperLib.Algebra.adjoinRadicalField` (`K(G)`).
3. **Exact sequences and exact index identity**: constructs the `MulEquiv`s for
   `1 → μ_n(GKˣ)Kˣ/Kˣ → GKˣ/Kˣ → G^n (Kˣ)^n / (Kˣ)^n → 1` and
   `1 → μ_n(Kˣ) → μ_n(GKˣ) → μ_n(GKˣ)Kˣ/Kˣ → 1`
   (`PaperLib.Algebra.radicalQuotientModRootsEquiv`,
   `PaperLib.Algebra.rootsOfUnityQuotientEquiv`) and deduces
   `PaperLib.Subgroup.relIndex_radicalGroup_eq_mul`:
   `|GKˣ : Kˣ| = |G^n (Kˣ)^n : (Kˣ)^n| · |μ_n(GKˣ) : μ_n(Kˣ)|`.
4. **Radical exponent divisibility and explicit example over `ℚ`**:
   `PaperLib.Algebra.dvd_radicalExponent_of_isPrimitiveRoot_mem`,
   `PaperLib.Algebra.four_dvd_radicalExponent_of_one_add_zeta_four_mem`, and
   `PaperLib.Algebra.radicalExponent_zpowers_one_add_zeta_four_rat`.

## Main declarations

* `PaperLib.Algebra.CoherentRootsOfUnity`, `PaperLib.Algebra.CoherentRootsOfUnity.nonempty`
* `PaperLib.Algebra.baseUnitsSubgroup`, `PaperLib.Algebra.baseUnitsEquiv`,
  `PaperLib.Algebra.radicalGroup`, `PaperLib.Algebra.rootsOfUnitySubgroup`,
  `PaperLib.Algebra.radicalExponent`, `PaperLib.Algebra.adjoinRadicalField`
* `PaperLib.Algebra.radicalQuotientModRootsEquiv`,
  `PaperLib.Algebra.rootsOfUnityQuotientEquiv`, `PaperLib.Subgroup.relIndex_radicalGroup_eq_mul`
* `PaperLib.Algebra.dvd_radicalExponent_of_isPrimitiveRoot_mem`,
  `PaperLib.Algebra.four_dvd_radicalExponent_of_one_add_zeta_four_mem`,
  `PaperLib.Algebra.radicalExponent_zpowers_one_add_zeta_four_rat`
-/

public section

open IntermediateField

namespace PaperLib

/-! ### 1. Coherent Systems of Roots of Unity -/

namespace Algebra

section CoherentRoots

/-- A **coherent system of primitive roots of unity** in `Kbarˣ` over `K`: for every positive
integer `m` coprime to `ringExpChar K`, `zeta m` is a primitive `m`-th root of unity in `Kbar`, and
`zeta M ^ (M / m) = zeta m` whenever `0 < m`, `0 < M`, `m ∣ M`, and `(ringExpChar K).Coprime M`. -/
@[ext]
structure CoherentRootsOfUnity (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] where
  /-- Chosen `m`-th root of unity in `Kbarˣ` for each `m : ℕ`. -/
  zeta : ℕ → Kbarˣ
  /-- Primitivity of `zeta m` whenever `0 < m` and `(ringExpChar K).Coprime m`. -/
  isPrimitiveRoot :
    ∀ m : ℕ, 0 < m → (ringExpChar K).Coprime m → IsPrimitiveRoot (zeta m : Kbar) m
  /-- Coherence under divisibility: `zeta M ^ (M / m) = zeta m` for `m ∣ M`. -/
  pow_div :
    ∀ {m M : ℕ}, 0 < m → 0 < M → m ∣ M → (ringExpChar K).Coprime M → zeta M ^ (M / m) = zeta m

section CoherentSimp

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]

/-- If `(ringChar K).Coprime m`, then `(ringExpChar K).Coprime m`. -/
theorem ringExpChar_coprime_of_ringChar_coprime {m : ℕ} (h : (ringChar K).Coprime m) :
    (ringExpChar K).Coprime m := by
  rcases eq_or_ne (ringChar K) 0 with h0 | hne
  · rw [ringExpChar, h0, max_eq_right (Nat.zero_le 1)]; exact Nat.coprime_one_left m
  · rwa [ringExpChar, max_eq_left (Nat.pos_of_ne_zero hne)]

/-- Primitivity of `z.zeta m` when `0 < m` and `(ringExpChar K).Coprime m`. -/
theorem CoherentRootsOfUnity.isPrimitiveRoot_zeta (z : CoherentRootsOfUnity K Kbar) (m : ℕ)
    (hm : 0 < m) (hcop : (ringExpChar K).Coprime m) : IsPrimitiveRoot (z.zeta m : Kbar) m :=
  z.isPrimitiveRoot m hm hcop

/-- Raising `(z.zeta m : Kbar)` to the `m`-th power gives `1`. -/
theorem CoherentRootsOfUnity.coe_zeta_pow_eq_one (z : CoherentRootsOfUnity K Kbar) (m : ℕ)
    (hm : 0 < m) (hcop : (ringExpChar K).Coprime m) : (z.zeta m : Kbar) ^ m = 1 :=
  (z.isPrimitiveRoot m hm hcop).pow_eq_one

/-- Raising `z.zeta m : Kbarˣ` to the `m`-th power gives `1`. -/
theorem CoherentRootsOfUnity.zeta_pow_eq_one (z : CoherentRootsOfUnity K Kbar) (m : ℕ)
    (hm : 0 < m) (hcop : (ringExpChar K).Coprime m) : z.zeta m ^ m = 1 :=
  Units.ext (by simpa using z.coe_zeta_pow_eq_one m hm hcop)

/-- The `1`-st root of unity in a coherent system is `1`. -/
@[simp]
theorem CoherentRootsOfUnity.zeta_one (z : CoherentRootsOfUnity K Kbar) : z.zeta 1 = 1 :=
  Units.ext (IsPrimitiveRoot.one_right_iff.mp
    (z.isPrimitiveRoot 1 one_pos (Nat.coprime_one_right _)))

/-- When `ringExpChar K` is coprime to `2`, the `2`-nd root of unity in a coherent system is
`-1`. -/
theorem CoherentRootsOfUnity.zeta_two (z : CoherentRootsOfUnity K Kbar)
    (hcop : (ringExpChar K).Coprime 2) : z.zeta 2 = -1 :=
  Units.ext (by simpa using (z.isPrimitiveRoot 2 two_pos hcop).eq_neg_one_of_two_right)

/-- Over a characteristic-zero field `K`, the `2`-nd root of unity in a coherent system is `-1`. -/
@[simp]
theorem CoherentRootsOfUnity.zeta_two_of_charZero [CharZero K] (z : CoherentRootsOfUnity K Kbar) :
    z.zeta 2 = -1 := z.zeta_two (by simp)

/-- Coherence relation `z.zeta M ^ (M / m) = z.zeta m` for `m ∣ M`. -/
theorem CoherentRootsOfUnity.zeta_pow_div (z : CoherentRootsOfUnity K Kbar) {m M : ℕ}
    (hm : 0 < m) (hM : 0 < M) (hdvd : m ∣ M) (hcop : (ringExpChar K).Coprime M) :
    z.zeta M ^ (M / m) = z.zeta m := z.pow_div hm hM hdvd hcop

/-- Ambient field coercion of `CoherentRootsOfUnity.zeta_pow_div`. -/
theorem CoherentRootsOfUnity.coe_zeta_pow_div (z : CoherentRootsOfUnity K Kbar) {m M : ℕ}
    (hm : 0 < m) (hM : 0 < M) (hdvd : m ∣ M) (hcop : (ringExpChar K).Coprime M) :
    (z.zeta M : Kbar) ^ (M / m) = (z.zeta m : Kbar) := by
  rw [← Units.val_pow_eq_pow_val, z.pow_div hm hM hdvd hcop]

end CoherentSimp

private def pFreeFactorial (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if p.Coprime (k + 1) then pFreeFactorial p k * (k + 1) else pFreeFactorial p k

private lemma pFreeFactorial_pos (p k : ℕ) : 0 < pFreeFactorial p k := by
  induction k with
  | zero => exact one_pos
  | succ k ih =>
    change 0 < if p.Coprime (k + 1) then pFreeFactorial p k * (k + 1) else pFreeFactorial p k
    split_ifs <;> [exact mul_pos ih (Nat.zero_lt_succ k); exact ih]

private lemma coprime_pFreeFactorial (p k : ℕ) : p.Coprime (pFreeFactorial p k) := by
  induction k with
  | zero => exact Nat.coprime_one_right p
  | succ k ih =>
    change p.Coprime
      (if p.Coprime (k + 1) then pFreeFactorial p k * (k + 1) else pFreeFactorial p k)
    split_ifs with h <;> [exact ih.mul_right h; exact ih]

private lemma pFreeFactorial_dvd_of_le {p j k : ℕ} (hjk : j ≤ k) :
    pFreeFactorial p j ∣ pFreeFactorial p k := by
  induction k with
  | zero => exact Nat.le_zero.mp hjk ▸ dvd_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact dvd_rfl
    · have ih' := ih (Nat.lt_succ_iff.mp hlt)
      change pFreeFactorial p j ∣
        if p.Coprime (k + 1) then pFreeFactorial p k * (k + 1) else pFreeFactorial p k
      split_ifs <;> [exact dvd_mul_of_dvd_left ih' _; exact ih']

private lemma dvd_pFreeFactorial_of_coprime {p m : ℕ} (hm : 0 < m) (hcop : p.Coprime m) :
    m ∣ pFreeFactorial p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change k + 1 ∣ if p.Coprime (k + 1) then pFreeFactorial p k * (k + 1) else pFreeFactorial p k
  rw [ite_eq_left hcop]; exact dvd_mul_left (k + 1) (pFreeFactorial p k)

private lemma neZero_natCast_of_coprime_ringExpChar
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    {N : ℕ} (hN : 0 < N) (hcop : (ringExpChar K).Coprime N) : NeZero (N : Kbar) := by
  refine ⟨fun h0 ↦ ?_⟩
  have hdvd : ringChar K ∣ N :=
    (ringChar.spec K N).mp ((algebraMap K Kbar).injective (by simpa using h0))
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0c
  · have hcop' : (ringChar K).Coprime N := (max_eq_left hp.one_lt.le : ringExpChar K = _) ▸ hcop
    have hg : ringChar K ∣ (ringChar K).gcd N := Nat.dvd_gcd (dvd_refl _) hdvd
    rw [hcop'] at hg; exact hp.not_dvd_one hg
  · rw [h0c, zero_dvd_iff] at hdvd; omega

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : p ∣ s.prod f) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact False.elim (hp.not_dvd_one h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma coprime_add_mul_of_coprime {j N d : ℕ} (hd : 0 < d) (hcop : j.Coprime N) :
    (j + N * (d.primeFactors.filter (fun q ↦ ¬ q ∣ j)).prod (fun q ↦ q)).Coprime (N * d) := by
  set t := (d.primeFactors.filter (fun q ↦ ¬ q ∣ j)).prod (fun q ↦ q)
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
  rcases hp.dvd_mul.mp hp2 with hpN | hpd
  · have hg : p ∣ j.gcd N := Nat.dvd_gcd ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpN t)).mp hp1) hpN
    rw [hcop] at hg; exact hp.not_dvd_one hg
  · have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩
    by_cases hpj : p ∣ j
    · rcases hp.dvd_mul.mp ((Nat.dvd_add_right hpj).mp hp1) with hpN | hpt
      · have hg : p ∣ j.gcd N := Nat.dvd_gcd hpj hpN
        rw [hcop] at hg; exact hp.not_dvd_one hg
      · obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp _ _ hpt
        have hq' := Finset.mem_filter.mp hq_mem
        obtain rfl : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq'.1)).mp hpq
        exact hq'.2 hpj
    · exact hpj ((Nat.dvd_add_left (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun q ↦ q) (Finset.mem_filter.mpr ⟨hp_mem, hpj⟩)) N)).mp hp1)

private lemma exists_isPrimitiveRoot_mul_and_pow_eq
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (hcopN : (ringExpChar K).Coprime N) (hcopd : (ringExpChar K).Coprime d)
    (x : Kbarˣ) (hx : IsPrimitiveRoot (x : Kbar) N) :
    ∃ y : Kbarˣ, IsPrimitiveRoot (y : Kbar) (N * d) ∧ y ^ d = x := by
  have hND : 0 < N * d := mul_pos hN hd
  have hneND : NeZero (N * d) := ⟨hND.ne'⟩
  have hneND_Kbar : NeZero ((N * d : ℕ) : Kbar) :=
    neZero_natCast_of_coprime_ringExpChar K Kbar hND (hcopN.mul_right hcopd)
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Kbar (N * d)
  have hwd : IsPrimitiveRoot (w ^ d) N := hw.pow hND (mul_comm N d)
  have hneN : NeZero N := ⟨hN.ne'⟩
  obtain ⟨j, -, hj⟩ := hwd.eq_pow_of_pow_eq_one hx.pow_eq_one
  set t := (d.primeFactors.filter (fun q ↦ ¬ q ∣ j)).prod (fun q ↦ q)
  set j' := j + N * t
  have hy_prim : IsPrimitiveRoot (w ^ j') (N * d) :=
    hw.pow_of_coprime j' (coprime_add_mul_of_coprime hd ((hwd.pow_iff_coprime hN j).mp (hj ▸ hx)))
  have hy_unit : IsUnit (w ^ j') := hy_prim.isUnit hND.ne'
  refine ⟨hy_unit.unit, by rw [hy_unit.unit_spec]; exact hy_prim, Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, hy_unit.unit_spec]
  calc (w ^ j') ^ d = w ^ (d * j + (N * d) * t) := by rw [← pow_mul]; congr 1; ring
    _ = (w ^ d) ^ j * (w ^ (N * d)) ^ t := by rw [pow_add, pow_mul, pow_mul]
    _ = (x : Kbar) := by rw [hj, hw.pow_eq_one, one_pow, mul_one]

private noncomputable def coherentTower
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar] :
    (k : ℕ) → Σ' u : Kbarˣ, IsPrimitiveRoot (u : Kbar) (pFreeFactorial (ringExpChar K) k)
  | 0 => ⟨1, by simp [pFreeFactorial]⟩
  | k + 1 =>
    if hcop : (ringExpChar K).Coprime (k + 1) then
      have hF : pFreeFactorial (ringExpChar K) (k + 1) =
          pFreeFactorial (ringExpChar K) k * (k + 1) := by
        change (if (ringExpChar K).Coprime (k + 1) then _ else _) = _; exact ite_eq_left hcop
      let hex := exists_isPrimitiveRoot_mul_and_pow_eq K Kbar
        (pFreeFactorial_pos (ringExpChar K) k) (Nat.zero_lt_succ k)
        (coprime_pFreeFactorial (ringExpChar K) k) hcop
        (coherentTower K Kbar k).1 (coherentTower K Kbar k).2
      ⟨Classical.choose hex, by rw [hF]; exact (Classical.choose_spec hex).1⟩
    else
      have hF : pFreeFactorial (ringExpChar K) (k + 1) = pFreeFactorial (ringExpChar K) k := by
        change (if (ringExpChar K).Coprime (k + 1) then _ else _) = _
        exact ite_eq_right (fun h ↦ False.elim (hcop h))
      ⟨(coherentTower K Kbar k).1, by rw [hF]; exact (coherentTower K Kbar k).2⟩

private lemma coherentTower_step
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar] (k : ℕ) :
    (coherentTower K Kbar (k + 1)).1 ^
        (pFreeFactorial (ringExpChar K) (k + 1) / pFreeFactorial (ringExpChar K) k) =
      (coherentTower K Kbar k).1 := by
  by_cases hcop : (ringExpChar K).Coprime (k + 1)
  · have hdiv : pFreeFactorial (ringExpChar K) (k + 1) / pFreeFactorial (ringExpChar K) k =
        k + 1 := by
      change (if (ringExpChar K).Coprime (k + 1) then
          pFreeFactorial (ringExpChar K) k * (k + 1) else pFreeFactorial (ringExpChar K) k) /
          pFreeFactorial (ringExpChar K) k = k + 1
      rw [ite_eq_left hcop]; exact Nat.mul_div_cancel_left (k + 1) (pFreeFactorial_pos _ k)
    have hct : coherentTower K Kbar (k + 1) =
        ⟨Classical.choose (exists_isPrimitiveRoot_mul_and_pow_eq K Kbar
          (pFreeFactorial_pos (ringExpChar K) k) (Nat.zero_lt_succ k)
          (coprime_pFreeFactorial (ringExpChar K) k) hcop
          (coherentTower K Kbar k).1 (coherentTower K Kbar k).2), _⟩ := dite_eq_left hcop
    rw [hdiv, congrArg PSigma.fst hct]
    exact (Classical.choose_spec (exists_isPrimitiveRoot_mul_and_pow_eq K Kbar
      (pFreeFactorial_pos (ringExpChar K) k) (Nat.zero_lt_succ k)
      (coprime_pFreeFactorial (ringExpChar K) k) hcop
      (coherentTower K Kbar k).1 (coherentTower K Kbar k).2)).2
  · have hdiv : pFreeFactorial (ringExpChar K) (k + 1) / pFreeFactorial (ringExpChar K) k = 1 := by
      change (if (ringExpChar K).Coprime (k + 1) then
          pFreeFactorial (ringExpChar K) k * (k + 1) else pFreeFactorial (ringExpChar K) k) /
          pFreeFactorial (ringExpChar K) k = 1
      rw [ite_eq_right (fun h ↦ False.elim (hcop h))]
      exact Nat.div_self (pFreeFactorial_pos (ringExpChar K) k)
    have hct : coherentTower K Kbar (k + 1) = ⟨(coherentTower K Kbar k).1, _⟩ :=
      dite_eq_right (fun h ↦ False.elim (hcop h))
    rw [hdiv, pow_one, congrArg PSigma.fst hct]

private lemma coherentTower_pow_div
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    {j k : ℕ} (hjk : j ≤ k) :
    (coherentTower K Kbar k).1 ^
        (pFreeFactorial (ringExpChar K) k / pFreeFactorial (ringExpChar K) j) =
      (coherentTower K Kbar j).1 := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; simp [pFreeFactorial]
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [Nat.div_self (pFreeFactorial_pos (ringExpChar K) (k + 1)), pow_one]
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      obtain ⟨a, ha⟩ := pFreeFactorial_dvd_of_le (p := ringExpChar K) hjk'
      obtain ⟨b, hb⟩ := pFreeFactorial_dvd_of_le (p := ringExpChar K) (Nat.le_succ k)
      have hj_pos := pFreeFactorial_pos (ringExpChar K) j
      have hk_pos := pFreeFactorial_pos (ringExpChar K) k
      have h1 : pFreeFactorial (ringExpChar K) (k + 1) / pFreeFactorial (ringExpChar K) j = b * a :=
        by rw [hb, ha, mul_assoc, Nat.mul_div_cancel_left _ hj_pos, mul_comm]
      have h2 : pFreeFactorial (ringExpChar K) (k + 1) / pFreeFactorial (ringExpChar K) k = b := by
        rw [hb, Nat.mul_div_cancel_left _ hk_pos]
      have h3 : pFreeFactorial (ringExpChar K) k / pFreeFactorial (ringExpChar K) j = a := by
        rw [ha, Nat.mul_div_cancel_left _ hj_pos]
      rw [h1, pow_mul, ← h2, coherentTower_step, ← h3, ih hjk']

/-- Over an algebraically closed extension `Kbar / K`, a coherent system of primitive roots of
unity exists. -/
theorem CoherentRootsOfUnity.nonempty
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar] :
    Nonempty (CoherentRootsOfUnity K Kbar) := by
  refine ⟨⟨fun m ↦ if hm : 0 < m then
      (coherentTower K Kbar m).1 ^ (pFreeFactorial (ringExpChar K) m / m) else 1, ?_, ?_⟩⟩
  · intro m hm hcop; rw [dite_eq_left hm]
    obtain ⟨r, hr⟩ := dvd_pFreeFactorial_of_coprime hm hcop
    have hdiv : pFreeFactorial (ringExpChar K) m / m = r := by
      rw [hr, Nat.mul_div_cancel_left r hm]
    rw [hdiv, Units.val_pow_eq_pow_val]
    exact (coherentTower K Kbar m).2.pow (pFreeFactorial_pos _ m) (by rw [hr, mul_comm])
  · intro m M hm hM hdvd hcopM; rw [dite_eq_left hm, dite_eq_left hM]
    have hmM : m ≤ M := Nat.le_of_dvd hM hdvd
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨r, hr⟩ := dvd_pFreeFactorial_of_coprime hm (hcopM.coprime_dvd_right ⟨k, hk⟩)
    obtain ⟨q, hq⟩ := dvd_pFreeFactorial_of_coprime hM hcopM
    obtain ⟨s, hs⟩ := pFreeFactorial_dvd_of_le (p := ringExpChar K) hmM
    have h1 : pFreeFactorial (ringExpChar K) M / M = q := by
      rw [hq, Nat.mul_div_cancel_left q hM]
    have h2 : M / m = k := by rw [hk, Nat.mul_div_cancel_left k hm]
    have h3 : pFreeFactorial (ringExpChar K) M / pFreeFactorial (ringExpChar K) m = s := by
      rw [hs, Nat.mul_div_cancel_left s (pFreeFactorial_pos _ m)]
    have h4 : pFreeFactorial (ringExpChar K) m / m = r := by
      rw [hr, Nat.mul_div_cancel_left r hm]
    have hqk : q * k = s * r := Nat.mul_left_cancel hm (by
      calc m * (q * k) = (m * k) * q := by ring
        _ = pFreeFactorial (ringExpChar K) M := by rw [← hk, ← hq]
        _ = (m * r) * s := by rw [hs, hr]
        _ = m * (s * r) := by ring)
    rw [h1, h2, h4, ← pow_mul, hqk, pow_mul, ← h3, coherentTower_pow_div K Kbar hmM]

end CoherentRoots

/-! ### 2. Radical Groups, Roots of Unity Subgroups, Radical Exponent, and Radical Fields -/

section RadicalInfrastructure

/-- The image of `Kˣ` inside `Kbarˣ` under `Units.map (algebraMap K Kbar : K →* Kbar)`. -/
def baseUnitsSubgroup (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] :
    Subgroup Kbarˣ :=
  (Units.map (algebraMap K Kbar : K →* Kbar)).range

/-- Definitional unfolding of `Algebra.baseUnitsSubgroup`. -/
theorem baseUnitsSubgroup_def (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] :
    baseUnitsSubgroup K Kbar = (Units.map (algebraMap K Kbar : K →* Kbar)).range := (rfl)

/-- An element `u : Kbarˣ` belongs to `Algebra.baseUnitsSubgroup K Kbar` if and only if its value
in `Kbar` lies in the image of `algebraMap K Kbar`. -/
@[grind =]
theorem mem_baseUnitsSubgroup_iff {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {u : Kbarˣ} :
    u ∈ baseUnitsSubgroup K Kbar ↔ ∃ a : K, algebraMap K Kbar a = (u : Kbar) := by
  rw [baseUnitsSubgroup_def, MonoidHom.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨(a : K), by simpa using congrArg Units.val ha⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact u.ne_zero ha.symm
  exact ⟨Units.mk0 a ha0, Units.ext (by simpa using ha)⟩

/-- Unit-level membership characterization for `Algebra.baseUnitsSubgroup K Kbar`. -/
theorem mem_baseUnitsSubgroup_iff_units {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {u : Kbarˣ} :
    u ∈ baseUnitsSubgroup K Kbar ↔ ∃ a : Kˣ, Units.map (algebraMap K Kbar : K →* Kbar) a = u :=
  MonoidHom.mem_range

/-- Every unit `a : Kˣ` maps into `Algebra.baseUnitsSubgroup K Kbar`. -/
theorem unitsMap_mem_baseUnitsSubgroup {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (a : Kˣ) : Units.map (algebraMap K Kbar : K →* Kbar) a ∈ baseUnitsSubgroup K Kbar := ⟨a, rfl⟩

/-- Canonical group isomorphism `Kˣ ≃* Algebra.baseUnitsSubgroup K Kbar`. -/
noncomputable def baseUnitsEquiv (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] :
    Kˣ ≃* baseUnitsSubgroup K Kbar where
  toFun a := ⟨Units.map (algebraMap K Kbar : K →* Kbar) a, ⟨a, rfl⟩⟩
  invFun b := Classical.choose b.2
  left_inv a := Units.map_injective (algebraMap K Kbar).injective
    (Classical.choose_spec (⟨a, rfl⟩ : Units.map (algebraMap K Kbar : K →* Kbar) a ∈
      baseUnitsSubgroup K Kbar))
  right_inv b := Subtype.ext (Classical.choose_spec b.2)
  map_mul' a₁ a₂ := Subtype.ext (map_mul _ a₁ a₂)

/-- Underlying unit coercion of `Algebra.baseUnitsEquiv K Kbar a`. -/
@[simp]
theorem coe_baseUnitsEquiv_apply {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (a : Kˣ) :
    ((baseUnitsEquiv K Kbar a : baseUnitsSubgroup K Kbar) : Kbarˣ) =
      Units.map (algebraMap K Kbar : K →* Kbar) a := (rfl)

/-- The **radical group** `GKˣ` inside `Kbarˣ` attached to a subgroup `G ≤ Kbarˣ`, defined as
`G ⊔ Algebra.baseUnitsSubgroup K Kbar`. -/
def radicalGroup (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) : Subgroup Kbarˣ :=
  G ⊔ baseUnitsSubgroup K Kbar

/-- Definitional unfolding of `Algebra.radicalGroup`. -/
theorem radicalGroup_def (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) : radicalGroup K Kbar G = G ⊔ baseUnitsSubgroup K Kbar := (rfl)

/-- `G` is contained in `Algebra.radicalGroup K Kbar G`. -/
theorem le_radicalGroup (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) : G ≤ radicalGroup K Kbar G := le_sup_left

/-- `Algebra.baseUnitsSubgroup K Kbar` is contained in `Algebra.radicalGroup K Kbar G`. -/
theorem baseUnitsSubgroup_le_radicalGroup (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) : baseUnitsSubgroup K Kbar ≤ radicalGroup K Kbar G := le_sup_right

/-- Membership characterization for `Algebra.radicalGroup K Kbar G`. -/
theorem mem_radicalGroup_iff {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {G : Subgroup Kbarˣ} {u : Kbarˣ} :
    u ∈ radicalGroup K Kbar G ↔ ∃ g ∈ G, ∃ k ∈ baseUnitsSubgroup K Kbar, g * k = u := by
  rw [radicalGroup_def, Subgroup.mem_sup]

/-- Monotonicity of `Algebra.radicalGroup`. -/
theorem radicalGroup_mono {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {G H : Subgroup Kbarˣ} (h : G ≤ H) : radicalGroup K Kbar G ≤ radicalGroup K Kbar H :=
  sup_le_sup_right h _

/-- `Algebra.radicalGroup` preserves binary joins. -/
theorem radicalGroup_sup (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G H : Subgroup Kbarˣ) :
    radicalGroup K Kbar (G ⊔ H) = radicalGroup K Kbar G ⊔ radicalGroup K Kbar H := by
  rw [radicalGroup_def, radicalGroup_def, radicalGroup_def]; ac_rfl

/-- If `g ^ n ∈ Algebra.baseUnitsSubgroup K Kbar` for all `g ∈ G`, then
`u ^ n ∈ Algebra.baseUnitsSubgroup K Kbar` for all `u ∈ Algebra.radicalGroup K Kbar G`. -/
theorem pow_mem_baseUnitsSubgroup_of_mem_radicalGroup
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {G : Subgroup Kbarˣ} {n : ℕ} (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    {u : Kbarˣ} (hu : u ∈ radicalGroup K Kbar G) :
    u ^ n ∈ baseUnitsSubgroup K Kbar := by
  obtain ⟨g, hg, k, hk, rfl⟩ := mem_radicalGroup_iff.mp hu
  rw [mul_pow]
  exact (baseUnitsSubgroup K Kbar).mul_mem (hpow g hg) ((baseUnitsSubgroup K Kbar).pow_mem hk n)

/-- The subgroup `μ_m(H)` of `m`-th roots of unity inside a subgroup `H` of a commutative
group. -/
def rootsOfUnitySubgroup {M : Type*} [CommGroup M] (H : Subgroup M) (m : ℕ) : Subgroup M where
  carrier := {x : M | x ∈ H ∧ x ^ m = 1}
  one_mem' := ⟨H.one_mem, one_pow m⟩
  mul_mem' := fun hx hy ↦ ⟨H.mul_mem hx.1 hy.1, by rw [mul_pow, hx.2, hy.2, mul_one]⟩
  inv_mem' := fun hx ↦ ⟨H.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

/-- Definitional unfolding of `Algebra.rootsOfUnitySubgroup`. -/
theorem rootsOfUnitySubgroup_def {M : Type*} [CommGroup M] (H : Subgroup M) (m : ℕ) :
    rootsOfUnitySubgroup H m =
      { carrier := {x : M | x ∈ H ∧ x ^ m = 1}
        one_mem' := ⟨H.one_mem, one_pow m⟩
        mul_mem' := fun hx hy ↦ ⟨H.mul_mem hx.1 hy.1, by rw [mul_pow, hx.2, hy.2, mul_one]⟩
        inv_mem' := fun hx ↦ ⟨H.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ } := (rfl)

/-- An element `x` lies in `Algebra.rootsOfUnitySubgroup H m` if and only if `x ∈ H` and
`x ^ m = 1`. -/
@[simp, grind =]
theorem mem_rootsOfUnitySubgroup_iff {M : Type*} [CommGroup M] {H : Subgroup M} {m : ℕ} {x : M} :
    x ∈ rootsOfUnitySubgroup H m ↔ x ∈ H ∧ x ^ m = 1 := Iff.rfl

/-- `Algebra.rootsOfUnitySubgroup H m` is the intersection of `H` with the kernel of
`powMonoidHom m`. -/
theorem rootsOfUnitySubgroup_eq_inf_ker {M : Type*} [CommGroup M] (H : Subgroup M) (m : ℕ) :
    rootsOfUnitySubgroup H m = H ⊓ (powMonoidHom m : M →* M).ker := by ext x; rfl

/-- `Algebra.rootsOfUnitySubgroup H m` is contained in `H`. -/
theorem rootsOfUnitySubgroup_le {M : Type*} [CommGroup M] (H : Subgroup M) (m : ℕ) :
    rootsOfUnitySubgroup H m ≤ H := fun _ hx ↦ hx.1

/-- Monotonicity of `Algebra.rootsOfUnitySubgroup` in `H`. -/
theorem rootsOfUnitySubgroup_mono {M : Type*} [CommGroup M] {H₁ H₂ : Subgroup M}
    (h : H₁ ≤ H₂) (m : ℕ) : rootsOfUnitySubgroup H₁ m ≤ rootsOfUnitySubgroup H₂ m :=
  fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- The **radical exponent** of `G ≤ Kbarˣ` over `K`: the minimal positive integer `n` such that
`g ^ n ∈ Algebra.baseUnitsSubgroup K Kbar` for all `g ∈ G`, or `0` if no such `n` exists. -/
noncomputable def radicalExponent (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar then Nat.find h else 0

/-- Definitional unfolding of `Algebra.radicalExponent`. -/
theorem radicalExponent_def (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) :
    radicalExponent K Kbar G = by
      classical
      exact if h : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar then
        Nat.find h else 0 := (rfl)

/-- If `Algebra.baseUnitsSubgroup K Kbar` has finite relative index in `G`, then there exists
`n > 0` such that `g ^ n ∈ Algebra.baseUnitsSubgroup K Kbar` for all `g ∈ G`. -/
theorem exists_pos_pow_mem_baseUnitsSubgroup
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar :=
  ⟨(baseUnitsSubgroup K Kbar).relIndex G, Nat.pos_of_ne_zero Subgroup.relIndex_ne_zero,
    fun _ hg ↦ Subgroup.mem_subgroupOf.mp
      (((baseUnitsSubgroup K Kbar).subgroupOf G).pow_index_mem ⟨_, hg⟩)⟩

/-- When `Algebra.baseUnitsSubgroup K Kbar` has finite relative index in `G`,
`Algebra.radicalExponent K Kbar G` is strictly positive. -/
theorem radicalExponent_pos (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    0 < radicalExponent K Kbar G := by
  classical
  have h := exists_pos_pow_mem_baseUnitsSubgroup K Kbar G
  have hdef : radicalExponent K Kbar G = Nat.find h := by
    rw [radicalExponent_def]; exact dite_eq_left h
  rw [hdef]; exact (Nat.find_spec h).1

/-- When `Algebra.baseUnitsSubgroup K Kbar` has finite relative index in `G`, every element of `G`
raised to `Algebra.radicalExponent K Kbar G` lies in `Algebra.baseUnitsSubgroup K Kbar`. -/
theorem pow_radicalExponent_mem (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G]
    {g : Kbarˣ} (hg : g ∈ G) :
    g ^ radicalExponent K Kbar G ∈ baseUnitsSubgroup K Kbar := by
  classical
  have h := exists_pos_pow_mem_baseUnitsSubgroup K Kbar G
  have hdef : radicalExponent K Kbar G = Nat.find h := by
    rw [radicalExponent_def]; exact dite_eq_left h
  rw [hdef]; exact (Nat.find_spec h).2 g hg

/-- Any exponent `m` such that `g ^ m ∈ Algebra.baseUnitsSubgroup K Kbar` for all `g ∈ G` is
divisible by `Algebra.radicalExponent K Kbar G`. -/
theorem radicalExponent_dvd_of_forall_pow_mem {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] {G : Subgroup Kbarˣ} {m : ℕ}
    (hm : ∀ g ∈ G, g ^ m ∈ baseUnitsSubgroup K Kbar) : radicalExponent K Kbar G ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact dvd_zero _
  · classical
    have hex : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar :=
      ⟨m, Nat.pos_of_ne_zero hm0, hm⟩
    have hdef : radicalExponent K Kbar G = Nat.find hex := by
      rw [radicalExponent_def]; exact dite_eq_left hex
    rw [hdef]; set n := Nat.find hex
    refine Nat.dvd_of_mod_eq_zero ?_
    by_contra hmod
    have hpow_mod : ∀ g ∈ G, g ^ (m % n) ∈ baseUnitsSubgroup K Kbar := by
      intro g hg
      have hpow_eq : g ^ (m % n) = g ^ m * ((g ^ n) ^ (m / n))⁻¹ := by
        rw [← pow_mul, ← mul_inv_eq_iff_eq_mul, mul_comm, inv_inv, ← pow_add, Nat.div_add_mod m n]
      rw [hpow_eq]
      exact (baseUnitsSubgroup K Kbar).mul_mem (hm g hg)
        ((baseUnitsSubgroup K Kbar).inv_mem
          ((baseUnitsSubgroup K Kbar).pow_mem ((Nat.find_spec hex).2 g hg) _))
    exact Nat.find_min hex (Nat.mod_lt m (Nat.find_spec hex).1) ⟨Nat.pos_of_ne_zero hmod, hpow_mod⟩

/-- When `Algebra.baseUnitsSubgroup K Kbar` has finite relative index in `G`,
`Algebra.radicalExponent K Kbar G` divides `m` if and only if
`g ^ m ∈ Algebra.baseUnitsSubgroup K Kbar` for all `g ∈ G`. -/
theorem radicalExponent_dvd_iff (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] {m : ℕ} :
    radicalExponent K Kbar G ∣ m ↔ ∀ g ∈ G, g ^ m ∈ baseUnitsSubgroup K Kbar := by
  refine ⟨fun ⟨k, hk⟩ g hg ↦ ?_, radicalExponent_dvd_of_forall_pow_mem⟩
  rw [hk, pow_mul]; exact (baseUnitsSubgroup K Kbar).pow_mem (pow_radicalExponent_mem K Kbar G hg) k

/-- `Algebra.radicalExponent K Kbar G` always divides the relative index
`(Algebra.baseUnitsSubgroup K Kbar).relIndex G`. -/
theorem radicalExponent_dvd_relIndex (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) :
    radicalExponent K Kbar G ∣ (baseUnitsSubgroup K Kbar).relIndex G := by
  by_cases hfin : (baseUnitsSubgroup K Kbar).IsFiniteRelIndex G
  · exact (radicalExponent_dvd_iff K Kbar G).mpr fun _ hg ↦
      Subgroup.mem_subgroupOf.mp (((baseUnitsSubgroup K Kbar).subgroupOf G).pow_index_mem ⟨_, hg⟩)
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, not_ne_iff] at hfin
    rw [hfin]; exact dvd_zero _

/-- The **radical field** `K(G)` inside `Kbar` generated over `K` by the elements of `G`. -/
def adjoinRadicalField (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) : IntermediateField K Kbar :=
  IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))

/-- Definitional unfolding of `Algebra.adjoinRadicalField`. -/
theorem adjoinRadicalField_def (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) :
    adjoinRadicalField K Kbar G = IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) := (rfl)

/-- Every `g ∈ G` lies in `Algebra.adjoinRadicalField K Kbar G`. -/
@[simp]
theorem coe_mem_adjoinRadicalField {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {G : Subgroup Kbarˣ} {g : Kbarˣ} (hg : g ∈ G) : (g : Kbar) ∈ adjoinRadicalField K Kbar G :=
  IntermediateField.subset_adjoin K _ ⟨g, hg, rfl⟩

/-- Every element of `Algebra.radicalGroup K Kbar G` lies in
`Algebra.adjoinRadicalField K Kbar G`. -/
theorem coe_mem_adjoinRadicalField_of_mem_radicalGroup {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] {G : Subgroup Kbarˣ} {u : Kbarˣ} (hu : u ∈ radicalGroup K Kbar G) :
    (u : Kbar) ∈ adjoinRadicalField K Kbar G := by
  obtain ⟨g, hg, k, hk, rfl⟩ := mem_radicalGroup_iff.mp hu
  obtain ⟨a, ha⟩ := mem_baseUnitsSubgroup_iff.mp hk
  rw [Units.val_mul, ← ha]
  exact (adjoinRadicalField K Kbar G).mul_mem
    (coe_mem_adjoinRadicalField hg) (IntermediateField.algebraMap_mem _ a)

/-- `Algebra.adjoinRadicalField K Kbar G ≤ L` holds if and only if `(g : Kbar) ∈ L` for all
`g ∈ G`. -/
theorem adjoinRadicalField_le_iff {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {G : Subgroup Kbarˣ} {L : IntermediateField K Kbar} :
    adjoinRadicalField K Kbar G ≤ L ↔ ∀ g ∈ G, (g : Kbar) ∈ L := by
  rw [adjoinRadicalField_def, IntermediateField.adjoin_le_iff]
  refine ⟨fun h g hg ↦ h ⟨g, hg, rfl⟩, ?_⟩
  rintro h _ ⟨g, hg, hgx⟩; rw [← hgx]; exact h g hg

/-- Monotonicity of `Algebra.adjoinRadicalField`. -/
theorem adjoinRadicalField_mono {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {G H : Subgroup Kbarˣ} (h : G ≤ H) :
    adjoinRadicalField K Kbar G ≤ adjoinRadicalField K Kbar H :=
  adjoinRadicalField_le_iff.mpr fun _ hg ↦ coe_mem_adjoinRadicalField (h hg)

/-- Adjoining `Algebra.radicalGroup K Kbar G` yields the same field as adjoining `G`. -/
@[simp]
theorem adjoinRadicalField_radicalGroup (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) :
    adjoinRadicalField K Kbar (radicalGroup K Kbar G) = adjoinRadicalField K Kbar G :=
  le_antisymm
    (adjoinRadicalField_le_iff.mpr fun _ hu ↦ coe_mem_adjoinRadicalField_of_mem_radicalGroup hu)
    (adjoinRadicalField_mono (le_radicalGroup K Kbar G))

/-- `Algebra.adjoinRadicalField` preserves binary joins. -/
theorem adjoinRadicalField_sup (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G H : Subgroup Kbarˣ) :
    adjoinRadicalField K Kbar (G ⊔ H) =
      adjoinRadicalField K Kbar G ⊔ adjoinRadicalField K Kbar H := by
  refine le_antisymm (adjoinRadicalField_le_iff.mpr fun u hu ↦ ?_)
    (sup_le (adjoinRadicalField_mono le_sup_left) (adjoinRadicalField_mono le_sup_right))
  rw [Subgroup.mem_sup] at hu; obtain ⟨g, hg, h, hh, rfl⟩ := hu; rw [Units.val_mul]
  exact (adjoinRadicalField K Kbar G ⊔ adjoinRadicalField K Kbar H).mul_mem
    ((le_sup_left : adjoinRadicalField K Kbar G ≤ _) (coe_mem_adjoinRadicalField hg))
    ((le_sup_right : adjoinRadicalField K Kbar H ≤ _) (coe_mem_adjoinRadicalField hh))

/-- `Algebra.adjoinRadicalField` of the trivial subgroup is `⊥`. -/
@[simp]
theorem adjoinRadicalField_bot (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] :
    adjoinRadicalField K Kbar (⊥ : Subgroup Kbarˣ) = ⊥ :=
  eq_bot_iff.mpr (adjoinRadicalField_le_iff.mpr fun _ hg ↦ by
    rw [Subgroup.mem_bot.mp hg, Units.val_one]; exact (⊥ : IntermediateField K Kbar).one_mem)

end RadicalInfrastructure

/-! ### 3. Exact Sequences and Exact Index Identity -/

section ExactSequencesAndIndex

variable (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] (G : Subgroup Kbarˣ) (n : ℕ)

private def radicalPowImage : Subgroup (baseUnitsSubgroup K Kbar) :=
  (G.map (powMonoidHom n)).subgroupOf (baseUnitsSubgroup K Kbar) ⊔
    TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n

private lemma radicalPowImage_def :
    radicalPowImage K Kbar G n =
      (G.map (powMonoidHom n)).subgroupOf (baseUnitsSubgroup K Kbar) ⊔
        TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n := (rfl)

private noncomputable def radicalPowHom
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    radicalGroup K Kbar G →* baseUnitsSubgroup K Kbar where
  toFun x := ⟨(x : Kbarˣ) ^ n, pow_mem_baseUnitsSubgroup_of_mem_radicalGroup hpow x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_pow])

private lemma range_radicalPowHom
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (radicalPowHom K Kbar G n hpow).range = radicalPowImage K Kbar G n := by
  ext ⟨b, hb⟩
  simp only [MonoidHom.mem_range, radicalPowImage_def, Subgroup.mem_sup, Subgroup.mem_subgroupOf,
    TauCeti.mem_powerSubgroup_iff, Subgroup.mem_map, powMonoidHom_apply]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg, k, hk, hgk⟩ := mem_radicalGroup_iff.mp x.2
    refine ⟨⟨g ^ n, hpow g hg⟩, ⟨g, hg, rfl⟩, ⟨k, hk⟩ ^ n, ⟨⟨k, hk⟩, rfl⟩, Subtype.ext ?_⟩
    simpa [radicalPowHom, ← hgk, mul_pow] using congrArg Subtype.val hx
  · rintro ⟨⟨u, hu⟩, ⟨g, hg, rfl⟩, ⟨v, hv⟩, ⟨⟨k, hk⟩, hkv⟩, hEq⟩
    refine ⟨⟨g * k, Subgroup.mul_mem _ (le_radicalGroup K Kbar G hg)
      (baseUnitsSubgroup_le_radicalGroup K Kbar G hk)⟩, Subtype.ext ?_⟩
    have hkv' : (v : Kbarˣ) = k ^ n :=
      congrArg (fun z : baseUnitsSubgroup K Kbar ↦ (z : Kbarˣ)) hkv.symm
    simpa [radicalPowHom, mul_pow, hkv'] using congrArg Subtype.val hEq

private noncomputable def radicalQuotientPowMap
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (radicalGroup K Kbar G ⧸
        (baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)) →*
      (radicalPowImage K Kbar G n ⧸
        (TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n).subgroupOf
          (radicalPowImage K Kbar G n)) :=
  QuotientGroup.lift ((baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G))
    ((QuotientGroup.mk' ((TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n).subgroupOf
        (radicalPowImage K Kbar G n))).comp
      ((radicalPowHom K Kbar G n hpow).codRestrict (radicalPowImage K Kbar G n) fun x ↦
        (range_radicalPowHom K Kbar G n hpow).symm ▸ ⟨x, rfl⟩))
    fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, TauCeti.mem_powerSubgroup_iff]
      exact ⟨⟨(x : Kbarˣ), Subgroup.mem_subgroupOf.mp hx⟩, rfl⟩

private lemma radicalQuotientPowMap_surjective
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    Function.Surjective (radicalQuotientPowMap K Kbar G n hpow) := by
  intro q; induction q using QuotientGroup.induction_on with | H y =>
  obtain ⟨x, hx⟩ := ((range_radicalPowHom K Kbar G n hpow).symm ▸ y.2 :
    (y : baseUnitsSubgroup K Kbar) ∈ (radicalPowHom K Kbar G n hpow).range)
  refine ⟨QuotientGroup.mk x, ?_⟩
  change QuotientGroup.mk (⟨(radicalPowHom K Kbar G n hpow) x, _⟩ :
      radicalPowImage K Kbar G n) = QuotientGroup.mk y
  exact congrArg QuotientGroup.mk (Subtype.ext hx)

private lemma ker_radicalQuotientPowMap
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (radicalQuotientPowMap K Kbar G n hpow).ker =
      ((rootsOfUnitySubgroup (radicalGroup K Kbar G) n ⊔
          baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)).map
        (QuotientGroup.mk' ((baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G))) := by
  set H := radicalGroup K Kbar G; set B := baseUnitsSubgroup K Kbar
  ext q; induction q using QuotientGroup.induction_on with | H x =>
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro hx
    have hx' : (radicalPowHom K Kbar G n hpow x) ∈ TauCeti.powerSubgroup B n := by
      change QuotientGroup.mk (⟨(radicalPowHom K Kbar G n hpow) x, _⟩ :
          radicalPowImage K Kbar G n) = 1 at hx
      rwa [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx
    obtain ⟨b, hb⟩ := (TauCeti.mem_powerSubgroup_iff n).mp hx'
    have hbn : (b : Kbarˣ) ^ n = (x : Kbarˣ) ^ n := congrArg (fun u : B ↦ (u : Kbarˣ)) hb
    have hζ_mem : (x : Kbarˣ) * (b : Kbarˣ)⁻¹ ∈ H :=
      H.mul_mem x.2 (H.inv_mem (baseUnitsSubgroup_le_radicalGroup K Kbar G b.2))
    have hζ_pow : ((x : Kbarˣ) * (b : Kbarˣ)⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, hbn, mul_inv_cancel]
    have hsup : (x : Kbarˣ) ∈ rootsOfUnitySubgroup H n ⊔ B := by
      rw [← inv_mul_cancel_right (x : Kbarˣ) (b : Kbarˣ)]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hζ_mem, hζ_pow⟩) (Subgroup.mem_sup_right b.2)
    exact ⟨x, Subgroup.mem_subgroupOf.mpr hsup, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ζ, hζ, b, hb, hζb⟩ := Subgroup.mem_sup.mp (Subgroup.mem_subgroupOf.mp hy)
    have hxy : (x : Kbarˣ)⁻¹ * (y : Kbarˣ) ∈ B :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hyx.symm)
    have hxb : (x : Kbarˣ) = ζ * (b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹) := by
      calc (x : Kbarˣ) = (y : Kbarˣ) * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹ := by group
        _ = (ζ * b) * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹ := by rw [hζb]
        _ = ζ * (b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹) := mul_assoc _ _ _
    change QuotientGroup.mk (⟨(radicalPowHom K Kbar G n hpow) x, _⟩ :
        radicalPowImage K Kbar G n) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, TauCeti.mem_powerSubgroup_iff]
    refine ⟨⟨b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹, B.mul_mem hb (B.inv_mem hxy)⟩, Subtype.ext ?_⟩
    change (b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹) ^ n = (x : Kbarˣ) ^ n
    calc (b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹) ^ n
        = 1 * (b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹) ^ n := (one_mul _).symm
      _ = ζ ^ n * (b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹) ^ n := by rw [hζ.2]
      _ = (ζ * (b * ((x : Kbarˣ)⁻¹ * (y : Kbarˣ))⁻¹)) ^ n := (mul_pow _ _ _).symm
      _ = (x : Kbarˣ) ^ n := by rw [← hxb]

/-- **First exact sequence isomorphism for radical groups**:
`(GKˣ / Kˣ) ⧸ (μ_n(GKˣ)Kˣ / Kˣ) ≃* G^n (Kˣ)^n / (Kˣ)^n`. -/
noncomputable def radicalQuotientModRootsEquiv
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    ((radicalGroup K Kbar G ⧸
        (baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)) ⧸
      ((rootsOfUnitySubgroup (radicalGroup K Kbar G) n ⊔
          baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)).map
        (QuotientGroup.mk' ((baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)))) ≃*
      (↥((G.map (powMonoidHom n)).subgroupOf (baseUnitsSubgroup K Kbar) ⊔
          TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n) ⧸
        (TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n).subgroupOf _) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_radicalQuotientPowMap K Kbar G n hpow).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (radicalQuotientPowMap K Kbar G n hpow)
      (radicalQuotientPowMap_surjective K Kbar G n hpow))

/-- **Second exact sequence isomorphism for radical groups**:
`μ_n(GKˣ) / μ_n(Kˣ) ≃* μ_n(GKˣ)Kˣ / Kˣ`. -/
noncomputable def rootsOfUnityQuotientEquiv :
    (rootsOfUnitySubgroup (radicalGroup K Kbar G) n ⧸
      (rootsOfUnitySubgroup (baseUnitsSubgroup K Kbar) n).subgroupOf
        (rootsOfUnitySubgroup (radicalGroup K Kbar G) n)) ≃*
      (↥(rootsOfUnitySubgroup (radicalGroup K Kbar G) n ⊔ baseUnitsSubgroup K Kbar) ⧸
        (baseUnitsSubgroup K Kbar).subgroupOf
          (rootsOfUnitySubgroup (radicalGroup K Kbar G) n ⊔ baseUnitsSubgroup K Kbar)) := by
  have hsub : (rootsOfUnitySubgroup (baseUnitsSubgroup K Kbar) n).subgroupOf
        (rootsOfUnitySubgroup (radicalGroup K Kbar G) n) =
      (baseUnitsSubgroup K Kbar).subgroupOf (rootsOfUnitySubgroup (radicalGroup K Kbar G) n) := by
    ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hx.2]
  exact (QuotientGroup.quotientMulEquivOfEq hsub).trans
    (QuotientGroup.quotientInfEquivProdNormalQuotient
      (rootsOfUnitySubgroup (radicalGroup K Kbar G) n) (baseUnitsSubgroup K Kbar))

end ExactSequencesAndIndex

end Algebra

namespace Subgroup

open _root_.PaperLib.Algebra

/-- **Exact index identity for radical groups**: for any `n` with `∀ g ∈ G, g ^ n ∈ Kˣ`,
`|GKˣ : Kˣ| = |G^n (Kˣ)^n : (Kˣ)^n| · |μ_n(GKˣ) : μ_n(Kˣ)|`. -/
theorem relIndex_radicalGroup_eq_mul
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] (G : Subgroup Kbarˣ) (n : ℕ)
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (baseUnitsSubgroup K Kbar).relIndex (radicalGroup K Kbar G) =
      (TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n).relIndex
          ((G.map (powMonoidHom n)).subgroupOf (baseUnitsSubgroup K Kbar) ⊔
            TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n) *
        (rootsOfUnitySubgroup (baseUnitsSubgroup K Kbar) n).relIndex
          (rootsOfUnitySubgroup (radicalGroup K Kbar G) n) := by
  set H := radicalGroup K Kbar G; set B := baseUnitsSubgroup K Kbar
  set M := rootsOfUnitySubgroup H n ⊔ B
  have hBM : B ≤ M := le_sup_right
  have hMH : M ≤ H :=
    sup_le (rootsOfUnitySubgroup_le H n) (baseUnitsSubgroup_le_radicalGroup K Kbar G)
  have htower : B.relIndex M * M.relIndex H = B.relIndex H :=
    Subgroup.relIndex_mul_relIndex B M H hBM hMH
  have hleft : B.relIndex M = (rootsOfUnitySubgroup B n).relIndex (rootsOfUnitySubgroup H n) := by
    have hcard := Nat.card_congr (rootsOfUnityQuotientEquiv K Kbar G n).toEquiv
    rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact hcard.symm
  have hright : M.relIndex H =
      (TauCeti.powerSubgroup B n).relIndex (radicalPowImage K Kbar G n) := by
    have hthird := Nat.card_congr
      (QuotientGroup.quotientQuotientEquivQuotient
        (B.subgroupOf H) (M.subgroupOf H) (fun _ hx ↦ hBM hx)).toEquiv
    have hfirst := Nat.card_congr (radicalQuotientModRootsEquiv K Kbar G n hpow).toEquiv
    rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact hthird.symm.trans hfirst
  rw [← htower, hleft, hright, radicalPowImage_def, mul_comm]

end Subgroup

/-! ### 4. Divisibility of the Radical Exponent -/

namespace Algebra

section OrderDivisibility

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]

private lemma zeta_four_sq_eq_neg_one {E : Type*} [Field E] {ζ : E}
    (hζ : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 := by
  have hne : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by decide)
  have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
    calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
  rcases mul_eq_zero.mp hfac with h | h
  · exact False.elim (hne (sub_eq_zero.mp h))
  · exact eq_neg_of_add_eq_zero_left h

private lemma one_add_or_sub_zeta_four_pow_four {E : Type*} [Field E] {ζ u : E}
    (hζ : ζ ^ 2 = -1) (h : u = 1 + ζ ∨ u = 1 - ζ) : u ^ 4 = -4 := by
  rcases h with rfl | rfl
  · calc (1 + ζ) ^ 4 = (1 + 2 * ζ + ζ ^ 2) ^ 2 := by ring
      _ = (2 * ζ) ^ 2 := by rw [hζ]; ring
      _ = 4 * ζ ^ 2 := by ring
      _ = -4 := by rw [hζ]; ring
  · calc (1 - ζ) ^ 4 = (1 - 2 * ζ + ζ ^ 2) ^ 2 := by ring
      _ = (-2 * ζ) ^ 2 := by rw [hζ]; ring
      _ = 4 * ζ ^ 2 := by ring
      _ = -4 := by rw [hζ]; ring

/-- If `p` is prime, `ζ` is a primitive `p`-th root of unity in `Kbarˣ`, and `ζ ∈ GKˣ \ Kˣ`, then
`p` divides `Algebra.radicalExponent K Kbar G`. -/
theorem dvd_radicalExponent_of_isPrimitiveRoot_mem {G : Subgroup Kbarˣ} {p : ℕ}
    (hp : p.Prime) {ζ : Kbarˣ}
    (hζ : IsPrimitiveRoot (ζ : Kbar) p) (hζ_mem : ζ ∈ radicalGroup K Kbar G)
    (hζ_not : ζ ∉ baseUnitsSubgroup K Kbar) :
    p ∣ radicalExponent K Kbar G := by
  classical
  by_cases hex : ∃ m : ℕ, 0 < m ∧ ∀ g ∈ G, g ^ m ∈ baseUnitsSubgroup K Kbar
  · have hn_eq : radicalExponent K Kbar G = Nat.find hex := by
      rw [radicalExponent_def]; exact dite_eq_left hex
    set n := radicalExponent K Kbar G
    have hn_pow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar := hn_eq ▸ (Nat.find_spec hex).2
    have hζn : ζ ^ n ∈ baseUnitsSubgroup K Kbar :=
      pow_mem_baseUnitsSubgroup_of_mem_radicalGroup hn_pow hζ_mem
    by_contra hp_ndvd
    obtain ⟨k, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm hp.one_lt
    have hnk : n * k = p * (n * k / p) + 1 := by
      have h := Nat.div_add_mod (n * k) p; rw [hk.2] at h; exact h.symm
    have hζp : ζ ^ p = 1 := Units.ext (by simpa using hζ.pow_eq_one)
    have hζ_eq : ζ = (ζ ^ n) ^ k := by
      calc ζ = 1 ^ (n * k / p) * ζ ^ 1 := by simp
        _ = (ζ ^ p) ^ (n * k / p) * ζ ^ 1 := by rw [hζp]
        _ = ζ ^ (p * (n * k / p) + 1) := by rw [← pow_mul, ← pow_add]
        _ = (ζ ^ n) ^ k := by rw [← hnk, pow_mul]
    exact hζ_not (hζ_eq ▸ (baseUnitsSubgroup K Kbar).pow_mem hζn k)
  · have h0 : radicalExponent K Kbar G = 0 := by rw [radicalExponent_def]; exact dite_eq_right hex
    rw [h0]; exact dvd_zero p

/-- If `(ringExpChar K).Coprime 2`, `ζ` is a primitive `4`-th root of unity in `Kbarˣ` with
`ζ ∉ Kˣ`, and some `u ∈ GKˣ` satisfies `(u : Kbar) = 1 + ζ` or `(u : Kbar) = 1 - ζ`, then
`4 ∣ Algebra.radicalExponent K Kbar G`. -/
theorem four_dvd_radicalExponent_of_one_add_zeta_four_mem {G : Subgroup Kbarˣ}
    (hcop : (ringExpChar K).Coprime 2) {ζ : Kbarˣ}
    (hζ : IsPrimitiveRoot (ζ : Kbar) 4) (hζ_not : ζ ∉ baseUnitsSubgroup K Kbar)
    {u : Kbarˣ} (hu : u ∈ radicalGroup K Kbar G)
    (hval : (u : Kbar) = 1 + (ζ : Kbar) ∨ (u : Kbar) = 1 - (ζ : Kbar)) :
    4 ∣ radicalExponent K Kbar G := by
  classical
  by_cases hex : ∃ m : ℕ, 0 < m ∧ ∀ g ∈ G, g ^ m ∈ baseUnitsSubgroup K Kbar
  · have hn_eq : radicalExponent K Kbar G = Nat.find hex := by
      rw [radicalExponent_def]; exact dite_eq_left hex
    set n := radicalExponent K Kbar G
    have hn_pow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar := hn_eq ▸ (Nat.find_spec hex).2
    obtain ⟨c, hc⟩ := mem_baseUnitsSubgroup_iff.mp
      (pow_mem_baseUnitsSubgroup_of_mem_radicalGroup hn_pow hu)
    change algebraMap K Kbar c = (u : Kbar) ^ n at hc
    have h2K : (2 : K) ≠ 0 := by
      have hne : NeZero ((2 : ℕ) : Kbar) :=
        neZero_natCast_of_coprime_ringExpChar K Kbar two_pos hcop
      intro h0
      have h0' : (2 : Kbar) = 0 := by rw [← map_ofNat (algebraMap K Kbar) 2, h0, map_zero]
      exact hne.out (by simpa using h0')
    have h2Kbar : (2 : Kbar) ≠ 0 :=
      fun h ↦ h2K ((algebraMap K Kbar).injective (by rw [map_ofNat, h, map_zero]))
    have hζ2 : (ζ : Kbar) ^ 2 = -1 := zeta_four_sq_eq_neg_one hζ
    have hu4 : (u : Kbar) ^ 4 = -4 := one_add_or_sub_zeta_four_pow_four hζ2 hval
    have hur_range : (u : Kbar) ^ (n % 4) ∈ (algebraMap K Kbar).range := by
      have hpow_eq : (u : Kbar) ^ n = (-4 : Kbar) ^ (n / 4) * (u : Kbar) ^ (n % 4) := by
        calc (u : Kbar) ^ n = (u : Kbar) ^ (4 * (n / 4) + n % 4) := by rw [Nat.div_add_mod n 4]
          _ = ((u : Kbar) ^ 4) ^ (n / 4) * (u : Kbar) ^ (n % 4) := by rw [pow_add, pow_mul]
          _ = (-4 : Kbar) ^ (n / 4) * (u : Kbar) ^ (n % 4) := by rw [hu4]
      have hneg4_ne : (-4 : K) ≠ 0 := by
        have h4 : (-4 : K) = -(2 * 2) := by ring
        rw [h4, neg_ne_zero]; exact mul_ne_zero h2K h2K
      have hneg4_Kbar : (-4 : Kbar) ≠ 0 :=
        fun h ↦ hneg4_ne ((algebraMap K Kbar).injective (by rw [map_neg, map_ofNat, h, map_zero]))
      refine ⟨c / (-4 : K) ^ (n / 4), ?_⟩
      rw [map_div₀, map_pow, map_neg, map_ofNat, hc, hpow_eq,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hneg4_Kbar)]
    have hmod_lt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hmod_eq : n % 4 = 0 := by
      by_contra hne
      generalize hr : n % 4 = r at hur_range hmod_lt hne
      interval_cases r
      · exact hne rfl
      · rw [pow_one] at hur_range; obtain ⟨a, ha⟩ := hur_range
        apply hζ_not; rw [mem_baseUnitsSubgroup_iff]
        rcases hval with h | h
        · exact ⟨a - 1, by rw [map_sub, map_one, ha, h, add_sub_cancel_left]⟩
        · exact ⟨1 - a, by rw [map_sub, map_one, ha, h, sub_sub_cancel]⟩
      · obtain ⟨a, ha⟩ := hur_range
        apply hζ_not; rw [mem_baseUnitsSubgroup_iff]
        rcases hval with h | h
        · have hsq : (u : Kbar) ^ 2 = 2 * (ζ : Kbar) := by
            rw [h]; calc (1 + (ζ : Kbar)) ^ 2 = 1 + 2 * (ζ : Kbar) + (ζ : Kbar) ^ 2 := by ring
              _ = 2 * (ζ : Kbar) := by rw [hζ2]; ring
          exact ⟨a / 2, by rw [map_div₀, map_ofNat, ha, hsq, mul_div_cancel_left₀ _ h2Kbar]⟩
        · have hsq : (u : Kbar) ^ 2 = -2 * (ζ : Kbar) := by
            rw [h]; calc (1 - (ζ : Kbar)) ^ 2 = 1 - 2 * (ζ : Kbar) + (ζ : Kbar) ^ 2 := by ring
              _ = -2 * (ζ : Kbar) := by rw [hζ2]; ring
          exact ⟨a / (-2), by
            rw [map_div₀, map_neg, map_ofNat, ha, hsq,
              mul_div_cancel_left₀ _ (neg_ne_zero.mpr h2Kbar)]⟩
      · obtain ⟨a, ha⟩ := hur_range
        apply hζ_not; rw [mem_baseUnitsSubgroup_iff]
        rcases hval with h | h
        · have hcu : (u : Kbar) ^ 3 = 2 * (ζ : Kbar) - 2 := by
            rw [h]; calc (1 + (ζ : Kbar)) ^ 3 =
                  1 + 3 * (ζ : Kbar) + 3 * (ζ : Kbar) ^ 2 + (ζ : Kbar) ^ 2 * (ζ : Kbar) := by ring
              _ = 2 * (ζ : Kbar) - 2 := by rw [hζ2]; ring
          exact ⟨(a + 2) / 2, by
            rw [map_div₀, map_add, map_ofNat, ha, hcu, sub_add_cancel,
              mul_div_cancel_left₀ _ h2Kbar]⟩
        · have hcu : (u : Kbar) ^ 3 = -2 * (ζ : Kbar) - 2 := by
            rw [h]; calc (1 - (ζ : Kbar)) ^ 3 =
                  1 - 3 * (ζ : Kbar) + 3 * (ζ : Kbar) ^ 2 - (ζ : Kbar) ^ 2 * (ζ : Kbar) := by ring
              _ = -2 * (ζ : Kbar) - 2 := by rw [hζ2]; ring
          exact ⟨(a + 2) / (-2), by
            rw [map_div₀, map_add, map_neg, map_ofNat, ha, hcu, sub_add_cancel,
              mul_div_cancel_left₀ _ (neg_ne_zero.mpr h2Kbar)]⟩
    exact Nat.dvd_of_mod_eq_zero hmod_eq
  · have h0 : radicalExponent K Kbar G = 0 := by rw [radicalExponent_def]; exact dite_eq_right hex
    rw [h0]; exact dvd_zero 4

end OrderDivisibility

/-! ### 5. Explicit Example over `ℚ` -/

section RationalWitnesses

/-- Over `ℚ` inside any algebraically closed extension `Kbar`, `1 + ζ₄` generates a radical
subgroup whose radical exponent is `4`. -/
theorem radicalExponent_zpowers_one_add_zeta_four_rat
    (Kbar : Type*) [Field Kbar] [Algebra ℚ Kbar] [IsAlgClosed Kbar] :
    ∃ (z : CoherentRootsOfUnity ℚ Kbar) (u : Kbarˣ),
      (u : Kbar) = 1 + (z.zeta 4 : Kbar) ∧
      radicalExponent ℚ Kbar (Subgroup.zpowers u) = 4 := by
  obtain ⟨z⟩ := CoherentRootsOfUnity.nonempty (K := ℚ) (Kbar := Kbar)
  have hζ4 : IsPrimitiveRoot (z.zeta 4 : Kbar) 4 := z.isPrimitiveRoot 4 (by decide) (by simp)
  have hζ2 : (z.zeta 4 : Kbar) ^ 2 = -1 := zeta_four_sq_eq_neg_one hζ4
  have hζ_not : z.zeta 4 ∉ baseUnitsSubgroup ℚ Kbar := by
    rw [mem_baseUnitsSubgroup_iff]; rintro ⟨q, hq⟩
    have hq2 : q ^ 2 = -1 := (algebraMap ℚ Kbar).injective <| by
      rw [map_pow, hq, hζ2, map_neg, map_one]
    linarith [sq_nonneg q]
  have hpow4_u : (1 + (z.zeta 4 : Kbar)) ^ 4 = -4 :=
    one_add_or_sub_zeta_four_pow_four hζ2 (Or.inl rfl)
  have hu_ne : (1 + (z.zeta 4 : Kbar)) ≠ 0 := by
    intro h0
    have h0' : (algebraMap ℚ Kbar) 4 = 0 := by
      calc (algebraMap ℚ Kbar) 4 = (4 : Kbar) := by norm_num
        _ = -((1 + (z.zeta 4 : Kbar)) ^ 4) := by rw [hpow4_u]; ring
        _ = 0 := by rw [h0]; ring
    have h4 : (4 : ℚ) = 0 := (algebraMap ℚ Kbar).injective (by simpa using h0')
    norm_num at h4
  let u := Units.mk0 (1 + (z.zeta 4 : Kbar)) hu_ne
  refine ⟨z, u, rfl, Nat.dvd_antisymm ?_ ?_⟩
  · refine radicalExponent_dvd_of_forall_pow_mem fun g hg ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hu4 : u ^ 4 ∈ baseUnitsSubgroup ℚ Kbar := by
      rw [mem_baseUnitsSubgroup_iff]; refine ⟨-4, ?_⟩
      simp only [map_neg, map_ofNat, Units.val_pow_eq_pow_val, Units.val_mk0, u]
      exact hpow4_u.symm
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact (baseUnitsSubgroup ℚ Kbar).zpow_mem hu4 k
  · exact four_dvd_radicalExponent_of_one_add_zeta_four_mem (by simp) hζ4 hζ_not
      (le_radicalGroup ℚ Kbar (Subgroup.zpowers u) (Subgroup.mem_zpowers u)) (Or.inl rfl)

end RationalWitnesses

end Algebra

end PaperLib

end
