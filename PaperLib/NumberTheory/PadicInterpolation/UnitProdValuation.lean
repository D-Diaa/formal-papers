module

public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic

import Mathlib.Data.Nat.Totient

/-!
# Unit-Product Valuation Estimates

This module develops two reusable $p$-adic valuation tools:

1. **Unit-product valuation exponents and radii**: for a prime $p$ and $n, m \in \mathbb{N}$, the
   exponent $\nu_{n, m} = m p^{n - m} + \sum_{k = 1}^{m - 1} k (p - 1) p^{n - (k + 1)}$ and radius
   $\rho_{n, m} = p^{-\nu_{n, m}}$, together with the step identity
   $\nu_{n, m + 1} - \nu_{n, m} = p^{n - (m + 1)}$, the radius ratio
   $\rho_{n, m} / \rho_{n, m + 1} = p^{p^{n - (m + 1)}}$, and the congruence fibre count for
   $(\mathbb{Z}/p^n\mathbb{Z})^\times \to (\mathbb{Z}/p^k\mathbb{Z})^\times$.
2. **Unit-congruence polynomial valuation inequalities**: for a valuation $v$ on a commutative ring
   $A$ with $v(p) < 1$ and unit-indexed elements $c_\lambda$ congruent to $\lambda c_1 \pmod{p^n}$,
   the equivalence
   $v(\prod_\lambda (T - c_\lambda)) \le v(p^{\nu_{n, m}}) \iff$
   $\exists \lambda,\, v(T - c_\lambda) \le v(p^m)$,
   its comparison across levels $1 \le m \le n$, and its pullback to `TauCeti.ValuationSpectrum A`.

## Main declarations

- `Padic.padicUnitProdExp`, `Padic.padicUnitProdExp_def`, `Padic.padicUnitProdExp_zero`,
  `Padic.padicUnitProdExp_one`, `Padic.padicUnitProdExp_succ`, `Padic.padicUnitProdExp_succ_sub`,
  `Padic.padicUnitProdExp_strictMono`.
- `Padic.padicUnitProdRadius`, `Padic.padicUnitProdRadius_def`, `Padic.padicUnitProdRadius_zero`,
  `Padic.padicUnitProdRadius_pos`, `Padic.padicUnitProdRadius_div_succ`.
- `Padic.card_units_congr_pow`, `Padic.card_units_exact_pow`.
- `Valuation.val_unitProd_le_iff`, `Valuation.val_unitProd_le_iff_of_subring`,
  `Valuation.val_unitProd_le_iff_of_congr`, `Valuation.val_unitProd_le_iff_of_congr_subring`,
  `Valuation.spv_unitProd_vle_iff`.
-/

namespace Padic

section UnitProdExp

/-- The unit-product valuation exponent
$\nu_{n, m} = m p^{n - m} + \sum_{k = 1}^{m - 1} k (p - 1) p^{n - (k + 1)}$. -/
public def padicUnitProdExp (p n m : ℕ) : ℕ :=
  m * p ^ (n - m) + ∑ k ∈ Finset.Ico 1 m, k * (p - 1) * p ^ (n - (k + 1))

public theorem padicUnitProdExp_def (p n m : ℕ) :
    padicUnitProdExp p n m =
      m * p ^ (n - m) + ∑ k ∈ Finset.Ico 1 m, k * (p - 1) * p ^ (n - (k + 1)) := by rfl

@[simp, grind =]
public theorem padicUnitProdExp_zero (p n : ℕ) : padicUnitProdExp p n 0 = 0 := by
  simp [padicUnitProdExp_def]

@[simp, grind =]
public theorem padicUnitProdExp_one (p n : ℕ) : padicUnitProdExp p n 1 = p ^ (n - 1) := by
  simp [padicUnitProdExp_def]

/-- One-step recurrence for the unit-product valuation exponent when `m < n`:
$\nu_{n, m + 1} = \nu_{n, m} + p^{n - (m + 1)}$. -/
public theorem padicUnitProdExp_succ {p n m : ℕ} (hp : 1 ≤ p) (h : m < n) :
    padicUnitProdExp p n (m + 1) = padicUnitProdExp p n m + p ^ (n - (m + 1)) := by
  cases m with
  | zero => simp [padicUnitProdExp_def]
  | succ m =>
    have hpow : p ^ (n - (m + 1)) = p * p ^ (n - (m + 2)) := by
      rw [← pow_succ']; congr 1; omega
    have h1 : (m + 1) * (p - 1) + (m + 2) = (m + 1) * p + 1 := by zify [hp]; ring
    rw [padicUnitProdExp_def, padicUnitProdExp_def,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), hpow]
    calc
      (m + 2) * p ^ (n - (m + 2)) +
          ((∑ k ∈ Finset.Ico 1 (m + 1), k * (p - 1) * p ^ (n - (k + 1))) +
            (m + 1) * (p - 1) * p ^ (n - (m + 2)))
        = ((m + 1) * (p - 1) + (m + 2)) * p ^ (n - (m + 2)) +
            ∑ k ∈ Finset.Ico 1 (m + 1), k * (p - 1) * p ^ (n - (k + 1)) := by ring
      _ = ((m + 1) * p + 1) * p ^ (n - (m + 2)) +
            ∑ k ∈ Finset.Ico 1 (m + 1), k * (p - 1) * p ^ (n - (k + 1)) := by rw [h1]
      _ = (m + 1) * (p * p ^ (n - (m + 2))) +
            (∑ k ∈ Finset.Ico 1 (m + 1), k * (p - 1) * p ^ (n - (k + 1))) +
            p ^ (n - (m + 2)) := by ring

/-- Exact step difference for the unit-product valuation exponent when `m < n`. -/
public theorem padicUnitProdExp_succ_sub {p n m : ℕ} (hp : 1 ≤ p) (h : m < n) :
    padicUnitProdExp p n (m + 1) - padicUnitProdExp p n m = p ^ (n - (m + 1)) := by
  rw [padicUnitProdExp_succ hp h, Nat.add_sub_cancel_left]

/-- For `1 ≤ p`, `m ↦ padicUnitProdExp p n m` is strictly increasing on `ℕ`. -/
public theorem padicUnitProdExp_strictMono {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    StrictMono (padicUnitProdExp p n) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  by_cases hmn : m < n
  · rw [padicUnitProdExp_succ hp hmn]
    exact Nat.lt_add_of_pos_right (pow_pos (by omega) _)
  · cases m with
    | zero =>
      simp only [padicUnitProdExp_zero, zero_add, padicUnitProdExp_one]
      exact pow_pos (by omega) _
    | succ m =>
      have h1 : n - (m + 1) = 0 := by omega
      have h2 : n - (m + 2) = 0 := by omega
      rw [padicUnitProdExp_def, padicUnitProdExp_def,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), h1, h2]
      simp only [pow_zero, mul_one]
      omega

/-- The unit-product radius $\rho_{n, m} = p^{-\nu_{n, m}} \in \mathbb{R}$. -/
public noncomputable def padicUnitProdRadius (p n m : ℕ) : ℝ :=
  (p : ℝ) ^ (-(padicUnitProdExp p n m : ℤ))

public theorem padicUnitProdRadius_def (p n m : ℕ) :
    padicUnitProdRadius p n m = (p : ℝ) ^ (-(padicUnitProdExp p n m : ℤ)) := by rfl

@[simp, grind =]
public theorem padicUnitProdRadius_zero (p n : ℕ) : padicUnitProdRadius p n 0 = 1 := by
  simp [padicUnitProdRadius_def]

/-- Positivity of the unit-product radius when `0 < p`. -/
public theorem padicUnitProdRadius_pos {p : ℕ} (hp : 0 < p) (n m : ℕ) :
    0 < padicUnitProdRadius p n m := by
  rw [padicUnitProdRadius_def]
  exact zpow_pos (Nat.cast_pos.mpr hp) _

/-- Ratio of consecutive unit-product radii when `m < n`:
$\rho_{n, m} / \rho_{n, m + 1} = p^{p^{n - (m + 1)}}$. -/
public theorem padicUnitProdRadius_div_succ {p n m : ℕ} [hp : Fact p.Prime] (h : m < n) :
    padicUnitProdRadius p n m / padicUnitProdRadius p n (m + 1) =
      (p : ℝ) ^ (p ^ (n - (m + 1))) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [padicUnitProdRadius_def, padicUnitProdRadius_def, ← zpow_sub₀ hp0,
    padicUnitProdExp_succ hp.out.one_lt.le h]
  have hexp :
      -(padicUnitProdExp p n m : ℤ) -
          -((padicUnitProdExp p n m + p ^ (n - (m + 1)) : ℕ) : ℤ) =
        ((p ^ (n - (m + 1)) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hexp, zpow_natCast]

end UnitProdExp

section UnitCongruenceCount

private theorem card_fibre_monoidHom {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq H] (f : G →* H) (hf : Function.Surjective f) (g₀ : G) :
    (Finset.univ.filter fun g : G ↦ f g = f g₀).card * Fintype.card H = Fintype.card G := by
  classical
  have hfib : ∀ h : H, (Finset.univ.filter fun g : G ↦ f g = h).card =
      (Finset.univ.filter fun g : G ↦ f g = f g₀).card := fun h ↦ by
    obtain ⟨g₁, rfl⟩ := hf h
    refine Finset.card_bij (fun g _ ↦ g₁⁻¹ * g * g₀) ?_ ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; simp [hg]
    · intro a _ b _ hab; exact mul_left_cancel (mul_right_cancel hab)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g₁ * (g * g₀⁻¹), ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv, hg]; group
  have hsum :
      ∑ h : H, (Finset.univ.filter fun g : G ↦ f g = h).card = Fintype.card G := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise
      (f := fun g : G ↦ f g) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  calc
    (Finset.univ.filter fun g : G ↦ f g = f g₀).card * Fintype.card H
      = ∑ _h : H, (Finset.univ.filter fun g : G ↦ f g = f g₀).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ h : H, (Finset.univ.filter fun g : G ↦ f g = h).card :=
          Finset.sum_congr rfl fun h _ ↦ (hfib h).symm
    _ = Fintype.card G := hsum

/-- For a prime `p` and `1 ≤ k ≤ n`, each fibre of the canonical reduction homomorphism
$(\mathbb{Z}/p^n\mathbb{Z})^\times \to (\mathbb{Z}/p^k\mathbb{Z})^\times$ has cardinality
$p^{n - k}$. -/
public theorem card_units_congr_pow {p : ℕ} [hp : Fact p.Prime] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (μ : (ZMod (p ^ n))ˣ) :
    (Finset.univ.filter fun l : (ZMod (p ^ n))ˣ ↦
      ZMod.unitsMap (pow_dvd_pow p hkn) l = ZMod.unitsMap (pow_dvd_pow p hkn) μ).card =
      p ^ (n - k) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have hmul := card_fibre_monoidHom (ZMod.unitsMap (pow_dvd_pow p hkn))
    (ZMod.unitsMap_surjective (pow_dvd_pow p hkn)) μ
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp.out (by omega : 0 < k),
    Nat.totient_prime_pow hp.out (by omega : 0 < n)] at hmul
  have hpos : 0 < p ^ (k - 1) * (p - 1) :=
    mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt)
  have hpow : p ^ (n - 1) * (p - 1) = p ^ (n - k) * (p ^ (k - 1) * (p - 1)) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- For a prime `p` and `1 ≤ k < n`, the shell of units congruent to `μ` modulo `p ^ k` but not
modulo `p ^ (k + 1)` has cardinality `(p - 1) * p ^ (n - (k + 1))`. -/
theorem card_units_exact_pow {p : ℕ} [hp : Fact p.Prime] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (μ : (ZMod (p ^ n))ˣ) :
    (Finset.univ.filter fun l : (ZMod (p ^ n))ˣ ↦
      ZMod.unitsMap (pow_dvd_pow p hkn.le) l = ZMod.unitsMap (pow_dvd_pow p hkn.le) μ ∧
      ZMod.unitsMap (pow_dvd_pow p hkn) l ≠ ZMod.unitsMap (pow_dvd_pow p hkn) μ).card =
      (p - 1) * p ^ (n - (k + 1)) := by
  let S₁ := Finset.univ.filter fun l : (ZMod (p ^ n))ˣ ↦
    ZMod.unitsMap (pow_dvd_pow p hkn.le) l = ZMod.unitsMap (pow_dvd_pow p hkn.le) μ
  let S₂ := Finset.univ.filter fun l : (ZMod (p ^ n))ˣ ↦
    ZMod.unitsMap (pow_dvd_pow p hkn) l = ZMod.unitsMap (pow_dvd_pow p hkn) μ
  have hsub : S₂ ⊆ S₁ := fun l hl ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rw [(ZMod.unitsMap_comp (pow_dvd_pow p (Nat.le_succ k)) (pow_dvd_pow p hkn)).symm]
    exact congrArg (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ k))) hl
  have hsdiff :
      (Finset.univ.filter fun l : (ZMod (p ^ n))ˣ ↦
        ZMod.unitsMap (pow_dvd_pow p hkn.le) l = ZMod.unitsMap (pow_dvd_pow p hkn.le) μ ∧
        ZMod.unitsMap (pow_dvd_pow p hkn) l ≠ ZMod.unitsMap (pow_dvd_pow p hkn) μ) = S₁ \ S₂ := by
    ext l; simp [S₁, S₂]
  rw [hsdiff, Finset.card_sdiff_of_subset hsub,
    card_units_congr_pow hk1 hkn.le μ, card_units_congr_pow (by omega) hkn μ]
  have hpow : p ^ (n - k) = p * p ^ (n - (k + 1)) := by rw [← pow_succ']; congr 1; omega
  rw [hpow]
  zify [hp.out.one_lt.le, Nat.le_mul_of_pos_left (p ^ (n - (k + 1))) hp.out.pos]
  ring

end UnitCongruenceCount

end Padic

namespace Valuation

section UnitProdInequality

variable {A Γ₀ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ₀]

private lemma map_natCast_le_one (v : Valuation A Γ₀) (n : ℕ) : v (n : A) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)

private lemma map_intCast_le_one (v : Valuation A Γ₀) (a : ℤ) : v (a : A) ≤ 1 := by
  cases a with
  | ofNat n => simpa using map_natCast_le_one v n
  | negSucc n => rw [Int.cast_negSucc, Valuation.map_neg]; simpa using map_natCast_le_one v (n + 1)

private lemma map_intCast_eq_one_of_not_dvd {p : ℕ} [hp : Fact p.Prime]
    (v : Valuation A Γ₀) (hvp : v (p : A) < 1) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    v (a : A) = 1 := by
  obtain ⟨u, w, huw⟩ :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp.out)).mpr ha).symm
  have hcast : (u : A) * (a : A) + (w : A) * (p : A) = 1 := by
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → A) huw
  have hwp : v ((w : A) * (p : A)) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (map_intCast_le_one v w) zero_le).trans_lt
      (by simpa using hvp)
  have hua : v ((u : A) * (a : A)) = 1 := by
    rw [eq_sub_of_add_eq hcast]; exact v.map_one_sub_of_lt hwp
  apply le_antisymm (map_intCast_le_one v a)
  by_contra hlt
  push Not at hlt
  have hlt' : v ((u : A) * (a : A)) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (map_intCast_le_one v u) zero_le).trans_lt
      (by simpa using hlt)
  exact hlt'.ne hua

private lemma map_intCast_eq_pow_padicValInt {p : ℕ} [Fact p.Prime]
    (v : Valuation A Γ₀) (hvp : v (p : A) < 1) {a : ℤ} (ha : a ≠ 0) :
    v (a : A) = v ((p : A) ^ padicValInt p a) := by
  obtain ⟨b, hb⟩ := padicValInt_dvd (p := p) a
  have hndvd : ¬ (p : ℤ) ∣ b := fun ⟨c, hc⟩ ↦ by
    have hpow : (p : ℤ) ^ (padicValInt p a + 1) ∣ a := ⟨c, by
      calc a = (p : ℤ) ^ padicValInt p a * ((p : ℤ) * c) := hc ▸ hb
        _ = (p : ℤ) ^ (padicValInt p a + 1) * c := by rw [pow_succ]; ring⟩
    rcases (padicValInt_dvd_iff (p := p) (padicValInt p a + 1) a).mp hpow with rfl | hle
    · exact ha rfl
    · omega
  have ha_cast : (a : A) = (p : A) ^ padicValInt p a * (b : A) := by
    simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using congrArg (Int.cast : ℤ → A) hb
  rw [ha_cast, map_mul, map_intCast_eq_one_of_not_dvd v hvp hndvd, mul_one]

private lemma unitsMap_eq_iff_pow_dvd {p : ℕ} [hp : Fact p.Prime] {n k : ℕ} (hkn : k ≤ n)
    (l μ : (ZMod (p ^ n))ˣ) :
    ZMod.unitsMap (pow_dvd_pow p hkn) l = ZMod.unitsMap (pow_dvd_pow p hkn) μ ↔
      ((p : ℤ) ^ k) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hcast : ∀ u : (ZMod (p ^ n))ˣ,
      ((ZMod.unitsMap (pow_dvd_pow p hkn) u : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
        (u.val.val : ZMod (p ^ k)) := fun u ↦ by
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (R := ZMod (p ^ k)) (h := pow_dvd_pow p hkn)]
    conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ n))]
    rw [map_natCast]
  rw [← Units.val_inj, hcast l, hcast μ]
  have hsub : ((l.val.val : ZMod (p ^ k)) = (μ.val.val : ZMod (p ^ k))) ↔
      (((l.val.val : ℤ) - (μ.val.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
  rw [hsub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

private lemma padicValInt_units_sub_lt {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    {l μ : (ZMod (p ^ n))ˣ} (hne : l ≠ μ) :
    padicValInt p ((l.val.val : ℤ) - (μ.val.val : ℤ)) < n := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  by_contra hge
  push Not at hge
  have hdvd : (p : ℤ) ^ n ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ)) :=
    (padicValInt_dvd_iff (p := p) n _).mpr (Or.inr hge)
  have hlt1 : l.val.val < p ^ n := ZMod.val_lt _
  have hlt2 : μ.val.val < p ^ n := ZMod.val_lt _
  have hval_ne : (l.val.val : ℤ) - (μ.val.val : ℤ) ≠ 0 := fun h0 ↦
    hne (Units.ext (ZMod.val_injective (p ^ n) (by omega)))
  have habs_lt : ((l.val.val : ℤ) - (μ.val.val : ℤ)).natAbs < p ^ n := by omega
  have hdvd_nat : p ^ n ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ)).natAbs :=
    Int.ofNat_dvd.mp (by simpa [Nat.cast_pow] using Int.dvd_natAbs.mpr hdvd)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hval_ne) hdvd_nat
  omega

private lemma pow_lt_pow_of_pos_of_lt_one {g : Γ₀} (hg0 : 0 < g) (hg1 : g < 1)
    {a b : ℕ} (hab : a < b) : g ^ b < g ^ a := by
  rw [(Nat.add_sub_cancel' hab.le).symm, pow_add]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (pow_lt_one₀ hg0.le hg1 (by omega)) (pow_pos hg0 a)

private lemma pow_le_pow_of_le_one {g : Γ₀} (hg1 : g ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    g ^ b ≤ g ^ a := by
  rw [(Nat.add_sub_cancel' hab).symm, pow_add]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hg1) zero_le

private lemma prod_lt_prod_of_pos {ι : Type*} {s : Finset ι} {f g : ι → Γ₀}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hfg a (Finset.mem_insert_self a ∅)
    · have h1 := hfg a (Finset.mem_insert_self a t)
      have h2 := ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      have hga : 0 < g a := (hf a (Finset.mem_insert_self a t)).trans h1
      have hft : 0 < ∏ i ∈ t, f i :=
        Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact (mul_lt_mul_of_pos_right h1 hft).trans (mul_lt_mul_of_pos_left h2 hga)

private lemma val_sub_c_eq_of_ne {p : ℕ} [hp : Fact p.Prime] {v : Valuation A Γ₀}
    (hvp : v (p : A) < 1) (hvp0 : v (p : A) ≠ 0) {n : ℕ}
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, v (c l - (l.val.val : A) * c 1) ≤ v ((p : A) ^ n))
    {l μ : (ZMod (p ^ n))ˣ} (hne : l ≠ μ) :
    v (c l - c μ) = v ((p : A) ^ padicValInt p ((l.val.val : ℤ) - (μ.val.val : ℤ))) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  set d : ℤ := (l.val.val : ℤ) - (μ.val.val : ℤ)
  have hd_ne : d ≠ 0 := fun h0 ↦ hne (Units.ext (ZMod.val_injective (p ^ n) (by omega)))
  have hmain : v ((d : A) * c 1) = v ((p : A) ^ padicValInt p d) := by
    rw [map_mul, hc1, mul_one]; exact map_intCast_eq_pow_padicValInt v hvp hd_ne
  have herr :
      v ((c l - (l.val.val : A) * c 1) - (c μ - (μ.val.val : A) * c 1)) < v ((d : A) * c 1) := by
    calc
      v ((c l - (l.val.val : A) * c 1) - (c μ - (μ.val.val : A) * c 1))
        ≤ v ((p : A) ^ n) := v.map_sub_le (hc l) (hc μ)
      _ = v (p : A) ^ n := map_pow v _ _
      _ < v (p : A) ^ padicValInt p d :=
        pow_lt_pow_of_pos_of_lt_one (zero_lt_iff.mpr hvp0) hvp (padicValInt_units_sub_lt hne)
      _ = v ((d : A) * c 1) := by rw [hmain, map_pow]
  have hdecomp :
      c l - c μ =
        ((d : A) * c 1) + ((c l - (l.val.val : A) * c 1) - (c μ - (μ.val.val : A) * c 1)) := by
    simp only [d, Int.cast_sub, Int.cast_natCast]; ring
  rw [hdecomp, v.map_add_eq_of_lt_left herr, hmain]

private lemma val_sub_c_le_of_dvd {p : ℕ} [Fact p.Prime] {v : Valuation A Γ₀}
    (hvp : v (p : A) < 1) {n m : ℕ} (hm : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, v (c l - (l.val.val : A) * c 1) ≤ v ((p : A) ^ n))
    {l μ : (ZMod (p ^ n))ˣ}
    (hdvd : ((p : ℤ) ^ m) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ))) :
    v (c l - c μ) ≤ v ((p : A) ^ m) := by
  obtain ⟨q, hq⟩ := hdvd
  have hq' : (l.val.val : A) - (μ.val.val : A) = (p : A) ^ m * (q : A) := by
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → A) hq
  have hdecomp :
      c l - c μ =
        ((p : A) ^ m * (q : A) * c 1) +
          ((c l - (l.val.val : A) * c 1) - (c μ - (μ.val.val : A) * c 1)) := by
    rw [← hq']; ring
  rw [hdecomp]
  refine v.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hc1, mul_one]
    exact (mul_le_mul_of_nonneg_left (map_intCast_le_one v q) zero_le).trans_eq (mul_one _)
  · exact (v.map_sub_le (hc l) (hc μ)).trans (by
      rw [map_pow, map_pow]; exact pow_le_pow_of_le_one hvp.le hm)

private def unitCongr (p n m : ℕ) [NeZero (p ^ n)] (μ : (ZMod (p ^ n))ˣ) :
    Finset (ZMod (p ^ n))ˣ :=
  Finset.univ.filter fun l ↦ ((p : ℤ) ^ m) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ))

private def unitShell (p n k : ℕ) [NeZero (p ^ n)] (μ : (ZMod (p ^ n))ˣ) :
    Finset (ZMod (p ^ n))ˣ :=
  Finset.univ.filter fun l ↦
    ((p : ℤ) ^ k) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ)) ∧
      ¬ ((p : ℤ) ^ (k + 1)) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ))

private lemma card_unitCongr {p : ℕ} [Fact p.Prime] {n m : ℕ} [NeZero (p ^ n)]
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (μ : (ZMod (p ^ n))ˣ) :
    (unitCongr p n m μ).card = p ^ (n - m) := by
  have heq : unitCongr p n m μ = Finset.univ.filter fun l : (ZMod (p ^ n))ˣ ↦
      ZMod.unitsMap (pow_dvd_pow p hmn) l = ZMod.unitsMap (pow_dvd_pow p hmn) μ := by
    ext l; simp only [unitCongr, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (unitsMap_eq_iff_pow_dvd hmn l μ).symm
  rw [heq]; exact Padic.card_units_congr_pow hm1 hmn μ

private lemma card_unitShell {p : ℕ} [Fact p.Prime] {n k : ℕ} [NeZero (p ^ n)]
    (hk1 : 1 ≤ k) (hkn : k < n) (μ : (ZMod (p ^ n))ˣ) :
    (unitShell p n k μ).card = (p - 1) * p ^ (n - (k + 1)) := by
  have heq : unitShell p n k μ = Finset.univ.filter fun l : (ZMod (p ^ n))ˣ ↦
      ZMod.unitsMap (pow_dvd_pow p hkn.le) l = ZMod.unitsMap (pow_dvd_pow p hkn.le) μ ∧
      ZMod.unitsMap (pow_dvd_pow p hkn) l ≠ ZMod.unitsMap (pow_dvd_pow p hkn) μ := by
    ext l; simp only [unitShell, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [unitsMap_eq_iff_pow_dvd hkn.le l μ, ne_eq, unitsMap_eq_iff_pow_dvd hkn l μ]
  rw [heq]; exact Padic.card_units_exact_pow hk1 hkn μ

private lemma prod_shell_partition {p n m : ℕ} [NeZero (p ^ n)] (hm1 : 1 ≤ m)
    (μ : (ZMod (p ^ n))ˣ) (f : (ZMod (p ^ n))ˣ → Γ₀) :
    ∏ l : (ZMod (p ^ n))ˣ, f l =
      (∏ l ∈ unitCongr p n m μ, f l) *
      (∏ l ∈ unitShell p n 0 μ, f l) *
      ∏ k ∈ Finset.Ico 1 m, ∏ l ∈ unitShell p n k μ, f l := by
  classical
  induction m, hm1 using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    have h0 : unitShell p n 0 μ = Finset.univ.filter (fun l : (ZMod (p ^ n))ˣ ↦
        ¬ ((p : ℤ) ^ 1) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ))) := by
      ext l; simp [unitShell]
    rw [h0]; exact (Finset.prod_filter_mul_prod_filter_not Finset.univ _ f).symm
  | succ m hm1 ih =>
    rw [ih, Finset.prod_Ico_succ_top hm1]
    have h1 : (unitCongr p n m μ).filter (fun l ↦
        ((p : ℤ) ^ (m + 1)) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ))) =
        unitCongr p n (m + 1) μ := by
      ext l; simp only [unitCongr, Finset.mem_filter, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      exact fun h ↦ dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ m)) h
    have h2 : (unitCongr p n m μ).filter (fun l ↦
        ¬ ((p : ℤ) ^ (m + 1)) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ))) =
        unitShell p n m μ := by ext l; simp [unitCongr, unitShell]
    have hsplit : ∏ l ∈ unitCongr p n m μ, f l =
        (∏ l ∈ unitCongr p n (m + 1) μ, f l) * (∏ l ∈ unitShell p n m μ, f l) := by
      rw [← h1, ← h2]
      exact (Finset.prod_filter_mul_prod_filter_not (unitCongr p n m μ) _ f).symm
    rw [hsplit]; ac_rfl

private lemma val_unitProd_le_of_exists {p : ℕ} [hp : Fact p.Prime] {v : Valuation A Γ₀}
    (hvp : v (p : A) < 1) {n m : ℕ} [NeZero (p ^ n)] (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, v (c l - (l.val.val : A) * c 1) ≤ v ((p : A) ^ n))
    (hc_le : ∀ l : (ZMod (p ^ n))ˣ, v (c l) ≤ 1)
    {T : A} {μ : (ZMod (p ^ n))ˣ} (hμ : v (T - c μ) ≤ v ((p : A) ^ m)) :
    ∏ l : (ZMod (p ^ n))ˣ, v (T - c l) ≤ v ((p : A) ^ Padic.padicUnitProdExp p n m) := by
  rw [prod_shell_partition hm1 μ (fun l ↦ v (T - c l)), map_pow,
    Padic.padicUnitProdExp_def, pow_add]
  have hJm : ∏ l ∈ unitCongr p n m μ, v (T - c l) ≤ v (p : A) ^ (m * p ^ (n - m)) := by
    calc
      ∏ l ∈ unitCongr p n m μ, v (T - c l)
        ≤ ∏ _l ∈ unitCongr p n m μ, v ((p : A) ^ m) :=
          Finset.prod_le_prod fun l hl ↦ by
            simp only [unitCongr, Finset.mem_filter, Finset.mem_univ, true_and] at hl
            rw [show T - c l = (T - c μ) + (c μ - c l) by ring]
            exact v.map_add_le hμ
              (val_sub_c_le_of_dvd hvp hmn hc1 hc (dvd_neg.mp (by simpa using hl)))
      _ = v (p : A) ^ (m * p ^ (n - m)) := by
          rw [Finset.prod_const, card_unitCongr hm1 hmn μ, map_pow, pow_mul]
  have hS0 : ∏ l ∈ unitShell p n 0 μ, v (T - c l) ≤ 1 := by
    rw [show (1 : Γ₀) = ∏ _l ∈ unitShell p n 0 μ, (1 : Γ₀) by simp]
    refine Finset.prod_le_prod fun l _ ↦ ?_
    rw [show T - c l = (T - c μ) + (c μ - c l) by ring]
    exact v.map_add_le (hμ.trans (by rw [map_pow]; exact pow_le_one₀ zero_le hvp.le))
      (v.map_sub_le (hc_le μ) (hc_le l))
  have hSh :
      ∏ k ∈ Finset.Ico 1 m, ∏ l ∈ unitShell p n k μ, v (T - c l) ≤
        v (p : A) ^ (∑ k ∈ Finset.Ico 1 m, k * (p - 1) * p ^ (n - (k + 1))) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm : k < m := (Finset.mem_Ico.mp hk).2
    have hkn : k < n := hkm.trans_le hmn
    calc
      ∏ l ∈ unitShell p n k μ, v (T - c l)
        ≤ ∏ _l ∈ unitShell p n k μ, v ((p : A) ^ k) :=
          Finset.prod_le_prod fun l hl ↦ by
            simp only [unitShell, Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hμk : v (T - c μ) ≤ v ((p : A) ^ k) :=
              hμ.trans (by rw [map_pow, map_pow]; exact pow_le_pow_of_le_one hvp.le hkm.le)
            rw [show T - c l = (T - c μ) + (c μ - c l) by ring]
            exact v.map_add_le hμk
              (val_sub_c_le_of_dvd hvp hkn.le hc1 hc (dvd_neg.mp (by simpa using hl.1)))
      _ = v (p : A) ^ (k * (p - 1) * p ^ (n - (k + 1))) := by
          rw [Finset.prod_const, card_unitShell hk1 hkn μ, map_pow, ← pow_mul, mul_assoc]
  calc
    (∏ l ∈ unitCongr p n m μ, v (T - c l)) * (∏ l ∈ unitShell p n 0 μ, v (T - c l)) *
        ∏ k ∈ Finset.Ico 1 m, ∏ l ∈ unitShell p n k μ, v (T - c l)
      ≤ v (p : A) ^ (m * p ^ (n - m)) * 1 *
          v (p : A) ^ (∑ k ∈ Finset.Ico 1 m, k * (p - 1) * p ^ (n - (k + 1))) := by gcongr
    _ = v (p : A) ^ (m * p ^ (n - m)) *
          v (p : A) ^ (∑ k ∈ Finset.Ico 1 m, k * (p - 1) * p ^ (n - (k + 1))) := by rw [mul_one]

private lemma exists_val_sub_le_of_val_unitProd_le {p : ℕ} [hp : Fact p.Prime]
    {v : Valuation A Γ₀} (hvp : v (p : A) < 1) (hvp0 : v (p : A) ≠ 0)
    {n m : ℕ} [NeZero (p ^ n)] (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, v (c l - (l.val.val : A) * c 1) ≤ v ((p : A) ^ n))
    {T : A} (hprod : ∏ l : (ZMod (p ^ n))ˣ, v (T - c l) ≤
      v ((p : A) ^ Padic.padicUnitProdExp p n m)) :
    ∃ l : (ZMod (p ^ n))ˣ, v (T - c l) ≤ v ((p : A) ^ m) := by
  classical
  have hvp_pos : 0 < v (p : A) := zero_lt_iff.mpr hvp0
  by_contra hall
  push Not at hall
  obtain ⟨μ, -, hμ_min⟩ :=
    Finset.exists_min_image Finset.univ (fun l : (ZMod (p ^ n))ˣ ↦ v (T - c l))
      ⟨1, Finset.mem_univ 1⟩
  set γ : Γ₀ := v (T - c μ)
  by_cases hγ1 : 1 < γ
  · have hgt : 1 < ∏ l : (ZMod (p ^ n))ˣ, v (T - c l) := by
      simpa using prod_lt_prod_of_pos ⟨1, Finset.mem_univ 1⟩
        (fun _ _ ↦ zero_lt_one) (fun l _ ↦ hγ1.trans_le (hμ_min l (Finset.mem_univ l)))
    have hle1 : v ((p : A) ^ Padic.padicUnitProdExp p n m) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ hvp_pos.le hvp.le
    exact (hle1.trans_lt hgt).not_ge hprod
  push Not at hγ1
  have hex : ∃ r : ℕ, 1 ≤ r ∧ v ((p : A) ^ r) < γ := ⟨m, hm1, hall μ⟩
  set r := Nat.find hex
  have hr_spec : 1 ≤ r ∧ v ((p : A) ^ r) < γ := Nat.find_spec hex
  have hrm : r ≤ m := Nat.find_min' hex ⟨hm1, hall μ⟩
  have hrn : r ≤ n := hrm.trans hmn
  have hγ_le_pred : γ ≤ v ((p : A) ^ (r - 1)) := by
    by_cases hr1 : r = 1
    · simp [hr1, hγ1]
    · have hnot := Nat.find_min hex (by omega : r - 1 < r)
      push Not at hnot; exact hnot (by omega)
  rw [prod_shell_partition hr_spec.1 μ (fun l ↦ v (T - c l))] at hprod
  have hJr_gt : v (p : A) ^ (r * p ^ (n - r)) < ∏ l ∈ unitCongr p n r μ, v (T - c l) := by
    have hconst : ∀ l ∈ unitCongr p n r μ, v ((p : A) ^ r) < v (T - c l) := fun l hl ↦ by
      simp only [unitCongr, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hdiff : v (c μ - c l) ≤ v ((p : A) ^ r) :=
        val_sub_c_le_of_dvd hvp hrn hc1 hc (dvd_neg.mp (by simpa using hl))
      rw [show T - c l = (T - c μ) + (c μ - c l) by ring,
        v.map_add_eq_of_lt_left (hdiff.trans_lt hr_spec.2)]
      exact hr_spec.2
    calc
      v (p : A) ^ (r * p ^ (n - r))
        = ∏ _l ∈ unitCongr p n r μ, v ((p : A) ^ r) := by
            rw [Finset.prod_const, card_unitCongr hr_spec.1 hrn μ, map_pow, pow_mul]
      _ < ∏ l ∈ unitCongr p n r μ, v (T - c l) :=
          prod_lt_prod_of_pos ⟨μ, by simp [unitCongr]⟩
            (fun _ _ ↦ by rw [map_pow]; exact pow_pos hvp_pos r) hconst
  have hS0_ge : (1 : Γ₀) ≤ ∏ l ∈ unitShell p n 0 μ, v (T - c l) := by
    rw [show (1 : Γ₀) = ∏ _l ∈ unitShell p n 0 μ, (1 : Γ₀) by simp]
    refine Finset.prod_le_prod fun l hl ↦ ?_
    simp only [unitShell, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hne : l ≠ μ := fun h ↦ hl.2 (by simp [h])
    have hval0 : padicValInt p ((l.val.val : ℤ) - (μ.val.val : ℤ)) = 0 :=
      padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr (by simpa using hl.2)))
    have hcl : v (c l - c μ) = 1 := by
      rw [val_sub_c_eq_of_ne hvp hvp0 hc1 hc hne, hval0, pow_zero, map_one]
    rcases hγ1.eq_or_lt with hγ_eq | hγ_lt
    · exact hγ_eq.symm.le.trans (hμ_min l (Finset.mem_univ l))
    · rw [show T - c l = (T - c μ) - (c l - c μ) by ring,
        v.map_sub_eq_of_lt_right (by rw [hcl]; exact hγ_lt), hcl]
  have hSh_ge :
      v (p : A) ^ (∑ k ∈ Finset.Ico 1 r, k * (p - 1) * p ^ (n - (k + 1))) ≤
        ∏ k ∈ Finset.Ico 1 r, ∏ l ∈ unitShell p n k μ, v (T - c l) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkr : k < r := (Finset.mem_Ico.mp hk).2
    have hkn : k < n := hkr.trans_le hrn
    calc
      v (p : A) ^ (k * (p - 1) * p ^ (n - (k + 1)))
        = ∏ _l ∈ unitShell p n k μ, v ((p : A) ^ k) := by
            rw [Finset.prod_const, card_unitShell hk1 hkn μ, map_pow, ← pow_mul, mul_assoc]
      _ ≤ ∏ l ∈ unitShell p n k μ, v (T - c l) := by
          refine Finset.prod_le_prod fun l hl ↦ ?_
          simp only [unitShell, Finset.mem_filter, Finset.mem_univ, true_and] at hl
          have hne : l ≠ μ := fun h ↦ hl.2 (by simp [h])
          have hval_k : padicValInt p ((l.val.val : ℤ) - (μ.val.val : ℤ)) = k := by
            have hge : k ≤ padicValInt p ((l.val.val : ℤ) - (μ.val.val : ℤ)) := by
              rcases (padicValInt_dvd_iff (p := p) k _).mp hl.1 with h0 | hle
              · exact absurd (Units.ext (ZMod.val_injective (p ^ n) (by omega))) hne
              · exact hle
            have hlt : padicValInt p ((l.val.val : ℤ) - (μ.val.val : ℤ)) < k + 1 := by
              by_contra hge'; push Not at hge'
              exact hl.2 ((padicValInt_dvd_iff (p := p) (k + 1) _).mpr (Or.inr hge'))
            omega
          have hcl : v (c l - c μ) = v ((p : A) ^ k) := by
            rw [val_sub_c_eq_of_ne hvp hvp0 hc1 hc hne, hval_k]
          have hγ_le_k : γ ≤ v ((p : A) ^ k) := hγ_le_pred.trans (by
            rw [map_pow, map_pow]; exact pow_le_pow_of_le_one hvp.le (by omega))
          rcases hγ_le_k.eq_or_lt with hγ_eq | hγ_lt
          · exact hγ_eq.symm.le.trans (hμ_min l (Finset.mem_univ l))
          · rw [show T - c l = (T - c μ) - (c l - c μ) by ring,
              v.map_sub_eq_of_lt_right (by rw [hcl]; exact hγ_lt), hcl]
  have hgt_r : v ((p : A) ^ Padic.padicUnitProdExp p n r) <
      (∏ l ∈ unitCongr p n r μ, v (T - c l)) * (∏ l ∈ unitShell p n 0 μ, v (T - c l)) *
        ∏ k ∈ Finset.Ico 1 r, ∏ l ∈ unitShell p n k μ, v (T - c l) := by
    rw [map_pow, Padic.padicUnitProdExp_def, pow_add]
    calc
      v (p : A) ^ (r * p ^ (n - r)) *
          v (p : A) ^ (∑ k ∈ Finset.Ico 1 r, k * (p - 1) * p ^ (n - (k + 1)))
        < (∏ l ∈ unitCongr p n r μ, v (T - c l)) *
            v (p : A) ^ (∑ k ∈ Finset.Ico 1 r, k * (p - 1) * p ^ (n - (k + 1))) :=
          mul_lt_mul_of_pos_right hJr_gt (pow_pos hvp_pos _)
      _ = (∏ l ∈ unitCongr p n r μ, v (T - c l)) * 1 *
            v (p : A) ^ (∑ k ∈ Finset.Ico 1 r, k * (p - 1) * p ^ (n - (k + 1))) := by rw [mul_one]
      _ ≤ (∏ l ∈ unitCongr p n r μ, v (T - c l)) * (∏ l ∈ unitShell p n 0 μ, v (T - c l)) *
            ∏ k ∈ Finset.Ico 1 r, ∏ l ∈ unitShell p n k μ, v (T - c l) := by gcongr
  have hmono_rm :
      v ((p : A) ^ Padic.padicUnitProdExp p n m) ≤
        v ((p : A) ^ Padic.padicUnitProdExp p n r) := by
    rw [map_pow, map_pow]
    exact pow_le_pow_of_le_one hvp.le
      ((Padic.padicUnitProdExp_strictMono hp.out.one_lt.le n).monotone hrm)
  exact (hmono_rm.trans_lt hgt_r).not_ge hprod

/-- **Unit-product valuation inequality**.
For a valuation `v : Valuation A Γ₀` with `v p < 1`, natural numbers `m ≤ n`, and
unit-indexed elements `c : (ZMod (p ^ n))ˣ → A` satisfying `v (c 1) = 1` and
`v (c l - l * c 1) ≤ v (p ^ n)`, the product `∏ l, (T - c l)` has valuation at most
`v (p ^ padicUnitProdExp p n m)` if and only if some factor `T - c l` has valuation at most
`v (p ^ m)`. -/
theorem val_unitProd_le_iff {p : ℕ} [hp : Fact p.Prime] {v : Valuation A Γ₀}
    (hvp : v (p : A) < 1) {n m : ℕ} (hm : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, v (c l - (l.val.val : A) * c 1) ≤ v ((p : A) ^ n))
    (T : A) :
    v (∏ l : (ZMod (p ^ n))ˣ, (T - c l)) ≤ v ((p : A) ^ Padic.padicUnitProdExp p n m) ↔
      ∃ l : (ZMod (p ^ n))ˣ, v (T - c l) ≤ v ((p : A) ^ m) := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hc_le : ∀ l : (ZMod (p ^ n))ˣ, v (c l) ≤ 1 := fun l ↦ by
    rw [show c l = (c l - (l.val.val : A) * c 1) + (l.val.val : A) * c 1 by ring]
    exact v.map_add_le
      ((hc l).trans (by rw [map_pow]; exact pow_le_one₀ zero_le hvp.le))
      (by rw [map_mul, hc1, mul_one]; exact map_natCast_le_one v l.val.val)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Padic.padicUnitProdExp_zero, pow_zero, map_one, map_prod]
    constructor
    · intro hprod
      by_contra h; push Not at h
      have hgt : 1 < ∏ l : (ZMod (p ^ n))ˣ, v (T - c l) := by
        simpa using prod_lt_prod_of_pos ⟨1, Finset.mem_univ 1⟩
          (fun _ _ ↦ zero_lt_one) (fun l _ ↦ h l)
      exact hgt.not_ge hprod
    · rintro ⟨l, hl⟩
      have hT : v T ≤ 1 := by
        rw [show T = (T - c l) + c l by ring]; exact v.map_add_le hl (hc_le l)
      calc
        ∏ l' : (ZMod (p ^ n))ˣ, v (T - c l')
          ≤ ∏ _l' : (ZMod (p ^ n))ˣ, (1 : Γ₀) :=
            Finset.prod_le_prod fun l' _ ↦ v.map_sub_le hT (hc_le l')
        _ = 1 := by simp
  by_cases hvp0 : v (p : A) = 0
  · have hexp_pos : 0 < Padic.padicUnitProdExp p n m := by
      simpa using Padic.padicUnitProdExp_strictMono hp.out.one_lt.le n hm_pos
    rw [map_prod, map_pow, map_pow, hvp0, zero_pow hexp_pos.ne', zero_pow hm_pos.ne']
    simp only [le_zero_iff, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  rw [map_prod]
  exact ⟨exists_val_sub_le_of_val_unitProd_le hvp hvp0 hm_pos hm hc1 hc,
    fun ⟨μ, hμ⟩ ↦ val_unitProd_le_of_exists hvp hm_pos hm hc1 hc hc_le hμ⟩

/-- Subring specialization of `val_unitProd_le_iff` when the congruence holds modulo `p ^ n * C⁺`
for a subring `C⁺` on which `v ≤ 1`. -/
theorem val_unitProd_le_iff_of_subring {p : ℕ} [Fact p.Prime] {v : Valuation A Γ₀}
    (hvp : v (p : A) < 1) {C : Subring A} (hC : ∀ a ∈ C, v a ≤ 1)
    {n m : ℕ} (hm : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, ∃ r ∈ C, c l - (l.val.val : A) * c 1 = (p : A) ^ n * r)
    (T : A) :
    v (∏ l : (ZMod (p ^ n))ˣ, (T - c l)) ≤ v ((p : A) ^ Padic.padicUnitProdExp p n m) ↔
      ∃ l : (ZMod (p ^ n))ˣ, v (T - c l) ≤ v ((p : A) ^ m) :=
  val_unitProd_le_iff hvp hm hc1 (fun l ↦ by
    obtain ⟨r, hrC, hr⟩ := hc l
    rw [hr, map_mul]
    exact (mul_le_mul_of_nonneg_left (hC r hrC) zero_le).trans_eq (mul_one _)) T

/-- **Level-comparison corollary for unit-congruence polynomials**.
If `1 ≤ m ≤ n` and `d : (ZMod (p ^ m))ˣ → A` satisfies `v (d μ - c l) ≤ v (p ^ m)` whenever
`l` reduces to `μ` modulo `p ^ m`, then the unit-product valuation bounds at levels `n` and `m`
are equivalent. -/
theorem val_unitProd_le_iff_of_congr {p : ℕ} [hp : Fact p.Prime] {v : Valuation A Γ₀}
    (hvp : v (p : A) < 1) {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, v (c l - (l.val.val : A) * c 1) ≤ v ((p : A) ^ n))
    {d : (ZMod (p ^ m))ˣ → A}
    (hd : ∀ (l : (ZMod (p ^ n))ˣ) (μ : (ZMod (p ^ m))ˣ),
      ZMod.unitsMap (pow_dvd_pow p hmn) l = μ → v (d μ - c l) ≤ v ((p : A) ^ m))
    (T : A) :
    v (∏ l : (ZMod (p ^ n))ˣ, (T - c l)) ≤ v ((p : A) ^ Padic.padicUnitProdExp p n m) ↔
      v (∏ μ : (ZMod (p ^ m))ˣ, (T - d μ)) ≤ v ((p : A) ^ Padic.padicUnitProdExp p m m) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hd1 : v (d 1) = 1 := by
    have hlt : v (d 1 - c 1) < v (c 1) := by
      rw [hc1]
      exact (hd 1 1 (map_one _)).trans_lt
        (by rw [map_pow]; exact pow_lt_one₀ zero_le hvp (by omega))
    exact (v.map_eq_of_sub_lt hlt).trans hc1
  have hd_congr : ∀ μ : (ZMod (p ^ m))ˣ, v (d μ - (μ.val.val : A) * d 1) ≤ v ((p : A) ^ m) := by
    intro μ
    obtain ⟨l, hl⟩ := ZMod.unitsMap_surjective (pow_dvd_pow p hmn) μ
    have hlm : ((p : ℤ) ^ m) ∣ ((l.val.val : ℤ) - (μ.val.val : ℤ)) := by
      have hcast :
          ((ZMod.unitsMap (pow_dvd_pow p hmn) l : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
            (l.val.val : ZMod (p ^ m)) := by
        rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (R := ZMod (p ^ m)) (h := pow_dvd_pow p hmn)]
        conv_lhs => rw [← ZMod.natCast_zmod_val (l : ZMod (p ^ n))]
        rw [map_natCast]
      have heq : (l.val.val : ZMod (p ^ m)) = (μ.val.val : ZMod (p ^ m)) := by
        rw [← hcast, hl, ZMod.natCast_zmod_val]
      have hsub : (((l.val.val : ℤ) - (μ.val.val : ℤ) : ℤ) : ZMod (p ^ m)) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero, heq]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
    obtain ⟨q, hq⟩ := hlm
    have hq' : (l.val.val : A) - (μ.val.val : A) = (p : A) ^ m * (q : A) := by
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
        congrArg (Int.cast : ℤ → A) hq
    have hdecomp :
        d μ - (μ.val.val : A) * d 1 =
          ((d μ - c l) + (c l - (l.val.val : A) * c 1)) +
            (((p : A) ^ m * (q : A) * c 1) - (μ.val.val : A) * (d 1 - c 1)) := by
      rw [← hq']; ring
    rw [hdecomp]
    refine v.map_add_le (v.map_add_le (hd l μ hl) ?_) (v.map_sub_le ?_ ?_)
    · exact (hc l).trans (by rw [map_pow, map_pow]; exact pow_le_pow_of_le_one hvp.le hmn)
    · rw [map_mul, map_mul, hc1, mul_one]
      exact (mul_le_mul_of_nonneg_left (map_intCast_le_one v q) zero_le).trans_eq (mul_one _)
    · rw [map_mul]
      calc
        v (μ.val.val : A) * v (d 1 - c 1) ≤ 1 * v ((p : A) ^ m) := by
          gcongr
          · exact map_natCast_le_one v μ.val.val
          · exact hd 1 1 (map_one _)
        _ = v ((p : A) ^ m) := one_mul _
  rw [val_unitProd_le_iff hvp hmn hc1 hc T,
    val_unitProd_le_iff hvp le_rfl hd1 hd_congr T]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨ZMod.unitsMap (pow_dvd_pow p hmn) l, ?_⟩
    rw [show T - d (ZMod.unitsMap (pow_dvd_pow p hmn) l) =
      (T - c l) - (d (ZMod.unitsMap (pow_dvd_pow p hmn) l) - c l) by ring]
    exact v.map_sub_le hl (hd l _ rfl)
  · rintro ⟨μ, hμ⟩
    obtain ⟨l, hl⟩ := ZMod.unitsMap_surjective (pow_dvd_pow p hmn) μ
    refine ⟨l, ?_⟩
    rw [show T - c l = (T - d μ) + (d μ - c l) by ring]
    exact v.map_add_le hμ (hd l μ hl)

/-- Subring specialization of `val_unitProd_le_iff_of_congr` when the congruences hold modulo
`p ^ n * C⁺` and `p ^ m * C⁺`. -/
theorem val_unitProd_le_iff_of_congr_subring {p : ℕ} [Fact p.Prime] {v : Valuation A Γ₀}
    (hvp : v (p : A) < 1) {C : Subring A} (hC : ∀ a ∈ C, v a ≤ 1)
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A} (hc1 : v (c 1) = 1)
    (hc : ∀ l : (ZMod (p ^ n))ˣ, ∃ r ∈ C, c l - (l.val.val : A) * c 1 = (p : A) ^ n * r)
    {d : (ZMod (p ^ m))ˣ → A}
    (hd : ∀ (l : (ZMod (p ^ n))ˣ) (μ : (ZMod (p ^ m))ˣ),
      ZMod.unitsMap (pow_dvd_pow p hmn) l = μ → ∃ r ∈ C, d μ - c l = (p : A) ^ m * r)
    (T : A) :
    v (∏ l : (ZMod (p ^ n))ˣ, (T - c l)) ≤ v ((p : A) ^ Padic.padicUnitProdExp p n m) ↔
      v (∏ μ : (ZMod (p ^ m))ˣ, (T - d μ)) ≤ v ((p : A) ^ Padic.padicUnitProdExp p m m) :=
  val_unitProd_le_iff_of_congr hvp hm1 hmn hc1
    (fun l ↦ by
      obtain ⟨r, hrC, hr⟩ := hc l; rw [hr, map_mul]
      exact (mul_le_mul_of_nonneg_left (hC r hrC) zero_le).trans_eq (mul_one _))
    (fun l μ hlm ↦ by
      obtain ⟨r, hrC, hr⟩ := hd l μ hlm; rw [hr, map_mul]
      exact (mul_le_mul_of_nonneg_left (hC r hrC) zero_le).trans_eq (mul_one _)) T

/-- Bridge to `TauCeti.ValuationSpectrum A`: at any point `x : TauCeti.ValuationSpectrum A` where
`p <ᵥ 1`, `c 1` has unit valuation, and `c l - l * c 1 ≤ᵥ p ^ n`, the unit-product valuation
comparison holds for `x.toValuativeRel.vle`. -/
theorem spv_unitProd_vle_iff {p : ℕ} [Fact p.Prime] (x : TauCeti.ValuationSpectrum A)
    (hvp : x.toValuativeRel.vlt (p : A) 1) {n m : ℕ} (hm : m ≤ n)
    {c : (ZMod (p ^ n))ˣ → A}
    (hc1_le : x.toValuativeRel.vle (c 1) 1) (hc1_ge : x.toValuativeRel.vle 1 (c 1))
    (hc : ∀ l : (ZMod (p ^ n))ˣ,
      x.toValuativeRel.vle (c l - (l.val.val : A) * c 1) ((p : A) ^ n))
    (T : A) :
    x.toValuativeRel.vle (∏ l : (ZMod (p ^ n))ˣ, (T - c l))
        ((p : A) ^ Padic.padicUnitProdExp p n m) ↔
      ∃ l : (ZMod (p ^ n))ˣ, x.toValuativeRel.vle (T - c l) ((p : A) ^ m) := by
  let := x.toValuativeRel
  set v := ValuativeRel.valuation A
  have hvp' : v (p : A) < 1 := (v.vlt_one_iff).mp hvp
  have hc1' : v (c 1) = 1 := le_antisymm (v.vle_one_iff.mp hc1_le) (v.one_vle_iff.mp hc1_ge)
  have hc' : ∀ l : (ZMod (p ^ n))ˣ, v (c l - (l.val.val : A) * c 1) ≤ v ((p : A) ^ n) :=
    fun l ↦ v.vle_iff_le.mp (hc l)
  simpa only [v.vle_iff_le] using val_unitProd_le_iff hvp' hm hc1' hc' T

end UnitProdInequality

end Valuation

namespace Padic

section Witnesses

/-- Concrete evaluation of `padicUnitProdExp` at `p = 3, n = 2`. -/
theorem padicUnitProdExp_three_two :
    padicUnitProdExp 3 2 0 = 0 ∧
      padicUnitProdExp 3 2 1 = 3 ∧
      padicUnitProdExp 3 2 2 = 4 := by
  refine ⟨padicUnitProdExp_zero 3 2, padicUnitProdExp_one 3 2, ?_⟩
  rw [padicUnitProdExp_succ (by norm_num) (by norm_num), padicUnitProdExp_one]
  norm_num

/-- Concrete positive and negative witnesses for `Valuation.val_unitProd_le_iff` on the nontrivial
field `ℚ_[3]` at `n = 2, m = 1`: `T = 4` satisfies the bound while `T = 0` does not. -/
theorem val_unitProd_le_iff_padic_three_two_witness :
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let c : (ZMod (3 ^ 2))ˣ → ℚ_[3] := fun l ↦ (l.val.val : ℚ_[3])
    Padic.mulValuation (∏ l : (ZMod (3 ^ 2))ˣ, ((4 : ℚ_[3]) - c l)) ≤
        Padic.mulValuation (((3 : ℕ) : ℚ_[3]) ^ padicUnitProdExp 3 2 1) ∧
      ¬ Padic.mulValuation (∏ l : (ZMod (3 ^ 2))ˣ, ((0 : ℚ_[3]) - c l)) ≤
        Padic.mulValuation (((3 : ℕ) : ℚ_[3]) ^ padicUnitProdExp 3 2 1) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (1 < 3 ^ 2) := ⟨by norm_num⟩
  set c : (ZMod (3 ^ 2))ˣ → ℚ_[3] := fun l ↦ (l.val.val : ℚ_[3])
  have hvp : Padic.mulValuation ((3 : ℕ) : ℚ_[3]) < 1 := by
    have h3 : ((3 : ℕ) : ℚ_[3]) ≠ 0 := by norm_num
    rw [Padic.mulValuation_toFun, ite_eq_right h3]
    have hv : ((3 : ℕ) : ℚ_[3]).valuation = 1 := Padic.valuation_p
    rw [hv]; exact WithZero.exp_lt_one_iff.mpr (by norm_num)
  have hc1_val : c 1 = 1 := by
    change ((1 : ZMod (3 ^ 2)).val : ℚ_[3]) = 1
    rw [ZMod.val_one]; norm_num
  have hc1 : Padic.mulValuation (c 1) = 1 := by rw [hc1_val, map_one]
  have hc : ∀ l : (ZMod (3 ^ 2))ˣ,
      Padic.mulValuation (c l - (l.val.val : ℚ_[3]) * c 1) ≤
        Padic.mulValuation (((3 : ℕ) : ℚ_[3]) ^ 2) := fun l ↦ by
    rw [hc1_val, mul_one]; simp [c]
  constructor
  · rw [Valuation.val_unitProd_le_iff (p := 3) (n := 2) (m := 1) hvp (by norm_num)
      hc1 hc (4 : ℚ_[3])]
    exact ⟨1, by rw [hc1_val]; norm_num⟩
  · rw [Valuation.val_unitProd_le_iff (p := 3) (n := 2) (m := 1) hvp (by norm_num)
      hc1 hc (0 : ℚ_[3])]
    rintro ⟨l, hl⟩
    rw [zero_sub, Valuation.map_neg] at hl
    have hcop : ¬ 3 ∣ l.val.val := fun hdvd ↦ by
      have hunit : IsUnit (l.val.val : ZMod (3 ^ 2)) := by simp
      rw [ZMod.isUnit_iff_coprime] at hunit
      have h3dvd : 3 ∣ Nat.gcd l.val.val (3 ^ 2) := Nat.dvd_gcd hdvd (by norm_num)
      rw [hunit.gcd_eq_one] at h3dvd; omega
    have hv_l : Padic.mulValuation (c l) = 1 := by
      have hl_ne : l.val.val ≠ 0 := fun h0 ↦ hcop (by simp [h0])
      have hc_ne : (l.val.val : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr hl_ne
      rw [show c l = (l.val.val : ℚ_[3]) from rfl, Padic.mulValuation_toFun, ite_eq_right hc_ne,
        Padic.valuation_natCast l.val.val, multiplicity_eq_zero_of_not_dvd hcop]
      simp
    rw [hv_l, pow_one] at hl
    exact hl.not_gt hvp

end Witnesses

end Padic
