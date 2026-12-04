module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedField

/-!
# Uniqueness of Formal Laurent Series Substitutions

This file proves that any ring endomorphism of `LaurentSeries K` fixing `K` and sending the
uniformizer `T = HahnSeries.single 1 1` to `u₀ T^e` (`e ≥ 1`, `u₀ ∈ K⟦T⟧ˣ`) is automatically
continuous and therefore coincides with `laurentSubst he u₀`.

The proof extracts arbitrary `ℓ^k`-th roots (with `ℓ = 2` if `char K ≠ 2`, else `ℓ = 3`) of
`1`-units in `PowerSeries K` via elementary Hensel truncation, forcing every power series to have
nonnegative image order.

## Main results

* `AlgebraicGeometry.laurentSubst_eq_of_ringHom`: uniqueness of `laurentSubst`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

section LaurentSubstUnique

variable {K : Type u} [Field K]

private theorem order_ofPowerSeries_nonneg (p : PowerSeries K) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ K p).order := by
  by_cases h0 : HahnSeries.ofPowerSeries ℤ K p = 0
  · rw [h0, HahnSeries.order_zero]
  · by_contra hlt
    push Not at hlt
    have hcoeff : (HahnSeries.ofPowerSeries ℤ K p).coeff
        (HahnSeries.ofPowerSeries ℤ K p).order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr h0
    cases h : (HahnSeries.ofPowerSeries ℤ K p).order with
    | ofNat n =>
      rw [h] at hlt
      exact absurd hlt (not_lt.mpr (Int.natCast_nonneg n))
    | negSucc n =>
      rw [h] at hcoeff
      refine hcoeff ?_
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range (by rintro ⟨m, hm⟩; cases hm)

/-- Hensel truncation sequence computing an `m`-th root of a unit power series `q` with constant
term `1` when `(m : K) ≠ 0`. -/
private noncomputable def rootTrunc (m : ℕ) (q : PowerSeries K) : ℕ → PowerSeries K
  | 0 => 1
  | n + 1 =>
    let P := rootTrunc m q n
    P + PowerSeries.C ((PowerSeries.coeff (n + 1) q - PowerSeries.coeff (n + 1) (P ^ m)) / (m : K))
      * PowerSeries.X ^ (n + 1)

private theorem coeff_rootTrunc_of_le (m : ℕ) (q : PowerSeries K) :
    ∀ {k n : ℕ}, k ≤ n → PowerSeries.coeff k (rootTrunc m q n) =
      PowerSeries.coeff k (rootTrunc m q k) := by
  intro k n hkn
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
      change PowerSeries.coeff k (rootTrunc m q n + PowerSeries.C _ * PowerSeries.X ^ (n + 1)) = _
      rw [map_add, PowerSeries.coeff_C_mul_X_pow]
      have hne : k ≠ n + 1 := by omega
      simp [hne, ih hle]

private theorem constantCoeff_rootTrunc (m : ℕ) (q : PowerSeries K) (n : ℕ) :
    PowerSeries.constantCoeff (rootTrunc m q n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rootTrunc_of_le m q (Nat.zero_le n)]
  simp [rootTrunc]

private theorem coeff_pow_eq_of_coeff_eq {m : ℕ} {f g : PowerSeries K} {n : ℕ}
    (h : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ k ≤ n, PowerSeries.coeff k (f ^ m) = PowerSeries.coeff k (g ^ m) := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [ih ij.1 (by omega), h ij.2 (by omega)]

private theorem coeff_rootTrunc_pow {m : ℕ} (hm : (m : K) ≠ 0) {q : PowerSeries K}
    (hq : PowerSeries.constantCoeff q = 1) :
    ∀ (n k : ℕ), k ≤ n → PowerSeries.coeff k ((rootTrunc m q n) ^ m) = PowerSeries.coeff k q := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rootTrunc, PowerSeries.coeff_zero_eq_constantCoeff, hq]
  | succ n ih =>
    set P : PowerSeries K := rootTrunc m q n
    set a : K := (PowerSeries.coeff (n + 1) q - PowerSeries.coeff (n + 1) (P ^ m)) / (m : K)
    have hstep : rootTrunc m q (n + 1) = PowerSeries.C a * PowerSeries.X ^ (n + 1) + P := by
      change P + PowerSeries.C a * PowerSeries.X ^ (n + 1) = _
      ring
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      exact hm (by simp [hm0])
    intro k hk
    rw [hstep, add_pow, map_sum]
    have hterm_zero : ∀ i ∈ Finset.range (m + 1), 2 ≤ i →
        PowerSeries.coeff k ((PowerSeries.C a * PowerSeries.X ^ (n + 1)) ^ i * P ^ (m - i) *
          (m.choose i : PowerSeries K)) = 0 := by
      intro i _ hi
      have hrewrite : (PowerSeries.C a * PowerSeries.X ^ (n + 1)) ^ i * P ^ (m - i) *
            (m.choose i : PowerSeries K) =
          PowerSeries.X ^ ((n + 1) * i) *
            (PowerSeries.C a ^ i * P ^ (m - i) * (m.choose i : PowerSeries K)) := by
        rw [mul_pow, ← pow_mul]; ring
      rw [hrewrite, PowerSeries.coeff_X_pow_mul']
      have hlt : k < (n + 1) * i := by nlinarith
      simp [not_le.mpr hlt]
    have hsum_split : ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff k ((PowerSeries.C a * PowerSeries.X ^ (n + 1)) ^ i * P ^ (m - i) *
            (m.choose i : PowerSeries K)) =
        PowerSeries.coeff k (P ^ m) +
          PowerSeries.coeff k ((PowerSeries.C a * PowerSeries.X ^ (n + 1)) * P ^ (m - 1) *
            (m : PowerSeries K)) := by
      have hsub : {0, 1} ⊆ Finset.range (m + 1) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
        simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_one, Nat.choose_one_right]
      · intro i hi hnot
        have hi2 : 2 ≤ i := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          omega
        exact hterm_zero i hi hi2
    rw [hsum_split]
    have hterm1 : PowerSeries.coeff k
        ((PowerSeries.C a * PowerSeries.X ^ (n + 1)) * P ^ (m - 1) * (m : PowerSeries K)) =
        if k = n + 1 then (m : K) * a else 0 := by
      have hrew : (PowerSeries.C a * PowerSeries.X ^ (n + 1)) * P ^ (m - 1) * (m : PowerSeries K) =
          PowerSeries.X ^ (n + 1) * (P ^ (m - 1) * PowerSeries.C (a * (m : K))) := by
        rw [map_mul, PowerSeries.C_eq_algebraMap, map_natCast]; ring
      rw [hrew, PowerSeries.coeff_X_pow_mul']
      by_cases hkn1 : k = n + 1
      · subst hkn1
        have hP1 : PowerSeries.constantCoeff P = 1 := constantCoeff_rootTrunc m q n
        simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
          map_mul, map_pow, hP1, one_pow, one_mul, PowerSeries.constantCoeff_C, mul_comm]
      · have hlt : ¬ n + 1 ≤ k := by omega
        simp [hlt, hkn1]
    rw [hterm1]
    by_cases hkn1 : k = n + 1
    · subst hkn1
      simp only [↓reduceIte, a]
      rw [mul_div_cancel₀ _ hm, add_sub_cancel]
    · simp only [hkn1, ↓reduceIte, add_zero]
      exact ih k (by omega)

/-- Every power series over `K` with constant term `1` has an `m`-th root whenever `(m : K) ≠ 0`. -/
private theorem exists_pow_eq_powerSeries_of_constantCoeff_one {m : ℕ} (hm : (m : K) ≠ 0)
    {q : PowerSeries K} (hq : PowerSeries.constantCoeff q = 1) :
    ∃ r : PowerSeries K, r ^ m = q := by
  let r : PowerSeries K := PowerSeries.mk fun n ↦ PowerSeries.coeff n (rootTrunc m q n)
  refine ⟨r, ?_⟩
  ext n
  have hagree : ∀ k ≤ n, PowerSeries.coeff k r = PowerSeries.coeff k (rootTrunc m q n) := by
    intro k hk
    rw [PowerSeries.coeff_mk, coeff_rootTrunc_of_le m q hk]
  rw [coeff_pow_eq_of_coeff_eq hagree n le_rfl]
  exact coeff_rootTrunc_pow hm hq n n le_rfl

/-- Any ring endomorphism of `LaurentSeries K` fixing `K` preserves nonnegativity of order on
`PowerSeries K`. -/
private theorem order_nonneg_of_ringHom_powerSeries (g : LaurentSeries K →+* LaurentSeries K)
    (hgK : ∀ c : K, g (HahnSeries.C c) = HahnSeries.C c) (p : PowerSeries K) :
    0 ≤ (g (HahnSeries.ofPowerSeries ℤ K p)).order := by
  classical
  let c₀ : K := PowerSeries.constantCoeff p
  let q : PowerSeries K := 1 + (p - PowerSeries.C c₀)
  have hq_const : PowerSeries.constantCoeff q = 1 := by simp [q, c₀]
  have hq_ne : HahnSeries.ofPowerSeries ℤ K q ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : LaurentSeries K ↦ x.coeff ((0 : ℕ) : ℤ)) h0
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at h1
    change PowerSeries.coeff 0 q = 0 at h1
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hq_const] at h1
    exact one_ne_zero h1
  let z : LaurentSeries K := g (HahnSeries.ofPowerSeries ℤ K q)
  have hz_ne : z ≠ 0 := (map_ne_zero g).mpr hq_ne
  let ℓ : ℕ := if (2 : K) = 0 then 3 else 2
  have hℓ_ge : 2 ≤ ℓ := by dsimp only [ℓ]; split_ifs <;> omega
  have hℓ_ne : (ℓ : K) ≠ 0 := by
    dsimp only [ℓ]
    split_ifs with h2
    · change ((2 + 1 : ℕ) : K) ≠ 0
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, h2, zero_add]
      exact one_ne_zero
    · exact h2
  have hpow_dvd : ∀ k : ℕ, ((ℓ ^ k : ℕ) : ℤ) ∣ z.order := by
    intro k
    have hmk : ((ℓ ^ k : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_pow]; exact pow_ne_zero k hℓ_ne
    obtain ⟨r, hr⟩ := exists_pow_eq_powerSeries_of_constantCoeff_one hmk hq_const
    have hpow : z = (g (HahnSeries.ofPowerSeries ℤ K r)) ^ (ℓ ^ k) := by
      simp only [z, ← hr, map_pow]
    have hr_ne : g (HahnSeries.ofPowerSeries ℤ K r) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero k (by omega))] at hpow
      exact hz_ne hpow
    have hord_pow : ∀ (x : LaurentSeries K) (m : ℕ), x ≠ 0 → (x ^ m).order = (m : ℤ) * x.order := by
      intro x m hx
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m hx) hx, ih]
        push_cast; ring
    refine ⟨(g (HahnSeries.ofPowerSeries ℤ K r)).order, ?_⟩
    rw [hpow, hord_pow _ _ hr_ne]
  have hz_ord : z.order = 0 := by
    by_contra hne
    have habs_pos : 0 < z.order.natAbs := Int.natAbs_pos.mpr hne
    have hlt : z.order.natAbs < ℓ ^ (z.order.natAbs + 1) := by
      have h1 : z.order.natAbs + 1 < 2 ^ (z.order.natAbs + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (z.order.natAbs + 1) ≤ ℓ ^ (z.order.natAbs + 1) :=
        Nat.pow_le_pow_left hℓ_ge _
      omega
    have hdvd_nat : ℓ ^ (z.order.natAbs + 1) ∣ z.order.natAbs :=
      Int.ofNat_dvd_left.mp (hpow_dvd (z.order.natAbs + 1))
    exact not_lt_of_ge (Nat.le_of_dvd habs_pos hdvd_nat) hlt
  have hdecomp : g (HahnSeries.ofPowerSeries ℤ K p) = HahnSeries.C (c₀ - 1) + z := by
    have hp : HahnSeries.ofPowerSeries ℤ K p =
        HahnSeries.C (c₀ - 1) + HahnSeries.ofPowerSeries ℤ K q := by
      rw [← HahnSeries.ofPowerSeries_C, ← map_add]
      congr 1
      simp only [q, map_sub, map_one]; ring
    rw [hp, map_add, hgK]
  rw [hdecomp]
  by_cases hsum0 : HahnSeries.C (c₀ - 1) + z = 0
  · rw [hsum0, HahnSeries.order_zero]
  · have hc_ord : 0 ≤ (HahnSeries.C (c₀ - 1) : LaurentSeries K).order := by
      by_cases hc : c₀ - 1 = 0
      · rw [hc, map_zero, HahnSeries.order_zero]
      · rw [HahnSeries.C_apply, HahnSeries.order_single hc]
    exact le_trans (le_min hc_ord (by omega)) (HahnSeries.min_order_le_order_add hsum0)

/-- **Uniqueness of `laurentSubst`**: any ring endomorphism of `LaurentSeries K` fixing `K` and
sending `T` to `u₀ T^e` (`e ≥ 1`) coincides with `laurentSubst he u₀`. -/
theorem laurentSubst_eq_of_ringHom {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (g : LaurentSeries K →+* LaurentSeries K)
    (hgK : ∀ c : K, g (HahnSeries.C c) = HahnSeries.C c)
    (hgX : g (HahnSeries.single 1 1) = HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e))
    (f : LaurentSeries K) :
    g f = laurentSubst he u₀ f := by
  have hpow_single : ∀ k : ℕ, g (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ k)) =
      laurentSubst he u₀ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ k)) := by
    intro k
    rw [map_pow, map_pow, map_pow, HahnSeries.ofPowerSeries_X, hgX, laurentSubst_single_one]
    simp [Algebra.algebraMap_self, PowerSeries.map_id]
  have hps : ∀ p : PowerSeries K,
      g (HahnSeries.ofPowerSeries ℤ K p) = laurentSubst he u₀ (HahnSeries.ofPowerSeries ℤ K p) := by
    intro p
    ext m
    by_cases hm_neg : m < 0
    · have h1 : (g (HahnSeries.ofPowerSeries ℤ K p)).coeff m = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order
          (lt_of_lt_of_le hm_neg (order_nonneg_of_ringHom_powerSeries g hgK p))
      have h2 : (laurentSubst he u₀ (HahnSeries.ofPowerSeries ℤ K p)).coeff m = 0 := by
        rw [laurentSubst_ofPowerSeries]
        exact HahnSeries.coeff_eq_zero_of_lt_order
          (lt_of_lt_of_le hm_neg (order_ofPowerSeries_nonneg _))
      rw [h1, h2]
    · let n : ℕ := m.toNat + 1
      let p_lo : PowerSeries K := ∑ j ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff j p) *
        PowerSeries.X ^ j
      let q_hi : PowerSeries K := PowerSeries.mk fun k ↦ PowerSeries.coeff (n + k) p
      have hp_split : p = p_lo + PowerSeries.X ^ n * q_hi := by
        ext k
        rw [map_add, PowerSeries.coeff_X_pow_mul']
        by_cases hkn : k < n
        · have hnot : ¬ n ≤ k := by omega
          simp only [hnot, ↓reduceIte, add_zero, p_lo, map_sum]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            simp [Ne.symm hjk]
          · intro hnotmem; exact absurd (Finset.mem_range.mpr hkn) hnotmem
        · have hle : n ≤ k := by omega
          have hlo0 : PowerSeries.coeff k p_lo = 0 := by
            simp only [p_lo, map_sum]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjn : j < n := Finset.mem_range.mp hj
            have hne : k ≠ j := by omega
            simp [hne]
          rw [hlo0, zero_add]
          simp only [hle, ↓reduceIte, q_hi, PowerSeries.coeff_mk, Nat.add_sub_cancel' hle]
      have hlo_eq : g (HahnSeries.ofPowerSeries ℤ K p_lo) =
          laurentSubst he u₀ (HahnSeries.ofPowerSeries ℤ K p_lo) := by
        simp only [p_lo, map_sum, map_mul, HahnSeries.ofPowerSeries_C, hgK, hpow_single,
          laurentSubst_C]
      have hbase_ord : (e : ℤ) ≤
          (HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)).order := by
        by_cases h0 : HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e) = 0
        · exfalso
          have hmul := congrArg (fun x : LaurentSeries K ↦
            HahnSeries.ofPowerSeries ℤ K (u₀⁻¹ : (PowerSeries K)ˣ).1 * x) h0
          rw [mul_zero, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul] at hmul
          have hX := congrArg (fun x : LaurentSeries K ↦ x.coeff (e : ℤ)) hmul
          rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at hX
          change PowerSeries.coeff e (PowerSeries.X ^ e : PowerSeries K) = 0 at hX
          rw [PowerSeries.coeff_X_pow_self] at hX
          exact one_ne_zero hX
        · refine le_of_not_gt fun hlt ↦ ?_
          have hcoeff : (HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)).coeff
              (HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)).order ≠ 0 := by
            rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr h0
          have hnonneg : 0 ≤ (HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)).order :=
            order_ofPowerSeries_nonneg _
          set k := (HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)).order.toNat
          have hk_cast : (k : ℤ) =
              (HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)).order :=
            Int.toNat_of_nonneg hnonneg
          rw [← hk_cast, HahnSeries.ofPowerSeries_apply_coeff] at hcoeff
          change PowerSeries.coeff k (u₀.1 * PowerSeries.X ^ e) ≠ 0 at hcoeff
          rw [mul_comm, PowerSeries.coeff_X_pow_mul'] at hcoeff
          have hke : ¬ e ≤ k := by omega
          simp [hke] at hcoeff
      have hpow_ord : ∀ (x : LaurentSeries K) (k : ℕ), x ≠ 0 →
          (k : ℤ) * x.order ≤ (x ^ k).order := by
        intro x k hx
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hx) hx]
          push_cast; linarith
      have huX_ne : HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e) ≠ 0 := by
        intro h0
        have h1 : g (HahnSeries.single 1 (1 : K)) = 0 := hgX.trans h0
        exact HahnSeries.single_ne_zero one_ne_zero ((map_eq_zero g).mp h1)
      have hhi_coeff : ∀ (h : LaurentSeries K →+* LaurentSeries K),
          h (HahnSeries.single 1 1) = HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e) →
          0 ≤ (h (HahnSeries.ofPowerSeries ℤ K q_hi)).order →
          (h (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ n * q_hi))).coeff m = 0 := by
        intro h hhX hqord
        rw [map_mul, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_X, hhX]
        by_cases hq0 : h (HahnSeries.ofPowerSeries ℤ K q_hi) = 0
        · rw [hq0, mul_zero, HahnSeries.coeff_zero]
        · refine HahnSeries.coeff_eq_zero_of_lt_order ?_
          rw [HahnSeries.order_mul (pow_ne_zero n huX_ne) hq0]
          have h1 := hpow_ord _ n huX_ne
          have h2 : (n : ℤ) ≤ (n : ℤ) * (e : ℤ) := by
            have : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
            nlinarith
          have h3 : (n : ℤ) * (e : ℤ) ≤
              (n : ℤ) * (HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e)).order :=
            mul_le_mul_of_nonneg_left hbase_ord (Nat.cast_nonneg n)
          have hm_lt : m < (n : ℤ) := by omega
          linarith
      have hg_hi := hhi_coeff g hgX (order_nonneg_of_ringHom_powerSeries g hgK q_hi)
      have hl_hi := hhi_coeff (laurentSubst he u₀) (laurentSubst_single_one he u₀)
        (by rw [laurentSubst_ofPowerSeries]; exact order_ofPowerSeries_nonneg _)
      rw [hp_split, map_add, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
        hlo_eq, hg_hi, hl_hi]
  by_cases hf0 : f = 0
  · simp [hf0]
  · let k : ℤ := f.order
    let p : PowerSeries K := PowerSeries.mk fun n ↦ (HahnSeries.single (-k) (1 : K) * f).coeff n
    have hfp : HahnSeries.ofPowerSeries ℤ K p = HahnSeries.single (-k) (1 : K) * f := by
      ext m
      by_cases hm : m < 0
      · rw [HahnSeries.coeff_eq_zero_of_lt_order
            (lt_of_lt_of_le hm (order_ofPowerSeries_nonneg p))]
        symm
        refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hf0,
          HahnSeries.order_single one_ne_zero]
        omega
      · have hmk : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
        rw [← hmk, HahnSeries.ofPowerSeries_apply_coeff]
        exact PowerSeries.coeff_mk m.toNat _
    have hsingle_z : ∀ z : ℤ, g (HahnSeries.single z (1 : K)) =
        laurentSubst he u₀ (HahnSeries.single z (1 : K)) := by
      intro z
      have hnat : ∀ n : ℕ, (HahnSeries.single (1 : ℤ) (1 : K)) ^ n =
          HahnSeries.single (n : ℤ) (1 : K) := by
        intro n
        induction n with
        | zero => simp [HahnSeries.single_zero_one]
        | succ n ih =>
          rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
      have hpow_int : HahnSeries.single z (1 : K) = (HahnSeries.single (1 : ℤ) (1 : K)) ^ z := by
        cases z with
        | ofNat n =>
          change HahnSeries.single (n : ℤ) (1 : K) = (HahnSeries.single (1 : ℤ) (1 : K)) ^ (n : ℤ)
          rw [zpow_natCast, hnat n]
        | negSucc n =>
          rw [zpow_negSucc, hnat (n + 1)]
          symm
          exact inv_eq_of_mul_eq_one_right (by
            rw [HahnSeries.single_mul_single, one_mul, Int.negSucc_eq, Nat.cast_succ,
              add_neg_cancel, HahnSeries.single_zero_one])
      rw [hpow_int, map_zpow₀, map_zpow₀, hgX, laurentSubst_single_one]
      simp [Algebra.algebraMap_self, PowerSeries.map_id]
    have hf_eq : f = HahnSeries.single k (1 : K) * HahnSeries.ofPowerSeries ℤ K p := by
      rw [hfp, ← mul_assoc, HahnSeries.single_mul_single, one_mul, add_neg_cancel,
        HahnSeries.single_zero_one, one_mul]
    rw [hf_eq, map_mul, map_mul, hsingle_z k, hps p]

end LaurentSubstUnique

end AlgebraicGeometry
