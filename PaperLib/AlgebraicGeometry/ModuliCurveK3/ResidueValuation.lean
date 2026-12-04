/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.RingTheory.PowerSeries.Hensel
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedChain

/-!
# Unique Residue Valuations and Specialization Rings over `K⸨T⸩`

For an algebraically closed field `K` of arbitrary characteristic and any finite extension `M` of
`L := LaurentSeries K`, this module constructs the unique normalized `T`-adic valuation extending
the `T`-adic valuation on `L`, identifies its valuation ring with the integral closure of `K⟦T⟧`
in `M`, and equips every place `Q` of a function field `F / K⸨T⸩` with its composite specialization
valuation subring `placeSpecSubring Q` and `K`-valued specialization residue homomorphism
`placeSpecRes Q`.

## Main declarations

* `AlgebraicGeometry.ringHom_eq_laurentSubst`: any ring homomorphism `ψ : M →+* K⸨T⸩` fixing `K`
  and sending `X ↦ u₀ * X ^ e` (`e ≥ 1`) automatically preserves `K⟦T⟧` and agrees with
  `laurentSubst he u₀` on all of `K⸨T⸩`.
* `AlgebraicGeometry.isIntegral_powerSeries_iff_order_nonneg`: for `x ∈ M` algebraic over `K⸨T⸩`,
  `IsIntegral (PowerSeries K) x ↔ x = 0 ∨ 0 ≤ (ψ x).order`.
* `AlgebraicGeometry.laurentExtVal`: the canonical normalized `T`-adic valuation
  `((Algebra.norm (LaurentSeries K) x).order : ℚ) / (Module.finrank (LaurentSeries K) M : ℚ)` on
  any finite extension `M / K⸨T⸩`.
* `AlgebraicGeometry.laurentExtValSubring` and `AlgebraicGeometry.laurentExtResidue`: the unique
  valuation subring `integralClosure (PowerSeries K) M` of `M` and its canonical residue
  homomorphism to `K`.
* `AlgebraicGeometry.placeSpecSubring` and `AlgebraicGeometry.placeSpecRes`: for any place `Q` of
  a function field `F / K⸨T⸩`, the composite specialization valuation subring of `F` and its
  canonical `K`-valued residue map.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section LaurentOrderHelpers

variable {K : Type u} [Field K]

private theorem powerSeries_map_algebraMap_self (p : PowerSeries K) :
    PowerSeries.map (algebraMap K K) p = p := by
  ext n; simp

private theorem order_pow_laurent (a : LaurentSeries K) (n : ℕ) (ha : a ≠ 0) :
    (a ^ n).order = (n : ℤ) * a.order := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero n ha) ha, ih]; push_cast; ring

private theorem order_inv_laurent (a : LaurentSeries K) : (a⁻¹).order = -a.order := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h := HahnSeries.order_mul ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, HahnSeries.order_one] at h; omega

private theorem order_laurentSubst_single {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (a : ℤ) :
    ((laurentSubst (R := K) he u₀) (HahnSeries.single a (1 : K))).order = (e : ℤ) * a := by
  have hpow : ∀ n : ℕ,
      ((laurentSubst (R := K) he u₀) (HahnSeries.single (n : ℤ) (1 : K))).order =
        (e : ℤ) * (n : ℤ) := by
    intro n
    have h1 : (HahnSeries.single (n : ℤ) (1 : K) : LaurentSeries K) =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ n) := by
      rw [map_pow, HahnSeries.ofPowerSeries_X]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, ← ih, HahnSeries.single_mul_single, one_mul]; push_cast; rfl
    rw [h1, laurentSubst_ofPowerSeries, map_pow, substUnitPow_X, powerSeries_map_algebraMap_self]
    have hu_ne : PowerSeries.constantCoeff (u₀.1 ^ n) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero n (PowerSeries.isUnit_iff_constantCoeff.mp u₀.isUnit).ne_zero
    have hcoeff_ne : (HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ n)).coeff
        ((n * e : ℕ) : ℤ) ≠ 0 := by
      rw [HahnSeries.ofPowerSeries_apply_coeff, mul_pow, ← pow_mul, mul_comm e n,
        PowerSeries.coeff_mul_X_pow']
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hu_ne
    have hne : HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ n) ≠ 0 := fun h0 ↦
      hcoeff_ne (by rw [h0, HahnSeries.coeff_zero])
    apply le_antisymm
    · exact (HahnSeries.order_le_of_coeff_ne_zero hcoeff_ne).trans
        (by push_cast; ring_nf; exact le_rfl)
    · by_contra hlt; push Not at hlt
      have hc := HahnSeries.coeff_order_eq_zero.not.mpr hne
      have hnn : 0 ≤ (HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ n)).order := by
        by_contra hneg; push Not at hneg
        exact hc (ofPowerSeries_coeff_of_neg _ hneg)
      set r : ℕ := (HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ n)).order.toNat
      have hr : (r : ℤ) =
          (HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ n)).order :=
        Int.toNat_of_nonneg hnn
      rw [← hr, HahnSeries.ofPowerSeries_apply_coeff, mul_pow, ← pow_mul, mul_comm e n,
        PowerSeries.coeff_mul_X_pow'] at hc
      have hnot_le : ¬ (n * e ≤ r) := by nlinarith
      simp [hnot_le] at hc
  cases a with
  | ofNat n => exact hpow n
  | negSucc n =>
    have hinv : (HahnSeries.single (Int.negSucc n) (1 : K) : LaurentSeries K) =
        (HahnSeries.single ((n + 1 : ℕ) : ℤ) (1 : K))⁻¹ := by
      symm
      refine inv_eq_of_mul_eq_one_right ?_
      rw [HahnSeries.single_mul_single, one_mul]
      have : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
      rw [this]; rfl
    rw [hinv, map_inv₀, order_inv_laurent, hpow (n + 1)]
    have hns : Int.negSucc n = -((n : ℤ) + 1) := rfl
    rw [hns]; push_cast; ring

end LaurentOrderHelpers

section LaurentSubstAgreement

variable {K : Type u} [Field K] [IsAlgClosed K]

private theorem order_nonneg_of_ringHom_fix_K (ψ : LaurentSeries K →+* LaurentSeries K)
    (hK : ∀ c : K, ψ (HahnSeries.C c) = HahnSeries.C c) (f : PowerSeries K) :
    ψ (HahnSeries.ofPowerSeries ℤ K f) = 0 ∨
      0 ≤ (ψ (HahnSeries.ofPowerSeries ℤ K f)).order := by
  classical
  by_cases hf0 : ψ (HahnSeries.ofPowerSeries ℤ K f) = 0
  · exact Or.inl hf0
  right
  let a : K := 1 - PowerSeries.constantCoeff f
  let u : PowerSeries K := f + PowerSeries.C a
  have hu_const : PowerSeries.constantCoeff u = 1 := by simp [u, a]
  have hu_unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (hu_const ▸ isUnit_one)
  let q : ℕ := if (2 : K) ≠ 0 then 2 else 3
  have hq2 : 2 ≤ q := by dsimp only [q]; split_ifs <;> omega
  have hqK : (q : K) ≠ 0 := by
    dsimp only [q]
    split_ifs with h2
    · exact_mod_cast h2
    · push Not at h2
      have h3 : ((3 : ℕ) : K) = 2 + 1 := by norm_num
      rw [h3, h2, zero_add]; exact one_ne_zero
  have hψu_ne : ψ (HahnSeries.ofPowerSeries ℤ K u) ≠ 0 := by
    intro h0
    have hu_ne : HahnSeries.ofPowerSeries ℤ K u ≠ 0 := by
      intro hu0
      have h1 := congrArg (fun s : LaurentSeries K ↦ s.coeff ((0 : ℕ) : ℤ)) hu0
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
        hu_const, HahnSeries.coeff_zero] at h1
      exact one_ne_zero h1
    exact hu_ne (ψ.injective (h0.trans (map_zero ψ).symm))
  have hdvd : ∀ k : ℕ, ((q ^ k : ℕ) : ℤ) ∣ (ψ (HahnSeries.ofPowerSeries ℤ K u)).order := by
    intro k
    have hqk_ne : ((q ^ k : ℕ) : K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero k hqK
    obtain ⟨g, hg⟩ := PowerSeries.exists_pow_eq_of_isUnit hqk_ne hu_unit
    have hψg_pow : (ψ (HahnSeries.ofPowerSeries ℤ K g)) ^ (q ^ k) =
        ψ (HahnSeries.ofPowerSeries ℤ K u) := by rw [← map_pow, ← map_pow, hg]
    have hψg_ne : ψ (HahnSeries.ofPowerSeries ℤ K g) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero k (by omega))] at hψg_pow
      exact hψu_ne hψg_pow.symm
    exact ⟨(ψ (HahnSeries.ofPowerSeries ℤ K g)).order, by
      rw [← order_pow_laurent _ (q ^ k) hψg_ne, hψg_pow]⟩
  have hψu_ord0 : (ψ (HahnSeries.ofPowerSeries ℤ K u)).order = 0 := by
    by_contra hne
    let N : ℕ := (ψ (HahnSeries.ofPowerSeries ℤ K u)).order.natAbs
    have hle : q ^ N ≤ N := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp (hdvd N))
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    have hpow : 2 ^ N ≤ q ^ N := Nat.pow_le_pow_left hq2 N
    omega
  have hψu_eq : ψ (HahnSeries.ofPowerSeries ℤ K u) =
      ψ (HahnSeries.ofPowerSeries ℤ K f) + HahnSeries.C a := by
    change ψ (HahnSeries.ofPowerSeries ℤ K (f + PowerSeries.C a)) = _
    rw [map_add, map_add, HahnSeries.ofPowerSeries_C, hK a]
  have hf_eq : ψ (HahnSeries.ofPowerSeries ℤ K f) =
      ψ (HahnSeries.ofPowerSeries ℤ K u) - HahnSeries.C a :=
    eq_sub_of_add_eq hψu_eq.symm
  by_contra hneg; push Not at hneg
  set t : ℤ := (ψ (HahnSeries.ofPowerSeries ℤ K f)).order
  have hcoeff0 : (ψ (HahnSeries.ofPowerSeries ℤ K u)).coeff t = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (hψu_ord0 ▸ hneg)
  have hC0 : (HahnSeries.C a : LaurentSeries K).coeff t = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hneg)]
  have hlead0 : (ψ (HahnSeries.ofPowerSeries ℤ K f)).coeff t = 0 := by
    conv_lhs => rw [hf_eq]
    rw [HahnSeries.coeff_sub, hcoeff0, hC0, sub_zero]
  exact (HahnSeries.coeff_order_eq_zero.not.mpr hf0) hlead0

/-- Any ring homomorphism `ψ : M →+* LaurentSeries K` fixing `K` and sending `X` to
`u₀ * X ^ e` (`1 ≤ e`) automatically agrees with `laurentSubst he u₀` on all of
`LaurentSeries K`. -/
theorem ringHom_eq_laurentSubst {M : Type u} [Field M] [Algebra (LaurentSeries K) M]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (ψ : M →+* LaurentSeries K)
    (hK : ∀ c : K, ψ (algebraMap (LaurentSeries K) M (HahnSeries.C c)) = HahnSeries.C c)
    (hX : ψ (algebraMap (LaurentSeries K) M (HahnSeries.single 1 1)) =
      HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e))
    (s : LaurentSeries K) :
    ψ (algebraMap (LaurentSeries K) M s) = laurentSubst he u₀ s := by
  let φ : LaurentSeries K →+* LaurentSeries K := ψ.comp (algebraMap (LaurentSeries K) M)
  have hPS : ∀ f : PowerSeries K,
      φ (HahnSeries.ofPowerSeries ℤ K f) = HahnSeries.ofPowerSeries ℤ K (substUnitPow he u₀ f) := by
    intro f; ext m
    by_cases hm : m < 0
    · rw [ofPowerSeries_coeff_of_neg _ hm]
      rcases order_nonneg_of_ringHom_fix_K φ hK f with h0 | hnn
      · rw [h0, HahnSeries.coeff_zero]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm hnn)
    · push Not at hm
      let N : ℕ := m.toNat + 1
      have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
      have hmN : m < (e : ℤ) * (N : ℤ) := by
        have h1 : (N : ℤ) = m + 1 := by simp [N, hm_nat]
        have h2 : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
        nlinarith
      let fPref : PowerSeries K :=
        ∑ k ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k
      let fTail : PowerSeries K := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) f
      have hf_split : f = fPref + PowerSeries.X ^ N * fTail := by
        ext k; rw [map_add, PowerSeries.coeff_X_pow_mul']
        have hpref : PowerSeries.coeff k fPref = if k < N then PowerSeries.coeff k f else 0 := by
          simp only [fPref, map_sum]
          have hterm : ∀ j ∈ Finset.range N,
              PowerSeries.coeff k (PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j) =
                if j = k then PowerSeries.coeff k f else 0 := fun j _ ↦ by
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
            by_cases hjk : k = j
            · subst hjk; simp
            · simp [hjk, Ne.symm hjk]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Finset.mem_range]
        rw [hpref]
        by_cases hk : k < N
        · simp [hk, show ¬ (N ≤ k) by omega]
        · have hge : N ≤ k := by omega
          simp [hk, hge, fTail, Nat.sub_add_cancel hge]
      have hφK : ∀ c : K, φ (HahnSeries.C c) = HahnSeries.C c := hK
      have hφX : φ (HahnSeries.single 1 1) =
          HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e) := hX
      have hφPref : φ (HahnSeries.ofPowerSeries ℤ K fPref) =
          HahnSeries.ofPowerSeries ℤ K (substUnitPow he u₀ fPref) := by
        simp only [fPref, map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
          HahnSeries.ofPowerSeries_X, substUnitPow_C, substUnitPow_X,
          powerSeries_map_algebraMap_self]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hφK, hφX, map_mul, map_pow, HahnSeries.ofPowerSeries_X]
      have htail1 :
          (φ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ N * fTail))).coeff m = 0 := by
        have hmul : φ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ N * fTail)) =
            HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ N) *
              φ (HahnSeries.ofPowerSeries ℤ K fTail) := by
          rw [map_mul, map_pow, map_mul, map_pow, HahnSeries.ofPowerSeries_X, hφX, ← map_pow]
        rw [hmul]
        rcases order_nonneg_of_ringHom_fix_K φ hφK fTail with h0 | hnn
        · rw [h0, mul_zero, HahnSeries.coeff_zero]
        · have hne1 : HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ N) ≠ 0 := by
            intro h0
            have h2 := congrArg (PowerSeries.coeff (N * e))
              (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h0.trans (map_zero _).symm))
            rw [mul_pow, ← pow_mul, mul_comm e N, PowerSeries.coeff_mul_X_pow'] at h2
            simp only [le_refl, ↓reduceIte, Nat.sub_self, map_zero,
              PowerSeries.coeff_zero_eq_constantCoeff, map_pow] at h2
            exact pow_ne_zero N (PowerSeries.isUnit_iff_constantCoeff.mp u₀.isUnit).ne_zero h2
          by_cases hne2 : φ (HahnSeries.ofPowerSeries ℤ K fTail) = 0
          · rw [hne2, mul_zero, HahnSeries.coeff_zero]
          · refine HahnSeries.coeff_eq_zero_of_lt_order ?_
            rw [HahnSeries.order_mul hne1 hne2]
            have hord1 : (e : ℤ) * (N : ℤ) ≤
                (HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ N)).order := by
              have h1 := order_laurentSubst_single he u₀ (N : ℤ)
              have h2 : (laurentSubst (R := K) he u₀) (HahnSeries.single (N : ℤ) (1 : K)) =
                  HahnSeries.ofPowerSeries ℤ K ((u₀.1 * PowerSeries.X ^ e) ^ N) := by
                have hXpow : (HahnSeries.single (N : ℤ) (1 : K) : LaurentSeries K) =
                    HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ N) := by
                  rw [map_pow, HahnSeries.ofPowerSeries_X]
                  induction N with
                  | zero => rfl
                  | succ k ih =>
                    rw [pow_succ, ← ih, HahnSeries.single_mul_single, one_mul]; push_cast; rfl
                rw [hXpow, laurentSubst_ofPowerSeries, map_pow, substUnitPow_X,
                  powerSeries_map_algebraMap_self]
              rw [← h2, h1]
            linarith
      have htail2 : (HahnSeries.ofPowerSeries ℤ K
          (substUnitPow he u₀ (PowerSeries.X ^ N * fTail))).coeff m = 0 := by
        rw [map_mul, map_pow, substUnitPow_X, powerSeries_map_algebraMap_self, ← hm_nat,
          HahnSeries.ofPowerSeries_apply_coeff, mul_pow, ← pow_mul, mul_comm e N, mul_assoc,
          mul_comm (PowerSeries.X ^ (N * e)), ← mul_assoc, PowerSeries.coeff_mul_X_pow']
        have hlt_m : ¬ (N * e ≤ m.toNat) := by
          have : (m.toNat : ℤ) < (N : ℤ) * (e : ℤ) := by nlinarith
          exact_mod_cast not_le.mpr (by exact_mod_cast this : m.toNat < N * e)
        simp [hlt_m]
      rw [hf_split, map_add, map_add, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
        hφPref, htail1, htail2, add_zero]
  by_cases hs : s = 0
  · subst hs; simp
  let k : ℕ := (-s.order).toNat
  let f : PowerSeries K := PowerSeries.mk fun n ↦ s.coeff ((n : ℤ) - (k : ℤ))
  have hs_eq : s = HahnSeries.single (-(k : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K f := by
    ext n; rw [HahnSeries.coeff_single_mul, one_mul]
    have hshift : n - -(k : ℤ) = n + (k : ℤ) := by ring
    by_cases hnn : 0 ≤ n + (k : ℤ)
    · have hcast : ((n + (k : ℤ)).toNat : ℤ) = n + (k : ℤ) := Int.toNat_of_nonneg hnn
      rw [hshift, ← hcast, HahnSeries.ofPowerSeries_apply_coeff]; simp [f, hcast]
    · rw [ofPowerSeries_coeff_of_neg _ (by omega)]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hsingle_neg : φ (HahnSeries.single (-(k : ℤ)) (1 : K)) =
      laurentSubst he u₀ (HahnSeries.single (-(k : ℤ)) (1 : K)) := by
    have hpos : φ (HahnSeries.single (k : ℤ) (1 : K)) =
        laurentSubst he u₀ (HahnSeries.single (k : ℤ) (1 : K)) := by
      have h1 : (HahnSeries.single (k : ℤ) (1 : K) : LaurentSeries K) =
          (HahnSeries.single 1 1) ^ k := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, ← ih, HahnSeries.single_mul_single, one_mul]; push_cast; rfl
      have hφX : φ (HahnSeries.single 1 1) =
          HahnSeries.ofPowerSeries ℤ K (u₀.1 * PowerSeries.X ^ e) := hX
      rw [h1, map_pow, map_pow, hφX]; congr 1
      have hX_ps : (HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K) =
          HahnSeries.ofPowerSeries ℤ K PowerSeries.X := (HahnSeries.ofPowerSeries_X).symm
      rw [hX_ps, laurentSubst_ofPowerSeries, substUnitPow_X, powerSeries_map_algebraMap_self]
    have hinv : HahnSeries.single (-(k : ℤ)) (1 : K) =
        (HahnSeries.single (k : ℤ) (1 : K))⁻¹ := by
      symm; refine inv_eq_of_mul_eq_one_right ?_
      rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel]; rfl
    rw [hinv, map_inv₀, map_inv₀, hpos]
  change φ s = laurentSubst he u₀ s
  rw [hs_eq, map_mul, map_mul, hsingle_neg, hPS f, laurentSubst_ofPowerSeries]

end LaurentSubstAgreement

section HenselIntegrality

variable {K : Type u} [Field K] [IsAlgClosed K]

private noncomputable def revPoly {R : Type*} [CommRing R] (d : ℕ) (Q : Polynomial R) :
    Polynomial R :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (Q.coeff (d - j)) * Polynomial.X ^ j

private theorem coeff_revPoly {R : Type*} [CommRing R] (d : ℕ) (Q : Polynomial R) (n : ℕ) :
    (revPoly d Q).coeff n = if n ≤ d then Q.coeff (d - n) else 0 := by
  change (Polynomial.lcoeff R n) (revPoly d Q) = _
  simp only [revPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      Q.coeff (d - j) * (if n = j then 1 else 0) = if j = n then Q.coeff (d - n) else 0 := by
    intro j _
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hn : n ≤ d
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hn]
  · simp [show n ∉ Finset.range (d + 1) by simp [Finset.mem_range]; omega, hn]

private theorem map_revPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : ℕ) (Q : Polynomial R) : (revPoly d Q).map φ = revPoly d (Q.map φ) := by
  ext n; rw [Polynomial.coeff_map, coeff_revPoly, coeff_revPoly]; split_ifs <;> simp

private theorem revPoly_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {A B : Polynomial R}
    (hA : A.natDegree ≤ d₁) (hB : B.natDegree ≤ d₂) :
    revPoly d₁ A * revPoly d₂ B = revPoly (d₁ + d₂) (A * B) := by
  ext n; rw [Polynomial.coeff_mul, coeff_revPoly]
  by_cases hn : n ≤ d₁ + d₂
  · simp only [hn, ↓reduceIte, Polynomial.coeff_mul]
    let S₁ := (Finset.HasAntidiagonal.antidiagonal n).filter fun p : ℕ × ℕ ↦
      p.1 ≤ d₁ ∧ p.2 ≤ d₂
    let S₂ := (Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - n)).filter fun q : ℕ × ℕ ↦
      q.1 ≤ d₁ ∧ q.2 ≤ d₂
    have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (revPoly d₁ A).coeff x.1 * (revPoly d₂ B).coeff x.2 =
        ∑ x ∈ S₁, A.coeff (d₁ - x.1) * B.coeff (d₂ - x.2) := by
      have hsub1 : S₁ ⊆ Finset.HasAntidiagonal.antidiagonal n := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hmem := (Finset.mem_filter.mp hx).2
        rw [coeff_revPoly, coeff_revPoly]; simp [hmem.1, hmem.2]
      · intro x hx hnot
        simp only [S₁, Finset.mem_filter, not_and] at hnot
        rw [coeff_revPoly, coeff_revPoly]
        by_cases h1 : x.1 ≤ d₁
        · simp [h1, show ¬ (x.2 ≤ d₂) from fun h2 ↦ hnot hx h1 h2]
        · simp [h1]
    have h2 : ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - n),
        A.coeff y.1 * B.coeff y.2 = ∑ y ∈ S₂, A.coeff y.1 * B.coeff y.2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
      simp only [S₂, Finset.mem_filter, not_and] at hnot
      by_cases hy1 : y.1 ≤ d₁
      · have hy2 : d₂ < y.2 := by by_contra hle; exact hnot hy hy1 (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hy2), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA (by omega)), zero_mul]
    rw [h1, h2]
    refine Finset.sum_bij' (fun x _ ↦ (d₁ - x.1, d₂ - x.2)) (fun y _ ↦ (d₁ - y.1, d₂ - y.2))
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      simp only [S₁, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [S₂, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · intro y hy
      simp only [S₂, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy
      simp only [S₁, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · intro x hx; simp only [S₁, Finset.mem_filter] at hx; ext <;> dsimp <;> omega
    · intro y hy; simp only [S₂, Finset.mem_filter] at hy; ext <;> dsimp <;> omega
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_revPoly, coeff_revPoly]
    by_cases h1 : x.1 ≤ d₁
    · simp [h1, show ¬ (x.2 ≤ d₂) by omega]
    · simp [h1]

private theorem natDegree_revPoly_le {R : Type*} [CommRing R] (d : ℕ) (Q : Polynomial R) :
    (revPoly d Q).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_revPoly]; simp [show ¬ (n ≤ d) by omega]

/-- Helper: a monic irreducible polynomial over `K⸨T⸩` with a root in `K⟦T⟧` (under
`laurentSubst he u₀`) has all coefficients in `K⟦T⟧`. -/
private theorem coeff_order_nonneg_of_irreducible_root_powerSeries
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {P : Polynomial (LaurentSeries K)}
    (hPmon : P.Monic) (hPirr : Irreducible P) {α : PowerSeries K}
    (hroot : Polynomial.eval (HahnSeries.ofPowerSeries ℤ K α)
      (P.map (laurentSubst (R := K) he u₀)) = 0) :
    ∀ j : ℕ, P.coeff j = 0 ∨ 0 ≤ (P.coeff j).order := by
  classical
  have hPne : P ≠ 0 := hPmon.ne_zero
  let d : ℕ := P.natDegree
  by_contra hnot; push Not at hnot
  obtain ⟨j_bad, hj_ne, hj_neg⟩ := hnot
  obtain ⟨j₀, hj₀S, hj₀_min⟩ :=
    P.support.exists_min_image (fun j ↦ (P.coeff j).order) (Polynomial.support_nonempty.mpr hPne)
  have hmin_neg : (P.coeff j₀).order < 0 :=
    lt_of_le_of_lt (hj₀_min j_bad (Polynomial.mem_support_iff.mpr hj_ne)) hj_neg
  let m : ℕ := (-(P.coeff j₀).order).toNat
  have hm_pos : 1 ≤ m := by omega
  have hm_eq : -(m : ℤ) = (P.coeff j₀).order := by omega
  let Q : Polynomial (PowerSeries K) :=
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (PowerSeries.mk fun n ↦ (P.coeff j).coeff ((n : ℤ) - (m : ℤ))) *
        Polynomial.X ^ j
  have hQ_coeff_raw : ∀ j : ℕ, Q.coeff j =
      if j ≤ d then PowerSeries.mk fun n ↦ (P.coeff j).coeff ((n : ℤ) - (m : ℤ)) else 0 := by
    intro j
    change (Polynomial.lcoeff (PowerSeries K) j) Q = _
    simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (PowerSeries.mk fun n ↦ (P.coeff i).coeff ((n : ℤ) - (m : ℤ))) * (if j = i then 1 else 0) =
          if i = j then PowerSeries.mk fun n ↦ (P.coeff j).coeff ((n : ℤ) - (m : ℤ)) else 0 := by
      intro i _; by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hj : j ≤ d
    · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hj]
    · simp [show j ∉ Finset.range (d + 1) by simp [Finset.mem_range]; omega, hj]
  have hQ_coeff : ∀ j : ℕ, PowerSeries.coeff 0 (Q.coeff j) =
      if j ≤ d then (P.coeff j).coeff (-(m : ℤ)) else 0 := fun j ↦ by
    rw [hQ_coeff_raw j]; by_cases hj : j ≤ d <;> simp [hj]
  have hQ_map : Q.map (algebraMap (PowerSeries K) (LaurentSeries K)) =
      Polynomial.C (HahnSeries.single (m : ℤ) (1 : K)) * P := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hQ_coeff_raw j]
    by_cases hj : j ≤ d
    · simp only [hj, ↓reduceIte]
      ext t; rw [HahnSeries.coeff_single_mul, one_mul]
      cases t with
      | ofNat n =>
        change (HahnSeries.ofPowerSeries ℤ K _).coeff (n : ℤ) = (P.coeff j).coeff ((n : ℤ) - m)
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      | negSucc n =>
        change (HahnSeries.ofPowerSeries ℤ K _).coeff (Int.negSucc n) = _
        rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n)]
        by_cases hPj0 : P.coeff j = 0
        · rw [hPj0, HahnSeries.coeff_zero]
        · have hord_ge : -(m : ℤ) ≤ (P.coeff j).order :=
            hm_eq ▸ hj₀_min j (Polynomial.mem_support_iff.mpr hPj0)
          exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm
    · simp only [hj, ↓reduceIte, map_zero]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < j), mul_zero]
  have hQ_deg : Q.natDegree = d := by
    have hne_sm : (HahnSeries.single (m : ℤ) (1 : K) : LaurentSeries K) ≠ 0 := by
      intro h0
      have := congrArg (fun s : LaurentSeries K ↦ s.coeff (m : ℤ)) h0
      simp [HahnSeries.coeff_single_same] at this
    have h1 : (Q.map (algebraMap (PowerSeries K) (LaurentSeries K))).natDegree = d := by
      rw [hQ_map, Polynomial.natDegree_C_mul hne_sm]
    exact (Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) Q).symm.trans h1
  let Qbar : Polynomial K := Q.map PowerSeries.constantCoeff
  have hQbar_ne : Qbar ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff j₀) h0
    have hj₀le : j₀ ≤ d := Polynomial.le_natDegree_of_mem_supp j₀ hj₀S
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
      hQ_coeff j₀] at hc
    simp only [hj₀le, ↓reduceIte, hm_eq] at hc
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (Polynomial.mem_support_iff.mp hj₀S)) hc
  have hQbar_lt : Qbar.natDegree < d := by
    refine lt_of_le_of_ne (hQ_deg ▸ Polynomial.natDegree_map_le) ?_
    intro heq
    have hlc : Qbar.coeff d ≠ 0 := heq ▸ Polynomial.leadingCoeff_ne_zero.mpr hQbar_ne
    rw [Polynomial.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff, hQ_coeff d] at hlc
    simp only [le_refl, ↓reduceIte, show P.coeff d = 1 from hPmon.coeff_natDegree] at hlc
    exact hlc (by
      change (HahnSeries.single (0 : ℤ) (1 : K)).coeff (-(m : ℤ)) = 0
      exact HahnSeries.coeff_single_of_ne (by omega))
  have hQbar_root : Qbar.eval (PowerSeries.constantCoeff α) = 0 := by
    have hQ_eval_L : Polynomial.eval (HahnSeries.ofPowerSeries ℤ K α)
        ((Q.map (algebraMap (PowerSeries K) (LaurentSeries K))).map
          (laurentSubst (R := K) he u₀)) = 0 := by
      rw [hQ_map, Polynomial.map_mul, Polynomial.eval_mul, hroot, mul_zero]
    have hQ_eval_PS : Polynomial.eval α (Q.map (substUnitPow he u₀)) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_zero, ← hQ_eval_L, Polynomial.eval_map, Polynomial.eval_map,
        Polynomial.hom_eval₂, Polynomial.eval₂_map]
      congr 1
      apply RingHom.ext; intro p
      exact (laurentSubst_ofPowerSeries (R := K) he u₀ p).symm
    have hconst := congrArg PowerSeries.constantCoeff hQ_eval_PS
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at hconst
    have hcomp : PowerSeries.constantCoeff.comp (substUnitPow (R := K) he u₀) =
        PowerSeries.constantCoeff := RingHom.ext (constantCoeff_substUnitPow (R := K) he u₀)
    simpa only [Qbar, Polynomial.eval_map, hcomp] using hconst
  have hQbar_deg_pos : 1 ≤ Qbar.natDegree := by
    by_contra h0
    have hC : Qbar = Polynomial.C (Qbar.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hc0 : Qbar.coeff 0 ≠ 0 := fun h ↦ hQbar_ne (by rw [hC, h, map_zero])
    rw [hC, Polynomial.eval_C] at hQbar_root; exact hc0 hQbar_root
  obtain ⟨c, hc_ne⟩ : ∃ c : K, Qbar.eval c ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hsub : (Set.univ : Set K) ⊆ (Qbar.roots.toFinset : Set K) := fun c _ ↦
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hQbar_ne).mpr (hall0 c)))
    exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
  let Qc : Polynomial (PowerSeries K) := Q.comp (Polynomial.X + Polynomial.C (PowerSeries.C c))
  have hQc_deg : Qc.natDegree = d := by
    rw [Polynomial.natDegree_comp, hQ_deg, Polynomial.natDegree_X_add_C, mul_one]
  let QcBar : Polynomial K := Qc.map PowerSeries.constantCoeff
  have hQcBar_eq : QcBar = Qbar.comp (Polynomial.X + Polynomial.C c) := by
    simp [QcBar, Qc, Qbar, Polynomial.map_comp]
  let k : ℕ := QcBar.natDegree
  have hk_eq : k = Qbar.natDegree := by
    rw [show k = QcBar.natDegree from rfl, hQcBar_eq, Polynomial.natDegree_comp,
      Polynomial.natDegree_X_add_C, mul_one]
  have hk_pos : 1 ≤ k := hk_eq ▸ hQbar_deg_pos
  have hk_lt : k < d := hk_eq ▸ hQbar_lt
  have hQc0_const : PowerSeries.constantCoeff (Qc.coeff 0) = Qbar.eval c := by
    have h1 : QcBar.coeff 0 = Qbar.eval c := by
      rw [hQcBar_eq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
    simpa [QcBar, Polynomial.coeff_map] using h1
  have hQc0_unit : IsUnit (Qc.coeff 0) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hQc0_const ▸ isUnit_iff_ne_zero.mpr hc_ne)
  let u : (PowerSeries K)ˣ := hQc0_unit.unit
  have hu_val : u.1 = Qc.coeff 0 := IsUnit.unit_spec hQc0_unit
  let R : Polynomial (PowerSeries K) := Polynomial.C u⁻¹.1 * revPoly d Qc
  have hR_monic : R.Monic := by
    have hcd : R.coeff d = 1 := by
      rw [Polynomial.coeff_C_mul, coeff_revPoly]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, ← hu_val]; exact Units.inv_mul u
    have hdeg : R.natDegree = d := le_antisymm
      (le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_revPoly_le d Qc))
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcd]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcd]
  let Rbar : Polynomial K := R.map PowerSeries.constantCoeff
  let hbar : Polynomial K := Polynomial.C (PowerSeries.constantCoeff u⁻¹.1) * revPoly k QcBar
  have hbar_deg : hbar.natDegree = k := by
    have hck : hbar.coeff k = 1 := by
      rw [Polynomial.coeff_C_mul, coeff_revPoly]
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      have hc0 : QcBar.coeff 0 = PowerSeries.constantCoeff u.1 := by
        rw [hu_val]; simp [QcBar, Polynomial.coeff_map]
      rw [hc0, ← map_mul, Units.inv_mul, map_one]
    exact le_antisymm
      (le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_revPoly_le k QcBar))
      (Polynomial.le_natDegree_of_ne_zero (by rw [hck]; exact one_ne_zero))
  have hRbar_eq : Polynomial.X ^ (d - k) * hbar = Rbar := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    rw [Polynomial.coeff_X_pow_mul']
    simp only [Rbar, R, hbar, Polynomial.map_mul, Polynomial.map_C, map_revPoly,
      Polynomial.coeff_C_mul, coeff_revPoly]
    by_cases hge : d - k ≤ n
    · simp only [hge, ↓reduceIte]
      by_cases hn : n ≤ d
      · have hsub : n - (d - k) ≤ k := by omega
        have hidx : k - (n - (d - k)) = d - n := by omega
        simp [hn, hsub, hidx, QcBar]
      · simp [hn, show ¬ (n - (d - k) ≤ k) by omega]
    · simp only [hge, ↓reduceIte]
      by_cases hn : n ≤ d
      · simp only [hn, ↓reduceIte]
        have h0 : QcBar.coeff (d - n) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        change 0 = PowerSeries.constantCoeff u⁻¹.1 * QcBar.coeff (d - n)
        rw [h0, mul_zero]
      · simp [hn]
  have hbar_c0 : hbar.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_C_mul, coeff_revPoly]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have huinv_ne : PowerSeries.constantCoeff u⁻¹.1 ≠ 0 :=
      (PowerSeries.isUnit_iff_constantCoeff.mp u⁻¹.isUnit).ne_zero
    have hQcBar_ne : QcBar ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
      rw [Polynomial.coeff_zero, hQcBar_eq, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_comp] at hc
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at hc
      exact hc_ne hc
    exact mul_ne_zero huinv_ne (Polynomial.leadingCoeff_ne_zero.mpr hQcBar_ne)
  have hcop : IsCoprime (Polynomial.X ^ (d - k) : Polynomial K) hbar :=
    IsCoprime.pow_left (Polynomial.prime_X.coprime_iff_not_dvd.mpr fun hdvd ↦
      hbar_c0 (Polynomial.X_dvd_iff.mp hdvd))
  obtain ⟨G, H, hG_mon, hH_mon, hG_bar, hH_bar, hGH⟩ :=
    Polynomial.Monic.exists_monic_mul_eq_of_isCoprime hR_monic (Polynomial.monic_X_pow (d - k))
      hcop hRbar_eq.symm
  have hG_deg : G.natDegree = d - k := by
    rw [← hG_mon.natDegree_map PowerSeries.constantCoeff, hG_bar, Polynomial.natDegree_X_pow]
  have hH_deg : H.natDegree = k := by
    rw [← hH_mon.natDegree_map PowerSeries.constantCoeff, hH_bar, hbar_deg]
  have hrev_R : revPoly d R = Polynomial.C u⁻¹.1 * Qc := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    rw [coeff_revPoly]
    by_cases hn : n ≤ d
    · simp only [hn, ↓reduceIte, R, Polynomial.coeff_C_mul, coeff_revPoly]
      have hsub : d - n ≤ d := by omega
      simp only [hsub, ↓reduceIte, Nat.sub_sub_self hn]
    · simp only [hn, ↓reduceIte, Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Qc.natDegree < n), mul_zero]
  have hrev_prod : revPoly (d - k) G * revPoly k H = Polynomial.C u⁻¹.1 * Qc := by
    rw [revPoly_mul (le_of_eq hG_deg) (le_of_eq hH_deg), Nat.sub_add_cancel (le_of_lt hk_lt),
      hGH, hrev_R]
  let fL := algebraMap (PowerSeries K) (LaurentSeries K)
  let A : Polynomial (LaurentSeries K) :=
    Polynomial.C (HahnSeries.single (-(m : ℤ)) (1 : K) * fL u.1) *
      ((revPoly (d - k) G).map fL).comp (Polynomial.X - Polynomial.C (HahnSeries.C c))
  let B : Polynomial (LaurentSeries K) :=
    ((revPoly k H).map fL).comp (Polynomial.X - Polynomial.C (HahnSeries.C c))
  have hP_fact : P = A * B := by
    have hmap := congrArg (Polynomial.map fL) hrev_prod
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at hmap
    have hQc_comp : (Qc.map fL).comp (Polynomial.X - Polynomial.C (HahnSeries.C c)) =
        Q.map fL := by
      simp only [Qc, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      rw [Polynomial.comp_assoc]
      have hcancel : (Polynomial.X + Polynomial.C (fL (PowerSeries.C c))).comp
          (Polynomial.X - Polynomial.C (HahnSeries.C c)) = Polynomial.X := by
        have hfC : fL (PowerSeries.C c) = HahnSeries.C c := HahnSeries.ofPowerSeries_C c
        rw [hfC]; simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [hcancel, Polynomial.comp_X]
    have hcomp_eq := congrArg (fun p : Polynomial (LaurentSeries K) ↦
      p.comp (Polynomial.X - Polynomial.C (HahnSeries.C c))) hmap
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, hQc_comp, hQ_map] at hcomp_eq
    have hmul := congrArg (fun p : Polynomial (LaurentSeries K) ↦
      Polynomial.C (HahnSeries.single (-(m : ℤ)) (1 : K) * fL u.1) * p) hcomp_eq
    dsimp only [A, B]
    rw [mul_assoc, hmul, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    have hcancel_coeff :
        HahnSeries.single (-(m : ℤ)) (1 : K) * fL u.1 *
          fL u⁻¹.1 * HahnSeries.single (m : ℤ) (1 : K) = 1 := by
      have hu1 : fL u.1 * fL u⁻¹.1 = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [mul_assoc (HahnSeries.single (-(m : ℤ)) (1 : K)), hu1, mul_one,
        HahnSeries.single_mul_single, one_mul, neg_add_cancel]; rfl
    rw [hcancel_coeff, map_one, one_mul]
  have hA_deg : A.natDegree ≤ d - k := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    exact le_trans Polynomial.natDegree_map_le (natDegree_revPoly_le (d - k) G)
  have hB_deg : B.natDegree ≤ k := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    exact le_trans Polynomial.natDegree_map_le (natDegree_revPoly_le k H)
  rcases hPirr.isUnit_or_isUnit hP_fact with hAu | hBu
  · have hA0 : A.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hAu
    have hAne : A ≠ 0 := hAu.ne_zero
    have hBne : B ≠ 0 := fun h0 ↦ hPne (by rw [hP_fact, h0, mul_zero])
    have hd_eq : d = B.natDegree := by
      change P.natDegree = B.natDegree
      rw [hP_fact, Polynomial.natDegree_mul hAne hBne, hA0, zero_add]
    omega
  · have hB0 : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hBu
    have hBne : B ≠ 0 := hBu.ne_zero
    have hAne : A ≠ 0 := fun h0 ↦ hPne (by rw [hP_fact, h0, zero_mul])
    have hd_eq : d = A.natDegree := by
      change P.natDegree = A.natDegree
      rw [hP_fact, Polynomial.natDegree_mul hAne hBne, hB0, add_zero]
    omega

/-- **Hensel integrality criterion over `K⸨T⸩`**: if `x ∈ M` is algebraic over `L = LaurentSeries K`
and `ψ : M →+* LaurentSeries K` extends `laurentSubst he u₀`, then `x` is integral over
`PowerSeries K` if and only if `x = 0` or `0 ≤ (ψ x).order`. -/
theorem isIntegral_powerSeries_iff_order_nonneg {M : Type u} [Field M]
    [Algebra (LaurentSeries K) M] [Algebra (PowerSeries K) M]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) M]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (ψ : M →+* LaurentSeries K)
    (hψ : ∀ s : LaurentSeries K, ψ (algebraMap (LaurentSeries K) M s) = laurentSubst he u₀ s)
    {x : M} (hx_alg : IsAlgebraic (LaurentSeries K) x) :
    IsIntegral (PowerSeries K) x ↔ x = 0 ∨ 0 ≤ (ψ x).order := by
  constructor
  · intro hx_int
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    obtain ⟨P, hPmon, hPeval⟩ := hx_int
    have hψ_eval : Polynomial.aeval (ψ x) (P.map (substUnitPow he u₀)) = 0 := by
      have h1 := congrArg ψ hPeval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (PowerSeries K) (LaurentSeries K)).comp (substUnitPow he u₀) =
          ψ.comp (algebraMap (PowerSeries K) M) := by
        apply RingHom.ext; intro p
        change HahnSeries.ofPowerSeries ℤ K (substUnitPow he u₀ p) =
          ψ (algebraMap (PowerSeries K) M p)
        rw [IsScalarTower.algebraMap_apply (PowerSeries K) (LaurentSeries K) M, hψ,
          LaurentSeries.coe_algebraMap, laurentSubst_ofPowerSeries]
      rwa [hcomp]
    obtain ⟨a, ha⟩ :=
      (isIntegrallyClosed_iff (LaurentSeries K)).mp
        (inferInstance : IsIntegrallyClosed (PowerSeries K))
        ⟨P.map (substUnitPow he u₀), hPmon.map _, hψ_eval⟩
    have hψx_ne : ψ x ≠ 0 := fun h0 ↦ hx0 (ψ.injective (h0.trans (map_zero ψ).symm))
    by_contra hneg; push Not at hneg
    have h0 : (ψ x).coeff (ψ x).order = 0 := by
      have ha' : HahnSeries.ofPowerSeries ℤ K a = ψ x := by rwa [← LaurentSeries.coe_algebraMap]
      rw [← ha']
      exact ofPowerSeries_coeff_of_neg a (ha'.symm ▸ hneg)
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hψx_ne) h0
  · intro hord
    rcases hord with rfl | hnn
    · exact isIntegral_zero
    let P : Polynomial (LaurentSeries K) := minpoly (LaurentSeries K) x
    have hPmon : P.Monic := minpoly.monic hx_alg.isIntegral
    have hPirr : Irreducible P := minpoly.irreducible hx_alg.isIntegral
    let d : ℕ := P.natDegree
    let α : PowerSeries K := PowerSeries.mk fun n ↦ (ψ x).coeff (n : ℤ)
    have hα_eq : HahnSeries.ofPowerSeries ℤ K α = ψ x := by
      ext t
      cases t with
      | ofNat n =>
        change (HahnSeries.ofPowerSeries ℤ K α).coeff (n : ℤ) = (ψ x).coeff (n : ℤ)
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      | negSucc n =>
        rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n)]
        exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm
    have hroot : Polynomial.eval (HahnSeries.ofPowerSeries ℤ K α)
        (P.map (laurentSubst (R := K) he u₀)) = 0 := by
      have h1 := congrArg ψ (minpoly.aeval (LaurentSeries K) x)
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
      have hcomp : ψ.comp (algebraMap (LaurentSeries K) M) = laurentSubst (R := K) he u₀ :=
        RingHom.ext hψ
      rwa [hα_eq, Polynomial.eval_map, ← hcomp]
    have hall := coeff_order_nonneg_of_irreducible_root_powerSeries he u₀ hPmon hPirr hroot
    let P₀ : Polynomial (PowerSeries K) :=
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (PowerSeries.mk fun n ↦ (P.coeff j).coeff (n : ℤ)) * Polynomial.X ^ j
    have hP₀_coeff : ∀ j : ℕ, P₀.coeff j =
        if j ≤ d then PowerSeries.mk fun n ↦ (P.coeff j).coeff (n : ℤ) else 0 := by
      intro j
      change (Polynomial.lcoeff (PowerSeries K) j) P₀ = _
      simp only [P₀, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have hterm : ∀ i ∈ Finset.range (d + 1),
          (PowerSeries.mk fun n ↦ (P.coeff i).coeff (n : ℤ)) * (if j = i then 1 else 0) =
            if i = j then PowerSeries.mk fun n ↦ (P.coeff j).coeff (n : ℤ) else 0 := by
        intro i _; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hj : j ≤ d
      · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hj]
      · simp [show j ∉ Finset.range (d + 1) by simp [Finset.mem_range]; omega, hj]
    have hP₀_map : P₀.map (algebraMap (PowerSeries K) (LaurentSeries K)) = P := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rw [Polynomial.coeff_map, hP₀_coeff j]
      by_cases hj : j ≤ d
      · simp only [hj, ↓reduceIte]
        ext t
        cases t with
        | ofNat n =>
          change (HahnSeries.ofPowerSeries ℤ K _).coeff (n : ℤ) = (P.coeff j).coeff (n : ℤ)
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        | negSucc n =>
          change (HahnSeries.ofPowerSeries ℤ K _).coeff (Int.negSucc n) = _
          rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n)]
          rcases hall j with h0 | hjnn
          · rw [h0, HahnSeries.coeff_zero]
          · exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm
      · simp only [hj, ↓reduceIte, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < j)).symm
    have hP₀_mon : P₀.Monic :=
      Polynomial.monic_of_injective
        (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) (hP₀_map ▸ hPmon)
    refine ⟨P₀, hP₀_mon, ?_⟩
    have heval : Polynomial.aeval x P = 0 := minpoly.aeval (LaurentSeries K) x
    rw [← hP₀_map, Polynomial.aeval_def, Polynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq (PowerSeries K) (LaurentSeries K) M] at heval
    exact heval

end HenselIntegrality

section CanonicalValuation

variable {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
variable [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M]

/-- The canonical normalized `T`-adic valuation on a finite extension `M / LaurentSeries K`:
`((Algebra.norm (LaurentSeries K) x).order : ℚ) / (Module.finrank (LaurentSeries K) M : ℚ)`. -/
noncomputable def laurentExtVal (x : M) : ℚ :=
  ((Algebra.norm (LaurentSeries K) x).order : ℚ) /
    (Module.finrank (LaurentSeries K) M : ℚ)

omit [IsAlgClosed K] in
@[simp]
theorem laurentExtVal_zero : laurentExtVal (K := K) (0 : M) = 0 := by simp [laurentExtVal]

omit [IsAlgClosed K] [FiniteDimensional (LaurentSeries K) M] in
@[simp]
theorem laurentExtVal_one : laurentExtVal (K := K) (1 : M) = 0 := by simp [laurentExtVal]

private theorem order_norm_nonneg_iff_order_embedding_nonneg
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (ψ : M →+* LaurentSeries K)
    (hψ : ∀ s : LaurentSeries K, ψ (algebraMap (LaurentSeries K) M s) = laurentSubst he u₀ s)
    {x : M} (hx : x ≠ 0) :
    0 ≤ (Algebra.norm (LaurentSeries K) x).order ↔ 0 ≤ (ψ x).order := by
  let _ : Algebra (PowerSeries K) M :=
    ((algebraMap (LaurentSeries K) M).comp (algebraMap (PowerSeries K) (LaurentSeries K))).toAlgebra
  have _ : IsScalarTower (PowerSeries K) (LaurentSeries K) M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hMpos : 0 < Module.finrank (LaurentSeries K) M := Module.finrank_pos
  have hnorm_ne : ∀ y : M, y ≠ 0 → Algebra.norm (LaurentSeries K) y ≠ 0 := fun y hy ↦
    (Algebra.norm_eq_zero_iff.not).mpr hy
  have hψ_ne : ∀ y : M, y ≠ 0 → ψ y ≠ 0 := fun y hy h0 ↦
    hy (ψ.injective (h0.trans (map_zero ψ).symm))
  have hInt_norm : ∀ y : M, y ≠ 0 → 0 ≤ (ψ y).order →
      0 ≤ (Algebra.norm (LaurentSeries K) y).order := by
    intro y hy hnn
    have hint : IsIntegral (PowerSeries K) y :=
      (isIntegral_powerSeries_iff_order_nonneg he u₀ ψ hψ
        (Algebra.IsIntegral.isIntegral y).isAlgebraic).mpr (Or.inr hnn)
    have hnorm_int : IsIntegral (PowerSeries K) (Algebra.norm (LaurentSeries K) y) :=
      Algebra.isIntegral_norm (K := LaurentSeries K) hint
    obtain ⟨a, ha⟩ :=
      (isIntegrallyClosed_iff (LaurentSeries K)).mp
        (inferInstance : IsIntegrallyClosed (PowerSeries K)) hnorm_int
    by_contra hneg; push Not at hneg
    have h0 : (Algebra.norm (LaurentSeries K) y).coeff
        (Algebra.norm (LaurentSeries K) y).order = 0 := by
      have ha' : HahnSeries.ofPowerSeries ℤ K a = Algebra.norm (LaurentSeries K) y := by
        rwa [← LaurentSeries.coe_algebraMap]
      rw [← ha']
      exact ofPowerSeries_coeff_of_neg a (ha'.symm ▸ hneg)
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (hnorm_ne y hy)) h0
  constructor
  · intro hnn
    by_contra hneg; push Not at hneg
    let y : M := algebraMap (LaurentSeries K) M (HahnSeries.single (-1 : ℤ) (1 : K)) * (x⁻¹) ^ e
    have hs1_ne : (HahnSeries.single (-1 : ℤ) (1 : K) : LaurentSeries K) ≠ 0 := by
      intro h0
      have := congrArg (fun s : LaurentSeries K ↦ s.coeff (-1)) h0
      simp [HahnSeries.coeff_single_same] at this
    have hy_ne : y ≠ 0 := mul_ne_zero (fun h0 ↦
      hs1_ne ((algebraMap (LaurentSeries K) M).injective (h0.trans (map_zero _).symm)))
      (pow_ne_zero e (inv_ne_zero hx))
    have hψy_ord : 0 ≤ (ψ y).order := by
      simp only [y, map_mul, map_pow, map_inv₀, hψ]
      have hs_ne : (laurentSubst (R := K) he u₀) (HahnSeries.single (-1 : ℤ) (1 : K)) ≠ 0 :=
        fun h0 ↦ hs1_ne ((laurentSubst (R := K) he u₀).injective (h0.trans (map_zero _).symm))
      rw [HahnSeries.order_mul hs_ne (pow_ne_zero e (inv_ne_zero (hψ_ne x hx))),
        order_laurentSubst_single he u₀ (-1),
        order_pow_laurent _ e (inv_ne_zero (hψ_ne x hx)), order_inv_laurent]
      nlinarith
    have hnorm_y := hInt_norm y hy_ne hψy_ord
    have hnorm_inv : Algebra.norm (LaurentSeries K) x⁻¹ =
        (Algebra.norm (LaurentSeries K) x)⁻¹ := by
      symm; refine inv_eq_of_mul_eq_one_right ?_
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have hny_eq : Algebra.norm (LaurentSeries K) y =
        (HahnSeries.single (-1 : ℤ) (1 : K)) ^ Module.finrank (LaurentSeries K) M *
          ((Algebra.norm (LaurentSeries K) x)⁻¹) ^ e := by
      simp only [y, map_mul, map_pow, hnorm_inv, Algebra.norm_algebraMap]
    rw [hny_eq, HahnSeries.order_mul (pow_ne_zero _ hs1_ne)
        (pow_ne_zero e (inv_ne_zero (hnorm_ne x hx))),
      order_pow_laurent _ _ hs1_ne, order_pow_laurent _ _ (inv_ne_zero (hnorm_ne x hx)),
      HahnSeries.order_single one_ne_zero, order_inv_laurent] at hnorm_y
    nlinarith
  · exact hInt_norm x hx

/-- On a finite extension `M / LaurentSeries K`, `laurentExtVal x` coincides with
`((ψ x).order : ℚ) / (e : ℚ)` for any embedding `ψ : M →+* LaurentSeries K` extending
`laurentSubst he u₀`. -/
theorem laurentExtVal_eq_div_ramification {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (ψ : M →+* LaurentSeries K)
    (hψ : ∀ s : LaurentSeries K, ψ (algebraMap (LaurentSeries K) M s) = laurentSubst he u₀ s)
    {x : M} (hx : x ≠ 0) :
    laurentExtVal (K := K) x = ((ψ x).order : ℚ) / (e : ℚ) := by
  have hMpos : (0 : ℚ) < (Module.finrank (LaurentSeries K) M : ℚ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (LaurentSeries K) M)
  have hepos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 0 < e)
  have hnorm_ne : Algebra.norm (LaurentSeries K) x ≠ 0 :=
    (Algebra.norm_eq_zero_iff.not).mpr hx
  have hψx_ne : ψ x ≠ 0 := fun h0 ↦ hx (ψ.injective (h0.trans (map_zero ψ).symm))
  have hcmp : ∀ (a : ℤ) (b : ℕ), 1 ≤ b →
      (0 ≤ (b : ℤ) * (Algebra.norm (LaurentSeries K) x).order -
          (Module.finrank (LaurentSeries K) M : ℤ) * a ↔
        0 ≤ (b : ℤ) * (ψ x).order - (e : ℤ) * a) := by
    intro a b hb
    let y : M := x ^ b * algebraMap (LaurentSeries K) M (HahnSeries.single (-a) (1 : K))
    have hs_ne : (HahnSeries.single (-a) (1 : K) : LaurentSeries K) ≠ 0 := by
      intro h0
      have := congrArg (fun s : LaurentSeries K ↦ s.coeff (-a)) h0
      simp [HahnSeries.coeff_single_same] at this
    have hy_ne : y ≠ 0 := mul_ne_zero (pow_ne_zero b hx) (fun h0 ↦
      hs_ne ((algebraMap (LaurentSeries K) M).injective (h0.trans (map_zero _).symm)))
    have hiff := order_norm_nonneg_iff_order_embedding_nonneg he u₀ ψ hψ hy_ne
    have hnorm_y : (Algebra.norm (LaurentSeries K) y).order =
        (b : ℤ) * (Algebra.norm (LaurentSeries K) x).order -
          (Module.finrank (LaurentSeries K) M : ℤ) * a := by
      simp only [y, map_mul, map_pow, Algebra.norm_algebraMap]
      rw [HahnSeries.order_mul (pow_ne_zero b hnorm_ne) (pow_ne_zero _ hs_ne),
        order_pow_laurent _ b hnorm_ne, order_pow_laurent _ _ hs_ne,
        HahnSeries.order_single one_ne_zero]; ring
    have hψ_y : (ψ y).order = (b : ℤ) * (ψ x).order - (e : ℤ) * a := by
      simp only [y, map_mul, map_pow, hψ]
      have hs'_ne : (laurentSubst (R := K) he u₀) (HahnSeries.single (-a) (1 : K)) ≠ 0 :=
        fun h0 ↦ hs_ne ((laurentSubst (R := K) he u₀).injective (h0.trans (map_zero _).symm))
      rw [HahnSeries.order_mul (pow_ne_zero b hψx_ne) hs'_ne, order_pow_laurent _ b hψx_ne,
        order_laurentSubst_single he u₀ (-a)]; ring
    rwa [hnorm_y, hψ_y] at hiff
  have hle1 : (Module.finrank (LaurentSeries K) M : ℤ) * (ψ x).order ≤
      (e : ℤ) * (Algebra.norm (LaurentSeries K) x).order := by
    have h := (hcmp (ψ x).order e he).mpr (by ring_nf; exact le_rfl); linarith
  have hle2 : (e : ℤ) * (Algebra.norm (LaurentSeries K) x).order ≤
      (Module.finrank (LaurentSeries K) M : ℤ) * (ψ x).order := by
    have h := (hcmp (Algebra.norm (LaurentSeries K) x).order
      (Module.finrank (LaurentSeries K) M) Module.finrank_pos).mp (by ring_nf; exact le_rfl)
    linarith
  have heq : ((e : ℤ) * (Algebra.norm (LaurentSeries K) x).order : ℚ) =
      ((Module.finrank (LaurentSeries K) M : ℤ) * (ψ x).order : ℚ) := by
    exact_mod_cast le_antisymm hle2 hle1
  rw [laurentExtVal, div_eq_div_iff hMpos.ne' hepos.ne']
  push_cast at heq; linarith

omit [IsAlgClosed K] in
/-- Multiplicativity of `laurentExtVal` on nonzero elements. -/
theorem laurentExtVal_mul {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    laurentExtVal (K := K) (x * y) = laurentExtVal (K := K) x + laurentExtVal (K := K) y := by
  have hnx : Algebra.norm (LaurentSeries K) x ≠ 0 := (Algebra.norm_eq_zero_iff.not).mpr hx
  have hny : Algebra.norm (LaurentSeries K) y ≠ 0 := (Algebra.norm_eq_zero_iff.not).mpr hy
  simp only [laurentExtVal, map_mul, HahnSeries.order_mul hnx hny, Int.cast_add, add_div]

omit [IsAlgClosed K] in
/-- Inversion law for `laurentExtVal`. -/
theorem laurentExtVal_inv (x : M) :
    laurentExtVal (K := K) x⁻¹ = -laurentExtVal (K := K) x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hnorm_inv : Algebra.norm (LaurentSeries K) x⁻¹ = (Algebra.norm (LaurentSeries K) x)⁻¹ := by
    symm; refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  simp only [laurentExtVal, hnorm_inv, order_inv_laurent, Int.cast_neg, neg_div]

/-- Negation invariance of `laurentExtVal`. -/
theorem laurentExtVal_neg (x : M) :
    laurentExtVal (K := K) (-x) = laurentExtVal (K := K) x := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨e, he, u₀, ψ, hK, hX⟩ := exists_laurentSeries_embedding_of_finite (K := K) (M := M)
  have hψ := ringHom_eq_laurentSubst he u₀ ψ hK hX
  rw [laurentExtVal_eq_div_ramification he u₀ ψ hψ (neg_ne_zero.mpr hx),
    laurentExtVal_eq_div_ramification he u₀ ψ hψ hx, map_neg, HahnSeries.order_neg]

omit [IsAlgClosed K] in
/-- Normalization of `laurentExtVal` on `LaurentSeries K`-scalars. -/
@[simp]
theorem laurentExtVal_algebraMap (s : LaurentSeries K) :
    laurentExtVal (K := K) (algebraMap (LaurentSeries K) M s) = (s.order : ℚ) := by
  by_cases hs : s = 0
  · subst hs; simp
  have hMpos : (Module.finrank (LaurentSeries K) M : ℚ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (LaurentSeries K) M).ne'
  simp only [laurentExtVal, Algebra.norm_algebraMap, order_pow_laurent s _ hs, Int.cast_mul,
    Int.cast_natCast]
  field_simp

/-- Ultrametric inequality for `laurentExtVal`. -/
theorem min_laurentExtVal_le_add {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (laurentExtVal (K := K) x) (laurentExtVal (K := K) y) ≤
      laurentExtVal (K := K) (x + y) := by
  obtain ⟨e, he, u₀, ψ, hK, hX⟩ := exists_laurentSeries_embedding_of_finite (K := K) (M := M)
  have hψ := ringHom_eq_laurentSubst he u₀ ψ hK hX
  have hepos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 0 < e)
  rw [laurentExtVal_eq_div_ramification he u₀ ψ hψ hx,
    laurentExtVal_eq_div_ramification he u₀ ψ hψ hy,
    laurentExtVal_eq_div_ramification he u₀ ψ hψ hxy, map_add]
  have hψxy : ψ x + ψ y ≠ 0 := fun h0 ↦ hxy (ψ.injective (by rw [map_add, h0, map_zero]))
  have hord : min (ψ x).order (ψ y).order ≤ (ψ x + ψ y).order := by
    by_contra hlt; push Not at hlt
    have h1 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt (min_le_right _ _))
    have h3 : (ψ x + ψ y).coeff (ψ x + ψ y).order = 0 := by
      rw [HahnSeries.coeff_add, h1, h2, add_zero]
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hψxy) h3
  rw [min_le_iff]
  rcases le_total (ψ x).order (ψ y).order with hle | hle
  · left; exact div_le_div_of_nonneg_right (by exact_mod_cast (min_eq_left hle ▸ hord)) hepos.le
  · right; exact div_le_div_of_nonneg_right (by exact_mod_cast (min_eq_right hle ▸ hord)) hepos.le

end CanonicalValuation

section ValuationSubringAndResidue

/-- The canonical valuation subring `O_M = {x ∈ M | x = 0 ∨ 0 ≤ laurentExtVal x}` of a finite
extension `M / LaurentSeries K` (coinciding with `integralClosure (PowerSeries K) M`). -/
noncomputable def laurentExtValSubring (K M : Type u) [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] :
    ValuationSubring M where
  carrier := { x : M | x = 0 ∨ 0 ≤ laurentExtVal (K := K) x }
  mul_mem' := by
    rintro a b (rfl | ha) hb
    · exact Or.inl (zero_mul b)
    · rcases hb with rfl | hb
      · exact Or.inl (mul_zero a)
      · by_cases ha0 : a = 0
        · exact Or.inl (by rw [ha0, zero_mul])
        · by_cases hb0 : b = 0
          · exact Or.inl (by rw [hb0, mul_zero])
          · right; rw [laurentExtVal_mul ha0 hb0]; linarith
  one_mem' := Or.inr (by simp)
  add_mem' := by
    rintro a b (rfl | ha) hb
    · simpa using hb
    · rcases hb with rfl | hb
      · simpa using Or.inr ha
      · by_cases hab : a + b = 0
        · exact Or.inl hab
        · by_cases ha0 : a = 0
          · rw [ha0, zero_add]; exact Or.inr hb
          · by_cases hb0 : b = 0
            · rw [hb0, add_zero]; exact Or.inr ha
            · right; exact le_trans (le_min ha hb) (min_laurentExtVal_le_add ha0 hb0 hab)
  zero_mem' := Or.inl rfl
  neg_mem' := by
    rintro a (rfl | ha)
    · exact Or.inl neg_zero
    · exact Or.inr (by rwa [laurentExtVal_neg])
  mem_or_inv_mem' := fun x ↦ by
    by_cases hx : x = 0
    · exact Or.inl (Or.inl hx)
    · rcases le_total 0 (laurentExtVal (K := K) x) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (by rw [laurentExtVal_inv]; linarith))

@[simp]
theorem mem_laurentExtValSubring_iff {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] (x : M) :
    x ∈ laurentExtValSubring K M ↔ x = 0 ∨ 0 ≤ laurentExtVal (K := K) x :=
  Iff.rfl

/-- `laurentExtValSubring K M` coincides with `integralClosure (PowerSeries K) M`. -/
theorem mem_laurentExtValSubring_iff_isIntegral {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [Algebra (PowerSeries K) M]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M]
    (x : M) :
    x ∈ laurentExtValSubring K M ↔ IsIntegral (PowerSeries K) x := by
  obtain ⟨e, he, u₀, ψ, hK, hX⟩ := exists_laurentSeries_embedding_of_finite (K := K) (M := M)
  have hψ := ringHom_eq_laurentSubst he u₀ ψ hK hX
  rw [mem_laurentExtValSubring_iff,
    isIntegral_powerSeries_iff_order_nonneg he u₀ ψ hψ
      (Algebra.IsIntegral.isIntegral x).isAlgebraic]
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or, laurentExtVal_eq_div_ramification he u₀ ψ hψ hx]
    have hepos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 0 < e)
    constructor
    · intro h; exact_mod_cast ((div_nonneg_iff.mp h).resolve_right (fun c ↦ not_lt.mpr c.2 hepos)).1
    · intro h; exact div_nonneg (by exact_mod_cast h) hepos.le

/-- Every `x ∈ laurentExtValSubring K M` has a unique residue `c : K` such that
`x - C c` has strictly positive valuation (or equals `0`). -/
theorem existsUnique_laurentExtResidue {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M]
    (x : laurentExtValSubring K M) :
    ∃! c : K, x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C c) = 0 ∨
      0 < laurentExtVal (K := K) (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C c)) := by
  obtain ⟨e, he, u₀, ψ, hK, hX⟩ := exists_laurentSeries_embedding_of_finite (K := K) (M := M)
  have hψ := ringHom_eq_laurentSubst he u₀ ψ hK hX
  have hepos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 0 < e)
  have hpos_self : x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C ((ψ x.1).coeff 0)) = 0 ∨
      0 < laurentExtVal (K := K)
        (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C ((ψ x.1).coeff 0))) := by
    by_cases h0 : x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C ((ψ x.1).coeff 0)) = 0
    · exact Or.inl h0
    right
    rw [laurentExtVal_eq_div_ramification he u₀ ψ hψ h0]
    refine div_pos ?_ hepos
    have hψ_sub : ψ (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C ((ψ x.1).coeff 0))) =
        ψ x.1 - HahnSeries.C ((ψ x.1).coeff 0) := by rw [map_sub, hK]
    rw [hψ_sub]
    have hne : ψ x.1 - HahnSeries.C ((ψ x.1).coeff 0) ≠ 0 := by
      rw [← hψ_sub]; exact fun hc ↦ h0 (ψ.injective (hc.trans (map_zero ψ).symm))
    have hnn : x.1 = 0 ∨ 0 ≤ (ψ x.1).order := by
      by_cases hx0 : x.1 = 0
      · exact Or.inl hx0
      · right; have hval := x.2.resolve_left hx0
        rw [laurentExtVal_eq_div_ramification he u₀ ψ hψ hx0] at hval
        exact_mod_cast ((div_nonneg_iff.mp hval).resolve_right (fun c ↦ not_lt.mpr c.2 hepos)).1
    suffices h1 : (1 : ℤ) ≤ (ψ x.1 - HahnSeries.C ((ψ x.1).coeff 0)).order by
      exact_mod_cast (by omega : (0 : ℤ) < (ψ x.1 - HahnSeries.C ((ψ x.1).coeff 0)).order)
    by_contra hlt; push Not at hlt
    refine (HahnSeries.coeff_order_eq_zero.not.mpr hne) ?_
    set t := (ψ x.1 - HahnSeries.C ((ψ x.1).coeff 0)).order
    rw [HahnSeries.coeff_sub]
    by_cases ht0 : t = 0
    · rw [ht0, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne ht0, sub_zero]
      rcases hnn with hx0 | hord
      · rw [hx0, map_zero, HahnSeries.coeff_zero]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) hord)
  refine ⟨(ψ x.1).coeff 0, hpos_self, fun c hc ↦ ?_⟩
  by_contra hne
  have hdiff_ne : algebraMap (LaurentSeries K) M (HahnSeries.C (c - (ψ x.1).coeff 0)) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun s : LaurentSeries K ↦ s.coeff 0)
      ((algebraMap (LaurentSeries K) M).injective (h0.trans (map_zero _).symm))
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h2
    exact hne (sub_eq_zero.mp h2)
  have hval0 : laurentExtVal (K := K)
      (algebraMap (LaurentSeries K) M (HahnSeries.C (c - (ψ x.1).coeff 0))) = 0 := by
    rw [laurentExtVal_algebraMap, HahnSeries.C_apply,
      HahnSeries.order_single (sub_ne_zero.mpr hne), Int.cast_zero]
  have hsplit : algebraMap (LaurentSeries K) M (HahnSeries.C (c - (ψ x.1).coeff 0)) =
      (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C ((ψ x.1).coeff 0))) -
        (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C c)) := by rw [map_sub, map_sub]; ring
  rw [hsplit] at hval0 hdiff_ne
  rcases hpos_self with h1 | h1 <;> rcases hc with h2 | h2
  · exact hdiff_ne (by rw [h1, h2, sub_zero])
  · rw [h1, zero_sub, laurentExtVal_neg] at hval0; linarith
  · rw [h2, sub_zero] at hval0; linarith
  · have ha : x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C ((ψ x.1).coeff 0)) ≠ 0 :=
      fun h0 ↦ lt_irrefl (0 : ℚ) (by rwa [h0, laurentExtVal_zero] at h1)
    have hb : -(x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C c)) ≠ 0 :=
      fun h0 ↦ lt_irrefl (0 : ℚ) (by rwa [neg_eq_zero.mp h0, laurentExtVal_zero] at h2)
    have hmin := min_laurentExtVal_le_add (K := K) ha hb (by rwa [← sub_eq_add_neg])
    rw [← sub_eq_add_neg, hval0, laurentExtVal_neg] at hmin
    exact not_lt.mpr hmin (lt_min h1 h2)

private theorem laurentExtVal_pos_add {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] {a b : M}
    (ha : a = 0 ∨ 0 < laurentExtVal (K := K) a) (hb : b = 0 ∨ 0 < laurentExtVal (K := K) b) :
    a + b = 0 ∨ 0 < laurentExtVal (K := K) (a + b) := by
  by_cases h0 : a + b = 0
  · exact Or.inl h0
  right
  rcases ha with rfl | hap <;> rcases hb with rfl | hbp
  · exact absurd (add_zero 0) h0
  · rwa [zero_add]
  · rwa [add_zero]
  · have ha0 : a ≠ 0 := fun h ↦ by rw [h, laurentExtVal_zero] at hap; exact lt_irrefl 0 hap
    have hb0 : b ≠ 0 := fun h ↦ by rw [h, laurentExtVal_zero] at hbp; exact lt_irrefl 0 hbp
    exact lt_of_lt_of_le (lt_min hap hbp) (min_laurentExtVal_le_add ha0 hb0 h0)

private theorem laurentExtVal_pos_mul {K M : Type u} [Field K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] {a b : M}
    (ha : a = 0 ∨ 0 < laurentExtVal (K := K) a) (hb : b = 0 ∨ 0 ≤ laurentExtVal (K := K) b) :
    a * b = 0 ∨ 0 < laurentExtVal (K := K) (a * b) := by
  rcases ha with rfl | hap
  · exact Or.inl (zero_mul b)
  · rcases hb with rfl | hbn
    · exact Or.inl (mul_zero a)
    · by_cases ha0 : a = 0
      · exact Or.inl (by rw [ha0, zero_mul])
      · by_cases hb0 : b = 0
        · exact Or.inl (by rw [hb0, mul_zero])
        · right; rw [laurentExtVal_mul ha0 hb0]; linarith

/-- The canonical `K`-valued residue homomorphism `laurentExtValSubring K M →+* K`. -/
noncomputable def laurentExtResidue (K M : Type u) [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] :
    laurentExtValSubring K M →+* K where
  toFun x := Classical.choose (existsUnique_laurentExtResidue (K := K) (M := M) x).exists
  map_zero' := (existsUnique_laurentExtResidue (K := K) (M := M) 0).unique
    (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) 0).exists)
    (Or.inl (by change (0 : M) - algebraMap (LaurentSeries K) M (HahnSeries.C 0) = 0; simp))
  map_one' := (existsUnique_laurentExtResidue (K := K) (M := M) 1).unique
    (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) 1).exists)
    (Or.inl (by change (1 : M) - algebraMap (LaurentSeries K) M (HahnSeries.C 1) = 0; simp))
  map_add' x y := by
    set cx := Classical.choose (existsUnique_laurentExtResidue (K := K) (M := M) x).exists
    set cy := Classical.choose (existsUnique_laurentExtResidue (K := K) (M := M) y).exists
    have hxy : (x + y).1 - algebraMap (LaurentSeries K) M (HahnSeries.C (cx + cy)) =
        (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C cx)) +
          (y.1 - algebraMap (LaurentSeries K) M (HahnSeries.C cy)) := by
      change x.1 + y.1 - _ = _; rw [map_add, map_add]; ring
    exact (existsUnique_laurentExtResidue (K := K) (M := M) (x + y)).unique
      (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) (x + y)).exists)
      (hxy ▸ laurentExtVal_pos_add
        (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) x).exists)
        (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) y).exists))
  map_mul' x y := by
    set cx := Classical.choose (existsUnique_laurentExtResidue (K := K) (M := M) x).exists
    set cy := Classical.choose (existsUnique_laurentExtResidue (K := K) (M := M) y).exists
    have hxy : (x * y).1 - algebraMap (LaurentSeries K) M (HahnSeries.C (cx * cy)) =
        (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C cx)) * y.1 +
          (y.1 - algebraMap (LaurentSeries K) M (HahnSeries.C cy)) *
            algebraMap (LaurentSeries K) M (HahnSeries.C cx) := by
      change x.1 * y.1 - _ = _; rw [map_mul, map_mul]; ring
    have hcx_mem : algebraMap (LaurentSeries K) M (HahnSeries.C cx) = 0 ∨
        0 ≤ laurentExtVal (K := K) (algebraMap (LaurentSeries K) M (HahnSeries.C cx)) := by
      by_cases h0 : cx = 0
      · exact Or.inl (by simp [h0])
      · right; rw [laurentExtVal_algebraMap, HahnSeries.C_apply, HahnSeries.order_single h0]; simp
    exact (existsUnique_laurentExtResidue (K := K) (M := M) (x * y)).unique
      (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) (x * y)).exists)
      (hxy ▸ laurentExtVal_pos_add
        (laurentExtVal_pos_mul
          (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) x).exists) y.2)
        (laurentExtVal_pos_mul
          (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) y).exists)
          hcx_mem))

/-- Kernel characterization for `laurentExtResidue`. -/
theorem laurentExtResidue_eq_zero_iff {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M]
    (x : laurentExtValSubring K M) :
    laurentExtResidue K M x = 0 ↔ x.1 = 0 ∨ 0 < laurentExtVal (K := K) x.1 := by
  constructor
  · intro h0
    have hspec := Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) x).exists
    change x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C (laurentExtResidue K M x)) = 0 ∨
        0 < laurentExtVal (K := K)
          (x.1 - algebraMap (LaurentSeries K) M (HahnSeries.C (laurentExtResidue K M x))) at hspec
    simpa [h0] using hspec
  · intro h
    exact (existsUnique_laurentExtResidue (K := K) (M := M) x).unique
      (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) x).exists)
      (by simpa using h)

/-- Every `PowerSeries K`-scalar lies in `laurentExtValSubring K M`. -/
theorem powerSeries_mem_laurentExtValSubring {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] (f : PowerSeries K) :
    algebraMap (LaurentSeries K) M (HahnSeries.ofPowerSeries ℤ K f) ∈
      laurentExtValSubring K M := by
  rw [mem_laurentExtValSubring_iff]
  by_cases hf0 : HahnSeries.ofPowerSeries ℤ K f = 0
  · exact Or.inl (by rw [hf0, map_zero])
  · right; rw [laurentExtVal_algebraMap]
    suffices hnn : 0 ≤ (HahnSeries.ofPowerSeries ℤ K f).order by exact_mod_cast hnn
    by_contra hneg; push Not at hneg
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hf0) (ofPowerSeries_coeff_of_neg f hneg)

/-- `laurentExtResidue` on a `PowerSeries K`-scalar extracts its constant coefficient. -/
@[simp]
theorem laurentExtResidue_powerSeries {K M : Type u} [Field K] [IsAlgClosed K] [Field M]
    [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M] (f : PowerSeries K) :
    laurentExtResidue K M
      ⟨algebraMap (LaurentSeries K) M (HahnSeries.ofPowerSeries ℤ K f),
        powerSeries_mem_laurentExtValSubring f⟩ = PowerSeries.constantCoeff f := by
  refine (existsUnique_laurentExtResidue (K := K) (M := M) _).unique
    (Classical.choose_spec (existsUnique_laurentExtResidue (K := K) (M := M) _).exists) ?_
  have hsub : algebraMap (LaurentSeries K) M (HahnSeries.ofPowerSeries ℤ K f) -
      algebraMap (LaurentSeries K) M (HahnSeries.C (PowerSeries.constantCoeff f)) =
      algebraMap (LaurentSeries K) M
        (HahnSeries.ofPowerSeries ℤ K (f - PowerSeries.C (PowerSeries.constantCoeff f))) := by
    rw [← HahnSeries.ofPowerSeries_C, ← map_sub, ← map_sub]
  change _ - _ = 0 ∨ 0 < laurentExtVal (K := K) (_ - _)
  rw [hsub]
  by_cases h0 : f - PowerSeries.C (PowerSeries.constantCoeff f) = 0
  · exact Or.inl (by rw [h0, map_zero, map_zero])
  · right; rw [laurentExtVal_algebraMap]
    suffices h1 : (1 : ℤ) ≤
        (HahnSeries.ofPowerSeries ℤ K (f - PowerSeries.C (PowerSeries.constantCoeff f))).order by
      exact_mod_cast (by omega : (0 : ℤ) < _)
    have hne :
        HahnSeries.ofPowerSeries ℤ K (f - PowerSeries.C (PowerSeries.constantCoeff f)) ≠ 0 :=
      fun hc ↦ h0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (hc.trans (map_zero _).symm))
    by_contra hlt; push Not at hlt
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr hne
    set t := (HahnSeries.ofPowerSeries ℤ K (f - PowerSeries.C (PowerSeries.constantCoeff f))).order
    by_cases ht0 : t = 0
    · rw [ht0] at hc
      change (HahnSeries.ofPowerSeries ℤ K _).coeff ((0 : ℕ) : ℤ) ≠ 0 at hc
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
        map_sub, PowerSeries.constantCoeff_C, sub_self] at hc; exact hc rfl
    · exact hc (ofPowerSeries_coeff_of_neg _ (by omega))

end ValuationSubringAndResidue

section PlaceSpecialization

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra (LaurentSeries K) F]

/-- The residue of `f ∈ Q.integers` in `Q.ResidueField`. -/
noncomputable def placeResidue (Q : Place (LaurentSeries K) F) {f : F} (hf : f ∈ Q.integers) :
    Q.ResidueField :=
  IsLocalRing.residue Q.integers ⟨f, hf⟩

/-- The composite specialization valuation subring `V_Q ⊆ F` of a place `Q` of a function field
`F / LaurentSeries K`: functions regular at `Q` whose residue lies in `O_{K_Q}`. -/
noncomputable def placeSpecSubring (hF : IsFunctionField (LaurentSeries K) F)
    (Q : Place (LaurentSeries K) F) : ValuationSubring F :=
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField hF
  { carrier := { f : F | ∃ hf : f ∈ Q.integers,
      placeResidue Q hf ∈ laurentExtValSubring K Q.ResidueField }
    mul_mem' := by
      rintro a b ⟨ha, haO⟩ ⟨hb, hbO⟩
      refine ⟨mul_mem ha hb, ?_⟩
      change IsLocalRing.residue Q.integers (⟨a, ha⟩ * ⟨b, hb⟩) ∈ _
      rw [map_mul]; exact mul_mem haO hbO
    one_mem' := ⟨one_mem _, by
      change IsLocalRing.residue Q.integers 1 ∈ _; rw [map_one]; exact one_mem _⟩
    add_mem' := by
      rintro a b ⟨ha, haO⟩ ⟨hb, hbO⟩
      refine ⟨add_mem ha hb, ?_⟩
      change IsLocalRing.residue Q.integers (⟨a, ha⟩ + ⟨b, hb⟩) ∈ _
      rw [map_add]; exact add_mem haO hbO
    zero_mem' := ⟨zero_mem _, by
      change IsLocalRing.residue Q.integers 0 ∈ _; rw [map_zero]; exact zero_mem _⟩
    neg_mem' := by
      rintro a ⟨ha, haO⟩
      refine ⟨neg_mem ha, ?_⟩
      change IsLocalRing.residue Q.integers (-⟨a, ha⟩) ∈ _
      rw [map_neg]; exact neg_mem haO
    mem_or_inv_mem' := fun f ↦ by
      by_cases hf : f ∈ Q.integers
      · by_cases hres0 : placeResidue Q hf = 0
        · exact Or.inl ⟨hf, hres0 ▸ zero_mem _⟩
        · have hf_unit : IsUnit (⟨f, hf⟩ : Q.integers) := by
            by_contra hnu
            exact hres0 ((IsLocalRing.residue_eq_zero_iff _).mpr
              ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
          have hfinv : f⁻¹ ∈ Q.integers := by
            obtain ⟨u, hu⟩ := hf_unit
            have hinv_eq : (u⁻¹ : Q.integersˣ).1.1 = f⁻¹ := by
              have h1 := congrArg (fun z : Q.integers ↦ z.1) (Units.mul_inv u)
              change u.1.1 * (u⁻¹ : Q.integersˣ).1.1 = 1 at h1
              rw [hu] at h1
              exact (inv_eq_of_mul_eq_one_right h1).symm
            exact hinv_eq ▸ (u⁻¹ : Q.integersˣ).1.2
          have hres_inv : placeResidue Q hfinv = (placeResidue Q hf)⁻¹ := by
            symm; refine inv_eq_of_mul_eq_one_right ?_
            have hf0 : f ≠ 0 := fun h0 ↦ hres0 (by
              have : (⟨f, hf⟩ : Q.integers) = 0 := Subtype.ext h0
              simp [placeResidue, this])
            change IsLocalRing.residue Q.integers ⟨f, hf⟩ *
              IsLocalRing.residue Q.integers ⟨f⁻¹, hfinv⟩ = 1
            rw [← map_mul, show (⟨f, hf⟩ : Q.integers) * ⟨f⁻¹, hfinv⟩ = 1 from
              Subtype.ext (mul_inv_cancel₀ hf0), map_one]
          rcases (laurentExtValSubring K Q.ResidueField).mem_or_inv_mem (placeResidue Q hf) with
              h1 | h2
          · exact Or.inl ⟨hf, h1⟩
          · exact Or.inr ⟨hfinv, hres_inv ▸ h2⟩
      · have hfinv : f⁻¹ ∈ Q.integers := (Q.integers.mem_or_inv_mem f).resolve_left hf
        have hres0 : placeResidue Q hfinv = 0 := by
          rw [placeResidue, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
          rintro ⟨u, hu'⟩
          have hf0 : f ≠ 0 := fun h0 ↦ hf (h0 ▸ zero_mem _)
          have hfeq : (u⁻¹ : Q.integersˣ).1.1 = f := by
            have h1 := congrArg (fun z : Q.integers ↦ z.1) (Units.mul_inv u)
            change u.1.1 * (u⁻¹ : Q.integersˣ).1.1 = 1 at h1
            rw [hu'] at h1
            have h2 := congrArg (fun z : F ↦ f * z) h1
            simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul] at h2; exact h2
          exact hf (hfeq ▸ (u⁻¹ : Q.integersˣ).1.2)
        exact Or.inr ⟨hfinv, hres0 ▸ zero_mem _⟩ }

@[simp]
theorem mem_placeSpecSubring_iff (hF : IsFunctionField (LaurentSeries K) F)
    (Q : Place (LaurentSeries K) F) (f : F) :
    f ∈ placeSpecSubring hF Q ↔
      ∃ hf : f ∈ Q.integers,
        have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
          Q.finiteDimensional_residueField hF
        placeResidue Q hf ∈ laurentExtValSubring K Q.ResidueField :=
  Iff.rfl

/-- The canonical `K`-valued specialization residue homomorphism `placeSpecSubring hF Q →+* K`. -/
noncomputable def placeSpecRes (hF : IsFunctionField (LaurentSeries K) F)
    (Q : Place (LaurentSeries K) F) : placeSpecSubring hF Q →+* K :=
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField hF
  { toFun := fun f ↦ laurentExtResidue K Q.ResidueField ⟨placeResidue Q f.2.1, f.2.2⟩
    map_one' := by
      have h1 : (⟨placeResidue Q (one_mem _), (placeSpecSubring hF Q).one_mem.2⟩ :
          laurentExtValSubring K Q.ResidueField) = 1 :=
        Subtype.ext (by change IsLocalRing.residue Q.integers 1 = 1; exact map_one _)
      exact (congrArg (laurentExtResidue K Q.ResidueField) h1).trans (map_one _)
    map_zero' := by
      have h0 : (⟨placeResidue Q (zero_mem _), (placeSpecSubring hF Q).zero_mem.2⟩ :
          laurentExtValSubring K Q.ResidueField) = 0 :=
        Subtype.ext (by change IsLocalRing.residue Q.integers 0 = 0; exact map_zero _)
      exact (congrArg (laurentExtResidue K Q.ResidueField) h0).trans (map_zero _)
    map_add' := fun a b ↦ by
      have hadd : (⟨placeResidue Q (a + b).2.1, (a + b).2.2⟩ :
          laurentExtValSubring K Q.ResidueField) =
          ⟨placeResidue Q a.2.1, a.2.2⟩ + ⟨placeResidue Q b.2.1, b.2.2⟩ :=
        Subtype.ext (by
          change IsLocalRing.residue Q.integers (⟨a.1, a.2.1⟩ + ⟨b.1, b.2.1⟩) = _; exact map_add ..)
      exact (congrArg (laurentExtResidue K Q.ResidueField) hadd).trans (map_add ..)
    map_mul' := fun a b ↦ by
      have hmul : (⟨placeResidue Q (a * b).2.1, (a * b).2.2⟩ :
          laurentExtValSubring K Q.ResidueField) =
          ⟨placeResidue Q a.2.1, a.2.2⟩ * ⟨placeResidue Q b.2.1, b.2.2⟩ :=
        Subtype.ext (by
          change IsLocalRing.residue Q.integers (⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩) = _; exact map_mul ..)
      exact (congrArg (laurentExtResidue K Q.ResidueField) hmul).trans (map_mul ..) }

/-- Every `PowerSeries K`-scalar lies in `placeSpecSubring hF Q`. -/
theorem algebraMap_powerSeries_mem_placeSpecSubring (hF : IsFunctionField (LaurentSeries K) F)
    (Q : Place (LaurentSeries K) F) (p : PowerSeries K) :
    algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p) ∈ placeSpecSubring hF Q := by
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField hF
  exact ⟨Q.algebraMap_mem_integers _, powerSeries_mem_laurentExtValSubring p⟩

/-- `placeSpecRes` on a `PowerSeries K`-scalar equals its constant coefficient. -/
@[simp]
theorem placeSpecRes_powerSeries (hF : IsFunctionField (LaurentSeries K) F)
    (Q : Place (LaurentSeries K) F) (p : PowerSeries K) :
    placeSpecRes hF Q ⟨algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p),
      algebraMap_powerSeries_mem_placeSpecSubring hF Q p⟩ = PowerSeries.constantCoeff p := by
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField hF
  exact laurentExtResidue_powerSeries (K := K) (M := Q.ResidueField) p

/-- If `f ∈ placeSpecSubring hF Q` has nonzero `placeSpecRes`, then `Q.ord f = 0`. -/
theorem place_ord_eq_zero_of_placeSpecRes_ne_zero (hF : IsFunctionField (LaurentSeries K) F)
    (Q : Place (LaurentSeries K) F) {f : placeSpecSubring hF Q}
    (hne : placeSpecRes hF Q f ≠ 0) : Q.ord f.1 = 0 := by
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField hF
  have hres_ne : placeResidue Q f.2.1 ≠ 0 := by
    intro h0; apply hne
    have hsub : (⟨placeResidue Q f.2.1, f.2.2⟩ : laurentExtValSubring K Q.ResidueField) = 0 :=
      Subtype.ext h0
    change laurentExtResidue K Q.ResidueField _ = 0; rw [hsub, map_zero]
  have hf_unit : IsUnit (⟨f.1, f.2.1⟩ : Q.integers) := by
    by_contra hnu
    exact hres_ne ((IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  have hf0 : f.1 ≠ 0 := fun h0 ↦ hres_ne (by
    have : (⟨f.1, f.2.1⟩ : Q.integers) = 0 := Subtype.ext h0; simp [placeResidue, this])
  exact (Q.isUnit_iff_ord_eq_zero hf0).mp hf_unit

end PlaceSpecialization

end AlgebraicGeometry
