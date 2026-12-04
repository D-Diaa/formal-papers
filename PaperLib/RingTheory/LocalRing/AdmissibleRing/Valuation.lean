module

public import PaperLib.RingTheory.LocalRing.AdmissibleRing.Basic

import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Localization.ChineseRemainder

/-!
# Branch Valuations, Simultaneous Approximation, and Residue Extraction

For an admissible one-dimensional local ring `R` (`IsLocalRing.IsAdmissibleRing`), this module
constructs the localization homomorphisms `IsLocalRing.branchFracMap` into the fraction fields of
the branch DVRs, the extended valuation `IsLocalRing.extendedVal : FractionRing R → BranchIndex R
→ WithTop ℤ`, the regular value map `IsLocalRing.val`, the unit value map `IsLocalRing.valOfUnit`,
the normalization characterization `IsLocalRing.mem_integralClosure_iff_nonneg_extendedVal`,
simultaneous approximation `IsLocalRing.exists_unit_with_val`, branch residue cancellation
`IsLocalRing.exists_residue_eq_of_extendedVal_eq`, and the graded filtration residue map
`IsLocalRing.branchGradedResidue`.

## Main declarations

- `IsLocalRing.branchFracMap`, `IsLocalRing.branchFracMap_algebraMap`,
  `IsLocalRing.branchFracMap_integralClosure`,
  `IsLocalRing.eq_zero_iff_forall_branchFracMap_eq_zero`,
  `IsLocalRing.mem_nonZeroDivisors_iff_forall_branchFracMap_ne_zero`.
- `IsLocalRing.extendedVal`, `IsLocalRing.extendedVal_zero`, `IsLocalRing.extendedVal_one`,
  `IsLocalRing.extendedVal_mul`, `IsLocalRing.extendedVal_neg`, `IsLocalRing.extendedVal_pow`,
  `IsLocalRing.min_le_extendedVal_add`, `IsLocalRing.extendedVal_add_eq_min_of_ne`,
  `IsLocalRing.extendedVal_eq_top_iff`,
  `IsLocalRing.mem_nonZeroDivisors_iff_forall_extendedVal_ne_top`,
  `IsLocalRing.extendedVal_integralClosure_eq_addVal`.
- `IsLocalRing.val`, `IsLocalRing.extendedVal_eq_coe_val`, `IsLocalRing.val_one`,
  `IsLocalRing.val_mul`, `IsLocalRing.val_pow`, `IsLocalRing.valOfUnit`,
  `IsLocalRing.valOfUnit_def`, `IsLocalRing.extendedVal_unit`, `IsLocalRing.valOfUnit_one`,
  `IsLocalRing.valOfUnit_mul`, `IsLocalRing.valOfUnit_inv`, `IsLocalRing.valOfUnit_zpow`.
- `IsLocalRing.mem_integralClosure_iff_nonneg_extendedVal`,
  `IsLocalRing.isUnit_integralClosure_iff_valOfUnit_eq_zero`,
  `IsLocalRing.exists_unit_with_val`, `IsLocalRing.exists_residue_eq_of_extendedVal_eq`,
  `IsLocalRing.branchUniformizer`, `IsLocalRing.irreducible_branchUniformizer`,
  `IsLocalRing.branchFiltrationSubmodule`, `IsLocalRing.mem_branchFiltrationSubmodule_iff`,
  `IsLocalRing.branchGradedResidue`, `IsLocalRing.branchGradedResidue_eq_zero_iff`.
-/

public section

open scoped nonZeroDivisors

namespace IsLocalRing

section DVRValuationHelpers

variable (V : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

private noncomputable def dvrExtVal (z : FractionRing V) : WithTop ℤ := by
  classical
  exact if z = 0 then ⊤
    else
      let h := IsFractionRing.div_surjective (A := V) z
      let a := h.choose
      let b := h.choose_spec.choose
      (((IsDiscreteValuationRing.addVal V a).toNat : ℤ) -
        ((IsDiscreteValuationRing.addVal V b).toNat : ℤ) : ℤ)

private lemma dvrExtVal_zero : dvrExtVal V 0 = ⊤ := by
  classical
  simp [dvrExtVal]

variable {V}

private lemma dvrExtVal_eq_sub {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    dvrExtVal V (algebraMap V (FractionRing V) a / algebraMap V (FractionRing V) b) =
      (((IsDiscreteValuationRing.addVal V a).toNat : ℤ) -
        ((IsDiscreteValuationRing.addVal V b).toNat : ℤ) : ℤ) := by
  classical
  have haK : algebraMap V (FractionRing V) a ≠ 0 :=
    mt (fun h ↦ IsFractionRing.injective V (FractionRing V) (h.trans (map_zero _).symm)) ha
  have hbK : algebraMap V (FractionRing V) b ≠ 0 :=
    mt (fun h ↦ IsFractionRing.injective V (FractionRing V) (h.trans (map_zero _).symm)) hb
  have hz : algebraMap V (FractionRing V) a / algebraMap V (FractionRing V) b ≠ 0 :=
    div_ne_zero haK hbK
  simp only [dvrExtVal, hz, ↓reduceIte]
  set h := IsFractionRing.div_surjective (A := V)
    (algebraMap V (FractionRing V) a / algebraMap V (FractionRing V) b)
  set a' := h.choose; set b' := h.choose_spec.choose
  have hb'0 : b' ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b', h.choose_spec.choose_spec.1⟩
  have hdiv : algebraMap V (FractionRing V) a' / algebraMap V (FractionRing V) b' =
      algebraMap V (FractionRing V) a / algebraMap V (FractionRing V) b :=
    h.choose_spec.choose_spec.2
  have ha'0 : a' ≠ 0 := fun h0 ↦ hz <| by rw [← hdiv, h0, map_zero, zero_div]
  have hb'K : algebraMap V (FractionRing V) b' ≠ 0 :=
    mt (fun h ↦ IsFractionRing.injective V (FractionRing V) (h.trans (map_zero _).symm)) hb'0
  have hcross : a' * b = a * b' := IsFractionRing.injective V (FractionRing V) <| by
    rw [map_mul, map_mul]; exact (div_eq_div_iff hb'K hbK).mp hdiv
  have hval := congrArg (IsDiscreteValuationRing.addVal V) hcross
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul] at hval
  obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha)
  obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hb)
  obtain ⟨na', hna'⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha'0)
  obtain ⟨nb', hnb'⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hb'0)
  rw [← hna, ← hnb, ← hna', ← hnb'] at hval ⊢
  have hnat : na' + nb = na + nb' := by exact_mod_cast hval
  simp only [ENat.toNat_natCast]; exact congrArg WithTop.some (by omega)

private lemma dvrExtVal_algebraMap (v : V) :
    dvrExtVal V (algebraMap V (FractionRing V) v) =
      (IsDiscreteValuationRing.addVal V v).map (Nat.cast : ℕ → ℤ) := by
  by_cases hv : v = 0; · subst hv; simp [dvrExtVal_zero]
  rw [show algebraMap V (FractionRing V) v =
      algebraMap V (FractionRing V) v / algebraMap V (FractionRing V) 1 by simp,
    dvrExtVal_eq_sub hv one_ne_zero, IsDiscreteValuationRing.addVal_one]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hv)
  rw [← hn]; simp

private lemma dvrExtVal_eq_top_iff {z : FractionRing V} : dvrExtVal V z = ⊤ ↔ z = 0 := by
  classical
  by_cases hz : z = 0 <;> simp [dvrExtVal, hz]

private lemma dvrExtVal_mul (x y : FractionRing V) :
    dvrExtVal V (x * y) = dvrExtVal V x + dvrExtVal V y := by
  by_cases hx : x = 0; · subst hx; simp [dvrExtVal_zero]
  by_cases hy : y = 0; · subst hy; simp [dvrExtVal_zero]
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := V) x
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := V) y
  have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b₁, hb₁⟩
  have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b₂, hb₂⟩
  have ha₁0 : a₁ ≠ 0 := fun h ↦ hx (by simp [h])
  have ha₂0 : a₂ ≠ 0 := fun h ↦ hy (by simp [h])
  rw [show algebraMap V (FractionRing V) a₁ / algebraMap V (FractionRing V) b₁ *
        (algebraMap V (FractionRing V) a₂ / algebraMap V (FractionRing V) b₂) =
        algebraMap V (FractionRing V) (a₁ * a₂) / algebraMap V (FractionRing V) (b₁ * b₂) by
      rw [map_mul, map_mul, div_mul_div_comm],
    dvrExtVal_eq_sub (mul_ne_zero ha₁0 ha₂0) (mul_ne_zero hb₁0 hb₂0),
    dvrExtVal_eq_sub ha₁0 hb₁0, dvrExtVal_eq_sub ha₂0 hb₂0,
    IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul]
  obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha₁0)
  obtain ⟨m₁, hm₁⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hb₁0)
  obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha₂0)
  obtain ⟨m₂, hm₂⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hb₂0)
  rw [← hn₁, ← hm₁, ← hn₂, ← hm₂, ← WithTop.coe_add]
  refine congrArg WithTop.some ?_
  rw [← Nat.cast_add, ← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast,
    ENat.toNat_natCast, ENat.toNat_natCast, ENat.toNat_natCast, ENat.toNat_natCast]; omega

private lemma dvrExtVal_neg (x : FractionRing V) : dvrExtVal V (-x) = dvrExtVal V x := by
  have h1 : dvrExtVal V (-1 : FractionRing V) = 0 := by
    rw [show (-1 : FractionRing V) = algebraMap V (FractionRing V) (-1) by simp,
      dvrExtVal_algebraMap, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr isUnit_one.neg]; rfl
  rw [← neg_one_mul, dvrExtVal_mul, h1, zero_add]

private lemma min_le_dvrExtVal_add (x y : FractionRing V) :
    min (dvrExtVal V x) (dvrExtVal V y) ≤ dvrExtVal V (x + y) := by
  by_cases hx : x = 0; · subst hx; simp [dvrExtVal_zero]
  by_cases hy : y = 0; · subst hy; simp [dvrExtVal_zero]
  by_cases hxy : x + y = 0; · rw [hxy, dvrExtVal_zero]; exact le_top
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := V) x
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := V) y
  have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b₁, hb₁⟩
  have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b₂, hb₂⟩
  have ha₁0 : a₁ ≠ 0 := fun h ↦ hx (by simp [h])
  have ha₂0 : a₂ ≠ 0 := fun h ↦ hy (by simp [h])
  have hb₁K : algebraMap V (FractionRing V) b₁ ≠ 0 :=
    mt (fun h ↦ IsFractionRing.injective V (FractionRing V) (h.trans (map_zero _).symm)) hb₁0
  have hb₂K : algebraMap V (FractionRing V) b₂ ≠ 0 :=
    mt (fun h ↦ IsFractionRing.injective V (FractionRing V) (h.trans (map_zero _).symm)) hb₂0
  have hadd : algebraMap V (FractionRing V) a₁ / algebraMap V (FractionRing V) b₁ +
      algebraMap V (FractionRing V) a₂ / algebraMap V (FractionRing V) b₂ =
      algebraMap V (FractionRing V) (a₁ * b₂ + a₂ * b₁) /
        algebraMap V (FractionRing V) (b₁ * b₂) := by
    rw [div_add_div _ _ hb₁K hb₂K, map_add, map_mul, map_mul,
      map_mul, mul_comm (algebraMap V (FractionRing V) b₁)]
  have hnum0 : a₁ * b₂ + a₂ * b₁ ≠ 0 := fun h ↦ hxy (by rw [hadd, h, map_zero, zero_div])
  rw [hadd, dvrExtVal_eq_sub hnum0 (mul_ne_zero hb₁0 hb₂0),
    dvrExtVal_eq_sub ha₁0 hb₁0, dvrExtVal_eq_sub ha₂0 hb₂0]
  have hmin := IsDiscreteValuationRing.addVal_add (R := V) (a := a₁ * b₂) (b := a₂ * b₁)
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul] at hmin
  obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha₁0)
  obtain ⟨m₁, hm₁⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hb₁0)
  obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha₂0)
  obtain ⟨m₂, hm₂⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hb₂0)
  obtain ⟨ns, hns⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hnum0)
  rw [← hn₁, ← hm₁, ← hn₂, ← hm₂, ← hns] at hmin
  rw [← hn₁, ← hm₁, ← hn₂, ← hm₂, ← hns, IsDiscreteValuationRing.addVal_mul, ← hm₁, ← hm₂]
  have hmin_nat : min (n₁ + m₂) (n₂ + m₁) ≤ ns := by
    rcases le_total (n₁ + m₂) (n₂ + m₁) with hle | hle
    · have hle' : (n₁ : ℕ∞) + (m₂ : ℕ∞) ≤ (n₂ : ℕ∞) + (m₁ : ℕ∞) := by exact_mod_cast hle
      rw [min_eq_left hle]; rw [min_eq_left hle', ← Nat.cast_add, Nat.cast_le] at hmin; exact hmin
    · have hle' : (n₂ : ℕ∞) + (m₁ : ℕ∞) ≤ (n₁ : ℕ∞) + (m₂ : ℕ∞) := by exact_mod_cast hle
      rw [min_eq_right hle]; rw [min_eq_right hle', ← Nat.cast_add, Nat.cast_le] at hmin; exact hmin
  rw [← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast, ENat.toNat_natCast,
    ENat.toNat_natCast, ENat.toNat_natCast, ENat.toNat_natCast, ← WithTop.coe_min,
    WithTop.coe_le_coe]; omega

private lemma nonneg_dvrExtVal_iff_mem_range {z : FractionRing V} :
    (0 : WithTop ℤ) ≤ dvrExtVal V z ↔ z ∈ Set.range (algebraMap V (FractionRing V)) := by
  by_cases hz : z = 0; · subst hz; simp [dvrExtVal_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) z
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b, hb⟩
  have ha0 : a ≠ 0 := fun h ↦ hz (by simp [h])
  have hbK : algebraMap V (FractionRing V) b ≠ 0 :=
    mt (fun h ↦ IsFractionRing.injective V (FractionRing V) (h.trans (map_zero _).symm)) hb0
  rw [dvrExtVal_eq_sub ha0 hb0]
  obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha0)
  obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp
    (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hb0)
  have hle_iff : (0 : WithTop ℤ) ≤ (((IsDiscreteValuationRing.addVal V a).toNat : ℤ) -
      ((IsDiscreteValuationRing.addVal V b).toNat : ℤ) : ℤ) ↔ b ∣ a := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, ← hna, ← hnb,
      ENat.toNat_natCast, ENat.toNat_natCast,
      show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe, Nat.cast_le]
    omega
  rw [hle_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, map_mul, mul_div_cancel_left₀ _ hbK]⟩, fun ⟨c, hc⟩ ↦
    ⟨c, IsFractionRing.injective V (FractionRing V) ?_⟩⟩
  rw [map_mul, mul_comm, eq_comm]; exact (eq_div_iff hbK).mp hc

private lemma dvrExtVal_irreducible_zpow {ϖ : V} (hϖ : Irreducible ϖ) (k : ℤ) :
    dvrExtVal V ((algebraMap V (FractionRing V) ϖ) ^ k) = (k : WithTop ℤ) := by
  have h1 : dvrExtVal V (algebraMap V (FractionRing V) ϖ) = ((1 : ℤ) : WithTop ℤ) := by
    rw [dvrExtVal_algebraMap, IsDiscreteValuationRing.addVal_uniformizer hϖ]; rfl
  have hne : algebraMap V (FractionRing V) ϖ ≠ 0 :=
    mt (fun h ↦ IsFractionRing.injective V (FractionRing V) (h.trans (map_zero _).symm)) hϖ.ne_zero
  have hinv : dvrExtVal V ((algebraMap V (FractionRing V) ϖ)⁻¹) = ((-1 : ℤ) : WithTop ℤ) := by
    have hm := dvrExtVal_mul (algebraMap V (FractionRing V) ϖ)
      ((algebraMap V (FractionRing V) ϖ)⁻¹)
    rw [mul_inv_cancel₀ hne, ← map_one (algebraMap V (FractionRing V)),
      dvrExtVal_algebraMap, IsDiscreteValuationRing.addVal_one, h1] at hm
    cases hv : dvrExtVal V ((algebraMap V (FractionRing V) ϖ)⁻¹) with
    | top => rw [hv] at hm; simp at hm
    | coe c =>
      rw [hv, ← WithTop.coe_add] at hm
      have : (1 : ℤ) + c = 0 := WithTop.coe_injective (by simpa using hm.symm)
      exact congrArg WithTop.some (by omega)
  induction k with
  | zero =>
    rw [zpow_zero, ← map_one (algebraMap V (FractionRing V)),
      dvrExtVal_algebraMap, IsDiscreteValuationRing.addVal_one]; rfl
  | succ m ih => rw [zpow_add_one₀ hne, dvrExtVal_mul, ih, h1, ← WithTop.coe_add]
  | pred m ih =>
    rw [zpow_sub_one₀ hne, dvrExtVal_mul, ih, hinv, ← WithTop.coe_add]
    exact congrArg WithTop.some (by ring)

private lemma dvrScaledResidueLift_mem_range {ϖ : V} (hϖ : Irreducible ϖ) (n : ℤ)
    (z : FractionRing V) (hz : (n : WithTop ℤ) ≤ dvrExtVal V z) :
    z * (algebraMap V (FractionRing V) ϖ) ^ (-n) ∈
      Set.range (algebraMap V (FractionRing V)) := by
  rw [← nonneg_dvrExtVal_iff_mem_range, dvrExtVal_mul, dvrExtVal_irreducible_zpow hϖ]
  cases h : dvrExtVal V z with
  | top => simp
  | coe k =>
    rw [h] at hz; have hk : n ≤ k := WithTop.coe_le_coe.mp hz
    change ((0 : ℤ) : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ) + ((-n : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega

private noncomputable def dvrScaledResidueLift {ϖ : V} (hϖ : Irreducible ϖ) (n : ℤ)
    (z : FractionRing V) (hz : (n : WithTop ℤ) ≤ dvrExtVal V z) : V :=
  (dvrScaledResidueLift_mem_range hϖ n z hz).choose

private lemma dvrScaledResidueLift_spec {ϖ : V} (hϖ : Irreducible ϖ) (n : ℤ)
    (z : FractionRing V) (hz : (n : WithTop ℤ) ≤ dvrExtVal V z) :
    algebraMap V (FractionRing V) (dvrScaledResidueLift hϖ n z hz) =
      z * (algebraMap V (FractionRing V) ϖ) ^ (-n) :=
  (dvrScaledResidueLift_mem_range hϖ n z hz).choose_spec

private lemma dvrScaledResidueLift_add {ϖ : V} (hϖ : Irreducible ϖ) (n : ℤ)
    (z₁ z₂ : FractionRing V) (hz₁ : (n : WithTop ℤ) ≤ dvrExtVal V z₁)
    (hz₂ : (n : WithTop ℤ) ≤ dvrExtVal V z₂) :
    dvrScaledResidueLift hϖ n (z₁ + z₂)
        ((le_min hz₁ hz₂).trans (min_le_dvrExtVal_add z₁ z₂)) =
      dvrScaledResidueLift hϖ n z₁ hz₁ + dvrScaledResidueLift hϖ n z₂ hz₂ :=
  IsFractionRing.injective V (FractionRing V) <| by
    rw [map_add, dvrScaledResidueLift_spec, dvrScaledResidueLift_spec,
      dvrScaledResidueLift_spec, add_mul]

private lemma dvrScaledResidueLift_mul {ϖ : V} (hϖ : Irreducible ϖ) (n : ℤ) (a : V)
    (z : FractionRing V) (hz : (n : WithTop ℤ) ≤ dvrExtVal V z)
    (haz : (n : WithTop ℤ) ≤ dvrExtVal V (algebraMap V (FractionRing V) a * z)) :
    dvrScaledResidueLift hϖ n (algebraMap V (FractionRing V) a * z) haz =
      a * dvrScaledResidueLift hϖ n z hz :=
  IsFractionRing.injective V (FractionRing V) <| by
    rw [map_mul, dvrScaledResidueLift_spec, dvrScaledResidueLift_spec, mul_assoc]

private lemma residue_dvrScaledResidueLift_eq_zero_iff {ϖ : V} (hϖ : Irreducible ϖ) (n : ℤ)
    (z : FractionRing V) (hz : (n : WithTop ℤ) ≤ dvrExtVal V z) :
    residue V (dvrScaledResidueLift hϖ n z hz) = 0 ↔
      ((n + 1 : ℤ) : WithTop ℤ) ≤ dvrExtVal V z := by
  set v := dvrScaledResidueLift hϖ n z hz
  have hv_eq : algebraMap V (FractionRing V) v =
      z * (algebraMap V (FractionRing V) ϖ) ^ (-n) := dvrScaledResidueLift_spec hϖ n z hz
  rw [residue_eq_zero_iff, show v ∈ maximalIdeal V ↔ (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal V v
    from by simpa only [pow_one, Nat.cast_one] using
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal (S := V) (n := 1) (x := v)]
  have hval_v : (IsDiscreteValuationRing.addVal V v).map (Nat.cast : ℕ → ℤ) =
      dvrExtVal V z + ((-n : ℤ) : WithTop ℤ) := by
    rw [← dvrExtVal_algebraMap, hv_eq, dvrExtVal_mul, dvrExtVal_irreducible_zpow hϖ]
  cases h : dvrExtVal V z with
  | top =>
    rw [h, WithTop.top_add] at hval_v
    have hv0 : IsDiscreteValuationRing.addVal V v = ⊤ := by
      cases hv' : IsDiscreteValuationRing.addVal V v with
      | top => rfl
      | coe m => rw [hv'] at hval_v; exact absurd hval_v WithTop.coe_ne_top
    simp [hv0]
  | coe k =>
    rw [h, ← WithTop.coe_add] at hval_v
    cases hv' : IsDiscreteValuationRing.addVal V v with
    | top =>
      rw [hv'] at hval_v
      exact absurd hval_v.symm WithTop.coe_ne_top
    | coe m =>
      rw [hv'] at hval_v
      have hm : (m : ℤ) = k + -n := WithTop.coe_injective (by simpa using hval_v)
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_le, WithTop.coe_le_coe]
      omega

end DVRValuationHelpers

section BranchValuation

/-- Any unit of a commutative ring belongs to its submonoid of non-zero-divisors. -/
theorem unit_mem_nonZeroDivisors {A : Type*} [CommRing A] (u : Aˣ) : (u : A) ∈ A⁰ :=
  mem_nonZeroDivisors_iff_right.mpr fun _ h ↦ u.isUnit.mul_left_eq_zero.mp h

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R]

private lemma branchFracMap_isUnit_algebraMap (i : BranchIndex R) (s : R⁰) :
    IsUnit (algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))
      (algebraMap R (BranchDVR R i) s.1)) := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have hsV : algebraMap R V s.1 ≠ 0 := by
    intro h0
    rw [IsScalarTower.algebraMap_apply R ↥(integralClosure R (FractionRing R)) V] at h0
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff i.asIdeal.primeCompl V _).mp h0
    have htQ : t.1.1 * algebraMap R (FractionRing R) s.1 = 0 := by
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_zero] using
        congrArg Subtype.val ht
    have ht0 : t.1 = 0 := Subtype.ext <|
      (IsLocalization.map_units (FractionRing R) s).mul_left_eq_zero.mp htQ
    exact t.2 (ht0 ▸ i.asIdeal.zero_mem)
  exact IsLocalization.map_units (FractionRing V)
    ⟨algebraMap R V s.1, mem_nonZeroDivisors_of_ne_zero hsV⟩

/-- The canonical ring homomorphism `FractionRing R →+* FractionRing (BranchDVR R i)` localizing
the total ring of fractions at branch `i`. -/
noncomputable def branchFracMap (i : BranchIndex R) :
    FractionRing R →+* FractionRing (BranchDVR R i) :=
  IsLocalization.lift (M := R⁰)
    (g := (algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))).comp
      (algebraMap R (BranchDVR R i)))
    (branchFracMap_isUnit_algebraMap R i)

/-- Action of `branchFracMap R i` on `algebraMap R (FractionRing R) r`. -/
@[simp, grind =]
theorem branchFracMap_algebraMap (i : BranchIndex R) (r : R) :
    branchFracMap R i (algebraMap R (FractionRing R) r) =
      algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))
        (algebraMap R (BranchDVR R i) r) :=
  IsLocalization.lift_eq (branchFracMap_isUnit_algebraMap R i) r

/-- Action of `branchFracMap R i` on an element of the normalization
`integralClosure R (FractionRing R)`. -/
@[simp, grind =]
theorem branchFracMap_integralClosure (i : BranchIndex R)
    (s : integralClosure R (FractionRing R)) :
    branchFracMap R i s.1 =
      algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))
        (algebraMap ↥(integralClosure R (FractionRing R)) (BranchDVR R i) s) := by
  obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj R⁰ s.1
  have hadS : s * algebraMap R ↥(integralClosure R (FractionRing R)) d.1 =
      algebraMap R ↥(integralClosure R (FractionRing R)) a := Subtype.ext had
  refine (branchFracMap_isUnit_algebraMap R i d).mul_right_cancel ?_
  calc branchFracMap R i s.1 *
        algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))
          (algebraMap R (BranchDVR R i) d.1)
      = branchFracMap R i (s.1 * algebraMap R (FractionRing R) d.1) := by
          rw [map_mul, branchFracMap_algebraMap]
    _ = branchFracMap R i (algebraMap R (FractionRing R) a) := by rw [had]
    _ = algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))
          (algebraMap ↥(integralClosure R (FractionRing R)) (BranchDVR R i)
            (s * algebraMap R ↥(integralClosure R (FractionRing R)) d.1)) := by
          rw [hadS, branchFracMap_algebraMap,
            IsScalarTower.algebraMap_apply R ↥(integralClosure R (FractionRing R)) (BranchDVR R i)]
    _ = algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))
          (algebraMap ↥(integralClosure R (FractionRing R)) (BranchDVR R i) s) *
        algebraMap (BranchDVR R i) (FractionRing (BranchDVR R i))
          (algebraMap R (BranchDVR R i) d.1) := by
          rw [map_mul, map_mul,
            IsScalarTower.algebraMap_apply R ↥(integralClosure R (FractionRing R)) (BranchDVR R i)]

/-- An element of `FractionRing R` vanishes if and only if its image under `branchFracMap R i`
vanishes for every branch `i`. -/
theorem eq_zero_iff_forall_branchFracMap_eq_zero {x : FractionRing R} :
    x = 0 ↔ ∀ i : BranchIndex R, branchFracMap R i x = 0 := by
  refine ⟨fun h i ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  obtain ⟨a, d, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
  have haS : algebraMap R ↥(integralClosure R (FractionRing R)) a = 0 := by
    let S := integralClosure R (FractionRing R)
    let y : ↥S := algebraMap R ↥S a
    let I : Ideal ↥S := {
      carrier := {t : ↥S | t * y = 0}
      add_mem' := fun {t₁ t₂} h₁ h₂ ↦ show (t₁ + t₂) * y = 0 by rw [add_mul, h₁, h₂, add_zero]
      zero_mem' := zero_mul y
      smul_mem' := fun s t ht ↦ show (s * t) * y = 0 by rw [mul_assoc, ht, mul_zero] }
    have hItop : I = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
      let i : BranchIndex R := ⟨M, hM⟩
      let V := BranchDVR R i
      have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
      have hi0 : branchFracMap R i (algebraMap R (FractionRing R) a) = 0 := by
        have hmul := congrArg
          (fun z ↦ z * branchFracMap R i (algebraMap R (FractionRing R) d.1)) (h i)
        rw [zero_mul, ← map_mul, IsLocalization.mk'_spec] at hmul
        exact hmul
      rw [branchFracMap_algebraMap,
        IsScalarTower.algebraMap_apply R ↥S V] at hi0
      have hyV : algebraMap ↥S V y = 0 :=
        IsFractionRing.injective V (FractionRing V) (hi0.trans (map_zero _).symm)
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff i.asIdeal.primeCompl V _).mp hyV
      exact t.2 (hIM ht)
    have h1 : (1 : ↥S) ∈ I := hItop.symm ▸ Submodule.mem_top
    simpa only [I, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      one_mul] using h1
  have ha0 : a = 0 := IsFractionRing.injective R (FractionRing R) <| by
    have := congrArg Subtype.val haS
    simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_zero, map_zero] using this
  rw [ha0, IsLocalization.mk'_zero]

/-- An element of `FractionRing R` is a non-zero-divisor if and only if its image under
`branchFracMap R i` is nonzero for every branch `i`. -/
theorem mem_nonZeroDivisors_iff_forall_branchFracMap_ne_zero {x : FractionRing R} :
    x ∈ (FractionRing R)⁰ ↔ ∀ i : BranchIndex R, branchFracMap R i x ≠ 0 := by
  constructor
  · intro hx i h0
    let V := BranchDVR R i
    have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
    have : Nontrivial (FractionRing V) :=
      (IsFractionRing.injective V (FractionRing V)).nontrivial
    have hxu : IsUnit x := by
      rwa [IsFractionRing.nonZeroDivisors_eq_isUnit R (FractionRing R)] at hx
    exact (hxu.map (branchFracMap R i)).ne_zero h0
  · intro h
    rw [mem_nonZeroDivisors_iff_left]
    intro b hxb
    refine (eq_zero_iff_forall_branchFracMap_eq_zero R).mpr fun i ↦ ?_
    let V := BranchDVR R i
    have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
    let _ : Field (FractionRing V) := IsFractionRing.toField V
    have hprod : branchFracMap R i x * branchFracMap R i b = 0 := by
      rw [← map_mul, hxb, map_zero]
    exact (mul_eq_zero.mp hprod).resolve_left (h i)

/-- The extended branch valuation `extendedVal R x i ∈ WithTop ℤ` of an element `x : FractionRing R`
at a branch `i : BranchIndex R` of an admissible local ring `R`. -/
noncomputable def extendedVal (x : FractionRing R) (i : BranchIndex R) : WithTop ℤ :=
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  dvrExtVal V (branchFracMap R i x)

/-- The extended branch valuation of `0` is `⊤`. -/
@[simp, grind =]
theorem extendedVal_zero (i : BranchIndex R) : extendedVal R 0 i = ⊤ := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  change dvrExtVal V (branchFracMap R i 0) = ⊤; rw [map_zero, dvrExtVal_zero]

/-- The extended branch valuation of `1` is `0`. -/
@[simp, grind =]
theorem extendedVal_one (i : BranchIndex R) : extendedVal R 1 i = 0 := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  change dvrExtVal V (branchFracMap R i 1) = 0
  rw [map_one, ← map_one (algebraMap V (FractionRing V)),
    dvrExtVal_algebraMap, IsDiscreteValuationRing.addVal_one]; rfl

/-- Multiplicativity of the extended branch valuation. -/
@[simp, grind =]
theorem extendedVal_mul (x y : FractionRing R) (i : BranchIndex R) :
    extendedVal R (x * y) i = extendedVal R x i + extendedVal R y i := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  change dvrExtVal V (branchFracMap R i (x * y)) = _; rw [map_mul, dvrExtVal_mul]; rfl

/-- Negation invariance of the extended branch valuation. -/
@[simp, grind =]
theorem extendedVal_neg (x : FractionRing R) (i : BranchIndex R) :
    extendedVal R (-x) i = extendedVal R x i := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  change dvrExtVal V (branchFracMap R i (-x)) = _; rw [(branchFracMap R i).map_neg, dvrExtVal_neg]
  rfl

/-- Power rule for the extended branch valuation. -/
@[simp, grind =]
theorem extendedVal_pow (x : FractionRing R) (n : ℕ) (i : BranchIndex R) :
    extendedVal R (x ^ n) i = n • extendedVal R x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, extendedVal_mul, ih, succ_nsmul]

/-- Ultrametric inequality for the extended branch valuation. -/
theorem min_le_extendedVal_add (x y : FractionRing R) (i : BranchIndex R) :
    min (extendedVal R x i) (extendedVal R y i) ≤ extendedVal R (x + y) i := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  change min (dvrExtVal V _) (dvrExtVal V _) ≤ dvrExtVal V (branchFracMap R i (x + y))
  rw [(branchFracMap R i).map_add]; exact min_le_dvrExtVal_add _ _

/-- Strict ultrametric equality when two summands have distinct extended branch valuations. -/
theorem extendedVal_add_eq_min_of_ne {x y : FractionRing R} {i : BranchIndex R}
    (hne : extendedVal R x i ≠ extendedVal R y i) :
    extendedVal R (x + y) i = min (extendedVal R x i) (extendedVal R y i) := by
  refine le_antisymm ?_ (min_le_extendedVal_add R x y i)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le]; by_contra hnot; push Not at hnot
    have hle := min_le_extendedVal_add R (x + y) (-y) i
    rw [add_neg_cancel_right, extendedVal_neg] at hle; exact (lt_min hnot hlt).not_ge hle
  · rw [min_eq_right hgt.le]; by_contra hnot; push Not at hnot
    have hle := min_le_extendedVal_add R (x + y) (-x) i
    rw [add_neg_cancel_comm, extendedVal_neg] at hle; exact (lt_min hnot hgt).not_ge hle

/-- `extendedVal R x i = ⊤` if and only if `branchFracMap R i x = 0`. -/
theorem extendedVal_eq_top_iff {x : FractionRing R} {i : BranchIndex R} :
    extendedVal R x i = ⊤ ↔ branchFracMap R i x = 0 := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  exact dvrExtVal_eq_top_iff

/-- An element of `FractionRing R` is a non-zero-divisor if and only if its extended valuation is
finite at every branch. -/
theorem mem_nonZeroDivisors_iff_forall_extendedVal_ne_top {x : FractionRing R} :
    x ∈ (FractionRing R)⁰ ↔ ∀ i : BranchIndex R, extendedVal R x i ≠ ⊤ := by
  rw [mem_nonZeroDivisors_iff_forall_branchFracMap_ne_zero]
  exact forall_congr' fun i ↦ (extendedVal_eq_top_iff R).not.symm

/-- On an element `s` of the normalization `integralClosure R (FractionRing R)`, `extendedVal`
agrees with the DVR additive valuation on `BranchDVR R i`. -/
theorem extendedVal_integralClosure_eq_addVal (s : integralClosure R (FractionRing R))
    (i : BranchIndex R) :
    let V := BranchDVR R i
    have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
    have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
    extendedVal R s.1 i =
      (IsDiscreteValuationRing.addVal V
        (algebraMap ↥(integralClosure R (FractionRing R)) V s)).map (Nat.cast : ℕ → ℤ) := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  change dvrExtVal V (branchFracMap R i s.1) = _
  rw [branchFracMap_integralClosure, dvrExtVal_algebraMap]

/-- Regular branch valuation `val R x i : ℤ` on non-zero-divisors `x : (FractionRing R)⁰`. -/
noncomputable def val (x : (FractionRing R)⁰) (i : BranchIndex R) : ℤ :=
  WithTop.untop (extendedVal R x.1 i)
    ((mem_nonZeroDivisors_iff_forall_extendedVal_ne_top R).mp x.2 i)

/-- The extended valuation of a regular element equals the coercion of `val`. -/
@[simp, grind =]
theorem extendedVal_eq_coe_val (x : (FractionRing R)⁰) (i : BranchIndex R) :
    extendedVal R x.1 i = (val R x i : WithTop ℤ) :=
  (WithTop.coe_untop (extendedVal R x.1 i)
    ((mem_nonZeroDivisors_iff_forall_extendedVal_ne_top R).mp x.2 i)).symm

/-- `val R 1 i = 0`. -/
@[simp, grind =]
theorem val_one (i : BranchIndex R) : val R 1 i = 0 :=
  WithTop.coe_injective
    (by rw [← extendedVal_eq_coe_val, OneMemClass.coe_one, extendedVal_one]; rfl)

/-- Multiplicativity of `val`. -/
@[simp, grind =]
theorem val_mul (x y : (FractionRing R)⁰) (i : BranchIndex R) :
    val R (x * y) i = val R x i + val R y i :=
  WithTop.coe_injective <| by
    rw [← extendedVal_eq_coe_val, Submonoid.coe_mul, extendedVal_mul,
      extendedVal_eq_coe_val, extendedVal_eq_coe_val, WithTop.coe_add]

/-- Power rule for `val`. -/
@[simp, grind =]
theorem val_pow (x : (FractionRing R)⁰) (n : ℕ) (i : BranchIndex R) :
    val R (x ^ n) i = n * val R x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, val_mul, ih]; push_cast; ring

/-- Unit branch valuation `valOfUnit R u : BranchIndex R → ℤ` on `u : (FractionRing R)ˣ`. -/
@[expose] noncomputable def valOfUnit (u : (FractionRing R)ˣ) (i : BranchIndex R) : ℤ :=
  val R ⟨u.1, unit_mem_nonZeroDivisors u⟩ i

/-- Definitional unfolding of `valOfUnit`. -/
theorem valOfUnit_def (u : (FractionRing R)ˣ) (i : BranchIndex R) :
    valOfUnit R u i = val R ⟨u.1, unit_mem_nonZeroDivisors u⟩ i :=
  rfl

/-- Extended valuation of a unit equals the coercion of `valOfUnit`. -/
@[simp, grind =]
theorem extendedVal_unit (u : (FractionRing R)ˣ) (i : BranchIndex R) :
    extendedVal R (u : FractionRing R) i = (valOfUnit R u i : WithTop ℤ) :=
  extendedVal_eq_coe_val R ⟨u.1, unit_mem_nonZeroDivisors u⟩ i

/-- `valOfUnit R 1 i = 0`. -/
@[simp, grind =]
theorem valOfUnit_one (i : BranchIndex R) : valOfUnit R 1 i = 0 :=
  val_one R i

/-- Multiplicativity of `valOfUnit`. -/
@[simp, grind =]
theorem valOfUnit_mul (u v : (FractionRing R)ˣ) (i : BranchIndex R) :
    valOfUnit R (u * v) i = valOfUnit R u i + valOfUnit R v i :=
  val_mul R ⟨u.1, unit_mem_nonZeroDivisors u⟩ ⟨v.1, unit_mem_nonZeroDivisors v⟩ i

/-- Inverse law for `valOfUnit`. -/
@[simp, grind =]
theorem valOfUnit_inv (u : (FractionRing R)ˣ) (i : BranchIndex R) :
    valOfUnit R u⁻¹ i = -valOfUnit R u i := by
  have h := valOfUnit_mul R u u⁻¹ i
  rw [mul_inv_cancel, valOfUnit_one] at h
  omega

/-- Integer-power law for `valOfUnit`. -/
@[simp, grind =]
theorem valOfUnit_zpow (u : (FractionRing R)ˣ) (k : ℤ) (i : BranchIndex R) :
    valOfUnit R (u ^ k) i = k * valOfUnit R u i := by
  induction k with
  | zero => simp
  | succ n ih => rw [zpow_add_one, valOfUnit_mul, ih]; ring
  | pred n ih => rw [zpow_sub_one, valOfUnit_mul, valOfUnit_inv, ih]; ring

/-- An element of `FractionRing R` belongs to the normalization `integralClosure R (FractionRing R)`
if and only if its extended valuation is nonnegative at every branch. -/
theorem mem_integralClosure_iff_nonneg_extendedVal {x : FractionRing R} :
    x ∈ integralClosure R (FractionRing R) ↔
      ∀ i : BranchIndex R, (0 : WithTop ℤ) ≤ extendedVal R x i := by
  let S := integralClosure R (FractionRing R)
  constructor
  · intro hx i
    let V := BranchDVR R i
    have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
    have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
    change (0 : WithTop ℤ) ≤ dvrExtVal V (branchFracMap R i x)
    exact nonneg_dvrExtVal_iff_mem_range.mpr
      ⟨algebraMap ↥S V ⟨x, hx⟩, (branchFracMap_integralClosure R i ⟨x, hx⟩).symm⟩
  · intro hx
    let I : Ideal ↥S := {
      carrier := {s : ↥S | s.1 * x ∈ S}
      add_mem' := fun {s₁ s₂} h₁ h₂ ↦ show (s₁ + s₂).1 * x ∈ S by
        rw [Subalgebra.coe_add, add_mul]; exact S.add_mem h₁ h₂
      zero_mem' := by simp [S.zero_mem]
      smul_mem' := fun r s hs ↦ show (r * s).1 * x ∈ S by
        rw [Subalgebra.coe_mul, mul_assoc]; exact S.mul_mem r.2 hs }
    have hItop : I = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
      let i : BranchIndex R := ⟨M, hM⟩
      let V := BranchDVR R i
      have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
      have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
      have hxi : (0 : WithTop ℤ) ≤ dvrExtVal V (branchFracMap R i x) := hx i
      obtain ⟨v, hv⟩ := nonneg_dvrExtVal_iff_mem_range.mp hxi
      obtain ⟨s, t, hst⟩ := IsLocalization.exists_mk'_eq i.asIdeal.primeCompl v
      obtain ⟨⟨a, d⟩, hdx⟩ := IsLocalization.surj R⁰ x
      have hdx' : x * algebraMap R (FractionRing R) d.1 = algebraMap R (FractionRing R) a := hdx
      have hts_zero : branchFracMap R i (t.1.1 * x - s.1) = 0 := by
        rw [(branchFracMap R i).map_sub, (branchFracMap R i).map_mul,
          branchFracMap_integralClosure, branchFracMap_integralClosure, ← hv, ← hst,
          ← (algebraMap V (FractionRing V)).map_mul, IsLocalization.mk'_spec', sub_self]
      let w : ↥S := ⟨algebraMap R (FractionRing R) a * t.1.1 -
          algebraMap R (FractionRing R) d.1 * s.1,
        S.sub_mem (S.mul_mem (S.algebraMap_mem a) t.1.2)
          (S.mul_mem (S.algebraMap_mem d.1) s.2)⟩
      have hw_eq : w.1 = algebraMap R (FractionRing R) d.1 * (t.1.1 * x - s.1) := by
        dsimp [w]
        calc algebraMap R (FractionRing R) a * t.1.1 - algebraMap R (FractionRing R) d.1 * s.1
            = (x * algebraMap R (FractionRing R) d.1) * t.1.1 -
                algebraMap R (FractionRing R) d.1 * s.1 := by rw [hdx']
          _ = algebraMap R (FractionRing R) d.1 * (t.1.1 * x - s.1) := by ring
      have hw0 : algebraMap ↥S V w = 0 :=
        IsFractionRing.injective V (FractionRing V) <| by
          rw [← branchFracMap_integralClosure, hw_eq, (branchFracMap R i).map_mul, hts_zero,
            mul_zero, (algebraMap V (FractionRing V)).map_zero]
      obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff i.asIdeal.primeCompl V _).mp hw0
      have huw : (u.1.1 * t.1.1 * x - u.1.1 * s.1) * algebraMap R (FractionRing R) d.1 = 0 := by
        have hval := congrArg Subtype.val hu
        simp only [Subalgebra.coe_mul, Subalgebra.coe_zero, hw_eq] at hval
        calc (u.1.1 * t.1.1 * x - u.1.1 * s.1) * algebraMap R (FractionRing R) d.1
            = u.1.1 * (algebraMap R (FractionRing R) d.1 * (t.1.1 * x - s.1)) := by ring
          _ = 0 := hval
      have hutx : (u.1 * t.1).1 * x ∈ S := by
        have hsub0 : u.1.1 * t.1.1 * x - u.1.1 * s.1 = 0 :=
          (IsLocalization.map_units (FractionRing R) d).mul_left_eq_zero.mp huw
        rw [Subalgebra.coe_mul, sub_eq_zero.mp hsub0]
        exact S.mul_mem u.1.2 s.2
      have hutM : u.1 * t.1 ∈ M := hIM hutx
      exact (hM.isPrime.mem_or_mem hutM).elim u.2 t.2
    have h1 : (1 : ↥S) ∈ I := hItop.symm ▸ Submodule.mem_top
    simpa only [I, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      Subalgebra.coe_one, one_mul] using h1

/-- A unit `u : (FractionRing R)ˣ` is a unit of the normalization
`integralClosure R (FractionRing R)` if and only if `valOfUnit R u = 0`. -/
theorem isUnit_integralClosure_iff_valOfUnit_eq_zero (u : (FractionRing R)ˣ) :
    ((u : FractionRing R) ∈ integralClosure R (FractionRing R) ∧
        (↑u⁻¹ : FractionRing R) ∈ integralClosure R (FractionRing R)) ↔
      valOfUnit R u = 0 := by
  rw [mem_integralClosure_iff_nonneg_extendedVal, mem_integralClosure_iff_nonneg_extendedVal,
    funext_iff]
  simp only [extendedVal_unit, valOfUnit_inv, Pi.zero_apply]
  constructor
  · rintro ⟨h1, h2⟩ i
    have h1' : (0 : ℤ) ≤ valOfUnit R u i := WithTop.coe_le_coe.mp (h1 i)
    have h2' : (0 : ℤ) ≤ -valOfUnit R u i := WithTop.coe_le_coe.mp (h2 i)
    omega
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp [h i]

/-- **Simultaneous valuation approximation**: for any target tuple `α : BranchIndex R → ℤ`, there
exists a unit `u : (FractionRing R)ˣ` with `valOfUnit R u = α`. -/
theorem exists_unit_with_val (α : BranchIndex R → ℤ) :
    ∃ u : (FractionRing R)ˣ, valOfUnit R u = α := by
  have : Finite (BranchIndex R) := IsAdmissibleRing.finite_branchIndex R
  have hnonneg (n : BranchIndex R → ℕ) :
      ∃ u : (FractionRing R)ˣ, ∀ i : BranchIndex R, valOfUnit R u i = (n i : ℤ) := by
    have hirr : ∀ i : BranchIndex R, ∃ ϖ : BranchDVR R i, Irreducible ϖ := fun i ↦ by
      let V := BranchDVR R i
      have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
      have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
      exact IsDiscreteValuationRing.exists_irreducible V
    choose ϖ hϖ using hirr
    have hmax (i : BranchIndex R) : i.asIdeal.IsMaximal := i.isMaximal
    obtain ⟨s, hs⟩ := TauCeti.Localization.AtPrime.exists_mk_algebraMap_eq_of_isMaximal
      (fun i : BranchIndex R ↦ i.asIdeal) (fun _ _ h ↦ MaximalSpectrum.ext h)
      (fun i ↦ n i + 1) (fun i ↦ Ideal.Quotient.mk _ (ϖ i ^ n i))
    have hval_s (i : BranchIndex R) : extendedVal R s.1 i = ((n i : ℤ) : WithTop ℤ) := by
      let V := BranchDVR R i
      have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
      have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
      rw [extendedVal_integralClosure_eq_addVal]
      have hdiff : ((n i + 1 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal V
            (algebraMap ↥(integralClosure R (FractionRing R)) V s - ϖ i ^ n i) :=
        TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal.mp (hs i)
      have hpow : IsDiscreteValuationRing.addVal V (ϖ i ^ n i) = (n i : ℕ∞) :=
        (hϖ i).addVal_pow (n i)
      have hlt : IsDiscreteValuationRing.addVal V (ϖ i ^ n i) <
          IsDiscreteValuationRing.addVal V
            (algebraMap ↥(integralClosure R (FractionRing R)) V s - ϖ i ^ n i) :=
        lt_of_lt_of_le (by rw [hpow]; exact_mod_cast Nat.lt_succ_self (n i)) hdiff
      have heq_add : algebraMap ↥(integralClosure R (FractionRing R)) V s =
          ϖ i ^ n i +
            (algebraMap ↥(integralClosure R (FractionRing R)) V s - ϖ i ^ n i) := by
        ring
      have hadd_eq : IsDiscreteValuationRing.addVal V
          (algebraMap ↥(integralClosure R (FractionRing R)) V s) = (n i : ℕ∞) := by
        refine le_antisymm ?_ ?_
        · by_contra hgt
          push Not at hgt
          have hle := IsDiscreteValuationRing.addVal_add (R := V)
            (a := algebraMap ↥(integralClosure R (FractionRing R)) V s)
            (b := -(algebraMap ↥(integralClosure R (FractionRing R)) V s - ϖ i ^ n i))
          rw [show algebraMap ↥(integralClosure R (FractionRing R)) V s +
              -(algebraMap ↥(integralClosure R (FractionRing R)) V s - ϖ i ^ n i) =
              ϖ i ^ n i by ring, AddValuation.map_neg] at hle
          rw [hpow] at hle hlt
          exact (lt_min hgt hlt).not_ge hle
        · rw [heq_add]
          exact le_trans (by rw [min_eq_left hlt.le, hpow])
            (IsDiscreteValuationRing.addVal_add (R := V))
      rw [hadd_eq]
      simp
    have hs_reg : s.1 ∈ (FractionRing R)⁰ :=
      (mem_nonZeroDivisors_iff_forall_extendedVal_ne_top R).mpr fun i ↦ by
        rw [hval_s i]; exact WithTop.coe_ne_top
    have hs_unit : IsUnit s.1 := by
      rwa [IsFractionRing.nonZeroDivisors_eq_isUnit R (FractionRing R)] at hs_reg
    obtain ⟨u, hu⟩ := hs_unit
    refine ⟨u, fun i ↦ WithTop.coe_injective ?_⟩
    rw [← extendedVal_unit, hu, hval_s i]
  obtain ⟨u₁, hu₁⟩ := hnonneg fun i ↦ (α i).toNat
  obtain ⟨u₂, hu₂⟩ := hnonneg fun i ↦ (-α i).toNat
  refine ⟨u₁ * u₂⁻¹, funext fun i ↦ ?_⟩
  rw [valOfUnit_mul, valOfUnit_inv, hu₁ i, hu₂ i]
  omega

/-- **Branch residue cancellation**: if `x, y ∈ (FractionRing R)⁰` have the same valuation at branch
`i`, then there is a unit `r : R` such that `extendedVal R (x + r y) i > val R x i`. -/
theorem exists_residue_eq_of_extendedVal_eq {x y : (FractionRing R)⁰} {i : BranchIndex R}
    (hxy : val R x i = val R y i) :
    ∃ r : R, IsUnit r ∧
      (val R x i : WithTop ℤ) < extendedVal R (x.1 + algebraMap R (FractionRing R) r * y.1) i := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  obtain ⟨y₀, hy₀⟩ := y
  have hy_unit : IsUnit y₀ := by
    rwa [IsFractionRing.nonZeroDivisors_eq_isUnit R (FractionRing R), IsUnit.mem_submonoid_iff]
      at hy₀
  obtain ⟨uy, huy⟩ := hy_unit
  let q : FractionRing R := x.1 * (↑uy⁻¹ : FractionRing R)
  have hval_q : extendedVal R q i = 0 := by
    dsimp [q]
    rw [extendedVal_mul, extendedVal_eq_coe_val, extendedVal_unit, valOfUnit_inv]
    have huy_val : valOfUnit R uy i = val R ⟨y₀, hy₀⟩ i := by
      rw [valOfUnit_def]; congr 1; exact Subtype.ext huy
    rw [huy_val, hxy, ← WithTop.coe_add, add_neg_cancel]; rfl
  obtain ⟨v, hv⟩ := nonneg_dvrExtVal_iff_mem_range.mp
    (show (0 : WithTop ℤ) ≤ dvrExtVal V (branchFracMap R i q) by
      change (0 : WithTop ℤ) ≤ extendedVal R q i; rw [hval_q])
  have hv_unit : IsUnit v := by
    rw [← IsDiscreteValuationRing.addVal_eq_zero_iff]
    have hv0 : (IsDiscreteValuationRing.addVal V v).map (Nat.cast : ℕ → ℤ) =
        ((0 : ℤ) : WithTop ℤ) := by
      rw [← dvrExtVal_algebraMap, hv]
      exact hval_q
    cases h : IsDiscreteValuationRing.addVal V v with
    | top => rw [h] at hv0; simp at hv0
    | coe n =>
      rw [h] at hv0
      have : (n : ℤ) = 0 := WithTop.coe_injective (by simpa using hv0)
      exact congrArg Nat.cast (by omega)
  let c : ResidueField R :=
    (IsAdmissibleRing.residueFieldEquivBranch R i).symm (-residue V v)
  obtain ⟨r, hr⟩ := residue_surjective c
  have hr_unit : IsUnit r := by
    by_contra hnot
    have hr0 : residue R r = 0 := (residue_eq_zero_iff r).mpr ((mem_maximalIdeal r).mpr hnot)
    have hres_v : residue V v = 0 := by
      have := congrArg (IsAdmissibleRing.residueFieldEquivBranch R i) hr
      rw [hr0, map_zero, RingEquiv.apply_symm_apply] at this
      exact neg_eq_zero.mp this.symm
    exact (mem_maximalIdeal v).mp ((residue_eq_zero_iff v).mp hres_v) hv_unit
  refine ⟨r, hr_unit, ?_⟩
  have hsum_mem : v + algebraMap R V r ∈ maximalIdeal V ^ 1 := by
    rw [pow_one, ← residue_eq_zero_iff, (residue V).map_add,
      ← IsAdmissibleRing.residueFieldEquivBranch_apply_residue R i r, hr,
      RingEquiv.apply_symm_apply, add_neg_cancel]
  have hsum_val : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal V (v + algebraMap R V r) := by
    simpa only [Nat.cast_one] using
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp hsum_mem
  have hprod : x.1 + algebraMap R (FractionRing R) r * y₀ =
      (q + algebraMap R (FractionRing R) r) * y₀ := by
    dsimp [q]
    rw [add_mul, mul_assoc, ← huy, Units.inv_mul, mul_one]
  rw [hprod, extendedVal_mul,
    show extendedVal R y₀ i = (val R ⟨y₀, hy₀⟩ i : WithTop ℤ) from
      extendedVal_eq_coe_val R ⟨y₀, hy₀⟩ i, ← hxy]
  have hqr : branchFracMap R i (q + algebraMap R (FractionRing R) r) =
      algebraMap V (FractionRing V) (v + algebraMap R V r) := by
    rw [(branchFracMap R i).map_add, branchFracMap_algebraMap, ← hv,
      (algebraMap V (FractionRing V)).map_add]
  have hqr_pos : (0 : WithTop ℤ) < extendedVal R (q + algebraMap R (FractionRing R) r) i := by
    change (0 : WithTop ℤ) < dvrExtVal V (branchFracMap R i (q + algebraMap R (FractionRing R) r))
    rw [hqr, dvrExtVal_algebraMap]
    cases h : IsDiscreteValuationRing.addVal V (v + algebraMap R V r) with
    | top => simp
    | coe n =>
      rw [h] at hsum_val
      have hn : 1 ≤ n := by exact_mod_cast hsum_val
      change ((0 : ℤ) : WithTop ℤ) < ((n : ℤ) : WithTop ℤ)
      exact WithTop.coe_lt_coe.mpr (by omega)
  cases h : extendedVal R (q + algebraMap R (FractionRing R) r) i with
  | top => simp
  | coe k =>
    rw [h] at hqr_pos
    have hk : (0 : ℤ) < k := WithTop.coe_lt_coe.mp hqr_pos
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    omega

/-- A chosen uniformizer of the discrete valuation ring `BranchDVR R i`. -/
noncomputable def branchUniformizer (i : BranchIndex R) : BranchDVR R i :=
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  (IsDiscreteValuationRing.exists_irreducible V).choose

/-- `branchUniformizer R i` is irreducible in `BranchDVR R i`. -/
theorem irreducible_branchUniformizer (i : BranchIndex R) :
    Irreducible (branchUniformizer R i) := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  exact (IsDiscreteValuationRing.exists_irreducible V).choose_spec

/-- The valuation filtration `R`-submodule `{x ∈ FractionRing R | n ≤ extendedVal R x i}` at branch
`i` and level `n : ℤ`. -/
noncomputable def branchFiltrationSubmodule (i : BranchIndex R) (n : ℤ) :
    Submodule R (FractionRing R) where
  carrier := {x : FractionRing R | (n : WithTop ℤ) ≤ extendedVal R x i}
  add_mem' {x y} hx hy := (le_min hx hy).trans (min_le_extendedVal_add R x y i)
  zero_mem' := by simp
  smul_mem' r x hx := show (n : WithTop ℤ) ≤ extendedVal R (r • x) i by
    rw [Algebra.smul_def, extendedVal_mul]
    have hr0 : (0 : WithTop ℤ) ≤ extendedVal R (algebraMap R (FractionRing R) r) i :=
      (mem_integralClosure_iff_nonneg_extendedVal R).mp
        ((integralClosure R (FractionRing R)).algebraMap_mem r) i
    simpa only [zero_add] using add_le_add hr0 hx

/-- Membership in `branchFiltrationSubmodule R i n`. -/
@[simp, grind =]
theorem mem_branchFiltrationSubmodule_iff (i : BranchIndex R) (n : ℤ) {x : FractionRing R} :
    x ∈ branchFiltrationSubmodule R i n ↔ (n : WithTop ℤ) ≤ extendedVal R x i :=
  Iff.rfl

/-- The `R`-linear graded residue map on the branch filtration submodule
`{x ∈ FractionRing R | n ≤ extendedVal R x i} →ₗ[R] ResidueField R` induced by multiplying by
`branchUniformizer R i ^ (-n)` and projecting via `residueFieldEquivBranch`. -/
noncomputable def branchGradedResidue (i : BranchIndex R) (n : ℤ) :
    branchFiltrationSubmodule R i n →ₗ[R] ResidueField R := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  have hϖ : Irreducible (branchUniformizer R i) := irreducible_branchUniformizer R i
  refine {
    toFun := fun x ↦ (IsAdmissibleRing.residueFieldEquivBranch R i).symm
      (residue V (dvrScaledResidueLift hϖ n (branchFracMap R i x.1) x.2))
    map_add' := fun x y ↦ by
      have hadd := dvrScaledResidueLift_add hϖ n (branchFracMap R i x.1) (branchFracMap R i y.1)
        x.2 y.2
      have heq : dvrScaledResidueLift hϖ n (branchFracMap R i (x + y).1) (x + y).2 =
          dvrScaledResidueLift hϖ n (branchFracMap R i x.1) x.2 +
            dvrScaledResidueLift hϖ n (branchFracMap R i y.1) y.2 := by
        rw [← hadd]; congr 1; exact (branchFracMap R i).map_add x.1 y.1
      rw [heq, (residue V).map_add, (IsAdmissibleRing.residueFieldEquivBranch R i).symm.map_add]
    map_smul' := fun r x ↦ by
      have hmul := dvrScaledResidueLift_mul hϖ n (algebraMap R V r) (branchFracMap R i x.1) x.2
        (by
          have : algebraMap V (FractionRing V) (algebraMap R V r) * branchFracMap R i x.1 =
              branchFracMap R i ((r • x).1) := by
            rw [SetLike.val_smul, Algebra.smul_def, (branchFracMap R i).map_mul,
              branchFracMap_algebraMap]
          rw [this]; exact (r • x).2)
      have heq : dvrScaledResidueLift hϖ n (branchFracMap R i (r • x).1) (r • x).2 =
          algebraMap R V r * dvrScaledResidueLift hϖ n (branchFracMap R i x.1) x.2 := by
        rw [← hmul]; congr 1
        rw [SetLike.val_smul, Algebra.smul_def, (branchFracMap R i).map_mul,
          branchFracMap_algebraMap]
      rw [heq, (residue V).map_mul, (IsAdmissibleRing.residueFieldEquivBranch R i).symm.map_mul,
        RingHom.id_apply, ← IsAdmissibleRing.residueFieldEquivBranch_apply_residue R i r,
        RingEquiv.symm_apply_apply]
      exact (Algebra.smul_def r _).symm }

/-- Kernel characterization of `branchGradedResidue`: an element `x` at filtration level `n` maps to
`0` if and only if `n + 1 ≤ extendedVal R x i`. -/
@[simp, grind =]
theorem branchGradedResidue_eq_zero_iff (i : BranchIndex R) (n : ℤ)
    (x : branchFiltrationSubmodule R i n) :
    branchGradedResidue R i n x = 0 ↔ ((n + 1 : ℤ) : WithTop ℤ) ≤ extendedVal R x.1 i := by
  let V := BranchDVR R i
  have : IsDomain V := IsAdmissibleRing.isDomain_branchDVR R i
  have : IsDiscreteValuationRing V := IsAdmissibleRing.isDiscreteValuationRing_branchDVR R i
  have hϖ : Irreducible (branchUniformizer R i) := irreducible_branchUniformizer R i
  change (IsAdmissibleRing.residueFieldEquivBranch R i).symm
      (residue V (dvrScaledResidueLift hϖ n (branchFracMap R i x.1) x.2)) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsAdmissibleRing.residueFieldEquivBranch R i).symm.injective]
  exact residue_dvrScaledResidueLift_eq_zero_iff hϖ n (branchFracMap R i x.1) x.2

end BranchValuation

end IsLocalRing
