module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.RingTheory.LaurentSeries
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ModularCurveFiniteness
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.Topology.Algebra.InfiniteSum.IntegralCoefficients

import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed

/-!
# Ultrametric Laurent Series Fields and Universal Tate-Form Automorphisms

This module provides two foundational tools for formal Tate cusp expansions of `Y₁(L)`:

1. **Complete ultrametric Laurent series field `LaurentField K`**: `WithAbs` of the `X`-adic
   absolute value `f ↦ 2 ^ (-ord f)` on `LaurentSeries K`, proved complete and ultrametric,
   together with closed integral power-series subrings `A⟦X⟧ ⊆ LaurentField K`, compatibility of
   `evalIntSeries` with `PowerSeries.expand L`, and integral closedness of `A⟦X⟧` in `A⟦X⟧[1/X]`.
2. **Universal automorphisms of Tate-form Weierstrass curves**: in every field `Ω` (of arbitrary
   characteristic, including `2` and `3`), any Weierstrass variable change fixing
   `W = ⟨1, 0, 0, a₄, a₆⟩` with `c₄ ≠ 0` and `c₆ ≠ 0` is either `1` or `W.negVariableChange`.
   Consequently, two affine `Ω`-points `P₁, P₂` on `W` with `P₂ ≠ ±P₁` classify distinct
   `Ω`-points of `Y₁(L)`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), §VII.1.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM **151**, §V.3.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Limits MonoidalCategory Opposite Polynomial
  PowerSeries Topology
open TauCeti TauCeti.AlgebraicGeometry
open scoped LaurentSeries PowerSeries

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 1. Complete Ultrametric Normed Field of Formal Laurent Series -/

section LaurentFieldSection

private theorem two_zpow_le_two_zpow {a b : ℤ} (h : a ≤ b) :
    (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem laurentAbsVal_add_le_max {K : Type*} [Field K] [DecidableEq (LaurentSeries K)]
    (f g : LaurentSeries K) :
    (if f + g = 0 then (0 : ℝ) else (2 : ℝ) ^ (-(f + g).order)) ≤
      max (if f = 0 then 0 else (2 : ℝ) ^ (-f.order))
          (if g = 0 then 0 else (2 : ℝ) ^ (-g.order)) := by
  by_cases hfg : f + g = 0
  · simp only [hfg, ↓reduceIte]
    exact le_max_of_le_left (by split_ifs <;> positivity)
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  simp only [hfg, hf, hg, ↓reduceIte]
  have hord : min f.order g.order ≤ (f + g).order := by
    have h1 : min f.orderTop g.orderTop ≤ (f + g).orderTop :=
      HahnSeries.min_orderTop_le_orderTop_add
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hg,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hfg] at h1
    exact WithTop.coe_le_coe.mp (by simpa only [WithTop.coe_min] using h1)
  rcases le_total f.order g.order with hle | hle
  · rw [min_eq_left hle] at hord
    exact le_max_of_le_left (two_zpow_le_two_zpow (neg_le_neg hord))
  · rw [min_eq_right hle] at hord
    exact le_max_of_le_right (two_zpow_le_two_zpow (neg_le_neg hord))

/-- The `X`-adic absolute value `f ↦ 2 ^ (-ord f)` on `LaurentSeries K`. -/
noncomputable def laurentAbsVal (K : Type*) [Field K] : AbsoluteValue (LaurentSeries K) ℝ := by
  classical
  exact {
    toFun := fun f ↦ if f = 0 then 0 else (2 : ℝ) ^ (-f.order)
    map_mul' := fun f g ↦ by
      by_cases hf : f = 0
      · simp [hf]
      by_cases hg : g = 0
      · simp [hg]
      have hfg : f * g ≠ 0 := mul_ne_zero hf hg
      simp only [hf, hg, hfg, ↓reduceIte, HahnSeries.order_mul hf hg, neg_add,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    nonneg' := fun f ↦ by
      split_ifs
      · exact le_rfl
      · exact zpow_nonneg (by norm_num) _
    eq_zero' := fun f ↦ by
      split_ifs with hf
      · simp [hf]
      · simp [hf, (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne']
    add_le' := fun f g ↦ by
      have hmax := laurentAbsVal_add_le_max f g
      have hf0 : (0 : ℝ) ≤ if f = 0 then 0 else (2 : ℝ) ^ (-f.order) := by
        split_ifs <;> positivity
      have hg0 : (0 : ℝ) ≤ if g = 0 then 0 else (2 : ℝ) ^ (-g.order) := by
        split_ifs <;> positivity
      exact hmax.trans (max_le (le_add_of_nonneg_right hg0) (le_add_of_nonneg_left hf0)) }

/-- The formal Laurent series field `K⸨X⸩` equipped with the ultrametric `X`-adic norm
`‖f‖ = 2 ^ (-ord f)`. -/
abbrev LaurentField (K : Type*) [Field K] := WithAbs (laurentAbsVal K)

variable {K : Type*} [Field K]

theorem laurentField_norm_eq [DecidableEq (LaurentSeries K)] (f : LaurentField K) :
    ‖f‖ = if WithAbs.equiv (laurentAbsVal K) f = 0 then 0 else
      (2 : ℝ) ^ (-(WithAbs.equiv (laurentAbsVal K) f).order) := by
  rw [WithAbs.norm_eq_apply_ofAbs]
  have hev : WithAbs.equiv (laurentAbsVal K) f = WithAbs.ofAbs f := rfl
  rw [hev]
  by_cases h : WithAbs.ofAbs f = 0
  · simp [laurentAbsVal, h]
  · simp [laurentAbsVal, h]

theorem laurentField_norm_add_le_max (f g : LaurentField K) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ := by
  classical
  simp only [laurentField_norm_eq, map_add]
  exact laurentAbsVal_add_le_max (WithAbs.equiv (laurentAbsVal K) f)
    (WithAbs.equiv (laurentAbsVal K) g)

instance instIsUltrametricDistLaurentField : IsUltrametricDist (LaurentField K) where
  dist_triangle_max x y z := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have h : x - z = (x - y) + (y - z) := by abel
    rw [h]
    exact laurentField_norm_add_le_max (x - y) (y - z)

theorem laurentField_coeff_eq_zero_of_norm_lt {f : LaurentField K} {k : ℤ}
    (h : ‖f‖ < (2 : ℝ) ^ (-k)) : (WithAbs.equiv (laurentAbsVal K) f).coeff k = 0 := by
  classical
  by_cases hf : WithAbs.equiv (laurentAbsVal K) f = 0
  · simp [hf]
  rw [laurentField_norm_eq, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hf)] at h
  have hlt : k < (WithAbs.equiv (laurentAbsVal K) f).order := by
    by_contra! hle
    exact h.not_ge (two_zpow_le_two_zpow (neg_le_neg hle))
  exact HahnSeries.coeff_eq_zero_of_lt_order hlt

theorem laurentField_coeff_eq_of_norm_sub_lt {f g : LaurentField K} {k : ℤ}
    (h : ‖f - g‖ < (2 : ℝ) ^ (-k)) :
    (WithAbs.equiv (laurentAbsVal K) f).coeff k = (WithAbs.equiv (laurentAbsVal K) g).coeff k := by
  have h0 := laurentField_coeff_eq_zero_of_norm_lt h
  rw [map_sub, HahnSeries.coeff_sub] at h0
  exact sub_eq_zero.mp h0

theorem laurentField_norm_le_of_forall_coeff_eq_zero {f : LaurentField K} {b : ℤ}
    (h : ∀ k < b, (WithAbs.equiv (laurentAbsVal K) f).coeff k = 0) : ‖f‖ ≤ (2 : ℝ) ^ (-b) := by
  classical
  by_cases hf : WithAbs.equiv (laurentAbsVal K) f = 0
  · rw [laurentField_norm_eq, ite_eq_left_iff.mpr (fun h0 ↦ absurd hf h0)]
    positivity
  rw [laurentField_norm_eq, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hf)]
  refine two_zpow_le_two_zpow (neg_le_neg ?_)
  by_contra! hlt
  exact (HahnSeries.coeff_order_eq_zero.not.mpr hf) (h _ hlt)

theorem laurentField_norm_single (n : ℤ) {c : K} (hc : c ≠ 0) :
    ‖(WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single n c)‖ = (2 : ℝ) ^ (-n) := by
  classical
  have hne : HahnSeries.single n c ≠ (0 : LaurentSeries K) := by
    intro h0
    have := congrArg (fun s : LaurentSeries K ↦ s.coeff n) h0
    simp [hc] at this
  rw [laurentField_norm_eq, RingEquiv.apply_symm_apply,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), HahnSeries.order_single hc]

instance instCompleteSpaceLaurentField : CompleteSpace (LaurentField K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  let ev := WithAbs.equiv (laurentAbsVal K)
  have hstab : ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (ev (u m)).coeff k = (ev (u n)).coeff k := by
    intro k
    obtain ⟨N, hN⟩ := hu ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _)
    exact ⟨N, fun m hm n hn ↦ laurentField_coeff_eq_of_norm_sub_lt (by
      simpa only [dist_eq_norm] using hN m hm n hn)⟩
  choose N hN using hstab
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  have hne : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
  let b : ℤ := min 0 ((Finset.range (N₀ + 1)).inf' hne fun i ↦ (ev (u i)).order)
  have hb_u : ∀ n : ℕ, ∀ k < b, (ev (u n)).coeff k = 0 := by
    intro n k hk
    have hk0 : k < 0 := lt_of_lt_of_le hk (min_le_left _ _)
    have hkn₀ : k < (ev (u N₀)).order := by
      have hle : b ≤ (ev (u N₀)).order :=
        (min_le_right _ _).trans
          (Finset.inf'_le (f := fun i ↦ (ev (u i)).order)
            (Finset.mem_range.mpr (Nat.lt_succ_self N₀)))
      exact lt_of_lt_of_le hk hle
    by_cases hn : n ≤ N₀
    · have hle : b ≤ (ev (u n)).order :=
        (min_le_right _ _).trans
          (Finset.inf'_le (f := fun i ↦ (ev (u i)).order)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk hle)
    · have hdist : ‖u n - u N₀‖ < (2 : ℝ) ^ (-k) := by
        have h1 : ‖u n - u N₀‖ < 1 := by
          simpa only [dist_eq_norm] using hN₀ n (Nat.le_of_not_le hn) N₀ le_rfl
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-k) := by
          simpa only [zpow_zero] using two_zpow_le_two_zpow (show (0 : ℤ) ≤ -k by omega)
        exact lt_of_lt_of_le h1 h2
      rw [laurentField_coeff_eq_of_norm_sub_lt hdist]
      exact HahnSeries.coeff_eq_zero_of_lt_order hkn₀
  let gSeries : LaurentSeries K :=
    HahnSeries.ofSuppBddBelow (fun k ↦ (ev (u (N k))).coeff k) ⟨b, fun k hk ↦ by
      by_contra hlt
      exact hk (hb_u (N k) k (not_le.mp hlt))⟩
  let g : LaurentField K := ev.symm gSeries
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (2 : ℝ) ^ (-(D : ℤ)) < ε := by
    have ht : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨D, hD⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨D, ?_⟩
    have h1 := hD D le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using h1
  let M : ℕ := max N₀ ((Finset.Ico b (D : ℤ)).sup N)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (laurentField_norm_le_of_forall_coeff_eq_zero (b := (D : ℤ)) fun k hk ↦ ?_)
    hD
  change (ev (u n - g)).coeff k = 0
  rw [map_sub, HahnSeries.coeff_sub, RingEquiv.apply_symm_apply]
  change (ev (u n)).coeff k - (ev (u (N k))).coeff k = 0
  by_cases hkb : k < b
  · rw [hb_u n k hkb, hb_u (N k) k hkb, sub_self]
  · have hkmem : k ∈ Finset.Ico b (D : ℤ) := Finset.mem_Ico.mpr ⟨not_lt.mp hkb, hk⟩
    have hNk_le : N k ≤ n :=
      (Finset.le_sup (f := N) hkmem).trans ((le_max_right _ _).trans hn)
    rw [hN k n hNk_le (N k) le_rfl, sub_self]

/-- The subring of power series with coefficients in `ι.range` is closed in `LaurentField K`. -/
theorem laurentField_isClosed_powerSeries_subring {A : Type*} [CommRing A] (ι : A →+* K) :
    IsClosed {f : LaurentField K |
      (∀ n : ℤ, n < 0 → (WithAbs.equiv (laurentAbsVal K) f).coeff n = 0) ∧
      ∀ n : ℕ, (WithAbs.equiv (laurentAbsVal K) f).coeff (n : ℤ) ∈ ι.range} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  rw [Metric.tendsto_atTop] at hlim
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hlim ((2 : ℝ) ^ (-n)) (zpow_pos (by norm_num) _)
    have hdist : ‖u M - g‖ < (2 : ℝ) ^ (-n) := by
      simpa only [dist_eq_norm] using hM M le_rfl
    rw [← laurentField_coeff_eq_of_norm_sub_lt hdist]
    exact (hu M).1 n hn
  · obtain ⟨M, hM⟩ := hlim ((2 : ℝ) ^ (-(n : ℤ))) (zpow_pos (by norm_num) _)
    have hdist : ‖u M - g‖ < (2 : ℝ) ^ (-(n : ℤ)) := by
      simpa only [dist_eq_norm] using hM M le_rfl
    rw [← laurentField_coeff_eq_of_norm_sub_lt hdist]
    exact (hu M).2 n

/-- Canonical ring homomorphism `A⟦X⟧ →+* LaurentField K` induced by `ι : A →+* K`. -/
noncomputable def powerSeriesToLaurentField {A : Type*} [CommRing A] (ι : A →+* K) :
    A⟦X⟧ →+* LaurentField K :=
  (WithAbs.equiv (laurentAbsVal K)).symm.toRingHom.comp
    ((HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map ι))

theorem equiv_powerSeriesToLaurentField_coeff_nat {A : Type*} [CommRing A] (ι : A →+* K)
    (f : A⟦X⟧) (n : ℕ) :
    (WithAbs.equiv (laurentAbsVal K) (powerSeriesToLaurentField ι f)).coeff (n : ℤ) =
      ι (PowerSeries.coeff n f) := by
  simp [powerSeriesToLaurentField]

theorem equiv_powerSeriesToLaurentField_coeff_neg {A : Type*} [CommRing A] (ι : A →+* K)
    (f : A⟦X⟧) {n : ℤ} (hn : n < 0) :
    (WithAbs.equiv (laurentAbsVal K) (powerSeriesToLaurentField ι f)).coeff n = 0 := by
  change (((PowerSeries.map ι f : K⟦X⟧) : K⸨X⸩)).coeff n = 0
  rw [PowerSeries.coeff_coe, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

theorem powerSeriesToLaurentField_injective {A : Type*} [CommRing A] {ι : A →+* K}
    (hι : Function.Injective ι) : Function.Injective (powerSeriesToLaurentField ι) := by
  intro f g hfg
  ext n
  have h := congrArg (fun s : LaurentField K ↦
    (WithAbs.equiv (laurentAbsVal K) s).coeff (n : ℤ)) hfg
  simp only [equiv_powerSeriesToLaurentField_coeff_nat] at h
  exact hι h

theorem powerSeriesToLaurentField_X {A : Type*} [CommRing A] (ι : A →+* K) :
    powerSeriesToLaurentField ι (PowerSeries.X : A⟦X⟧) =
      (WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single 1 (1 : K)) := by
  apply (WithAbs.equiv (laurentAbsVal K)).injective
  ext n
  rw [RingEquiv.apply_symm_apply]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat, PowerSeries.coeff_X,
      HahnSeries.coeff_single]
    split_ifs with h1 h2
    · exact map_one ι
    · omega
    · omega
    · exact map_zero ι
  | negSucc m =>
    rw [equiv_powerSeriesToLaurentField_coeff_neg ι _ (Int.negSucc_lt_zero m),
      HahnSeries.coeff_single_of_ne (by omega)]

/-- Canonical ring homomorphism `Localization.Away (PowerSeries.X : A⟦X⟧) →+* LaurentField K`. -/
noncomputable def locPowerSeriesToLaurentField {A : Type*} [CommRing A] (ι : A →+* K) :
    Localization.Away (PowerSeries.X : A⟦X⟧) →+* LaurentField K :=
  IsLocalization.Away.lift (PowerSeries.X : A⟦X⟧) (g := powerSeriesToLaurentField ι) <| by
    rw [powerSeriesToLaurentField_X]
    refine IsUnit.mk0 _ fun h0 ↦ ?_
    have h1 := congrArg (fun s : LaurentField K ↦
      (WithAbs.equiv (laurentAbsVal K) s).coeff 1) h0
    simp at h1

theorem locPowerSeriesToLaurentField_algebraMap {A : Type*} [CommRing A] (ι : A →+* K)
    (f : A⟦X⟧) :
    locPowerSeriesToLaurentField ι (algebraMap A⟦X⟧ _ f) = powerSeriesToLaurentField ι f :=
  IsLocalization.Away.lift_eq (PowerSeries.X : A⟦X⟧) _ f

theorem locPowerSeriesToLaurentField_injective {A : Type*} [CommRing A] {ι : A →+* K}
    (hι : Function.Injective ι) : Function.Injective (locPowerSeriesToLaurentField ι) := by
  refine (IsLocalization.lift_injective_iff _).mpr fun f g ↦ ?_
  constructor
  · intro h
    rw [← locPowerSeriesToLaurentField_algebraMap ι f,
      ← locPowerSeriesToLaurentField_algebraMap ι g]
    exact congrArg (locPowerSeriesToLaurentField ι) h
  · intro h
    exact congrArg _ (powerSeriesToLaurentField_injective hι h)

/-- Evaluating `f ∈ ℤ⟦X⟧` at `q = u ^ L` in `LaurentField K` agrees with the formal expansion
`PowerSeries.expand L`. -/
theorem evalIntSeries_eq_powerSeriesToLaurentField_expand (L : ℕ) [NeZero L]
    (hq : ‖(WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single (L : ℤ) (1 : K))‖ < 1)
    (f : ℤ⟦X⟧) :
    evalIntSeries
      ((WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single (L : ℤ) (1 : K))) hq f =
      powerSeriesToLaurentField (Int.castRingHom K) (PowerSeries.expand L (NeZero.ne L) f) := by
  let ev := WithAbs.equiv (laurentAbsVal K)
  let q : LaurentField K := ev.symm (HahnSeries.single (L : ℤ) (1 : K))
  have hsum : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n f : ℤ) : LaurentField K) * q ^ n)
      (evalIntSeries q hq f) := by
    rw [evalIntSeries_apply]
    exact (summable_intCast_mul_pow (fun n ↦ PowerSeries.coeff n f) hq).hasSum
  have hlim : Tendsto (fun m : ℕ ↦
      ∑ n ∈ Finset.range m, ((PowerSeries.coeff n f : ℤ) : LaurentField K) * q ^ n)
      atTop (𝓝 (evalIntSeries q hq f)) :=
    hsum.tendsto_sum_nat
  have hqpow (n : ℕ) : ev (q ^ n) = HahnSeries.single ((n * L : ℕ) : ℤ) (1 : K) := by
    induction n with
    | zero => simp [q, HahnSeries.single_zero_one]
    | succ n ih =>
      rw [pow_succ, map_mul, ih]
      simp only [q, RingEquiv.apply_symm_apply, HahnSeries.single_mul_single, one_mul, Nat.succ_mul,
        Nat.cast_add]
  have hterm (n : ℕ) (k : ℤ) :
      (ev (((PowerSeries.coeff n f : ℤ) : LaurentField K) * q ^ n)).coeff k =
        if k = ((n * L : ℕ) : ℤ) then ((PowerSeries.coeff n f : ℤ) : K) else 0 := by
    rw [map_mul, hqpow n, map_intCast]
    change (HahnSeries.C (((PowerSeries.coeff n f : ℤ) : K)) *
      HahnSeries.single ((n * L : ℕ) : ℤ) (1 : K)).coeff k = _
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  apply ev.injective
  ext k
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _)
  let m := max M (k.natAbs + 1)
  have hdist : ‖(∑ n ∈ Finset.range m, ((PowerSeries.coeff n f : ℤ) : LaurentField K) * q ^ n) -
      evalIntSeries q hq f‖ < (2 : ℝ) ^ (-k) := by
    simpa only [dist_eq_norm] using hM m (le_max_left _ _)
  rw [← laurentField_coeff_eq_of_norm_sub_lt hdist, map_sum, HahnSeries.coeff_sum]
  dsimp only [ev] at hterm
  simp_rw [hterm]
  cases k with
  | negSucc j =>
    rw [equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero j)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [ite_eq_right_iff]
    intro h
    omega
  | ofNat j =>
    rw [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat, Int.coe_castRingHom,
      PowerSeries.coeff_expand]
    by_cases hdvd : L ∣ j
    · obtain ⟨r, rfl⟩ := hdvd
      have hrm : r ∈ Finset.range m := by
        refine Finset.mem_range.mpr ?_
        have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
        have : r ≤ L * r := Nat.le_mul_of_pos_left r hL1
        have : L * r < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        omega
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left r (NeZero.pos L)]
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_cast; ring) h]
      · intro n _ hnr
        rw [ite_eq_right_iff]
        intro heq
        have heq' : L * r = n * L := by exact_mod_cast heq
        exact absurd (Nat.eq_of_mul_eq_mul_left (NeZero.pos L) (by linarith)) hnr
      · intro hr
        exact absurd hrm hr
    · simp only [hdvd, ↓reduceIte, Int.cast_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [ite_eq_right_iff]
      intro heq
      have heq' : j = n * L := by exact_mod_cast heq
      exact absurd ⟨n, by linarith⟩ hdvd

/-- For any integral domain `A` with fraction field `K`, `A⟦X⟧` is integrally closed in
`Localization.Away (PowerSeries.X : A⟦X⟧)`. -/
theorem mem_range_algebraMap_powerSeries_of_isIntegral_locAwayX {A : Type*} [CommRing A]
    [Algebra A K] [IsFractionRing A K]
    {z : Localization.Away (PowerSeries.X : A⟦X⟧)}
    (hz : IsIntegral A⟦X⟧ z) :
    z ∈ Set.range (algebraMap A⟦X⟧ (Localization.Away (PowerSeries.X : A⟦X⟧))) := by
  obtain ⟨⟨f, ⟨_, m, rfl⟩⟩, hzm⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : A⟦X⟧)) z
  let ι : A →+* K := algebraMap A K
  have hι : Function.Injective ι := IsFractionRing.injective A K
  let φ : Localization.Away (PowerSeries.X : A⟦X⟧) →+* LaurentSeries K :=
    (WithAbs.equiv (laurentAbsVal K)).toRingHom.comp (locPowerSeriesToLaurentField ι)
  let ψ : A⟦X⟧ →+* K⟦X⟧ := PowerSeries.map ι
  have hφ_alg (g : A⟦X⟧) : φ (algebraMap A⟦X⟧ _ g) = (ψ g : LaurentSeries K) := by
    change WithAbs.equiv (laurentAbsVal K)
      (locPowerSeriesToLaurentField ι (algebraMap A⟦X⟧ _ g)) = _
    rw [locPowerSeriesToLaurentField_algebraMap]
    simp [powerSeriesToLaurentField, ψ]
  have hzK : IsIntegral K⟦X⟧ (φ z) := by
    obtain ⟨P, hPm, hPz⟩ := hz
    refine ⟨P.map ψ, hPm.map ψ, ?_⟩
    have h0 := congrArg φ hPz
    rw [map_zero] at h0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap K⟦X⟧ (LaurentSeries K)).comp ψ =
        φ.comp (algebraMap A⟦X⟧ (Localization.Away (PowerSeries.X : A⟦X⟧))) :=
      RingHom.ext fun g ↦ (hφ_alg g).symm
    rw [hcomp, ← Polynomial.hom_eval₂]
    exact h0
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzK
  have hmul : φ z * (ψ (PowerSeries.X ^ m) : LaurentSeries K) = (ψ f : LaurentSeries K) := by
    have h1 := congrArg φ hzm
    rwa [map_mul, hφ_alg, hφ_alg] at h1
  have hfm : ∀ k < m, PowerSeries.coeff k f = 0 := by
    intro k hk
    apply hι
    have hcoeff := congrArg (fun s : LaurentSeries K ↦ s.coeff (k : ℤ)) hmul
    rw [← hp] at hcoeff
    have halg_p : algebraMap K⟦X⟧ (LaurentSeries K) p = (p : LaurentSeries K) := rfl
    rw [halg_p, ← map_mul (HahnSeries.ofPowerSeries ℤ K), LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, map_pow, PowerSeries.map_X, PowerSeries.coeff_mul_X_pow',
      ite_eq_right_iff.mpr (fun h ↦ absurd hk (not_lt.mpr h)), PowerSeries.coeff_map] at hcoeff
    exact hcoeff.symm.trans (map_zero ι).symm
  let q : A⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + m) f
  have hfq : q * PowerSeries.X ^ m = f := by
    ext n
    rw [PowerSeries.coeff_mul_X_pow']
    split_ifs with hnm
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hnm]
    · exact (hfm n (not_le.mp hnm)).symm
  refine ⟨q, ?_⟩
  apply locPowerSeriesToLaurentField_injective hι
  apply (WithAbs.equiv (laurentAbsVal K)).injective
  have hXne : (ψ (PowerSeries.X ^ m) : LaurentSeries K) ≠ 0 := by
    rw [map_pow, PowerSeries.map_X, map_pow (HahnSeries.ofPowerSeries ℤ K)]
    refine pow_ne_zero m fun h0 ↦ ?_
    have h1 := congrArg (fun s : LaurentSeries K ↦ s.coeff (1 : ℕ)) h0
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_X] at h1
    simp at h1
  change φ (algebraMap A⟦X⟧ _ q) = φ z
  apply mul_right_cancel₀ hXne
  rw [hmul, hφ_alg, ← map_mul (HahnSeries.ofPowerSeries ℤ K), ← map_mul ψ, hfq]

end LaurentFieldSection

/-! ### 2. Universal Automorphisms of Tate-Form Weierstrass Curves -/

section TateCurveAutomorphisms

/-- In every field `Ω` (of arbitrary characteristic, including `2` and `3`), any Weierstrass
variable change fixing `W` with `a₁ = 1`, `a₂ = 0`, `a₃ = 0`, `c₄ ≠ 0`, `c₆ ≠ 0` is either `1`
or `W.negVariableChange`. -/
theorem variableChange_eq_one_or_neg_of_tateForm {Ω : Type*} [Field Ω] {W : WeierstrassCurve Ω}
    (ha₁ : W.a₁ = 1) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (hc₄ : W.c₄ ≠ 0) (hc₆ : W.c₆ ≠ 0)
    {C : WeierstrassCurve.VariableChange Ω} (hC : C • W = W) :
    C = 1 ∨ C = W.negVariableChange := by
  rcases C with ⟨u, r, s, t⟩
  have huinv : (u : Ω) * ((u⁻¹ : Ωˣ) : Ω) = 1 := by
    rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero]
  have hu4 : (u : Ω) ^ 4 = 1 := by
    have h := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at h
    dsimp only at h
    have h1 : (u : Ω) ^ 4 * (((u⁻¹ : Ωˣ) : Ω) ^ 4 * W.c₄) = (u : Ω) ^ 4 * W.c₄ := congrArg _ h
    rw [← mul_assoc, ← mul_pow, huinv, one_pow, one_mul] at h1
    exact mul_right_cancel₀ hc₄ (by simpa [one_mul] using h1.symm)
  have hu6 : (u : Ω) ^ 6 = 1 := by
    have h := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at h
    dsimp only at h
    have h1 : (u : Ω) ^ 6 * (((u⁻¹ : Ωˣ) : Ω) ^ 6 * W.c₆) = (u : Ω) ^ 6 * W.c₆ := congrArg _ h
    rw [← mul_assoc, ← mul_pow, huinv, one_pow, one_mul] at h1
    exact mul_right_cancel₀ hc₆ (by simpa [one_mul] using h1.symm)
  have hu2 : (u : Ω) ^ 2 = 1 := by
    have : (u : Ω) ^ 4 * (u : Ω) ^ 2 = 1 := by rw [← pow_add]; exact hu6
    rwa [hu4, one_mul] at this
  have hu_pm : (u : Ω) = 1 ∨ (u : Ω) = -1 := sq_eq_one_iff.mp hu2
  have ha1_eq : (u : Ω) = 1 + 2 * s := by
    have h := congrArg WeierstrassCurve.a₁ hC
    rw [WeierstrassCurve.variableChange_a₁, ha₁] at h
    dsimp only at h
    have h1 := congrArg ((u : Ω) * ·) h
    rw [← mul_assoc, huinv, one_mul, mul_one] at h1
    exact h1.symm
  have ha2_eq : 3 * r = s ^ 2 + s := by
    have h := congrArg WeierstrassCurve.a₂ hC
    rw [WeierstrassCurve.variableChange_a₂, ha₁, ha₂] at h
    dsimp only at h
    have h1 := congrArg ((u : Ω) ^ 2 * ·) h
    rw [← mul_assoc, ← mul_pow, huinv, one_pow, one_mul, mul_zero] at h1
    linear_combination h1
  have ha3_eq : r + 2 * t = 0 := by
    have h := congrArg WeierstrassCurve.a₃ hC
    rw [WeierstrassCurve.variableChange_a₃, ha₁, ha₃] at h
    dsimp only at h
    have h1 := congrArg ((u : Ω) ^ 3 * ·) h
    rw [← mul_assoc, ← mul_pow, huinv, one_pow, one_mul, mul_zero] at h1
    linear_combination h1
  have ha4_eq : 3 * r ^ 2 - r * s - t - 2 * s * t = 0 := by
    have h := congrArg WeierstrassCurve.a₄ hC
    rw [WeierstrassCurve.variableChange_a₄, ha₁, ha₂, ha₃] at h
    dsimp only at h
    have h1 := congrArg ((u : Ω) ^ 4 * ·) h
    rw [← mul_assoc, ← mul_pow, huinv, one_pow, one_mul, hu4, one_mul] at h1
    linear_combination h1
  by_cases h2 : (2 : Ω) = 0
  · have hr0 : r = 0 := by linear_combination ha3_eq - t * h2
    have hu1 : (u : Ω) = 1 := by linear_combination ha1_eq + s * h2
    have ht0 : t = 0 := by linear_combination -ha4_eq + (3 * r - s) * hr0 - s * t * h2
    have hs_prod : s * (s + 1) = 0 := by linear_combination -ha2_eq + 3 * hr0
    rcases mul_eq_zero.mp hs_prod with rfl | hs1
    · left
      exact WeierstrassCurve.VariableChange.ext (Units.ext hu1) hr0 rfl ht0
    · right
      have hsneg : s = -1 := eq_neg_of_add_eq_zero_left hs1
      have hneg1 : (u : Ω) = -1 := by linear_combination hu1 + h2
      refine WeierstrassCurve.VariableChange.ext (Units.ext ?_) ?_ ?_ ?_
      · rw [WeierstrassCurve.negVariableChange_u]; simpa using hneg1
      · rw [WeierstrassCurve.negVariableChange_r]; exact hr0
      · rw [WeierstrassCurve.negVariableChange_s, ha₁]; exact hsneg
      · rw [WeierstrassCurve.negVariableChange_t, ha₃, neg_zero]; exact ht0
  · rcases hu_pm with hu1 | huneg
    · have hs0 : s = 0 := by
        have : (2 : Ω) * s = 0 := by linear_combination -ha1_eq + hu1
        exact (mul_eq_zero.mp this).resolve_left h2
      have h3r : 3 * r = 0 := by linear_combination ha2_eq + (s + 1) * hs0
      have ht0 : t = 0 := by linear_combination -ha4_eq + r * h3r - (r + 2 * t) * hs0
      have hr0 : r = 0 := by linear_combination ha3_eq - 2 * ht0
      left
      exact WeierstrassCurve.VariableChange.ext (Units.ext hu1) hr0 hs0 ht0
    · have hs1 : s + 1 = 0 := by
        have : (2 : Ω) * (s + 1) = 0 := by linear_combination -ha1_eq + huneg
        exact (mul_eq_zero.mp this).resolve_left h2
      have hsneg : s = -1 := eq_neg_of_add_eq_zero_left hs1
      have h3r : 3 * r = 0 := by linear_combination ha2_eq + s * hs1
      have hrt : r + t = 0 := by linear_combination ha4_eq - r * h3r + (r + 2 * t) * hs1
      have ht0 : t = 0 := by linear_combination ha3_eq - hrt
      have hr0 : r = 0 := by linear_combination hrt - ht0
      right
      refine WeierstrassCurve.VariableChange.ext (Units.ext ?_) ?_ ?_ ?_
      · rw [WeierstrassCurve.negVariableChange_u]; simpa using huneg
      · rw [WeierstrassCurve.negVariableChange_r]; exact hr0
      · rw [WeierstrassCurve.negVariableChange_s, ha₁]; exact hsneg
      · rw [WeierstrassCurve.negVariableChange_t, ha₃, neg_zero]; exact ht0

/-- Elliptic-curve moduli object associated to a Weierstrass curve over a ring homomorphism. -/
noncomputable abbrev weierstrassEllObj {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve S) [W.IsElliptic] : EllObj (Spec (.of R)) where
  base := Spec (.of S)
  structureMap := Spec.map (CommRingCat.ofHom φ)
  curve := W.toEllipticCurveGeom

/-- Two affine `Ω`-points `(W, P₁)` and `(W, P₂)` of a Tate-form elliptic curve
(`a₁ = 1, a₂ = 0, a₃ = 0`, `c₄ ≠ 0, c₆ ≠ 0`) with `P₂ ≠ P₁` and `P₂ ≠ -P₁` classify distinct
`Ω`-points of `Y₁(L)`. -/
theorem base_ne_of_tateForm_affinePoints_ne_pm {R Ω : Type} [CommRing R] [Field Ω] {L : ℕ}
    [NeZero L] (φ : R →+* Ω) (W : WeierstrassCurve Ω) [W.IsElliptic]
    (ha₁ : W.a₁ = 1) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (hc₄ : W.c₄ ≠ 0) (hc₆ : W.c₆ ≠ 0)
    {x₁ y₁ x₂ y₂ : Ω} (heq₁ : W.toAffine.Equation x₁ y₁) (heq₂ : W.toAffine.Equation x₂ y₂)
    (k₁ k₂ : weierstrassEllObj φ W ⟶ EllObj.yOne (Spec (.of R)) L)
    (hP₁ : (EllipticCurveGeom.pointsPullback k₁.isPullback k₁.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫ (W.toEllipticCurveGeomIso).hom =
      W.projModelAffinePoint heq₁)
    (hP₂ : (EllipticCurveGeom.pointsPullback k₂.isPullback k₂.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫ (W.toEllipticCurveGeomIso).hom =
      W.projModelAffinePoint heq₂)
    (hne₁ : W.projModelAffinePoint heq₁ ≠ W.projModelAffinePoint heq₂)
    (hne₂ : W.projModelAffinePoint heq₁ ≫ W.projModelNeg ≠ W.projModelAffinePoint heq₂) :
    k₁.base ≠ k₂.base := by
  intro hbase
  let e : W.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier :=
    k₁.isPullback.isoIsPullback _ _ (hbase ▸ k₂.isPullback)
  have he_str : e.hom ≫ W.toEllipticCurveGeom.structureMap =
      W.toEllipticCurveGeom.structureMap :=
    k₁.isPullback.isoIsPullback_hom_snd _ _ (hbase ▸ k₂.isPullback)
  have he_tot : e.hom ≫ k₂.total = k₁.total :=
    k₁.isPullback.isoIsPullback_hom_fst _ _ (hbase ▸ k₂.isPullback)
  have he_zero : W.toEllipticCurveGeom.zero ≫ e.hom = W.toEllipticCurveGeom.zero := by
    apply k₂.isPullback.hom_ext
    · rw [Category.assoc, he_tot, k₁.zero_total, hbase, k₂.zero_total]
    · rw [Category.assoc, he_str, EllipticCurveGeom.zero_comp]
  let P₁ := EllipticCurveGeom.pointsPullback k₁.isPullback k₁.zero_total
    (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
  let P₂ := EllipticCurveGeom.pointsPullback k₂.isPullback k₂.zero_total
    (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
  have he_P : P₁.left ≫ e.hom = P₂.left := by
    have h1 := EllipticCurveGeom.pointsPullback_left_comp k₁.isPullback k₁.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
    have h2 := EllipticCurveGeom.pointsPullback_left_comp k₂.isPullback k₂.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
    apply k₂.isPullback.hom_ext
    · rw [Category.assoc, he_tot, h1, hbase, ← h2]
    · rw [Category.assoc, he_str, EllipticCurveGeom.left_comp_structureMap,
        EllipticCurveGeom.left_comp_structureMap]
  let eW : W.projModel ≅ W.projModel :=
    (W.toEllipticCurveGeomIso).symm ≪≫ e ≪≫ W.toEllipticCurveGeomIso
  have heW_str : eW.hom ≫ W.projModelOver = W.projModelOver := by
    simp only [eW, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      W.toEllipticCurveGeomIso_hom_projModelOver]
    rw [he_str, ← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have heW_zero : W.projModelZero ≫ eW.hom = W.projModelZero := by
    have hz : W.projModelZero ≫ (W.toEllipticCurveGeomIso).inv = W.toEllipticCurveGeom.zero := by
      rw [← W.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [eW, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc W.projModelZero, hz, ← Category.assoc W.toEllipticCurveGeom.zero, he_zero,
      W.zero_toEllipticCurveGeomIso_hom]
  have heW_P : W.projModelAffinePoint heq₁ ≫ eW.hom = W.projModelAffinePoint heq₂ := by
    rw [← hP₁, ← hP₂]
    simp only [eW, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc P₁.left e.hom, he_P]
  obtain ⟨C, hCW, heWC⟩ :=
    (W.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom eW heW_str heW_zero).exists
  rcases variableChange_eq_one_or_neg_of_tateForm ha₁ ha₂ ha₃ hc₄ hc₆ hCW with rfl | rfl
  · have hid : eW.hom = 𝟙 W.projModel := by
      simpa [WeierstrassCurve.projModelVariableChangeIso_one] using heWC
    rw [hid, Category.comp_id] at heW_P
    exact hne₁ heW_P
  · rw [heWC, WeierstrassCurve.projModelAffinePoint_eqToHom_assoc _ hCW.symm,
      WeierstrassCurve.projModelAffinePoint_projModelVariableChangeIso_hom] at heW_P
    apply hne₂
    rw [WeierstrassCurve.projModelAffinePoint_projModelNeg]
    convert heW_P using 1
    rw [WeierstrassCurve.projModelAffinePoint_inj]
    refine ⟨by simp, ?_⟩
    simp only [WeierstrassCurve.negVariableChange_u, WeierstrassCurve.negVariableChange_s,
      WeierstrassCurve.negVariableChange_t, WeierstrassCurve.Affine.negY]
    push_cast
    ring

end TateCurveAutomorphisms

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
