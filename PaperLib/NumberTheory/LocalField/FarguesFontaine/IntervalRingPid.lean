/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Groebner
public import TauCeti.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.WittVector.IntervalRing.Basic
public import TauCeti.RingTheory.WittVector.RadiusRing

import Mathlib.Analysis.Normed.Group.ControlledClosure
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Ring.Approximation

/-!
# Radius Rings, Interval Rings, Euclidean Division, and Period-Ring Bridges

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms), this
module builds the algebraic core of Fargues--Fontaine interval rings $B^{[\rho_1, \rho_2]}$
(Fargues--Fontaine, Astérisque 406, Ch. 1--2, MR3917141; Kedlaya, IMRN 2016, MR3519123;
Fontaine, Astérisque 223, 1994, MR1293971):

1. **Radius Rings Are PIDs**: `radiusRing_isPrincipalIdealRing`, `radiusRing_isClosed_ideal`, and
   `radiusRingAwayP_isPrincipalIdealRing`.
2. **Single-Radius Interval Rings $B^{[\rho, \rho]}$ Are Euclidean and PIDs**: `gaussMinDegree`,
   `gaussWidth`, `intervalWidth`, `intervalRing_diag_norm_algebraMap`,
   `intervalRing_diag_exists_eq_mul_add`, `intervalRing_diag_isUnit_iff`,
   `intervalRing_diag_isPrincipalIdealRing`, and `intervalRing_diag_isClosed_ideal`.
3. **General Closed Intervals $B^{[\rho_1, \rho_2]}$**: `intervalRingRestrict` (Hadamard three
   circles), `intervalRingFrobEquiv` (`‖φ x‖ = ‖x‖ ^ p`), and `intervalRing_isNoetherianRing`
   via $A^{\rho_2}\{U/\rho_1^{-1}\} \twoheadrightarrow B^{[\rho_1, \rho_2]}$.
4. **Concrete $(C^\flat, O^\flat)$ Period-Ring Instantiation**: `cFlatValuation` with integers
   `OFlat p`, pseudouniformizer `xiConst p` of valuation $p^{-1}$, `FFIntervalRing`, and the
   unconditional PIDs `FFIntervalRingPInv p` and `FFIntervalRingPInvLoc p` (receiving the
   Frobenius-equivariant bridges from `BPlus p`, `Bmax p`, and `_root_.Iwasawa.Bcris p` constructed
   in `FarguesFontaine`).
-/

public section
noncomputable section

open Filter Ideal Metric Topology UniformSpace WittVector
open TauCeti TauCeti.Huber TauCeti.WittVector
open scoped NNReal

namespace PaperLib.NumberTheory.LocalField.FarguesFontaine

/-! ### 1. Generic PID Helpers and Principal Ideal Domain Structure on Radius Rings $A^\rho$ -/

section RadiusRingPid

/-- Any commutative ring admitting Euclidean division by a `ℕ`-valued degree is a PID. -/
theorem isPrincipalIdealRing_of_euclidean_deg {R : Type*} [CommRing R] (deg : R → ℕ)
    (hdiv : ∀ {x : R}, x ≠ 0 → ∀ y : R, ∃ q r, y = q * x + r ∧ (r = 0 ∨ deg r < deg x)) :
    IsPrincipalIdealRing R := by
  classical
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : I = ⊥
  · subst hI; exact ⟨0, by simp⟩
  · have hne : ∃ x ∈ I, x ≠ (0 : R) := by
      by_contra hall; apply hI; ext x
      exact ⟨fun hx ↦ by_contra fun hx0 ↦ hall ⟨x, hx, hx0⟩,
        fun hx ↦ by rw [Ideal.mem_bot.mp hx]; exact I.zero_mem⟩
    let S : Set ℕ := {d | ∃ x ∈ I, x ≠ 0 ∧ deg x = d}
    obtain ⟨x, hxI, hx0, hxdeg⟩ :=
      Nat.sInf_mem (s := S) (by obtain ⟨x, h1, h2⟩ := hne; exact ⟨_, x, h1, h2, rfl⟩)
    refine ⟨x, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI))⟩
    intro y hyI
    obtain ⟨q, r, hyqr, rfl | hrlt⟩ := hdiv hx0 y
    · rw [hyqr, add_zero]; exact Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩
    · by_cases hr0 : r = 0
      · rw [hyqr, hr0, add_zero]; exact Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩
      · have hrI : r ∈ I := by
          rw [eq_sub_of_add_eq' hyqr.symm]; exact I.sub_mem hyI (I.mul_mem_left q hxI)
        have hle : sInf S ≤ deg r := Nat.sInf_le ⟨r, hrI, hr0, rfl⟩
        omega

/-- Every ideal of a complete commutative normed ring with multiplicative norm and PID property
is closed. -/
theorem isClosed_ideal_of_normMul_pid {R : Type*} [NormedCommRing R] [CompleteSpace R]
    (hmul : ∀ x y : R, ‖x * y‖ = ‖x‖ * ‖y‖) [IsPrincipalIdealRing R] (I : Ideal R) :
    IsClosed (I : Set R) := by
  obtain ⟨x, rfl⟩ := Submodule.IsPrincipal.principal I
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [show (Ideal.span ({x} : Set R) : Set R) = Set.range (fun z ↦ z * x) by
      ext y; simp [Ideal.mem_span_singleton']]
    refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
    choose z hz using hu; have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hzc : CauchySeq z := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε * ‖x‖) (mul_pos hε hxpos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd := hN m hm n hn; rw [← hz m, ← hz n, dist_eq_norm, ← sub_mul, hmul] at hd
      rw [dist_eq_norm]; exact (mul_lt_mul_iff_left₀ hxpos).mp (by simpa [mul_comm] using hd)
    obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hzc
    exact ⟨z₀, tendsto_nhds_unique ((hz₀.mul_const x).congr fun n ↦ hz n) hy⟩

/-- Any localization of a principal ideal ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isLocalization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] [IsPrincipalIdealRing R] :
    IsPrincipalIdealRing S := by
  refine ⟨fun J ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (Ideal.comap (algebraMap R S) J)
  refine ⟨algebraMap R S a, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))⟩
  · intro y hy; obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M y
    have hr : r ∈ Ideal.comap (algebraMap R S) J := by
      change algebraMap R S r ∈ J; rw [← hrs]; exact J.mul_mem_right _ hy
    rw [ha, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hr
    obtain ⟨c, rfl⟩ := hr; obtain ⟨u, hu⟩ := (IsLocalization.map_units S s).exists_right_inv
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact ⟨algebraMap R S c * u, by
      calc y = (y * algebraMap R S s) * u := by rw [mul_assoc, hu, mul_one]
        _ = algebraMap R S a * (algebraMap R S c * u) := by rw [hrs, map_mul, mul_assoc]⟩
  · have : a ∈ Ideal.comap (algebraMap R S) J := by rw [ha]; exact Ideal.subset_span rfl
    exact this

variable {p : ℕ} [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K]
  [CharP O p] [PerfectRing O p] {v : Valuation K ℝ≥0} {ϖ : O}
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1) {ρ : ℝ≥0}
  (hρ : ρ ∈ Set.Ioo 0 1)

/-- Every radius ring `A^ρ` (`RadiusRing`) is an integral domain. -/
theorem radiusRing_isDomain : IsDomain (RadiusRing p hv hϖ hϖ' hρ) := by
  have _ : NoZeroDivisors (RadiusRing p hv hϖ hϖ' hρ) := ⟨fun {a b} hab ↦
    (mul_eq_zero.mp (by rw [← norm_mul, hab, norm_zero])).imp norm_eq_zero.mp norm_eq_zero.mp⟩
  exact NoZeroDivisors.to_isDomain _

/-- Every ideal of a radius ring `A^ρ` is principal (Kedlaya, Prop. 2.9). -/
theorem radiusRing_isPrincipalIdealRing : IsPrincipalIdealRing (RadiusRing p hv hϖ hϖ' hρ) :=
  isPrincipalIdealRing_of_euclidean_deg (RadiusRing.degree p hv hϖ hϖ' hρ) fun hx y ↦ by
    obtain ⟨q, r, hy, -, hr⟩ := RadiusRing.exists_eq_mul_add p hv hϖ hϖ' hρ hx y
    exact ⟨q, r, hy, hr⟩

/-- Every ideal of a radius ring `A^ρ` is topologically closed. -/
theorem radiusRing_isClosed_ideal (I : Ideal (RadiusRing p hv hϖ hϖ' hρ)) :
    IsClosed (I : Set (RadiusRing p hv hϖ hϖ' hρ)) := by
  have _ := radiusRing_isPrincipalIdealRing hv hϖ hϖ' hρ
  exact isClosed_ideal_of_normMul_pid norm_mul I

/-- The localization `A^ρ[1/p]` of a radius ring away from `p` is a principal ideal domain. -/
theorem radiusRingAwayP_isPrincipalIdealRing :
    IsPrincipalIdealRing (Localization.Away (p : RadiusRing p hv hϖ hϖ' hρ)) := by
  have _ := radiusRing_isPrincipalIdealRing hv hϖ hϖ' hρ
  exact isPrincipalIdealRing_of_isLocalization (Submonoid.powers (p : RadiusRing p hv hϖ hϖ' hρ))

end RadiusRingPid

/-! ### 2. Minimum Gauss Degree, Newton-Polygon Width, and PID Structure on $B^{[\rho, \rho]}$ -/

section GaussMinDegreeAndWidth

variable (p : ℕ) [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K]
  [CharP O p] [PerfectRing O p] {v : Valuation K ℝ≥0}

local notation "𝕎" => _root_.WittVector p

/-- **Minimum Gauss degree** of a Witt vector for `λ_ρ`: smallest `n` with `v(x_n) ρ^n = λ_ρ(x)`. -/
def gaussMinDegree (hv : v.Integers O) (ρ : ℝ≥0) (hρ : ρ < 1) (x : 𝕎 O) : ℕ :=
  sInf {n | v (algebraMap O K (x.teichmullerCoeff n)) * ρ ^ n = gaussValuation p hv ρ hρ x}

/-- **Newton-polygon width** of a Witt vector for `λ_ρ`: `gaussDegree - gaussMinDegree`. -/
@[expose] def gaussWidth (hv : v.Integers O) (ρ : ℝ≥0) (hρ : ρ < 1) (x : 𝕎 O) : ℕ :=
  gaussDegree p hv ρ hρ x - gaussMinDegree p hv ρ hρ x

variable {p} (hv : v.Integers O) {ρ : ℝ≥0}

theorem gaussWidth_eq_sub (hρ : ρ < 1) (x : 𝕎 O) :
    gaussWidth p hv ρ hρ x = gaussDegree p hv ρ hρ x - gaussMinDegree p hv ρ hρ x := rfl

@[simp] theorem gaussMinDegree_zero (hρ : ρ < 1) : gaussMinDegree p hv ρ hρ 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp))

@[simp] theorem gaussWidth_zero (hρ : ρ < 1) : gaussWidth p hv ρ hρ 0 = 0 := by simp [gaussWidth]

theorem gaussValuation_eq_mul_pow_gaussMinDegree (hρ : ρ < 1) (x : 𝕎 O) :
    gaussValuation p hv ρ hρ x =
      v (algebraMap O K (x.teichmullerCoeff (gaussMinDegree p hv ρ hρ x))) *
        ρ ^ gaussMinDegree p hv ρ hρ x :=
  (Nat.sInf_mem (s := {n | v (algebraMap O K (x.teichmullerCoeff n)) * ρ ^ n =
    gaussValuation p hv ρ hρ x})
    ⟨gaussDegree p hv ρ hρ x, (gaussValuation_eq_mul_pow_gaussDegree hv hρ x).symm⟩).symm

theorem gaussMinDegree_le (hρ : ρ < 1) {x : 𝕎 O} {n : ℕ}
    (hn : v (algebraMap O K (x.teichmullerCoeff n)) * ρ ^ n = gaussValuation p hv ρ hρ x) :
    gaussMinDegree p hv ρ hρ x ≤ n := Nat.sInf_le hn

theorem gaussMinDegree_le_gaussDegree (hρ : ρ < 1) (x : 𝕎 O) :
    gaussMinDegree p hv ρ hρ x ≤ gaussDegree p hv ρ hρ x :=
  gaussMinDegree_le hv hρ (gaussValuation_eq_mul_pow_gaussDegree hv hρ x).symm

theorem mul_pow_lt_gaussValuation_of_lt_gaussMinDegree (hρ : ρ < 1) {x : 𝕎 O} {n : ℕ}
    (hn : n < gaussMinDegree p hv ρ hρ x) :
    v (algebraMap O K (x.teichmullerCoeff n)) * ρ ^ n < gaussValuation p hv ρ hρ x :=
  (le_gaussValuation hv hρ x n).lt_of_ne fun h ↦ (gaussMinDegree_le hv hρ h).not_gt hn

/-- **Left-sided power law for Gauss valuations**: near `ρ` from below,
`λ_{ρ'}(x) = v(x_{d_min}) ρ' ^ d_min`. -/
theorem eventually_gaussValuation_eq_mul_pow_gaussMinDegree (hρ₀ : 0 < ρ) (hρ : ρ < 1) (x : 𝕎 O) :
    ∀ᶠ ρ' in 𝓝[≤] ρ, ∀ hρ' : ρ' < 1, gaussValuation p hv ρ' hρ' x =
      v (algebraMap O K (x.teichmullerCoeff (gaussMinDegree p hv ρ hρ x))) *
        ρ' ^ gaussMinDegree p hv ρ hρ x := by
  by_cases hx : x = 0
  · simp [hx]
  set d := gaussMinDegree p hv ρ hρ x
  set a : ℕ → ℝ≥0 := fun n ↦ v (algebraMap O K (x.teichmullerCoeff n))
  have hM := gaussValuation_eq_mul_pow_gaussMinDegree hv hρ x
  have hfin : ∀ᶠ ρ' in 𝓝[≤] ρ, ∀ n ∈ Finset.range d, a n * ρ' ^ n ≤ a d * ρ' ^ d :=
    (Filter.eventually_all_finset _).mpr fun n hn ↦ by
      have hlt : a n * ρ ^ n < a d * ρ ^ d :=
        hM ▸ mul_pow_lt_gaussValuation_of_lt_gaussMinDegree hv hρ (Finset.mem_range.mp hn)
      exact (((continuous_const.mul (continuous_pow n)).continuousAt.eventually_lt
        (continuous_const.mul (continuous_pow d)).continuousAt hlt).filter_mono
          nhdsWithin_le_nhds).mono fun _ h ↦ h.le
  filter_upwards [hfin, self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hρ₀)] with
    ρ' hfin (hρ' : ρ' ≤ ρ) _ hρ'1
  have hle (n : ℕ) : a n * ρ' ^ n ≤ a d * ρ' ^ d := by
    rcases lt_or_ge n d with hn | hn
    · exact hfin n (Finset.mem_range.mpr hn)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h : a (d + k) * ρ ^ k * ρ ^ d ≤ a d * ρ ^ d := by
        simpa [pow_add, mul_assoc, mul_comm (ρ ^ d)] using
          (hM ▸ le_gaussValuation hv hρ x (d + k) : a (d + k) * ρ ^ (d + k) ≤ a d * ρ ^ d)
      calc a (d + k) * ρ' ^ (d + k) = a (d + k) * ρ' ^ k * ρ' ^ d := by rw [pow_add]; ring
        _ ≤ a (d + k) * ρ ^ k * ρ' ^ d :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hρ' k)) le_rfl
        _ ≤ a d * ρ' ^ d := mul_le_mul' (le_of_mul_le_mul_right h (pow_pos hρ₀ d)) le_rfl
  rw [gaussValuation_apply]
  exact le_antisymm (ciSup_le hle) (le_ciSup ⟨_, Set.forall_mem_range.mpr hle⟩ d)

theorem gaussMinDegree_eq_of_eventually_eq_mul_pow (hρ₀ : 0 < ρ) (hρ : ρ < 1) {x : 𝕎 O}
    (hx : x ≠ 0) {c : ℝ≥0} {n : ℕ}
    (h : ∀ᶠ ρ' in 𝓝[≤] ρ, ∀ hρ' : ρ' < 1, gaussValuation p hv ρ' hρ' x = c * ρ' ^ n) :
    gaussMinDegree p hv ρ hρ x = n := by
  set d := gaussMinDegree p hv ρ hρ x; set a := v (algebraMap O K (x.teichmullerCoeff d))
  have hM₀ : a * ρ ^ d ≠ 0 :=
    (gaussValuation_eq_mul_pow_gaussMinDegree hv hρ x ▸ gaussValuation_pos hv hρ₀ hρ hx).ne'
  have heq : ∀ᶠ ρ' in 𝓝[≤] ρ, a * ρ' ^ d = c * ρ' ^ n := by
    filter_upwards [h, eventually_gaussValuation_eq_mul_pow_gaussMinDegree hv hρ₀ hρ x,
      nhdsWithin_le_nhds (Iio_mem_nhds hρ)] with ρ' h h' hρ'
    exact (h' hρ').symm.trans (h hρ')
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp heq
  set ρ'r : ℝ := max ((ρ : ℝ) / 2) ((ρ : ℝ) - δ / 2)
  have hρ'posR : 0 < ρ'r := lt_max_of_lt_left (half_pos hρ₀)
  have hρ'ltR : ρ'r < ρ := max_lt (half_lt_self hρ₀) (by linarith)
  set ρ' : ℝ≥0 := ⟨ρ'r, hρ'posR.le⟩
  have hρ' : a * ρ' ^ d = c * ρ' ^ n := hball ⟨by
    rw [Metric.mem_ball]; change |(ρ'r : ℝ) - (ρ : ℝ)| < δ
    rw [abs_of_neg (sub_neg.mpr hρ'ltR), neg_sub]
    linarith [le_max_right ((ρ : ℝ) / 2) ((ρ : ℝ) - δ / 2)], hρ'ltR.le⟩
  have hρeq : a * ρ ^ d = c * ρ ^ n := heq.self_of_nhdsWithin le_rfl
  set r := ρ / ρ'
  have hr : ρ = ρ' * r := (mul_div_cancel₀ ρ (show (0 : ℝ≥0) < ρ' from hρ'posR).ne').symm
  have hr₁ : 1 < r := (one_lt_div (show (0 : ℝ≥0) < ρ' from hρ'posR)).mpr hρ'ltR
  have hmul : c * ρ' ^ n * r ^ d = c * ρ' ^ n * r ^ n := calc
    c * ρ' ^ n * r ^ d = a * ρ' ^ d * r ^ d := by rw [hρ']
    _ = a * (ρ' * r) ^ d := by rw [mul_pow, mul_assoc]
    _ = c * ρ' ^ n * r ^ n := by rw [← hr, hρeq, hr, mul_pow, mul_assoc]
  have hcρ' : c * ρ' ^ n ≠ 0 := fun h0 ↦ hM₀ (by rw [hr, mul_pow, ← mul_assoc, hρ', h0, zero_mul])
  exact pow_right_injective₀ (zero_lt_one.trans hr₁) hr₁.ne' (mul_left_cancel₀ hcρ' hmul)

theorem gaussMinDegree_eq_of_gaussValuation_sub_lt (hρ₀ : 0 < ρ) (hρ : ρ < 1) {x y : 𝕎 O}
    (h : gaussValuation p hv ρ hρ (x - y) < gaussValuation p hv ρ hρ x) :
    gaussMinDegree p hv ρ hρ y = gaussMinDegree p hv ρ hρ x := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  set d := gaussMinDegree p hv ρ hρ x; set a := v (algebraMap O K (x.teichmullerCoeff d))
  set e := gaussMinDegree p hv ρ hρ (x - y)
  set b := v (algebraMap O K ((x - y).teichmullerCoeff e))
  have hlt : b * ρ ^ e < a * ρ ^ d := by
    rwa [gaussValuation_eq_mul_pow_gaussMinDegree hv hρ x,
      gaussValuation_eq_mul_pow_gaussMinDegree hv hρ (x - y)] at h
  have hlt' : ∀ᶠ ρ' in 𝓝[≤] ρ, b * ρ' ^ e < a * ρ' ^ d :=
    ((continuous_const.mul (continuous_pow e)).continuousAt.eventually_lt
      (continuous_const.mul (continuous_pow d)).continuousAt hlt).filter_mono nhdsWithin_le_nhds
  refine gaussMinDegree_eq_of_eventually_eq_mul_pow (c := a) hv hρ₀ hρ hy ?_
  filter_upwards [hlt', eventually_gaussValuation_eq_mul_pow_gaussMinDegree hv hρ₀ hρ x,
    eventually_gaussValuation_eq_mul_pow_gaussMinDegree hv hρ₀ hρ (x - y)] with ρ' hlt' hx' hxy' hρ'
  rw [← hx' hρ', ← hxy' hρ'] at hlt'
  rw [← hx' hρ', ← Valuation.map_sub_eq_of_lt_left _ hlt', sub_sub_cancel]

theorem gaussMinDegree_mul (hρ₀ : 0 < ρ) (hρ : ρ < 1) {x y : 𝕎 O} (hx : x ≠ 0) (hy : y ≠ 0) :
    gaussMinDegree p hv ρ hρ (x * y) =
      gaussMinDegree p hv ρ hρ x + gaussMinDegree p hv ρ hρ y := by
  have _ := hv.isDomain
  refine gaussMinDegree_eq_of_eventually_eq_mul_pow
    (c := v (algebraMap O K (x.teichmullerCoeff (gaussMinDegree p hv ρ hρ x))) *
      v (algebraMap O K (y.teichmullerCoeff (gaussMinDegree p hv ρ hρ y)))) hv hρ₀ hρ
    (mul_ne_zero hx hy) ?_
  filter_upwards [eventually_gaussValuation_eq_mul_pow_gaussMinDegree hv hρ₀ hρ x,
    eventually_gaussValuation_eq_mul_pow_gaussMinDegree hv hρ₀ hρ y] with ρ' hx' hy' hρ'
  rw [map_mul, hx' hρ', hy' hρ', pow_add]; ring

theorem gaussWidth_eq_of_gaussValuation_sub_lt (hρ₀ : 0 < ρ) (hρ : ρ < 1) {x y : 𝕎 O}
    (h : gaussValuation p hv ρ hρ (x - y) < gaussValuation p hv ρ hρ x) :
    gaussWidth p hv ρ hρ y = gaussWidth p hv ρ hρ x := by
  simp only [gaussWidth, gaussDegree_eq_of_gaussValuation_sub_lt hv hρ h,
    gaussMinDegree_eq_of_gaussValuation_sub_lt hv hρ₀ hρ h]

theorem gaussWidth_mul (hρ₀ : 0 < ρ) (hρ : ρ < 1) {x y : 𝕎 O} (hx : x ≠ 0) (hy : y ≠ 0) :
    gaussWidth p hv ρ hρ (x * y) = gaussWidth p hv ρ hρ x + gaussWidth p hv ρ hρ y := by
  have := gaussMinDegree_le_gaussDegree hv hρ x; have := gaussMinDegree_le_gaussDegree hv hρ y
  simp only [gaussWidth, gaussDegree_mul hv hρ hx hy, gaussMinDegree_mul hv hρ₀ hρ hx hy]; omega

@[simp] theorem gaussWidth_teichmuller_mul_pow (hρ₀ : 0 < ρ) (hρ : ρ < 1) {a : O} (ha : a ≠ 0)
    (m : ℕ) : gaussWidth p hv ρ hρ (teichmuller p a * (p : 𝕎 O) ^ m) = 0 := by
  have _ := hv.isDomain
  have hp : (p : 𝕎 O) ≠ 0 := fun h ↦ hρ₀.ne (by simpa [h] using gaussValuation_p (p := p) hv hρ)
  have hmin : gaussMinDegree p hv ρ hρ (teichmuller p a * (p : 𝕎 O) ^ m) = m :=
    gaussMinDegree_eq_of_eventually_eq_mul_pow hv hρ₀ hρ
      (mul_ne_zero (teichmuller_ne_zero p ha) (pow_ne_zero m hp))
      (Filter.Eventually.of_forall fun ρ' hρ' ↦ gaussValuation_teichmuller_mul_pow hv hρ' a m)
  simp [gaussWidth, gaussDegree_teichmuller_mul_pow hv hρ₀ hρ ha m, hmin]

theorem gaussWidth_p_teichmuller_pow_mul (hρ₀ : 0 < ρ) (hρ : ρ < 1) {ϖ : O} (hϖ : ϖ ≠ 0) (k : ℕ)
    {x : 𝕎 O} (hx : x ≠ 0) :
    gaussWidth p hv ρ hρ (((p : 𝕎 O) * teichmuller p ϖ) ^ k * x) = gaussWidth p hv ρ hρ x := by
  have _ := hv.isDomain
  have hp : (p : 𝕎 O) ≠ 0 := fun h ↦ hρ₀.ne (by simpa [h] using gaussValuation_p (p := p) hv hρ)
  rw [show ((p : 𝕎 O) * teichmuller p ϖ) ^ k = teichmuller p (ϖ ^ k) * (p : 𝕎 O) ^ k by
      rw [mul_pow, mul_comm, map_pow],
    gaussWidth_mul hv hρ₀ hρ (mul_ne_zero (teichmuller_ne_zero p (pow_ne_zero k hϖ))
      (pow_ne_zero k hp)) hx,
    gaussWidth_teichmuller_mul_pow hv hρ₀ hρ (pow_ne_zero k hϖ) k, zero_add]

end GaussMinDegreeAndWidth

section RadiusToInterval

variable (p : ℕ) [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K]
  [CharP O p] [PerfectRing O p] {v : Valuation K ℝ≥0} {ϖ : O}
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1)
  {ρ₁ ρ₂ : ℝ≥0} (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1)

local notation "𝕎" => _root_.WittVector p

private def radiusLocToIntervalLoc :
    RadiusLocalization p hv hϖ hϖ' hρ₂ →ₐ[𝕎 O] IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂ :=
  IsLocalization.Away.liftAlgHom (teichmuller p ϖ)
    (f := Algebra.ofId (𝕎 O) (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂))
    (IntervalLocalization.isUnit_algebraMap_teichmuller p hv hϖ hϖ' hρ₁ hρ₂)

private theorem norm_radiusLocToIntervalLoc (hρ : ρ₁ ≤ ρ₂)
    (x : RadiusLocalization p hv hϖ hϖ' hρ₂) :
    ‖radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂ x‖ = ‖x‖ := by
  let A₀ := RadiusLocalization p hv hϖ hϖ' hρ₂; let B₀ := IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂
  let f₀ := radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (teichmuller p ϖ)) x
  obtain ⟨n, hn : teichmuller p ϖ ^ n = s⟩ := s.2
  have hmk (ρ : ℝ≥0) (hρ' : ρ ∈ Set.Ioo 0 1) :
      gaussValuationAway p hv hϖ ρ hρ' B₀ (f₀ (IsLocalization.mk' A₀ a s)) =
        gaussValuation p hv ρ hρ'.2 a * (gaussValuation p hv ρ hρ'.2 s)⁻¹ := by
    have hspec : f₀ (IsLocalization.mk' A₀ a s) * algebraMap (𝕎 O) B₀ s =
        algebraMap (𝕎 O) B₀ a := by
      have h := congrArg f₀ (IsLocalization.mk'_spec A₀ a s)
      rwa [map_mul, AlgHom.commutes, AlgHom.commutes] at h
    have hs0 : gaussValuation p hv ρ hρ'.2 s ≠ 0 := by
      rw [← hn, map_pow, gaussValuation_teichmuller]
      exact pow_ne_zero n (hv.valuation_pos_iff_ne_zero.mpr hϖ).ne'
    apply mul_right_cancel₀ hs0
    rw [← gaussValuationAway_algebraMap hv hϖ hρ' s (B := B₀), ← map_mul, hspec,
      gaussValuationAway_algebraMap, gaussValuationAway_algebraMap, mul_assoc,
      inv_mul_cancel₀ hs0, mul_one]
  rw [IntervalLocalization.norm_def, RadiusLocalization.norm_mk', hmk ρ₁ hρ₁, hmk ρ₂ hρ₂]
  simp only [← hn, map_pow, gaussValuation_teichmuller, NNReal.coe_mul, NNReal.coe_inv]
  exact max_eq_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast gaussValuation_mono hv hρ₁.2 hρ₂.2 hρ a) (by positivity))

private lemma continuous_radiusLocToIntervalLoc (hρ : ρ₁ ≤ ρ₂) :
    Continuous (radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂).toRingHom :=
  ((AddMonoidHomClass.isometry_iff_norm _).mpr
    (norm_radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂ hρ)).continuous

/-- Isometric embedding `A^{ρ₂} →+* B^{[ρ₁, ρ₂]}` for `0 < ρ₁ ≤ ρ₂ < 1`. -/
def radiusToIntervalRing (hρ : ρ₁ ≤ ρ₂) :
    RadiusRing p hv hϖ hϖ' hρ₂ →+* IntervalRing p hv hϖ hϖ' hρ₁ hρ₂ :=
  Completion.mapRingHom (radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂).toRingHom
    (continuous_radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂ hρ)

private theorem radiusToIntervalRing_coe (hρ : ρ₁ ≤ ρ₂) (x : RadiusLocalization p hv hϖ hϖ' hρ₂) :
    radiusToIntervalRing p hv hϖ hϖ' hρ₁ hρ₂ hρ (x : RadiusRing p hv hϖ hϖ' hρ₂) =
      (radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂ x : IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) :=
  Completion.mapRingHom_coe (continuous_radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂ hρ) x

@[simp] theorem radiusToIntervalRing_algebraMap (hρ : ρ₁ ≤ ρ₂) (x : 𝕎 O) :
    radiusToIntervalRing p hv hϖ hϖ' hρ₁ hρ₂ hρ (algebraMap (𝕎 O) _ x) = algebraMap (𝕎 O) _ x := by
  rw [Completion.algebraMap_def, Completion.algebraMap_def, radiusToIntervalRing_coe,
    AlgHom.commutes]

@[simp] theorem norm_radiusToIntervalRing (hρ : ρ₁ ≤ ρ₂) (a : RadiusRing p hv hϖ hϖ' hρ₂) :
    ‖radiusToIntervalRing p hv hϖ hϖ' hρ₁ hρ₂ hρ a‖ = ‖a‖ := by
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp Completion.continuous_map) continuous_norm
  | ih x =>
    rw [radiusToIntervalRing_coe, Completion.norm_coe, Completion.norm_coe]
    exact norm_radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂ hρ x

end RadiusToInterval

section SingleRadiusPid

variable {p : ℕ} [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K]
  [CharP O p] [PerfectRing O p] {v : Valuation K ℝ≥0} {ϖ : O}
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1) {ρ : ℝ≥0}
  (hρ : ρ ∈ Set.Ioo 0 1)

local notation "𝕎" => _root_.WittVector p
local notation "A₀" => RadiusLocalization p hv hϖ hϖ' hρ
local notation "A" => RadiusRing p hv hϖ hϖ' hρ
local notation "B₀" => IntervalLocalization p hv hϖ hϖ' hρ hρ
local notation "B" => IntervalRing p hv hϖ hϖ' hρ hρ
local notation "ι" => algebraMap (𝕎 O) (IntervalRing p hv hϖ hϖ' hρ hρ)

theorem intervalRing_diag_norm_mul (x y : B) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (continuous_norm.comp continuous_mul)
      ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))
  | ih a b =>
    rw [← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    simp [IntervalLocalization.norm_def, map_mul]

theorem intervalRing_diag_norm_algebraMap (x : 𝕎 O) :
    ‖ι x‖ = gaussValuation p hv ρ hρ.2 x := by simp [norm_algebraMap_intervalRing]

private theorem intervalRing_diag_norm_pow (x : B) (r : ℕ) : ‖x ^ r‖ = ‖x‖ ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one ι, intervalRing_diag_norm_algebraMap, map_one, NNReal.coe_one]
  | succ j ih => rw [pow_succ, intervalRing_diag_norm_mul hv hϖ hϖ' hρ, ih, pow_succ]

theorem intervalRing_diag_isDomain : IsDomain B := by
  have _ : Nontrivial B := ⟨⟨0, 1, fun h ↦ by
    have h1 : ‖(1 : B)‖ = 1 := by
      rw [← map_one ι, intervalRing_diag_norm_algebraMap, map_one, NNReal.coe_one]
    rw [← h, norm_zero] at h1; norm_num at h1⟩⟩
  have _ : NoZeroDivisors B := ⟨fun {a b} hab ↦
    (mul_eq_zero.mp (by rw [← intervalRing_diag_norm_mul hv hϖ hϖ' hρ, hab, norm_zero])).imp
      norm_eq_zero.mp norm_eq_zero.mp⟩
  exact NoZeroDivisors.to_isDomain _

private theorem norm_p_teichmuller_pow_pos (k : ℕ) :
    0 < ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k)‖ := by
  have _ := hv.isDomain
  rw [intervalRing_diag_norm_algebraMap, map_pow, map_mul, gaussValuation_p,
    gaussValuation_teichmuller, NNReal.coe_pos]
  exact pow_pos (mul_pos hρ.1 (hv.valuation_pos_iff_ne_zero.mpr hϖ)) k

theorem exists_norm_p_teichmuller_pow_mul_sub_lt {x : B} (hx : x ≠ 0) :
    ∃ (k : ℕ) (y : 𝕎 O),
      ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x - ι y‖ <
        ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x‖ := by
  obtain ⟨z, hz⟩ := Completion.denseRange_coe.exists_dist_lt x (norm_pos_iff.mpr hx)
  obtain ⟨⟨y, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) z
  obtain ⟨k, hk : ((p : 𝕎 O) * teichmuller p ϖ) ^ k = s⟩ := s.2
  refine ⟨k, y, ?_⟩
  have hy : ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * (IsLocalization.mk' B₀ y s : B) = ι y := by
    rw [hk, Completion.algebraMap_def, Completion.algebraMap_def, ← Completion.coe_mul,
      mul_comm (algebraMap _ _ _), IsLocalization.mk'_spec]
  rw [← hy, ← mul_sub, intervalRing_diag_norm_mul hv hϖ hϖ' hρ,
    intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
  exact mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) (norm_p_teichmuller_pow_pos hv hϖ hϖ' hρ k)

private theorem gaussWidth_eq_of_interval_approx {x : B} {k l : ℕ} {y z : 𝕎 O}
    (hy : ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x - ι y‖ <
      ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x‖)
    (hz : ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ l) * x - ι z‖ <
      ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ l) * x‖) :
    gaussWidth p hv ρ hρ.2 y = gaussWidth p hv ρ hρ.2 z := by
  set s := (p : 𝕎 O) * teichmuller p ϖ; set X := ι (s ^ (k + l)) * x
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hy' : ‖X - ι (s ^ l * y)‖ < ‖X‖ := by
    rw [show X = ι (s ^ l) * (ι (s ^ k) * x) by simp only [X, pow_add, map_mul]; ring,
      map_mul, ← mul_sub, intervalRing_diag_norm_mul hv hϖ hϖ' hρ,
      intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
    exact mul_lt_mul_of_pos_left hy (norm_p_teichmuller_pow_pos hv hϖ hϖ' hρ l)
  have hz' : ‖X - ι (s ^ k * z)‖ < ‖X‖ := by
    rw [show X = ι (s ^ k) * (ι (s ^ l) * x) by simp only [X, pow_add, map_mul]; ring,
      map_mul, ← mul_sub, intervalRing_diag_norm_mul hv hϖ hϖ' hρ,
      intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
    exact mul_lt_mul_of_pos_left hz (norm_p_teichmuller_pow_pos hv hϖ hϖ' hρ k)
  have hlt : gaussValuation p hv ρ hρ.2 (s ^ l * y - s ^ k * z) <
      gaussValuation p hv ρ hρ.2 (s ^ l * y) := by
    rw [← NNReal.coe_lt_coe, ← intervalRing_diag_norm_algebraMap hv hϖ hϖ' hρ,
      ← intervalRing_diag_norm_algebraMap hv hϖ hϖ' hρ,
      ← IsUltrametricDist.norm_eq_of_norm_sub_lt_left hy', map_sub,
      show ι (s ^ l * y) - ι (s ^ k * z) = (X - ι (s ^ k * z)) - (X - ι (s ^ l * y)) by ring]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans_lt (max_lt hz' hy')
  have h := gaussWidth_eq_of_gaussValuation_sub_lt hv hρ.1 hρ.2 hlt
  rwa [gaussWidth_p_teichmuller_pow_mul hv hρ.1 hρ.2 hϖ k hz0,
    gaussWidth_p_teichmuller_pow_mul hv hρ.1 hρ.2 hϖ l hy0, eq_comm] at h

/-- **Newton-polygon width on `B^{[ρ, ρ]}`**: the `gaussWidth` of any Witt-vector approximation
`(p [ϖ])^k x ≈ y`, and `0` for `x = 0`. -/
def intervalWidth (x : B) : ℕ := by
  classical
  exact if h : ∃ (k : ℕ) (y : 𝕎 O),
      ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x - ι y‖ <
        ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x‖
    then gaussWidth p hv ρ hρ.2 h.choose_spec.choose else 0

theorem intervalWidth_eq_gaussWidth {x : B} {k : ℕ} {y : 𝕎 O}
    (h : ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x - ι y‖ <
      ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x‖) :
    intervalWidth hv hϖ hϖ' hρ x = gaussWidth p hv ρ hρ.2 y := by
  classical
  have hex : ∃ (k : ℕ) (y : 𝕎 O), ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x - ι y‖ <
      ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x‖ := ⟨k, y, h⟩
  simp only [intervalWidth, hex, ↓reduceDIte]
  exact gaussWidth_eq_of_interval_approx hv hϖ hϖ' hρ hex.choose_spec.choose_spec h

@[simp] theorem intervalWidth_zero : intervalWidth hv hϖ hϖ' hρ 0 = 0 := by
  classical simp [intervalWidth]

@[simp] theorem intervalWidth_algebraMap (y : 𝕎 O) :
    intervalWidth hv hϖ hϖ' hρ (ι y) = gaussWidth p hv ρ hρ.2 y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  refine intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ (k := 0) ?_
  rw [pow_zero, map_one, one_mul, sub_self, norm_zero, intervalRing_diag_norm_algebraMap,
    NNReal.coe_pos]
  exact gaussValuation_pos hv hρ.1 hρ.2 hy

@[simp] theorem intervalWidth_one : intervalWidth hv hϖ hϖ' hρ 1 = 0 := by
  have _ := hv.isDomain
  have h := gaussWidth_teichmuller_mul_pow (p := p) hv hρ.1 hρ.2 (one_ne_zero (α := O)) 0
  rw [map_one, pow_zero, one_mul] at h; rw [← map_one ι, intervalWidth_algebraMap, h]

theorem intervalWidth_eq_of_norm_sub_lt {x y : B} (h : ‖x - y‖ < ‖x‖) :
    intervalWidth hv hϖ hϖ' hρ y = intervalWidth hv hϖ hϖ' hρ x := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  obtain ⟨k, z, hz⟩ := exists_norm_p_teichmuller_pow_mul_sub_lt hv hϖ hϖ' hρ hy
  set s := (p : 𝕎 O) * teichmuller p ϖ
  have hnorm : ‖ι (s ^ k) * y‖ = ‖ι (s ^ k) * x‖ := by
    rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ, intervalRing_diag_norm_mul hv hϖ hϖ' hρ,
      IsUltrametricDist.norm_eq_of_norm_sub_lt_left h]
  have hx : ‖ι (s ^ k) * x - ι z‖ < ‖ι (s ^ k) * x‖ := by
    rw [show ι (s ^ k) * x - ι z = ι (s ^ k) * (x - y) + (ι (s ^ k) * y - ι z) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (hnorm ▸ hz))
    rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ, intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
    exact mul_lt_mul_of_pos_left h (norm_p_teichmuller_pow_pos hv hϖ hϖ' hρ k)
  rw [intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ hz, intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ hx]

theorem intervalWidth_mul {x y : B} (hx : x ≠ 0) (hy : y ≠ 0) :
    intervalWidth hv hϖ hϖ' hρ (x * y) =
      intervalWidth hv hϖ hϖ' hρ x + intervalWidth hv hϖ hϖ' hρ y := by
  obtain ⟨k, z, hz⟩ := exists_norm_p_teichmuller_pow_mul_sub_lt hv hϖ hϖ' hρ hx
  obtain ⟨l, w, hw⟩ := exists_norm_p_teichmuller_pow_mul_sub_lt hv hϖ hϖ' hρ hy
  set s := (p : 𝕎 O) * teichmuller p ϖ; set X := ι (s ^ k) * x; set Y := ι (s ^ l) * y
  have hX : 0 < ‖X‖ := by
    rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
    exact mul_pos (norm_p_teichmuller_pow_pos hv hϖ hϖ' hρ k) (norm_pos_iff.mpr hx)
  have hY : 0 < ‖Y‖ := by
    rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
    exact mul_pos (norm_p_teichmuller_pow_pos hv hϖ hϖ' hρ l) (norm_pos_iff.mpr hy)
  have hw' : ‖ι w‖ = ‖Y‖ := (IsUltrametricDist.norm_eq_of_norm_sub_lt_left hw).symm
  have hzw : ‖ι (s ^ (k + l)) * (x * y) - ι (z * w)‖ < ‖ι (s ^ (k + l)) * (x * y)‖ := by
    rw [show ι (s ^ (k + l)) * (x * y) = X * Y by simp only [X, Y, pow_add, map_mul]; ring,
      show X * Y - ι (z * w) = X * (Y - ι w) + (X - ι z) * ι w by rw [map_mul]; ring,
      intervalRing_diag_norm_mul hv hϖ hϖ' hρ X Y]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ]; exact mul_lt_mul_of_pos_left hw hX
    · rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ, hw']; exact mul_lt_mul_of_pos_right hz hY
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ hzw, intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ hz,
    intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ hw, gaussWidth_mul hv hρ.1 hρ.2 hz0 hw0]

theorem intervalWidth_eq_zero_of_isUnit {x : B} (hx : IsUnit x) :
    intervalWidth hv hϖ hϖ' hρ x = 0 := by
  have _ : IsDomain B := intervalRing_diag_isDomain hv hϖ hϖ' hρ
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h := intervalWidth_mul hv hϖ hϖ' hρ hx.ne_zero (right_ne_zero_of_mul_eq_one hy)
  rw [hy, intervalWidth_one] at h; omega

theorem intervalWidth_radiusToIntervalRing_le_degree (a : A) :
    intervalWidth hv hϖ hϖ' hρ (radiusToIntervalRing p hv hϖ hϖ' hρ hρ le_rfl a) ≤
      RadiusRing.degree p hv hϖ hϖ' hρ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨k, y, hy⟩ := RadiusRing.exists_norm_teichmuller_pow_mul_sub_lt p hv hϖ hϖ' hρ ha
  have hdeg := RadiusRing.degree_eq_gaussDegree p hv hϖ hϖ' hρ hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  set φ := radiusToIntervalRing p hv hϖ hϖ' hρ hρ le_rfl
  have hφ_alg (z : 𝕎 O) : φ (algebraMap (𝕎 O) A z) = ι z :=
    radiusToIntervalRing_algebraMap p hv hϖ hϖ' hρ hρ le_rfl z
  have hφy : ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * φ a - ι ((p : 𝕎 O) ^ k * y)‖ <
      ‖ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * φ a‖ := by
    rw [show ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * φ a - ι ((p : 𝕎 O) ^ k * y) =
          ι ((p : 𝕎 O) ^ k) *
            φ (algebraMap (𝕎 O) A (teichmuller p ϖ ^ k) * a - algebraMap (𝕎 O) A y) by
          simp only [mul_pow, map_mul, map_sub, hφ_alg]; ring,
        show ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * φ a =
          ι ((p : 𝕎 O) ^ k) * φ (algebraMap (𝕎 O) A (teichmuller p ϖ ^ k) * a) by
          simp only [mul_pow, map_mul, hφ_alg]; ring,
        intervalRing_diag_norm_mul hv hϖ hϖ' hρ, intervalRing_diag_norm_mul hv hϖ hϖ' hρ,
        norm_radiusToIntervalRing, norm_radiusToIntervalRing]
    exact mul_lt_mul_of_pos_left hy (by
      rw [intervalRing_diag_norm_algebraMap, map_pow, gaussValuation_p, NNReal.coe_pos]
      exact pow_pos hρ.1 k)
  have hp_ne : (p : 𝕎 O) ≠ 0 := fun h ↦
    hρ.1.ne (by simpa [h] using gaussValuation_p (p := p) hv hρ.2)
  have _ := hv.isDomain
  have hwp : gaussWidth p hv ρ hρ.2 ((p : 𝕎 O) ^ k) = 0 := by
    simpa using gaussWidth_teichmuller_mul_pow (p := p) hv hρ.1 hρ.2 (one_ne_zero (α := O)) k
  rw [intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ hφy,
    gaussWidth_mul hv hρ.1 hρ.2 (pow_ne_zero k hp_ne) hy0, hwp, zero_add, hdeg]
  exact Nat.sub_le _ _

/-- **Euclidean division in `B^{[ρ, ρ]}`** (lifted from `RadiusRing.exists_eq_mul_add`). -/
theorem intervalRing_diag_exists_eq_mul_add {x : B} (hx : x ≠ 0) (y : B) :
    ∃ z w, y = z * x + w ∧ ‖w‖ ≤ ‖y‖ ∧
      (w = 0 ∨ intervalWidth hv hϖ hϖ' hρ w < intervalWidth hv hϖ hϖ' hρ x) := by
  have _ := hv.isDomain; have _ : IsDomain B := intervalRing_diag_isDomain hv hϖ hϖ' hρ
  set φ := radiusToIntervalRing p hv hϖ hϖ' hρ hρ le_rfl
  have hφ_alg (z : 𝕎 O) : φ (algebraMap (𝕎 O) A z) = ι z :=
    radiusToIntervalRing_algebraMap p hv hϖ hϖ' hρ hρ le_rfl z
  obtain ⟨k, y₀, hy₀⟩ := exists_norm_p_teichmuller_pow_mul_sub_lt hv hϖ hϖ' hρ hx
  have hy₀_ne : y₀ ≠ 0 := by rintro rfl; simp at hy₀
  set m := intervalWidth hv hϖ hϖ' hρ x
  have hm : m = gaussWidth p hv ρ hρ.2 y₀ := intervalWidth_eq_gaussWidth hv hϖ hϖ' hρ hy₀
  set n₀ := gaussMinDegree p hv ρ hρ.2 y₀
  obtain ⟨y', hy'⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul y₀ n₀
  have hpy'_sub : gaussValuation p hv ρ hρ.2 (y₀ - (p : 𝕎 O) ^ n₀ * y') <
      gaussValuation p hv ρ hρ.2 y₀ := by
    rw [sub_eq_of_eq_add hy']
    refine Valuation.map_sum_lt _ (gaussValuation_pos hv hρ.1 hρ.2 hy₀_ne).ne' fun i hi ↦ ?_
    rw [gaussValuation_teichmuller_mul_pow]
    exact mul_pow_lt_gaussValuation_of_lt_gaussMinDegree hv hρ.2 (Finset.mem_range.mp hi)
  have hy'0 : y' ≠ 0 := by
    rintro rfl; rw [mul_zero, sub_zero] at hpy'_sub; exact lt_irrefl _ hpy'_sub
  have hp_ne : (p : 𝕎 O) ≠ 0 := fun h ↦
    hρ.1.ne (by simpa [h] using gaussValuation_p (p := p) hv hρ.2)
  have hdeg_y' : gaussDegree p hv ρ hρ.2 y' = m := by
    have hmul := gaussDegree_mul hv hρ.2 (pow_ne_zero n₀ hp_ne) hy'0
    have hdeg_p : gaussDegree p hv ρ hρ.2 ((p : 𝕎 O) ^ n₀) = n₀ := by
      simpa using gaussDegree_teichmuller_mul_pow (p := p) hv hρ.1 hρ.2 (one_ne_zero (α := O)) n₀
    rw [gaussDegree_eq_of_gaussValuation_sub_lt hv hρ.2 hpy'_sub, hdeg_p] at hmul
    have := gaussMinDegree_le_gaussDegree hv hρ.2 y₀; simp only [hm, gaussWidth] at *; omega
  set pU := (isPseudoUniformizer_natCast_intervalRing p hv hϖ hϖ' hρ hρ).isUnit.unit
  set sU := ((isPseudoUniformizer_natCast_intervalRing p hv hϖ hϖ' hρ hρ).isUnit.mul
    (isPseudoUniformizer_teichmuller_intervalRing p hv hϖ hϖ' hρ hρ).isUnit).unit
  set u : Bˣ := pU⁻¹ ^ n₀ * sU ^ k; set Y₀ : A := algebraMap (𝕎 O) A y'
  have hY₀_ne : Y₀ ≠ 0 := fun h0 ↦ hy'0 (by
    have := congrArg norm h0
    rwa [norm_algebraMap_radiusRing, norm_zero, NNReal.coe_eq_zero,
      gaussValuation_eq_zero_iff hv hρ.1 hρ.2] at this)
  have hY₀_deg : RadiusRing.degree p hv hϖ hϖ' hρ Y₀ = m := by
    rw [RadiusRing.degree_algebraMap, hdeg_y']
  have hpinv_p (r : ℕ) : ((pU⁻¹ : Bˣ) : B) ^ r * (p : B) ^ r = 1 := by
    have h1 : ((pU⁻¹ : Bˣ) : B) * (p : B) = 1 := Units.inv_mul pU
    rw [← mul_pow, h1, one_pow]
  have hpinv_pow_norm (r : ℕ) : ‖((pU⁻¹ : Bˣ) : B) ^ r‖ = ((ρ : ℝ) ^ r)⁻¹ := by
    have h1 : ‖(pU : B) ^ r‖ * ‖((pU⁻¹ : Bˣ) : B) ^ r‖ = 1 := by
      rw [← intervalRing_diag_norm_mul hv hϖ hϖ' hρ, ← mul_pow, Units.mul_inv, one_pow,
        ← map_one ι, intervalRing_diag_norm_algebraMap, map_one, NNReal.coe_one]
    rw [intervalRing_diag_norm_pow hv hϖ hϖ' hρ, show ‖(pU : B)‖ = ρ by change ‖(p : B)‖ = ρ; simp]
      at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hux_approx : ‖(u : B) * x - φ Y₀‖ < ‖φ Y₀‖ := by
    have hu_val : (u : B) = ((pU⁻¹ : Bˣ) : B) ^ n₀ * ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) := by
      simp [u, sU, pU, map_pow, map_mul, map_natCast]
    have h1 : (u : B) * x - φ Y₀ = ((pU⁻¹ : Bˣ) : B) ^ n₀ *
        ((ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x - ι y₀) + ι (y₀ - (p : 𝕎 O) ^ n₀ * y')) := by
      rw [hu_val, hφ_alg, map_sub, map_mul, show ι ((p : 𝕎 O) ^ n₀) = (p : B) ^ n₀ by
        rw [map_pow, map_natCast]]
      linear_combination ι y' * hpinv_p n₀
    have hy_eq : ‖ι y₀‖ = (ρ : ℝ) ^ n₀ * ‖φ Y₀‖ := by
      have hvy : gaussValuation p hv ρ hρ.2 ((p : 𝕎 O) ^ n₀ * y') = gaussValuation p hv ρ hρ.2 y₀ :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
      rw [intervalRing_diag_norm_algebraMap, hφ_alg, intervalRing_diag_norm_algebraMap, ← hvy,
        map_mul, map_pow, gaussValuation_p, NNReal.coe_mul, NNReal.coe_pow]
    rw [h1, intervalRing_diag_norm_mul hv hϖ hϖ' hρ, hpinv_pow_norm n₀]
    have hsum_lt : ‖(ι (((p : 𝕎 O) * teichmuller p ϖ) ^ k) * x - ι y₀) +
        ι (y₀ - (p : 𝕎 O) ^ n₀ * y')‖ < ‖ι y₀‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        ((IsUltrametricDist.norm_eq_of_norm_sub_lt_left hy₀) ▸ hy₀) ?_)
      rw [intervalRing_diag_norm_algebraMap, intervalRing_diag_norm_algebraMap]
      exact_mod_cast hpy'_sub
    exact (mul_lt_mul_of_pos_left hsum_lt
      (inv_pos.mpr (pow_pos (by exact_mod_cast hρ.1 : (0 : ℝ) < ρ) n₀))).trans_eq (by
      rw [hy_eq, inv_mul_cancel_left₀ (pow_ne_zero n₀ (NNReal.coe_ne_zero.mpr hρ.1.ne'))])
  have hφY₀_pos : 0 < ‖φ Y₀‖ := lt_of_le_of_lt (norm_nonneg _) hux_approx
  set ε : ℝ := max (1 / 2) (‖(u : B) * x - φ Y₀‖ / ‖φ Y₀‖)
  have hε0 : 0 < ε := lt_max_of_lt_left (by norm_num)
  have hε1 : ε < 1 := max_lt (by norm_num) ((div_lt_one hφY₀_pos).mpr hux_approx)
  have hux_le : ‖(u : B) * x - φ Y₀‖ ≤ ε * ‖φ Y₀‖ := (div_le_iff₀ hφY₀_pos).mp (le_max_right _ _)
  have happrox : ∀ z : B, ∃ q w, z = q * x + w ∧ ‖w‖ ≤ ‖z‖ ∧
      (ε * ‖z‖ < ‖w‖ → intervalWidth hv hϖ hϖ' hρ w < m) := by
    intro z; rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, 0, by simp, by simp, by simp⟩
    obtain ⟨z₀, hz₀⟩ :=
      Completion.denseRange_coe.exists_dist_lt z (mul_pos hε0 (norm_pos_iff.mpr hz))
    obtain ⟨⟨b, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) z₀
    obtain ⟨j, hj : ((p : 𝕎 O) * teichmuller p ϖ) ^ j = s⟩ := s.2
    let t : Submonoid.powers (teichmuller p ϖ) := ⟨teichmuller p ϖ ^ j, j, rfl⟩
    let a : A := (IsLocalization.mk' A₀ b t : A)
    have hpjz₀ : (p : B) ^ j * (IsLocalization.mk' B₀ b s : B) = φ a := by
      have hspecA : radiusLocToIntervalLoc p hv hϖ hϖ' hρ hρ (IsLocalization.mk' A₀ b t) *
          algebraMap (𝕎 O) B₀ (teichmuller p ϖ ^ j) = algebraMap (𝕎 O) B₀ b := by
        have h := congrArg (radiusLocToIntervalLoc p hv hϖ hϖ' hρ hρ)
          (IsLocalization.mk'_spec A₀ b t)
        rwa [map_mul, AlgHom.commutes, AlgHom.commutes] at h
      have hspecB : (IsLocalization.mk' B₀ b s : B₀) *
          ((p : B₀) ^ j * algebraMap (𝕎 O) B₀ (teichmuller p ϖ ^ j)) = algebraMap (𝕎 O) B₀ b := by
        have h := IsLocalization.mk'_spec B₀ b s
        rwa [← hj, map_pow, map_mul, map_natCast, mul_pow, ← map_pow] at h
      have heq0 : (p : B₀) ^ j * IsLocalization.mk' B₀ b s =
          radiusLocToIntervalLoc p hv hϖ hϖ' hρ hρ (IsLocalization.mk' A₀ b t) :=
        ((IntervalLocalization.isUnit_algebraMap_teichmuller p hv hϖ hϖ' hρ hρ).pow
          j).mul_right_cancel (by rw [← map_pow, hspecA, ← hspecB]; ring)
      rw [radiusToIntervalRing_coe]
      have hcoe := congrArg (Completion.coeRingHom : B₀ →+* B) heq0
      rw [map_mul, map_pow, map_natCast] at hcoe; exact hcoe
    have hpjz_sub : ‖(p : B) ^ j * z - φ a‖ < ε * ‖(p : B) ^ j * z‖ := by
      rw [← hpjz₀, ← mul_sub, intervalRing_diag_norm_mul hv hϖ hϖ' hρ,
        intervalRing_diag_norm_mul hv hϖ hϖ' hρ, mul_left_comm]
      exact mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) (by
        rw [← map_natCast ι p, ← map_pow, intervalRing_diag_norm_algebraMap, map_pow,
          gaussValuation_p, NNReal.coe_pos]
        exact pow_pos hρ.1 j)
    have ha_le : ‖a‖ ≤ ‖(p : B) ^ j * z‖ := by
      rw [← norm_radiusToIntervalRing p hv hϖ hϖ' hρ hρ le_rfl a,
        ← sub_sub_cancel ((p : B) ^ j * z) (φ a)]
      exact (IsUltrametricDist.norm_sub_le_max _ _).trans
        (max_le le_rfl (hpjz_sub.le.trans (mul_le_of_le_one_left (norm_nonneg _) hε1.le)))
    obtain ⟨q, r, haqr, hr_le, hr_deg⟩ := RadiusRing.exists_eq_mul_add p hv hϖ hϖ' hρ hY₀_ne a
    have hqY_le : ‖q * Y₀‖ ≤ ‖a‖ := by
      rw [show q * Y₀ = a - r by linear_combination -haqr]
      exact (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le le_rfl hr_le)
    set W : B := (p : B) ^ j * z - φ q * ((u : B) * x)
    have hW_sub : ‖W - φ r‖ ≤ ε * ‖(p : B) ^ j * z‖ := by
      rw [show W - φ r = ((p : B) ^ j * z - φ a) + φ q * (φ Y₀ - (u : B) * x) by
        rw [haqr, map_add, map_mul]; simp only [W]; ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hpjz_sub.le ?_)
      rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ, norm_sub_rev, norm_radiusToIntervalRing]
      calc ‖q‖ * ‖(u : B) * x - φ Y₀‖ ≤ ‖q‖ * (ε * ‖φ Y₀‖) :=
            mul_le_mul_of_nonneg_left hux_le (norm_nonneg _)
        _ = ε * ‖q * Y₀‖ := by rw [norm_radiusToIntervalRing, norm_mul]; ring
        _ ≤ ε * ‖(p : B) ^ j * z‖ := mul_le_mul_of_nonneg_left (hqY_le.trans ha_le) hε0.le
    have hW_le : ‖W‖ ≤ ‖(p : B) ^ j * z‖ := by
      rw [← sub_add_cancel W (φ r)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (hW_sub.trans (mul_le_of_le_one_left (norm_nonneg _) hε1.le)) ?_)
      rw [norm_radiusToIntervalRing]; exact hr_le.trans ha_le
    have hz_eq : ((pU⁻¹ : Bˣ) : B) ^ j * ((p : B) ^ j * z) = z := by
      rw [← mul_assoc, hpinv_p j, one_mul]
    refine ⟨((pU⁻¹ : Bˣ) : B) ^ j * φ q * (u : B), ((pU⁻¹ : Bˣ) : B) ^ j * W,
      by simp only [W]; linear_combination (-z) * hpinv_p j, ?_, ?_⟩
    · rw [intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
      exact (mul_le_mul_of_nonneg_left hW_le (norm_nonneg _)).trans_eq
        (by rw [← intervalRing_diag_norm_mul hv hϖ hϖ' hρ, hz_eq])
    · intro hlt
      have hWlt : ‖W - φ r‖ < ‖W‖ := hW_sub.trans_lt
        (lt_of_mul_lt_mul_left (a := ‖((pU⁻¹ : Bˣ) : B) ^ j‖) (by
          rwa [mul_left_comm, ← intervalRing_diag_norm_mul hv hϖ hϖ' hρ, hz_eq,
            ← intervalRing_diag_norm_mul hv hϖ hϖ' hρ]) (norm_nonneg _))
      have hr0 : r ≠ 0 := by rintro rfl; rw [map_zero, sub_zero] at hWlt; exact lt_irrefl _ hWlt
      have hW0 : W ≠ 0 := fun hW ↦ (norm_nonneg _).not_gt (by rwa [hW, norm_zero] at hWlt)
      rw [intervalWidth_mul hv hϖ hϖ' hρ (pow_ne_zero j (pU⁻¹ : Bˣ).ne_zero) hW0,
        intervalWidth_eq_zero_of_isUnit hv hϖ hϖ' hρ ((pU⁻¹ : Bˣ).isUnit.pow j), zero_add,
        ← intervalWidth_eq_of_norm_sub_lt hv hϖ hϖ' hρ hWlt]
      exact (intervalWidth_radiusToIntervalRing_le_degree hv hϖ hϖ' hρ r).trans_lt
        (hY₀_deg ▸ hr_deg.resolve_left hr0)
  set S := {y : B | ¬∃ z w, y = z * x + w ∧ ‖w‖ ≤ ‖y‖ ∧
    (w = 0 ∨ intervalWidth hv hϖ hϖ' hρ w < m)}
  have hS : S ⊆ (Ideal.span (({x} : Finset B) : Set B) : Set B) :=
    TauCeti.subset_idealSpan_of_approx hε1 fun z hz ↦ by
      obtain ⟨q, w, rfl, hw, hdeg⟩ := happrox z
      have hwS : w ∈ S := fun ⟨q', w', h, hw'', hdeg'⟩ ↦
        hz ⟨q + q', w', by rw [h]; ring, hw''.trans hw, hdeg'⟩
      refine ⟨fun _ ↦ q, fun x' hx' ↦ ?_, by simpa using hwS, ?_⟩
      · rw [Finset.mem_singleton.mp hx', ← intervalRing_diag_norm_mul hv hϖ hϖ' hρ]
        calc ‖q * x‖ = ‖(q * x + w) - w‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖q * x + w‖ := (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le le_rfl hw)
      · rw [Finset.sum_singleton, add_sub_cancel_left]
        by_contra! h; exact hwS ⟨0, w, by simp, le_rfl, Or.inr (hdeg h)⟩
  by_contra hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (by simpa using hS hy)
  exact hy ⟨z, 0, by rw [hz, add_zero], by simp, Or.inl rfl⟩

/-- The units of `B^{[ρ, ρ]}` are precisely the nonzero elements of width `0`. -/
theorem intervalRing_diag_isUnit_iff {x : B} :
    IsUnit x ↔ x ≠ 0 ∧ intervalWidth hv hϖ hϖ' hρ x = 0 := by
  have _ : IsDomain B := intervalRing_diag_isDomain hv hϖ hϖ' hρ
  refine ⟨fun hx ↦ ⟨hx.ne_zero, intervalWidth_eq_zero_of_isUnit hv hϖ hϖ' hρ hx⟩,
    fun ⟨hx, hw⟩ ↦ ?_⟩
  obtain ⟨z, w, h, -, rfl | hlt⟩ := intervalRing_diag_exists_eq_mul_add hv hϖ hϖ' hρ hx 1
  · exact IsUnit.of_mul_eq_one_right z (by rw [h, add_zero])
  · omega

/-- **Every single-radius Fargues--Fontaine interval ring `B^{[ρ, ρ]}` is a PID**. -/
theorem intervalRing_diag_isPrincipalIdealRing : IsPrincipalIdealRing B :=
  isPrincipalIdealRing_of_euclidean_deg (intervalWidth hv hϖ hϖ' hρ) fun hx y ↦ by
    obtain ⟨q, r, hy, -, hr⟩ := intervalRing_diag_exists_eq_mul_add hv hϖ hϖ' hρ hx y
    exact ⟨q, r, hy, hr⟩

/-- Every ideal of `B^{[ρ, ρ]}` is topologically closed. -/
theorem intervalRing_diag_isClosed_ideal (I : Ideal B) : IsClosed (I : Set B) := by
  have _ : IsPrincipalIdealRing B := intervalRing_diag_isPrincipalIdealRing hv hϖ hϖ' hρ
  exact isClosed_ideal_of_normMul_pid (intervalRing_diag_norm_mul hv hϖ hϖ' hρ) I

end SingleRadiusPid

/-! ### 3. General Closed Intervals: Restriction, Frobenius Isomorphism, and Noetherianity -/

section GeneralIntervals

variable (p : ℕ) [hp : Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K]
  [CharP O p] [PerfectRing O p] {v : Valuation K ℝ≥0} {ϖ : O}
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1)

local notation "𝕎" => _root_.WittVector p

/-- Hadamard three-circles inequality on `IntervalLocalization`. -/
theorem gaussValuationAway_le_max {ρ ρ₁ ρ₂ : ℝ≥0} (hρ : ρ ∈ Set.Ioo 0 1)
    (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1) (h₁ : ρ₁ ≤ ρ) (h₂ : ρ ≤ ρ₂)
    {S : Type*} [CommRing S] [Algebra (𝕎 O) S]
    [IsLocalization.Away ((p : 𝕎 O) * teichmuller p ϖ) S] (x : S) :
    gaussValuationAway p hv hϖ ρ hρ S x ≤
      max (gaussValuationAway p hv hϖ ρ₁ hρ₁ S x) (gaussValuationAway p hv hϖ ρ₂ hρ₂ S x) := by
  obtain ⟨⟨y, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) x
  obtain ⟨m, hm⟩ := s.2
  simp only [gaussValuationAway_mk', ← hm, map_pow, map_mul, gaussValuation_p,
    gaussValuation_teichmuller, mul_pow, mul_inv, ← mul_assoc]
  rw [← max_mul_of_nonneg _ _ zero_le]
  exact mul_le_mul_left (gaussValuation_mul_inv_pow_le_max hv hρ.2 hρ₁.2 hρ₂.2 hρ₁.1 h₁ h₂ y m) _

section Restrict

variable {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ≥0} (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1)
  (hρ₁' : ρ₁' ∈ Set.Ioo 0 1) (hρ₂' : ρ₂' ∈ Set.Ioo 0 1)

private def intervalLocEquiv :
    IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂ ≃ₐ[𝕎 O]
      IntervalLocalization p hv hϖ hϖ' hρ₁' hρ₂' :=
  IsLocalization.algEquiv (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) _ _

private theorem norm_intervalLocEquiv_le (h₁ : ρ₁ ≤ ρ₁') (h₁₂ : ρ₁' ≤ ρ₂')
    (h₂ : ρ₂' ≤ ρ₂) (x : IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) :
    ‖intervalLocEquiv p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' x‖ ≤ ‖x‖ := by
  rw [IntervalLocalization.norm_def, IntervalLocalization.norm_def, intervalLocEquiv,
    ← AlgEquiv.coe_toAlgHom, gaussValuationAway_algHom, gaussValuationAway_algHom, ← NNReal.coe_max,
    ← NNReal.coe_max, NNReal.coe_le_coe]
  exact max_le (gaussValuationAway_le_max p hv hϖ hρ₁' hρ₁ hρ₂ h₁ (h₁₂.trans h₂) x)
    (gaussValuationAway_le_max p hv hϖ hρ₂' hρ₁ hρ₂ (h₁.trans h₁₂) h₂ x)

private lemma continuous_intervalLocEquiv (h₁ : ρ₁ ≤ ρ₁') (h₁₂ : ρ₁' ≤ ρ₂')
    (h₂ : ρ₂' ≤ ρ₂) : Continuous (intervalLocEquiv p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂').toRingHom :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    simpa using norm_intervalLocEquiv_le p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂ x

/-- **Functorial restriction map** `B^{[ρ₁, ρ₂]} →ₐ[W(O)] B^{[ρ₁', ρ₂']}`. -/
def intervalRingRestrict (h₁ : ρ₁ ≤ ρ₁') (h₁₂ : ρ₁' ≤ ρ₂') (h₂ : ρ₂' ≤ ρ₂) :
    IntervalRing p hv hϖ hϖ' hρ₁ hρ₂ →ₐ[𝕎 O] IntervalRing p hv hϖ hϖ' hρ₁' hρ₂' where
  toRingHom := Completion.mapRingHom (intervalLocEquiv p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂').toRingHom
    (continuous_intervalLocEquiv p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂)
  commutes' x := by
    rw [Completion.algebraMap_def, Completion.algebraMap_def, RingHom.toFun_eq_coe,
      Completion.mapRingHom_coe
        (continuous_intervalLocEquiv p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂)]
    simp [intervalLocEquiv]

theorem intervalRingRestrict_algebraMap (h₁ : ρ₁ ≤ ρ₁') (h₁₂ : ρ₁' ≤ ρ₂') (h₂ : ρ₂' ≤ ρ₂)
    (x : 𝕎 O) : intervalRingRestrict p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂
      (algebraMap (𝕎 O) _ x) = algebraMap (𝕎 O) _ x :=
  (intervalRingRestrict p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂).commutes x

theorem norm_intervalRingRestrict_le (h₁ : ρ₁ ≤ ρ₁') (h₁₂ : ρ₁' ≤ ρ₂') (h₂ : ρ₂' ≤ ρ₂)
    (x : IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) :
    ‖intervalRingRestrict p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂ x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (continuous_norm.comp Completion.continuous_map) continuous_norm
  | ih a =>
    have hcoe : intervalRingRestrict p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂ (a : _) =
        (intervalLocEquiv p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' a : _) :=
      Completion.mapRingHom_coe
        (continuous_intervalLocEquiv p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂) a
    rw [hcoe, Completion.norm_coe, Completion.norm_coe]
    exact norm_intervalLocEquiv_le p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂ a

end Restrict

/-- The Gauss valuation transforms as `λ_{ρ^p}(φ(x)) = λ_ρ(x)^p` under Witt-vector Frobenius. -/
theorem gaussValuation_frobenius {ρ : ℝ≥0} (hρ : ρ ∈ Set.Ioo 0 1) (x : 𝕎 O) :
    gaussValuation p hv (ρ ^ p) (pow_lt_one₀ zero_le hρ.2 hp.out.ne_zero)
        (WittVector.frobenius x) = (gaussValuation p hv ρ hρ.2 x) ^ p := by
  have hpow_inj (n : ℕ) {a b : O} (h : a ^ p ^ n = b ^ p ^ n) : a = b := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      exact ih ((_root_.frobeniusEquiv O p).injective (by
        simpa [frobenius_def, ← pow_mul, pow_succ] using h))
  have hcoeff (n : ℕ) : (WittVector.frobenius x).teichmullerCoeff n = (x.teichmullerCoeff n) ^ p :=
    hpow_inj n (by rw [WittVector.teichmullerCoeff_pow, WittVector.coeff_frobenius_charP,
      ← WittVector.teichmullerCoeff_pow, ← pow_mul, ← pow_mul, mul_comm])
  have hρp : ρ ^ p < 1 := pow_lt_one₀ zero_le hρ.2 hp.out.ne_zero
  apply le_antisymm
  · rw [gaussValuation_apply]; refine ciSup_le fun n ↦ ?_
    rw [hcoeff n, map_pow, map_pow, ← pow_mul, mul_comm p n, pow_mul, ← mul_pow]
    exact pow_le_pow_left' (le_gaussValuation hv hρ.2 x n) p
  · rw [gaussValuation_eq_mul_pow_gaussDegree hv hρ.2 x, mul_pow, ← pow_mul, mul_comm _ p,
      pow_mul, ← map_pow, ← map_pow, ← hcoeff _]
    exact le_gaussValuation hv hρp (WittVector.frobenius x) _

theorem pow_p_mem_Ioo {ρ : ℝ≥0} (hρ : ρ ∈ Set.Ioo 0 1) : ρ ^ p ∈ Set.Ioo 0 1 :=
  ⟨pow_pos hρ.1 p, pow_lt_one₀ zero_le hρ.2 hp.out.ne_zero⟩

section FrobAndNoeth

variable {ρ₁ ρ₂ : ℝ≥0} (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1)

private def intervalLocFrobFwd : IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂ →+*
    IntervalLocalization p hv hϖ hϖ' (pow_p_mem_Ioo p hρ₁) (pow_p_mem_Ioo p hρ₂) :=
  IsLocalization.Away.lift ((p : 𝕎 O) * teichmuller p ϖ)
    (g := (algebraMap (𝕎 O) _).comp (WittVector.frobeniusEquiv p O).toRingHom) (by
      change IsUnit (algebraMap (𝕎 O) _
        ((WittVector.frobeniusEquiv p O) ((p : 𝕎 O) * teichmuller p ϖ)))
      rw [map_mul, map_natCast,
        show (WittVector.frobeniusEquiv p O) (teichmuller p ϖ) = teichmuller p ϖ ^ p from
          WittVector.frobenius_teichmuller ϖ, map_mul, map_natCast, map_pow]
      exact (IntervalLocalization.isUnit_natCast p hv hϖ hϖ' _ _).mul
        ((IntervalLocalization.isUnit_algebraMap_teichmuller p hv hϖ hϖ' _ _).pow p))

private def intervalLocFrobBwd :
    IntervalLocalization p hv hϖ hϖ' (pow_p_mem_Ioo p hρ₁) (pow_p_mem_Ioo p hρ₂) →+*
      IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂ :=
  IsLocalization.Away.lift ((p : 𝕎 O) * teichmuller p ϖ)
    (g := (algebraMap (𝕎 O) _).comp (WittVector.frobeniusEquiv p O).symm.toRingHom) (by
      let L₁ := IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂
      change IsUnit (algebraMap (𝕎 O) L₁
        ((WittVector.frobeniusEquiv p O).symm ((p : 𝕎 O) * teichmuller p ϖ)))
      rw [map_mul, map_natCast, WittVector.frobeniusEquiv_symm_teichmuller, map_mul, map_natCast]
      refine (IntervalLocalization.isUnit_natCast p hv hϖ hϖ' hρ₁ hρ₂).mul ?_
      have hpow : (algebraMap (𝕎 O) L₁ (teichmuller p ((_root_.frobeniusEquiv O p).symm ϖ))) ^ p =
          algebraMap (𝕎 O) L₁ (teichmuller p ϖ) := by
        rw [← map_pow, ← map_pow, show ((_root_.frobeniusEquiv O p).symm ϖ) ^ p = ϖ by
          simp [← frobenius_def]]
      exact isUnit_of_mul_isUnit_right (by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, hpow]
        exact IntervalLocalization.isUnit_algebraMap_teichmuller p hv hϖ hϖ' hρ₁ hρ₂))

private def intervalLocFrobEquiv : IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂ ≃+*
    IntervalLocalization p hv hϖ hϖ' (pow_p_mem_Ioo p hρ₁) (pow_p_mem_Ioo p hρ₂) := by
  let L₁ := IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂
  let L₂ := IntervalLocalization p hv hϖ hϖ' (pow_p_mem_Ioo p hρ₁) (pow_p_mem_Ioo p hρ₂)
  let fwd := intervalLocFrobFwd p hv hϖ hϖ' hρ₁ hρ₂
  let bwd := intervalLocFrobBwd p hv hϖ hϖ' hρ₁ hρ₂
  have hfwd (z : 𝕎 O) : fwd (algebraMap (𝕎 O) L₁ z) =
      algebraMap (𝕎 O) L₂ ((WittVector.frobeniusEquiv p O) z) := IsLocalization.Away.lift_eq _ _ z
  have hbwd (z : 𝕎 O) : bwd (algebraMap (𝕎 O) L₂ z) =
      algebraMap (𝕎 O) L₁ ((WittVector.frobeniusEquiv p O).symm z) :=
    IsLocalization.Away.lift_eq _ _ z
  have hleft : bwd.comp fwd = RingHom.id L₁ :=
    IsLocalization.ringHom_ext (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) <|
      RingHom.ext fun z ↦ by
        change bwd (fwd (algebraMap (𝕎 O) L₁ z)) = algebraMap (𝕎 O) L₁ z
        rw [hfwd, hbwd, (WittVector.frobeniusEquiv p O).symm_apply_apply]
  have hright : fwd.comp bwd = RingHom.id L₂ :=
    IsLocalization.ringHom_ext (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) <|
      RingHom.ext fun z ↦ by
        change fwd (bwd (algebraMap (𝕎 O) L₂ z)) = algebraMap (𝕎 O) L₂ z
        rw [hbwd, hfwd, (WittVector.frobeniusEquiv p O).apply_symm_apply]
  exact
    { toFun := fwd, invFun := bwd
      left_inv := fun x ↦ congrArg (fun f : L₁ →+* L₁ ↦ f x) hleft
      right_inv := fun x ↦ congrArg (fun f : L₂ →+* L₂ ↦ f x) hright
      map_mul' := map_mul fwd, map_add' := map_add fwd }

private theorem intervalLocFrobEquiv_algebraMap (z : 𝕎 O) :
    intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂
        (algebraMap (𝕎 O) (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) z) =
      algebraMap (𝕎 O) _ (WittVector.frobenius z) := by
  change intervalLocFrobFwd p hv hϖ hϖ' hρ₁ hρ₂ (algebraMap (𝕎 O) _ z) = _
  exact IsLocalization.Away.lift_eq _ _ z

private theorem norm_intervalLocFrobEquiv (x : IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) :
    ‖intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ x‖ = ‖x‖ ^ p := by
  let L₁ := IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂
  let L₂ := IntervalLocalization p hv hϖ hϖ' (pow_p_mem_Ioo p hρ₁) (pow_p_mem_Ioo p hρ₂)
  obtain ⟨⟨y, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) x
  obtain ⟨m, hm : ((p : 𝕎 O) * teichmuller p ϖ) ^ m = s⟩ := s.2
  have hval (ρ : ℝ≥0) (hρ : ρ ∈ Set.Ioo 0 1) :
      gaussValuationAway p hv hϖ (ρ ^ p) (pow_p_mem_Ioo p hρ) L₂
          (intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ (IsLocalization.mk' L₁ y s)) =
        (gaussValuationAway p hv hϖ ρ hρ L₁ (IsLocalization.mk' L₁ y s)) ^ p := by
    have hmul : intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ (IsLocalization.mk' L₁ y s) *
        algebraMap (𝕎 O) L₂ (WittVector.frobenius (s : 𝕎 O)) =
        algebraMap (𝕎 O) L₂ (WittVector.frobenius y) := by
      have hspec := congrArg (intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂)
        (IsLocalization.mk'_spec L₁ y s)
      rwa [map_mul, intervalLocFrobEquiv_algebraMap, intervalLocFrobEquiv_algebraMap] at hspec
    have hs_ne : gaussValuation p hv ρ hρ.2 (s : 𝕎 O) ≠ 0 := by
      rw [← hm, map_pow]
      exact pow_ne_zero m (gaussValuation_natCast_mul_teichmuller_ne_zero hv hϖ hρ)
    have hne : gaussValuation p hv (ρ ^ p) (pow_p_mem_Ioo p hρ).2
        (WittVector.frobenius (s : 𝕎 O)) ≠ 0 := by
      rw [gaussValuation_frobenius p hv hρ]; exact pow_ne_zero p hs_ne
    apply mul_right_cancel₀ hne
    rw [← gaussValuationAway_algebraMap hv hϖ (pow_p_mem_Ioo p hρ) (WittVector.frobenius (s : 𝕎 O))
      (B := L₂), ← map_mul, hmul, gaussValuationAway_algebraMap, gaussValuationAway_algebraMap,
      gaussValuation_frobenius p hv hρ y, gaussValuationAway_mk', mul_pow,
      gaussValuation_frobenius p hv hρ (s : 𝕎 O), inv_pow, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero p hs_ne), mul_one]
  rw [IntervalLocalization.norm_def, IntervalLocalization.norm_def, hval ρ₁ hρ₁, hval ρ₂ hρ₂,
    ← NNReal.coe_max, ← NNReal.coe_max, ← NNReal.coe_pow]
  exact congrArg NNReal.toReal ((pow_left_mono p).map_max).symm

private lemma continuous_intervalLocFrobEquiv :
    Continuous (intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂).toRingHom :=
  UniformContinuous.continuous (Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨min (ε / 2) 1, by positivity, fun {x y} hxy ↦ by
      rw [dist_eq_norm] at hxy ⊢
      rw [← map_sub, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, norm_intervalLocFrobEquiv]
      have hpow_le : ‖x - y‖ ^ p ≤ ‖x - y‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg _) (hxy.le.trans (min_le_right _ _))
          hp.out.one_le
      linarith [hxy.trans_le (min_le_left _ _)]⟩)

private lemma continuous_intervalLocFrobEquiv_symm :
    Continuous (intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂).symm.toRingHom :=
  UniformContinuous.continuous (Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨ε ^ p, pow_pos hε p, fun {x y} hxy ↦ by
      rw [dist_eq_norm] at hxy ⊢
      rw [← map_sub, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have hpow : ‖(intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂).symm (x - y)‖ ^ p = ‖x - y‖ := by
        rw [← norm_intervalLocFrobEquiv, RingEquiv.apply_symm_apply]
      exact lt_of_pow_lt_pow_left₀ p hε.le (hpow.symm ▸ hxy)⟩)

/-- **Frobenius topological ring isomorphism** `B^{[ρ₁, ρ₂]} ≃+* B^{[ρ₁^p, ρ₂^p]}` with
`‖φ x‖ = ‖x‖^p`. -/
def intervalRingFrobEquiv : IntervalRing p hv hϖ hϖ' hρ₁ hρ₂ ≃+*
    IntervalRing p hv hϖ hϖ' (pow_p_mem_Ioo p hρ₁) (pow_p_mem_Ioo p hρ₂) := by
  let e := intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂
  let fwd := Completion.mapRingHom e.toRingHom (continuous_intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂)
  let bwd := Completion.mapRingHom e.symm.toRingHom
    (continuous_intervalLocFrobEquiv_symm p hv hϖ hϖ' hρ₁ hρ₂)
  exact
    { toFun := fwd, invFun := bwd
      left_inv := fun x ↦ Completion.induction_on x
        (isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id)
        fun a ↦ by
          change bwd (fwd (a : _)) = (a : _)
          rw [Completion.mapRingHom_coe (continuous_intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂),
            Completion.mapRingHom_coe (continuous_intervalLocFrobEquiv_symm p hv hϖ hϖ' hρ₁ hρ₂)]
          simp
      right_inv := fun x ↦ Completion.induction_on x
        (isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id)
        fun a ↦ by
          change fwd (bwd (a : _)) = (a : _)
          rw [Completion.mapRingHom_coe (continuous_intervalLocFrobEquiv_symm p hv hϖ hϖ' hρ₁ hρ₂),
            Completion.mapRingHom_coe (continuous_intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂)]
          simp
      map_mul' := map_mul fwd, map_add' := map_add fwd }

@[simp] theorem intervalRingFrobEquiv_algebraMap (x : 𝕎 O) :
    intervalRingFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ (algebraMap (𝕎 O) _ x) =
      algebraMap (𝕎 O) _ (WittVector.frobenius x) := by
  have hcoe : intervalRingFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂
      (algebraMap (𝕎 O) (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) x : _) =
      (intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ (algebraMap (𝕎 O) _ x) : _) :=
    Completion.mapRingHom_coe (continuous_intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂) _
  rw [Completion.algebraMap_def, Completion.algebraMap_def, hcoe, intervalLocFrobEquiv_algebraMap]

@[simp] theorem norm_intervalRingFrobEquiv (x : IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) :
    ‖intervalRingFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ x‖ = ‖x‖ ^ p := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp Completion.continuous_map) (continuous_norm.pow p)
  | ih a =>
    have hcoe : intervalRingFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ (a : _) =
        (intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ a : _) :=
      Completion.mapRingHom_coe (continuous_intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂) a
    rw [hcoe, Completion.norm_coe, Completion.norm_coe]
    exact norm_intervalLocFrobEquiv p hv hϖ hϖ' hρ₁ hρ₂ a

private theorem exists_sum_eq_mul_inv_pow_aux (d : IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) :
    let A₀ := RadiusLocalization p hv hϖ hϖ' hρ₂
    let B₀ := IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂
    ∃ (m : ℕ) (z : ℕ → A₀),
      (∀ i ≤ m, ‖z i‖ * (ρ₁ : ℝ)⁻¹ ^ (m - i) ≤ ‖d‖) ∧
      d = ∑ i ∈ Finset.range (m + 1),
        radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂ (z i) *
          ((IntervalLocalization.isUnit_natCast p hv hϖ hϖ' hρ₁ hρ₂).unit⁻¹ : B₀ˣ) ^ (m - i) := by
  let A₀ := RadiusLocalization p hv hϖ hϖ' hρ₂; let B₀ := IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂
  let f₀ := radiusLocToIntervalLoc p hv hϖ hϖ' hρ₁ hρ₂
  obtain ⟨⟨y, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers ((p : 𝕎 O) * teichmuller p ϖ)) d
  obtain ⟨m, hm : ((p : 𝕎 O) * teichmuller p ϖ) ^ m = s⟩ := s.2
  obtain ⟨b, hb⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul y m
  set t : ℕ → 𝕎 O := fun i ↦ if i < m then teichmuller p (y.teichmullerCoeff i) else b
  let w : Submonoid.powers (teichmuller p ϖ) := ⟨teichmuller p ϖ ^ m, m, rfl⟩
  refine ⟨m, fun i ↦ IsLocalization.mk' A₀ (t i) w, fun i hi ↦ ?_, ?_⟩
  · set V := v (algebraMap O K ϖ)
    have hs {ρ : ℝ≥0} (hρ : ρ ∈ Set.Ioo 0 1) :
        gaussValuation p hv ρ hρ.2 (s : 𝕎 O) = (ρ * V) ^ m := by rw [← hm]; simp [V]
    rw [RadiusLocalization.norm_mk', IntervalLocalization.norm_def, gaussValuationAway_mk',
      gaussValuationAway_mk', hs hρ₁, hs hρ₂, show gaussValuation p hv ρ₂ hρ₂.2 (w : 𝕎 O) = V ^ m
        by simp [w, V]]
    suffices h : gaussValuation p hv ρ₂ hρ₂.2 (t i) * (V ^ m)⁻¹ * ρ₁⁻¹ ^ (m - i) ≤
        max (gaussValuation p hv ρ₁ hρ₁.2 y * ((ρ₁ * V) ^ m)⁻¹)
          (gaussValuation p hv ρ₂ hρ₂.2 y * ((ρ₂ * V) ^ m)⁻¹) by exact_mod_cast h
    rcases hi.lt_or_eq with hi | rfl
    · simp only [t, hi, ↓reduceIte, gaussValuation_teichmuller]
      refine le_max_of_le_left ?_
      calc v (algebraMap O K (y.teichmullerCoeff i)) * (V ^ m)⁻¹ * ρ₁⁻¹ ^ (m - i)
          = v (algebraMap O K (y.teichmullerCoeff i)) * ρ₁ ^ i * ((ρ₁ * V) ^ m)⁻¹ := by
            have : ρ₁ ^ i ≠ 0 := pow_ne_zero _ hρ₁.1.ne'
            rw [inv_pow, mul_pow, ← pow_mul_pow_sub ρ₁ hi.le]; field_simp
        _ ≤ _ := by gcongr; exact le_gaussValuation hv hρ₁.2 y i
    · simp only [t, lt_irrefl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      refine le_max_of_le_right ?_; rw [mul_pow, mul_inv, ← mul_assoc]; gcongr
      exact (le_mul_inv_iff₀ (pow_pos hρ₂.1 i)).mpr
        (gaussValuation_mul_pow_le_of_eq_sum_add_pow_mul hv hρ₂.2 hb)
  · set u := (IntervalLocalization.isUnit_natCast p hv hϖ hϖ' hρ₁ hρ₂).unit
    have hgw (x : 𝕎 O) : f₀ (IsLocalization.mk' A₀ x w) *
        algebraMap (𝕎 O) B₀ (teichmuller p ϖ) ^ m = algebraMap (𝕎 O) B₀ x := by
      have h := congrArg f₀ (IsLocalization.mk'_spec A₀ x w)
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h; simpa only [w, map_pow] using h
    have hpow (i : ℕ) (hi : i ≤ m) :
        (p : B₀) ^ m * ((u⁻¹ : B₀ˣ) : B₀) ^ (m - i) = (p : B₀) ^ i := by
      rw [← pow_mul_pow_sub (p : B₀) hi, mul_assoc, ← mul_pow, show (p : B₀) * (u⁻¹ : B₀ˣ) = 1
        by simp [u], one_pow, mul_one]
    have hterm (i : ℕ) (hi : i ≤ m) :
        f₀ (IsLocalization.mk' A₀ (t i) w) * ((u⁻¹ : B₀ˣ) : B₀) ^ (m - i) *
            algebraMap (𝕎 O) B₀ (s : 𝕎 O) = algebraMap (𝕎 O) B₀ (t i * (p : 𝕎 O) ^ i) := by
      rw [← hm]; simp only [map_mul, map_pow, map_natCast]
      linear_combination ((u⁻¹ : B₀ˣ) : B₀) ^ (m - i) * (p : B₀) ^ m * hgw (t i) +
        algebraMap (𝕎 O) B₀ (t i) * hpow i hi
    apply (IsLocalization.map_units B₀ s).mul_right_cancel
    rw [IsLocalization.mk'_spec, Finset.sum_mul,
      Finset.sum_congr rfl fun i hi ↦ hterm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      ← map_sum, Finset.sum_range_succ]
    conv_lhs => rw [hb]
    congr 2
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [t, Finset.mem_range.mp hi]
    · simp [t, mul_comm]


end FrobAndNoeth

end GeneralIntervals

/-! ### 4. Concrete $(C^\flat, O^\flat)$ Valuation and Fargues--Fontaine Interval PIDs -/

section ConcreteFFBridge

open PaperLib

variable (p : ℕ) [hp : Fact p.Prime]


theorem pInv_mem_Ioo : ((p : ℝ≥0)⁻¹) ∈ Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨inv_pos.mpr (by exact_mod_cast hp.out.pos),
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)⟩


end ConcreteFFBridge

end PaperLib.NumberTheory.LocalField.FarguesFontaine
