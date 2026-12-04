module

public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.Augmentation
public import PaperLib.NumberTheory.LocalField.MessingCrystal.DividedPowerThickening

import Mathlib.RingTheory.PowerSeries.Log

/-!
# Divided-Power Exponential and Logarithm on Nilpotent PD-Thickenings

This module develops the divided-power exponential `exp_γ(x) = ∑_{n ≥ 0} γ_n(x)` and logarithm
`log_γ(1 + y) = ∑_{k ≥ 1} (-1)^{k-1} (k-1)! γ_k(y)` on any divided-power nilpotent ideal
`(I, γ)` and establishes the natural group isomorphism `Multiplicative T.I ≃* T.oneAddSubgroup`
(`exp_γ : (I, +) ≃* (1 + I, *)`) for every `T : NilpotentPDThickening A hJ` with
`T.IsPDNilpotent`.

## Main declarations

* `MessingCrystal.pdExpTrunc`, `MessingCrystal.pdLogTrunc`: truncated PD exponential and logarithm
  polynomials.
* `MessingCrystal.pdExpElem`, `MessingCrystal.pdLogElem`: PD exponential and logarithm elements
  on PD-nilpotent ideals, independent of truncation threshold.
* `MessingCrystal.pdExpElem_add`, `MessingCrystal.pdLogElem_pdExpElem`,
  `MessingCrystal.pdExpElem_pdLogElem`, `MessingCrystal.pdLogElem_mul`: functional equations and
  two-sided inverse identities proved universally via `DividedPowerAlgebra ℤ ℤ` and `PowerSeries ℚ`.
* `MessingCrystal.map_pdExpElem`, `MessingCrystal.map_pdLogElem`: naturality under divided-power
  morphisms.
* `MessingCrystal.pdExp`, `MessingCrystal.pdLog`, `MessingCrystal.pdExpEquiv`,
  `MessingCrystal.pdExpEquiv_naturality`: the natural group isomorphism `(T.I, +) ≃* (1 + T.I, *)`.
* `MessingCrystal.dualNumber_pdExpElem`, `MessingCrystal.dualNumber_pdLogElem`: explicit evaluation
  witnesses `exp_γ(r • ε) = 1 + r • ε` and `log_γ(1 + r • ε) = r • ε` on `DualNumber R`.

## References

* P. Berthelot and A. Ogus, *Notes on Crystalline Cohomology*, Princeton Univ. Press, 1978, §3.
* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. III.
-/

public section

noncomputable section

open DividedPowers Finset PowerSeries

namespace MessingCrystal

universe u v w v' w'

section UniversalPowerSeries

private def spanLinearMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    R →ₗ[R] S where
  toFun r := algebraMap R S r * x
  map_add' a b := by rw [map_add, add_mul]
  map_smul' r a := by dsimp; rw [map_mul, Algebra.smul_def, mul_assoc]

private instance instDecidableMemTopPowerSeries :
    DecidablePred (fun x : PowerSeries ℚ ↦ x ∈ (⊤ : Ideal (PowerSeries ℚ))) :=
  fun _ ↦ isTrue Submodule.mem_top

private def dpaZToPowerSeriesRat :
    DividedPowerAlgebra ℤ ℤ →ₐ[ℤ] PowerSeries ℚ :=
  DividedPowerAlgebra.lift (DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal (PowerSeries ℚ)))
    (spanLinearMap (PowerSeries.X : PowerSeries ℚ))
    (fun _ ↦ Submodule.mem_top)

private lemma ringInverse_factorial_powerSeries (k : ℕ) :
    Ring.inverse (k.factorial : PowerSeries ℚ) =
      algebraMap ℚ (PowerSeries ℚ) (k.factorial : ℚ)⁻¹ := by
  let u : (PowerSeries ℚ)ˣ :=
    { val := (k.factorial : PowerSeries ℚ)
      inv := algebraMap ℚ (PowerSeries ℚ) (k.factorial : ℚ)⁻¹
      val_inv := by
        rw [← map_natCast (algebraMap ℚ (PowerSeries ℚ)), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
      inv_val := by
        rw [← map_natCast (algebraMap ℚ (PowerSeries ℚ)), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one] }
  exact Ring.inverse_unit u

private theorem dpaZToPowerSeriesRat_dp_one (n : ℕ) :
    dpaZToPowerSeriesRat (DividedPowerAlgebra.dp ℤ n (1 : ℤ)) =
      (algebraMap ℚ (PowerSeries ℚ) (1 / (n.factorial : ℚ))) *
        (PowerSeries.X : PowerSeries ℚ) ^ n := by
  rw [dpaZToPowerSeriesRat, DividedPowerAlgebra.lift_apply_dp]
  simp [spanLinearMap, DividedPowers.RatAlgebra.dpow_apply, one_div,
    ringInverse_factorial_powerSeries]

private theorem coeff_dpaZToPowerSeriesRat_dp_one (n k : ℕ) :
    PowerSeries.coeff k (dpaZToPowerSeriesRat (DividedPowerAlgebra.dp ℤ n (1 : ℤ))) =
      if k = n then (1 / (n.factorial : ℚ)) else 0 := by
  rw [dpaZToPowerSeriesRat_dp_one, ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C_mul_X_pow]

private theorem exists_sum_dp_one_eq (z : DividedPowerAlgebra ℤ ℤ) :
    ∃ (s : Finset ℕ) (c : ℕ → ℤ),
      z = ∑ d ∈ s, c d • DividedPowerAlgebra.dp ℤ d (1 : ℤ) := by
  induction z using DividedPowerAlgebra.induction_on with
  | C a =>
    refine ⟨{0}, fun _ ↦ a, ?_⟩
    simp [DividedPowerAlgebra.dp_zero]
  | add f g ihf ihg =>
    classical
    obtain ⟨sf, cf, rfl⟩ := ihf
    obtain ⟨sg, cg, rfl⟩ := ihg
    refine ⟨sf ∪ sg, fun d ↦ (if d ∈ sf then cf d else 0) + (if d ∈ sg then cg d else 0), ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
    congr 1 <;>
      simp_rw [ite_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter]
    · rw [Finset.union_inter_cancel_left]
    · rw [Finset.union_inter_cancel_right]
  | dp f n m ih =>
    classical
    obtain ⟨sf, cf, rfl⟩ := ih
    have hm : DividedPowerAlgebra.dp ℤ n m =
        m ^ n • DividedPowerAlgebra.dp ℤ n (1 : ℤ) := by
      have := DividedPowerAlgebra.dp_smul (R := ℤ) (r := m) (n := n) (m := (1 : ℤ))
      simpa using this
    rw [hm, Finset.sum_mul]
    have hterm : ∀ d ∈ sf,
        (cf d • DividedPowerAlgebra.dp ℤ d (1 : ℤ)) *
          (m ^ n • DividedPowerAlgebra.dp ℤ n (1 : ℤ)) =
          (cf d * m ^ n * ((d + n).choose d : ℤ)) •
            DividedPowerAlgebra.dp ℤ (d + n) (1 : ℤ) := by
      intro d _
      rw [smul_mul_smul_comm, DividedPowerAlgebra.dp_mul, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
    refine ⟨sf.image (· + n), fun k ↦ if n ≤ k ∧ k - n ∈ sf then
        cf (k - n) * m ^ n * ((k - n + n).choose (k - n) : ℤ) else 0, ?_⟩
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp only
    simp [hd]

private theorem constantCoeff_dpaZToPowerSeriesRat_of_mem_aug
    {z : DividedPowerAlgebra ℤ ℤ} (hz : z ∈ DividedPowerAlgebra.augmentationIdeal ℤ ℤ) :
    PowerSeries.constantCoeff (dpaZToPowerSeriesRat z) = 0 := by
  classical
  obtain ⟨s, c, rfl⟩ := exists_sum_dp_one_eq z
  rw [DividedPowerAlgebra.mem_augmentationIdeal, map_sum] at hz
  simp_rw [map_smul, DividedPowerAlgebra.augmentation_dp, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq'] at hz
  rw [map_sum, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
  simp_rw [map_smul, map_zsmul, coeff_dpaZToPowerSeriesRat_dp_one, zsmul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq]
  split_ifs at hz ⊢
  · simp [hz]
  · rfl

private theorem mem_filtration_of_coeff_dpaZToPowerSeriesRat_eq_zero {N : ℕ}
    {z : DividedPowerAlgebra ℤ ℤ}
    (hcoeff : ∀ k < N, PowerSeries.coeff k (dpaZToPowerSeriesRat z) = 0) :
    z ∈ PaperLib.DividedPowers.filtration
      (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ) N := by
  classical
  obtain ⟨s, c, rfl⟩ := exists_sum_dp_one_eq z
  have hbelow : ∀ d ∈ s, d < N → c d = 0 := by
    intro d hd hdN
    have h0 := hcoeff d hdN
    rw [map_sum, map_sum] at h0
    simp_rw [map_smul, map_zsmul, coeff_dpaZToPowerSeriesRat_dp_one,
      zsmul_eq_mul, mul_ite, mul_zero] at h0
    have hsum : ∑ x ∈ s, (if d = x then (c x : ℚ) * (1 / (x.factorial : ℚ)) else 0) =
        (c d : ℚ) * (1 / (d.factorial : ℚ)) := by
      rw [Finset.sum_ite_eq]
      simp [hd]
    rw [hsum] at h0
    have hfac : (1 / (d.factorial : ℚ)) ≠ 0 := by positivity
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hfac)
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  by_cases hdN : d < N
  · rw [hbelow d hd hdN, zero_smul]
    exact Ideal.zero_mem _
  · refine Submodule.smul_of_tower_mem _ _ ?_
    have hmem : DividedPowerAlgebra.dp ℤ d (1 : ℤ) =
        (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow d
          (DividedPowerAlgebra.dp ℤ 1 1) := by
      simp [Nat.uniformBell_one_right]
    rw [hmem]
    exact PaperLib.DividedPowers.dpow_mem_filtration
      (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ) (by omega)
      (DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero (1 : ℤ))

private def pdExpTruncDPA (N : ℕ) (u : DividedPowerAlgebra ℤ ℤ) : DividedPowerAlgebra ℤ ℤ :=
  ∑ n ∈ range N, (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow n u

private def pdLogTruncDPA (N : ℕ) (v : DividedPowerAlgebra ℤ ℤ) : DividedPowerAlgebra ℤ ℤ :=
  ∑ k ∈ Ico 1 N, ((-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ)) •
    (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow k v

private theorem isDPMorphism_dpaZToPowerSeriesRat :
    (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).IsDPMorphism
      (DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal (PowerSeries ℚ)))
      dpaZToPowerSeriesRat.toRingHom :=
  DividedPowerAlgebra.isDPMorphism_lift _ _ _

private theorem coeff_pow_eq_zero_of_constantCoeff_zero {F : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F = 0) : ∀ {d k : ℕ}, k < d → PowerSeries.coeff k (F ^ d) = 0
  | 0, _, hk => by omega
  | d + 1, k, hk => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    rcases eq_or_ne ab.2 0 with hb | hb
    · have hc0 : PowerSeries.coeff 0 F = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff]
      rw [hb, hc0, mul_zero]
    · rw [coeff_pow_eq_zero_of_constantCoeff_zero hF (by omega), zero_mul]

private theorem coeff_lt_subst_eq_sum {P F : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F = 0) {N m : ℕ} (hm : m < N) :
    PowerSeries.coeff m (P.subst F) =
      ∑ d ∈ range N, PowerSeries.coeff d P * PowerSeries.coeff m (F ^ d) := by
  have hsubst : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF
  rw [PowerSeries.coeff_subst' hsubst P m]
  refine (finsum_eq_sum_of_support_subset
    (fun d ↦ PowerSeries.coeff d P • PowerSeries.coeff m (F ^ d))
    (s := range N) (fun d hd ↦ ?_)).trans ?_
  · rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hdN
    exact hd (by rw [coeff_pow_eq_zero_of_constantCoeff_zero hF (by omega), smul_zero])
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_eq_mul]

private theorem coeff_lt_exp_trunc_dpa (N : ℕ) {u : DividedPowerAlgebra ℤ ℤ}
    (hu : u ∈ DividedPowerAlgebra.augmentationIdeal ℤ ℤ) {m : ℕ} (hm : m < N) :
    PowerSeries.coeff m (dpaZToPowerSeriesRat (pdExpTruncDPA N u)) =
      PowerSeries.coeff m ((PowerSeries.exp ℚ).subst (dpaZToPowerSeriesRat u)) := by
  have hcu : PowerSeries.constantCoeff (dpaZToPowerSeriesRat u) = 0 :=
    constantCoeff_dpaZToPowerSeriesRat_of_mem_aug hu
  rw [pdExpTruncDPA, map_sum, map_sum, coeff_lt_subst_eq_sum hcu hm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdp := isDPMorphism_dpaZToPowerSeriesRat.map_dpow hu (n := n)
  dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hdp
  change PowerSeries.coeff m (dpaZToPowerSeriesRat
      ((DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow n u)) = _
  rw [hdp, DividedPowers.RatAlgebra.dpow_apply]
  simp only [Submodule.mem_top, ite_true, ringInverse_factorial_powerSeries]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_exp]
  rw [Finset.sum_eq_single (0, m)
    (fun ab hab hne ↦ by
      have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      have ha : ab.1 ≠ 0 := by intro h; apply hne; ext <;> omega
      rw [← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C]
      simp [ha])
    (fun h0 ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add m)) h0)]
  rw [← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C]
  simp [one_div]

private theorem coeff_lt_log_trunc_dpa (N : ℕ) {v : DividedPowerAlgebra ℤ ℤ}
    (hv : v ∈ DividedPowerAlgebra.augmentationIdeal ℤ ℤ) {m : ℕ} (hm : m < N) :
    PowerSeries.coeff m (dpaZToPowerSeriesRat (pdLogTruncDPA N v)) =
      PowerSeries.coeff m ((PowerSeries.log ℚ).subst (dpaZToPowerSeriesRat v)) := by
  have hcv : PowerSeries.constantCoeff (dpaZToPowerSeriesRat v) = 0 :=
    constantCoeff_dpaZToPowerSeriesRat_of_mem_aug hv
  rw [pdLogTruncDPA, map_sum, map_sum, coeff_lt_subst_eq_sum hcv hm]
  by_cases hN0 : N = 0
  · subst hN0; omega
  have h0 : ∑ d ∈ range N, PowerSeries.coeff d (PowerSeries.log ℚ) *
        PowerSeries.coeff m (dpaZToPowerSeriesRat v ^ d) =
      ∑ k ∈ Ico 1 N, PowerSeries.coeff k (PowerSeries.log ℚ) *
        PowerSeries.coeff m (dpaZToPowerSeriesRat v ^ k) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN0)]
    simp [PowerSeries.coeff_log]
  rw [h0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hdp := isDPMorphism_dpaZToPowerSeriesRat.map_dpow hv (n := k)
  dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hdp
  rw [map_zsmul, map_zsmul, zsmul_eq_mul]
  change (((-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) : ℤ) : ℚ) *
      PowerSeries.coeff m (dpaZToPowerSeriesRat
        ((DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow k v)) = _
  rw [hdp, DividedPowers.RatAlgebra.dpow_apply]
  simp only [Submodule.mem_top, ite_true, ringInverse_factorial_powerSeries]
  have hk0_ne : k ≠ 0 := by omega
  rw [PowerSeries.coeff_log]
  simp only [hk0_ne, ite_false, Algebra.algebraMap_self, RingHom.id_apply]
  have hpow : PowerSeries.coeff m ((algebraMap ℚ (PowerSeries ℚ) (k.factorial : ℚ)⁻¹) *
      dpaZToPowerSeriesRat v ^ k) =
      (k.factorial : ℚ)⁻¹ * PowerSeries.coeff m (dpaZToPowerSeriesRat v ^ k) := by
    rw [← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C_mul]
  rw [hpow, ← mul_assoc]
  congr 1
  push_cast
  have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.factorial_succ, Nat.cast_mul]
  have hsign : (-1 : ℚ) ^ (k + 1) = (-1 : ℚ) ^ (k - 1) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_add]
  have hfac' : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac, hsign]
  field_simp

private theorem subst_congr_lt {P F G : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F = 0) (hG : PowerSeries.constantCoeff G = 0)
    {N : ℕ} (hFG : ∀ k < N, PowerSeries.coeff k F = PowerSeries.coeff k G) :
    ∀ m < N, PowerSeries.coeff m (P.subst F) = PowerSeries.coeff m (P.subst G) := by
  have hpow : ∀ d k, k < N → PowerSeries.coeff k (F ^ d) = PowerSeries.coeff k (G ^ d) := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hk
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      rw [ih ab.1 (by omega), hFG ab.2 (by omega)]
  intro m hm
  rw [coeff_lt_subst_eq_sum hF hm, coeff_lt_subst_eq_sum hG hm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [hpow d m hm]

private theorem log_exp_trunc_dpa_mem_filtration (N : ℕ) :
    pdLogTruncDPA N (pdExpTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1) - 1) -
      DividedPowerAlgebra.dp ℤ 1 1 ∈
        PaperLib.DividedPowers.filtration
          (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ) N := by
  refine mem_filtration_of_coeff_dpaZToPowerSeriesRat_eq_zero fun k hk ↦ ?_
  have hx : DividedPowerAlgebra.dp ℤ 1 (1 : ℤ) ∈ DividedPowerAlgebra.augmentationIdeal ℤ ℤ :=
    DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero 1
  have hexp_sub : pdExpTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1) - 1 ∈
      DividedPowerAlgebra.augmentationIdeal ℤ ℤ := by
    rw [DividedPowerAlgebra.mem_augmentationIdeal, map_sub, map_one, pdExpTruncDPA, map_sum]
    by_cases hN0 : N = 0
    · subst hN0; omega
    have h0 : ∑ n ∈ range N, DividedPowerAlgebra.augmentation ℤ ℤ
          ((DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow n
            (DividedPowerAlgebra.dp ℤ 1 1)) = 1 := by
      rw [Finset.sum_eq_single 0
        (fun n _ hn ↦ by
          rw [← DividedPowerAlgebra.mem_augmentationIdeal]
          exact (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow_mem hn hx)
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)) h0)]
      rw [(DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow_zero hx, map_one]
    rw [h0, sub_self]
  have hX : dpaZToPowerSeriesRat (DividedPowerAlgebra.dp ℤ 1 (1 : ℤ)) = PowerSeries.X := by
    rw [dpaZToPowerSeriesRat_dp_one]
    simp
  have hlog_sub : PowerSeries.constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  have hcomp : PowerSeries.coeff k (dpaZToPowerSeriesRat
      (pdLogTruncDPA N (pdExpTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1) - 1))) =
      PowerSeries.coeff k PowerSeries.X := by
    rw [coeff_lt_log_trunc_dpa N hexp_sub hk]
    have hcongr := subst_congr_lt (P := PowerSeries.log ℚ)
      (constantCoeff_dpaZToPowerSeriesRat_of_mem_aug hexp_sub) hlog_sub (N := N)
      (fun j hj ↦ by
        rw [map_sub, map_one, map_sub, map_sub, coeff_lt_exp_trunc_dpa N hx hj, hX,
          PowerSeries.X_subst])
      k hk
    rw [hcongr, PowerSeries.subst_log_exp_sub_one ℚ]
  rw [map_sub, map_sub, hcomp, hX, sub_self]

private theorem exp_log_trunc_dpa_mem_filtration (N : ℕ) :
    pdExpTruncDPA N (pdLogTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1)) -
      (1 + DividedPowerAlgebra.dp ℤ 1 1) ∈
        PaperLib.DividedPowers.filtration
          (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ) N := by
  refine mem_filtration_of_coeff_dpaZToPowerSeriesRat_eq_zero fun k hk ↦ ?_
  have hx : DividedPowerAlgebra.dp ℤ 1 (1 : ℤ) ∈ DividedPowerAlgebra.augmentationIdeal ℤ ℤ :=
    DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero 1
  have hlog_mem : pdLogTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1) ∈
      DividedPowerAlgebra.augmentationIdeal ℤ ℤ := by
    refine Ideal.sum_mem _ fun j hj ↦ zsmul_mem ?_ _
    exact (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow_mem
      (by have := (Finset.mem_Ico.mp hj).1; omega) hx
  have hX : dpaZToPowerSeriesRat (DividedPowerAlgebra.dp ℤ 1 (1 : ℤ)) = PowerSeries.X := by
    rw [dpaZToPowerSeriesRat_dp_one]
    simp
  have hcomp : PowerSeries.coeff k (dpaZToPowerSeriesRat
      (pdExpTruncDPA N (pdLogTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1)))) =
      PowerSeries.coeff k (1 + PowerSeries.X) := by
    rw [coeff_lt_exp_trunc_dpa N hlog_mem hk]
    have hcongr := subst_congr_lt (P := PowerSeries.exp ℚ)
      (constantCoeff_dpaZToPowerSeriesRat_of_mem_aug hlog_mem)
      (PowerSeries.constantCoeff_log (A := ℚ)) (N := N)
      (fun j hj ↦ by
        rw [coeff_lt_log_trunc_dpa N hx hj, hX, PowerSeries.X_subst])
      k hk
    rw [hcongr, PowerSeries.subst_exp_log ℚ]
  rw [map_sub, map_add, map_one, map_sub, hcomp, hX, sub_self]

end UniversalPowerSeries

section GeneralExpLog

variable {S : Type*} [CommRing S] {I : Ideal S} (hI : DividedPowers I)

/-- Truncated divided-power exponential polynomial `∑_{n < N} γ_n(x)` in `S`. -/
def pdExpTrunc (N : ℕ) (x : S) : S :=
  ∑ n ∈ Finset.range N, hI.dpow n x

theorem pdExpTrunc_def (N : ℕ) (x : S) :
    pdExpTrunc hI N x = ∑ n ∈ Finset.range N, hI.dpow n x := by rfl

/-- Truncated divided-power logarithm polynomial `∑_{1 ≤ k < N} (-1)^{k-1} (k-1)! γ_k(y)` in `S`. -/
def pdLogTrunc (N : ℕ) (y : S) : S :=
  ∑ k ∈ Finset.Ico 1 N, ((-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ)) • hI.dpow k y

theorem pdLogTrunc_def (N : ℕ) (y : S) :
    pdLogTrunc hI N y =
      ∑ k ∈ Finset.Ico 1 N, ((-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ)) • hI.dpow k y := by
  rfl

theorem pdExpTrunc_eq_of_le {M N : ℕ} (hMN : M ≤ N)
    (hM : PaperLib.DividedPowers.filtration hI M = ⊥) {x : S} (hx : x ∈ I) :
    pdExpTrunc hI N x = pdExpTrunc hI M x := by
  rw [pdExpTrunc_def, pdExpTrunc_def, ← Finset.sum_sdiff (Finset.range_mono hMN)]
  have hzero : ∑ n ∈ Finset.range N \ Finset.range M, hI.dpow n x = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnM : M ≤ n := by
      have := Finset.mem_sdiff.mp hn
      simp only [Finset.mem_range, not_lt] at this
      exact this.2
    exact Ideal.mem_bot.mp (hM ▸ PaperLib.DividedPowers.dpow_mem_filtration hI hnM hx)
  rw [hzero, zero_add]

theorem pdLogTrunc_eq_of_le {M N : ℕ} (hMN : M ≤ N)
    (hM : PaperLib.DividedPowers.filtration hI M = ⊥) {y : S} (hy : y ∈ I) :
    pdLogTrunc hI N y = pdLogTrunc hI M y := by
  rw [pdLogTrunc_def, pdLogTrunc_def]
  have hsub : Finset.Ico 1 M ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_right hMN
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ k ∈ Finset.Ico 1 N \ Finset.Ico 1 M,
      ((-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ)) • hI.dpow k y = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_sdiff.mp hk
    simp only [Finset.mem_Ico, not_and, not_lt] at hk'
    have hkM : M ≤ k := hk'.2 hk'.1.1
    rw [show hI.dpow k y = 0 from
      Ideal.mem_bot.mp (hM ▸ PaperLib.DividedPowers.dpow_mem_filtration hI hkM hy), smul_zero]
  rw [hzero, zero_add]

private noncomputable def pdNilpIdx (hI : DividedPowers I)
    [hNil : PaperLib.DividedPowers.IsNilpotent hI] : ℕ :=
  @Nat.find _ (Classical.decPred _) hNil.exists_filtration_eq_bot

variable [hNil : PaperLib.DividedPowers.IsNilpotent hI]

private theorem pdNilpIdx_ne_zero : pdNilpIdx hI ≠ 0 :=
  (@Nat.find_spec _ (Classical.decPred _) hNil.exists_filtration_eq_bot).1

private theorem filtration_pdNilpIdx : PaperLib.DividedPowers.filtration hI (pdNilpIdx hI) = ⊥ :=
  (@Nat.find_spec _ (Classical.decPred _) hNil.exists_filtration_eq_bot).2

/-- Divided-power exponential `exp_γ(x) = ∑_{n ≥ 0} γ_n(x)` on a PD-nilpotent ideal `(I, hI)`. -/
def pdExpElem (x : S) : S :=
  pdExpTrunc hI (pdNilpIdx hI) x

/-- Divided-power logarithm `log_γ(1 + y) = ∑_{k ≥ 1} (-1)^{k-1} (k-1)! γ_k(y)` on a PD-nilpotent
ideal `(I, hI)`. -/
def pdLogElem (y : S) : S :=
  pdLogTrunc hI (pdNilpIdx hI) y

/-- `pdExpElem hI x` can be computed by truncating at any stage `N` where
`PaperLib.DividedPowers.filtration hI N = ⊥`. -/
theorem pdExpElem_eq_trunc {N : ℕ} (hN : PaperLib.DividedPowers.filtration hI N = ⊥)
    {x : S} (hx : x ∈ I) :
    pdExpElem hI x = pdExpTrunc hI N x := by
  rcases le_or_gt (pdNilpIdx hI) N with h | h
  · exact (pdExpTrunc_eq_of_le hI h (filtration_pdNilpIdx hI) hx).symm
  · exact pdExpTrunc_eq_of_le hI h.le hN hx

/-- `pdLogElem hI y` can be computed by truncating at any stage `N` where
`PaperLib.DividedPowers.filtration hI N = ⊥`. -/
theorem pdLogElem_eq_trunc {N : ℕ} (hN : PaperLib.DividedPowers.filtration hI N = ⊥)
    {y : S} (hy : y ∈ I) :
    pdLogElem hI y = pdLogTrunc hI N y := by
  rcases le_or_gt (pdNilpIdx hI) N with h | h
  · exact (pdLogTrunc_eq_of_le hI h (filtration_pdNilpIdx hI) hy).symm
  · exact pdLogTrunc_eq_of_le hI h.le hN hy

@[simp, grind =]
theorem pdExpElem_zero : pdExpElem hI 0 = 1 := by
  rw [pdExpElem_eq_trunc hI (filtration_pdNilpIdx hI) I.zero_mem, pdExpTrunc_def]
  have hpos : 0 < pdNilpIdx hI := Nat.pos_of_ne_zero (pdNilpIdx_ne_zero hI)
  rw [Finset.sum_eq_single 0
    (fun n _ hn ↦ hI.dpow_eval_zero hn)
    (fun h0 ↦ absurd (Finset.mem_range.mpr hpos) h0), hI.dpow_zero I.zero_mem]

@[simp, grind =]
theorem pdLogElem_zero : pdLogElem hI 0 = 0 := by
  rw [pdLogElem_eq_trunc hI (filtration_pdNilpIdx hI) I.zero_mem, pdLogTrunc_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
  rw [hI.dpow_eval_zero hk0, smul_zero]

theorem pdExpElem_add {x y : S} (hx : x ∈ I) (hy : y ∈ I) :
    pdExpElem hI (x + y) = pdExpElem hI x * pdExpElem hI y := by
  let N := pdNilpIdx hI
  have hN : PaperLib.DividedPowers.filtration hI N = ⊥ := filtration_pdNilpIdx hI
  have h2N : PaperLib.DividedPowers.filtration hI (N + N) = ⊥ :=
    le_bot_iff.mp (hN ▸ PaperLib.DividedPowers.filtration_le_of_le hI (Nat.le_add_right N N))
  rw [pdExpElem_eq_trunc hI h2N (I.add_mem hx hy),
    pdExpElem_eq_trunc hI hN hx, pdExpElem_eq_trunc hI hN hy,
    pdExpTrunc_def, pdExpTrunc_def, pdExpTrunc_def, Finset.sum_mul]
  have hcoeff : ∀ n, hI.dpow n (x + y) =
      ∑ ab ∈ Finset.antidiagonal n, hI.dpow ab.1 x * hI.dpow ab.2 y :=
    fun n ↦ hI.dpow_add hx hy
  simp_rw [hcoeff, Finset.mul_sum]
  have hkill : ∀ n ∈ Finset.range (N + N),
      ∑ ab ∈ Finset.antidiagonal n, hI.dpow ab.1 x * hI.dpow ab.2 y =
        ∑ ab ∈ (Finset.antidiagonal n).filter (fun ab ↦ ab.1 < N ∧ ab.2 < N),
          hI.dpow ab.1 x * hI.dpow ab.2 y := by
    intro n _
    refine (Finset.sum_filter_of_ne fun ab _ hne ↦ ?_).symm
    by_contra! hnot
    rcases lt_or_ge ab.1 N with h1 | h1
    · have h2 : N ≤ ab.2 := hnot h1
      have hz : hI.dpow ab.2 y = 0 :=
        Ideal.mem_bot.mp (hN ▸ PaperLib.DividedPowers.dpow_mem_filtration hI h2 hy)
      exact hne (by simp [hz])
    · have hz : hI.dpow ab.1 x = 0 :=
        Ideal.mem_bot.mp (hN ▸ PaperLib.DividedPowers.dpow_mem_filtration hI h1 hx)
      exact hne (by simp [hz])
  rw [Finset.sum_congr rfl hkill, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2.1, p.2.2⟩)
    (fun q ↦ ⟨q.1 + q.2, (q.1, q.2)⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
      Finset.mem_range] at hp ⊢
    exact ⟨hp.2.2.1, hp.2.2.2⟩
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
      Finset.mem_antidiagonal] at hq ⊢
    exact ⟨Nat.add_lt_add hq.1 hq.2, trivial, hq.1, hq.2⟩
  · rcases p with ⟨n, a, b⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
      Finset.mem_range] at hp
    obtain ⟨_, hab, _, _⟩ := hp
    dsimp at hab ⊢
    subst hab
    rfl
  · rfl

/-- For `x ∈ I`, `pdExpElem hI x - 1 ∈ I`. -/
theorem pdExpElem_sub_one_mem {x : S} (hx : x ∈ I) :
    pdExpElem hI x - 1 ∈ I := by
  let N := pdNilpIdx hI
  have hpos : 0 < N := Nat.pos_of_ne_zero (pdNilpIdx_ne_zero hI)
  rw [pdExpElem_eq_trunc hI (filtration_pdNilpIdx hI) hx, pdExpTrunc_def,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos,
    hI.dpow_zero hx, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun k hk ↦ hI.dpow_mem (by have := (Finset.mem_Ico.mp hk).1; omega) hx

/-- For `y ∈ I`, `pdLogElem hI y ∈ I`. -/
theorem pdLogElem_mem {y : S} (hy : y ∈ I) :
    pdLogElem hI y ∈ I := by
  rw [pdLogElem_eq_trunc hI (filtration_pdNilpIdx hI) hy, pdLogTrunc_def]
  refine Ideal.sum_mem _ fun k hk ↦ zsmul_mem ?_ _
  exact hI.dpow_mem (by have := (Finset.mem_Ico.mp hk).1; omega) hy

/-- `pdExpElem hI x` is a unit with inverse `pdExpElem hI (-x)`. -/
theorem isUnit_pdExpElem {x : S} (hx : x ∈ I) :
    IsUnit (pdExpElem hI x) := by
  refine ⟨⟨pdExpElem hI x, pdExpElem hI (-x), ?_, ?_⟩, rfl⟩
  · rw [← pdExpElem_add hI hx (I.neg_mem hx), add_neg_cancel, pdExpElem_zero]
  · rw [← pdExpElem_add hI (I.neg_mem hx) hx, neg_add_cancel, pdExpElem_zero]

/-- Two-sided inverse relation `log_γ(exp_γ(x) - 1) = x` on PD-nilpotent ideals. -/
theorem pdLogElem_pdExpElem {x : S} (hx : x ∈ I) :
    pdLogElem hI (pdExpElem hI x - 1) = x := by
  let N := pdNilpIdx hI
  have hN : PaperLib.DividedPowers.filtration hI N = ⊥ := filtration_pdNilpIdx hI
  let φ : DividedPowerAlgebra ℤ ℤ →ₐ[ℤ] S :=
    DividedPowerAlgebra.lift hI (spanLinearMap x)
      (fun k ↦ Ideal.mul_mem_left I (algebraMap ℤ S k) hx)
  have hφ_dp : (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).IsDPMorphism hI φ.toRingHom :=
    DividedPowerAlgebra.isDPMorphism_lift _ _ _
  have hφ_x : φ (DividedPowerAlgebra.dp ℤ 1 (1 : ℤ)) = x := by
    simp [φ, DividedPowerAlgebra.lift_apply_dp, spanLinearMap, hI.dpow_one hx]
  have hφ_exp : φ (pdExpTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1)) =
      pdExpElem hI x := by
    rw [pdExpTruncDPA, map_sum, pdExpElem_eq_trunc hI hN hx, pdExpTrunc_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hdp := hφ_dp.map_dpow (DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero (1 : ℤ))
      (n := n)
    simpa [hφ_x] using hdp
  have hexp_aug : pdExpTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1) - 1 ∈
      DividedPowerAlgebra.augmentationIdeal ℤ ℤ := by
    rw [DividedPowerAlgebra.mem_augmentationIdeal, map_sub, map_one, pdExpTruncDPA, map_sum]
    have hpos : 0 < N := Nat.pos_of_ne_zero (pdNilpIdx_ne_zero hI)
    have hdp1_aug : DividedPowerAlgebra.dp ℤ 1 (1 : ℤ) ∈
        DividedPowerAlgebra.augmentationIdeal ℤ ℤ :=
      DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero 1
    have h0 : ∑ n ∈ Finset.range N, DividedPowerAlgebra.augmentation ℤ ℤ
          ((DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow n
            (DividedPowerAlgebra.dp ℤ 1 1)) = 1 := by
      rw [Finset.sum_eq_single 0
        (fun n _ hn ↦ by
          rw [← DividedPowerAlgebra.mem_augmentationIdeal]
          exact (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow_mem hn hdp1_aug)
        (fun h0 ↦ absurd (Finset.mem_range.mpr hpos) h0)]
      rw [(DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow_zero hdp1_aug, map_one]
    rw [h0, sub_self]
  have hφ_log : φ (pdLogTruncDPA N (pdExpTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1) - 1)) =
      pdLogElem hI (pdExpElem hI x - 1) := by
    rw [pdLogTruncDPA, map_sum,
      pdLogElem_eq_trunc hI hN (pdExpElem_sub_one_mem hI hx), pdLogTrunc_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul]
    congr 1
    have hdp := hφ_dp.map_dpow hexp_aug (n := k)
    simpa [hφ_exp] using hdp
  have hmem := PaperLib.DividedPowers.IsDPMorphism.map_filtration_le hφ_dp N
    (Ideal.mem_map_of_mem φ.toRingHom (log_exp_trunc_dpa_mem_filtration N))
  rw [hN, Ideal.mem_bot, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ_log, hφ_x,
    sub_eq_zero] at hmem
  exact hmem

/-- Two-sided inverse relation `exp_γ(log_γ(1 + y)) = 1 + y` on PD-nilpotent ideals. -/
theorem pdExpElem_pdLogElem {y : S} (hy : y ∈ I) :
    pdExpElem hI (pdLogElem hI y) = 1 + y := by
  let N := pdNilpIdx hI
  have hN : PaperLib.DividedPowers.filtration hI N = ⊥ := filtration_pdNilpIdx hI
  let φ : DividedPowerAlgebra ℤ ℤ →ₐ[ℤ] S :=
    DividedPowerAlgebra.lift hI (spanLinearMap y)
      (fun k ↦ Ideal.mul_mem_left I (algebraMap ℤ S k) hy)
  have hφ_dp : (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).IsDPMorphism hI φ.toRingHom :=
    DividedPowerAlgebra.isDPMorphism_lift _ _ _
  have hφ_y : φ (DividedPowerAlgebra.dp ℤ 1 (1 : ℤ)) = y := by
    simp [φ, DividedPowerAlgebra.lift_apply_dp, spanLinearMap, hI.dpow_one hy]
  have hφ_log : φ (pdLogTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1)) = pdLogElem hI y := by
    rw [pdLogTruncDPA, map_sum, pdLogElem_eq_trunc hI hN hy, pdLogTrunc_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul]
    congr 1
    have hdp := hφ_dp.map_dpow (DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero (1 : ℤ))
      (n := k)
    simpa [hφ_y] using hdp
  have hlog_aug : pdLogTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1) ∈
      DividedPowerAlgebra.augmentationIdeal ℤ ℤ := by
    refine Ideal.sum_mem _ fun k hk ↦ zsmul_mem ?_ _
    exact (DividedPowerAlgebra.augmentationDividedPowers ℤ ℤ).dpow_mem
      (by have := (Finset.mem_Ico.mp hk).1; omega)
      (DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero 1)
  have hφ_exp : φ (pdExpTruncDPA N (pdLogTruncDPA N (DividedPowerAlgebra.dp ℤ 1 1))) =
      pdExpElem hI (pdLogElem hI y) := by
    rw [pdExpTruncDPA, map_sum, pdExpElem_eq_trunc hI hN (pdLogElem_mem hI hy), pdExpTrunc_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hdp := hφ_dp.map_dpow hlog_aug (n := n)
    simpa [hφ_log] using hdp
  have hmem := PaperLib.DividedPowers.IsDPMorphism.map_filtration_le hφ_dp N
    (Ideal.mem_map_of_mem φ.toRingHom (exp_log_trunc_dpa_mem_filtration N))
  rw [hN, Ideal.mem_bot, map_sub, map_add, map_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    hφ_exp, hφ_y, sub_eq_zero] at hmem
  exact hmem

/-- Additivity of the divided-power logarithm on `1 + I`:
`log_γ((1 + x)(1 + y)) = log_γ(1 + x) + log_γ(1 + y)`. -/
theorem pdLogElem_mul {x y : S} (hx : x ∈ I) (hy : y ∈ I) :
    pdLogElem hI ((1 + x) * (1 + y) - 1) = pdLogElem hI x + pdLogElem hI y := by
  set a := pdLogElem hI x
  set b := pdLogElem hI y
  have ha : a ∈ I := pdLogElem_mem hI hx
  have hb : b ∈ I := pdLogElem_mem hI hy
  have h1x : 1 + x = pdExpElem hI a := (pdExpElem_pdLogElem hI hx).symm
  have h1y : 1 + y = pdExpElem hI b := (pdExpElem_pdLogElem hI hy).symm
  rw [h1x, h1y, ← pdExpElem_add hI ha hb, pdLogElem_pdExpElem hI (I.add_mem ha hb)]

/-- Naturality of `pdExpElem` under any divided-power morphism between PD-nilpotent ideals. -/
theorem map_pdExpElem {S' : Type*} [CommRing S'] {I' : Ideal S'} (hI' : DividedPowers I')
    [PaperLib.DividedPowers.IsNilpotent hI'] {f : S →+* S'} (hf : hI.IsDPMorphism hI' f)
    {x : S} (hx : x ∈ I) :
    f (pdExpElem hI x) = pdExpElem hI' (f x) := by
  let N := max (pdNilpIdx hI) (pdNilpIdx hI')
  have hN : PaperLib.DividedPowers.filtration hI N = ⊥ :=
    le_bot_iff.mp ((filtration_pdNilpIdx hI) ▸
      PaperLib.DividedPowers.filtration_le_of_le hI (le_max_left _ _))
  have hN' : PaperLib.DividedPowers.filtration hI' N = ⊥ :=
    le_bot_iff.mp ((filtration_pdNilpIdx hI') ▸
      PaperLib.DividedPowers.filtration_le_of_le hI' (le_max_right _ _))
  rw [pdExpElem_eq_trunc hI hN hx, pdExpElem_eq_trunc hI' hN' (hf.1 (Ideal.mem_map_of_mem f hx)),
    pdExpTrunc_def, pdExpTrunc_def, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hf.map_dpow hx

/-- Naturality of `pdLogElem` under any divided-power morphism between PD-nilpotent ideals. -/
theorem map_pdLogElem {S' : Type*} [CommRing S'] {I' : Ideal S'} (hI' : DividedPowers I')
    [PaperLib.DividedPowers.IsNilpotent hI'] {f : S →+* S'} (hf : hI.IsDPMorphism hI' f)
    {y : S} (hy : y ∈ I) :
    f (pdLogElem hI y) = pdLogElem hI' (f y) := by
  let N := max (pdNilpIdx hI) (pdNilpIdx hI')
  have hN : PaperLib.DividedPowers.filtration hI N = ⊥ :=
    le_bot_iff.mp ((filtration_pdNilpIdx hI) ▸
      PaperLib.DividedPowers.filtration_le_of_le hI (le_max_left _ _))
  have hN' : PaperLib.DividedPowers.filtration hI' N = ⊥ :=
    le_bot_iff.mp ((filtration_pdNilpIdx hI') ▸
      PaperLib.DividedPowers.filtration_le_of_le hI' (le_max_right _ _))
  rw [pdLogElem_eq_trunc hI hN hy, pdLogElem_eq_trunc hI' hN' (hf.1 (Ideal.mem_map_of_mem f hy)),
    pdLogTrunc_def, pdLogTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, hf.map_dpow hy]

end GeneralExpLog

section ThickeningExpLog

variable {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}
  (T : NilpotentPDThickening.{u, v, w} A hJ) (hpd : T.IsPDNilpotent)

/-- The divided-power exponential `exp_γ : T.I → T.oneAddSubgroup` on a PD-nilpotent thickening. -/
def pdExp (x : T.I) : T.oneAddSubgroup :=
  let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
  ⟨(isUnit_pdExpElem T.dpow x.2).unit, by
    simpa [NilpotentPDThickening.mem_oneAddSubgroup_iff] using
      pdExpElem_sub_one_mem T.dpow x.2⟩

theorem coe_pdExp (x : T.I) :
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
    ((pdExp T hpd x : T.Sˣ) : T.S) = pdExpElem T.dpow (x : T.S) := by rfl

/-- The divided-power logarithm `log_γ : T.oneAddSubgroup → T.I` on a PD-nilpotent thickening. -/
def pdLog (u : T.oneAddSubgroup) : T.I :=
  let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
  ⟨pdLogElem T.dpow (((u : T.Sˣ) : T.S) - 1),
    pdLogElem_mem T.dpow (T.mem_oneAddSubgroup_iff.mp u.2)⟩

theorem coe_pdLog (u : T.oneAddSubgroup) :
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
    ((pdLog T hpd u : T.I) : T.S) = pdLogElem T.dpow (((u : T.Sˣ) : T.S) - 1) := by rfl

/-- On any PD-nilpotent thickening `T`, `exp_γ` and `log_γ` form a group isomorphism
`(T.I, +) ≃* (1 + T.I, *)`. -/
def pdExpEquiv : Multiplicative T.I ≃* T.oneAddSubgroup where
  toFun x := pdExp T hpd (Multiplicative.toAdd x)
  invFun u := Multiplicative.ofAdd (pdLog T hpd u)
  left_inv x := by
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
    apply Multiplicative.toAdd.injective
    ext
    simp only [toAdd_ofAdd, coe_pdLog, coe_pdExp]
    exact pdLogElem_pdExpElem T.dpow (Multiplicative.toAdd x).2
  right_inv u := by
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
    ext
    simp only [coe_pdExp, toAdd_ofAdd, coe_pdLog]
    have hu : ((u : T.Sˣ) : T.S) - 1 ∈ T.I := T.mem_oneAddSubgroup_iff.mp u.2
    rw [pdExpElem_pdLogElem T.dpow hu, add_sub_cancel]
  map_mul' x y := by
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
    ext
    simp only [Subgroup.coe_mul, Units.val_mul, coe_pdExp, toAdd_mul, Submodule.coe_add]
    exact pdExpElem_add T.dpow (Multiplicative.toAdd x).2 (Multiplicative.toAdd y).2

@[simp]
theorem pdExpEquiv_apply (x : Multiplicative T.I) :
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
    ((pdExpEquiv T hpd x : T.Sˣ) : T.S) =
      pdExpElem T.dpow ((Multiplicative.toAdd x : T.I) : T.S) := by
  rfl

@[simp]
theorem pdExpEquiv_symm_apply (u : T.oneAddSubgroup) :
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
    ((Multiplicative.toAdd ((pdExpEquiv T hpd).symm u) : T.I) : T.S) =
      pdLogElem T.dpow (((u : T.Sˣ) : T.S) - 1) := by rfl

/-- Naturality of `pdExpEquiv` with respect to morphisms of PD-nilpotent thickenings. -/
theorem pdExpEquiv_naturality {T' : NilpotentPDThickening.{u, v', w'} A hJ}
    (hpd' : T'.IsPDNilpotent) (f : PDThickeningHom T T') (x : Multiplicative T.I) :
    ((pdExpEquiv T' hpd' (Multiplicative.ofAdd
      ⟨f.toAlgHom ((Multiplicative.toAdd x : T.I) : T.S),
        f.isDPMorphism.1 (Ideal.mem_map_of_mem f.toAlgHom.toRingHom (Multiplicative.toAdd x).2)⟩) :
        T'.Sˣ) : T'.S) =
      f.toAlgHom ((pdExpEquiv T hpd x : T.Sˣ) : T.S) := by
  let : PaperLib.DividedPowers.IsNilpotent T.dpow := hpd.isNilpotent
  let : PaperLib.DividedPowers.IsNilpotent T'.dpow := hpd'.isNilpotent
  simpa [pdExpEquiv_apply] using
    (map_pdExpElem T.dpow T'.dpow f.isDPMorphism (Multiplicative.toAdd x).2).symm

end ThickeningExpLog

section DualNumberWitness

variable (R : Type v) [CommRing R]

/-- On `DualNumber R`, the divided-power exponential satisfies `exp_γ(r • ε) = 1 + r • ε`. -/
theorem dualNumber_pdExpElem (r : R) :
    let : PaperLib.DividedPowers.IsNilpotent (dualNumberDividedPowers R) :=
      isNilpotent_dualNumberDividedPowers R
    pdExpElem (dualNumberDividedPowers R) (r • DualNumber.eps) = 1 + r • DualNumber.eps := by
  intro hnil
  have h2 : PaperLib.DividedPowers.filtration (dualNumberDividedPowers R) 2 = ⊥ :=
    filtration_dualNumberDividedPowers_two R
  have hmem : r • (DualNumber.eps : DualNumber R) ∈ TrivSqZeroExt.kerIdeal R R := by
    rw [TrivSqZeroExt.mem_kerIdeal_iff_inr, ← DualNumber.inr_eq_smul_eps]
    simp
  rw [pdExpElem_eq_trunc (hI := dualNumberDividedPowers R) (hNil := hnil) h2 hmem, pdExpTrunc_def,
    Finset.sum_range_succ, Finset.sum_range_one,
    (dualNumberDividedPowers R).dpow_zero hmem,
    (dualNumberDividedPowers R).dpow_one hmem]

/-- On `DualNumber R`, the divided-power logarithm satisfies `log_γ(1 + r • ε) = r • ε`. -/
theorem dualNumber_pdLogElem (r : R) :
    let : PaperLib.DividedPowers.IsNilpotent (dualNumberDividedPowers R) :=
      isNilpotent_dualNumberDividedPowers R
    pdLogElem (dualNumberDividedPowers R) (r • DualNumber.eps) = r • DualNumber.eps := by
  intro hnil
  have h2 : PaperLib.DividedPowers.filtration (dualNumberDividedPowers R) 2 = ⊥ :=
    filtration_dualNumberDividedPowers_two R
  have hmem : r • (DualNumber.eps : DualNumber R) ∈ TrivSqZeroExt.kerIdeal R R := by
    rw [TrivSqZeroExt.mem_kerIdeal_iff_inr, ← DualNumber.inr_eq_smul_eps]
    simp
  rw [pdLogElem_eq_trunc (hI := dualNumberDividedPowers R) (hNil := hnil) h2 hmem, pdLogTrunc_def]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp [(dualNumberDividedPowers R).dpow_one hmem]

end DualNumberWitness

end MessingCrystal
