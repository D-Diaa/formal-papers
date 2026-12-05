module

public import PaperLib.RingTheory.LaurentSeries.RobbaRing.Annulus
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Derivations, Frobenius, Left Inverse `ψ`, and Analytic Residue Pairings on the Robba Ring

This module develops the differential, Frobenius, and residue-pairing structures on analytic
annulus rings `AnnulusRing K r R` and the Robba ring `RobbaRing K`:

- The ordinary derivation `deriv` (`d/dT`) and the logarithmic derivation `logDeriv` (`T d/dT`),
  together with `res_deriv_eq_zero`, the characteristic-zero logarithmic antiderivative
  `logAntideriv`, and the automorphisms `logDerivZeroConstEquiv` and `logDerivNegPartEquiv`.
- The `q`-th power Frobenius endomorphism `frobenius q hq` (`T ↦ T ^ q`) and its canonical
  `K`-linear left inverse `psi q hq` (`ψ_q(∑ aₙ Tⁿ) = ∑ a_{qn} Tⁿ`), with `psi_frobenius`,
  `frobenius_injective`, `logDeriv_frobenius`, and `resPairing_frobenius`.
- The residue functional `res` (`f ↦ f.coeff (-1)`) and the alternating analytic residue pairing
  `resPairing` (`(f, g) ↦ res(f · dg) = [T^0](f · T g')`), its `ℤ`-indexed series expansion,
  skew-symmetry, isotropy of `ofOnOpenDisc` and `negPartSubmodule`, and algebraic separation
  (nondegeneracy) in characteristic zero.
- Concrete `ℚ_[p]` inverse-integer norm bounds and positive/negative non-vacuity witnesses.

## Main declarations

- `LaurentSeries.AnnulusRing.logDeriv`, `LaurentSeries.AnnulusRing.logDeriv_mul`,
  `LaurentSeries.AnnulusRing.ker_logDeriv_eq_range_algebraMap`,
  `LaurentSeries.AnnulusRing.resPairing`, `LaurentSeries.AnnulusRing.resPairing_skew`.
- `LaurentSeries.RobbaRing.deriv`, `LaurentSeries.RobbaRing.deriv_mul`,
  `LaurentSeries.RobbaRing.res`, `LaurentSeries.RobbaRing.res_deriv_eq_zero`.
- `LaurentSeries.RobbaRing.logDeriv`, `LaurentSeries.RobbaRing.logDeriv_mul`,
  `LaurentSeries.RobbaRing.ker_logDeriv_eq_range_algebraMap`,
  `LaurentSeries.RobbaRing.logAntideriv`, `LaurentSeries.RobbaRing.logDerivZeroConstEquiv`,
  `LaurentSeries.RobbaRing.logDerivNegPartEquiv`.
- `LaurentSeries.RobbaRing.frobenius`, `LaurentSeries.RobbaRing.psi`,
  `LaurentSeries.RobbaRing.psi_frobenius`, `LaurentSeries.RobbaRing.frobenius_injective`,
  `LaurentSeries.RobbaRing.frobenius_mem_range_ofOnOpenDisc`,
  `LaurentSeries.RobbaRing.logDeriv_frobenius`.
- `LaurentSeries.RobbaRing.resPairing`, `LaurentSeries.RobbaRing.resPairing_eq_res_mul_deriv`,
  `LaurentSeries.RobbaRing.resPairing_eq_tsum`, `LaurentSeries.RobbaRing.resPairing_skew`,
  `LaurentSeries.RobbaRing.resPairing_ofOnOpenDisc_eq_zero`,
  `LaurentSeries.RobbaRing.resPairing_negPart_eq_zero`,
  `LaurentSeries.RobbaRing.resPairing_frobenius`,
  `LaurentSeries.RobbaRing.resPairing_zeroConst_left_nondegenerate`,
  `LaurentSeries.RobbaRing.resPairing_negPart_openDisc_left_nondegenerate`.
- `LaurentSeries.padic_norm_inv_natCast_le`,
  `LaurentSeries.norm_inv_natCast_le_of_normedAlgebra_padic`,
  `LaurentSeries.RobbaRing.resPairing_TInv_T_padic`,
  `LaurentSeries.RobbaRing.logDeriv_frobenius_T_padic`,
  `LaurentSeries.RobbaRing.logDerivZeroConstEquiv_padic_T`,
  `LaurentSeries.RobbaRing.TInv_not_mem_range_ofOnOpenDisc_padic`,
  `LaurentSeries.exists_not_isRobba_padic`.
-/

@[expose] public section

open Filter Topology

namespace LaurentSeries

section PrivateHelpers

private lemma tendsto_cofinite_int_iff {α : Type*} [TopologicalSpace α] {f : ℤ → α} {l : α} :
    Tendsto f cofinite (𝓝 l) ↔
      Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 l) ∧ Tendsto (fun n : ℕ ↦ f (-(n : ℤ))) atTop (𝓝 l) := by
  refine ⟨fun h ↦ ⟨h.comp (Nat.cofinite_eq_atTop ▸ (Nat.cast_injective (R := ℤ)).tendsto_cofinite),
      h.comp (Nat.cofinite_eq_atTop ▸
        (neg_injective.comp (Nat.cast_injective (R := ℤ))).tendsto_cofinite)⟩, ?_⟩
  rintro ⟨hpos, hneg⟩
  rw [tendsto_iff_eventually]; intro p hp; rw [Filter.eventually_cofinite]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpos.eventually hp)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hneg.eventually hp)
  refine (Set.finite_Ioo (-(N₂ : ℤ)) (N₁ : ℤ)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hn ⊢
  constructor
  · by_contra hle; push Not at hle
    exact hn ((show -((-n).toNat : ℤ) = n by omega) ▸ hN₂ (-n).toNat (by omega))
  · by_contra hle; push Not at hle
    exact hn ((show (n.toNat : ℤ) = n by omega) ▸ hN₁ n.toNat (by omega))

private lemma norm_natCast_le_self {K : Type*} [NormedField K] (n : ℕ) :
    ‖(n : K)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (norm_add_le _ _).trans (by simpa using add_le_add_left ih 1)

private lemma tsum_single_mul_sub {K : Type*} [NormedField K] (m : ℤ) (c : K) (b : ℤ → K)
    (n : ℤ) : (∑' k : ℤ, (Pi.single m c : ℤ → K) k * b (n - k)) = c * b (n - m) := by
  rw [tsum_eq_single m]; · simp
  · intro k hk; simp [Pi.single_eq_of_ne hk]

private lemma tsum_mul_sub_single {K : Type*} [NormedField K] (a : ℤ → K) (m : ℤ) (c : K)
    (n : ℤ) : (∑' k : ℤ, a k * (Pi.single m c : ℤ → K) (n - k)) = a (n - m) * c := by
  rw [← (Equiv.subLeft n).tsum_eq]
  simpa [Equiv.subLeft_apply, mul_comm] using tsum_single_mul_sub m c a n

private lemma tsum_logDeriv_mul_aux {K : Type*} [NormedField K] {a b : ℤ → K} {n : ℤ}
    (h1 : Summable (fun k : ℤ ↦ a k * (((n - k : ℤ) : K) * b (n - k))))
    (h2 : Summable (fun k : ℤ ↦ ((k : K) * a k) * b (n - k))) :
    (n : K) * (∑' k : ℤ, a k * b (n - k)) =
      (∑' k : ℤ, a k * (((n - k : ℤ) : K) * b (n - k))) +
      (∑' k : ℤ, ((k : K) * a k) * b (n - k)) := by
  rw [← tsum_mul_left, ← h1.tsum_add h2]
  refine tsum_congr fun k ↦ ?_
  have hcast : (n : K) = (k : K) + ((n - k : ℤ) : K) := by push_cast; ring
  rw [hcast]; ring

private lemma tsum_resPairing_eq {K : Type*} [NormedField K] (a b : ℤ → K) :
    (∑' k : ℤ, a k * (((0 - k : ℤ) : K) * b (0 - k))) =
      ∑' n : ℤ, (n : K) * a (-n) * b n := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun n ↦ by simp [Equiv.neg_apply]; ring

private lemma tsum_resPairing_skew {K : Type*} [NormedField K] (a b : ℤ → K) :
    (∑' n : ℤ, (n : K) * a (-n) * b n) = -∑' n : ℤ, (n : K) * b (-n) * a n := by
  rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq (fun n ↦ (n : K) * a (-n) * b n)]
  exact tsum_congr fun n ↦ by simp [Equiv.neg_apply]; ring

private lemma coeff_zero_of_resPairing_monomial {K : Type*} [NormedField K] [CharZero K]
    {a : ℤ → K} {n : ℤ} (hn : n ≠ 0)
    (h : (∑' k : ℤ, a k * (if 0 - k = -n then ((-n : ℤ) : K) * 1 else 0)) = 0) :
    a n = 0 := by
  have hsingle : (∑' k : ℤ, a k * (Pi.single (-n) (((-n : ℤ) : K) * 1) : ℤ → K) (0 - k)) = 0 := by
    simpa [Pi.single_apply] using h
  rw [tsum_mul_sub_single, zero_sub, neg_neg] at hsingle
  simpa [mul_one, Int.cast_neg, hn] using hsingle

private lemma frobenius_const_coeff {K : Type*} [NormedField K] {q : ℕ} (hq : 0 < q) (c : K)
    (n : ℤ) : (if (q : ℤ) ∣ n then (if n / (q : ℤ) = 0 then c else 0) else 0) =
      if n = 0 then c else 0 := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hdvd : (q : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm : m ≠ 0 := fun hm0 ↦ h0 (by simp [hm0])
      simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left m hq0, h0, hm]
    · simp [h0, hdvd]

end PrivateHelpers

/-! ### Predicate closure for derivations, Frobenius, and `ψ` -/

section PredicateClosure

variable {K : Type*} [NormedField K] {r R : ℝ} {a : ℤ → K}

/-- The logarithmic derivation `n ↦ n * a n` preserves analyticity on an open annulus. -/
theorem IsOnAnnulus.logDeriv (ha : IsOnAnnulus K r R a) :
    IsOnAnnulus K r R (fun n : ℤ ↦ (n : K) * a n) :=
  ha.mul_weight (w := fun n : ℤ ↦ (n : K)) (fun n ↦ by simp) fun q hq₀ hq₁ ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 1 * q ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rwa [abs_of_pos hq₀])
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hlim
    simpa [pow_one] using mul_le_mul_of_nonneg_right (norm_natCast_le_self (K := K) n)
      (pow_nonneg hq₀.le n)

/-- Shifting coefficients by `+1` preserves analyticity on an open annulus. -/
theorem IsOnAnnulus.shift (ha : IsOnAnnulus K r R a) :
    IsOnAnnulus K r R (fun n : ℤ ↦ a (n + 1)) := by
  rw [isOnAnnulus_iff] at ha ⊢
  intro ρ hρ₁ hρ₂
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  have hcomp : Tendsto (fun n : ℤ ↦ ‖a (n + 1)‖ * ρ ^ (n + 1)) cofinite (𝓝 0) :=
    (ha ρ hρ₁ hρ₂).comp (Equiv.addRight (1 : ℤ)).injective.tendsto_cofinite
  have hmul : Tendsto (fun n : ℤ ↦ (‖a (n + 1)‖ * ρ ^ (n + 1)) * ρ⁻¹) cofinite (𝓝 0) := by
    simpa using hcomp.mul_const ρ⁻¹
  refine hmul.congr fun n ↦ ?_
  rw [zpow_add_one₀ hρ_pos.ne', mul_assoc, mul_assoc, mul_inv_cancel₀ hρ_pos.ne', mul_one]

/-- The ordinary derivation `n ↦ (n + 1) * a (n + 1)` preserves analyticity on an open annulus. -/
theorem IsOnAnnulus.deriv (ha : IsOnAnnulus K r R a) :
    IsOnAnnulus K r R (fun n : ℤ ↦ ((n + 1 : ℤ) : K) * a (n + 1)) :=
  ha.logDeriv.shift

/-- In characteristic zero, the formal logarithmic antiderivative `n ↦ (n : K)⁻¹ * a n`
preserves analyticity on an open annulus. -/
theorem IsOnAnnulus.logAntideriv [CharZero K] (ha : IsOnAnnulus K r R a) :
    IsOnAnnulus K r R (fun n : ℤ ↦ (n : K)⁻¹ * a n) :=
  ha.mul_weight (w := fun n : ℤ ↦ (n : K)⁻¹) (fun n ↦ by simp) fun q hq₀ hq₁ ↦ by
    simpa using NormedField.tendsto_norm_inv_natCast_mul_pow K hq₀.le hq₁

theorem IsRobba.logDeriv (ha : IsRobba K a) : IsRobba K (fun n : ℤ ↦ (n : K) * a n) := by
  obtain ⟨r, hr₀, hr₁, ha'⟩ := isRobba_iff.mp ha
  exact isRobba_iff.mpr ⟨r, hr₀, hr₁, ha'.logDeriv⟩

theorem IsRobba.deriv (ha : IsRobba K a) :
    IsRobba K (fun n : ℤ ↦ ((n + 1 : ℤ) : K) * a (n + 1)) := by
  obtain ⟨r, hr₀, hr₁, ha'⟩ := isRobba_iff.mp ha
  exact isRobba_iff.mpr ⟨r, hr₀, hr₁, ha'.deriv⟩

theorem IsRobba.logAntideriv [CharZero K] (ha : IsRobba K a) :
    IsRobba K (fun n : ℤ ↦ (n : K)⁻¹ * a n) := by
  obtain ⟨r, hr₀, hr₁, ha'⟩ := isRobba_iff.mp ha
  exact isRobba_iff.mpr ⟨r, hr₀, hr₁, ha'.logAntideriv⟩

/-- The `q`-th power Frobenius substitution `T ↦ T ^ q` preserves `IsRobba`. -/
theorem IsRobba.frobenius (q : ℕ) (hq : 0 < q) (ha : IsRobba K a) :
    IsRobba K (fun n : ℤ ↦ if (q : ℤ) ∣ n then a (n / q) else 0) := by
  obtain ⟨r, hr₀, hr₁, ha'⟩ := isRobba_iff.mp ha
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  refine isRobba_iff.mpr ⟨r ^ ((q : ℝ)⁻¹), Real.rpow_nonneg hr₀ _,
    Real.rpow_lt_one hr₀ hr₁ (inv_pos.mpr hq_pos), isOnAnnulus_iff.mpr fun ρ hρ₁ hρ₂ ↦ ?_⟩
  have hρ_gt : r ^ ((q : ℝ)⁻¹) < ρ := (le_max_right 0 _).trans_lt hρ₁
  have hρ_pos : 0 < ρ := (le_max_left 0 _).trans_lt hρ₁
  have hσ₁ : max 0 r < ρ ^ q := by
    rw [max_eq_right hr₀]
    calc r = (r ^ ((q : ℝ)⁻¹)) ^ (q : ℝ) := (Real.rpow_inv_rpow hr₀ hq_pos.ne').symm
      _ = (r ^ ((q : ℝ)⁻¹)) ^ q := Real.rpow_natCast _ q
      _ < ρ ^ q := pow_lt_pow_left₀ hρ_gt (Real.rpow_nonneg hr₀ _) hq.ne'
  have hlim := Metric.tendsto_nhds.mp
    ((isOnAnnulus_iff.mp ha') (ρ ^ q) hσ₁ (pow_lt_one₀ hρ_pos.le hρ₂ hq.ne'))
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim' := hlim ε hε; rw [Filter.eventually_cofinite] at hlim' ⊢
  refine (hlim'.image (fun m : ℤ ↦ (q : ℤ) * m)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hn
  by_cases hdvd : (q : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    refine ⟨m, ?_, rfl⟩; simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
    have hpow : ρ ^ ((q : ℤ) * m) = (ρ ^ q) ^ m := by rw [zpow_mul, zpow_natCast]
    simpa [dvd_mul_right, Int.mul_ediv_cancel_left m hq0, hpow] using hn
  · exfalso; simp [hdvd] at hn; linarith

/-- The Frobenius contraction `n ↦ a (q * n)` preserves `IsRobba`. -/
theorem IsRobba.psi (q : ℕ) (hq : 0 < q) (ha : IsRobba K a) :
    IsRobba K (fun n : ℤ ↦ a ((q : ℤ) * n)) := by
  obtain ⟨r, hr₀, hr₁, ha'⟩ := isRobba_iff.mp ha
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  refine isRobba_iff.mpr ⟨r ^ q, pow_nonneg hr₀ q, pow_lt_one₀ hr₀ hr₁ hq.ne',
    isOnAnnulus_iff.mpr fun ρ hρ₁ hρ₂ ↦ ?_⟩
  have hρ_gt : r ^ q < ρ := (le_max_right 0 _).trans_lt hρ₁
  have hρ_pos : 0 < ρ := (le_max_left 0 _).trans_lt hρ₁
  let σ : ℝ := ρ ^ ((q : ℝ)⁻¹)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hρ_pos _
  have hσ_pow : σ ^ q = ρ := by
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow hρ_pos.le hq_pos.ne']
  have hσ_gt : max 0 r < σ := by
    rw [max_eq_right hr₀]
    have hr_eq : r = (r ^ q) ^ ((q : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, Real.rpow_rpow_inv hr₀ hq_pos.ne']
    rw [hr_eq]
    exact Real.rpow_lt_rpow (pow_nonneg hr₀ q) hρ_gt (inv_pos.mpr hq_pos)
  have hσ_lt : σ < 1 := Real.rpow_lt_one hρ_pos.le hρ₂ (inv_pos.mpr hq_pos)
  have hcomp := ((isOnAnnulus_iff.mp ha') σ hσ_gt hσ_lt).comp
    (mul_right_injective₀ hq0).tendsto_cofinite
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [zpow_mul, zpow_natCast, hσ_pow]

end PredicateClosure

/-! ### Logarithmic derivation and residue pairing on `AnnulusRing K r R` -/

namespace AnnulusRing

section Additive

variable {K : Type*} [NormedField K] {r R : ℝ}

/-- Logarithmic derivation `∂ = T d/dT` on `AnnulusRing K r R`. -/
def logDeriv : AnnulusRing K r R →ₗ[K] AnnulusRing K r R where
  toFun f := ⟨fun n ↦ (n : K) * f.coeff n, f.isOnAnnulus.logDeriv⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp; ring

@[simp] theorem logDeriv_coeff (f : AnnulusRing K r R) (n : ℤ) :
    (logDeriv f).coeff n = (n : K) * f.coeff n := rfl

@[simp] theorem logDeriv_monomial (m : ℤ) (c : K) :
    logDeriv (monomial m c : AnnulusRing K r R) = monomial m ((m : K) * c) := by
  ext n; by_cases h : n = m <;> simp [h]

@[simp] theorem logDeriv_T : logDeriv (T : AnnulusRing K r R) = T := by
  ext n; by_cases h : n = 1 <;> simp [h]

@[simp] theorem logDeriv_TInv : logDeriv (TInv : AnnulusRing K r R) = -TInv := by
  ext n; by_cases h : n = -1 <;> simp [h]

end Additive

section Ring

variable {K : Type*} [NormedField K] [CompleteSpace K] {r R : ℝ} [hAnn : Fact (max 0 r < R)]

/-- Leibniz rule for `AnnulusRing.logDeriv`. -/
theorem logDeriv_mul (f g : AnnulusRing K r R) :
    logDeriv (f * g) = f * logDeriv g + logDeriv f * g := by
  ext n; exact tsum_logDeriv_mul_aux
    (f.isOnAnnulus.summable_mul_sub (logDeriv g).isOnAnnulus hAnn.out n)
    ((logDeriv f).isOnAnnulus.summable_mul_sub g.isOnAnnulus hAnn.out n)

@[simp] theorem logDeriv_algebraMap (c : K) :
    logDeriv (algebraMap K (AnnulusRing K r R) c) = 0 := by
  ext n; by_cases h : n = 0 <;> simp [h]

/-- In characteristic zero, `ker(AnnulusRing.logDeriv)` consists precisely of constants. -/
theorem ker_logDeriv_eq_range_algebraMap [CharZero K] (f : AnnulusRing K r R) :
    logDeriv f = 0 ↔ ∃ c : K, f = algebraMap K (AnnulusRing K r R) c := by
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ logDeriv_algebraMap c⟩
  ext n; by_cases hn : n = 0
  · subst hn; simp
  · have hc := congrArg (fun x ↦ x.coeff n) h
    simp only [logDeriv_coeff, zero_coeff, mul_eq_zero, Int.cast_eq_zero, hn, false_or] at hc
    simp [hn, hc]

/-- The alternating analytic residue pairing `(f, g) ↦ [T^0](f · ∂g)` on `AnnulusRing K r R`. -/
noncomputable def resPairing : AnnulusRing K r R →ₗ[K] AnnulusRing K r R →ₗ[K] K :=
  LinearMap.mk₂ K (fun f g ↦ (f * logDeriv g).coeff 0)
    (fun _ _ _ ↦ by rw [add_mul, add_coeff])
    (fun _ _ _ ↦ by rw [smul_mul_assoc, smul_coeff, smul_eq_mul])
    (fun _ _ _ ↦ by rw [map_add, mul_add, add_coeff])
    (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm, smul_coeff, smul_eq_mul])

theorem resPairing_apply (f g : AnnulusRing K r R) :
    resPairing f g = (f * logDeriv g).coeff 0 := rfl

/-- Explicit `ℤ`-indexed series expansion of `AnnulusRing.resPairing`. -/
theorem resPairing_eq_tsum (f g : AnnulusRing K r R) :
    resPairing f g = ∑' n : ℤ, (n : K) * f.coeff (-n) * g.coeff n :=
  tsum_resPairing_eq f.coeff g.coeff

/-- Skew-symmetry of `AnnulusRing.resPairing`. -/
theorem resPairing_skew (f g : AnnulusRing K r R) : resPairing f g = -resPairing g f := by
  rw [resPairing_eq_tsum, resPairing_eq_tsum]; exact tsum_resPairing_skew f.coeff g.coeff

@[simp] theorem resPairing_algebraMap_right (f : AnnulusRing K r R) (c : K) :
    resPairing f (algebraMap K (AnnulusRing K r R) c) = 0 := by simp [resPairing_apply]

@[simp] theorem resPairing_algebraMap_left (c : K) (g : AnnulusRing K r R) :
    resPairing (algebraMap K (AnnulusRing K r R) c) g = 0 := by
  rw [resPairing_skew, resPairing_algebraMap_right, neg_zero]

/-- Left nondegeneracy of `AnnulusRing.resPairing` modulo constants in characteristic zero. -/
theorem resPairing_eq_zero_forall_right_iff [CharZero K] (f : AnnulusRing K r R) :
    (∀ g : AnnulusRing K r R, resPairing f g = 0) ↔
      ∃ c : K, f = algebraMap K (AnnulusRing K r R) c := by
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, fun ⟨c, hc⟩ g ↦ hc ▸ resPairing_algebraMap_left c g⟩
  ext n; by_cases hn : n = 0
  · subst hn; simp
  · have hval := h (monomial (-n) 1)
    rw [resPairing_apply, logDeriv_monomial, mul_coeff] at hval
    simp only [monomial_coeff] at hval
    simp [hn, coeff_zero_of_resPairing_monomial hn hval]

/-- Right nondegeneracy of `AnnulusRing.resPairing` modulo constants in characteristic zero. -/
theorem resPairing_eq_zero_forall_left_iff [CharZero K] (g : AnnulusRing K r R) :
    (∀ f : AnnulusRing K r R, resPairing f g = 0) ↔
      ∃ c : K, g = algebraMap K (AnnulusRing K r R) c := by
  simp_rw [resPairing_skew _ g, neg_eq_zero]; exact resPairing_eq_zero_forall_right_iff g

end Ring

end AnnulusRing

/-! ### Derivations, Frobenius, `ψ`, and residue pairing on `RobbaRing K` -/

namespace RobbaRing

section Additive

variable {K : Type*} [NormedField K]

/-- The derivation `d/dT` on `RobbaRing K`, sending `∑ aₙ Tⁿ` to `∑ (n + 1) a_{n+1} Tⁿ`. -/
def deriv : RobbaRing K →ₗ[K] RobbaRing K where
  toFun f := ⟨fun n ↦ ((n + 1 : ℤ) : K) * f.coeff (n + 1), f.isRobba.deriv⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp; ring

@[simp] theorem deriv_coeff (f : RobbaRing K) (n : ℤ) :
    (deriv f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) := rfl

@[simp] theorem deriv_monomial (m : ℤ) (c : K) :
    deriv (monomial m c : RobbaRing K) = monomial (m - 1) ((m : K) * c) := by
  ext n
  by_cases h : n = m - 1
  · subst h; simp
  · have h1 : n + 1 ≠ m := by omega
    simp [h, h1]

/-- The residue functional `f ↦ f.coeff (-1)` on `RobbaRing K`. -/
def res : RobbaRing K →ₗ[K] K where
  toFun f := f.coeff (-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem res_apply (f : RobbaRing K) : res f = f.coeff (-1) := rfl

/-- The residue of any derivative vanishes: `res (d/dT f) = 0`. -/
@[simp] theorem res_deriv_eq_zero (f : RobbaRing K) : res (deriv f) = 0 := by
  simp [res_apply]

/-- The logarithmic derivation `∂ = T d/dT` on `RobbaRing K`. -/
def logDeriv : RobbaRing K →ₗ[K] RobbaRing K where
  toFun f := ⟨fun n ↦ (n : K) * f.coeff n, f.isRobba.logDeriv⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp; ring

@[simp] theorem logDeriv_coeff (f : RobbaRing K) (n : ℤ) :
    (logDeriv f).coeff n = (n : K) * f.coeff n := rfl

@[simp] theorem logDeriv_monomial (m : ℤ) (c : K) :
    logDeriv (monomial m c : RobbaRing K) = monomial m ((m : K) * c) := by
  ext n; by_cases h : n = m <;> simp [h]

@[simp] theorem logDeriv_T : logDeriv (T : RobbaRing K) = T := by
  ext n; by_cases h : n = 1 <;> simp [h]

@[simp] theorem logDeriv_TInv : logDeriv (TInv : RobbaRing K) = -TInv := by
  ext n; by_cases h : n = -1 <;> simp [h]

/-- Relation between `logDeriv` and `deriv`: `logDeriv f = T * deriv f`. -/
theorem logDeriv_eq_T_mul_deriv (f : RobbaRing K) : logDeriv f = T * deriv f := by
  ext n
  rw [logDeriv_coeff, mul_coeff]
  have hT : (fun k : ℤ ↦ (T : RobbaRing K).coeff k * (deriv f).coeff (n - k)) =
      fun k : ℤ ↦ (Pi.single (1 : ℤ) (1 : K) : ℤ → K) k * (deriv f).coeff (n - k) := by
    ext k; simp [Pi.single_apply]
  rw [hT, tsum_single_mul_sub, one_mul, deriv_coeff, sub_add_cancel]

/-- The logarithmic antiderivative on `RobbaRing K` in characteristic zero, sending `∑ aₙ Tⁿ` to
`∑_{n ≠ 0} (aₙ / n) Tⁿ`. -/
noncomputable def logAntideriv [CharZero K] : RobbaRing K →ₗ[K] RobbaRing K where
  toFun f := ⟨fun n ↦ (n : K)⁻¹ * f.coeff n, f.isRobba.logAntideriv⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp; ring

@[simp] theorem logAntideriv_coeff [CharZero K] (f : RobbaRing K) (n : ℤ) :
    (logAntideriv f).coeff n = (n : K)⁻¹ * f.coeff n := rfl

theorem logAntideriv_coeff_zero [CharZero K] (f : RobbaRing K) :
    (logAntideriv f).coeff 0 = 0 := by simp

/-- In characteristic zero, `logDeriv` is a `K`-linear automorphism of `zeroConstSubmodule K`. -/
noncomputable def logDerivZeroConstEquiv [CharZero K] :
    zeroConstSubmodule K ≃ₗ[K] zeroConstSubmodule K where
  toFun f := ⟨logDeriv f.1, by simp⟩
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp
  invFun f := ⟨logAntideriv f.1, by simp⟩
  left_inv f := by
    apply Subtype.ext; ext n; by_cases hn : n = 0
    · subst hn; simp [mem_zeroConstSubmodule.mp f.2]
    · simp [← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero (α := K).mpr hn)]
  right_inv f := by
    apply Subtype.ext; ext n; by_cases hn : n = 0
    · subst hn; simp [mem_zeroConstSubmodule.mp f.2]
    · simp [← mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero (α := K).mpr hn)]

@[simp] theorem logDerivZeroConstEquiv_apply [CharZero K] (f : zeroConstSubmodule K) :
    (logDerivZeroConstEquiv f : RobbaRing K) = logDeriv f.1 := rfl

@[simp] theorem logDerivZeroConstEquiv_symm_apply [CharZero K] (f : zeroConstSubmodule K) :
    (logDerivZeroConstEquiv.symm f : RobbaRing K) = logAntideriv f.1 := rfl

/-- In characteristic zero, `logDeriv` is a `K`-linear automorphism of `negPartSubmodule K`. -/
noncomputable def logDerivNegPartEquiv [CharZero K] :
    negPartSubmodule K ≃ₗ[K] negPartSubmodule K where
  toFun f := ⟨logDeriv f.1, fun n ↦ by simp [f.2 n]⟩
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp
  invFun f := ⟨logAntideriv f.1, fun n ↦ by simp [f.2 n]⟩
  left_inv f := by
    apply Subtype.ext; ext n; by_cases hn : n = 0
    · subst hn; simpa using (f.2 0).symm
    · simp [← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero (α := K).mpr hn)]
  right_inv f := by
    apply Subtype.ext; ext n; by_cases hn : n = 0
    · subst hn; simpa using (f.2 0).symm
    · simp [← mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero (α := K).mpr hn)]

@[simp] theorem logDerivNegPartEquiv_apply [CharZero K] (f : negPartSubmodule K) :
    (logDerivNegPartEquiv f : RobbaRing K) = logDeriv f.1 := rfl

@[simp] theorem logDerivNegPartEquiv_symm_apply [CharZero K] (f : negPartSubmodule K) :
    (logDerivNegPartEquiv.symm f : RobbaRing K) = logAntideriv f.1 := rfl

/-- Canonical `K`-linear left inverse `ψ_q` to `q`-th power Frobenius on `RobbaRing K`, sending
`∑ aₙ Tⁿ` to `∑ a_{q n} Tⁿ`. -/
def psi (q : ℕ) (hq : 0 < q) : RobbaRing K →ₗ[K] RobbaRing K where
  toFun f := ⟨fun n ↦ f.coeff ((q : ℤ) * n), f.isRobba.psi q hq⟩
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp

@[simp] theorem psi_coeff (q : ℕ) (hq : 0 < q) (f : RobbaRing K) (n : ℤ) :
    (psi q hq f).coeff n = f.coeff ((q : ℤ) * n) := rfl

end Additive

section Ring

variable {K : Type*} [NormedField K] [CompleteSpace K]

/-- Leibniz rule for `RobbaRing.logDeriv`. -/
theorem logDeriv_mul (f g : RobbaRing K) :
    logDeriv (f * g) = f * logDeriv g + logDeriv f * g := by
  ext n; exact tsum_logDeriv_mul_aux
    (f.isRobba.summable_mul_sub (logDeriv g).isRobba n)
    ((logDeriv f).isRobba.summable_mul_sub g.isRobba n)

/-- Leibniz rule for the ordinary derivation `RobbaRing.deriv`. -/
theorem deriv_mul (f g : RobbaRing K) : deriv (f * g) = f * deriv g + deriv f * g := by
  have h := logDeriv_mul f g
  rw [logDeriv_eq_T_mul_deriv, logDeriv_eq_T_mul_deriv, logDeriv_eq_T_mul_deriv] at h
  have h' : T * deriv (f * g) = T * (f * deriv g + deriv f * g) := by
    calc T * deriv (f * g) = f * (T * deriv g) + T * deriv f * g := h
      _ = T * (f * deriv g + deriv f * g) := by ring
  calc deriv (f * g) = (TInv * T) * deriv (f * g) := by rw [TInv_mul_T, one_mul]
    _ = TInv * (T * deriv (f * g)) := by rw [mul_assoc]
    _ = TInv * (T * (f * deriv g + deriv f * g)) := by rw [h']
    _ = (TInv * T) * (f * deriv g + deriv f * g) := by rw [← mul_assoc]
    _ = f * deriv g + deriv f * g := by rw [TInv_mul_T, one_mul]

@[simp] theorem logDeriv_algebraMap (c : K) :
    logDeriv (algebraMap K (RobbaRing K) c) = 0 := by
  ext n; by_cases h : n = 0 <;> simp [h]

@[simp] theorem deriv_algebraMap (c : K) :
    deriv (algebraMap K (RobbaRing K) c) = 0 := by
  ext n
  have h : n + 1 = 0 ∨ n + 1 ≠ 0 := eq_or_ne _ _
  rcases h with h0 | hne
  · simp [h0]
  · simp [hne]

/-- In characteristic zero, `ker(RobbaRing.logDeriv)` consists precisely of constants. -/
theorem ker_logDeriv_eq_range_algebraMap [CharZero K] (f : RobbaRing K) :
    logDeriv f = 0 ↔ ∃ c : K, f = algebraMap K (RobbaRing K) c := by
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ logDeriv_algebraMap c⟩
  ext n; by_cases hn : n = 0
  · subst hn; simp
  · have hc := congrArg (fun x ↦ x.coeff n) h
    simp only [logDeriv_coeff, zero_coeff, mul_eq_zero, Int.cast_eq_zero, hn, false_or] at hc
    simp [hn, hc]

/-- Applying `logDeriv` after `logAntideriv` subtracts the constant term. -/
theorem logDeriv_logAntideriv [CharZero K] (f : RobbaRing K) :
    logDeriv (logAntideriv f) = f - algebraMap K (RobbaRing K) (f.coeff 0) := by
  ext n; by_cases hn : n = 0 <;> simp [hn]

/-- Applying `logAntideriv` after `logDeriv` subtracts the constant term. -/
theorem logAntideriv_logDeriv [CharZero K] (f : RobbaRing K) :
    logAntideriv (logDeriv f) = f - algebraMap K (RobbaRing K) (f.coeff 0) := by
  ext n; by_cases hn : n = 0 <;> simp [hn]

/-! ### Frobenius endomorphisms `φ_q` (`T ↦ T ^ q`) and left inverse `ψ_q` -/

/-- The `q`-th power Frobenius `K`-algebra endomorphism `T ↦ T ^ q` on `RobbaRing K`. -/
noncomputable def frobenius (q : ℕ) (hq : 0 < q) : RobbaRing K →ₐ[K] RobbaRing K where
  toFun f := ⟨fun n ↦ if (q : ℤ) ∣ n then f.coeff (n / q) else 0, f.isRobba.frobenius q hq⟩
  map_one' := by ext n; simpa [one_coeff] using frobenius_const_coeff hq (1 : K) n
  map_mul' f g := by
    have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
    ext n; by_cases hdvd : (q : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left m hq0, mul_coeff]
      symm
      have hinj : Function.Injective (fun j : ℤ ↦ (q : ℤ) * j) := mul_right_injective₀ hq0
      have htsum := hinj.tsum_eq (f := fun k : ℤ ↦
        (if (q : ℤ) ∣ k then f.coeff (k / q) else 0) *
        (if (q : ℤ) ∣ ((q : ℤ) * m - k) then g.coeff (((q : ℤ) * m - k) / q) else 0)) <| by
        intro k hk; by_cases hdk : (q : ℤ) ∣ k
        · obtain ⟨j, rfl⟩ := hdk; exact ⟨j, rfl⟩
        · exfalso; apply hk; simp [hdk]
      rw [← htsum]; refine tsum_congr fun j ↦ ?_
      have hsub : (q : ℤ) * m - (q : ℤ) * j = (q : ℤ) * (m - j) := by ring
      simp only [dvd_mul_right, hsub, ↓reduceIte, Int.mul_ediv_cancel_left j hq0,
        Int.mul_ediv_cancel_left (m - j) hq0]
    · simp only [hdvd, ↓reduceIte, mul_coeff]
      have hzero : ∀ k : ℤ,
          (if (q : ℤ) ∣ k then f.coeff (k / q) else 0) *
          (if (q : ℤ) ∣ (n - k) then g.coeff ((n - k) / q) else 0) = 0 := fun k ↦ by
        by_cases hdk : (q : ℤ) ∣ k
        · have hdnk : ¬ (q : ℤ) ∣ (n - k) := fun h ↦ hdvd (by simpa using dvd_add hdk h)
          simp [hdnk]
        · simp [hdk]
      simp [hzero]
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; by_cases h : (q : ℤ) ∣ n <;> simp [h]
  commutes' c := by ext n; simpa [algebraMap_coeff] using frobenius_const_coeff hq c n

@[simp] theorem frobenius_coeff (q : ℕ) (hq : 0 < q) (f : RobbaRing K) (n : ℤ) :
    (frobenius q hq f).coeff n = if (q : ℤ) ∣ n then f.coeff (n / q) else 0 := rfl

theorem frobenius_coeff_mul (q : ℕ) (hq : 0 < q) (f : RobbaRing K) (m : ℤ) :
    (frobenius q hq f).coeff ((q : ℤ) * m) = f.coeff m := by
  simp only [frobenius_coeff, dvd_mul_right, ↓reduceIte,
    Int.mul_ediv_cancel_left m (Int.natCast_ne_zero.mpr hq.ne')]

/-- `psi q hq` is a left inverse to `frobenius q hq`: `ψ_q (φ_q f) = f`. -/
@[simp] theorem psi_frobenius (q : ℕ) (hq : 0 < q) (f : RobbaRing K) :
    psi q hq (frobenius q hq f) = f := by
  ext m; rw [psi_coeff, frobenius_coeff_mul]

/-- Projection formula: `ψ_q (φ_q(f) * g) = f * ψ_q(g)`. -/
theorem psi_frobenius_mul (q : ℕ) (hq : 0 < q) (f g : RobbaRing K) :
    psi q hq (frobenius q hq f * g) = f * psi q hq g := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  ext n
  simp only [psi_coeff, mul_coeff]
  have hinj : Function.Injective (fun j : ℤ ↦ (q : ℤ) * j) := mul_right_injective₀ hq0
  have htsum := hinj.tsum_eq (f := fun k : ℤ ↦
    (frobenius q hq f).coeff k * g.coeff ((q : ℤ) * n - k)) <| by
    intro k hk
    by_cases hdk : (q : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hdk; exact ⟨j, rfl⟩
    · exfalso; apply hk; simp [hdk]
  rw [← htsum]
  refine tsum_congr fun j ↦ ?_
  have hsub : (q : ℤ) * n - (q : ℤ) * j = (q : ℤ) * (n - j) := by ring
  rw [frobenius_coeff_mul, hsub]

/-- The Frobenius endomorphism `frobenius q hq` is injective. -/
theorem frobenius_injective (q : ℕ) (hq : 0 < q) :
    Function.Injective (frobenius (K := K) q hq) :=
  Function.LeftInverse.injective (psi_frobenius q hq)

@[simp] theorem frobenius_monomial (q : ℕ) (hq : 0 < q) (m : ℤ) (c : K) :
    frobenius q hq (monomial m c : RobbaRing K) = monomial ((q : ℤ) * m) c := by
  ext n; by_cases h : n = (q : ℤ) * m
  · subst h; rw [frobenius_coeff_mul, monomial_coeff, monomial_coeff]; simp
  · by_cases hdvd : (q : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk : k ≠ m := fun hkm ↦ h (by rw [hkm])
      rw [frobenius_coeff_mul, monomial_coeff, monomial_coeff]; simp [h, hk]
    · simp [h, hdvd]

@[simp] theorem frobenius_T (q : ℕ) (hq : 0 < q) :
    frobenius q hq (T : RobbaRing K) = monomial (q : ℤ) 1 := by
  ext n
  have hT : (T : RobbaRing K) = monomial 1 1 := by ext k; simp
  rw [hT, frobenius_monomial, mul_one]

/-- Frobenius preserves the open-unit-disc subalgebra inside `RobbaRing K`. -/
theorem frobenius_mem_range_ofOnOpenDisc (q : ℕ) (hq : 0 < q)
    (f : PowerSeries.OnOpenDisc.subring K 1) :
    ∃ g : PowerSeries.OnOpenDisc.subring K 1,
      frobenius q hq (ofOnOpenDisc f) = ofOnOpenDisc g := by
  refine ⟨openDiscPart (frobenius q hq (ofOnOpenDisc f)), ?_⟩
  ext n; by_cases hn : 0 ≤ n
  · simp [hn, Int.toNat_of_nonneg hn]
  · simp only [ofOnOpenDisc_coeff, hn, ↓reduceIte]
    by_cases hdvd : (q : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm : ¬ (0 : ℤ) ≤ m := fun hm0 ↦ hn (mul_nonneg (Int.natCast_nonneg q) hm0)
      rw [frobenius_coeff_mul, ofOnOpenDisc_coeff]; simp [hm]
    · simp [hdvd]

/-- Commutation of `logDeriv` and Frobenius: `∂(φ_q(f)) = q • φ_q(∂f)`. -/
theorem logDeriv_frobenius (q : ℕ) (hq : 0 < q) (f : RobbaRing K) :
    logDeriv (frobenius q hq f) = (q : K) • frobenius q hq (logDeriv f) := by
  ext n; by_cases hdvd : (q : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    simp only [logDeriv_coeff, smul_coeff, frobenius_coeff_mul, Int.cast_mul, Int.cast_natCast]
    ring
  · simp [hdvd]

/-! ### Analytic residue pairing on `RobbaRing K` -/

/-- The alternating analytic residue pairing `(f, g) ↦ [T^0](f · ∂g) = res(f · dg)` on
`RobbaRing K`. -/
noncomputable def resPairing : RobbaRing K →ₗ[K] RobbaRing K →ₗ[K] K :=
  LinearMap.mk₂ K (fun f g ↦ (f * logDeriv g).coeff 0)
    (fun _ _ _ ↦ by rw [add_mul, add_coeff])
    (fun _ _ _ ↦ by rw [smul_mul_assoc, smul_coeff, smul_eq_mul])
    (fun _ _ _ ↦ by rw [map_add, mul_add, add_coeff])
    (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm, smul_coeff, smul_eq_mul])

theorem resPairing_apply (f g : RobbaRing K) :
    resPairing f g = (f * logDeriv g).coeff 0 := rfl

/-- The residue pairing equals `res (f * deriv g) = [T⁻¹](f · d/dT g)`. -/
theorem resPairing_eq_res_mul_deriv (f g : RobbaRing K) :
    resPairing f g = res (f * deriv g) := by
  rw [resPairing_apply, logDeriv_eq_T_mul_deriv, ← mul_assoc, mul_comm f T, mul_assoc, mul_coeff]
  have hT : (fun k : ℤ ↦ (T : RobbaRing K).coeff k * (f * deriv g).coeff (0 - k)) =
      fun k : ℤ ↦ (Pi.single (1 : ℤ) (1 : K) : ℤ → K) k * (f * deriv g).coeff (0 - k) := by
    ext k; simp [Pi.single_apply]
  rw [hT, tsum_single_mul_sub, one_mul, zero_sub, res_apply]

/-- Explicit `ℤ`-indexed series expansion of `RobbaRing.resPairing`. -/
theorem resPairing_eq_tsum (f g : RobbaRing K) :
    resPairing f g = ∑' n : ℤ, (n : K) * f.coeff (-n) * g.coeff n :=
  tsum_resPairing_eq f.coeff g.coeff

/-- Skew-symmetry of `RobbaRing.resPairing`. -/
theorem resPairing_skew (f g : RobbaRing K) : resPairing f g = -resPairing g f := by
  rw [resPairing_eq_tsum, resPairing_eq_tsum]; exact tsum_resPairing_skew f.coeff g.coeff

@[simp] theorem resPairing_algebraMap_right (f : RobbaRing K) (c : K) :
    resPairing f (algebraMap K (RobbaRing K) c) = 0 := by simp [resPairing_apply]

@[simp] theorem resPairing_algebraMap_left (c : K) (g : RobbaRing K) :
    resPairing (algebraMap K (RobbaRing K) c) g = 0 := by
  rw [resPairing_skew, resPairing_algebraMap_right, neg_zero]

/-- The open-unit-disc subalgebra is isotropic for `RobbaRing.resPairing`. -/
theorem resPairing_ofOnOpenDisc_eq_zero (f g : PowerSeries.OnOpenDisc.subring K 1) :
    resPairing (ofOnOpenDisc f) (ofOnOpenDisc g) = 0 := by
  rw [resPairing_eq_tsum]
  have hzero : ∀ n : ℤ, (n : K) * (ofOnOpenDisc f).coeff (-n) * (ofOnOpenDisc g).coeff n = 0 :=
    fun n ↦ by
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · simp [ofOnOpenDisc_coeff_of_neg g hn]
      · simp
      · simp [ofOnOpenDisc_coeff_of_neg f (neg_lt_zero.mpr hn)]
  simp only [hzero, tsum_zero]

/-- The strictly negative-degree submodule is isotropic for `RobbaRing.resPairing`. -/
theorem resPairing_negPart_eq_zero {f g : RobbaRing K}
    (hf : f ∈ negPartSubmodule K) (hg : g ∈ negPartSubmodule K) : resPairing f g = 0 := by
  rw [resPairing_eq_tsum]
  have hzero : ∀ n : ℤ, (n : K) * f.coeff (-n) * g.coeff n = 0 := fun n ↦ by
    by_cases hn : 0 ≤ n
    · have hg0 : g.coeff n = 0 := by
        have := (mem_negPartSubmodule.mp hg) n.toNat
        rwa [Int.toNat_of_nonneg hn] at this
      simp [hg0]
    · have hf0 : f.coeff (-n) = 0 := by
        have := (mem_negPartSubmodule.mp hf) (-n).toNat
        rwa [Int.toNat_of_nonneg (by omega)] at this
      simp [hf0]
  simp only [hzero, tsum_zero]

/-- Frobenius equivariance: `resPairing (φ_q f) (φ_q g) = q * resPairing f g`. -/
theorem resPairing_frobenius (q : ℕ) (hq : 0 < q) (f g : RobbaRing K) :
    resPairing (frobenius q hq f) (frobenius q hq g) = (q : K) * resPairing f g := by
  rw [resPairing_apply, logDeriv_frobenius, mul_smul_comm, ← map_mul, smul_coeff,
    show (0 : ℤ) = (q : ℤ) * 0 by ring, frobenius_coeff_mul, resPairing_apply]

@[simp] theorem resPairing_TInv_T : resPairing (TInv : RobbaRing K) T = 1 := by
  simp [resPairing_apply, logDeriv_T, TInv_mul_T]

/-- Left nondegeneracy of `RobbaRing.resPairing` modulo constants in characteristic zero. -/
theorem resPairing_eq_zero_forall_right_iff [CharZero K] (f : RobbaRing K) :
    (∀ g : RobbaRing K, resPairing f g = 0) ↔ ∃ c : K, f = algebraMap K (RobbaRing K) c := by
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, fun ⟨c, hc⟩ g ↦ hc ▸ resPairing_algebraMap_left c g⟩
  ext n; by_cases hn : n = 0
  · subst hn; simp
  · have hval := h (monomial (-n) 1)
    rw [resPairing_apply, logDeriv_monomial, mul_coeff] at hval
    simp only [monomial_coeff] at hval
    simp [hn, coeff_zero_of_resPairing_monomial hn hval]

/-- Right nondegeneracy of `RobbaRing.resPairing` modulo constants in characteristic zero. -/
theorem resPairing_eq_zero_forall_left_iff [CharZero K] (g : RobbaRing K) :
    (∀ f : RobbaRing K, resPairing f g = 0) ↔ ∃ c : K, g = algebraMap K (RobbaRing K) c := by
  simp_rw [resPairing_skew _ g, neg_eq_zero]; exact resPairing_eq_zero_forall_right_iff g

/-- Left nondegeneracy of `RobbaRing.resPairing` on `zeroConstSubmodule K`. -/
theorem resPairing_zeroConst_left_nondegenerate [CharZero K] (f : zeroConstSubmodule K)
    (h : ∀ g : zeroConstSubmodule K, resPairing f.1 g.1 = 0) : f = 0 := by
  apply Subtype.ext
  have hall : ∀ g : RobbaRing K, resPairing f.1 g = 0 := fun g ↦ by
    have h0 := h ⟨g - algebraMap K (RobbaRing K) (g.coeff 0), by simp⟩
    simpa [map_sub, resPairing_algebraMap_right] using h0
  obtain ⟨c, hc⟩ := (resPairing_eq_zero_forall_right_iff f.1).mp hall
  have hc0 : c = 0 := by
    have h0 : f.1.coeff 0 = 0 := mem_zeroConstSubmodule.mp f.2
    rw [hc, algebraMap_coeff] at h0; simpa using h0
  change f.1 = 0; rw [hc, hc0, map_zero]

/-- Right nondegeneracy of `RobbaRing.resPairing` on `zeroConstSubmodule K`. -/
theorem resPairing_zeroConst_right_nondegenerate [CharZero K] (g : zeroConstSubmodule K)
    (h : ∀ f : zeroConstSubmodule K, resPairing f.1 g.1 = 0) : g = 0 :=
  resPairing_zeroConst_left_nondegenerate g fun f ↦ by rw [resPairing_skew, h f, neg_zero]

/-- Left nondegeneracy pairing `negPartSubmodule K` against `openDiscZeroConstSubmodule K`. -/
theorem resPairing_negPart_openDisc_left_nondegenerate [CharZero K] (f : negPartSubmodule K)
    (h : ∀ g : openDiscZeroConstSubmodule K, resPairing f.1 (ofOnOpenDisc g.1) = 0) : f = 0 := by
  apply Subtype.ext; ext n
  by_cases hn : 0 ≤ n
  · have := (mem_negPartSubmodule.mp f.2) n.toNat
    rwa [Int.toNat_of_nonneg hn] at this
  · let k : ℕ := (-n).toNat
    have hk_pos : 0 < k := by omega
    let g₀ : PowerSeries.OnOpenDisc.subring K 1 :=
      ⟨PowerSeries.monomial k (1 : K),
        PowerSeries.OnOpenDisc.mem_subring.mpr (PowerSeries.onOpenDisc_monomial k 1)⟩
    have hg₀ : g₀ ∈ openDiscZeroConstSubmodule K := by
      rw [mem_openDiscZeroConstSubmodule, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [g₀, PowerSeries.coeff_monomial, hk_pos.ne]
    have hval := h ⟨g₀, hg₀⟩
    have hmono : ofOnOpenDisc g₀ = monomial (k : ℤ) 1 := by
      ext m; by_cases hm : m = (k : ℤ)
      · subst hm; simp [g₀]
      · by_cases hm0 : 0 ≤ m
        · have hne : m.toNat ≠ k := by omega
          simp [g₀, hm, hm0, PowerSeries.coeff_monomial, hne]
        · simp [hm, hm0]
    rw [hmono, resPairing_apply, logDeriv_monomial] at hval
    have hconv : (f.1 * monomial (k : ℤ) (((k : ℤ) : K) * 1)).coeff 0 =
        f.1.coeff n * (((k : ℤ) : K) * 1) := by
      have hsub : (0 : ℤ) - (k : ℤ) = n := by omega
      have harg : (fun j : ℤ ↦ f.1.coeff j *
          (monomial (k : ℤ) (((k : ℤ) : K) * 1)).coeff (0 - j)) =
          fun j : ℤ ↦ f.1.coeff j *
            (Pi.single (k : ℤ) (((k : ℤ) : K) * 1) : ℤ → K) (0 - j) := by
        ext j; simp [Pi.single_apply]
      rw [mul_coeff, harg, tsum_mul_sub_single, hsub]
    rw [hconv] at hval
    simpa [mul_one, Int.cast_natCast, hk_pos.ne'] using hval

/-- Right nondegeneracy pairing `negPartSubmodule K` against `openDiscZeroConstSubmodule K`. -/
theorem resPairing_negPart_openDisc_right_nondegenerate [CharZero K]
    (g : openDiscZeroConstSubmodule K)
    (h : ∀ f : negPartSubmodule K, resPairing f.1 (ofOnOpenDisc g.1) = 0) : g = 0 := by
  apply Subtype.ext; apply Subtype.ext; ext k
  by_cases hk : k = 0
  · subst hk; simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
      mem_openDiscZeroConstSubmodule.mp g.2
  · have hfk : (monomial (-(k : ℤ)) (1 : K) : RobbaRing K) ∈ negPartSubmodule K := by
      rw [mem_negPartSubmodule]
      intro m
      have hne : (m : ℤ) ≠ -(k : ℤ) := by omega
      simp [hne]
    have hval := h ⟨monomial (-(k : ℤ)) 1, hfk⟩
    rw [resPairing_apply] at hval
    have hconv : (monomial (-(k : ℤ)) (1 : K) * logDeriv (ofOnOpenDisc g.1)).coeff 0 =
        1 * (logDeriv (ofOnOpenDisc g.1)).coeff (k : ℤ) := by
      have harg : (fun j : ℤ ↦ (monomial (-(k : ℤ)) (1 : K)).coeff j *
          (logDeriv (ofOnOpenDisc g.1)).coeff (0 - j)) =
          fun j : ℤ ↦ (Pi.single (-(k : ℤ)) (1 : K) : ℤ → K) j *
            (logDeriv (ofOnOpenDisc g.1)).coeff (0 - j) := by
        ext j; simp [Pi.single_apply]
      rw [mul_coeff, harg, tsum_single_mul_sub]
      simp
    rw [hconv] at hval
    simpa [one_mul, logDeriv_coeff, ofOnOpenDisc_coeff_natCast, Int.cast_natCast, hk] using hval

end Ring

end RobbaRing

/-! ### `p`-adic inverse-integer norm bounds and concrete `ℚ_[p]` witnesses -/

section PadicWitnesses

/-- In `ℚ_[p]`, the inverse of every positive natural number `n` has norm at most `n`. -/
theorem padic_norm_inv_natCast_le {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    ‖((n : ℚ_[p]))⁻¹‖ ≤ (n : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩; rw [norm_inv]
  exact inv_le_of_inv_le₀ (by positivity) (Padic.inv_natCast_le_norm_natCast n)

/-- In any normed `ℚ_[p]`-algebra field `K`, the inverse of every positive natural number `n`
has norm at most `n`. -/
theorem norm_inv_natCast_le_of_normedAlgebra_padic {p : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) (hn : 0 < n) :
    ‖((n : K))⁻¹‖ ≤ (n : ℝ) := by
  have hcast : ((n : K))⁻¹ = ((n : ℚ_[p]))⁻¹ • (1 : K) := by
    rw [Algebra.smul_def, mul_one, map_inv₀, map_natCast]
  rw [hcast]
  calc ‖((n : ℚ_[p]))⁻¹ • (1 : K)‖ ≤ ‖((n : ℚ_[p]))⁻¹‖ * ‖(1 : K)‖ := norm_smul_le _ _
    _ = ‖((n : ℚ_[p]))⁻¹‖ := by simp
    _ ≤ (n : ℝ) := padic_norm_inv_natCast_le n hn

/-- Concrete `ℚ_[p]` witness: `resPairing T⁻¹ T = 1`. -/
theorem RobbaRing.resPairing_TInv_T_padic {p : ℕ} [Fact p.Prime] :
    RobbaRing.resPairing (RobbaRing.TInv : RobbaRing ℚ_[p]) RobbaRing.T = 1 :=
  RobbaRing.resPairing_TInv_T

/-- Concrete `ℚ_[p]` witness: Frobenius–derivation commutation on `T`. -/
theorem RobbaRing.logDeriv_frobenius_T_padic {p : ℕ} [Fact p.Prime] :
    RobbaRing.logDeriv
      (RobbaRing.frobenius p (Fact.out : p.Prime).pos (RobbaRing.T : RobbaRing ℚ_[p])) =
      (p : ℚ_[p]) • RobbaRing.frobenius p (Fact.out : p.Prime).pos
        (RobbaRing.logDeriv (RobbaRing.T : RobbaRing ℚ_[p])) :=
  RobbaRing.logDeriv_frobenius p (Fact.out : p.Prime).pos RobbaRing.T

/-- Concrete `ℚ_[p]` witness: `logDerivZeroConstEquiv` fixes `T`. -/
theorem RobbaRing.logDerivZeroConstEquiv_padic_T {p : ℕ} [Fact p.Prime] :
    (RobbaRing.logDerivZeroConstEquiv (K := ℚ_[p])
      ⟨RobbaRing.T, by simp⟩ : RobbaRing ℚ_[p]) = RobbaRing.T := by simp

/-- Concrete `ℚ_[p]` separation witness: `T⁻¹ ∉ range(ofOnOpenDisc)`. -/
theorem RobbaRing.TInv_not_mem_range_ofOnOpenDisc_padic {p : ℕ} [Fact p.Prime] :
    (RobbaRing.TInv : RobbaRing ℚ_[p]) ∉ Set.range (RobbaRing.ofOnOpenDisc (K := ℚ_[p])) := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun x ↦ x.coeff (-1)) hf
  simp only [RobbaRing.ofOnOpenDisc_coeff_of_neg f (by decide : (-1 : ℤ) < 0),
    RobbaRing.TInv_coeff, ↓reduceIte] at h
  exact zero_ne_one h

/-- Concrete `ℚ_[p]` non-membership witness: `n ↦ p ^ (-n ^ 2)` (for `n ≥ 0`) does not lie in
`RobbaRing ℚ_[p]`. -/
theorem exists_not_isRobba_padic {p : ℕ} [Fact p.Prime] :
    ∃ a : ℤ → ℚ_[p], ¬ IsRobba ℚ_[p] a := by
  refine ⟨fun n : ℤ ↦ if 0 ≤ n then ((p : ℚ_[p])⁻¹) ^ (n.toNat ^ 2) else 0, ?_⟩
  intro hrob
  obtain ⟨r, hr₀, hr₁, ha⟩ := isRobba_iff.mp hrob
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between hr₁
  have hρ_pos : 0 < ρ := hr₀.trans_lt hρ₁
  have hlim :=
    (tendsto_cofinite_int_iff.mp ((isOnAnnulus_iff.mp ha) ρ (by rwa [max_eq_right hr₀]) hρ₂)).1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp_gt).eventually_gt_atTop ρ⁻¹).exists
  let n : ℕ := max (max N M) 1
  have hp_norm : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := by rw [norm_inv, Padic.norm_p, inv_inv]
  have hge1 : 1 ≤ (p : ℝ) ^ n * ρ := by
    have hpow : ρ⁻¹ < (p : ℝ) ^ n :=
      hM.trans_le (pow_le_pow_right₀ hp_gt.le (le_trans (le_max_right N M) (le_max_left _ 1)))
    have hmul := mul_lt_mul_of_pos_right hpow hρ_pos
    rw [inv_mul_cancel₀ hρ_pos.ne'] at hmul; exact hmul.le
  have hterm : 1 ≤ ‖if (0 : ℤ) ≤ (n : ℤ) then ((p : ℚ_[p])⁻¹) ^ (n ^ 2) else 0‖ *
      ρ ^ (n : ℤ) := by
    simp only [Nat.cast_nonneg, ↓reduceIte, norm_pow, hp_norm, zpow_natCast]
    rw [show (p : ℝ) ^ (n ^ 2) * ρ ^ n = ((p : ℝ) ^ n * ρ) ^ n by rw [mul_pow, ← pow_mul, sq]]
    exact one_le_pow₀ hge1
  have hlt1 := hN n (le_trans (le_max_left N M) (le_max_left _ 1))
  simp only [Real.dist_eq, sub_zero, Int.toNat_natCast] at hlt1
  linarith [(le_abs_self _).trans_lt hlt1]

end PadicWitnesses

end LaurentSeries
