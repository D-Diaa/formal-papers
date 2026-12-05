module

public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic Annulus Rings and the Robba Ring

This module develops analytic Laurent series converging on open annuli `max 0 r < |T| < R` and the
Robba ring `RobbaRing K = ⋃_{0 ≤ r < 1} O(A_{r, 1})` over a normed field `K` (with Cauchy
convolution ring and algebra structures over complete normed fields). It also establishes the
canonical direct-sum decompositions separating the open-unit-disc part, the strictly
negative-degree part, and the constant term.

## Main declarations

- `PowerSeries.OnOpenDisc.instAlgebra`: `K`-algebra structure on
  `PowerSeries.OnOpenDisc.subring K R`.
- `LaurentSeries.IsOnAnnulus`, `LaurentSeries.AnnulusRing`: open-annulus analyticity and the
  commutative `K`-algebra `AnnulusRing K r R` (`monomial`, `T`, `TInv`, `isUnit_T`, `restrict`,
  `ofOnOpenDisc`).
- `LaurentSeries.IsRobba`, `LaurentSeries.RobbaRing`: the Robba ring `⋃_{0 ≤ r < 1} O(A_{r, 1})`
  (`monomial`, `T`, `TInv`, `isUnit_T`, `ofAnnulus`, `ofOnOpenDisc`, `negPartSubmodule`,
  `zeroConstSubmodule`, `openDiscZeroConstSubmodule`, `openDiscPart`, `negPart`,
  `decompOpenDiscEquiv`, `decompConstEquiv`, `zeroConstDecompEquiv`).
-/

@[expose] public section

open Filter Topology

namespace PowerSeries.OnOpenDisc

/-- A normed field `K` acts on `PowerSeries.OnOpenDisc.subring K R` via constant power series. -/
noncomputable instance instAlgebra {K : Type*} [NormedField K] {R : ℝ} :
    Algebra K (PowerSeries.OnOpenDisc.subring K R) :=
  RingHom.toAlgebra
    { toFun := fun c ↦ ⟨PowerSeries.C c,
        PowerSeries.OnOpenDisc.mem_subring.mpr (PowerSeries.onOpenDisc_C c)⟩
      map_one' := Subtype.ext (map_one PowerSeries.C)
      map_mul' := fun a b ↦ Subtype.ext (map_mul PowerSeries.C a b)
      map_zero' := Subtype.ext (map_zero PowerSeries.C)
      map_add' := fun a b ↦ Subtype.ext (map_add PowerSeries.C a b) }

@[simp] theorem coe_algebraMap {K : Type*} [NormedField K] {R : ℝ} (c : K) :
    ((algebraMap K (PowerSeries.OnOpenDisc.subring K R) c :
      PowerSeries.OnOpenDisc.subring K R) : PowerSeries K) = PowerSeries.C c := rfl

@[simp] theorem coe_smul {K : Type*} [NormedField K] {R : ℝ} (c : K)
    (f : PowerSeries.OnOpenDisc.subring K R) :
    ((c • f : PowerSeries.OnOpenDisc.subring K R) : PowerSeries K) = c • (f : PowerSeries K) := by
  change PowerSeries.C c * (f : PowerSeries K) = c • (f : PowerSeries K); ext n; simp

end PowerSeries.OnOpenDisc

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

private lemma bddAbove_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let s : Finset ℝ := (Finset.range N).image f ∪ {1}
  have h1 : (1 : ℝ) ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  refine ⟨s.max' ⟨1, h1⟩, le_trans zero_le_one (Finset.le_max' s 1 h1), fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact Finset.le_max' s (f n)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr hn)))
  · have hlt : |f n| < 1 := by simpa [Real.dist_eq] using hN n (not_lt.mp hn)
    exact (le_abs_self (f n)).trans (hlt.le.trans (Finset.le_max' s 1 h1))

private lemma bddAbove_int_of_tendsto_zero {f : ℤ → ℝ} (hf : Tendsto f cofinite (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, f n ≤ C := by
  obtain ⟨hpos, hneg⟩ := tendsto_cofinite_int_iff.mp hf
  obtain ⟨C₁, hC₁, h₁⟩ := bddAbove_of_tendsto_zero hpos
  obtain ⟨C₂, _, h₂⟩ := bddAbove_of_tendsto_zero hneg
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun n ↦ ?_⟩
  rcases le_total (0 : ℤ) n with hn | hn
  · exact ((Int.toNat_of_nonneg hn) ▸ h₁ n.toNat).trans (le_max_left _ _)
  · exact ((show -((-n).toNat : ℤ) = n by omega) ▸ h₂ (-n).toNat).trans (le_max_right _ _)

private lemma zpow_nat_eq_mul_div_pow {ρ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (n : ℕ) :
    ρ ^ (n : ℤ) = ρ₂ ^ (n : ℤ) * (ρ / ρ₂) ^ n := by
  rw [zpow_natCast, zpow_natCast, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hρ₂.ne')]

private lemma zpow_neg_nat_eq_mul_div_pow {ρ₁ ρ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : 0 < ρ) (n : ℕ) :
    ρ ^ (-(n : ℤ)) = ρ₁ ^ (-(n : ℤ)) * (ρ₁ / ρ) ^ n := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]; field_simp

private lemma tsum_mul_sub_comm {K : Type*} [NormedField K] (a b : ℤ → K) (n : ℤ) :
    (∑' k : ℤ, a k * b (n - k)) = ∑' k : ℤ, b k * a (n - k) := by
  rw [← (Equiv.subLeft n).tsum_eq (fun k ↦ a k * b (n - k))]
  exact tsum_congr fun k ↦ by simp [Equiv.subLeft_apply, mul_comm]

private lemma tsum_single_mul_sub {K : Type*} [NormedField K] (m : ℤ) (c : K) (b : ℤ → K)
    (n : ℤ) : (∑' k : ℤ, (Pi.single m c : ℤ → K) k * b (n - k)) = c * b (n - m) := by
  rw [tsum_eq_single m]; · simp
  · intro k hk; simp [Pi.single_eq_of_ne hk]

private lemma tsum_mul_sub_single {K : Type*} [NormedField K] (a : ℤ → K) (m : ℤ) (c : K)
    (n : ℤ) : (∑' k : ℤ, a k * (Pi.single m c : ℤ → K) (n - k)) = a (n - m) * c := by
  rw [tsum_mul_sub_comm, tsum_single_mul_sub, mul_comm]

private lemma tsum_single_mul_single {K : Type*} [NormedField K] (m₁ m₂ : ℤ) (c₁ c₂ : K) (n : ℤ) :
    (∑' k : ℤ, (Pi.single m₁ c₁ : ℤ → K) k * (Pi.single m₂ c₂ : ℤ → K) (n - k)) =
      if n = m₁ + m₂ then c₁ * c₂ else 0 := by
  rw [tsum_single_mul_sub, Pi.single_apply]
  by_cases hn : n = m₁ + m₂
  · subst hn; simp
  · have hne : n - m₁ ≠ m₂ := by omega
    simp [hn, hne]

private lemma ofOnOpenDisc_C_coeff {K : Type*} [NormedField K] (c : K) (n : ℤ) :
    (if 0 ≤ n then PowerSeries.coeff n.toNat (PowerSeries.C c) else 0) =
      if n = 0 then c else 0 := by
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hpos : 0 ≤ n
    · have hne : n.toNat ≠ 0 := by omega
      simp [h0, hpos, PowerSeries.coeff_C, hne]
    · simp [h0, hpos]

end PrivateHelpers

/-! ### Analyticity on an open annulus `max 0 r < |T| < R` -/

/-- A two-sided sequence `a : ℤ → K` defines an analytic function on the open annulus
`max 0 r < |T| < R` when `‖a n‖ * ρ ^ n → 0` along `cofinite` for every `max 0 r < ρ < R`. -/
def IsOnAnnulus (K : Type*) [NormedField K] (r R : ℝ) (a : ℤ → K) : Prop :=
  ∀ ρ : ℝ, max 0 r < ρ → ρ < R → Tendsto (fun n : ℤ ↦ ‖a n‖ * ρ ^ n) cofinite (𝓝 0)

section AnnulusPredicate

variable {K : Type*} [NormedField K] {r R r₁ r₂ R₁ R₂ : ℝ} {a b c : ℤ → K}

/-- Characterization of `IsOnAnnulus`. -/
theorem isOnAnnulus_iff :
    IsOnAnnulus K r R a ↔
      ∀ ρ : ℝ, max 0 r < ρ → ρ < R → Tendsto (fun n : ℤ ↦ ‖a n‖ * ρ ^ n) cofinite (𝓝 0) :=
  Iff.rfl

/-- Analyticity on an annulus restricts to every smaller subannulus. -/
theorem IsOnAnnulus.mono (ha : IsOnAnnulus K r₁ R₁ a) (hr : r₁ ≤ r₂) (hR : R₂ ≤ R₁) :
    IsOnAnnulus K r₂ R₂ a :=
  fun ρ hρ₁ hρ₂ ↦ ha ρ ((max_le_max_left 0 hr).trans_lt hρ₁) (hρ₂.trans_le hR)

@[simp] theorem isOnAnnulus_zero : IsOnAnnulus K r R (0 : ℤ → K) := fun _ _ _ ↦ by simp

@[simp] theorem isOnAnnulus_single (m : ℤ) (c : K) : IsOnAnnulus K r R (Pi.single m c) := by
  intro ρ _ _; refine tendsto_nhds_of_eventually_eq ?_; rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton m).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne; exact hn (by simp [Pi.single_eq_of_ne hne])

theorem IsOnAnnulus.add (ha : IsOnAnnulus K r R a) (hb : IsOnAnnulus K r R b) :
    IsOnAnnulus K r R (a + b) := by
  intro ρ hρ₁ hρ₂
  have hρ : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  have hlim : Tendsto (fun n : ℤ ↦ ‖a n‖ * ρ ^ n + ‖b n‖ * ρ ^ n) cofinite (𝓝 0) := by
    simpa using (ha ρ hρ₁ hρ₂).add (hb ρ hρ₁ hρ₂)
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hlim
  calc ‖(a + b) n‖ * ρ ^ n ≤ (‖a n‖ + ‖b n‖) * ρ ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_nonneg hρ.le n)
    _ = ‖a n‖ * ρ ^ n + ‖b n‖ * ρ ^ n := add_mul _ _ _

theorem IsOnAnnulus.neg (ha : IsOnAnnulus K r R a) : IsOnAnnulus K r R (-a) :=
  fun ρ hρ₁ hρ₂ ↦ by simpa using ha ρ hρ₁ hρ₂

theorem IsOnAnnulus.sub (ha : IsOnAnnulus K r R a) (hb : IsOnAnnulus K r R b) :
    IsOnAnnulus K r R (a - b) := by simpa [sub_eq_add_neg] using ha.add hb.neg

theorem IsOnAnnulus.smul (c : K) (ha : IsOnAnnulus K r R a) : IsOnAnnulus K r R (c • a) :=
  fun ρ hρ₁ hρ₂ ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc] using (ha ρ hρ₁ hρ₂).const_mul ‖c‖

/-- **Geometric decay and absolute summability on an open annulus.** For every radius
`max 0 r < ρ < R`, `fun n : ℤ ↦ ‖a n‖ * ρ ^ n` is summable. -/
theorem IsOnAnnulus.summable_norm_mul_zpow (ha : IsOnAnnulus K r R a) {ρ : ℝ}
    (hρ₁ : max 0 r < ρ) (hρ₂ : ρ < R) : Summable (fun n : ℤ ↦ ‖a n‖ * ρ ^ n) := by
  obtain ⟨ρ₁, hρ₁_gt, hρ₁_lt⟩ := exists_between hρ₁
  obtain ⟨ρ₂, hρ₂_gt, hρ₂_lt⟩ := exists_between hρ₂
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  have hρ₁_pos : 0 < ρ₁ := (le_max_left 0 r).trans_lt hρ₁_gt
  have hρ₂_pos : 0 < ρ₂ := hρ_pos.trans hρ₂_gt
  rw [summable_int_iff_summable_nat_and_neg]; constructor
  · obtain ⟨C, _, hbound⟩ := bddAbove_int_of_tendsto_zero (ha ρ₂ (hρ₁.trans hρ₂_gt) hρ₂_lt)
    refine ((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hρ₂_pos).mpr hρ₂_gt)).mul_left C).of_nonneg_of_le (fun _ ↦ by positivity)
      fun n ↦ ?_
    rw [zpow_nat_eq_mul_div_pow hρ₂_pos n, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)
  · obtain ⟨C, _, hbound⟩ := bddAbove_int_of_tendsto_zero (ha ρ₁ hρ₁_gt (hρ₁_lt.trans hρ₂))
    refine ((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hρ_pos).mpr hρ₁_lt)).mul_left C).of_nonneg_of_le (fun _ ↦ by positivity)
      fun n ↦ ?_
    rw [zpow_neg_nat_eq_mul_div_pow hρ₁_pos hρ_pos n, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound (-(n : ℤ))) (by positivity)

private lemma IsOnAnnulus.summable_prod_weighted (ha : IsOnAnnulus K r R a)
    (hb : IsOnAnnulus K r R b) {ρ : ℝ} (hρ₁ : max 0 r < ρ) (hρ₂ : ρ < R) :
    Summable (fun p : ℤ × ℤ ↦ (‖a p.1‖ * ρ ^ p.1) * (‖b p.2‖ * ρ ^ p.2)) :=
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  (ha.summable_norm_mul_zpow hρ₁ hρ₂).mul_of_nonneg (hb.summable_norm_mul_zpow hρ₁ hρ₂)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- Cauchy convolution terms of two analytic annulus series are absolutely summable whenever
`max 0 r < R`. -/
theorem IsOnAnnulus.summable_norm_mul_sub (ha : IsOnAnnulus K r R a) (hb : IsOnAnnulus K r R b)
    (h : max 0 r < R) (n : ℤ) : Summable (fun k : ℤ ↦ ‖a k * b (n - k)‖) := by
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between h
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  obtain ⟨C, _, hbound⟩ := bddAbove_int_of_tendsto_zero (hb ρ hρ₁ hρ₂)
  refine (((ha.summable_norm_mul_zpow hρ₁ hρ₂).mul_right C).mul_left (ρ ^ (-n))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hpow : ρ ^ (-n) * (ρ ^ k * ρ ^ (n - k)) = 1 := by
    rw [← zpow_add₀ hρ_pos.ne', ← zpow_add₀ hρ_pos.ne', show -n + (k + (n - k)) = 0 by omega,
      zpow_zero]
  calc ‖a k * b (n - k)‖ = ‖a k‖ * ‖b (n - k)‖ * 1 := by rw [norm_mul, mul_one]
    _ = ‖a k‖ * ‖b (n - k)‖ * (ρ ^ (-n) * (ρ ^ k * ρ ^ (n - k))) := by rw [hpow]
    _ = ρ ^ (-n) * ((‖a k‖ * ρ ^ k) * (‖b (n - k)‖ * ρ ^ (n - k))) := by ring
    _ ≤ ρ ^ (-n) * ((‖a k‖ * ρ ^ k) * C) := by gcongr; exact hbound (n - k)

/-- Over a complete normed field, the Cauchy convolution `∑' k, a k * b (n - k)` is summable
whenever `max 0 r < R`. -/
theorem IsOnAnnulus.summable_mul_sub [CompleteSpace K] (ha : IsOnAnnulus K r R a)
    (hb : IsOnAnnulus K r R b) (h : max 0 r < R) (n : ℤ) :
    Summable (fun k : ℤ ↦ a k * b (n - k)) := (ha.summable_norm_mul_sub hb h n).of_norm

private def convEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := Prod.ext (by dsimp; omega) rfl
  right_inv p := Prod.ext rfl (by dsimp; omega)

/-- Discrete Cauchy convolution preserves analyticity on an open annulus. -/
theorem IsOnAnnulus.mul (ha : IsOnAnnulus K r R a) (hb : IsOnAnnulus K r R b) :
    IsOnAnnulus K r R (fun n : ℤ ↦ ∑' k : ℤ, a k * b (n - k)) := by
  intro ρ hρ₁ hρ₂
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  have hre : Summable (fun p : ℤ × ℤ ↦
      (‖a p.2‖ * ρ ^ p.2) * (‖b (p.1 - p.2)‖ * ρ ^ (p.1 - p.2))) :=
    convEquiv.summable_iff.mpr (ha.summable_prod_weighted hb hρ₁ hρ₂)
  have hsum := ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hre).2
  refine (hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_).tendsto_cofinite_zero
  have hsn := ha.summable_norm_mul_sub hb (hρ₁.trans hρ₂) n
  calc ‖∑' k : ℤ, a k * b (n - k)‖ * ρ ^ n
      ≤ (∑' k : ℤ, ‖a k * b (n - k)‖) * ρ ^ n :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsn) (zpow_nonneg hρ_pos.le n)
    _ = ∑' k : ℤ, ‖a k * b (n - k)‖ * ρ ^ n := tsum_mul_right.symm
    _ = ∑' k : ℤ, (‖a k‖ * ρ ^ k) * (‖b (n - k)‖ * ρ ^ (n - k)) := by
        refine tsum_congr fun k ↦ ?_
        rw [norm_mul, show ρ ^ n = ρ ^ k * ρ ^ (n - k) by
          rw [← zpow_add₀ hρ_pos.ne', add_sub_cancel]]; ring

private lemma IsOnAnnulus.mul_assoc [CompleteSpace K] (ha : IsOnAnnulus K r R a)
    (hb : IsOnAnnulus K r R b) (hc : IsOnAnnulus K r R c) (h : max 0 r < R) (n : ℤ) :
    (∑' i : ℤ, (∑' j : ℤ, a j * b (i - j)) * c (n - i)) =
      ∑' j : ℤ, a j * (∑' k : ℤ, b k * c (n - j - k)) := by
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between h
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  obtain ⟨C, _, hbound⟩ := bddAbove_int_of_tendsto_zero (hc ρ hρ₁ hρ₂)
  have h2d : Summable (Function.uncurry fun i j : ℤ ↦ a j * b (i - j) * c (n - i)) := by
    refine Summable.of_norm ?_
    have hre : Summable (fun p : ℤ × ℤ ↦
        (‖a p.2‖ * ρ ^ p.2) * (‖b (p.1 - p.2)‖ * ρ ^ (p.1 - p.2))) :=
      convEquiv.summable_iff.mpr (ha.summable_prod_weighted hb hρ₁ hρ₂)
    refine ((hre.mul_right C).mul_left (ρ ^ (-n))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun ⟨i, j⟩ ↦ ?_
    have hpow : ρ ^ (-n) * (ρ ^ j * ρ ^ (i - j) * ρ ^ (n - i)) = 1 := by
      rw [← zpow_add₀ hρ_pos.ne', ← zpow_add₀ hρ_pos.ne', ← zpow_add₀ hρ_pos.ne',
        show -n + (j + (i - j) + (n - i)) = 0 by omega, zpow_zero]
    dsimp only [Function.uncurry]
    calc ‖a j * b (i - j) * c (n - i)‖
        = ‖a j‖ * ‖b (i - j)‖ * ‖c (n - i)‖ * 1 := by rw [norm_mul, norm_mul, mul_one]
      _ = ‖a j‖ * ‖b (i - j)‖ * ‖c (n - i)‖ *
            (ρ ^ (-n) * (ρ ^ j * ρ ^ (i - j) * ρ ^ (n - i))) := by rw [hpow]
      _ = ρ ^ (-n) * (((‖a j‖ * ρ ^ j) * (‖b (i - j)‖ * ρ ^ (i - j))) *
            (‖c (n - i)‖ * ρ ^ (n - i))) := by ring
      _ ≤ ρ ^ (-n) * (((‖a j‖ * ρ ^ j) * (‖b (i - j)‖ * ρ ^ (i - j))) * C) := by
          gcongr; exact hbound (n - i)
  have hleft : (∑' i : ℤ, (∑' j : ℤ, a j * b (i - j)) * c (n - i)) =
      ∑' i : ℤ, ∑' j : ℤ, a j * b (i - j) * c (n - i) :=
    tsum_congr fun i ↦ tsum_mul_right.symm
  have hright : (∑' j : ℤ, a j * (∑' k : ℤ, b k * c (n - j - k))) =
      ∑' j : ℤ, ∑' i : ℤ, a j * b (i - j) * c (n - i) := by
    refine tsum_congr fun j ↦ ?_
    rw [← tsum_mul_left, ← (Equiv.subRight j).tsum_eq (fun k ↦ a j * (b k * c (n - j - k)))]
    exact tsum_congr fun i ↦ by
      have heq : n - j - (i - j) = n - i := by omega
      simp only [Equiv.subRight_apply, heq]; ring
  rw [hleft, hright]; exact h2d.tsum_comm.symm

/-- Multiplying an analytic annulus sequence by a subexponentially growing symmetric weight
`w : ℤ → K` preserves analyticity on the open annulus. -/
theorem IsOnAnnulus.mul_weight {w : ℤ → K} (hw_even : ∀ n : ℕ, ‖w (-(n : ℤ))‖ = ‖w n‖)
    (hw_lim : ∀ q : ℝ, 0 < q → q < 1 → Tendsto (fun n : ℕ ↦ ‖w n‖ * q ^ n) atTop (𝓝 0))
    (ha : IsOnAnnulus K r R a) : IsOnAnnulus K r R (fun n : ℤ ↦ w n * a n) := by
  intro ρ hρ₁ hρ₂
  obtain ⟨ρ₁, hρ₁_gt, hρ₁_lt⟩ := exists_between hρ₁
  obtain ⟨ρ₂, hρ₂_gt, hρ₂_lt⟩ := exists_between hρ₂
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  have hρ₁_pos : 0 < ρ₁ := (le_max_left 0 r).trans_lt hρ₁_gt
  have hρ₂_pos : 0 < ρ₂ := hρ_pos.trans hρ₂_gt
  rw [tendsto_cofinite_int_iff]; constructor
  · have hlim₁ := hw_lim (ρ / ρ₂) (by positivity) ((div_lt_one hρ₂_pos).mpr hρ₂_gt)
    have hlim₂ := (tendsto_cofinite_int_iff.mp (ha ρ₂ (hρ₁.trans hρ₂_gt) hρ₂_lt)).1
    have hprod := hlim₁.mul hlim₂; rw [mul_zero] at hprod
    refine hprod.congr fun n ↦ ?_
    dsimp only
    rw [norm_mul, zpow_natCast, zpow_natCast, div_pow]
    field_simp
  · have hlim₁ := hw_lim (ρ₁ / ρ) (by positivity) ((div_lt_one hρ_pos).mpr hρ₁_lt)
    have hlim₂ := (tendsto_cofinite_int_iff.mp (ha ρ₁ hρ₁_gt (hρ₁_lt.trans hρ₂))).2
    have hprod := hlim₁.mul hlim₂; rw [mul_zero] at hprod
    refine hprod.congr fun n ↦ ?_
    dsimp only
    rw [norm_mul, hw_even n, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
    field_simp

/-- Open-disc power series extended by `0` in negative degrees are analytic on every open annulus
`max 0 r < |T| < R`. -/
theorem isOnAnnulus_ofOnOpenDisc {f : PowerSeries K} (hf : f.OnOpenDisc R) :
    IsOnAnnulus K r R (fun n : ℤ ↦ if 0 ≤ n then PowerSeries.coeff n.toNat f else 0) := by
  intro ρ hρ₁ hρ₂
  have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
  rw [tendsto_cofinite_int_iff]; constructor
  · refine ((PowerSeries.isRestricted_iff' ρ f).mp
        (PowerSeries.onOpenDisc_iff.mp hf ρ hρ_pos hρ₂)).congr fun n ↦ ?_
    simp [zpow_natCast]
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : n ≠ 0 := by omega
    simp [h0]

private lemma tsum_ofOnOpenDisc_mul (f g : PowerSeries K) (n : ℤ) :
    (∑' k : ℤ, (if 0 ≤ k then PowerSeries.coeff k.toNat f else 0) *
        (if 0 ≤ n - k then PowerSeries.coeff (n - k).toNat g else 0)) =
      if 0 ≤ n then PowerSeries.coeff n.toNat (f * g) else 0 := by
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g),
      tsum_eq_sum (s := (Finset.range (n.toNat + 1)).image (Nat.cast : ℕ → ℤ))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hnk : 0 ≤ n - (k : ℤ) := by omega
      have hsub : (n - (k : ℤ)).toNat = n.toNat - k := by omega
      simp only [Int.natCast_nonneg, hnk, ↓reduceIte, Int.toNat_natCast, hsub]
    · intro k hk
      by_cases h1 : 0 ≤ k
      · by_cases h2 : 0 ≤ n - k
        · exfalso; exact hk (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (by omega),
            Int.toNat_of_nonneg h1⟩)
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  · simp only [hn, ↓reduceIte]
    have hzero : ∀ k : ℤ, (if 0 ≤ k then PowerSeries.coeff k.toNat f else 0) *
        (if 0 ≤ n - k then PowerSeries.coeff (n - k).toNat g else 0) = 0 := fun k ↦ by
      by_cases hk : 0 ≤ k
      · have hnk : ¬ 0 ≤ n - k := by omega
        simp only [hnk, ↓reduceIte, mul_zero]
      · simp only [hk, ↓reduceIte, zero_mul]
    simp only [hzero, tsum_zero]

end AnnulusPredicate

/-! ### The analytic annulus ring `AnnulusRing K r R` -/

/-- Analytic Laurent series on the open annulus `max 0 r < |T| < R` over `K`. -/
@[ext]
structure AnnulusRing (K : Type*) [NormedField K] (r R : ℝ) where
  /-- The two-sided sequence of Laurent coefficients. -/
  coeff : ℤ → K
  /-- Analytic convergence on the open annulus `max 0 r < |T| < R`. -/
  isOnAnnulus : IsOnAnnulus K r R coeff

namespace AnnulusRing

section Additive

variable {K : Type*} [NormedField K] {r R : ℝ}

/-- Zero element of `AnnulusRing K r R`. -/
instance instZero : Zero (AnnulusRing K r R) := ⟨⟨0, isOnAnnulus_zero⟩⟩

/-- Addition on `AnnulusRing K r R`. -/
instance instAdd : Add (AnnulusRing K r R) :=
  ⟨fun f g ↦ ⟨f.coeff + g.coeff, f.isOnAnnulus.add g.isOnAnnulus⟩⟩

/-- Negation on `AnnulusRing K r R`. -/
instance instNeg : Neg (AnnulusRing K r R) := ⟨fun f ↦ ⟨-f.coeff, f.isOnAnnulus.neg⟩⟩

/-- Subtraction on `AnnulusRing K r R`. -/
instance instSub : Sub (AnnulusRing K r R) :=
  ⟨fun f g ↦ ⟨f.coeff - g.coeff, f.isOnAnnulus.sub g.isOnAnnulus⟩⟩

/-- Scalar multiplication on `AnnulusRing K r R`. -/
instance instSMul : SMul K (AnnulusRing K r R) :=
  ⟨fun c f ↦ ⟨c • f.coeff, f.isOnAnnulus.smul c⟩⟩

@[simp] theorem zero_coeff (n : ℤ) : (0 : AnnulusRing K r R).coeff n = 0 := rfl

@[simp] theorem add_coeff (f g : AnnulusRing K r R) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

@[simp] theorem neg_coeff (f : AnnulusRing K r R) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl

@[simp] theorem sub_coeff (f g : AnnulusRing K r R) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

@[simp] theorem smul_coeff (c : K) (f : AnnulusRing K r R) (n : ℤ) :
    (c • f).coeff n = c * f.coeff n := rfl

/-- Additive abelian group structure on `AnnulusRing K r R`. -/
instance instAddCommGroup : AddCommGroup (AnnulusRing K r R) where
  add_assoc _ _ _ := by ext n; simp [add_assoc]
  zero_add _ := by ext n; simp
  add_zero _ := by ext n; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext n; simp
  add_comm _ _ := by ext n; simp [add_comm]
  sub_eq_add_neg _ _ := by ext n; simp [sub_eq_add_neg]

/-- `K`-vector space structure on `AnnulusRing K r R`. -/
instance instModule : Module K (AnnulusRing K r R) where
  one_smul _ := by ext n; simp
  mul_smul _ _ _ := by ext n; simp [mul_assoc]
  smul_zero _ := by ext n; simp
  smul_add _ _ _ := by ext n; simp [mul_add]
  add_smul _ _ _ := by ext n; simp [add_mul]
  zero_smul _ := by ext n; simp

/-- The monomial `c * T ^ m` in `AnnulusRing K r R`. -/
def monomial (m : ℤ) (c : K) : AnnulusRing K r R := ⟨Pi.single m c, isOnAnnulus_single m c⟩

@[simp] theorem monomial_coeff (m : ℤ) (c : K) (n : ℤ) :
    (monomial m c : AnnulusRing K r R).coeff n = if n = m then c else 0 := by
  simp [monomial, Pi.single_apply]

@[simp] theorem monomial_zero_right (m : ℤ) : (monomial m (0 : K) : AnnulusRing K r R) = 0 := by
  ext n; simp

/-- The coordinate variable `T = 1 * T ^ 1`. -/
def T : AnnulusRing K r R := monomial 1 1

/-- The inverse coordinate variable `T⁻¹ = 1 * T ^ (-1)`. -/
def TInv : AnnulusRing K r R := monomial (-1) 1

@[simp] theorem T_coeff (n : ℤ) : (T : AnnulusRing K r R).coeff n = if n = 1 then 1 else 0 :=
  monomial_coeff 1 1 n

@[simp] theorem TInv_coeff (n : ℤ) :
    (TInv : AnnulusRing K r R).coeff n = if n = -1 then 1 else 0 := monomial_coeff (-1) 1 n

/-- The multiplicative identity `1 = T ^ 0`. -/
instance instOne : One (AnnulusRing K r R) := ⟨monomial 0 1⟩

/-- Cauchy convolution multiplication on `AnnulusRing K r R`. -/
noncomputable instance instMul : Mul (AnnulusRing K r R) :=
  ⟨fun f g ↦ ⟨fun n ↦ ∑' k : ℤ, f.coeff k * g.coeff (n - k), f.isOnAnnulus.mul g.isOnAnnulus⟩⟩

@[simp] theorem one_coeff (n : ℤ) : (1 : AnnulusRing K r R).coeff n = if n = 0 then 1 else 0 :=
  monomial_coeff 0 1 n

@[simp] theorem mul_coeff (f g : AnnulusRing K r R) (n : ℤ) :
    (f * g).coeff n = ∑' k : ℤ, f.coeff k * g.coeff (n - k) := rfl

@[simp] theorem monomial_mul_monomial (m₁ m₂ : ℤ) (c₁ c₂ : K) :
    (monomial m₁ c₁ : AnnulusRing K r R) * monomial m₂ c₂ = monomial (m₁ + m₂) (c₁ * c₂) := by
  ext n
  rw [mul_coeff, monomial_coeff]
  simpa [monomial] using tsum_single_mul_single m₁ m₂ c₁ c₂ n

@[simp] theorem T_mul_TInv : (T : AnnulusRing K r R) * TInv = 1 := by ext n; simp [T, TInv]

@[simp] theorem TInv_mul_T : (TInv : AnnulusRing K r R) * T = 1 := by ext n; simp [T, TInv]

end Additive

section Ring

variable {K : Type*} [NormedField K] [CompleteSpace K] {r R : ℝ} [hAnn : Fact (max 0 r < R)]

/-- Commutative ring structure on `AnnulusRing K r R` for any nonempty open annulus
`max 0 r < R`. -/
noncomputable instance instCommRing : CommRing (AnnulusRing K r R) where
  mul_assoc f g h := by
    ext n; exact f.isOnAnnulus.mul_assoc g.isOnAnnulus h.isOnAnnulus hAnn.out n
  one_mul f := by ext n; simp
  mul_one f := by
    ext n; simpa [one_coeff, Pi.single_apply] using tsum_mul_sub_single f.coeff 0 (1 : K) n
  left_distrib f g h := by
    ext n; simp only [mul_coeff, add_coeff, mul_add]
    exact (f.isOnAnnulus.summable_mul_sub g.isOnAnnulus hAnn.out n).tsum_add
      (f.isOnAnnulus.summable_mul_sub h.isOnAnnulus hAnn.out n)
  right_distrib f g h := by
    ext n; simp only [mul_coeff, add_coeff, add_mul]
    exact (f.isOnAnnulus.summable_mul_sub h.isOnAnnulus hAnn.out n).tsum_add
      (g.isOnAnnulus.summable_mul_sub h.isOnAnnulus hAnn.out n)
  zero_mul _ := by ext n; simp
  mul_zero _ := by ext n; simp
  mul_comm f g := by ext n; exact tsum_mul_sub_comm f.coeff g.coeff n

/-- `K`-algebra structure on `AnnulusRing K r R`. -/
noncomputable instance instAlgebra : Algebra K (AnnulusRing K r R) :=
  Algebra.ofModule
    (fun c f g ↦ by ext n; simp only [smul_coeff, mul_coeff]; rw [← tsum_mul_left]
                    exact tsum_congr fun k ↦ by ring)
    (fun c f g ↦ by ext n; simp only [smul_coeff, mul_coeff]; rw [← tsum_mul_left]
                    exact tsum_congr fun k ↦ by ring)

@[simp] theorem algebraMap_coeff (c : K) (n : ℤ) :
    (algebraMap K (AnnulusRing K r R) c).coeff n = if n = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; by_cases h : n = 0 <;> simp [h]

@[simp] theorem monomial_zero_left (c : K) :
    (monomial 0 c : AnnulusRing K r R) = algebraMap K (AnnulusRing K r R) c := by ext n; simp

/-- The coordinate `T` is a unit in `AnnulusRing K r R`. -/
theorem isUnit_T : IsUnit (T : AnnulusRing K r R) := isUnit_iff_exists_inv.mpr ⟨TInv, T_mul_TInv⟩

/-- Restriction `K`-algebra homomorphism between nonempty open annuli. -/
noncomputable def restrict {r₁ R₁ r₂ R₂ : ℝ} [Fact (max 0 r₁ < R₁)] [Fact (max 0 r₂ < R₂)]
    (hr : r₁ ≤ r₂) (hR : R₂ ≤ R₁) : AnnulusRing K r₁ R₁ →ₐ[K] AnnulusRing K r₂ R₂ where
  toFun f := ⟨f.coeff, f.isOnAnnulus.mono hr hR⟩
  map_one' := by ext n; simp
  map_mul' _ _ := by ext n; simp
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp
  commutes' _ := by ext n; simp

@[simp] theorem restrict_coeff {r₁ R₁ r₂ R₂ : ℝ} [Fact (max 0 r₁ < R₁)] [Fact (max 0 r₂ < R₂)]
    (hr : r₁ ≤ r₂) (hR : R₂ ≤ R₁) (f : AnnulusRing K r₁ R₁) (n : ℤ) :
    (restrict hr hR f).coeff n = f.coeff n := rfl

/-- Restriction between nonempty open annuli is injective. -/
theorem restrict_injective {r₁ R₁ r₂ R₂ : ℝ} [Fact (max 0 r₁ < R₁)] [Fact (max 0 r₂ < R₂)]
    (hr : r₁ ≤ r₂) (hR : R₂ ≤ R₁) : Function.Injective (restrict (K := K) hr hR) := by
  intro f g h; ext n; exact congrArg (fun x ↦ x.coeff n) h

/-- Canonical `K`-algebra embedding of open-disc power series into `AnnulusRing K r R`. -/
noncomputable def ofOnOpenDisc : PowerSeries.OnOpenDisc.subring K R →ₐ[K] AnnulusRing K r R where
  toFun f := ⟨fun n ↦ if 0 ≤ n then PowerSeries.coeff n.toNat (f : PowerSeries K) else 0,
    isOnAnnulus_ofOnOpenDisc (PowerSeries.OnOpenDisc.mem_subring.mp f.2)⟩
  map_one' := by ext n; simpa [one_coeff] using ofOnOpenDisc_C_coeff (1 : K) n
  map_mul' f g := by ext n; exact (tsum_ofOnOpenDisc_mul (f : PowerSeries K) g.1 n).symm
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; by_cases h : 0 ≤ n <;> simp [h]
  commutes' c := by ext n; simpa [algebraMap_coeff] using ofOnOpenDisc_C_coeff c n

@[simp] theorem ofOnOpenDisc_coeff (f : PowerSeries.OnOpenDisc.subring K R) (n : ℤ) :
    (ofOnOpenDisc (r := r) f).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat (f : PowerSeries K) else 0 := rfl

theorem ofOnOpenDisc_coeff_natCast (f : PowerSeries.OnOpenDisc.subring K R) (n : ℕ) :
    (ofOnOpenDisc (r := r) f).coeff (n : ℤ) = PowerSeries.coeff n (f : PowerSeries K) := by simp

theorem ofOnOpenDisc_coeff_of_neg (f : PowerSeries.OnOpenDisc.subring K R) {n : ℤ} (hn : n < 0) :
    (ofOnOpenDisc (r := r) f).coeff n = 0 := by simp [not_le.mpr hn]

/-- The embedding `AnnulusRing.ofOnOpenDisc` is injective. -/
theorem ofOnOpenDisc_injective : Function.Injective (ofOnOpenDisc (K := K) (r := r) (R := R)) := by
  intro f g h; apply Subtype.ext; ext n; simpa using congrArg (fun x ↦ x.coeff (n : ℤ)) h

end Ring

end AnnulusRing

/-! ### The Robba ring `RobbaRing K` -/

/-- A two-sided sequence `a : ℤ → K` lies in the Robba ring when it is analytic on some open
annulus `r < |T| < 1` with `0 ≤ r < 1`. -/
def IsRobba (K : Type*) [NormedField K] (a : ℤ → K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ IsOnAnnulus K r 1 a

section RobbaPredicate

variable {K : Type*} [NormedField K] {a b : ℤ → K}

/-- Characterization of `IsRobba`. -/
theorem isRobba_iff : IsRobba K a ↔ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ IsOnAnnulus K r 1 a := Iff.rfl

private lemma IsRobba.common_radius (ha : IsRobba K a) (hb : IsRobba K b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ IsOnAnnulus K r 1 a ∧ IsOnAnnulus K r 1 b := by
  obtain ⟨r₁, hr₁₀, hr₁₁, ha₁⟩ := ha; obtain ⟨r₂, _, hr₂₁, hb₂⟩ := hb
  exact ⟨max r₁ r₂, le_max_of_le_left hr₁₀, max_lt hr₁₁ hr₂₁,
    ha₁.mono (le_max_left _ _) le_rfl, hb₂.mono (le_max_right _ _) le_rfl⟩

@[simp] theorem isRobba_zero : IsRobba K (0 : ℤ → K) := ⟨0, le_rfl, zero_lt_one, isOnAnnulus_zero⟩

@[simp] theorem isRobba_single (m : ℤ) (c : K) : IsRobba K (Pi.single m c) :=
  ⟨0, le_rfl, zero_lt_one, isOnAnnulus_single m c⟩

theorem IsRobba.add (ha : IsRobba K a) (hb : IsRobba K b) : IsRobba K (a + b) := by
  obtain ⟨r, hr₀, hr₁, ha', hb'⟩ := ha.common_radius hb; exact ⟨r, hr₀, hr₁, ha'.add hb'⟩

theorem IsRobba.neg (ha : IsRobba K a) : IsRobba K (-a) := by
  obtain ⟨r, hr₀, hr₁, ha'⟩ := ha; exact ⟨r, hr₀, hr₁, ha'.neg⟩

theorem IsRobba.sub (ha : IsRobba K a) (hb : IsRobba K b) : IsRobba K (a - b) := by
  obtain ⟨r, hr₀, hr₁, ha', hb'⟩ := ha.common_radius hb; exact ⟨r, hr₀, hr₁, ha'.sub hb'⟩

theorem IsRobba.smul (c : K) (ha : IsRobba K a) : IsRobba K (c • a) := by
  obtain ⟨r, hr₀, hr₁, ha'⟩ := ha; exact ⟨r, hr₀, hr₁, ha'.smul c⟩

theorem IsRobba.summable_norm_mul_sub (ha : IsRobba K a) (hb : IsRobba K b) (n : ℤ) :
    Summable (fun k : ℤ ↦ ‖a k * b (n - k)‖) := by
  obtain ⟨r, hr₀, hr₁, ha', hb'⟩ := ha.common_radius hb
  exact ha'.summable_norm_mul_sub hb' (by rwa [max_eq_right hr₀]) n

theorem IsRobba.summable_mul_sub [CompleteSpace K] (ha : IsRobba K a) (hb : IsRobba K b) (n : ℤ) :
    Summable (fun k : ℤ ↦ a k * b (n - k)) := (ha.summable_norm_mul_sub hb n).of_norm

theorem IsRobba.mul (ha : IsRobba K a) (hb : IsRobba K b) :
    IsRobba K (fun n : ℤ ↦ ∑' k : ℤ, a k * b (n - k)) := by
  obtain ⟨r, hr₀, hr₁, ha', hb'⟩ := ha.common_radius hb; exact ⟨r, hr₀, hr₁, ha'.mul hb'⟩

end RobbaPredicate

/-- The Robba ring `⋃_{0 ≤ r < 1} O(A_{r, 1})` over `K`. -/
@[ext]
structure RobbaRing (K : Type*) [NormedField K] where
  /-- The two-sided sequence of Laurent coefficients. -/
  coeff : ℤ → K
  /-- Existence of an inner radius `0 ≤ r < 1` of analytic convergence. -/
  isRobba : IsRobba K coeff

namespace RobbaRing

section Additive

variable {K : Type*} [NormedField K]

/-- Zero element of `RobbaRing K`. -/
instance instZero : Zero (RobbaRing K) := ⟨⟨0, isRobba_zero⟩⟩

/-- Addition on `RobbaRing K`. -/
instance instAdd : Add (RobbaRing K) := ⟨fun f g ↦ ⟨f.coeff + g.coeff, f.isRobba.add g.isRobba⟩⟩

/-- Negation on `RobbaRing K`. -/
instance instNeg : Neg (RobbaRing K) := ⟨fun f ↦ ⟨-f.coeff, f.isRobba.neg⟩⟩

/-- Subtraction on `RobbaRing K`. -/
instance instSub : Sub (RobbaRing K) := ⟨fun f g ↦ ⟨f.coeff - g.coeff, f.isRobba.sub g.isRobba⟩⟩

/-- Scalar multiplication on `RobbaRing K`. -/
instance instSMul : SMul K (RobbaRing K) := ⟨fun c f ↦ ⟨c • f.coeff, f.isRobba.smul c⟩⟩

@[simp] theorem zero_coeff (n : ℤ) : (0 : RobbaRing K).coeff n = 0 := rfl

@[simp] theorem add_coeff (f g : RobbaRing K) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

@[simp] theorem neg_coeff (f : RobbaRing K) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl

@[simp] theorem sub_coeff (f g : RobbaRing K) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

@[simp] theorem smul_coeff (c : K) (f : RobbaRing K) (n : ℤ) :
    (c • f).coeff n = c * f.coeff n := rfl

/-- Additive abelian group structure on `RobbaRing K`. -/
instance instAddCommGroup : AddCommGroup (RobbaRing K) where
  add_assoc _ _ _ := by ext n; simp [add_assoc]
  zero_add _ := by ext n; simp
  add_zero _ := by ext n; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext n; simp
  add_comm _ _ := by ext n; simp [add_comm]
  sub_eq_add_neg _ _ := by ext n; simp [sub_eq_add_neg]

/-- `K`-vector space structure on `RobbaRing K`. -/
instance instModule : Module K (RobbaRing K) where
  one_smul _ := by ext n; simp
  mul_smul _ _ _ := by ext n; simp [mul_assoc]
  smul_zero _ := by ext n; simp
  smul_add _ _ _ := by ext n; simp [mul_add]
  add_smul _ _ _ := by ext n; simp [add_mul]
  zero_smul _ := by ext n; simp

/-- The monomial `c * T ^ m` in `RobbaRing K`. -/
def monomial (m : ℤ) (c : K) : RobbaRing K := ⟨Pi.single m c, isRobba_single m c⟩

@[simp] theorem monomial_coeff (m : ℤ) (c : K) (n : ℤ) :
    (monomial m c : RobbaRing K).coeff n = if n = m then c else 0 := by
  simp [monomial, Pi.single_apply]

@[simp] theorem monomial_zero_right (m : ℤ) : (monomial m (0 : K) : RobbaRing K) = 0 := by
  ext n; simp

/-- The coordinate variable `T`. -/
def T : RobbaRing K := monomial 1 1

/-- The inverse coordinate variable `T⁻¹`. -/
def TInv : RobbaRing K := monomial (-1) 1

@[simp] theorem T_coeff (n : ℤ) : (T : RobbaRing K).coeff n = if n = 1 then 1 else 0 :=
  monomial_coeff 1 1 n

@[simp] theorem TInv_coeff (n : ℤ) : (TInv : RobbaRing K).coeff n = if n = -1 then 1 else 0 :=
  monomial_coeff (-1) 1 n

/-- The multiplicative identity `1 = T ^ 0`. -/
instance instOne : One (RobbaRing K) := ⟨monomial 0 1⟩

/-- Cauchy convolution multiplication on `RobbaRing K`. -/
noncomputable instance instMul : Mul (RobbaRing K) :=
  ⟨fun f g ↦ ⟨fun n ↦ ∑' k : ℤ, f.coeff k * g.coeff (n - k), f.isRobba.mul g.isRobba⟩⟩

@[simp] theorem one_coeff (n : ℤ) : (1 : RobbaRing K).coeff n = if n = 0 then 1 else 0 :=
  monomial_coeff 0 1 n

@[simp] theorem mul_coeff (f g : RobbaRing K) (n : ℤ) :
    (f * g).coeff n = ∑' k : ℤ, f.coeff k * g.coeff (n - k) := rfl

@[simp] theorem monomial_mul_monomial (m₁ m₂ : ℤ) (c₁ c₂ : K) :
    (monomial m₁ c₁ : RobbaRing K) * monomial m₂ c₂ = monomial (m₁ + m₂) (c₁ * c₂) := by
  ext n
  rw [mul_coeff, monomial_coeff]
  simpa [monomial] using tsum_single_mul_single m₁ m₂ c₁ c₂ n

@[simp] theorem T_mul_TInv : (T : RobbaRing K) * TInv = 1 := by ext n; simp [T, TInv]

@[simp] theorem TInv_mul_T : (TInv : RobbaRing K) * T = 1 := by ext n; simp [T, TInv]

end Additive

/-- Submodule of strictly negative-degree Robba series (`aₙ = 0` for all `n ≥ 0`). -/
def negPartSubmodule (K : Type*) [NormedField K] : Submodule K (RobbaRing K) where
  carrier := {f | ∀ n : ℕ, f.coeff n = 0}
  add_mem' hf hg n := by change ∀ m : ℕ, _ = 0 at hf hg; simp [hf n, hg n]
  zero_mem' _ := rfl
  smul_mem' _ _ hf n := by change ∀ m : ℕ, _ = 0 at hf; simp [hf n]

/-- Submodule of Robba series with zero constant term (`a₀ = 0`). -/
def zeroConstSubmodule (K : Type*) [NormedField K] : Submodule K (RobbaRing K) where
  carrier := {f | f.coeff 0 = 0}
  add_mem' {a b} hf hg := by
    change a.coeff 0 = 0 at hf; change b.coeff 0 = 0 at hg
    change (a + b).coeff 0 = 0; simp [hf, hg]
  zero_mem' := rfl
  smul_mem' c {a} hf := by
    change a.coeff 0 = 0 at hf; change (c • a).coeff 0 = 0; simp [hf]

/-- Submodule of open-unit-disc power series with zero constant term. -/
def openDiscZeroConstSubmodule (K : Type*) [NormedField K] :
    Submodule K (PowerSeries.OnOpenDisc.subring K 1) where
  carrier := {g | PowerSeries.constantCoeff (g : PowerSeries K) = 0}
  add_mem' {a b} hf hg := by
    change PowerSeries.constantCoeff (a : PowerSeries K) = 0 at hf
    change PowerSeries.constantCoeff (b : PowerSeries K) = 0 at hg
    change PowerSeries.constantCoeff ((a : PowerSeries K) + (b : PowerSeries K)) = 0
    simp [hf, hg]
  zero_mem' := by change PowerSeries.constantCoeff (0 : PowerSeries K) = 0; simp
  smul_mem' c {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    simp [hg]

section AdditiveOps

variable {K : Type*} [NormedField K]

@[simp] theorem mem_negPartSubmodule {f : RobbaRing K} :
    f ∈ negPartSubmodule K ↔ ∀ n : ℕ, f.coeff n = 0 := Iff.rfl

@[simp] theorem mem_zeroConstSubmodule {f : RobbaRing K} :
    f ∈ zeroConstSubmodule K ↔ f.coeff 0 = 0 := Iff.rfl

@[simp] theorem mem_openDiscZeroConstSubmodule {g : PowerSeries.OnOpenDisc.subring K 1} :
    g ∈ openDiscZeroConstSubmodule K ↔ PowerSeries.constantCoeff (g : PowerSeries K) = 0 := Iff.rfl

/-- The nonnegative-degree open-disc part of a Robba series. -/
noncomputable def openDiscPart (f : RobbaRing K) : PowerSeries.OnOpenDisc.subring K 1 :=
  ⟨PowerSeries.mk fun n : ℕ ↦ f.coeff n, PowerSeries.OnOpenDisc.mem_subring.mpr <|
    PowerSeries.onOpenDisc_iff.mpr fun ρ hρ₀ hρ₁ ↦ by
      obtain ⟨r, hr₀, hr₁, hf⟩ := f.isRobba
      obtain ⟨s, hs₁, hs₂⟩ := exists_between (max_lt hr₁ hρ₁)
      have hs_gt : max 0 r < s := by rw [max_eq_right hr₀]; exact (le_max_left r ρ).trans_lt hs₁
      have hres_s : (PowerSeries.mk fun n : ℕ ↦ f.coeff n).IsRestricted s :=
        (PowerSeries.isRestricted_iff' s _).mpr <| by
          simpa [zpow_natCast] using (tendsto_cofinite_int_iff.mp (hf s hs_gt hs₂)).1
      exact TauCeti.PowerSeries.isRestricted_of_abs_le hres_s <| by
        rw [abs_of_pos hρ₀, abs_of_pos (hρ₀.trans ((le_max_right r ρ).trans_lt hs₁))]
        exact ((le_max_right r ρ).trans_lt hs₁).le⟩

@[simp] theorem coeff_openDiscPart (f : RobbaRing K) (n : ℕ) :
    PowerSeries.coeff n (openDiscPart f : PowerSeries K) = f.coeff n := by simp [openDiscPart]

/-- The strictly negative-degree part of a Robba series. -/
def negPart (f : RobbaRing K) : negPartSubmodule K :=
  ⟨⟨fun n : ℤ ↦ if n < 0 then f.coeff n else 0, by
    obtain ⟨r, hr₀, hr₁, hf⟩ := f.isRobba
    refine ⟨r, hr₀, hr₁, fun ρ hρ₁ hρ₂ ↦ ?_⟩
    have hρ_pos : 0 < ρ := (le_max_left 0 r).trans_lt hρ₁
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) (hf ρ hρ₁ hρ₂)
    by_cases hn : n < 0
    · simp only [hn, ↓reduceIte, le_refl]
    · simp only [hn, ↓reduceIte, norm_zero, zero_mul]; positivity⟩,
    fun n ↦ by simp⟩

@[simp] theorem negPart_coeff (f : RobbaRing K) (n : ℤ) :
    (negPart f : RobbaRing K).coeff n = if n < 0 then f.coeff n else 0 := rfl

end AdditiveOps

section Ring

variable {K : Type*} [NormedField K] [CompleteSpace K]

/-- Commutative ring structure on `RobbaRing K`. -/
noncomputable instance instCommRing : CommRing (RobbaRing K) where
  mul_assoc f g h := by
    ext n
    obtain ⟨r₁, hr₁₀, hr₁₁, hf', hg'⟩ := f.isRobba.common_radius g.isRobba
    obtain ⟨r₂, _, hr₂₁, hh'⟩ := h.isRobba
    exact (hf'.mono (le_max_left _ _) le_rfl).mul_assoc
      (hg'.mono (le_max_left _ _) le_rfl) (hh'.mono (le_max_right _ _) le_rfl)
      (by rw [max_eq_right (le_max_of_le_left hr₁₀)]; exact max_lt hr₁₁ hr₂₁) n
  one_mul f := by ext n; simp
  mul_one f := by
    ext n; simpa [one_coeff, Pi.single_apply] using tsum_mul_sub_single f.coeff 0 (1 : K) n
  left_distrib f g h := by
    ext n; simp only [mul_coeff, add_coeff, mul_add]
    exact (f.isRobba.summable_mul_sub g.isRobba n).tsum_add
      (f.isRobba.summable_mul_sub h.isRobba n)
  right_distrib f g h := by
    ext n; simp only [mul_coeff, add_coeff, add_mul]
    exact (f.isRobba.summable_mul_sub h.isRobba n).tsum_add
      (g.isRobba.summable_mul_sub h.isRobba n)
  zero_mul _ := by ext n; simp
  mul_zero _ := by ext n; simp
  mul_comm f g := by ext n; exact tsum_mul_sub_comm f.coeff g.coeff n

/-- `K`-algebra structure on `RobbaRing K`. -/
noncomputable instance instAlgebra : Algebra K (RobbaRing K) :=
  Algebra.ofModule
    (fun c f g ↦ by ext n; simp only [smul_coeff, mul_coeff]; rw [← tsum_mul_left]
                    exact tsum_congr fun k ↦ by ring)
    (fun c f g ↦ by ext n; simp only [smul_coeff, mul_coeff]; rw [← tsum_mul_left]
                    exact tsum_congr fun k ↦ by ring)

@[simp] theorem algebraMap_coeff (c : K) (n : ℤ) :
    (algebraMap K (RobbaRing K) c).coeff n = if n = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; by_cases h : n = 0 <;> simp [h]

@[simp] theorem monomial_zero_left (c : K) :
    (monomial 0 c : RobbaRing K) = algebraMap K (RobbaRing K) c := by ext n; simp

/-- The coordinate `T` is a unit in `RobbaRing K`. -/
theorem isUnit_T : IsUnit (T : RobbaRing K) := isUnit_iff_exists_inv.mpr ⟨TInv, T_mul_TInv⟩

/-- Canonical `K`-algebra embedding of `AnnulusRing K r 1` into `RobbaRing K`. -/
noncomputable def ofAnnulus (r : ℝ) [hr : Fact (max 0 r < 1)] :
    AnnulusRing K r 1 →ₐ[K] RobbaRing K where
  toFun f := ⟨f.coeff, ⟨max 0 r, le_max_left 0 r, hr.out,
    f.isOnAnnulus.mono (le_max_right 0 r) le_rfl⟩⟩
  map_one' := by ext n; simp
  map_mul' _ _ := by ext n; simp
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp
  commutes' _ := by ext n; simp

@[simp] theorem ofAnnulus_coeff (r : ℝ) [Fact (max 0 r < 1)] (f : AnnulusRing K r 1) (n : ℤ) :
    (ofAnnulus r f).coeff n = f.coeff n := rfl

/-- The inclusion `RobbaRing.ofAnnulus` is injective. -/
theorem ofAnnulus_injective (r : ℝ) [Fact (max 0 r < 1)] :
    Function.Injective (ofAnnulus (K := K) r) := by
  intro f g h; ext n; exact congrArg (fun x ↦ x.coeff n) h

/-- Canonical `K`-algebra embedding of open-unit-disc power series into `RobbaRing K`. -/
noncomputable def ofOnOpenDisc : PowerSeries.OnOpenDisc.subring K 1 →ₐ[K] RobbaRing K :=
  have : Fact (max 0 (0 : ℝ) < 1) := ⟨by norm_num⟩
  (ofAnnulus 0).comp (AnnulusRing.ofOnOpenDisc (r := 0) (R := 1))

@[simp] theorem ofOnOpenDisc_coeff (f : PowerSeries.OnOpenDisc.subring K 1) (n : ℤ) :
    (ofOnOpenDisc f).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat (f : PowerSeries K) else 0 := rfl

theorem ofOnOpenDisc_coeff_natCast (f : PowerSeries.OnOpenDisc.subring K 1) (n : ℕ) :
    (ofOnOpenDisc f).coeff (n : ℤ) = PowerSeries.coeff n (f : PowerSeries K) := by simp

theorem ofOnOpenDisc_coeff_of_neg (f : PowerSeries.OnOpenDisc.subring K 1) {n : ℤ} (hn : n < 0) :
    (ofOnOpenDisc f).coeff n = 0 := by simp [not_le.mpr hn]

/-- The embedding `RobbaRing.ofOnOpenDisc` is injective. -/
theorem ofOnOpenDisc_injective : Function.Injective (ofOnOpenDisc (K := K)) := by
  have : Fact (max 0 (0 : ℝ) < 1) := ⟨by norm_num⟩
  exact (ofAnnulus_injective (K := K) 0).comp
    (AnnulusRing.ofOnOpenDisc_injective (K := K) (r := 0) (R := 1))

/-- Canonical `K`-linear direct-sum splitting
`RobbaRing K ≃ₗ[K] PowerSeries.OnOpenDisc.subring K 1 × negPartSubmodule K`. -/
noncomputable def decompOpenDiscEquiv :
    RobbaRing K ≃ₗ[K] PowerSeries.OnOpenDisc.subring K 1 × negPartSubmodule K where
  toFun f := (openDiscPart f, negPart f)
  map_add' _ _ := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext n; simp
    · ext n; by_cases h : n < 0 <;> simp [h]
  map_smul' _ _ := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext n; simp
    · ext n; by_cases h : n < 0 <;> simp [h]
  invFun p := ofOnOpenDisc p.1 + p.2.1
  left_inv f := by
    ext n; by_cases h : 0 ≤ n
    · simp [h, not_lt.mpr h, Int.toNat_of_nonneg h]
    · simp [h, lt_of_not_ge h]
  right_inv p := by
    rcases p with ⟨p, q⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext n; simp [q.2 n]
    · ext n; by_cases h : n < 0
      · simp [h, not_le.mpr h]
      · have hq0 : q.1.coeff n = 0 := by
          have := q.2 n.toNat; rwa [Int.toNat_of_nonneg (not_lt.mp h)] at this
        simp [h, hq0]

@[simp] theorem decompOpenDiscEquiv_apply (f : RobbaRing K) :
    decompOpenDiscEquiv f = (openDiscPart f, negPart f) := rfl

@[simp] theorem decompOpenDiscEquiv_symm_apply
    (p : PowerSeries.OnOpenDisc.subring K 1 × negPartSubmodule K) :
    decompOpenDiscEquiv.symm p = ofOnOpenDisc p.1 + p.2.1 := rfl

/-- Canonical `K`-linear constant-term splitting
`RobbaRing K ≃ₗ[K] K × zeroConstSubmodule K`. -/
noncomputable def decompConstEquiv : RobbaRing K ≃ₗ[K] K × zeroConstSubmodule K where
  toFun f := (f.coeff 0, ⟨f - algebraMap K (RobbaRing K) (f.coeff 0), by simp⟩)
  map_add' _ _ := by refine Prod.ext rfl (Subtype.ext ?_); ext n; simp [map_add]; ring
  map_smul' _ _ := by
    refine Prod.ext rfl (Subtype.ext ?_); ext n; simp [Algebra.algebraMap_eq_smul_one, smul_sub]
  invFun p := algebraMap K (RobbaRing K) p.1 + p.2.1
  left_inv _ := by ext n; simp
  right_inv p := by
    rcases p with ⟨c, g⟩
    have hg0 : g.1.coeff 0 = 0 := mem_zeroConstSubmodule.mp g.2
    refine Prod.ext (by simp [hg0]) (Subtype.ext ?_); ext n; simp [hg0]

@[simp] theorem decompConstEquiv_apply_fst (f : RobbaRing K) :
    (decompConstEquiv f).1 = f.coeff 0 := rfl

@[simp] theorem decompConstEquiv_apply_snd (f : RobbaRing K) :
    ((decompConstEquiv f).2 : RobbaRing K) = f - algebraMap K (RobbaRing K) (f.coeff 0) := rfl

@[simp] theorem decompConstEquiv_symm_apply (p : K × zeroConstSubmodule K) :
    decompConstEquiv.symm p = algebraMap K (RobbaRing K) p.1 + p.2.1 := rfl

/-- Canonical `K`-linear direct-sum splitting of `zeroConstSubmodule K` into the zero-constant
open-unit-disc submodule and the strictly negative-degree submodule. -/
noncomputable def zeroConstDecompEquiv :
    zeroConstSubmodule K ≃ₗ[K] openDiscZeroConstSubmodule K × negPartSubmodule K where
  toFun f := (⟨openDiscPart f.1, by
      rw [mem_openDiscZeroConstSubmodule, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_openDiscPart]
      simpa using mem_zeroConstSubmodule.mp f.2⟩,
    negPart f.1)
  map_add' _ _ := by
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · ext n; simp
    · ext n; by_cases h : n < 0 <;> simp [h]
  map_smul' _ _ := by
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · ext n; simp
    · ext n; by_cases h : n < 0 <;> simp [h]
  invFun p := ⟨ofOnOpenDisc p.1.1 + p.2.1, by
    rw [mem_zeroConstSubmodule, add_coeff, ofOnOpenDisc_coeff]
    have h1 : PowerSeries.coeff 0 (p.1.1 : PowerSeries K) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact mem_openDiscZeroConstSubmodule.mp p.1.2
    have h2 : p.2.1.coeff 0 = 0 := by simpa using p.2.2 0
    simp [h1, h2]⟩
  left_inv f := by
    apply Subtype.ext; ext n; by_cases h : 0 ≤ n
    · simp [h, not_lt.mpr h, Int.toNat_of_nonneg h]
    · simp [h, lt_of_not_ge h]
  right_inv p := by
    rcases p with ⟨⟨p, hp⟩, q⟩
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · ext n; simp [q.2 n]
    · ext n; by_cases h : n < 0
      · simp [h, not_le.mpr h]
      · have hq0 : q.1.coeff n = 0 := by
          have := q.2 n.toNat; rwa [Int.toNat_of_nonneg (not_lt.mp h)] at this
        simp [h, hq0]

@[simp] theorem zeroConstDecompEquiv_apply_fst (f : zeroConstSubmodule K) :
    ((zeroConstDecompEquiv f).1 : PowerSeries.OnOpenDisc.subring K 1) = openDiscPart f.1 := rfl

@[simp] theorem zeroConstDecompEquiv_apply_snd (f : zeroConstSubmodule K) :
    (zeroConstDecompEquiv f).2 = negPart f.1 := rfl

@[simp] theorem zeroConstDecompEquiv_symm_apply
    (p : openDiscZeroConstSubmodule K × negPartSubmodule K) :
    (zeroConstDecompEquiv.symm p : RobbaRing K) = ofOnOpenDisc p.1.1 + p.2.1 := rfl

end Ring

end RobbaRing

end LaurentSeries
