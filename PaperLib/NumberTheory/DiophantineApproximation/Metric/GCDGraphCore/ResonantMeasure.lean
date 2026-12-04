module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Defs
public import PaperLib.NumberTheory.Sieve.BetaSieveLemma

import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.ModEq
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Level-`q` Measure, Mertens Sieve Dimension, and Multiplicative Bounds

This module develops the single-denominator measure theory, Mertens one-sided sieve dimension,
and elementary multiplicative bounds for coprime resonant sets `TauCeti.coprimeResonantSet ψ q`
on $[0, 1)$ under standard Lean axioms:

1. **Measurability and level-`q` Lebesgue measure**:
   `measurableSet_coprimeResonantSet`, `measurableSet_coprimeApproximableSet`,
   `volume_coprimeResonantSet_inter_Ico_le`, `volume_coprimeResonantSet_inter_Ico_eq`,
   and `ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one`.
2. **One-sided sieve dimension for `1 / d`**: `isOneSidedSieveDimension_one_div`, derived
   uniformly across all $P$ from Meissel–Mertens bounds, together with `sum_primes_lt_one_div_le`.
3. **Elementary multiplicative bounds**: `prod_one_add_one_div_sub_one_le_exp` and
   `sum_one_div_totient_div_le`.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with resonant-set measure and sieve-dimension bounds.

## Main results

- `GCDGraphCore.measurableSet_coprimeResonantSet`,
  `GCDGraphCore.measurableSet_coprimeApproximableSet`
- `GCDGraphCore.volume_coprimeResonantSet_inter_Ico_le`,
  `GCDGraphCore.volume_coprimeResonantSet_inter_Ico_eq`
- `GCDGraphCore.ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one`
- `GCDGraphCore.sum_primes_lt_one_div_le`
- `GCDGraphCore.isOneSidedSieveDimension_one_div`
- `GCDGraphCore.prod_one_add_one_div_sub_one_le_exp`,
  `GCDGraphCore.sum_one_div_totient_div_le`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
- A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), no. 2, 190–200, DOI: `10.1112/S0025579300013012`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-! ### Section 1: Measurability and Exact Level-`q` Measure -/

/-- Measurability of the level-`q` coprime resonant set `TauCeti.coprimeResonantSet ψ q`. -/
theorem measurableSet_coprimeResonantSet (ψ : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (TauCeti.coprimeResonantSet ψ q) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  · have h_eq : TauCeti.coprimeResonantSet ψ q =
        ⋃ (a : ℤ) (_ : IsCoprime a (q : ℤ)), {x : ℝ | |(q : ℝ) * x - a| ≤ ψ q} := by
      ext x
      simp [TauCeti.mem_coprimeResonantSet, hq]
    rw [h_eq]
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact (isClosed_le (((continuous_const.mul continuous_id).sub continuous_const).abs)
      continuous_const).measurableSet

/-- Measurability of the coprime approximable limsup set `TauCeti.coprimeApproximableSet ψ`. -/
theorem measurableSet_coprimeApproximableSet (ψ : ℕ → ℝ) :
    MeasurableSet (TauCeti.coprimeApproximableSet ψ) := by
  have h_eq : TauCeti.coprimeApproximableSet ψ =
      ⋂ N : ℕ, ⋃ q : ℕ, ⋃ (_ : N ≤ q), TauCeti.coprimeResonantSet ψ q := by
    ext x
    simp only [TauCeti.coprimeApproximableSet_def, mem_limsup_iff_frequently_mem,
      frequently_atTop, mem_iInter, mem_iUnion, exists_prop]
  rw [h_eq]
  exact MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_coprimeResonantSet ψ q

/-- Upper bound `2 * duffinWeight ψ q` on the Lebesgue measure of
`coprimeResonantSet ψ q ∩ [0, 1)`. -/
theorem volume_coprimeResonantSet_inter_Ico_le {ψ : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) :
    volume (TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1) ≤
      ENNReal.ofReal (2 * duffinWeight ψ q) := by
  classical
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  let R : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  have hR_card : R.card = Nat.totient q := by
    simp only [R, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hsub : TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1 ⊆
      ⋃ r ∈ R, ⋃ k : ℤ,
        (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩
            Set.Ico (-(k : ℝ)) (1 - (k : ℝ))) := by
    rintro x ⟨hx_res, hx_ico⟩
    obtain ⟨_, a, ha_cop, ha_le⟩ := TauCeti.mem_coprimeResonantSet.mp hx_res
    let k : ℤ := a / (q : ℤ)
    let rZ : ℤ := a % (q : ℤ)
    have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg a hqZ
    have hrZ_lt : rZ < q := Int.emod_lt_of_pos a (by exact_mod_cast hq)
    let r : ℕ := rZ.toNat
    have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
    have ha_eq : a = (q : ℤ) * k + (r : ℤ) := by
      rw [hr_cast]; exact (Int.mul_ediv_add_emod a q).symm
    have hr_cop : Nat.Coprime r q := by
      rw [← Nat.isCoprime_iff_coprime]
      have hcop' : IsCoprime ((r : ℤ) + (q : ℤ) * k) (q : ℤ) := by
        rw [add_comm, ← ha_eq]; exact ha_cop
      exact IsCoprime.add_mul_left_left_iff.mp hcop'
    refine mem_iUnion₂.mpr ⟨r,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_cop⟩,
      mem_iUnion.mpr ⟨k, ?_, by linarith [hx_ico.1], by linarith [hx_ico.2]⟩⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hdiff :
        (x - (k : ℝ)) - (r : ℝ) / (q : ℝ) = ((q : ℝ) * x - (a : ℝ)) / (q : ℝ) := by
      have haR : (a : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast ha_eq
      rw [haR]; field_simp [hqR.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hqR]
    exact div_le_div_of_nonneg_right ha_le hqR.le
  let I : ℤ → Set ℝ := fun k ↦ Set.Ico (-(k : ℝ)) (1 - (k : ℝ))
  have hpiece : ∀ r ∈ R, volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
      (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) ≤
      ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := fun r _ ↦ by
    let B := Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ))
    have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (B ∩ I k₁) (B ∩ I k₂)) := by
      intro k₁ k₂ hne; rw [Set.disjoint_iff]; rintro y ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
      rw [Set.mem_Ico] at hy1 hy2
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
        linarith [hy1.2, hy2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
        linarith [hy1.1, hy2.2]
    have hmeas : ∀ k : ℤ, MeasurableSet (B ∩ I k) := fun _ ↦
      measurableSet_closedBall.inter measurableSet_Ico
    calc volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B ∩ I k))
        ≤ ∑' k : ℤ, volume ((fun x : ℝ ↦ x - (k : ℝ)) ⁻¹' (B ∩ I k)) :=
          measure_iUnion_le _
      _ = ∑' k : ℤ, volume (B ∩ I k) := by
          congr 1; funext k
          simpa [sub_eq_add_neg] using measure_preimage_add_right volume (-(k : ℝ)) (B ∩ I k)
      _ = volume (⋃ k : ℤ, (B ∩ I k)) := (measure_iUnion hdisj hmeas).symm
      _ ≤ volume B := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
      _ = ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := by rw [Real.volume_closedBall]
  calc volume (TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1)
      ≤ volume (⋃ r ∈ R, ⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) :=
        measure_mono hsub
    _ ≤ ∑ r ∈ R, volume (⋃ k : ℤ, (fun x : ℝ ↦ x - (k : ℝ)) ⁻¹'
          (Metric.closedBall ((r : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) ∩ I k)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ R, ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := Finset.sum_le_sum hpiece
    _ = (Nat.totient q : ℝ≥0∞) * ENNReal.ofReal (2 * (ψ q / (q : ℝ))) := by
        rw [Finset.sum_const, hR_card, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * duffinWeight ψ q) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; rw [duffinWeight_eq]; ring

/-- Exact Lebesgue measure `2 * duffinWeight ψ q` of `coprimeResonantSet ψ q ∩ [0, 1)` when
`0 ≤ ψ q ≤ 1/2`. -/
theorem volume_coprimeResonantSet_inter_Ico_eq {ψ : ℕ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hψ0 : 0 ≤ ψ q) (hψ : ψ q ≤ 1 / 2) :
    volume (TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1) =
      ENNReal.ofReal (2 * duffinWeight ψ q) := by
  refine le_antisymm (volume_coprimeResonantSet_inter_Ico_le hq) ?_
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hsub : Set.Ioo 0 (ψ 1) ∪ Set.Ioo (1 - ψ 1) 1 ⊆
        TauCeti.coprimeResonantSet ψ 1 ∩ Set.Ico 0 1 := by
      rintro x (hx | hx)
      · refine ⟨⟨Nat.one_pos, 0, isCoprime_one_right, ?_⟩, hx.1.le, by linarith [hx.2]⟩
        simp only [Nat.cast_one, one_mul, Int.cast_zero, sub_zero, abs_of_pos hx.1]
        exact hx.2.le
      · refine ⟨⟨Nat.one_pos, 1, isCoprime_one_right, ?_⟩, by linarith [hx.1], hx.2⟩
        simp only [Nat.cast_one, one_mul, Int.cast_one]
        rw [abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdisj : Disjoint (Set.Ioo 0 (ψ 1)) (Set.Ioo (1 - ψ 1) 1) := by
      rw [Set.disjoint_iff]
      rintro x ⟨hx1, hx2⟩
      linarith [hx1.2, hx2.1]
    calc ENNReal.ofReal (2 * duffinWeight ψ 1)
        = ENNReal.ofReal (ψ 1) + ENNReal.ofReal (ψ 1) := by
          rw [duffinWeight_one, two_mul, ENNReal.ofReal_add hψ0 hψ0]
      _ = volume (Set.Ioo 0 (ψ 1) ∪ Set.Ioo (1 - ψ 1) 1) := by
          rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
            sub_zero, sub_sub_cancel]
      _ ≤ volume (TauCeti.coprimeResonantSet ψ 1 ∩ Set.Ico 0 1) := measure_mono hsub
  · classical
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let R : Finset ℕ := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
    have hR_card : R.card = Nat.totient q := by
      simp only [R, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    let J : ℕ → Set ℝ := fun r ↦
      Set.Ioo (((r : ℝ) - ψ q) / (q : ℝ)) (((r : ℝ) + ψ q) / (q : ℝ))
    have hr_bounds : ∀ {r : ℕ}, r ∈ R → 1 ≤ r ∧ r ≤ q - 1 := fun {r} hr ↦ by
      obtain ⟨hr_lt, hr_cop⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hr_lt
      have hr_ne : r ≠ 0 := by
        rintro rfl
        have h1 : q = 1 := Nat.coprime_zero_left q |>.mp hr_cop
        omega
      omega
    have hsub : (⋃ r ∈ R, J r) ⊆ TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1 := by
      intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx
      obtain ⟨hr1, hr_hi⟩ := hr_bounds hr
      have hr1R : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
      have hr_hiR : (r : ℝ) ≤ (q : ℝ) - 1 := by
        have : (r : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : r + 1 ≤ q)
        linarith
      have hlo : 0 < ((r : ℝ) - ψ q) / (q : ℝ) := div_pos (by linarith) hqR
      have hhi : ((r : ℝ) + ψ q) / (q : ℝ) < 1 := (div_lt_one hqR).mpr (by linarith)
      refine ⟨⟨hq, (r : ℤ), Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp hr).2, ?_⟩,
        (hlo.trans hxr.1).le, hxr.2.trans hhi⟩
      have hlt1 : (r : ℝ) - ψ q < (q : ℝ) * x := by
        have := (div_lt_iff₀ hqR).mp hxr.1
        linarith
      have hlt2 : (q : ℝ) * x < (r : ℝ) + ψ q := by
        have := (lt_div_iff₀ hqR).mp hxr.2
        linarith
      rw [Int.cast_natCast, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hdisj : (R : Set ℕ).PairwiseDisjoint J := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro x ⟨hx1, hx2⟩
      rcases lt_or_gt_of_ne hne with h | h
      · have hr12 : (r₁ : ℝ) + 1 ≤ r₂ := by exact_mod_cast h
        have hmid : ((r₁ : ℝ) + ψ q) / (q : ℝ) ≤ ((r₂ : ℝ) - ψ q) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hqR.le
        linarith [hx1.2, hx2.1]
      · have hr21 : (r₂ : ℝ) + 1 ≤ r₁ := by exact_mod_cast h
        have hmid : ((r₂ : ℝ) + ψ q) / (q : ℝ) ≤ ((r₁ : ℝ) - ψ q) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hqR.le
        linarith [hx2.2, hx1.1]
    calc ENNReal.ofReal (2 * duffinWeight ψ q)
        = (Nat.totient q : ℝ≥0∞) * ENNReal.ofReal (2 * ψ q / (q : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; rw [duffinWeight_eq]; ring
      _ = ∑ r ∈ R, volume (J r) := by
          have hvolJ : ∀ r : ℕ, volume (J r) = ENNReal.ofReal (2 * ψ q / (q : ℝ)) := fun r ↦ by
            rw [Real.volume_Ioo]
            congr 1; ring
          simp [hvolJ, Finset.sum_const, hR_card, nsmul_eq_mul]
      _ = volume (⋃ r ∈ R, J r) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo).symm
      _ ≤ volume (TauCeti.coprimeResonantSet ψ q ∩ Set.Ico 0 1) := measure_mono hsub

private lemma univ_eq_iUnion_Ico_translates :
    (Set.univ : Set ℝ) = ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' Set.Ico 0 1 := by
  ext x
  simp only [mem_univ, mem_iUnion, mem_preimage, mem_Ico, true_iff]
  refine ⟨-⌊x⌋, ?_, ?_⟩
  · simp only [Int.cast_neg]; linarith [Int.floor_le x]
  · simp only [Int.cast_neg]; linarith [Int.lt_floor_add_one x]

/-- Equivalence between full Lebesgue measure of `coprimeApproximableSet ψ` on `ℝ` and unit
measure on `[0, 1)`. -/
theorem ae_mem_coprimeApproximableSet_iff_volume_inter_Ico_eq_one {ψ : ℕ → ℝ} :
    (∀ᵐ x : ℝ ∂volume, x ∈ TauCeti.coprimeApproximableSet ψ) ↔
      volume (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) = 1 := by
  constructor
  · intro hae
    have hae_eq : (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1 : Set ℝ) =ᵐ[volume]
        Set.Ico 0 1 :=
      Filter.eventuallyEqSet_iff.mpr (hae.mono fun x hx ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩)
    rw [measure_congr hae_eq, Real.volume_Ico]
    norm_num
  · intro hvol
    rw [ae_iff]
    have hmeas : MeasurableSet (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) :=
      (measurableSet_coprimeApproximableSet ψ).inter measurableSet_Ico
    have hfin : volume (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) ≠ ⊤ := by
      rw [hvol]; exact ENNReal.one_ne_top
    have hnull_Ico : volume (Set.Ico (0 : ℝ) 1 \ TauCeti.coprimeApproximableSet ψ) = 0 := by
      rw [show Set.Ico (0 : ℝ) 1 \ TauCeti.coprimeApproximableSet ψ =
          Set.Ico (0 : ℝ) 1 \ (TauCeti.coprimeApproximableSet ψ ∩ Set.Ico 0 1) by ext x; simp,
        measure_sdiff inter_subset_right hmeas.nullMeasurableSet hfin,
        hvol, Real.volume_Ico]
      norm_num
    have hcov : (TauCeti.coprimeApproximableSet ψ)ᶜ ⊆
        ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹'
          (Set.Ico (0 : ℝ) 1 \ TauCeti.coprimeApproximableSet ψ) := by
      intro x hx
      obtain ⟨z, hz⟩ := mem_iUnion.mp (univ_eq_iUnion_Ico_translates ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨z, hz, fun hm ↦
        hx ((TauCeti.add_intCast_mem_coprimeApproximableSet_iff z).mp hm)⟩
    refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
    rwa [measure_preimage_add_right]

/-! ### Section 2: Mertens One-Sided Sieve Dimension for `1 / d` -/

private lemma sum_primes_Ico_one_div_le {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
      (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2 := by
  have hz2 : 2 ≤ z := hw.trans hwz
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le hlog2_pos (Real.log_le_log zero_lt_two hw)
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log (by linarith) hwz)
  have hz_err := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz2
  have hw_err := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hw
  have hz_le : EulerProduct.mertensSecondSum z ≤
      Real.log (Real.log z) + EulerProduct.meisselMertensConstant + 15 / Real.log 2 := by
    have h1 := (abs_le.mp hz_err).2
    have hdiv : 15 / Real.log z ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by positivity) hlog2_pos (Real.log_le_log zero_lt_two hz2)
    linarith
  have hw_ge : Real.log (Real.log w) + EulerProduct.meisselMertensConstant - 15 / Real.log 2 ≤
      EulerProduct.mertensSecondSum w := by
    have h1 := (abs_le.mp hw_err).1
    have hdiv : 15 / Real.log w ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by positivity) hlog2_pos (Real.log_le_log zero_lt_two hw)
    linarith
  have hdiff_sum :
      ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 : ℝ) / (p : ℝ) ≤
        EulerProduct.mertensSecondSum z - EulerProduct.mertensSecondSum w + 1 / 2 := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
    have hsub_union :
        (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) ⊆
          (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊) ∪
            (if ⌊w⌋₊ ∈ Nat.primesLE ⌊w⌋₊ then {⌊w⌋₊} else ∅) := by
      intro p hp
      obtain ⟨hpz, hwp, _⟩ := Finset.mem_filter.mp hp
      by_cases hpw : p ∈ Nat.primesLE ⌊w⌋₊
      · have hp_le_fw : p ≤ ⌊w⌋₊ := Nat.le_of_mem_primesLE hpw
        have hfw_le_p : ⌊w⌋₊ ≤ p := by
          have : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
          exact_mod_cast (this.trans hwp)
        have hpeq : p = ⌊w⌋₊ := le_antisymm hp_le_fw hfw_le_p
        subst hpeq
        simp [hpw]
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpz, hpw⟩)
    have hdisj_union :
        Disjoint (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊)
          (if ⌊w⌋₊ ∈ Nat.primesLE ⌊w⌋₊ then ({⌊w⌋₊} : Finset ℕ) else ∅) := by
      split_ifs with hm
      · rw [Finset.disjoint_singleton_right, Finset.mem_sdiff]
        exact fun h ↦ h.2 hm
      · exact Finset.disjoint_empty_right _
    have hsub_le : Nat.primesLE ⌊w⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.floor_mono hwz), hp.2⟩
    have hsum_sdiff :
        (∑ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊, (1 : ℝ) / (p : ℝ)) =
          (∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / (p : ℝ)) -
            (∑ p ∈ Nat.primesLE ⌊w⌋₊, (1 : ℝ) / (p : ℝ)) := by
      rw [Finset.sum_sdiff_eq_sub hsub_le]
    have hsum_if :
        (∑ p ∈ (if ⌊w⌋₊ ∈ Nat.primesLE ⌊w⌋₊ then ({⌊w⌋₊} : Finset ℕ) else ∅),
          (1 : ℝ) / (p : ℝ)) ≤ 1 / 2 := by
      split_ifs with hm
      · rw [Finset.sum_singleton]
        have h2 : (2 : ℝ) ≤ (⌊w⌋₊ : ℝ) := by
          exact_mod_cast Nat.two_le_of_mem_primesLE hm
        exact one_div_le_one_div_of_le (by positivity) h2
      · simp
    calc ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
            (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊) ∪
            (if ⌊w⌋₊ ∈ Nat.primesLE ⌊w⌋₊ then ({⌊w⌋₊} : Finset ℕ) else ∅),
              (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ ↦ by positivity)
      _ = (∑ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊, (1 : ℝ) / (p : ℝ)) +
            (∑ p ∈ (if ⌊w⌋₊ ∈ Nat.primesLE ⌊w⌋₊ then ({⌊w⌋₊} : Finset ℕ) else ∅),
              (1 : ℝ) / (p : ℝ)) := Finset.sum_union hdisj_union
      _ ≤ (∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / (p : ℝ)) -
            (∑ p ∈ Nat.primesLE ⌊w⌋₊, (1 : ℝ) / (p : ℝ)) + 1 / 2 := by linarith
  have hlog_div :
      Real.log (Real.log z / Real.log w) = Real.log (Real.log z) - Real.log (Real.log w) :=
    Real.log_div hlogz_pos.ne' hlogw_pos.ne'
  have h30 : 15 / Real.log 2 + 15 / Real.log 2 = 30 / Real.log 2 := by ring
  rw [hlog_div]
  linarith

/-- Mertens prime-reciprocal upper bound on any finite set of primes in `[w, z)` for
`2 ≤ w ≤ z`. -/
lemma sum_primes_lt_one_div_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z)
    (hSb : ∀ p ∈ S, w ≤ (p : ℝ) ∧ (p : ℝ) < z) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2 := by
  have hsub : S ⊆ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    intro p hp
    have hbounds := hSb p hp
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hbounds.2.le, hS p hp⟩, hbounds⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_primes_Ico_one_div_le hw hwz)

private lemma prod_primeFactors_one_sub_inv_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∏ p ∈ S.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
      Real.exp (30 / Real.log 2 + 1 / 2 + ∑' p : ℕ, EulerProduct.primeLogDefect p) *
        (Real.log z / Real.log w) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le hlog2_pos (Real.log_le_log zero_lt_two hw)
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log (by linarith) hwz)
  let F := S.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  have hF_sub : F ⊆ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    intro p hp
    obtain ⟨hpS, hwp, hpz⟩ := Finset.mem_filter.mp hp
    have hp_prime := hS p hpS
    have hp_le_z : p ≤ ⌊z⌋₊ := Nat.le_floor hpz.le
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_z, hp_prime⟩, hwp, hpz⟩
  have hprod_eq :
      (∏ p ∈ F, (1 - (1 : ℝ) / (p : ℝ))⁻¹) =
        Real.exp (∑ p ∈ F, -Real.log (1 - (1 : ℝ) / (p : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime := hS p (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
      linarith
    rw [Real.exp_neg, Real.exp_log hpos]
  have hsum_log :
      ∑ p ∈ F, -Real.log (1 - (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ F, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ F, EulerProduct.primeLogDefect p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime := hS p (Finset.mem_filter.mp hp).1
    rw [EulerProduct.primeLogDefect_apply_of_prime hp_prime]
    ring
  have hdef_le :
      ∑ p ∈ F, EulerProduct.primeLogDefect p ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
    EulerProduct.summable_primeLogDefect.sum_le_tsum F
      (fun p _ ↦ EulerProduct.primeLogDefect_nonneg p)
  have hrec_le :
      ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ ↦ by positivity)).trans
      (sum_primes_Ico_one_div_le hw hwz)
  rw [hprod_eq, hsum_log]
  calc Real.exp ((∑ p ∈ F, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ F, EulerProduct.primeLogDefect p)
      ≤ Real.exp (Real.log (Real.log z / Real.log w) +
          (30 / Real.log 2 + 1 / 2 + ∑' p : ℕ, EulerProduct.primeLogDefect p)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (30 / Real.log 2 + 1 / 2 + ∑' p : ℕ, EulerProduct.primeLogDefect p) *
          (Real.log z / Real.log w) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlogz_pos hlogw_pos), mul_comm]

/-- Uniform one-sided sieve dimension `κ = 1` for `d ↦ 1 / d` across all `P : ℕ`. -/
theorem isOneSidedSieveDimension_one_div :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ P : ℕ, Nat.IsOneSidedSieveDimension P (fun d ↦ (1 : ℝ) / (d : ℝ)) 1 K := by
  let K : ℝ := Real.exp (30 / Real.log 2 + 1 / 2 + ∑' p : ℕ, EulerProduct.primeLogDefect p)
  have hK1 : 1 ≤ K := by
    refine Real.one_le_exp ?_
    have htsum : 0 ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
      tsum_nonneg EulerProduct.primeLogDefect_nonneg
    positivity
  refine ⟨K, hK1, fun P ↦ ?_⟩
  rw [Nat.isOneSidedSieveDimension_iff]
  refine ⟨zero_lt_one, hK1, ?_, fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩
  · refine Nat.isMultiplicativeOnDivisors_iff.mpr ⟨by norm_num, fun a b _ _ _ ↦ ?_⟩
    push_cast
    ring
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    constructor
    · positivity
    · have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
      linarith
  · simpa only [Real.rpow_one] using
      prod_primeFactors_one_sub_inv_le (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hw hwz

/-! ### Section 3: CRT Counting and Elementary Multiplicative Bounds -/

/-- Euler-product upper bound `∏_{p ∈ S} (1 + 1 / (p * (p - 1))) ≤ exp 1` on any finite set of
primes `S`. -/
lemma prod_one_add_one_div_sub_one_le_exp {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ Real.exp 1 := by
  have hprod :
      (∏ p ∈ S, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) ≤
        Real.exp (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have hle_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        (∏ p ∈ T, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) ≤
          ∏ p ∈ T, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro T hT
      induction T using Finset.induction with
      | empty => simp
      | @insert p T hp ih =>
        have hT' : ∀ q ∈ T, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        exact mul_le_mul (by linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1)))])
          (ih hT') (Finset.prod_nonneg fun q hq ↦ by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hT' q hq).two_le
            have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            positivity) (by positivity)
    exact (hle_prod S hS).trans (Real.exp_sum _ _).symm.le
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  let N : ℕ := (S.sup id) + 2
  have hS_sub : S ⊆ Finset.Ico 2 N := fun p hp ↦ by
    have hp2 := (hS p hp).two_le
    have hple : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_Ico.mpr ⟨hp2, by omega⟩
  have hsum_Ico :
      ∑ p ∈ Finset.Ico 2 N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have htelescope : ∀ n ∈ Finset.Ico 2 N,
        (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := fun n hn ↦ by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      have hn0_ne : (n : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [Finset.sum_congr rfl htelescope]
    have hsum_range :
        ∑ n ∈ Finset.Ico 2 N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          ∑ k ∈ Finset.range (N - 2), (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
      rcases le_or_gt N 2 with hN | hN
      · rw [Finset.Ico_eq_empty (by omega), Nat.sub_eq_zero_of_le hN, Finset.range_zero,
          Finset.sum_empty, Finset.sum_empty]
      · refine Finset.sum_bij (fun n _ ↦ n - 2) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Ico] at hn
          exact Finset.mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ heq
          rw [Finset.mem_Ico] at hn₁ hn₂
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          rw [Finset.mem_Ico] at hn
          have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            rw [Nat.cast_sub hn.1]; norm_num
          push_cast
          rw [hcast]
          ring_nf
    rw [hsum_range, Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) (N - 2)]
    norm_num
    positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun n hn _ ↦ ?_).trans hsum_Ico
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  positivity

/-- Squarefree divisor sum bound `∑_{d ⊆ S} 1 / ((∏ d) * φ(∏ d)) ≤ exp 1` on any finite set of
primes `S`. -/
lemma sum_one_div_totient_div_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ d ∈ S.powerset, (1 : ℝ) / ((∏ p ∈ d, p : ℕ) * ((∏ p ∈ d, p : ℕ).totient : ℝ)) ≤
      Real.exp 1 := by
  have htot_prod : ∀ d : Finset ℕ, (∀ p ∈ d, p.Prime) →
      (∏ p ∈ d, p).totient = ∏ p ∈ d, (p - 1) := by
    intro d hd_pr
    induction d using Finset.induction with
    | empty => simp
    | @insert p d hp ih =>
      have hp_pr : p.Prime := hd_pr p (Finset.mem_insert_self p d)
      have hd_pr' : ∀ q ∈ d, q.Prime := fun q hq ↦ hd_pr q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ d, q) :=
        Nat.Coprime.prod_right fun q hq ↦
          (Nat.coprime_primes hp_pr (hd_pr' q hq)).mpr (fun h ↦ hp (h ▸ hq))
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop, ih hd_pr',
        Nat.totient_prime hp_pr]
  have hprod_eq :
      (∏ p ∈ S, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) =
        ∑ d ∈ S.powerset, (1 : ℝ) / ((∏ p ∈ d, p : ℕ) * ((∏ p ∈ d, p : ℕ).totient : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_sub : d ⊆ S := Finset.mem_powerset.mp hd
    have hd_primes : ∀ p ∈ d, p.Prime := fun p hp ↦ hS p (hd_sub hp)
    have hprod_p : (∏ p ∈ d, (p : ℝ)) = ((∏ p ∈ d, p : ℕ) : ℝ) := by push_cast; rfl
    have htot : ((∏ p ∈ d, p : ℕ).totient : ℝ) = ∏ p ∈ d, ((p : ℝ) - 1) := by
      rw [htot_prod d hd_primes]
      push_cast
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp1 : 1 ≤ p := (hd_primes p hp).one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [htot, ← hprod_p, ← Finset.prod_mul_distrib]
    simp only [one_div, Finset.prod_inv_distrib]
  rw [← hprod_eq]
  exact prod_one_add_one_div_sub_one_le_exp hS


end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
