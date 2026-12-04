module

public import PaperLib.Analysis.HarmonicAnalysis.RealIntervalSparse

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Group.Measure

/-!
# Bilinear Sparse Domination for the Uncentered Interval Maximal Operator on `ℝ`

This module proves bilinear sparse domination for the uncentered Hardy–Littlewood maximal operator
over bounded positive-measure intervals in `ℝ`:

`M_int u x = ⨆ (I : Set ℝ) (_ : IsInterval I) (_ : x ∈ I), ⨍⁻ y in I, u y ∂volume`.

Each interval average containing `x` is dominated by `6 * ∑ ω, M^ω (u ∘ coord1D) (coord1D.symm x)`
using the three-lattice shifted-dyadic covering lemma. On a sufficiently large cube `I₀` containing
the supports of `u` and `g`, each shifted-dyadic truncated maximal operator is bounded via an
explicit `1/2`-sparse Calderón–Zygmund stopping-cube tree (`exists_dyadic_maximalTrunc_sparse`),
and the `13` resulting interval families are merged into one sparse family via
`MeasureTheory.exists_sparse_iUnion_intervals`.

## Main declarations

* `MeasureTheory.exists_sparse_domination_maximalFunction_real`.

## References

* A. K. Lerner, *On pointwise estimates involving sparse operators*, New York J. Math. **22**
  (2016), 341–349.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section MaximalReal

private noncomputable def coord1D : (Fin 1 → ℝ) ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

private lemma measurePreserving_coord1D :
    MeasurePreserving coord1D (volume : Measure (Fin 1 → ℝ)) volume :=
  MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ

private noncomputable def dyadicMaxTrunc (ω : Fin 1 → Fin 3) (N : ℤ)
    (u : (Fin 1 → ℝ) → ℝ≥0∞) (x : Fin 1 → ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : k ≤ N), ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), u y ∂volume

private noncomputable def dyadicMax (ω : Fin 1 → Fin 3)
    (u : (Fin 1 → ℝ) → ℝ≥0∞) (x : Fin 1 → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), u y ∂volume

private lemma setLAverage_le_dyadicMax (ω : Fin 1 → Fin 3) (u : (Fin 1 → ℝ) → ℝ≥0∞)
    {k : ℤ} {m : Fin 1 → ℤ} {x : Fin 1 → ℝ} (hx : x ∈ shiftedDyadicCube ω k m) :
    ⨍⁻ y in shiftedDyadicCube ω k m, u y ∂volume ≤ dyadicMax ω u x := by
  rw [← mem_shiftedDyadicCube.1 hx]
  exact le_iSup (fun j : ℤ =>
    ⨍⁻ y in shiftedDyadicCube ω j (shiftedDyadicIndex ω j x), u y ∂volume) k

private lemma measurable_dyadicMaxTrunc (ω : Fin 1 → Fin 3) (N : ℤ)
    (u : (Fin 1 → ℝ) → ℝ≥0∞) : Measurable (dyadicMaxTrunc ω N u) := by
  refine Measurable.iSup fun k => Measurable.iSup fun _ => ?_
  have heq : (fun x => ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), u y ∂volume) =
      fun x => ⨆ s : Finset (Fin 1 → ℤ), ∑ m ∈ s,
        (shiftedDyadicCube ω k m).indicator
          (fun _ => ⨍⁻ y in shiftedDyadicCube ω k m, u y ∂volume) x := by
    ext x
    rw [← tsum_eq_iSup_sum]
    symm
    refine (tsum_eq_single (shiftedDyadicIndex ω k x) fun m hm =>
      indicator_of_notMem (fun hx => hm (mem_shiftedDyadicCube.1 hx).symm) _).trans ?_
    exact indicator_of_mem (mem_shiftedDyadicCube_index ω k x) _
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun m _ =>
    measurable_const.indicator (measurableSet_shiftedDyadicCube ω k m)

private lemma intervalAverage_le_shiftedDyadicMaximal
    {u : ℝ → ℝ≥0∞} {I : Set ℝ} {x : ℝ}
    (hI : I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞) (hxI : x ∈ I) :
    ⨍⁻ y in I, u y ∂volume ≤
      6 * ∑ ω : Fin 1 → Fin 3,
        dyadicMax ω (fun z => u (coord1D z)) (coord1D.symm x) := by
  obtain ⟨hI_sub, hlt, _, hvol_eq⟩ :=
    bounded_of_ordConnected_volume_lt_top hI.1 hI.2.2.1 hI.2.2.2
  have hlen : 0 < sSup I - sInf I := sub_pos.mpr hlt
  let k : ℤ := ⌊Real.logb 2 (3 * (sSup I - sInf I))⌋ + 1
  have hk_gt : Real.logb 2 (3 * (sSup I - sInf I)) < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Int.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ Real.logb 2 (3 * (sSup I - sInf I)) + 1 := by
    dsimp only [k]; push_cast; linarith [Int.floor_le (Real.logb 2 (3 * (sSup I - sInf I)))]
  have h2k_gt : 3 * (sSup I - sInf I) < (2 : ℝ) ^ k := by
    calc 3 * (sSup I - sInf I)
        = (2 : ℝ) ^ Real.logb 2 (3 * (sSup I - sInf I)) :=
          (Real.rpow_logb zero_lt_two one_lt_two.ne' (by positivity)).symm
      _ < (2 : ℝ) ^ (k : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hk_gt
      _ = (2 : ℝ) ^ k := Real.rpow_intCast 2 k
  have h2k_le : (2 : ℝ) ^ k ≤ 6 * (sSup I - sInf I) := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (3 * (sSup I - sInf I)) + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
      _ = (2 : ℝ) ^ Real.logb 2 (3 * (sSup I - sInf I)) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add two_pos _ _
      _ = 6 * (sSup I - sInf I) := by
          rw [Real.rpow_logb zero_lt_two one_lt_two.ne' (by positivity), Real.rpow_one]
          ring
  obtain ⟨ω, m, hcov⟩ := exists_shiftedDyadicCube_superset_pi_Icc (ι := Fin 1) (k := k)
    (a := fun _ => sInf I) (b := fun _ => sSup I)
    (fun _ => hlt.le) (fun _ => by linarith)
  have hsub_cube : I ⊆ shiftedDyadicCubeImage ω (k, m) := fun y hy => by
    rw [mem_shiftedDyadicCubeImage_iff]
    exact hcov fun _ _ => hI_sub hy
  have hx_cube : coord1D.symm x ∈ shiftedDyadicCube ω k m := hcov fun _ _ => hI_sub hxI
  have hvol_cube : volume (shiftedDyadicCubeImage ω (k, m)) ≤ 6 * volume I := by
    rw [volume_shiftedDyadicCubeImage, volume_shiftedDyadicCube, Fintype.card_fin, pow_one, hvol_eq,
      show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h2k_le
  have havg_le :
      ⨍⁻ y in I, u y ∂volume ≤ 6 * ⨍⁻ y in shiftedDyadicCubeImage ω (k, m), u y ∂volume := by
    rw [setLAverage_eq, setLAverage_eq]
    calc (∫⁻ y in I, u y) / volume I
        ≤ (∫⁻ y in shiftedDyadicCubeImage ω (k, m), u y) / volume I :=
          ENNReal.div_le_div_right (lintegral_mono_set hsub_cube) _
      _ ≤ (∫⁻ y in shiftedDyadicCubeImage ω (k, m), u y) /
            (6⁻¹ * volume (shiftedDyadicCubeImage ω (k, m))) := by
          refine ENNReal.div_le_div_left ?_ _
          calc (6 : ℝ≥0∞)⁻¹ * volume (shiftedDyadicCubeImage ω (k, m))
              ≤ (6 : ℝ≥0∞)⁻¹ * (6 * volume I) := mul_le_mul_right hvol_cube _
            _ = (6⁻¹ * 6 : ℝ≥0∞) * volume I := by ring
            _ = volume I := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = 6 * ((∫⁻ y in shiftedDyadicCubeImage ω (k, m), u y) /
            volume (shiftedDyadicCubeImage ω (k, m))) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr (by norm_num)))
              (Or.inl (ENNReal.inv_ne_top.mpr (by norm_num))),
            inv_inv]
          ring
  calc ⨍⁻ y in I, u y ∂volume
      ≤ 6 * ⨍⁻ y in shiftedDyadicCubeImage ω (k, m), u y ∂volume := havg_le
    _ = 6 * ⨍⁻ z in shiftedDyadicCube ω k m, u (coord1D z) ∂volume := by
        rw [setLAverage_shiftedDyadicCubeImage]; rfl
    _ ≤ 6 * dyadicMax ω (fun z => u (coord1D z)) (coord1D.symm x) :=
        mul_le_mul_right (setLAverage_le_dyadicMax ω _ hx_cube) 6
    _ ≤ 6 * ∑ ω' : Fin 1 → Fin 3,
          dyadicMax ω' (fun z => u (coord1D z)) (coord1D.symm x) :=
        mul_le_mul_right (Finset.single_le_sum (f := fun ω' =>
          dyadicMax ω' (fun z => u (coord1D z)) (coord1D.symm x))
          (fun _ _ => zero_le) (Finset.mem_univ ω)) 6

private lemma exists_dyadic_maximalTrunc_sparse
    (ω : Fin 1 → Fin 3) (k₀ : ℤ) (m₀ : Fin 1 → ℤ)
    {v : (Fin 1 → ℝ) → ℝ≥0∞} (hv_L1 : ∫⁻ z, v z ≠ ∞) :
    ∃ (ℱ : Set (ℤ × (Fin 1 → ℤ))) (E : ℤ × (Fin 1 → ℤ) → Set (Fin 1 → ℝ)),
      ℱ.Countable ∧
      (∀ q ∈ ℱ, MeasurableSet (E q) ∧ E q ⊆ shiftedDyadicCube ω q.1 q.2) ∧
      ℱ.PairwiseDisjoint E ∧
      (∀ q ∈ ℱ, volume (shiftedDyadicCube ω q.1 q.2) ≤ 2 * volume (E q)) ∧
      ∀ᵐ z ∂volume.restrict (shiftedDyadicCube ω k₀ m₀),
        dyadicMaxTrunc ω k₀ v z ≤ 2 * sparseOp ω ℱ v z := by
  classical
  let Q : ℤ × (Fin 1 → ℤ) → Set (Fin 1 → ℝ) := fun q => shiftedDyadicCube ω q.1 q.2
  let a : ℤ × (Fin 1 → ℤ) → ℝ≥0∞ := fun q => ⨍⁻ z in Q q, v z ∂volume
  let children : ℤ × (Fin 1 → ℤ) → Set (ℤ × (Fin 1 → ℤ)) :=
    fun q => shiftedCZCubes ω ((Q q).indicator v) (2 * a q)
  let E : ℤ × (Fin 1 → ℤ) → Set (Fin 1 → ℝ) := fun q => Q q \ ⋃ p ∈ children q, Q p
  have ha_fin : ∀ q, a q < ∞ := fun q => by
    dsimp only [a]
    rw [setLAverage_eq]
    exact ENNReal.div_lt_top (ne_top_of_le_ne_top hv_L1 (setLIntegral_le_lintegral _ _))
      (volume_shiftedDyadicCube_pos ω q.1 q.2).ne'
  have hchild_sub : ∀ q p, p ∈ children q → Q p ⊆ Q q := fun q p hp => by
    refine shiftedDyadicCube_subset_of_mem_shiftedCZCubes_indicator (q₀ := q) ?_ hp
    calc a q = 1 * a q := (one_mul _).symm
      _ ≤ 2 * a q := mul_le_mul_left (by norm_num) _
  have hchild_lt : ∀ q p, p ∈ children q → p.1 < q.1 := by
    intro q p hp
    have hsub := hchild_sub q p hp
    have hvol : volume (Q p) ≤ volume (Q q) := measure_mono hsub
    have hle : p.1 ≤ q.1 := by
      by_contra hgt
      push Not at hgt
      have hv_lt : volume (Q q) < volume (Q p) := by
        dsimp only [Q]
        rw [volume_shiftedDyadicCube, volume_shiftedDyadicCube, Fintype.card_fin, pow_one, pow_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (zpow_lt_zpow_right₀ one_lt_two hgt)
      exact not_lt_of_ge hvol hv_lt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨z, hz⟩ := shiftedDyadicCube_nonempty ω p.1 p.2
      have hzq : z ∈ Q q := hsub hz
      have hm : p.2 = q.2 := by
        have h1 := mem_shiftedDyadicCube.mp hz
        have h2 := mem_shiftedDyadicCube.mp hzq
        rw [heq] at h1
        exact h1.symm.trans h2
      have hpq : p = q := Prod.ext heq hm
      rw [hpq] at hp
      have hlt2 := (mem_shiftedCZCubes.mp hp).1
      have hind_eq : ⨍⁻ x in Q q, (Q q).indicator v x ∂volume = a q := by
        dsimp only [a]
        rw [setLAverage_eq, setLAverage_eq,
          lintegral_indicator (measurableSet_shiftedDyadicCube ω q.1 q.2) v,
          Measure.restrict_restrict (measurableSet_shiftedDyadicCube ω q.1 q.2), inter_self]
      rw [hind_eq] at hlt2
      exact not_lt_of_ge (calc a q = 1 * a q := (one_mul _).symm
        _ ≤ 2 * a q := mul_le_mul_left (by norm_num) _) hlt2
  have hchild_vol : ∀ q, volume (⋃ p ∈ children q, Q p) ≤ volume (Q q) / 2 := fun q => by
    rcases eq_or_ne (a q) 0 with ha0 | ha0
    · have hemp : children q = ∅ := by
        ext p
        simp only [mem_empty_iff_false, iff_false]
        intro hp
        have hsub := hchild_sub q p hp
        have hpos := (mem_shiftedCZCubes.mp hp).1
        rw [ha0, mul_zero] at hpos
        have hL0 : ∫⁻ z in Q q, v z = 0 := by
          rw [← measure_mul_setLAverage _ (volume_shiftedDyadicCube_ne_top ω q.1 q.2)]
          change volume (Q q) * a q = 0
          rw [ha0, mul_zero]
        have hp_le : ⨍⁻ z in Q p, (Q q).indicator v z ∂volume = 0 := by
          rw [setLAverage_eq, lintegral_indicator (measurableSet_shiftedDyadicCube ω q.1 q.2) v,
            Measure.restrict_restrict (measurableSet_shiftedDyadicCube ω q.1 q.2),
            inter_eq_self_of_subset_right hsub]
          have h0 : ∫⁻ z in Q p, v z = 0 :=
            le_antisymm ((lintegral_mono_set hsub).trans hL0.le) zero_le
          rw [h0, ENNReal.zero_div]
        rw [hp_le] at hpos
        exact not_lt_zero hpos
      rw [hemp]; simp
    · have hcz := mul_volume_biUnion_shiftedCZCubes_le (ω := ω)
        (g := (Q q).indicator v) (t := 2 * a q)
      have hle : (2 * a q) * volume (⋃ p ∈ children q, Q p) ≤ (2 * a q) * (volume (Q q) / 2) := by
        refine hcz.trans ?_
        calc ∫⁻ x in ⋃ p ∈ children q, Q p, (Q q).indicator v x
            ≤ ∫⁻ x, (Q q).indicator v x := setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in Q q, v x :=
              lintegral_indicator (measurableSet_shiftedDyadicCube ω q.1 q.2) v
          _ = volume (Q q) * a q :=
              (measure_mul_setLAverage _ (volume_shiftedDyadicCube_ne_top ω q.1 q.2)).symm
          _ = (2 * a q) * (volume (Q q) / 2) := by
              rw [ENNReal.div_eq_inv_mul,
                show (2 * a q) * ((2 : ℝ≥0∞)⁻¹ * volume (Q q)) =
                  (2 * (2 : ℝ≥0∞)⁻¹) * volume (Q q) * a q by ring,
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero (by norm_num) ha0)
        (ENNReal.mul_ne_top (by norm_num) (ha_fin q).ne)).mp hle
  have hE_meas : ∀ q, MeasurableSet (E q) := fun q =>
    (measurableSet_shiftedDyadicCube ω q.1 q.2).diff
      (MeasurableSet.biUnion (to_countable _) fun p _ => measurableSet_shiftedDyadicCube ω p.1 p.2)
  have hE_sparse : ∀ q, volume (Q q) ≤ 2 * volume (E q) := fun q => by
    have hU_sub : (⋃ p ∈ children q, Q p) ⊆ Q q := iUnion₂_subset (hchild_sub q)
    have hU_meas : MeasurableSet (⋃ p ∈ children q, Q p) :=
      MeasurableSet.biUnion (to_countable _) fun p _ => measurableSet_shiftedDyadicCube ω p.1 p.2
    have hadd : volume (Q q) = volume (E q) + volume (⋃ p ∈ children q, Q p) := by
      have hunion : Q q = E q ∪ (⋃ p ∈ children q, Q p) := (sdiff_union_of_subset hU_sub).symm
      rw [hunion, measure_union disjoint_sdiff_left hU_meas]
    have hle : volume (Q q) ≤ volume (E q) + volume (Q q) / 2 :=
      hadd.trans_le (add_le_add_right (hchild_vol q) _)
    have hhalf_fin : volume (Q q) / 2 ≠ ∞ :=
      ENNReal.div_ne_top (volume_shiftedDyadicCube_ne_top ω q.1 q.2) (by norm_num)
    have hhalf : volume (Q q) / 2 ≤ volume (E q) := by
      have h1 : volume (Q q) / 2 + volume (Q q) / 2 ≤ volume (E q) + volume (Q q) / 2 := by
        rwa [ENNReal.add_halves]
      exact (ENNReal.add_le_add_iff_right hhalf_fin).mp h1
    calc volume (Q q) = 2 * (volume (Q q) / 2) := by
          rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * volume (E q) := mul_le_mul_right hhalf 2
  let q₀ : ℤ × (Fin 1 → ℤ) := (k₀, m₀)
  let gen : ℕ → Set (ℤ × (Fin 1 → ℤ)) :=
    Nat.rec {q₀} (fun _ prev => ⋃ q ∈ prev, children q)
  have hgen0 : gen 0 = {q₀} := rfl
  have hgen_succ : ∀ n, gen (n + 1) = ⋃ q ∈ gen n, children q := fun _ => rfl
  have hgen_cnt : ∀ n : ℕ, (gen n).Countable := fun _ =>
    Set.countable_univ.mono (subset_univ _)
  have hgen_disj : ∀ n, (gen n).PairwiseDisjoint Q := by
    intro n
    induction n with
    | zero => rw [hgen0]; exact pairwiseDisjoint_singleton q₀ Q
    | succ n ih =>
      intro p₁ hp₁ p₂ hp₂ hne
      rw [hgen_succ, mem_iUnion₂] at hp₁ hp₂
      obtain ⟨q₁, hq₁, hp₁c⟩ := hp₁
      obtain ⟨q₂, hq₂, hp₂c⟩ := hp₂
      by_cases hqq : q₁ = q₂
      · subst hqq; exact pairwiseDisjoint_shiftedCZCubes hp₁c hp₂c hne
      · exact (ih hq₁ hq₂ hqq).mono (hchild_sub q₁ p₁ hp₁c) (hchild_sub q₂ p₂ hp₂c)
  have hdesc : ∀ {n m : ℕ}, n < m → ∀ q' ∈ gen m,
      ∃ q ∈ gen n, ∃ p ∈ children q, Q q' ⊆ Q p ∧ q'.1 ≤ p.1 := by
    intro n m hnm
    induction m with
    | zero => omega
    | succ m ih =>
      intro q' hq'
      rw [hgen_succ, mem_iUnion₂] at hq'
      obtain ⟨r, hr, hq'c⟩ := hq'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hnm) with hlt | heq
      · obtain ⟨q, hq, p, hp, hsub, hlev⟩ := ih hlt r hr
        exact ⟨q, hq, p, hp, (hchild_sub r q' hq'c).trans hsub, (hchild_lt r q' hq'c).le.trans hlev⟩
      · subst heq
        exact ⟨r, hr, q', hq'c, Subset.rfl, le_rfl⟩
  let ℱ : Set (ℤ × (Fin 1 → ℤ)) := ⋃ n : ℕ, gen n
  have hE_disj : ℱ.PairwiseDisjoint E := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [mem_iUnion] at hq₁ hq₂
    obtain ⟨n₁, hn₁⟩ := hq₁
    obtain ⟨n₂, hn₂⟩ := hq₂
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · obtain ⟨r, hr, p, hp, hsub, _⟩ := hdesc hlt q₂ hn₂
      by_cases hrq : r = q₁
      · subst hrq
        exact disjoint_sdiff_left.mono_right
          (sdiff_subset.trans (hsub.trans (subset_biUnion_of_mem hp)))
      · exact (hgen_disj n₁ hn₁ hr (Ne.symm hrq)).mono sdiff_subset
          (sdiff_subset.trans (hsub.trans (hchild_sub r p hp)))
    · exact (hgen_disj n₁ hn₁ hn₂ hne).mono sdiff_subset sdiff_subset
    · obtain ⟨r, hr, p, hp, hsub, _⟩ := hdesc hgt q₁ hn₁
      by_cases hrq : r = q₂
      · subst hrq
        exact disjoint_sdiff_right.mono_left
          (sdiff_subset.trans (hsub.trans (subset_biUnion_of_mem hp)))
      · exact (hgen_disj n₂ hr hn₂ hrq).mono
          (sdiff_subset.trans (hsub.trans (hchild_sub r p hp))) sdiff_subset
  let U : ℕ → Set (Fin 1 → ℝ) := fun n => ⋃ q ∈ gen n, Q q
  have hU_vol : ∀ n : ℕ, volume (U n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀) := by
    intro n
    induction n with
    | zero => simp [U, hgen0]
    | succ n ih =>
      have hU_succ : U (n + 1) = ⋃ q ∈ gen n, ⋃ p ∈ children q, Q p := by
        dsimp only [U]
        rw [hgen_succ]
        ext x
        simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨p, ⟨q, hq, hp⟩, hxp⟩ => ⟨q, hq, p, hp, hxp⟩,
          fun ⟨q, hq, p, hp, hxp⟩ => ⟨p, ⟨q, hq, hp⟩, hxp⟩⟩
      have hU_meas : volume (U n) = ∑' q : gen n, volume (Q q.1) := by
        dsimp only [U]
        exact measure_biUnion (hgen_cnt n) (hgen_disj n)
          (fun q _ => measurableSet_shiftedDyadicCube ω q.1 q.2)
      calc volume (U (n + 1))
          = volume (⋃ q ∈ gen n, ⋃ p ∈ children q, Q p) := by rw [hU_succ]
        _ ≤ ∑' q : gen n, volume (⋃ p ∈ children q.1, Q p) :=
            measure_biUnion_le volume (hgen_cnt n) _
        _ ≤ ∑' q : gen n, (2 : ℝ≥0∞)⁻¹ * volume (Q q.1) :=
            tsum_le_tsum fun q => by
              rw [← ENNReal.div_eq_inv_mul]; exact hchild_vol q.1
        _ = (2 : ℝ≥0∞)⁻¹ * ∑' q : gen n, volume (Q q.1) := ENNReal.tsum_mul_left
        _ = (2 : ℝ≥0∞)⁻¹ * volume (U n) := by rw [← hU_meas]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀)) := mul_le_mul_right ih _
        _ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * volume (Q q₀) := by rw [pow_succ']; ring
  have hInter_null : volume (⋂ n : ℕ, U n) = 0 := by
    refine le_antisymm ?_ zero_le
    have htend : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num)
      simpa using ENNReal.Tendsto.mul_const h0
        (Or.inr (volume_shiftedDyadicCube_ne_top ω q₀.1 q₀.2))
    exact ge_of_tendsto htend (.of_forall fun n =>
      (measure_mono (iInter_subset U n)).trans (hU_vol n))
  have hanc : ∀ (n : ℕ) (q : ℤ × (Fin 1 → ℤ)) (_hq : q ∈ gen n) (z : Fin 1 → ℝ),
      z ∈ Q q → ∀ k : ℤ, q.1 < k → k ≤ k₀ →
        ∃ r ∈ ℱ, z ∈ Q r ∧ ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k z), v y ∂volume ≤
          2 * a r := by
    intro n
    induction n with
    | zero =>
      intro q hq _ _ k hgt hk0
      rw [hgen0, mem_singleton_iff] at hq
      subst hq
      change k₀ < k at hgt
      omega
    | succ n ih =>
      intro q hq z hzQ k hqk hk0
      rw [hgen_succ, mem_iUnion₂] at hq
      obtain ⟨p, hp, hqc⟩ := hq
      have hzp : z ∈ Q p := hchild_sub p q hqc hzQ
      rcases lt_or_ge p.1 k with hpk | hkp
      · exact ih p hp z hzp k hpk hk0
      · refine ⟨p, mem_iUnion.mpr ⟨n, hp⟩, hzp, ?_⟩
        let Rk := shiftedDyadicCube ω k (shiftedDyadicIndex ω k z)
        have hzk : z ∈ Rk := mem_shiftedDyadicCube_index ω k z
        have hq_sub_Rk : Q q ⊆ Rk := by
          rw [show Rk = shiftedDyadicCube ω k (shiftedDyadicIndex ω k z) from rfl,
            ← mem_shiftedDyadicCube.mp hzk]
          exact shiftedDyadicCube_subset_shiftedDyadicCube hqk.le hzQ
        have hRk_sub_p : Rk ⊆ Q p := by
          have hz_eq : shiftedDyadicIndex ω p.1 z = p.2 := mem_shiftedDyadicCube.mp hzp
          change Rk ⊆ shiftedDyadicCube ω p.1 p.2
          rw [← hz_eq]
          exact shiftedDyadicCube_subset_shiftedDyadicCube hkp hzk
        have hcz := (mem_shiftedCZCubes.mp hqc).2 k (shiftedDyadicIndex ω k z) hqk hq_sub_Rk
        calc ⨍⁻ y in Rk, v y ∂volume
            = ⨍⁻ y in Rk, (Q p).indicator v y ∂volume := by
              rw [setLAverage_eq, setLAverage_eq,
                lintegral_indicator (measurableSet_shiftedDyadicCube ω p.1 p.2) v,
                Measure.restrict_restrict (measurableSet_shiftedDyadicCube ω p.1 p.2),
                inter_eq_self_of_subset_right hRk_sub_p]
          _ ≤ 2 * a p := hcz
  refine ⟨ℱ, E, countable_iUnion hgen_cnt,
    fun q _ => ⟨hE_meas q, sdiff_subset⟩, hE_disj, fun q _ => hE_sparse q, ?_⟩
  have hnot_inter : ∀ᵐ z, z ∉ ⋂ n : ℕ, U n := by
    rw [ae_iff]
    simpa only [Classical.not_not, ofPred_mem_eq] using hInter_null
  filter_upwards [ae_restrict_mem (measurableSet_shiftedDyadicCube ω k₀ m₀),
    ae_restrict_of_ae hnot_inter] with z hzQ₀ hz_out
  rw [mem_iInter, not_forall] at hz_out
  have hzU0 : z ∈ U 0 := mem_biUnion (by rw [hgen0]; exact mem_singleton q₀) hzQ₀
  let N := Nat.find hz_out
  have hN_not : z ∉ U N := Nat.find_spec hz_out
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 => hN_not (h0 ▸ hzU0)
  have hprev : z ∈ U (N - 1) := by
    by_contra hnot
    exact Nat.find_min hz_out (by omega : N - 1 < N) hnot
  rw [mem_iUnion₂] at hprev
  obtain ⟨q, hq_gen, hzq⟩ := hprev
  have hzq_E : z ∈ E q := by
    refine ⟨hzq, fun hzC => hN_not ?_⟩
    rw [mem_iUnion₂] at hzC
    obtain ⟨p, hp, hzp⟩ := hzC
    have hp_next : p ∈ gen N := by
      rw [show N = (N - 1) + 1 by omega, hgen_succ]
      exact mem_biUnion hq_gen hp
    exact mem_biUnion hp_next hzp
  refine iSup₂_le fun k hk0 => ?_
  let Rk := shiftedDyadicCube ω k (shiftedDyadicIndex ω k z)
  have hzk : z ∈ Rk := mem_shiftedDyadicCube_index ω k z
  have hr_bd : ∃ r ∈ ℱ, z ∈ Q r ∧ ⨍⁻ y in Rk, v y ∂volume ≤ 2 * a r := by
    rcases le_or_gt k q.1 with hkq | hqk
    · refine ⟨q, mem_iUnion.mpr ⟨N - 1, hq_gen⟩, hzq, ?_⟩
      have hRk_sub_q : Rk ⊆ Q q := by
        change Rk ⊆ shiftedDyadicCube ω q.1 q.2
        rw [← mem_shiftedDyadicCube.mp hzq]
        exact shiftedDyadicCube_subset_shiftedDyadicCube hkq hzk
      rcases eq_or_ne (a q) 0 with ha0 | ha0
      · have hL0 : ∫⁻ y in Q q, v y = 0 := by
          rw [← measure_mul_setLAverage _ (volume_shiftedDyadicCube_ne_top ω q.1 q.2)]
          change volume (Q q) * a q = 0
          rw [ha0, mul_zero]
        have hRk0 : ∫⁻ y in Rk, v y = 0 :=
          le_antisymm ((lintegral_mono_set hRk_sub_q).trans hL0.le) zero_le
        rw [setLAverage_eq, hRk0, ENNReal.zero_div]
        exact zero_le
      · by_contra hgt
        push Not at hgt
        have hlt_ind : 2 * a q < ⨍⁻ y in Rk, (Q q).indicator v y ∂volume := by
          rw [setLAverage_eq, lintegral_indicator (measurableSet_shiftedDyadicCube ω q.1 q.2) v,
            Measure.restrict_restrict (measurableSet_shiftedDyadicCube ω q.1 q.2),
            inter_eq_self_of_subset_right hRk_sub_q, ← setLAverage_eq]
          exact hgt
        have hint_fin : ∫⁻ y, (Q q).indicator v y ≠ ∞ := by
          rw [lintegral_indicator (measurableSet_shiftedDyadicCube ω q.1 q.2) v]
          exact ne_top_of_le_ne_top hv_L1 (setLIntegral_le_lintegral _ _)
        obtain ⟨p, hp, _, hp_sub⟩ := exists_mem_shiftedCZCubes_of_lt_setLAverage hint_fin
          (mul_ne_zero (by norm_num) ha0) hlt_ind
        exact hzq_E.2 (mem_biUnion hp (hp_sub hzk))
    · exact hanc (N - 1) q hq_gen z hzq k hqk hk0
  obtain ⟨r, hrℱ, hzr, hle_r⟩ := hr_bd
  refine hle_r.trans ?_
  rw [sparseOp_def]
  refine mul_le_mul_right ?_ 2
  have heq : a r = (⨍⁻ y in Q r, v y ∂volume) * (Q r).indicator 1 z := by
    rw [indicator_of_mem hzr, Pi.one_apply, mul_one]
  rw [heq]
  exact le_tsum (f := fun r' : ℱ => (⨍⁻ y in Q r'.1, v y ∂volume) * (Q r'.1).indicator 1 z)
    ⟨r, hrℱ⟩

private lemma lintegral_maximal_bound_step
    {I₀ : Set ℝ} (hI₀_meas : MeasurableSet I₀)
    {M_int u g : ℝ → ℝ≥0∞} (hg_meas : AEMeasurable g volume)
    (v : (Fin 1 → ℝ) → ℝ≥0∞) (k₀ : ℤ) (T_tot : ℝ≥0∞)
    (hLHS_I₀ : ∫⁻ x, M_int x * g x = ∫⁻ x in I₀, M_int x * g x)
    (hpt_I₀ : ∀ x ∈ I₀, M_int x ≤
      6 * (3 * ⨍⁻ y in I₀, u y ∂volume +
        ∑ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
          (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)).indicator
            (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x)))
    (hI₀_bd : (⨍⁻ y in I₀, u y ∂volume) * ∫⁻ x in I₀, g x ≤ T_tot)
    (hp_bd : ∀ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
      ∫⁻ x in I₀, (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)).indicator
        (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x) * g x ≤ 2 * T_tot) :
    ∫⁻ x, M_int x * g x ≤ ((162 : ℝ≥0) : ℝ≥0∞) * T_tot := by
  let f_p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1} → ℝ → ℝ≥0∞ :=
    fun p x => (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)).indicator
      (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x) * g x
  have hf_p_meas : ∀ p, AEMeasurable (f_p p) (volume.restrict I₀) := fun p =>
    (((measurable_dyadicMaxTrunc p.1 k₀ v).indicator
      (measurableSet_shiftedDyadicCube p.1 k₀ (fun _ => p.2.1))).comp
        coord1D.symm.measurable).aemeasurable.restrict.mul hg_meas.restrict
  have hmeas_sum : AEMeasurable (fun x => ∑ p, f_p p x) (volume.restrict I₀) :=
    Finset.aemeasurable_fun_sum Finset.univ fun p _ => hf_p_meas p
  have hcard_p : ((Finset.univ : Finset ((Fin 1 → Fin 3) ×
      {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1})).card : ℝ≥0∞) = 12 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Int.card_Icc]
    norm_num
  have hmono : ∫⁻ x in I₀, M_int x * g x ≤
      ∫⁻ x in I₀, 18 * ((⨍⁻ y in I₀, u y ∂volume) * g x) + 6 * ∑ p, f_p p x := by
    refine setLIntegral_mono_ae' hI₀_meas (.of_forall fun x hx => ?_)
    calc M_int x * g x
        ≤ 6 * (3 * ⨍⁻ y in I₀, u y ∂volume +
            ∑ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
              (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)).indicator
                (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x)) * g x :=
          mul_le_mul_left (hpt_I₀ x hx) _
      _ = 18 * ((⨍⁻ y in I₀, u y ∂volume) * g x) + 6 * ∑ p, f_p p x := by
          dsimp only [f_p]
          rw [mul_add, add_mul, mul_assoc (6 : ℝ≥0∞) (∑ _, _), Finset.sum_mul]
          ring
  have hsum_eq :
      ∫⁻ x in I₀, 18 * ((⨍⁻ y in I₀, u y ∂volume) * g x) + 6 * ∑ p, f_p p x =
        18 * ((⨍⁻ y in I₀, u y ∂volume) * ∫⁻ x in I₀, g x) +
          6 * ∑ p, ∫⁻ x in I₀, f_p p x := by
    rw [lintegral_add_left' ((hg_meas.restrict.const_mul _).const_mul 18),
      lintegral_const_mul'' 18 (hg_meas.restrict.const_mul _),
      lintegral_const_mul'' _ hg_meas.restrict,
      lintegral_const_mul'' 6 hmeas_sum,
      lintegral_finsetSum' Finset.univ fun p _ => hf_p_meas p]
  calc ∫⁻ x, M_int x * g x
      = ∫⁻ x in I₀, M_int x * g x := hLHS_I₀
    _ ≤ ∫⁻ x in I₀, 18 * ((⨍⁻ y in I₀, u y ∂volume) * g x) + 6 * ∑ p, f_p p x := hmono
    _ = 18 * ((⨍⁻ y in I₀, u y ∂volume) * ∫⁻ x in I₀, g x) +
          6 * ∑ p, ∫⁻ x in I₀, f_p p x := hsum_eq
    _ ≤ 18 * T_tot + 6 * ∑ _p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
          (2 * T_tot) :=
        add_le_add (mul_le_mul_right hI₀_bd 18)
          (mul_le_mul_right (Finset.sum_le_sum fun p _ => hp_bd p) 6)
    _ = ((162 : ℝ≥0) : ℝ≥0∞) * T_tot := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_p, show ((162 : ℝ≥0) : ℝ≥0∞) = 162 by norm_num]
        ring

/-- **Bilinear sparse domination for the uncentered Hardy–Littlewood maximal operator on `ℝ`**:
there exist universal constants `C : ℝ≥0` and `η ∈ (0, 1)` such that for any nonnegative
measurable compactly supported `u, g : ℝ → ℝ≥0∞` with `∫⁻ u < ∞`, there exists a countable
`η`-sparse family `𝒮` of bounded positive-measure intervals satisfying
`∫⁻ x, M_int u x * g x ≤ C * ∑' I : 𝒮, (⨍⁻ y in I, u y) * (⨍⁻ y in I, g y) * volume I`. -/
theorem exists_sparse_domination_maximalFunction_real :
    ∃ (C : ℝ≥0) (η : ℝ), 0 < η ∧ η < 1 ∧
      ∀ {u g : ℝ → ℝ≥0∞} {K_u K_g : Set ℝ},
        AEMeasurable u volume → AEMeasurable g volume →
        ∫⁻ x, u x ≠ ∞ →
        IsCompact K_u → (∀ᵐ x, x ∉ K_u → u x = 0) →
        IsCompact K_g → (∀ᵐ x, x ∉ K_g → g x = 0) →
        ∃ (𝒮 : Set (Set ℝ)) (E : Set ℝ → Set ℝ),
          𝒮.Countable ∧
          (∀ I ∈ 𝒮, I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞) ∧
          (∀ I ∈ 𝒮, MeasurableSet (E I) ∧ E I ⊆ I) ∧
          𝒮.PairwiseDisjoint E ∧
          (∀ I ∈ 𝒮, ENNReal.ofReal η * volume I ≤ volume (E I)) ∧
          ∫⁻ x, (⨆ (I : Set ℝ)
            (_ : I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞)
            (_ : x ∈ I), ⨍⁻ y in I, u y ∂volume) * g x ≤
            (C : ℝ≥0∞) * ∑' I : 𝒮,
              (⨍⁻ y in I.1, u y ∂volume) * (⨍⁻ y in I.1, g y ∂volume) * volume I.1 := by
  classical
  let Ind := Unit ⊕ ((Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1})
  obtain ⟨η, hη₀, hη₁, h_union⟩ :=
    exists_sparse_iUnion_intervals (ι := Ind) (η := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  refine ⟨162, η, hη₀, hη₁,
    fun {u g K_u K_g} _hu_meas hg_meas hu_L1 hKu hu_supp hKg hg_supp => ?_⟩
  obtain ⟨r₀, hr₀⟩ := (hKu.union hKg).isBounded.subset_closedBall 0
  set R : ℝ := max r₀ 0
  have hK_Icc : K_u ∪ K_g ⊆ Icc (-R) R := fun y hy => by
    have hmem := hr₀.trans (closedBall_subset_closedBall (le_max_left r₀ 0)) hy
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let k₀ : ℤ := (N : ℤ) + 1
  have h2k₀_half : R ≤ (2 : ℝ) ^ (k₀ - 1) := by
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    have heq : (2 : ℝ) ^ (k₀ - 1) = (2 : ℝ) ^ N := by
      dsimp only [k₀]
      rw [show ((N : ℤ) + 1) - 1 = (N : ℤ) by ring, zpow_natCast]
    rw [heq]; linarith
  let I₀ : Set ℝ := Icc (-(2 : ℝ) ^ (k₀ - 1)) ((2 : ℝ) ^ (k₀ - 1))
  have hKu_I₀ : K_u ⊆ I₀ := fun y hy =>
    ⟨by linarith [(hK_Icc (Or.inl hy)).1], by linarith [(hK_Icc (Or.inl hy)).2]⟩
  have hKg_I₀ : K_g ⊆ I₀ := fun y hy =>
    ⟨by linarith [(hK_Icc (Or.inr hy)).1], by linarith [(hK_Icc (Or.inr hy)).2]⟩
  have hI₀_vol : volume I₀ = ENNReal.ofReal ((2 : ℝ) ^ k₀) := by
    rw [Real.volume_Icc]
    congr 1
    have hpow : (2 : ℝ) ^ k₀ = 2 * (2 : ℝ) ^ (k₀ - 1) := by
      conv_lhs => rw [show k₀ = 1 + (k₀ - 1) by ring, zpow_add₀ two_ne_zero, zpow_one]
    linarith
  have hI₀_int : I₀.OrdConnected ∧ MeasurableSet I₀ ∧ 0 < volume I₀ ∧ volume I₀ < ∞ := by
    refine ⟨ordConnected_Icc, measurableSet_Icc, ?_, ?_⟩
    · rw [hI₀_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    · rw [hI₀_vol]; exact ENNReal.ofReal_lt_top
  let v : (Fin 1 → ℝ) → ℝ≥0∞ := fun z => u (coord1D z)
  have hv_L1 : ∫⁻ z, v z ≠ ∞ := by
    rw [measurePreserving_coord1D.lintegral_comp_emb coord1D.measurableEmbedding u]
    exact hu_L1
  have hdyadic : ∀ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
      ∃ (ℱ : Set (ℤ × (Fin 1 → ℤ))) (E : ℤ × (Fin 1 → ℤ) → Set (Fin 1 → ℝ)),
        ℱ.Countable ∧
        (∀ q ∈ ℱ, MeasurableSet (E q) ∧ E q ⊆ shiftedDyadicCube p.1 q.1 q.2) ∧
        ℱ.PairwiseDisjoint E ∧
        (∀ q ∈ ℱ, volume (shiftedDyadicCube p.1 q.1 q.2) ≤ 2 * volume (E q)) ∧
        ∀ᵐ z ∂volume.restrict (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)),
          dyadicMaxTrunc p.1 k₀ v z ≤ 2 * sparseOp p.1 ℱ v z :=
    fun p => exists_dyadic_maximalTrunc_sparse p.1 k₀ (fun _ => p.2.1) hv_L1
  choose ℱ_of E_pi hℱ_cnt hE_pi_sub hE_pi_disj hE_pi_vol hdom_pi using hdyadic
  have hpieces : ∀ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
      ∃ E_r : Set ℝ → Set ℝ,
        (∀ I ∈ shiftedDyadicCubeImage p.1 '' ℱ_of p, MeasurableSet (E_r I) ∧ E_r I ⊆ I) ∧
        (shiftedDyadicCubeImage p.1 '' ℱ_of p).PairwiseDisjoint E_r ∧
        (∀ I ∈ shiftedDyadicCubeImage p.1 '' ℱ_of p,
          ENNReal.ofReal ((1 : ℝ) / 2) * volume I ≤ volume (E_r I)) := fun p => by
    have hvol2 : ∀ r ∈ ℱ_of p,
        volume (shiftedDyadicCube p.1 r.1 r.2) ≤ ENNReal.ofReal 2 * volume (E_pi p r) :=
      fun r hr => by simpa [ENNReal.ofReal_ofNat] using hE_pi_vol p r hr
    simpa only [one_div] using exists_shiftedDyadicCubeImage_sparse_pieces p.1 (ℱ_of p)
      (M := 2) (by norm_num) (fun r hr => (hE_pi_sub p r hr).1)
      (fun r hr => (hE_pi_sub p r hr).2) (hE_pi_disj p) hvol2
  choose E_real hE_real_sub hE_real_disj hE_real_vol using hpieces
  let 𝒮_ind : Ind → Set (Set ℝ)
    | Sum.inl () => {I₀}
    | Sum.inr p => shiftedDyadicCubeImage p.1 '' ℱ_of p
  let E_ind : Ind → Set ℝ → Set ℝ
    | Sum.inl (), _ => I₀
    | Sum.inr p, I => E_real p I
  obtain ⟨E_tot, hE_tot_sub, hE_tot_disj, hE_tot_vol⟩ := h_union (𝒮 := 𝒮_ind) (E := E_ind)
    (fun i => by
      cases i with
      | inl u0 => exact countable_singleton I₀
      | inr p => exact (hℱ_cnt p).image _)
    (fun i => by
      cases i with
      | inl u0 => intro I hI; rw [mem_singleton_iff] at hI; exact hI ▸ hI₀_int
      | inr p => intro I ⟨r, _, hrI⟩; exact hrI ▸ isRealInterval_shiftedDyadicCubeImage p.1 r)
    (fun i => by
      cases i with
      | inl u0 =>
        intro I hI; rw [mem_singleton_iff] at hI; subst hI; exact ⟨measurableSet_Icc, Subset.rfl⟩
      | inr p => exact hE_real_sub p)
    (fun i => by
      cases i with
      | inl u0 => exact pairwiseDisjoint_singleton I₀ _
      | inr p => exact hE_real_disj p)
    (fun i => by
      cases i with
      | inl u0 =>
        intro I hI
        rw [mem_singleton_iff] at hI; subst hI
        calc ENNReal.ofReal ((1 : ℝ) / 2) * volume I₀
            ≤ 1 * volume I₀ :=
              mul_le_mul_left (ENNReal.ofReal_le_one.mpr (by norm_num)) _
          _ = volume I₀ := one_mul _
      | inr p => exact hE_real_vol p)
  let 𝒮_tot : Set (Set ℝ) := ⋃ i : Ind, 𝒮_ind i
  refine ⟨𝒮_tot, E_tot,
    countable_iUnion fun i => by
      cases i with
      | inl => exact countable_singleton I₀
      | inr p => exact (hℱ_cnt p).image _,
    fun I hI => by
      rw [mem_iUnion] at hI
      obtain ⟨i, hmem⟩ := hI
      cases i with
      | inl u0 => rw [mem_singleton_iff] at hmem; exact hmem ▸ hI₀_int
      | inr p => obtain ⟨r, _, rfl⟩ := hmem; exact isRealInterval_shiftedDyadicCubeImage p.1 r,
    hE_tot_sub, hE_tot_disj, hE_tot_vol, ?_⟩
  have hlarge : ∀ (ω : Fin 1 → Fin 3) (k : ℤ) (m : Fin 1 → ℤ), k₀ ≤ k →
      ⨍⁻ z in shiftedDyadicCube ω k m, v z ∂volume ≤ ⨍⁻ y in I₀, u y ∂volume := by
    intro ω k m hk
    have hvol_le : volume I₀ ≤ volume (shiftedDyadicCube ω k m) := by
      rw [hI₀_vol, volume_shiftedDyadicCube, Fintype.card_fin, pow_one]
      exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ one_le_two hk)
    have hL1_le : ∫⁻ z in shiftedDyadicCube ω k m, v z ≤ ∫⁻ y in I₀, u y := by
      calc ∫⁻ z in shiftedDyadicCube ω k m, v z
          ≤ ∫⁻ z, v z := setLIntegral_le_lintegral _ _
        _ = ∫⁻ y, u y := measurePreserving_coord1D.lintegral_comp_emb coord1D.measurableEmbedding u
        _ = ∫⁻ y in I₀, u y := by
            rw [← lintegral_indicator measurableSet_Icc]
            refine lintegral_congr_ae (hu_supp.mono fun y hy => ?_)
            by_cases hyI : y ∈ I₀
            · rw [indicator_of_mem hyI]
            · rw [indicator_of_notMem hyI, hy (fun hKu_mem => hyI (hKu_I₀ hKu_mem))]
    rw [setLAverage_eq, setLAverage_eq]
    exact ENNReal.div_le_div hL1_le hvol_le
  have hm₀_mem : ∀ (ω : Fin 1 → Fin 3) {x : ℝ}, x ∈ I₀ →
      shiftedDyadicIndex ω k₀ (coord1D.symm x) 0 ∈ Finset.Icc (-2 : ℤ) 1 := by
    intro ω x hx
    rw [shiftedDyadicIndex_apply]
    change ⌊x / 2 ^ k₀ - (shiftedSign k₀ : ℝ) * ((ω 0).val : ℝ) / 3⌋ ∈ Finset.Icc (-2 : ℤ) 1
    rw [Finset.mem_Icc]
    have hk_pos : (0 : ℝ) < 2 ^ k₀ := zpow_pos two_pos k₀
    have hpow : (2 : ℝ) ^ (k₀ - 1) = 2 ^ k₀ / 2 := by
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg_one]; ring
    have hx_bd : -(2 ^ k₀ / 2) ≤ x ∧ x ≤ 2 ^ k₀ / 2 := by rwa [← hpow]
    have hx_div : -1 / 2 ≤ x / 2 ^ k₀ ∧ x / 2 ^ k₀ ≤ 1 / 2 := by
      constructor
      · rw [le_div_iff₀ hk_pos]; linarith [hx_bd.1]
      · rw [div_le_iff₀ hk_pos]; linarith [hx_bd.2]
    have hs_bd : |(shiftedSign k₀ : ℝ) * ((ω 0).val : ℝ) / 3| ≤ 2 / 3 := by
      have hω0 : ((ω 0).val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp (ω 0).isLt
      have hω0_nn : (0 : ℝ) ≤ ((ω 0).val : ℝ) := Nat.cast_nonneg _
      have hs1 : |(shiftedSign k₀ : ℝ)| = 1 := by
        rcases shiftedSign_eq_one_or_neg_one k₀ with h | h <;> simp [h]
      rw [abs_div, abs_mul, hs1, one_mul, abs_of_nonneg hω0_nn, abs_of_nonneg (by norm_num)]
      linarith
    rw [abs_le] at hs_bd
    constructor
    · rw [Int.le_floor]; push_cast; linarith
    · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
  have hmax_split : ∀ (ω : Fin 1 → Fin 3) {x : ℝ}, x ∈ I₀ →
      dyadicMax ω v (coord1D.symm x) ≤
        ⨍⁻ y in I₀, u y ∂volume +
          ∑ m₀ : {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
            (shiftedDyadicCube ω k₀ (fun _ => m₀.1)).indicator
              (dyadicMaxTrunc ω k₀ v) (coord1D.symm x) := by
    intro ω x hx
    dsimp only [dyadicMax]
    refine iSup_le fun k => ?_
    rcases le_or_gt k₀ k with hk_ge | hk_lt
    · exact (hlarge ω k _ hk_ge).trans le_self_add
    · refine le_trans ?_ le_add_self
      let m₀ : ℤ := shiftedDyadicIndex ω k₀ (coord1D.symm x) 0
      have hm₀ : m₀ ∈ Finset.Icc (-2 : ℤ) 1 := hm₀_mem ω hx
      have hcube_eq : shiftedDyadicIndex ω k₀ (coord1D.symm x) = fun _ => m₀ := by
        ext i; rw [Fin.eq_zero i]
      have hmem_m₀ : coord1D.symm x ∈ shiftedDyadicCube ω k₀ (fun _ => m₀) := by
        rw [← hcube_eq]; exact mem_shiftedDyadicCube_index ω k₀ (coord1D.symm x)
      have htrunc : ⨍⁻ z in shiftedDyadicCube ω k (shiftedDyadicIndex ω k (coord1D.symm x)),
          v z ∂volume ≤ dyadicMaxTrunc ω k₀ v (coord1D.symm x) :=
        le_iSup₂_of_le k hk_lt.le le_rfl
      have hind_eq : dyadicMaxTrunc ω k₀ v (coord1D.symm x) =
          (shiftedDyadicCube ω k₀ (fun _ => m₀)).indicator
            (dyadicMaxTrunc ω k₀ v) (coord1D.symm x) :=
        (indicator_of_mem hmem_m₀ _).symm
      rw [hind_eq] at htrunc
      exact htrunc.trans (Finset.single_le_sum (f := fun r : {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1} =>
        (shiftedDyadicCube ω k₀ (fun _ => r.1)).indicator
          (dyadicMaxTrunc ω k₀ v) (coord1D.symm x))
        (fun _ _ => zero_le) (Finset.mem_univ ⟨m₀, hm₀⟩))
  let M_int : ℝ → ℝ≥0∞ := fun x =>
    ⨆ (I : Set ℝ) (_ : I.OrdConnected ∧ MeasurableSet I ∧ 0 < volume I ∧ volume I < ∞)
      (_ : x ∈ I), ⨍⁻ y in I, u y ∂volume
  have hg_pi_meas : AEMeasurable (fun z => g (coord1D z)) volume :=
    hg_meas.comp_quasiMeasurePreserving measurePreserving_coord1D.quasiMeasurePreserving
  have hI₀_term : (⨍⁻ y in I₀, u y ∂volume) * ∫⁻ x in I₀, g x =
      (⨍⁻ y in I₀, u y ∂volume) * (⨍⁻ y in I₀, g y ∂volume) * volume I₀ := by
    rw [← measure_mul_setLAverage _ hI₀_int.2.2.2.ne]; ring
  have hI₀_le_tot : (⨍⁻ y in I₀, u y ∂volume) * (⨍⁻ y in I₀, g y ∂volume) * volume I₀ ≤
      ∑' I : 𝒮_tot, (⨍⁻ y in I.1, u y ∂volume) * (⨍⁻ y in I.1, g y ∂volume) * volume I.1 := by
    have hmem : I₀ ∈ 𝒮_tot := mem_iUnion.mpr ⟨Sum.inl (), mem_singleton I₀⟩
    exact le_tsum (f := fun I : 𝒮_tot =>
      (⨍⁻ y in I.1, u y ∂volume) * (⨍⁻ y in I.1, g y ∂volume) * volume I.1) ⟨I₀, hmem⟩
  have hp_bd : ∀ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
      ∫⁻ x in I₀, (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)).indicator
        (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x) * g x ≤
      2 * ∑' I : 𝒮_tot, (⨍⁻ y in I.1, u y ∂volume) * (⨍⁻ y in I.1, g y ∂volume) * volume I.1 := by
    intro p
    let Qp := shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)
    have hQp_meas := measurableSet_shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)
    have hind_comp : ∀ z, (Qp.indicator (dyadicMaxTrunc p.1 k₀ v) z) *
        g (coord1D z) =
        Qp.indicator (fun w => dyadicMaxTrunc p.1 k₀ v w * g (coord1D w)) z :=
      fun z => by by_cases hz : z ∈ Qp <;> simp [hz]
    calc ∫⁻ x in I₀, (Qp.indicator (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x)) *
          g x
        ≤ ∫⁻ x, (Qp.indicator (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x)) * g x :=
          setLIntegral_le_lintegral I₀ _
      _ = ∫⁻ z, (Qp.indicator (dyadicMaxTrunc p.1 k₀ v) z) *
            g (coord1D z) := by
          rw [← measurePreserving_coord1D.lintegral_comp_emb coord1D.measurableEmbedding
            (fun x => Qp.indicator (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x) * g x)]
          simp only [coord1D.symm_apply_apply]
      _ = ∫⁻ z in Qp, dyadicMaxTrunc p.1 k₀ v z * g (coord1D z) := by
          simp_rw [hind_comp]; rw [lintegral_indicator hQp_meas]
      _ ≤ ∫⁻ z in Qp, (2 * sparseOp p.1 (ℱ_of p) v z) * g (coord1D z) :=
          lintegral_mono_ae ((hdom_pi p).mono fun z hz => mul_le_mul_left hz _)
      _ ≤ ∫⁻ z, (2 : ℝ≥0∞) * (sparseOp p.1 (ℱ_of p) v z * g (coord1D z)) := by
          refine (setLIntegral_le_lintegral Qp _).trans_eq ?_
          congr 1; ext z; ring
      _ = 2 * ∫⁻ z, sparseOp p.1 (ℱ_of p) v z * g (coord1D z) :=
          lintegral_const_mul'' 2 ((measurable_sparseOp p.1 (ℱ_of p) v).aemeasurable.mul hg_pi_meas)
      _ = 2 * ∑' I : ↥(shiftedDyadicCubeImage p.1 '' ℱ_of p),
            (⨍⁻ y in I.1, u y ∂volume) * (⨍⁻ y in I.1, g y ∂volume) * volume I.1 := by
          dsimp only [v, coord1D]
          rw [lintegral_sparseOp_mul_eq_tsum_shiftedDyadicCubeImage p.1 (ℱ_of p)
            (f_real := u) hg_meas]
      _ ≤ 2 * ∑' I : 𝒮_tot,
            (⨍⁻ y in I.1, u y ∂volume) * (⨍⁻ y in I.1, g y ∂volume) * volume I.1 := by
          refine mul_le_mul_right ?_ 2
          exact Summable.tsum_le_tsum_of_inj (Set.inclusion (subset_iUnion 𝒮_ind (Sum.inr p)))
            (Set.inclusion_injective (subset_iUnion 𝒮_ind (Sum.inr p)))
            (fun _ _ => zero_le) (fun _ => le_rfl)
            CompleteLattice.summable CompleteLattice.summable
  have hLHS_I₀ : ∫⁻ x, M_int x * g x = ∫⁻ x in I₀, M_int x * g x := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr_ae (hg_supp.mono fun x hx => ?_)
    by_cases hxI : x ∈ I₀
    · rw [indicator_of_mem hxI]
    · dsimp only
      rw [indicator_of_notMem hxI, hx (fun hKg_mem => hxI (hKg_I₀ hKg_mem)), mul_zero]
  have hpt_I₀ : ∀ x ∈ I₀, M_int x ≤
      6 * (3 * ⨍⁻ y in I₀, u y ∂volume +
        ∑ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
          (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)).indicator
            (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x)) := fun x hx => by
    have hM : M_int x ≤ 6 * ∑ ω : Fin 1 → Fin 3, dyadicMax ω v (coord1D.symm x) :=
      iSup₂_le fun I hI => iSup_le fun hxI => intervalAverage_le_shiftedDyadicMaximal hI hxI
    refine hM.trans (mul_le_mul_right ?_ 6)
    calc ∑ ω : Fin 1 → Fin 3, dyadicMax ω v (coord1D.symm x)
        ≤ ∑ ω : Fin 1 → Fin 3, (⨍⁻ y in I₀, u y ∂volume +
            ∑ m₀ : {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
              (shiftedDyadicCube ω k₀ (fun _ => m₀.1)).indicator
                (dyadicMaxTrunc ω k₀ v) (coord1D.symm x)) :=
          Finset.sum_le_sum fun ω _ => hmax_split ω hx
      _ = 3 * ⨍⁻ y in I₀, u y ∂volume +
            ∑ p : (Fin 1 → Fin 3) × {m : ℤ // m ∈ Finset.Icc (-2 : ℤ) 1},
              (shiftedDyadicCube p.1 k₀ (fun _ => p.2.1)).indicator
                (dyadicMaxTrunc p.1 k₀ v) (coord1D.symm x) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, pow_one,
            show (3 : ℕ) • ⨍⁻ y in I₀, u y ∂volume = 3 * ⨍⁻ y in I₀, u y ∂volume by
              simp [nsmul_eq_mul],
            Fintype.sum_prod_type]
  set T_tot : ℝ≥0∞ :=
    ∑' I : 𝒮_tot, (⨍⁻ y in I.1, u y ∂volume) * (⨍⁻ y in I.1, g y ∂volume) * volume I.1
  exact lintegral_maximal_bound_step measurableSet_Icc hg_meas v k₀ T_tot
    hLHS_I₀ hpt_I₀ (hI₀_term.trans_le hI₀_le_tot) hp_bd

end MaximalReal

end MeasureTheory
