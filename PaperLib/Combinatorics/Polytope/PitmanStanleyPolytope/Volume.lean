module

public import PaperLib.Combinatorics.Polytope.PitmanStanleyPolytope.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pitman–Stanley Volume Formula and Parking Function Identity

This module establishes the slice-integral recursion for Pitman–Stanley polytopes, the
Pitman–Stanley volume polynomial formula (in both factorial and multinomial forms), the polynomial
and evaluation identities relating `psParkingPoly` and `psVolumePoly`,
and explicit volume and normalized-volume witnesses in low dimensions.

## Main results

* `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_one`,
  `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_cons`:
  one-dimensional base measure and slice-integral recursion for `pitmanStanleyPolytope`.
* `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope`,
  `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_eq_aeval`,
  `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_multinomial`:
  Pitman–Stanley volume polynomial formula over `balancedSequences n`, via `psVolumePoly n` and
  multinomial coefficients.
* `PaperLib.PitmanStanleyPolytope.psParkingPoly_map_eq_factorial_smul_psVolumePoly`,
  `PaperLib.PitmanStanleyPolytope.sum_parkingFunctions_prod_eq_factorial_mul_volume`,
  `PaperLib.PitmanStanleyPolytope.sum_parkingFunctions_prod_nat_eq_factorial_mul_volume`:
  Pitman–Stanley parking function identity in `MvPolynomial (Fin n) ℚ` and its evaluations on
  nonnegative real and natural vectors.
* `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_fin1`,
  `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_fin2`,
  `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_fin3_explicit`,
  `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_ones_fin3`,
  `PaperLib.PitmanStanleyPolytope.finrank_direction_affineSpan_pitmanStanleyPolytope_ones_fin3`,
  `PaperLib.PitmanStanleyPolytope.normalizedVolume_pitmanStanleyPolytope_ones_fin3`:
  concrete volume polynomial formulas for `n = 1, 2, 3` and full-dimensional normalized volume
  witness for `![1, 1, 1]`.
## References

* J. Pitman and R. P. Stanley, *A polytope related to empirical distributions, plane trees,
  parking functions, and the associahedron*, Discrete Comput. Geom. 27 (2002), 603–640.
  DOI: 10.1007/s00454-002-2776-6.
* R. P. Stanley, *Parking functions and noncrossing partitions*, Electron. J. Combin. 4 (1997),
  no. 2, Research Paper 20. DOI: 10.37236/1335.
* A. Postnikov, *Permutohedra, associahedra, and beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106. DOI: 10.1093/imrn/rnn153.
* D. Foata and J. Riordan, *Mappings of acyclic and parking functions*, Aequationes Math. 10
  (1974), 10–22. DOI: 10.1007/bf01834776.
-/

public section

namespace PaperLib.PitmanStanleyPolytope

open Combinatorics

/-! ### Slice geometry and balanced-sequence recursion helpers -/

private lemma filter_le_zero {n : ℕ} :
    (Finset.univ.filter (· ≤ (0 : Fin (n + 1)))) = {0} := by
  ext i
  simp

private lemma pitmanStanleyPolytope_one_eq_preimage (x₀ : ℝ) :
    pitmanStanleyPolytope ![x₀] =
      MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Set.Icc (0 : ℝ) x₀ := by
  ext y
  rw [mem_pitmanStanleyPolytope, dominanceLe_iff]
  simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_Icc, Fin.forall_fin_one,
    filter_le_zero, Finset.sum_singleton, Matrix.cons_val_zero]
  rfl

private lemma volume_pitmanStanleyPolytope_one_ennreal (x₀ : ℝ) :
    MeasureTheory.volume (pitmanStanleyPolytope ![x₀]) = ENNReal.ofReal x₀ := by
  rw [pitmanStanleyPolytope_one_eq_preimage]
  have hmp : MeasureTheory.MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  exact (hmp.measure_preimage measurableSet_Icc.nullMeasurableSet).trans
    (by rw [Real.volume_Icc, sub_zero])

private lemma sum_filter_le_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → M)
    (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (· ≤ j.succ), f i =
      f 0 + ∑ i' ∈ Finset.univ.filter (· ≤ j), f i'.succ := by
  have hsplit : Finset.univ.filter (· ≤ j.succ) =
      insert 0 ((Finset.univ.filter (· ≤ j)).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext i
    refine Fin.cases ?_ ?_ i <;>
      simp [Fin.succ_le_succ_iff, Fin.succ_ne_zero]
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
  rfl

private lemma sum_filter_le_update_zero {M : Type*} [AddCommMonoid M] {n : ℕ}
    (x' : Fin (n + 1) → M) (a b : M) (h0 : x' 0 = b) (j : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.filter (· ≤ j), Function.update x' 0 (a + b) i =
      a + ∑ i ∈ Finset.univ.filter (· ≤ j), x' i := by
  have hmem : (0 : Fin (n + 1)) ∈ Finset.univ.filter (· ≤ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le j⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ x' hmem, Function.update_self, h0]
  have hrest :
      ∑ i ∈ (Finset.univ.filter (· ≤ j)).erase 0, Function.update x' 0 (a + b) i =
        ∑ i ∈ (Finset.univ.filter (· ≤ j)).erase 0, x' i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  rw [hrest, add_assoc]

private lemma pitmanStanleyPolytope_cons_eq_preimage {n : ℕ} (x₀ : ℝ) (x' : Fin (n + 1) → ℝ) :
    pitmanStanleyPolytope (Fin.cons x₀ x') =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0 ⁻¹'
        {p | p.1 ∈ Set.Icc (0 : ℝ) x₀ ∧
          p.2 ∈ pitmanStanleyPolytope (Function.update x' 0 (x₀ - p.1 + x' 0))} := by
  ext y
  have he1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0 y).1 = y 0 := rfl
  have he2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0 y).2 = Fin.tail y := by
    ext j
    change y (Fin.succAbove 0 j) = y j.succ
    rw [Fin.succAbove_zero]
  rw [mem_pitmanStanleyPolytope, dominanceLe_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    Set.mem_Icc, he1, he2, mem_pitmanStanleyPolytope, dominanceLe_iff]
  have hle0 : (Finset.univ.filter (· ≤ (0 : Fin (n + 2)))) = {0} := filter_le_zero
  constructor
  · rintro ⟨hy0, hdom⟩
    have hy0' := Fin.forall_fin_succ.mp hy0
    have hdom' := Fin.forall_fin_succ.mp hdom
    have hdom0 : y 0 ≤ x₀ := by
      have h0 := hdom'.1
      rwa [hle0, Finset.sum_singleton, Finset.sum_singleton, Fin.cons_zero] at h0
    refine ⟨⟨hy0'.1, hdom0⟩, hy0'.2, fun j ↦ ?_⟩
    have hj := hdom'.2 j
    rw [sum_filter_le_succ, sum_filter_le_succ, Fin.cons_zero] at hj
    simp only [Fin.cons_succ] at hj
    rw [sum_filter_le_update_zero x' (x₀ - y 0) (x' 0) rfl]
    change ∑ i' ∈ Finset.univ.filter (· ≤ j), y i'.succ ≤ _
    linarith
  · rintro ⟨⟨hy0, hdom0⟩, hytail, hdoms⟩
    refine ⟨Fin.forall_fin_succ.mpr ⟨hy0, hytail⟩, Fin.forall_fin_succ.mpr ⟨?_, fun j ↦ ?_⟩⟩
    · rwa [hle0, Finset.sum_singleton, Finset.sum_singleton, Fin.cons_zero]
    · have hj := hdoms j
      rw [sum_filter_le_update_zero x' (x₀ - y 0) (x' 0) rfl] at hj
      rw [sum_filter_le_succ, sum_filter_le_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      change ∑ i' ∈ Finset.univ.filter (· ≤ j), y i'.succ ≤ x₀ - y 0 + ∑ i with i ≤ j, x' i at hj
      change y 0 + ∑ i' ∈ Finset.univ.filter (· ≤ j), y i'.succ ≤ _
      linarith

private lemma volume_pitmanStanleyPolytope_cons_eq_lintegral {n : ℕ} (x₀ : ℝ)
    (x' : Fin (n + 1) → ℝ) :
    MeasureTheory.volume (pitmanStanleyPolytope (Fin.cons x₀ x')) =
      ∫⁻ t in Set.Icc (0 : ℝ) x₀,
        MeasureTheory.volume (pitmanStanleyPolytope (Function.update x' 0 (x₀ - t + x' 0))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0
  let A : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) x₀ ∧
      p.2 ∈ pitmanStanleyPolytope (Function.update x' 0 (x₀ - p.1 + x' 0))}
  have hpre : pitmanStanleyPolytope (Fin.cons x₀ x') = e ⁻¹' A :=
    pitmanStanleyPolytope_cons_eq_preimage x₀ x'
  have hAeq : A = e.symm ⁻¹' pitmanStanleyPolytope (Fin.cons x₀ x') := by
    ext p
    simp [hpre]
  have hmeas : MeasurableSet A := by
    rw [hAeq]
    exact (measurableSet_pitmanStanleyPolytope _).preimage e.symm.measurable
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, MeasureTheory.Measure.prod_apply hmeas]
  have hsec : ∀ t : ℝ, MeasureTheory.volume (Prod.mk t ⁻¹' A) =
      (Set.Icc (0 : ℝ) x₀).indicator
        (fun t ↦ MeasureTheory.volume
          (pitmanStanleyPolytope (Function.update x' 0 (x₀ - t + x' 0)))) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) x₀
    · rw [Set.indicator_of_mem ht]
      congr 1
      ext y
      change (t ∈ Set.Icc (0 : ℝ) x₀ ∧
        y ∈ pitmanStanleyPolytope (Function.update x' 0 (x₀ - t + x' 0))) ↔ _
      simp [ht]
    · rw [Set.indicator_of_notMem ht]
      have hmt : Prod.mk t ⁻¹' A = ∅ := by
        ext y
        change (t ∈ Set.Icc (0 : ℝ) x₀ ∧
          y ∈ pitmanStanleyPolytope (Function.update x' 0 (x₀ - t + x' 0))) ↔ False
        simp [ht]
      rw [hmt, MeasureTheory.measure_empty]
  simp_rw [hsec]
  exact MeasureTheory.lintegral_indicator measurableSet_Icc _

private noncomputable def psVolSum (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ k ∈ balancedSequences n, ∏ i : Fin n, x i ^ k i / ((k i).factorial : ℝ)

private lemma psVolSum_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ psVolSum n x :=
  Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun i _ ↦
    div_nonneg (pow_nonneg (hx i) (k i)) (Nat.cast_nonneg _)

private lemma psVolSum_update_zero {n : ℕ} (x' : Fin (n + 1) → ℝ) (s : ℝ) :
    psVolSum (n + 1) (Function.update x' 0 (s + x' 0)) =
      ∑ k' ∈ balancedSequences (n + 1),
        ((s + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
          ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ) := by
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Fin.prod_univ_succ, Function.update_self]
  congr 1

private lemma integral_add_pow_div_factorial (x₀ x₁ : ℝ) (m : ℕ) :
    (∫ s in (0 : ℝ)..x₀, (s + x₁) ^ m / (m.factorial : ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        (x₀ ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          (x₁ ^ (m - j) / ((m - j).factorial : ℝ)) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_add_right (fun u ↦ u ^ m) x₁,
    zero_add, _root_.integral_pow, div_div, ← Nat.cast_add_one, ← Nat.cast_mul,
    ← Nat.factorial_succ]
  rw [add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j < m + 1 := Finset.mem_range.mp hj
  have hsub : m + 1 - (j + 1) = m - j := by omega
  rw [hsub]
  have hfac : ((m + 1).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) * ((m - j).factorial : ℝ) =
      ((m + 1).factorial : ℝ) := by
    exact_mod_cast (by
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m + 1 by omega))
  have hne1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  linear_combination x₀ ^ (j + 1) * x₁ ^ (m - j) * hfac

private def balancedSeqJoin {n : ℕ} (k' : Fin (n + 1) → ℕ) (j : ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons (j + 1) (Function.update k' 0 (k' 0 - j))

private lemma balancedSeqJoin_mem {n : ℕ} {k' : Fin (n + 1) → ℕ}
    (hk' : k' ∈ balancedSequences (n + 1)) {j : ℕ} (hj : j ∈ Finset.range (k' 0 + 1)) :
    balancedSeqJoin k' j ∈ balancedSequences (n + 2) := by
  have hk'b := mem_balancedSequences.mp hk'
  have hjle : j ≤ k' 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mem_balancedSequences, isBalancedSeq_iff]
  constructor
  · intro r
    refine Fin.cases ?_ ?_ r
    · simp only [filter_le_zero, Finset.sum_singleton, balancedSeqJoin, Fin.cons_zero, Fin.val_zero,
        zero_add]
      omega
    · intro r'
      rw [sum_filter_le_succ, balancedSeqJoin, Fin.cons_zero]
      simp only [Fin.cons_succ]
      have hmem0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (· ≤ r') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le r'⟩
      rw [← Finset.add_sum_erase _ _ hmem0, Function.update_self]
      have herase :
          ∑ i' ∈ (Finset.univ.filter (· ≤ r')).erase 0, Function.update k' 0 (k' 0 - j) i' =
            ∑ i' ∈ (Finset.univ.filter (· ≤ r')).erase 0, k' i' :=
        Finset.sum_congr rfl fun i' hi' ↦ Function.update_of_ne (Finset.mem_erase.mp hi').1 _ _
      rw [herase]
      have hk'sum := hk'b.1 r'
      rw [← Finset.add_sum_erase _ k' hmem0] at hk'sum
      simp only [Fin.val_succ]
      omega
  · rw [Fin.sum_univ_succ, balancedSeqJoin, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [Fin.sum_univ_succ, Function.update_self]
    have htail2 : ∑ i : Fin n, Function.update k' 0 (k' 0 - j) i.succ = ∑ i : Fin n, k' i.succ :=
      Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
    rw [htail2]
    have hsum := hk'b.2
    rw [Fin.sum_univ_succ] at hsum
    omega

private lemma balancedSeqSplit_mem {n : ℕ} {k : Fin (n + 2) → ℕ}
    (hk : k ∈ balancedSequences (n + 2)) :
    Function.update (Fin.tail k) 0 (k 0 + k 1 - 1) ∈ balancedSequences (n + 1) ∧
      k 0 - 1 ∈ Finset.range (Function.update (Fin.tail k) 0 (k 0 + k 1 - 1) 0 + 1) := by
  have hkb := mem_balancedSequences.mp hk
  have hk0 : 1 ≤ k 0 := by
    have h0 := hkb.1 0
    have hle0 : (Finset.univ.filter (· ≤ (0 : Fin (n + 2)))) = {0} := filter_le_zero
    rwa [hle0, Finset.sum_singleton, Fin.val_zero, zero_add] at h0
  let k' : Fin (n + 1) → ℕ := Function.update (Fin.tail k) 0 (k 0 + k 1 - 1)
  have hk'mem : k' ∈ balancedSequences (n + 1) := by
    rw [mem_balancedSequences, isBalancedSeq_iff]
    constructor
    · intro r'
      have hr : r'.succ.1 + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ r'.succ), k i := hkb.1 r'.succ
      rw [sum_filter_le_succ] at hr
      have hmem0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (· ≤ r') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le r'⟩
      rw [← Finset.add_sum_erase _ _ hmem0] at hr
      rw [← Finset.add_sum_erase _ k' hmem0]
      have h0eq : k' 0 = k 0 + k 1 - 1 := Function.update_self _ _ _
      have herase :
          ∑ i' ∈ (Finset.univ.filter (· ≤ r')).erase 0, k' i' =
            ∑ i' ∈ (Finset.univ.filter (· ≤ r')).erase 0, k i'.succ :=
        Finset.sum_congr rfl fun i' hi' ↦
          Function.update_of_ne (Finset.mem_erase.mp hi').1 _ (Fin.tail k)
      change k' 0 + ∑ i' ∈ (Finset.univ.filter (· ≤ r')).erase 0, k' i' ≥ r'.1 + 1
      rw [h0eq, herase]
      change k 0 + (k (0 : Fin (n + 1)).succ +
          ∑ i' ∈ (Finset.univ.filter (· ≤ r')).erase 0, k i'.succ) ≥ r'.succ.1 + 1 at hr
      change k 0 + k 1 - 1 + ∑ i' ∈ (Finset.univ.filter (· ≤ r')).erase 0, k i'.succ ≥ r'.1 + 1
      have h1 : k (0 : Fin (n + 1)).succ = k 1 := rfl
      rw [h1] at hr
      simp only [Fin.val_succ] at hr
      omega
    · rw [Fin.sum_univ_succ]
      dsimp only [k']
      rw [Function.update_self]
      have htail :
          ∑ i : Fin n, Function.update (Fin.tail k) 0 (k 0 + k 1 - 1) i.succ =
            ∑ i : Fin n, k i.succ.succ :=
        Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ (Fin.tail k)
      rw [htail]
      have hsum := hkb.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      have h1 : k (0 : Fin (n + 1)).succ = k 1 := rfl
      rw [h1] at hsum
      omega
  refine ⟨hk'mem, Finset.mem_range.mpr ?_⟩
  rw [Function.update_self]
  omega

private lemma update_zero_nonneg {n : ℕ} {x' : Fin (n + 1) → ℝ} (hx' : ∀ i, 0 ≤ x' i)
    {s : ℝ} (hs : 0 ≤ s) : ∀ i, 0 ≤ Function.update x' 0 (s + x' 0) i := by
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Function.update_self]
    exact add_nonneg hs (hx' 0)
  · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    exact hx' j.succ

private lemma volume_pitmanStanleyPolytope_cons_ennreal_eq_ofReal_integral {n : ℕ}
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {x' : Fin (n + 1) → ℝ} (hx' : ∀ i, 0 ≤ x' i)
    (ih : ∀ {y : Fin (n + 1) → ℝ}, (∀ i, 0 ≤ y i) →
      MeasureTheory.volume (pitmanStanleyPolytope y) = ENNReal.ofReal (psVolSum (n + 1) y)) :
    MeasureTheory.volume (pitmanStanleyPolytope (Fin.cons x₀ x')) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..x₀, psVolSum (n + 1) (Function.update x' 0 (s + x' 0))) := by
  rw [volume_pitmanStanleyPolytope_cons_eq_lintegral x₀ x']
  have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) x₀,
      MeasureTheory.volume (pitmanStanleyPolytope (Function.update x' 0 (x₀ - t + x' 0))) =
        ENNReal.ofReal (psVolSum (n + 1) (Function.update x' 0 (x₀ - t + x' 0))) :=
    fun _ ht ↦ ih (update_zero_nonneg hx' (sub_nonneg.mpr ht.2))
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc hcongr]
  simp_rw [psVolSum_update_zero]
  have hcont : Continuous fun t : ℝ ↦
      ∑ k' ∈ balancedSequences (n + 1),
        ((x₀ - t + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
          ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ) := by
    fun_prop
  have hnn : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 x₀)),
      0 ≤ ∑ k' ∈ balancedSequences (n + 1),
        ((x₀ - t + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
          ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← psVolSum_update_zero]
    exact psVolSum_nonneg (update_zero_nonneg hx' (sub_nonneg.mpr ht.2))
  rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnn,
    ← intervalIntegral.integral_of_le hx₀]
  have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x₀)
    (fun s ↦ ∑ k' ∈ balancedSequences (n + 1),
      ((s + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
        ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ)) x₀
  simp only [sub_self, sub_zero] at hcomp
  rw [hcomp]

private theorem volume_pitmanStanleyPolytope {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    MeasureTheory.volume (pitmanStanleyPolytope x) = ENNReal.ofReal (psVolSum n x) := by
  induction n with
  | zero =>
    have huniv : pitmanStanleyPolytope x = Set.univ := by
      ext y
      simp only [mem_pitmanStanleyPolytope, dominanceLe_iff, Set.mem_univ, iff_true]
      exact ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    have hvol : MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ : Fin 0 ↦ Set.univ by
          ext; simp,
        MeasureTheory.volume_pi_pi]
      simp
    have hbal0 : balancedSequences 0 = {Fin.elim0} := by
      ext k
      simp only [mem_balancedSequences, isBalancedSeq_iff, Finset.mem_singleton]
      constructor
      · intro _
        exact Subsingleton.elim k Fin.elim0
      · rintro rfl
        exact ⟨fun j ↦ Fin.elim0 j, by simp⟩
    rw [huniv, hvol, psVolSum, hbal0, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, ENNReal.ofReal_one]
  | succ m ih =>
    cases m with
    | zero =>
      have hx_eq : x = ![x 0] := by
        ext i
        fin_cases i
        rfl
      have hbal1 : balancedSequences 1 = {![1]} := by
        ext k
        simp only [mem_balancedSequences, isBalancedSeq_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩
          ext i
          fin_cases i
          simpa using hsum
        · rintro rfl
          decide
      rw [hx_eq, volume_pitmanStanleyPolytope_one_ennreal, psVolSum, hbal1, Finset.sum_singleton,
        Fin.prod_univ_one]
      simp
    | succ n =>
      let x₀ : ℝ := x 0
      let x' : Fin (n + 1) → ℝ := Fin.tail x
      have hx₀ : 0 ≤ x₀ := hx 0
      have hx' : ∀ i, 0 ≤ x' i := fun i ↦ hx i.succ
      have hx_eq : x = Fin.cons x₀ x' := (Fin.cons_self_tail x).symm
      rw [hx_eq, volume_pitmanStanleyPolytope_cons_ennreal_eq_ofReal_integral hx₀ hx' ih]
      simp_rw [psVolSum_update_zero]
      congr 1
      have hint_sum :
          (∫ s in (0 : ℝ)..x₀, ∑ k' ∈ balancedSequences (n + 1),
              ((s + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
                ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ)) =
            ∑ k' ∈ balancedSequences (n + 1),
              (∫ s in (0 : ℝ)..x₀,
                ((s + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
                  ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ)) :=
        intervalIntegral.integral_finsetSum fun k' _ ↦
          (by fun_prop : Continuous fun s : ℝ ↦
            ((s + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
              ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ)).intervalIntegrable
            0 x₀
      rw [hint_sum]
      have hterm : ∀ k' ∈ balancedSequences (n + 1),
          (∫ s in (0 : ℝ)..x₀,
              ((s + x' 0) ^ k' 0 / ((k' 0).factorial : ℝ)) *
                ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ)) =
            ∑ j ∈ Finset.range (k' 0 + 1),
              (x₀ ^ (j + 1) / ((j + 1).factorial : ℝ)) *
                (x' 0 ^ (k' 0 - j) / ((k' 0 - j).factorial : ℝ)) *
                ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ) := by
        intro k' _
        rw [intervalIntegral.integral_mul_const, integral_add_pow_div_factorial, Finset.sum_mul]
      have hsig :=
        Finset.sum_sigma' (balancedSequences (n + 1)) (fun k' ↦ Finset.range (k' 0 + 1))
          (fun k' j ↦
            x₀ ^ (j + 1) / ((j + 1).factorial : ℝ) *
              (x' 0 ^ (k' 0 - j) / ((k' 0 - j).factorial : ℝ)) *
              ∏ i : Fin n, x' i.succ ^ k' i.succ / ((k' i.succ).factorial : ℝ))
      rw [Finset.sum_congr rfl hterm, hsig, psVolSum]
      refine Finset.sum_bij'
        (fun p _ ↦ balancedSeqJoin p.1 p.2)
        (fun k _ ↦ ⟨Function.update (Fin.tail k) 0 (k 0 + k 1 - 1), k 0 - 1⟩)
        (fun p hp ↦ balancedSeqJoin_mem (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
        (fun k hk ↦ Finset.mem_sigma.mpr (balancedSeqSplit_mem hk))
        (fun p hp ↦ ?_)
        (fun k hk ↦ ?_)
        (fun p _ ↦ ?_)
      · rcases p with ⟨k', j⟩
        have hjle : j ≤ k' 0 :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
        have h0 : balancedSeqJoin k' j 0 = j + 1 := Fin.cons_zero _ _
        have h1 : balancedSeqJoin k' j 1 = k' 0 - j := by
          have hs : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
          rw [hs, balancedSeqJoin, Fin.cons_succ, Function.update_self]
        have htail : Fin.tail (balancedSeqJoin k' j) = Function.update k' 0 (k' 0 - j) := by
          ext i
          change balancedSeqJoin k' j i.succ = Function.update k' 0 (k' 0 - j) i
          rw [balancedSeqJoin, Fin.cons_succ]
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · simp only [htail, h0, h1]
          ext i
          refine Fin.cases ?_ (fun m ↦ ?_) i
          · rw [Function.update_self]
            omega
          · rw [Function.update_of_ne (Fin.succ_ne_zero m),
              Function.update_of_ne (Fin.succ_ne_zero m)]
        · simp only [h0, Nat.add_sub_cancel]
      · have hk0 : 1 ≤ k 0 := by
          have hkb := (mem_balancedSequences.mp hk).1 0
          have hle0 : (Finset.univ.filter (· ≤ (0 : Fin (n + 2)))) = {0} := filter_le_zero
          rwa [hle0, Finset.sum_singleton, Fin.val_zero, zero_add] at hkb
        ext i
        refine Fin.cases ?_ (fun m ↦ ?_) i
        · simp only [balancedSeqJoin, Fin.cons_zero]
          omega
        · simp only [balancedSeqJoin, Fin.cons_succ]
          refine Fin.cases ?_ (fun r ↦ ?_) m
          · rw [Function.update_self, Function.update_self]
            have h1 : k (0 : Fin (n + 1)).succ = k 1 := rfl
            rw [h1]
            omega
          · rw [Function.update_of_ne (Fin.succ_ne_zero r),
              Function.update_of_ne (Fin.succ_ne_zero r)]
            rfl
      · simp only [Fin.prod_univ_succ, balancedSeqJoin, Fin.cons_zero, Fin.cons_succ,
          Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne]
        ring

/-! ### Slice integral recursion -/

section SliceIntegral

/-- One-dimensional base case of the Pitman–Stanley volume formula:
`volume.real (pitmanStanleyPolytope ![x₀]) = x₀` for `0 ≤ x₀`. -/
theorem volume_real_pitmanStanleyPolytope_one (x₀ : ℝ) (hx₀ : 0 ≤ x₀) :
    MeasureTheory.volume.real (pitmanStanleyPolytope ![x₀]) = x₀ := by
  rw [MeasureTheory.measureReal_def, volume_pitmanStanleyPolytope_one_ennreal,
    ENNReal.toReal_ofReal hx₀]

/-- **Slice integral recursion** for Pitman–Stanley polytopes: for `n : ℕ`, `0 ≤ x₀`, and
nonnegative `x' : Fin (n + 1) → ℝ`,
`volume.real (pitmanStanleyPolytope (Fin.cons x₀ x'))` equals the integral over `s ∈ [0, x₀]` of
`volume.real (pitmanStanleyPolytope (Function.update x' 0 (s + x' 0)))`. -/
theorem volume_real_pitmanStanleyPolytope_cons {n : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {x' : Fin (n + 1) → ℝ} (hx' : ∀ i, 0 ≤ x' i) :
    MeasureTheory.volume.real (pitmanStanleyPolytope (Fin.cons x₀ x')) =
      ∫ s in (0 : ℝ)..x₀,
        MeasureTheory.volume.real (pitmanStanleyPolytope (Function.update x' 0 (s + x' 0))) := by
  have heq :=
    volume_pitmanStanleyPolytope_cons_ennreal_eq_ofReal_integral hx₀ hx'
      volume_pitmanStanleyPolytope
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..x₀, psVolSum (n + 1) (Function.update x' 0 (s + x' 0)) :=
    intervalIntegral.integral_nonneg hx₀ fun s hs ↦
      psVolSum_nonneg (update_zero_nonneg hx' hs.1)
  have hreal : MeasureTheory.volume.real (pitmanStanleyPolytope (Fin.cons x₀ x')) =
      ∫ s in (0 : ℝ)..x₀, psVolSum (n + 1) (Function.update x' 0 (s + x' 0)) := by
    rw [MeasureTheory.measureReal_def, heq, ENNReal.toReal_ofReal hint_nn]
  rw [hreal]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hx₀] at hs
  have hs_nonneg := update_zero_nonneg hx' hs.1
  rw [MeasureTheory.measureReal_def, volume_pitmanStanleyPolytope hs_nonneg,
    ENNReal.toReal_ofReal (psVolSum_nonneg hs_nonneg)]

end SliceIntegral

/-! ### Pitman–Stanley volume formula -/

section VolumeFormula

/-- **Pitman–Stanley volume formula**: for any `x : Fin n → ℝ` with nonnegative coordinates,
`volume.real (pitmanStanleyPolytope x) = ∑ k ∈ balancedSequences n, ∏ i, x i ^ k i / (k i)!`. -/
theorem volume_real_pitmanStanleyPolytope {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    MeasureTheory.volume.real (pitmanStanleyPolytope x) =
      ∑ k ∈ balancedSequences n, ∏ i : Fin n, x i ^ k i / ((k i).factorial : ℝ) := by
  rw [MeasureTheory.measureReal_def, volume_pitmanStanleyPolytope hx,
    ENNReal.toReal_ofReal (psVolSum_nonneg hx)]
  rfl

/-- Evaluation form of the Pitman–Stanley volume formula in terms of `psVolumePoly`. -/
theorem volume_real_pitmanStanleyPolytope_eq_aeval {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    MeasureTheory.volume.real (pitmanStanleyPolytope x) =
      MvPolynomial.aeval x (psVolumePoly n) := by
  rw [volume_real_pitmanStanleyPolytope hx, aeval_psVolumePoly]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul]

/-- Multinomial form of the Pitman–Stanley volume formula:
`volume.real (pitmanStanleyPolytope x)` equals
`(n!)⁻¹ * ∑ k ∈ balancedSequences n, multinomial k * ∏ i, x i ^ k i`. -/
theorem volume_real_pitmanStanleyPolytope_multinomial {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    MeasureTheory.volume.real (pitmanStanleyPolytope x) =
      ((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ balancedSequences n,
          (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin n, x i ^ k i := by
  rw [volume_real_pitmanStanleyPolytope hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsum : ∑ i : Fin n, k i = n := (mem_balancedSequences.mp hk).2
  have hspec : (∏ i : Fin n, ((k i).factorial : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast (by simpa [hsum] using Nat.multinomial_spec Finset.univ k)
  have hprod_ne : (∏ i : Fin n, ((k i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoeff : (n.factorial : ℝ)⁻¹ * (Nat.multinomial Finset.univ k : ℝ) =
      ∏ i : Fin n, ((k i).factorial : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    field_simp [hprod_ne, hn_ne]
    linarith [hspec]
  rw [← mul_assoc, hcoeff, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul]

end VolumeFormula

/-! ### Pitman–Stanley parking function identity -/

section ParkingPolyIdentity

private lemma prod_comp_eq_prod_pow_occupationCount {α : Type*} [CommMonoid α] {n : ℕ}
    (a : Fin n → Fin n) (f : Fin n → α) :
    (∏ r : Fin n, f (a r)) = ∏ i : Fin n, f i ^ occupationCount a i := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := a)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcongr :
      ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ a r = i), f (a r) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ a r = i), f i :=
    Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  rw [hcongr, Finset.prod_const, occupationCount_apply]

/-- **Pitman–Stanley parking function polynomial identity**:
`(psParkingPoly n).map (Nat.castRingHom ℚ) = (n! : ℚ) • psVolumePoly n` in
`MvPolynomial (Fin n) ℚ`. -/
theorem psParkingPoly_map_eq_factorial_smul_psVolumePoly (n : ℕ) :
    (psParkingPoly n).map (Nat.castRingHom ℚ) = (n.factorial : ℚ) • psVolumePoly n := by
  rw [psParkingPoly_def, psVolumePoly_def, map_sum, Finset.smul_sum]
  have hmap : ∀ a : Fin n → Fin n,
      (∏ r : Fin n, MvPolynomial.X (a r) : MvPolynomial (Fin n) ℕ).map (Nat.castRingHom ℚ) =
        ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ occupationCount a i := by
    intro a
    rw [map_prod]
    simp only [MvPolynomial.map_X]
    exact prod_comp_eq_prod_pow_occupationCount a
      (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℚ))
  simp_rw [hmap]
  have hmaps : ∀ a ∈ parkingFunctions n,
      (fun i : Fin n ↦ occupationCount a i) ∈ balancedSequences n := by
    intro a ha
    rw [mem_balancedSequences, isBalancedSeq_iff_isParkingCount]
    have heq : Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ occupationCount a i) =
        occupationCount a := by
      ext i
      simp
    rw [heq]
    exact (isParkingFunction_iff_isParkingCount a).mp (mem_parkingFunctions.mp ha)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  let c : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  have hc_deg : c.degree = n := by
    rw [Finsupp.degree_eq_sum]
    simpa [c] using (mem_balancedSequences.mp hk).2
  have hflt : (parkingFunctions n).filter (fun a ↦ (fun i ↦ occupationCount a i) = k) =
      Finset.univ.filter (fun a : Fin n → Fin n ↦ occupationCount a = c) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_parkingFunctions,
      isParkingFunction_iff_isParkingCount]
    constructor
    · rintro ⟨_, ha⟩
      ext i
      exact congrFun ha i
    · intro ha
      have hbal := mem_balancedSequences.mp hk
      rw [isBalancedSeq_iff_isParkingCount] at hbal
      refine ⟨ha.symm ▸ hbal, funext fun i ↦ ?_⟩
      simpa [c] using DFunLike.congr_fun ha i
  have hsum_eq :
      (∑ a ∈ (parkingFunctions n).filter (fun a ↦ (fun i ↦ occupationCount a i) = k),
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ occupationCount a i) =
        ((Finset.univ.filter (fun a : Fin n → Fin n ↦ occupationCount a = c)).card :
            MvPolynomial (Fin n) ℚ) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ k i := by
    rw [hflt]
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin n → Fin n ↦ occupationCount a = c),
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ occupationCount a i) =
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ k i := by
      intro a ha
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hai := DFunLike.congr_fun (Finset.mem_filter.mp ha).2 i
      simpa [c] using congrArg (fun m ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ m) hai
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hfib := card_filter_occupationCount_eq c hc_deg
  have hfib_q :
      ((Finset.univ.filter fun a : Fin n → Fin n ↦ occupationCount a = c).card : ℚ) *
          (∏ i : Fin n, ((k i).factorial : ℚ)) = (n.factorial : ℚ) := by
    have hcprod : c.prod (fun _ m ↦ m.factorial) = ∏ i : Fin n, (k i).factorial := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero)]
      simp [c]
    rw [hcprod] at hfib
    exact_mod_cast hfib
  have hprod_ne : (∏ i : Fin n, ((k i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcard_q :
      ((Finset.univ.filter fun a : Fin n → Fin n ↦ occupationCount a = c).card : ℚ) =
        (n.factorial : ℚ) * ∏ i : Fin n, ((k i).factorial : ℚ)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    exact eq_div_of_mul_eq hprod_ne hfib_q
  rw [← MvPolynomial.C_eq_natCast, hcard_q, map_mul, Finset.prod_mul_distrib,
    ← map_prod MvPolynomial.C, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    ← mul_assoc]

/-- Evaluation of the Pitman–Stanley parking function identity at any nonnegative vector
`x : Fin n → ℝ`:
`∑ a ∈ parkingFunctions n, ∏ r, x (a r) = n! * volume.real (pitmanStanleyPolytope x)`. -/
theorem sum_parkingFunctions_prod_eq_factorial_mul_volume {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    (∑ a ∈ parkingFunctions n, ∏ r : Fin n, x (a r)) =
      (n.factorial : ℝ) * MeasureTheory.volume.real (pitmanStanleyPolytope x) := by
  have hpoly := congrArg (MvPolynomial.aeval x) (psParkingPoly_map_eq_factorial_smul_psVolumePoly n)
  have hring : (algebraMap ℚ ℝ).comp (Nat.castRingHom ℚ) = algebraMap ℕ ℝ := by
    ext
    simp
  have hlhs : MvPolynomial.aeval x ((psParkingPoly n).map (Nat.castRingHom ℚ)) =
      ∑ a ∈ parkingFunctions n, ∏ r : Fin n, x (a r) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hring, ← MvPolynomial.aeval_def,
      aeval_psParkingPoly]
  have hrhs : MvPolynomial.aeval x ((n.factorial : ℚ) • psVolumePoly n) =
      (n.factorial : ℝ) * MeasureTheory.volume.real (pitmanStanleyPolytope x) := by
    rw [map_smul, Rat.smul_def, volume_real_pitmanStanleyPolytope_eq_aeval hx]
    norm_cast
  exact hlhs.symm.trans (hpoly.trans hrhs)

/-- Natural-number specialization of the Pitman–Stanley parking function identity:
`(∑ a ∈ parkingFunctions n, ∏ r, x (a r) : ℝ)` equals
`n! * volume.real (pitmanStanleyPolytope fun i ↦ (x i : ℝ))`. -/
theorem sum_parkingFunctions_prod_nat_eq_factorial_mul_volume {n : ℕ} (x : Fin n → ℕ) :
    ((∑ a ∈ parkingFunctions n, ∏ r : Fin n, x (a r) : ℕ) : ℝ) =
      (n.factorial : ℝ) *
        MeasureTheory.volume.real (pitmanStanleyPolytope fun i ↦ (x i : ℝ)) := by
  push_cast
  exact sum_parkingFunctions_prod_eq_factorial_mul_volume fun i ↦ Nat.cast_nonneg (x i)

end ParkingPolyIdentity

/-! ### Concrete volume polynomials and normalized volume witnesses -/

section ConcreteWitnesses

private lemma balancedSequences_one_eq :
    balancedSequences 1 = {![1]} := by
  have hsub : ({![1]} : Finset (Fin 1 → ℕ)) ⊆ balancedSequences 1 := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    rw [mem_balancedSequences]
    decide
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [balancedSequences_one_card])).symm

private lemma balancedSequences_two_eq :
    balancedSequences 2 = {![1, 1], ![2, 0]} := by
  have hsub : ({![1, 1], ![2, 0]} : Finset (Fin 2 → ℕ)) ⊆ balancedSequences 2 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> rw [mem_balancedSequences] <;> decide
  have hne : (![1, 1] : Fin 2 → ℕ) ≠ ![2, 0] := by decide
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_pair hne, balancedSequences_two_card])).symm

private lemma balancedSequences_three_eq :
    balancedSequences 3 =
      {![1, 1, 1], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0], ![3, 0, 0]} := by
  have hsub :
      ({![1, 1, 1], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0], ![3, 0, 0]} : Finset (Fin 3 → ℕ)) ⊆
        balancedSequences 3 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rw [mem_balancedSequences] <;> decide
  have hcard :
      ({![1, 1, 1], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0], ![3, 0, 0]} : Finset (Fin 3 → ℕ)).card =
        5 := by
    decide
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard, balancedSequences_three_card])).symm

/-- Explicit volume polynomial formula in dimension 1:
`volume.real (pitmanStanleyPolytope x) = x 0` for nonnegative `x : Fin 1 → ℝ`. -/
theorem volume_real_pitmanStanleyPolytope_fin1 {x : Fin 1 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    MeasureTheory.volume.real (pitmanStanleyPolytope x) = x 0 := by
  rw [volume_real_pitmanStanleyPolytope hx, balancedSequences_one_eq, Finset.sum_singleton,
    Fin.prod_univ_one]
  norm_num

/-- Explicit volume polynomial formula in dimension 2:
`volume.real (pitmanStanleyPolytope ![x₀, x₁]) = x₀ * x₁ + x₀ ^ 2 / 2` for `0 ≤ x₀, x₁`. -/
theorem volume_real_pitmanStanleyPolytope_fin2 {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
    MeasureTheory.volume.real (pitmanStanleyPolytope ![x₀, x₁]) = x₀ * x₁ + x₀ ^ 2 / 2 := by
  have hx : ∀ i : Fin 2, 0 ≤ (![x₀, x₁] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hx₀, hx₁⟩
  rw [volume_real_pitmanStanleyPolytope hx, balancedSequences_two_eq,
    Finset.sum_pair (by decide : (![1, 1] : Fin 2 → ℕ) ≠ ![2, 0])]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Explicit volume polynomial formula in dimension 3:
`volume.real (pitmanStanleyPolytope ![x₀, x₁, x₂])` equals
`x₀ * x₁ * x₂ + x₀ ^ 2 * x₁ / 2 + x₀ * x₁ ^ 2 / 2 + x₀ ^ 2 * x₂ / 2 + x₀ ^ 3 / 6`
for `0 ≤ x₀, x₁, x₂`. -/
theorem volume_real_pitmanStanleyPolytope_fin3_explicit {x₀ x₁ x₂ : ℝ} (hx₀ : 0 ≤ x₀)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    MeasureTheory.volume.real (pitmanStanleyPolytope ![x₀, x₁, x₂]) =
      x₀ * x₁ * x₂ + x₀ ^ 2 * x₁ / 2 + x₀ * x₁ ^ 2 / 2 + x₀ ^ 2 * x₂ / 2 + x₀ ^ 3 / 6 := by
  have hx : ∀ i : Fin 3, 0 ≤ (![x₀, x₁, x₂] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> assumption
  rw [volume_real_pitmanStanleyPolytope hx, balancedSequences_three_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

/-- Concrete Euclidean volume witness for `![1, 1, 1]` on `Fin 3`:
`volume.real (pitmanStanleyPolytope (![1, 1, 1] : Fin 3 → ℝ)) = 8 / 3`. -/
theorem volume_real_pitmanStanleyPolytope_ones_fin3 :
    MeasureTheory.volume.real (pitmanStanleyPolytope (![1, 1, 1] : Fin 3 → ℝ)) = 8 / 3 := by
  rw [volume_real_pitmanStanleyPolytope_fin3_explicit zero_le_one zero_le_one zero_le_one]
  norm_num

/-- Concrete affine-dimension witness on `Fin 3`: `pitmanStanleyPolytope ![1, 1, 1]` is
full-dimensional (`finrank = 3`). -/
theorem finrank_direction_affineSpan_pitmanStanleyPolytope_ones_fin3 :
    Module.finrank ℝ
      (affineSpan ℝ (pitmanStanleyPolytope (![1, 1, 1] : Fin 3 → ℝ))).direction = 3 := by
  let P := pitmanStanleyPolytope (![1, 1, 1] : Fin 3 → ℝ)
  have h0 : (0 : Fin 3 → ℝ) ∈ P := zero_mem_pitmanStanleyPolytope fun i ↦ by
    fin_cases i <;> norm_num
  have he : ∀ i : Fin 3, Pi.single i (1 : ℝ) ∈ P := by
    intro i
    rw [mem_pitmanStanleyPolytope, dominanceLe_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · by_cases hk : k = i <;> simp [hk]
    · have hle : ∑ k ∈ Finset.univ.filter (· ≤ j), Pi.single i (1 : ℝ) k ≤
          ∑ k : Fin 3, Pi.single i (1 : ℝ) k :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ by by_cases hk : k = i <;> simp [hk]
      have hsum : ∑ k : Fin 3, Pi.single i (1 : ℝ) k = 1 := by simp
      have hrhs : (1 : ℝ) ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), (![1, 1, 1] : Fin 3 → ℝ) k := by
        fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_three]
      exact hle.trans (hsum.symm ▸ hrhs)
  have htop : (affineSpan ℝ P).direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
    rw [direction_affineSpan]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (he i) h0
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Concrete normalized volume witness for `![1, 1, 1]` on `Fin 3`:
`normalizedVolume (pitmanStanleyPolytope (![1, 1, 1] : Fin 3 → ℝ)) = 16`. -/
theorem normalizedVolume_pitmanStanleyPolytope_ones_fin3 :
    normalizedVolume (pitmanStanleyPolytope (![1, 1, 1] : Fin 3 → ℝ)) = 16 := by
  rw [normalizedVolume_def, finrank_direction_affineSpan_pitmanStanleyPolytope_ones_fin3,
    volume_real_pitmanStanleyPolytope_ones_fin3]
  norm_num

end ConcreteWitnesses

end PaperLib.PitmanStanleyPolytope
