module

public import PaperLib.NumberTheory.Height.PolyEval
public import PaperLib.NumberTheory.NumberField.RootDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.PlacesOver.Ramification
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv

/-!
# Arithmetic Nevanlinna Proximity, Counting, and Truncated Counting Functions

This module develops the arithmetic value-distribution functions of Vojta over algebraic number
fields:

- Lifted finite place sets `PaperLib.NumberField.liftFinitePlaces` along extensions $K / k$ (`S_K`)
  with membership characterization, monotonicity, and tower transitivity.
- Normalized proximity (`PaperLib.NumberField.proximityFunc`), counting
  (`PaperLib.NumberField.countingFunc`), and truncated counting
  (`PaperLib.NumberField.truncatedCountingFunc`) functions on any number field $K / k$,
  satisfying nonnegativity, `truncatedCountingFunc ≤ countingFunc`, the First Main Theorem
  `proximityFunc k S x + countingFunc k S x = absLogHeight₁ x`, and invariance of `proximityFunc`
  and `countingFunc` under finite extensions $L / K$.
- Affine proximity (`PaperLib.NumberField.absProximityFunc`), counting
  (`PaperLib.NumberField.absCountingFunc`), and truncated counting
  (`PaperLib.NumberField.absTruncatedCountingFunc`) functions on `AlgebraicClosure k`,
  together with the logarithmic triangle inequality
  `absLogHeight₁ α ≤ absProximityFunc k S b α + absCountingFunc k S b α + absLogHeight₁ b + log 2`.
- The relative logarithmic discriminant `PaperLib.NumberField.relLogDiscr k α = log rd(k(α) / k)` on
  `AlgebraicClosure k` with nonnegativity and base-field vanishing.

## Main declarations

* `PaperLib.NumberField.liftFinitePlaces`, `PaperLib.NumberField.liftFinitePlaces_def`,
  `PaperLib.NumberField.mem_liftFinitePlaces`, `PaperLib.NumberField.liftFinitePlaces_empty`,
  `PaperLib.NumberField.liftFinitePlaces_mono`, `PaperLib.NumberField.liftFinitePlaces_id`,
  `PaperLib.NumberField.liftFinitePlaces_tower`.
* `PaperLib.NumberField.proximityFunc`, `PaperLib.NumberField.countingFunc`,
  `PaperLib.NumberField.truncatedCountingFunc`,
  `PaperLib.NumberField.truncatedCountingFunc_le_countingFunc`,
  `PaperLib.NumberField.proximityFunc_add_countingFunc_eq_absLogHeight₁`,
  `PaperLib.NumberField.countingFunc_algebraMap`, `PaperLib.NumberField.proximityFunc_algebraMap`.
* `PaperLib.NumberField.absProximityFunc`, `PaperLib.NumberField.absCountingFunc`,
  `PaperLib.NumberField.absTruncatedCountingFunc`,
  `PaperLib.NumberField.absTruncatedCountingFunc_le_absCountingFunc`,
  `PaperLib.NumberField.absProximityFunc_add_absCountingFunc_eq_sub`,
  `PaperLib.NumberField.absLogHeight₁_le_absProximityFunc_add_absCountingFunc`,
  `PaperLib.NumberField.absProximityFunc_add_absCountingFunc_le`.
* `PaperLib.NumberField.relLogDiscr`, `PaperLib.NumberField.relLogDiscr_def`,
  `PaperLib.NumberField.relLogDiscr_nonneg`, `PaperLib.NumberField.relLogDiscr_algebraMap`.

## References

* P. Vojta, *Diophantine Approximation and Value Distribution Theory*, Lecture Notes in
  Mathematics 1239, Springer-Verlag, 1987.
* P. Vojta, *Diophantine Approximation and Nevanlinna Theory*, Arithmetic Geometry, Lecture Notes
  in Mathematics 2009 (2011), 111–224.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006.
-/

public section

open scoped IntermediateField NumberField
open Height Module Real IsDedekindDomain NumberField

namespace PaperLib.NumberField

/-! ### Lifted finite place sets across extensions of number fields -/

section LiftPlaces

variable (k K : Type*) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

/-- Given a finite set `S` of finite places of `k`, `liftFinitePlaces k K S` is the finset of
places of `K` lying over some place in `S`. -/
noncomputable def liftFinitePlaces (S : Finset (FinitePlace k)) : Finset (FinitePlace K) :=
  let _ : DecidableEq (FinitePlace K) := Classical.decEq _
  S.biUnion fun v ↦ (FinitePlace.finite_placesOver (F := K) v).toFinset

/-- Defining equation for `PaperLib.NumberField.liftFinitePlaces`. -/
theorem liftFinitePlaces_def (S : Finset (FinitePlace k)) :
    liftFinitePlaces k K S =
      let _ : DecidableEq (FinitePlace K) := Classical.decEq _
      S.biUnion fun v ↦ (FinitePlace.finite_placesOver (F := K) v).toFinset := by
  rw [liftFinitePlaces]

variable {k K}

/-- A finite place `w` of `K` belongs to `liftFinitePlaces k K S` iff it lies over some `v ∈ S`. -/
@[simp, grind =]
theorem mem_liftFinitePlaces {S : Finset (FinitePlace k)} {w : FinitePlace K} :
    w ∈ liftFinitePlaces k K S ↔ ∃ v ∈ S, FinitePlace.LiesOver w v := by
  rw [liftFinitePlaces_def]
  let _ : DecidableEq (FinitePlace K) := Classical.decEq _
  simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, FinitePlace.mem_placesOver]

/-- Lifting the empty set of finite places yields the empty set. -/
@[simp]
theorem liftFinitePlaces_empty : liftFinitePlaces k K ∅ = ∅ := by
  ext w; simp

/-- Lifting finite places is monotone under inclusion. -/
theorem liftFinitePlaces_mono {S T : Finset (FinitePlace k)} (hST : S ⊆ T) :
    liftFinitePlaces k K S ⊆ liftFinitePlaces k K T := by
  intro w hw
  obtain ⟨v, hvS, hvw⟩ := mem_liftFinitePlaces.mp hw
  exact mem_liftFinitePlaces.mpr ⟨v, hST hvS, hvw⟩

/-- Lifting finite places along the identity extension `k / k` returns `S`. -/
@[simp]
theorem liftFinitePlaces_id (S : Finset (FinitePlace k)) : liftFinitePlaces k k S = S := by
  ext w
  simp only [mem_liftFinitePlaces]
  constructor
  · rintro ⟨v, hv, hvw⟩
    have heq : w.maximalIdeal = v.maximalIdeal := by
      have : w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hvw
      have hunder : v.maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.under (𝓞 k) :=
        Ideal.LiesOver.over
      ext1
      simpa [Ideal.under_def] using hunder.symm
    have hweq : w = v := by
      rw [← w.mk_maximalIdeal, ← v.mk_maximalIdeal, heq]
    rwa [hweq]
  · intro hw
    exact ⟨w, hw, ⟨by rw [Ideal.under_def]; exact (Ideal.comap_id _).symm⟩⟩

/-- Lifting finite places is transitive across a tower `k ⊆ K ⊆ L` of number fields. -/
theorem liftFinitePlaces_tower {L : Type*} [Field L] [NumberField L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (S : Finset (FinitePlace k)) :
    liftFinitePlaces K L (liftFinitePlaces k K S) = liftFinitePlaces k L S := by
  have : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq' <| by
    ext x
    change (algebraMap (𝓞 k) (𝓞 L) x : L) =
      (algebraMap (𝓞 K) (𝓞 L) (algebraMap (𝓞 k) (𝓞 K) x) : L)
    exact IsScalarTower.algebraMap_apply k K L (x : k)
  ext u
  simp only [mem_liftFinitePlaces]
  constructor
  · rintro ⟨w, ⟨v, hvS, hvw⟩, huw⟩
    have : u.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := huw
    have : w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hvw
    exact ⟨v, hvS, Ideal.LiesOver.trans u.maximalIdeal.asIdeal w.maximalIdeal.asIdeal
      v.maximalIdeal.asIdeal⟩
  · rintro ⟨v, hvS, huv⟩
    have : u.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := huv
    let 𝔮 : HeightOneSpectrum (𝓞 K) := u.maximalIdeal.under (𝓞 K)
    let w : FinitePlace K := FinitePlace.mk 𝔮
    have hwu : FinitePlace.LiesOver u w := by
      change u.maximalIdeal.asIdeal.LiesOver (FinitePlace.mk 𝔮).maximalIdeal.asIdeal
      rw [FinitePlace.maximalIdeal_mk]
      exact HeightOneSpectrum.liesOver_under (𝓞 K) (𝓞 L) u.maximalIdeal
    have hwv : FinitePlace.LiesOver w v := by
      change (FinitePlace.mk 𝔮).maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal
      rw [FinitePlace.maximalIdeal_mk]
      refine ⟨?_⟩
      change v.maximalIdeal.asIdeal = (u.maximalIdeal.asIdeal.under (𝓞 K)).under (𝓞 k)
      rw [Ideal.under_under]
      exact Ideal.LiesOver.over
    exact ⟨w, ⟨v, hvS, hwv⟩, hwu⟩

end LiftPlaces

/-! ### Proximity, counting, and truncated counting functions on a number field -/

section NevanlinnaFuncs

variable (k : Type*) [Field k] [NumberField k] {K : Type*} [Field K] [NumberField K] [Algebra k K]

private lemma finite_support_posLog_finitePlace (x : K) :
    (Function.support fun w : FinitePlace K ↦ Real.posLog (w x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine ((FinitePlace.hasFiniteMulSupport hx).max Function.hasFiniteMulSupport_one).subset ?_
  intro w hw
  simp only [Function.mem_support, Function.mem_mulSupport, ne_eq] at hw ⊢
  intro hmax
  apply hw
  rw [Real.posLog_eq_log_max_one (apply_nonneg w x), max_comm, hmax, Real.log_one]

private lemma finite_support_counting_term (S : Finset (FinitePlace k)) (x : K) :
    (Function.support
      ((liftFinitePlaces k K S : Set (FinitePlace K))ᶜ.indicator
        fun w : FinitePlace K ↦ Real.posLog (w x))).Finite := by
  refine (finite_support_posLog_finitePlace x).subset fun w hw ↦ ?_
  simp only [Function.mem_support, ne_eq] at hw ⊢
  intro h0
  exact hw (by simp [h0])

private lemma finite_support_truncated_term (S : Finset (FinitePlace k)) (x : K) :
    (Function.support
      (((liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {w : FinitePlace K | 1 < w x}).indicator
        fun w : FinitePlace K ↦ Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ))).Finite := by
  refine (finite_support_posLog_finitePlace x).subset fun w hw ↦ ?_
  simp only [Function.mem_support, ne_eq] at hw ⊢
  have hmem : w ∈
      (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {w : FinitePlace K | 1 < w x} := by
    by_contra hnot
    exact hw (Set.indicator_of_notMem hnot _)
  have hx1 : 1 < w x := hmem.2
  rw [Real.posLog_eq_log (by rw [abs_of_pos (zero_lt_one.trans hx1)]; exact hx1.le)]
  exact (Real.log_pos hx1).ne'

/-- The **Nevanlinna proximity function** `m_{K, S}(x)` of `x ∈ K` relative to a finite set
`S` of finite places of `k` (including all archimedean places of `K`), normalized by `[K : ℚ]`. -/
noncomputable def proximityFunc (S : Finset (FinitePlace k)) (x : K) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) +
    ∑ w ∈ liftFinitePlaces k K S, Real.posLog (w x)) / (Module.finrank ℚ K : ℝ)

/-- The **Nevanlinna counting function** `N_{K, S}(x)` of `x ∈ K` outside `S`, normalized by
`[K : ℚ]`. -/
noncomputable def countingFunc (S : Finset (FinitePlace k)) (x : K) : ℝ :=
  (∑ᶠ w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ, Real.posLog (w x)) /
    (Module.finrank ℚ K : ℝ)

/-- The **truncated counting function** `N_{K, S}^{(1)}(x)` of `x ∈ K` outside `S`, normalized by
`[K : ℚ]`. -/
noncomputable def truncatedCountingFunc (S : Finset (FinitePlace k)) (x : K) : ℝ :=
  (∑ᶠ w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {w : FinitePlace K | 1 < w x},
    Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / (Module.finrank ℚ K : ℝ)

/-- Unfolding identity for `PaperLib.NumberField.proximityFunc`. -/
theorem proximityFunc_def (S : Finset (FinitePlace k)) (x : K) :
    proximityFunc k S x =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) +
        ∑ w ∈ liftFinitePlaces k K S, Real.posLog (w x)) / (Module.finrank ℚ K : ℝ) := by
  rw [proximityFunc]

/-- Unfolding identity for `PaperLib.NumberField.countingFunc`. -/
theorem countingFunc_def (S : Finset (FinitePlace k)) (x : K) :
    countingFunc k S x =
      (∑ᶠ w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ, Real.posLog (w x)) /
        (Module.finrank ℚ K : ℝ) := by
  rw [countingFunc]

/-- Unfolding identity for `PaperLib.NumberField.truncatedCountingFunc`. -/
theorem truncatedCountingFunc_def (S : Finset (FinitePlace k)) (x : K) :
    truncatedCountingFunc k S x =
      (∑ᶠ w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {w : FinitePlace K | 1 < w x},
        Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / (Module.finrank ℚ K : ℝ) := by
  rw [truncatedCountingFunc]

/-- `proximityFunc` is always nonnegative. -/
theorem proximityFunc_nonneg (S : Finset (FinitePlace k)) (x : K) :
    0 ≤ proximityFunc k S x := by
  rw [proximityFunc_def]
  refine div_nonneg (add_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  · exact Finset.sum_nonneg fun w _ ↦ Real.posLog_nonneg

/-- `countingFunc` is always nonnegative. -/
theorem countingFunc_nonneg (S : Finset (FinitePlace k)) (x : K) :
    0 ≤ countingFunc k S x := by
  rw [countingFunc_def, finsum_mem_def]
  refine div_nonneg (finsum_nonneg fun w ↦ ?_) (Nat.cast_nonneg _)
  exact Set.indicator_apply_nonneg fun _ ↦ Real.posLog_nonneg

/-- `truncatedCountingFunc` is always nonnegative. -/
theorem truncatedCountingFunc_nonneg (S : Finset (FinitePlace k)) (x : K) :
    0 ≤ truncatedCountingFunc k S x := by
  rw [truncatedCountingFunc_def, finsum_mem_def]
  refine div_nonneg (finsum_nonneg fun w ↦ ?_) (Nat.cast_nonneg _)
  refine Set.indicator_apply_nonneg fun _ ↦ Real.log_nonneg ?_
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le

/-- At `0`, `proximityFunc` vanishes. -/
@[simp]
theorem proximityFunc_zero (S : Finset (FinitePlace k)) : proximityFunc k S (0 : K) = 0 := by
  simp [proximityFunc_def]

/-- At `0`, `countingFunc` vanishes. -/
@[simp]
theorem countingFunc_zero (S : Finset (FinitePlace k)) : countingFunc k S (0 : K) = 0 := by
  simp [countingFunc_def]

/-- At `0`, `truncatedCountingFunc` vanishes. -/
@[simp]
theorem truncatedCountingFunc_zero (S : Finset (FinitePlace k)) :
    truncatedCountingFunc k S (0 : K) = 0 := by
  rw [truncatedCountingFunc_def, finsum_mem_def]
  have hzero : ∀ w : FinitePlace K,
      (((liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {w : FinitePlace K | 1 < w 0}).indicator
        (fun w : FinitePlace K ↦ Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ))) w = 0 := by
    intro w
    rw [Set.indicator_apply_eq_zero]
    intro hw
    have hx := hw.2
    simp only [Set.mem_ofPred_eq, map_zero] at hx
    linarith
  simp_rw [hzero, finsum_zero, zero_div]

variable {k} in
/-- `proximityFunc` is monotone with respect to enlarging `S`. -/
theorem proximityFunc_mono {S T : Finset (FinitePlace k)} (hST : S ⊆ T) (x : K) :
    proximityFunc k S x ≤ proximityFunc k T x := by
  rw [proximityFunc_def, proximityFunc_def]
  refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (liftFinitePlaces_mono hST)
    fun _ _ _ ↦ Real.posLog_nonneg

variable {k} in
/-- `countingFunc` is antitone with respect to enlarging `S`. -/
theorem countingFunc_anti {S T : Finset (FinitePlace k)} (hST : S ⊆ T) (x : K) :
    countingFunc k T x ≤ countingFunc k S x := by
  rw [countingFunc_def, countingFunc_def, finsum_mem_def, finsum_mem_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine finsum_le_finsum (finite_support_counting_term k T x)
    (finite_support_counting_term k S x) fun w ↦ ?_
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ ↦ Real.posLog_nonneg) w
  exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (liftFinitePlaces_mono hST))

variable {k} in
/-- `truncatedCountingFunc` is antitone with respect to enlarging `S`. -/
theorem truncatedCountingFunc_anti {S T : Finset (FinitePlace k)} (hST : S ⊆ T) (x : K) :
    truncatedCountingFunc k T x ≤ truncatedCountingFunc k S x := by
  rw [truncatedCountingFunc_def, truncatedCountingFunc_def, finsum_mem_def, finsum_mem_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine finsum_le_finsum (finite_support_truncated_term k T x)
    (finite_support_truncated_term k S x) fun w ↦ ?_
  refine Set.indicator_le_indicator_of_subset ?_
    (fun u ↦ Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm u.maximalIdeal).le)) w
  exact Set.inter_subset_inter_left _ (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr
    (liftFinitePlaces_mono hST)))

private lemma log_absNorm_le_posLog_of_one_lt {w : FinitePlace K} {x : K} (hx : 1 < w x) :
    Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤ Real.posLog (w x) := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; linarith
  have hnorm_gt : (1 : ℝ) < w.maximalIdeal.asIdeal.absNorm := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hlogN_pos : 0 < Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) := Real.log_pos hnorm_gt
  rw [Real.posLog_eq_log (by rw [abs_of_pos (zero_lt_one.trans hx)]; exact hx.le),
    FinitePlace.apply_eq_absNorm_zpow w hx0, Real.log_zpow]
  set e : ℤ := WithZero.log (w.maximalIdeal.valuation K x)
  have he_pos : 1 ≤ e := by
    by_contra hle
    have he0 : e ≤ 0 := by omega
    have hwx_le : (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ e ≤ 1 :=
      zpow_le_one_of_nonpos₀ hnorm_gt.le he0
    rw [← FinitePlace.apply_eq_absNorm_zpow w hx0] at hwx_le
    exact hx.not_ge hwx_le
  have he_real : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
  nlinarith

/-- The truncated counting function never exceeds the full counting function. -/
theorem truncatedCountingFunc_le_countingFunc (S : Finset (FinitePlace k)) (x : K) :
    truncatedCountingFunc k S x ≤ countingFunc k S x := by
  rw [truncatedCountingFunc_def, countingFunc_def, finsum_mem_def, finsum_mem_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine finsum_le_finsum (finite_support_truncated_term k S x)
    (finite_support_counting_term k S x) fun w ↦ ?_
  by_cases hw : w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ
  · by_cases hx : 1 < w x
    · have hmem : w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {u | 1 < u x} := ⟨hw, hx⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw]
      exact log_absNorm_le_posLog_of_one_lt hx
    · have hnot : w ∉ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {u | 1 < u x} :=
        fun h ↦ hx h.2
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hw]
      exact Real.posLog_nonneg
  · have hnot : w ∉ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ ∩ {u | 1 < u x} :=
      fun h ↦ hw h.1
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hw]

/-- **First Main Theorem** of arithmetic value distribution on `K`:
`m_{K, S}(x) + N_{K, S}(x) = absLogHeight₁ x`. -/
theorem proximityFunc_add_countingFunc_eq_absLogHeight₁ (S : Finset (FinitePlace k)) (x : K) :
    proximityFunc k S x + countingFunc k S x = absLogHeight₁ x := by
  rw [proximityFunc_def, countingFunc_def, absLogHeight₁_eq_div, NumberField.logHeight₁_eq]
  rw [← add_div]
  congr 1
  have hsplit : (∑ᶠ w : FinitePlace K, Real.posLog (w x)) =
      (∑ w ∈ liftFinitePlaces k K S, Real.posLog (w x)) +
        ∑ᶠ w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ, Real.posLog (w x) := by
    have hfin : (Set.univ ∩ Function.support fun w : FinitePlace K ↦ Real.posLog (w x)).Finite :=
      (finite_support_posLog_finitePlace x).subset Set.inter_subset_right
    have hs := finsum_mem_add_sdiff' (f := fun w : FinitePlace K ↦ Real.posLog (w x))
      (Set.subset_univ (liftFinitePlaces k K S : Set (FinitePlace K))) hfin
    rw [finsum_mem_univ, finsum_mem_coe_finset, ← Set.compl_eq_univ_sdiff] at hs
    exact hs.symm
  rw [hsplit]
  ring

/-- `countingFunc` is invariant under finite field extensions `L / K`. -/
theorem countingFunc_algebraMap {L : Type*} [Field L] [NumberField L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (S : Finset (FinitePlace k)) (x : K) :
    countingFunc k S (algebraMap K L x) = countingFunc k S x := by
  classical
  rw [countingFunc_def, countingFunc_def, finsum_mem_def, finsum_mem_def]
  have hfinL := finite_support_counting_term k S (algebraMap K L x)
  have hfinK := finite_support_counting_term k S x
  let fL : FinitePlace L → ℝ :=
    (liftFinitePlaces k L S : Set (FinitePlace L))ᶜ.indicator
      fun u ↦ Real.posLog (u (algebraMap K L x))
  let fK : FinitePlace K → ℝ :=
    (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ.indicator fun w ↦ Real.posLog (w x)
  let proj : FinitePlace L → FinitePlace K := fun u ↦
    FinitePlace.mk (u.maximalIdeal.under (𝓞 K))
  let fiber (w : FinitePlace K) : Finset (FinitePlace L) :=
    (FinitePlace.finite_placesOver (F := L) w).toFinset
  have hproj_mem : ∀ u : FinitePlace L, u ∈ fiber (proj u) := by
    intro u
    rw [Set.Finite.mem_toFinset, FinitePlace.mem_placesOver]
    change u.maximalIdeal.asIdeal.LiesOver (proj u).maximalIdeal.asIdeal
    rw [FinitePlace.maximalIdeal_mk]
    exact HeightOneSpectrum.liesOver_under (𝓞 K) (𝓞 L) u.maximalIdeal
  have hproj_eq : ∀ u w, u ∈ fiber w ↔ proj u = w := by
    intro u w
    constructor
    · intro huw
      have huw' : FinitePlace.LiesOver u w := by
        simpa only [fiber, Set.Finite.mem_toFinset, FinitePlace.mem_placesOver] using huw
      have : u.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := huw'
      have hunder : u.maximalIdeal.under (𝓞 K) = w.maximalIdeal := by
        ext1; exact Ideal.LiesOver.over.symm
      rw [← w.mk_maximalIdeal]
      exact congrArg FinitePlace.mk hunder
    · rintro rfl
      exact hproj_mem u
  have hfiber (w : FinitePlace K) :
      (∑ u ∈ fiber w, fL u) = (Module.finrank K L : ℝ) * fK w := by
    have hmem : ∀ u ∈ fiber w, (u ∈ liftFinitePlaces k L S ↔ w ∈ liftFinitePlaces k K S) := by
      intro u hu
      have huw : FinitePlace.LiesOver u w := by
        simpa only [fiber, Set.Finite.mem_toFinset, FinitePlace.mem_placesOver] using hu
      rw [← liftFinitePlaces_tower (k := k) (K := K) (L := L) S]
      constructor
      · intro huL
        obtain ⟨w', hw'S, huw'⟩ := mem_liftFinitePlaces.mp huL
        have heq : w' = w := by
          have : u.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := huw
          have : u.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := huw'
          have h1 : w.maximalIdeal.asIdeal = u.maximalIdeal.asIdeal.under (𝓞 K) :=
            Ideal.LiesOver.over
          have h2 : w'.maximalIdeal.asIdeal = u.maximalIdeal.asIdeal.under (𝓞 K) :=
            Ideal.LiesOver.over
          have hmax : w'.maximalIdeal = w.maximalIdeal := HeightOneSpectrum.ext (h2.trans h1.symm)
          rw [← w'.mk_maximalIdeal, ← w.mk_maximalIdeal, hmax]
        rwa [← heq]
      · intro hwS
        exact mem_liftFinitePlaces.mpr ⟨w, hwS, huw⟩
    by_cases hwS : w ∈ liftFinitePlaces k K S
    · have hwSc : w ∉ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ :=
        fun h ↦ h (Finset.mem_coe.mpr hwS)
      dsimp only [fK]
      rw [Set.indicator_of_notMem hwSc, mul_zero]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huSc : u ∉ (liftFinitePlaces k L S : Set (FinitePlace L))ᶜ :=
        fun h ↦ h (Finset.mem_coe.mpr ((hmem u hu).mpr hwS))
      dsimp only [fL]
      exact Set.indicator_of_notMem huSc _
    · have hwSc : w ∈ (liftFinitePlaces k K S : Set (FinitePlace K))ᶜ :=
        Finset.mem_coe.not.mpr hwS
      dsimp only [fK]
      rw [Set.indicator_of_mem hwSc]
      have hsum : (∑ u ∈ fiber w, fL u) =
          ∑ u ∈ fiber w, (u.localDegree K : ℝ) * Real.posLog (w x) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hnot : u ∉ liftFinitePlaces k L S := fun h ↦ hwS ((hmem u hu).mp h)
        have huSc : u ∈ (liftFinitePlaces k L S : Set (FinitePlace L))ᶜ :=
          Finset.mem_coe.not.mpr hnot
        have : FinitePlace.LiesOver u w := by
          simpa only [fiber, Set.Finite.mem_toFinset, FinitePlace.mem_placesOver] using hu
        dsimp only [fL]
        rw [Set.indicator_of_mem huSc, FinitePlace.apply_algebraMap u w x, Real.posLog_pow]
      have hdeg : ∑ u ∈ fiber w, u.localDegree K = Module.finrank K L := by
        let _ : Fintype (FinitePlace.placesOver L w) := Fintype.ofFinite _
        have hfinset : fiber w = (FinitePlace.placesOver L w).toFinset := by
          ext u; simp [fiber]
        rw [hfinset]
        exact FinitePlace.sum_localDegree w
      rw [hsum, ← Finset.sum_mul, ← Nat.cast_sum, hdeg]
  let T : Finset (FinitePlace K) := hfinK.toFinset ∪ hfinL.toFinset.image proj
  let U : Finset (FinitePlace L) := T.biUnion fiber
  have hsumL : (∑ᶠ u : FinitePlace L, fL u) = ∑ u ∈ U, fL u := by
    refine finsum_eq_sum_of_support_subset _ fun u hu ↦ ?_
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨proj u, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hfinL.mem_toFinset.mpr hu)),
      hproj_mem u⟩
  have hsumK : (∑ᶠ w : FinitePlace K, fK w) = ∑ w ∈ T, fK w :=
    finsum_eq_sum_of_support_subset _ fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hfinK.mem_toFinset.mpr hw))
  have hU_sum : ∑ u ∈ U, fL u = ∑ w ∈ T, ∑ u ∈ fiber w, fL u := by
    refine Finset.sum_biUnion fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    rw [hproj_eq] at hu₁ hu₂
    exact hne (hu₁.symm.trans hu₂)
  change (∑ᶠ u : FinitePlace L, fL u) / (Module.finrank ℚ L : ℝ) =
    (∑ᶠ w : FinitePlace K, fK w) / (Module.finrank ℚ K : ℝ)
  rw [hsumL, hsumK, hU_sum]
  simp_rw [hfiber]
  rw [← Finset.mul_sum, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul,
    mul_comm (Module.finrank ℚ K : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

/-- `proximityFunc` is invariant under finite field extensions `L / K`. -/
theorem proximityFunc_algebraMap {L : Type*} [Field L] [NumberField L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (S : Finset (FinitePlace k)) (x : K) :
    proximityFunc k S (algebraMap K L x) = proximityFunc k S x := by
  have hfmtL := proximityFunc_add_countingFunc_eq_absLogHeight₁ k S (algebraMap K L x)
  have hfmtK := proximityFunc_add_countingFunc_eq_absLogHeight₁ k S x
  have hcnt := countingFunc_algebraMap k S x (L := L)
  have hht := absLogHeight₁_map (algebraMap K L) x
  linarith

end NevanlinnaFuncs

/-! ### Affine value-distribution functions and relative discriminant on `AlgebraicClosure k` -/

section AlgebraicClosureFuncs

variable (k : Type*) [Field k] [NumberField k]

private lemma isAlgebraic_rat_algebraicClosure (α : AlgebraicClosure k) : IsAlgebraic ℚ α := by
  have : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  exact Algebra.IsAlgebraic.isAlgebraic α

private instance instFiniteDimensionalAdjoinSimple (α : AlgebraicClosure k) :
    FiniteDimensional k k⟮α⟯ :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)

private instance instNumberFieldAdjoinSimple (α : AlgebraicClosure k) : NumberField k⟮α⟯ :=
  have : FiniteDimensional ℚ k⟮α⟯ := Module.Finite.trans (R := ℚ) k k⟮α⟯
  ⟨⟩

/-- Affine proximity function `m_S(b, α) := m_{k(α), S}((α - b)⁻¹)` for `b : k` and
`α : AlgebraicClosure k`. -/
noncomputable def absProximityFunc (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) : ℝ :=
  let _ : NumberField k⟮α⟯ := instNumberFieldAdjoinSimple k α
  proximityFunc k S ((IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b)⁻¹)

/-- Affine counting function `N_S(b, α) := N_{k(α), S}((α - b)⁻¹)` for `b : k` and
`α : AlgebraicClosure k`. -/
noncomputable def absCountingFunc (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) : ℝ :=
  let _ : NumberField k⟮α⟯ := instNumberFieldAdjoinSimple k α
  countingFunc k S ((IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b)⁻¹)

/-- Affine truncated counting function `N_S^{(1)}(b, α) := N_{k(α), S}^{(1)}((α - b)⁻¹)` for
`b : k` and `α : AlgebraicClosure k`. -/
noncomputable def absTruncatedCountingFunc (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) : ℝ :=
  let _ : NumberField k⟮α⟯ := instNumberFieldAdjoinSimple k α
  truncatedCountingFunc k S ((IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b)⁻¹)

/-- Unfolding identity for `PaperLib.NumberField.absProximityFunc` over a given `NumberField k⟮α⟯`
instance. -/
theorem absProximityFunc_eq (S : Finset (FinitePlace k)) (b : k) (α : AlgebraicClosure k)
    [h : NumberField k⟮α⟯] :
    absProximityFunc k S b α =
      proximityFunc k S ((IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b)⁻¹) := by
  have : h = instNumberFieldAdjoinSimple k α := Subsingleton.elim _ _
  subst this
  rw [absProximityFunc]

/-- Unfolding identity for `PaperLib.NumberField.absCountingFunc` over a given `NumberField k⟮α⟯`
instance. -/
theorem absCountingFunc_eq (S : Finset (FinitePlace k)) (b : k) (α : AlgebraicClosure k)
    [h : NumberField k⟮α⟯] :
    absCountingFunc k S b α =
      countingFunc k S ((IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b)⁻¹) := by
  have : h = instNumberFieldAdjoinSimple k α := Subsingleton.elim _ _
  subst this
  rw [absCountingFunc]

/-- Unfolding identity for `PaperLib.NumberField.absTruncatedCountingFunc` over a given
`NumberField k⟮α⟯` instance. -/
theorem absTruncatedCountingFunc_eq (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) [h : NumberField k⟮α⟯] :
    absTruncatedCountingFunc k S b α =
      truncatedCountingFunc k S
        ((IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b)⁻¹) := by
  have : h = instNumberFieldAdjoinSimple k α := Subsingleton.elim _ _
  subst this
  rw [absTruncatedCountingFunc]

/-- `absProximityFunc` is nonnegative. -/
theorem absProximityFunc_nonneg (S : Finset (FinitePlace k)) (b : k) (α : AlgebraicClosure k) :
    0 ≤ absProximityFunc k S b α :=
  proximityFunc_nonneg k S _

/-- `absCountingFunc` is nonnegative. -/
theorem absCountingFunc_nonneg (S : Finset (FinitePlace k)) (b : k) (α : AlgebraicClosure k) :
    0 ≤ absCountingFunc k S b α :=
  countingFunc_nonneg k S _

/-- `absTruncatedCountingFunc` is nonnegative. -/
theorem absTruncatedCountingFunc_nonneg (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) :
    0 ≤ absTruncatedCountingFunc k S b α :=
  truncatedCountingFunc_nonneg k S _

/-- `absTruncatedCountingFunc ≤ absCountingFunc`. -/
theorem absTruncatedCountingFunc_le_absCountingFunc (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) :
    absTruncatedCountingFunc k S b α ≤ absCountingFunc k S b α :=
  truncatedCountingFunc_le_countingFunc k S _

private lemma absLogHeight₁_adjoinSimple_sub_inv (b : k) (α : AlgebraicClosure k) :
    absLogHeight₁ ((IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b)⁻¹) =
      absLogHeight₁ (α - algebraMap k (AlgebraicClosure k) b) := by
  rw [absLogHeight₁_inv]
  have hmap : algebraMap k⟮α⟯ (AlgebraicClosure k)
      (IntermediateField.AdjoinSimple.gen k α - algebraMap k k⟮α⟯ b) =
      α - algebraMap k (AlgebraicClosure k) b := by
    simp
  rw [← hmap, absLogHeight₁_map]

/-- First Main Theorem for the affine functions on `AlgebraicClosure k`:
`m_S(b, α) + N_S(b, α) = h(α - b)`. -/
theorem absProximityFunc_add_absCountingFunc_eq_sub (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) :
    absProximityFunc k S b α + absCountingFunc k S b α =
      absLogHeight₁ (α - algebraMap k (AlgebraicClosure k) b) := by
  rw [absProximityFunc_eq, absCountingFunc_eq,
    proximityFunc_add_countingFunc_eq_absLogHeight₁,
    absLogHeight₁_adjoinSimple_sub_inv]

/-- Equivalence inequality: for any `b : k` and `α : AlgebraicClosure k`,
`h(α) ≤ m_S(b, α) + N_S(b, α) + h(b) + log 2`. -/
theorem absLogHeight₁_le_absProximityFunc_add_absCountingFunc (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) :
    absLogHeight₁ α ≤
      absProximityFunc k S b α + absCountingFunc k S b α +
        absLogHeight₁ b + Real.log 2 := by
  have hadd : α = (α - algebraMap k (AlgebraicClosure k) b) +
      algebraMap k (AlgebraicClosure k) b := by ring
  have h1 : absLogHeight₁ α ≤
      Real.log 2 + absLogHeight₁ (α - algebraMap k (AlgebraicClosure k) b) +
        absLogHeight₁ (algebraMap k (AlgebraicClosure k) b) := by
    conv_lhs => rw [hadd]
    exact absLogHeight₁_add_le (isAlgebraic_rat_algebraicClosure k _)
      (isAlgebraic_rat_algebraicClosure k _)
  rw [absLogHeight₁_map, ← absProximityFunc_add_absCountingFunc_eq_sub k S b α] at h1
  linarith

/-- Reverse triangle inequality: for any `b : k` and `α : AlgebraicClosure k`,
`m_S(b, α) + N_S(b, α) ≤ h(α) + h(b) + log 2`. -/
theorem absProximityFunc_add_absCountingFunc_le (S : Finset (FinitePlace k)) (b : k)
    (α : AlgebraicClosure k) :
    absProximityFunc k S b α + absCountingFunc k S b α ≤
      absLogHeight₁ α + absLogHeight₁ b + Real.log 2 := by
  rw [absProximityFunc_add_absCountingFunc_eq_sub]
  have h1 := absLogHeight₁_sub_le (isAlgebraic_rat_algebraicClosure k α)
    (isAlgebraic_rat_algebraicClosure k (algebraMap k (AlgebraicClosure k) b))
  rw [absLogHeight₁_map] at h1
  linarith

/-- The **relative logarithmic discriminant** `d_k(α) := log rd(k(α) / k)` of an element
`α : AlgebraicClosure k` over `k`. -/
noncomputable def relLogDiscr (α : AlgebraicClosure k) : ℝ :=
  let _ : NumberField k⟮α⟯ := instNumberFieldAdjoinSimple k α
  Real.log (NumberField.relRootDiscr k k⟮α⟯)

/-- Unfolding identity for `PaperLib.NumberField.relLogDiscr` over a given `NumberField k⟮α⟯`
instance. -/
theorem relLogDiscr_def (α : AlgebraicClosure k) [h : NumberField k⟮α⟯] :
    relLogDiscr k α = Real.log (NumberField.relRootDiscr k k⟮α⟯) := by
  have : h = instNumberFieldAdjoinSimple k α := Subsingleton.elim _ _
  subst this
  rw [relLogDiscr]

/-- `relLogDiscr` is always nonnegative. -/
theorem relLogDiscr_nonneg (α : AlgebraicClosure k) : 0 ≤ relLogDiscr k α :=
  Real.log_nonneg (one_le_relRootDiscr k k⟮α⟯)

/-- For elements in the base field `k`, `relLogDiscr` vanishes. -/
@[simp]
theorem relLogDiscr_algebraMap (x : k) :
    relLogDiscr k (algebraMap k (AlgebraicClosure k) x) = 0 := by
  rw [relLogDiscr_def]
  have hbot : k⟮algebraMap k (AlgebraicClosure k) x⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff]
    exact ⟨x, rfl⟩
  let e : k ≃ₐ[ℚ] k⟮algebraMap k (AlgebraicClosure k) x⟯ :=
    ((IntermediateField.botEquiv k (AlgebraicClosure k)).symm.trans
      (IntermediateField.equivOfEq hbot.symm)).restrictScalars ℚ
  have hrd_eq : rootDiscr k⟮algebraMap k (AlgebraicClosure k) x⟯ = rootDiscr k :=
    (rootDiscr_eq_of_algEquiv e).symm
  have hmul := rootDiscr_eq_mul_relRootDiscr k k⟮algebraMap k (AlgebraicClosure k) x⟯
  rw [hrd_eq] at hmul
  have hrd_one : relRootDiscr k k⟮algebraMap k (AlgebraicClosure k) x⟯ = 1 :=
    mul_left_cancel₀ (rootDiscr_pos k).ne' (by simpa [mul_one] using hmul.symm)
  rw [hrd_one, Real.log_one]

end AlgebraicClosureFuncs

end PaperLib.NumberField

end
