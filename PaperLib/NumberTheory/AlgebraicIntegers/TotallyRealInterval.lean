module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import PaperLib.NumberTheory.AlgebraicIntegers.JoukowskyWeil
import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Totally Real Conjugate Intervals, Julia Robinson Numbers, and Degree-Bounded Composita

This module develops three reusable components of algebraic number theory for totally real fields:

1. **Totally real conjugate intervals and Julia Robinson numbers**: given a subset `X` of a field
   `K`, `NumberField.totallyBetweenSet X t` collects the elements `x ∈ X` satisfying `0 < σ x < t`
   for every real embedding `σ : K →+* ℝ`, and `NumberField.jrNumber X : EReal` records the infimum
   of thresholds `t : ℝ` at which `totallyBetweenSet X t` is infinite (with `⊤` for `∞`). We prove
   monotonicity under set inclusion and field embeddings, attainment properties
   (`NumberField.IsJRNumberAttained`), and left-approximation by rational thresholds
   (`NumberField.exists_rat_pos_finite_and_le_ncard_totallyBetweenSet`).
2. **Kronecker's theorem on `[-2, 2]` and `(0, 4)`**: combining the Joukowsky--Weil lift
   (`Polynomial.weilLiftPoly`) with Kronecker's theorem on unit-disk polynomials
   (`PaperLib.Polynomial.IsKronecker`), we show that every totally real algebraic integer with
   all real conjugates in `[-2, 2]` maps under every complex embedding to `ζ + ζ⁻¹` for a
   primitive root of unity `ζ`, deduce the shifted `(0, 4)` characterization with full
   Galois-conjugate cosines `2 + 2 * Real.cos (2 * Real.pi * j / n)`, prove finiteness of
   `totallyBetweenSet X t` for all `t < 4`, establish the universal lower bound `4 ≤ jrNumber X`,
   prove attainment `jrNumber = 4` whenever infinitely many cyclotomic traces occur, and provide
   concrete witnesses for `ℚ` (`jrNumber = ⊤`, unattained) and
   `NumberField.maximalRealSubfield (AlgebraicClosure ℚ)` (`jrNumber = 4`, attained).
3. **Degree-bounded composita and totally real square roots**: we define
   `Subfield.compositumDegreeLe F d` as the supremum of all finite intermediate extensions of `F` of
   degree at most `d`, prove closure under square roots
   (`Subfield.mem_compositumDegreeLe_of_sq_mem`), and prove that every totally nonnegative element
   of a totally real subfield `K₀` of an algebraically closed field admits a totally real square
   root inside `K₀.compositumDegreeLe 2`.

## Main declarations

- `NumberField.totallyBetweenSet`, `NumberField.jrNumber`, `NumberField.IsJRNumberAttained`:
  totally real conjugate interval sets, Julia Robinson number in `EReal`, and attainment predicate,
  with complete `_def`, `_iff`, `@[simp]`, monotonicity, and field-embedding APIs.
- `NumberField.exists_rat_pos_finite_and_le_ncard_totallyBetweenSet`: rational left-approximation
  giving arbitrarily many elements of `𝒪_{K₀}` below a rational threshold where `𝒪_K` remains
  finite.
- `IsIntegral.exists_isPrimitiveRoot_add_inv_of_forall_mem_Icc_neg_two_two`,
  `IsIntegral.exists_isPrimitiveRoot_add_inv_add_two_of_forall_mem_Ioo_zero_four`: Kronecker's
  theorem on totally real algebraic integers in `[-2, 2]` and `(0, 4)`.
- `NumberField.finite_totallyBetweenSet_of_lt_four`,
  `NumberField.four_le_jrNumber_of_subset_ringOfIntegers`,
  `NumberField.jrNumber_eq_four_and_attained_of_infinite_cyclotomic_cos`: finiteness below `4`,
  the universal lower bound `4 ≤ jrNumber`, and attainment at `4` from infinitely many cyclotomic
  cosines.
- `NumberField.jrNumber_ringOfIntegers_rat`,
  `NumberField.not_isJRNumberAttained_ringOfIntegers_rat`,
  `NumberField.jrNumber_maximalRealSubfield_algebraicClosure_eq_four`: witnesses for `jrNumber = ⊤`
  (unattained) on `ℚ` and `jrNumber = 4` (attained) on the maximal totally real algebraic field.
- `Subfield.compositumDegreeLe`, `Subfield.le_compositumDegreeLe`,
  `Subfield.compositumDegreeLe_mono`, `Subfield.intermediateField_le_compositumDegreeLe`,
  `Subfield.mem_compositumDegreeLe_of_sq_mem`,
  `Subfield.mem_maximalRealSubfield_compositumDegreeLe_two_of_totallyNonneg`,
  `Subfield.exists_sq_eq_in_maximalRealSubfield_compositumDegreeLe_two`: degree-bounded compositum
  `F^{(d)}` and totally real square roots inside `K₀^{(2)}`.
-/

@[expose] public section

open Polynomial

/-! ### Totally Real Conjugate Intervals and Julia Robinson Numbers -/

namespace NumberField

section JRNumber

/-- The subset of `X` consisting of elements `x` whose images under all real embeddings
`σ : K →+* ℝ` lie strictly between `0` and `t`. -/
def totallyBetweenSet {K : Type*} [Field K] (X : Set K) (t : ℝ) : Set K :=
  {x ∈ X | ∀ σ : K →+* ℝ, 0 < σ x ∧ σ x < t}

/-- Definitional unfolding of `NumberField.totallyBetweenSet`. -/
theorem totallyBetweenSet_def {K : Type*} [Field K] (X : Set K) (t : ℝ) :
    totallyBetweenSet X t = {x ∈ X | ∀ σ : K →+* ℝ, 0 < σ x ∧ σ x < t} := rfl

/-- Membership characterization for `NumberField.totallyBetweenSet`. -/
@[simp]
theorem mem_totallyBetweenSet {K : Type*} [Field K] {X : Set K} {t : ℝ} {x : K} :
    x ∈ totallyBetweenSet X t ↔ x ∈ X ∧ ∀ σ : K →+* ℝ, 0 < σ x ∧ σ x < t := Iff.rfl

/-- Open-interval membership characterization for `NumberField.totallyBetweenSet`. -/
theorem totallyBetweenSet_iff {K : Type*} [Field K] {X : Set K} {t : ℝ} {x : K} :
    x ∈ totallyBetweenSet X t ↔ x ∈ X ∧ ∀ σ : K →+* ℝ, σ x ∈ Set.Ioo 0 t := Iff.rfl

/-- `NumberField.totallyBetweenSet` is monotone in its subset argument. -/
theorem totallyBetweenSet_mono_left {K : Type*} [Field K] {X Y : Set K} (hXY : X ⊆ Y) (t : ℝ) :
    totallyBetweenSet X t ⊆ totallyBetweenSet Y t :=
  fun _ hx ↦ ⟨hXY hx.1, hx.2⟩

/-- `NumberField.totallyBetweenSet` is monotone in its upper threshold `t`. -/
theorem totallyBetweenSet_mono_right {K : Type*} [Field K] (X : Set K) {s t : ℝ} (hst : s ≤ t) :
    totallyBetweenSet X s ⊆ totallyBetweenSet X t :=
  fun _ hx ↦ ⟨hx.1, fun σ ↦ ⟨(hx.2 σ).1, (hx.2 σ).2.trans_le hst⟩⟩

/-- When `K` admits at least one real embedding and `t ≤ 0`, `totallyBetweenSet X t` is empty. -/
theorem totallyBetweenSet_eq_empty_of_nonpos {K : Type*} [Field K] [Nonempty (K →+* ℝ)]
    (X : Set K) {t : ℝ} (ht : t ≤ 0) : totallyBetweenSet X t = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℝ)›
  have hσ := hx.2 σ
  linarith

/-- The Julia Robinson number of a subset `X` of a field `K`: the infimum in `EReal` of all
real thresholds `t` for which `NumberField.totallyBetweenSet X t` is infinite (`⊤` if finite for
every real `t`). -/
noncomputable def jrNumber {K : Type*} [Field K] (X : Set K) : EReal :=
  sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | (totallyBetweenSet X t).Infinite})

/-- Definitional unfolding of `NumberField.jrNumber`. -/
theorem jrNumber_def {K : Type*} [Field K] (X : Set K) :
    jrNumber X =
      sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | (totallyBetweenSet X t).Infinite}) := rfl

/-- The Julia Robinson number of `X` is attained if it equals a finite real threshold `t` at which
`NumberField.totallyBetweenSet X t` is infinite. -/
def IsJRNumberAttained {K : Type*} [Field K] (X : Set K) : Prop :=
  ∃ t : ℝ, jrNumber X = (t : EReal) ∧ (totallyBetweenSet X t).Infinite

/-- Definitional unfolding of `NumberField.IsJRNumberAttained`. -/
theorem isJRNumberAttained_def {K : Type*} [Field K] (X : Set K) :
    IsJRNumberAttained X =
      ∃ t : ℝ, jrNumber X = (t : EReal) ∧ (totallyBetweenSet X t).Infinite := rfl

/-- Characterization of `NumberField.IsJRNumberAttained`. -/
theorem isJRNumberAttained_iff {K : Type*} [Field K] (X : Set K) :
    IsJRNumberAttained X ↔
      ∃ t : ℝ, jrNumber X = (t : EReal) ∧ (totallyBetweenSet X t).Infinite := Iff.rfl

/-- `jrNumber X = ⊤` if and only if `totallyBetweenSet X t` is finite for every real `t`. -/
theorem jrNumber_eq_top_iff {K : Type*} [Field K] (X : Set K) :
    jrNumber X = ⊤ ↔ ∀ t : ℝ, (totallyBetweenSet X t).Finite := by
  constructor
  · intro htop t
    by_contra hinf
    have hle : jrNumber X ≤ (t : EReal) := sInf_le ⟨t, hinf, rfl⟩
    rw [htop] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top t)
  · intro hfin
    rw [jrNumber_def]
    have hempty : {t : ℝ | (totallyBetweenSet X t).Infinite} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ht (hfin t)
    simp [hempty]

/-- `NumberField.jrNumber` is antitone with respect to set inclusion. -/
theorem jrNumber_anti {K : Type*} [Field K] {X Y : Set K} (hXY : X ⊆ Y) :
    jrNumber Y ≤ jrNumber X := by
  refine sInf_le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ht.mono (totallyBetweenSet_mono_left hXY t), rfl⟩

/-- If `totallyBetweenSet X t` is infinite, then `jrNumber X ≤ t`. -/
theorem jrNumber_le_of_infinite {K : Type*} [Field K] {X : Set K} {t : ℝ}
    (h : (totallyBetweenSet X t).Infinite) : jrNumber X ≤ (t : EReal) :=
  sInf_le ⟨t, h, rfl⟩

/-- Every real threshold strictly below `jrNumber X` yields a finite `totallyBetweenSet`. -/
theorem finite_totallyBetweenSet_of_lt_jrNumber {K : Type*} [Field K] {X : Set K} {t : ℝ}
    (h : (t : EReal) < jrNumber X) : (totallyBetweenSet X t).Finite := by
  by_contra hinf
  exact not_le_of_gt h (jrNumber_le_of_infinite hinf)

/-- If `K` admits a real embedding, then `0 ≤ jrNumber X` for every subset `X ⊆ K`. -/
theorem jrNumber_nonneg {K : Type*} [Field K] [Nonempty (K →+* ℝ)] (X : Set K) :
    (0 : EReal) ≤ jrNumber X := by
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  by_contra hlt
  have hle : t ≤ 0 := by
    have ht0 : (t : EReal) < (0 : EReal) := lt_of_not_ge hlt
    exact (EReal.coe_lt_coe_iff.mp ht0).le
  change (totallyBetweenSet X t).Infinite at ht
  rw [totallyBetweenSet_eq_empty_of_nonpos X hle] at ht
  exact ht Set.finite_empty

/-- A ring homomorphism `f : K₀ →+* K` sending `X` into `Y` cannot increase the Julia Robinson
number: `jrNumber Y ≤ jrNumber X`. -/
theorem jrNumber_le_of_ringHom {K₀ K : Type*} [Field K₀] [Field K] (f : K₀ →+* K)
    {X : Set K₀} {Y : Set K} (hXY : f '' X ⊆ Y) :
    jrNumber Y ≤ jrNumber X := by
  refine sInf_le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨t, ?_, rfl⟩
  have hsub : f '' totallyBetweenSet X t ⊆ totallyBetweenSet Y t := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hXY ⟨x, hx.1, rfl⟩, fun σ ↦ ?_⟩
    simpa only [RingHom.comp_apply] using hx.2 (σ.comp f)
  exact (ht.image f.injective.injOn).mono hsub

/-- If `algebraMap K₀ K` maps `X` into `Y`, then `jrNumber Y ≤ jrNumber X`. -/
theorem jrNumber_le_of_algebraMap {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    {X : Set K₀} {Y : Set K} (hXY : algebraMap K₀ K '' X ⊆ Y) :
    jrNumber Y ≤ jrNumber X :=
  jrNumber_le_of_ringHom (algebraMap K₀ K) hXY

/-- The Julia Robinson number of the ring of integers is antitone under field extensions:
if `[Algebra K₀ K]`, then `jrNumber 𝒪_K ≤ jrNumber 𝒪_{K₀}`. -/
theorem jrNumber_ringOfIntegers_anti {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K] :
    jrNumber (Set.range (algebraMap (integralClosure ℤ K) K)) ≤
      jrNumber (Set.range (algebraMap (integralClosure ℤ K₀) K₀)) := by
  refine jrNumber_le_of_algebraMap ?_
  rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
  have hint : IsIntegral ℤ (algebraMap K₀ K (algebraMap (integralClosure ℤ K₀) K₀ y)) :=
    IsIntegral.map (IsScalarTower.toAlgHom ℤ K₀ K) y.2
  exact ⟨⟨_, hint⟩, rfl⟩

private lemma finite_real_conjugates {K₀ : Type*} [Field K₀] [CharZero K₀]
    [Algebra.IsAlgebraic ℚ K₀] (x : K₀) :
    {y : ℝ | ∃ σ : K₀ →+* ℝ, σ x = y}.Finite := by
  have hx : IsIntegral ℚ x := Algebra.IsAlgebraic.isAlgebraic x |>.isIntegral
  have hne : (minpoly ℚ x).map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr (minpoly.ne_zero hx)
  refine ((minpoly ℚ x).map (algebraMap ℚ ℝ)).roots.toFinset.finite_toSet.subset ?_
  rintro y ⟨σ, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Polynomial.eval_map, ← Polynomial.aeval_def]
  have hcomp : σ.comp (algebraMap ℚ K₀) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
  have hzero : Polynomial.aeval (σ x) (minpoly ℚ x) = σ (Polynomial.aeval x (minpoly ℚ x)) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]
  rw [hzero, minpoly.aeval, map_zero]

/-- **Left-approximation by rational thresholds**: suppose `K₀` is an algebraic extension of `ℚ`
and `K` is a field whose ring of integers has the same Julia Robinson number as `𝒪_{K₀}`, where
this common value is either `⊤` or attained on `𝒪_{K₀}`. Then for every `N : ℕ`, there exist
`a b : ℕ` with `0 < b` such that `totallyBetweenSet 𝒪_K (a / b)` is finite and
`N ≤ (totallyBetweenSet 𝒪_{K₀} (a / b)).ncard`. -/
theorem exists_rat_pos_finite_and_le_ncard_totallyBetweenSet
    {K₀ K : Type*} [Field K₀] [CharZero K₀] [Algebra.IsAlgebraic ℚ K₀] [Field K]
    (heq : jrNumber (Set.range (algebraMap (integralClosure ℤ K₀) K₀)) =
      jrNumber (Set.range (algebraMap (integralClosure ℤ K) K)))
    (hcase : jrNumber (Set.range (algebraMap (integralClosure ℤ K₀) K₀)) = ⊤ ∨
      IsJRNumberAttained (Set.range (algebraMap (integralClosure ℤ K₀) K₀)))
    (N : ℕ) :
    ∃ a b : ℕ, 0 < b ∧
      (totallyBetweenSet (Set.range (algebraMap (integralClosure ℤ K) K)) ((a : ℝ) / b)).Finite ∧
      N ≤ (totallyBetweenSet (Set.range (algebraMap (integralClosure ℤ K₀) K₀))
        ((a : ℝ) / b)).ncard := by
  classical
  set O₀ : Set K₀ := Set.range (algebraMap (integralClosure ℤ K₀) K₀)
  set O : Set K := Set.range (algebraMap (integralClosure ℤ K) K)
  rcases hcase with htop | ⟨r, hr_eq, hr_inf⟩
  · refine ⟨N + 1, 1, Nat.one_pos, ?_, ?_⟩
    · have htopK : jrNumber O = ⊤ := heq.symm.trans htop
      exact (jrNumber_eq_top_iff O).mp htopK _
    · have hfin0 : (totallyBetweenSet O₀ (((N + 1 : ℕ) : ℝ) / (1 : ℕ))).Finite :=
        (jrNumber_eq_top_iff O₀).mp htop _
      let f : Fin N → K₀ := fun k ↦ ((k.1 + 1 : ℕ) : K₀)
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        apply Fin.ext
        have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective hij
        omega
      have hf_sub : Set.range f ⊆ totallyBetweenSet O₀ (((N + 1 : ℕ) : ℝ) / (1 : ℕ)) := by
        rintro _ ⟨k, rfl⟩
        refine ⟨⟨((k.1 + 1 : ℕ) : integralClosure ℤ K₀), map_natCast _ _⟩, fun σ ↦ ?_⟩
        simp only [f, map_natCast, Nat.cast_one, div_one]
        exact ⟨by positivity, by exact_mod_cast Nat.succ_lt_succ k.2⟩
      have hcard : N = (Set.range f).ncard := by
        rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact hcard.le.trans (Set.ncard_le_ncard hf_sub hfin0)
  · have hO₀_inf : O₀.Infinite := by
      have hsub : Set.range (fun n : ℕ ↦ (n : K₀)) ⊆ O₀ := by
        rintro _ ⟨n, rfl⟩
        exact ⟨(n : integralClosure ℤ K₀), map_natCast _ _⟩
      exact (Set.infinite_range_of_injective Nat.cast_injective).mono hsub
    have hne_emb : Nonempty (K₀ →+* ℝ) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hfin_lt : (totallyBetweenSet O₀ (r - 1)).Finite := by
        refine finite_totallyBetweenSet_of_lt_jrNumber ?_
        rw [hr_eq, EReal.coe_lt_coe_iff]
        linarith
      have hfull : totallyBetweenSet O₀ (r - 1) = O₀ := by
        ext x
        simp only [mem_totallyBetweenSet, and_iff_left_iff_imp]
        intro _ σ
        exact (IsEmpty.false σ).elim
      rw [hfull] at hfin_lt
      exact hO₀_inf hfin_lt
    have hr_pos : 0 < r := by
      by_contra hle
      push Not at hle
      rw [totallyBetweenSet_eq_empty_of_nonpos O₀ hle] at hr_inf
      exact hr_inf Set.finite_empty
    obtain ⟨S, hS_sub, hS_card⟩ := hr_inf.exists_subset_card_eq N
    let U : Set ℝ := ⋃ x ∈ (S : Set K₀), {y : ℝ | ∃ σ : K₀ →+* ℝ, σ x = y}
    have hU_fin : U.Finite :=
      S.finite_toSet.biUnion fun x _ ↦ finite_real_conjugates x
    have hU_lt : ∀ y ∈ U, y < r := by
      rintro y hy
      rw [Set.mem_iUnion₂] at hy
      obtain ⟨x, hxS, σ, rfl⟩ := hy
      exact ((hS_sub hxS).2 σ).2
    let m : ℝ :=
      if hne : hU_fin.toFinset.Nonempty then max 0 (hU_fin.toFinset.max' hne) else 0
    have hm_nonneg : 0 ≤ m := by
      dsimp only [m]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hm_lt : m < r := by
      dsimp only [m]
      split_ifs with hne
      · refine max_lt hr_pos ?_
        exact hU_lt _ (hU_fin.mem_toFinset.mp (Finset.max'_mem _ hne))
      · exact hr_pos
    obtain ⟨q, hmq, hqr⟩ := exists_rat_btwn hm_lt
    have hq_pos : (0 : ℚ) < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hm_nonneg hmq
      exact_mod_cast this
    have hnum_nonneg : 0 ≤ q.num := by
      exact_mod_cast Rat.num_nonneg.mpr hq_pos.le
    have hq_eq : ((q.num.toNat : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
      rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg hnum_nonneg, ← Rat.cast_def]
    refine ⟨q.num.toNat, q.den, q.den_pos, ?_, ?_⟩
    · rw [hq_eq]
      refine finite_totallyBetweenSet_of_lt_jrNumber ?_
      rw [← heq, hr_eq, EReal.coe_lt_coe_iff]
      exact hqr
    · rw [hq_eq]
      have hfin0 : (totallyBetweenSet O₀ (q : ℝ)).Finite := by
        refine finite_totallyBetweenSet_of_lt_jrNumber ?_
        rw [hr_eq, EReal.coe_lt_coe_iff]
        exact hqr
      have hS_sub_q : (S : Set K₀) ⊆ totallyBetweenSet O₀ (q : ℝ) := by
        intro x hxS
        refine ⟨(hS_sub hxS).1, fun σ ↦ ⟨((hS_sub hxS).2 σ).1, ?_⟩⟩
        have hmemU : σ x ∈ U := Set.mem_iUnion₂.mpr ⟨x, hxS, σ, rfl⟩
        have hmemF : σ x ∈ hU_fin.toFinset := hU_fin.mem_toFinset.mpr hmemU
        have hle_m : σ x ≤ m := by
          dsimp only [m]
          split_ifs with hne
          · exact le_trans (Finset.le_max' _ _ hmemF) (le_max_right _ _)
          · exact (hne ⟨σ x, hmemF⟩).elim
        exact lt_of_le_of_lt hle_m hmq
      rw [← hS_card, ← Set.ncard_coe_finset S]
      exact Set.ncard_le_ncard hS_sub_q hfin0

end JRNumber

end NumberField

/-! ### Kronecker's Theorem on Totally Real Algebraic Integers in `[-2, 2]` and `(0, 4)` -/

section KroneckerTotallyReal

private lemma complex_exp_add_inv_eq_two_mul_cos (θ : ℝ) :
    Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

private lemma aeval_minpoly_of_isPrimitiveRoot_eq_add_inv {n : ℕ} (hn : 0 < n)
    {ζ ζ' : ℂ} (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n)
    {p : ℚ[X]} (hp : Polynomial.aeval (ζ + ζ⁻¹) p = 0) :
    Polynomial.aeval (ζ' + ζ'⁻¹) p = 0 := by
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have hintζ : IsIntegral ℚ ζ := (hζ.isIntegral hn).tower_top
  have hminζ : minpoly ℚ ζ = Polynomial.cyclotomic n ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hn)).symm
  have hminζ' : minpoly ℚ ζ' = Polynomial.cyclotomic n ℚ :=
    (hζ'.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hn)).symm
  let pb := IntermediateField.adjoin.powerBasis hintζ
  have hroot : Polynomial.aeval ζ' (minpoly ℚ pb.gen) = 0 := by
    have hgen : minpoly ℚ pb.gen = minpoly ℚ ζ := by
      rw [IntermediateField.adjoin.powerBasis_gen]
      exact (minpoly.algHom_eq (IntermediateField.val _) (IntermediateField.val _).injective _).symm
    rw [hgen, hminζ, ← hminζ']
    exact minpoly.aeval ℚ ζ'
  let g : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) →ₐ[ℚ] ℂ := pb.lift ζ' hroot
  have hgζ : g pb.gen = ζ' := pb.lift_gen ζ' hroot
  let y : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := pb.gen + pb.gen⁻¹
  have hy_val : (y : ℂ) = ζ + ζ⁻¹ := by
    simp [y, pb, IntermediateField.adjoin.powerBasis_gen]
  have hgy : g y = ζ' + ζ'⁻¹ := by
    simp [y, map_add, map_inv₀, hgζ]
  have hyp : Polynomial.aeval y p = 0 := by
    have hval_inj : Function.Injective (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)).val :=
      Subtype.val_injective
    apply hval_inj
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    simpa [hy_val] using hp
  rw [← hgy, Polynomial.aeval_algHom_apply, hyp, map_zero]

private lemma exists_isPrimitiveRoot_of_aeval_minpoly_add_inv {n : ℕ} (hn : 0 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℚ (ζ + ζ⁻¹)) = 0) :
    ∃ ζ' : ℂ, IsPrimitiveRoot ζ' n ∧ z = ζ' + ζ'⁻¹ := by
  have hintζ : IsIntegral ℚ ζ := (hζ.isIntegral hn).tower_top
  let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have : Module.Finite ℚ L := IntermediateField.adjoin.finiteDimensional hintζ
  let zL : L := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  let yL : L := zL + zL⁻¹
  have hyL_val : (yL : ℂ) = ζ + ζ⁻¹ := rfl
  have hmin_eq : minpoly ℚ yL = minpoly ℚ (ζ + ζ⁻¹) := by
    rw [← hyL_val]
    exact (minpoly.algHom_eq L.val L.val.injective yL).symm
  have hz_mem : z ∈ (minpoly ℚ yL).rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral yL)), hmin_eq]
    exact hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ yL] at hz_mem
  obtain ⟨ψ, hψ⟩ := hz_mem
  have hzL_prim : IsPrimitiveRoot zL n :=
    IsPrimitiveRoot.of_map_of_injective (f := L.val.toRingHom) hζ L.val.injective
  refine ⟨ψ zL, hzL_prim.map_of_injective ψ.injective, ?_⟩
  rw [← hψ]
  simp [yL, map_add, map_inv₀]

/-- **Kronecker's theorem on `[-2, 2]`**: let `K` be a totally real algebraic field over `ℚ` and
`α : K` an algebraic integer whose real conjugates all lie in `[-2, 2]`. Then under every complex
embedding `φ : K →+* ℂ`, `φ α = ζ + ζ⁻¹` for a primitive `n`-th root of unity `ζ : ℂ` (`n > 0`). -/
theorem IsIntegral.exists_isPrimitiveRoot_add_inv_of_forall_mem_Icc_neg_two_two
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField.IsTotallyReal K]
    {α : K} (hα : IsIntegral ℤ α) (hb : ∀ σ : K →+* ℝ, -2 ≤ σ α ∧ σ α ≤ 2)
    (φ : K →+* ℂ) :
    ∃ n : ℕ, 0 < n ∧ ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ φ α = ζ + ζ⁻¹ := by
  let h : ℤ[X] := minpoly ℤ α
  let g : ℕ := h.natDegree
  have hh_mon : h.Monic := minpoly.monic hα
  have hmin_map : minpoly ℚ α = h.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα
  have hh_real : h.IsRealWeilPolynomial 1 g := by
    rw [Polynomial.isRealWeilPolynomial_iff]
    refine ⟨Nat.one_pos, hh_mon, rfl, fun z hz ↦ ?_⟩
    have hz_rat : Polynomial.aeval z (minpoly ℚ α) = 0 := by
      rw [hmin_map, Polynomial.aeval_map_algebraMap]
      exact hz
    have hα_rat : IsIntegral ℚ α := Algebra.IsAlgebraic.isAlgebraic α |>.isIntegral
    have hz_mem : z ∈ (minpoly ℚ α).rootSet ℂ :=
      (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hα_rat)).mpr hz_rat
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ α] at hz_mem
    obtain ⟨ψ, rfl⟩ := hz_mem
    have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal ψ.toRingHom
    let σ : K →+* ℝ := hreal.embedding
    have hcoe : (σ α : ℂ) = ψ α := hreal.coe_embedding_apply α
    dsimp only
    rw [← hcoe, Complex.ofReal_im, Complex.ofReal_re]
    have ⟨hlo, hhi⟩ := hb σ
    exact ⟨rfl, by norm_num; nlinarith⟩
  have hf_weil : (Polynomial.weilLiftPoly 1 g h).IsWeilPolynomial 1 g :=
    hh_real.isWeilPolynomial_weilLiftPoly
  have hf_kron : PaperLib.Polynomial.IsKronecker (Polynomial.weilLiftPoly 1 g h) := by
    rw [PaperLib.Polynomial.isKronecker_def]
    refine ⟨hf_weil.isQReciprocalPoly.monic, fun z hz ↦ ?_⟩
    have hnorm := hf_weil.norm_eq_sqrt hz
    rw [Nat.cast_one, Real.sqrt_one] at hnorm
    exact hnorm.le
  let w : ℂ := φ α
  have hw_root : Polynomial.aeval w h = 0 := by
    have hcomp : φ.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    have hcomm : Polynomial.aeval (φ α) h = φ (Polynomial.aeval α h) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]
    rw [hcomm, minpoly.aeval, map_zero]
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (w ^ 2 - 4)
  let ζ : ℂ := (w + s) / 2
  have hζQ : ζ ^ 2 - w * ζ + 1 = 0 := by
    dsimp only [ζ]
    linear_combination -hs / 4
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by
    rw [h0] at hζQ
    norm_num at hζQ
  have hζw : ζ + ζ⁻¹ = w := by
    field_simp
    linear_combination hζQ
  have hζ_root : Polynomial.aeval ζ (Polynomial.weilLiftPoly 1 g h) = 0 := by
    rw [Polynomial.aeval_weilLiftPoly 1 g le_rfl hζ0]
    have hdiv : ζ + ((1 : ℕ) : ℂ) / ζ = w := by
      simpa only [Nat.cast_one, one_div] using hζw
    rw [hdiv, hw_root, mul_zero]
  obtain ⟨n, hn, hprim⟩ := hf_kron.isPrimitiveRoot_of_aeval_eq_zero hζ_root hζ0
  exact ⟨n, hn, ζ, hprim, hζw.symm⟩

/-- **Kronecker's theorem on `(0, 4)`**: let `K` be a totally real algebraic field over `ℚ` and
`α : K` an algebraic integer whose real conjugates all lie strictly in `(0, 4)`. Then for every
complex embedding `φ : K →+* ℂ`, there exist `n ≥ 3` and a primitive `n`-th root of unity `ζ : ℂ`
such that `φ α = ζ + ζ⁻¹ + 2`, and moreover every `2 + 2 * Real.cos (2 * Real.pi * j / n)` with
`Nat.Coprime j n` is a real conjugate `σ α` of `α`. -/
theorem IsIntegral.exists_isPrimitiveRoot_add_inv_add_two_of_forall_mem_Ioo_zero_four
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField.IsTotallyReal K]
    {α : K} (hα : IsIntegral ℤ α) (hb : ∀ σ : K →+* ℝ, 0 < σ α ∧ σ α < 4)
    (φ : K →+* ℂ) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ φ α = ζ + ζ⁻¹ + 2 ∧
      ∀ j : ℕ, Nat.Coprime j n →
        ∃ σ : K →+* ℝ, σ α = 2 + 2 * Real.cos (2 * Real.pi * j / n) := by
  have hsub_int : IsIntegral ℤ (α - 2) :=
    hα.sub (by rw [← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one)
  have hsub_b : ∀ σ : K →+* ℝ, -2 ≤ σ (α - 2) ∧ σ (α - 2) ≤ 2 := fun σ ↦ by
    rw [map_sub, map_ofNat]
    have ⟨hlo, hhi⟩ := hb σ
    constructor <;> linarith
  obtain ⟨n, hn, ζ, hζ, hφ_sub⟩ :=
    hsub_int.exists_isPrimitiveRoot_add_inv_of_forall_mem_Icc_neg_two_two hsub_b φ
  have hφ_eq : φ α = ζ + ζ⁻¹ + 2 := by
    rw [map_sub, map_ofNat] at hφ_sub
    linear_combination hφ_sub
  have hn3 : 3 ≤ n := by
    have hrealφ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
    let σ₀ : K →+* ℝ := hrealφ.embedding
    have hcoe₀ : (σ₀ α : ℂ) = φ α := hrealφ.coe_embedding_apply α
    have ⟨hlo₀, hhi₀⟩ := hb σ₀
    have hn1 : n ≠ 1 := by
      rintro rfl
      have hζ1 : ζ = 1 := by simpa using hζ.pow_eq_one
      rw [hζ1, inv_one] at hφ_eq
      have h4 : (σ₀ α : ℂ) = (4 : ℝ) := by rw [hcoe₀, hφ_eq]; norm_num
      have : σ₀ α = 4 := Complex.ofReal_injective h4
      linarith
    have hn2 : n ≠ 2 := by
      rintro rfl
      have hζneg1 : ζ = -1 := hζ.eq_neg_one_of_two_right
      rw [hζneg1] at hφ_eq
      have h0 : (σ₀ α : ℂ) = (0 : ℝ) := by rw [hcoe₀, hφ_eq]; norm_num
      have : σ₀ α = 0 := Complex.ofReal_injective h0
      linarith
    omega
  refine ⟨n, hn3, ζ, hζ, hφ_eq, fun j hj ↦ ?_⟩
  let ζ' : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (n : ℂ)))
  have hζ' : IsPrimitiveRoot ζ' n := Complex.isPrimitiveRoot_exp_of_coprime j n hn.ne' hj
  have hα_rat : IsIntegral ℚ (α - 2) := Algebra.IsAlgebraic.isAlgebraic (α - 2) |>.isIntegral
  have hp_root : Polynomial.aeval (ζ + ζ⁻¹) (minpoly ℚ (α - 2)) = 0 := by
    rw [← hφ_sub]
    have hcomp : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      minpoly.aeval, map_zero]
  have hroot' : Polynomial.aeval (ζ' + ζ'⁻¹) (minpoly ℚ (α - 2)) = 0 :=
    aeval_minpoly_of_isPrimitiveRoot_eq_add_inv hn hζ hζ' hp_root
  have hmem : ζ' + ζ'⁻¹ ∈ (minpoly ℚ (α - 2)).rootSet ℂ :=
    (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hα_rat)).mpr hroot'
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ (α - 2)] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  dsimp only at hψ
  have hrealψ := NumberField.IsTotallyReal.complexEmbedding_isReal ψ.toRingHom
  let σ : K →+* ℝ := hrealψ.embedding
  refine ⟨σ, ?_⟩
  have hcoe : (σ (α - 2) : ℂ) = ζ' + ζ'⁻¹ := by
    rw [hrealψ.coe_embedding_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ]
  have hθ : ζ' = Complex.exp (((2 * Real.pi * j / n : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ']
    congr 1
    push_cast
    ring
  rw [hθ, complex_exp_add_inv_eq_two_mul_cos] at hcoe
  have hreal_eq : σ (α - 2) = 2 * Real.cos (2 * Real.pi * j / n) :=
    Complex.ofReal_injective hcoe
  rw [map_sub, map_ofNat] at hreal_eq
  linarith

namespace NumberField

/-- **Finiteness below `4`**: for any totally real algebraic field `K / ℚ`, any subset `X` of its
ring of integers `𝒪_K`, and any real threshold `t < 4`, `NumberField.totallyBetweenSet X t` is
finite. -/
theorem finite_totallyBetweenSet_of_lt_four
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K]
    {X : Set K} (hX : X ⊆ Set.range (algebraMap (integralClosure ℤ K) K))
    {t : ℝ} (ht : t < 4) :
    (totallyBetweenSet X t).Finite := by
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) : K →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * Real.pi ^ 2 / (4 - t))
  let F : Finset (Σ n : ℕ, ℕ) := (Finset.range M).sigma fun n ↦ Finset.range n
  let evalPair : (Σ n : ℕ, ℕ) → ℂ := fun p ↦
    let ζ := Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) / (p.1 : ℂ)))
    ζ + ζ⁻¹ + 2
  have hsub : φ '' totallyBetweenSet X t ⊆ (F.image evalPair : Set ℂ) := by
    rintro _ ⟨α, hα_mem, rfl⟩
    obtain ⟨y, rfl⟩ := hX hα_mem.1
    set x : K := algebraMap (integralClosure ℤ K) K y
    have hx_int : IsIntegral ℤ x := y.2
    have hx_b : ∀ σ : K →+* ℝ, 0 < σ x ∧ σ x < 4 := fun σ ↦
      ⟨(hα_mem.2 σ).1, (hα_mem.2 σ).2.trans ht⟩
    obtain ⟨n, hn3, ζ, hζ, hφx, hconj⟩ :=
      hx_int.exists_isPrimitiveRoot_add_inv_add_two_of_forall_mem_Ioo_zero_four hx_b φ
    obtain ⟨σ, hσ⟩ := hconj 1 (Nat.coprime_one_left n)
    have hσ_lt : 2 + 2 * Real.cos (2 * Real.pi / n) < t := by
      have h1 : 2 * Real.pi * (1 : ℕ) / (n : ℝ) = 2 * Real.pi / (n : ℝ) := by simp
      rw [← h1, ← hσ]
      exact (hα_mem.2 σ).2
    have hcos : 1 - (2 * Real.pi / n) ^ 2 / 2 ≤ Real.cos (2 * Real.pi / n) :=
      Real.one_sub_sq_div_two_le_cos
    have h4t_pos : 0 < 4 - t := sub_pos.mpr ht
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbound1 : 4 - t < (2 * Real.pi / n) ^ 2 := by linarith
    have hbound2 : (4 - t) * (n : ℝ) ^ 2 < 4 * Real.pi ^ 2 := by
      have hsq : (2 * Real.pi / (n : ℝ)) ^ 2 = 4 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by ring
      rw [hsq] at hbound1
      exact (lt_div_iff₀ (sq_pos_of_pos hn_pos)).mp hbound1
    have hn_sq_lt : (n : ℝ) ^ 2 < 4 * Real.pi ^ 2 / (4 - t) :=
      (lt_div_iff₀ h4t_pos).mpr (by linarith)
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have hn_lt_M : n < M := by
      have : (n : ℝ) < (M : ℝ) := lt_of_le_of_lt hn_le_sq (lt_of_lt_of_le hn_sq_lt hM)
      exact_mod_cast this
    have hn0 : n ≠ 0 := by omega
    obtain ⟨i, hi_lt, _, hi_eq⟩ := (Complex.isPrimitiveRoot_iff ζ n hn0).mp hζ
    rw [Finset.coe_image]
    refine ⟨⟨n, i⟩, ?_, ?_⟩
    · simp only [F, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      exact ⟨hn_lt_M, hi_lt⟩
    · dsimp only [evalPair]
      rw [hi_eq, hφx]
  exact Set.Finite.of_finite_image ((F.image evalPair).finite_toSet.subset hsub) φ.injective.injOn

/-- **Universal lower bound**: for any totally real algebraic field `K / ℚ` and any subset `X` of
its ring of integers, `4 ≤ jrNumber X`. -/
theorem four_le_jrNumber_of_subset_ringOfIntegers
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K]
    {X : Set K} (hX : X ⊆ Set.range (algebraMap (integralClosure ℤ K) K)) :
    (4 : EReal) ≤ jrNumber X := by
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  by_contra hlt
  have hlt4 : t < 4 := by
    have h4 : ((4 : ℝ) : EReal) = (4 : EReal) := rfl
    rw [← h4] at hlt
    exact EReal.coe_lt_coe_iff.mp (lt_of_not_ge hlt)
  exact ht (finite_totallyBetweenSet_of_lt_four hX hlt4)

/-- **Attainment at `4` from infinitely many cyclotomic traces**: if `K` is a totally real
algebraic field over `ℚ` containing elements realizing `ζ + ζ⁻¹` for primitive `n`-th roots of
unity `ζ` across an infinite set `S : Set ℕ`, then `jrNumber 𝒪_K = 4` and this value is attained. -/
theorem jrNumber_eq_four_and_attained_of_infinite_cyclotomic_cos
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K]
    {S : Set ℕ} (hS : S.Infinite)
    (hcos : ∀ n ∈ S, 3 ≤ n →
      ∃ (x : K) (φ : K →+* ℂ) (ζ : ℂ), IsPrimitiveRoot ζ n ∧ φ x = ζ + ζ⁻¹) :
    jrNumber (Set.range (algebraMap (integralClosure ℤ K) K)) = 4 ∧
      IsJRNumberAttained (Set.range (algebraMap (integralClosure ℤ K) K)) := by
  classical
  set O : Set K := Set.range (algebraMap (integralClosure ℤ K) K)
  have hS3 : (S ∩ Set.Ici 3).Infinite := by
    have hdiff : S ∩ Set.Ici 3 = S \ {n : ℕ | n < 3} := by
      ext n; simp [Set.mem_Ici, not_lt]
    rw [hdiff]
    exact hS.sdiff (Set.finite_lt_nat 3)
  choose xOf φOf ζOf hprimOf hvalOf using
    fun n (hn : n ∈ S ∩ Set.Ici 3) ↦ hcos n hn.1 hn.2
  let f : ↥(S ∩ Set.Ici 3) → K := fun n ↦ xOf n.1 n.2 + 2
  have hf_mem : ∀ n : ↥(S ∩ Set.Ici 3), f n ∈ totallyBetweenSet O 4 := by
    intro n
    have hn3 : 3 ≤ n.1 := n.2.2
    have hn0 : 0 < n.1 := by omega
    have hζ : IsPrimitiveRoot (ζOf n.1 n.2) n.1 := hprimOf n.1 n.2
    have hφx : φOf n.1 n.2 (xOf n.1 n.2) = ζOf n.1 n.2 + (ζOf n.1 n.2)⁻¹ := hvalOf n.1 n.2
    have hx_int : IsIntegral ℤ (xOf n.1 n.2) := by
      have hζ_int : IsIntegral ℤ (ζOf n.1 n.2) := by
        refine ⟨X ^ n.1 - 1, Polynomial.monic_X_pow_sub_C 1 hn0.ne', ?_⟩
        simp [hζ.pow_eq_one]
      have hinv_eq : (ζOf n.1 n.2)⁻¹ = ζOf n.1 n.2 ^ (n.1 - 1) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ', Nat.sub_add_cancel hn0, hζ.pow_eq_one]
      have hsum_int : IsIntegral ℤ (φOf n.1 n.2 (xOf n.1 n.2)) := by
        rw [hφx, hinv_eq]
        exact hζ_int.add (hζ_int.pow _)
      obtain ⟨p, hp_mon, hp_eval⟩ := hsum_int
      refine ⟨p, hp_mon, ?_⟩
      apply (φOf n.1 n.2).injective
      have hcomp : (φOf n.1 n.2).comp (algebraMap ℤ K) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [map_zero, Polynomial.hom_eval₂, hcomp]
      exact hp_eval
    have h2_int : IsIntegral ℤ (2 : K) := by
      rw [← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one
    refine ⟨⟨⟨f n, hx_int.add h2_int⟩, rfl⟩, fun σ ↦ ?_⟩
    have hmin_eq : minpoly ℚ (xOf n.1 n.2) = minpoly ℚ (ζOf n.1 n.2 + (ζOf n.1 n.2)⁻¹) := by
      rw [← hφx]
      exact (minpoly.algHom_eq (φOf n.1 n.2).toRatAlgHom (φOf n.1 n.2).injective _).symm
    have hroot : Polynomial.aeval ((σ (xOf n.1 n.2) : ℝ) : ℂ)
        (minpoly ℚ (ζOf n.1 n.2 + (ζOf n.1 n.2)⁻¹)) = 0 := by
      rw [← hmin_eq]
      let ψ : K →+* ℂ := (algebraMap ℝ ℂ).comp σ
      have hcomp : ψ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
      have hval : ((σ (xOf n.1 n.2) : ℝ) : ℂ) = ψ (xOf n.1 n.2) := rfl
      rw [hval, Polynomial.aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
        minpoly.aeval, map_zero]
    obtain ⟨ζ', hζ', hσ_eq⟩ := exists_isPrimitiveRoot_of_aeval_minpoly_add_inv hn0 hζ hroot
    have hnorm : ‖ζ'‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ'.pow_eq_one hn0.ne'
    have hns : Complex.normSq ζ' = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hinv_conj : ζ'⁻¹ = starRingEnd ℂ ζ' := by
      rw [Complex.inv_def, hns, inv_one, Complex.ofReal_one, mul_one]
    have hadd_re : ζ' + ζ'⁻¹ = ((2 * ζ'.re : ℝ) : ℂ) := by
      rw [hinv_conj]
      apply Complex.ext <;> simp [two_mul]
    rw [hadd_re] at hσ_eq
    have hσx : σ (xOf n.1 n.2) = 2 * ζ'.re := Complex.ofReal_injective hσ_eq
    have him_ne : ζ'.im ≠ 0 := by
      intro him0
      have hre_sq : ζ'.re ^ 2 = 1 := by
        rw [Complex.normSq_apply, him0, mul_zero, add_zero, ← sq] at hns
        exact hns
      rcases sq_eq_one_iff.mp hre_sq with hre1 | hre_neg1
      · have hζ1 : ζ' = 1 := Complex.ext hre1 him0
        have hdvd : n.1 ∣ 1 := hζ'.dvd_of_pow_eq_one 1 (by rw [pow_one, hζ1])
        exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
      · have hζneg1 : ζ' = -1 := Complex.ext hre_neg1 (by simpa using him0)
        have hdvd : n.1 ∣ 2 := hζ'.dvd_of_pow_eq_one 2 (by rw [hζneg1]; norm_num)
        exact absurd (Nat.le_of_dvd Nat.two_pos hdvd) (by omega)
    have hre_sq_lt : ζ'.re ^ 2 < 1 := by
      rw [Complex.normSq_apply] at hns
      have him_pos : 0 < ζ'.im * ζ'.im := mul_self_pos.mpr him_ne
      nlinarith
    have hre_lo : -1 < ζ'.re := by nlinarith
    have hre_hi : ζ'.re < 1 := by nlinarith
    simp only [f, map_add, map_ofNat, hσx]
    constructor <;> linarith
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hxab : xOf a.1 a.2 = xOf b.1 b.2 := add_right_cancel hab
    have ha3 : 3 ≤ a.1 := a.2.2
    have ha0 : 0 < a.1 := by omega
    have hmin_eq : minpoly ℚ (xOf a.1 a.2) = minpoly ℚ (ζOf a.1 a.2 + (ζOf a.1 a.2)⁻¹) := by
      rw [← hvalOf a.1 a.2]
      exact (minpoly.algHom_eq (φOf a.1 a.2).toRatAlgHom (φOf a.1 a.2).injective _).symm
    have hroot : Polynomial.aeval (ζOf b.1 b.2 + (ζOf b.1 b.2)⁻¹)
        (minpoly ℚ (ζOf a.1 a.2 + (ζOf a.1 a.2)⁻¹)) = 0 := by
      rw [← hmin_eq, ← hvalOf b.1 b.2, ← hxab]
      have hcomp : (φOf b.1 b.2).comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
      rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
        minpoly.aeval, map_zero]
    obtain ⟨ζ', hζ', hsum_eq⟩ :=
      exists_isPrimitiveRoot_of_aeval_minpoly_add_inv ha0 (hprimOf a.1 a.2) hroot
    have hb3 : 3 ≤ b.1 := b.2.2
    have hζb0 : ζOf b.1 b.2 ≠ 0 := (hprimOf b.1 b.2).ne_zero (by omega)
    have hζ'0 : ζ' ≠ 0 := hζ'.ne_zero ha0.ne'
    have hprod : (ζOf b.1 b.2 - ζ') * (ζOf b.1 b.2 - ζ'⁻¹) = 0 := by
      have h1 : ζOf b.1 b.2 * (ζOf b.1 b.2 + (ζOf b.1 b.2)⁻¹) =
          ζOf b.1 b.2 * (ζ' + ζ'⁻¹) := congrArg (ζOf b.1 b.2 * ·) hsum_eq
      rw [mul_add, mul_inv_cancel₀ hζb0] at h1
      calc (ζOf b.1 b.2 - ζ') * (ζOf b.1 b.2 - ζ'⁻¹)
          = ζOf b.1 b.2 * ζOf b.1 b.2 + ζ' * ζ'⁻¹ - ζOf b.1 b.2 * (ζ' + ζ'⁻¹) := by ring
        _ = ζOf b.1 b.2 * ζOf b.1 b.2 + 1 - (ζOf b.1 b.2 * ζOf b.1 b.2 + 1) := by
            rw [mul_inv_cancel₀ hζ'0, h1]
        _ = 0 := sub_self _
    have hprim_ba : IsPrimitiveRoot (ζOf b.1 b.2) a.1 := by
      rcases mul_eq_zero.mp hprod with h1 | h2
      · rw [sub_eq_zero.mp h1]; exact hζ'
      · rw [sub_eq_zero.mp h2]; exact hζ'.inv
    exact Subtype.ext ((hprimOf b.1 b.2).unique hprim_ba).symm
  have hinf4 : (totallyBetweenSet O 4).Infinite := by
    have : Infinite ↥(S ∩ Set.Ici 3) := hS3.to_subtype
    exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)
  have hge4 : (4 : EReal) ≤ jrNumber O :=
    four_le_jrNumber_of_subset_ringOfIntegers Set.Subset.rfl
  have hle4 : jrNumber O ≤ (4 : EReal) := jrNumber_le_of_infinite hinf4
  have heq4 : jrNumber O = (4 : EReal) := le_antisymm hle4 hge4
  exact ⟨heq4, 4, heq4, hinf4⟩

/-- **Witness (`JR(ℤ) = ∞`)**: the Julia Robinson number of the ring of integers of `ℚ` is `⊤`. -/
theorem jrNumber_ringOfIntegers_rat :
    jrNumber (Set.range (algebraMap (integralClosure ℤ ℚ) ℚ)) = ⊤ := by
  rw [jrNumber_eq_top_iff]
  intro t
  obtain ⟨M, hM⟩ := exists_nat_ge t
  refine ((Finset.range M).image (fun n : ℕ ↦ (n : ℚ))).finite_toSet.subset ?_
  rintro x ⟨⟨y, rfl⟩, hσ⟩
  have hint : IsIntegral ℤ (algebraMap (integralClosure ℤ ℚ) ℚ y) := y.2
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hpos_lt := hσ (Rat.castHom ℝ)
  rw [← hk, eq_intCast, map_intCast] at hpos_lt
  have hk_pos : 0 < k := by exact_mod_cast hpos_lt.1
  have hk_lt_M : k.toNat < M := by
    have : (k.toNat : ℝ) < (M : ℝ) := by
      rw [← Int.cast_natCast k.toNat, Int.toNat_of_nonneg hk_pos.le]
      exact lt_of_lt_of_le hpos_lt.2 hM
    exact_mod_cast this
  rw [Finset.coe_image]
  refine ⟨k.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt_M), ?_⟩
  dsimp only
  rw [← hk, eq_intCast, ← Int.cast_natCast k.toNat, Int.toNat_of_nonneg hk_pos.le]

/-- **Negative witness**: the Julia Robinson number of the ring of integers of `ℚ` is not attained
at any finite real threshold. -/
theorem not_isJRNumberAttained_ringOfIntegers_rat :
    ¬ IsJRNumberAttained (Set.range (algebraMap (integralClosure ℤ ℚ) ℚ)) := by
  rintro ⟨t, ht, _⟩
  rw [jrNumber_ringOfIntegers_rat] at ht
  exact EReal.top_ne_coe t ht

/-- **Witness (`JR(𝒪_{ℚ^{tr}}) = 4`, attained)**: the ring of integers of the maximal totally real
algebraic subfield `NumberField.maximalRealSubfield (AlgebraicClosure ℚ)` has Julia Robinson number
`4`, and this value is attained. -/
theorem jrNumber_maximalRealSubfield_algebraicClosure_eq_four :
    let Qtr := NumberField.maximalRealSubfield (AlgebraicClosure ℚ)
    jrNumber (Set.range (algebraMap (integralClosure ℤ Qtr) Qtr)) = 4 ∧
      IsJRNumberAttained (Set.range (algebraMap (integralClosure ℤ Qtr) Qtr)) := by
  intro Qtr
  have : Algebra.IsAlgebraic ℚ Qtr := ⟨fun x ↦ by
    obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x : AlgebraicClosure ℚ)
    refine ⟨p, hp0, ?_⟩
    apply Qtr.subtype.injective
    have hcomp : Qtr.subtype.comp (algebraMap ℚ Qtr) = algebraMap ℚ (AlgebraicClosure ℚ) :=
      RingHom.ext_rat _ _
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, ← Polynomial.aeval_def]
    exact hpx⟩
  refine jrNumber_eq_four_and_attained_of_infinite_cyclotomic_cos (Set.Ici_infinite 3) ?_
  intro n _ hn3
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
  have hw_mem : z + z⁻¹ ∈ Qtr := by
    rw [mem_maximalRealSubfield_iff]
    intro ψ
    have hψz : IsPrimitiveRoot (ψ z) n := hz.map_of_injective ψ.injective
    have hnorm : ‖ψ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hψz.pow_eq_one (by omega)
    have hns : Complex.normSq (ψ z) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hinv : (ψ z)⁻¹ = star (ψ z) := by
      rw [Complex.inv_def, hns, inv_one, Complex.ofReal_one, mul_one, RCLike.star_def]
    rw [map_add, map_inv₀, star_add, hinv, star_star, add_comm]
  let ψ : AlgebraicClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift (R := ℚ) (M := ℂ) : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  refine ⟨⟨z + z⁻¹, hw_mem⟩, ψ.comp Qtr.subtype, ψ z, hz.map_of_injective ψ.injective, ?_⟩
  simp only [RingHom.comp_apply, Subfield.coe_subtype, map_add, map_inv₀]

end NumberField

end KroneckerTotallyReal

/-! ### Degree-Bounded Composita and Square-Root Extensions -/

namespace Subfield

section CompositumDegreeLe

/-- The compositum inside `Ω` of all finite intermediate field extensions of `F` of degree at most
`d`. -/
def compositumDegreeLe {Ω : Type*} [Field Ω] (F : Subfield Ω) (d : ℕ) : Subfield Ω :=
  ⨆ (E : IntermediateField F Ω) (_ : Module.Finite F E ∧ Module.finrank F E ≤ d), E.toSubfield

/-- Definitional unfolding of `Subfield.compositumDegreeLe`. -/
theorem compositumDegreeLe_def {Ω : Type*} [Field Ω] (F : Subfield Ω) (d : ℕ) :
    F.compositumDegreeLe d =
      ⨆ (E : IntermediateField F Ω) (_ : Module.Finite F E ∧ Module.finrank F E ≤ d),
        E.toSubfield := rfl

/-- Any finite intermediate extension of `F` of degree at most `d` lies inside
`F.compositumDegreeLe d`. -/
theorem intermediateField_le_compositumDegreeLe {Ω : Type*} [Field Ω] {F : Subfield Ω} {d : ℕ}
    (E : IntermediateField F Ω) [hfin : Module.Finite F E] (hdeg : Module.finrank F E ≤ d) :
    E.toSubfield ≤ F.compositumDegreeLe d :=
  le_iSup₂ (f := fun (E : IntermediateField F Ω) (_ : Module.Finite F E ∧ Module.finrank F E ≤ d) ↦
    E.toSubfield) E ⟨hfin, hdeg⟩

/-- For `1 ≤ d`, the base subfield `F` is contained in `F.compositumDegreeLe d`. -/
theorem le_compositumDegreeLe {Ω : Type*} [Field Ω] (F : Subfield Ω) {d : ℕ} (hd : 1 ≤ d) :
    F ≤ F.compositumDegreeLe d := by
  have hbot : (⊥ : IntermediateField F Ω).toSubfield ≤ F.compositumDegreeLe d :=
    intermediateField_le_compositumDegreeLe (⊥ : IntermediateField F Ω)
      (by rw [IntermediateField.finrank_bot]; exact hd)
  intro x hx
  exact hbot (IntermediateField.algebraMap_mem (⊥ : IntermediateField F Ω) ⟨x, hx⟩)

/-- `Subfield.compositumDegreeLe` is monotone in the degree bound `d`. -/
theorem compositumDegreeLe_mono {Ω : Type*} [Field Ω] (F : Subfield Ω) {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : F.compositumDegreeLe d₁ ≤ F.compositumDegreeLe d₂ := by
  refine iSup₂_le fun E ⟨hfin, hdeg⟩ ↦ ?_
  exact intermediateField_le_compositumDegreeLe E (hdeg.trans h)

/-- Any element `α : Ω` whose square lies in `F` belongs to the quadratic compositum
`F.compositumDegreeLe 2`. -/
theorem mem_compositumDegreeLe_of_sq_mem {Ω : Type*} [Field Ω] {F : Subfield Ω} {α : Ω}
    (hα : α ^ 2 ∈ F) : α ∈ F.compositumDegreeLe 2 := by
  let P : F[X] := X ^ 2 - C ⟨α ^ 2, hα⟩
  have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C (⟨α ^ 2, hα⟩ : F) (n := 2) (by decide)
  have hP_eval : Polynomial.aeval α P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self _
  have hint : IsIntegral F α := ⟨P, hP_mon, hP_eval⟩
  let E : IntermediateField F Ω := IntermediateField.adjoin F ({α} : Set Ω)
  have hfin : Module.Finite F E := IntermediateField.adjoin.finiteDimensional hint
  have hdeg : Module.finrank F E ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    have hdvd : minpoly F α ∣ P := minpoly.dvd F α hP_eval
    refine (Polynomial.natDegree_le_of_dvd hdvd hP_mon.ne_zero).trans ?_
    exact (Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (⟨α ^ 2, hα⟩ : F))).le
  exact intermediateField_le_compositumDegreeLe E hdeg
    (IntermediateField.mem_adjoin_simple_self F α)

private lemma mem_maximalRealSubfield_iff_val_mem {Ω : Type*} [Field Ω] [CharZero Ω]
    [Algebra.IsAlgebraic ℚ Ω] (L : Subfield Ω) (x : L) :
    x ∈ NumberField.maximalRealSubfield L ↔ (x : Ω) ∈ NumberField.maximalRealSubfield Ω := by
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top L (K := ℚ) (A := Ω)
  constructor
  · intro hx φ
    simpa only [RingHom.comp_apply, Subfield.coe_subtype] using hx (φ.comp L.subtype)
  · intro hx ψ
    have hlift : (NumberField.ComplexEmbedding.lift Ω ψ) (x : Ω) = ψ x :=
      NumberField.ComplexEmbedding.lift_algebraMap_apply Ω ψ x
    rw [← hlift]
    exact hx (NumberField.ComplexEmbedding.lift Ω ψ)

/-- Every totally nonnegative element `a` of a totally real subfield `K₀` of an algebraically
closed field `Ω` admits a square root `r : Ω` lying in both `K₀.compositumDegreeLe 2` and
`NumberField.maximalRealSubfield Ω`. -/
theorem mem_maximalRealSubfield_compositumDegreeLe_two_of_totallyNonneg
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (K₀ : Subfield Ω) [NumberField.IsTotallyReal K₀]
    {a : K₀} (ha : ∀ σ : K₀ →+* ℝ, 0 ≤ σ a) :
    ∃ r : Ω, r ^ 2 = (a : Ω) ∧ r ∈ K₀.compositumDegreeLe 2 ∧
      r ∈ NumberField.maximalRealSubfield Ω := by
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (a : Ω)
  have hr_sq : r ^ 2 = (a : Ω) := by rw [sq, ← hr]
  refine ⟨r, hr_sq, mem_compositumDegreeLe_of_sq_mem (hr_sq.symm ▸ a.2), ?_⟩
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro φ
  have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp K₀.subtype)
  let σ : K₀ →+* ℝ := hreal.embedding
  have hsq : (φ r) ^ 2 = (σ a : ℂ) := by
    rw [← map_pow, hr_sq, hreal.coe_embedding_apply a]
    rfl
  have hre : (φ r).re ^ 2 - (φ r).im ^ 2 = σ a := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using this
  have him : 2 * (φ r).re * (φ r).im = 0 := by
    have := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at this
    linarith
  have hσ_nonneg : 0 ≤ σ a := ha σ
  have hφr_im : (φ r).im = 0 := by
    by_contra him_ne
    have hφr_re : (φ r).re = 0 := by
      rcases mul_eq_zero.mp him with h2re | h
      · exact (mul_eq_zero.mp h2re).resolve_left two_ne_zero
      · exact (him_ne h).elim
    rw [hφr_re, zero_pow two_ne_zero, zero_sub] at hre
    have hsq_pos : 0 < (φ r).im ^ 2 := sq_pos_of_ne_zero him_ne
    linarith
  rw [RCLike.star_def, Complex.conj_eq_iff_im]
  exact hφr_im

/-- Subfield-typed form of
`Subfield.mem_maximalRealSubfield_compositumDegreeLe_two_of_totallyNonneg` for an algebraically
closed algebraic extension `Ω / ℚ`: every totally nonnegative element `a : K₀` has a square root
directly inside `NumberField.maximalRealSubfield (K₀.compositumDegreeLe 2)`. -/
theorem exists_sq_eq_in_maximalRealSubfield_compositumDegreeLe_two
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    (K₀ : Subfield Ω) [NumberField.IsTotallyReal K₀]
    {a : K₀} (ha : ∀ σ : K₀ →+* ℝ, 0 ≤ σ a) :
    ∃ r : NumberField.maximalRealSubfield (K₀.compositumDegreeLe 2),
      ((r : K₀.compositumDegreeLe 2) : Ω) ^ 2 = (a : Ω) := by
  obtain ⟨r, hr_sq, hr_comp, hr_real⟩ :=
    mem_maximalRealSubfield_compositumDegreeLe_two_of_totallyNonneg K₀ ha
  refine ⟨⟨⟨r, hr_comp⟩, ?_⟩, hr_sq⟩
  exact (mem_maximalRealSubfield_iff_val_mem (K₀.compositumDegreeLe 2) ⟨r, hr_comp⟩).mpr hr_real

end CompositumDegreeLe

end Subfield
