/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra.IndicatorLp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Koopman Automorphisms of Measure-Preserving Measure-Algebra Automorphisms on `L^p` / `L^∞`

For a finite measure space `(X, μ)` and any `Φ : MeasurePreservingAlgebraAut μ`, this file
constructs the induced Koopman linear isometry equivalences
`Φ.koopmanLp p : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ` (`1 ≤ p ≤ ∞`) and
`Φ.koopmanLinfty : Lp ℝ ∞ μ ≃ₗᵢ[ℝ] Lp ℝ ∞ μ` directly from the action of `Φ` on indicator classes
in `MeasureAlgebra μ`, without requiring `StandardBorelSpace` or point realizations.

## Main Definitions

* `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp`: the Koopman linear isometry equivalence
  `Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ` (`1 ≤ p ≤ ∞`).
* `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty`: the Koopman linear isometry
  equivalence `Lp ℝ ∞ μ ≃ₗᵢ[ℝ] Lp ℝ ∞ μ`.

## Main Results

* `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_indicatorLp` and
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_indicatorLp`: action on indicator
  classes `a.indicatorLp p`.
* `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_one`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_mul`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_inv`: anti-functoriality (matching
  pullback multiplication `(Φ * Ψ) a = Ψ (Φ a)`).
* `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_linftyOne`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_smul_lp`: unital multiplicativity on
  `Lp ℝ ∞ μ`.
* `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_sup`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_inf`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_le_iff`: Banach-lattice automorphism
  properties.
* `MeasureTheory.MeasurePreservingAlgebraAut.integral_koopmanLp`,
  `MeasureTheory.MeasurePreservingAlgebraAut.integral_koopmanLinfty`: Bochner integral
  invariance.
* `MeasureTheory.MeasurePreservingAlgebraAut.linftyToLp_koopmanLinfty`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_of_measurePreservingAEAut`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLp_injective`,
  `MeasureTheory.MeasurePreservingAlgebraAut.koopmanLinfty_injective`: compatibility with
  `linftyToLp` and `Lp.compMeasurePreservingₗᵢ`, and faithfulness of the Koopman representation.

## References

* D. H. Fremlin, *Measure Theory, Vol. 3: Measure Algebras*, Torres Fremlin, 2004, Ch. 36.
* P. R. Halmos, *Measure Theory*, Springer GTM 18, Ch. VIII.
* V. I. Bogachev, *Measure Theory*, Vols. 1–2, Springer, 2007.
-/

open Set Filter Topology TopologicalSpace
open scoped ENNReal symmDiff

public section

namespace MeasureTheory

/-! ### Construction of Koopman automorphisms on `Lp ℝ p μ` (`1 ≤ p ≤ ∞`) -/

section KoopmanConstruction

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul
  Lp.simpleFunc.normedSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma coeFn_finset_sum_lp {ι : Type*} (p : ℝ≥0∞) (s : Finset ι)
    (f : ι → Lp ℝ p μ) :
    ((∑ i ∈ s, f i : Lp ℝ p μ) : X → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : X → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hs]

omit [IsFiniteMeasure μ] in
private lemma lintegral_finset_sum_helper {ι : Type*} (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum_eq, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih hf', Finset.sum_insert ha]

private noncomputable def koopmanSimpleFun (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    (s : SimpleFunc X ℝ) : Lp ℝ p μ :=
  ∑ c ∈ s.range, c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))).indicatorLp p

private lemma koopmanSimpleFun_eq_sum_partition {ι : Type*} [DecidableEq ι]
    (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) (s : SimpleFunc X ℝ)
    (I : Finset ι) (A : ι → Set X) (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hdisj : (I : Set ι).PairwiseDisjoint A) (hcov : (⋃ i ∈ I, A i) = univ)
    (v : ι → ℝ) (hval : ∀ i ∈ I, ∀ x ∈ A i, s x = v i) :
    koopmanSimpleFun Φ p s =
      ∑ i ∈ I, v i • (Φ (if hi : i ∈ I then
        MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)).indicatorLp p := by
  classical
  have hpart : ∀ c ∈ s.range,
      MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c) =
        (I.filter fun i ↦ v i = c).sup (fun i ↦
          if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥) := by
    intro c _
    have hunion : s ⁻¹' {c} = ⋃ i ∈ I.filter (fun i ↦ v i = c), A i := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, Finset.mem_filter]
      constructor
      · intro hsc
        have hx : x ∈ ⋃ i ∈ I, A i := hcov.symm ▸ trivial
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact ⟨i, ⟨hi, (hval i hi x hxi).symm.trans hsc⟩, hxi⟩
      · rintro ⟨i, ⟨hi, hvi⟩, hxi⟩
        exact (hval i hi x hxi).trans hvi
    have hsup_eq : ∀ (F : Finset ι) (hF : ∀ i ∈ F, i ∈ I),
        MeasureAlgebra.mk μ (⋃ i ∈ F, A i)
          (MeasurableSet.biUnion F.countable_toSet fun i hi ↦ hA i (hF i hi)) =
        F.sup (fun i ↦ if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _
        simp [MeasureAlgebra.mk_empty]
      | insert i F hiF ih =>
        intro hF
        have hiI : i ∈ I := hF i (Finset.mem_insert_self i F)
        have hF' : ∀ j ∈ F, j ∈ I := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
        rw [Finset.sup_insert, dite_eq_left hiI, ← ih hF', ← MeasureAlgebra.mk_union,
          MeasureAlgebra.mk_eq_mk_iff]
        have heq : (⋃ j ∈ insert i F, A j) = A i ∪ ⋃ j ∈ F, A j := by
          ext x; simp [Finset.mem_insert]
        rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty]
    rw [← hsup_eq (I.filter fun i ↦ v i = c) (fun i hi ↦ (Finset.mem_filter.mp hi).1),
      MeasureAlgebra.mk_eq_mk_iff, hunion, symmDiff_self, Set.bot_eq_empty, measure_empty]
  have hterm : ∀ c ∈ s.range,
      c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))).indicatorLp p =
        ∑ i ∈ I.filter (fun i ↦ v i = c),
          v i • (Φ (if hi : i ∈ I then
            MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)).indicatorLp p := by
    intro c hc
    rw [hpart c hc]
    have hmap_sup : Φ ((I.filter fun i ↦ v i = c).sup fun i ↦
        if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥) =
        (I.filter fun i ↦ v i = c).sup fun i ↦
          Φ (if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥) := by
      change Φ.toMeasureAlgebraHom ((I.filter fun i ↦ v i = c).sup fun i ↦
        if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥) =
        (I.filter fun i ↦ v i = c).sup fun i ↦
          Φ.toMeasureAlgebraHom (if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)
      exact Φ.toMeasureAlgebraHom.map_finset_sup _ _
    rw [hmap_sup]
    have hd : ((I.filter fun i ↦ v i = c : Finset ι) : Set ι).PairwiseDisjoint
        (fun i ↦ Φ (if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)) := by
      intro i hi j hj hij
      have hiI : i ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
      have hjI : j ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
      have h1 : (if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥) =
          MeasureAlgebra.mk μ (A i) (hA i hiI) := dite_eq_left hiI
      have h2 : (if hj : j ∈ I then MeasureAlgebra.mk μ (A j) (hA j hj) else ⊥) =
          MeasureAlgebra.mk μ (A j) (hA j hjI) := dite_eq_left hjI
      change Disjoint
        (Φ (if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥))
        (Φ (if hj : j ∈ I then MeasureAlgebra.mk μ (A j) (hA j hj) else ⊥))
      rw [h1, h2, disjoint_iff, ← Φ.map_inf, ← MeasureAlgebra.mk_inter]
      have hinter : A i ∩ A j = ∅ := (hdisj hiI hjI hij).inter_eq
      simp_rw [hinter]
      rw [MeasureAlgebra.mk_empty, Φ.map_bot]
    rw [MeasureAlgebra.indicatorLp_finset_sup_of_pairwiseDisjoint p _ _ hd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hzero : ∀ (i : ι) (hi : i ∈ I), v i ∉ s.range →
      (Φ (MeasureAlgebra.mk μ (A i) (hA i hi))).indicatorLp p = 0 := by
    intro i hi hnot
    have hAe : A i = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hxi
      exact hnot (by rw [← hval i hi x hxi]; exact SimpleFunc.mem_range_self s x)
    have hbot : MeasureAlgebra.mk μ (A i) (hA i hi) = ⊥ := by
      rw [MeasureAlgebra.mk_eq_bot_iff, hAe, measure_empty]
    rw [hbot, Φ.map_bot, MeasureAlgebra.indicatorLp_bot]
  calc koopmanSimpleFun Φ p s
      = ∑ c ∈ s.range, ∑ i ∈ I.filter (fun i ↦ v i = c),
          v i • (Φ (if hi : i ∈ I then
            MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)).indicatorLp p :=
        Finset.sum_congr rfl hterm
    _ = ∑ i ∈ I.filter (fun i ↦ v i ∈ s.range),
          v i • (Φ (if hi : i ∈ I then
            MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)).indicatorLp p := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := s.range)
          (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hfilt : (I.filter fun i ↦ v i ∈ s.range).filter (fun i ↦ v i = c) =
            I.filter (fun i ↦ v i = c) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hi, _⟩, hvc⟩; exact ⟨hi, hvc⟩
          · rintro ⟨hi, hvc⟩
            refine ⟨⟨hi, ?_⟩, hvc⟩
            rw [hvc]
            exact hc
        rw [hfilt]
    _ = ∑ i ∈ I,
          v i • (Φ (if hi : i ∈ I then
            MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)).indicatorLp p := by
        refine Finset.sum_subset (Finset.filter_subset _ I) fun i hiI hnot ↦ ?_
        have hnv : v i ∉ s.range := fun hv ↦ hnot (Finset.mem_filter.mpr ⟨hiI, hv⟩)
        have hdite : (if hi : i ∈ I then MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥) =
            MeasureAlgebra.mk μ (A i) (hA i hiI) := dite_eq_left hiI
        rw [hdite, hzero i hiI hnv, smul_zero]

private lemma koopmanSimpleFun_add (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    (s t : SimpleFunc X ℝ) :
    koopmanSimpleFun Φ p (s + t) = koopmanSimpleFun Φ p s + koopmanSimpleFun Φ p t := by
  classical
  let I := s.range ×ˢ t.range
  let A : ℝ × ℝ → Set X := fun cd ↦ s ⁻¹' {cd.1} ∩ t ⁻¹' {cd.2}
  have hA : ∀ cd ∈ I, MeasurableSet (A cd) := fun cd _ ↦
    (s.measurableSet_fiber cd.1).inter (t.measurableSet_fiber cd.2)
  have hdisj : (I : Set (ℝ × ℝ)).PairwiseDisjoint A := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hab (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hcov : (⋃ cd ∈ I, A cd) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, I, A, Finset.mem_product, mem_inter_iff,
      mem_preimage, mem_singleton_iff]
    exact ⟨(s x, t x), ⟨SimpleFunc.mem_range_self s x, SimpleFunc.mem_range_self t x⟩, rfl, rfl⟩
  rw [koopmanSimpleFun_eq_sum_partition Φ p (s + t) I A hA hdisj hcov (fun cd ↦ cd.1 + cd.2)
      (fun cd _ x ⟨hx1, hx2⟩ ↦ by
        have hsx : s x = cd.1 := hx1
        have htx : t x = cd.2 := hx2
        simp [hsx, htx]),
    koopmanSimpleFun_eq_sum_partition Φ p s I A hA hdisj hcov Prod.fst
      (fun cd _ x ⟨hx1, _⟩ ↦ hx1),
    koopmanSimpleFun_eq_sum_partition Φ p t I A hA hdisj hcov Prod.snd
      (fun cd _ x ⟨_, hx2⟩ ↦ hx2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun cd _ ↦ ?_
  rw [add_smul]

private lemma koopmanSimpleFun_smul (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    (r : ℝ) (s : SimpleFunc X ℝ) :
    koopmanSimpleFun Φ p (r • s) = r • koopmanSimpleFun Φ p s := by
  classical
  let I := s.range
  let A : ℝ → Set X := fun c ↦ s ⁻¹' {c}
  have hA : ∀ c ∈ I, MeasurableSet (A c) := fun c _ ↦ s.measurableSet_fiber c
  have hdisj : (I : Set ℝ).PairwiseDisjoint A := fun a _ b _ hab ↦
    Set.disjoint_left.mpr fun x ha hb ↦ hab (ha.symm.trans hb)
  have hcov : (⋃ c ∈ I, A c) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, I, A, mem_preimage, mem_singleton_iff]
    exact ⟨s x, SimpleFunc.mem_range_self s x, rfl⟩
  rw [koopmanSimpleFun_eq_sum_partition Φ p (r • s) I A hA hdisj hcov (fun c ↦ r * c)
      (fun c _ x hx ↦ by
        have hsx : s x = c := hx
        simp [hsx]),
    koopmanSimpleFun_eq_sum_partition Φ p s I A hA hdisj hcov id (fun c _ x hx ↦ hx),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [id_eq, mul_smul]

private lemma koopmanSimpleFun_mul_top (Φ : MeasurePreservingAlgebraAut μ) (s t : SimpleFunc X ℝ) :
    koopmanSimpleFun Φ ∞ (s * t) = koopmanSimpleFun Φ ∞ s • koopmanSimpleFun Φ ∞ t := by
  classical
  let I := s.range ×ˢ t.range
  let A : ℝ × ℝ → Set X := fun cd ↦ s ⁻¹' {cd.1} ∩ t ⁻¹' {cd.2}
  have hA : ∀ cd ∈ I, MeasurableSet (A cd) := fun cd _ ↦
    (s.measurableSet_fiber cd.1).inter (t.measurableSet_fiber cd.2)
  have hdisj : (I : Set (ℝ × ℝ)).PairwiseDisjoint A := fun a _ b _ hab ↦
    Set.disjoint_left.mpr fun x ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
      hab (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hcov : (⋃ cd ∈ I, A cd) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, I, A, Finset.mem_product, mem_inter_iff,
      mem_preimage, mem_singleton_iff]
    exact ⟨(s x, t x), ⟨SimpleFunc.mem_range_self s x, SimpleFunc.mem_range_self t x⟩, rfl, rfl⟩
  rw [koopmanSimpleFun_eq_sum_partition Φ ∞ (s * t) I A hA hdisj hcov (fun cd ↦ cd.1 * cd.2)
      (fun cd _ x ⟨hx1, hx2⟩ ↦ by
        have hsx : s x = cd.1 := hx1
        have htx : t x = cd.2 := hx2
        simp [hsx, htx]),
    koopmanSimpleFun_eq_sum_partition Φ ∞ s I A hA hdisj hcov Prod.fst
      (fun cd _ x ⟨hx1, _⟩ ↦ hx1),
    koopmanSimpleFun_eq_sum_partition Φ ∞ t I A hA hdisj hcov Prod.snd
      (fun cd _ x ⟨_, hx2⟩ ↦ hx2)]
  have hsum_smul : ∀ (F G : Finset (ℝ × ℝ)) (f g : ℝ × ℝ → Lp ℝ ∞ μ),
      (∑ a ∈ F, f a) • (∑ b ∈ G, g b) = ∑ a ∈ F, ∑ b ∈ G, f a • g b := by
    intro F G f g
    induction F using Finset.induction_on with
    | empty => simp [Lp.zero_smul]
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Lp.smul_add, ih, Finset.sum_insert ha]
      congr 1
      clear ha ih
      induction G using Finset.induction_on with
      | empty => simp [Lp.smul_zero]
      | insert b G hb ihG => rw [Finset.sum_insert hb, Lp.add_smul, ihG, Finset.sum_insert hb]
  rw [hsum_smul]
  refine Finset.sum_congr rfl fun cd hcd ↦ ?_
  rw [Finset.sum_eq_single cd]
  · apply Lp.ext
    filter_upwards [Lp.coeFn_smul (cd.1 * cd.2)
        ((Φ (if hi : cd ∈ I then MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞),
      Lp.coeFn_lpSMul (r := ∞)
        (cd.1 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞)
        (cd.2 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞),
      Lp.coeFn_smul cd.1 ((Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞),
      Lp.coeFn_smul cd.2 ((Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞),
      Lp.ext_iff.mp (MeasureAlgebra.indicatorLp_inf_eq_smul
        (Φ (if hi : cd ∈ I then MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥))
        (Φ (if hi : cd ∈ I then MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥))),
      Lp.coeFn_lpSMul (r := ∞)
        ((Φ (if hi : cd ∈ I then MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞)
        ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞)] with
        x h1 h2 h3 h4 h5 h6
    simp only [inf_idem] at h5
    have h1' : ((cd.1 * cd.2) • (Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x =
        (cd.1 * cd.2) * ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x := h1
    have h2' : ((cd.1 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞) •
        (cd.2 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞) : Lp ℝ ∞ μ) x =
        ((cd.1 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) *
        ((cd.2 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) := h2
    have h3' : (cd.1 • (Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x =
        cd.1 * ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x := h3
    have h4' : (cd.2 • (Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x =
        cd.2 * ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x := h4
    have h6' : ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ •
        (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x =
        ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x *
        ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x := h6
    rw [h1', h2', h3', h4']
    rw [h6'] at h5
    have hreassoc : cd.1 * ((Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x *
        (cd.2 * ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) =
        cd.1 * cd.2 * (((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x *
          ((Φ (if hi : cd ∈ I then
            MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) := by
      ring
    rw [hreassoc, ← h5]
  · intro cd' hcd' hne
    have hinf : Φ (if hi : cd ∈ I then MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥) ⊓
        Φ (if hi : cd' ∈ I then MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥) = ⊥ := by
      rw [dite_eq_left hcd, dite_eq_left hcd', ← Φ.map_inf, ← MeasureAlgebra.mk_inter]
      have hinter : A cd ∩ A cd' = ∅ := (hdisj hcd hcd' hne.symm).inter_eq
      simp_rw [hinter]
      rw [MeasureAlgebra.mk_empty, Φ.map_bot]
    have hprod0 : (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ •
        (Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ = 0 := by
      rw [← MeasureAlgebra.indicatorLp_inf_eq_smul, hinf, MeasureAlgebra.indicatorLp_bot]
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := ∞)
        (cd.1 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞)
        (cd'.2 • (Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞),
      Lp.coeFn_smul cd.1 ((Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞),
      Lp.coeFn_smul cd'.2 ((Φ (if hi : cd' ∈ I then
        MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞),
      Lp.coeFn_zero ℝ ∞ μ,
      Lp.ext_iff.mp hprod0,
      Lp.coeFn_lpSMul (r := ∞)
        ((Φ (if hi : cd ∈ I then MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞)
        ((Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞)] with
        x h1 h2 h3 h0 h5 h6
    have h0' : (0 : Lp ℝ ∞ μ) x = 0 := h0
    have h1' : ((cd.1 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞) •
        (cd'.2 • (Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞) : Lp ℝ ∞ μ) x =
        ((cd.1 • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) *
        ((cd'.2 • (Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) := h1
    have h2' : (cd.1 • (Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x =
        cd.1 * ((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x := h2
    have h3' : (cd'.2 • (Φ (if hi : cd' ∈ I then
        MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x =
        cd'.2 * ((Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x := h3
    have h5' : ((Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x *
        ((Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x = 0 := by
      have h6' : ((Φ (if hi : cd ∈ I then
            MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ •
          (Φ (if hi : cd' ∈ I then
            MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x =
          ((Φ (if hi : cd ∈ I then
            MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x *
          ((Φ (if hi : cd' ∈ I then
            MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x := h6
      rw [← h6', h5, h0']
    rw [h1', h2', h3', h0']
    have hreassoc : cd.1 * ((Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x *
        (cd'.2 * ((Φ (if hi : cd' ∈ I then
          MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) =
        cd.1 * cd'.2 * (((Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x *
          ((Φ (if hi : cd' ∈ I then
            MeasureAlgebra.mk μ (A cd') (hA cd' hi) else ⊥)).indicatorLp ∞ : Lp ℝ ∞ μ) x) := by
      ring
    rw [hreassoc, h5', mul_zero]
  · intro hnot; exact (hnot hcd).elim

private lemma koopmanSimpleFun_disjoint_rep (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    (s : SimpleFunc X ℝ) :
    ∃ (D : ℝ → Set X),
      (∀ c ∈ s.range, MeasurableSet (D c)) ∧
      ((s.range : Set ℝ).PairwiseDisjoint D) ∧
      (∀ c ∈ s.range, μ (D c) = μ (s ⁻¹' {c})) ∧
      μ (⋃ c ∈ s.range, D c)ᶜ = 0 ∧
      ((koopmanSimpleFun Φ p s : X → ℝ) =ᵐ[μ]
        fun x ↦ ∑ c ∈ s.range, (D c).indicator (fun _ ↦ c) x) := by
  classical
  let B : ℝ → Set X := fun c ↦
    if hc : c ∈ s.range then
      ((Quotient.out (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))) :
        {u : Set X // MeasurableSet u})).1
    else ∅
  have hB_meas : ∀ c, MeasurableSet (B c) := fun c ↦ by
    dsimp only [B]
    split_ifs with hc
    · exact ((Quotient.out (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))) :
        {u : Set X // MeasurableSet u})).2
    · exact MeasurableSet.empty
  have hB_mk : ∀ c (hc : c ∈ s.range),
      MeasureAlgebra.mk μ (B c) (hB_meas c) =
        Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)) := fun c hc ↦ by
    have hBeq : B c = ((Quotient.out (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
        (s.measurableSet_fiber c))) : {u : Set X // MeasurableSet u})).1 :=
      dite_eq_left hc
    simp_rw [hBeq]
    exact Quotient.out_eq _
  let D : ℝ → Set X := fun c ↦ B c \ ⋃ d ∈ s.range.erase c, B d
  have hD_meas : ∀ c ∈ s.range, MeasurableSet (D c) := fun c _ ↦
    (hB_meas c).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun d _ ↦ hB_meas d)
  have hD_disj : (s.range : Set ℝ).PairwiseDisjoint D := by
    intro c hc d hd hcd
    rw [Function.onFun, Set.disjoint_left]
    intro x hxc hxd
    exact hxc.2 (mem_iUnion₂.mpr ⟨d, Finset.mem_erase.mpr ⟨hcd.symm, hd⟩, hxd.1⟩)
  have hDB_ae : ∀ c ∈ s.range, μ (B c ∆ D c) = 0 := by
    intro c hc
    have hsub : B c ∆ D c ⊆ ⋃ d ∈ s.range.erase c, B c ∩ B d := by
      intro x hx
      rcases hx with ⟨hxB, hxD⟩ | ⟨hxD, hxB⟩
      · have hmem : x ∈ ⋃ d ∈ s.range.erase c, B d := by
          by_contra hnot; exact hxD ⟨hxB, hnot⟩
        obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hmem
        exact mem_iUnion₂.mpr ⟨d, hd, hxB, hxd⟩
      · exact (hxB hxD.1).elim
    refine measure_mono_null hsub
      ((measure_biUnion_null_iff (Finset.countable_toSet (s.range.erase c))).mpr fun d hd ↦ ?_)
    have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    have hd_mem : d ∈ s.range := (Finset.mem_erase.mp hd).2
    have hbot : MeasureAlgebra.mk μ (B c ∩ B d) ((hB_meas c).inter (hB_meas d)) = ⊥ := by
      rw [MeasureAlgebra.mk_inter μ (hB_meas c) (hB_meas d), hB_mk c hc, hB_mk d hd_mem,
        ← Φ.map_inf, ← MeasureAlgebra.mk_inter]
      have hemp : s ⁻¹' {c} ∩ s ⁻¹' {d} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2⟩; exact hcd (h1.symm.trans h2)
      simp_rw [hemp]
      rw [MeasureAlgebra.mk_empty, Φ.map_bot]
    exact MeasureAlgebra.mk_eq_bot_iff.mp hbot
  have hD_mk : ∀ c (hc : c ∈ s.range),
      MeasureAlgebra.mk μ (D c) (hD_meas c hc) =
        Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)) := fun c hc ↦ by
    rw [← hB_mk c hc, MeasureAlgebra.mk_eq_mk_iff, symmDiff_comm]
    exact hDB_ae c hc
  have hD_meas_eq : ∀ c ∈ s.range, μ (D c) = μ (s ⁻¹' {c}) := fun c hc ↦ by
    have h1 := congrArg MeasureAlgebra.measure (hD_mk c hc)
    simpa only [MeasureAlgebra.measure_mk, Φ.measure_apply] using h1
  have hD_cov : μ (⋃ c ∈ s.range, D c)ᶜ = 0 := by
    have htop_s : s.range.sup (fun c ↦ MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)) =
        ⊤ := by
      have hsup : ∀ (F : Finset ℝ),
          F.sup (fun c ↦ MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)) =
            MeasureAlgebra.mk μ (⋃ c ∈ F, s ⁻¹' {c})
              (MeasurableSet.biUnion F.countable_toSet fun c _ ↦ s.measurableSet_fiber c) := by
        intro F
        induction F using Finset.induction_on with
        | empty => simp [MeasureAlgebra.mk_empty]
        | insert c F hcF ih =>
          rw [Finset.sup_insert, ih, ← MeasureAlgebra.mk_union, MeasureAlgebra.mk_eq_mk_iff]
          have heq : s ⁻¹' {c} ∪ ⋃ d ∈ F, s ⁻¹' {d} = ⋃ d ∈ insert c F, s ⁻¹' {d} := by
            ext x; simp [Finset.mem_insert]
          rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty]
      rw [hsup, MeasureAlgebra.mk_eq_top_iff]
      have huniv : (⋃ c ∈ s.range, s ⁻¹' {c}) = univ := by
        ext x; simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
        exact ⟨s x, SimpleFunc.mem_range_self s x, rfl⟩
      simp_rw [huniv]
      rw [compl_univ, measure_empty]
    have htop_D : MeasureAlgebra.mk μ (⋃ c ∈ s.range, D c)
        (MeasurableSet.biUnion (Finset.countable_toSet _) hD_meas) = ⊤ := by
      have hsup : ∀ (F : Finset ℝ) (hF : ∀ c ∈ F, c ∈ s.range),
          MeasureAlgebra.mk μ (⋃ c ∈ F, D c)
            (MeasurableSet.biUnion F.countable_toSet fun c hc ↦ hD_meas c (hF c hc)) =
          F.sup (fun c ↦ Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))) := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simp [MeasureAlgebra.mk_empty]
        | insert c F hcF ih =>
          intro hF
          have hcR : c ∈ s.range := hF c (Finset.mem_insert_self c F)
          have hF' : ∀ d ∈ F, d ∈ s.range := fun d hd ↦ hF d (Finset.mem_insert_of_mem hd)
          rw [Finset.sup_insert, ← ih hF', ← hD_mk c hcR, ← MeasureAlgebra.mk_union,
            MeasureAlgebra.mk_eq_mk_iff]
          have heq : (⋃ d ∈ insert c F, D d) = D c ∪ ⋃ d ∈ F, D d := by
            ext x; simp [Finset.mem_insert]
          rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty]
      rw [hsup s.range (fun _ h ↦ h)]
      have hmap_sup : (s.range.sup fun c ↦ Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
          (s.measurableSet_fiber c))) =
          Φ (s.range.sup fun c ↦ MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)) := by
        change (s.range.sup fun c ↦ Φ.toMeasureAlgebraHom
          (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))) =
          Φ.toMeasureAlgebraHom (s.range.sup fun c ↦
            MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))
        exact (Φ.toMeasureAlgebraHom.map_finset_sup _ _).symm
      rw [hmap_sup, htop_s, Φ.map_top]
    exact MeasureAlgebra.mk_eq_top_iff.mp htop_D
  have hae_sum : (koopmanSimpleFun Φ p s : X → ℝ) =ᵐ[μ]
      fun x ↦ ∑ c ∈ s.range, (D c).indicator (fun _ ↦ c) x := by
    have hterm_ae : ∀ c (hc : c ∈ s.range),
        ((c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))).indicatorLp p :
          Lp ℝ p μ) : X → ℝ) =ᵐ[μ] (D c).indicator (fun _ ↦ c) := by
      intro c hc
      rw [← hD_mk c hc]
      filter_upwards [Lp.coeFn_smul c ((MeasureAlgebra.mk μ (D c) (hD_meas c hc)).indicatorLp p),
        MeasureAlgebra.indicatorLp_coeFn_mk (μ := μ) p (D c) (hD_meas c hc)] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      by_cases hx : x ∈ D c <;> simp [hx]
    have hfin := coeFn_finset_sum_lp p s.range
      (fun c ↦ c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))).indicatorLp p)
    have hall : ∀ᵐ x ∂μ, ∀ c ∈ (s.range : Set ℝ),
        ((c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))).indicatorLp p :
          Lp ℝ p μ) : X → ℝ) x = (D c).indicator (fun _ ↦ c) x :=
      (ae_ball_iff (Finset.countable_toSet s.range)).mpr fun c hc ↦
        hterm_ae c (Finset.mem_coe.mp hc)
    filter_upwards [hfin, hall] with x hx1 hx2
    change (∑ c ∈ s.range, c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
      (s.measurableSet_fiber c))).indicatorLp p : Lp ℝ p μ) x = _
    rw [hx1]
    exact Finset.sum_congr rfl fun c hc ↦ hx2 c (Finset.mem_coe.mpr hc)
  exact ⟨D, hD_meas, hD_disj, hD_meas_eq, hD_cov, hae_sum⟩

private lemma eLpNorm_koopmanSimpleFun (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [hp : Fact (1 ≤ p)] (s : SimpleFunc X ℝ) :
    eLpNorm (koopmanSimpleFun Φ p s : X → ℝ) p μ = eLpNorm s p μ := by
  classical
  obtain ⟨D, hD_meas, hD_disj, hD_eq, hD_cov, hae⟩ := koopmanSimpleFun_disjoint_rep Φ p s
  rw [eLpNorm_congr_ae hae]
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.elim).ne'
  by_cases hp_top : p = ∞
  · subst hp_top
    have haesm : AEStronglyMeasurable
        (fun x ↦ ∑ c ∈ s.range, (D c).indicator (fun _ ↦ c) x) μ := by
      have hsum : AEStronglyMeasurable
          (∑ c ∈ s.range, (D c).indicator (fun _ ↦ c)) μ :=
        Finset.aestronglyMeasurable_sum s.range fun c hc ↦
          aestronglyMeasurable_const.indicator (hD_meas c hc)
      exact hsum.congr (Eventually.of_forall fun x ↦ Finset.sum_apply x s.range _)
    rw [eLpNorm_exponent_top haesm, eLpNorm_exponent_top s.aestronglyMeasurable]
    have hLHS : eLpNormEssSup (fun x ↦ ∑ c ∈ s.range, (D c).indicator (fun _ ↦ c) x) μ =
        ⨆ c ∈ s.range, if μ (D c) = 0 then (0 : ℝ≥0∞) else ‖c‖ₑ := by
      refine le_antisymm ?_ ?_
      · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        have hnull : ∀ᵐ x ∂μ, x ∈ ⋃ c ∈ s.range, D c := ae_iff.mpr hD_cov
        have hzero_avoid : ∀ᵐ x ∂μ, ∀ c ∈ (s.range : Set ℝ), μ (D c) = 0 → x ∉ D c := by
          rw [ae_ball_iff (Finset.countable_toSet s.range)]
          intro c _
          by_cases h0 : μ (D c) = 0
          · have : ∀ᵐ x ∂μ, x ∉ D c := ae_iff.mpr (by simpa using h0)
            filter_upwards [this] with x hx _; exact hx
          · exact Eventually.of_forall fun _ h ↦ (h0 h).elim
        filter_upwards [hnull, hzero_avoid] with x hx hx0
        obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
        have hne0 : μ (D c) ≠ 0 := fun h0 ↦ hx0 c (Finset.mem_coe.mpr hc) h0 hxc
        have hsum_eq : (∑ d ∈ s.range, (D d).indicator (fun _ ↦ d) x) = c := by
          rw [Finset.sum_eq_single c]
          · simp [hxc]
          · intro d hd hdc
            have hnot : x ∉ D d := Set.disjoint_left.mp (hD_disj hc hd hdc.symm) hxc
            simp [hnot]
          · intro h; exact (h hc).elim
        rw [hsum_eq]
        refine le_iSup₂_of_le c hc ?_
        simp [hne0]
      · refine iSup₂_le fun c hc ↦ ?_
        split_ifs with h0
        · exact bot_le
        · by_contra hlt
          push Not at hlt
          have h1 := ae_le_eLpNormEssSup
            (f := fun x ↦ ∑ d ∈ s.range, (D d).indicator (fun _ ↦ d) x) (μ := μ)
          have hsub : D c ⊆ {x | ¬ ‖∑ d ∈ s.range, (D d).indicator (fun _ ↦ d) x‖ₑ ≤
              eLpNormEssSup (fun x ↦ ∑ d ∈ s.range, (D d).indicator (fun _ ↦ d) x) μ} := by
            intro x hxc hle
            have hsum_eq : (∑ d ∈ s.range, (D d).indicator (fun _ ↦ d) x) = c := by
              rw [Finset.sum_eq_single c]
              · simp [hxc]
              · intro d hd hdc
                exact Set.indicator_of_notMem
                  (Set.disjoint_left.mp (hD_disj hc hd hdc.symm) hxc) _
              · intro h; exact (h hc).elim
            rw [hsum_eq] at hle
            exact not_le.mpr hlt hle
          exact h0 (measure_mono_null hsub h1)
    have hRHS : eLpNormEssSup s μ =
        ⨆ c ∈ s.range, if μ (s ⁻¹' {c}) = 0 then (0 : ℝ≥0∞) else ‖c‖ₑ := by
      refine le_antisymm ?_ ?_
      · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        have hzero_avoid : ∀ᵐ x ∂μ, ∀ c ∈ (s.range : Set ℝ), μ (s ⁻¹' {c}) = 0 → s x ≠ c := by
          rw [ae_ball_iff (Finset.countable_toSet s.range)]
          intro c _
          by_cases h0 : μ (s ⁻¹' {c}) = 0
          · have : ∀ᵐ x ∂μ, x ∉ s ⁻¹' {c} := ae_iff.mpr (by simpa [preimage] using h0)
            filter_upwards [this] with x hx _; exact hx
          · exact Eventually.of_forall fun _ h ↦ (h0 h).elim
        filter_upwards [hzero_avoid] with x hx0
        have hc : s x ∈ s.range := SimpleFunc.mem_range_self s x
        have hne0 : μ (s ⁻¹' {s x}) ≠ 0 := fun h0 ↦ hx0 (s x) (Finset.mem_coe.mpr hc) h0 rfl
        refine le_iSup₂_of_le (s x) hc ?_
        simp [hne0]
      · refine iSup₂_le fun c hc ↦ ?_
        split_ifs with h0
        · exact bot_le
        · by_contra hlt
          push Not at hlt
          have h1 := ae_le_eLpNormEssSup (f := (s : X → ℝ)) (μ := μ)
          have hsub : s ⁻¹' {c} ⊆ {x | ¬ ‖s x‖ₑ ≤ eLpNormEssSup s μ} := by
            intro x hxc hle
            rw [mem_preimage, mem_singleton_iff] at hxc
            rw [hxc] at hle
            exact not_le.mpr hlt hle
          exact h0 (measure_mono_null hsub h1)
    rw [hLHS, hRHS]
    refine iSup_congr fun c ↦ iSup_congr fun hc ↦ ?_
    rw [hD_eq c hc]
  · have haesm : AEStronglyMeasurable
        (fun x ↦ ∑ c ∈ s.range, (D c).indicator (fun _ ↦ c) x) μ := by
      have hsum : AEStronglyMeasurable
          (∑ c ∈ s.range, (D c).indicator (fun _ ↦ c)) μ :=
        Finset.aestronglyMeasurable_sum s.range fun c hc ↦
          aestronglyMeasurable_const.indicator (hD_meas c hc)
      exact hsum.congr (Eventually.of_forall fun x ↦ Finset.sum_apply x s.range _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top haesm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top s.aestronglyMeasurable]
    congr 1
    have hL : ∫⁻ x, ‖∑ c ∈ s.range, (D c).indicator (fun _ ↦ c) x‖ₑ ^ p.toReal ∂μ =
        ∑ c ∈ s.range, ‖c‖ₑ ^ p.toReal * μ (D c) := by
      have haeL : (fun x ↦ ‖∑ c ∈ s.range, (D c).indicator (fun _ ↦ c) x‖ₑ ^ p.toReal) =ᵐ[μ]
          fun x ↦ ∑ c ∈ s.range, (D c).indicator (fun _ ↦ ‖c‖ₑ ^ p.toReal) x := by
        have hnull : ∀ᵐ x ∂μ, x ∈ ⋃ c ∈ s.range, D c := ae_iff.mpr hD_cov
        filter_upwards [hnull] with x hx
        obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
        have h1 : (∑ d ∈ s.range, (D d).indicator (fun _ ↦ d) x) = c := by
          rw [Finset.sum_eq_single c]
          · simp [hxc]
          · intro d hd hdc
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hc hd hdc.symm) hxc) _
          · intro h; exact (h hc).elim
        have h2 : (∑ d ∈ s.range, (D d).indicator (fun _ ↦ ‖d‖ₑ ^ p.toReal) x) =
            ‖c‖ₑ ^ p.toReal := by
          rw [Finset.sum_eq_single c]
          · simp [hxc]
          · intro d hd hdc
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hc hd hdc.symm) hxc) _
          · intro h; exact (h hc).elim
        rw [h1, h2]
      rw [lintegral_congr_ae haeL, lintegral_finset_sum_helper s.range _ fun c hc ↦
        measurable_const.indicator (hD_meas c hc)]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [lintegral_indicator_const (hD_meas c hc)]
    have hR : ∫⁻ x, ‖s x‖ₑ ^ p.toReal ∂μ = ∑ c ∈ s.range, ‖c‖ₑ ^ p.toReal * μ (s ⁻¹' {c}) := by
      have hpw : (fun x ↦ ‖s x‖ₑ ^ p.toReal) =
          fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ ↦ ‖c‖ₑ ^ p.toReal) x := by
        ext x
        rw [Finset.sum_eq_single (s x)]
        · simp
        · intro c _ hcs; simp [Ne.symm hcs]
        · intro h; exact (h (SimpleFunc.mem_range_self s x)).elim
      rw [hpw, lintegral_finset_sum_helper s.range _ fun c _ ↦
        measurable_const.indicator (s.measurableSet_fiber c)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [lintegral_indicator_const (s.measurableSet_fiber c)]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [hD_eq c hc]

private lemma norm_koopmanSimpleFun (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (s : SimpleFunc X ℝ) :
    ‖koopmanSimpleFun Φ p s‖ = ‖SimpleFunc.toLp s (SimpleFunc.memLp_of_isFiniteMeasure s p μ)‖ := by
  rw [Lp.norm_def, eLpNorm_koopmanSimpleFun Φ p s,
    Lp.simpleFunc.norm_toLp s (SimpleFunc.memLp_of_isFiniteMeasure s p μ)]

private lemma koopmanSimpleFun_congr_ae (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {s t : SimpleFunc X ℝ} (h : (s : X → ℝ) =ᵐ[μ] t) :
    koopmanSimpleFun Φ p s = koopmanSimpleFun Φ p t := by
  have hsub0 : ‖koopmanSimpleFun Φ p s - koopmanSimpleFun Φ p t‖ = 0 := by
    have h1 : koopmanSimpleFun Φ p s - koopmanSimpleFun Φ p t = koopmanSimpleFun Φ p (s - t) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ t,
        ← neg_one_smul ℝ (koopmanSimpleFun Φ p t), ← koopmanSimpleFun_smul, ← koopmanSimpleFun_add]
    rw [h1, norm_koopmanSimpleFun, Lp.simpleFunc.norm_toLp]
    have hzero : ((s - t : SimpleFunc X ℝ) : X → ℝ) =ᵐ[μ] 0 := by
      filter_upwards [h] with x hx; simp [hx]
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero, ENNReal.toReal_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub0)

private lemma koopmanSimpleFun_indicator (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    (A : Set X) (hA : MeasurableSet A) :
    koopmanSimpleFun Φ p ((SimpleFunc.const X (1 : ℝ)).piecewise A hA (SimpleFunc.const X 0)) =
      (Φ (MeasureAlgebra.mk μ A hA)).indicatorLp p := by
  classical
  let s : SimpleFunc X ℝ := (SimpleFunc.const X (1 : ℝ)).piecewise A hA (SimpleFunc.const X 0)
  let I : Finset Bool := {true, false}
  let P : Bool → Set X := fun b ↦ if b then A else Aᶜ
  have hP : ∀ b ∈ I, MeasurableSet (P b) := fun b _ ↦ by cases b <;> simp [P, hA, hA.compl]
  have hdisj : (I : Set Bool).PairwiseDisjoint P := by
    intro a _ b _ hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hab rfl).elim
  have hcov : (⋃ b ∈ I, P b) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, I, P, Finset.mem_insert, Finset.mem_singleton]
    by_cases hx : x ∈ A
    · exact ⟨true, Or.inl rfl, hx⟩
    · exact ⟨false, Or.inr rfl, hx⟩
  rw [koopmanSimpleFun_eq_sum_partition Φ p s I P hP hdisj hcov (fun b ↦ if b then 1 else 0)
    (fun b _ x hx ↦ by cases b <;> simp [P] at hx ⊢ <;> simp [s, hx])]
  simp [I, P]

private lemma koopmanSimpleFun_sup (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    (s t : SimpleFunc X ℝ) :
    koopmanSimpleFun Φ p (s ⊔ t) = koopmanSimpleFun Φ p s ⊔ koopmanSimpleFun Φ p t := by
  classical
  let I := s.range ×ˢ t.range
  let A : ℝ × ℝ → Set X := fun cd ↦ s ⁻¹' {cd.1} ∩ t ⁻¹' {cd.2}
  have hA : ∀ cd ∈ I, MeasurableSet (A cd) := fun cd _ ↦
    (s.measurableSet_fiber cd.1).inter (t.measurableSet_fiber cd.2)
  have hdisj : (I : Set (ℝ × ℝ)).PairwiseDisjoint A := fun a _ b _ hab ↦
    Set.disjoint_left.mpr fun x ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
      hab (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hcov : (⋃ cd ∈ I, A cd) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, I, A, Finset.mem_product, mem_inter_iff,
      mem_preimage, mem_singleton_iff]
    exact ⟨(s x, t x), ⟨SimpleFunc.mem_range_self s x, SimpleFunc.mem_range_self t x⟩, rfl, rfl⟩
  let B : ℝ × ℝ → Set X := fun cd ↦
    if h : cd ∈ I then
      ((Quotient.out (Φ (MeasureAlgebra.mk μ (A cd) (hA cd h))) :
        {u : Set X // MeasurableSet u})).1
    else ∅
  have hB_meas : ∀ cd, MeasurableSet (B cd) := fun cd ↦ by
    dsimp only [B]
    split_ifs with h
    · exact ((Quotient.out (Φ (MeasureAlgebra.mk μ (A cd) (hA cd h))) :
        {u : Set X // MeasurableSet u})).2
    · exact MeasurableSet.empty
  have hB_mk : ∀ cd (hcd : cd ∈ I), MeasureAlgebra.mk μ (B cd) (hB_meas cd) =
      Φ (MeasureAlgebra.mk μ (A cd) (hA cd hcd)) := fun cd hcd ↦ by
    have hBeq : B cd = ((Quotient.out (Φ (MeasureAlgebra.mk μ (A cd) (hA cd hcd))) :
        {u : Set X // MeasurableSet u})).1 :=
      dite_eq_left hcd
    simp_rw [hBeq]
    exact Quotient.out_eq _
  let D : ℝ × ℝ → Set X := fun cd ↦ B cd \ ⋃ cd' ∈ I.erase cd, B cd'
  have hD_meas : ∀ cd ∈ I, MeasurableSet (D cd) := fun cd _ ↦
    (hB_meas cd).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ hB_meas _)
  have hD_disj : (I : Set (ℝ × ℝ)).PairwiseDisjoint D := fun a ha b hb hab ↦
    Set.disjoint_left.mpr fun x hxa hxb ↦
      hxa.2 (mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩, hxb.1⟩)
  have hD_mk : ∀ cd (hcd : cd ∈ I), MeasureAlgebra.mk μ (D cd) (hD_meas cd hcd) =
      Φ (MeasureAlgebra.mk μ (A cd) (hA cd hcd)) := fun cd hcd ↦ by
    rw [← hB_mk cd hcd, MeasureAlgebra.mk_eq_mk_iff, symmDiff_comm]
    have hsub : B cd ∆ D cd ⊆ ⋃ cd' ∈ I.erase cd, B cd ∩ B cd' := by
      intro x hx
      rcases hx with ⟨hxB, hxD⟩ | ⟨hxD, hxB⟩
      · have hmem : x ∈ ⋃ cd' ∈ I.erase cd, B cd' := by by_contra h; exact hxD ⟨hxB, h⟩
        obtain ⟨cd', hcd', hx'⟩ := mem_iUnion₂.mp hmem
        exact mem_iUnion₂.mpr ⟨cd', hcd', hxB, hx'⟩
      · exact (hxB hxD.1).elim
    refine measure_mono_null hsub
      ((measure_biUnion_null_iff (Finset.countable_toSet (I.erase cd))).mpr fun cd' hcd' ↦ ?_)
    have hne : cd ≠ cd' := (Finset.mem_erase.mp hcd').1.symm
    have hcd'_mem : cd' ∈ I := (Finset.mem_erase.mp hcd').2
    have hbot : MeasureAlgebra.mk μ (B cd ∩ B cd') ((hB_meas cd).inter (hB_meas cd')) = ⊥ := by
      rw [MeasureAlgebra.mk_inter μ (hB_meas cd) (hB_meas cd'), hB_mk cd hcd, hB_mk cd' hcd'_mem,
        ← Φ.map_inf, ← MeasureAlgebra.mk_inter]
      have hinter : A cd ∩ A cd' = ∅ := (hdisj hcd hcd'_mem hne).inter_eq
      simp_rw [hinter]
      rw [MeasureAlgebra.mk_empty, Φ.map_bot]
    exact MeasureAlgebra.mk_eq_bot_iff.mp hbot
  have hsum_ae : ∀ (w : ℝ × ℝ → ℝ),
      ((∑ cd ∈ I, w cd • (Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp p : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ ∑ cd ∈ I, (D cd).indicator (fun _ ↦ w cd) x := by
    intro w
    have hterm : ∀ cd (hcd : cd ∈ I),
        ((w cd • (Φ (MeasureAlgebra.mk μ (A cd) (hA cd hcd))).indicatorLp p :
          Lp ℝ p μ) : X → ℝ) =ᵐ[μ] (D cd).indicator (fun _ ↦ w cd) := by
      intro cd hcd
      rw [← hD_mk cd hcd]
      filter_upwards [Lp.coeFn_smul (w cd)
          ((MeasureAlgebra.mk μ (D cd) (hD_meas cd hcd)).indicatorLp p),
        MeasureAlgebra.indicatorLp_coeFn_mk (μ := μ) p (D cd) (hD_meas cd hcd)] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      by_cases hx : x ∈ D cd <;> simp [hx]
    have hfin := coeFn_finset_sum_lp p I
      (fun cd ↦ w cd • (Φ (if hi : cd ∈ I then
        MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp p)
    have hall : ∀ᵐ x ∂μ, ∀ cd ∈ (I : Set (ℝ × ℝ)),
        ((w cd • (Φ (if hi : cd ∈ I then
          MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥)).indicatorLp p : Lp ℝ p μ) : X → ℝ) x =
        (D cd).indicator (fun _ ↦ w cd) x := by
      rw [ae_ball_iff (Finset.countable_toSet I)]
      intro cd hcd
      have hcd' : cd ∈ I := Finset.mem_coe.mp hcd
      have hdite : (if hi : cd ∈ I then MeasureAlgebra.mk μ (A cd) (hA cd hi) else ⊥) =
          MeasureAlgebra.mk μ (A cd) (hA cd hcd') := dite_eq_left hcd'
      filter_upwards [hterm cd hcd'] with x hx
      rw [hdite, hx]
    filter_upwards [hfin, hall] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun cd hcd ↦ hx2 cd (Finset.mem_coe.mpr hcd)
  rw [koopmanSimpleFun_eq_sum_partition Φ p (s ⊔ t) I A hA hdisj hcov (fun cd ↦ cd.1 ⊔ cd.2)
      (fun cd _ x ⟨hx1, hx2⟩ ↦ by
        have hsx : s x = cd.1 := hx1
        have htx : t x = cd.2 := hx2
        simp [hsx, htx]),
    koopmanSimpleFun_eq_sum_partition Φ p s I A hA hdisj hcov Prod.fst
      (fun cd _ x ⟨hx1, _⟩ ↦ hx1),
    koopmanSimpleFun_eq_sum_partition Φ p t I A hA hdisj hcov Prod.snd
      (fun cd _ x ⟨_, hx2⟩ ↦ hx2)]
  apply Lp.ext
  filter_upwards [hsum_ae (fun cd ↦ cd.1 ⊔ cd.2),
    Lp.coeFn_sup
      (∑ i ∈ I, i.1 • (Φ (if hi : i ∈ I then
        MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)).indicatorLp p)
      (∑ i ∈ I, i.2 • (Φ (if hi : i ∈ I then
        MeasureAlgebra.mk μ (A i) (hA i hi) else ⊥)).indicatorLp p),
    hsum_ae Prod.fst, hsum_ae Prod.snd] with x h1 hsup h2 h3
  rw [h1, hsup, Pi.sup_apply, h2, h3]
  by_cases hx : ∃ cd ∈ I, x ∈ D cd
  · obtain ⟨cd, hcd, hxcd⟩ := hx
    have heval : ∀ (w : ℝ × ℝ → ℝ),
        (∑ cd' ∈ I, (D cd').indicator (fun _ ↦ w cd') x) = w cd := fun w ↦ by
      rw [Finset.sum_eq_single cd]
      · simp [hxcd]
      · intro cd' hcd' hne
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hcd hcd' hne.symm) hxcd) _
      · intro h; exact (h hcd).elim
    rw [heval, heval, heval]
  · push Not at hx
    have hzero : ∀ (w : ℝ × ℝ → ℝ), (∑ cd' ∈ I, (D cd').indicator (fun _ ↦ w cd') x) = 0 :=
      fun w ↦ Finset.sum_eq_zero fun cd' hcd' ↦ Set.indicator_of_notMem (hx cd' hcd') _
    rw [hzero, hzero, hzero, sup_idem]

omit [IsFiniteMeasure μ] in
private lemma integrable_finset_sum_helper {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_fn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum_fn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_koopmanSimpleFun (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [hp : Fact (1 ≤ p)] (s : SimpleFunc X ℝ) :
    ∫ x, (koopmanSimpleFun Φ p s) x ∂μ = ∫ x, s x ∂μ := by
  classical
  have h1 : ∫ x, (koopmanSimpleFun Φ p s) x ∂μ =
      ∑ c ∈ s.range, c * (μ (s ⁻¹' {c})).toReal := by
    have hsum := coeFn_finset_sum_lp p s.range
      (fun c ↦ c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))).indicatorLp p)
    change ∫ x, (∑ c ∈ s.range,
      c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c))).indicatorLp p :
        Lp ℝ p μ) x ∂μ = _
    rw [integral_congr_ae hsum]
    have hint : ∀ c ∈ s.range, Integrable
        ((c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
          (s.measurableSet_fiber c))).indicatorLp p : Lp ℝ p μ) : X → ℝ) μ := fun c _ ↦
      memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent hp.elim)
    have hsum_int : ∀ F : Finset ℝ,
        (∀ c ∈ F, Integrable
          ((c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
            (s.measurableSet_fiber c))).indicatorLp p : Lp ℝ p μ) : X → ℝ) μ) →
        ∫ x, (∑ c ∈ F, ((c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
          (s.measurableSet_fiber c))).indicatorLp p : Lp ℝ p μ) : X → ℝ) x) ∂μ =
        ∑ c ∈ F, ∫ x, ((c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
          (s.measurableSet_fiber c))).indicatorLp p : Lp ℝ p μ) : X → ℝ) x ∂μ := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp
      | insert c F hcF ih =>
        intro hF
        have hsum_fn : (fun x ↦ ∑ d ∈ insert c F, ((d • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {d})
            (s.measurableSet_fiber d))).indicatorLp p : Lp ℝ p μ) : X → ℝ) x) =
            fun x ↦ ((c • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {c})
              (s.measurableSet_fiber c))).indicatorLp p : Lp ℝ p μ) : X → ℝ) x +
              ∑ d ∈ F, ((d • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {d})
                (s.measurableSet_fiber d))).indicatorLp p : Lp ℝ p μ) : X → ℝ) x := by
          ext x; rw [Finset.sum_insert hcF]
        have hint_sum : Integrable
            (fun x ↦ ∑ d ∈ F, ((d • (Φ (MeasureAlgebra.mk μ (s ⁻¹' {d})
              (s.measurableSet_fiber d))).indicatorLp p : Lp ℝ p μ) : X → ℝ) x) μ :=
          integrable_finset_sum_helper F _ fun d hd ↦ hF d (Finset.mem_insert_of_mem hd)
        rw [hsum_fn, integral_add (hF c (Finset.mem_insert_self c F)) hint_sum,
          ih (fun d hd ↦ hF d (Finset.mem_insert_of_mem hd)), Finset.sum_insert hcF]
    rw [hsum_int s.range hint]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_congr_ae (Lp.coeFn_smul c _)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
      MeasureAlgebra.integral_indicatorLp, Φ.measure_apply, MeasureAlgebra.measure_mk]
  have h2 : ∫ x, s x ∂μ = ∑ c ∈ s.range, c * (μ (s ⁻¹' {c})).toReal := by
    rw [SimpleFunc.integral_eq_sum s (SimpleFunc.integrable_of_isFiniteMeasure s)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_eq_mul, measureReal_def, mul_comm]
  rw [h1, h2]

private noncomputable def koopmanSimpleCLM (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    Lp.simpleFunc ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc f)
      map_add' := fun f g ↦ by
        exact koopmanSimpleFun_congr_ae Φ p (Lp.simpleFunc.add_toSimpleFunc f g) |>.trans
          (koopmanSimpleFun_add Φ p _ _)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        exact koopmanSimpleFun_congr_ae Φ p (Lp.simpleFunc.smul_toSimpleFunc c f) |>.trans
          (koopmanSimpleFun_smul Φ p c _) }
    1
    (fun f ↦ by
      rw [one_mul]
      change ‖koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc f)‖ ≤ ‖f‖
      rw [norm_koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc f)]
      have heq : SimpleFunc.toLp (Lp.simpleFunc.toSimpleFunc f)
          (SimpleFunc.memLp_of_isFiniteMeasure _ p μ) = f :=
        Lp.simpleFunc.toLp_toSimpleFunc f
      rw [heq])

private lemma norm_koopmanSimpleCLM (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp.simpleFunc ℝ p μ) :
    ‖koopmanSimpleCLM Φ p f‖ = ‖(f : Lp ℝ p μ)‖ := by
  change ‖koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc f)‖ = ‖f‖
  rw [norm_koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc f), Lp.simpleFunc.toLp_toSimpleFunc]

private noncomputable def koopmanLpCLM (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (koopmanSimpleCLM Φ p).extend (Lp.simpleFunc.coeToLp X ℝ ℝ)

private lemma koopmanLpCLM_simpleFunc (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp.simpleFunc ℝ p μ) :
    koopmanLpCLM Φ p (f : Lp ℝ p μ) = koopmanSimpleCLM Φ p f :=
  ContinuousLinearMap.extend_eq (koopmanSimpleCLM Φ p)
    (MeasureAlgebra.denseRange_simpleFunc_all p) Lp.simpleFunc.isUniformInducing f

private lemma koopmanLpCLM_norm (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    ‖koopmanLpCLM Φ p f‖ = ‖f‖ := by
  refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p).induction_on f ?_ ?_
  · exact isClosed_eq (continuous_norm.comp (koopmanLpCLM Φ p).continuous) continuous_norm
  · intro s
    change ‖koopmanLpCLM Φ p (s : Lp ℝ p μ)‖ = ‖(s : Lp ℝ p μ)‖
    rw [koopmanLpCLM_simpleFunc, norm_koopmanSimpleCLM]

private lemma koopmanLpCLM_indicatorLp (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a : MeasureAlgebra μ) :
    koopmanLpCLM Φ p (a.indicatorLp p) = (Φ a).indicatorLp p := by
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  let sf : Lp.simpleFunc ℝ p μ :=
    Lp.simpleFunc.indicatorConst p hA (MeasureTheory.measure_ne_top μ A) (1 : ℝ)
  have hcoe : (sf : Lp ℝ p μ) = (MeasureAlgebra.mk μ A hA).indicatorLp p := rfl
  rw [← hcoe, koopmanLpCLM_simpleFunc]
  change koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc sf) = _
  rw [koopmanSimpleFun_congr_ae Φ p (Lp.simpleFunc.toSimpleFunc_indicatorConst hA
    (MeasureTheory.measure_ne_top μ A) 1), koopmanSimpleFun_indicator]

private lemma koopmanLpCLM_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    koopmanLpCLM (1 : MeasurePreservingAlgebraAut μ) p = ContinuousLinearMap.id ℝ (Lp ℝ p μ) := by
  refine ContinuousLinearMap.ext fun f ↦
    (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p).induction_on f ?_ ?_
  · exact isClosed_eq (koopmanLpCLM 1 p).continuous continuous_id
  · intro sf
    change koopmanLpCLM 1 p (sf : Lp ℝ p μ) = (sf : Lp ℝ p μ)
    rw [koopmanLpCLM_simpleFunc]
    change koopmanSimpleFun 1 p (Lp.simpleFunc.toSimpleFunc sf) = (sf : Lp ℝ p μ)
    rw [MeasureAlgebra.simpleFunc_eq_sum_indicatorLp p sf]
    simp [koopmanSimpleFun]

private lemma koopmanLpCLM_mul (Φ Ψ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    koopmanLpCLM (Φ * Ψ) p = (koopmanLpCLM Ψ p).comp (koopmanLpCLM Φ p) := by
  refine ContinuousLinearMap.ext fun f ↦
    (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p).induction_on f ?_ ?_
  · exact isClosed_eq (koopmanLpCLM (Φ * Ψ) p).continuous
      ((koopmanLpCLM Ψ p).continuous.comp (koopmanLpCLM Φ p).continuous)
  · intro sf
    change koopmanLpCLM (Φ * Ψ) p (sf : Lp ℝ p μ) =
      koopmanLpCLM Ψ p (koopmanLpCLM Φ p (sf : Lp ℝ p μ))
    rw [koopmanLpCLM_simpleFunc, koopmanLpCLM_simpleFunc]
    change koopmanSimpleFun (Φ * Ψ) p (Lp.simpleFunc.toSimpleFunc sf) =
      koopmanLpCLM Ψ p (koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc sf))
    simp only [koopmanSimpleFun, map_sum, map_smul, koopmanLpCLM_indicatorLp,
      MeasurePreservingAlgebraAut.mul_apply]

end KoopmanConstruction

/-! ### Public Koopman API on `MeasurePreservingAlgebraAut` -/

namespace MeasurePreservingAlgebraAut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The Koopman linear isometry equivalence `Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ` (`1 ≤ p ≤ ∞`) induced by
a measure-preserving measure-algebra automorphism `Φ : MeasurePreservingAlgebraAut μ` on any
finite measure space `(X, μ)`. -/
noncomputable def koopmanLp (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ :=
  { (koopmanLpCLM Φ p).toLinearMap with
    invFun := koopmanLpCLM Φ⁻¹ p
    left_inv := fun f ↦ by
      have h := congrArg (fun L : Lp ℝ p μ →L[ℝ] Lp ℝ p μ ↦ L f)
        ((koopmanLpCLM_mul Φ Φ⁻¹ p).symm.trans (by rw [mul_inv_cancel, koopmanLpCLM_one]))
      simpa using h
    right_inv := fun f ↦ by
      have h := congrArg (fun L : Lp ℝ p μ →L[ℝ] Lp ℝ p μ ↦ L f)
        ((koopmanLpCLM_mul Φ⁻¹ Φ p).symm.trans (by rw [inv_mul_cancel, koopmanLpCLM_one]))
      simpa using h
    norm_map' := koopmanLpCLM_norm Φ p }

/-- The Koopman isometric automorphism `Lp ℝ ∞ μ ≃ₗᵢ[ℝ] Lp ℝ ∞ μ` induced by
`Φ : MeasurePreservingAlgebraAut μ`. -/
noncomputable def koopmanLinfty (Φ : MeasurePreservingAlgebraAut μ) :
    Lp ℝ ∞ μ ≃ₗᵢ[ℝ] Lp ℝ ∞ μ :=
  Φ.koopmanLp ∞

theorem koopmanLinfty_def (Φ : MeasurePreservingAlgebraAut μ) :
    Φ.koopmanLinfty = Φ.koopmanLp ∞ := by
  ext f; rfl

@[simp]
theorem koopmanLp_indicatorLp (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : MeasureAlgebra μ) :
    Φ.koopmanLp p (a.indicatorLp p) = (Φ a).indicatorLp p :=
  koopmanLpCLM_indicatorLp Φ p a

@[simp]
theorem koopmanLinfty_indicatorLp (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ.koopmanLinfty (a.indicatorLp ∞) = (Φ a).indicatorLp ∞ :=
  Φ.koopmanLp_indicatorLp ∞ a

@[simp]
theorem koopmanLinfty_linftyOne (Φ : MeasurePreservingAlgebraAut μ) :
    Φ.koopmanLinfty (MeasureAlgebra.linftyOne μ) = MeasureAlgebra.linftyOne μ := by
  rw [MeasureAlgebra.linftyOne_def, koopmanLinfty_indicatorLp, Φ.map_top]

@[simp]
theorem koopmanLp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    (1 : MeasurePreservingAlgebraAut μ).koopmanLp p f = f := by
  change koopmanLpCLM 1 p f = f
  rw [koopmanLpCLM_one]; rfl

@[simp]
theorem koopmanLp_mul (Φ Ψ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p μ) :
    (Φ * Ψ).koopmanLp p f = Ψ.koopmanLp p (Φ.koopmanLp p f) := by
  change koopmanLpCLM (Φ * Ψ) p f = koopmanLpCLM Ψ p (koopmanLpCLM Φ p f)
  rw [koopmanLpCLM_mul]; rfl

@[simp]
theorem koopmanLp_inv (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Φ⁻¹.koopmanLp p = (Φ.koopmanLp p).symm := by
  ext f; rfl

@[simp]
theorem koopmanLinfty_one (f : Lp ℝ ∞ μ) :
    (1 : MeasurePreservingAlgebraAut μ).koopmanLinfty f = f :=
  koopmanLp_one ∞ f

@[simp]
theorem koopmanLinfty_mul (Φ Ψ : MeasurePreservingAlgebraAut μ) (f : Lp ℝ ∞ μ) :
    (Φ * Ψ).koopmanLinfty f = Ψ.koopmanLinfty (Φ.koopmanLinfty f) :=
  koopmanLp_mul Φ Ψ ∞ f

@[simp]
theorem koopmanLinfty_inv (Φ : MeasurePreservingAlgebraAut μ) :
    Φ⁻¹.koopmanLinfty = Φ.koopmanLinfty.symm :=
  koopmanLp_inv Φ ∞

omit [IsFiniteMeasure μ] in
private lemma continuous_lpSMul_left (g : Lp ℝ ∞ μ) :
    Continuous (fun f : Lp ℝ ∞ μ ↦ f • g) := by
  refine continuous_iff_continuousAt.mpr fun f₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (‖g‖ + 1), div_pos hε (by positivity), fun f hf ↦ ?_⟩
  have hsub : f • g - f₀ • g = (f - f₀) • g := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Lp.smul_add, Lp.neg_smul]
  rw [dist_eq_norm, hsub]
  calc ‖(f - f₀) • g‖ ≤ ‖f - f₀‖ * ‖g‖ := Lp.norm_smul_le _ _
    _ ≤ ‖f - f₀‖ * (‖g‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖g‖ + 1)) * (‖g‖ + 1) :=
        mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hf) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

omit [IsFiniteMeasure μ] in
private lemma continuous_lpSMul_right (f : Lp ℝ ∞ μ) :
    Continuous (fun g : Lp ℝ ∞ μ ↦ f • g) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (‖f‖ + 1), div_pos hε (by positivity), fun g hg ↦ ?_⟩
  have hsub : f • g - f • g₀ = f • (g - g₀) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Lp.add_smul, Lp.smul_neg]
  rw [dist_eq_norm, hsub]
  calc ‖f • (g - g₀)‖ ≤ ‖f‖ * ‖g - g₀‖ := Lp.norm_smul_le _ _
    _ ≤ (‖f‖ + 1) * ‖g - g₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hg) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- `Φ.koopmanLinfty` preserves the canonical pointwise `L^∞` multiplication `(f • g)`. -/
theorem koopmanLinfty_smul_lp (Φ : MeasurePreservingAlgebraAut μ) (f g : Lp ℝ ∞ μ) :
    Φ.koopmanLinfty (f • g) = Φ.koopmanLinfty f • Φ.koopmanLinfty g := by
  have hstep : ∀ (sf : Lp.simpleFunc ℝ ∞ μ) (g : Lp ℝ ∞ μ),
      Φ.koopmanLinfty ((sf : Lp ℝ ∞ μ) • g) =
        Φ.koopmanLinfty (sf : Lp ℝ ∞ μ) • Φ.koopmanLinfty g := by
    intro sf g
    refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) ∞).induction_on g ?_ ?_
    · exact isClosed_eq
        (Φ.koopmanLinfty.continuous.comp (continuous_lpSMul_right (sf : Lp ℝ ∞ μ)))
        ((continuous_lpSMul_right (Φ.koopmanLinfty (sf : Lp ℝ ∞ μ))).comp
          Φ.koopmanLinfty.continuous)
    · intro sg
      change koopmanLpCLM Φ ∞ ((sf : Lp ℝ ∞ μ) • (sg : Lp ℝ ∞ μ)) =
        koopmanLpCLM Φ ∞ (sf : Lp ℝ ∞ μ) • koopmanLpCLM Φ ∞ (sg : Lp ℝ ∞ μ)
      let s := Lp.simpleFunc.toSimpleFunc sf
      let t := Lp.simpleFunc.toSimpleFunc sg
      have hprod_sf : (sf : Lp ℝ ∞ μ) • (sg : Lp ℝ ∞ μ) =
          (SimpleFunc.toLp (s * t) (SimpleFunc.memLp_top (s * t) μ) : Lp ℝ ∞ μ) := by
        apply Lp.ext
        have hcoe := MemLp.coeFn_toLp (SimpleFunc.memLp_top (s * t) μ)
        rw [← Lp.simpleFunc.toLp_eq_toLp (s * t) (SimpleFunc.memLp_top (s * t) μ)] at hcoe
        filter_upwards [Lp.coeFn_lpSMul (r := ∞) (sf : Lp ℝ ∞ μ) (sg : Lp ℝ ∞ μ),
          Lp.simpleFunc.toSimpleFunc_eq_toFun sf, Lp.simpleFunc.toSimpleFunc_eq_toFun sg,
          hcoe] with x h1 h2 h3 h4
        rw [h1, Pi.smul_apply', smul_eq_mul, ← h2, ← h3, h4]; rfl
      rw [hprod_sf, koopmanLpCLM_simpleFunc, koopmanLpCLM_simpleFunc, koopmanLpCLM_simpleFunc]
      change koopmanSimpleFun Φ ∞ (Lp.simpleFunc.toSimpleFunc
          (SimpleFunc.toLp (s * t) (SimpleFunc.memLp_top (s * t) μ))) =
        koopmanSimpleFun Φ ∞ s • koopmanSimpleFun Φ ∞ t
      rw [koopmanSimpleFun_congr_ae Φ ∞ (Lp.simpleFunc.toSimpleFunc_toLp (s * t) _),
        koopmanSimpleFun_mul_top]
  refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) ∞).induction_on f ?_ ?_
  · exact isClosed_eq
      (Φ.koopmanLinfty.continuous.comp (continuous_lpSMul_left g))
      ((continuous_lpSMul_left (Φ.koopmanLinfty g)).comp Φ.koopmanLinfty.continuous)
  · intro sf
    exact hstep sf g

omit [IsFiniteMeasure μ] in
private lemma continuous_sup_left (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℝ p μ) :
    Continuous (fun f : Lp ℝ p μ ↦ f ⊔ g) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  have hae : ∀ᵐ x ∂μ, ‖((f₁ ⊔ g) - (f₂ ⊔ g)) x‖ ≤ ‖(f₁ - f₂) x‖ := by
    filter_upwards [Lp.coeFn_sub (f₁ ⊔ g) (f₂ ⊔ g), Lp.coeFn_sup f₁ g, Lp.coeFn_sup f₂ g,
      Lp.coeFn_sub f₁ f₂] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.sup_apply, Pi.sup_apply, h4, Pi.sub_apply]
    exact abs_max_sub_max_le_abs (f₁ x) (f₂ x) (g x)
  have he : eLpNorm ((((f₁ ⊔ g) - (f₂ ⊔ g) : Lp ℝ p μ) : X → ℝ)) p μ ≤
      eLpNorm (((f₁ - f₂ : Lp ℝ p μ) : X → ℝ)) p μ :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mpr he

omit [IsFiniteMeasure μ] in
private lemma continuous_sup_right (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    Continuous (fun g : Lp ℝ p μ ↦ f ⊔ g) := by
  simpa only [sup_comm] using continuous_sup_left p f

/-- `Φ.koopmanLp p` preserves finite suprema in `Lp ℝ p μ`. -/
theorem koopmanLp_sup (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f g : Lp ℝ p μ) :
    Φ.koopmanLp p (f ⊔ g) = Φ.koopmanLp p f ⊔ Φ.koopmanLp p g := by
  have hstep : ∀ (sf : Lp.simpleFunc ℝ p μ) (g : Lp ℝ p μ),
      Φ.koopmanLp p ((sf : Lp ℝ p μ) ⊔ g) =
        Φ.koopmanLp p (sf : Lp ℝ p μ) ⊔ Φ.koopmanLp p g := by
    intro sf g
    refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p).induction_on g ?_ ?_
    · exact isClosed_eq
        ((Φ.koopmanLp p).continuous.comp (continuous_sup_right p (sf : Lp ℝ p μ)))
        ((continuous_sup_right p (Φ.koopmanLp p (sf : Lp ℝ p μ))).comp
          (Φ.koopmanLp p).continuous)
    · intro sg
      change koopmanLpCLM Φ p ((sf : Lp ℝ p μ) ⊔ (sg : Lp ℝ p μ)) =
        koopmanLpCLM Φ p (sf : Lp ℝ p μ) ⊔ koopmanLpCLM Φ p (sg : Lp ℝ p μ)
      let s := Lp.simpleFunc.toSimpleFunc sf
      let t := Lp.simpleFunc.toSimpleFunc sg
      have hsup_sf : (sf : Lp ℝ p μ) ⊔ (sg : Lp ℝ p μ) =
          (SimpleFunc.toLp (s ⊔ t) (SimpleFunc.memLp_of_isFiniteMeasure (s ⊔ t) p μ) :
            Lp ℝ p μ) := by
        apply Lp.ext
        have hcoe := MemLp.coeFn_toLp (SimpleFunc.memLp_of_isFiniteMeasure (s ⊔ t) p μ)
        rw [← Lp.simpleFunc.toLp_eq_toLp (s ⊔ t)
          (SimpleFunc.memLp_of_isFiniteMeasure (s ⊔ t) p μ)] at hcoe
        filter_upwards [Lp.coeFn_sup (sf : Lp ℝ p μ) (sg : Lp ℝ p μ),
          Lp.simpleFunc.toSimpleFunc_eq_toFun sf, Lp.simpleFunc.toSimpleFunc_eq_toFun sg,
          hcoe] with x h1 h2 h3 h4
        rw [h1, Pi.sup_apply, ← h2, ← h3, h4]; rfl
      rw [hsup_sf, koopmanLpCLM_simpleFunc, koopmanLpCLM_simpleFunc, koopmanLpCLM_simpleFunc]
      change koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc
          (SimpleFunc.toLp (s ⊔ t) (SimpleFunc.memLp_of_isFiniteMeasure (s ⊔ t) p μ))) =
        koopmanSimpleFun Φ p s ⊔ koopmanSimpleFun Φ p t
      rw [koopmanSimpleFun_congr_ae Φ p (Lp.simpleFunc.toSimpleFunc_toLp (s ⊔ t) _),
        koopmanSimpleFun_sup]
  refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p).induction_on f ?_ ?_
  · exact isClosed_eq
      ((Φ.koopmanLp p).continuous.comp (continuous_sup_left p g))
      ((continuous_sup_left p (Φ.koopmanLp p g)).comp (Φ.koopmanLp p).continuous)
  · intro sf
    exact hstep sf g

/-- `Φ.koopmanLp p` preserves the lattice order on `Lp ℝ p μ`. -/
@[simp]
theorem koopmanLp_le_iff (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f g : Lp ℝ p μ} :
    Φ.koopmanLp p f ≤ Φ.koopmanLp p g ↔ f ≤ g := by
  constructor
  · intro h
    have hsup : Φ.koopmanLp p (f ⊔ g) = Φ.koopmanLp p g := by
      rw [koopmanLp_sup, sup_eq_right.mpr h]
    exact sup_eq_right.mp ((Φ.koopmanLp p).injective hsup)
  · intro h
    rw [← sup_eq_right, ← koopmanLp_sup, sup_eq_right.mpr h]

/-- `Φ.koopmanLp p` preserves finite infima in `Lp ℝ p μ`. -/
theorem koopmanLp_inf (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f g : Lp ℝ p μ) :
    Φ.koopmanLp p (f ⊓ g) = Φ.koopmanLp p f ⊓ Φ.koopmanLp p g := by
  refine le_antisymm ?_ ?_
  · exact le_inf ((Φ.koopmanLp_le_iff p).mpr inf_le_left)
      ((Φ.koopmanLp_le_iff p).mpr inf_le_right)
  · have h1 : Φ⁻¹.koopmanLp p (Φ.koopmanLp p f ⊓ Φ.koopmanLp p g) ≤ f := by
      have := (Φ⁻¹.koopmanLp_le_iff p).mpr (inf_le_left (a := Φ.koopmanLp p f)
        (b := Φ.koopmanLp p g))
      simpa [koopmanLp_inv] using this
    have h2 : Φ⁻¹.koopmanLp p (Φ.koopmanLp p f ⊓ Φ.koopmanLp p g) ≤ g := by
      have := (Φ⁻¹.koopmanLp_le_iff p).mpr (inf_le_right (a := Φ.koopmanLp p f)
        (b := Φ.koopmanLp p g))
      simpa [koopmanLp_inv] using this
    have h3 := (Φ.koopmanLp_le_iff p).mpr (le_inf h1 h2)
    simpa [koopmanLp_inv] using h3

private lemma continuous_integral_Lp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Continuous (fun f : Lp ℝ p μ ↦ ∫ x, f x ∂μ) := by
  let L : Lp ℝ p μ →L[ℝ] Lp ℝ 1 μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hp.elim).toLp (f : X → ℝ)
        map_add' := fun f g ↦ by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent hp.elim),
            Lp.coeFn_add (((Lp.memLp f).mono_exponent hp.elim).toLp (f : X → ℝ))
              (((Lp.memLp g).mono_exponent hp.elim).toLp (g : X → ℝ)),
            MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp.elim),
            MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hp.elim),
            Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
        map_smul' := fun c f ↦ by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent hp.elim),
            Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hp.elim).toLp (f : X → ℝ)),
            MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp.elim),
            Lp.coeFn_smul c f] with x h1 h2 h3 h4
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
      ((μ univ).toReal ^ (1 - 1 / p.toReal))
      (fun f ↦ by
        change ‖((Lp.memLp f).mono_exponent hp.elim).toLp (f : X → ℝ)‖ ≤ _
        rw [Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp.elim))]
        have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (f := (f : X → ℝ))
          (p := 1) (q := p) hp.elim (Lp.aestronglyMeasurable f)
        simp only [ENNReal.toReal_one, div_one] at hcmp
        have hexp : 0 ≤ 1 - 1 / p.toReal := by
          by_cases hpt : p = ∞
          · simp [hpt]
          · have hp1 : 1 ≤ p.toReal := by
              have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp.elim
              simpa using this
            have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by linarith)
            linarith
        have hfin : eLpNorm (f : X → ℝ) p μ * μ univ ^ (1 - 1 / p.toReal) ≠ ∞ :=
          ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
            (ENNReal.rpow_ne_top_of_nonneg hexp (MeasureTheory.measure_ne_top μ univ))
        have hto := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hcmp) hfin).mpr hcmp
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] at hto
        exact hto)
  have heq : (fun f : Lp ℝ p μ ↦ ∫ x, f x ∂μ) = (fun g : Lp ℝ 1 μ ↦ ∫ x, g x ∂μ) ∘ L := by
    funext f
    exact (integral_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp.elim))).symm
  rw [heq]
  exact continuous_integral.comp L.continuous

/-- `Φ.koopmanLp p` preserves the Bochner integral on `Lp ℝ p μ` (`1 ≤ p ≤ ∞`). -/
@[simp]
theorem integral_koopmanLp (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p μ) :
    ∫ x, (Φ.koopmanLp p f) x ∂μ = ∫ x, f x ∂μ := by
  refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p).induction_on f ?_ ?_
  · exact isClosed_eq ((continuous_integral_Lp p).comp (Φ.koopmanLp p).continuous)
      (continuous_integral_Lp p)
  · intro sf
    change ∫ x, (koopmanLpCLM Φ p (sf : Lp ℝ p μ)) x ∂μ = ∫ x, (sf : Lp ℝ p μ) x ∂μ
    rw [koopmanLpCLM_simpleFunc]
    change ∫ x, (koopmanSimpleFun Φ p (Lp.simpleFunc.toSimpleFunc sf)) x ∂μ =
      ∫ x, (sf : Lp ℝ p μ) x ∂μ
    rw [integral_koopmanSimpleFun, integral_congr_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun sf)]

@[simp]
theorem integral_koopmanLinfty (Φ : MeasurePreservingAlgebraAut μ) (f : Lp ℝ ∞ μ) :
    ∫ x, (Φ.koopmanLinfty f) x ∂μ = ∫ x, f x ∂μ :=
  Φ.integral_koopmanLp ∞ f

/-- `Φ.koopmanLinfty` is compatible with `Φ.koopmanLp p` under the canonical inclusion
`MeasureAlgebra.linftyToLp p`. -/
theorem linftyToLp_koopmanLinfty (Φ : MeasurePreservingAlgebraAut μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ ∞ μ) :
    MeasureAlgebra.linftyToLp (μ := μ) p (Φ.koopmanLinfty f) =
      Φ.koopmanLp p (MeasureAlgebra.linftyToLp (μ := μ) p f) := by
  refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) ∞).induction_on f ?_ ?_
  · exact isClosed_eq
      ((MeasureAlgebra.linftyToLp p).continuous.comp Φ.koopmanLinfty.continuous)
      ((Φ.koopmanLp p).continuous.comp (MeasureAlgebra.linftyToLp p).continuous)
  · intro sf
    change MeasureAlgebra.linftyToLp (μ := μ) p (Φ.koopmanLinfty (sf : Lp ℝ ∞ μ)) =
      Φ.koopmanLp p (MeasureAlgebra.linftyToLp (μ := μ) p (sf : Lp ℝ ∞ μ))
    rw [MeasureAlgebra.simpleFunc_eq_sum_indicatorLp ∞ sf]
    simp only [map_sum, map_smul, koopmanLinfty_indicatorLp, MeasureAlgebra.linftyToLp_indicatorLp,
      koopmanLp_indicatorLp]

/-- When `Φ` is induced by a point transformation `f : MeasurePreservingAEAut μ`, `Φ.koopmanLp p`
agrees with Mathlib's `Lp.compMeasurePreservingₗᵢ`. -/
theorem koopmanLp_of_measurePreservingAEAut (f : MeasurePreservingAEAut μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : Lp ℝ p μ) :
    f.toMeasurePreservingAlgebraAut.koopmanLp p g =
      Lp.compMeasurePreservingₗᵢ ℝ f.toFun f.measurePreserving_toFun g := by
  refine (MeasureAlgebra.denseRange_simpleFunc_all (μ := μ) p).induction_on g ?_ ?_
  · exact isClosed_eq (f.toMeasurePreservingAlgebraAut.koopmanLp p).continuous
      (Lp.compMeasurePreservingₗᵢ ℝ f.toFun f.measurePreserving_toFun).continuous
  · intro sf
    change f.toMeasurePreservingAlgebraAut.koopmanLp p (sf : Lp ℝ p μ) =
      Lp.compMeasurePreservingₗᵢ ℝ f.toFun f.measurePreserving_toFun (sf : Lp ℝ p μ)
    let s := Lp.simpleFunc.toSimpleFunc sf
    rw [MeasureAlgebra.simpleFunc_eq_sum_indicatorLp p sf]
    simp only [map_sum, map_smul, koopmanLp_indicatorLp,
      MeasurePreservingAEAut.toMeasurePreservingAlgebraAut_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine congrArg (c • ·) ?_
    apply Lp.ext
    filter_upwards [MeasureAlgebra.indicatorLp_coeFn_mk (μ := μ) p (f.toFun ⁻¹' (s ⁻¹' {c}))
        (f.measurePreserving_toFun.measurable (s.measurableSet_fiber c)),
      Lp.coeFn_compMeasurePreserving
        ((MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)).indicatorLp p)
        f.measurePreserving_toFun,
      f.measurePreserving_toFun.quasiMeasurePreserving.ae_eq_comp
        (MeasureAlgebra.indicatorLp_coeFn_mk (μ := μ) p (s ⁻¹' {c})
          (s.measurableSet_fiber c))] with x h1 h2 h3
    change _ = (Lp.compMeasurePreserving f.toFun f.measurePreserving_toFun
      ((MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)).indicatorLp p)) x
    rw [h1, h2, h3]
    by_cases hx : f.toFun x ∈ s ⁻¹' {c} <;> simp [hx]

theorem koopmanLp_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (fun Φ : MeasurePreservingAlgebraAut μ ↦ Φ.koopmanLp p) := by
  intro Φ Ψ h
  ext a
  have ha := congrArg (fun U : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ ↦ U (a.indicatorLp p)) h
  simp only [koopmanLp_indicatorLp] at ha
  exact MeasureAlgebra.indicatorLp_injective p ha

theorem koopmanLinfty_injective :
    Function.Injective (fun Φ : MeasurePreservingAlgebraAut μ ↦ Φ.koopmanLinfty) :=
  koopmanLp_injective ∞

end MeasurePreservingAlgebraAut

end MeasureTheory
