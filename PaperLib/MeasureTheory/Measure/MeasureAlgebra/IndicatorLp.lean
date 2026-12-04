/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra.Automorphism
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor

/-!
# Measure-Algebra Indicators, Canonical `L^∞ → L^p` Inclusion, and Simple-Function Density

For a finite measure space `(X, μ)`, this file develops the interface between the measure algebra
`MeasureAlgebra μ` and the Banach spaces `Lp ℝ p μ` (`1 ≤ p ≤ ∞`):

## Main Definitions

* `MeasureTheory.MeasureAlgebra.indicatorLp`: the indicator class `a.indicatorLp p : Lp ℝ p μ` of
  an element `a : MeasureAlgebra μ`.
* `MeasureTheory.MeasureAlgebra.linftyOne`: the constant-one multiplicative identity in `Lp ℝ ∞ μ`.
* `MeasureTheory.MeasureAlgebra.linftyToLp`: the canonical continuous linear inclusion
  `Lp ℝ ∞ μ →L[ℝ] Lp ℝ p μ` for finite `μ` and `1 ≤ p ≤ ∞`.

## Main Results

* `MeasureTheory.MeasureAlgebra.indicatorLp_le_indicatorLp_iff`,
  `MeasureTheory.MeasureAlgebra.indicatorLp_injective`,
  `MeasureTheory.MeasureAlgebra.indicatorLp_inf_eq_smul`,
  `MeasureTheory.MeasureAlgebra.indicatorLp_sup_of_disjoint`,
  `MeasureTheory.MeasureAlgebra.integral_indicatorLp`,
  `MeasureTheory.MeasureAlgebra.norm_indicatorLp_sub`: lattice, algebraic, integral, and metric
  properties of indicator classes in `Lp ℝ p μ`.
* `MeasureTheory.MeasureAlgebra.denseRange_simpleFunc_top` and
  `MeasureTheory.MeasureAlgebra.denseRange_simpleFunc_all`: simple functions are norm-dense in
  `Lp ℝ p μ` for every `1 ≤ p ≤ ∞` on a finite measure space.
* `MeasureTheory.MeasureAlgebra.simpleFunc_eq_sum_indicatorLp`: every element of
  `Lp.simpleFunc ℝ p μ` decomposes as a finite linear combination of fiber indicator classes.
* `MeasureTheory.MeasureAlgebra.idempotent_linfty_iff`: `e • e = e` in `Lp ℝ ∞ μ` iff `e` is
  uniquely of the form `a.indicatorLp ∞` for `a : MeasureAlgebra μ`.

## References

* D. H. Fremlin, *Measure Theory, Vol. 3: Measure Algebras*, Torres Fremlin, 2004, Ch. 36.
* P. R. Halmos, *Measure Theory*, Springer GTM 18, Ch. VIII.
* V. I. Bogachev, *Measure Theory*, Vols. 1–2, Springer, 2007.
-/

open Set Filter Topology TopologicalSpace
open scoped ENNReal symmDiff

@[expose] public section

namespace MeasureTheory

namespace MeasureAlgebra

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Indicator class in `Lp ℝ p μ` associated to an element `a : MeasureAlgebra μ` for a finite
measure `μ`. -/
noncomputable def indicatorLp (p : ℝ≥0∞) (a : MeasureAlgebra μ) : Lp ℝ p μ :=
  Quotient.lift
    (fun A : {s : Set X // MeasurableSet s} ↦
      indicatorConstLp p A.2 (MeasureTheory.measure_ne_top μ A.1) (1 : ℝ))
    (fun A B hAB ↦ by
      change μ (A.1 ∆ B.1) = 0 at hAB
      have hae : (A.1 : Set X) =ᵐ[μ] B.1 := measure_symmDiff_eq_zero_iff.mp hAB
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := p) (hs := A.2)
          (hμs := MeasureTheory.measure_ne_top μ A.1) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (E := ℝ) (p := p) (hs := B.2)
          (hμs := MeasureTheory.measure_ne_top μ B.1) (c := (1 : ℝ)),
        hae] with x hA hB hx
      rw [hA, hB]
      by_cases h1 : x ∈ A.1
      · have h2 : x ∈ B.1 := hx.mp h1
        simp [h1, h2]
      · have h2 : x ∉ B.1 := fun h ↦ h1 (hx.mpr h)
        simp [h1, h2])
    a

theorem indicatorLp_def (p : ℝ≥0∞) (A : Set X) (hA : MeasurableSet A) :
    (MeasureAlgebra.mk μ A hA).indicatorLp p =
      indicatorConstLp p hA (MeasureTheory.measure_ne_top μ A) (1 : ℝ) := rfl

@[simp]
theorem indicatorLp_mk (p : ℝ≥0∞) (A : Set X) (hA : MeasurableSet A) :
    (MeasureAlgebra.mk μ A hA).indicatorLp p =
      indicatorConstLp p hA (MeasureTheory.measure_ne_top μ A) (1 : ℝ) := rfl

theorem indicatorLp_coeFn_mk (p : ℝ≥0∞) (A : Set X) (hA : MeasurableSet A) :
    ((MeasureAlgebra.mk μ A hA).indicatorLp p : X → ℝ) =ᵐ[μ] A.indicator (fun _ ↦ (1 : ℝ)) := by
  rw [indicatorLp_mk]
  exact indicatorConstLp_coeFn

@[simp]
theorem indicatorLp_bot (p : ℝ≥0∞) : (⊥ : MeasureAlgebra μ).indicatorLp p = 0 := by
  rw [← MeasureAlgebra.mk_empty, indicatorLp_mk, indicatorConstLp_empty]

theorem indicatorLp_nonneg (p : ℝ≥0∞) (a : MeasureAlgebra μ) :
    (0 : Lp ℝ p μ) ≤ a.indicatorLp p := by
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_zero ℝ p μ, indicatorLp_coeFn_mk (μ := μ) p A hA] with x h0 h1
  rw [h0, h1]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem indicatorLp_le_indicatorLp_iff (p : ℝ≥0∞) {a b : MeasureAlgebra μ} :
    a.indicatorLp p ≤ b.indicatorLp p ↔ a ≤ b := by
  refine MeasureAlgebra.ind (fun A hA ↦ MeasureAlgebra.ind (fun B hB ↦ ?_) b) a
  rw [← Lp.coeFn_le, MeasureAlgebra.mk_le_mk_iff]
  constructor
  · intro hle
    have hsub : A \ B ⊆ {x | ¬ ((MeasureAlgebra.mk μ A hA).indicatorLp p x =
        A.indicator (fun _ ↦ (1 : ℝ)) x ∧
        (MeasureAlgebra.mk μ B hB).indicatorLp p x = B.indicator (fun _ ↦ (1 : ℝ)) x ∧
        (MeasureAlgebra.mk μ A hA).indicatorLp p x ≤
          (MeasureAlgebra.mk μ B hB).indicatorLp p x)} := by
      rintro x ⟨hxA, hxB⟩ ⟨h1, h2, h3⟩
      rw [h1, h2, Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB] at h3
      linarith
    refine measure_mono_null hsub ?_
    have hall : ∀ᵐ x ∂μ,
        (MeasureAlgebra.mk μ A hA).indicatorLp p x = A.indicator (fun _ ↦ (1 : ℝ)) x ∧
        (MeasureAlgebra.mk μ B hB).indicatorLp p x = B.indicator (fun _ ↦ (1 : ℝ)) x ∧
        (MeasureAlgebra.mk μ A hA).indicatorLp p x ≤
          (MeasureAlgebra.mk μ B hB).indicatorLp p x := by
      filter_upwards [indicatorLp_coeFn_mk (μ := μ) p A hA,
        indicatorLp_coeFn_mk (μ := μ) p B hB, hle] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact hall
  · intro hAB
    have hae : ∀ᵐ x ∂μ, x ∉ A \ B := by
      rw [ae_iff]
      simp only [not_not]
      exact hAB
    filter_upwards [indicatorLp_coeFn_mk (μ := μ) p A hA,
      indicatorLp_coeFn_mk (μ := μ) p B hB, hae] with x h1 h2 hx
    rw [h1, h2]
    by_cases hxA : x ∈ A
    · have hxB : x ∈ B := by by_contra h; exact hx ⟨hxA, h⟩
      simp [hxA, hxB]
    · simp only [Set.indicator_of_notMem hxA]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem indicatorLp_injective (p : ℝ≥0∞) :
    Function.Injective (indicatorLp (μ := μ) p) := fun _ _ h ↦
  le_antisymm ((indicatorLp_le_indicatorLp_iff p).mp h.le)
    ((indicatorLp_le_indicatorLp_iff p).mp h.ge)

theorem indicatorLp_inf_eq_smul (a b : MeasureAlgebra μ) :
    (a ⊓ b).indicatorLp ∞ = a.indicatorLp ∞ • b.indicatorLp ∞ := by
  refine MeasureAlgebra.ind (fun A hA ↦ MeasureAlgebra.ind (fun B hB ↦ ?_) b) a
  rw [← MeasureAlgebra.mk_inter]
  apply Lp.ext
  filter_upwards [indicatorLp_coeFn_mk (μ := μ) ∞ (A ∩ B) (hA.inter hB),
    Lp.coeFn_lpSMul (r := ∞) ((MeasureAlgebra.mk μ A hA).indicatorLp ∞)
      ((MeasureAlgebra.mk μ B hB).indicatorLp ∞),
    indicatorLp_coeFn_mk (μ := μ) ∞ A hA,
    indicatorLp_coeFn_mk (μ := μ) ∞ B hB] with x hAB hsmul h1 h2
  rw [hAB, hsmul, Pi.smul_apply', smul_eq_mul, h1, h2]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

theorem indicatorLp_sup_add_inf (p : ℝ≥0∞) (a b : MeasureAlgebra μ) :
    (a ⊔ b).indicatorLp p + (a ⊓ b).indicatorLp p = a.indicatorLp p + b.indicatorLp p := by
  refine MeasureAlgebra.ind (fun A hA ↦ MeasureAlgebra.ind (fun B hB ↦ ?_) b) a
  rw [← MeasureAlgebra.mk_union, ← MeasureAlgebra.mk_inter]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((MeasureAlgebra.mk μ (A ∪ B) (hA.union hB)).indicatorLp p)
      ((MeasureAlgebra.mk μ (A ∩ B) (hA.inter hB)).indicatorLp p),
    Lp.coeFn_add ((MeasureAlgebra.mk μ A hA).indicatorLp p)
      ((MeasureAlgebra.mk μ B hB).indicatorLp p),
    indicatorLp_coeFn_mk (μ := μ) p (A ∪ B) (hA.union hB),
    indicatorLp_coeFn_mk (μ := μ) p (A ∩ B) (hA.inter hB),
    indicatorLp_coeFn_mk (μ := μ) p A hA,
    indicatorLp_coeFn_mk (μ := μ) p B hB] with x hadd1 hadd2 hU hI h1 h2
  rw [hadd1, hadd2, Pi.add_apply, Pi.add_apply, hU, hI, h1, h2]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

theorem indicatorLp_sup_of_disjoint (p : ℝ≥0∞) {a b : MeasureAlgebra μ} (h : Disjoint a b) :
    (a ⊔ b).indicatorLp p = a.indicatorLp p + b.indicatorLp p := by
  have h1 := indicatorLp_sup_add_inf p a b
  rwa [h.eq_bot, indicatorLp_bot, add_zero] at h1

theorem indicatorLp_finset_sup_of_pairwiseDisjoint {ι : Type*} (p : ℝ≥0∞) (s : Finset ι)
    (f : ι → MeasureAlgebra μ) (hd : (s : Set ι).PairwiseDisjoint f) :
    (s.sup f).indicatorLp p = ∑ i ∈ s, (f i).indicatorLp p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sup_insert, Finset.sum_insert his]
    have hdisj : Disjoint (f i) (s.sup f) := by
      rw [Finset.disjoint_sup_right]
      intro j hj
      exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ his (h ▸ hj))
    rw [indicatorLp_sup_of_disjoint p hdisj,
      ih (hd.subset (by intro j hj; exact Finset.mem_insert_of_mem hj))]

theorem indicatorLp_compl (p : ℝ≥0∞) (a : MeasureAlgebra μ) :
    aᶜ.indicatorLp p = (⊤ : MeasureAlgebra μ).indicatorLp p - a.indicatorLp p := by
  have h := indicatorLp_sup_of_disjoint p (disjoint_compl_right : Disjoint a aᶜ)
  rw [sup_compl_eq_top] at h
  exact eq_sub_of_add_eq' h.symm

theorem integral_indicatorLp (p : ℝ≥0∞) (a : MeasureAlgebra μ) :
    ∫ x, (a.indicatorLp p) x ∂μ = a.measure.toReal := by
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  rw [integral_congr_ae (indicatorLp_coeFn_mk (μ := μ) p A hA), integral_indicator_const _ hA,
    smul_eq_mul, mul_one, MeasureAlgebra.measure_mk, measureReal_def]

theorem norm_indicatorLp_top_le_one (a : MeasureAlgebra μ) :
    ‖a.indicatorLp ∞‖ ≤ 1 := by
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNormEssSup_congr_ae (indicatorLp_coeFn_mk (μ := μ) ∞ A hA)]
  have hle : eLpNormEssSup (A.indicator fun _ ↦ (1 : ℝ)) μ ≤ 1 := by
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    ENNReal.one_ne_top).mpr hle |>.trans_eq ENNReal.toReal_one

theorem norm_indicatorLp_sub (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a b : MeasureAlgebra μ) :
    ‖a.indicatorLp p - b.indicatorLp p‖ = (dist a b) ^ (1 / p.toReal) := by
  refine MeasureAlgebra.ind (fun A hA ↦ MeasureAlgebra.ind (fun B hB ↦ ?_) b) a
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.elim).ne'
  have hdiff : ((MeasureAlgebra.mk μ A hA).indicatorLp p -
      (MeasureAlgebra.mk μ B hB).indicatorLp p : Lp ℝ p μ) =ᵐ[μ]
      fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_sub ((MeasureAlgebra.mk μ A hA).indicatorLp p)
        ((MeasureAlgebra.mk μ B hB).indicatorLp p),
      indicatorLp_coeFn_mk (μ := μ) p A hA,
      indicatorLp_coeFn_mk (μ := μ) p B hB] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have habs : (fun x ↦ ‖(((MeasureAlgebra.mk μ A hA).indicatorLp p -
      (MeasureAlgebra.mk μ B hB).indicatorLp p : Lp ℝ p μ) : X → ℝ) x‖ₑ) =ᵐ[μ]
      (A ∆ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [hdiff] with x hx
    rw [hx]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Set.mem_symmDiff]
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _)]
  have hlint : ∫⁻ x, ‖(((MeasureAlgebra.mk μ A hA).indicatorLp p -
      (MeasureAlgebra.mk μ B hB).indicatorLp p : Lp ℝ p μ) : X → ℝ) x‖ₑ ^ p.toReal ∂μ =
      μ (A ∆ B) := by
    have hpow : (fun x ↦ ‖(((MeasureAlgebra.mk μ A hA).indicatorLp p -
        (MeasureAlgebra.mk μ B hB).indicatorLp p : Lp ℝ p μ) : X → ℝ) x‖ₑ ^ p.toReal) =ᵐ[μ]
        (A ∆ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      filter_upwards [habs] with x hx
      rw [hx]
      by_cases hmem : x ∈ A ∆ B
      · simp [hmem]
      · simp [hmem, ENNReal.toReal_pos hp0 hp_top]
    rw [lintegral_congr_ae hpow, lintegral_indicator_const (hA.symmDiff hB), one_mul]
  rw [hlint, ← ENNReal.toReal_rpow, MeasureAlgebra.dist_mk_mk, measureReal_def]

section LinftyOne

omit [IsFiniteMeasure μ] in
/-- The constant-one multiplicative identity in `Lp ℝ ∞ μ` for a finite measure `μ`. -/
noncomputable def linftyOne (μ : Measure X) [IsFiniteMeasure μ] : Lp ℝ ∞ μ :=
  (⊤ : MeasureAlgebra μ).indicatorLp ∞

omit [IsFiniteMeasure μ] in
theorem linftyOne_def (μ : Measure X) [IsFiniteMeasure μ] :
    linftyOne μ = (⊤ : MeasureAlgebra μ).indicatorLp ∞ := rfl

omit [IsFiniteMeasure μ] in
theorem coeFn_linftyOne (μ : Measure X) [IsFiniteMeasure μ] :
    (linftyOne μ : X → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  rw [linftyOne_def, ← MeasureAlgebra.mk_univ]
  filter_upwards [indicatorLp_coeFn_mk (μ := μ) ∞ univ MeasurableSet.univ] with x hx
  simpa using hx

end LinftyOne

@[simp]
theorem linftyOne_smul (f : Lp ℝ ∞ μ) : linftyOne μ • f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (linftyOne μ) f, coeFn_linftyOne μ] with x h1 h2
  rw [h1, Pi.smul_apply', h2, one_smul]

@[simp]
theorem smul_linftyOne (f : Lp ℝ ∞ μ) : f • linftyOne μ = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) f (linftyOne μ), coeFn_linftyOne μ] with x h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul, mul_one]

/-- Canonical continuous linear inclusion `Lp ℝ ∞ μ →L[ℝ] Lp ℝ p μ` for any finite measure `μ`
and `1 ≤ p ≤ ∞`. -/
noncomputable def linftyToLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Lp ℝ ∞ μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent le_top).toLp (f : X → ℝ)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent le_top),
          Lp.coeFn_add ((Lp.memLp f).mono_exponent le_top |>.toLp (f : X → ℝ))
            ((Lp.memLp g).mono_exponent le_top |>.toLp (g : X → ℝ)),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent le_top),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent le_top),
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent le_top).toLp (f : X → ℝ)),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    ((μ univ).toReal ^ (1 / p.toReal))
    (fun f ↦ by
      change ‖((Lp.memLp f).mono_exponent le_top).toLp (f : X → ℝ)‖ ≤
        (μ univ).toReal ^ (1 / p.toReal) * ‖f‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top))]
      have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (f := (f : X → ℝ))
        (p := p) (q := ∞) le_top (Lp.aestronglyMeasurable f)
      simp only [ENNReal.toReal_top, div_zero, sub_zero] at hcmp
      have hfin_rhs : eLpNorm (f : X → ℝ) ∞ μ * μ univ ^ (1 / p.toReal) ≠ ∞ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (MeasureTheory.measure_ne_top μ univ))
      have hto := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin_rhs hcmp) hfin_rhs).mpr hcmp
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] at hto
      exact hto)

theorem coeFn_linftyToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ ∞ μ) :
    (linftyToLp (μ := μ) p f : X → ℝ) =ᵐ[μ] (f : X → ℝ) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top)

@[simp]
theorem linftyToLp_indicatorLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : MeasureAlgebra μ) :
    linftyToLp (μ := μ) p (a.indicatorLp ∞) = a.indicatorLp p := by
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  apply Lp.ext
  filter_upwards [coeFn_linftyToLp p (MeasureAlgebra.mk μ A hA |>.indicatorLp ∞),
    indicatorLp_coeFn_mk (μ := μ) ∞ A hA,
    indicatorLp_coeFn_mk (μ := μ) p A hA] with x h1 h2 h3
  rw [h1, h2, h3]

@[simp]
theorem linftyToLp_top (f : Lp ℝ ∞ μ) : linftyToLp (μ := μ) ∞ f = f := by
  apply Lp.ext
  exact coeFn_linftyToLp ∞ f

theorem integral_linftyToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ ∞ μ) :
    ∫ x, (linftyToLp (μ := μ) p f) x ∂μ = ∫ x, f x ∂μ :=
  integral_congr_ae (coeFn_linftyToLp p f)

omit [IsFiniteMeasure μ] in
/-- For any measure `μ`, the image of simple functions `Lp.simpleFunc ℝ ∞ μ` is norm-dense in
`Lp ℝ ∞ μ`. -/
theorem denseRange_simpleFunc_top :
    DenseRange ((↑) : Lp.simpleFunc ℝ ∞ μ → Lp ℝ ∞ μ) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let M : ℝ := (N : ℝ) + 1
  let g : X → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hfg : (f : X → ℝ) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  let h : X → ℝ := fun x ↦ max (-‖f‖) (min ‖f‖ (g x))
  have hh_meas : Measurable h := measurable_const.max (measurable_const.min hg_meas)
  have hfh : (f : X → ℝ) =ᵐ[μ] h := by
    have hbdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
      have hae := ae_le_eLpNormEssSup (f := (f : X → ℝ)) (μ := μ)
      filter_upwards [hae] with x hx
      have hne : eLpNormEssSup (f : X → ℝ) μ ≠ ∞ := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]; exact Lp.eLpNorm_ne_top f
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
      exact (ENNReal.toReal_le_toReal (by simp) hne).mpr hx
    filter_upwards [hfg, hbdd] with x hxg hxb
    rw [Real.norm_eq_abs, abs_le] at hxb
    simp only [h, ← hxg, min_eq_right hxb.2, max_eq_right hxb.1]
  let q : X → ℝ := fun x ↦ (Int.floor (M * h x) : ℝ) / M
  have hq_meas : Measurable q :=
    (measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.mul hh_meas))).div_const
      M
  have hq_range : (Set.range q).Finite := by
    refine ((Set.finite_Icc (Int.floor (-(M * ‖f‖))) (Int.ceil (M * ‖f‖))).image
      (fun k : ℤ ↦ (k : ℝ) / M)).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨Int.floor (M * h x), ⟨?_, ?_⟩, rfl⟩
    · refine Int.floor_mono ?_
      have hx : -‖f‖ ≤ h x := le_max_left _ _
      nlinarith
    · refine le_trans (Int.floor_le_ceil _) (Int.ceil_mono ?_)
      have hx : h x ≤ ‖f‖ := max_le (by linarith [norm_nonneg f]) (min_le_left _ _)
      nlinarith
  let s : SimpleFunc X ℝ :=
    { toFun := q
      measurableSet_fiber' := fun y ↦ hq_meas (measurableSet_singleton y)
      finite_range' := hq_range }
  let sf : Lp.simpleFunc ℝ ∞ μ := SimpleFunc.toLp s (SimpleFunc.memLp_top s μ)
  refine ⟨sf, ?_⟩
  rw [dist_comm, dist_eq_norm, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  have hae_sub : ∀ᵐ x ∂μ, ‖(((sf : Lp ℝ ∞ μ) - f : Lp ℝ ∞ μ) : X → ℝ) x‖ₑ ≤
      ENNReal.ofReal (1 / M) := by
    filter_upwards [Lp.coeFn_sub (sf : Lp ℝ ∞ μ) f,
      MemLp.coeFn_toLp (SimpleFunc.memLp_top s μ), hfh] with x hsub hsf hxh
    rw [hsub, Pi.sub_apply, hsf, hxh]
    have hfl1 : (Int.floor (M * h x) : ℝ) ≤ M * h x := Int.floor_le (M * h x)
    have hfl2 : M * h x < (Int.floor (M * h x) : ℝ) + 1 := Int.lt_floor_add_one (M * h x)
    have hdiff : |s x - h x| ≤ 1 / M := by
      change |q x - h x| ≤ 1 / M
      rw [abs_le]
      constructor
      · have h1 : (Int.floor (M * h x) : ℝ) - M * h x ≥ -1 := by linarith
        have h2 : ((Int.floor (M * h x) : ℝ) - M * h x) / M ≥ (-1) / M :=
          div_le_div_of_nonneg_right h1 hNpos.le
        have h3 : q x - h x = ((Int.floor (M * h x) : ℝ) - M * h x) / M := by
          have hMne : M ≠ 0 := hNpos.ne'
          simp only [q]; field_simp [hMne]
        linarith [show (-1 : ℝ) / M = -(1 / M) by ring]
      · have h1 : (Int.floor (M * h x) : ℝ) - M * h x ≤ 0 := by linarith
        have h2 : ((Int.floor (M * h x) : ℝ) - M * h x) / M ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h1 hNpos.le
        have h3 : q x - h x = ((Int.floor (M * h x) : ℝ) - M * h x) / M := by
          have hMne : M ≠ 0 := hNpos.ne'
          simp only [q]; field_simp [hMne]
        linarith [show (0 : ℝ) ≤ 1 / M by positivity]
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hdiff
  have hle : eLpNormEssSup (((sf : Lp ℝ ∞ μ) - f : Lp ℝ ∞ μ) : X → ℝ) μ ≤
      ENNReal.ofReal (1 / M) :=
    eLpNormEssSup_le_of_ae_eNorm_bound hae_sub
  have hto : (eLpNormEssSup (((sf : Lp ℝ ∞ μ) - f : Lp ℝ ∞ μ) : X → ℝ) μ).toReal ≤ 1 / M := by
    have h1 := (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) ENNReal.ofReal_ne_top).mpr hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  exact lt_of_le_of_lt hto hN

omit [IsFiniteMeasure μ] in
/-- Simple functions are norm-dense in `Lp ℝ p μ` for every `1 ≤ p ≤ ∞`. -/
theorem denseRange_simpleFunc_all (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DenseRange (Lp.simpleFunc.coeToLp X ℝ ℝ (p := p) (μ := μ)) := by
  by_cases hp : p = ∞
  · subst hp
    exact denseRange_simpleFunc_top
  · exact Lp.simpleFunc.denseRange hp

/-- Decomposition of an `Lp.simpleFunc ℝ p μ` class into a finite linear combination of fiber
indicator classes. -/
theorem simpleFunc_eq_sum_indicatorLp (p : ℝ≥0∞) (sf : Lp.simpleFunc ℝ p μ) :
    (sf : Lp ℝ p μ) =
      ∑ c ∈ (Lp.simpleFunc.toSimpleFunc sf).range,
        c • (MeasureAlgebra.mk μ ((Lp.simpleFunc.toSimpleFunc sf) ⁻¹' {c})
          ((Lp.simpleFunc.toSimpleFunc sf).measurableSet_fiber c)).indicatorLp p := by
  let s : SimpleFunc X ℝ := Lp.simpleFunc.toSimpleFunc sf
  have hsum_ae : ∀ (F : Finset ℝ),
      ((∑ c ∈ F, c • (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)).indicatorLp p :
        Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ ∑ c ∈ F, c * (s ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
      simpa using hx
    | insert a F ha ih =>
      filter_upwards [Lp.coeFn_add (a • (MeasureAlgebra.mk μ (s ⁻¹' {a})
            (s.measurableSet_fiber a)).indicatorLp p)
          (∑ c ∈ F, c • (MeasureAlgebra.mk μ (s ⁻¹' {c}) (s.measurableSet_fiber c)).indicatorLp p),
        Lp.coeFn_smul a ((MeasureAlgebra.mk μ (s ⁻¹' {a}) (s.measurableSet_fiber a)).indicatorLp p),
        indicatorLp_coeFn_mk (μ := μ) p (s ⁻¹' {a}) (s.measurableSet_fiber a), ih] with x hadd hsmul
          hind hF
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hind, hF]
  apply Lp.ext
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun sf, hsum_ae s.range] with x hsf hsum
  rw [← hsf, hsum]
  have hmem : s x ∈ s.range := SimpleFunc.mem_range_self s x
  rw [Finset.sum_eq_single (s x)]
  · simp [s]
  · intro c _ hc
    have hnot : x ∉ s ⁻¹' {c} := by simp [Ne.symm hc]
    simp [hnot]
  · intro hnot
    exact absurd hmem hnot

/-- Characterization of idempotents in `Lp ℝ ∞ μ`: an element `e` satisfies `e • e = e` iff `e`
is uniquely of the form `a.indicatorLp ∞` for `a : MeasureAlgebra μ`. -/
theorem idempotent_linfty_iff (e : Lp ℝ ∞ μ) :
    e • e = e ↔ ∃! a : MeasureAlgebra μ, e = a.indicatorLp ∞ := by
  constructor
  · intro he
    let g : X → ℝ := (Lp.aestronglyMeasurable e).mk e
    have heg : (e : X → ℝ) =ᵐ[μ] g := (Lp.aestronglyMeasurable e).ae_eq_mk
    have hg_meas : Measurable g := (Lp.aestronglyMeasurable e).stronglyMeasurable_mk.measurable
    let A : Set X := g ⁻¹' {1}
    have hA : MeasurableSet A := hg_meas (measurableSet_singleton 1)
    have hAe : e = (MeasureAlgebra.mk μ A hA).indicatorLp ∞ := by
      apply Lp.ext
      have hsq : ∀ᵐ x ∂μ, (e : X → ℝ) x * (e : X → ℝ) x = (e : X → ℝ) x := by
        filter_upwards [Lp.coeFn_lpSMul (r := ∞) e e, Lp.ext_iff.mp he] with x h1 h2
        rw [h1] at h2
        simpa [Pi.smul_apply', smul_eq_mul] using h2
      filter_upwards [heg, hsq, indicatorLp_coeFn_mk (μ := μ) ∞ A hA] with x hxg hmul hind
      rw [hind, hxg]
      rw [hxg] at hmul
      have h01 : g x = 0 ∨ g x = 1 := by
        have hfac : g x * (g x - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h01 with h0 | h1
      · have hnot : x ∉ A := by simp [A, h0]
        simp [h0, hnot]
      · have hmem : x ∈ A := by simp [A, h1]
        simp [h1, hmem]
    refine ⟨MeasureAlgebra.mk μ A hA, hAe, fun b hb ↦ ?_⟩
    exact indicatorLp_injective ∞ (hb.symm.trans hAe)
  · rintro ⟨a, rfl, _⟩
    rw [← indicatorLp_inf_eq_smul, inf_idem]

end MeasureAlgebra

end MeasureTheory
