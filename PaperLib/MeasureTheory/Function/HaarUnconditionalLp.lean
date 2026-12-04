/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SchauderFrame.Unconditional
public import PaperLib.MeasureTheory.Function.HaarSystemDual
public import PaperLib.Probability.Martingale.Transform.Burkholder

import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Paley–Marcinkiewicz Unconditionality of the Haar Basis in $L^p([0, 1])$

This module establishes the unit-interval `Lᵖ` identification, the martingale structure of Haar
partial sums, and Paley–Marcinkiewicz unconditionality of the breadth-first Haar basis in
`Lᵖ([0, 1])` for `1 < p < ∞` via Burkholder's martingale transform inequality, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.unitInterval.lpEquivIcc`: canonical linear isometric equivalence between
  `Lp 𝕜 p (volume : Measure I)` and `Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))`.
* `MeasureTheory.unitInterval.haarPartialSumFn`: `n`-th Haar partial sum function on `I`.
* `MeasureTheory.unitInterval.shiftedDyadicFiltration`: shifted dyadic filtration
  `k ↦ TauCeti.unitInterval.dyadicFiltration (k + 1)` adapting `haarPartialSumFn hp (k + 1) f`.
* `MeasureTheory.unitInterval.haarBasisUnconditional`: unconditional Schauder basis packaging of
  `TauCeti.unitInterval.haarBasis ℝ p hp` for `1 < p < ∞`.

## Main results

* `MeasureTheory.unitInterval.lpEquivIcc_coeFn`,
  `MeasureTheory.unitInterval.lpEquivIcc_symm_coeFn`,
  `MeasureTheory.unitInterval.integrableOn_lpEquivIcc_mul`,
  `MeasureTheory.unitInterval.integral_lpEquivIcc_mul`: almost-everywhere subtype identities and
  duality pairing formulas for `lpEquivIcc`.
* `MeasureTheory.unitInterval.haarPartialSumFn_ae_eq_proj`,
  `MeasureTheory.unitInterval.memLp_haarPartialSumFn`,
  `MeasureTheory.unitInterval.stronglyAdapted_haarPartialSumFn_succ`,
  `MeasureTheory.unitInterval.martingale_haarPartialSumFn_succ`: `Lᵖ` membership, adaptedness,
  and the martingale property of shifted Haar partial sums for `1 ≤ p < ∞`.
* `MeasureTheory.unitInterval.haarBasis_norm_eq`: exact `Lᵖ` norm
  `(haarCellMeasure n) ^ (1 / p.toReal)` of the `n`-th Haar function (`1 ≤ p < ∞`).
* `MeasureTheory.unitInterval.norm_sum_mul_haarBasis_le`,
  `MeasureTheory.unitInterval.summable_mul_haarBasis`,
  `MeasureTheory.unitInterval.isKunconditionalSchauderFrame_haarBasis`,
  `MeasureTheory.unitInterval.isUnconditionalSchauderFrame_haarBasis`: Paley–Marcinkiewicz
  `burkholderStar p.toReal`-unconditionality of the Haar basis in `Lᵖ([0, 1])` for `1 < p < ∞`.
* `MeasureTheory.unitInterval.haarBasis_two_unconditional_witness`: explicit `L²` witness.

## References

* R. E. A. C. Paley, *A remarkable series of orthogonal functions (I)*, Proc. London Math. Soc.
  34 (1932), 241–264, `doi:10.1112/plms/s2-34.1.241`.
* J. Marcinkiewicz, *Quelques théorèmes sur les séries orthogonales*, Ann. Soc. Polon. Math. 16
  (1937), 84–96.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. 12 (1984), 647–702, `doi:10.1214/aop/1176993220`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics 233, Springer (2016), §6.1 and §6.3.

## Tags

Haar basis, Paley-Marcinkiewicz inequality, unconditional basis, martingale transform, Lp spaces
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal unitInterval

namespace MeasureTheory

namespace unitInterval

/-! ### Unit interval `Lᵖ` equivalences -/

section LpEquivIcc

/-- Canonical linear isometric equivalence between `Lp 𝕜 p (volume : Measure I)` and
`Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
def lpEquivIcc (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    Lp 𝕜 p (volume : Measure I) ≃ₗᵢ[𝕜] Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (TauCeti.castLpₗᵢ _root_.unitInterval.volume_def).trans
    (MeasureTheory.Lp.comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ) measurableSet_Icc).symm

/-- Along the subtype inclusion `(↑) : I → ℝ`, `lpEquivIcc 𝕜 p f` agrees `volume`-a.e. with
`f`. -/
theorem lpEquivIcc_coeFn {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    (f : Lp 𝕜 p (volume : Measure I)) :
    ⇑(lpEquivIcc 𝕜 p f) ∘ (Subtype.val : I → ℝ) =ᵐ[volume] ⇑f := by
  have h1 :
      ⇑((MeasureTheory.Lp.comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ)
          measurableSet_Icc).symm
          (TauCeti.castLpₗᵢ (𝕜 := 𝕜) _root_.unitInterval.volume_def f)) ∘
          (Subtype.val : I → ℝ) =ᵐ[(volume : Measure I)]
        ⇑(TauCeti.castLpₗᵢ (𝕜 := 𝕜) _root_.unitInterval.volume_def f) :=
    MeasureTheory.Lp.coeFn_comapSubtypeEquivₗᵢ_symm_comp_subtype (𝕜 := 𝕜) (E := 𝕜)
      (μ := (volume : Measure ℝ)) (p := p) measurableSet_Icc
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) _root_.unitInterval.volume_def f)
  filter_upwards [h1] with t ht
  change ((MeasureTheory.Lp.comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ)
      measurableSet_Icc).symm
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) _root_.unitInterval.volume_def f) : ℝ → 𝕜) t =
    ((TauCeti.castLpₗᵢ (𝕜 := 𝕜) _root_.unitInterval.volume_def f : I → 𝕜) t) at ht
  rw [TauCeti.coeFn_castLpₗᵢ] at ht
  exact ht

/-- The inverse `(lpEquivIcc 𝕜 p).symm g` agrees `volume`-a.e. with `g ∘ Subtype.val`. -/
theorem lpEquivIcc_symm_coeFn {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    (g : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⇑((lpEquivIcc 𝕜 p).symm g) =ᵐ[volume] ⇑g ∘ (Subtype.val : I → ℝ) := by
  have h1 :
      ⇑(MeasureTheory.Lp.comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ)
          measurableSet_Icc g) =ᵐ[(volume : Measure I)]
        ⇑g ∘ (Subtype.val : I → ℝ) :=
    MeasureTheory.Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := 𝕜) (E := 𝕜)
      (μ := (volume : Measure ℝ)) (p := p) measurableSet_Icc g
  filter_upwards [h1] with t ht
  change ((TauCeti.castLpₗᵢ (𝕜 := 𝕜) _root_.unitInterval.volume_def).symm
    (MeasureTheory.Lp.comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ) measurableSet_Icc g) :
      I → 𝕜) t = g t
  rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
  exact ht

/-- For Hölder-conjugate exponents `p` and `q`, the product of `lpEquivIcc 𝕜 p f` and
`lpEquivIcc 𝕜 q g` is integrable on `[0, 1]`. -/
theorem integrableOn_lpEquivIcc_mul {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (f : Lp 𝕜 p (volume : Measure I)) (g : Lp 𝕜 q (volume : Measure I)) :
    IntegrableOn (fun x : ℝ ↦ (lpEquivIcc 𝕜 p f : ℝ → 𝕜) x * (lpEquivIcc 𝕜 q g : ℝ → 𝕜) x)
      (Set.Icc (0 : ℝ) 1) volume :=
  (Lp.memLp (lpEquivIcc 𝕜 p f)).integrable_mul (Lp.memLp (lpEquivIcc 𝕜 q g))

/-- Integrating the product of `lpEquivIcc 𝕜 p f` and `lpEquivIcc 𝕜 q g` over `[0, 1]` agrees
with integrating `f * g` over `unitInterval`. -/
theorem integral_lpEquivIcc_mul {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Lp 𝕜 p (volume : Measure I)) (g : Lp 𝕜 q (volume : Measure I)) :
    ∫ x in Set.Icc (0 : ℝ) 1,
      (lpEquivIcc 𝕜 p f : ℝ → 𝕜) x * (lpEquivIcc 𝕜 q g : ℝ → 𝕜) x =
      ∫ t : I, f t * g t := by
  rw [← MeasureTheory.integral_subtype (G := 𝕜) measurableSet_Icc
    (fun x : ℝ ↦ (lpEquivIcc 𝕜 p f : ℝ → 𝕜) x * (lpEquivIcc 𝕜 q g : ℝ → 𝕜) x)]
  refine integral_congr_ae ?_
  filter_upwards [lpEquivIcc_coeFn f, lpEquivIcc_coeFn g] with t htf htg
  dsimp only [Function.comp_def] at htf htg
  rw [htf, htg]

end LpEquivIcc

/-! ### Martingale structure of Haar partial sums (`1 ≤ p < ∞`) -/

section HaarMartingale

/-- The `n`-th Haar partial sum function on `I`, evaluated pointwise at `t : I`. -/
@[expose]
def haarPartialSumFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ)
    (f : Lp ℝ p (volume : Measure I)) (t : I) : ℝ :=
  ∑ k ∈ Finset.range n,
    ((TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) * TauCeti.unitInterval.haarFun k t

/-- Definitional formula for `haarPartialSumFn`. -/
theorem haarPartialSumFn_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ)
    (f : Lp ℝ p (volume : Measure I)) (t : I) :
    haarPartialSumFn hp n f t =
      ∑ k ∈ Finset.range n,
        ((TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) *
          TauCeti.unitInterval.haarFun k t := rfl

/-- At `n = 0`, `haarPartialSumFn` vanishes identically. -/
@[simp, grind =]
theorem haarPartialSumFn_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure I)) :
    haarPartialSumFn hp 0 f = 0 := by
  ext
  simp [haarPartialSumFn_def]

/-- One-step recurrence for `haarPartialSumFn`. -/
theorem haarPartialSumFn_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ)
    (f : Lp ℝ p (volume : Measure I)) (t : I) :
    haarPartialSumFn hp (n + 1) f t =
      haarPartialSumFn hp n f t +
        ((TauCeti.unitInterval.haarBasis ℝ p hp).coord n f) *
          TauCeti.unitInterval.haarFun n t := by
  simp [haarPartialSumFn_def, Finset.sum_range_succ]

/-- The `n`-th Haar partial sum agrees `volume`-a.e. with `(haarBasis ℝ p hp).proj n f`. -/
theorem haarPartialSumFn_ae_eq_proj {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ)
    (f : Lp ℝ p (volume : Measure I)) :
    haarPartialSumFn hp n f =ᵐ[volume] ⇑((TauCeti.unitInterval.haarBasis ℝ p hp).proj n f) := by
  let b := TauCeti.unitInterval.haarBasis ℝ p hp
  rw [SchauderBasis.proj_apply]
  filter_upwards [Lp.coeFn_finsetSum (Finset.range n) (fun k ↦ b.coord k f • b k),
    ae_all_iff.mpr fun k : ℕ ↦ (Lp.coeFn_smul (b.coord k f) (b k)).trans
      ((TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) hp k).const_smul
        (b.coord k f))] with t ht1 ht2
  rw [ht1, haarPartialSumFn_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [b, smul_eq_mul] using (ht2 k).symm

/-- Every Haar partial sum `haarPartialSumFn hp n f` belongs to `MemLp _ q volume` for every
`q : ℝ≥0∞`. -/
theorem memLp_haarPartialSumFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ)
    (f : Lp ℝ p (volume : Measure I)) {q : ℝ≥0∞} :
    MemLp (haarPartialSumFn hp n f) q (volume : Measure I) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have heq : haarPartialSumFn hp (k + 1) f =
        haarPartialSumFn hp k f + fun t : I ↦
          ((TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) *
            TauCeti.unitInterval.haarFun k t := by
      ext t
      exact haarPartialSumFn_succ hp k f t
    rw [heq]
    exact ih.add ((TauCeti.unitInterval.memLp_haarFun q k).const_mul _)

/-- The dyadic filtration shifted by one step (`k ↦ dyadicFiltration (k + 1)`), so that
`haarPartialSumFn hp (k + 1) f` is adapted and forms a martingale. -/
@[expose]
def shiftedDyadicFiltration : Filtration ℕ (inferInstance : MeasurableSpace I) where
  seq k := TauCeti.unitInterval.dyadicFiltration (k + 1)
  mono' _ _ h := TauCeti.unitInterval.dyadicFiltration.mono (Nat.succ_le_succ h)
  le' k := TauCeti.unitInterval.dyadicFiltration.le (k + 1)

/-- Definitional formula for `shiftedDyadicFiltration`. -/
@[simp, grind =]
theorem shiftedDyadicFiltration_apply (k : ℕ) :
    shiftedDyadicFiltration k = TauCeti.unitInterval.dyadicFiltration (k + 1) := rfl

/-- The shifted Haar partial sum sequence `n ↦ haarPartialSumFn hp (n + 1) f` is strongly adapted
to `shiftedDyadicFiltration`. -/
theorem stronglyAdapted_haarPartialSumFn_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure I)) :
    StronglyAdapted shiftedDyadicFiltration (fun n ↦ haarPartialSumFn hp (n + 1) f) := by
  intro n
  dsimp only
  have heq : haarPartialSumFn hp (n + 1) f =
      ∑ k ∈ Finset.range (n + 1), fun t : I ↦
        ((TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) *
          TauCeti.unitInterval.haarFun k t := by
    ext t
    simp [haarPartialSumFn_def]
  rw [heq]
  refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
  have hkn : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hmeas : Measurable[shiftedDyadicFiltration n] (TauCeti.unitInterval.haarFun k) :=
    (TauCeti.unitInterval.measurable_haarFun_dyadicFiltration k).mono
      (TauCeti.unitInterval.dyadicFiltration.mono hkn) le_rfl
  exact hmeas.stronglyMeasurable.const_mul _

/-- **Martingale property of Haar partial sums**: for `1 ≤ p < ∞` and `f ∈ Lᵖ([0, 1])`, the
shifted partial sums `n ↦ haarPartialSumFn hp (n + 1) f` form a martingale with respect to
`shiftedDyadicFiltration` and Lebesgue measure. -/
theorem martingale_haarPartialSumFn_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure I)) :
    Martingale (fun n ↦ haarPartialSumFn hp (n + 1) f) shiftedDyadicFiltration volume := by
  refine martingale_of_condExp_sub_eq_zero_nat (stronglyAdapted_haarPartialSumFn_succ hp f)
    (fun i ↦ (memLp_haarPartialSumFn hp (i + 1) f (q := 1)).integrable le_rfl) fun i ↦ ?_
  have hdiff : haarPartialSumFn hp (i + 2) f - haarPartialSumFn hp (i + 1) f =
      ((TauCeti.unitInterval.haarBasis ℝ p hp).coord (i + 1) f) •
        TauCeti.unitInterval.haarFun (i + 1) := by
    ext t
    simp [haarPartialSumFn_succ, smul_eq_mul]
  rw [hdiff, shiftedDyadicFiltration_apply]
  have hpull : volume[((TauCeti.unitInterval.haarBasis ℝ p hp).coord (i + 1) f) •
        TauCeti.unitInterval.haarFun (i + 1) |
      TauCeti.unitInterval.dyadicFiltration (i + 1)] =ᵐ[volume]
      ((TauCeti.unitInterval.haarBasis ℝ p hp).coord (i + 1) f) •
        volume[TauCeti.unitInterval.haarFun (i + 1) |
          TauCeti.unitInterval.dyadicFiltration (i + 1)] :=
    condExp_smul _ _ _
  filter_upwards [hpull, TauCeti.unitInterval.condExp_haarFun (Nat.succ_pos i)] with t ht h0
  rw [ht, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]

end HaarMartingale

/-! ### Paley–Marcinkiewicz unconditionality in `Lᵖ([0, 1])` (`1 < p < ∞`) -/

section UnconditionalLp

/-- For `1 ≤ p < ∞`, the `Lᵖ` norm of the `n`-th Haar function equals
`haarCellMeasure n ^ (1 / p.toReal)`. -/
theorem haarBasis_norm_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    ‖TauCeti.unitInterval.haarBasis ℝ p hp n‖ = (haarCellMeasure n) ^ (1 / p.toReal) := by
  rw [TauCeti.unitInterval.haarBasis_apply, Lp.norm_toLp]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hnorm : ∀ t : I,
      ‖TauCeti.unitInterval.haarFun n t‖ₑ =
        ‖(haarSupportCell n).indicator (fun _ ↦ (1 : ℝ)) t‖ₑ := fun t ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [haarSupportCell_of_ne_zero hn]
      by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell n
      · rw [Set.indicator_of_mem ht]
        rcases (TauCeti.unitInterval.dyadicCell_eq_union (Nat.pos_of_ne_zero hn)).subset ht with
          hL | hR
        · rw [TauCeti.unitInterval.haarFun_eq_one (Nat.pos_of_ne_zero hn) hL]
        · rw [TauCeti.unitInterval.haarFun_eq_neg_one (Nat.pos_of_ne_zero hn) hR, eNorm_neg]
      · rw [Set.indicator_of_notMem ht,
          TauCeti.unitInterval.haarFun_eq_zero (Nat.pos_of_ne_zero hn) ht]
  have haesm₁ : AEStronglyMeasurable (TauCeti.unitInterval.haarFun n) (volume : Measure I) :=
    (TauCeti.unitInterval.measurable_haarFun n).aestronglyMeasurable
  have haesm₂ :
      AEStronglyMeasurable ((haarSupportCell n).indicator (fun _ ↦ (1 : ℝ)))
        (volume : Measure I) :=
    (measurable_const.indicator (measurableSet_haarSupportCell n)).aestronglyMeasurable
  rw [eLpNorm_congr_eNorm_ae haesm₁ haesm₂ (ae_of_all _ hnorm),
    eLpNorm_indicator_const (measurableSet_haarSupportCell n).nullMeasurableSet hp0 hp,
    eNorm_one, one_mul, ← ENNReal.toReal_rpow, ← integral_haarFun_mul_self n,
    ← haarCellMeasure_eq_integral n]

private lemma coeFn_sum_mul_haarBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure I)) (s : Finset ℕ) (θ : ℕ → ℝ) :
    ⇑(∑ k ∈ s, (θ k * (TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) •
        TauCeti.unitInterval.haarBasis ℝ p hp k) =ᵐ[volume]
      fun t : I ↦ ∑ k ∈ s,
        (θ k * (TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) *
          TauCeti.unitInterval.haarFun k t := by
  let b := TauCeti.unitInterval.haarBasis ℝ p hp
  filter_upwards [Lp.coeFn_finsetSum s (fun k ↦ (θ k * b.coord k f) • b k),
    ae_all_iff.mpr fun k : ℕ ↦ (Lp.coeFn_smul (θ k * b.coord k f) (b k)).trans
      ((TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) hp k).const_smul
        (θ k * b.coord k f))] with t ht1 ht2
  rw [ht1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [b, smul_eq_mul] using ht2 k

private lemma martingaleTransform_haarPartialSumFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure I)) (θ : ℕ → ℝ) (M : ℕ) (t : I) :
    martingaleTransform (fun k _ ↦ θ k) (fun n ↦ haarPartialSumFn hp (n + 1) f) M t =
      ∑ k ∈ Finset.Ico 1 (M + 1),
        (θ k * (TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) *
          TauCeti.unitInterval.haarFun k t := by
  rw [martingaleTransform_def]
  have hico : Finset.Ico 1 (M + 1) =
      (Finset.range M).map ⟨fun k ↦ k + 1, Nat.succ_injective⟩ := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hj1, hjM⟩; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hico, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [haarPartialSumFn_succ, add_sub_cancel_left, smul_eq_mul, mul_assoc]

private lemma norm_haarBasis_proj_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (n : ℕ) (f : Lp ℝ p (volume : Measure I)) :
    ‖(TauCeti.unitInterval.haarBasis ℝ p hp).proj n f‖ ≤ ‖f‖ := by
  rw [TauCeti.unitInterval.haarBasis_proj (𝕜 := ℝ) hp]
  calc ‖TauCeti.unitInterval.dyadicProj ℝ p n f‖
      ≤ ‖TauCeti.unitInterval.dyadicProj ℝ p n‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ :=
        mul_le_mul_of_nonneg_right (TauCeti.unitInterval.norm_dyadicProj_le ℝ p n) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- **Paley–Marcinkiewicz finite-sum multiplier inequality** in `Lᵖ([0, 1])` (`1 < p < ∞`):
for any `f ∈ Lᵖ(I)`, finite index set `s : Finset ℕ`, and multipliers `θ` with `|θ k| ≤ 1` on `s`,
`‖∑ k ∈ s, (θ k * coord k f) • b k‖ ≤ burkholderStar p.toReal * ‖f‖`. -/
theorem norm_sum_mul_haarBasis_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure I)) (s : Finset ℕ) {θ : ℕ → ℝ} (hθ : ∀ k ∈ s, |θ k| ≤ 1) :
    ‖∑ k ∈ s, (θ k * (TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) •
        TauCeti.unitInterval.haarBasis ℝ p hp k‖ ≤
      burkholderStar p.toReal * ‖f‖ := by
  classical
  -- Step 1: Zero-extend `θ` outside `s` and split into `k = 0` and `1 ≤ k ≤ M`.
  let b := TauCeti.unitInterval.haarBasis ℝ p hp
  let θ' : ℕ → ℝ := fun k ↦ if k ∈ s then θ k else 0
  have hθ' : ∀ k, |θ' k| ≤ 1 := fun k ↦ by
    by_cases hk : k ∈ s
    · simpa [θ', hk] using hθ k hk
    · simp [θ', hk]
  let M : ℕ := s.sup id
  have hs_sub : s ⊆ Finset.range (M + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hsum_eq :
      ∑ k ∈ s, (θ k * b.coord k f) • b k =
        ∑ k ∈ Finset.range (M + 1), (θ' k * b.coord k f) • b k := by
    rw [← Finset.sum_subset hs_sub fun k _ hk ↦ by simp [θ', hk]]
    refine Finset.sum_congr rfl fun k hk ↦ by simp [θ', hk]
  have hsplit :
      ∑ k ∈ Finset.range (M + 1), (θ' k * b.coord k f) • b k =
        (θ' 0 * b.coord 0 f) • b 0 +
          ∑ k ∈ Finset.Ico 1 (M + 1), (θ' k * b.coord k f) • b k := by
    rw [Finset.range_eq_Ico]
    have h1 : Finset.Ico 0 (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  -- Step 2: Bound the `k = 0` term by `‖P₁ f‖ ≤ ‖f‖`.
  have h0_bound : ‖(θ' 0 * b.coord 0 f) • b 0‖ ≤ ‖f‖ := by
    have hproj1 : b.coord 0 f • b 0 = b.proj 1 f := by
      rw [SchauderBasis.proj_apply, Finset.range_one, Finset.sum_singleton]
    rw [mul_smul, norm_smul, Real.norm_eq_abs, hproj1]
    calc |θ' 0| * ‖b.proj 1 f‖
        ≤ 1 * ‖b.proj 1 f‖ := mul_le_mul_of_nonneg_right (hθ' 0) (norm_nonneg _)
      _ = ‖b.proj 1 f‖ := one_mul _
      _ ≤ ‖f‖ := norm_haarBasis_proj_le hp 1 f
  -- Step 3: Bound the tail via Burkholder's martingale transform inequality.
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp₁
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have hp_star_sub_pos : 0 < burkholderStar p.toReal - 1 :=
    burkholderStar_sub_one_pos hp_real
  have htail_bound :
      ‖∑ k ∈ Finset.Ico 1 (M + 1), (θ' k * b.coord k f) • b k‖ ≤
        (burkholderStar p.toReal - 1) * ‖f‖ := by
    let T := ∑ k ∈ Finset.Ico 1 (M + 1), (θ' k * b.coord k f) • b k
    have hT_ae :
        ⇑T =ᵐ[volume]
          martingaleTransform (fun k _ ↦ θ' k) (fun n ↦ haarPartialSumFn hp (n + 1) f) M := by
      have h1 := coeFn_sum_mul_haarBasis hp f (Finset.Ico 1 (M + 1)) θ'
      filter_upwards [h1] with t ht
      rw [ht, martingaleTransform_haarPartialSumFn hp f θ' M t]
    have hburk :=
      (martingale_haarPartialSumFn_succ hp f).eLpNorm_martingaleTransform_const_le
        (fun k ↦ hθ' (k + 1)) hp_real M
    rw [hp_ofReal] at hburk
    have hnorm_T :
        ‖T‖ = (eLpNorm (martingaleTransform (fun k _ ↦ θ' k)
          (fun n ↦ haarPartialSumFn hp (n + 1) f) M) p volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hT_ae]
    have hnorm_X :
        (eLpNorm (haarPartialSumFn hp (M + 1) f) p volume).toReal = ‖b.proj (M + 1) f‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (haarPartialSumFn_ae_eq_proj hp (M + 1) f)]
    have h_ne_top :
        ENNReal.ofReal (burkholderStar p.toReal - 1) *
          eLpNorm (haarPartialSumFn hp (M + 1) f) p volume ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      rw [eLpNorm_congr_ae (haarPartialSumFn_ae_eq_proj hp (M + 1) f)]
      exact Lp.eLpNorm_ne_top _
    have htoReal := ENNReal.toReal_mono h_ne_top hburk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp_star_sub_pos.le, hnorm_X] at htoReal
    calc ‖T‖
        = (eLpNorm (martingaleTransform (fun k _ ↦ θ' k)
            (fun n ↦ haarPartialSumFn hp (n + 1) f) M) p volume).toReal := hnorm_T
      _ ≤ (burkholderStar p.toReal - 1) * ‖b.proj (M + 1) f‖ := htoReal
      _ ≤ (burkholderStar p.toReal - 1) * ‖f‖ :=
          mul_le_mul_of_nonneg_left (norm_haarBasis_proj_le hp (M + 1) f) hp_star_sub_pos.le
  -- Step 4: Combine the `k = 0` and tail estimates.
  rw [hsum_eq, hsplit]
  calc ‖(θ' 0 * b.coord 0 f) • b 0 + ∑ k ∈ Finset.Ico 1 (M + 1), (θ' k * b.coord k f) • b k‖
      ≤ ‖(θ' 0 * b.coord 0 f) • b 0‖ +
          ‖∑ k ∈ Finset.Ico 1 (M + 1), (θ' k * b.coord k f) • b k‖ := norm_add_le _ _
    _ ≤ ‖f‖ + (burkholderStar p.toReal - 1) * ‖f‖ := add_le_add h0_bound htail_bound
    _ = burkholderStar p.toReal * ‖f‖ := by ring

/-- Every unit-bounded scalar multiplier of the Haar expansion of `f ∈ Lᵖ([0, 1])` (`1 < p < ∞`)
is unconditionally summable. -/
theorem summable_mul_haarBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure I)) {θ : ℕ → ℝ} (hθ : ∀ k, |θ k| ≤ 1) :
    Summable (fun k ↦ (θ k * (TauCeti.unitInterval.haarBasis ℝ p hp).coord k f) •
      TauCeti.unitInterval.haarBasis ℝ p hp k) := by
  let b := TauCeti.unitInterval.haarBasis ℝ p hp
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp₁
  have hstar_pos : 0 < burkholderStar p.toReal := by
    linarith [two_le_burkholderStar hp_real]
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  have htend : Tendsto (fun N ↦ ‖f - b.proj N f‖) atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := f) |>.sub (b.tendsto_proj f)
    simpa [sub_self] using hsub.norm
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htend.eventually (gt_mem_nhds (div_pos hε hstar_pos)))
  refine ⟨Finset.range N, fun B hB ↦ ?_⟩
  have hcoord : ∀ k ∈ B, b.coord k (f - b.proj N f) = b.coord k f := fun k hk ↦ by
    have hkN : N ≤ k := by
      by_contra hlt
      exact Finset.disjoint_left.mp hB hk (Finset.mem_range.mpr (not_le.mp hlt))
    have hproj_k : b.coord k (b.proj N f) = 0 := by
      rw [SchauderBasis.proj_apply, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [map_smul, b.ortho, hjk]
    rw [map_sub, hproj_k, sub_zero]
  have hsum_eq :
      ∑ k ∈ B, (θ k * b.coord k f) • b k =
        ∑ k ∈ B, (θ k * b.coord k (f - b.proj N f)) • b k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hcoord k hk]
  rw [hsum_eq]
  have hle := norm_sum_mul_haarBasis_le hp₁ hp (f - b.proj N f) B fun k _ ↦ hθ k
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (hN N le_rfl) hstar_pos).trans_eq
    (mul_div_cancel₀ ε hstar_pos.ne'))

/-- The Haar basis of `Lᵖ([0, 1])` (`1 < p < ∞`) is a `burkholderStar p.toReal`-unconditional
Schauder frame. -/
theorem isKunconditionalSchauderFrame_haarBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (hp : p ≠ ∞) :
    NormedSpace.IsKunconditionalSchauderFrame ℝ (burkholderStar p.toReal)
      (TauCeti.unitInterval.haarBasis ℝ p hp) (TauCeti.unitInterval.haarBasis ℝ p hp).coord := by
  let b := TauCeti.unitInterval.haarBasis ℝ p hp
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp₁
  have hstar_nn : 0 ≤ burkholderStar p.toReal := by
    linarith [two_le_burkholderStar hp_real]
  have hhasSum : ∀ f : Lp ℝ p (volume : Measure I),
      HasSum (fun k ↦ b.coord k f • b k) f := fun f ↦ by
    have hsum : Summable (fun k ↦ b.coord k f • b k) := by
      simpa only [one_mul] using
        summable_mul_haarBasis hp₁ hp f (θ := fun _ ↦ (1 : ℝ)) fun _ ↦ by norm_num
    obtain ⟨g, hg⟩ := hsum
    have hgf : g = f :=
      tendsto_nhds_unique hg.tendsto_sum_nat
        (by simpa [SchauderBasis.proj_apply] using b.tendsto_proj f)
    rwa [hgf] at hg
  refine NormedSpace.isKunconditionalSchauderFrame_iff.mpr
    ⟨NormedSpace.isUnconditionalSchauderFrame_iff.mpr hhasSum, hstar_nn, fun f θ hθ ↦ ?_⟩
  have hθ' : ∀ k, |θ k| ≤ 1 := fun k ↦ by simpa [Real.norm_eq_abs] using hθ k
  have hsum := summable_mul_haarBasis hp₁ hp f hθ'
  refine ⟨hsum, ?_⟩
  exact le_of_tendsto' hsum.hasSum.norm fun s ↦
    norm_sum_mul_haarBasis_le hp₁ hp f s fun k _ ↦ hθ' k

/-- The Haar basis of `Lᵖ([0, 1])` (`1 < p < ∞`) is an unconditional Schauder frame. -/
theorem isUnconditionalSchauderFrame_haarBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (hp : p ≠ ∞) :
    NormedSpace.IsUnconditionalSchauderFrame ℝ
      (TauCeti.unitInterval.haarBasis ℝ p hp) (TauCeti.unitInterval.haarBasis ℝ p hp).coord :=
  (isKunconditionalSchauderFrame_haarBasis p hp₁ hp).isUnconditionalSchauderFrame

/-- **Unconditional Haar Schauder basis of `Lᵖ([0, 1])` (`1 < p < ∞`)**: packages
`TauCeti.unitInterval.haarBasis ℝ p hp` as an `UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p volume)`. -/
@[expose]
def haarBasisUnconditional (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume : Measure I)) where
  basis := TauCeti.unitInterval.haarBasis ℝ p hp
  coord := (TauCeti.unitInterval.haarBasis ℝ p hp).coord
  ortho := (TauCeti.unitInterval.haarBasis ℝ p hp).ortho
  expansion f := (isUnconditionalSchauderFrame_haarBasis p hp₁ hp).hasSum f

/-- The `n`-th basis vector of `haarBasisUnconditional` agrees with
`TauCeti.unitInterval.haarBasis ℝ p hp n`. -/
@[simp, grind =]
theorem haarBasisUnconditional_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (n : ℕ) :
    haarBasisUnconditional p hp₁ hp n = TauCeti.unitInterval.haarBasis ℝ p hp n := rfl

/-- The `n`-th coordinate functional of `haarBasisUnconditional` agrees with
`(TauCeti.unitInterval.haarBasis ℝ p hp).coord n`. -/
@[simp, grind =]
theorem haarBasisUnconditional_coord (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (n : ℕ) :
    (haarBasisUnconditional p hp₁ hp).coord n =
      (TauCeti.unitInterval.haarBasis ℝ p hp).coord n := rfl

/-- Forgetting unconditionality from `haarBasisUnconditional` recovers
`TauCeti.unitInterval.haarBasis`. -/
@[simp]
theorem haarBasisUnconditional_toSchauderBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (hp : p ≠ ∞) :
    (haarBasisUnconditional p hp₁ hp).toSchauderBasis =
      TauCeti.unitInterval.haarBasis ℝ p hp := by
  ext n <;> simp

end UnconditionalLp

/-! ### Non-vacuity witness on `L²([0, 1])` -/

section Witness

/-- Explicit non-vacuity witness on `L²([0, 1])`: verifies `burkholderStar (2 : ℝ≥0∞).toReal = 2`,
`2`-unconditionality of the Haar basis in `L²([0, 1])`, and explicit Haar coordinates `1 / 2`,
`1 / 2`, `0, …` for the indicator of the left half-interval `[0, 1 / 2)`. -/
theorem haarBasis_two_unconditional_witness :
    burkholderStar (2 : ℝ≥0∞).toReal = 2 ∧
      NormedSpace.IsKunconditionalSchauderFrame ℝ 2
        (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num))
        (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num)).coord ∧
      ∃ f : Lp ℝ 2 (volume : Measure I),
        f ≠ 0 ∧
        (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num)).coord 0 f = 1 / 2 ∧
        (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num)).coord 1 f = 1 / 2 ∧
        (∀ k : ℕ, 2 ≤ k →
          (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num)).coord k f = 0) ∧
        ‖∑ k ∈ Finset.range 2,
          (((-1 : ℝ) ^ k) *
            (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num)).coord k f) •
            TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) k‖ ≤
          2 * ‖f‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2_real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hstar : burkholderStar (2 : ℝ≥0∞).toReal = 2 := by rw [h2_real, burkholderStar_two]
  have hp₁ : (1 : ℝ≥0∞) < 2 := by norm_num
  have hframe := isKunconditionalSchauderFrame_haarBasis 2 hp₁ h2_top
  rw [hstar] at hframe
  let b := TauCeti.unitInterval.haarBasis ℝ 2 h2_top
  let f : Lp ℝ 2 (volume : Measure I) :=
    indicatorConstLp 2 (TauCeti.unitInterval.measurableSet_dyadicCell 2)
      (measure_ne_top _ _) (1 : ℝ)
  have hf_eq : f = (1 / 2 : ℝ) • b 0 + (1 / 2 : ℝ) • b 1 := by
    refine Lp.ext ?_
    have hcell1 : TauCeti.unitInterval.dyadicCell 1 = Set.univ := by
      ext t
      rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx one_pos, Set.mem_preimage,
        Set.mem_singleton_iff]
      have hlt := TauCeti.unitInterval.cellIdx_lt one_pos t
      simp only [Nat.log_one_right, pow_zero, Nat.sub_self, Set.mem_univ, iff_true]
      omega
    filter_upwards [(indicatorConstLp_coeFn :
        ⇑f =ᵐ[volume] (TauCeti.unitInterval.dyadicCell 2).indicator (fun _ ↦ (1 : ℝ))),
      Lp.coeFn_add ((1 / 2 : ℝ) • b 0) ((1 / 2 : ℝ) • b 1),
      Lp.coeFn_smul (1 / 2 : ℝ) (b 0),
      Lp.coeFn_smul (1 / 2 : ℝ) (b 1),
      TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := 2) h2_top 0,
      TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := 2) h2_top 1] with t h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]
    simp only [RCLike.ofReal_real_eq_id, id_eq, TauCeti.unitInterval.haarFun_zero, Pi.one_apply,
      smul_eq_mul, mul_one]
    by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell 2
    · have ht1 : TauCeti.unitInterval.haarFun 1 t = 1 :=
        TauCeti.unitInterval.haarFun_eq_one one_pos ht
      rw [Set.indicator_of_mem ht, ht1]
      norm_num
    · have ht3 : t ∈ TauCeti.unitInterval.dyadicCell 3 := by
        have huniv : t ∈ TauCeti.unitInterval.dyadicCell 1 := hcell1 ▸ Set.mem_univ t
        rw [TauCeti.unitInterval.dyadicCell_eq_union one_pos, Set.mem_union] at huniv
        exact huniv.resolve_left ht
      have ht1 : TauCeti.unitInterval.haarFun 1 t = -1 :=
        TauCeti.unitInterval.haarFun_eq_neg_one one_pos ht3
      rw [Set.indicator_of_notMem ht, ht1]
      norm_num
  have hc0 : b.coord 0 f = 1 / 2 := by
    rw [hf_eq, map_add, map_smul, map_smul, b.ortho, b.ortho]
    simp
  have hc1 : b.coord 1 f = 1 / 2 := by
    rw [hf_eq, map_add, map_smul, map_smul, b.ortho, b.ortho]
    simp
  have hck : ∀ k : ℕ, 2 ≤ k → b.coord k f = 0 := fun k hk ↦ by
    rw [hf_eq, map_add, map_smul, map_smul, b.ortho, b.ortho]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    rw [hf0, map_zero] at hc0
    norm_num at hc0
  refine ⟨hstar, hframe, f, hf_ne, hc0, hc1, hck, ?_⟩
  exact hframe.norm_sum_mul_le (Finset.range 2) f (θ := fun k ↦ (-1 : ℝ) ^ k) fun k _ ↦ by
    simp

end Witness

end unitInterval

end MeasureTheory
