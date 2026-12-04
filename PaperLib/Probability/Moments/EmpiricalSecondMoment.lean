/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Empirical-Average Second-Moment Identity and Bounds in Hilbert Spaces

Second-moment centering identities and i.i.d. empirical-average moment identities and bounds for
square-integrable random vectors taking values in an arbitrary real or complex Hilbert space
(`𝕜` satisfying `[RCLike 𝕜]`, `E` satisfying `[NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
[CompleteSpace E] [NormedSpace ℝ E]`), without assuming `[SecondCountableTopology E]` or a prior
measurable space structure on `E`:

1. **Centering identity and upper bound**: for `g ∈ L²(ν)` on a probability space `(D, ν)`,
   `∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν = (∫ x, ‖g x‖ ^ 2 ∂ν) - ‖∫ y, g y ∂ν‖ ^ 2`
   and hence `∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν ≤ ∫ x, ‖g x‖ ^ 2 ∂ν`.
2. **Product-space empirical average identity and bounds**: for `0 < N` and
   `P := Measure.pi (fun _ : Fin N ↦ ν)`, exact `N⁻¹` variance scaling
   `∫ X, ‖(N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i) - ∫ y, g y ∂ν‖ ^ 2 ∂P =`
   `(N : ℝ)⁻¹ * ∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν`, together with the Bochner and extended
   nonnegative real (`lintegral`) second-moment upper bounds.
3. **Two-point sharpness witness**: uniform two-point `Bool` witness at `N = 2` attaining exact
   equality `1 / 2 > 0`.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_eq`:
  Hilbert-space centering identity for the squared norm deviation around the expectation.
- `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_le`:
  centering second-moment inequality `∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν ≤ ∫ x, ‖g x‖ ^ 2 ∂ν`.
- `PaperLib.ProbabilityTheory.pi_empirical_avg_integral_norm_sq_eq`:
  exact `N⁻¹` scaling of the expected squared norm deviation of an i.i.d. empirical average over
  `Measure.pi (fun _ : Fin N ↦ ν)` for `0 < N`, proved without separability assumptions on `E`.
- `PaperLib.ProbabilityTheory.pi_empirical_avg_integral_norm_sq_le`:
  Bochner second-moment upper bound `(N : ℝ)⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂ν` for i.i.d. empirical
  averages.
- `PaperLib.ProbabilityTheory.pi_empirical_avg_eNorm_sq_le`:
  extended nonnegative real (`lintegral`) upper bound for i.i.d. empirical averages.
- `PaperLib.ProbabilityTheory.exists_bool_pi_empirical_avg_eq`:
  non-vacuous two-point `Bool` witness at `N = 2` attaining strict equality `1 / 2 > 0`.

## References

* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.
* [S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*][boucheron_lugosi_massart_2013] (2013), Oxford University Press,
  doi:10.1093/acprof:oso/9780199535255.001.0001, ISBN 978-0-19-953525-5.
* [M. Ledoux and M. Talagrand, *Probability in Banach Spaces*][ledoux_talagrand_1991] (1991),
  Springer, doi:10.1007/978-3-642-20212-4, ISBN 978-3-642-20211-7.

## Tags

empirical average, second moment, variance, Hilbert space, product measure
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Centering identity and upper bound -/

section Centering

/-- **Hilbert-space centering identity**: for a probability measure `ν` and a square-integrable
vector-valued map `g : D → E` into a real or complex Hilbert space `E`,
`∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν = (∫ x, ‖g x‖ ^ 2 ∂ν) - ‖∫ y, g y ∂ν‖ ^ 2`. -/
theorem integral_norm_sub_integral_sq_eq
    (𝕜 : Type*) {D E : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedSpace ℝ E] {g : D → E} (hg : MemLp g 2 ν) :
    ∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν =
      (∫ x, ‖g x‖ ^ 2 ∂ν) - ‖∫ y, g y ∂ν‖ ^ 2 := by
  set c : E := ∫ y, g y ∂ν
  have hg1 : Integrable g ν := hg.integrable one_le_two
  have hg2 : Integrable (fun x ↦ ‖g x‖ ^ 2) ν := hg.norm.integrable_sq
  have hinner_int : Integrable (fun x ↦ ⟪c, g x⟫_𝕜) ν := (innerSL 𝕜 c).integrable_comp hg1
  have hcross_eq : (fun x ↦ RCLike.re ⟪g x, c⟫_𝕜) = fun x ↦ RCLike.reCLM ⟪c, g x⟫_𝕜 := by
    ext x
    rw [inner_re_symm, RCLike.reCLM_apply]
  have hcross_int : Integrable (fun x ↦ RCLike.re ⟪g x, c⟫_𝕜) ν := by
    rw [hcross_eq]
    exact RCLike.reCLM.integrable_comp hinner_int
  have hcross_val : ∫ x, RCLike.re ⟪g x, c⟫_𝕜 ∂ν = ‖c‖ ^ 2 := by
    rw [hcross_eq, RCLike.reCLM.integral_comp_comm hinner_int, integral_inner hg1 c,
      RCLike.reCLM_apply, inner_self_eq_norm_sq]
  have hsub_int : Integrable (fun x ↦ ‖g x‖ ^ 2 - 2 * RCLike.re ⟪g x, c⟫_𝕜) ν :=
    hg2.sub (hcross_int.const_mul 2)
  have hexp : ∀ x, ‖g x - c‖ ^ 2 = ‖g x‖ ^ 2 - 2 * RCLike.re ⟪g x, c⟫_𝕜 + ‖c‖ ^ 2 :=
    fun x ↦ norm_sub_sq (𝕜 := 𝕜) (g x) c
  simp_rw [hexp]
  rw [integral_add hsub_int (integrable_const (‖c‖ ^ 2)),
    integral_sub hg2 (hcross_int.const_mul 2), integral_const_mul, hcross_val,
    integral_const, probReal_univ, one_smul]
  ring

/-- **Hilbert-space centering upper bound**: for a probability measure `ν` and `g : D → E` with
`MemLp g 2 ν`, `∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν ≤ ∫ x, ‖g x‖ ^ 2 ∂ν`. -/
theorem integral_norm_sub_integral_sq_le
    (𝕜 : Type*) {D E : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedSpace ℝ E] {g : D → E} (hg : MemLp g 2 ν) :
    ∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν ≤ ∫ x, ‖g x‖ ^ 2 ∂ν := by
  rw [integral_norm_sub_integral_sq_eq 𝕜 hg]
  exact sub_le_self _ (sq_nonneg _)

end Centering

/-! ### Section 2: Empirical-average second-moment identity and bounds -/

section EmpiricalAverage

private noncomputable def realInnerBilinCLM (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ RCLike.re ⟪u, v⟫_𝕜
          map_add' := fun x y ↦ by rw [inner_add_right, map_add]
          map_smul' := fun r x ↦ by
            let phi : E →+ ℝ :=
              { toFun := fun v ↦ RCLike.re ⟪u, v⟫_𝕜
                map_zero' := by simp
                map_add' := fun a b ↦ by rw [inner_add_right, map_add] }
            have hcont : Continuous phi :=
              RCLike.reCLM.continuous.comp (continuous_const.inner continuous_id)
            simpa [phi] using map_real_smul phi hcont r x }
      map_add' := fun x y ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left, map_add]
      map_smul' := fun r x ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        let psi : E →+ ℝ :=
          { toFun := fun u ↦ RCLike.re ⟪u, v⟫_𝕜
            map_zero' := by simp
            map_add' := fun a b ↦ by rw [inner_add_left, map_add] }
        have hcont : Continuous psi :=
          RCLike.reCLM.continuous.comp (continuous_id.inner continuous_const)
        simpa [psi] using map_real_smul psi hcont r x }
    1
    (fun u v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm u v))

private lemma realInnerBilinCLM_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] (u v : E) :
    realInnerBilinCLM 𝕜 E u v = RCLike.re ⟪u, v⟫_𝕜 := rfl

private lemma memLp_pi_empirical_avg_sub
    {D 𝕜 E : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (N : ℕ) {g : D → E}
    (hg : MemLp g 2 ν) (c : E) :
    MemLp (fun X : Fin N → D ↦ ((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - c) 2
      (Measure.pi (fun _ : Fin N ↦ ν)) := by
  have hcomp : ∀ i : Fin N,
      MemLp (fun X : Fin N → D ↦ g (X i)) 2 (Measure.pi (fun _ : Fin N ↦ ν)) := fun i ↦
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ ν) i)
  have hsum :
      MemLp (fun X : Fin N → D ↦ ∑ i : Fin N, g (X i)) 2 (Measure.pi (fun _ : Fin N ↦ ν)) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hcomp i
  exact (hsum.const_smul ((N : 𝕜)⁻¹)).sub (memLp_const c)

/-- **Hilbert-space i.i.d. empirical-average second-moment identity**: for `0 < N`, a probability
measure `ν` on `D`, and `g : D → E` in `L²(ν)` taking values in an arbitrary real or complex
Hilbert space `E` (without separability assumptions),
`∫ X, ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - ∫ y, g y ∂ν‖ ^ 2 ∂P =`
`(N : ℝ)⁻¹ * ∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν`, where `P = Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem pi_empirical_avg_integral_norm_sq_eq
    {D 𝕜 E : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) {g : D → E} (hg : MemLp g 2 ν) :
    ∫ X : Fin N → D, ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - ∫ y, g y ∂ν‖ ^ 2
        ∂(Measure.pi (fun _ : Fin N ↦ ν)) =
      (N : ℝ)⁻¹ * ∫ x, ‖g x - ∫ y, g y ∂ν‖ ^ 2 ∂ν := by
  set P : Measure (Fin N → D) := Measure.pi (fun _ : Fin N ↦ ν)
  set c : E := ∫ y, g y ∂ν
  let h : D → E := fun x ↦ g x - c
  have hg1 : Integrable g ν := hg.integrable one_le_two
  have hh_lp : MemLp h 2 ν := hg.sub (memLp_const c)
  have hh_mean : ∫ x, h x ∂ν = 0 := by
    simp only [h]
    rw [integral_sub hg1 (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hN_k : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_r : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsub_eq : ∀ X : Fin N → D,
      ((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - c = (N : 𝕜)⁻¹ • ∑ i : Fin N, h (X i) := by
    intro X
    have hsum_sub : ∑ i : Fin N, h (X i) = (∑ i : Fin N, g (X i)) - (N : 𝕜) • c := by
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul 𝕜 N c]
    rw [hsum_sub, smul_sub, smul_smul, inv_mul_cancel₀ hN_k, one_smul]
  have hnorm_eq : ∀ X : Fin N → D,
      ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - c‖ ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, RCLike.re ⟪h (X i), h (X j)⟫_𝕜 := by
    intro X
    rw [hsub_eq X, norm_smul, norm_inv, RCLike.norm_natCast, mul_pow, norm_sq_eq_re_inner (𝕜 := 𝕜),
      sum_inner]
    simp_rw [inner_sum, map_sum]
  have hmp : ∀ i : Fin N, MeasurePreserving (Function.eval i) P ν :=
    fun i ↦ measurePreserving_eval (fun _ : Fin N ↦ ν) i
  have hh_lp_pi : ∀ i : Fin N, MemLp (fun X : Fin N → D ↦ h (X i)) 2 P :=
    fun i ↦ hh_lp.comp_measurePreserving (hmp i)
  have hh1_pi : ∀ i : Fin N, Integrable (fun X : Fin N → D ↦ h (X i)) P :=
    fun i ↦ (hh_lp_pi i).integrable one_le_two
  have hh_mean_pi : ∀ i : Fin N, ∫ X : Fin N → D, h (X i) ∂P = 0 := by
    intro i
    have hmap : Measure.map (Function.eval i) P = ν := (hmp i).map_eq
    have haesm : AEStronglyMeasurable h (Measure.map (Function.eval i) P) := by
      rw [hmap]
      exact hh_lp.aestronglyMeasurable
    have hint_eq := integral_map (hmp i).measurable.aemeasurable haesm
    rw [hmap, hh_mean] at hint_eq
    exact hint_eq.symm
  have hdiag_val : ∀ i : Fin N,
      ∫ X : Fin N → D, RCLike.re ⟪h (X i), h (X i)⟫_𝕜 ∂P = ∫ x, ‖h x‖ ^ 2 ∂ν := by
    intro i
    simp_rw [← norm_sq_eq_re_inner (𝕜 := 𝕜)]
    have hmap : Measure.map (Function.eval i) P = ν := (hmp i).map_eq
    have haesm : AEStronglyMeasurable (fun x ↦ ‖h x‖ ^ 2) (Measure.map (Function.eval i) P) := by
      rw [hmap]
      exact hh_lp.norm.integrable_sq.aestronglyMeasurable
    have hint_eq := integral_map (hmp i).measurable.aemeasurable haesm
    rw [hmap] at hint_eq
    exact hint_eq.symm
  have hterm_int : ∀ i j : Fin N,
      Integrable (fun X : Fin N → D ↦ RCLike.re ⟪h (X i), h (X j)⟫_𝕜) P := by
    intro i j
    have hdom : Integrable (fun X : Fin N → D ↦ ‖h (X i)‖ * ‖h (X j)‖) P :=
      (hh_lp_pi i).norm.integrable_mul (hh_lp_pi j).norm
    have haesm : AEStronglyMeasurable (fun X : Fin N → D ↦ RCLike.re ⟪h (X i), h (X j)⟫_𝕜) P :=
      RCLike.reCLM.continuous.comp_aestronglyMeasurable
        (continuous_inner.comp_aestronglyMeasurable₂
          (hh_lp_pi i).aestronglyMeasurable (hh_lp_pi j).aestronglyMeasurable)
    refine hdom.mono' haesm (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hcross_zero : ∀ {i j : Fin N}, i ≠ j →
      ∫ X : Fin N → D, RCLike.re ⟪h (X i), h (X j)⟫_𝕜 ∂P = 0 := by
    intro i j hij
    let mE : MeasurableSpace E := borel E
    have hBE : BorelSpace E := ⟨rfl⟩
    let h' : D → E := hh_lp.aestronglyMeasurable.mk h
    have hh'_sm : StronglyMeasurable h' := hh_lp.aestronglyMeasurable.stronglyMeasurable_mk
    have hh_ae : h =ᵐ[ν] h' := hh_lp.aestronglyMeasurable.ae_eq_mk
    have hh'_aem : AEMeasurable h' ν := hh'_sm.aemeasurable
    have hind_all : ProbabilityTheory.iIndepFun (fun k (X : Fin N → D) ↦ h' (X k)) P :=
      ProbabilityTheory.iIndepFun_pi (fun _ ↦ hh'_aem)
    have hind_ij :
        ProbabilityTheory.IndepFun
          (fun X : Fin N → D ↦ h' (X i)) (fun X : Fin N → D ↦ h' (X j)) P :=
      hind_all.indepFun hij
    have hae_pi : ∀ k : Fin N, (fun X : Fin N → D ↦ h (X k)) =ᵐ[P] fun X : Fin N → D ↦ h' (X k) :=
      fun k ↦ (hmp k).quasiMeasurePreserving.ae_eq_comp hh_ae
    have hh'1 : ∀ k : Fin N, Integrable (fun X : Fin N → D ↦ h' (X k)) P :=
      fun k ↦ (hh1_pi k).congr (hae_pi k)
    have hh'_mean : ∀ k : Fin N, ∫ X : Fin N → D, h' (X k) ∂P = 0 := by
      intro k
      rw [← integral_congr_ae (hae_pi k)]
      exact hh_mean_pi k
    have hcongr_inner : (fun X : Fin N → D ↦ RCLike.re ⟪h (X i), h (X j)⟫_𝕜) =ᵐ[P]
        fun X : Fin N → D ↦ realInnerBilinCLM 𝕜 E (h' (X i)) (h' (X j)) := by
      filter_upwards [hae_pi i, hae_pi j] with X hXi hXj
      rw [realInnerBilinCLM_apply, ← hXi, ← hXj]
    rw [integral_congr_ae hcongr_inner,
      hind_ij.integral_bilin (hh'1 i) (hh'1 j) (realInnerBilinCLM 𝕜 E),
      hh'_mean i, hh'_mean j]
    simp
  simp_rw [hnorm_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  have hinner_sum_eq : ∀ i : Fin N,
      (∫ X : Fin N → D, ∑ j : Fin N, RCLike.re ⟪h (X i), h (X j)⟫_𝕜 ∂P) =
        ∫ x, ‖h x‖ ^ 2 ∂ν := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    have hterm_ite : ∀ j : Fin N,
        (∫ X : Fin N → D, RCLike.re ⟪h (X i), h (X j)⟫_𝕜 ∂P) =
          if j = i then ∫ x, ‖h x‖ ^ 2 ∂ν else 0 := by
      intro j
      split_ifs with hji
      · rw [hji]
        exact hdiag_val i
      · exact hcross_zero (Ne.symm hji)
    simp_rw [hterm_ite, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  simp_rw [hinner_sum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [h]
  field_simp [hN_r]

/-- **Hilbert-space i.i.d. empirical-average second-moment upper bound**: for `0 < N`, a
probability measure `ν` on `D`, and `g : D → E` with `MemLp g 2 ν`,
`∫ X, ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - ∫ y, g y ∂ν‖ ^ 2 ∂P ≤`
`(N : ℝ)⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂ν`, where `P = Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem pi_empirical_avg_integral_norm_sq_le
    {D 𝕜 E : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) {g : D → E} (hg : MemLp g 2 ν) :
    ∫ X : Fin N → D, ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - ∫ y, g y ∂ν‖ ^ 2
        ∂(Measure.pi (fun _ : Fin N ↦ ν)) ≤
      (N : ℝ)⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂ν := by
  rw [pi_empirical_avg_integral_norm_sq_eq hN hg]
  exact mul_le_mul_of_nonneg_left (integral_norm_sub_integral_sq_le 𝕜 hg) (by positivity)

/-- **Extended nonnegative (`lintegral`) empirical-average second-moment upper bound**: for `0 < N`,
a probability measure `ν` on `D`, and `g : D → E` with `MemLp g 2 ν`,
`∫⁻ X, ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - ∫ y, g y ∂ν‖ₑ ^ (2 : ℝ) ∂P ≤`
`ENNReal.ofReal ((N : ℝ)⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂ν)`, where `P = Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem pi_empirical_avg_eNorm_sq_le
    {D 𝕜 E : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) {g : D → E} (hg : MemLp g 2 ν) :
    ∫⁻ X : Fin N → D,
        ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - ∫ y, g y ∂ν‖ₑ ^ (2 : ℝ)
        ∂(Measure.pi (fun _ : Fin N ↦ ν)) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂ν) := by
  set P : Measure (Fin N → D) := Measure.pi (fun _ : Fin N ↦ ν)
  set c : E := ∫ y, g y ∂ν
  have hsq_int :
      Integrable (fun X : Fin N → D ↦ ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - c‖ ^ 2) P :=
    (memLp_pi_empirical_avg_sub (𝕜 := 𝕜) N hg c).norm.integrable_sq
  have hpt : (fun X : Fin N → D ↦
        ‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - c‖ₑ ^ (2 : ℝ)) =
      fun X : Fin N → D ↦ ENNReal.ofReal (‖((N : 𝕜)⁻¹ • ∑ i : Fin N, g (X i)) - c‖ ^ 2) := by
    ext X
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hsq_int (Filter.Eventually.of_forall fun _ ↦
    sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pi_empirical_avg_integral_norm_sq_le hN hg)

end EmpiricalAverage

/-! ### Section 3: Non-vacuity and sharpness witnesses -/

section Witnesses

private def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) <| by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private def uniformBoolMeasure : Measure Bool :=
  uniformBoolPMF.toMeasure

private def rademacherBool (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure :=
  show IsProbabilityMeasure uniformBoolPMF.toMeasure from inferInstance

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (f true + f false) / 2 := by
  rw [uniformBoolMeasure, PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [uniformBoolPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  ring

/-- **Two-point non-vacuity and sharpness witness**: on `Bool` equipped with the uniform
two-point probability measure `ν` and `g = rademacherBool` (`±1`), the empirical average at
`N = 2` satisfies strict positive equality
`∫ X, ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, g (X i) - ∫ y, g y ∂ν‖ ^ 2 ∂(Measure.pi (fun _ : Fin 2 ↦ ν)) =`
`1 / 2 > 0`, attaining exact equality in `pi_empirical_avg_integral_norm_sq_le`. -/
theorem exists_bool_pi_empirical_avg_eq :
    ∃ (ν : Measure Bool) (g : Bool → ℝ),
      IsProbabilityMeasure ν ∧ MemLp g 2 ν ∧
      (∫ X : Fin 2 → Bool,
          ‖((2 : ℝ)⁻¹ • ∑ i : Fin 2, g (X i)) - ∫ y, g y ∂ν‖ ^ 2
          ∂(Measure.pi (fun _ : Fin 2 ↦ ν)) =
        (2 : ℝ)⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂ν) ∧
      (∫ X : Fin 2 → Bool,
          ‖((2 : ℝ)⁻¹ • ∑ i : Fin 2, g (X i)) - ∫ y, g y ∂ν‖ ^ 2
          ∂(Measure.pi (fun _ : Fin 2 ↦ ν)) = 1 / 2) ∧
      0 < ∫ X : Fin 2 → Bool,
          ‖((2 : ℝ)⁻¹ • ∑ i : Fin 2, g (X i)) - ∫ y, g y ∂ν‖ ^ 2
          ∂(Measure.pi (fun _ : Fin 2 ↦ ν)) := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  have hLp : MemLp rademacherBool 2 uniformBoolMeasure := MemLp.of_discrete
  have hmean : ∫ y, rademacherBool y ∂uniformBoolMeasure = 0 := by
    rw [integral_uniformBoolMeasure]
    norm_num [rademacherBool]
  have hsq : ∫ x, ‖rademacherBool x‖ ^ 2 ∂uniformBoolMeasure = 1 := by
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [integral_uniformBoolMeasure]
    norm_num [rademacherBool]
  have heq := pi_empirical_avg_integral_norm_sq_eq (𝕜 := ℝ) (N := 2) (by decide) hLp
  simp only [Nat.cast_ofNat] at heq
  rw [hmean] at heq
  have hcent : ∫ x, ‖rademacherBool x - 0‖ ^ 2 ∂uniformBoolMeasure = 1 := by
    simpa only [sub_zero] using hsq
  have hval :
      ∫ X : Fin 2 → Bool,
          ‖((2 : ℝ)⁻¹ • ∑ i : Fin 2, rademacherBool (X i)) -
              ∫ y, rademacherBool y ∂uniformBoolMeasure‖ ^ 2
          ∂(Measure.pi (fun _ : Fin 2 ↦ uniformBoolMeasure)) = 1 / 2 := by
    rw [hmean, heq, hcent]
    norm_num
  refine ⟨uniformBoolMeasure, rademacherBool, hprob, hLp, ?_, hval, ?_⟩
  · rw [hval, hsq]
    norm_num
  · rw [hval]
    norm_num

-- Non-centered complex-Hilbert check: on `Bool` with `g b = if b then (2 : ℂ) else 0`,
-- strict centering drop occurs (`∫ ‖g - ∫ g‖² = 1 < 2 = ∫ ‖g‖²`) and `N = 2` empirical average
-- satisfies the `lintegral` bound strictly (`ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal 1`).
example :
    (∫ x, ‖(fun b : Bool ↦ if b then (2 : ℂ) else 0) x -
        ∫ y, (fun b : Bool ↦ if b then (2 : ℂ) else 0) y ∂uniformBoolMeasure‖ ^ 2
        ∂uniformBoolMeasure = 1) ∧
      ∫⁻ X : Fin 2 → Bool,
          ‖((2 : ℂ)⁻¹ • ∑ i : Fin 2, (fun b : Bool ↦ if b then (2 : ℂ) else 0) (X i)) -
              ∫ y, (fun b : Bool ↦ if b then (2 : ℂ) else 0) y ∂uniformBoolMeasure‖ₑ ^ (2 : ℝ)
          ∂(Measure.pi (fun _ : Fin 2 ↦ uniformBoolMeasure)) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ *
          ∫ x, ‖(fun b : Bool ↦ if b then (2 : ℂ) else 0) x‖ ^ 2 ∂uniformBoolMeasure) := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let gC : Bool → ℂ := fun b ↦ if b then 2 else 0
  have hLp : MemLp gC 2 uniformBoolMeasure := MemLp.of_discrete
  refine ⟨?_, ?_⟩
  · rw [integral_norm_sub_integral_sq_eq ℂ hLp]
    have hm : ∫ y, gC y ∂uniformBoolMeasure = 1 := by
      rw [uniformBoolMeasure, PMF.integral_eq_sum, Fintype.sum_bool]
      simp only [uniformBoolPMF, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), gC]
      norm_num [Complex.real_smul]
    have hs : ∫ x, ‖gC x‖ ^ 2 ∂uniformBoolMeasure = 2 := by
      rw [integral_uniformBoolMeasure]
      norm_num [gC]
    rw [hm, hs]
    norm_num
  · have hle := pi_empirical_avg_eNorm_sq_le (𝕜 := ℂ) (N := 2) (by decide) hLp
    simpa only [Nat.cast_ofNat] using hle

end Witnesses

end PaperLib.ProbabilityTheory
