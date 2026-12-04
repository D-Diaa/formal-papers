module

public import PaperLib.Probability.Copula.Multivariate.Survival
public import PaperLib.Probability.Copula.Multivariate.Measure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.Copula.Multivariate.FrechetLower
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Partial Survival Flips, Coordinate Permutations, and Sklar Transformations

This module develops coordinatewise partial-survival flips `MultivariateCopula.flipSet` on
multivariate `d`-copulas, pushforward characterizations of `C.flipSet S` and `C.perm σ` on the
canonical copula measure `MultivariateCopula.measure`, multivariate Sklar transformation theorems
under mixed strictly monotone / strictly anti-monotone coordinate transformations and coordinate
permutations, extreme comonotonic / antimonotonic dependence characterizations, weak-convergence
continuity of `multivariateSklarCopula`, and explicit family and atomic non-invariance witnesses.
All results in this module hold under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.MultivariateCopula.flipSet`,
  `ProbabilityTheory.MultivariateCopula.flipSet_def`,
  `ProbabilityTheory.MultivariateCopula.flipSet_apply`,
  `ProbabilityTheory.MultivariateCopula.hyperrectVol_flipSet`,
  `ProbabilityTheory.MultivariateCopula.flipSet_empty`,
  `ProbabilityTheory.MultivariateCopula.flipSet_univ`,
  `ProbabilityTheory.MultivariateCopula.flipSet_flipSet_symmDiff`,
  `ProbabilityTheory.MultivariateCopula.flipSet_flipSet`,
  `ProbabilityTheory.MultivariateCopula.flipSet_indep`,
  `ProbabilityTheory.MultivariateCopula.equivBivariate_frechetUpper_flipSet_one`:
  partial survival operator `C.flipSet S`, hyperrectangle volume duality, involution and
  symmetric-difference laws, and planar Fréchet–Hoeffding lower-bound identification.
* `ProbabilityTheory.MultivariateCopula.measure_flipSet`,
  `ProbabilityTheory.MultivariateCopula.measure_perm`,
  `ProbabilityTheory.MultivariateCopula.measure_perm_inv`:
  pushforward identifications for canonical measures of flipped and permuted copulas.
* `ProbabilityTheory.nullSingletonClass_map_strictAnti`,
  `ProbabilityTheory.nullSingletonClass_map_eval_pi_map_monotone`,
  `ProbabilityTheory.multivariateSklarCopula_map_pi_map_monotone`,
  `ProbabilityTheory.isProbabilityMeasure_map_comp_perm`,
  `ProbabilityTheory.nullSingletonClass_map_eval_comp_perm`,
  `ProbabilityTheory.multivariateSklarCopula_map_comp_perm`:
  Sklar transformation formulas under mixed strictly monotone / strictly anti-monotone
  coordinate maps and coordinate permutations.
* `ProbabilityTheory.multivariateSklarCopula_eq_flipSet_frechetUpper_of_ae_comp`,
  `ProbabilityTheory.MultivariateCopula.eq_frechetUpper_two_iff_ae_eq`,
  `ProbabilityTheory.MultivariateCopula.eq_frechetUpper_two_flipSet_one_iff_ae_eq`:
  almost-sure monotone/antimonotone dependence characterizations of `(frechetUpper d).flipSet S`
  and planar Fréchet–Hoeffding bounds.
* `ProbabilityTheory.tendsto_multivariateSklarCopula_apply`,
  `ProbabilityTheory.tendsto_multivariateSklarCopula_measure`:
  weak-convergence continuity of `multivariateSklarCopula` and its canonical measure.
* `ProbabilityTheory.MultivariateCopula.flipSet_fgm`,
  `ProbabilityTheory.MultivariateCopula.flipSet_fgm_zero_singleton`,
  `ProbabilityTheory.MultivariateCopula.fgm_flipSet_singleton_ne_self`,
  `ProbabilityTheory.not_isMultivariateCopula_sublevel_dirac`,
  `ProbabilityTheory.dirac_strictMono_nonunique_witness`:
  explicit FGM flip formulas and atomic non-invariance / non-uniqueness witnesses.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

namespace MultivariateCopula

/-! ### 1. Partial Survival (`flipSet`) Operator and Hyperrectangle Duality -/

private lemma sum_finset_split {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]
    (k : ι) (f : Finset ι → G) :
    ∑ S : Finset ι, f S = ∑ T ∈ (Finset.univ.erase k).powerset, (f T + f (insert k T)) := by
  conv_lhs =>
    rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ k),
      Finset.sum_powerset_insert (Finset.notMem_erase k _), ← Finset.sum_add_distrib]

private def flipSetFun {d : ℕ} (F : (Fin d → unitInterval) → ℝ) (S : Finset (Fin d))
    (u : Fin d → unitInterval) : ℝ :=
  hyperrectVol F
    (fun i ↦ if i ∈ S then unitInterval.symm (u i) else 0)
    (fun i ↦ if i ∈ S then 1 else u i)

private lemma hyperrectVol_flipSetFun {d : ℕ} (F : (Fin d → unitInterval) → ℝ)
    (S : Finset (Fin d)) (a b : Fin d → unitInterval) :
    hyperrectVol (flipSetFun F S) a b =
      hyperrectVol F
        (fun i ↦ if i ∈ S then unitInterval.symm (b i) else a i)
        (fun i ↦ if i ∈ S then unitInterval.symm (a i) else b i) := by
  simp only [hyperrectVol_def, flipSetFun, Finset.mul_sum]
  rw [Finset.sum_comm]
  let aL (u : Fin d → unitInterval) (i : Fin d) : unitInterval :=
    if i ∈ S then unitInterval.symm (u i) else 0
  let bL (u : Fin d → unitInterval) (i : Fin d) : unitInterval :=
    if i ∈ S then 1 else u i
  have hcomm :
      (∑ U : Finset (Fin d), ∑ T : Finset (Fin d),
          (-1 : ℝ) ^ T.card * ((-1 : ℝ) ^ U.card *
            F (boxVertex (aL (boxVertex a b T)) (bL (boxVertex a b T)) U))) =
        ∑ U : Finset (Fin d), (-1 : ℝ) ^ U.card *
          ∑ T : Finset (Fin d),
            (-1 : ℝ) ^ T.card *
              F (boxVertex (aL (boxVertex a b T)) (bL (boxVertex a b T)) U) := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hcomm]
  rw [Finset.sum_eq_single S]
  · let e : Finset (Fin d) ≃ Finset (Fin d) :=
      { toFun := fun T ↦ symmDiff T S
        invFun := fun T ↦ symmDiff T S
        left_inv := fun T ↦ by ext i; simp
        right_inv := fun T ↦ by ext i; simp }
    rw [← Equiv.sum_comp e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hvert :
        boxVertex (aL (boxVertex a b (e T))) (bL (boxVertex a b (e T))) S =
          boxVertex
            (fun i ↦ if i ∈ S then unitInterval.symm (b i) else a i)
            (fun i ↦ if i ∈ S then unitInterval.symm (a i) else b i) T := by
      ext i
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
        simp [e, aL, bL, boxVertex_apply, Finset.mem_symmDiff, hiS, hiT]
    have hcard : S.card + (e T).card = T.card + 2 * (S \ T).card := by
      have h1 : (symmDiff T S).card = (T \ S).card + (S \ T).card := by
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have h2 := Finset.card_sdiff_add_card_inter T S
      have h3 := Finset.card_sdiff_add_card_inter S T
      rw [Finset.inter_comm] at h3
      change S.card + (symmDiff T S).card = T.card + 2 * (S \ T).card
      omega
    have hpow : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ (e T).card = (-1 : ℝ) ^ T.card := by
      rw [← pow_add, hcard, pow_add, pow_mul]
      norm_num
    rw [hvert, ← mul_assoc, hpow]
  · intro U _ hUS
    have hne : (symmDiff U S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
      hUS (Finset.ext fun x ↦ iff_iff_implies_and_implies.mpr
        (by simpa [Finset.mem_symmDiff] using Finset.ext_iff.mp he x))
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_symmDiff] at hj
    have hzero :
        (∑ T : Finset (Fin d), (-1 : ℝ) ^ T.card *
          F (boxVertex (aL (boxVertex a b T)) (bL (boxVertex a b T)) U)) = 0 := by
      rw [sum_finset_split j]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hjT := Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase j _)
      have hvert :
          boxVertex (aL (boxVertex a b (insert j T))) (bL (boxVertex a b (insert j T))) U =
            boxVertex (aL (boxVertex a b T)) (bL (boxVertex a b T)) U := by
        ext i
        rcases eq_or_ne i j with rfl | hij
        · rcases hj with ⟨hjU, hjS⟩ | ⟨hjU, hjS⟩ <;> simp [aL, bL, boxVertex_apply, hjU, hjS]
        · simp [aL, bL, boxVertex_apply, hij]
      rw [Finset.card_insert_of_notMem hjT, pow_succ, hvert]
      ring
    rw [hzero, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ S)).elim

/-- The **partial survival / coordinate-flip operator** `C.flipSet S` on a `d`-copula `C`,
reversing the orientation (`u_i ↦ 1 - u_i`) of all coordinates `i ∈ S` while preserving
coordinates `i ∉ S`. -/
def flipSet {d : ℕ} (S : Finset (Fin d)) (C : MultivariateCopula d) : MultivariateCopula d where
  toFun := flipSetFun C S
  grounded' := by
    rintro u ⟨i, hi⟩
    rw [flipSetFun]
    refine hyperrectVol_eq_zero_of_eq C (k := i) ?_
    by_cases hiS : i ∈ S <;> simp [hiS, hi]
  uniform_margin' i t := by
    let a : Fin d → unitInterval :=
      fun j ↦ if j ∈ S then unitInterval.symm (Function.update (1 : Fin d → unitInterval) i t j)
        else 0
    let b : Fin d → unitInterval :=
      fun j ↦ if j ∈ S then 1 else Function.update (1 : Fin d → unitInterval) i t j
    have ha_ne {j : Fin d} (hji : j ≠ i) : a j = 0 := by
      simp [a, Function.update_of_ne hji]
    have hb_ne {j : Fin d} (hji : j ≠ i) : b j = 1 := by
      simp [b, Function.update_of_ne hji]
    have hpair : ({∅, {i}} : Finset (Finset (Fin d))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum :
        hyperrectVol C a b =
          ∑ T ∈ ({∅, {i}} : Finset (Finset (Fin d))),
            (-1 : ℝ) ^ T.card * C (boxVertex a b T) := by
      rw [hyperrectVol_def]
      symm
      refine Finset.sum_subset hpair fun T _ hT ↦ ?_
      have hex : ∃ j ∈ T, j ≠ i := by
        by_contra h
        push Not at h
        have hsub : T ⊆ {i} := fun j hj ↦ Finset.mem_singleton.mpr (h j hj)
        rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp at hT
      obtain ⟨j, hjT, hji⟩ := hex
      have hzero : boxVertex a b T j = 0 := by simp [boxVertex_apply, hjT, ha_ne hji]
      rw [C.map_eq_zero_of_apply_eq_zero hzero, mul_zero]
    rw [flipSetFun, hsum, Finset.sum_pair (Finset.singleton_ne_empty i).symm]
    have hv_empty : boxVertex a b ∅ = Function.update (1 : Fin d → unitInterval) i (b i) := by
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [boxVertex_apply, hb_ne hji, hji]
    have hv_sing : boxVertex a b {i} = Function.update (1 : Fin d → unitInterval) i (a i) := by
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp [boxVertex_apply]
      · simp [boxVertex_apply, hb_ne hji, hji]
    rw [Finset.card_empty, pow_zero, one_mul, hv_empty, hv_sing,
      Finset.card_singleton, pow_one, C.uniform_margin, C.uniform_margin]
    by_cases hiS : i ∈ S
    · simp only [a, b, hiS, ↓reduceIte, Function.update_self, Set.Icc.coe_one,
        unitInterval.coe_symm_eq]
      ring
    · simp only [a, b, hiS, ↓reduceIte, Function.update_self, Set.Icc.coe_zero]
      ring
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_flipSetFun]
    refine C.hyperrectVol_nonneg fun i ↦ ?_
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      exact unitInterval.symm_le_symm.mpr (hab i)
    · simp only [hiS, ↓reduceIte]
      exact hab i

/-- Definitional unfolding of `MultivariateCopula.flipSet`. -/
theorem flipSet_def {d : ℕ} (S : Finset (Fin d)) (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    C.flipSet S u =
      hyperrectVol C
        (fun i ↦ if i ∈ S then unitInterval.symm (u i) else 0)
        (fun i ↦ if i ∈ S then 1 else u i) := by
  rw [← toFun_eq_coe]; rfl

/-- Pointwise evaluation of `MultivariateCopula.flipSet`. -/
@[simp, grind =]
theorem flipSet_apply {d : ℕ} (S : Finset (Fin d)) (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    C.flipSet S u =
      hyperrectVol C
        (fun i ↦ if i ∈ S then unitInterval.symm (u i) else 0)
        (fun i ↦ if i ∈ S then 1 else u i) := by
  rw [← toFun_eq_coe]; rfl

/-- **Hyperrectangle volume duality** for `MultivariateCopula.flipSet`:
`V_{C.flipSet S}([a, b])` flips the interval `[a i, b i]` to `[1 - b i, 1 - a i]` for `i ∈ S`.
-/
theorem hyperrectVol_flipSet {d : ℕ} (S : Finset (Fin d)) (C : MultivariateCopula d)
    (a b : Fin d → unitInterval) :
    hyperrectVol (C.flipSet S) a b =
      hyperrectVol C
        (fun i ↦ if i ∈ S then unitInterval.symm (b i) else a i)
        (fun i ↦ if i ∈ S then unitInterval.symm (a i) else b i) := by
  have hfun : (C.flipSet S : (Fin d → unitInterval) → ℝ) = flipSetFun C S :=
    funext fun u ↦ C.flipSet_apply S u
  rw [hfun]
  exact hyperrectVol_flipSetFun C S a b

/-- Flipping the empty coordinate set leaves a copula unchanged. -/
@[simp]
theorem flipSet_empty {d : ℕ} (C : MultivariateCopula d) : C.flipSet ∅ = C := by
  ext u
  rw [flipSet_apply]
  have ha : (fun i : Fin d ↦ if i ∈ (∅ : Finset (Fin d)) then unitInterval.symm (u i) else 0) =
      0 := by
    ext i; simp
  have hb : (fun i : Fin d ↦ if i ∈ (∅ : Finset (Fin d)) then 1 else u i) = u := by
    ext i; simp
  rw [ha, hb, hyperrectVol_zero_left]

/-- Flipping all coordinates produces the multivariate survival copula `C.survival`. -/
@[simp]
theorem flipSet_univ {d : ℕ} (C : MultivariateCopula d) : C.flipSet Finset.univ = C.survival := by
  ext u
  rw [flipSet_apply, survival_apply]
  have h1 : (fun _ : Fin d ↦ (1 : unitInterval)) = 1 := rfl
  simp [h1]

/-- Sequential coordinate flips combine by symmetric difference:
`flipSet T (C.flipSet S) = C.flipSet (symmDiff S T)`. -/
theorem flipSet_flipSet_symmDiff {d : ℕ} (S T : Finset (Fin d)) (C : MultivariateCopula d) :
    (C.flipSet S).flipSet T = C.flipSet (symmDiff S T) := by
  ext u
  rw [flipSet_apply, hyperrectVol_flipSet, flipSet_apply]
  congr 1 <;> ext i <;> by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hiS, hiT]

/-- Flipping the same coordinate set `S` twice restores `C`. -/
@[simp]
theorem flipSet_flipSet {d : ℕ} (S : Finset (Fin d)) (C : MultivariateCopula d) :
    (C.flipSet S).flipSet S = C := by
  rw [flipSet_flipSet_symmDiff, symmDiff_self, Finset.bot_eq_empty, flipSet_empty]

/-- The independence copula `indep d` is invariant under every partial survival flip. -/
@[simp]
theorem flipSet_indep {d : ℕ} (S : Finset (Fin d)) : (indep d).flipSet S = indep d := by
  ext u
  rw [flipSet_apply, hyperrectVol_indep, indep_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [hi, unitInterval.coe_symm_eq]
  · simp [hi]

private lemma frechetUpper_two_apply (x y : unitInterval) :
    frechetUpper 2 ![x, y] = min (x : ℝ) (y : ℝ) := by
  rw [frechetUpper_apply]
  refine le_antisymm ?_ ?_
  · exact le_min
      (Finset.inf'_le (fun i : Fin 2 ↦ (![x, y] i : ℝ)) (Finset.mem_univ 0))
      (Finset.inf'_le (fun i : Fin 2 ↦ (![x, y] i : ℝ)) (Finset.mem_univ 1))
  · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Bivariate identification: flipping coordinate `1` of `frechetUpper 2` produces
`Copula.frechetLower`. -/
theorem equivBivariate_frechetUpper_flipSet_one :
    equivBivariate ((frechetUpper 2).flipSet {1}) = Copula.frechetLower := by
  ext u v
  rw [equivBivariate_apply, flipSet_apply, hyperrectVol_two_eq, Copula.frechetLower_apply]
  have hv00 : (fun i : Fin 2 ↦ if i ∈ ({1} : Finset (Fin 2)) then
      unitInterval.symm (![u, v] i) else 0) 0 = 0 := by simp
  have hv01 : (fun i : Fin 2 ↦ if i ∈ ({1} : Finset (Fin 2)) then
      unitInterval.symm (![u, v] i) else 0) 1 = unitInterval.symm v := by simp
  have hv10 : (fun i : Fin 2 ↦ if i ∈ ({1} : Finset (Fin 2)) then 1 else ![u, v] i) 0 = u := by
    simp
  have hv11 : (fun i : Fin 2 ↦ if i ∈ ({1} : Finset (Fin 2)) then 1 else ![u, v] i) 1 = 1 := by
    simp
  simp only [hv00, hv01, hv10, hv11, frechetUpper_two_apply, Set.Icc.coe_zero, Set.Icc.coe_one,
    unitInterval.coe_symm_eq]
  have hu0 : (0 : ℝ) ≤ u := unitInterval.nonneg u
  have hu1 : (u : ℝ) ≤ 1 := unitInterval.le_one u
  have hv0 : (0 : ℝ) ≤ v := unitInterval.nonneg v
  have hv1 : (v : ℝ) ≤ 1 := unitInterval.le_one v
  rw [min_eq_left hu1, min_eq_left (by linarith : (0 : ℝ) ≤ 1),
    min_eq_left (by linarith : (0 : ℝ) ≤ 1 - v)]
  rcases le_total (u : ℝ) (1 - v) with huv | huv
  · rw [min_eq_left huv, sub_self, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right huv, max_eq_left (by linarith)]
    ring

/-! ### 2. Canonical Measures of Coordinate Flips and Permutations -/

/-- The canonical measure of `C.flipSet S` (`d ≥ 1`) is the pushforward of `C.measure` under
reflection `x i ↦ 1 - x i` on coordinates `i ∈ S`. -/
theorem measure_flipSet {d : ℕ} [NeZero d] (S : Finset (Fin d)) (C : MultivariateCopula d) :
    (C.flipSet S).measure = C.measure.map (fun x i ↦ if i ∈ S then 1 - x i else x i) := by
  let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ if i ∈ S then 1 - x i else x i
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [ψ, hi, ↓reduceIte]; exact measurable_const.sub (measurable_pi_apply i)
    · simp only [ψ, hi, ↓reduceIte]; exact measurable_pi_apply i
  have hprob : IsProbabilityMeasure (C.measure.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  symm
  rw [eq_measure_iff_forall_Iic]
  intro x
  rw [map_measureReal_apply hψ measurableSet_Iic, flipSet_apply]
  let u : Fin d → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (x i)
  by_cases hneg : ∃ i, x i < 0
  · obtain ⟨i, hi⟩ := hneg
    have hnull : C.measure (ψ ⁻¹' Set.Iic x) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp C.ae_mem_Icc_measure)
      change ¬ ∀ j, y j ∈ Set.Icc (0 : ℝ) 1
      intro hmem
      have hyi := hy i
      by_cases hiS : i ∈ S
      · simp only [ψ, hiS, ↓reduceIte] at hyi
        linarith [(hmem i).2]
      · simp only [ψ, hiS, ↓reduceIte] at hyi
        linarith [(hmem i).1]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    have hui : u i = 0 := Set.projIcc_of_le_left zero_le_one hi.le
    symm
    refine hyperrectVol_eq_zero_of_eq C (k := i) ?_
    by_cases hiS : i ∈ S <;> simp [hiS, u, hui]
  · push Not at hneg
    let a : Fin d → unitInterval := fun i ↦ if i ∈ S then unitInterval.symm (u i) else 0
    let b : Fin d → unitInterval := fun i ↦ if i ∈ S then 1 else u i
    have hab : a ≤ b := fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [a, b, hi, ↓reduceIte]; exact unitInterval.le_one'
      · simp only [a, b, hi, ↓reduceIte]; exact unitInterval.nonneg'
    have hvol :
        hyperrectVol C a b =
          C.measure.real {y : Fin d → ℝ | ∀ i : Fin d, (a i : ℝ) < y i ∧ y i ≤ (b i : ℝ)} := by
      have hfun : (C : (Fin d → unitInterval) → ℝ) =
          fun v ↦ C.measure.real {y : Fin d → ℝ | ∀ i : Fin d, y i ≤ v i} :=
        funext fun v ↦ (C.measureReal_forall_le v).symm
      rw [hfun]
      exact hyperrectVol_measureReal_sublevel C.measure (fun i y ↦ y i)
        (fun i ↦ measurable_pi_apply i) hab
    rw [hvol]
    have hae_neq : ∀ᵐ y ∂C.measure, ∀ i : Fin d, y i ≠ (a i : ℝ) :=
      ae_all_iff.mpr fun i ↦ ae_iff.mpr (by simpa using C.measure_eval_eq_zero i (a i : ℝ))
    have hae : (ψ ⁻¹' Set.Iic x : Set (Fin d → ℝ)) =ᵐ[C.measure]
        {y : Fin d → ℝ | ∀ i : Fin d, (a i : ℝ) < y i ∧ y i ≤ (b i : ℝ)} := by
      filter_upwards [C.ae_mem_Ioo_measure, hae_neq] with y hy_ioo hy_neq
      refine forall_congr' fun i ↦ ?_
      have hui : (u i : ℝ) = min (x i) 1 := by
        rw [Set.coe_projIcc, min_comm, max_eq_right (le_min (hneg i) zero_le_one)]
      by_cases hiS : i ∈ S
      · have ha_coe : (a i : ℝ) = max (1 - x i) 0 := by
          simp only [a, hiS, ↓reduceIte, unitInterval.coe_symm_eq, hui]
          rcases le_total (x i) 1 with hx1 | hx1
          · rw [min_eq_left hx1, max_eq_left (by linarith)]
          · rw [min_eq_right hx1, sub_self, max_eq_right (by linarith)]
        have hne_i : y i ≠ max (1 - x i) 0 := ha_coe ▸ hy_neq i
        simp only [ψ, hiS, ↓reduceIte, b, Set.Icc.coe_one, ha_coe]
        constructor
        · intro h1y
          refine ⟨?_, (hy_ioo i).2.le⟩
          refine lt_of_le_of_ne ?_ hne_i.symm
          exact max_le (by linarith) (hy_ioo i).1.le
        · rintro ⟨hlt, _⟩
          have h1x : 1 - x i < y i := (le_max_left (1 - x i) 0).trans_lt hlt
          linarith
      · simp only [ψ, hiS, ↓reduceIte, a, b, Set.Icc.coe_zero, hui]
        constructor
        · intro hyx
          exact ⟨(hy_ioo i).1, le_min hyx (hy_ioo i).2.le⟩
        · rintro ⟨_, hle⟩
          exact hle.trans (min_le_left _ _)
    exact measureReal_congr hae

/-- The canonical measure of a permuted copula `C.perm σ` (`d ≥ 1`) is the pushforward of
`C.measure` along `fun x ↦ x ∘ σ.symm`. -/
theorem measure_perm {d : ℕ} [NeZero d] (σ : Equiv.Perm (Fin d)) (C : MultivariateCopula d) :
    (C.perm σ).measure = C.measure.map (fun x ↦ x ∘ σ.symm) := by
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ x ∘ σ.symm
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ.symm i)
  have hprob : IsProbabilityMeasure (C.measure.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  symm
  rw [eq_measure_iff_forall_Iic]
  intro x
  rw [map_measureReal_apply hf measurableSet_Iic, perm_apply]
  have hpre : f ⁻¹' Set.Iic x = Set.Iic (x ∘ σ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, f, Function.comp_apply]
    exact ⟨fun h j ↦ by simpa using h (σ j), fun h i ↦ by simpa using h (σ.symm i)⟩
  rw [hpre, C.measureReal_Iic]
  rfl

/-- Inverse permutation version of `MultivariateCopula.measure_perm`:
`(C.perm σ⁻¹).measure = C.measure.map (fun x ↦ x ∘ σ)`. -/
theorem measure_perm_inv {d : ℕ} [NeZero d] (σ : Equiv.Perm (Fin d)) (C : MultivariateCopula d) :
    (C.perm σ⁻¹).measure = C.measure.map (fun x ↦ x ∘ σ) := by
  have heq : (fun x : Fin d → ℝ ↦ x ∘ (σ⁻¹).symm) = fun x ↦ x ∘ σ := rfl
  rw [← heq]
  exact measure_perm σ⁻¹ C

end MultivariateCopula

/-! ### 3. Sklar Invariance Under Mixed Monotone Maps and Permutations -/

/-- Pushing an atomless real measure forward along a strictly anti-monotone map preserves
atomlessness (`NullSingletonClass`). -/
theorem nullSingletonClass_map_strictAnti (μ : Measure ℝ) {φ : ℝ → ℝ} (hφ : StrictAnti φ)
    [NullSingletonClass μ] : NullSingletonClass (μ.map φ) :=
  Measure.nullSingletonClass_map_of_strictAnti μ hφ

private lemma measurable_of_monotone_finset {d : ℕ} (S : Finset (Fin d)) {φ : Fin d → ℝ → ℝ}
    (hmono : ∀ i ∉ S, StrictMono (φ i)) (hanti : ∀ i ∈ S, StrictAnti (φ i)) (i : Fin d) :
    Measurable (φ i) := by
  by_cases hi : i ∈ S
  · exact (hanti i hi).antitone.measurable
  · exact (hmono i hi).monotone.measurable

private lemma map_eval_map_pi_map' {d : ℕ} (π : Measure (Fin d → ℝ)) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ i, Measurable (φ i)) (i : Fin d) :
    (π.map (fun x j ↦ φ j (x j))).map (fun y ↦ y i) = (π.map (fun x ↦ x i)).map (φ i) := by
  have hmeas : Measurable (fun (x : Fin d → ℝ) (j : Fin d) ↦ φ j (x j)) :=
    measurable_pi_iff.mpr fun j ↦ (hφ j).comp (measurable_pi_apply j)
  rw [Measure.map_map (measurable_pi_apply i) hmeas,
    Measure.map_map (hφ i) (measurable_pi_apply i)]
  rfl

/-- Pushing a measure on `Fin d → ℝ` with atomless `i`-th marginal forward coordinatewise along
maps `φ` that are `StrictMono` off `S` and `StrictAnti` on `S` preserves atomlessness of the
`i`-th marginal. -/
theorem nullSingletonClass_map_eval_pi_map_monotone {d : ℕ} (π : Measure (Fin d → ℝ))
    (S : Finset (Fin d)) {φ : Fin d → ℝ → ℝ} (hmono : ∀ i ∉ S, StrictMono (φ i))
    (hanti : ∀ i ∈ S, StrictAnti (φ i)) (i : Fin d)
    [NullSingletonClass (π.map (fun x ↦ x i))] :
    NullSingletonClass ((π.map (fun x j ↦ φ j (x j))).map (fun y ↦ y i)) := by
  rw [map_eval_map_pi_map' π (measurable_of_monotone_finset S hmono hanti) i]
  by_cases hi : i ∈ S
  · exact nullSingletonClass_map_strictAnti _ (hanti i hi)
  · exact Measure.nullSingletonClass_map_of_strictMono _ (hmono i hi)

private lemma map_cdf_eq_unitUniformMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : ν.map (cdf ν) = unitUniformMeasure := by
  have hmeas : Measurable (cdf ν) := (monotone_cdf ν).measurable
  have hprob : IsProbabilityMeasure (ν.map (cdf ν)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine (Measure.cdf_eq_iff _ _).mp (StieltjesFunction.ext fun y ↦ ?_)
  rw [ν.cdf_map (cdf ν) hmeas.aemeasurable, cdf_unitUniformMeasure]
  have hpre : cdf ν ⁻¹' Set.Iic y = {z : ℝ | cdf ν z ≤ y} := rfl
  rw [hpre]
  rcases lt_or_ge y 0 with hy0 | hy0
  · have hemp : {z : ℝ | cdf ν z ≤ y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ (hy0.trans_le (cdf_nonneg ν z)).not_ge hz
    rw [hemp, measureReal_empty, min_eq_left (hy0.le.trans zero_le_one), max_eq_left hy0.le]
  · rcases lt_or_ge y 1 with hy1 | hy1
    · rw [measureReal_def, ν.cdf_sublevel_measure y hy1, ENNReal.toReal_ofReal hy0,
        min_eq_left hy1.le, max_eq_right hy0]
    · have huniv : {z : ℝ | cdf ν z ≤ y} = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ (cdf_le_one ν z).trans hy1
      rw [huniv, probReal_univ, min_eq_right hy1, max_eq_right zero_le_one]

private lemma measure_cdf_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (c : ℝ) : ν {z : ℝ | cdf ν z = c} = 0 := by
  have hmeas : Measurable (cdf ν) := (monotone_cdf ν).measurable
  have hset : {z : ℝ | cdf ν z = c} = cdf ν ⁻¹' {c} := rfl
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton c),
    map_cdf_eq_unitUniformMeasure ν, measure_singleton]

private lemma cdf_map_strictMono_apply' (μ : Measure ℝ) [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (x : ℝ) : cdf (μ.map φ) (φ x) = cdf μ x := by
  rw [μ.cdf_map φ hφ.monotone.measurable.aemeasurable, cdf_eq_real]
  congr 1; ext z; simp [hφ.le_iff_le]

private lemma cdf_map_strictAnti_apply' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {φ : ℝ → ℝ} (hφ : StrictAnti φ) (x : ℝ) :
    cdf (μ.map φ) (φ x) = 1 - cdf μ x := by
  rw [μ.cdf_map φ hφ.antitone.measurable.aemeasurable]
  have hpre : φ ⁻¹' Set.Iic (φ x) = Set.Ici x := by ext z; simp [hφ.le_iff_ge]
  rw [hpre]
  have hae : (Set.Ici x : Set ℝ) =ᵐ[μ] Set.Ioi x := by
    have hae_ne : ∀ᵐ z ∂μ, z ≠ x := by simp [ae_iff]
    filter_upwards [hae_ne] with z hz
    exact ⟨fun h ↦ lt_of_le_of_ne h hz.symm, le_of_lt⟩
  rw [measureReal_congr hae, μ.measureReal_Ioi_eq_one_sub_cdf x]

/-- **Sklar transformation under mixed strictly monotone / anti-monotone coordinate maps**:
pushing `π` forward along `fun x i ↦ φ i (x i)` where `φ i` is `StrictMono` for `i ∉ S` and
`StrictAnti` for `i ∈ S` replaces `multivariateSklarCopula π` by
`(multivariateSklarCopula π).flipSet S`. -/
theorem multivariateSklarCopula_map_pi_map_monotone {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (S : Finset (Fin d)) {φ : Fin d → ℝ → ℝ} (hmono : ∀ i ∉ S, StrictMono (φ i))
    (hanti : ∀ i ∈ S, StrictAnti (φ i)) :
    @multivariateSklarCopula d (π.map (fun x i ↦ φ i (x i)))
        (isProbabilityMeasure_map_pi_map π fun i ↦
          if hi : i ∈ S then (hanti i hi).antitone.measurable
          else (hmono i hi).monotone.measurable)
        (fun i ↦ nullSingletonClass_map_eval_pi_map_monotone π S hmono hanti i) =
      (multivariateSklarCopula π).flipSet S := by
  have hφm : ∀ i, Measurable (φ i) := measurable_of_monotone_finset S hmono hanti
  have hcomp_meas : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ φ i (x i)) :=
    measurable_pi_iff.mpr fun i ↦ (hφm i).comp (measurable_pi_apply i)
  let _ : IsProbabilityMeasure (π.map (fun x i ↦ φ i (x i))) :=
    isProbabilityMeasure_map_pi_map π hφm
  let _ : ∀ i : Fin d, NullSingletonClass ((π.map (fun x j ↦ φ j (x j))).map (fun y ↦ y i)) :=
    fun i ↦ nullSingletonClass_map_eval_pi_map_monotone π S hmono hanti i
  ext u
  have hset_meas : MeasurableSet
      {y : Fin d → ℝ |
        ∀ i, cdfUnit ((π.map (fun x j ↦ φ j (x j))).map (fun z ↦ z i)) (y i) ≤ u i} := by
    have heq :
        {y : Fin d → ℝ |
            ∀ i, cdfUnit ((π.map (fun x j ↦ φ j (x j))).map (fun z ↦ z i)) (y i) ≤ u i} =
          ⋂ i : Fin d, {y : Fin d → ℝ |
            cdf ((π.map (fun x j ↦ φ j (x j))).map (fun z ↦ z i)) (y i) ≤ (u i : ℝ)} := by
      ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((monotone_cdf _).measurable.comp (measurable_pi_apply i)) measurable_const
  rw [multivariateSklarCopula_apply, map_measureReal_apply hcomp_meas hset_meas,
    MultivariateCopula.flipSet_apply]
  let a : Fin d → unitInterval := fun i ↦ if i ∈ S then unitInterval.symm (u i) else 0
  let b : Fin d → unitInterval := fun i ↦ if i ∈ S then 1 else u i
  have hab : a ≤ b := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [a, b, hi, ↓reduceIte]; exact unitInterval.le_one'
    · simp only [a, b, hi, ↓reduceIte]; exact unitInterval.nonneg'
  let Y : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ cdf (π.map (fun z ↦ z i)) (x i)
  have hY : ∀ i, Measurable (Y i) := fun i ↦
    (monotone_cdf _).measurable.comp (measurable_pi_apply i)
  have hsk : (multivariateSklarCopula π : (Fin d → unitInterval) → ℝ) =
      fun v ↦ π.real {x : Fin d → ℝ | ∀ i, Y i x ≤ v i} := by
    ext v
    rw [multivariateSklarCopula_apply]
    congr 1; ext x; simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
  rw [hsk, hyperrectVol_measureReal_sublevel π Y hY hab]
  have hae_neq : ∀ᵐ x ∂π, ∀ i : Fin d, Y i x ≠ (a i : ℝ) := by
    refine ae_all_iff.mpr fun i ↦ ae_iff.mpr ?_
    have hi_prob : IsProbabilityMeasure (π.map (fun z : Fin d → ℝ ↦ z i)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply i).aemeasurable).mpr inferInstance
    have hpre : {x : Fin d → ℝ | ¬ Y i x ≠ (a i : ℝ)} =
        (fun x : Fin d → ℝ ↦ x i) ⁻¹' {z : ℝ | cdf (π.map (fun w ↦ w i)) z = (a i : ℝ)} := by
      ext x; simp [Y]
    have hm : MeasurableSet {z : ℝ | cdf (π.map (fun w : Fin d → ℝ ↦ w i)) z = (a i : ℝ)} :=
      measurableSet_eq_fun (monotone_cdf _).measurable measurable_const
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hm]
    exact measure_cdf_eq_zero (π.map (fun w ↦ w i)) (a i : ℝ)
  have hae :
      ((fun (x : Fin d → ℝ) (i : Fin d) ↦ φ i (x i)) ⁻¹' {y : Fin d → ℝ |
        ∀ i, cdfUnit ((π.map (fun x j ↦ φ j (x j))).map (fun z ↦ z i)) (y i) ≤ u i} :
        Set (Fin d → ℝ)) =ᵐ[π]
      {x : Fin d → ℝ | ∀ i, (a i : ℝ) < Y i x ∧ Y i x ≤ (b i : ℝ)} := by
    filter_upwards [hae_neq] with x hx
    refine forall_congr' fun i ↦ ?_
    have hi_prob : IsProbabilityMeasure (π.map (fun z : Fin d → ℝ ↦ z i)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [← Subtype.coe_le_coe, coe_cdfUnit, map_eval_map_pi_map' π hφm i]
    by_cases hiS : i ∈ S
    · rw [cdf_map_strictAnti_apply' _ (hanti i hiS) (x i)]
      simp only [a, b, hiS, ↓reduceIte, unitInterval.coe_symm_eq, Set.Icc.coe_one, Y]
      have hne : cdf (π.map (fun z ↦ z i)) (x i) ≠ 1 - (u i : ℝ) := by
        simpa [a, hiS, Y, unitInterval.coe_symm_eq] using hx i
      have hle1 : cdf (π.map (fun z ↦ z i)) (x i) ≤ 1 := cdf_le_one _ (x i)
      exact ⟨fun h ↦ ⟨lt_of_le_of_ne (by linarith) hne.symm, hle1⟩, fun ⟨hlt, _⟩ ↦ by linarith⟩
    · rw [cdf_map_strictMono_apply' _ (hmono i hiS) (x i)]
      simp only [a, b, hiS, ↓reduceIte, Set.Icc.coe_zero, Y]
      have hne : cdf (π.map (fun z ↦ z i)) (x i) ≠ 0 := by
        simpa [a, hiS, Y] using hx i
      have h0 : 0 ≤ cdf (π.map (fun z ↦ z i)) (x i) := cdf_nonneg _ (x i)
      exact ⟨fun h ↦ ⟨lt_of_le_of_ne h0 hne.symm, h⟩, fun ⟨_, h⟩ ↦ h⟩
  exact measureReal_congr hae

/-- Pushing a probability measure on `Fin d → ℝ` forward along a coordinate permutation `· ∘ σ`
produces a probability measure. -/
theorem isProbabilityMeasure_map_comp_perm {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] (σ : Equiv.Perm (Fin d)) :
    IsProbabilityMeasure (π.map (· ∘ σ)) := by
  have hmeas : Measurable (fun x : Fin d → ℝ ↦ x ∘ σ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

private lemma map_eval_map_comp_perm {d : ℕ} (π : Measure (Fin d → ℝ)) (σ : Equiv.Perm (Fin d))
    (i : Fin d) :
    (π.map (· ∘ σ)).map (fun y ↦ y i) = π.map (fun x ↦ x (σ i)) := by
  have hmeas : Measurable (fun x : Fin d → ℝ ↦ x ∘ σ) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)
  rw [Measure.map_map (measurable_pi_apply i) hmeas]
  rfl

/-- Pushing a measure on `Fin d → ℝ` with atomless `σ i`-th marginal forward along `· ∘ σ` yields
an atomless `i`-th marginal. -/
theorem nullSingletonClass_map_eval_comp_perm {d : ℕ} (π : Measure (Fin d → ℝ))
    (σ : Equiv.Perm (Fin d)) (i : Fin d) [NullSingletonClass (π.map (fun x ↦ x (σ i)))] :
    NullSingletonClass ((π.map (· ∘ σ)).map (fun y ↦ y i)) := by
  rw [map_eval_map_comp_perm π σ i]
  infer_instance

/-- **Permutation equivariance of multivariate Sklar's copula**:
`multivariateSklarCopula (π.map (· ∘ σ)) = (multivariateSklarCopula π).perm σ⁻¹`. -/
theorem multivariateSklarCopula_map_comp_perm {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (σ : Equiv.Perm (Fin d)) :
    @multivariateSklarCopula d (π.map (· ∘ σ))
        (isProbabilityMeasure_map_comp_perm π σ)
        (fun i ↦ nullSingletonClass_map_eval_comp_perm π σ i) =
      (multivariateSklarCopula π).perm σ⁻¹ := by
  have hmeas : Measurable (fun x : Fin d → ℝ ↦ x ∘ σ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
  let _ : IsProbabilityMeasure (π.map (· ∘ σ)) := isProbabilityMeasure_map_comp_perm π σ
  let _ : ∀ i : Fin d, NullSingletonClass ((π.map (· ∘ σ)).map (fun y ↦ y i)) :=
    fun i ↦ nullSingletonClass_map_eval_comp_perm π σ i
  ext u
  have hset_meas : MeasurableSet
      {y : Fin d → ℝ | ∀ i, cdfUnit ((π.map (· ∘ σ)).map (fun z ↦ z i)) (y i) ≤ u i} := by
    have heq :
        {y : Fin d → ℝ | ∀ i, cdfUnit ((π.map (· ∘ σ)).map (fun z ↦ z i)) (y i) ≤ u i} =
          ⋂ i : Fin d, {y : Fin d → ℝ |
            cdf ((π.map (· ∘ σ)).map (fun z ↦ z i)) (y i) ≤ (u i : ℝ)} := by
      ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((monotone_cdf _).measurable.comp (measurable_pi_apply i)) measurable_const
  rw [multivariateSklarCopula_apply, MultivariateCopula.perm_apply,
    multivariateSklarCopula_apply, map_measureReal_apply hmeas hset_meas]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (σ⁻¹ j)
    rw [map_eval_map_comp_perm π σ (σ⁻¹ j)] at hi
    simpa using hi
  · have hj := h (σ i)
    rw [map_eval_map_comp_perm π σ i]
    simpa using hj

/-! ### 4. Extreme Monotone Dependence Characterizations -/

/-- **Extreme monotone / anti-monotone dependence characterization**: if `π` (`d ≥ 1`) has
atomless marginals and `π`-almost surely `∀ i, x i = g i (x j)` where `g i` is `StrictMono` off
`S` and `StrictAnti` on `S`, then
`multivariateSklarCopula π = (MultivariateCopula.frechetUpper d).flipSet S`. -/
theorem multivariateSklarCopula_eq_flipSet_frechetUpper_of_ae_comp {d : ℕ} [NeZero d]
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] (j : Fin d) (S : Finset (Fin d))
    {g : Fin d → ℝ → ℝ} (hmono : ∀ i ∉ S, StrictMono (g i))
    (hanti : ∀ i ∈ S, StrictAnti (g i)) (hae : ∀ᵐ x ∂π, ∀ i, x i = g i (x j)) :
    multivariateSklarCopula π = (MultivariateCopula.frechetUpper d).flipSet S := by
  have hgm : ∀ i, Measurable (g i) := measurable_of_monotone_finset S hmono hanti
  let ν : Measure ℝ := π.map (fun x ↦ x j)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).mpr inferInstance
  have hν_atom : NullSingletonClass ν := inferInstance
  have hmarg_eq (i : Fin d) : π.map (fun x ↦ x i) = ν.map (g i) := by
    have hcongr : π.map (fun x : Fin d → ℝ ↦ x i) = π.map (fun x : Fin d → ℝ ↦ g i (x j)) :=
      Measure.map_congr (hae.mono fun x hx ↦ hx i)
    dsimp only [ν]
    rw [hcongr]
    exact (Measure.map_map (hgm i) (measurable_pi_apply j)).symm
  have hlaw_cdf : π.map (fun x ↦ cdf ν (x j)) = unitUniformMeasure := by
    have hm : π.map (fun x : Fin d → ℝ ↦ cdf ν (x j)) = ν.map (cdf ν) :=
      (Measure.map_map (monotone_cdf ν).measurable (measurable_pi_apply j)).symm
    exact hm.trans (map_cdf_eq_unitUniformMeasure ν)
  ext u
  rw [multivariateSklarCopula_apply, MultivariateCopula.flipSet_apply]
  let a : Fin d → unitInterval := fun i ↦ if i ∈ S then unitInterval.symm (u i) else 0
  let b : Fin d → unitInterval := fun i ↦ if i ∈ S then 1 else u i
  have hab : a ≤ b := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [a, b, hi, ↓reduceIte]; exact unitInterval.le_one'
    · simp only [a, b, hi, ↓reduceIte]; exact unitInterval.nonneg'
  have hfun : (MultivariateCopula.frechetUpper d : (Fin d → unitInterval) → ℝ) =
      fun v ↦ (MultivariateCopula.frechetUpper d).measure.real
        {y : Fin d → ℝ | ∀ i : Fin d, y i ≤ v i} :=
    funext fun v ↦ ((MultivariateCopula.frechetUpper d).measureReal_forall_le v).symm
  rw [hfun, hyperrectVol_measureReal_sublevel (MultivariateCopula.frechetUpper d).measure
    (fun i y ↦ y i) (fun i ↦ measurable_pi_apply i) hab,
    MultivariateCopula.measure_frechetUpper d]
  have hbox_meas : MeasurableSet
      {y : Fin d → ℝ | ∀ i : Fin d, (a i : ℝ) < y i ∧ y i ≤ (b i : ℝ)} := by
    have heq : {y : Fin d → ℝ | ∀ i : Fin d, (a i : ℝ) < y i ∧ y i ≤ (b i : ℝ)} =
        ⋂ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Ioc (a i : ℝ) (b i : ℝ) := by
      ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage (measurable_pi_apply i)
  have hdiag_meas : Measurable (fun (t : ℝ) (_ : Fin d) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [map_measureReal_apply hdiag_meas hbox_meas]
  have hpre : (fun (t : ℝ) (_ : Fin d) ↦ t) ⁻¹'
      {y : Fin d → ℝ | ∀ i : Fin d, (a i : ℝ) < y i ∧ y i ≤ (b i : ℝ)} =
      {t : ℝ | ∀ i : Fin d, (a i : ℝ) < t ∧ t ≤ (b i : ℝ)} := rfl
  have hbox1_meas : MeasurableSet {t : ℝ | ∀ i : Fin d, (a i : ℝ) < t ∧ t ≤ (b i : ℝ)} := by
    have heq : {t : ℝ | ∀ i : Fin d, (a i : ℝ) < t ∧ t ≤ (b i : ℝ)} =
        ⋂ i : Fin d, Set.Ioc (a i : ℝ) (b i : ℝ) := by
      ext t; simp
    rw [heq]; exact MeasurableSet.iInter fun _ ↦ measurableSet_Ioc
  have hcomp_meas : Measurable (fun x : Fin d → ℝ ↦ cdf ν (x j)) :=
    (monotone_cdf ν).measurable.comp (measurable_pi_apply j)
  rw [hpre, ← hlaw_cdf, map_measureReal_apply hcomp_meas hbox1_meas]
  have hae_neq : ∀ᵐ x ∂π, ∀ i : Fin d, cdf ν (x j) ≠ (a i : ℝ) := by
    refine ae_all_iff.mpr fun i ↦ ae_iff.mpr ?_
    have hset : {x : Fin d → ℝ | ¬ cdf ν (x j) ≠ (a i : ℝ)} =
        (fun x : Fin d → ℝ ↦ x j) ⁻¹' {z : ℝ | cdf ν z = (a i : ℝ)} := by
      ext x; simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply j)
      (measurableSet_eq_fun (monotone_cdf ν).measurable measurable_const)]
    exact measure_cdf_eq_zero ν (a i : ℝ)
  have hae_eq : ({x : Fin d → ℝ |
      ∀ i, cdfUnit (π.map (fun y ↦ y i)) (x i) ≤ u i} : Set (Fin d → ℝ)) =ᵐ[π]
      ((fun x : Fin d → ℝ ↦ cdf ν (x j)) ⁻¹'
        {t : ℝ | ∀ i : Fin d, (a i : ℝ) < t ∧ t ≤ (b i : ℝ)}) := by
    filter_upwards [hae, hae_neq] with x hxg hneq
    refine forall_congr' fun i ↦ ?_
    rw [← Subtype.coe_le_coe, coe_cdfUnit, hxg i, hmarg_eq i]
    by_cases hiS : i ∈ S
    · rw [cdf_map_strictAnti_apply' ν (hanti i hiS) (x j)]
      simp only [a, b, hiS, ↓reduceIte, unitInterval.coe_symm_eq, Set.Icc.coe_one]
      have hne : cdf ν (x j) ≠ 1 - (u i : ℝ) := by
        simpa [a, hiS, unitInterval.coe_symm_eq] using hneq i
      exact ⟨fun h ↦ ⟨lt_of_le_of_ne (by linarith) hne.symm, cdf_le_one ν (x j)⟩,
        fun ⟨hlt, _⟩ ↦ by linarith⟩
    · rw [cdf_map_strictMono_apply' ν (hmono i hiS) (x j)]
      simp only [a, b, hiS, ↓reduceIte, Set.Icc.coe_zero]
      have hne : cdf ν (x j) ≠ 0 := by simpa [a, hiS] using hneq i
      exact ⟨fun h ↦ ⟨lt_of_le_of_ne (cdf_nonneg ν (x j)) hne.symm, h⟩, fun ⟨_, h⟩ ↦ h⟩
  exact measureReal_congr hae_eq

namespace MultivariateCopula

/-- A bivariate copula `C : MultivariateCopula 2` equals `frechetUpper 2` if and only if its
canonical measure concentrates on the diagonal `{u | u 1 = u 0}`. -/
theorem eq_frechetUpper_two_iff_ae_eq (C : MultivariateCopula 2) :
    C = frechetUpper 2 ↔ ∀ᵐ u ∂C.measure, u 1 = u 0 := by
  constructor
  · rintro rfl
    rw [measure_frechetUpper 2]
    have hmeas : Measurable (fun (t : ℝ) (_ : Fin 2) ↦ t) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hset : MeasurableSet {u : Fin 2 → ℝ | u 1 = u 0} :=
      measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 0)
    exact (ae_map_iff hmeas.aemeasurable hset).mpr (Eventually.of_forall fun _ ↦ rfl)
  · intro hae
    have hcomp : ∀ᵐ u ∂C.measure, ∀ i : Fin 2, u i = id (u 0) :=
      hae.mono fun u hu i ↦ by fin_cases i <;> [rfl; exact hu]
    have h := multivariateSklarCopula_eq_flipSet_frechetUpper_of_ae_comp C.measure 0 ∅
      (g := fun _ ↦ id) (fun _ _ ↦ strictMono_id) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      hcomp
    simpa only [multivariateSklarCopula_measure, flipSet_empty] using h

/-- A bivariate copula `C : MultivariateCopula 2` equals `(frechetUpper 2).flipSet {1}`
(`equivBivariate.symm Copula.frechetLower`) if and only if its canonical measure concentrates on
the anti-diagonal `{u | u 1 = 1 - u 0}`. -/
theorem eq_frechetUpper_two_flipSet_one_iff_ae_eq (C : MultivariateCopula 2) :
    C = (frechetUpper 2).flipSet {1} ↔ ∀ᵐ u ∂C.measure, u 1 = 1 - u 0 := by
  constructor
  · rintro rfl
    rw [measure_flipSet {1} (frechetUpper 2), measure_frechetUpper 2]
    have hψ : Measurable (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦
        if i ∈ ({1} : Finset (Fin 2)) then 1 - x i else x i) :=
      measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i ∈ ({1} : Finset (Fin 2))
        · simp only [hi, ↓reduceIte]; exact measurable_const.sub (measurable_pi_apply i)
        · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
    have hdiag : Measurable (fun (t : ℝ) (_ : Fin 2) ↦ t) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [Measure.map_map hψ hdiag]
    have hset : MeasurableSet {u : Fin 2 → ℝ | u 1 = 1 - u 0} :=
      measurableSet_eq_fun (measurable_pi_apply 1) (measurable_const.sub (measurable_pi_apply 0))
    exact (ae_map_iff (hψ.comp hdiag).aemeasurable hset).mpr
      (Eventually.of_forall fun t ↦ by simp)
  · intro hae
    let g : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 1 then 1 - t else t
    have hmono : ∀ i ∉ ({1} : Finset (Fin 2)), StrictMono (g i) := fun i hi ↦ by
      fin_cases i
      · exact fun _ _ h ↦ h
      · simp at hi
    have hanti : ∀ i ∈ ({1} : Finset (Fin 2)), StrictAnti (g i) := fun i hi ↦ by
      fin_cases i
      · simp at hi
      · exact fun _ _ hab ↦ sub_lt_sub_left hab 1
    have hcomp : ∀ᵐ u ∂C.measure, ∀ i : Fin 2, u i = g i (u 0) :=
      hae.mono fun u hu i ↦ by fin_cases i <;> [simp [g]; simpa [g] using hu]
    have h := multivariateSklarCopula_eq_flipSet_frechetUpper_of_ae_comp C.measure 0 {1}
      hmono hanti hcomp
    simpa only [multivariateSklarCopula_measure] using h

end MultivariateCopula

/-! ### 5. Weak-Convergence Continuity of Multivariate Sklar Copulas -/

/-- **Weak-convergence continuity of multivariate Sklar's copula (pointwise)**:
if probability measures `πs n` on `Fin d → ℝ` converge weakly to `π`, and all `πs n` and `π` have
atomless one-dimensional marginals, then `multivariateSklarCopula (πs n) u →
multivariateSklarCopula π u` for every `u : Fin d → unitInterval`. -/
theorem tendsto_multivariateSklarCopula_apply {d : ℕ} (πs : ℕ → Measure (Fin d → ℝ))
    (π : Measure (Fin d → ℝ)) [∀ n, IsProbabilityMeasure (πs n)] [IsProbabilityMeasure π]
    [∀ n (i : Fin d), NullSingletonClass ((πs n).map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (hlim : Tendsto (fun n ↦ (πs n).toProbabilityMeasure) atTop (𝓝 π.toProbabilityMeasure))
    (u : Fin d → unitInterval) :
    Tendsto (fun n ↦ multivariateSklarCopula (πs n) u) atTop
      (𝓝 (multivariateSklarCopula π u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * ((d : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hchoose : ∀ i : Fin d,
      ∃ xi : ℝ, |(cdfUnit (π.map (fun y ↦ y i)) xi : ℝ) - (u i : ℝ)| < δ / 2 := by
    intro i
    have hpi_prob : IsProbabilityMeasure (π.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply i).aemeasurable).mpr inferInstance
    obtain ⟨_, hxi_ball, ⟨xi, rfl⟩⟩ :=
      (dense_range_cdfUnit (π.map (fun y ↦ y i))).inter_open_nonempty
        (Metric.ball (u i) (δ / 2)) Metric.isOpen_ball ⟨u i, Metric.mem_ball_self (half_pos hδ)⟩
    exact ⟨xi, by simpa [Real.dist_eq, Subtype.dist_eq] using hxi_ball⟩
  choose x hx using hchoose
  have h_cdf : ∀ i : Fin d,
      Tendsto (fun n ↦ cdf ((πs n).map (fun y ↦ y i)) (x i)) atTop
        (𝓝 (cdf (π.map (fun y ↦ y i)) (x i))) := by
    intro i
    have hmarg_lim :
        Tendsto (fun n ↦ ((πs n).toProbabilityMeasure).map (fun y : Fin d → ℝ ↦ y i)) atTop
          (𝓝 ((π.toProbabilityMeasure).map (fun y : Fin d → ℝ ↦ y i))) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (continuous_apply i)
    have hnull : NullSingletonClass
        (((π.toProbabilityMeasure).map (fun y : Fin d → ℝ ↦ y i) : ProbabilityMeasure ℝ) :
          Measure ℝ) := by
      have hm : (((π.toProbabilityMeasure).map (fun y : Fin d → ℝ ↦ y i) :
          ProbabilityMeasure ℝ) : Measure ℝ) = π.map (fun y ↦ y i) := by
        rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      rw [hm]; infer_instance
    have hc := (ProbabilityMeasure.tendsto_iff_tendsto_cdf (l := atTop)
      (μs := fun n ↦ (πs n).toProbabilityMeasure.map (fun y : Fin d → ℝ ↦ y i))
      (μ := π.toProbabilityMeasure.map (fun y : Fin d → ℝ ↦ y i))).mp hmarg_lim (x i)
    simpa [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure] using hc
  have h_Iic : Tendsto (fun n ↦ (πs n).real (Set.Iic x)) atTop (𝓝 (π.real (Set.Iic x))) := by
    have hfront : (π.toProbabilityMeasure : Measure (Fin d → ℝ)) (frontier (Set.Iic x)) = 0 := by
      rw [Measure.coe_toProbabilityMeasure]
      have hint : {y : Fin d → ℝ | ∀ i, y i < x i} ⊆ interior (Set.Iic x) := by
        refine interior_maximal (fun y hy i ↦ (hy i).le) ?_
        have heq : {y : Fin d → ℝ | ∀ i, y i < x i} =
            ⋂ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Iio (x i) := by ext y; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_apply i)
      have hsub : frontier (Set.Iic x) ⊆ ⋃ i : Fin d, {y : Fin d → ℝ | y i = x i} := by
        rw [isClosed_Iic.frontier_eq]
        intro y ⟨hy_le, hy_not⟩
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
        exact hy_not (hint fun i ↦ lt_of_le_of_ne (hy_le i) (hnot i))
      refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
      have heq : {y : Fin d → ℝ | y i = x i} = (fun y : Fin d → ℝ ↦ y i) ⁻¹' {x i} := rfl
      rw [heq, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (x i))]
      exact measure_singleton (x i)
    have hmeas := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
    simpa only [measureReal_def, Measure.coe_toProbabilityMeasure, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top π (Set.Iic x))).comp hmeas
  have hev_cdf : ∀ᶠ n in atTop, ∀ i : Fin d,
      |cdf ((πs n).map (fun y ↦ y i)) (x i) - cdf (π.map (fun y ↦ y i)) (x i)| < δ / 2 := by
    rw [eventually_all]
    intro i
    exact eventually_atTop.mpr (by
      simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp (h_cdf i)) (δ / 2) (half_pos hδ))
  have hev_Iic : ∀ᶠ n in atTop, |(πs n).real (Set.Iic x) - π.real (Set.Iic x)| < ε / 3 :=
    eventually_atTop.mpr (by
      simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp h_Iic) (ε / 3) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_cdf.and hev_Iic)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_cdf, hn_Iic⟩ := hN n hn
  let Fn : Fin d → unitInterval := fun i ↦ cdfUnit ((πs n).map (fun y ↦ y i)) (x i)
  let F : Fin d → unitInterval := fun i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i)
  have h1 : |multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn| ≤
      (d : ℝ) * δ := by
    calc |multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn|
        ≤ ∑ i : Fin d, |(u i : ℝ) - (Fn i : ℝ)| :=
            (multivariateSklarCopula (πs n)).abs_sub_le Fn u
      _ ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun i _ ↦ by
          have ha : |(Fn i : ℝ) - (F i : ℝ)| < δ / 2 := by
            simpa only [Fn, F, coe_cdfUnit] using hn_cdf i
          have hb : |(F i : ℝ) - (u i : ℝ)| < δ / 2 := by simpa only [F] using hx i
          calc |(u i : ℝ) - (Fn i : ℝ)|
              = |((u i : ℝ) - (F i : ℝ)) + ((F i : ℝ) - (Fn i : ℝ))| := by ring_nf
            _ ≤ |(u i : ℝ) - (F i : ℝ)| + |(F i : ℝ) - (Fn i : ℝ)| := abs_add_le _ _
            _ = |(F i : ℝ) - (u i : ℝ)| + |(Fn i : ℝ) - (F i : ℝ)| := by
                rw [abs_sub_comm (u i : ℝ) (F i : ℝ), abs_sub_comm (F i : ℝ) (Fn i : ℝ)]
            _ ≤ δ := by linarith
      _ = (d : ℝ) * δ := by simp
  have h2 : |multivariateSklarCopula (πs n) Fn - multivariateSklarCopula π F| < ε / 3 := by
    rw [← measureReal_Iic_eq_multivariateSklarCopula (πs n) x,
      ← measureReal_Iic_eq_multivariateSklarCopula π x]
    exact hn_Iic
  have h3 : |multivariateSklarCopula π F - multivariateSklarCopula π u| ≤ (d : ℝ) * (δ / 2) := by
    calc |multivariateSklarCopula π F - multivariateSklarCopula π u|
        ≤ ∑ i : Fin d, |(F i : ℝ) - (u i : ℝ)| := (multivariateSklarCopula π).abs_sub_le u F
      _ ≤ ∑ _i : Fin d, (δ / 2) := Finset.sum_le_sum fun i _ ↦ (hx i).le
      _ = (d : ℝ) * (δ / 2) := by simp
  have hd_bound : (d : ℝ) * δ + (d : ℝ) * (δ / 2) < ε / 2 := by
    have hne : (d : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (d : ℝ) * δ + (d : ℝ) * (δ / 2) =
        ((d : ℝ) / ((d : ℝ) + 1)) * (ε / 2) := by
      dsimp only [δ]; field_simp; ring
    rw [hmul]
    exact mul_lt_of_lt_one_left (half_pos hε) ((div_lt_one (by positivity)).mpr (by linarith))
  rw [Real.dist_eq]
  have htri : |multivariateSklarCopula (πs n) u - multivariateSklarCopula π u| ≤
      |multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn| +
        |multivariateSklarCopula (πs n) Fn - multivariateSklarCopula π F| +
        |multivariateSklarCopula π F - multivariateSklarCopula π u| := by
    calc |multivariateSklarCopula (πs n) u - multivariateSklarCopula π u|
        = |(multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn) +
            (multivariateSklarCopula (πs n) Fn - multivariateSklarCopula π u)| := by ring_nf
      _ ≤ |multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn| +
            |multivariateSklarCopula (πs n) Fn - multivariateSklarCopula π u| := abs_add_le _ _
      _ = |multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn| +
            |(multivariateSklarCopula (πs n) Fn - multivariateSklarCopula π F) +
              (multivariateSklarCopula π F - multivariateSklarCopula π u)| := by ring_nf
      _ ≤ |multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn| +
            (|multivariateSklarCopula (πs n) Fn - multivariateSklarCopula π F| +
              |multivariateSklarCopula π F - multivariateSklarCopula π u|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = |multivariateSklarCopula (πs n) u - multivariateSklarCopula (πs n) Fn| +
            |multivariateSklarCopula (πs n) Fn - multivariateSklarCopula π F| +
            |multivariateSklarCopula π F - multivariateSklarCopula π u| := by ring
  linarith

private lemma copula_measureReal_pi_Ioc {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (a b : Fin d → ℝ) (hab : a ≤ b) :
    C.measure.real (Set.pi Set.univ fun i ↦ Set.Ioc (a i) (b i)) =
      hyperrectVol C (fun i ↦ Set.projIcc 0 1 zero_le_one (a i))
        (fun i ↦ Set.projIcc 0 1 zero_le_one (b i)) := by
  let a' : Fin d → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (a i)
  let b' : Fin d → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (b i)
  have hab' : a' ≤ b' := fun i ↦ Set.monotone_projIcc zero_le_one (hab i)
  have hfun : (C : (Fin d → unitInterval) → ℝ) =
      fun v ↦ C.measure.real {y : Fin d → ℝ | ∀ i : Fin d, y i ≤ v i} :=
    funext fun v ↦ (C.measureReal_forall_le v).symm
  rw [hfun, hyperrectVol_measureReal_sublevel C.measure (fun i y ↦ y i)
    (fun i ↦ measurable_pi_apply i) hab']
  refine measureReal_congr ?_
  filter_upwards [C.ae_mem_Ioo_measure] with y hy
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioc]
  refine forall_congr' fun i ↦ ?_
  have hy0 : 0 < y i := (hy i).1
  have hy1 : y i < 1 := (hy i).2
  have ha_iff : a i < y i ↔ (a' i : ℝ) < y i := by
    rw [Set.coe_projIcc, min_comm]
    rcases le_total (a i) 0 with ha0 | ha0
    · rw [min_eq_left (ha0.trans zero_le_one), max_eq_left ha0]
      exact ⟨fun _ ↦ hy0, fun _ ↦ ha0.trans_lt hy0⟩
    · rcases le_total (a i) 1 with ha1 | ha1
      · rw [min_eq_left ha1, max_eq_right ha0]
      · rw [min_eq_right ha1, max_eq_right zero_le_one]
        exact ⟨fun h ↦ (hy1.not_ge (ha1.trans h.le)).elim, fun h ↦ (hy1.not_ge h.le).elim⟩
  have hb_iff : y i ≤ b i ↔ y i ≤ (b' i : ℝ) := by
    rw [Set.coe_projIcc, min_comm]
    rcases le_total (b i) 0 with hb0 | hb0
    · rw [min_eq_left (hb0.trans zero_le_one), max_eq_left hb0]
      exact ⟨fun h ↦ (hy0.not_ge (h.trans hb0)).elim, fun h ↦ (hy0.not_ge h).elim⟩
    · rcases le_total (b i) 1 with hb1 | hb1
      · rw [min_eq_left hb1, max_eq_right hb0]
      · rw [min_eq_right hb1, max_eq_right zero_le_one]
        exact ⟨fun _ ↦ hy1.le, fun _ ↦ hy1.le.trans hb1⟩
  exact and_congr ha_iff hb_iff

/-- **Weak-convergence continuity of canonical Sklar copula measures**:
under the hypotheses of `tendsto_multivariateSklarCopula_apply` with `d ≥ 1`, the canonical copula
measures `(multivariateSklarCopula (πs n)).measure` converge weakly to
`(multivariateSklarCopula π).measure`. -/
theorem tendsto_multivariateSklarCopula_measure {d : ℕ} [NeZero d]
    (πs : ℕ → Measure (Fin d → ℝ)) (π : Measure (Fin d → ℝ))
    [∀ n, IsProbabilityMeasure (πs n)] [IsProbabilityMeasure π]
    [∀ n (i : Fin d), NullSingletonClass ((πs n).map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (hlim : Tendsto (fun n ↦ (πs n).toProbabilityMeasure) atTop (𝓝 π.toProbabilityMeasure)) :
    Tendsto (fun n ↦ (multivariateSklarCopula (πs n)).measure.toProbabilityMeasure) atTop
      (𝓝 (multivariateSklarCopula π).measure.toProbabilityMeasure) := by
  let S : Set (Set (Fin d → ℝ)) :=
    {s | ∃ a b : Fin d → ℝ, s = Set.pi Set.univ fun i ↦ Set.Ioc (a i) (b i)}
  have hpi : IsPiSystem S := by
    rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ -
    refine ⟨fun i ↦ max (a₁ i) (a₂ i), fun i ↦ min (b₁ i) (b₂ i), ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioc,
      max_lt_iff, le_min_iff]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩,
      fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem hpi ?_ ?_ ?_
  · rintro _ ⟨a, b, rfl⟩
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu x hx
    let a : Fin d → ℝ := fun i ↦ x i - r / 2
    let b : Fin d → ℝ := fun i ↦ x i + r / 2
    refine ⟨Set.pi Set.univ fun i ↦ Set.Ioc (a i) (b i), ⟨a, b, rfl⟩, ?_, fun y hy ↦ ?_⟩
    · exact Filter.mem_of_superset
        ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
          fun i _ ↦ ⟨sub_lt_self _ (half_pos hr), lt_add_of_pos_right _ (half_pos hr)⟩)
        fun y hy i _ ↦ ⟨(hy i trivial).1, (hy i trivial).2.le⟩
    · refine hball ((dist_pi_lt_iff hr).mpr fun i ↦ ?_)
      have hyi : x i - r / 2 < y i ∧ y i ≤ x i + r / 2 := hy i trivial
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨a, b, rfl⟩
    by_cases hab : a ≤ b
    · rw [← NNReal.tendsto_coe]
      have hcoe (C : MultivariateCopula d) :
          ((C.measure.toProbabilityMeasure (Set.pi Set.univ fun i ↦ Set.Ioc (a i) (b i)) :
            ℝ≥0) : ℝ) =
            hyperrectVol C (fun i ↦ Set.projIcc 0 1 zero_le_one (a i))
              (fun i ↦ Set.projIcc 0 1 zero_le_one (b i)) := by
        rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.coe_toProbabilityMeasure,
          copula_measureReal_pi_Ioc C a b hab]
      simp only [hcoe, hyperrectVol_def]
      refine tendsto_finsetSum Finset.univ fun T _ ↦ ?_
      exact tendsto_const_nhds.mul
        (tendsto_multivariateSklarCopula_apply πs π hlim _)
    · rw [Pi.le_def] at hab
      push Not at hab
      obtain ⟨i, hi⟩ := hab
      have hemp : (Set.pi Set.univ fun j ↦ Set.Ioc (a j) (b j)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy ↦
          hi.not_ge ((hy i trivial).1.le.trans (hy i trivial).2)
      simp only [hemp, ProbabilityMeasure.coeFn_empty]
      exact tendsto_const_nhds

/-! ### 6. Explicit Family Calculations, Non-Vacuity, and Negative Witnesses -/

namespace MultivariateCopula

/-- **Partial flip formula for multivariate FGM copulas**: flipping coordinates `i ∈ S` negates
the dependence parameter `θ` by `(-1) ^ S.card`. -/
theorem flipSet_fgm {d : ℕ} [d.AtLeastTwo] (S : Finset (Fin d)) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm (d := d) θ hθ).flipSet S =
      fgm (d := d) ((-1 : ℝ) ^ S.card * θ) (by
        rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h]
        · simpa using hθ
        · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩) := by
  ext u
  rw [flipSet_apply, hyperrectVol_fgm, fgm_apply]
  have h1 :
      (∏ i : Fin d,
          (((if i ∈ S then (1 : unitInterval) else u i : unitInterval) : ℝ) -
            ((if i ∈ S then unitInterval.symm (u i) else 0 : unitInterval) : ℝ))) =
        ∏ i : Fin d, (u i : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi, unitInterval.coe_symm_eq]
  have h2 :
      (∏ i : Fin d,
          (1 - ((if i ∈ S then unitInterval.symm (u i) else 0 : unitInterval) : ℝ) -
            ((if i ∈ S then (1 : unitInterval) else u i : unitInterval) : ℝ))) =
        (-1 : ℝ) ^ S.card * ∏ i : Fin d, (1 - (u i : ℝ)) := by
    have hterm :
        (∏ i : Fin d,
            (1 - ((if i ∈ S then unitInterval.symm (u i) else 0 : unitInterval) : ℝ) -
              ((if i ∈ S then (1 : unitInterval) else u i : unitInterval) : ℝ))) =
          ∏ i : Fin d, (if i ∈ S then -(1 - (u i : ℝ)) else (1 - (u i : ℝ))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S <;> simp [hi, unitInterval.coe_symm_eq]
    have hsplit :
        (∏ i : Fin d, (if i ∈ S then -(1 - (u i : ℝ)) else (1 - (u i : ℝ)))) =
          (∏ i : Fin d, (if i ∈ S then (-1 : ℝ) else 1)) * ∏ i : Fin d, (1 - (u i : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hterm, hsplit, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h1, h2]
  ring

/-- Flipping coordinate `0` of `fgm θ hθ` (`d ≥ 2`) negates the FGM parameter `θ ↦ -θ`. -/
theorem flipSet_fgm_zero_singleton {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm (d := d) θ hθ).flipSet {0} =
      fgm (d := d) (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ := by
  simpa using flipSet_fgm (d := d) {0} θ hθ

/-- Non-vacuity witness: for `d ≥ 2` and nonzero parameter `θ = 1`, flipping coordinate `0` of
`fgm 1` produces a strictly distinct copula. -/
theorem fgm_flipSet_singleton_ne_self (d : ℕ) [d.AtLeastTwo] :
    (fgm (d := d) 1 ⟨by norm_num, by norm_num⟩).flipSet {0} ≠
      fgm (d := d) 1 ⟨by norm_num, by norm_num⟩ := by
  intro hEq
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hflip : (fgm (d := d) 1 ⟨by norm_num, by norm_num⟩).flipSet {0} =
      fgm (d := d) (-1) ⟨by norm_num, by norm_num⟩ := by
    simpa using flipSet_fgm_zero_singleton (d := d) 1 ⟨by norm_num, by norm_num⟩
  have hval := congrArg (fun C : MultivariateCopula d ↦ C (fun _ ↦ half)) (hflip.symm.trans hEq)
  have h1 := fgm_apply (d := d) (-1) ⟨by norm_num, by norm_num⟩ (fun _ ↦ half)
  have h2 := fgm_apply (d := d) 1 ⟨by norm_num, by norm_num⟩ (fun _ ↦ half)
  rw [h1, h2] at hval
  have hhalf : (∏ _i : Fin d, (half : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by simp [half]
  have hmul : (1 + (-1 : ℝ) * ∏ _i : Fin d, (1 - (half : ℝ))) =
      1 + (1 : ℝ) * ∏ _i : Fin d, (1 - (half : ℝ)) := mul_left_cancel₀ hhalf hval
  have h1half : (∏ _i : Fin d, (1 - (half : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num [half]
  exact h1half (by linarith)

end MultivariateCopula

/-- Negative witness (failure of copula axioms on atomic empirical CDF sublevels): for `d ≥ 1`
and `π = Measure.dirac (0 : Fin d → ℝ)`, the empirical-CDF sublevel formula fails uniform
one-dimensional marginals and is not a `d`-copula. -/
theorem not_isMultivariateCopula_sublevel_dirac (d : ℕ) [NeZero d] :
    ¬ IsMultivariateCopula d (fun u : Fin d → unitInterval ↦
      (Measure.dirac (0 : Fin d → ℝ)).real
        {x : Fin d → ℝ | ∀ i, cdfUnit ((Measure.dirac (0 : Fin d → ℝ)).map (fun y ↦ y i))
          (x i) ≤ u i}) := by
  intro hC
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm := (isMultivariateCopula_iff.mp hC).2.1 0 half
  have hcdf : cdf ((Measure.dirac (0 : Fin d → ℝ)).map (fun y : Fin d → ℝ ↦ y 0)) 0 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.map_dirac' (measurable_pi_apply 0) 0, Pi.zero_apply,
      Measure.dirac_apply' (0 : ℝ) measurableSet_Iic, Set.indicator_of_mem (le_refl 0),
      Pi.one_apply, ENNReal.toReal_one]
  have hmeas : MeasurableSet
      {x : Fin d → ℝ | ∀ i,
        cdfUnit ((Measure.dirac (0 : Fin d → ℝ)).map (fun y ↦ y i)) (x i) ≤
          Function.update (1 : Fin d → unitInterval) 0 half i} := by
    have heq : {x : Fin d → ℝ | ∀ i,
        cdfUnit ((Measure.dirac (0 : Fin d → ℝ)).map (fun y ↦ y i)) (x i) ≤
          Function.update (1 : Fin d → unitInterval) 0 half i} =
        ⋂ i : Fin d, {x : Fin d → ℝ |
          cdf ((Measure.dirac (0 : Fin d → ℝ)).map (fun y ↦ y i)) (x i) ≤
            (Function.update (1 : Fin d → unitInterval) 0 half i : ℝ)} := by
      ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((monotone_cdf _).measurable.comp (measurable_pi_apply i)) measurable_const
  rw [measureReal_def, Measure.dirac_apply' (0 : Fin d → ℝ) hmeas] at hm
  have hnot : (0 : Fin d → ℝ) ∉ {x : Fin d → ℝ | ∀ i : Fin d,
      cdfUnit ((Measure.dirac (0 : Fin d → ℝ)).map (fun y ↦ y i)) (x i) ≤
        Function.update (1 : Fin d → unitInterval) 0 half i} := by
    intro h0
    have hle := Subtype.coe_le_coe.mpr (h0 0)
    rw [Pi.zero_apply, coe_cdfUnit, hcdf, Function.update_self] at hle
    norm_num [half] at hle
  rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero] at hm
  norm_num [half] at hm

/-- Negative witness (atomic non-invariance and non-uniqueness under strictly monotone maps
without atomlessness): for `d ≥ 2`, `π = Measure.dirac (0 : Fin d → ℝ)` fails marginal
atomlessness, and under the strictly monotone map `id` two distinct `d`-copulas
(`indep d ≠ frechetUpper d`) both satisfy Sklar's representation equation for both `π` and its
pushforward; moreover in `d = 2` under the strictly anti-monotone second-coordinate flip,
`frechetUpper 2` still satisfies Sklar's equation for the pushforward while
`(frechetUpper 2).flipSet {1} ≠ frechetUpper 2`. -/
theorem dirac_strictMono_nonunique_witness {d : ℕ} (hd : 2 ≤ d) :
    let π : Measure (Fin d → ℝ) := Measure.dirac 0
    let _ : NeZero d := ⟨by omega⟩
    (∀ i : Fin d, ¬ NullSingletonClass (π.map (fun x ↦ x i))) ∧
      (∃ C₁ C₂ : MultivariateCopula d, C₁ ≠ C₂ ∧
        (∀ x : Fin d → ℝ, π.real (Set.Iic x) =
          C₁ (fun i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i))) ∧
        (∀ x : Fin d → ℝ, (π.map (fun y i ↦ id (y i))).real (Set.Iic x) =
          C₂ (fun i ↦ cdfUnit ((π.map (fun y i ↦ id (y i))).map (fun z ↦ z i)) (x i)))) ∧
      ((MultivariateCopula.frechetUpper 2).flipSet {1} ≠ MultivariateCopula.frechetUpper 2 ∧
        ∀ x : Fin 2 → ℝ,
          ((Measure.dirac (0 : Fin 2 → ℝ)).map
            (fun y i ↦ if i = 1 then -y i else y i)).real (Set.Iic x) =
            MultivariateCopula.frechetUpper 2 (fun i ↦ cdfUnit
              (((Measure.dirac (0 : Fin 2 → ℝ)).map
                (fun y j ↦ if j = 1 then -y j else y j)).map (fun z ↦ z i)) (x i))) := by
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨fun i hnull ↦ ?_,
    ⟨MultivariateCopula.indep d, MultivariateCopula.frechetUpper d,
      MultivariateCopula.indep_ne_frechetUpper hd,
      fun x ↦ measureReal_Iic_dirac_eq_copula_cdfUnit 0 (MultivariateCopula.indep d) x,
      fun x ↦ ?_⟩,
    ?_, ?_⟩
  · have hmap : (Measure.dirac (0 : Fin d → ℝ)).map (fun x ↦ x i) = Measure.dirac 0 := by
      rw [Measure.map_dirac' (measurable_pi_apply i) 0, Pi.zero_apply]
    have hs : (Measure.dirac (0 : ℝ)) ({0} : Set ℝ) = 0 := by
      rw [← hmap]; exact @measure_singleton _ _ _ hnull 0
    simp at hs
  · have hid : (Measure.dirac (0 : Fin d → ℝ)).map (fun y i ↦ id (y i)) = Measure.dirac 0 :=
      Measure.map_id
    rw [hid]
    exact measureReal_Iic_dirac_eq_copula_cdfUnit 0 (MultivariateCopula.frechetUpper d) x
  · intro hEq
    have hb := congrArg MultivariateCopula.equivBivariate hEq
    rw [MultivariateCopula.equivBivariate_frechetUpper_flipSet_one,
      MultivariateCopula.equivBivariate_frechetUpper] at hb
    exact (Copula.frechetLower_lt_indep.trans Copula.indep_lt_frechetUpper).ne hb
  · intro x
    have hmeas : Measurable (fun (y : Fin 2 → ℝ) (i : Fin 2) ↦ if i = 1 then -y i else y i) :=
      measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = 1
        · simp only [hi, ↓reduceIte]; exact (measurable_pi_apply 1).neg
        · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
    have hfix : (Measure.dirac (0 : Fin 2 → ℝ)).map
        (fun y i ↦ if i = 1 then -y i else y i) = Measure.dirac 0 := by
      rw [Measure.map_dirac' hmeas 0]
      congr 1; ext i; by_cases hi : i = 1 <;> simp [hi]
    rw [hfix]
    exact measureReal_Iic_dirac_eq_copula_cdfUnit 0 (MultivariateCopula.frechetUpper 2) x

end ProbabilityTheory
