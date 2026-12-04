/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.LoomisWhitney

import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.MultilinearKakeya
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Discrete Loomis–Whitney Inequality and Unit-Cube Integral Bridge

Under standard Lean axioms, this module formalizes the discrete Loomis–Whitney inequality in
dimension `d ≥ 2` over any finite index type `I` and constructs the unit-cube step-function
bridge connecting the finite-grid case `I = Fin N` to the continuous Lebesgue Loomis–Whitney
inequality `MeasureTheory.loomisWhitney_lintegral`.

For nonnegative codimension-one marginal functions `F j : ({k : Fin d // k ≠ j} → I) → ℝ`, the
discrete Loomis–Whitney inequality asserts that
`∑ i, ∏ j, F j (i_{-j}) ^ (1 / (d - 1)) ≤ ∏ j, (∑ u, F j u) ^ (1 / (d - 1))`.

## Main definitions

* `PaperLib.Interpolation.unitCubeStep`: unit-cube step-function embedding of discrete
  codimension-one marginals into `EuclideanSpace ℝ (Fin (d + 1))`.

## Main results

* `PaperLib.Interpolation.loomis_whitney`: discrete Loomis–Whitney inequality for `d ≥ 2`.
* `PaperLib.Interpolation.unitCubeStep_def`: explicit indicator-sum formula for `unitCubeStep`.
* `PaperLib.Interpolation.measurable_unitCubeStep`: Borel measurability of `unitCubeStep`.
* `PaperLib.Interpolation.loomis_whitney_lintegral`: exact `lintegral` identities and bound
  relating `unitCubeStep` to `MeasureTheory.loomisWhitney_lintegral`.
* `PaperLib.Interpolation.exists_loomis_whitney_equality`: existence of nonnegative, not
  identically zero, nonconstant marginals at `d = 2` and `I = Fin 2` attaining equality in
  `loomis_whitney`.

## References

* L. H. Loomis and H. Whitney, *An inequality related to the isoperimetric inequality*,
  Bull. Amer. Math. Soc. **55** (1949), 961–962, `doi:10.1090/S0002-9904-1949-09320-5`.
* A. Benedek and R. Panzone, *The space $L^p$, with mixed norm*, Duke Math. J. **28** (1961),
  301–324, `doi:10.1215/S0012-7094-61-02828-9`.
* E. F. Beckenbach and R. Bellman, *Inequalities*, Springer, Berlin–Heidelberg, 1961,
  `doi:10.1007/978-3-642-64971-4`.
* L. Grafakos, *Modern Fourier Analysis*, Graduate Texts in Mathematics, Springer, New York,
  2014, `doi:10.1007/978-1-4939-1230-8`.
-/

namespace PaperLib.Interpolation

open MeasureTheory

private noncomputable def succAboveSubtypeEquiv {n : ℕ} (j : Fin (n + 1)) :
    Fin n ≃ {k : Fin (n + 1) // k ≠ j} where
  toFun t := ⟨j.succAbove t, Fin.succAbove_ne j t⟩
  invFun k := (Fin.exists_succAbove_eq k.2).choose
  left_inv t := (Fin.succAboveEmb j).injective
    (Fin.exists_succAbove_eq (Fin.succAbove_ne j t)).choose_spec
  right_inv k := Subtype.ext (Fin.exists_succAbove_eq k.2).choose_spec

private lemma succAbove_succAboveSubtypeEquiv_symm {n : ℕ} (j : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ j}) :
    j.succAbove ((succAboveSubtypeEquiv j).symm k) = k.1 :=
  (Fin.exists_succAbove_eq k.2).choose_spec

private def natCubeSet {n : ℕ} (v : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ t : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y t) ⁻¹'
    Set.Ico ((v t : ℕ) : ℝ) (((v t : ℕ) : ℝ) + 1)

private lemma mem_natCubeSet_iff {n : ℕ} (v : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ natCubeSet v ↔
      ∀ t : Fin n, y t ∈ Set.Ico ((v t : ℕ) : ℝ) (((v t : ℕ) : ℝ) + 1) := by
  simp [natCubeSet]

private lemma measurableSet_natCubeSet {n : ℕ} (v : Fin n → ℕ) :
    MeasurableSet (natCubeSet v) :=
  MeasurableSet.iInter fun t ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) t).measurable

private lemma natCubeSet_eq_unique {n : ℕ} {v₁ v₂ : Fin n → ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (h₁ : y ∈ natCubeSet v₁) (h₂ : y ∈ natCubeSet v₂) : v₁ = v₂ := by
  ext t
  have ht₁ := (mem_natCubeSet_iff v₁ y).mp h₁ t
  have ht₂ := (mem_natCubeSet_iff v₂ y).mp h₂ t
  have hlt₁ : v₁ t < v₂ t + 1 := by
    exact_mod_cast (lt_of_le_of_lt ht₁.1 ht₂.2)
  have hlt₂ : v₂ t < v₁ t + 1 := by
    exact_mod_cast (lt_of_le_of_lt ht₂.1 ht₁.2)
  omega

private lemma volume_natCubeSet {n : ℕ} (v : Fin n → ℕ) :
    volume (natCubeSet v) = 1 := by
  have hpre : natCubeSet v =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
        Set.univ.pi (fun t : Fin n ↦ Set.Ico ((v t : ℕ) : ℝ) (((v t : ℕ) : ℝ) + 1)) := by
    ext y
    simp [natCubeSet]
  have hmeas_pi : MeasurableSet
      (Set.univ.pi (fun t : Fin n ↦ Set.Ico ((v t : ℕ) : ℝ) (((v t : ℕ) : ℝ) + 1))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hmeas_pi.nullMeasurableSet,
    Real.volume_pi_Ico]
  simp

private lemma lintegral_sum_natCubeSet_indicator {n : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℕ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n),
      ∑ i : ι, (natCubeSet (v i)).indicator (fun _ ↦ ENNReal.ofReal (c i)) x) =
      ENNReal.ofReal (∑ i : ι, c i) := by
  have hmeas : ∀ i : ι,
      Measurable ((natCubeSet (v i)).indicator (fun _ ↦ ENNReal.ofReal (c i))) :=
    fun _ ↦ measurable_const.indicator (measurableSet_natCubeSet _)
  rw [MeasureTheory.lintegral_finsetSum Finset.univ (fun i _ ↦ hmeas i)]
  have hterm : ∀ i : ι,
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        (natCubeSet (v i)).indicator (fun _ ↦ ENNReal.ofReal (c i)) x =
        ENNReal.ofReal (c i) := fun i ↦ by
    rw [lintegral_indicator (measurableSet_natCubeSet _), setLIntegral_const,
      volume_natCubeSet, mul_one]
  simp_rw [hterm]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hc i).symm

public section

/-- **Discrete Loomis–Whitney inequality**: for every integer dimension `d ≥ 2`, finite index
type `I`, and nonnegative functions `F j : ({k : Fin d // k ≠ j} → I) → ℝ`,
`∑ i : Fin d → I, ∏ j : Fin d, F j (fun k ↦ i k.1) ^ (1 / ((d : ℝ) - 1)) ≤
∏ j : Fin d, (∑ u : {k : Fin d // k ≠ j} → I, F j u) ^ (1 / ((d : ℝ) - 1))`. -/
theorem loomis_whitney {d : ℕ} (hd : 2 ≤ d) {I : Type*} [Fintype I]
    (F : (j : Fin d) → ({k : Fin d // k ≠ j} → I) → ℝ)
    (hF : ∀ j u, 0 ≤ F j u) :
    ∑ i : Fin d → I, ∏ j : Fin d, F j (fun k ↦ i k.1) ^ (1 / ((d : ℝ) - 1)) ≤
      ∏ j : Fin d, (∑ u : {k : Fin d // k ≠ j} → I, F j u) ^ (1 / ((d : ℝ) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  let e : ∀ j : Fin (n + 1), (Fin n → I) ≃ ({k : Fin (n + 1) // k ≠ j} → I) :=
    fun j ↦ Equiv.piCongrLeft' (fun _ ↦ I) (succAboveSubtypeEquiv j)
  let A : Fin (n + 1) → (Fin n → I) → ℝ := fun j v ↦ F j (e j v)
  have hLW := MeasureTheory.discrete_loomis_whitney (Finset.univ : Finset I) hn A
    (fun j v _ ↦ hF j (e j v))
  simp only [Fintype.piFinset_univ] at hLW
  have hexp : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) = (1 : ℝ) / (n : ℝ) := by
    push_cast
    ring
  simp_rw [hexp]
  have hLHS : ∑ i : Fin (n + 1) → I, ∏ j : Fin (n + 1),
        F j (fun k ↦ i k.1) ^ (1 / (n : ℝ)) =
      ∑ i : Fin (n + 1) → I, ∏ j : Fin (n + 1),
        A j (j.removeNth i) ^ (1 / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    ext ⟨k, hk⟩
    dsimp only [A, e, Equiv.piCongrLeft'_apply, Fin.removeNth]
    exact congrArg i (succAbove_succAboveSubtypeEquiv_symm j ⟨k, hk⟩).symm
  have hRHS : ∏ j : Fin (n + 1), (∑ v : Fin n → I, A j v) ^ (1 / (n : ℝ)) =
      ∏ j : Fin (n + 1), (∑ u : {k : Fin (n + 1) // k ≠ j} → I, F j u) ^ (1 / (n : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    exact Fintype.sum_equiv (e j) (fun v ↦ F j (e j v)) (F j) (fun _ ↦ rfl)
  rw [hLHS, ← hRHS]
  exact hLW

/-- Unit-cube step-function embedding of a discrete codimension-one marginal
`F j : ({k : Fin (d + 2) // k ≠ j} → Fin N) → ℝ` into `EuclideanSpace ℝ (Fin (d + 1))`,
assigning value `ENNReal.ofReal (F j u)` on the unit box `∏ t, [u (j.succAbove t), u (...) + 1)`
and `0` outside `[0, N)^{d + 1}`. -/
noncomputable def unitCubeStep {d N : ℕ}
    (F : (j : Fin (d + 2)) → ({k : Fin (d + 2) // k ≠ j} → Fin N) → ℝ)
    (j : Fin (d + 2)) (y : EuclideanSpace ℝ (Fin (d + 1))) : ENNReal :=
  ∑ u : {k : Fin (d + 2) // k ≠ j} → Fin N,
    Set.indicator (natCubeSet (fun t ↦ (u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val))
      (fun _ ↦ ENNReal.ofReal (F j u)) y

/-- Explicit indicator-sum formula for `PaperLib.Interpolation.unitCubeStep`. -/
theorem unitCubeStep_def {d N : ℕ}
    (F : (j : Fin (d + 2)) → ({k : Fin (d + 2) // k ≠ j} → Fin N) → ℝ)
    (j : Fin (d + 2)) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    unitCubeStep F j y =
      ∑ u : {k : Fin (d + 2) // k ≠ j} → Fin N,
        Set.indicator
          {z : EuclideanSpace ℝ (Fin (d + 1)) | ∀ t : Fin (d + 1),
            z t ∈ Set.Ico ((u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val : ℝ)
              (((u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val : ℝ) + 1)}
          (fun _ ↦ ENNReal.ofReal (F j u)) y := by
  unfold unitCubeStep
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hset : natCubeSet (fun t ↦ (u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val) =
      {z : EuclideanSpace ℝ (Fin (d + 1)) | ∀ t : Fin (d + 1),
        z t ∈ Set.Ico ((u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val : ℝ)
          (((u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val : ℝ) + 1)} := by
    ext z
    simp [natCubeSet]
  rw [hset]

/-- Measurability of `PaperLib.Interpolation.unitCubeStep`. -/
@[fun_prop]
theorem measurable_unitCubeStep {d N : ℕ}
    (F : (j : Fin (d + 2)) → ({k : Fin (d + 2) // k ≠ j} → Fin N) → ℝ)
    (j : Fin (d + 2)) :
    Measurable (unitCubeStep F j) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.indicator (measurableSet_natCubeSet _)

private lemma prod_unitCubeStep_loomisProj_eq {d N : ℕ}
    (F : (j : Fin (d + 2)) → ({k : Fin (d + 2) // k ≠ j} → Fin N) → ℝ)
    (hF : ∀ j u, 0 ≤ F j u) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    (∏ j : Fin (d + 2),
      unitCubeStep F j (MeasureTheory.loomisProj j x) ^ (1 / ((d + 1 : ℕ) : ℝ))) =
    ∑ i : Fin (d + 2) → Fin N,
      (natCubeSet (fun k ↦ (i k).val)).indicator
        (fun _ ↦ ENNReal.ofReal (∏ j : Fin (d + 2),
          F j (fun k ↦ i k.1) ^ (1 / ((d + 1 : ℕ) : ℝ)))) x := by
  classical
  let e : ∀ j : Fin (d + 2), Fin (d + 1) ≃ {k : Fin (d + 2) // k ≠ j} :=
    succAboveSubtypeEquiv
  have he_inj : ∀ j, Function.Injective (fun (u : {k : Fin (d + 2) // k ≠ j} → Fin N)
      (t : Fin (d + 1)) ↦ (u (e j t)).val) := by
    intro j u₁ u₂ h
    ext ⟨k, hk⟩
    have hval := congr_fun h ((e j).symm ⟨k, hk⟩)
    dsimp only at hval
    rw [(e j).apply_symm_apply ⟨k, hk⟩] at hval
    exact hval
  have hexp_pos : (0 : ℝ) < 1 / ((d + 1 : ℕ) : ℝ) := by positivity
  by_cases hx : ∃ i : Fin (d + 2) → Fin N, x ∈ natCubeSet (fun k ↦ (i k).val)
  · -- Step 1: `x` lies in a unique integer box indexed by `i : Fin (d + 2) → Fin N`.
    rcases hx with ⟨i, hxi⟩
    have huniq_i : ∀ i' : Fin (d + 2) → Fin N,
        x ∈ natCubeSet (fun k ↦ (i' k).val) → i' = i := by
      intro i' hxi'
      have hv := natCubeSet_eq_unique hxi' hxi
      ext k
      exact congr_fun hv k
    have hsum_i :
        (∑ i' : Fin (d + 2) → Fin N,
          (natCubeSet (fun k ↦ (i' k).val)).indicator
            (fun _ ↦ ENNReal.ofReal (∏ j : Fin (d + 2),
              F j (fun k ↦ i' k.1) ^ (1 / ((d + 1 : ℕ) : ℝ)))) x) =
        ENNReal.ofReal (∏ j : Fin (d + 2), F j (fun k ↦ i k.1) ^ (1 / ((d + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_eq_single i]
      · exact Set.indicator_of_mem hxi _
      · intro i' _ hne
        exact Set.indicator_of_notMem (fun h' ↦ hne (huniq_i i' h')) _
      · intro hm
        exact absurd (Finset.mem_univ i) hm
    have hstep_j : ∀ j : Fin (d + 2),
        unitCubeStep F j (MeasureTheory.loomisProj j x) =
          ENNReal.ofReal (F j (fun k ↦ i k.1)) := by
      intro j
      let u₀ : {k : Fin (d + 2) // k ≠ j} → Fin N := fun k ↦ i k.1
      have hproj_mem :
          MeasureTheory.loomisProj j x ∈ natCubeSet (fun t ↦ (u₀ (e j t)).val) := by
        rw [mem_natCubeSet_iff]
        intro t
        rw [MeasureTheory.loomisProj_apply]
        exact (mem_natCubeSet_iff _ x).mp hxi (j.succAbove t)
      rw [unitCubeStep, Finset.sum_eq_single u₀]
      · exact Set.indicator_of_mem hproj_mem _
      · intro u _ hne
        refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) _
        exact he_inj j (natCubeSet_eq_unique hmem hproj_mem)
      · intro hm
        exact absurd (Finset.mem_univ u₀) hm
    rw [hsum_i]
    simp_rw [hstep_j]
    have hrpow_nn : ∀ j : Fin (d + 2),
        0 ≤ F j (fun k ↦ i k.1) ^ (1 / ((d + 1 : ℕ) : ℝ)) := fun j ↦
      Real.rpow_nonneg (hF j _) _
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hrpow_nn j]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact ENNReal.ofReal_rpow_of_nonneg (hF j _) hexp_pos.le
  · -- Step 2: `x` misses all boxes, so at least one projection `loomisProj j₀ x` misses all boxes.
    have hsum0 :
        (∑ i' : Fin (d + 2) → Fin N,
          (natCubeSet (fun k ↦ (i' k).val)).indicator
            (fun _ ↦ ENNReal.ofReal (∏ j : Fin (d + 2),
              F j (fun k ↦ i' k.1) ^ (1 / ((d + 1 : ℕ) : ℝ)))) x) = 0 :=
      Finset.sum_eq_zero fun i' _ ↦
        Set.indicator_of_notMem (fun hmem ↦ hx ⟨i', hmem⟩) _
    rw [hsum0]
    have h01 : (0 : Fin (d + 2)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < d + 2)] at hv
    have hmiss : ∃ j : Fin (d + 2),
        ∀ u : {k : Fin (d + 2) // k ≠ j} → Fin N,
          MeasureTheory.loomisProj j x ∉ natCubeSet (fun t ↦ (u (e j t)).val) := by
      by_contra hall
      push Not at hall
      rcases hall (0 : Fin (d + 2)) with ⟨u₀, hu₀⟩
      rcases hall (1 : Fin (d + 2)) with ⟨u₁, hu₁⟩
      let i : Fin (d + 2) → Fin N := fun k ↦
        if hk0 : k = 0 then u₁ ⟨0, h01⟩ else u₀ ⟨k, hk0⟩
      apply hx
      refine ⟨i, (mem_natCubeSet_iff _ x).mpr fun k ↦ ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hmem1 := (mem_natCubeSet_iff _ (MeasureTheory.loomisProj (1 : Fin (d + 2)) x)).mp
          hu₁ ((e (1 : Fin (d + 2))).symm ⟨0, h01⟩)
        have hspec := succAbove_succAboveSubtypeEquiv_symm (1 : Fin (d + 2)) ⟨0, h01⟩
        rw [MeasureTheory.loomisProj_apply, hspec] at hmem1
        simpa [i, e] using hmem1
      · have hmem0 := (mem_natCubeSet_iff _ (MeasureTheory.loomisProj (0 : Fin (d + 2)) x)).mp
          hu₀ ((e (0 : Fin (d + 2))).symm ⟨k, hk0⟩)
        have hspec := succAbove_succAboveSubtypeEquiv_symm (0 : Fin (d + 2)) ⟨k, hk0⟩
        rw [MeasureTheory.loomisProj_apply, hspec] at hmem0
        simpa [i, hk0, e] using hmem0
    rcases hmiss with ⟨j₀, hj₀⟩
    have hstep0 : unitCubeStep F j₀ (MeasureTheory.loomisProj j₀ x) = 0 := by
      rw [unitCubeStep]
      exact Finset.sum_eq_zero fun u _ ↦ Set.indicator_of_notMem (hj₀ u) _
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [hstep0, ENNReal.zero_rpow_of_pos hexp_pos]

/-- **Continuous-to-discrete Loomis–Whitney bridge**: for unit-cube step functions
`unitCubeStep F j` on `EuclideanSpace ℝ (Fin (d + 1))`, the Lebesgue `lintegral` over
`EuclideanSpace ℝ (Fin (d + 2))` of the product of projected step functions equals the discrete
Loomis–Whitney sum, the single-site `lintegral` of `unitCubeStep F j` equals the discrete marginal
sum, and `MeasureTheory.loomisWhitney_lintegral` yields the corresponding `lintegral` bound. -/
theorem loomis_whitney_lintegral {d N : ℕ}
    (F : (j : Fin (d + 2)) → ({k : Fin (d + 2) // k ≠ j} → Fin N) → ℝ)
    (hF : ∀ j u, 0 ≤ F j u) :
    (∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
      ∏ j : Fin (d + 2),
        unitCubeStep F j (MeasureTheory.loomisProj j x) ^ (1 / ((d + 1 : ℕ) : ℝ))) =
      ENNReal.ofReal (∑ i : Fin (d + 2) → Fin N,
        ∏ j : Fin (d + 2), F j (fun k ↦ i k.1) ^ (1 / ((d + 1 : ℕ) : ℝ))) ∧
    (∀ j : Fin (d + 2),
      ∫⁻ y : EuclideanSpace ℝ (Fin (d + 1)), unitCubeStep F j y =
        ENNReal.ofReal (∑ u : {k : Fin (d + 2) // k ≠ j} → Fin N, F j u)) ∧
    (∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
      ∏ j : Fin (d + 2),
        unitCubeStep F j (MeasureTheory.loomisProj j x) ^ (1 / ((d + 1 : ℕ) : ℝ))) ≤
      ∏ j : Fin (d + 2),
        (∫⁻ y : EuclideanSpace ℝ (Fin (d + 1)), unitCubeStep F j y) ^
          (1 / ((d + 1 : ℕ) : ℝ)) := by
  have hLHS :
      (∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
        ∏ j : Fin (d + 2),
          unitCubeStep F j (MeasureTheory.loomisProj j x) ^ (1 / ((d + 1 : ℕ) : ℝ))) =
        ENNReal.ofReal (∑ i : Fin (d + 2) → Fin N,
          ∏ j : Fin (d + 2), F j (fun k ↦ i k.1) ^ (1 / ((d + 1 : ℕ) : ℝ))) := by
    simp_rw [prod_unitCubeStep_loomisProj_eq F hF]
    exact lintegral_sum_natCubeSet_indicator (ι := Fin (d + 2) → Fin N)
      (fun i k ↦ (i k).val)
      (fun i ↦ ∏ j : Fin (d + 2), F j (fun k ↦ i k.1) ^ (1 / ((d + 1 : ℕ) : ℝ)))
      (fun i ↦ Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hF j _) _)
  have hRHS : ∀ j : Fin (d + 2),
      ∫⁻ y : EuclideanSpace ℝ (Fin (d + 1)), unitCubeStep F j y =
        ENNReal.ofReal (∑ u : {k : Fin (d + 2) // k ≠ j} → Fin N, F j u) := by
    intro j
    have hstep : unitCubeStep F j = fun y ↦
        ∑ u : {k : Fin (d + 2) // k ≠ j} → Fin N,
          (natCubeSet (fun t ↦ (u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val)).indicator
            (fun _ ↦ ENNReal.ofReal (F j u)) y := rfl
    rw [hstep]
    exact lintegral_sum_natCubeSet_indicator (ι := {k : Fin (d + 2) // k ≠ j} → Fin N)
      (fun u t ↦ (u ⟨j.succAbove t, Fin.succAbove_ne j t⟩).val)
      (F j) (hF j)
  have hIneq :
      (∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
        ∏ j : Fin (d + 2),
          unitCubeStep F j (MeasureTheory.loomisProj j x) ^ (1 / ((d + 1 : ℕ) : ℝ))) ≤
        ∏ j : Fin (d + 2),
          (∫⁻ y : EuclideanSpace ℝ (Fin (d + 1)), unitCubeStep F j y) ^
            (1 / ((d + 1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      MeasureTheory.loomisWhitney_lintegral d (unitCubeStep F) (measurable_unitCubeStep F)
  exact ⟨hLHS, hRHS, hIneq⟩

/-- **Nonconstant sharpness for the discrete Loomis–Whitney inequality**: at `d = 2` and
`I = Fin 2`, there exist nonnegative marginals `F` that are not identically zero and not constant
attaining equality in `PaperLib.Interpolation.loomis_whitney`. -/
theorem exists_loomis_whitney_equality :
    ∃ (F : (j : Fin 2) → ({k : Fin 2 // k ≠ j} → Fin 2) → ℝ),
      (∀ j u, 0 ≤ F j u) ∧
      (∃ j u, 0 < F j u) ∧
      (∃ j u v, F j u ≠ F j v) ∧
      ∑ i : Fin 2 → Fin 2, ∏ j : Fin 2, F j (fun k ↦ i k.1) ^ (1 / ((2 : ℝ) - 1)) =
        ∏ j : Fin 2, (∑ u : {k : Fin 2 // k ≠ j} → Fin 2, F j u) ^ (1 / ((2 : ℝ) - 1)) := by
  let F : (j : Fin 2) → ({k : Fin 2 // k ≠ j} → Fin 2) → ℝ := fun j ↦
    match j with
    | 0 => fun u ↦ if u ⟨1, by decide⟩ = 0 then 1 else 2
    | 1 => fun u ↦ if u ⟨0, by decide⟩ = 0 then 1 else 3
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro j u
    fin_cases j <;> dsimp only [F] <;> split_ifs <;> norm_num
  · refine ⟨0, fun _ ↦ 0, ?_⟩
    dsimp only [F]
    norm_num
  · refine ⟨0, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
    dsimp only [F]
    norm_num
  · have hexp : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
    simp_rw [hexp, Real.rpow_one]
    let e0 : Fin 2 ≃ ({k : Fin 2 // k ≠ (0 : Fin 2)} → Fin 2) :=
      { toFun := fun x _ ↦ x
        invFun := fun u ↦ u ⟨1, by decide⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by
          ext ⟨k, hk⟩
          fin_cases k
          · simp at hk
          · rfl }
    let e1 : Fin 2 ≃ ({k : Fin 2 // k ≠ (1 : Fin 2)} → Fin 2) :=
      { toFun := fun x _ ↦ x
        invFun := fun u ↦ u ⟨0, by decide⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by
          ext ⟨k, hk⟩
          fin_cases k
          · rfl
          · simp at hk }
    let ep : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p k ↦ if k = 0 then p.1 else p.2
        invFun := fun i ↦ (i 0, i 1)
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun i ↦ by ext k; fin_cases k <;> rfl }
    rw [← Fintype.sum_equiv ep _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    conv_rhs =>
      rw [Fin.prod_univ_two, ← Fintype.sum_equiv e0 _ _ (fun _ ↦ rfl),
        ← Fintype.sum_equiv e1 _ _ (fun _ ↦ rfl)]
    simp_rw [Fin.prod_univ_two, Fin.sum_univ_two]
    dsimp only [F, ep, e0, e1, Equiv.coe_fn_mk]
    norm_num

end

end PaperLib.Interpolation
