/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.Basic
public import PaperLib.Analysis.PolydiscDirichletSpace.Interpolation
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.Analytic.PartialDeriv
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Partial-Derivative Shift Equivalences on Polydisc Dirichlet Spaces

This module proves that coordinate partial differentiation $\partial_{z_k}$ maps
`Complex.PolydiscDirichletSpace α` boundedly into
`Complex.PolydiscDirichletSpace (Function.update α k (α k - 2))` and characterizes membership
in `Complex.PolydiscDirichletSpace α` via all coordinate partial derivatives:

1. **Taylor coefficient shift**: `holomorphicTaylorCoeff_partialDeriv`.
2. **Bounded partial derivative operator**: `partialDeriv` and `partialDeriv_apply_of_mem`.
3. **Partial-derivative membership equivalence**: `mem_dirichlet_iff_forall_partialDeriv`.

## Main declarations

* `Complex.PolydiscDirichletSpace.differentiableOn_partialDeriv_unitPolydisc`
* `Complex.PolydiscDirichletSpace.holomorphicTaylorCoeff_partialDeriv`
* `Complex.PolydiscDirichletSpace.partialDeriv`
* `Complex.PolydiscDirichletSpace.partialDeriv_apply_of_mem`
* `Complex.PolydiscDirichletSpace.mem_dirichlet_iff_forall_partialDeriv`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex.PolydiscDirichletSpace

open Complex
open PaperLib.Analysis.PolydiscDirichletSpace (SatisfiesPolydiscDirichletBound)

/-- Coordinate partial derivatives preserve holomorphicity on `unitPolydisc n`. -/
theorem differentiableOn_partialDeriv_unitPolydisc {n : ℕ} (k : Fin n)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n)) :
    DifferentiableOn ℂ (TauCeti.partialDeriv k f) (unitPolydisc n) := by
  intro z hz
  have hf_an : AnalyticOnNhd ℂ f (unitPolydisc n) :=
    hf.analyticOnNhd_of_finiteDimensional (isOpen_unitPolydisc n)
  let ev : ((Fin n → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
  have hdf_an : AnalyticOnNhd ℂ (fun w ↦ fderiv ℂ f w (Pi.single k 1)) (unitPolydisc n) :=
    fun w hw ↦ (ev.analyticAt _).comp (hf_an w hw).fderiv
  exact ((hdf_an z hz).differentiableAt.differentiableWithinAt).congr
    (fun _ _ ↦ by rw [TauCeti.partialDeriv_apply]) (by rw [TauCeti.partialDeriv_apply])

private lemma iteratedFDeriv_partialDeriv_eq {n : ℕ} (k : Fin n)
    {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    ∀ (m : ℕ) {z : Fin n → ℂ} (_ : z ∈ U) (v : Fin m → (Fin n → ℂ)),
      iteratedFDeriv ℂ m (TauCeti.partialDeriv k f) z v =
        iteratedFDeriv ℂ (m + 1) f z (Fin.snoc v (Pi.single k 1))
  | 0, z, _, v => by
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
    simp [TauCeti.partialDeriv_apply, Fin.snoc]
  | m + 1, z, hz, v => by
    have hD_an : AnalyticOnNhd ℂ (iteratedFDeriv ℂ (m + 1) f) U :=
      (hf.analyticOnNhd_of_finiteDimensional hU).iteratedFDeriv (m + 1)
    let ev : ((Fin n → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
    have hD_pd : DifferentiableAt ℂ (iteratedFDeriv ℂ m (TauCeti.partialDeriv k f)) z := by
      have hpd_diff : DifferentiableOn ℂ (TauCeti.partialDeriv k f) U := fun w hw ↦
        (((ev.analyticAt _).comp
          (hf.analyticOnNhd_of_finiteDimensional hU w hw).fderiv).differentiableAt
          |>.differentiableWithinAt).congr
          (fun _ _ ↦ by rw [TauCeti.partialDeriv_apply]; rfl)
          (by rw [TauCeti.partialDeriv_apply]; rfl)
      have hpd_an := (hpd_diff.analyticOnNhd_of_finiteDimensional hU).iteratedFDeriv m z hz
      exact hpd_an.differentiableAt
    have hev : (fun y ↦ iteratedFDeriv ℂ m (TauCeti.partialDeriv k f) y (Fin.tail v)) =ᶠ[𝓝 z]
        fun y ↦ iteratedFDeriv ℂ (m + 1) f y (Fin.snoc (Fin.tail v) (Pi.single k 1)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact iteratedFDeriv_partialDeriv_eq k hU hf m hy (Fin.tail v)
    rw [hD_pd.iteratedFDeriv_succ_apply_left', Filter.EventuallyEq.fderiv_eq hev,
      fderiv_continuousMultilinear_apply_const (hD_an z hz).differentiableAt,
      ContinuousLinearMap.flipMultilinear_apply_apply]
    change fderiv ℂ (iteratedFDeriv ℂ (m + 1) f) z (v 0) (Fin.snoc (Fin.tail v) (Pi.single k 1)) =
      iteratedFDeriv ℂ (m + 2) f z (Fin.snoc v (Pi.single k 1))
    rw [iteratedFDeriv_succ_apply_left]
    have h0 : Fin.snoc (α := fun _ ↦ Fin n → ℂ) v (Pi.single k 1) 0 = v 0 := by
      change Fin.snoc (α := fun _ ↦ Fin n → ℂ) v (Pi.single k 1)
        (0 : Fin (m + 1)).castSucc = v 0
      rw [Fin.snoc_castSucc]
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Fin n → ℂ) v (Pi.single k 1)) =
        Fin.snoc (Fin.tail v) (Pi.single k 1) := by
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]; simp only [Fin.tail]; rw [Fin.succ_last, Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; simp only [Fin.tail]; rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [h0, htail]

/-- Taylor coefficient shift formula for `TauCeti.partialDeriv k f` on `unitPolydisc n`:
`(m + e_k)!` vs `m!` yields `holomorphicTaylorCoeff (∂_k f) 0 m = (m_k + 1) c_{m + e_k}(f)`. -/
theorem holomorphicTaylorCoeff_partialDeriv {n : ℕ} (k : Fin n)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n)) (m : Fin n → ℕ) :
    holomorphicTaylorCoeff (TauCeti.partialDeriv k f) 0 m =
      ((m k + 1 : ℕ) : ℂ) * holomorphicTaylorCoeff f 0 (m + Pi.single k 1) := by
  classical
  have hdiff_pd : DifferentiableOn ℂ (TauCeti.partialDeriv k f) (unitPolydisc n) :=
    differentiableOn_partialDeriv_unitPolydisc k hf
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.analyticAt_of_finiteDimensional
      ((isOpen_unitPolydisc n).mem_nhds (zero_mem_unitPolydisc n))
  have hpd_an : AnalyticAt ℂ (TauCeti.partialDeriv k f) 0 :=
    hdiff_pd.analyticAt_of_finiteDimensional
      ((isOpen_unitPolydisc n).mem_nhds (zero_mem_unitPolydisc n))
  let α : MultiIndex n := m
  let β : MultiIndex n := m + Pi.single k 1
  have h1 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hpd_an α
  have h2 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hf_an β
  have hdeg : MultiIndex.degree β = MultiIndex.degree α + 1 := by
    change MultiIndex.degree (m + Pi.single k 1) = MultiIndex.degree m + 1
    rw [MultiIndex.degree_add, MultiIndex.degree_single]
  have hcoord : ∀ v : Fin (MultiIndex.degree α) → Fin n,
      iteratedFDeriv ℂ (MultiIndex.degree α) (TauCeti.partialDeriv k f) 0
          (fun j ↦ Pi.single (v j) 1) =
        iteratedFDeriv ℂ (MultiIndex.degree β) f 0
          (fun j ↦ Pi.single
            (Fin.snoc (α := fun _ ↦ Fin n) v k ((finCongr hdeg) j)) 1) :=
    fun v ↦ by
      have h := iteratedFDeriv_partialDeriv_eq k (isOpen_unitPolydisc n) hf
        (MultiIndex.degree α) (zero_mem_unitPolydisc n) (fun j ↦ Pi.single (v j) 1)
      rw [h]
      have hcast : ∀ (d' : ℕ) (hd : d' = MultiIndex.degree α + 1)
          (w : Fin (MultiIndex.degree α + 1) → Fin n → ℂ),
          iteratedFDeriv ℂ (MultiIndex.degree α + 1) f 0 w =
            iteratedFDeriv ℂ d' f 0 (fun j ↦ w (finCongr hd j)) := by
        rintro _ rfl w; rfl
      rw [hcast (MultiIndex.degree β) hdeg _]
      congr 1; ext j
      refine Fin.lastCases (by simp) (fun i ↦ by simp) (finCongr hdeg j)
  have hpd_eq : partialDerivVec ℂ α (TauCeti.partialDeriv k f) 0 =
      partialDerivVec ℂ β f 0 := by
    rw [partialDerivVec_def, partialDerivVec_def, hcoord (MultiIndex.coordFun α)]
    let e : Fin (MultiIndex.degree β) ≃ Fin (MultiIndex.degree α + 1) := finCongr hdeg
    let a : Fin (MultiIndex.degree β) → Fin n :=
      fun j ↦ Fin.snoc (α := fun _ ↦ Fin n) (MultiIndex.coordFun α) k (e j)
    let b : Fin (MultiIndex.degree β) → Fin n := MultiIndex.coordFun β
    have hcard : ∀ i : Fin n, Fintype.card {j // a j = i} = Fintype.card {j // b j = i} := by
      intro i
      have ha : Fintype.card {j // a j = i} =
          Fintype.card {j : Fin (MultiIndex.degree α + 1) //
            Fin.snoc (α := fun _ ↦ Fin n) (MultiIndex.coordFun α) k j = i} :=
        Fintype.card_congr
          { toFun := fun j ↦ ⟨e j.1, j.2⟩
            invFun := fun j ↦ ⟨e.symm j.1, by simp [a, j.2]⟩
            left_inv := fun j ↦ Subtype.ext (e.symm_apply_apply j.1)
            right_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.1) }
      have hsnoc : Fintype.card {j : Fin (MultiIndex.degree α + 1) //
            Fin.snoc (α := fun _ ↦ Fin n) (MultiIndex.coordFun α) k j = i} =
          α i + (if k = i then 1 else 0) := by
        rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_castSucc]
        have hrest : (∑ j : Fin (MultiIndex.degree α),
            if Fin.snoc (α := fun _ ↦ Fin n) (MultiIndex.coordFun α) k j.castSucc = i
            then 1 else 0) = α i := by
          simpa only [Fin.snoc_castSucc, ← Finset.card_filter, ← Fintype.card_subtype] using
            MultiIndex.card_coordFun_eq α i
        rw [hrest, Fin.snoc_last]
      have hb : Fintype.card {j // b j = i} = β i := MultiIndex.card_coordFun_eq β i
      rw [ha, hsnoc, hb]
      by_cases hki : k = i
      · subst hki; simp [β, α]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki, add_zero]; dsimp [β, α]
        rw [Pi.single_eq_of_ne (Ne.symm hki), add_zero]
    have hperm_ex : ∃ σ : Equiv.Perm (Fin (MultiIndex.degree β)), a ∘ σ = b := by
      let eqv : ∀ i : Fin n, {j // a j = i} ≃ {j // b j = i} :=
        fun i ↦ Classical.choice ⟨Fintype.equivOfCardEq (hcard i)⟩
      let σ : Equiv.Perm (Fin (MultiIndex.degree β)) :=
        (Equiv.sigmaFiberEquiv b).symm.trans
          ((Equiv.sigmaCongrRight fun i ↦ (eqv i).symm).trans (Equiv.sigmaFiberEquiv a))
      refine ⟨σ, funext fun j ↦ ?_⟩
      have h1 : ∀ s : Σ i, {j // a j = i}, a (Equiv.sigmaFiberEquiv a s) = s.1 := fun s ↦ s.2.2
      have h2 := h1 ((Equiv.sigmaCongrRight fun i ↦ (eqv i).symm)
        ((Equiv.sigmaFiberEquiv b).symm j))
      change a (Equiv.sigmaFiberEquiv a ((Equiv.sigmaCongrRight fun i ↦ (eqv i).symm)
        ((Equiv.sigmaFiberEquiv b).symm j))) = b j
      rw [h2]; exact ((Equiv.sigmaFiberEquiv b).symm j).2.2
    obtain ⟨σ, hσ⟩ := hperm_ex
    have hfun : (fun j ↦ Pi.single (b j) (1 : ℂ)) =
        (fun j ↦ Pi.single (M := fun _ ↦ ℂ) (a j) (1 : ℂ)) ∘ σ := by
      funext j; simp only [Function.comp_apply, ← congr_fun hσ j]
    rw [hfun]
    exact (hf_an.contDiffAt.iteratedFDeriv_comp_perm _ σ).symm
  rw [hpd_eq, h2, smul_eq_mul, smul_eq_mul] at h1
  have hfac_b : (MultiIndex.factorial β : ℂ) =
      ((m k + 1 : ℕ) : ℂ) * (MultiIndex.factorial α : ℂ) := by
    have hnat : MultiIndex.factorial β = (m k + 1) * MultiIndex.factorial α := by
      simp only [MultiIndex.factorial_def, β, α]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ (m i).factorial) (Finset.mem_univ k)]
      simp only [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]
      have hrest : (∏ i ∈ Finset.univ.erase k,
          (m i + (Pi.single k 1 : Fin n → ℕ) i).factorial) =
          ∏ i ∈ Finset.univ.erase k, (m i).factorial :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest, mul_assoc]
    exact_mod_cast hnat
  have hfac_ne : (MultiIndex.factorial α : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (MultiIndex.factorial_ne_zero α)
  rw [hfac_b, mul_comm ((m k + 1 : ℕ) : ℂ), mul_assoc] at h1
  exact mul_left_cancel₀ hfac_ne h1.symm

/-- Weight comparison for the single-coordinate partial derivative shift. -/
private lemma polydiscDirichletWeight_shift_bounds {n : ℕ} (k : Fin n) (α : Fin n → ℝ) :
    (∀ m : Fin n → ℕ,
      (1 / 2 : ℝ) ^ (max (α k) 0) * polydiscDirichletWeight α (m + Pi.single k 1) ≤
        polydiscDirichletWeight (Function.update α k (α k - 2)) m * ((m k : ℝ) + 1) ^ 2) ∧
    (∀ m : Fin n → ℕ,
      polydiscDirichletWeight (Function.update α k (α k - 2)) m * ((m k : ℝ) + 1) ^ 2 ≤
        (2 : ℝ) ^ (max (-α k) 0) * polydiscDirichletWeight α (m + Pi.single k 1)) := by
  have hratio (m : Fin n → ℕ) :
      polydiscDirichletWeight (Function.update α k (α k - 2)) m * ((m k : ℝ) + 1) ^ 2 =
        ((((m k : ℝ) + 1) / ((m k : ℝ) + 2)) ^ (α k)) *
          polydiscDirichletWeight α (m + Pi.single k 1) := by
    simp only [polydiscDirichletWeight_def]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : (∏ i ∈ Finset.univ.erase k,
        ((m i : ℝ) + 1) ^ Function.update α k (α k - 2) i) =
        ∏ i ∈ Finset.univ.erase k,
          (((m + Pi.single k 1 : Fin n → ℕ) i : ℝ) + 1) ^ α i :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hne := Finset.ne_of_mem_erase hi
        simp [Function.update_of_ne hne, Pi.single_eq_of_ne hne]
    rw [hrest, Function.update_self]
    simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
    have hm1 : (0 : ℝ) < (m k : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m k : ℝ) + 2 := by positivity
    rw [Real.rpow_sub hm1, Real.rpow_two, show (m k : ℝ) + 1 + 1 = (m k : ℝ) + 2 by ring,
      Real.div_rpow hm1.le hm2.le]
    field_simp [hm1.ne', (Real.rpow_pos_of_pos hm2 _).ne']
  have hbounds (m : Fin n → ℕ) :
      (1 / 2 : ℝ) ^ (max (α k) 0) ≤ (((m k : ℝ) + 1) / ((m k : ℝ) + 2)) ^ (α k) ∧
      (((m k : ℝ) + 1) / ((m k : ℝ) + 2)) ^ (α k) ≤ (2 : ℝ) ^ (max (-α k) 0) := by
    have hm1 : (0 : ℝ) < (m k : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m k : ℝ) + 2 := by positivity
    have hlow : (1 / 2 : ℝ) ≤ ((m k : ℝ) + 1) / ((m k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) hm2]; linarith
    have hhigh : ((m k : ℝ) + 1) / ((m k : ℝ) + 2) ≤ 1 := (div_le_one hm2).mpr (by linarith)
    have hq_pos : 0 < ((m k : ℝ) + 1) / ((m k : ℝ) + 2) := div_pos hm1 hm2
    constructor
    · by_cases hα : 0 ≤ α k
      · rw [max_eq_left hα]
        exact Real.rpow_le_rpow (by norm_num) hlow hα
      · have hα_le : α k ≤ 0 := le_of_not_ge hα
        rw [max_eq_right hα_le, Real.rpow_zero]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq_pos hhigh hα_le
    · by_cases hα : 0 ≤ α k
      · have hneg : -α k ≤ 0 := neg_nonpos.mpr hα
        rw [max_eq_right hneg, Real.rpow_zero]
        exact Real.rpow_le_one hq_pos.le hhigh hα
      · have hα_le : α k ≤ 0 := le_of_not_ge hα
        have hneg : 0 ≤ -α k := neg_nonneg.mpr hα_le
        rw [max_eq_left hneg]
        have hinv : (((m k : ℝ) + 1) / ((m k : ℝ) + 2)) ^ (α k) =
            ((((m k : ℝ) + 2) / ((m k : ℝ) + 1)) ^ (-α k)) := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        rw [hinv]
        exact Real.rpow_le_rpow (by positivity) (by
          rw [div_le_iff₀ hm1]; linarith) hneg
  constructor
  · intro m
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (hbounds m).1 (polydiscDirichletWeight_nonneg _ _)
  · intro m
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (hbounds m).2 (polydiscDirichletWeight_nonneg _ _)

/-- The `k`-th partial derivative continuous linear map
`PolydiscDirichletSpace α →L[ℂ] PolydiscDirichletSpace (Function.update α k (α k - 2))`. -/
def partialDeriv {n : ℕ} (α : Fin n → ℝ) (k : Fin n) :
    PolydiscDirichletSpace α →L[ℂ]
      PolydiscDirichletSpace (Function.update α k (α k - 2)) := by
  let shift (f : PolydiscDirichletSpace α) :
      Summable fun m : Fin n → ℕ ↦
        polydiscDirichletWeight (Function.update α k (α k - 2)) m *
          ‖holomorphicTaylorCoeff (TauCeti.partialDeriv k f) 0 m‖ ^ 2 := by
    have hbd := (polydiscDirichletWeight_shift_bounds k α).2
    have hsum_f : Summable fun m : Fin n → ℕ ↦
        polydiscDirichletWeight α (m + Pi.single k 1) *
          ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 :=
      f.summable_weight_mul_sq.comp_injective fun _ _ h ↦ by
        ext i; have := congrFun h i
        by_cases hi : i = k
        · subst hi; simpa using this
        · simpa [Pi.single_eq_of_ne hi] using this
    refine (hsum_f.mul_left ((2 : ℝ) ^ (max (-α k) 0))).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (polydiscDirichletWeight_nonneg _ _) (sq_nonneg _)) fun m ↦ ?_
    rw [holomorphicTaylorCoeff_partialDeriv k f.differentiableOn m, norm_mul, mul_pow,
      Complex.norm_natCast, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    calc polydiscDirichletWeight (Function.update α k (α k - 2)) m * ((m k : ℝ) + 1) ^ 2 *
          ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2
        ≤ ((2 : ℝ) ^ (max (-α k) 0) * polydiscDirichletWeight α (m + Pi.single k 1)) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hbd m) (sq_nonneg _)
      _ = (2 : ℝ) ^ (max (-α k) 0) * (polydiscDirichletWeight α (m + Pi.single k 1) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2) := by ring
  let T : PolydiscDirichletSpace α →ₗ[ℂ]
      PolydiscDirichletSpace (Function.update α k (α k - 2)) :=
    { toFun := fun f ↦ mkOfDifferentiableOn (Function.update α k (α k - 2))
        (TauCeti.partialDeriv k f)
        (differentiableOn_partialDeriv_unitPolydisc k f.differentiableOn) (shift f)
      map_add' := fun f g ↦ by
        ext z hz
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, add_apply]
        have hev : ((f + g : PolydiscDirichletSpace α) : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 z]
            fun w ↦ f w + g w :=
          Filter.eventually_of_mem ((isOpen_unitPolydisc n).mem_nhds hz) fun w _ ↦ rfl
        have hf_at := f.differentiableOn.differentiableAt ((isOpen_unitPolydisc n).mem_nhds hz)
        have hg_at := g.differentiableOn.differentiableAt ((isOpen_unitPolydisc n).mem_nhds hz)
        rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply,
          hev.fderiv_eq, fderiv_fun_add hf_at hg_at, _root_.add_apply]
      map_smul' := fun c f ↦ by
        ext z hz
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, smul_apply, RingHom.id_apply]
        have hev : ((c • f : PolydiscDirichletSpace α) : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 z]
            fun w ↦ c * f w :=
          Filter.eventually_of_mem ((isOpen_unitPolydisc n).mem_nhds hz) fun w _ ↦ rfl
        have hf_at := f.differentiableOn.differentiableAt ((isOpen_unitPolydisc n).mem_nhds hz)
        rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply, hev.fderiv_eq,
          fderiv_const_mul hf_at, _root_.smul_apply, smul_eq_mul] }
  refine LinearMap.mkContinuous T (Real.sqrt ((2 : ℝ) ^ (max (-α k) 0))) fun f ↦ ?_
  have hnn : 0 ≤ Real.sqrt ((2 : ℝ) ^ (max (-α k) 0)) * ‖f‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hnn, mul_pow,
    Real.sq_sqrt (by positivity), norm_sq_eq_tsum (T f), norm_sq_eq_tsum f]
  have hterm : ∀ m : Fin n → ℕ,
      polydiscDirichletWeight (Function.update α k (α k - 2)) m * ‖taylorCoeff (T f) m‖ ^ 2 ≤
        (2 : ℝ) ^ (max (-α k) 0) *
          (polydiscDirichletWeight α (m + Pi.single k 1) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2) := fun m ↦ by
    have hcoeff : taylorCoeff (T f) m =
        holomorphicTaylorCoeff (TauCeti.partialDeriv k f) 0 m :=
      taylorCoeff_mkOfDifferentiableOn _ _ _ _ m
    rw [hcoeff, holomorphicTaylorCoeff_partialDeriv k f.differentiableOn m, norm_mul, mul_pow,
      Complex.norm_natCast, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    calc polydiscDirichletWeight (Function.update α k (α k - 2)) m * ((m k : ℝ) + 1) ^ 2 *
          ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2
        ≤ ((2 : ℝ) ^ (max (-α k) 0) * polydiscDirichletWeight α (m + Pi.single k 1)) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ((polydiscDirichletWeight_shift_bounds k α).2 m)
            (sq_nonneg _)
      _ = (2 : ℝ) ^ (max (-α k) 0) * (polydiscDirichletWeight α (m + Pi.single k 1) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2) := by ring
  have hinj : Function.Injective (fun m : Fin n → ℕ ↦ m + Pi.single k 1) := fun _ _ h ↦ by
    ext i; have := congrFun h i
    by_cases hi : i = k
    · subst hi; simpa using this
    · simpa [Pi.single_eq_of_ne hi] using this
  have hsum_shift : Summable fun m : Fin n → ℕ ↦
      polydiscDirichletWeight α (m + Pi.single k 1) *
        ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 :=
    f.summable_weight_mul_sq.comp_injective hinj
  have hle_shift : (∑' m : Fin n → ℕ,
      polydiscDirichletWeight α (m + Pi.single k 1) *
        ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2) ≤
      ∑' m : Fin n → ℕ, polydiscDirichletWeight α m * ‖taylorCoeff f m‖ ^ 2 := by
    have hsub : (∑' m : Fin n → ℕ,
        polydiscDirichletWeight α (m + Pi.single k 1) *
          ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2) ≤
        ∑' m : Fin n → ℕ, polydiscDirichletWeight α m *
          ‖holomorphicTaylorCoeff f 0 m‖ ^ 2 :=
      tsum_comp_le_tsum_of_inj f.summable_weight_mul_sq
        (fun _ ↦ mul_nonneg (polydiscDirichletWeight_nonneg _ _) (sq_nonneg _)) hinj
    simpa [taylorCoeff_def] using hsub
  have hsum_tf : Summable fun m : Fin n → ℕ ↦
      polydiscDirichletWeight (Function.update α k (α k - 2)) m * ‖taylorCoeff (T f) m‖ ^ 2 := by
    simpa [taylorCoeff_def] using (T f).summable_weight_mul_sq
  calc (∑' m : Fin n → ℕ,
        polydiscDirichletWeight (Function.update α k (α k - 2)) m * ‖taylorCoeff (T f) m‖ ^ 2)
      ≤ ∑' m : Fin n → ℕ, (2 : ℝ) ^ (max (-α k) 0) *
          (polydiscDirichletWeight α (m + Pi.single k 1) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2) :=
        hsum_tf.tsum_le_tsum hterm (hsum_shift.mul_left _)
    _ = (2 : ℝ) ^ (max (-α k) 0) * ∑' m : Fin n → ℕ,
          polydiscDirichletWeight α (m + Pi.single k 1) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 := tsum_mul_left
    _ ≤ (2 : ℝ) ^ (max (-α k) 0) *
          ∑' m : Fin n → ℕ, polydiscDirichletWeight α m * ‖taylorCoeff f m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle_shift (by positivity)

@[simp, grind =]
theorem partialDeriv_apply_of_mem {n : ℕ} (α : Fin n → ℝ) (k : Fin n)
    (f : PolydiscDirichletSpace α) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    partialDeriv α k f z = TauCeti.partialDeriv k f z := by
  dsimp [partialDeriv]; simp [hz]

/-- Partial-derivative shift characterization: for any holomorphic function `f` on
`unitPolydisc n`, `f` satisfies the Dirichlet bound for `α` iff `TauCeti.partialDeriv k f`
satisfies the Dirichlet bound for `Function.update α k (α k - 2)` for every coordinate `k`. -/
theorem mem_dirichlet_iff_forall_partialDeriv {n : ℕ} (α : Fin n → ℝ)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n)) :
    SatisfiesPolydiscDirichletBound α f ↔
      ∀ k : Fin n,
        SatisfiesPolydiscDirichletBound (Function.update α k (α k - 2))
          (TauCeti.partialDeriv k f) := by
  constructor
  · intro hs k
    exact (partialDeriv α k (mkOfDifferentiableOn α f hf hs)).summable_weight_mul_sq.congr
      fun m ↦ by
        have heq : ((partialDeriv α k (mkOfDifferentiableOn α f hf hs) :
            PolydiscDirichletSpace (Function.update α k (α k - 2))) :
            (Fin n → ℂ) → ℂ) =ᶠ[𝓝 (0 : Fin n → ℂ)] TauCeti.partialDeriv k f := by
          filter_upwards [(isOpen_unitPolydisc n).mem_nhds (zero_mem_unitPolydisc n)] with z hz
          rw [partialDeriv_apply_of_mem α k _ hz]
          have hfeq : ((mkOfDifferentiableOn α f hf hs :
              PolydiscDirichletSpace α) : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 z] f := by
            filter_upwards [(isOpen_unitPolydisc n).mem_nhds hz] with w hw
            simp [hw]
          rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply, hfeq.fderiv_eq]
        have htc : holomorphicTaylorCoeff ((partialDeriv α k (mkOfDifferentiableOn α f hf hs) :
            PolydiscDirichletSpace (Function.update α k (α k - 2))) : (Fin n → ℂ) → ℂ) 0 m =
            holomorphicTaylorCoeff (TauCeti.partialDeriv k f) 0 m := by
          simp only [holomorphicTaylorCoeff_def]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [(heq.iteratedFDeriv ℂ (∑ j, m j)).eq_of_nhds]
        rw [htc]
  · intro hk
    have hshift : ∀ k : Fin n, Summable fun m : Fin n → ℕ ↦
        polydiscDirichletWeight α (m + Pi.single k 1) *
          ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 := fun k ↦ by
      have hbd := (polydiscDirichletWeight_shift_bounds k α).1
      have hc : 0 < (1 / 2 : ℝ) ^ (max (α k) 0) := by positivity
      refine (((hk k).mul_left ((1 / 2 : ℝ) ^ (max (α k) 0))⁻¹).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (polydiscDirichletWeight_nonneg _ _) (sq_nonneg _)) fun m ↦ ?_)
      have hle := hbd m
      rw [← mul_le_mul_iff_right₀ hc]
      calc (1 / 2 : ℝ) ^ (max (α k) 0) * (polydiscDirichletWeight α (m + Pi.single k 1) *
            ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2)
          = ((1 / 2 : ℝ) ^ (max (α k) 0) * polydiscDirichletWeight α (m + Pi.single k 1)) *
              ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 := by ring
        _ ≤ (polydiscDirichletWeight (Function.update α k (α k - 2)) m * ((m k : ℝ) + 1) ^ 2) *
              ‖holomorphicTaylorCoeff f 0 (m + Pi.single k 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = polydiscDirichletWeight (Function.update α k (α k - 2)) m *
              ‖holomorphicTaylorCoeff (TauCeti.partialDeriv k f) 0 m‖ ^ 2 := by
            rw [holomorphicTaylorCoeff_partialDeriv k hf m, norm_mul, mul_pow, Complex.norm_natCast,
              Nat.cast_add, Nat.cast_one]; ring
        _ = (1 / 2 : ℝ) ^ (max (α k) 0) * (((1 / 2 : ℝ) ^ (max (α k) 0))⁻¹ *
              (polydiscDirichletWeight (Function.update α k (α k - 2)) m *
                ‖holomorphicTaylorCoeff (TauCeti.partialDeriv k f) 0 m‖ ^ 2)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    let g (k : Fin n) (p : Fin n → ℕ) : ℝ :=
      if 1 ≤ p k then polydiscDirichletWeight α p * ‖holomorphicTaylorCoeff f 0 p‖ ^ 2 else 0
    have hg_summ : ∀ k : Fin n, Summable (g k) := fun k ↦ by
      let f_emb : (Fin n → ℕ) → (Fin n → ℕ) := fun m ↦ m + Pi.single k 1
      have hf_inj : Function.Injective f_emb := fun _ _ h ↦ by
        ext i; have := congrFun h i
        simp only [f_emb] at this
        by_cases hi : i = k
        · subst hi; simpa using this
        · rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, add_zero] at this
          exact this
      have hsub : ∀ p : Fin n → ℕ, p ∉ Set.range f_emb → g k p = 0 := fun p hp ↦ by
        have hp0 : p k = 0 := by
          by_contra hk0
          refine hp ⟨fun i ↦ if i = k then p k - 1 else p i, ?_⟩
          ext i; by_cases hi : i = k
          · subst hi; simp [f_emb]; omega
          · simp [f_emb, hi]
        simp [g, hp0]
      rw [← hf_inj.summable_iff hsub]
      refine (hshift k).congr fun m ↦ ?_
      simp [g, f_emb]
    have h0_summ : Summable fun p : Fin n → ℕ ↦
        if p = 0 then ‖holomorphicTaylorCoeff f 0 0‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun p hp ↦ by simp at hp; simp [hp]
    have htot := h0_summ.add (summable_sum (s := (Finset.univ : Finset (Fin n))) fun k _ ↦
      hg_summ k)
    refine htot.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (polydiscDirichletWeight_nonneg _ _) (sq_nonneg _)) fun p ↦ ?_
    by_cases hp0 : p = 0
    · subst hp0; simp [polydiscDirichletWeight_zero_mode, g]
    · obtain ⟨k, hk0⟩ : ∃ k : Fin n, 1 ≤ p k := by
        by_contra hnone; push Not at hnone
        exact hp0 (funext fun k ↦ Nat.lt_one_iff.mp (hnone k))
      have hle_sum : polydiscDirichletWeight α p * ‖holomorphicTaylorCoeff f 0 p‖ ^ 2 ≤
          ∑ j : Fin n, g j p := by
        calc polydiscDirichletWeight α p * ‖holomorphicTaylorCoeff f 0 p‖ ^ 2
            = g k p := by simp [g, hk0]
          _ ≤ ∑ j : Fin n, g j p :=
              Finset.single_le_sum (f := fun j ↦ g j p)
                (fun j _ ↦ by
                  by_cases hj : 1 ≤ p j
                  · simp only [g, hj, ↓reduceIte]
                    exact mul_nonneg (polydiscDirichletWeight_nonneg _ _) (sq_nonneg _)
                  · simp only [g, hj, ↓reduceIte, le_refl])
                (Finset.mem_univ k)
      linarith [show (if p = 0 then ‖holomorphicTaylorCoeff f 0 0‖ ^ 2 else 0) = 0 from
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hp0]

end Complex.PolydiscDirichletSpace
