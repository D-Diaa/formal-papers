/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularMorris
public import PaperLib.Probability.RandomMatrix.CircularUnitary.SubsetConvolution

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Toeplitz Cumulants, Andréief's Identity, and Exact `U(N)` Power-Sum Bounds

This module proves Andréief's determinant identity inside the finite subset convolution algebra
`ProbabilityTheory.SubsetAlgebra`, combines it with Amitsur's determinant-trace identity to
express complex joint cumulants of linear eigenvalue statistics `∑ k : Fin N, F i (θ k)` on `U(N)`
as alternating trace power sums of Toeplitz deviation matrices, establishes the linear-in-`N`
path-counting upper bound for Fourier-mode cumulants, and deduces exact all-frequency pair
cumulants and `L²` orthogonality for `unitaryPowerSum` without the `|k₁| + |k₂| ≤ 2N`
degree cutoff.

## Main declarations

* **Circle measure and Vandermonde factorization**: `ProbabilityTheory.vandermondeExpMatrix`,
  `ProbabilityTheory.vandermondeExpMatrix_def`, `ProbabilityTheory.vandermondeExpMatrix_apply`,
  `ProbabilityTheory.ofReal_unitaryWeylWeight_eq_det_mul_conj` (built over
  `ProbabilityTheory.zeroTwoPiProbMeasure`).
* **Toeplitz subset matrices and Andréief–Amitsur cumulant formula**:
  `ProbabilityTheory.toeplitzSubsetMatrix`, `ProbabilityTheory.toeplitzSubsetMatrix_def`,
  `ProbabilityTheory.toeplitzDeviationMatrix`, `ProbabilityTheory.toeplitzDeviationMatrix_def`,
  `ProbabilityTheory.one_add_toeplitzDeviationMatrix`,
  `ProbabilityTheory.eval_empty_toeplitzDeviationMatrix`,
  `ProbabilityTheory.det_one_add_subsetAlgebra_integral`,
  `ProbabilityTheory.jointCumulantℂ_sum_eq_sum_trace_pow`.
* **Fourier-mode path counting, exact pair cumulants, and witness**:
  `ProbabilityTheory.eval_toeplitzDeviationMatrix_fourier`,
  `ProbabilityTheory.norm_eval_trace_pow_toeplitzDeviationMatrix_le`,
  `ProbabilityTheory.jointCumulantℂ_unitaryPowerSum_norm_le`,
  `ProbabilityTheory.jointCumulantℂ_unitaryPowerSum_pair`,
  `ProbabilityTheory.integral_unitaryWeylMeasure_unitaryPowerSum_mul_conj`,
  `ProbabilityTheory.jointCumulantℂ_unitaryPowerSum_two_three_witness`.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Normalized Circle Measure and Vandermonde Weyl Factorization -/

section CircleAndVandermonde

private theorem integrable_zeroTwoPiProbMeasure_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable f zeroTwoPiProbMeasure := by
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [zeroTwoPiProbMeasure_def]
  exact hint.integrable.smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')

private theorem integrable_unitaryTorusMeasure_of_continuous {N : ℕ} {f : (Fin N → ℝ) → ℂ}
    (hf : Continuous f) : Integrable f (TauCeti.unitaryTorusMeasure N) := by
  have hpi : ∀ᵐ θ ∂(TauCeti.unitaryTorusMeasure N),
      θ ∈ Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1D : ∀ᵐ t ∂zeroTwoPiProbMeasure, t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := by
      rw [ae_iff, zeroTwoPiProbMeasure_def, smul_apply, smul_eq_mul]
      change (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)) (Set.Ioc (0 : ℝ) (2 * Real.pi))ᶜ = 0
      rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
        mul_zero]
    have hae : ∀ j : Fin N, ∀ᵐ θ ∂(TauCeti.unitaryTorusMeasure N),
        θ j ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun j ↦ by
      rw [TauCeti.unitaryTorusMeasure_def, ← zeroTwoPiProbMeasure_def]
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ zeroTwoPiProbMeasure) j).ae h1D
    filter_upwards [ae_all_iff.mpr hae] with θ hθ j _
    exact Set.Ioc_subset_Icc_self (hθ j)
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [hpi] with θ hθ
  exact hM θ hθ

/-- The `N × N` unitary Vandermonde matrix `(exp (i * a * θ j))_{a, j}` for `θ : Fin N → ℝ`. -/
noncomputable def vandermondeExpMatrix (N : ℕ) (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a j : Fin N ↦ Complex.exp (Complex.I * (a : ℂ) * (θ j : ℂ))

/-- Unfolding equation for `ProbabilityTheory.vandermondeExpMatrix`. -/
theorem vandermondeExpMatrix_def (N : ℕ) (θ : Fin N → ℝ) :
    vandermondeExpMatrix N θ =
      Matrix.of fun a j : Fin N ↦ Complex.exp (Complex.I * (a : ℂ) * (θ j : ℂ)) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.vandermondeExpMatrix`. -/
@[simp, grind =]
theorem vandermondeExpMatrix_apply (N : ℕ) (θ : Fin N → ℝ) (a j : Fin N) :
    vandermondeExpMatrix N θ a j = Complex.exp (Complex.I * (a : ℂ) * (θ j : ℂ)) :=
  rfl

private theorem glWeylDenom_eq_sign_revPerm_mul_det (N : ℕ) (θ : Fin N → ℝ) :
    TauCeti.glWeylDenom N (fun j ↦ Circle.toUnits (Circle.exp (θ j))) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℂ) *
        (vandermondeExpMatrix N θ).det := by
  rw [TauCeti.glWeylDenom_def, ← Matrix.det_permute (Fin.revPerm : Equiv.Perm (Fin N))
    (vandermondeExpMatrix N θ)]
  congr 1; ext a j
  rw [TauCeti.glAlternantMatrix_apply, Units.val_zpow_eq_zpow_val, Circle.toUnits_apply,
    Units.val_mk0, Circle.coe_exp, TauCeti.glRho_eq_natCast, zpow_natCast, ← Complex.exp_nat_mul,
    Matrix.submatrix_apply, id_eq, vandermondeExpMatrix_apply]
  congr 1
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have ha : (a : ℕ) < N := a.isLt
  have hnat : N - 1 - (a : ℕ) = N - ((a : ℕ) + 1) := by omega
  rw [hnat]; ring

/-- Complex factorization of the Weyl weight via the unitary Vandermonde matrix determinant:
`(TauCeti.unitaryWeylWeight N θ : ℂ) = det M * conj (det M)`. -/
theorem ofReal_unitaryWeylWeight_eq_det_mul_conj (N : ℕ) (θ : Fin N → ℝ) :
    (TauCeti.unitaryWeylWeight N θ : ℂ) =
      (vandermondeExpMatrix N θ).det * starRingEnd ℂ (vandermondeExpMatrix N θ).det := by
  rw [TauCeti.ofReal_unitaryWeylWeight_eq_mul_conj, glWeylDenom_eq_sign_revPerm_mul_det, map_mul,
    map_intCast]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N))) with hs | hs <;>
    simp [hs]

end CircleAndVandermonde

/-! ### 2. Toeplitz Subset Matrices and Andréief–Amitsur Cumulant Identity -/

section AndreiefAmitsur

/-- The Toeplitz subset-moment matrix `A ∈ M_N(SubsetAlgebra S)` with `(a, b)`-entry
`J ↦ ∫ t, (∏ i ∈ J, F i t) * exp (i (a - b) t) ∂zeroTwoPiProbMeasure`. -/
noncomputable def toeplitzSubsetMatrix {ι : Type*} (N : ℕ) (S : Finset ι) (F : ι → ℝ → ℂ) :
    Matrix (Fin N) (Fin N) (SubsetAlgebra S) :=
  Matrix.of fun a b : Fin N ↦ SubsetAlgebra.ofFun S fun J ↦
    ∫ t : ℝ, (∏ i ∈ J, F i t) * Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (t : ℂ))
      ∂zeroTwoPiProbMeasure

/-- Unfolding equation for `ProbabilityTheory.toeplitzSubsetMatrix`. -/
theorem toeplitzSubsetMatrix_def {ι : Type*} (N : ℕ) (S : Finset ι) (F : ι → ℝ → ℂ) :
    toeplitzSubsetMatrix N S F = Matrix.of fun a b : Fin N ↦ SubsetAlgebra.ofFun S fun J ↦
      ∫ t : ℝ, (∏ i ∈ J, F i t) * Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (t : ℂ))
        ∂zeroTwoPiProbMeasure :=
  rfl

/-- Centered Toeplitz deviation matrix `B := toeplitzSubsetMatrix N S F - 1`. -/
noncomputable def toeplitzDeviationMatrix {ι : Type*} (N : ℕ) (S : Finset ι) (F : ι → ℝ → ℂ) :
    Matrix (Fin N) (Fin N) (SubsetAlgebra S) :=
  toeplitzSubsetMatrix N S F - 1

/-- Unfolding equation for `ProbabilityTheory.toeplitzDeviationMatrix`. -/
theorem toeplitzDeviationMatrix_def {ι : Type*} (N : ℕ) (S : Finset ι) (F : ι → ℝ → ℂ) :
    toeplitzDeviationMatrix N S F = toeplitzSubsetMatrix N S F - 1 :=
  rfl

/-- Decomposition `1 + toeplitzDeviationMatrix N S F = toeplitzSubsetMatrix N S F`. -/
@[simp, grind =]
theorem one_add_toeplitzDeviationMatrix {ι : Type*} (N : ℕ) (S : Finset ι) (F : ι → ℝ → ℂ) :
    1 + toeplitzDeviationMatrix N S F = toeplitzSubsetMatrix N S F := by
  rw [toeplitzDeviationMatrix_def, add_sub_cancel]

/-- At `J = ∅`, `(toeplitzSubsetMatrix N S F a b).eval ∅ = if a = b then 1 else 0`. -/
theorem eval_empty_toeplitzSubsetMatrix {ι : Type*} (N : ℕ) (S : Finset ι) (F : ι → ℝ → ℂ)
    (a b : Fin N) : (toeplitzSubsetMatrix N S F a b).eval ∅ = if a = b then 1 else 0 := by
  rw [toeplitzSubsetMatrix_def, Matrix.of_apply,
    SubsetAlgebra.eval_ofFun _ (Finset.empty_subset S)]
  simp only [Finset.prod_empty, one_mul]
  have hexp : (fun t : ℝ ↦ Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    funext t; push_cast; rfl
  rw [hexp, integral_exp_I_mul_zeroTwoPi]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := fun h ↦ hab (Fin.ext (by omega))
    simp [hab, hne]

/-- Every entry of `toeplitzDeviationMatrix N S F` vanishes at `∅` (maximal-ideal nilpotency). -/
theorem eval_empty_toeplitzDeviationMatrix {ι : Type*} (N : ℕ) (S : Finset ι) (F : ι → ℝ → ℂ)
    (a b : Fin N) : (toeplitzDeviationMatrix N S F a b).eval ∅ = 0 := by
  rw [toeplitzDeviationMatrix_def, Matrix.sub_apply, SubsetAlgebra.eval_sub,
    eval_empty_toeplitzSubsetMatrix]
  by_cases hab : a = b
  · subst hab; simp [SubsetAlgebra.eval_one_empty]
  · simp [hab, SubsetAlgebra.eval_zero]

private def subsetDecompFinset {ι : Type*} [DecidableEq ι] (m : ℕ) (I : Finset ι) :
    Finset (Fin m → Finset ι) :=
  (Fintype.piFinset fun _ : Fin m ↦ I.powerset).filter fun J ↦
    (∀ a b : Fin m, a ≠ b → Disjoint (J a) (J b)) ∧ Finset.univ.biUnion J = I

private theorem eval_prod_fin {ι : Type*} [DecidableEq ι] {S : Finset ι} (m : ℕ)
    (X : Fin m → SubsetAlgebra S) {I : Finset ι} (hI : I ⊆ S) :
    (∏ k : Fin m, X k).eval I = ∑ J ∈ subsetDecompFinset m I, ∏ k : Fin m, (X k).eval (J k) := by
  classical
  induction m generalizing I with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, SubsetAlgebra.eval_one]
    by_cases hIe : I = ∅
    · subst hIe
      have hsub : subsetDecompFinset 0 (∅ : Finset ι) = {fun i ↦ i.elim0} := by
        ext J; simp only [subsetDecompFinset, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_powerset, Finset.mem_singleton]
        refine ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ ⟨fun i ↦ i.elim0,
          fun a ↦ a.elim0, by simp⟩⟩
      rw [hsub, Finset.sum_singleton]; simp
    · have hsub : subsetDecompFinset 0 I = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun J _ ⟨_, hU⟩ ↦ hIe (by simpa using hU.symm)
      rw [hsub, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ False.elim (hIe h)]
  | succ m ih =>
    rw [Fin.prod_univ_succ, SubsetAlgebra.eval_mul_of_mem _ _ hI]
    have hstep : ∀ J₀ ∈ I.powerset,
        (X 0).eval J₀ * (∏ k : Fin m, X k.succ).eval (I \ J₀) =
          ∑ J' ∈ subsetDecompFinset m (I \ J₀),
            (X 0).eval J₀ * ∏ k : Fin m, (X k.succ).eval (J' k) := fun J₀ _ ↦ by
      have ih' := ih (fun k ↦ X k.succ) (I := I \ J₀) (Finset.sdiff_subset.trans hI)
      rw [ih', Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2) (fun J _ ↦ ⟨J 0, J ∘ Fin.succ⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨J₀, J'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset, subsetDecompFinset, Finset.mem_filter,
        Fintype.mem_piFinset] at hp ⊢
      rcases hp with ⟨hJ₀I, ⟨hJ'sub, hJ'disj, hJ'u⟩⟩
      refine ⟨fun k ↦ Fin.cases hJ₀I (fun r ↦ (hJ'sub r).trans Finset.sdiff_subset) k,
        fun a b hab ↦ ?_, ?_⟩
      · cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact False.elim (hab rfl)
          | succ r =>
            exact Finset.disjoint_left.mpr fun x hx0 hxr ↦
              (Finset.mem_sdiff.mp (hJ'sub r hxr)).2 hx0
        | succ r =>
          cases b using Fin.cases with
          | zero =>
            exact (Finset.disjoint_left.mpr fun x hx0 hxr ↦
              (Finset.mem_sdiff.mp (hJ'sub r hxr)).2 hx0).symm
          | succ s =>
            exact hJ'disj r s fun h ↦ hab (congrArg Fin.succ h)
      · rw [← Finset.union_sdiff_of_subset hJ₀I, ← hJ'u]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ, Finset.mem_union]
    · intro J hJ
      simp only [subsetDecompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
        Finset.mem_sigma] at hJ ⊢
      rcases hJ with ⟨hJsub, hJdisj, hJu⟩
      refine ⟨hJsub 0, fun r ↦ Finset.subset_sdiff.mpr ⟨hJsub r.succ, ?_⟩,
        fun a b hab ↦ hJdisj a.succ b.succ
          fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)), ?_⟩
      · exact hJdisj r.succ 0 (Fin.succ_ne_zero r)
      · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply,
          Finset.mem_sdiff]
        refine ⟨fun ⟨r, hxr⟩ ↦ ⟨hJsub r.succ hxr, fun hx0 ↦
          Finset.disjoint_left.mp (hJdisj r.succ 0 (Fin.succ_ne_zero r)) hxr hx0⟩,
          fun ⟨hxI, hx0⟩ ↦ ?_⟩
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp (hJu.symm ▸ hxI)
        cases k using Fin.cases with
        | zero => exact False.elim (hx0 hxk)
        | succ r => exact ⟨r, hxk⟩
    · rintro ⟨J₀, J'⟩ _; ext <;> simp
    · intro J _; ext k; cases k using Fin.cases <;> simp
    · rintro ⟨J₀, J'⟩ _; rw [Fin.prod_univ_succ]; rfl

private theorem prod_univ_one_add_smul_single {ι : Type*} {S : Finset ι} (N : ℕ) (i : ι)
    (c : Fin N → ℂ) :
    ∏ k : Fin N, (1 + c k • SubsetAlgebra.single S i) =
      1 + (∑ k : Fin N, c k) • SubsetAlgebra.single S i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.prod_univ_succ, ih, Fin.sum_univ_succ, add_smul]
    set e := SubsetAlgebra.single S i
    have hmul : (c 0 • e) * ((∑ k : Fin N, c k.succ) • e) = 0 := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, SubsetAlgebra.single_mul_single,
        smul_zero, smul_zero]
    calc (1 + c 0 • e) * (1 + (∑ k : Fin N, c k.succ) • e)
        = 1 + (c 0 • e + (∑ k : Fin N, c k.succ) • e) +
            (c 0 • e) * ((∑ k : Fin N, c k.succ) • e) := by ring
      _ = 1 + (c 0 • e + (∑ k : Fin N, c k.succ) • e) := by rw [hmul, add_zero]

private theorem continuous_finset_prod' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert x s hx ih =>
    have h1 : ∀ a, (∏ i ∈ insert x s, f i a) = f x a * ∏ i ∈ s, f i a := fun a ↦
      Finset.prod_insert hx
    simp_rw [h1]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sum' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert x s hx ih =>
    have h1 : ∀ a, (∑ i ∈ insert x s, f i a) = f x a + ∑ i ∈ s, f i a := fun a ↦
      Finset.sum_insert hx
    simp_rw [h1]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Andréief's identity in `SubsetAlgebra S`**: for any `N : ℕ`, `I ⊆ S`, and continuous maps
`F i : ℝ → ℂ` (`i ∈ S`),
`∫ θ, (∏ i ∈ I, ∑ k : Fin N, F i (θ k)) ∂(TauCeti.unitaryWeylMeasure N) = (1 + B).det.eval I`,
where `B = toeplitzDeviationMatrix N S F`. -/
theorem det_one_add_subsetAlgebra_integral {ι : Type*} (N : ℕ)
    {S I : Finset ι} (hIS : I ⊆ S) {F : ι → ℝ → ℂ} (hF : ∀ i ∈ S, Continuous (F i)) :
    ∫ θ : Fin N → ℝ, (∏ i ∈ I, ∑ k : Fin N, F i (θ k)) ∂(TauCeti.unitaryWeylMeasure N) =
      (1 + toeplitzDeviationMatrix N S F).det.eval I := by
  classical
  let Ψ : ℝ → SubsetAlgebra S := fun t ↦ ∏ i ∈ S, (1 + F i t • SubsetAlgebra.single S i)
  have hΨ_eval : ∀ (t : ℝ) (J : Finset ι), J ⊆ S → (Ψ t).eval J = ∏ i ∈ J, F i t := fun t J hJ ↦
    SubsetAlgebra.eval_prod_one_add_smul_single_of_subset Subset.rfl (fun i ↦ F i t) hJ
  have hprod_eval : ∀ θ : Fin N → ℝ,
      ∏ i ∈ I, (∑ k : Fin N, F i (θ k)) = (∏ k : Fin N, Ψ (θ k)).eval I := fun θ ↦ by
    have hcomm : ∏ k : Fin N, Ψ (θ k) =
        ∏ i ∈ S, (1 + (∑ k : Fin N, F i (θ k)) • SubsetAlgebra.single S i) := by
      dsimp only [Ψ]; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun i _ ↦ prod_univ_one_add_smul_single N i (fun k ↦ F i (θ k))
    rw [hcomm, SubsetAlgebra.eval_prod_one_add_smul_single_of_subset Subset.rfl _ hIS]
  have hcont_int : Continuous fun θ : Fin N → ℝ ↦
      (TauCeti.unitaryWeylWeight N θ : ℂ) * ∏ i ∈ I, (∑ k : Fin N, F i (θ k)) := by
    refine (Complex.continuous_ofReal.comp (TauCeti.continuous_unitaryWeylWeight N)).mul ?_
    exact continuous_finset_prod' I fun i hi ↦ continuous_finset_sum' Finset.univ fun k _ ↦
      (hF i (hIS hi)).comp (continuous_apply k)
  rw [TauCeti.integral_unitaryWeylMeasure_eq_torus]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hpt : ∀ θ : Fin N → ℝ,
      (TauCeti.unitaryWeylWeight N θ : ℂ) * (∏ i ∈ I, ∑ k : Fin N, F i (θ k)) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ∑ J ∈ subsetDecompFinset N I,
            ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
              ∏ k : Fin N, ((∏ i ∈ J k, F i (θ k)) *
                Complex.exp (Complex.I * ((σ k : ℤ) - (τ k : ℤ) : ℂ) * (θ k : ℂ))) := by
    intro θ
    have hdet1 : (vandermondeExpMatrix N θ).det =
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
          ∏ k : Fin N, Complex.exp (Complex.I * ((σ k : ℕ) : ℂ) * (θ k : ℂ)) := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
    rw [ofReal_unitaryWeylWeight_eq_det_mul_conj, hdet1, hprod_eval,
      eval_prod_fin N (fun k ↦ Ψ (θ k)) hIS, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJsub : ∀ k : Fin N, J k ⊆ I := fun k ↦ Finset.mem_powerset.mp
      ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1) k)
    have hprod_conj : (∏ k : Fin N, Complex.exp (starRingEnd ℂ
        (Complex.I * ((τ k : ℕ) : ℂ) * (θ k : ℂ)))) =
        ∏ k : Fin N, Complex.exp (-Complex.I * ((τ k : ℕ) : ℂ) * (θ k : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by
        congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
    rw [map_mul, map_intCast, map_prod]
    simp_rw [← Complex.exp_conj]
    rw [hprod_conj]
    calc ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin N,
              Complex.exp (Complex.I * ((σ k : ℕ) : ℂ) * (θ k : ℂ))) *
            ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin N,
              Complex.exp (-Complex.I * ((τ k : ℕ) : ℂ) * (θ k : ℂ))) *
            ∏ k : Fin N, (Ψ (θ k)).eval (J k)
        = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ k : Fin N, ((Ψ (θ k)).eval (J k) *
              (Complex.exp (Complex.I * ((σ k : ℕ) : ℂ) * (θ k : ℂ)) *
                Complex.exp (-Complex.I * ((τ k : ℕ) : ℂ) * (θ k : ℂ)))) := by
          simp only [Finset.prod_mul_distrib]; ring
      _ = _ := by
          congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [hΨ_eval (θ k) (J k) ((hJsub k).trans hIS), ← Complex.exp_add]
          congr 2; push_cast; ring
  have hint_term (σ τ : Equiv.Perm (Fin N)) (J : Fin N → Finset ι)
      (hJ : J ∈ subsetDecompFinset N I) :
      Integrable (fun θ : Fin N → ℝ ↦
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∏ k : Fin N, ((∏ i ∈ J k, F i (θ k)) *
            Complex.exp (Complex.I * ((σ k : ℤ) - (τ k : ℤ) : ℂ) * (θ k : ℂ))))
        (TauCeti.unitaryTorusMeasure N) := by
    refine (integrable_unitaryTorusMeasure_of_continuous ?_).const_mul _
    have hJsub : ∀ k : Fin N, J k ⊆ S := fun k ↦
      (Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1) k)).trans hIS
    exact continuous_finset_prod' Finset.univ fun k _ ↦
      (continuous_finset_prod' (J k) fun i hi ↦ (hF i (hJsub k hi)).comp
        (continuous_apply k)).mul (by fun_prop)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
    integrable_finsetSum _ fun J hJ ↦ hint_term σ τ J hJ]
  have hinner (σ τ : Equiv.Perm (Fin N)) :
      ∫ θ : Fin N → ℝ, (∑ J ∈ subsetDecompFinset N I,
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∏ k : Fin N, ((∏ i ∈ J k, F i (θ k)) *
            Complex.exp (Complex.I * ((σ k : ℤ) - (τ k : ℤ) : ℂ) * (θ k : ℂ))))
        ∂(TauCeti.unitaryTorusMeasure N) =
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∑ J ∈ subsetDecompFinset N I, ∏ k : Fin N,
            (toeplitzSubsetMatrix N S F (σ k) (τ k)).eval (J k) := by
    rw [integral_finsetSum _ fun J hJ ↦ hint_term σ τ J hJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [integral_const_mul]; congr 1
    rw [TauCeti.unitaryTorusMeasure_def, ← zeroTwoPiProbMeasure_def,
      MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin N ↦ ℝ)
        (fun k t ↦ (∏ i ∈ J k, F i t) *
          Complex.exp (Complex.I * ((σ k : ℤ) - (τ k : ℤ) : ℂ) * (t : ℂ)))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hJkS : J k ⊆ S :=
      (Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1) k)).trans hIS
    rw [toeplitzSubsetMatrix_def, Matrix.of_apply, SubsetAlgebra.eval_ofFun _ hJkS]
  have heval_outer (σ : Equiv.Perm (Fin N)) :
      ∫ θ : Fin N → ℝ, (∑ τ : Equiv.Perm (Fin N), ∑ J ∈ subsetDecompFinset N I,
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∏ k : Fin N, ((∏ i ∈ J k, F i (θ k)) *
            Complex.exp (Complex.I * ((σ k : ℤ) - (τ k : ℤ) : ℂ) * (θ k : ℂ))))
        ∂(TauCeti.unitaryTorusMeasure N) =
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∑ J ∈ subsetDecompFinset N I, ∏ k : Fin N,
            (toeplitzSubsetMatrix N S F (σ k) (τ k)).eval (J k) := by
    rw [integral_finsetSum _ fun τ _ ↦ integrable_finsetSum _ fun J hJ ↦ hint_term σ τ J hJ]
    exact Finset.sum_congr rfl fun τ _ ↦ hinner σ τ
  simp_rw [heval_outer]
  rw [Finset.sum_comm]
  have htau (τ : Equiv.Perm (Fin N)) :
      (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
        ∑ J ∈ subsetDecompFinset N I, ∏ k : Fin N,
          (toeplitzSubsetMatrix N S F (σ k) (τ k)).eval (J k)) =
        (1 + toeplitzDeviationMatrix N S F).det.eval I := by
    rw [one_add_toeplitzDeviationMatrix, Matrix.det_apply', SubsetAlgebra.eval_sum]
    refine Equiv.sum_comp (Equiv.mulRight τ) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hsign : (Equiv.Perm.sign (μ * τ) : ℂ) * (Equiv.Perm.sign τ : ℂ) =
        (Equiv.Perm.sign μ : ℂ) := by
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
    rw [Equiv.coe_mulRight]; dsimp only
    rw [hsign]
    have hrhs : (((Equiv.Perm.sign μ : ℤ) : SubsetAlgebra S) *
        ∏ i : Fin N, toeplitzSubsetMatrix N S F (μ i) i).eval I =
        (Equiv.Perm.sign μ : ℂ) *
          (∏ i : Fin N, toeplitzSubsetMatrix N S F (μ i) i).eval I := by
      rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℂ, SubsetAlgebra.eval_smul]
    rw [hrhs, eval_prod_fin N (fun j ↦ toeplitzSubsetMatrix N S F (μ j) j) hIS]
    congr 1
    refine Finset.sum_bij (fun J _ j ↦ J (τ⁻¹ j)) ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [subsetDecompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
        at hJ ⊢
      refine ⟨fun j ↦ hJ.1 (τ⁻¹ j), fun a b hab ↦ hJ.2.1 _ _ fun h ↦ hab (τ⁻¹.injective h), ?_⟩
      rw [← hJ.2.2]
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨τ⁻¹ j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨τ k, by simpa using hk⟩⟩
    · intro J₁ _ J₂ _ heq; ext1 k; simpa using congrFun heq (τ k)
    · intro K hK
      refine ⟨fun k ↦ K (τ k), ?_, funext fun j ↦ by simp⟩
      simp only [subsetDecompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
        at hK ⊢
      refine ⟨fun k ↦ hK.1 (τ k), fun a b hab ↦ hK.2.1 _ _ fun h ↦ hab (τ.injective h), ?_⟩
      rw [← hK.2.2]
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨τ k, hk⟩, fun ⟨j, hj⟩ ↦ ⟨τ⁻¹ j, by simpa using hj⟩⟩
    · intro J _; refine (Equiv.prod_comp τ⁻¹ fun k ↦
        (toeplitzSubsetMatrix N S F (μ (τ k)) (τ k)).eval (J k)).symm.trans ?_
      exact Finset.prod_congr rfl fun j _ ↦ by simp
  simp_rw [htau, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfact : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [← mul_assoc, inv_mul_cancel₀ hfact, one_mul]

/-- **Amitsur–Toeplitz cumulant trace formula**: for `N : ℕ`, nonempty `S : Finset ι`, and
continuous `F i : ℝ → ℂ` (`i ∈ S`),
`jointCumulantℂ S (fun i θ ↦ ∑ k : Fin N, F i (θ k)) (TauCeti.unitaryWeylMeasure N)` equals
`∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / m) * ((B ^ m).trace).eval S`,
where `B = toeplitzDeviationMatrix N S F`. -/
theorem jointCumulantℂ_sum_eq_sum_trace_pow {ι : Type*} [DecidableEq ι] (N : ℕ)
    {S : Finset ι} (hS : S.Nonempty) {F : ι → ℝ → ℂ} (hF : ∀ i ∈ S, Continuous (F i)) :
    jointCumulantℂ S (fun i θ ↦ ∑ k : Fin N, F i (θ k)) (TauCeti.unitaryWeylMeasure N) =
      ∑ m ∈ Finset.Ico 1 (S.card + 1),
        ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * ((toeplitzDeviationMatrix N S F ^ m).trace).eval S := by
  let B := toeplitzDeviationMatrix N S F
  have hB0 : ∀ a b, (B a b).eval ∅ = 0 := eval_empty_toeplitzDeviationMatrix N S F
  have hψ : (1 + B).det.eval ∅ = 1 := by
    have h1 := det_one_add_subsetAlgebra_integral N (Finset.empty_subset S) hF
    simp only [Finset.prod_empty, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  rw [jointCumulantℂ_def, setCumulantℂ_congr fun I hIS _ ↦
      det_one_add_subsetAlgebra_integral N hIS hF,
    ← SubsetAlgebra.eval_subLogOneAdd_eq_setCumulantℂ hψ Subset.rfl hS,
    subLogOneAdd_det_one_add_eq_sum_trace_pow B hB0, SubsetAlgebra.eval_sum]
  exact Finset.sum_congr rfl fun m _ ↦ SubsetAlgebra.eval_smul _ _ _

end AndreiefAmitsur

/-! ### 3. Fourier-Mode Path Counting, Pair Cumulant, and Exact `L²` Orthogonality -/

section FourierModeCumulants

/-- Evaluation of the Fourier-mode Toeplitz deviation matrix on `J ⊆ S`. -/
theorem eval_toeplitzDeviationMatrix_fourier_of_subset {ι : Type*} [DecidableEq ι] (N : ℕ)
    (S : Finset ι) (k : ι → ℤ) (a b : Fin N) {J : Finset ι} (hJ : J ⊆ S) :
    (toeplitzDeviationMatrix N S (fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ)))
        a b).eval J =
      if J = ∅ then 0 else if (b : ℤ) - (a : ℤ) = ∑ i ∈ J, k i then 1 else 0 := by
  by_cases hJe : J = ∅
  · subst hJe; rw [eval_empty_toeplitzDeviationMatrix]; simp
  · rw [toeplitzDeviationMatrix_def, Matrix.sub_apply, SubsetAlgebra.eval_sub,
      toeplitzSubsetMatrix_def, Matrix.of_apply, SubsetAlgebra.eval_ofFun _ hJ]
    have h1 : ((1 : Matrix (Fin N) (Fin N) (SubsetAlgebra S)) a b).eval J = 0 := by
      by_cases hab : a = b
      · subst hab; simp [SubsetAlgebra.eval_one_of_ne_empty hJe]
      · simp [hab, SubsetAlgebra.eval_zero]
    rw [h1, sub_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hJe h)]
    have hexp : (fun t : ℝ ↦ (∏ i ∈ J, Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (((∑ i ∈ J, k i) + (a : ℤ) - (b : ℤ) : ℤ) : ℂ) *
          (t : ℂ)) := by
      funext t
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1; push_cast; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hexp, integral_exp_I_mul_zeroTwoPi]
    have hiff : (∑ i ∈ J, k i) + (a : ℤ) - (b : ℤ) = 0 ↔ (b : ℤ) - (a : ℤ) = ∑ i ∈ J, k i := by
      omega
    by_cases heq : (b : ℤ) - (a : ℤ) = ∑ i ∈ J, k i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr heq) h,
        ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) heq,
        ite_eq_right_iff.mpr fun h ↦ absurd h heq]

/-- Evaluation of the Fourier-mode Toeplitz deviation matrix on an arbitrary finset `J`. -/
theorem eval_toeplitzDeviationMatrix_fourier {ι : Type*} [DecidableEq ι] (N : ℕ) (S : Finset ι)
    (k : ι → ℤ) (a b : Fin N) (J : Finset ι) :
    (toeplitzDeviationMatrix N S (fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ)))
        a b).eval J =
      if J ⊆ S ∧ J ≠ ∅ ∧ (b : ℤ) - (a : ℤ) = ∑ i ∈ J, k i then 1 else 0 := by
  by_cases hJS : J ⊆ S
  · rw [eval_toeplitzDeviationMatrix_fourier_of_subset N S k a b hJS]
    by_cases hJe : J = ∅ <;> by_cases hsum : (b : ℤ) - (a : ℤ) = ∑ i ∈ J, k i <;>
      simp [hJS, hJe, hsum]
  · rw [SubsetAlgebra.eval_eq_zero_of_not_subset _ hJS]
    simp [hJS]

private theorem sum_powerset_const_pow {ι : Type*} (I : Finset ι) (m : ℝ) :
    ∑ J ∈ I.powerset, m ^ J.card = (m + 1) ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image,
      Finset.card_insert_of_notMem hx, pow_succ]
    · have hmul : ∑ J ∈ I.powerset, m ^ (insert x J).card = m * ∑ J ∈ I.powerset, m ^ J.card := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hxJ : x ∉ J := fun h ↦ hx (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem hxJ, pow_succ']
      rw [hmul, ih]; ring
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have h1 : x ∉ J₁ := fun h ↦ hx (Finset.mem_powerset.mp hJ₁ h)
      have h2 : x ∉ J₂ := fun h ↦ hx (Finset.mem_powerset.mp hJ₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (Finset.erase · x) heq
    · rw [Finset.disjoint_left]; intro K hK1 hK2
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hK2
      exact hx (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self x J))

private theorem sum_norm_eval_toeplitzDeviationMatrix_le {ι : Type*} (N : ℕ)
    (S : Finset ι) (k : ι → ℤ) (a : Fin N) (J : Finset ι) :
    ∑ b : Fin N, ‖(toeplitzDeviationMatrix N S
        (fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ))) a b).eval J‖ ≤ 1 := by
  classical
  by_cases hcond : J ⊆ S ∧ J ≠ ∅
  · let tgt : ℤ := (a : ℤ) + ∑ i ∈ J, k i
    have hsum : ∑ b : Fin N, ‖(toeplitzDeviationMatrix N S
        (fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ))) a b).eval J‖ =
        ∑ b : Fin N, if (b : ℤ) = tgt then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [eval_toeplitzDeviationMatrix_fourier_of_subset N S k a b hcond.1,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hcond.2 h)]
      have heq : ((b : ℤ) - (a : ℤ) = ∑ i ∈ J, k i) ↔ (b : ℤ) = tgt := by dsimp [tgt]; omega
      by_cases hb : (b : ℤ) = tgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (heq.mpr hb) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hb h, norm_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (heq.mp h) hb,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb, norm_zero]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hle1 : (Finset.univ.filter fun b : Fin N ↦ (b : ℤ) = tgt).card ≤ 1 :=
      Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hb₁).2; have h2 := (Finset.mem_filter.mp hb₂).2; omega)
    exact_mod_cast hle1
  · have hzero : ∀ b : Fin N, ‖(toeplitzDeviationMatrix N S
        (fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ))) a b).eval J‖ = 0 := fun b ↦ by
      rw [eval_toeplitzDeviationMatrix_fourier,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hcond ⟨h.1, h.2.1⟩), norm_zero]
    simp [hzero]

/-- **Path-counting upper bound** on the Toeplitz trace power: for every `1 ≤ m` and `I ⊆ S`,
`‖((B ^ m).trace).eval I‖ ≤ m ^ I.card * N`, where `B` is the Fourier-mode Toeplitz deviation
matrix. -/
theorem norm_eval_trace_pow_toeplitzDeviationMatrix_le {ι : Type*} (N : ℕ)
    (S : Finset ι) (k : ι → ℤ) {m : ℕ} (hm : 1 ≤ m) {I : Finset ι} (hIS : I ⊆ S) :
    ‖((toeplitzDeviationMatrix N S
        (fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ))) ^ m).trace).eval I‖ ≤
      (m : ℝ) ^ I.card * (N : ℝ) := by
  classical
  let B := toeplitzDeviationMatrix N S
    (fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ)))
  have hrow : ∀ r : ℕ, 1 ≤ r → ∀ (a : Fin N) (K : Finset ι), K ⊆ S →
      ∑ b : Fin N, ‖((B ^ r) a b).eval K‖ ≤ (r : ℝ) ^ K.card := fun r hr ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
    induction n with
    | zero =>
      intro a K _
      simpa using sum_norm_eval_toeplitzDeviationMatrix_le N S k a K
    | succ n ih =>
      intro a K hKS
      have hsucc : ∑ c : Fin N, ‖((B ^ (n + 1 + 1)) a c).eval K‖ ≤
          ∑ J ∈ K.powerset, ∑ b : Fin N,
            ‖((B ^ (n + 1)) a b).eval J‖ * ∑ c : Fin N, ‖(B b c).eval (K \ J)‖ := by
        calc ∑ c : Fin N, ‖((B ^ (n + 1 + 1)) a c).eval K‖
            = ∑ c : Fin N, ‖∑ b : Fin N, ∑ J ∈ K.powerset,
                ((B ^ (n + 1)) a b).eval J * (B b c).eval (K \ J)‖ := by
              refine Finset.sum_congr rfl fun c _ ↦ congrArg norm ?_
              rw [pow_succ, Matrix.mul_apply, SubsetAlgebra.eval_sum]
              exact Finset.sum_congr rfl fun b _ ↦ SubsetAlgebra.eval_mul_of_mem _ _ hKS
          _ ≤ ∑ c : Fin N, ∑ b : Fin N, ∑ J ∈ K.powerset,
                ‖((B ^ (n + 1)) a b).eval J‖ * ‖(B b c).eval (K \ J)‖ := by
              refine Finset.sum_le_sum fun c _ ↦ (norm_sum_le _ _).trans ?_
              refine Finset.sum_le_sum fun b _ ↦ (norm_sum_le _ _).trans ?_
              exact Finset.sum_le_sum fun J _ ↦ (norm_mul _ _).le
          _ = ∑ J ∈ K.powerset, ∑ b : Fin N,
                ‖((B ^ (n + 1)) a b).eval J‖ * ∑ c : Fin N, ‖(B b c).eval (K \ J)‖ := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
      calc ∑ c : Fin N, ‖((B ^ (n + 1 + 1)) a c).eval K‖
          ≤ ∑ J ∈ K.powerset, ∑ b : Fin N,
              ‖((B ^ (n + 1)) a b).eval J‖ * ∑ c : Fin N, ‖(B b c).eval (K \ J)‖ := hsucc
        _ ≤ ∑ J ∈ K.powerset, ∑ b : Fin N, ‖((B ^ (n + 1)) a b).eval J‖ * 1 := by
            gcongr with J _ b _
            exact sum_norm_eval_toeplitzDeviationMatrix_le N S k b (K \ J)
        _ ≤ ∑ J ∈ K.powerset, ((n + 1 : ℕ) : ℝ) ^ J.card := by
            simp only [mul_one]
            exact Finset.sum_le_sum fun J hJ ↦
              ih (Nat.le_add_left 1 n) a J ((Finset.mem_powerset.mp hJ).trans hKS)
        _ = (((n + 1 + 1 : ℕ) : ℝ)) ^ K.card := by
            rw [sum_powerset_const_pow]; push_cast; ring_nf
  calc ‖(B ^ m).trace.eval I‖
      = ‖∑ a : Fin N, ((B ^ m) a a).eval I‖ := by
        dsimp only [Matrix.trace, Matrix.diag]; rw [SubsetAlgebra.eval_sum]
    _ ≤ ∑ a : Fin N, ‖((B ^ m) a a).eval I‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖((B ^ m) a b).eval I‖ := by
        refine Finset.sum_le_sum fun a _ ↦
          Finset.single_le_sum (f := fun b : Fin N ↦ ‖((B ^ m) a b).eval I‖)
            (fun b _ ↦ norm_nonneg _) (Finset.mem_univ a)
    _ ≤ ∑ _a : Fin N, (m : ℝ) ^ I.card := Finset.sum_le_sum fun a _ ↦ hrow m hm a I hIS
    _ = (m : ℝ) ^ I.card * (N : ℝ) := by simp [mul_comm]

/-- **Soshnikov's `O(N)` cumulant bound for arbitrary frequencies**: for every `1 ≤ ℓ`, there
exists `C > 0` depending only on `ℓ` such that for all `N : ℕ` and all `k : Fin ℓ → ℤ`,
`‖jointCumulantℂ Finset.univ (fun i θ ↦ unitaryPowerSum N (k i) θ) ...‖ ≤ C * N`. -/
theorem jointCumulantℂ_unitaryPowerSum_norm_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (k : Fin ℓ → ℤ),
      ‖jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
        (fun i θ ↦ unitaryPowerSum N (k i) θ) (TauCeti.unitaryWeylMeasure N)‖ ≤ C * (N : ℝ) := by
  refine ⟨∑ m ∈ Finset.Ico 1 (ℓ + 1), (m : ℝ) ^ (ℓ - 1), ?_, fun N k ↦ ?_⟩
  · refine Finset.sum_pos' (fun m _ ↦ by positivity) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
      by simp⟩
  · have hSne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    let F : Fin ℓ → ℝ → ℂ := fun i t ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ))
    have hF : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), Continuous (F i) := fun _ _ ↦ by fun_prop
    have hfun : (fun i θ ↦ unitaryPowerSum N (k i) θ) = fun i θ ↦ ∑ j : Fin N, F i (θ j) := by
      funext i θ; rw [unitaryPowerSum_def]
    rw [hfun, jointCumulantℂ_sum_eq_sum_trace_pow N hSne hF, Finset.card_univ, Fintype.card_fin]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have htr := norm_eval_trace_pow_toeplitzDeviationMatrix_le N (Finset.univ : Finset (Fin ℓ))
      k hm1 Subset.rfl
    rw [Finset.card_univ, Fintype.card_fin] at htr
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    calc (1 / (m : ℝ)) * ‖((toeplitzDeviationMatrix N Finset.univ F ^ m).trace).eval Finset.univ‖
        ≤ (1 / (m : ℝ)) * ((m : ℝ) ^ ℓ * (N : ℝ)) := by gcongr
      _ = (m : ℝ) ^ (ℓ - 1) * (N : ℝ) := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
          obtain ⟨kℓ, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
          have hm0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
          simp only [Nat.add_sub_cancel]
          rw [pow_succ']; field_simp

private theorem card_filter_add_in_range (N : ℕ) (k : ℤ) :
    (Finset.univ.filter fun a : Fin N ↦ 0 ≤ (a : ℤ) + k ∧ (a : ℤ) + k < N).card =
      N - min k.natAbs N := by
  by_cases hkn : 0 ≤ k
  · have hfilt : (Finset.univ.filter fun a : Fin N ↦ 0 ≤ (a : ℤ) + k ∧ (a : ℤ) + k < N) =
        Finset.univ.filter fun a : Fin N ↦ (a : ℕ) < N - k.natAbs := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    have hmap : (Finset.univ.filter fun a : Fin N ↦ (a : ℕ) < N - k.natAbs).card =
        (Finset.range (N - k.natAbs)).card := by
      refine Finset.card_bij (fun a _ ↦ (a : ℕ)) (fun a ha ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp ha).2) (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      have hm1 : m < N - k.natAbs := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
    rw [hmap, Finset.card_range]; omega
  · have hfilt : (Finset.univ.filter fun a : Fin N ↦ 0 ≤ (a : ℤ) + k ∧ (a : ℤ) + k < N) =
        Finset.univ.filter fun a : Fin N ↦ k.natAbs ≤ (a : ℕ) := by
      ext a; have := a.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    have hmap : (Finset.univ.filter fun a : Fin N ↦ k.natAbs ≤ (a : ℕ)).card =
        (Finset.Ico k.natAbs N).card := by
      refine Finset.card_bij (fun a _ ↦ (a : ℕ)) (fun a ha ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_filter.mp ha).2, a.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      have hm1 := Finset.mem_Ico.mp hm
      exact ⟨⟨m, hm1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1.1⟩, rfl⟩
    rw [hmap, Nat.card_Ico]; omega

/-- **Exact all-frequency pair cumulant** on `U(N)`: for every `N : ℕ` and every `k : ℤ`, the
pair cumulant of `(p_k, p_{-k})` equals `min k.natAbs N`. -/
theorem jointCumulantℂ_unitaryPowerSum_pair (N : ℕ) (k : ℤ) :
    jointCumulantℂ (Finset.univ : Finset (Fin 2))
      (fun i θ ↦ unitaryPowerSum N (if i = 0 then k else -k) θ)
      (TauCeti.unitaryWeylMeasure N) = ((min k.natAbs N : ℕ) : ℂ) := by
  let S : Finset (Fin 2) := Finset.univ
  have hSne : S.Nonempty := ⟨0, Finset.mem_univ _⟩
  let kp : Fin 2 → ℤ := fun i ↦ if i = 0 then k else -k
  let F : Fin 2 → ℝ → ℂ := fun i t ↦ Complex.exp (Complex.I * (kp i : ℂ) * (t : ℂ))
  have hF : ∀ i ∈ S, Continuous (F i) := fun _ _ ↦ by fun_prop
  have hfun : (fun i θ ↦ unitaryPowerSum N (kp i) θ) = fun i θ ↦ ∑ j : Fin N, F i (θ j) := by
    funext i θ; rw [unitaryPowerSum_def]
  change jointCumulantℂ S (fun i θ ↦ unitaryPowerSum N (kp i) θ)
    (TauCeti.unitaryWeylMeasure N) = _
  rw [hfun, jointCumulantℂ_sum_eq_sum_trace_pow N hSne hF]
  have hS2 : S.card = 2 := by simp [S]
  rw [hS2, show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
  let B := toeplitzDeviationMatrix N S F
  change ((-1 : ℂ) ^ (1 - 1) / ((1 : ℕ) : ℂ)) * (B ^ 1).trace.eval S +
    ((-1 : ℂ) ^ (2 - 1) / ((2 : ℕ) : ℂ)) * (B ^ 2).trace.eval S = ((min k.natAbs N : ℕ) : ℂ)
  have hm1 : ((-1 : ℂ) ^ (1 - 1) / ((1 : ℕ) : ℂ)) * (B ^ 1).trace.eval S = (N : ℂ) := by
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_mul, pow_one]
    dsimp only [Matrix.trace, Matrix.diag]; rw [SubsetAlgebra.eval_sum]
    have hdiag (a : Fin N) : (B a a).eval S = 1 := by
      rw [eval_toeplitzDeviationMatrix_fourier_of_subset N S kp a a Subset.rfl,
        ite_eq_right_iff.mpr fun h ↦ absurd h hSne.ne_empty]
      have hsum : ∑ i ∈ S, kp i = 0 := by simp [S, Fin.sum_univ_two, kp]
      simp [hsum]
    simp [hdiag]
  have hterm (x y : Fin 2) (hx : x ∈ S) (hy : y ∈ S) :
      (∑ a : Fin N, ∑ b : Fin N, (B a b).eval {x} * (B b a).eval {y}) =
        if kp x + kp y = 0 then ((N - min (kp x).natAbs N : ℕ) : ℂ) else 0 := by
    by_cases hxy : kp x + kp y = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
      have hrow (a : Fin N) :
          (∑ b : Fin N, (B a b).eval {x} * (B b a).eval {y}) =
            if 0 ≤ (a : ℤ) + kp x ∧ (a : ℤ) + kp x < N then (1 : ℂ) else 0 := by
        by_cases hrange : 0 ≤ (a : ℤ) + kp x ∧ (a : ℤ) + kp x < N
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrange h]
          let b₀ : Fin N := ⟨((a : ℤ) + kp x).toNat, by omega⟩
          have hb₀ : (b₀ : ℤ) = (a : ℤ) + kp x := by simp only [b₀]; omega
          rw [Finset.sum_eq_single b₀]
          · rw [eval_toeplitzDeviationMatrix_fourier_of_subset N S kp a b₀
                (Finset.singleton_subset_iff.mpr hx),
              eval_toeplitzDeviationMatrix_fourier_of_subset N S kp b₀ a
                (Finset.singleton_subset_iff.mpr hy)]
            simp [Finset.singleton_ne_empty, hb₀]
            simp only [kp] at hxy ⊢; omega
          · intro b _ hbne
            rw [eval_toeplitzDeviationMatrix_fourier_of_subset N S kp a b
                (Finset.singleton_subset_iff.mpr hx)]
            have hne : (b : ℤ) - (a : ℤ) ≠ kp x := fun h ↦
              hbne (Fin.ext (by omega))
            simp [Finset.singleton_ne_empty, hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrange]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [eval_toeplitzDeviationMatrix_fourier_of_subset N S kp a b
              (Finset.singleton_subset_iff.mpr hx)]
          have hne : (b : ℤ) - (a : ℤ) ≠ kp x := fun h ↦ by have := b.isLt; omega
          simp [Finset.singleton_ne_empty, hne]
      simp_rw [hrow]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, card_filter_add_in_range]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rw [eval_toeplitzDeviationMatrix_fourier_of_subset N S kp a b
          (Finset.singleton_subset_iff.mpr hx),
        eval_toeplitzDeviationMatrix_fourier_of_subset N S kp b a
          (Finset.singleton_subset_iff.mpr hy)]
      simp only [Finset.singleton_ne_empty, ↓reduceIte, Finset.sum_singleton]
      by_cases h1 : (b : ℤ) - (a : ℤ) = kp x <;> by_cases h2 : (a : ℤ) - (b : ℤ) = kp y <;>
        simp [h1, h2]; omega
  have hm2 : ((-1 : ℂ) ^ (2 - 1) / ((2 : ℕ) : ℂ)) * (B ^ 2).trace.eval S =
      -((N - min k.natAbs N : ℕ) : ℂ) := by
    have htr : (B ^ 2).trace.eval S = 2 * ((N - min k.natAbs N : ℕ) : ℂ) := by
      dsimp only [Matrix.trace, Matrix.diag]
      rw [SubsetAlgebra.eval_sum]
      have hexp : ∀ a : Fin N, ((B ^ 2) a a).eval S =
          ∑ b : Fin N, ((B a b).eval {0} * (B b a).eval {1} +
            (B a b).eval {1} * (B b a).eval {0}) := fun a ↦ by
        rw [pow_two, Matrix.mul_apply, SubsetAlgebra.eval_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [SubsetAlgebra.eval_mul_of_mem _ _ Subset.rfl]
        have hpow : S.powerset = {∅, {0}, {1}, {0, 1}} := by decide
        rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have h00 : (B a b).eval ∅ = 0 := eval_empty_toeplitzDeviationMatrix N S F a b
        have h01 : (B b a).eval (S \ {0, 1}) = 0 := by
          rw [show S \ {0, 1} = ∅ by decide]
          exact eval_empty_toeplitzDeviationMatrix N S F b a
        rw [h00, zero_mul, zero_add, h01, mul_zero, add_zero,
          show S \ {0} = {1} by decide, show S \ {1} = {0} by decide]
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [hterm 0 1 (Finset.mem_univ _) (Finset.mem_univ _),
        hterm 1 0 (Finset.mem_univ _) (Finset.mem_univ _)]
      simp [kp]; ring
    rw [htr]; norm_num; ring
  rw [hm1, hm2, Nat.cast_sub (min_le_right k.natAbs N)]; ring

/-- **Exact all-frequency `L²` orthogonality** on `U(N)`: for all `N : ℕ` and all `k₁ k₂ : ℤ`
with `k₁ ≠ 0 ∨ k₂ ≠ 0`, the Weyl integral of `p_{k₁} * conj p_{k₂}` equals `min k₁.natAbs N` if
`k₁ = k₂` and `0` otherwise. -/
theorem integral_unitaryWeylMeasure_unitaryPowerSum_mul_conj (N : ℕ) {k₁ k₂ : ℤ}
    (hk : k₁ ≠ 0 ∨ k₂ ≠ 0) :
    ∫ θ : Fin N → ℝ, unitaryPowerSum N k₁ θ * starRingEnd ℂ (unitaryPowerSum N k₂ θ)
        ∂(TauCeti.unitaryWeylMeasure N) =
      if k₁ = k₂ then ((min k₁.natAbs N : ℕ) : ℂ) else 0 := by
  simp_rw [← unitaryPowerSum_neg]
  by_cases heq : k₁ = k₂
  · subst heq
    have hk0 : k₁ ≠ 0 := hk.elim id id
    have hpair := jointCumulantℂ_unitaryPowerSum_pair N k₁
    rw [jointCumulantℂ_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      setCumulantℂ_pair (by decide : (0 : Fin 2) ≠ 1)] at hpair
    simp only [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), Finset.prod_singleton,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hpair
    have hi1 : ∫ θ : Fin N → ℝ, unitaryPowerSum N k₁ θ ∂(TauCeti.unitaryWeylMeasure N) = 0 := by
      have h := integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero N 1
        (fun _ ↦ k₁) (by simp [hk0])
      simpa using h
    have hi2 :
        ∫ θ : Fin N → ℝ, unitaryPowerSum N (-k₁) θ ∂(TauCeti.unitaryWeylMeasure N) = 0 := by
      have h := integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero N 1
        (fun _ ↦ -k₁) (by simp [hk0])
      simpa using h
    rw [hi1, hi2, zero_mul, sub_zero] at hpair
    simpa using hpair
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have hsum : ∑ i : Fin 2, ![k₁, -k₂] i ≠ 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    have h := integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero N 2
      ![k₁, -k₂] hsum
    simpa [Fin.prod_univ_two] using h

/-- **Concrete beyond-cutoff witness (`N = 2`, `k = 3`)**: the pair cumulant of `(p₃, p₋₃)` under
`TauCeti.unitaryWeylMeasure 2` equals `min 3 2 = 2`. -/
theorem jointCumulantℂ_unitaryPowerSum_two_three_witness :
    jointCumulantℂ (Finset.univ : Finset (Fin 2))
      (fun i θ ↦ unitaryPowerSum 2 (if i = 0 then (3 : ℤ) else -3) θ)
      (TauCeti.unitaryWeylMeasure 2) = 2 := by
  rw [jointCumulantℂ_unitaryPowerSum_pair]; norm_num

end FourierModeCumulants

end ProbabilityTheory
