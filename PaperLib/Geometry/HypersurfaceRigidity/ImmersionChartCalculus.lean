module

public import PaperLib.Geometry.HypersurfaceRigidity.ImmersedCMC
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Local Chart Calculus and Umbilic Deficit on `C^2` Oriented Immersions

Develops local chart differential calculus and shape-operator trace inequalities for coupled `C^2`
oriented hypersurface immersions `(ι, N) : M → ℝ^{n+1}`:
1. Strict positivity of the Gram determinant `(chartGramMatrix f u).det > 0` and area element
   `chartAreaDensity f u > 0`, `C^1` regularity of `(chartGramMatrix f u)⁻¹` and `chartAreaDensity`,
   Jacobi's derivative formula for `Matrix.det` and `chartAreaDensity`, and the dual tangent frame
   `chartDualFrame`.
2. Symmetry of the second fundamental form (`inner_fderiv_normal_comm`) and the trace-square
   umbilic deficit inequality `0 ≤ n * A2 p - H p ^ 2`, characterizing umbilic points
   `S = (H(φ u) / n) • id`.

## Main declarations

* `HypersurfaceRigidity.chartGramMatrix_isSymm`,
  `HypersurfaceRigidity.chartGramMatrix_det_pos`,
  `HypersurfaceRigidity.chartAreaDensity_pos`,
  `HypersurfaceRigidity.hasFDerivAt_matrix_det`:
  Gram symmetry, strict determinant/density positivity, and Jacobi's determinant derivative formula.
* `HypersurfaceRigidity.chartDualFrame`,
  `HypersurfaceRigidity.chartChristoffel`,
  `HypersurfaceRigidity.fderiv_chartAreaDensity_apply`,
  `HypersurfaceRigidity.fderiv_chartDualFrame_apply`:
  dual tangent frame and Christoffel/Gauss–Weingarten derivative formulas.
* `HypersurfaceRigidity.inner_fderiv_normal_comm`,
  `HypersurfaceRigidity.immersion_umbilic_deficit_nonneg`,
  `HypersurfaceRigidity.eq_smul_id_of_umbilic_deficit_eq_zero`:
  Weingarten symmetry and trace-square umbilic characterization.
-/

public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Section 1: Gram Matrix Positivity, Jacobi's Formula, and Dual Tangent Frame -/

private lemma sum_smul_single_apply {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, c i • e[i]) j = c j := by
  simp [Pi.single_apply]

/-- Basis expansion `v = ∑_i (v i) • e_i` on `EuclideanSpace ℝ (Fin n)`. -/
theorem euc_eq_sum_single {n : ℕ} (v : Euc[n]) :
    v = ∑ i : Fin n, (v i) • e[i] := by
  ext j
  exact (sum_smul_single_apply (fun i ↦ v i) j).symm

private lemma matrix_inv_mul_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A.det ≠ 0) : A⁻¹ * A = 1 := by
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
    Ring.inverse_eq_inv', inv_mul_cancel₀ hdet, one_smul]

private lemma clm_finset_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (L : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma hasFDerivAt_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    {g : ι → E → F} {g' : ι → E →L[ℝ] F} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, g i y) (∑ i ∈ s, g' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | insert a s ha ih =>
    have hadd := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ Finset.sum_insert ha)

private lemma hasFDerivAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, g i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) • g' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a s ha ih =>
    have hga : HasFDerivAt (g a) (g' a) x := hg a (Finset.mem_insert_self a s)
    have hgs := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hmul := (hga.fun_mul hgs).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ Finset.prod_insert (f := fun i ↦ g i y) ha)
    refine hmul.congr_fderiv ?_
    ext v
    rw [Finset.sum_insert ha, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      Finset.erase_insert ha, clm_finset_sum_apply, clm_finset_sum_apply]
    simp_rw [smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private lemma contDiffOn_finset_sum_chart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) {k : WithTop ℕ∞}
    {U : Set E} {g : ι → E → F} (hg : ∀ i ∈ s, ContDiffOn ℝ k (g i) U) :
    ContDiffOn ℝ k (fun y ↦ ∑ i ∈ s, g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const (c := (0 : F))
  | insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h.congr fun y _ ↦ Finset.sum_insert ha

private lemma contDiffOn_finset_prod_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {k : WithTop ℕ∞} {U : Set E} {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, ContDiffOn ℝ k (g i) U) :
    ContDiffOn ℝ k (fun y ↦ ∏ i ∈ s, g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const (c := (1 : ℝ))
  | insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h.congr fun y _ ↦ Finset.prod_insert (f := fun i ↦ g i y) ha

/-- The first fundamental form Gram matrix `chartGramMatrix f u` is symmetric. -/
theorem chartGramMatrix_isSymm {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) :
    (chartGramMatrix f u).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, chartGramMatrix_apply, real_inner_comm]

/-- If `fderiv ℝ f u` is injective, the Gram matrix `chartGramMatrix f u` has strictly positive
determinant. -/
theorem chartGramMatrix_det_pos {n : ℕ} {f : Euc[n] → Euc[n + 1]} {u : Euc[n]}
    (hinj : Function.Injective (fderiv ℝ f u)) :
    0 < (chartGramMatrix f u).det := by
  classical
  let L := fderiv ℝ f u
  let K : Submodule ℝ Euc[n + 1] := LinearMap.range L.toLinearMap
  let eK : Euc[n] ≃ₗ[ℝ] K := LinearEquiv.ofInjective L.toLinearMap hinj
  have hfinK : Module.finrank ℝ K = n :=
    eK.finrank_eq.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let bK := stdOrthonormalBasis ℝ K
  let eFin : Fin n ≃ Fin (Module.finrank ℝ K) := finCongr hfinK.symm
  let M : Matrix (Fin n) (Fin n) ℝ := fun k i ↦ inner ℝ (bK (eFin k)) (eK e[i])
  let Nmat : Matrix (Fin n) (Fin n) ℝ := fun i m ↦ (eK.symm (bK (eFin m))) i
  have hgram : chartGramMatrix f u = M.transpose * M := by
    ext i j
    rw [chartGramMatrix_apply, Matrix.mul_apply]
    have hL : ∀ m : Fin n, L e[m] = (eK e[m] : Euc[n + 1]) := fun _ ↦ rfl
    rw [hL i, hL j, ← Submodule.coe_inner]
    have hexp := congrArg (fun z : K ↦ inner ℝ z (eK e[j])) (bK.sum_repr' (eK e[i]))
    rw [sum_inner] at hexp
    simp only [real_inner_smul_left] at hexp
    rw [← hexp, ← eFin.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have hMN : M * Nmat = 1 := by
    ext k m
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin n, ((eK.symm (bK (eFin m))) i) • e[i]) = eK.symm (bK (eFin m)) :=
      (euc_eq_sum_single (eK.symm (bK (eFin m)))).symm
    have hlin : ∑ i : Fin n, inner ℝ (bK (eFin k)) (eK e[i]) * (eK.symm (bK (eFin m))) i =
        inner ℝ (bK (eFin k)) (eK (∑ i : Fin n, ((eK.symm (bK (eFin m))) i) • e[i])) := by
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_right, mul_comm]
    change ∑ i : Fin n, inner ℝ (bK (eFin k)) (eK e[i]) * (eK.symm (bK (eFin m))) i = _
    rw [hlin, hsum, eK.apply_symm_apply, orthonormal_iff_ite.mp bK.orthonormal]
    by_cases hkm : k = m <;> simp [hkm]
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact sq_pos_of_ne_zero hdet_ne

/-- If `fderiv ℝ f u` is injective, the local Riemannian area element `chartAreaDensity f u` is
strictly positive. -/
theorem chartAreaDensity_pos {n : ℕ} {f : Euc[n] → Euc[n + 1]} {u : Euc[n]}
    (hinj : Function.Injective (fderiv ℝ f u)) :
    0 < chartAreaDensity f u :=
  Real.sqrt_pos.mpr (chartGramMatrix_det_pos hinj)

/-- **Jacobi's Determinant Derivative Formula**: for any family of matrices `A : ℝ^n → M_n(ℝ)`
differentiable at `u₀` with `(A u₀).det ≠ 0`,
`d(\det A)(u₀) = (\det A(u₀)) \mathrm{tr}(A(u₀)⁻¹ dA)`. -/
theorem hasFDerivAt_matrix_det {n : ℕ} {A : Euc[n] → Matrix (Fin n) (Fin n) ℝ}
    {A' : Fin n → Fin n → (Euc[n] →L[ℝ] ℝ)} {u₀ : Euc[n]}
    (hA : ∀ i j, HasFDerivAt (fun u ↦ A u i j) (A' i j) u₀) (hdet : (A u₀).det ≠ 0) :
    HasFDerivAt (fun u ↦ (A u).det)
      ((A u₀).det • ∑ i : Fin n, ∑ j : Fin n, (A u₀)⁻¹ i j • A' j i) u₀ := by
  have hfn : (fun u ↦ (A u).det) =
      fun u ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, A u (σ k) k := by
    ext u; exact Matrix.det_apply' (A u)
  rw [hfn]
  have hd : HasFDerivAt
      (fun u ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, A u (σ k) k)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ∑ k : Fin n, (∏ m ∈ Finset.univ.erase k, A u₀ (σ m) m) • A' (σ k) k) u₀ :=
    hasFDerivAt_finset_sum Finset.univ fun σ _ ↦
      (hasFDerivAt_finset_prod Finset.univ fun k _ ↦ hA (σ k) k).const_mul
        ((Equiv.Perm.sign σ : ℤ) : ℝ)
  refine hd.congr_fderiv ?_
  ext v
  simp only [clm_finset_sum_apply, smul_apply, smul_eq_mul]
  have hcol : ∀ (k j : Fin n),
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((if σ k = j then (1 : ℝ) else 0) * ∏ m ∈ Finset.univ.erase k, A u₀ (σ m) m)) =
      (A u₀).adjugate k j := fun k j ↦ by
    let B : Matrix (Fin n) (Fin n) ℝ := (A u₀).updateCol k (Pi.single j 1)
    have hBdet : B.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((if σ k = j then (1 : ℝ) else 0) * ∏ m ∈ Finset.univ.erase k, A u₀ (σ m) m) := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      have hk : B (σ k) k = if σ k = j then 1 else 0 := by simp [B, Pi.single_apply]
      rw [hk]
      congr 1
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      simp [B, hmk]
    have hBT : B.transpose = (A u₀).transpose.updateRow k (Pi.single j 1) := by
      ext r c; by_cases hrk : r = k <;> simp [B, hrk]
    rw [← hBdet, ← Matrix.det_transpose, hBT, ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose,
      Matrix.transpose_apply]
  have hadj : ∀ k j : Fin n, (A u₀).adjugate k j = (A u₀).det * (A u₀)⁻¹ k j := fun k j ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  calc ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k : Fin n, (∏ m ∈ Finset.univ.erase k, A u₀ (σ m) m) * A' (σ k) k v
      = ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∑ j : Fin n, A' j k v *
            ((if σ k = j then (1 : ℝ) else 0) * ∏ m ∈ Finset.univ.erase k, A u₀ (σ m) m)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have hite : ∑ j : Fin n, A' j k v *
            ((if σ k = j then (1 : ℝ) else 0) * ∏ m ∈ Finset.univ.erase k, A u₀ (σ m) m) =
            (∏ m ∈ Finset.univ.erase k, A u₀ (σ m) m) * A' (σ k) k v := by
          simp [mul_comm]
        exact hite.symm
    _ = ∑ k : Fin n, ∑ j : Fin n, A' j k v * (A u₀).adjugate k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hcol k j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ by ring
    _ = (A u₀).det * ∑ i : Fin n, ∑ j : Fin n, (A u₀)⁻¹ i j * A' j i v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hadj i j]; ring

private lemma contDiffOn_matrix_det {n : ℕ} {U : Set Euc[n]}
    {A : Euc[n] → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun u ↦ A u i j) U) :
    ContDiffOn ℝ 1 (fun u ↦ (A u).det) U := by
  have hfn : (fun u ↦ (A u).det) =
      fun u ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, A u (σ k) k := by
    ext u; exact Matrix.det_apply' (A u)
  rw [hfn]
  exact contDiffOn_finset_sum_chart Finset.univ fun σ _ ↦
    contDiffOn_const.mul (contDiffOn_finset_prod_chart Finset.univ fun k _ ↦ hA (σ k) k)

/-- Every entry of `chartGramMatrix f` is `C^1` on any open set where `f` is `C^2`. -/
theorem contDiffOn_chartGramMatrix_entry {n : ℕ} {U : Set Euc[n]}
    {f : Euc[n] → Euc[n + 1]} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun u ↦ chartGramMatrix f u i j) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hdi : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ f u e[i]) U :=
    (ContinuousLinearMap.apply ℝ Euc[n + 1] e[i]).contDiff.comp_contDiffOn hfd
  have hdj : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ f u e[j]) U :=
    (ContinuousLinearMap.apply ℝ Euc[n + 1] e[j]).contDiff.comp_contDiffOn hfd
  exact hdi.inner ℝ hdj

/-- Every entry of `(chartGramMatrix f u)⁻¹` is `C^1` on an open `C^2` immersion domain `U`. -/
theorem contDiffOn_chartGramMatrix_inv_entry {n : ℕ} {U : Set Euc[n]}
    {f : Euc[n] → Euc[n + 1]} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun u ↦ (chartGramMatrix f u)⁻¹ i j) U := by
  have hdet_cd : ContDiffOn ℝ 1 (fun u ↦ (chartGramMatrix f u).det) U :=
    contDiffOn_matrix_det fun r c ↦ contDiffOn_chartGramMatrix_entry hU hf r c
  have hadj_cd : ContDiffOn ℝ 1 (fun u ↦ (chartGramMatrix f u).adjugate i j) U := by
    have hfn : (fun u ↦ (chartGramMatrix f u).adjugate i j) =
        fun u ↦ ((chartGramMatrix f u).updateRow j (Pi.single i 1)).det := by
      ext u; exact Matrix.adjugate_apply _ i j
    rw [hfn]
    refine contDiffOn_matrix_det fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hrj]; exact contDiffOn_chartGramMatrix_entry hU hf r c
  have hinv_eq : (fun u ↦ (chartGramMatrix f u)⁻¹ i j) =
      fun u ↦ (chartGramMatrix f u).adjugate i j / (chartGramMatrix f u).det := by
    ext u
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_mul_inv,
      mul_comm]
  rw [hinv_eq]
  exact hadj_cd.div hdet_cd fun u hu ↦ (chartGramMatrix_det_pos (hinj u hu)).ne'

/-- The Riemannian area density `chartAreaDensity f` is `C^1` on an open `C^2` immersion domain. -/
theorem contDiffOn_chartAreaDensity {n : ℕ} {U : Set Euc[n]}
    {f : Euc[n] → Euc[n + 1]} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)) :
    ContDiffOn ℝ 1 (chartAreaDensity f) U := by
  have hdet_cd : ContDiffOn ℝ 1 (fun u ↦ (chartGramMatrix f u).det) U :=
    contDiffOn_matrix_det fun r c ↦ contDiffOn_chartGramMatrix_entry hU hf r c
  intro u hu
  exact ((Real.contDiffAt_sqrt (chartGramMatrix_det_pos (hinj u hu)).ne').comp u
    (hdet_cd.contDiffAt (hU.mem_nhds hu))).contDiffWithinAt

/-- Dual tangent frame `f^i(u) = ∑_j (G(u)⁻¹)_{ij} ∂_j f(u)` of a chart map `f : ℝ^n → ℝ^{n+1}`. -/
noncomputable def chartDualFrame {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) (i : Fin n) :
    Euc[n + 1] :=
  ∑ j : Fin n, (chartGramMatrix f u)⁻¹ i j • fderiv ℝ f u e[j]

lemma chartDualFrame_def {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) (i : Fin n) :
    chartDualFrame f u i = ∑ j : Fin n, (chartGramMatrix f u)⁻¹ i j • fderiv ℝ f u e[j] := by
  unfold chartDualFrame; rfl

/-- Each dual tangent vector `chartDualFrame f · i` is `C^1` on an open `C^2` immersion domain. -/
theorem contDiffOn_chartDualFrame {n : ℕ} {U : Set Euc[n]}
    {f : Euc[n] → Euc[n + 1]} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)) (i : Fin n) :
    ContDiffOn ℝ 1 (fun u ↦ chartDualFrame f u i) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  exact contDiffOn_finset_sum_chart Finset.univ fun j _ ↦
    (contDiffOn_chartGramMatrix_inv_entry hU hf hinj i j).smul
      ((ContinuousLinearMap.apply ℝ Euc[n + 1] e[j]).contDiff.comp_contDiffOn hfd)

/-- Duality pairing `⟨f^i(u), ∂_m f(u)⟩ = δ_{im}` for an immersion at `u`. -/
theorem inner_chartDualFrame_fderiv {n : ℕ} {f : Euc[n] → Euc[n + 1]} {u : Euc[n]}
    (hinj : Function.Injective (fderiv ℝ f u)) (i m : Fin n) :
    inner ℝ (chartDualFrame f u i) (fderiv ℝ f u e[m]) = if i = m then 1 else 0 := by
  have hdet : (chartGramMatrix f u).det ≠ 0 := (chartGramMatrix_det_pos hinj).ne'
  rw [chartDualFrame_def, sum_inner]
  have hmul : ∑ j : Fin n, (chartGramMatrix f u)⁻¹ i j * chartGramMatrix f u j m =
      ((chartGramMatrix f u)⁻¹ * chartGramMatrix f u) i m := by
    rw [Matrix.mul_apply]
  have hcongr : ∑ j : Fin n, inner ℝ ((chartGramMatrix f u)⁻¹ i j • fderiv ℝ f u e[j])
      (fderiv ℝ f u e[m]) =
      ∑ j : Fin n, (chartGramMatrix f u)⁻¹ i j * chartGramMatrix f u j m :=
    Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, chartGramMatrix_apply]
  rw [hcongr, hmul, matrix_inv_mul_of_det_ne_zero hdet, Matrix.one_apply]

/-- Orthogonality `⟨f^i(u), N(φ u)⟩ = 0` of the dual tangent frame to the unit normal. -/
theorem inner_chartDualFrame_normal {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U) (i : Fin n) :
    inner ℝ (chartDualFrame (ι ∘ φ) u i) (N (φ u)) = 0 := by
  rw [chartDualFrame_def, sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm, hchart.2.2.2.2.2.2.2.2.2.2.2 u hu e[j], mul_zero]

/-- Orthogonal decomposition of any ambient vector `w ∈ ℝ^{n+1}` in `{∂_i f(u), N(φ u)}` and
`{f^i(u), N(φ u)}`. -/
theorem eq_sum_chartDualFrame_and_normal {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (hN_norm : ∀ p, ‖N p‖ = 1)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U) (w : Euc[n + 1]) :
    w = (∑ i : Fin n, inner ℝ w (chartDualFrame (ι ∘ φ) u i) • fderiv ℝ (ι ∘ φ) u e[i]) +
        inner ℝ w (N (φ u)) • N (φ u) ∧
      w = (∑ i : Fin n, inner ℝ w (fderiv ℝ (ι ∘ φ) u e[i]) • chartDualFrame (ι ∘ φ) u i) +
        inner ℝ w (N (φ u)) • N (φ u) := by
  let f := ι ∘ φ
  have hinj : Function.Injective (fderiv ℝ f u) := hchart.2.2.2.2.2.2.2.2.2.2.1 u hu
  have horth_N : ∀ v, inner ℝ (N (φ u)) (fderiv ℝ f u v) = 0 :=
    hchart.2.2.2.2.2.2.2.2.2.2.2 u hu
  have hzero_of_orth : ∀ r : Euc[n + 1],
      (∀ m : Fin n, inner ℝ r (fderiv ℝ f u e[m]) = 0) → inner ℝ r (N (φ u)) = 0 → r = 0 := by
    intro r htan hnorm
    let K : Submodule ℝ Euc[n + 1] := LinearMap.range (fderiv ℝ f u).toLinearMap
    let eK : Euc[n] ≃ₗ[ℝ] K := LinearEquiv.ofInjective (fderiv ℝ f u).toLinearMap hinj
    have hfinK : Module.finrank ℝ K = n :=
      eK.finrank_eq.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    have hfinKorth : Module.finrank ℝ Kᗮ = 1 := by
      have h := K.finrank_add_finrank_orthogonal
      rw [hfinK, finrank_euclideanSpace_fin] at h; omega
    let nK : Kᗮ := ⟨N (φ u), (K.mem_orthogonal' _).mpr fun _ ⟨v, hv⟩ ↦ hv ▸ horth_N v⟩
    have hnK_ne : nK ≠ 0 := fun h0 ↦ by
      have h1 : ‖(nK : Euc[n + 1])‖ = 0 := by rw [h0]; simp
      linarith [hN_norm (φ u)]
    have htop : (ℝ ∙ nK) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hnK_ne).trans hfinKorth.symm)
    have hrK : r ∈ Kᗮ := (K.mem_orthogonal' r).mpr fun y ⟨v, hv⟩ ↦ by
      have hv' : fderiv ℝ f u v = y := hv
      rw [← hv', euc_eq_sum_single v, map_sum, real_inner_comm, sum_inner]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [map_smul, real_inner_smul_left, real_inner_comm, htan m, mul_zero]
    have hrmem : (⟨r, hrK⟩ : Kᗮ) ∈ (ℝ ∙ nK) := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp hrmem with ⟨c₀, hc₀⟩
    have hr_eq : r = c₀ • N (φ u) := (congrArg Subtype.val hc₀).symm
    rw [hr_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hN_norm (φ u), one_pow,
      mul_one] at hnorm
    rw [hr_eq, hnorm, zero_smul]
  have hnorm_N2 : inner ℝ (N (φ u)) (N (φ u)) = 1 := by
    rw [real_inner_self_eq_norm_sq, hN_norm (φ u), one_pow]
  constructor
  · apply sub_eq_zero.mp
    refine hzero_of_orth _ (fun m ↦ ?_) ?_
    · rw [inner_sub_left, inner_add_left, sum_inner]
      have hsum : ∑ i : Fin n,
          inner ℝ (inner ℝ w (chartDualFrame f u i) • fderiv ℝ f u e[i]) (fderiv ℝ f u e[m]) =
          inner ℝ w (fderiv ℝ f u e[m]) := by
        calc ∑ i : Fin n,
              inner ℝ (inner ℝ w (chartDualFrame f u i) • fderiv ℝ f u e[i]) (fderiv ℝ f u e[m])
            = inner ℝ w (∑ i : Fin n,
                chartGramMatrix f u i m • chartDualFrame f u i) := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left, real_inner_smul_right, chartGramMatrix_apply, mul_comm]
          _ = inner ℝ w (fderiv ℝ f u e[m]) := by
              congr 1
              simp_rw [chartDualFrame_def, Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              have hdet : (chartGramMatrix f u).det ≠ 0 := (chartGramMatrix_det_pos hinj).ne'
              have hsymm : (chartGramMatrix f u)⁻¹.IsSymm := (chartGramMatrix_isSymm f u).inv
              have hmul : ∀ j : Fin n,
                  ∑ i : Fin n, chartGramMatrix f u i m * (chartGramMatrix f u)⁻¹ i j =
                  if j = m then 1 else 0 := fun j ↦ by
                calc ∑ i : Fin n, chartGramMatrix f u i m * (chartGramMatrix f u)⁻¹ i j
                    = ∑ i : Fin n, (chartGramMatrix f u)⁻¹ j i * chartGramMatrix f u i m :=
                      Finset.sum_congr rfl fun i _ ↦ by
                        rw [mul_comm, show (chartGramMatrix f u)⁻¹ i j =
                          (chartGramMatrix f u)⁻¹ j i from congrFun (congrFun hsymm j) i]
                  _ = ((chartGramMatrix f u)⁻¹ * chartGramMatrix f u) j m := by
                      rw [Matrix.mul_apply]
                  _ = if j = m then 1 else 0 := by
                      rw [matrix_inv_mul_of_det_ne_zero hdet, Matrix.one_apply]
              simp_rw [← Finset.sum_smul, hmul, ite_smul, one_smul, zero_smul,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, real_inner_smul_left, horth_N e[m], mul_zero, add_zero, sub_self]
    · rw [inner_sub_left, inner_add_left, sum_inner]
      have h0 : ∑ i : Fin n,
          inner ℝ (inner ℝ w (chartDualFrame f u i) • fderiv ℝ f u e[i]) (N (φ u)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_left, real_inner_comm (N (φ u)) (fderiv ℝ f u e[i]),
            horth_N e[i], mul_zero]
      rw [h0, zero_add, real_inner_smul_left, hnorm_N2, mul_one, sub_self]
  · apply sub_eq_zero.mp
    refine hzero_of_orth _ (fun m ↦ ?_) ?_
    · rw [inner_sub_left, inner_add_left, sum_inner]
      have hsum : ∑ i : Fin n,
          inner ℝ (inner ℝ w (fderiv ℝ f u e[i]) • chartDualFrame f u i) (fderiv ℝ f u e[m]) =
          inner ℝ w (fderiv ℝ f u e[m]) := by
        simp_rw [real_inner_smul_left, inner_chartDualFrame_fderiv hinj, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, real_inner_smul_left, horth_N e[m], mul_zero, add_zero, sub_self]
    · rw [inner_sub_left, inner_add_left, sum_inner]
      have h0 : ∑ i : Fin n,
          inner ℝ (inner ℝ w (fderiv ℝ f u e[i]) • chartDualFrame f u i) (N (φ u)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_left, inner_chartDualFrame_normal hchart hu i, mul_zero]
      rw [h0, zero_add, real_inner_smul_left, hnorm_N2, mul_one, sub_self]

/-- Local Christoffel symbols `Γ_{im}^k(u) = ⟨f^k(u), ∂_i ∂_m f(u)⟩` of a chart map `f`. -/
noncomputable def chartChristoffel {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n])
    (i m k : Fin n) : ℝ :=
  inner ℝ (chartDualFrame f u k) (fderiv ℝ (fun z ↦ fderiv ℝ f z e[m]) u e[i])

lemma chartChristoffel_def {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) (i m k : Fin n) :
    chartChristoffel f u i m k =
      inner ℝ (chartDualFrame f u k) (fderiv ℝ (fun z ↦ fderiv ℝ f z e[m]) u e[i]) := by
  unfold chartChristoffel; rfl

private lemma fderiv_apply_const_eq {n : ℕ} {f : Euc[n] → Euc[n + 1]} {u : Euc[n]}
    (hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) u) (a b : Fin n) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z e[a]) u e[b] = fderiv ℝ (fderiv ℝ f) u e[b] e[a] := by
  have hd := ((ContinuousLinearMap.apply ℝ Euc[n + 1] e[a]).hasFDerivAt.comp u
    hfd_diff.hasFDerivAt).fderiv
  exact congrArg (fun L : Euc[n] →L[ℝ] Euc[n + 1] ↦ L e[b]) hd

/-- Torsion-freeness `Γ_{im}^k(u) = Γ_{mi}^k(u)` on any open set where `f` is `C^2`. -/
theorem chartChristoffel_symm {n : ℕ} {U : Set Euc[n]} {f : Euc[n] → Euc[n + 1]}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {u : Euc[n]} (hu : u ∈ U) (i m k : Fin n) :
    chartChristoffel f u i m k = chartChristoffel f u m i k := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) u :=
    ((hf.fderiv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hsym : fderiv ℝ (fderiv ℝ f) u e[i] e[m] = fderiv ℝ (fderiv ℝ f) u e[m] e[i] :=
    ((hf.contDiffAt (hU.mem_nhds hu)).isSymmSndFDerivAt (by norm_num)).eq e[i] e[m]
  rw [chartChristoffel_def, chartChristoffel_def, fderiv_apply_const_eq hfd_diff m i,
    fderiv_apply_const_eq hfd_diff i m, hsym]

/-- Contracted Christoffel formula `∂_i (√(\det G)) = √(\det G) ∑_k Γ_{ik}^k` on a `C^2` chart. -/
theorem fderiv_chartAreaDensity_apply {n : ℕ} {U : Set Euc[n]} {f : Euc[n] → Euc[n + 1]}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)) {u : Euc[n]} (hu : u ∈ U) (i : Fin n) :
    fderiv ℝ (chartAreaDensity f) u e[i] =
      chartAreaDensity f u * ∑ k : Fin n, chartChristoffel f u i k k := by
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hvec_diff : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ fderiv ℝ f z e[j]) u := fun j ↦
    (((ContinuousLinearMap.apply ℝ Euc[n + 1] e[j]).contDiff.comp_contDiffOn hfd_cd).contDiffAt
      (hU.mem_nhds hu)).differentiableAt one_ne_zero
  have hG_fd : ∀ j m : Fin n,
      HasFDerivAt (fun z ↦ chartGramMatrix f z j m)
        (fderiv ℝ (fun z ↦ chartGramMatrix f z j m) u) u := fun j m ↦
    ((hvec_diff j).inner ℝ (hvec_diff m)).hasFDerivAt
  let γ : ℝ → Euc[n] := fun t ↦ u + t • e[i]
  have hγ0 : HasDerivAt γ e[i] 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const e[i]).const_add u).congr_deriv (one_smul _ _)
  have hγ_u : γ 0 = u := by simp [γ]
  have hG_apply : ∀ j m : Fin n,
      fderiv ℝ (fun z ↦ chartGramMatrix f z j m) u e[i] =
        inner ℝ (fderiv ℝ (fun z ↦ fderiv ℝ f z e[j]) u e[i]) (fderiv ℝ f u e[m]) +
          inner ℝ (fderiv ℝ f u e[j]) (fderiv ℝ (fun z ↦ fderiv ℝ f z e[m]) u e[i]) := fun j m ↦ by
    have hcomp : HasDerivAt ((fun z ↦ chartGramMatrix f z j m) ∘ γ)
        (fderiv ℝ (fun z ↦ chartGramMatrix f z j m) u e[i]) 0 :=
      ((hγ_u.symm ▸ hG_fd j m).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hdj : HasDerivAt ((fun z ↦ fderiv ℝ f z e[j]) ∘ γ)
        (fderiv ℝ (fun z ↦ fderiv ℝ f z e[j]) u e[i]) 0 :=
      ((hγ_u.symm ▸ (hvec_diff j).hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hdm : HasDerivAt ((fun z ↦ fderiv ℝ f z e[m]) ∘ γ)
        (fderiv ℝ (fun z ↦ fderiv ℝ f z e[m]) u e[i]) 0 :=
      ((hγ_u.symm ▸ (hvec_diff m).hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hd' := hdj.inner ℝ hdm
    have huniq := hcomp.unique hd'
    dsimp only [Function.comp_apply] at huniq
    rw [hγ_u, add_comm] at huniq
    exact huniq
  have hdet_pos : 0 < (chartGramMatrix f u).det := chartGramMatrix_det_pos (hinj u hu)
  have hdet_fd := hasFDerivAt_matrix_det hG_fd hdet_pos.ne'
  have hsqrt_fd : HasFDerivAt (chartAreaDensity f) _ u :=
    ((Real.hasDerivAt_sqrt hdet_pos.ne').comp_hasFDerivAt u hdet_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ chartAreaDensity_def f _)
  rw [hsqrt_fd.fderiv]
  simp only [smul_apply, clm_finset_sum_apply, smul_eq_mul]
  have hsymm_inv : (chartGramMatrix f u)⁻¹.IsSymm := (chartGramMatrix_isSymm f u).inv
  have htrace : ∑ k : Fin n, ∑ j : Fin n,
      (chartGramMatrix f u)⁻¹ k j * fderiv ℝ (fun z ↦ chartGramMatrix f z j k) u e[i] =
      2 * ∑ k : Fin n, chartChristoffel f u i k k := by
    simp_rw [hG_apply, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n, ∑ j : Fin n,
        (chartGramMatrix f u)⁻¹ k j *
          inner ℝ (fderiv ℝ (fun z ↦ fderiv ℝ f z e[j]) u e[i]) (fderiv ℝ f u e[k]) =
        ∑ j : Fin n, chartChristoffel f u i j j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [chartChristoffel_def, chartDualFrame_def, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm (fderiv ℝ f u e[k]),
        show (chartGramMatrix f u)⁻¹ k j = (chartGramMatrix f u)⁻¹ j k from
          congrFun (congrFun hsymm_inv j) k]
    have h2 : ∑ k : Fin n, ∑ j : Fin n,
        (chartGramMatrix f u)⁻¹ k j *
          inner ℝ (fderiv ℝ f u e[j]) (fderiv ℝ (fun z ↦ fderiv ℝ f z e[k]) u e[i]) =
        ∑ k : Fin n, chartChristoffel f u i k k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [chartChristoffel_def, chartDualFrame_def, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]
    rw [h1, h2, two_mul]
  rw [htrace, chartAreaDensity_def]
  have hsq : Real.sqrt (chartGramMatrix f u).det ^ 2 = (chartGramMatrix f u).det :=
    Real.sq_sqrt hdet_pos.le
  have hsqrt_ne : Real.sqrt (chartGramMatrix f u).det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
  field_simp [hsqrt_ne]
  linear_combination -(∑ k : Fin n, chartChristoffel f u i k k) * hsq

/-- Gauss–Weingarten derivative formula `∂_i f^k = - ∑_m Γ_{im}^k f^m - ⟨f^k, ∂_i(N ∘ φ)⟩ N` for
the dual tangent frame. -/
theorem fderiv_chartDualFrame_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (hN_norm : ∀ p, ‖N p‖ = 1)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U) (i k : Fin n) :
    fderiv ℝ (fun z ↦ chartDualFrame (ι ∘ φ) z k) u e[i] =
      -(∑ m : Fin n, chartChristoffel (ι ∘ φ) u i m k • chartDualFrame (ι ∘ φ) u m) -
        inner ℝ (chartDualFrame (ι ∘ φ) u k) (fderiv ℝ (N ∘ φ) u e[i]) • N (φ u) := by
  let f := ι ∘ φ
  have hU : IsOpen U := hchart.1
  have hf : ContDiffOn ℝ 2 f U := hchart.2.2.2.2.2.2.2.2.1
  have hN : ContDiffOn ℝ 1 (N ∘ φ) U := hchart.2.2.2.2.2.2.2.2.2.1
  have hinj : ∀ z ∈ U, Function.Injective (fderiv ℝ f z) := hchart.2.2.2.2.2.2.2.2.2.2.1
  have hfk_diff : DifferentiableAt ℝ (fun z ↦ chartDualFrame f z k) u :=
    ((contDiffOn_chartDualFrame hU hf hinj k).contDiffAt (hU.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hfm_diff : ∀ m : Fin n, DifferentiableAt ℝ (fun z ↦ fderiv ℝ f z e[m]) u := fun m ↦
    (((ContinuousLinearMap.apply ℝ Euc[n + 1] e[m]).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hU (by norm_num))).contDiffAt (hU.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hN_diff : DifferentiableAt ℝ (N ∘ φ) u :=
    (hN.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero
  let γ : ℝ → Euc[n] := fun t ↦ u + t • e[i]
  have hγ0 : HasDerivAt γ e[i] 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const e[i]).const_add u).congr_deriv (one_smul _ _)
  have hγ_u : γ 0 = u := by simp [γ]
  have htan : ∀ m : Fin n,
      inner ℝ (fderiv ℝ (fun z ↦ chartDualFrame f z k) u e[i]) (fderiv ℝ f u e[m]) =
        -chartChristoffel f u i m k := fun m ↦ by
    have hd1 : HasDerivAt ((fun z ↦ chartDualFrame f z k) ∘ γ)
        (fderiv ℝ (fun z ↦ chartDualFrame f z k) u e[i]) 0 :=
      ((hγ_u.symm ▸ hfk_diff.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hd2 : HasDerivAt ((fun z ↦ fderiv ℝ f z e[m]) ∘ γ)
        (fderiv ℝ (fun z ↦ fderiv ℝ f z e[m]) u e[i]) 0 :=
      ((hγ_u.symm ▸ (hfm_diff m).hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hprod := hd1.inner ℝ hd2
    have hev : (fun t ↦ inner ℝ (((fun z ↦ chartDualFrame f z k) ∘ γ) t)
        (((fun z ↦ fderiv ℝ f z e[m]) ∘ γ) t)) =ᶠ[𝓝 0]
        fun _ ↦ if k = m then (1 : ℝ) else 0 := by
      filter_upwards [hγ0.continuousAt.preimage_mem_nhds (hγ_u.symm ▸ hU.mem_nhds hu)] with t ht
      exact inner_chartDualFrame_fderiv (hinj (γ t) ht) k m
    have h0 := hprod.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev)
    dsimp only [Function.comp_apply] at h0
    rw [hγ_u] at h0
    rw [chartChristoffel_def]
    linarith
  have hnorm_orth : inner ℝ (fderiv ℝ (fun z ↦ chartDualFrame f z k) u e[i]) (N (φ u)) =
      -inner ℝ (chartDualFrame f u k) (fderiv ℝ (N ∘ φ) u e[i]) := by
    have hd1 : HasDerivAt ((fun z ↦ chartDualFrame f z k) ∘ γ)
        (fderiv ℝ (fun z ↦ chartDualFrame f z k) u e[i]) 0 :=
      ((hγ_u.symm ▸ hfk_diff.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hd2 : HasDerivAt ((N ∘ φ) ∘ γ) (fderiv ℝ (N ∘ φ) u e[i]) 0 :=
      ((hγ_u.symm ▸ hN_diff.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hprod := hd1.inner ℝ hd2
    have hev : (fun t ↦ inner ℝ (((fun z ↦ chartDualFrame f z k) ∘ γ) t) (((N ∘ φ) ∘ γ) t)) =ᶠ[𝓝 0]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hγ0.continuousAt.preimage_mem_nhds (hγ_u.symm ▸ hU.mem_nhds hu)] with t ht
      exact inner_chartDualFrame_normal hchart ht k
    have h0 := hprod.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    dsimp only [Function.comp_apply] at h0
    rw [hγ_u] at h0
    linarith
  have hdecomp := (eq_sum_chartDualFrame_and_normal hN_norm hchart hu
    (fderiv ℝ (fun z ↦ chartDualFrame f z k) u e[i])).2
  dsimp only [f] at htan hnorm_orth hdecomp
  rw [hdecomp, hnorm_orth]
  simp_rw [htan, neg_smul, Finset.sum_neg_distrib]
  abel

/-! ### Section 2: Weingarten Symmetry and the Trace-Square Umbilic Deficit -/

/-- Symmetry `⟨∂_j(ι ∘ φ), ∂_k(N ∘ φ)⟩ = ⟨∂_k(ι ∘ φ), ∂_j(N ∘ φ)⟩` of the second fundamental form.
-/
theorem inner_fderiv_normal_comm {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U) (j k : Fin n) :
    inner ℝ (fderiv ℝ (ι ∘ φ) u e[j]) (fderiv ℝ (N ∘ φ) u e[k]) =
      inner ℝ (fderiv ℝ (ι ∘ φ) u e[k]) (fderiv ℝ (N ∘ φ) u e[j]) := by
  let f := ι ∘ φ
  have hU : IsOpen U := hchart.1
  have hf : ContDiffOn ℝ 2 f U := hchart.2.2.2.2.2.2.2.2.1
  have hN : ContDiffOn ℝ 1 (N ∘ φ) U := hchart.2.2.2.2.2.2.2.2.2.1
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) u :=
    ((hf.fderiv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hu)).differentiableAt
      one_ne_zero
  have hN_diff : DifferentiableAt ℝ (N ∘ φ) u :=
    (hN.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero
  have heq : ∀ a b : Fin n,
      inner ℝ (fderiv ℝ f u e[a]) (fderiv ℝ (N ∘ φ) u e[b]) =
        -inner ℝ (fderiv ℝ (fderiv ℝ f) u e[b] e[a]) (N (φ u)) := fun a b ↦ by
    let γ : ℝ → Euc[n] := fun t ↦ u + t • e[b]
    have hγ0 : HasDerivAt γ e[b] 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e[b]).const_add u).congr_deriv (one_smul _ _)
    have hγ_u : γ 0 = u := by simp [γ]
    have hfa_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ f z e[a]) u :=
      hfd_diff.clm_apply (differentiableAt_const _)
    have hclm := fderiv_apply_const_eq hfd_diff a b
    have hd1 : HasDerivAt ((fun z ↦ fderiv ℝ f z e[a]) ∘ γ)
        (fderiv ℝ (fderiv ℝ f) u e[b] e[a]) 0 :=
      ((hγ_u.symm ▸ hfa_diff.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u, hclm])
    have hd2 : HasDerivAt ((N ∘ φ) ∘ γ) (fderiv ℝ (N ∘ φ) u e[b]) 0 :=
      ((hγ_u.symm ▸ hN_diff.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hprod := hd1.inner ℝ hd2
    have hev : (fun t ↦ inner ℝ (((fun z ↦ fderiv ℝ f z e[a]) ∘ γ) t) (((N ∘ φ) ∘ γ) t)) =ᶠ[𝓝 0]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hγ0.continuousAt.preimage_mem_nhds (hγ_u.symm ▸ hU.mem_nhds hu)] with t ht
      dsimp only [Function.comp_apply]
      rw [real_inner_comm]
      exact hchart.2.2.2.2.2.2.2.2.2.2.2 (γ t) ht e[a]
    have h0 := hprod.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    dsimp only [Function.comp_apply] at h0
    rw [hγ_u] at h0
    linarith
  have hsym : fderiv ℝ (fderiv ℝ f) u e[k] e[j] = fderiv ℝ (fderiv ℝ f) u e[j] e[k] :=
    ((hf.contDiffAt (hU.mem_nhds hu)).isSymmSndFDerivAt (by norm_num)).eq e[k] e[j]
  rw [heq j k, heq k j, hsym]

/-- On any `C^2` oriented immersion `(ι, N)` with curvatures `(H, A2)`, the umbilic deficit
`n * A2 p - H p ^ 2` is everywhere nonnegative, and vanishes at a chart point `φ u` (`n ≥ 1`) if
and only if the chart shape operator equals `(H(φ u) / n) • id`. -/
theorem immersion_umbilic_deficit_nonneg_and_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] {ι N : M → Euc[n + 1]} {H A2 : M → ℝ}
    (hcurv : HasImmersionCurvature n ι N H A2) :
    (∀ p : M, 0 ≤ (n : ℝ) * A2 p - H p ^ 2) ∧
      ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ → ∀ u ∈ U,
        ∀ S : Euc[n] →L[ℝ] Euc[n],
        (∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ (ι ∘ φ) u (S v)) →
        (n : ℝ) * A2 (φ u) - H (φ u) ^ 2 = 0 →
        S = (H (φ u) / (n : ℝ)) • ContinuousLinearMap.id ℝ Euc[n] := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hchart_lem : ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ → ∀ u ∈ U,
      ∀ S : Euc[n] →L[ℝ] Euc[n],
      (∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ (ι ∘ φ) u (S v)) →
      H (φ u) = LinearMap.trace ℝ _ S.toLinearMap →
      A2 (φ u) = LinearMap.trace ℝ _ (S.toLinearMap.comp S.toLinearMap) →
      0 ≤ (n : ℝ) * A2 (φ u) - H (φ u) ^ 2 ∧
        ((n : ℝ) * A2 (φ u) - H (φ u) ^ 2 = 0 →
          S = (H (φ u) / (n : ℝ)) • ContinuousLinearMap.id ℝ Euc[n]) := by
    intro U V φ ψ hchart u hu S hS hH hA2
    let L := fderiv ℝ (ι ∘ φ) u
    have hinj : Function.Injective L := hchart.2.2.2.2.2.2.2.2.2.2.1 u hu
    let K : Submodule ℝ Euc[n + 1] := LinearMap.range L.toLinearMap
    let eK : Euc[n] ≃ₗ[ℝ] K := LinearEquiv.ofInjective L.toLinearMap hinj
    have hfinK : Module.finrank ℝ K = n :=
      eK.finrank_eq.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    let bK := stdOrthonormalBasis ℝ K
    let b : Module.Basis (Fin (Module.finrank ℝ K)) ℝ Euc[n] := bK.toBasis.map eK.symm
    have hLb : ∀ i, L (b i) = (bK i : Euc[n + 1]) := fun i ↦ by
      change (eK (bK.toBasis.map eK.symm i) : Euc[n + 1]) = (bK i : Euc[n + 1]); simp
    let M : Matrix (Fin (Module.finrank ℝ K)) (Fin (Module.finrank ℝ K)) ℝ :=
      LinearMap.toMatrix b b S.toLinearMap
    have hM_apply : ∀ i j, M i j = inner ℝ (L (b i)) (L (S (b j))) := fun i j ↦ by
      dsimp [M]
      rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_symm, bK.coe_toBasis_repr_apply, bK.repr_apply_apply,
        Submodule.coe_inner]
      change inner ℝ (bK i : Euc[n + 1]) (L (S (b j))) = _
      rw [hLb]
    have hM_symm : ∀ i j, M i j = M j i := fun i j ↦ by
      rw [hM_apply, hM_apply, ← hS (b j), ← hS (b i)]
      dsimp [L]
      rw [euc_eq_sum_single (b i), euc_eq_sum_single (b j)]
      simp_rw [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_fderiv_normal_comm hchart hu r s]
      ring
    have htr1 : H (φ u) = ∑ i, M i i := by
      rw [hH, LinearMap.trace_eq_matrix_trace ℝ b S.toLinearMap]
      rfl
    have htr2 : A2 (φ u) = ∑ i, ∑ j, (M i j) ^ 2 := by
      rw [hA2, LinearMap.trace_eq_matrix_trace ℝ b (S.toLinearMap.comp S.toLinearMap),
        LinearMap.toMatrix_comp b b b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change M i j * M j i = (M i j) ^ 2
      rw [hM_symm j i, sq]
    let c₀ : ℝ := H (φ u) / (n : ℝ)
    have hident : (n : ℝ) * A2 (φ u) - H (φ u) ^ 2 =
        (n : ℝ) * ∑ i, ∑ j, (M i j - if i = j then c₀ else 0) ^ 2 := by
      have hexp : ∑ i, ∑ j, (M i j - if i = j then c₀ else 0) ^ 2 =
          A2 (φ u) - 2 * c₀ * H (φ u) + (n : ℝ) * c₀ ^ 2 := by
        have hstep : ∀ i j,
            (M i j - if i = j then c₀ else 0) ^ 2 =
              (M i j) ^ 2 - (if i = j then 2 * c₀ * M i j else 0) +
                (if i = j then c₀ ^ 2 else 0) := fun i j ↦ by
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← htr2]
        have hs1 : ∑ i, ∑ j, (if i = j then 2 * c₀ * M i j else 0) =
            2 * c₀ * H (φ u) := by
          simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, ← htr1]
        have hs2 : ∑ _i : Fin (Module.finrank ℝ K), ∑ j, (if _i = j then c₀ ^ 2 else 0) =
            (n : ℝ) * c₀ ^ 2 := by
          simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, hfinK, nsmul_eq_mul]
        rw [hs1, hs2]
      rw [hexp]
      dsimp [c₀]
      field_simp [hn_pos.ne']
      ring
    refine ⟨?_, fun hzero ↦ ?_⟩
    · rw [hident]
      exact mul_nonneg hn_pos.le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · rw [hident, mul_eq_zero] at hzero
      have hsum0 := hzero.resolve_left hn_pos.ne'
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
        at hsum0
      have hM_diag : M = c₀ • 1 := by
        ext i j
        have hij0 := hsum0 i (Finset.mem_univ i)
        rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hij0
        have hsq0 := sq_eq_zero_iff.mp (hij0 j (Finset.mem_univ j))
        rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        linarith
      have hS_lin : S.toLinearMap = c₀ • LinearMap.id := by
        apply (LinearMap.toMatrix b b).injective
        rw [show (LinearMap.toMatrix b b) S.toLinearMap = M from rfl, hM_diag, map_smul,
          LinearMap.toMatrix_id]
      ext v j
      have hv := congrArg (fun T : Euc[n] →ₗ[ℝ] Euc[n] ↦ (T v) j) hS_lin
      simpa [c₀] using hv
  refine ⟨fun p ↦ ?_, fun U V φ ψ hchart u hu S hS h0 ↦ ?_⟩
  · rcases hcurv.1.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
    rcases hcurv.2 U V φ ψ hchart (ψ p) (hchart.2.2.2.1 hpV) with ⟨S, hS, hH, hA2⟩
    rw [← hchart.2.2.2.2.2.1 hpV]
    exact (hchart_lem U V φ ψ hchart (ψ p) (hchart.2.2.2.1 hpV) S hS hH hA2).1
  · rcases hcurv.2 U V φ ψ hchart u hu with ⟨S', hS', hH, hA2⟩
    have hSS' : S = S' := ContinuousLinearMap.ext fun v ↦
      hchart.2.2.2.2.2.2.2.2.2.2.1 u hu ((hS v).symm.trans (hS' v))
    subst hSS'
    exact (hchart_lem U V φ ψ hchart u hu S hS hH hA2).2 h0

/-- Nonnegativity `0 ≤ n * A2 p - H p ^ 2` of the umbilic deficit on any `C^2` oriented immersion.
-/
theorem immersion_umbilic_deficit_nonneg {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] {ι N : M → Euc[n + 1]} {H A2 : M → ℝ}
    (hcurv : HasImmersionCurvature n ι N H A2) (p : M) :
    0 ≤ (n : ℝ) * A2 p - H p ^ 2 :=
  (immersion_umbilic_deficit_nonneg_and_eq_zero_iff hn hcurv).1 p

/-- Vanishing of `n * A2 (φ u) - H (φ u) ^ 2` forces `S = (H (φ u) / n) • id`. -/
theorem eq_smul_id_of_umbilic_deficit_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] {ι N : M → Euc[n + 1]} {H A2 : M → ℝ}
    (hcurv : HasImmersionCurvature n ι N H A2)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U)
    {S : Euc[n] →L[ℝ] Euc[n]}
    (hS : ∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ (ι ∘ φ) u (S v))
    (hzero : (n : ℝ) * A2 (φ u) - H (φ u) ^ 2 = 0) :
    S = (H (φ u) / (n : ℝ)) • ContinuousLinearMap.id ℝ Euc[n] :=
  (immersion_umbilic_deficit_nonneg_and_eq_zero_iff hn hcurv).2 U V φ ψ hchart u hu S hS hzero

end HypersurfaceRigidity
