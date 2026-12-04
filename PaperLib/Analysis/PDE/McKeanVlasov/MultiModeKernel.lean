module

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import PaperLib.Analysis.PDE.McKeanVlasov.Basic
public import PaperLib.Analysis.PDE.McKeanVlasov.Bifurcation
public import PaperLib.Analysis.PDE.McKeanVlasov.EvenSubspace
public import PaperLib.Analysis.PDE.McKeanVlasov.Frechet
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Two-Dimensional Kernel Obstruction for Degenerate Multi-Mode Kernels

This module establishes the kernel-dimension obstruction for degenerate negative Fourier modes of
the periodic McKean–Vlasov linearized operator: whenever two distinct wavenumbers `1 ≤ k₁ ≠ k₂`
share the same negative cosine Fourier coefficient `W_c(k₁) = W_c(k₂) < 0`, the kernel at
`κ^* = -σ √(2L) / W_c(k₁)` contains `span {w_{k₁}, w_{k₂}}` (`2 ≤ finrank ℝ ker`) and equals
`2` when no third mode shares that Fourier coefficient, with a concrete bimodal witness on
`AddCircle π`.

## Main declarations

* `PaperLib.McKeanVlasov.finrank_ker_fderiv_mvEvenResidual_ge_two`
* `PaperLib.McKeanVlasov.finrank_ker_fderiv_mvEvenResidual_eq_two`
* `PaperLib.McKeanVlasov.finrank_ker_fderiv_mvEvenResidual_pi_bimodal`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.McKeanVlasov

private lemma finrank_span_evenCosBasis_pair {L : ℝ} [Fact (0 < L)] {k₁ k₂ : ℕ}
    (hkne : k₁ ≠ k₂) :
    Module.finrank ℝ
      (Submodule.span ℝ ({evenCosBasis L k₁, evenCosBasis L k₂} : Set (evenL2Submodule L))) =
      2 := by
  let f : Fin 2 → evenL2Submodule L := ![evenCosBasis L k₁, evenCosBasis L k₂]
  have hortho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : f i = evenCosBasis L (![k₁, k₂] i) := by fin_cases i <;> rfl
    have hj : f j = evenCosBasis L (![k₁, k₂] j) := by fin_cases j <;> rfl
    rw [hi, hj, orthonormal_iff_ite.mp (evenCosBasis L).orthonormal]
    fin_cases i <;> fin_cases j <;> simp [hkne, hkne.symm]
  have hspan_eq : Submodule.span ℝ ({evenCosBasis L k₁, evenCosBasis L k₂} :
      Set (evenL2Submodule L)) = Submodule.span ℝ (Set.range f) := by
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      f, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hspan_eq, finrank_span_eq_card hortho.linearIndependent, Fintype.card_fin]

/-- **Two-dimensional kernel obstruction for degenerate negative modes**: if two distinct
positive wavenumbers `k₁ ≠ k₂` (`1 ≤ k₁, k₂`) share the same negative cosine Fourier coefficient
`cosFourierCoeff L W.1 k₁ = cosFourierCoeff L W.1 k₂ < 0`, then at the common critical parameter
`κ^* = -σ √(2L) / cosFourierCoeff L W.1 k₁`, both `w_{k₁}` and `w_{k₂}` lie in the kernel of
`spatialFDeriv (mvEvenResidual L σ W) 0 κ^*` and `2 ≤ Module.finrank ℝ (ker ...)`. -/
theorem finrank_ker_fderiv_mvEvenResidual_ge_two (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hkne : k₁ ≠ k₂)
    (heq : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ =
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₂)
    (hneg : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ < 0) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁
    let K := (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).ker
    (⟨torusCosModeL2 L k₁, torusCosModeL2_mem_evenL2Submodule L k₁⟩ : evenL2Submodule L) ∈ K ∧
      (⟨torusCosModeL2 L k₂, torusCosModeL2_mem_evenL2Submodule L k₂⟩ : evenL2Submodule L) ∈ K ∧
      2 ≤ Module.finrank ℝ K := by
  intro κ₀ K
  have hL : 0 < L := Fact.out
  have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hWk1_ne : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ ≠ 0 := hneg.ne
  let w₁ : evenL2Submodule L := ⟨torusCosModeL2 L k₁, torusCosModeL2_mem_evenL2Submodule L k₁⟩
  let w₂ : evenL2Submodule L := ⟨torusCosModeL2 L k₂, torusCosModeL2_mem_evenL2Submodule L k₂⟩
  have hw₁_eq : w₁ = evenCosBasis L k₁ := Subtype.ext (evenCosBasis_apply L k₁).symm
  have hw₂_eq : w₂ = evenCosBasis L k₂ := Subtype.ext (evenCosBasis_apply L k₂).symm
  have hmem1 : w₁ ∈ K := by
    obtain ⟨m1, hm1⟩ := Nat.exists_eq_add_one.mpr hk₁
    rw [LinearMap.mem_ker]
    change spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ w₁ = 0
    rw [hw₁_eq, hm1, spatialFDeriv_mvEvenResidual_basis, mvLinEig_succ]
    have hfac : -κ₀ * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m1 + 1) /
        (σ * Real.sqrt (2 * L)) = 1 := by
      rw [← hm1]; dsimp only [κ₀]; field_simp
    rw [hfac, sub_self, zero_smul]
  have hmem2 : w₂ ∈ K := by
    obtain ⟨m2, hm2⟩ := Nat.exists_eq_add_one.mpr hk₂
    rw [LinearMap.mem_ker]
    change spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ w₂ = 0
    rw [hw₂_eq, hm2, spatialFDeriv_mvEvenResidual_basis, mvLinEig_succ]
    have hfac : -κ₀ * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m2 + 1) /
        (σ * Real.sqrt (2 * L)) = 1 := by
      rw [← hm2, ← heq]; dsimp only [κ₀]; field_simp
    rw [hfac, sub_self, zero_smul]
  refine ⟨hmem1, hmem2, ?_⟩
  let c : ℝ := -cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_cosFourierCoeff_zero W)
    (c / 2) (half_pos (neg_pos.mpr hneg))
  have hK_le : K ≤ Submodule.span ℝ (Set.range fun j : Fin N ↦ evenCosBasis L j) := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    change spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ = 0 at hφ
    have hcoeff_zero : ∀ j : ℕ, j ∉ Finset.range N → (evenCosBasis L).repr φ j = 0 := by
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      have h0 : ⟪spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ, evenCosBasis L j⟫_ℝ = 0 := by
        rw [hφ, inner_zero_left]
      rw [inner_spatialFDeriv_mvEvenResidual_basis] at h0
      have hμ_ne : mvLinEig L σ κ₀ W j ≠ 0 := by
        cases j with
        | zero => simp
        | succ m =>
          rw [mvLinEig_succ]
          have hdist : |cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) - 0| < c / 2 := by
            simpa [Real.dist_eq] using hN (m + 1) hj
          rw [sub_zero] at hdist
          have hne_Wk1 : cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) ≠
              cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ := fun h_eq ↦ by
            rw [h_eq, abs_of_neg hneg] at hdist
            linarith
          have hmul : -κ₀ * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) /
              (σ * Real.sqrt (2 * L)) =
              cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) /
                cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ := by
            dsimp only [κ₀]; field_simp
          rw [hmul, sub_ne_zero]
          exact (div_eq_one_iff_eq hWk1_ne).not.mpr hne_Wk1
      rw [HilbertBasis.repr_apply_apply, real_inner_comm]
      exact (mul_eq_zero.mp h0).resolve_left hμ_ne
    have hsum := ((evenCosBasis L).hasSum_repr φ).tsum_eq
    have hfin : (∑' j : ℕ, (evenCosBasis L).repr φ j • evenCosBasis L j) =
        ∑ j : Fin N, (evenCosBasis L).repr φ j • evenCosBasis L j := by
      rw [tsum_eq_sum (s := Finset.range N) (fun j hj ↦ by rw [hcoeff_zero j hj, zero_smul]),
        ← Fin.sum_univ_eq_sum_range]
    rw [← hsum, hfin]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfd_span : FiniteDimensional ℝ
      (Submodule.span ℝ (Set.range fun j : Fin N ↦ evenCosBasis L j)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hfd_K : FiniteDimensional ℝ K := Submodule.finiteDimensional_of_le hK_le
  have hspan_le : Submodule.span ℝ ({w₁, w₂} : Set (evenL2Submodule L)) ≤ K := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hmem1
    · exact hmem2
  have hfr : Module.finrank ℝ (Submodule.span ℝ ({w₁, w₂} : Set (evenL2Submodule L))) = 2 := by
    rw [hw₁_eq, hw₂_eq]
    exact finrank_span_evenCosBasis_pair hkne
  exact hfr ▸ Submodule.finrank_mono hspan_le

/-- Exact two-dimensional kernel equality when no other positive mode shares the degenerate
negative cosine Fourier coefficient `cosFourierCoeff L W.1 k₁ = cosFourierCoeff L W.1 k₂ < 0`. -/
theorem finrank_ker_fderiv_mvEvenResidual_eq_two (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hkne : k₁ ≠ k₂)
    (heq : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ =
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₂)
    (hneg : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k₁ → j ≠ k₂ →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠
        cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁
    Module.finrank ℝ
      ((spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).ker) = 2 := by
  intro κ₀
  have hL : 0 < L := Fact.out
  have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hWk1_ne : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ ≠ 0 := hneg.ne
  obtain ⟨hmem1, hmem2, _⟩ :=
    finrank_ker_fderiv_mvEvenResidual_ge_two L σ hσ W hk₁ hk₂ hkne heq hneg
  let w₁ : evenL2Submodule L := ⟨torusCosModeL2 L k₁, torusCosModeL2_mem_evenL2Submodule L k₁⟩
  let w₂ : evenL2Submodule L := ⟨torusCosModeL2 L k₂, torusCosModeL2_mem_evenL2Submodule L k₂⟩
  have hw₁_eq : w₁ = evenCosBasis L k₁ := Subtype.ext (evenCosBasis_apply L k₁).symm
  have hw₂_eq : w₂ = evenCosBasis L k₂ := Subtype.ext (evenCosBasis_apply L k₂).symm
  let K := (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).ker
  have hK_le : K ≤ Submodule.span ℝ ({w₁, w₂} : Set (evenL2Submodule L)) := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    change spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ = 0 at hφ
    have hcoeff_zero : ∀ j : ℕ, j ∉ ({k₁, k₂} : Finset ℕ) → (evenCosBasis L).repr φ j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : ⟪spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ, evenCosBasis L j⟫_ℝ = 0 := by
        rw [hφ, inner_zero_left]
      rw [inner_spatialFDeriv_mvEvenResidual_basis] at h0
      have hμ_ne : mvLinEig L σ κ₀ W j ≠ 0 := by
        cases j with
        | zero => simp
        | succ m =>
          rw [mvLinEig_succ]
          have hne := hsimple (m + 1) (Nat.succ_pos m) hj.1 hj.2
          have hmul : -κ₀ * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) /
              (σ * Real.sqrt (2 * L)) =
              cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) /
                cosFourierCoeff L (W.1 : AddCircle L → ℝ) k₁ := by
            dsimp only [κ₀]; field_simp
          rw [hmul, sub_ne_zero]
          exact (div_eq_one_iff_eq hWk1_ne).not.mpr hne
      rw [HilbertBasis.repr_apply_apply, real_inner_comm]
      exact (mul_eq_zero.mp h0).resolve_left hμ_ne
    have hsum := ((evenCosBasis L).hasSum_repr φ).tsum_eq
    rw [tsum_eq_sum (s := ({k₁, k₂} : Finset ℕ))
      (fun j hj ↦ by rw [hcoeff_zero j hj, zero_smul])] at hsum
    rw [← hsum]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [← hw₁_eq]; exact Submodule.subset_span (by simp)
    · rw [← hw₂_eq]; exact Submodule.subset_span (by simp)
  have hspan_le : Submodule.span ℝ ({w₁, w₂} : Set (evenL2Submodule L)) ≤ K := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hmem1
    · exact hmem2
  change Module.finrank ℝ K = 2
  rw [le_antisymm hK_le hspan_le, hw₁_eq, hw₂_eq]
  exact finrank_span_evenCosBasis_pair hkne

/-- Concrete bimodal non-vacuity witness on `AddCircle π`: for
`W = -torusCosModeL2 π 1 - torusCosModeL2 π 2` and `σ = 1`, the linearized operator at
`κ^* = √(2π)` has exact two-dimensional kernel. -/
theorem finrank_ker_fderiv_mvEvenResidual_pi_bimodal :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    let W : evenL2Submodule Real.pi :=
      ⟨-torusCosModeL2 Real.pi 1 - torusCosModeL2 Real.pi 2,
        (evenL2Submodule Real.pi).sub_mem
          ((evenL2Submodule Real.pi).neg_mem (torusCosModeL2_mem_evenL2Submodule Real.pi 1))
          (torusCosModeL2_mem_evenL2Submodule Real.pi 2)⟩
    Module.finrank ℝ
      ((spatialFDeriv (𝕜 := ℝ)
        (mvEvenResidual Real.pi 1 W) 0 (Real.sqrt (2 * Real.pi))).ker) = 2 := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let W : evenL2Submodule Real.pi :=
    ⟨-torusCosModeL2 Real.pi 1 - torusCosModeL2 Real.pi 2,
      (evenL2Submodule Real.pi).sub_mem
        ((evenL2Submodule Real.pi).neg_mem (torusCosModeL2_mem_evenL2Submodule Real.pi 1))
        (torusCosModeL2_mem_evenL2Submodule Real.pi 2)⟩
  have hW_eq : W = -evenCosBasis Real.pi 1 - evenCosBasis Real.pi 2 := by
    refine Subtype.ext ?_
    simp [W]
  have hcoeff : ∀ j : ℕ, cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) j =
      -(if j = 1 then (1 : ℝ) else 0) - (if j = 2 then (1 : ℝ) else 0) := by
    intro j
    rw [← repr_evenCosBasis_apply, hW_eq, inner_sub_left, inner_neg_left]
    have h1 := orthonormal_iff_ite.mp (evenCosBasis Real.pi).orthonormal 1 j
    have h2 := orthonormal_iff_ite.mp (evenCosBasis Real.pi).orthonormal 2 j
    have h1' : ⟪evenCosBasis Real.pi 1, evenCosBasis Real.pi j⟫_ℝ = if j = 1 then 1 else 0 := by
      rw [h1]; by_cases hj1 : j = 1 <;> simp [hj1, eq_comm]
    have h2' : ⟪evenCosBasis Real.pi 2, evenCosBasis Real.pi j⟫_ℝ = if j = 2 then 1 else 0 := by
      rw [h2]; by_cases hj2 : j = 2 <;> simp [hj2, eq_comm]
    rw [h1', h2']
  have h1 : cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 1 = -1 := by
    rw [hcoeff 1]; norm_num
  have h2 : cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 2 = -1 := by
    rw [hcoeff 2]; norm_num
  have heq : cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 1 =
      cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 2 := h1.trans h2.symm
  have hneg : cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 1 < 0 := by
    rw [h1]; norm_num
  have hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ 1 → j ≠ 2 →
      cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) j ≠
        cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 1 := fun j _ hj1 hj2 ↦ by
    rw [hcoeff j, h1]
    simp [hj1, hj2]
  have hκ : (-1 : ℝ) * Real.sqrt (2 * Real.pi) /
      cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 1 =
      Real.sqrt (2 * Real.pi) := by
    rw [h1]; ring
  have hres := finrank_ker_fderiv_mvEvenResidual_eq_two Real.pi 1 zero_lt_one W
    le_rfl (by norm_num : 1 ≤ 2) (by norm_num : 1 ≠ 2) heq hneg hsimple
  dsimp only at hres
  rw [show -1 * Real.sqrt (2 * Real.pi) / cosFourierCoeff Real.pi (W.1 : AddCircle Real.pi → ℝ) 1 =
    Real.sqrt (2 * Real.pi) from hκ] at hres
  exact hres

end PaperLib.McKeanVlasov

end
