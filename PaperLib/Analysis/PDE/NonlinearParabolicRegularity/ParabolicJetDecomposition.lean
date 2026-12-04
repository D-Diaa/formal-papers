/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SpaceTimeHierarchy

/-!
# Spatial Translation Pullback and Coordinate 2-Jet Decomposition in Parabolic Hölder Spaces

Establishes three textbook-general structural identities (under standard Lean axioms) for
parabolic Hölder spaces `HolderSpace α (slab (E := E) a b) F` and
`ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ` for arbitrary Hölder exponent
`α : ℝ≥0`:

1. Non-expansiveness of spatial translation pullback on `HolderSpace α (slab (E := E) a b) F`
   for any normed additive commutative group `E` and real normed space `F`.
2. Coordinate-basis expansion of `(0, jet4Of u y t)` in `BootJetSpace n` along the canonical
   value, gradient, and matrix-unit basis elements.
3. Commutation of spatial difference quotients `diffQuotSpatial s h` with the `jet4Of` 2-jet map.

## Main declarations

* `PaperLib.Analysis.PDE.Parabolic.norm_compLipschitz_shift`:
  non-expansive spatial translation pullback in `HolderSpace α (slab (E := E) a b) F`.
* `PaperLib.Analysis.PDE.Parabolic.interior_decomp_jet4`:
  coordinate-basis expansion of `(0, jet4Of u y t)` in `BootJetSpace n`.
* `PaperLib.Analysis.PDE.Parabolic.interior_diffQuot_hdiff_jet`:
  commutation of spatial difference quotients with `jet4Of`.

## References

* H. Amann, *Quasilinear parabolic problems via maximal regularity*, Adv. Differential Equations 10
  (2005), 1081–1110, DOI: 10.57262/ade/1355867805.
* M. G. Crandall, M. Kocan, and A. Święch, *$L^p$-Theory for fully nonlinear uniformly parabolic
  equations*, Comm. Partial Differential Equations 25 (2000), 1997–2053,
  DOI: 10.1080/03605300008821576.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser /
  Springer, 1995, DOI: 10.1007/978-3-0348-0557-5.
* J. W. Prüss and G. Simonett, *Moving Interfaces and Quasilinear Parabolic Evolution Equations*,
  Birkhäuser, 2016, DOI: 10.1007/978-3-319-27698-4.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. 45 (1992), 27–76, DOI: 10.1002/cpa.3160450103.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.Parabolic

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal

/-- Spatial translation pullback in `HolderSpace α (slab (E := E) a b) F` with non-expansive
norm bound `‖f_sh‖ ≤ ‖f‖`, for an arbitrary real normed space `E`, codomain `F`, time interval
`[a, b]`, and Hölder exponent `α : ℝ≥0`. -/
lemma norm_compLipschitz_shift {α : ℝ≥0} {a b : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (f : HolderSpace α (slab (E := E) a b) F) :
    ∃ f_sh : HolderSpace α (slab (E := E) a b) F,
      (∀ p, f_sh p = f (slabMk (p.1.space + v) (slabTime p))) ∧ ‖f_sh‖ ≤ ‖f‖ := by
  let g : slab (E := E) a b → slab (E := E) a b :=
    fun p ↦ slabMk (p.1.space + v) (slabTime p)
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq,
      ParabolicSpaceTime.dist_eq, ParabolicSpaceTime.dist_eq]
    simp only [g, space_slabMk, time_slabMk, coe_slabTime, dist_add_right]
    exact le_rfl
  refine ⟨HolderSpace.compLipschitzL g hg_lip f,
    fun p ↦ HolderSpace.compLipschitzL_apply hg_lip f p, ?_⟩
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (HolderSpace.norm_compLipschitzL_le_one hg_lip))

section JetDecomposition

variable {n : ℕ}

/-- Coordinate-basis expansion of `(0, jet4Of u y t)` in `BootJetSpace n` for any Hölder exponent
`α : ℝ≥0`. -/
lemma interior_decomp_jet4 {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    ((0 : EuclideanSpace ℝ (Fin n)), jet4Of u y t) =
      u (slabMk y t) • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin n)), (0 : Matrix (Fin n) (Fin n) ℝ)) +
      ∑ i : Fin n, spatialFDerivL u (slabMk y t) (EuclideanSpace.single i 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), EuclideanSpace.single i 1,
          (0 : Matrix (Fin n) (Fin n) ℝ)) +
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL u (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)),
          Matrix.single i j (1 : ℝ)) := by
  have hgrad : gradient (fun z ↦ u (slabMk z t)) y =
      ∑ i : Fin n, spatialFDerivL u (slabMk y t) (EuclideanSpace.single i 1) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext k'
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single k']
    · simp only [↓reduceIte, mul_one]
      rw [← gradOfCLM_fderiv, (u.hasSpatialFDerivAt t y).fderiv, gradOfCLM_apply]
    · intro i _ hik
      rw [ite_eq_right_iff.mpr fun h ↦ (hik h.symm).elim, mul_zero]
    · intro hk'
      exact (hk' (Finset.mem_univ k')).elim
  have hhess : hessianMatrix (fun z ↦ u (slabMk z t)) y =
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL u (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • Matrix.single i j (1 : ℝ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [hessianMatrix_apply, and_self, ↓reduceIte, mul_one]
        have hfd_eq :
            fderiv ℝ (fun z ↦ u (slabMk z t)) = fun z ↦ spatialFDerivL u (slabMk z t) :=
          funext fun z ↦ (u.hasSpatialFDerivAt t z).fderiv
        rw [hfd_eq, (u.hasSpatialSecondFDerivAt t y).fderiv]
      · intro j' _ hj'
        simp [hj']
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hi'
      simp [hi']
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hsum2 : ∀ (f : Fin n → EuclideanSpace ℝ (Fin n)),
      (∑ i : Fin n, ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), f i,
        (0 : Matrix (Fin n) (Fin n) ℝ))) = (0, 0, ∑ i : Fin n, f i, 0) := fun f ↦ by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext ?_ (by simp [Prod.snd_sum])))
    simp [Prod.fst_sum, Prod.snd_sum]
  have hsum3 : ∀ (f : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ),
      (∑ i : Fin n, ∑ j : Fin n, ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
        (0 : EuclideanSpace ℝ (Fin n)), f i j)) = (0, 0, 0, ∑ i : Fin n, ∑ j : Fin n, f i j) :=
    fun f ↦ by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_))
    simp [Prod.snd_sum]
  have hs1 : u (slabMk y t) • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin n)), (0 : Matrix (Fin n) (Fin n) ℝ)) =
      (0, u (slabMk y t), 0, 0) := by
    simp
  have hs2 : (∑ i : Fin n, spatialFDerivL u (slabMk y t) (EuclideanSpace.single i 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), EuclideanSpace.single i 1,
          (0 : Matrix (Fin n) (Fin n) ℝ))) =
      (0, 0, gradient (fun z ↦ u (slabMk z t)) y, 0) := by
    rw [hgrad]
    simp only [Prod.smul_mk, smul_zero]
    exact hsum2 _
  have hs3 : (∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL u (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)),
          Matrix.single i j (1 : ℝ))) =
      (0, 0, 0, hessianMatrix (fun z ↦ u (slabMk z t)) y) := by
    rw [hhess]
    simp only [Prod.smul_mk, smul_zero]
    exact hsum3 _
  rw [hs1, hs2, hs3]
  simp [jet4Of_apply]

/-- Spatial difference quotient commutes with the `jet4Of` 2-jet map for any Hölder exponent
`α : ℝ≥0`. -/
lemma interior_diffQuot_hdiff_jet {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (s : Fin n) {h : ℝ} (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    h⁻¹ • (((0 : EuclideanSpace ℝ (Fin n)), jet4Of w (x + h • EuclideanSpace.single s 1) t) -
      (0, jet4Of w x t)) = (0, jet4Of (diffQuotSpatial s h w) x t) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  let dw := diffQuotSpatial s h w
  let B₁_v : BootJetSpace n := (0, 1, 0, 0)
  let B₂_v : Fin n → BootJetSpace n := fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let v_R : Fin n → Fin n → BootJetSpace n := fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hsub1 (c₁ c₂ : ℝ) (v : BootJetSpace n) :
      h⁻¹ • (c₁ • v - c₂ • v) = (h⁻¹ * (c₁ - c₂)) • v := by
    rw [← sub_smul, smul_smul]
  have hdw_v : h⁻¹ * (w (slabMk (x + h • e_s) t) - w (slabMk x t)) = dw (slabMk x t) := by
    dsimp only [dw]
    rw [diffQuotSpatial_apply, space_slabMk, slabTime_slabMk]
  have hdw_p : ∀ i,
      h⁻¹ * (spatialFDerivL w (slabMk (x + h • e_s) t) (EuclideanSpace.single i 1) -
        spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1)) =
      spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1) := fun i ↦ by
    dsimp only [dw]
    rw [spatialFDerivL_diffQuotSpatial, space_slabMk, slabTime_slabMk]
  have hdw_R : ∀ i j,
      h⁻¹ * (spatialSecondFDerivL w (slabMk (x + h • e_s) t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        spatialSecondFDerivL w (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      spatialSecondFDerivL dw (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j ↦ by
    dsimp only [dw]
    rw [spatialSecondFDerivL_diffQuotSpatial, space_slabMk, slabTime_slabMk]
  rw [interior_decomp_jet4 w (x + h • e_s) t, interior_decomp_jet4 w x t,
    interior_decomp_jet4 dw x t]
  have hdiff1 : h⁻¹ • (w (slabMk (x + h • e_s) t) • B₁_v - w (slabMk x t) • B₁_v) =
      dw (slabMk x t) • B₁_v := by
    rw [hsub1, hdw_v]
  have hdiff2 : h⁻¹ • ((∑ i : Fin n, spatialFDerivL w (slabMk (x + h • e_s) t)
        (EuclideanSpace.single i 1) • B₂_v i) -
      (∑ i : Fin n, spatialFDerivL w (slabMk x t)
        (EuclideanSpace.single i 1) • B₂_v i)) =
      ∑ i : Fin n, spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1) • B₂_v i := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsub1, hdw_p i]
  have hdiff3 : h⁻¹ • ((∑ i : Fin n, ∑ j : Fin n,
        spatialSecondFDerivL w (slabMk (x + h • e_s) t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • v_R i j) -
      (∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL w (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • v_R i j)) =
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL dw (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • v_R i j := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsub1, hdw_R i j]
  change h⁻¹ • ((w (slabMk (x + h • e_s) t) • B₁_v + _ + _) - (w (slabMk x t) • B₁_v + _ + _)) =
    dw (slabMk x t) • B₁_v + _ + _
  rw [add_sub_add_comm, add_sub_add_comm, smul_add, smul_add, hdiff1, hdiff2, hdiff3]

end JetDecomposition

end PaperLib.Analysis.PDE.Parabolic

end
