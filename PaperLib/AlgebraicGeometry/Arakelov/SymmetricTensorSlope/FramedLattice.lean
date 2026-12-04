module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.Basic
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.DualShortVector
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Euclidean Vector Bundles over `Spec ℤ` and Arakelov Slope Stability

This module develops supermodular Arakelov degree functionals, subbundle restrictions, dual slope
identities, Minkowski short dual integral functional bounds against `E.slope` and `E.maxSlope`, and
concrete stability and instability sharpness witnesses for Euclidean vector bundles
`FramedLattice ι` over `Spec ℤ` (re-exporting the metric frame, saturated covolume, and dual
bundle foundations from `DualShortVector`).

Setting `E.degree U = -Real.log (E.subspaceCovolume U)` yields a scoped instance of
`Submodule.IsArakelovDegree`: Grassmannian supermodularity follows from Cauchy–Binet Plücker
expansion, Koteljanskii's overlapping-family Plücker inequality, and finite-index saturation in
`(U ⊔ W).intPoints`, while Northcott upper-finiteness follows from a Loewner singular-value lower
bound against `U.subspaceHeight` combined with `Submodule.finite_subspaceHeight_le`.

## Main declarations

* `FramedLattice.degree`, `FramedLattice.slope`, `FramedLattice.maxSlope`,
  `Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice`,
  `FramedLattice.subspaceCovolume_inf_mul_sup_le`, `FramedLattice.degree_supermodular`,
  `FramedLattice.pow_finrank_mul_subspaceHeight_le_subspaceCovolume`.
* `FramedLattice.basisCoordMap`, `FramedLattice.restrictSubbundle`,
  `FramedLattice.degree_restrictSubbundle`, `FramedLattice.maxSlope_restrictSubbundle_eq`,
  `FramedLattice.maxSlope_restrictSubbundle_le`.
* `FramedLattice.degree_dual_top`, `FramedLattice.slope_dual`,
  `FramedLattice.exists_short_dual_intVector`,
  `FramedLattice.exists_short_dual_intVector_le_maxSlope`,
  `FramedLattice.exists_short_dual_intVector_euclideanNorm`,
  `FramedLattice.exists_short_dual_intVector_card_one`.
* `Arakelov.SymmetricTensorSlope.isSlopeSemistable_trivialFramedLattice`,
  `Arakelov.SymmetricTensorSlope.not_isSlopeStable_trivialFramedLattice_fin_two`,
  `Arakelov.SymmetricTensorSlope.hexagonalLattice`,
  `Arakelov.SymmetricTensorSlope.isSlopeStable_hexagonalLattice`,
  `Arakelov.SymmetricTensorSlope.diagonalUnstableLattice`,
  `Arakelov.SymmetricTensorSlope.not_isSlopeSemistable_diagonalUnstableLattice`,
  `Arakelov.SymmetricTensorSlope.maximalDestabilizing_diagonalUnstableLattice`.

## Source correspondence

* Enrico Bombieri and Walter Gubler (2006), *Heights in Diophantine Geometry*,
  Cambridge University Press, §2.8.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Module Set

namespace Arakelov.SymmetricTensorSlope

namespace FramedLattice

/-! ### Arakelov Degree, Grassmannian Supermodularity, and Northcott Finiteness -/

section ArakelovDegree

private lemma exists_saturated_extension_basis {ι₀ : Type*} [Finite ι₀]
    {N M : Submodule ℤ (ι₀ → ℤ)} (hNM : N ≤ M)
    (hN_sat : ∀ (c : ℤ) (z : ι₀ → ℤ), c ≠ 0 → c • z ∈ N → z ∈ N)
    {p : ℕ} (bN : Module.Basis (Fin p) ℤ N) :
    ∃ (q : ℕ) (y : Fin q → ι₀ → ℤ) (bM : Module.Basis (Fin (p + q)) ℤ M),
      (∀ j, y j ∈ M) ∧
      (fun i ↦ (bM i : ι₀ → ℤ)) = Fin.append (fun i ↦ (bN i : ι₀ → ℤ)) y := by
  let S : Submodule ℤ M := N.comap M.subtype
  have hS_sat : ∀ (c : ℤ) (z : M), c ≠ 0 → c • z ∈ S → z ∈ S := by
    intro c z hc hcz
    exact hN_sat c z.1 hc hcz
  have _ : Module.IsTorsionFree ℤ (M ⧸ S) := S.isTorsionFree_quotient_of_smul_mem hS_sat
  obtain ⟨T, hST⟩ := S.exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  let eNS : N ≃ₗ[ℤ] S :=
    { toFun := fun u ↦ ⟨⟨u.1, hNM u.2⟩, u.2⟩
      invFun := fun v ↦ ⟨v.1.1, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bS : Module.Basis (Fin p) ℤ S := bN.map eNS
  let bT := Module.finBasis ℤ T
  let q := Module.finrank ℤ T
  let bM : Module.Basis (Fin (p + q)) ℤ M :=
    ((bS.prod bT).map (S.prodEquivOfIsCompl T hST)).reindex finSumFinEquiv
  refine ⟨q, fun j ↦ ((bT j : M) : ι₀ → ℤ), bM, fun j ↦ (bT j).1.2, ?_⟩
  ext i k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with a | b
  · have hbm : bM (finSumFinEquiv (Sum.inl a)) = ⟨(bN a : ι₀ → ℤ), hNM (bN a).2⟩ := by
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
      simp [bS, eNS]
    have happ : Fin.append (fun i ↦ (bN i : ι₀ → ℤ)) (fun j ↦ ((bT j : M) : ι₀ → ℤ))
        (finSumFinEquiv (Sum.inl a)) = (bN a : ι₀ → ℤ) := by
      simp [Fin.append_left]
    rw [hbm, happ]
  · have hbm : bM (finSumFinEquiv (Sum.inr b)) = (bT b : M) := by
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply]
      simp
    have happ : Fin.append (fun i ↦ (bN i : ι₀ → ℤ)) (fun j ↦ ((bT j : M) : ι₀ → ℤ))
        (finSumFinEquiv (Sum.inr b)) = ((bT b : M) : ι₀ → ℤ) := by
      simp [Fin.append_right]
    rw [hbm, happ]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *Arakelov degree* `deg_E(U) = -log(covol_E(U))` of a rational subspace `U` in a Euclidean
vector bundle `E`. -/
noncomputable def degree (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) : ℝ :=
  -Real.log (E.subspaceCovolume U)

/-- The *Arakelov slope* `μ(E) = deg_E(⊤) / rank(E)` of a Euclidean vector bundle `E`. -/
noncomputable def slope (E : FramedLattice ι) : ℝ :=
  Submodule.arakelovSlope E.degree ⊤

/-- The *maximal Arakelov slope* `μ_max(E)` of a Euclidean vector bundle `E`, defined as the
supremum of `Submodule.arakelovSlope E.degree U` over all nonzero subspaces `U ≤ ⊤`. -/
noncomputable def maxSlope (E : FramedLattice ι) : ℝ :=
  Submodule.maximalArakelovSlope E.degree ⊤

/-- The Arakelov degree of the zero subspace `⊥` vanishes. -/
@[simp]
theorem degree_bot (E : FramedLattice ι) : E.degree ⊥ = 0 := by
  simp [degree]

/-- The Arakelov degree of the ambient space `⊤` equals `-Real.log |E.frame.det|`. -/
@[simp]
theorem degree_top (E : FramedLattice ι) : E.degree ⊤ = -Real.log |E.frame.det| := by
  simp [degree]

/-- Explicit formula `E.slope = -Real.log |E.frame.det| / Fintype.card ι`. -/
theorem slope_eq (E : FramedLattice ι) :
    E.slope = -Real.log |E.frame.det| / (Fintype.card ι : ℝ) := by
  rw [slope, Submodule.arakelovSlope_def, E.degree_top, finrank_top,
    Module.finrank_fintype_fun_eq_card]

/-- The Arakelov slope `E.slope` coincides with `E.frameSlope`. -/
theorem slope_eq_frameSlope (E : FramedLattice ι) : E.slope = E.frameSlope :=
  E.slope_eq

/-- Scaling the metric frame by `c ≠ 0` shifts `E.degree U` by `-finrank ℚ U * Real.log |c|`. -/
theorem degree_scale (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) :
    (E.scale c hc).degree U = E.degree U - (Module.finrank ℚ U : ℝ) * Real.log |c| := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rw [degree, E.subspaceCovolume_scale c hc U,
    Real.log_mul (pow_ne_zero _ hc_pos.ne') (E.subspaceCovolume_pos U).ne',
    Real.log_pow, degree]
  ring

private lemma det_frameRowMatrix_eq_sum_plucker_sq [LinearOrder ι] (E : FramedLattice ι)
    {p : ℕ} (v : Fin p → ι → ℤ) :
    (E.frameRowMatrix v * (E.frameRowMatrix v)ᵀ).det =
      ∑ s, ‖TauCeti.plucker (fun i ↦ E.frame *ᵥ fun j ↦ (v i j : ℝ)) s‖ ^ 2 := by
  rw [frameRowMatrix_def, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma subspaceCovolume_inf_mul_sup_le_ordered [LinearOrder ι] (E : FramedLattice ι)
    (U W : Submodule ℚ (ι → ℚ)) :
    E.subspaceCovolume (U ⊓ W) * E.subspaceCovolume (U ⊔ W) ≤
      E.subspaceCovolume U * E.subspaceCovolume W := by
  have hI_le_U : (U ⊓ W).intPoints ≤ U.intPoints := fun z hz ↦
    Submodule.mem_intPoints.mpr ((Submodule.mem_inf.mp (Submodule.mem_intPoints.mp hz)).1)
  have hI_le_W : (U ⊓ W).intPoints ≤ W.intPoints := fun z hz ↦
    Submodule.mem_intPoints.mpr ((Submodule.mem_inf.mp (Submodule.mem_intPoints.mp hz)).2)
  have hI_sat : ∀ (c : ℤ) (z : ι → ℤ), c ≠ 0 → c • z ∈ (U ⊓ W).intPoints →
      z ∈ (U ⊓ W).intPoints := fun _ _ hc hz ↦ Submodule.mem_intPoints_of_smul_mem hc hz
  let p := Module.finrank ℚ (U ⊓ W : Submodule ℚ (ι → ℚ))
  let bX : Module.Basis (Fin p) ℤ (U ⊓ W).intPoints := canonicalIntBasis (U ⊓ W)
  let x : Fin p → ι → ℤ := fun i ↦ (bX i : ι → ℤ)
  obtain ⟨q, y, bU, hyU, hbU_eq⟩ := exists_saturated_extension_basis hI_le_U hI_sat bX
  obtain ⟨r, z, bW, hzW, hbW_eq⟩ := exists_saturated_extension_basis hI_le_W hI_sat bX
  have hpq : p + q = Module.finrank ℚ U := by
    rw [← U.finrank_intPoints, Module.finrank_eq_card_basis bU, Fintype.card_fin]
  have hpr : p + r = Module.finrank ℚ W := by
    rw [← W.finrank_intPoints, Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hpqr : p + (q + r) = Module.finrank ℚ (U ⊔ W : Submodule ℚ (ι → ℚ)) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
    omega
  let wFull : Fin (p + (q + r)) → ι → ℤ := Fin.append x (Fin.append y z)
  have hw_mem : ∀ i, wFull i ∈ (U ⊔ W).intPoints := by
    intro i
    refine Fin.addCases (fun a ↦ ?_) (fun bc ↦ Fin.addCases (fun b ↦ ?_) (fun c ↦ ?_) bc) i
    · simp only [wFull, Fin.append_left]
      exact Submodule.mem_intPoints.mpr
        ((le_sup_left : U ≤ U ⊔ W) (Submodule.mem_intPoints.mp (hI_le_U (bX a).2)))
    · simp only [wFull, Fin.append_right, Fin.append_left]
      exact Submodule.mem_intPoints.mpr
        ((le_sup_left : U ≤ U ⊔ W) (Submodule.mem_intPoints.mp (hyU b)))
    · simp only [wFull, Fin.append_right]
      exact Submodule.mem_intPoints.mpr
        ((le_sup_right : W ≤ U ⊔ W) (Submodule.mem_intPoints.mp (hzW c)))
  have hspan_sup : Submodule.span ℚ (Set.range fun i j ↦ (wFull i j : ℚ)) = U ⊔ W := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact Submodule.mem_intPoints.mp (hw_mem i)
    · refine sup_le ?_ ?_
      · rw [← Submodule.span_intCast_basis_intPoints bU]
        refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
        rcases s with a | b
        · refine ⟨Fin.castAdd (q + r) a, ?_⟩
          have hrow := congrFun hbU_eq (finSumFinEquiv (Sum.inl a))
          simpa [wFull, Fin.append_left] using
            congrArg (fun u : ι → ℤ ↦ fun j ↦ (u j : ℚ)) hrow.symm
        · refine ⟨Fin.natAdd p (Fin.castAdd r b), ?_⟩
          have hrow := congrFun hbU_eq (finSumFinEquiv (Sum.inr b))
          simpa [wFull, Fin.append_right, Fin.append_left] using
            congrArg (fun u : ι → ℤ ↦ fun j ↦ (u j : ℚ)) hrow.symm
      · rw [← Submodule.span_intCast_basis_intPoints bW]
        refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
        rcases s with a | c
        · refine ⟨Fin.castAdd (q + r) a, ?_⟩
          have hrow := congrFun hbW_eq (finSumFinEquiv (Sum.inl a))
          simpa [wFull, Fin.append_left] using
            congrArg (fun u : ι → ℤ ↦ fun j ↦ (u j : ℚ)) hrow.symm
        · refine ⟨Fin.natAdd p (Fin.natAdd q c), ?_⟩
          have hrow := congrFun hbW_eq (finSumFinEquiv (Sum.inr c))
          simpa [wFull, Fin.append_right] using
            congrArg (fun u : ι → ℤ ↦ fun j ↦ (u j : ℚ)) hrow.symm
  have hlin_Q : LinearIndependent ℚ (fun i j ↦ (wFull i j : ℚ)) := by
    let wSub : Fin (p + (q + r)) → (U ⊔ W : Submodule ℚ (ι → ℚ)) :=
      fun i ↦ ⟨fun j ↦ (wFull i j : ℚ), Submodule.mem_intPoints.mp (hw_mem i)⟩
    have htop : (⊤ : Submodule ℚ (U ⊔ W : Submodule ℚ (ι → ℚ))) ≤
        Submodule.span ℚ (Set.range wSub) := by
      intro v _
      have hv : v.1 ∈ Submodule.span ℚ (Set.range fun i j ↦ (wFull i j : ℚ)) :=
        hspan_sup.symm ▸ v.2
      have himg : Submodule.span ℚ (Set.range fun i j ↦ (wFull i j : ℚ)) =
          (Submodule.span ℚ (Set.range wSub)).map (U ⊔ W).subtype := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [himg] at hv
      obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv
      have hu_eq : u = v := Subtype.ext huv
      rwa [← hu_eq]
    have hsub_lin := linearIndependent_of_top_le_span_of_card_eq_finrank htop
      (by simp [hpqr])
    exact hsub_lin.map' (U ⊔ W).subtype (U ⊔ W).ker_subtype
  have hlin_Z : LinearIndependent ℤ wFull :=
    (linearIndependent_algebraMap_comp_iff (S := ℚ) (v := wFull)).mp
      (by simpa [Function.comp_def] using hlin_Q)
  have hlin_R : LinearIndependent ℝ (E.frameRowMatrix wFull).row := by
    have hR : LinearIndependent ℝ (fun i j ↦ (wFull i j : ℝ)) := by
      have hcomp := (linearIndependent_algebraMap_comp_iff (S := ℝ) (v := wFull)).mpr hlin_Z
      simpa [Function.comp_def] using hcomp
    have hmap := hR.map' E.frame.mulVecLin E.ker_mulVecLin
    have hfun : (E.frameRowMatrix wFull).row =
        ⇑E.frame.mulVecLin ∘ fun i j ↦ (wFull i j : ℝ) := by
      ext i j
      rfl
    rw [hfun]
    exact hmap
  have hdet_wFull_pos : 0 < (E.frameRowMatrix wFull * (E.frameRowMatrix wFull)ᵀ).det :=
    Matrix.det_mul_transpose_pos_iff.mpr hlin_R
  let bS : Module.Basis (Fin (p + (q + r))) ℤ (U ⊔ W).intPoints :=
    (canonicalIntBasis (U ⊔ W)).reindex (finCongr hpqr.symm)
  let A : Matrix (Fin (p + (q + r))) (Fin (p + (q + r))) ℤ :=
    Matrix.of fun i k ↦ bS.repr ⟨wFull i, hw_mem i⟩ k
  have hw_comb : wFull = fun i ↦ ∑ k, A i k • (bS k : ι → ℤ) := by
    ext i j
    have hrepr := bS.sum_repr ⟨wFull i, hw_mem i⟩
    have hval := congrArg (fun u : (U ⊔ W).intPoints ↦ (u : ι → ℤ) j) hrepr.symm
    simpa only [A, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply] using hval
  have hdet_idx : (E.frameRowMatrix wFull * (E.frameRowMatrix wFull)ᵀ).det =
      (A.det : ℝ) ^ 2 * E.subspaceCovolume (U ⊔ W) ^ 2 := by
    rw [E.subspaceCovolume_sq (U ⊔ W) bS, ← E.det_frameRowMatrix_sum_smul A, ← hw_comb]
  have hAdet_ne : A.det ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero, zero_pow two_ne_zero, zero_mul] at hdet_idx
    exact hdet_wFull_pos.ne' hdet_idx
  have hAdet_ge_one : (1 : ℝ) ≤ (A.det : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hAdet_ne
    have habs_R : (1 : ℝ) ≤ |(A.det : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (A.det : ℝ)]
  have hsup_le : E.subspaceCovolume (U ⊔ W) ^ 2 ≤
      (E.frameRowMatrix wFull * (E.frameRowMatrix wFull)ᵀ).det := by
    rw [hdet_idx]
    exact le_mul_of_one_le_left (sq_nonneg _) hAdet_ge_one
  let xR : Fin p → ι → ℝ := fun i ↦ E.frame *ᵥ fun j ↦ (x i j : ℝ)
  let yR : Fin q → ι → ℝ := fun i ↦ E.frame *ᵥ fun j ↦ (y i j : ℝ)
  let zR : Fin r → ι → ℝ := fun i ↦ E.frame *ᵥ fun j ↦ (z i j : ℝ)
  have happ_xy : (fun i ↦ E.frame *ᵥ fun j ↦ ((Fin.append x y i) j : ℝ)) =
      Fin.append xR yR := by
    ext i j
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
    · simp [xR, Fin.append_left]
    · simp [yR, Fin.append_right]
  have happ_xz : (fun i ↦ E.frame *ᵥ fun j ↦ ((Fin.append x z i) j : ℝ)) =
      Fin.append xR zR := by
    ext i j
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
    · simp [xR, Fin.append_left]
    · simp [zR, Fin.append_right]
  have happ_xyz : (fun i ↦ E.frame *ᵥ fun j ↦ (wFull i j : ℝ)) =
      Fin.append xR (Fin.append yR zR) := by
    ext i j
    refine Fin.addCases (fun _ ↦ ?_) (fun bc ↦ Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) bc) i
    · simp [wFull, xR, Fin.append_left]
    · simp [wFull, yR, Fin.append_right, Fin.append_left]
    · simp [wFull, zR, Fin.append_right]
  have hkot := TauCeti.sum_norm_plucker_sq_overlap_le xR yR zR
  have hsq_bound :
      (E.subspaceCovolume (U ⊓ W) * E.subspaceCovolume (U ⊔ W)) ^ 2 ≤
        (E.subspaceCovolume U * E.subspaceCovolume W) ^ 2 := by
    calc (E.subspaceCovolume (U ⊓ W) * E.subspaceCovolume (U ⊔ W)) ^ 2
        = E.subspaceCovolume (U ⊓ W) ^ 2 * E.subspaceCovolume (U ⊔ W) ^ 2 := mul_pow _ _ 2
      _ ≤ (E.frameRowMatrix x * (E.frameRowMatrix x)ᵀ).det *
            (E.frameRowMatrix wFull * (E.frameRowMatrix wFull)ᵀ).det := by
          rw [E.subspaceCovolume_sq (U ⊓ W) bX]
          exact mul_le_mul_of_nonneg_left hsup_le (E.det_frameRowMatrix_basis_pos bX).le
      _ = (∑ s, ‖TauCeti.plucker xR s‖ ^ 2) *
            (∑ s, ‖TauCeti.plucker (Fin.append xR (Fin.append yR zR)) s‖ ^ 2) := by
          rw [E.det_frameRowMatrix_eq_sum_plucker_sq x,
            E.det_frameRowMatrix_eq_sum_plucker_sq wFull, happ_xyz]
      _ ≤ (∑ s, ‖TauCeti.plucker (Fin.append xR yR) s‖ ^ 2) *
            (∑ s, ‖TauCeti.plucker (Fin.append xR zR) s‖ ^ 2) := hkot
      _ = (E.frameRowMatrix (Fin.append x y) * (E.frameRowMatrix (Fin.append x y))ᵀ).det *
            (E.frameRowMatrix (Fin.append x z) * (E.frameRowMatrix (Fin.append x z))ᵀ).det := by
          rw [E.det_frameRowMatrix_eq_sum_plucker_sq (Fin.append x y),
            E.det_frameRowMatrix_eq_sum_plucker_sq (Fin.append x z), happ_xy, happ_xz]
      _ = E.subspaceCovolume U ^ 2 * E.subspaceCovolume W ^ 2 := by
          rw [E.subspaceCovolume_sq U bU, E.subspaceCovolume_sq W bW, hbU_eq, hbW_eq]
      _ = (E.subspaceCovolume U * E.subspaceCovolume W) ^ 2 := (mul_pow _ _ 2).symm
  exact le_of_sq_le_sq hsq_bound
    (mul_pos (E.subspaceCovolume_pos U) (E.subspaceCovolume_pos W)).le

/-- **Multiplicative Grassmannian submodularity of `subspaceCovolume`**: for any rational subspaces
`U, W : Submodule ℚ (ι → ℚ)`,
`E.subspaceCovolume (U ⊓ W) * E.subspaceCovolume (U ⊔ W) ≤
E.subspaceCovolume U * E.subspaceCovolume W`. -/
theorem subspaceCovolume_inf_mul_sup_le (E : FramedLattice ι) (U W : Submodule ℚ (ι → ℚ)) :
    E.subspaceCovolume (U ⊓ W) * E.subspaceCovolume (U ⊔ W) ≤
      E.subspaceCovolume U * E.subspaceCovolume W := by
  let e := Fintype.equivFin ι
  set φ : (ι → ℚ) ≃ₗ[ℚ] (Fin (Fintype.card ι) → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  have hinf : (U ⊓ W).map φ.toLinearMap = U.map φ.toLinearMap ⊓ W.map φ.toLinearMap :=
    Submodule.map_inf φ.toLinearMap φ.injective
  have hsup : (U ⊔ W).map φ.toLinearMap = U.map φ.toLinearMap ⊔ W.map φ.toLinearMap :=
    Submodule.map_sup U W φ.toLinearMap
  have hbound := (E.reindex e).subspaceCovolume_inf_mul_sup_le_ordered
    (U.map φ.toLinearMap) (W.map φ.toLinearMap)
  rwa [← hinf, ← hsup, E.subspaceCovolume_reindex e (U ⊓ W),
    E.subspaceCovolume_reindex e (U ⊔ W), E.subspaceCovolume_reindex e U,
    E.subspaceCovolume_reindex e W] at hbound

/-- **Grassmannian supermodularity of `FramedLattice.degree`**: for all subspaces `U` and `W`,
`E.degree U + E.degree W ≤ E.degree (U ⊓ W) + E.degree (U ⊔ W)`. -/
theorem degree_supermodular (E : FramedLattice ι) (U W : Submodule ℚ (ι → ℚ)) :
    E.degree U + E.degree W ≤ E.degree (U ⊓ W) + E.degree (U ⊔ W) := by
  have hpos_inf := E.subspaceCovolume_pos (U ⊓ W)
  have hpos_sup := E.subspaceCovolume_pos (U ⊔ W)
  have hpos_U := E.subspaceCovolume_pos U
  have hpos_W := E.subspaceCovolume_pos W
  have hlog := Real.log_le_log (mul_pos hpos_inf hpos_sup) (E.subspaceCovolume_inf_mul_sup_le U W)
  rw [Real.log_mul hpos_inf.ne' hpos_sup.ne', Real.log_mul hpos_U.ne' hpos_W.ne'] at hlog
  simp only [degree]
  linarith

/-- **Loewner singular-value lower bound against `ZLattice.covolume`**: for any real `c` satisfying
`c ^ 2 • 1 ≤ E.gram` (i.e. `(E.gram - c ^ 2 • 1).PosSemidef`), every rational subspace `U`
satisfies `c ^ finrank ℚ U * ZLattice.covolume U.intLattice ≤ E.subspaceCovolume U`. -/
theorem pow_finrank_mul_covolume_le_subspaceCovolume (E : FramedLattice ι) (c : ℝ)
    (hgram : (E.gram - c ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef)
    (U : Submodule ℚ (ι → ℚ)) :
    c ^ Module.finrank ℚ U * ZLattice.covolume U.intLattice ≤ E.subspaceCovolume U := by
  let b := canonicalIntBasis U
  let B : Matrix (Fin (Module.finrank ℚ U)) ι ℝ := intRowMatrix fun i ↦ (b i : ι → ℤ)
  have hBB_psd : (c ^ 2 • (B * Bᵀ)).PosSemidef := by
    have hB_psd : (B * Bᵀ).PosSemidef := by
      have hconj : Bᵀ = Bᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial B).symm
      rw [hconj]
      exact Matrix.posSemidef_self_mul_conjTranspose B
    exact hB_psd.smul (sq_nonneg c)
  have hdiff_psd : (B * E.gram * Bᵀ - c ^ 2 • (B * Bᵀ)).PosSemidef := by
    have hEq : B * E.gram * Bᵀ - c ^ 2 • (B * Bᵀ) =
        B * (E.gram - c ^ 2 • (1 : Matrix ι ι ℝ)) * Bᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hEq]
    exact hgram.mul_mul_conjTranspose_same B
  have hle_mat : c ^ 2 • (B * Bᵀ) ≤ B * E.gram * Bᵀ := Matrix.le_iff.mpr hdiff_psd
  have hdet_le := hBB_psd.det_le_det hle_mat
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm 2 (Module.finrank ℚ U),
    pow_mul] at hdet_le
  have hcov_sq : (B * Bᵀ).det = ZLattice.covolume U.intLattice ^ 2 := by
    have h1 := ZLattice.covolume_sq_eq_det_gram U.intLattice (b.map U.intPointsEquivIntLattice)
    rw [h1]
    congr 1
    ext i j
    simp [B, Matrix.gram_apply, Matrix.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hE_sq : (B * E.gram * Bᵀ).det = E.subspaceCovolume U ^ 2 := by
    rw [E.subspaceCovolume_sq U b, E.frameRowMatrix_mul_transpose]
  rw [hcov_sq, hE_sq, ← mul_pow] at hdet_le
  exact le_of_sq_le_sq hdet_le (E.subspaceCovolume_pos U).le

/-- **Singular-value lower bound against `Submodule.subspaceHeight`**: for any real `c` with
`(E.gram - c ^ 2 • 1).PosSemidef`,
`c ^ Module.finrank ℚ U * U.subspaceHeight ≤ E.subspaceCovolume U`. -/
theorem pow_finrank_mul_subspaceHeight_le_subspaceCovolume [LinearOrder ι]
    (E : FramedLattice ι) (c : ℝ)
    (hgram : (E.gram - c ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef) (U : Submodule ℚ (ι → ℚ)) :
    c ^ Module.finrank ℚ U * U.subspaceHeight ≤ E.subspaceCovolume U := by
  rw [← Submodule.covolume_intLattice]
  exact E.pow_finrank_mul_covolume_le_subspaceCovolume c hgram U

/-- Uniform lower bound `E.lowerSingularScale ^ Fintype.card ι * U.subspaceHeight ≤
E.subspaceCovolume U` across all subspaces `U` of all dimensions simultaneously. -/
theorem pow_card_lowerSingularScale_mul_subspaceHeight_le [LinearOrder ι]
    (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) :
    E.lowerSingularScale ^ Fintype.card ι * U.subspaceHeight ≤ E.subspaceCovolume U := by
  have hrk : Module.finrank ℚ U ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using U.finrank_le
  have hpow : E.lowerSingularScale ^ Fintype.card ι ≤
      E.lowerSingularScale ^ Module.finrank ℚ U :=
    pow_le_pow_of_le_one E.lowerSingularScale_pos.le E.lowerSingularScale_le_one hrk
  have hmul := mul_le_mul_of_nonneg_right hpow (Submodule.subspaceHeight_pos U).le
  exact hmul.trans (E.pow_finrank_mul_subspaceHeight_le_subspaceCovolume
    E.lowerSingularScale E.posSemidef_gram_sub_lowerSingularScale U)

private lemma finite_degree_ge_ordered [LinearOrder ι] (E : FramedLattice ι) (c : ℝ) :
    {U : Submodule ℚ (ι → ℚ) | c ≤ E.degree U}.Finite := by
  let s : ℝ := E.lowerSingularScale ^ Fintype.card ι
  have hs_pos : 0 < s := pow_pos E.lowerSingularScale_pos _
  refine (Submodule.finite_subspaceHeight_le (s⁻¹ * Real.exp (-c))).subset fun U hU ↦ ?_
  simp only [Set.mem_ofPred_eq, degree] at hU ⊢
  have hlog : Real.log (E.subspaceCovolume U) ≤ -c := by linarith
  have hcov_le : E.subspaceCovolume U ≤ Real.exp (-c) :=
    (Real.log_le_iff_le_exp (E.subspaceCovolume_pos U)).mp hlog
  have hlow := E.pow_card_lowerSingularScale_mul_subspaceHeight_le U
  have hsU : s * U.subspaceHeight ≤ Real.exp (-c) := hlow.trans hcov_le
  exact (le_inv_mul_iff₀ hs_pos).mpr hsU

/-- **Northcott upper-finiteness for `FramedLattice.degree`**: for every real threshold `c`,
only finitely many rational subspaces `U : Submodule ℚ (ι → ℚ)` satisfy `c ≤ E.degree U`. -/
theorem finite_degree_ge (E : FramedLattice ι) (c : ℝ) :
    {U : Submodule ℚ (ι → ℚ) | c ≤ E.degree U}.Finite := by
  let e := Fintype.equivFin ι
  let φ : (ι → ℚ) ≃ₗ[ℚ] (Fin (Fintype.card ι) → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  have hinj : Function.Injective (fun U : Submodule ℚ (ι → ℚ) ↦ U.map φ.toLinearMap) := by
    intro U₁ U₂ hEq
    simpa only [Submodule.comap_map_eq_of_injective φ.injective] using
      congrArg (Submodule.comap φ.toLinearMap) hEq
  refine (((E.reindex e).finite_degree_ge_ordered c).preimage hinj.injOn).subset fun U hU ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, degree] at hU ⊢
  rwa [E.subspaceCovolume_reindex e U]

end ArakelovDegree

end FramedLattice

/-- The Arakelov degree functional `E.degree` of any Euclidean vector bundle `E` over `Spec ℤ`
is a supermodular Northcott Arakelov degree functional (`Submodule.IsArakelovDegree`). -/
scoped instance instIsArakelovDegreeFramedLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : FramedLattice ι) : Submodule.IsArakelovDegree E.degree where
  map_bot := E.degree_bot
  supermodular := E.degree_supermodular
  finite_ge := E.finite_degree_ge

namespace FramedLattice

section SlopeAndRestriction

/-- Injective `ℚ`-linear coordinate embedding `(Fin r' → ℚ) →ₗ[ℚ] (ι → ℚ)` induced by a `ℤ`-basis
`b : Module.Basis (Fin r') ℤ U₀.intPoints` of a rational subspace `U₀`. -/
noncomputable def basisCoordMap {ι : Type*} (U₀ : Submodule ℚ (ι → ℚ)) {r' : ℕ}
    (b : Module.Basis (Fin r') ℤ U₀.intPoints) : (Fin r' → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun w j := ∑ k : Fin r', w k * ((b k : ι → ℤ) j : ℚ)
  map_add' w₁ w₂ := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    ext j
    simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem basisCoordMap_apply {ι : Type*} (U₀ : Submodule ℚ (ι → ℚ)) {r' : ℕ}
    (b : Module.Basis (Fin r') ℤ U₀.intPoints) (w : Fin r' → ℚ) (j : ι) :
    basisCoordMap U₀ b w j = ∑ k : Fin r', w k * ((b k : ι → ℤ) j : ℚ) :=
  rfl

/-- The coordinate map `basisCoordMap U₀ b` is injective. -/
theorem basisCoordMap_injective {ι : Type*} [Finite ι] (U₀ : Submodule ℚ (ι → ℚ)) {r' : ℕ}
    (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    Function.Injective (basisCoordMap U₀ b) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have hlin := Submodule.linearIndependent_intCast_basis_intPoints b ℚ
  have hzero : ∑ k : Fin r', w k • (fun j ↦ ((b k : ι → ℤ) j : ℚ)) = 0 := by
    ext j
    simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hw j
  ext k
  exact Fintype.linearIndependent_iff.mp hlin w hzero k

/-- The range of `basisCoordMap U₀ b` equals `U₀`. -/
@[simp]
theorem range_basisCoordMap {ι : Type*} [Finite ι] (U₀ : Submodule ℚ (ι → ℚ)) {r' : ℕ}
    (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    LinearMap.range (basisCoordMap U₀ b) = U₀ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    have hmem : ∀ k : Fin r', w k • (fun j ↦ ((b k : ι → ℤ) j : ℚ)) ∈ U₀ := fun k ↦
      U₀.smul_mem (w k) (Submodule.mem_intPoints.mp (b k).2)
    have hsum := U₀.sum_mem fun k (_ : k ∈ Finset.univ) ↦ hmem k
    convert hsum using 1
    ext j
    simp [Finset.sum_apply, Pi.smul_apply]
  · conv_lhs => rw [← Submodule.span_intCast_basis_intPoints b]
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k 1, ?_⟩
    ext j
    simp [Pi.single_apply]

private noncomputable def intBasisCoordMap {ι : Type*} {U₀ : Submodule ℚ (ι → ℚ)} {r' : ℕ}
    (b : Module.Basis (Fin r') ℤ U₀.intPoints) : (Fin r' → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun z j := ∑ k : Fin r', z k * (b k : ι → ℤ) j
  map_add' z₁ z₂ := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    ext j
    simp [mul_assoc, Finset.mul_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a Euclidean bundle on a nonempty index type, the bundle slope is bounded above by the
maximal slope (`E.slope ≤ E.maxSlope`). -/
theorem slope_le_maxSlope [Nonempty ι] (E : FramedLattice ι) :
    E.slope ≤ E.maxSlope :=
  Submodule.arakelovSlope_le_maximalArakelovSlope (d := E.degree) top_ne_bot le_rfl

/-- Scaling the metric frame by `c ≠ 0` shifts `E.slope` by `-Real.log |c|` when `ι` is nonempty. -/
theorem slope_scale [Nonempty ι] (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι) :
    (E.scale c hc).slope = E.slope - Real.log |c| := by
  rw [slope_eq_frameSlope, slope_eq_frameSlope, E.frameSlope_scale c hc]

/-- Scaling the metric frame by `c ≠ 0` shifts every nonzero subspace's slope by `-Real.log |c|`. -/
theorem arakelovSlope_scale (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι)
    {U : Submodule ℚ (ι → ℚ)} (hU : U ≠ ⊥) :
    Submodule.arakelovSlope (E.scale c hc).degree U =
      Submodule.arakelovSlope E.degree U - Real.log |c| := by
  have hpos : 1 ≤ Module.finrank ℚ U := Submodule.one_le_finrank_iff.mpr hU
  have hrk : (Module.finrank ℚ U : ℝ) ≠ 0 := by positivity
  rw [Submodule.arakelovSlope_def, E.degree_scale c hc U, Submodule.arakelovSlope_def]
  field_simp

private lemma posSemidef_restrictGram (E : FramedLattice ι) {U₀ : Submodule ℚ (ι → ℚ)}
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
      (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ).PosSemidef := by
  set M₀ := E.frameRowMatrix fun i ↦ (b i : ι → ℤ)
  have hconj : M₀ᵀ = M₀ᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial M₀).symm
  rw [hconj]
  exact Matrix.posSemidef_self_mul_conjTranspose M₀

/-- Pullback / restriction of a Euclidean vector bundle `E : FramedLattice ι` to a rational
subspace `U₀ : Submodule ℚ (ι → ℚ)` along a `ℤ`-basis `b : Module.Basis (Fin r') ℤ U₀.intPoints`,
defined on `Fin r'` by the positive-definite matrix square root `CFC.sqrt` of the Gram matrix of
`E.frame *ᵥ b`. -/
noncomputable def restrictSubbundle (E : FramedLattice ι) (U₀ : Submodule ℚ (ι → ℚ))
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) : FramedLattice (Fin r') where
  frame := CFC.sqrt (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
    (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ)
  isUnit_det := by
    set G₀ := E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
      (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ
    have hpsd : G₀.PosSemidef := E.posSemidef_restrictGram b
    have hsq : CFC.sqrt G₀ * CFC.sqrt G₀ = G₀ := CFC.sqrt_mul_sqrt_self G₀ hpsd.nonneg
    have hdet_pos : 0 < G₀.det := E.det_frameRowMatrix_basis_pos b
    refine isUnit_iff_ne_zero.mpr fun hzero ↦ ?_
    rw [← hsq, Matrix.det_mul, hzero, zero_mul] at hdet_pos
    exact lt_irrefl 0 hdet_pos

/-- The Gram matrix of `E.restrictSubbundle U₀ b` equals the pullback Gram matrix
`(E.frameRowMatrix b) * (E.frameRowMatrix b)ᵀ`. -/
@[simp]
theorem gram_restrictSubbundle (E : FramedLattice ι) (U₀ : Submodule ℚ (ι → ℚ))
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    (E.restrictSubbundle U₀ b).gram =
      E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ := by
  set G₀ := E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
    (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ
  have hpsd : G₀.PosSemidef := E.posSemidef_restrictGram b
  have hsym : (CFC.sqrt G₀)ᵀ = CFC.sqrt G₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G₀)).isHermitian.eq]
  rw [gram_def]
  change (CFC.sqrt G₀)ᵀ * CFC.sqrt G₀ = G₀
  rw [hsym]
  exact CFC.sqrt_mul_sqrt_self G₀ hpsd.nonneg

/-- For every subspace `W : Submodule ℚ (Fin r' → ℚ)`, the saturated covolume in
`E.restrictSubbundle U₀ b` equals `E.subspaceCovolume (W.map (basisCoordMap U₀ b))`. -/
theorem subspaceCovolume_restrictSubbundle (E : FramedLattice ι) (U₀ : Submodule ℚ (ι → ℚ))
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) (W : Submodule ℚ (Fin r' → ℚ)) :
    (E.restrictSubbundle U₀ b).subspaceCovolume W =
      E.subspaceCovolume (W.map (basisCoordMap U₀ b)) := by
  let φQ := basisCoordMap U₀ b
  let φZ := intBasisCoordMap b
  have hcast_φ (z : Fin r' → ℤ) :
      (fun j ↦ (φZ z j : ℚ)) = φQ (fun k ↦ (z k : ℚ)) := by
    ext j
    simp [φQ, φZ, intBasisCoordMap]
  have hmem_fwd {z : Fin r' → ℤ} (hz : z ∈ W.intPoints) :
      φZ z ∈ (W.map φQ).intPoints := by
    rw [Submodule.mem_intPoints, hcast_φ]
    exact Submodule.mem_map_of_mem (Submodule.mem_intPoints.mp hz)
  have hmem_bwd {u : ι → ℤ} (hu : u ∈ (W.map φQ).intPoints) :
      ∃ z ∈ W.intPoints, φZ z = u := by
    have huQ : (fun j ↦ (u j : ℚ)) ∈ W.map φQ := Submodule.mem_intPoints.mp hu
    have huU₀ : u ∈ U₀.intPoints := by
      rw [Submodule.mem_intPoints, ← range_basisCoordMap U₀ b]
      obtain ⟨w, _, hw⟩ := Submodule.mem_map.mp huQ
      exact ⟨w, hw⟩
    let z : Fin r' → ℤ := fun k ↦ b.repr ⟨u, huU₀⟩ k
    have hφz : φZ z = u := by
      ext j
      have hrepr := b.sum_repr ⟨u, huU₀⟩
      have hval := congrArg (fun x : U₀.intPoints ↦ (x : ι → ℤ) j) hrepr
      simpa only [φZ, intBasisCoordMap, LinearMap.coe_mk, AddHom.coe_mk, z,
        Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using hval
    obtain ⟨w, hwW, hw_eq⟩ := Submodule.mem_map.mp huQ
    have hw_z : w = fun k ↦ (z k : ℚ) := by
      apply basisCoordMap_injective U₀ b
      rw [hw_eq, ← hφz, hcast_φ]
    refine ⟨z, Submodule.mem_intPoints.mpr (hw_z ▸ hwW), hφz⟩
  have hφZ_inj : Function.Injective φZ := by
    intro z₁ z₂ hz
    have hQ : φQ (fun k ↦ (z₁ k : ℚ)) = φQ (fun k ↦ (z₂ k : ℚ)) := by
      rw [← hcast_φ, ← hcast_φ, hz]
    have hEq := basisCoordMap_injective U₀ b hQ
    ext k
    exact_mod_cast congrFun hEq k
  let fInt : W.intPoints →ₗ[ℤ] (W.map φQ).intPoints :=
    { toFun := fun z ↦ ⟨φZ z.1, hmem_fwd z.2⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add φZ z₁.1 z₂.1)
      map_smul' := fun c z ↦ Subtype.ext (map_smul φZ c z.1) }
  have hfInt_bij : Function.Bijective fInt := by
    refine ⟨fun z₁ z₂ h ↦ Subtype.ext (hφZ_inj (congrArg Subtype.val h)), fun u ↦ ?_⟩
    obtain ⟨z, hzW, hzu⟩ := hmem_bwd u.2
    exact ⟨⟨z, hzW⟩, Subtype.ext hzu⟩
  let eInt : W.intPoints ≃ₗ[ℤ] (W.map φQ).intPoints := LinearEquiv.ofBijective fInt hfInt_bij
  let c := canonicalIntBasis W
  let c' := c.map eInt
  have hint_prod : intRowMatrix (fun a ↦ (c' a : ι → ℤ)) =
      intRowMatrix (fun a ↦ (c a : Fin r' → ℤ)) *
        intRowMatrix (fun k ↦ (b k : ι → ℤ)) := by
    ext a j
    simp [c', eInt, fInt, φZ, intBasisCoordMap, Matrix.mul_apply]
  have hsq : ((E.restrictSubbundle U₀ b).subspaceCovolume W) ^ 2 =
      (E.subspaceCovolume (W.map φQ)) ^ 2 := by
    rw [(E.restrictSubbundle U₀ b).subspaceCovolume_sq W c,
      (E.restrictSubbundle U₀ b).frameRowMatrix_mul_transpose,
      E.gram_restrictSubbundle U₀ b, E.subspaceCovolume_sq (W.map φQ) c',
      E.frameRowMatrix_mul_transpose, E.frameRowMatrix_eq_mul_transpose,
      hint_prod, Matrix.transpose_mul]
    congr 1
    simp only [E.gram_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  exact (sq_eq_sq₀ ((E.restrictSubbundle U₀ b).subspaceCovolume_pos W).le
    (E.subspaceCovolume_pos (W.map φQ)).le).mp hsq

/-- Restriction preserves Arakelov degrees:
`(E.restrictSubbundle U₀ b).degree W = E.degree (W.map (basisCoordMap U₀ b))`. -/
theorem degree_restrictSubbundle (E : FramedLattice ι) (U₀ : Submodule ℚ (ι → ℚ))
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) (W : Submodule ℚ (Fin r' → ℚ)) :
    (E.restrictSubbundle U₀ b).degree W = E.degree (W.map (basisCoordMap U₀ b)) := by
  rw [degree, degree, E.subspaceCovolume_restrictSubbundle U₀ b W]

/-- Restriction preserves Arakelov slopes on all subspaces `W : Submodule ℚ (Fin r' → ℚ)`. -/
theorem arakelovSlope_restrictSubbundle (E : FramedLattice ι) (U₀ : Submodule ℚ (ι → ℚ))
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) (W : Submodule ℚ (Fin r' → ℚ)) :
    Submodule.arakelovSlope (E.restrictSubbundle U₀ b).degree W =
      Submodule.arakelovSlope E.degree (W.map (basisCoordMap U₀ b)) := by
  have hfin : Module.finrank ℚ (W.map (basisCoordMap U₀ b)) = Module.finrank ℚ W :=
    (W.equivMapOfInjective (basisCoordMap U₀ b) (basisCoordMap_injective U₀ b)).finrank_eq.symm
  rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def,
    E.degree_restrictSubbundle U₀ b W, hfin]

/-- The ambient Arakelov degree of `E.restrictSubbundle U₀ b` equals `E.degree U₀`. -/
theorem degree_restrictSubbundle_top (E : FramedLattice ι) (U₀ : Submodule ℚ (ι → ℚ))
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    (E.restrictSubbundle U₀ b).degree ⊤ = E.degree U₀ := by
  rw [E.degree_restrictSubbundle U₀ b ⊤, Submodule.map_top, range_basisCoordMap]

/-- The bundle slope of `E.restrictSubbundle U₀ b` equals `Submodule.arakelovSlope E.degree U₀`. -/
@[simp]
theorem slope_restrictSubbundle (E : FramedLattice ι) (U₀ : Submodule ℚ (ι → ℚ))
    {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    (E.restrictSubbundle U₀ b).slope = Submodule.arakelovSlope E.degree U₀ := by
  rw [slope, E.arakelovSlope_restrictSubbundle U₀ b ⊤, Submodule.map_top, range_basisCoordMap]

/-- For a nonzero rational subspace `U₀ ≠ ⊥`, the maximal slope of `E.restrictSubbundle U₀ b`
equals `Submodule.maximalArakelovSlope E.degree U₀`. -/
theorem maxSlope_restrictSubbundle_eq (E : FramedLattice ι) {U₀ : Submodule ℚ (ι → ℚ)}
    (hU₀ : U₀ ≠ ⊥) {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    (E.restrictSubbundle U₀ b).maxSlope = Submodule.maximalArakelovSlope E.degree U₀ := by
  have htop_ne : (⊤ : Submodule ℚ (Fin r' → ℚ)) ≠ ⊥ := by
    intro hbot
    apply hU₀
    rw [← range_basisCoordMap U₀ b, ← Submodule.map_top, hbot, Submodule.map_bot]
  obtain ⟨W₀, hW₀_ne, _, hW₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
    (d := (E.restrictSubbundle U₀ b).degree) htop_ne
  obtain ⟨V₀, hV₀_ne, hV₀_le, hV₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
    (d := E.degree) hU₀
  refine le_antisymm ?_ ?_
  · rw [maxSlope, ← hW₀_eq, E.arakelovSlope_restrictSubbundle U₀ b W₀]
    have hmap_ne : W₀.map (basisCoordMap U₀ b) ≠ ⊥ := by
      intro hbot
      apply hW₀_ne
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hmem : basisCoordMap U₀ b w ∈ (⊥ : Submodule ℚ (ι → ℚ)) :=
        hbot ▸ Submodule.mem_map_of_mem hw
      have hzero : basisCoordMap U₀ b w = basisCoordMap U₀ b 0 := by
        simpa using hmem
      exact basisCoordMap_injective U₀ b hzero
    have hmap_le : W₀.map (basisCoordMap U₀ b) ≤ U₀ := by
      conv_rhs => rw [← range_basisCoordMap U₀ b]
      rintro _ ⟨w, _, rfl⟩
      exact LinearMap.mem_range_self _ w
    exact Submodule.arakelovSlope_le_maximalArakelovSlope (d := E.degree) hmap_ne hmap_le
  · rw [← hV₀_eq, maxSlope]
    let W₁ : Submodule ℚ (Fin r' → ℚ) := V₀.comap (basisCoordMap U₀ b)
    have hmap_W₁ : W₁.map (basisCoordMap U₀ b) = V₀ := by
      apply Submodule.map_comap_eq_self
      rwa [range_basisCoordMap]
    have hW₁_ne : W₁ ≠ ⊥ := by
      intro hbot
      apply hV₀_ne
      rw [← hmap_W₁, hbot, Submodule.map_bot]
    rw [← hmap_W₁, ← E.arakelovSlope_restrictSubbundle U₀ b W₁]
    exact Submodule.arakelovSlope_le_maximalArakelovSlope
      (d := (E.restrictSubbundle U₀ b).degree) hW₁_ne le_top

/-- **Monotonicity of maximal slope under subbundle restriction**: for every nonzero rational
subspace `U₀ ≠ ⊥` and `ℤ`-basis `b` of `U₀.intPoints`,
`(E.restrictSubbundle U₀ b).maxSlope ≤ E.maxSlope`. -/
theorem maxSlope_restrictSubbundle_le (E : FramedLattice ι) {U₀ : Submodule ℚ (ι → ℚ)}
    (hU₀ : U₀ ≠ ⊥) {r' : ℕ} (b : Module.Basis (Fin r') ℤ U₀.intPoints) :
    (E.restrictSubbundle U₀ b).maxSlope ≤ E.maxSlope := by
  rw [E.maxSlope_restrictSubbundle_eq hU₀ b]
  obtain ⟨V₀, hV₀_ne, _, hV₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
    (d := E.degree) hU₀
  rw [← hV₀_eq, maxSlope]
  exact Submodule.arakelovSlope_le_maximalArakelovSlope (d := E.degree) hV₀_ne le_top

end SlopeAndRestriction

/-! ### Dual Arakelov Degree and Minkowski Short Dual Functional Theorems -/

section DualSlopeAndMinkowski

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ambient covolume of `E.dual` is `(E.subspaceCovolume ⊤)⁻¹`. -/
theorem subspaceCovolume_dual_top (E : FramedLattice ι) :
    E.dual.subspaceCovolume ⊤ = (E.subspaceCovolume ⊤)⁻¹ := by
  rw [subspaceCovolume_top, subspaceCovolume_top, E.dual_det, abs_inv]

/-- The ambient Arakelov degree of `E.dual` negates that of `E`:
`E.dual.degree ⊤ = -E.degree ⊤`. -/
theorem degree_dual_top (E : FramedLattice ι) :
    E.dual.degree ⊤ = -E.degree ⊤ := by
  rw [degree, E.subspaceCovolume_dual_top, Real.log_inv, degree, neg_neg]

/-- The Arakelov slope of `E.dual` negates that of `E`: `E.dual.slope = -E.slope`. -/
@[simp]
theorem slope_dual (E : FramedLattice ι) :
    E.dual.slope = -E.slope := by
  rw [slope_eq_frameSlope, slope_eq_frameSlope, E.frameSlope_dual]

/-- Multiplicative Minkowski short dual covector bound in terms of `E.slope`. -/
theorem exists_short_dual_intVector_norm_le [Nonempty ι] (E : FramedLattice ι) :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      0 < √(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2) ∧
      √(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2) ≤
        √(Fintype.card ι : ℝ) * Real.exp E.slope := by
  rw [E.slope_eq_frameSlope]
  exact E.exists_short_dual_intVector_exp_frameSlope

/-- **Minkowski Cube-to-Ball Short Dual Functional Theorem** (Huayi Chen 2010, §3–§4): for any
Euclidean vector bundle `E` on a nonempty finite set `ι`, there exists a nonzero integer vector
`ξ : ι → ℤ` (`ξ ≠ 0`) such that
`Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤
E.slope + (1 / 2 : ℝ) * Real.log (Fintype.card ι)`. -/
theorem exists_short_dual_intVector [Nonempty ι] (E : FramedLattice ι) :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤
        E.slope + (1 / 2 : ℝ) * Real.log (Fintype.card ι) := by
  rw [E.slope_eq_frameSlope]
  exact E.exists_short_dual_intVector_frameSlope

/-- Consequence of `exists_short_dual_intVector` replacing `E.slope` by `E.maxSlope`: there exists
`ξ : ι → ℤ` with `ξ ≠ 0` and
`Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤
E.maxSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι)`. -/
theorem exists_short_dual_intVector_le_maxSlope [Nonempty ι] (E : FramedLattice ι) :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤
        E.maxSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι) := by
  obtain ⟨ξ, hξ_ne, hbound⟩ := E.exists_short_dual_intVector
  have hle := E.slope_le_maxSlope
  exact ⟨ξ, hξ_ne, by linarith⟩

/-- `EuclideanSpace` norm formulation of `exists_short_dual_intVector`: there exists `ξ : ι → ℤ`
with `ξ ≠ 0` and
`Real.log ‖(EuclideanSpace.equiv ι ℝ).symm ((E.frame⁻¹)ᵀ *ᵥ fun i ↦ (ξ i : ℝ))‖ ≤
E.slope + (1 / 2 : ℝ) * Real.log (Fintype.card ι)`. -/
theorem exists_short_dual_intVector_euclideanNorm [Nonempty ι] (E : FramedLattice ι) :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      Real.log ‖(EuclideanSpace.equiv ι ℝ).symm ((E.frame⁻¹)ᵀ *ᵥ fun i ↦ (ξ i : ℝ))‖ ≤
        E.slope + (1 / 2 : ℝ) * Real.log (Fintype.card ι) := by
  rw [E.slope_eq_frameSlope]
  exact E.exists_short_dual_intVector_frameSlope_euclideanNorm

/-- Rank-`1` exactness check: when `Fintype.card ι = 1`, the dimensional penalty
`(1 / 2 : ℝ) * Real.log (Fintype.card ι)` equals `0` and `exists_short_dual_intVector` gives
`Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤ E.slope` with zero loss. -/
theorem exists_short_dual_intVector_card_one (E : FramedLattice ι) (hcard : Fintype.card ι = 1) :
    (1 / 2 : ℝ) * Real.log (Fintype.card ι) = 0 ∧
      ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
        Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤ E.slope := by
  rw [E.slope_eq_frameSlope]
  exact E.exists_short_dual_intVector_frameSlope_card_one hcard

end DualSlopeAndMinkowski

end FramedLattice

/-! ### Concrete Non-Vacuity, Strict Stability ($A_2$), and Instability Sharpness Witnesses -/

section ConcreteWitnesses

/-- On `trivialFramedLattice ι`, `subspaceCovolume U` equals `U.subspaceHeight`. -/
@[simp]
theorem subspaceCovolume_trivialFramedLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (U : Submodule ℚ (ι → ℚ)) :
    (trivialFramedLattice ι).subspaceCovolume U = U.subspaceHeight :=
  (trivialFramedLattice ι).subspaceCovolume_of_frame_eq_one
    (trivialFramedLattice_frame ι) U

/-- Every subspace `U` in `trivialFramedLattice ι` has covolume at least `1`. -/
theorem one_le_subspaceCovolume_trivialFramedLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℚ (ι → ℚ)) :
    1 ≤ (trivialFramedLattice ι).subspaceCovolume U := by
  let b := FramedLattice.canonicalIntBasis U
  let Bz : Matrix (Fin (Module.finrank ℚ U)) ι ℤ := Matrix.of fun i j ↦ (b i : ι → ℤ) j
  have hpos := (trivialFramedLattice ι).det_frameRowMatrix_basis_pos b
  have hcast : ((trivialFramedLattice ι).frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
      ((trivialFramedLattice ι).frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ).det =
      ((Bz * Bzᵀ).det : ℝ) := by
    have hmat : (trivialFramedLattice ι).frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
        ((trivialFramedLattice ι).frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ =
        (Bz * Bzᵀ).map ⇑(Int.castRingHom ℝ) := by
      ext i₁ i₂
      simp [Bz, Matrix.mul_apply]
    rw [hmat]
    simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom] using
      (RingHom.map_det (Int.castRingHom ℝ) (Bz * Bzᵀ)).symm
  rw [hcast] at hpos
  have hpos_Z : (0 : ℤ) < (Bz * Bzᵀ).det := by exact_mod_cast hpos
  have hge_Z : (1 : ℤ) ≤ (Bz * Bzᵀ).det := hpos_Z
  have hge_R : (1 : ℝ) ≤ ((Bz * Bzᵀ).det : ℝ) := by exact_mod_cast hge_Z
  rw [(trivialFramedLattice ι).subspaceCovolume_eq_sqrt_det U b]
  change 1 ≤ √(((trivialFramedLattice ι).frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
    ((trivialFramedLattice ι).frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ).det)
  rw [hcast, Real.one_le_sqrt]
  exact hge_R

/-- Every subspace in `trivialFramedLattice ι` has nonpositive Arakelov degree. -/
theorem degree_trivialFramedLattice_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℚ (ι → ℚ)) :
    (trivialFramedLattice ι).degree U ≤ 0 := by
  rw [FramedLattice.degree, neg_nonpos]
  exact Real.log_nonneg (one_le_subspaceCovolume_trivialFramedLattice U)

theorem degree_trivialFramedLattice_top (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (trivialFramedLattice ι).degree ⊤ = 0 := by
  simp

/-- The Arakelov slope of `trivialFramedLattice ι` is `0`. -/
@[simp]
theorem slope_trivialFramedLattice (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (trivialFramedLattice ι).slope = 0 := by
  rw [FramedLattice.slope_eq_frameSlope, frameSlope_trivialFramedLattice]

/-- When `ι` is nonempty, `trivialFramedLattice ι` is Arakelov slope-semistable. -/
theorem isSlopeSemistable_trivialFramedLattice (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    Submodule.IsSlopeSemistable (trivialFramedLattice ι).degree ⊤ := by
  rw [Submodule.isSlopeSemistable_iff]
  refine ⟨top_ne_bot, fun U _ _ ↦ ?_⟩
  change Submodule.arakelovSlope (trivialFramedLattice ι).degree U ≤
    (trivialFramedLattice ι).slope
  rw [slope_trivialFramedLattice, Submodule.arakelovSlope_def]
  exact div_nonpos_of_nonpos_of_nonneg (degree_trivialFramedLattice_nonpos U)
    (Nat.cast_nonneg _)

/-- When `ι` is nonempty, the maximal Arakelov slope of `trivialFramedLattice ι` is `0`. -/
@[simp]
theorem maxSlope_trivialFramedLattice (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (trivialFramedLattice ι).maxSlope = 0 := by
  have htop : (⊤ : Submodule ℚ (ι → ℚ)) ≠ ⊥ := top_ne_bot
  have hmax := (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
    (d := (trivialFramedLattice ι).degree) htop).mp
    (isSlopeSemistable_trivialFramedLattice ι)
  rw [FramedLattice.maxSlope, hmax]
  exact slope_trivialFramedLattice ι

private lemma vec_e0_ne_zero : ![(1 : ℚ), 0] ≠ 0 := by
  intro h
  simpa using congrFun h 0

private lemma span_e0_ne_bot : (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥ := by
  intro h
  exact vec_e0_ne_zero ((Submodule.mem_bot ℚ).mp (h ▸ Submodule.mem_span_singleton_self _))

private lemma finrank_span_e0 :
    Module.finrank ℚ (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) = 1 :=
  finrank_span_singleton vec_e0_ne_zero

private lemma finrank_top_fin_two :
    Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) = 2 := by
  rw [finrank_top, Module.finrank_fin_fun]

private lemma span_e0_lt_top : (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) < ⊤ := by
  refine lt_of_le_of_ne le_top fun hEq ↦ ?_
  have hrk := congrArg (fun W : Submodule ℚ (Fin 2 → ℚ) ↦ Module.finrank ℚ W) hEq
  rw [finrank_span_e0, finrank_top_fin_two] at hrk
  omega

private noncomputable def basisSpanE0 :
    Module.Basis (Fin 1) ℤ (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)).intPoints := by
  let z0 : (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)).intPoints :=
    ⟨![(1 : ℤ), 0], by
      rw [Submodule.mem_intPoints]
      have hcast : (fun i : Fin 2 ↦ (![(1 : ℤ), 0] i : ℚ)) = ![(1 : ℚ), 0] := by
        ext i
        fin_cases i
        · simp
        · simp
      rw [hcast]
      exact Submodule.mem_span_singleton_self _⟩
  let e : (Fin 1 → ℤ) ≃ₗ[ℤ] (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)).intPoints :=
    { toFun := fun c ↦ c 0 • z0
      invFun := fun u ↦ fun _ ↦ (u.1 : Fin 2 → ℤ) 0
      left_inv := fun c ↦ by
        ext i
        fin_cases i
        simp [z0]
      right_inv := fun u ↦ by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_intPoints.mp u.2)
        have hr0 : r = ((u.1 : Fin 2 → ℤ) 0 : ℚ) := by
          simpa using congrFun hr 0
        have hr1 : ((u.1 : Fin 2 → ℤ) 1 : ℚ) = 0 := by
          simpa using (congrFun hr 1).symm
        have hu1 : (u.1 : Fin 2 → ℤ) 1 = 0 := by exact_mod_cast hr1
        ext i
        fin_cases i
        · simp [z0]
        · simp [z0, hu1]
      map_add' := fun c₁ c₂ ↦ by simp [add_smul]
      map_smul' := fun a c ↦ by simp [mul_smul] }
  exact (Pi.basisFun ℤ (Fin 1)).map e

private lemma coe_basisSpanE0_zero :
    (basisSpanE0 0 : Fin 2 → ℤ) = ![(1 : ℤ), 0] := by
  ext i
  fin_cases i
  · simp [basisSpanE0]
  · simp [basisSpanE0]

/-- In rank `2`, `trivialFramedLattice (Fin 2)` is semistable of slope `0` but *not* strictly
slope-stable, because `ℚ ∙ ![1, 0]` is a proper nonzero subspace of slope `0`. -/
theorem not_isSlopeStable_trivialFramedLattice_fin_two :
    ¬ Submodule.IsSlopeStable (trivialFramedLattice (Fin 2)).degree ⊤ := by
  intro hstab
  have hlt := (Submodule.isSlopeStable_iff.mp hstab).2
    (ℚ ∙ ![(1 : ℚ), 0]) span_e0_ne_bot span_e0_lt_top
  have hcov : (trivialFramedLattice (Fin 2)).subspaceCovolume (ℚ ∙ ![(1 : ℚ), 0]) = 1 := by
    rw [(trivialFramedLattice (Fin 2)).subspaceCovolume_eq_sqrt_det _ basisSpanE0]
    have hdet :
        ((Matrix.of fun i : Fin 1 ↦ (trivialFramedLattice (Fin 2)).frame *ᵥ
            fun j : Fin 2 ↦ ((basisSpanE0 i : Fin 2 → ℤ) j : ℝ)) *
          (Matrix.of fun i : Fin 1 ↦ (trivialFramedLattice (Fin 2)).frame *ᵥ
            fun j : Fin 2 ↦ ((basisSpanE0 i : Fin 2 → ℤ) j : ℝ))ᵀ).det = 1 := by
      rw [Matrix.det_unique]
      simp [trivialFramedLattice_frame, Matrix.mul_apply, Fin.sum_univ_two, coe_basisSpanE0_zero]
    rw [hdet, Real.sqrt_one]
  have hdeg : (trivialFramedLattice (Fin 2)).degree (ℚ ∙ ![(1 : ℚ), 0]) = 0 := by
    simp [FramedLattice.degree, hcov]
  change Submodule.arakelovSlope (trivialFramedLattice (Fin 2)).degree (ℚ ∙ ![(1 : ℚ), 0]) <
    (trivialFramedLattice (Fin 2)).slope at hlt
  rw [slope_trivialFramedLattice, Submodule.arakelovSlope_def, hdeg, zero_div] at hlt
  exact lt_irrefl 0 hlt

/-- The *hexagonal ($A_2$) Euclidean vector bundle* on `Fin 2`, with upper-triangular frame
`![![1, 1 / 2], ![0, √3 / 2]]` realizing the $A_2$ root-lattice Gram matrix
`![![1, 1 / 2], ![1 / 2, 1]]`. -/
noncomputable def hexagonalLattice : FramedLattice (Fin 2) where
  frame := Matrix.of ![![(1 : ℝ), 1 / 2], ![0, √3 / 2]]
  isUnit_det := by
    rw [Matrix.det_fin_two_of]
    have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hpos : (0 : ℝ) < 1 * (√3 / 2) - 1 / 2 * 0 := by linarith
    exact isUnit_iff_ne_zero.mpr hpos.ne'

/-- Determinant of the frame of `hexagonalLattice`: `hexagonalLattice.frame.det = √3 / 2`. -/
@[simp]
theorem det_hexagonalLattice_frame : hexagonalLattice.frame.det = √3 / 2 := by
  rw [hexagonalLattice, Matrix.det_fin_two_of]
  ring

/-- The Gram matrix of `hexagonalLattice` is the $A_2$ Gram matrix `![![1, 1 / 2], ![1 / 2, 1]]`. -/
theorem gram_hexagonalLattice :
    hexagonalLattice.gram = Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] := by
  ext i j
  have hsq3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i
  · fin_cases j
    · simp [FramedLattice.gram_def, hexagonalLattice, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [FramedLattice.gram_def, hexagonalLattice, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [FramedLattice.gram_def, hexagonalLattice, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [FramedLattice.gram_def, hexagonalLattice, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [hsq3]

/-- Ambient Arakelov degree of `hexagonalLattice`: `(1 / 2 : ℝ) * Real.log (4 / 3)`. -/
theorem degree_hexagonalLattice_top :
    hexagonalLattice.degree ⊤ = (1 / 2 : ℝ) * Real.log (4 / 3) := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : (0 : ℝ) < √3 / 2 := by linarith
  have hsqrt_eq : (√3 / 2 : ℝ) = √(3 / 4) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    have h4 : (√4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  have hlog_inv : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  rw [FramedLattice.degree_top, det_hexagonalLattice_frame, abs_of_pos hpos, hsqrt_eq,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  linarith

/-- Arakelov slope of `hexagonalLattice`: `(1 / 4 : ℝ) * Real.log (4 / 3)`. -/
@[simp]
theorem slope_hexagonalLattice :
    hexagonalLattice.slope = (1 / 4 : ℝ) * Real.log (4 / 3) := by
  rw [FramedLattice.slope, Submodule.arakelovSlope_def, degree_hexagonalLattice_top,
    finrank_top_fin_two]
  norm_num
  ring

/-- The Arakelov slope of `hexagonalLattice` is strictly positive (`0 < (1/4) * log (4/3)`). -/
theorem slope_hexagonalLattice_pos : 0 < hexagonalLattice.slope := by
  rw [slope_hexagonalLattice]
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- **Strict Arakelov slope stability of `hexagonalLattice`**: the rank-`2` $A_2$ hexagonal bundle
over `Spec ℤ` is strictly Arakelov slope-stable (`Submodule.IsSlopeStable`). -/
theorem isSlopeStable_hexagonalLattice :
    Submodule.IsSlopeStable hexagonalLattice.degree ⊤ := by
  rw [Submodule.isSlopeStable_iff]
  refine ⟨top_ne_bot, fun U hU_ne hU_lt ↦ ?_⟩
  have hrk_ge : 1 ≤ Module.finrank ℚ U := Submodule.one_le_finrank_iff.mpr hU_ne
  have hrk_lt : Module.finrank ℚ U < 2 := by
    simpa only [finrank_top_fin_two] using Submodule.finrank_lt_finrank_of_lt hU_lt
  have hrk1 : Module.finrank ℚ U = 1 := by omega
  let b1 : Module.Basis (Fin 1) ℤ U.intPoints :=
    (FramedLattice.canonicalIntBasis U).reindex (finCongr hrk1)
  let m : ℤ := (b1 0 : Fin 2 → ℤ) 0
  let n : ℤ := (b1 0 : Fin 2 → ℤ) 1
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hb0 : (b1 0 : U.intPoints) = 0 := by
      ext j
      fin_cases j
      · exact hnot.1
      · exact hnot.2
    exact b1.ne_zero 0 hb0
  have hquad_pos : 0 < m ^ 2 + m * n + n ^ 2 := by
    have hfour : 4 * (m ^ 2 + m * n + n ^ 2) = (2 * m + n) ^ 2 + 3 * n ^ 2 := by ring
    rcases eq_or_ne n 0 with hn0 | hn_ne
    · rcases hmn_ne with hm_ne | hn_ne'
      · have hm_sq : 0 < m ^ 2 := sq_pos_of_ne_zero hm_ne
        rw [hn0]
        linarith
      · exact absurd hn0 hn_ne'
    · have hn_sq : 0 < n ^ 2 := sq_pos_of_ne_zero hn_ne
      have hsq_nonneg : 0 ≤ (2 * m + n) ^ 2 := sq_nonneg _
      omega
  have hquad_ge_one : (1 : ℝ) ≤ ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) := by
    have hge1_Z : (1 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 := hquad_pos
    exact_mod_cast hge1_Z
  have hcov_sq : hexagonalLattice.subspaceCovolume U ^ 2 =
      ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) := by
    rw [hexagonalLattice.subspaceCovolume_sq U b1, Matrix.det_unique]
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [FramedLattice.frameRowMatrix_apply, hexagonalLattice, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change ((1 * (m : ℝ) + 1 / 2 * (n : ℝ)) * (1 * (m : ℝ) + 1 / 2 * (n : ℝ)) +
        (0 * (m : ℝ) + √3 / 2 * (n : ℝ)) * (0 * (m : ℝ) + √3 / 2 * (n : ℝ))) =
      ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ)
    push_cast
    nlinarith [hsq3]
  have hcov_ge_one : 1 ≤ hexagonalLattice.subspaceCovolume U := by
    have hsq_ge : (1 : ℝ) ^ 2 ≤ hexagonalLattice.subspaceCovolume U ^ 2 := by
      rw [one_pow, hcov_sq]
      exact hquad_ge_one
    exact le_of_sq_le_sq hsq_ge (hexagonalLattice.subspaceCovolume_pos U).le
  have hdeg_nonpos : hexagonalLattice.degree U ≤ 0 := by
    rw [FramedLattice.degree, neg_nonpos]
    exact Real.log_nonneg hcov_ge_one
  have hslope_U : Submodule.arakelovSlope hexagonalLattice.degree U ≤ 0 := by
    rw [Submodule.arakelovSlope_def, hrk1, Nat.cast_one, div_one]
    exact hdeg_nonpos
  exact hslope_U.trans_lt slope_hexagonalLattice_pos

/-- Maximal Arakelov slope of `hexagonalLattice`: `(1 / 4 : ℝ) * Real.log (4 / 3)`. -/
@[simp]
theorem maxSlope_hexagonalLattice :
    hexagonalLattice.maxSlope = (1 / 4 : ℝ) * Real.log (4 / 3) := by
  have htop : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥ := top_ne_bot
  have hmax := (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
    (d := hexagonalLattice.degree) htop).mp isSlopeStable_hexagonalLattice.isSlopeSemistable
  rw [FramedLattice.maxSlope, hmax]
  exact slope_hexagonalLattice

/-- The *diagonal unstable Euclidean bundle* on `Fin 2` with metric frame `diag(e⁻¹, 1)`. -/
noncomputable def diagonalUnstableLattice : FramedLattice (Fin 2) where
  frame := Matrix.diagonal ![(Real.exp (-1) : ℝ), 1]
  isUnit_det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (Real.exp_pos (-1)).ne'

@[simp]
theorem det_diagonalUnstableLattice_frame :
    diagonalUnstableLattice.frame.det = Real.exp (-1) := by
  rw [diagonalUnstableLattice, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

theorem degree_diagonalUnstableLattice_top :
    diagonalUnstableLattice.degree ⊤ = 1 := by
  rw [FramedLattice.degree_top, det_diagonalUnstableLattice_frame,
    abs_of_pos (Real.exp_pos (-1)), Real.log_exp, neg_neg]

/-- The Arakelov slope of `diagonalUnstableLattice` is `1 / 2`. -/
@[simp]
theorem slope_diagonalUnstableLattice :
    diagonalUnstableLattice.slope = 1 / 2 := by
  rw [FramedLattice.slope, Submodule.arakelovSlope_def, degree_diagonalUnstableLattice_top,
    finrank_top_fin_two]
  norm_num

private lemma degree_diagonalUnstableLattice_span_e0 :
    diagonalUnstableLattice.degree (ℚ ∙ ![(1 : ℚ), 0]) = 1 := by
  have hcov : diagonalUnstableLattice.subspaceCovolume (ℚ ∙ ![(1 : ℚ), 0]) = Real.exp (-1) := by
    rw [diagonalUnstableLattice.subspaceCovolume_eq_sqrt_det _ basisSpanE0]
    have hdet :
        ((Matrix.of fun i : Fin 1 ↦ diagonalUnstableLattice.frame *ᵥ
            fun j : Fin 2 ↦ ((basisSpanE0 i : Fin 2 → ℤ) j : ℝ)) *
          (Matrix.of fun i : Fin 1 ↦ diagonalUnstableLattice.frame *ᵥ
            fun j : Fin 2 ↦ ((basisSpanE0 i : Fin 2 → ℤ) j : ℝ))ᵀ).det =
          Real.exp (-1) ^ 2 := by
      rw [Matrix.det_unique]
      simp [diagonalUnstableLattice, Matrix.mul_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        coe_basisSpanE0_zero, sq, Function.swap]
    rw [hdet, Real.sqrt_sq (Real.exp_pos (-1)).le]
  rw [FramedLattice.degree, hcov, Real.log_exp, neg_neg]

private lemma arakelovSlope_diagonalUnstableLattice_span_e0 :
    Submodule.arakelovSlope diagonalUnstableLattice.degree (ℚ ∙ ![(1 : ℚ), 0]) = 1 := by
  rw [Submodule.arakelovSlope_def, degree_diagonalUnstableLattice_span_e0, finrank_span_e0]
  norm_num

/-- `diagonalUnstableLattice` is *not* Arakelov slope-semistable, as `ℚ ∙ ![1, 0]` destabilizes `⊤`
with slope `1 > 1 / 2`. -/
theorem not_isSlopeSemistable_diagonalUnstableLattice :
    ¬ Submodule.IsSlopeSemistable diagonalUnstableLattice.degree ⊤ := by
  rw [Submodule.isSlopeSemistable_iff]
  rintro ⟨_, hss⟩
  have hle := hss (ℚ ∙ ![(1 : ℚ), 0]) span_e0_ne_bot le_top
  change Submodule.arakelovSlope diagonalUnstableLattice.degree (ℚ ∙ ![(1 : ℚ), 0]) ≤
    diagonalUnstableLattice.slope at hle
  rw [arakelovSlope_diagonalUnstableLattice_span_e0, slope_diagonalUnstableLattice] at hle
  norm_num at hle

private lemma arakelovSlope_diagonalUnstableLattice_le_one {U : Submodule ℚ (Fin 2 → ℚ)}
    (hU : U ≠ ⊥) :
    Submodule.arakelovSlope diagonalUnstableLattice.degree U ≤ 1 ∧
      (Submodule.arakelovSlope diagonalUnstableLattice.degree U = 1 →
        U ≤ (ℚ ∙ ![(1 : ℚ), 0])) := by
  have hrk_ge : 1 ≤ Module.finrank ℚ U := Submodule.one_le_finrank_iff.mpr hU
  have hrk_le : Module.finrank ℚ U ≤ 2 := by
    simpa [Module.finrank_fin_fun] using U.finrank_le
  rcases eq_or_lt_of_le hrk_le with hrk2 | hrk_lt2
  · have htop_eq : U = ⊤ := Submodule.eq_top_of_finrank_eq
      (by simpa [Module.finrank_fin_fun] using hrk2)
    subst htop_eq
    change diagonalUnstableLattice.slope ≤ 1 ∧ (diagonalUnstableLattice.slope = 1 → _)
    rw [slope_diagonalUnstableLattice]
    refine ⟨by norm_num, fun h12 ↦ ?_⟩
    norm_num at h12
  · have hrk1 : Module.finrank ℚ U = 1 := by omega
    let b1 : Module.Basis (Fin 1) ℤ U.intPoints :=
      (FramedLattice.canonicalIntBasis U).reindex (finCongr hrk1)
    let m : ℤ := (b1 0 : Fin 2 → ℤ) 0
    let n : ℤ := (b1 0 : Fin 2 → ℤ) 1
    have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have hb0 : (b1 0 : U.intPoints) = 0 := by
        ext j
        fin_cases j
        · exact hnot.1
        · exact hnot.2
      exact b1.ne_zero 0 hb0
    have hcov_sq : diagonalUnstableLattice.subspaceCovolume U ^ 2 =
        Real.exp (-1) ^ 2 * (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      rw [diagonalUnstableLattice.subspaceCovolume_sq U b1, Matrix.det_unique]
      simp only [FramedLattice.frameRowMatrix_apply, diagonalUnstableLattice, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      change (Real.exp (-1) * (m : ℝ)) * (Real.exp (-1) * (m : ℝ)) +
          (1 * (n : ℝ)) * (1 * (n : ℝ)) =
        Real.exp (-1) ^ 2 * (m : ℝ) ^ 2 + (n : ℝ) ^ 2
      ring
    rcases eq_or_ne n 0 with hn0 | hn_ne
    · have hm_ne : m ≠ 0 := hmn_ne.resolve_right (not_not.mpr hn0)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm_abs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
        have hm_R : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm_abs
        nlinarith [sq_abs (m : ℝ)]
      have hsq_ge : Real.exp (-1) ^ 2 ≤ diagonalUnstableLattice.subspaceCovolume U ^ 2 := by
        rw [hcov_sq, hn0, Int.cast_zero, zero_pow two_ne_zero, add_zero]
        exact le_mul_of_one_le_right (sq_nonneg _) hm_ge1
      have hcov_ge : Real.exp (-1) ≤ diagonalUnstableLattice.subspaceCovolume U :=
        le_of_sq_le_sq hsq_ge (diagonalUnstableLattice.subspaceCovolume_pos U).le
      have hlog_ge : -1 ≤ Real.log (diagonalUnstableLattice.subspaceCovolume U) := by
        simpa using Real.log_le_log (Real.exp_pos (-1)) hcov_ge
      have hslope_le : Submodule.arakelovSlope diagonalUnstableLattice.degree U ≤ 1 := by
        rw [Submodule.arakelovSlope_def, hrk1, Nat.cast_one, div_one, FramedLattice.degree]
        linarith
      refine ⟨hslope_le, fun _ ↦ ?_⟩
      rw [← Submodule.span_intCast_basis_intPoints b1, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      refine Submodule.mem_span_singleton.mpr ⟨(m : ℚ), ?_⟩
      ext j
      fin_cases j
      · simp [m]
      · simp [n, hn0]
    · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hn_abs : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
        have hn_R : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn_abs
        nlinarith [sq_abs (n : ℝ)]
      have hsq_ge1 : (1 : ℝ) ^ 2 ≤ diagonalUnstableLattice.subspaceCovolume U ^ 2 := by
        rw [one_pow, hcov_sq]
        have hm_nonneg : 0 ≤ Real.exp (-1) ^ 2 * (m : ℝ) ^ 2 := by positivity
        linarith
      have hcov_ge1 : 1 ≤ diagonalUnstableLattice.subspaceCovolume U :=
        le_of_sq_le_sq hsq_ge1 (diagonalUnstableLattice.subspaceCovolume_pos U).le
      have hslope_nonpos : Submodule.arakelovSlope diagonalUnstableLattice.degree U ≤ 0 := by
        rw [Submodule.arakelovSlope_def, hrk1, Nat.cast_one, div_one, FramedLattice.degree,
          neg_nonpos]
        exact Real.log_nonneg hcov_ge1
      refine ⟨by linarith, fun hEq ↦ ?_⟩
      linarith

/-- The maximal Arakelov slope of `diagonalUnstableLattice` is `1`. -/
@[simp]
theorem maxSlope_diagonalUnstableLattice :
    diagonalUnstableLattice.maxSlope = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U₀, hU₀_ne, _, hU₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
      (d := diagonalUnstableLattice.degree) (top_ne_bot : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥)
    rw [FramedLattice.maxSlope, ← hU₀_eq]
    exact (arakelovSlope_diagonalUnstableLattice_le_one hU₀_ne).1
  · rw [FramedLattice.maxSlope, ← arakelovSlope_diagonalUnstableLattice_span_e0]
    exact Submodule.arakelovSlope_le_maximalArakelovSlope
      (d := diagonalUnstableLattice.degree) span_e0_ne_bot le_top

/-- Sharpness separation: `diagonalUnstableLattice.slope = 1 / 2 < 1 =
diagonalUnstableLattice.maxSlope`. -/
theorem slope_lt_maxSlope_diagonalUnstableLattice :
    diagonalUnstableLattice.slope < diagonalUnstableLattice.maxSlope := by
  rw [slope_diagonalUnstableLattice, maxSlope_diagonalUnstableLattice]
  norm_num

/-- The unique maximal destabilizing subspace of `diagonalUnstableLattice` is `ℚ ∙ ![1, 0]`. -/
theorem maximalDestabilizing_diagonalUnstableLattice :
    Submodule.maximalDestabilizing diagonalUnstableLattice.degree
      (top_ne_bot : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥) = (ℚ ∙ ![(1 : ℚ), 0]) := by
  refine Submodule.maximalDestabilizing_eq (d := diagonalUnstableLattice.degree) top_ne_bot
    span_e0_ne_bot le_top ?_ fun U hU _ hU_eq ↦ ?_
  · rw [arakelovSlope_diagonalUnstableLattice_span_e0]
    exact maxSlope_diagonalUnstableLattice.symm
  · have h1 : Submodule.arakelovSlope diagonalUnstableLattice.degree U = 1 := by
      rw [hU_eq]
      exact maxSlope_diagonalUnstableLattice
    exact (arakelovSlope_diagonalUnstableLattice_le_one hU).2 h1

end ConcreteWitnesses

end Arakelov.SymmetricTensorSlope
