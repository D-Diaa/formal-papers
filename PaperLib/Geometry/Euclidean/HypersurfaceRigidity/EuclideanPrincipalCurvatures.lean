module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature
public import PaperLib.Geometry.HypersurfaceRigidity.SpaceFormHypersurface

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Euclidean Principal-Curvature Extraction under Standard Lean Axioms

Extracts coupled `C²` ordered principal curvatures (`HasSpaceFormPrincipalCurvatures .euclidean`)
from Euclidean `C²` bounded domains with connected boundary and normalized mean curvature under
standard Lean axioms:

* Weyl's eigenvalue perturbation inequality for self-adjoint operators on finite-dimensional real
  inner product spaces (`|μ₁ k - μ₂ k| ≤ ‖T₁ - T₂‖`), proving both uniqueness and continuity of
  sorted principal curvatures from local `C²` defining functions and Hessian symmetry
  (`ContDiffAt.isSymmSndFDerivAt`).
* `PaperLib.HypersurfaceRigidity.exists_hasSpaceFormPrincipalCurvatures_euclidean`: produces
  continuous ordered principal curvatures `κ : ℝ^{n+1} → ℝⁿ` on `frontier Ω` whose arithmetic mean
  matches `H` everywhere on `frontier Ω`.

## Main results

* `PaperLib.HypersurfaceRigidity.exists_hasSpaceFormPrincipalCurvatures_euclidean`: coupled
  Euclidean principal-curvature extraction from `IsC2BoundedDomain` and
  `HasNormalizedMeanCurvature`.
-/

public section

open HypersurfaceRigidity

namespace PaperLib.HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Weyl's Eigenvalue Perturbation Inequality and Sorted Eigenvalues -/

section Weyl

private lemma weyl_upper_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    {T₁ T₂ : E →L[ℝ] E} {e₁ e₂ : OrthonormalBasis (Fin d) ℝ E}
    {μ₁ μ₂ : Fin d → ℝ} (hμ₁ : Monotone μ₁) (hμ₂ : Monotone μ₂)
    (he₁ : ∀ i, T₁ (e₁ i) = μ₁ i • e₁ i) (he₂ : ∀ i, T₂ (e₂ i) = μ₂ i • e₂ i)
    (k : Fin d) : μ₂ k - μ₁ k ≤ ‖T₂ - T₁‖ := by
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range (fun i : {i : Fin d // i ≤ k} ↦ e₁ i.1))
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range (fun i : {i : Fin d // k ≤ i} ↦ e₂ i.1))
  have hU_dim : Module.finrank ℝ U = k.1 + 1 := by
    have hli : LinearIndependent ℝ (fun i : {i : Fin d // i ≤ k} ↦ e₁ i.1) :=
      e₁.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin d ↦ i ≤ k) = Finset.Iic k := by ext i; simp
    rw [hset, Fin.card_Iic]
  have hW_dim : Module.finrank ℝ W = d - k.1 := by
    have hli : LinearIndependent ℝ (fun i : {i : Fin d // k ≤ i} ↦ e₂ i.1) :=
      e₂.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin d ↦ k ≤ i) = Finset.Ici k := by ext i; simp
    rw [hset, Fin.card_Ici]
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ E) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hsup_le : Module.finrank ℝ (U ⊔ W : Submodule ℝ E) ≤ d :=
      hd ▸ Submodule.finrank_le (U ⊔ W)
    have hk_lt : k.1 < d := k.2
    omega
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn_pos),
      inv_mul_cancel₀ hvn_pos.ne']
  have huU : u ∈ U := U.smul_mem _ hv.1
  have huW : u ∈ W := W.smul_mem _ hv.2
  have hcoord1 : ∀ i : Fin d, k < i → inner ℝ (e₁ i) u = 0 := fun i hi ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) huU
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact e₁.orthonormal.2 (ne_of_gt (lt_of_le_of_lt hj hi))
  have hcoord2 : ∀ i : Fin d, i < k → inner ℝ (e₂ i) u = 0 := fun i hi ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) huW
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact e₂.orthonormal.2 (ne_of_lt (lt_of_lt_of_le hi hj))
  have hray1 : inner ℝ (T₁ u) u = ∑ i : Fin d, μ₁ i * (inner ℝ (e₁ i) u) ^ 2 := by
    have hT₁u : T₁ u = ∑ i : Fin d, (inner ℝ (e₁ i) u * μ₁ i) • e₁ i := by
      calc
        T₁ u = T₁ (∑ i : Fin d, inner ℝ (e₁ i) u • e₁ i) := by rw [e₁.sum_repr' u]
        _ = ∑ i : Fin d, inner ℝ (e₁ i) u • T₁ (e₁ i) := by simp [map_sum, map_smul]
        _ = ∑ i : Fin d, (inner ℝ (e₁ i) u * μ₁ i) • e₁ i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [he₁ i, smul_smul]
    rw [hT₁u, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]; ring
  have hray2 : inner ℝ (T₂ u) u = ∑ i : Fin d, μ₂ i * (inner ℝ (e₂ i) u) ^ 2 := by
    have hT₂u : T₂ u = ∑ i : Fin d, (inner ℝ (e₂ i) u * μ₂ i) • e₂ i := by
      calc
        T₂ u = T₂ (∑ i : Fin d, inner ℝ (e₂ i) u • e₂ i) := by rw [e₂.sum_repr' u]
        _ = ∑ i : Fin d, inner ℝ (e₂ i) u • T₂ (e₂ i) := by simp [map_sum, map_smul]
        _ = ∑ i : Fin d, (inner ℝ (e₂ i) u * μ₂ i) • e₂ i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [he₂ i, smul_smul]
    rw [hT₂u, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]; ring
  have hsum1 : ∑ i : Fin d, (inner ℝ (e₁ i) u) ^ 2 = 1 := by
    have hsq := e₁.sum_sq_norm_inner_right u
    simpa [Real.norm_eq_abs, sq_abs, hu_norm] using hsq
  have hsum2 : ∑ i : Fin d, (inner ℝ (e₂ i) u) ^ 2 = 1 := by
    have hsq := e₂.sum_sq_norm_inner_right u
    simpa [Real.norm_eq_abs, sq_abs, hu_norm] using hsq
  have hle1 : inner ℝ (T₁ u) u ≤ μ₁ k := by
    rw [hray1]
    calc
      ∑ i : Fin d, μ₁ i * (inner ℝ (e₁ i) u) ^ 2
          ≤ ∑ i : Fin d, μ₁ k * (inner ℝ (e₁ i) u) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hik : i ≤ k
            · exact mul_le_mul_of_nonneg_right (hμ₁ hik) (sq_nonneg _)
            · rw [hcoord1 i (lt_of_not_ge hik), zero_pow two_ne_zero, mul_zero, mul_zero]
      _ = μ₁ k * ∑ i : Fin d, (inner ℝ (e₁ i) u) ^ 2 := (Finset.mul_sum ..).symm
      _ = μ₁ k := by rw [hsum1, mul_one]
  have hge2 : μ₂ k ≤ inner ℝ (T₂ u) u := by
    rw [hray2]
    calc
      μ₂ k = μ₂ k * ∑ i : Fin d, (inner ℝ (e₂ i) u) ^ 2 := by rw [hsum2, mul_one]
      _ = ∑ i : Fin d, μ₂ k * (inner ℝ (e₂ i) u) ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i : Fin d, μ₂ i * (inner ℝ (e₂ i) u) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hki : k ≤ i
            · exact mul_le_mul_of_nonneg_right (hμ₂ hki) (sq_nonneg _)
            · rw [hcoord2 i (lt_of_not_ge hki), zero_pow two_ne_zero, mul_zero, mul_zero]
  have hdiff : inner ℝ (T₂ u) u - inner ℝ (T₁ u) u ≤ ‖T₂ - T₁‖ := by
    rw [← inner_sub_left, show T₂ u - T₁ u = (T₂ - T₁) u from rfl]
    calc
      inner ℝ ((T₂ - T₁) u) u ≤ ‖(T₂ - T₁) u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖T₂ - T₁‖ * ‖u‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right ((T₂ - T₁).le_opNorm u) (norm_nonneg u)
      _ = ‖T₂ - T₁‖ := by rw [hu_norm, mul_one, mul_one]
  linarith

private lemma abs_weyl_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    {T₁ T₂ : E →L[ℝ] E} {e₁ e₂ : OrthonormalBasis (Fin d) ℝ E}
    {μ₁ μ₂ : Fin d → ℝ} (hμ₁ : Monotone μ₁) (hμ₂ : Monotone μ₂)
    (he₁ : ∀ i, T₁ (e₁ i) = μ₁ i • e₁ i) (he₂ : ∀ i, T₂ (e₂ i) = μ₂ i • e₂ i)
    (k : Fin d) : |μ₁ k - μ₂ k| ≤ ‖T₁ - T₂‖ := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := weyl_upper_bound hd hμ₁ hμ₂ he₁ he₂ k
    rw [norm_sub_rev] at h; linarith
  · have h := weyl_upper_bound hd hμ₂ hμ₁ he₂ he₁ k
    linarith

private lemma sorted_eigensystem_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    ∃ (e : OrthonormalBasis (Fin d) ℝ E) (μ : Fin d → ℝ),
      Monotone μ ∧ ∀ i, T (e i) = μ i • e i := by
  let b := hT.eigenvectorBasis hd
  let raw := hT.eigenvalues hd
  let σ : Equiv.Perm (Fin d) := Tuple.sort raw
  refine ⟨b.reindex σ.symm, raw ∘ σ, Tuple.monotone_sort raw, fun i ↦ ?_⟩
  simp [OrthonormalBasis.reindex_apply, b, raw, hT.apply_eigenvectorBasis hd (σ i)]

end Weyl

/-! ### 2. Euclidean Principal-Curvature Extraction under Standard Lean Axioms -/

section EuclideanPrincipalCurvatures

private lemma isSymmetric_fderiv_gradient {d : ℕ} {U : Set Euc[d]} {φ : Euc[d] → ℝ}
    {x : Euc[d]} (hU : IsOpen U) (hxU : x ∈ U) (hφ : ContDiffOn ℝ 2 φ U) :
    (fderiv ℝ (gradient φ) x).toLinearMap.IsSymmetric := by
  have hφat : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hU.mem_nhds hxU)
  have hsymm : IsSymmSndFDerivAt ℝ φ x := hφat.isSymmSndFDerivAt (by simp)
  let L_dual : (Euc[d] →L[ℝ] ℝ) →L[ℝ] Euc[d] :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_eq : gradient φ = L_dual ∘ fderiv ℝ φ := rfl
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφat.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfd_eq : fderiv ℝ (gradient φ) x = L_dual.comp (fderiv ℝ (fderiv ℝ φ) x) := by
    rw [hgrad_eq]
    exact ((L_dual.hasFDerivAt).comp x hdiff.hasFDerivAt).fderiv
  intro v w
  change inner ℝ (fderiv ℝ (gradient φ) x v) w = inner ℝ v (fderiv ℝ (gradient φ) x w)
  rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have happ : ∀ y z : Euc[d], inner ℝ (L_dual (fderiv ℝ (fderiv ℝ φ) x y)) z =
      fderiv ℝ (fderiv ℝ φ) x y z := fun y z ↦ by
    change inner ℝ ((InnerProductSpace.toDual ℝ Euc[d]).symm (fderiv ℝ (fderiv ℝ φ) x y)) z = _
    rw [InnerProductSpace.toDual_symm_apply]
  rw [happ v w, real_inner_comm _ v, happ w v, hsymm.eq v w]

private lemma fderiv_unitGrad_inner_self {d : ℕ} {U : Set Euc[d]} {φ : Euc[d] → ℝ}
    {x : Euc[d]} (hU : IsOpen U) (hxU : x ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hg : gradient φ x ≠ 0) (v : Euc[d]) :
    inner ℝ (fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x v)
      (‖gradient φ x‖⁻¹ • gradient φ x) = 0 := by
  let g := gradient φ
  let N : Euc[d] → Euc[d] := fun y ↦ ‖g y‖⁻¹ • g y
  let W : Set Euc[d] := {y ∈ U | g y ≠ 0}
  have hgcd : ContDiffOn ℝ 1 g U :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.contDiff.comp_contDiffOn
      (hφ.fderiv_of_isOpen hU (by norm_num))
  have hWopen : IsOpen W :=
    hgcd.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hNcd : ContDiffOn ℝ 1 N W := by
    have hgW : ContDiffOn ℝ 1 g W := hgcd.mono fun _ h ↦ h.1
    exact ((hgW.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).smul hgW
  have hNdiff : DifferentiableAt ℝ N x :=
    (hNcd.contDiffAt (hWopen.mem_nhds ⟨hxU, hg⟩)).differentiableAt one_ne_zero
  have hnorm_sq : (fun y ↦ inner ℝ (N y) (N y)) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hWopen.mem_nhds ⟨hxU, hg⟩] with y hy
    have hpos : 0 < ‖g y‖ := norm_pos_iff.mpr hy.2
    rw [real_inner_self_eq_norm_sq, show N y = ‖g y‖⁻¹ • g y from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', one_pow]
  have hfd1 : HasFDerivAt (fun y ↦ inner ℝ (N y) (N y)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hnorm_sq
  have hfd2 : HasFDerivAt (fun y ↦ inner ℝ (N y) (N y))
      ((2 : ℝ) • (innerSL ℝ (N x)).comp (fderiv ℝ N x)) x := by
    have h := hNdiff.hasFDerivAt.inner ℝ hNdiff.hasFDerivAt
    convert h using 1
    ext w; simp [real_inner_comm, two_mul]
  have heq := congrArg (fun L : Euc[d] →L[ℝ] ℝ ↦ L v) (hfd2.unique hfd1)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, zero_apply, smul_eq_mul] at heq
  rw [real_inner_comm] at heq
  linarith

private lemma fderiv_unitGrad_inner_orth {d : ℕ} {U : Set Euc[d]} {φ : Euc[d] → ℝ}
    {x : Euc[d]} (hU : IsOpen U) (hxU : x ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hg : gradient φ x ≠ 0) {v w : Euc[d]}
    (hw : inner ℝ (‖gradient φ x‖⁻¹ • gradient φ x) w = 0) :
    inner ℝ (fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x v) w =
      ‖gradient φ x‖⁻¹ * inner ℝ (fderiv ℝ (gradient φ) x v) w := by
  let g := gradient φ
  have hgcd : ContDiffOn ℝ 1 g U :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.contDiff.comp_contDiffOn
      (hφ.fderiv_of_isOpen hU (by norm_num))
  have hgdiff : DifferentiableAt ℝ g x :=
    (hgcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hscdiff : DifferentiableAt ℝ (fun y ↦ ‖g y‖⁻¹) x :=
    (hgdiff.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)
  have hfd := hscdiff.hasFDerivAt.smul hgdiff.hasFDerivAt
  have hfun : (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) = ((fun y ↦ ‖g y‖⁻¹) • g) := rfl
  rw [hfun, hfd.fderiv, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hgw : inner ℝ (g x) w = 0 := by
    rw [real_inner_smul_left] at hw
    exact (mul_eq_zero.mp hw).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hg))
  rw [hgw, mul_zero, add_zero]

private lemma isSymmetric_unitGrad_on_orth {d : ℕ} {U : Set Euc[d]} {φ : Euc[d] → ℝ}
    {x : Euc[d]} (hU : IsOpen U) (hxU : x ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hg : gradient φ x ≠ 0) {v w : Euc[d]}
    (hv : inner ℝ (‖gradient φ x‖⁻¹ • gradient φ x) v = 0)
    (hw : inner ℝ (‖gradient φ x‖⁻¹ • gradient φ x) w = 0) :
    inner ℝ (fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x v) w =
      inner ℝ v (fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x w) := by
  rw [fderiv_unitGrad_inner_orth hU hxU hφ hg hw,
    real_inner_comm _ v, fderiv_unitGrad_inner_orth hU hxU hφ hg hv]
  have hsym := isSymmetric_fderiv_gradient hU hxU hφ v w
  change inner ℝ (fderiv ℝ (gradient φ) x v) w = inner ℝ v (fderiv ℝ (gradient φ) x w) at hsym
  rw [hsym, real_inner_comm]

private noncomputable def ambientAugOp {d : ℕ} (L : Euc[d] →L[ℝ] Euc[d]) (u : Euc[d])
    (M : ℝ) : Euc[d] →L[ℝ] Euc[d] :=
  let P : Euc[d] →L[ℝ] Euc[d] := ContinuousLinearMap.id ℝ Euc[d] - (innerSL ℝ u).smulRight u
  P.comp (L.comp P) + (M • (innerSL ℝ u).smulRight u)

private lemma ambientAugOp_apply {d : ℕ} (L : Euc[d] →L[ℝ] Euc[d]) (u : Euc[d]) (M : ℝ)
    (v : Euc[d]) :
    ambientAugOp L u M v =
      (L (v - inner ℝ u v • u) - inner ℝ u (L (v - inner ℝ u v • u)) • u) +
        M • (inner ℝ u v • u) := by
  simp only [ambientAugOp, add_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

private lemma continuousOn_clm_comp_self {d : ℕ} {W : Set Euc[d]}
    {A B : Euc[d] → Euc[d] →L[ℝ] Euc[d]} (hA : ContinuousOn A W) (hB : ContinuousOn B W) :
    ContinuousOn (fun y ↦ (A y).comp (B y)) W := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hAat := Metric.continuousWithinAt_iff.mp (hA x hx)
  have hBat := Metric.continuousWithinAt_iff.mp (hB x hx)
  set K : ℝ := ‖A x‖ + ‖B x‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, hA_lt⟩ := hAat (min 1 (ε / (2 * K))) (lt_min one_pos (by positivity))
  obtain ⟨δ₂, hδ₂, hB_lt⟩ := hBat (min 1 (ε / (2 * K))) (lt_min one_pos (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hxy ↦ ?_⟩
  have h1 : ‖A y - A x‖ < min 1 (ε / (2 * K)) := by
    simpa [dist_eq_norm] using hA_lt hy (lt_of_lt_of_le hxy (min_le_left _ _))
  have h2 : ‖B y - B x‖ < min 1 (ε / (2 * K)) := by
    simpa [dist_eq_norm] using hB_lt hy (lt_of_lt_of_le hxy (min_le_right _ _))
  have hBy : ‖B y‖ ≤ K := by
    have hle1 : ‖B y - B x‖ ≤ 1 := le_of_lt (lt_of_lt_of_le h2 (min_le_left _ _))
    have htri : ‖B y‖ ≤ ‖B y - B x‖ + ‖B x‖ := by
      simpa [sub_add_cancel] using norm_add_le (B y - B x) (B x)
    dsimp [K]; linarith [norm_nonneg (A x)]
  have hAx : ‖A x‖ ≤ K := by dsimp [K]; linarith [norm_nonneg (B x)]
  rw [dist_eq_norm]
  have hdecomp : (A y).comp (B y) - (A x).comp (B x) =
      (A y - A x).comp (B y) + (A x).comp (B y - B x) := by
    ext v; simp
  rw [hdecomp]
  calc
    ‖(A y - A x).comp (B y) + (A x).comp (B y - B x)‖
        ≤ ‖(A y - A x).comp (B y)‖ + ‖(A x).comp (B y - B x)‖ := norm_add_le _ _
    _ ≤ ‖A y - A x‖ * ‖B y‖ + ‖A x‖ * ‖B y - B x‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖A y - A x‖ * K + K * ‖B y - B x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hBy (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))
    _ < (ε / (2 * K)) * K + K * (ε / (2 * K)) :=
          add_lt_add
            (mul_lt_mul_of_pos_right (lt_of_lt_of_le h1 (min_le_right _ _)) hK)
            (mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 (min_le_right _ _)) hK)
    _ = ε := by field_simp [hK.ne']; ring

private lemma continuousOn_rankOne {d : ℕ} {W : Set Euc[d]}
    {u : Euc[d] → Euc[d]} (hu : ContinuousOn u W) :
    ContinuousOn (fun y ↦ (innerSL ℝ (u y)).smulRight (u y)) W := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set K : ℝ := 2 * ‖u x‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hu_lt⟩ := Metric.continuousWithinAt_iff.mp (hu x hx)
    (min 1 (ε / K)) (lt_min one_pos (by positivity))
  refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
  have hd : ‖u y - u x‖ < min 1 (ε / K) := by simpa [dist_eq_norm] using hu_lt hy hxy
  have huy : ‖u y‖ ≤ ‖u x‖ + 1 := by
    have hle1 : ‖u y - u x‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hd (min_le_left _ _))
    have htri : ‖u y‖ ≤ ‖u y - u x‖ + ‖u x‖ := by
      simpa [sub_add_cancel] using norm_add_le (u y - u x) (u x)
    linarith
  rw [dist_eq_norm]
  have hop : ‖(innerSL ℝ (u y)).smulRight (u y) - (innerSL ℝ (u x)).smulRight (u x)‖ ≤
      K * ‖u y - u x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have heq : ((innerSL ℝ (u y)).smulRight (u y) - (innerSL ℝ (u x)).smulRight (u x)) v =
        inner ℝ (u y - u x) v • u y + inner ℝ (u x) v • (u y - u x) := by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_sub_left, sub_smul, smul_sub]
      abel
    rw [heq]
    calc
      ‖inner ℝ (u y - u x) v • u y + inner ℝ (u x) v • (u y - u x)‖
          ≤ ‖inner ℝ (u y - u x) v • u y‖ + ‖inner ℝ (u x) v • (u y - u x)‖ := norm_add_le _ _
      _ = |inner ℝ (u y - u x) v| * ‖u y‖ + |inner ℝ (u x) v| * ‖u y - u x‖ := by
            simp [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖u y - u x‖ * ‖v‖) * ‖u y‖ + (‖u x‖ * ‖v‖) * ‖u y - u x‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
      _ = (‖u y‖ + ‖u x‖) * ‖u y - u x‖ * ‖v‖ := by ring
      _ ≤ K * ‖u y - u x‖ * ‖v‖ := by
            have h1 : ‖u y‖ + ‖u x‖ ≤ K := by dsimp [K]; linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
  calc
    ‖(innerSL ℝ (u y)).smulRight (u y) - (innerSL ℝ (u x)).smulRight (u x)‖
        ≤ K * ‖u y - u x‖ := hop
    _ < K * (ε / K) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hd (min_le_right _ _)) hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma continuousOn_ambientAugOp {d : ℕ} {W : Set Euc[d]}
    {L : Euc[d] → Euc[d] →L[ℝ] Euc[d]} {u : Euc[d] → Euc[d]} (M : ℝ)
    (hL : ContinuousOn L W) (hu : ContinuousOn u W) :
    ContinuousOn (fun y ↦ ambientAugOp (L y) (u y) M) W := by
  have hsmulR := continuousOn_rankOne hu
  have hP : ContinuousOn (fun y ↦ ContinuousLinearMap.id ℝ Euc[d] -
      (innerSL ℝ (u y)).smulRight (u y)) W :=
    continuousOn_const.sub hsmulR
  exact (continuousOn_clm_comp_self hP (continuousOn_clm_comp_self hL hP)).add
    (hsmulR.const_smul M)

private lemma eqOn_frontier_unitGrad_of_isOutwardUnitNormal {n : ℕ} {Ω U : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {φ : Euc[n + 1] → ℝ}
    (hν : IsOutwardUnitNormal Ω ν) (hU : IsOpen U) (hφcd : ContDiffOn ℝ 2 φ U)
    (hφΩ : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0) (hφfr : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) :
    ∀ q ∈ frontier Ω, q ∈ {y ∈ U | gradient φ y ≠ 0} →
      ‖gradient φ q‖⁻¹ • gradient φ q = ν q := by
  classical
  let W : Set Euc[n + 1] := {y ∈ U | gradient φ y ≠ 0}
  let N_ext : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  let ν_alt : Euc[n + 1] → Euc[n + 1] := fun y ↦ if y ∈ W then N_ext y else ν y
  have hν_alt : IsOutwardUnitNormal Ω ν_alt := fun x hx ↦ by
    by_cases hxW : x ∈ W
    · have hpos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hxW.2
      refine ⟨by simp only [ν_alt, hxW, ↓reduceIte, N_ext, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'],
        U, hU, hxW.1, φ, hφcd, hφΩ, hφfr, hxW.2, by simp [ν_alt, hxW, N_ext]⟩
    · simpa [ν_alt, hxW] using hν x hx
  intro q hq hqW
  have hqW' : q ∈ W := hqW
  have heq : ν_alt q = ν q := hν_alt.eqOn_frontier hν hq
  simp only [ν_alt, hqW', ↓reduceIte, N_ext] at heq
  exact heq

private lemma finrank_orth_unit' {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (fun h0 : u = 0 ↦ by simp [h0] at hu),
    finrank_euclideanSpace_fin] at h
  omega

private lemma fderiv_agree_on_orth {n : ℕ} {Ω U₁ U₂ : Set Euc[n + 1]} {p : Euc[n + 1]}
    {ν N₁ N₂ : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν) (hp : p ∈ frontier Ω)
    (hU₁ : IsOpen U₁) (hpU₁ : p ∈ U₁) (hcd₁ : ContDiffOn ℝ 1 N₁ U₁)
    (hag₁ : ∀ q ∈ frontier Ω, q ∈ U₁ → N₁ q = ν q)
    (hU₂ : IsOpen U₂) (hpU₂ : p ∈ U₂) (hcd₂ : ContDiffOn ℝ 1 N₂ U₂)
    (hag₂ : ∀ q ∈ frontier Ω, q ∈ U₂ → N₂ q = ν q)
    {v : Euc[n + 1]} (hv : inner ℝ (ν p) v = 0) :
    fderiv ℝ N₁ p v = fderiv ℝ N₂ p v := by
  rcases hν p hp with ⟨-, U, hU, hpU, φ, hφcd, -, hφfr, hg, hνeq⟩
  have hvg : inner ℝ (gradient φ p) v = 0 :=
    (mul_eq_zero.mp (by rwa [hνeq, real_inner_smul_left] at hv)).resolve_left
      (inv_ne_zero (norm_pos_iff.mpr hg).ne')
  rcases exists_frontier_curve_tangent hp hU hpU hφcd hφfr hg hvg with ⟨γ, hγ0, hγfr, hγd⟩
  have hd₁ : HasFDerivAt N₁ (fderiv ℝ N₁ p) (γ 0) :=
    hγ0.symm ▸ ((hcd₁.contDiffAt (hU₁.mem_nhds hpU₁)).differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt N₂ (fderiv ℝ N₂ p) (γ 0) :=
    hγ0.symm ▸ ((hcd₂.contDiffAt (hU₂.mem_nhds hpU₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hev : (N₁ ∘ γ) =ᶠ[𝓝 0] (N₂ ∘ γ) := by
    filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₁.mem_nhds hpU₁),
      hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₂.mem_nhds hpU₂)] with t htfr htU₁ htU₂
    exact (hag₁ (γ t) htfr htU₁).trans (hag₂ (γ t) htfr htU₂).symm
  exact (hd₁.comp_hasDerivAt 0 hγd).unique ((hd₂.comp_hasDerivAt 0 hγd).congr_of_eventuallyEq hev)

private noncomputable def mkOrthonormalBasisFin {d : ℕ} {vec : Fin d → Euc[d]}
    (hvec : Orthonormal ℝ vec) : OrthonormalBasis (Fin d) ℝ Euc[d] :=
  OrthonormalBasis.mk hvec (by
    have hsp : Submodule.span ℝ (Set.range vec) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hvec.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin])
    rw [hsp])

private lemma mkOrthonormalBasisFin_apply {d : ℕ} {vec : Fin d → Euc[d]}
    (hvec : Orthonormal ℝ vec) (j : Fin d) : mkOrthonormalBasisFin hvec j = vec j := by
  simp [mkOrthonormalBasisFin]

private lemma orthonormal_snoc_unit {n : ℕ} {e : Fin n → Euc[n + 1]} {u : Euc[n + 1]}
    (hu : ‖u‖ = 1) (he_orth : ∀ i, inner ℝ u (e i) = 0)
    (he_on : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) :
    Orthonormal ℝ (Fin.snoc e u) := by
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [hu]
    · simp [he_orth j', (Fin.castSucc_lt_last j').ne']
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [real_inner_comm, he_orth i', (Fin.castSucc_lt_last i').ne]
    · simpa [Fin.castSucc_inj] using he_on i' j'

private lemma build_augmented_eigenbasis {n : ℕ} {L : Euc[n + 1] →L[ℝ] Euc[n + 1]}
    {u : Euc[n + 1]} (hu : ‖u‖ = 1) {M : ℝ} (hM : ‖L‖ < M)
    {e : Fin n → Euc[n + 1]} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (he_orth : ∀ i, inner ℝ u (e i) = 0)
    (he_on : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (he_eig : ∀ i, L (e i) = μ i • e i) :
    ∃ (E : OrthonormalBasis (Fin (n + 1)) ℝ Euc[n + 1]) (ν_eig : Fin (n + 1) → ℝ),
      Monotone ν_eig ∧
      (∀ i : Fin n, ν_eig i.castSucc = μ i) ∧
      (∀ j : Fin (n + 1), ambientAugOp L u M (E j) = ν_eig j • E j) := by
  let vec : Fin (n + 1) → Euc[n + 1] := Fin.snoc e u
  have hvec_on : Orthonormal ℝ vec := orthonormal_snoc_unit hu he_orth he_on
  let E : OrthonormalBasis (Fin (n + 1)) ℝ Euc[n + 1] := mkOrthonormalBasisFin hvec_on
  let ν_eig : Fin (n + 1) → ℝ := Fin.snoc μ M
  have hμ_le : ∀ i : Fin n, μ i ≤ M := fun i ↦ by
    have hei1 : ‖e i‖ = 1 := by
      have hsq : ‖e i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he_on i i]; simp
      nlinarith [norm_nonneg (e i)]
    have hnorm : |μ i| ≤ ‖L‖ := by
      calc
        |μ i| = ‖μ i • e i‖ := by rw [norm_smul, Real.norm_eq_abs, hei1, mul_one]
        _ = ‖L (e i)‖ := by rw [← he_eig i]
        _ ≤ ‖L‖ * ‖e i‖ := L.le_opNorm (e i)
        _ = ‖L‖ := by rw [hei1, mul_one]
    linarith [le_abs_self (μ i)]
  have hν_mono : Monotone ν_eig := by
    intro a b
    induction a using Fin.lastCases with
    | last =>
      intro hab
      have hb : b = Fin.last n := le_antisymm (Fin.le_last b) hab
      subst hb; exact le_rfl
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        intro _
        simpa [ν_eig] using hμ_le a'
      | cast b' =>
        intro hab
        simpa [ν_eig] using hμ (Fin.castSucc_le_castSucc_iff.mp hab)
  refine ⟨E, ν_eig, hν_mono, fun i ↦ by simp [ν_eig], fun j ↦ ?_⟩
  rw [mkOrthonormalBasisFin_apply]
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [vec, ν_eig, Fin.snoc_last]
    rw [ambientAugOp_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self,
      map_zero, inner_zero_right, zero_smul, sub_zero, zero_add]
  · simp only [vec, ν_eig, Fin.snoc_castSucc]
    rw [ambientAugOp_apply, he_orth i, zero_smul, sub_zero, he_eig i, real_inner_smul_right,
      he_orth i, mul_zero, zero_smul, sub_zero, smul_zero, add_zero]

/-- Every Euclidean `C²` bounded domain `Ω ⊆ ℝ^{n+1}` (`1 ≤ n`) with connected boundary and
normalized mean curvature `H` admits continuous ordered principal curvatures `κ : ℝ^{n+1} → ℝⁿ`
satisfying `HasSpaceFormPrincipalCurvatures .euclidean (n + 1) Ω ν κ` and
`normalizedMeanCurvatureFun n (κ p) = H p` everywhere on `frontier Ω`. -/
theorem exists_hasSpaceFormPrincipalCurvatures_euclidean {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedDomain n Ω) (hconn : IsPreconnected (frontier Ω))
    (hH : HasNormalizedMeanCurvature n Ω ν H) :
    ∃ κ : Euc[n + 1] → Euc[n],
      HasSpaceFormPrincipalCurvatures .euclidean (n + 1) Ω ν κ ∧
      ∀ p ∈ frontier Ω, normalizedMeanCurvatureFun n (κ p) = H p := by
  classical
  have hΩopen : IsC2BoundedOpen n Ω := isC2BoundedOpen_of_isC2BoundedDomain hΩ
  have hH_un : HasMeanCurvature Ω ν (fun x ↦ (n : ℝ) * H x) :=
    (hasNormalizedMeanCurvature_iff n Ω ν H).mp hH
  have hν : IsOutwardUnitNormal Ω ν := hH_un.1
  have hpoint : ∀ p ∈ frontier Ω,
      ∃ (κp : Euc[n]) (U : Set Euc[n + 1]) (φ : Euc[n + 1] → ℝ)
        (N_ext : Euc[n + 1] → Euc[n + 1]),
        κp ∈ orderedTupleSet n ∧ ‖ν p‖ = 1 ∧
        IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 1 N_ext U ∧
        (∀ q : Euc[n + 1], q ∈ U → (q ∈ Ω ↔ φ q < 0) ∧ (q ∈ frontier Ω ↔ φ q = 0)) ∧
        gradient φ p ≠ 0 ∧ ν p = ‖gradient φ p‖⁻¹ • gradient φ p ∧
        (∀ q ∈ frontier Ω, q ∈ U → N_ext q = ν q) ∧
        (∃ e : Fin n → Euc[n + 1],
          (∀ i, inner ℝ (ν p) (e i) = 0) ∧
          (∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) ∧
          (∀ i, fderiv ℝ N_ext p (e i) = κp i • e i)) ∧
        normalizedMeanCurvatureFun n κp = H p := by
    intro p hp
    rcases hν p hp with ⟨hν1, U₀, hU₀, hpU₀, φ, hφcd, hφΩ, hφfr, hg, hνeq⟩
    let W : Set Euc[n + 1] := {y ∈ U₀ | gradient φ y ≠ 0}
    let N_ext : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
    have hgcd : ContDiffOn ℝ 1 (gradient φ) U₀ :=
      (InnerProductSpace.toDual ℝ Euc[n + 1]).symm.contDiff.comp_contDiffOn
        (hφcd.fderiv_of_isOpen hU₀ (by norm_num))
    have hWopen : IsOpen W :=
      hgcd.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton
    have hNcd : ContDiffOn ℝ 1 N_ext W := by
      have hgW : ContDiffOn ℝ 1 (gradient φ) W := hgcd.mono fun _ h ↦ h.1
      exact ((hgW.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).smul hgW
    have hpW : p ∈ W := ⟨hpU₀, hg⟩
    have hag : ∀ q ∈ frontier Ω, q ∈ W → N_ext q = ν q :=
      eqOn_frontier_unitGrad_of_isOutwardUnitNormal hν hU₀ hφcd hφΩ hφfr
    let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν p)ᗮ
    have hmaps : ∀ v : K, fderiv ℝ N_ext p v.1 ∈ K := fun v ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hνeq]
      exact fderiv_unitGrad_inner_self hU₀ hpU₀ hφcd hg v.1
    let S : K →ₗ[ℝ] K :=
      { toFun := fun v ↦ ⟨fderiv ℝ N_ext p v.1, hmaps v⟩
        map_add' := fun v w ↦ Subtype.ext (map_add _ v.1 w.1)
        map_smul' := fun a v ↦ Subtype.ext (map_smul _ a v.1) }
    have hSsym : S.IsSymmetric := fun v w ↦ by
      change inner ℝ (fderiv ℝ N_ext p v.1) w.1 = inner ℝ v.1 (fderiv ℝ N_ext p w.1)
      have hv : inner ℝ (‖gradient φ p‖⁻¹ • gradient φ p) v.1 = 0 := by
        rw [← hνeq, real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2
      have hw : inner ℝ (‖gradient φ p‖⁻¹ • gradient φ p) w.1 = 0 := by
        rw [← hνeq, real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
      exact isSymmetric_unitGrad_on_orth hU₀ hpU₀ hφcd hg hv hw
    obtain ⟨b, μ, hμ_mono, hb_eig⟩ :=
      sorted_eigensystem_of_isSymmetric (finrank_orth_unit' hν1) hSsym
    let κp : Euc[n] := WithLp.toLp 2 μ
    let e : Fin n → Euc[n + 1] := fun i ↦ (b i).1
    have he_orth : ∀ i, inner ℝ (ν p) (e i) = 0 := fun i ↦ by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
    have he_on : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0 := fun i j ↦ by
      simpa [e] using (orthonormal_iff_ite.mp b.orthonormal) i j
    have he_eig : ∀ i, fderiv ℝ N_ext p (e i) = κp i • e i := fun i ↦ by
      simpa [κp, e, S] using congrArg Subtype.val (hb_eig i)
    have htr : (∑ i : Fin n, κp i) = (n : ℝ) * H p := by
      rcases hH_un.2 p hp with ⟨W₂, hW₂, hpW₂, νExt₂, hcd₂, hag₂, hHp⟩
      have hagree : ∀ v : Euc[n + 1], inner ℝ (ν p) v = 0 →
          fderiv ℝ νExt₂ p v = fderiv ℝ N_ext p v := fun v hv ↦
        fderiv_agree_on_orth hν hp hW₂ hpW₂ hcd₂ (fun q hq hqW₂ ↦ hag₂ q ⟨hqW₂, hq⟩)
          hWopen hpW hNcd hag hv
      let vec : Fin (n + 1) → Euc[n + 1] := Fin.snoc e (ν p)
      have hvec_on : Orthonormal ℝ vec := orthonormal_snoc_unit hν1 he_orth he_on
      let E : OrthonormalBasis (Fin (n + 1)) ℝ Euc[n + 1] := mkOrthonormalBasisFin hvec_on
      let L := fderiv ℝ νExt₂ p
      have htrace_eq : ∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i] =
          ∑ j : Fin (n + 1), inner ℝ (L (E j)) (E j) := by
        have hsum_e : ∀ w : Euc[n + 1], ∑ i : Fin (n + 1), inner ℝ w e[i] • e[i] = w :=
          fun w ↦ by ext k; simp [EuclideanSpace.inner_single_right, Pi.single_apply]
        calc
          ∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i]
              = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                  inner ℝ (L (inner ℝ (E j) e[i] • e[i])) (E j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                calc
                  inner ℝ (L e[i]) e[i]
                      = inner ℝ (L e[i]) (∑ j : Fin (n + 1), inner ℝ (E j) e[i] • E j) := by
                        rw [E.sum_repr' e[i]]
                  _ = ∑ j : Fin (n + 1), inner ℝ (L (inner ℝ (E j) e[i] • e[i])) (E j) := by
                        rw [inner_sum]
                        refine Finset.sum_congr rfl fun j _ ↦ ?_
                        rw [real_inner_smul_right, map_smul, real_inner_smul_left]
          _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
                inner ℝ (L (inner ℝ (E j) e[i] • e[i])) (E j) := Finset.sum_comm
          _ = ∑ j : Fin (n + 1), inner ℝ (L (E j)) (E j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← sum_inner, ← map_sum]
                congr 1
                have h1 : ∑ i : Fin (n + 1), inner ℝ (E j) e[i] • e[i] = E j := hsum_e (E j)
                rw [h1]
      have hHp' : (n : ℝ) * H p =
          (∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i]) - inner ℝ (L (ν p)) (ν p) := hHp
      rw [hHp', htrace_eq, Fin.sum_univ_castSucc]
      simp only [E, mkOrthonormalBasisFin_apply, vec, Fin.snoc_last, Fin.snoc_castSucc,
        add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show L (e i) = fderiv ℝ N_ext p (e i) from hagree (e i) (he_orth i), he_eig i,
        real_inner_smul_left, he_on i i]
      simp
    have hH_eq : normalizedMeanCurvatureFun n κp = H p := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [normalizedMeanCurvatureFun_def, htr, mul_div_cancel_left₀ _ hn0]
    exact ⟨κp, W, φ, N_ext, mem_orderedTupleSet_iff.mpr hμ_mono, hν1, hWopen, hpW,
      hφcd.mono fun _ h ↦ h.1, hNcd, fun q hq ↦ ⟨hφΩ q hq.1, hφfr q hq.1⟩, hg, hνeq, hag,
      ⟨e, he_orth, he_on, he_eig⟩, hH_eq⟩
  choose κ' U φ N_ext hκord hν1 hU hpU hφcd hNcd hφset hg hνeq hag heig hHeq using hpoint
  let κ : Euc[n + 1] → Euc[n] := fun p ↦ if hp : p ∈ frontier Ω then κ' p hp else 0
  have hκ_cont : ContinuousOn κ (frontier Ω) := by
    intro p hp
    let W := U p hp
    let N₀ := N_ext p hp
    let M : ℝ := ‖fderiv ℝ N₀ p‖ + 2
    have hWopen : IsOpen W := hU p hp
    have hpW : p ∈ W := hpU p hp
    have hN₀cd : ContDiffOn ℝ 1 N₀ W := hNcd p hp
    have hfd_cont : ContinuousOn (fderiv ℝ N₀) W :=
      hN₀cd.continuousOn_fderiv_of_isOpen hWopen le_rfl
    have hN₀_cont : ContinuousOn N₀ W := hN₀cd.continuousOn
    let B : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1] :=
      fun y ↦ ambientAugOp (fderiv ℝ N₀ y) (N₀ y) M
    have hB_cont : ContinuousOn B W := continuousOn_ambientAugOp M hfd_cont hN₀_cont
    have hB_at : ContinuousAt B p := hB_cont.continuousAt (hWopen.mem_nhds hpW)
    have hfd_at : ContinuousAt (fderiv ℝ N₀) p := hfd_cont.continuousAt (hWopen.mem_nhds hpW)
    have hV_mem : {y | ‖fderiv ℝ N₀ y‖ < M} ∈ 𝓝 p :=
      hfd_at.norm.preimage_mem_nhds (Iio_mem_nhds (by dsimp [M]; linarith))
    have hB_eig : ∀ q (hq : q ∈ frontier Ω), q ∈ W → ‖fderiv ℝ N₀ q‖ < M →
        ∃ (E : OrthonormalBasis (Fin (n + 1)) ℝ Euc[n + 1]) (μ : Fin (n + 1) → ℝ),
          Monotone μ ∧ (∀ i : Fin n, μ i.castSucc = κ q i) ∧
          ∀ j, B q (E j) = μ j • E j := fun q hq hqW hqM ↦ by
      rcases heig q hq with ⟨e, he_orth, he_on, he_eig⟩
      have hN₀q : N₀ q = ν q := hag p hp q hq hqW
      have he_eig' : ∀ i, fderiv ℝ N₀ q (e i) = κ q i • e i := fun i ↦ by
        rw [fderiv_agree_on_orth hν hq hWopen hqW hN₀cd (hag p hp)
          (hU q hq) (hpU q hq) (hNcd q hq) (hag q hq) (he_orth i), he_eig i]
        simp [κ, hq]
      have hκq_mono : Monotone (fun i : Fin n ↦ κ q i) := by
        simpa [κ, hq] using mem_orderedTupleSet_iff.mp (hκord q hq)
      have hnu1 : ‖N₀ q‖ = 1 := hN₀q ▸ hν1 q hq
      have he_orth' : ∀ i, inner ℝ (N₀ q) (e i) = 0 := fun i ↦ hN₀q ▸ he_orth i
      exact build_augmented_eigenbasis hnu1 hqM hκq_mono he_orth' he_on he_eig'
    obtain ⟨Ep, μp, hμp_mono, hμp_eq, hEp_eig⟩ :=
      hB_eig p hp hpW (by dsimp [M]; linarith)
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hB_ev : ∀ᶠ q in 𝓝 p, ‖B q - B p‖ < ε / (n + 1 : ℝ) := by
      have hε' : 0 < ε / (n + 1 : ℝ) := div_pos hε (by positivity)
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hB_at.tendsto (ε / (n + 1 : ℝ)) hε'
    filter_upwards [nhdsWithin_le_nhds (hWopen.mem_nhds hpW),
      nhdsWithin_le_nhds hV_mem, nhdsWithin_le_nhds hB_ev, self_mem_nhdsWithin]
      with q hqW hqV hqB hqfr
    obtain ⟨Eq, μq, hμq_mono, hμq_eq, hEq_eig⟩ := hB_eig q hqfr hqW hqV
    have hcoord : ∀ i : Fin n, |κ q i - κ p i| ≤ ‖B q - B p‖ := fun i ↦ by
      rw [← hμq_eq i, ← hμp_eq i]
      exact abs_weyl_bound (finrank_euclideanSpace_fin (n := n + 1)) hμq_mono hμp_mono
        hEq_eig hEp_eig i.castSucc
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq_le : ∑ i : Fin n, ‖(κ q - κ p) i‖ ^ 2 ≤ (n : ℝ) * ‖B q - B p‖ ^ 2 := by
      calc
        ∑ i : Fin n, ‖(κ q - κ p) i‖ ^ 2
            ≤ ∑ _i : Fin n, ‖B q - B p‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (n : ℝ) * ‖B q - B p‖ ^ 2 := by simp
    have hsqrt_le : Real.sqrt (∑ i : Fin n, ‖(κ q - κ p) i‖ ^ 2) ≤
        Real.sqrt (n : ℝ) * ‖B q - B p‖ := by
      calc
        Real.sqrt (∑ i : Fin n, ‖(κ q - κ p) i‖ ^ 2)
            ≤ Real.sqrt ((n : ℝ) * ‖B q - B p‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (n : ℝ) * Real.sqrt (‖B q - B p‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
        _ = Real.sqrt (n : ℝ) * ‖B q - B p‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    have hsn_le : Real.sqrt (n : ℝ) ≤ (n + 1 : ℝ) := by
      have h1 : (n : ℝ) ≤ ((n + 1 : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        Real.sqrt (n : ℝ) ≤ Real.sqrt (((n + 1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (n + 1 : ℝ) := Real.sqrt_sq (by positivity)
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc
      Real.sqrt (∑ i : Fin n, ‖(κ q - κ p) i‖ ^ 2)
          ≤ Real.sqrt (n : ℝ) * ‖B q - B p‖ := hsqrt_le
      _ ≤ (n + 1 : ℝ) * ‖B q - B p‖ := mul_le_mul_of_nonneg_right hsn_le (norm_nonneg _)
      _ < (n + 1 : ℝ) * (ε / (n + 1 : ℝ)) := mul_lt_mul_of_pos_left hqB hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  refine ⟨κ, ?_, fun p hp ↦ by simpa [κ, hp] using hHeq p hp⟩
  refine (hasSpaceFormPrincipalCurvatures_iff .euclidean (n + 1) Ω ν κ).mpr ?_
  refine ⟨hΩopen.1, hΩopen.2.2.1, hΩopen.2.1, hΩopen.2.1.isCompact_closure,
    hΩ.2.2.2.1, hconn, hΩopen.measure_frontier_lt_top, hκ_cont, fun p hp ↦ ?_⟩
  have hκp : κ p = κ' p hp := by
    change (if h : (p : Euc[n + 1]) ∈ frontier Ω then κ' p h else 0) = κ' p hp
    exact dite_eq_left_of_eq_true (eq_true (hp : (p : Euc[n + 1]) ∈ frontier Ω))
  refine ⟨hκp.symm ▸ hκord p hp, trivial, hν1 p hp,
    U p hp, φ p hp, N_ext p hp, hU p hp, hpU p hp, hφcd p hp, hNcd p hp, hφset p hp,
    hg p hp, hνeq p hp, hag p hp, ?_⟩
  rcases heig p hp with ⟨e, he_orth, he_on, he_eig⟩
  exact ⟨e, fun i ↦ ⟨trivial, he_orth i⟩, he_on, fun i ↦ by
    change fderiv ℝ (N_ext p hp) p (e i) = κ p i • e i
    rw [hκp]
    exact he_eig i⟩

end EuclideanPrincipalCurvatures

end PaperLib.HypersurfaceRigidity
