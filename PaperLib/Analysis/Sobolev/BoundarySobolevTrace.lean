/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoundarySobolevHalf
public import PaperLib.Analysis.Sobolev.HigherOrderTrace

import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
import PaperLib.Analysis.EllipticBoundarySystems.HalfSpaceTrace
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Order Fractional Boundary Traces on Smooth Bounded Domains

Higher-order Dirichlet and normal-derivative trace theorems mapping `W^{k+1,2}(Ω; ℂ)` and
`W^{m+2,2}(Ω; ℂ)` boundedly into the boundary fractional Sobolev spaces
`H^{k+1/2}(∂Ω; ℂ)` and `H^{m+1/2}(∂Ω; ℂ)` (Agranovich Theorems 5.1.7 and 5.1.9) on any smooth
bounded Euclidean domain `Ω ⊆ ℝ^d` (`d ≥ 2`), together with a non-vacuity witness on the unit
ball `B(0, 1) ⊂ ℝ³`, proved strictly under standard Lean axioms.

## Main declarations

* Higher-order fractional trace theorems (Agranovich Theorems 5.1.7 and 5.1.9):
  `ComplexSobolev.boundaryTraceRealL_mem_boundarySobolevHalfWith`,
  `ComplexSobolev.exists_boundarySobolevHalfNormWith_boundaryTraceRealL_le`,
  `ComplexSobolev.boundaryTraceComplexL_mem_boundarySobolevHalfWith`,
  `ComplexSobolev.exists_boundarySobolevHalfNormWith_boundaryTraceComplexL_le`,
  `ComplexSobolev.boundaryTraceComplexL_mem_boundarySobolevHalf`,
  `ComplexSobolev.exists_boundarySobolevHalfNorm_boundaryTraceComplexL_le`,
  `ComplexSobolev.normalDerivTraceComplexL_mem_boundarySobolevHalfWith`,
  `ComplexSobolev.exists_boundarySobolevHalfNormWith_normalDerivTraceComplexL_le`,
  `ComplexSobolev.normalDerivTraceComplexL_mem_boundarySobolevHalf`,
  `ComplexSobolev.exists_boundarySobolevHalfNorm_normalDerivTraceComplexL_le`.
* Non-vacuity witness on `B(0, 1) ⊂ ℝ³`:
  `ComplexSobolev.exists_nonzero_boundarySobolevHalf_unitBall3`.
-/

public section

noncomputable section

namespace ComplexSobolev

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private lemma ae_of_ae_restrict_top {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂(μ.restrict (⊤ : Opens E)), p x) :
    ∀ᵐ x ∂μ, p x := by
  have h' : (μ.restrict (⊤ : Opens E)) {x | ¬ p x} = 0 := ae_iff.mp h
  rw [Opens.coe_top, Measure.restrict_univ] at h'
  exact ae_iff.mpr h'

private def localEuclidShear {d : ℕ} (hd : 2 ≤ d) (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let S := TauCeti.PDE.euclidSplitEquiv hd
  S.symm (WithLp.toLp 2 ((WithLp.ofLp (S x)).1 + g (WithLp.ofLp (S x)).2, (WithLp.ofLp (S x)).2))

private def localFlattenFwd {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  e.symm (TauCeti.PDE.euclidSplitEquiv hd (localEuclidShear hd g x))

private def localFlattenInv {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  localEuclidShear hd (fun y ↦ -g y) ((TauCeti.PDE.euclidSplitEquiv hd).symm (e x))

private lemma localFlattenInv_localFlattenFwd {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localFlattenInv hd e g (localFlattenFwd hd e g x) = x := by
  simp only [localFlattenInv, localFlattenFwd, localEuclidShear, e.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    add_neg_cancel_right, Prod.mk.eta, WithLp.toLp_ofLp]

private lemma localFlattenFwd_localFlattenInv {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localFlattenFwd hd e g (localFlattenInv hd e g x) = x := by
  simp only [localFlattenInv, localFlattenFwd, localEuclidShear,
    LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, neg_add_cancel_right, Prod.mk.eta,
    WithLp.toLp_ofLp, e.symm_apply_apply]

private lemma localFlattenInv_coord_zero {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localFlattenInv hd e g x ⟨0, by omega⟩ = (WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2 := by
  rw [← TauCeti.PDE.euclidSplitEquiv_fst hd]
  simp only [localFlattenInv, localEuclidShear,
    LinearIsometryEquiv.apply_symm_apply, sub_eq_add_neg]
  rfl

private lemma localFlattenFwd_emb_eq_chartMap {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) (y' : EuclideanSpace ℝ (Fin (d - 1))) :
    localFlattenFwd hd (A.coord i) (A.graph i)
        ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y'))) =
      chartMap A i y' := by
  rw [chartMap_def, localFlattenFwd, localEuclidShear,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [zero_add]
    exact (TauCeti.normalGraphEmbedding_fst (A.graph i) y').symm
  · exact (TauCeti.normalGraphEmbedding_snd (A.graph i) y').symm

private lemma localAbsDet_linearIsometryEquiv {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    |LinearMap.det (Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := LinearMap.toMatrix b b (Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hMtM : M.transpose * M = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin d, M k r * M k s = ⟪Q (b r), Q (b s)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, mul_comm]
    have hbij : ⟪Q (b r), Q (b s)⟫_ℝ = ⟪b r, b s⟫_ℝ := Q.inner_map_map _ _
    have hb : ⟪b r, b s⟫_ℝ = if r = s then 1 else 0 := by
      have horth := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
      simpa [b, OrthonormalBasis.coe_toBasis, eq_comm] using orthonormal_iff_ite.mp horth r s
    simpa only [Matrix.transpose_apply] using hinner.trans (hbij.trans hb)
  have hdet2 : M.det * M.det = 1 := by
    have h := congrArg Matrix.det hMtM
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [← LinearMap.det_toMatrix b]
  have hsq : |M.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, sq, hdet2, one_pow]
  nlinarith [abs_nonneg M.det]

private lemma localEuclidShear_eq_add {d : ℕ} (hd : 2 ≤ d)
    (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localEuclidShear hd g x =
      x + g ((WithLp.ofLp (TauCeti.PDE.euclidSplitEquiv hd x)).2) •
        EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) := by
  let S := TauCeti.PDE.euclidSplitEquiv hd
  apply S.injective; rw [map_add, map_smul]
  have he0 : S (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) =
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
    apply WithLp.ofLp_injective 2; refine Prod.ext (by simp [S]) ?_; ext j
    have hne : (⟨j.val + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ :=
      fun h ↦ Nat.succ_ne_zero j.val (congrArg Fin.val h)
    simp [S, hne]
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_ <;> simp [localEuclidShear, S, he0]

private lemma localContDiff_and_det_euclidShear {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ContDiff ℝ ∞ (localEuclidShear hd g) ∧
    (∀ x, LinearMap.det ((fderiv ℝ (localEuclidShear hd g) x :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1) ∧
    (∀ m : ℕ, ∃ L : ℝ, ∀ j, 1 ≤ j → j ≤ m →
      ∀ x, ‖iteratedFDeriv ℝ j (localEuclidShear hd g) x‖ ≤ L) := by
  let S := TauCeti.PDE.euclidSplitEquiv hd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp S.toContinuousLinearMap
  have hrew : localEuclidShear hd g = fun x ↦ x + g (pr x) • e₀ :=
    funext fun x ↦ localEuclidShear_eq_add hd g x
  have hpart_cd : ContDiff ℝ ∞ (fun x ↦ g (pr x) • e₀) :=
    (hg.comp pr.contDiff).smul contDiff_const
  have hcd : ContDiff ℝ ∞ (localEuclidShear hd g) := hrew ▸ contDiff_id.add hpart_cd
  have hdet : ∀ x, LinearMap.det ((fderiv ℝ (localEuclidShear hd g) x :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
    intro x
    have hfd : HasFDerivAt (localEuclidShear hd g)
        (ContinuousLinearMap.id ℝ _ + ((fderiv ℝ g (pr x)).comp pr).smulRight e₀) x := by
      rw [hrew]
      exact (hasFDerivAt_id x).add
        ((((hg.differentiable (by simp) (pr x)).hasFDerivAt).comp x pr.hasFDerivAt).smul_const e₀)
    rw [hfd.fderiv]
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b]
    let M := LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ _ +
      ((fderiv ℝ g (pr x)).comp pr).smulRight e₀ :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    have hpr0 : pr (b ⟨0, by omega⟩) = 0 := by
      ext j
      have hne : (⟨j.val + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ :=
        fun h ↦ Nat.succ_ne_zero j.val (congrArg Fin.val h)
      simp [pr, S, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, hne]
    have hM_entry : ∀ r s : Fin d,
        M r s = (if r = s then (1 : ℝ) else 0) +
          (fderiv ℝ g (pr x) (pr (b s))) * (if r = ⟨0, by omega⟩ then (1 : ℝ) else 0) := by
      intro r s
      dsimp only [M]; rw [LinearMap.toMatrix_apply]
      have hrepr : ∀ v : EuclideanSpace ℝ (Fin d), b.repr v r = v r := fun v ↦ by
        simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rw [hrepr]
      change (b s + (fderiv ℝ g (pr x) (pr (b s))) • e₀) r = _
      simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, e₀, PiLp.single_apply]
    have htri : M.BlockTriangular id := fun r s hrs ↦ by
      have hrs' : s.val < r.val := hrs
      have hr0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
        have hval : r.val = 0 := congrArg Fin.val h; omega
      have hne : r ≠ s := Fin.ne_of_gt hrs'
      rw [hM_entry r s]; simp [hr0, hne]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rw [hM_entry r r]
    by_cases hr0 : r = ⟨0, by omega⟩
    · rw [hr0, hpr0]; simp
    · simp [hr0]
  have hbound : ∀ m : ℕ, ∃ L : ℝ, ∀ j, 1 ≤ j → j ≤ m →
      ∀ x, ‖iteratedFDeriv ℝ j (localEuclidShear hd g) x‖ ≤ L := by
    intro m
    have hbdd_i : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧
        ∀ x, ‖iteratedFDeriv ℝ j (fun y ↦ g (pr y) • e₀) x‖ ≤ Bj := by
      intro j
      obtain ⟨Bg, hBg⟩ := (hg.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
        (hg_cs.iteratedFDeriv j)
      refine ⟨max Bg 0 * ‖pr‖ ^ j * ‖e₀‖, by positivity, fun x ↦ ?_⟩
      let smL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
      have hcd_gp : ContDiffAt ℝ (j : ℕ∞ω) (g ∘ ⇑pr) x :=
        (hg.comp pr.contDiff).contDiffAt.of_le (by simp)
      have h1 := smL.norm_iteratedFDeriv_comp_left hcd_gp le_rfl
      have h2 := pr.iteratedFDeriv_comp_right (hg.of_le (by simp)) x (le_refl (j : ℕ∞ω))
      have h3 := (iteratedFDeriv ℝ j g (pr x)).norm_compContinuousLinearMap_le (fun _ ↦ pr)
      have hsm_norm : ‖smL‖ ≤ ‖e₀‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e₀)
        fun r ↦ by simp [smL, norm_smul, mul_comm]
      have hgp : ‖iteratedFDeriv ℝ j (g ∘ pr) x‖ ≤ max Bg 0 * ‖pr‖ ^ j := by
        rw [h2]
        refine ((by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h3) :
          _ ≤ ‖iteratedFDeriv ℝ j g (pr x)‖ * ‖pr‖ ^ j).trans ?_
        exact mul_le_mul_of_nonneg_right ((hBg _).trans (le_max_left _ _)) (by positivity)
      calc
        ‖iteratedFDeriv ℝ j (smL ∘ (g ∘ pr)) x‖
            ≤ ‖smL‖ * ‖iteratedFDeriv ℝ j (g ∘ pr) x‖ := h1
        _ ≤ ‖e₀‖ * (max Bg 0 * ‖pr‖ ^ j) := mul_le_mul hsm_norm hgp (norm_nonneg _) (norm_nonneg e₀)
        _ = max Bg 0 * ‖pr‖ ^ j * ‖e₀‖ := by ring
    choose Bj hBj_nn hBj using hbdd_i
    refine ⟨1 + ∑ j ∈ Finset.range (m + 1), Bj j, fun j hj hjm x ↦ ?_⟩
    have hadd_fn : localEuclidShear hd g =
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) +
          (fun y ↦ g (pr y) • e₀) := hrew
    rw [hadd_fn, iteratedFDeriv_add_apply (contDiff_id (n := (j : WithTop ℕ∞))).contDiffAt
      (hpart_cd.contDiffAt.of_le (by simp))]
    have hid_le :
        ‖iteratedFDeriv ℝ j (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖ ≤ 1 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          fun _ ↦ ContinuousLinearMap.id ℝ _ := funext fun _ ↦ fderiv_fun_id
      rcases r with _ | r
      · simpa [hfd] using ContinuousLinearMap.norm_id_le
      · rw [hfd, iteratedFDeriv_const_of_ne r.succ_ne_zero]; simp
    exact (norm_add_le _ _).trans (add_le_add hid_le ((hBj j x).trans
      (Finset.single_le_sum (fun s _ ↦ hBj_nn s) (Finset.mem_range.mpr (by omega)))))
  exact ⟨hcd, hdet, hbound⟩

private lemma localAffineIso_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ᵃⁱ[ℝ] F) : ContDiff ℝ ∞ e := by
  have h : (e : E → F) = fun x ↦ e.linearIsometryEquiv x + e 0 := funext fun x ↦ by
    have hm := e.map_vadd (0 : E) x; rw [vadd_eq_add, add_zero, vadd_eq_add] at hm; exact hm
  exact h ▸ e.linearIsometryEquiv.contDiff.add contDiff_const

private lemma contDiff_localFlattenFwd {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    {g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ContDiff ℝ ∞ (localFlattenFwd hd e g) :=
  (localAffineIso_contDiff e.symm).comp
    ((TauCeti.PDE.euclidSplitEquiv hd).contDiff.comp
      (localContDiff_and_det_euclidShear hd hg hg_cs).1)

private lemma contDiff_localFlattenInv {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    {g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ContDiff ℝ ∞ (localFlattenInv hd e g) :=
  (localContDiff_and_det_euclidShear hd hg.neg hg_cs.neg).1.comp
    ((TauCeti.PDE.euclidSplitEquiv hd).symm.contDiff.comp (localAffineIso_contDiff e))

private lemma isChangeOfVariables_localFlattenFwd {d : ℕ} (hd : 2 ≤ d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    {g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (m : ℕ) :
    ∃ L : ℝ, ∀ (U V : Opens (EuclideanSpace ℝ (Fin d))),
      MapsTo (localFlattenFwd hd e g) U V →
      TauCeti.Wkp.IsChangeOfVariables m U V (localFlattenFwd hd e g) L 1 := by
  obtain ⟨hcd_s, hdet_s, hbdd_s⟩ := localContDiff_and_det_euclidShear hd hg hg_cs
  obtain ⟨L, hL⟩ := hbdd_s m
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (TauCeti.PDE.euclidSplitEquiv hd).trans e.linearIsometryEquiv.symm
  have hrew : localFlattenFwd hd e g = fun x ↦ e.symm 0 + Q (localEuclidShear hd g x) := by
    ext x
    have hm := e.symm.map_vadd 0 (TauCeti.PDE.euclidSplitEquiv hd (localEuclidShear hd g x))
    rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at hm
    change (e.symm (TauCeti.PDE.euclidSplitEquiv hd (localEuclidShear hd g x))) _ = _
    rw [hm]; rfl
  have hcd : ContDiff ℝ ∞ (localFlattenFwd hd e g) := contDiff_localFlattenFwd hd e hg hg_cs
  refine ⟨L, fun U V hmaps ↦
    { contDiffOn := (hcd.of_le (by simp)).contDiffOn
      differentiableOn := (hcd.differentiable (by simp)).differentiableOn
      injOn := fun x _ y _ hxy ↦ by
        have := congrArg (localFlattenInv hd e g) hxy
        rwa [localFlattenInv_localFlattenFwd, localFlattenInv_localFlattenFwd] at this
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun j hj hjm x _ ↦ by
        have hadd_fn : localFlattenFwd hd e g =
            (fun _ ↦ e.symm 0) + (⇑Q ∘ localEuclidShear hd g) := hrew
        rw [hadd_fn, iteratedFDeriv_add_apply (contDiff_const (n := (j : WithTop ℕ∞))).contDiffAt
          ((Q.contDiff.comp hcd_s).contDiffAt.of_le (by simp)),
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add,
          Q.norm_iteratedFDeriv_comp_left]
        exact hL j hj hjm x
      pos := one_pos
      le_abs_det := fun x _ ↦ ?_ }⟩
  have hfd : HasFDerivAt (localFlattenFwd hd e g)
      (Q.toContinuousLinearMap.comp (fderiv ℝ (localEuclidShear hd g) x)) x :=
    hrew ▸ (Q.hasFDerivAt.comp x
      (hcd_s.differentiable (by simp) x).hasFDerivAt).const_add (e.symm 0)
  rw [hfd.fderiv]
  change 1 ≤ |LinearMap.det ((Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
    ((fderiv ℝ (localEuclidShear hd g) x : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))|
  rw [LinearMap.det_comp, abs_mul, localAbsDet_linearIsometryEquiv Q, hdet_s x, abs_one, mul_one]

private def flattenHomeo {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := localFlattenInv hd (A.coord i) (A.graph i)
  invFun := localFlattenFwd hd (A.coord i) (A.graph i)
  left_inv := localFlattenFwd_localFlattenInv hd (A.coord i) (A.graph i)
  right_inv := localFlattenInv_localFlattenFwd hd (A.coord i) (A.graph i)
  continuous_toFun := (contDiff_localFlattenInv hd (A.coord i) (A.graph_contDiff i)
    (A.graph_compactSupport i)).continuous
  continuous_invFun := (contDiff_localFlattenFwd hd (A.coord i) (A.graph_contDiff i)
    (A.graph_compactSupport i)).continuous

private abbrev halfSpaceModel (d : ℕ) (_hd : 2 ≤ d) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0

private def halfSpaceEuclid (d : ℕ) (hd : 2 ≤ d) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨(TauCeti.PDE.euclidSplitEquiv hd).symm '' (halfSpaceModel d hd : Set _),
    (TauCeti.PDE.euclidSplitEquiv hd).symm.toHomeomorph.isOpenMap _ (halfSpaceModel d hd).isOpen⟩

private lemma halfSpaceEuclid_eq_preimage (d : ℕ) (hd : 2 ≤ d) :
    (halfSpaceEuclid d hd : Set (EuclideanSpace ℝ (Fin d))) =
      TauCeti.PDE.euclidSplitEquiv hd ⁻¹' (halfSpaceModel d hd : Set _) := by
  ext x
  change x ∈ (TauCeti.PDE.euclidSplitEquiv hd).symm '' _ ↔ _
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx, mem_preimage, LinearIsometryEquiv.apply_symm_apply]; exact hy,
    fun hx ↦ ⟨TauCeti.PDE.euclidSplitEquiv hd x, hx,
      LinearIsometryEquiv.symm_apply_apply _ _⟩⟩

private lemma mem_halfSpaceEuclid_iff {d : ℕ} (hd : 2 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ (halfSpaceEuclid d hd : Set (EuclideanSpace ℝ (Fin d))) ↔ 0 < z ⟨0, by omega⟩ := by
  rw [halfSpaceEuclid_eq_preimage, mem_preimage, SetLike.mem_coe]
  rw [TauCeti.mem_normalHalfSpace, ← TauCeti.PDE.euclidSplitEquiv_fst hd z]

private def chartCylOpen {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨(A.coord i).symm '' TauCeti.normalCylinder (A.a i) (A.b i),
    (A.coord i).symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder (A.a i) (A.b i))⟩

private def flatChartOpen {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨flattenHomeo hd A i '' (chartCylOpen A i : Set (EuclideanSpace ℝ (Fin d))),
    (flattenHomeo hd A i).isOpenMap _ (chartCylOpen A i).isOpen⟩

private lemma mapsTo_flattenFwd_flatChart {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) :
    MapsTo (localFlattenFwd hd (A.coord i) (A.graph i))
      ((halfSpaceEuclid d hd ⊓ flatChartOpen A i : Opens _) : Set _)
      ((Ω ⊓ chartCylOpen A i : Opens _) : Set _) := by
  rintro z ⟨hzH, ⟨x, ⟨w, hw_nc, hwx⟩, rfl⟩⟩
  change localFlattenFwd hd (A.coord i) (A.graph i)
    (localFlattenInv hd (A.coord i) (A.graph i) x) ∈ _
  rw [localFlattenFwd_localFlattenInv]
  refine ⟨?_, ⟨w, hw_nc, hwx⟩⟩
  rw [← hwx]
  refine (A.mem_domain_iff i w hw_nc).mpr ?_
  have hz_pos : 0 < (localFlattenInv hd (A.coord i) (A.graph i) x) ⟨0, by omega⟩ :=
    (mem_halfSpaceEuclid_iff hd _).mp hzH
  rw [localFlattenInv_coord_zero hd (A.coord i) (A.graph i) x, ← hwx,
    AffineIsometryEquiv.apply_symm_apply] at hz_pos
  exact sub_pos.mp hz_pos

private lemma norm_sq_le_of_value_ae_eq_indicator {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {u : TauCeti.Wkp volume U 2 k} {w : TauCeti.Wkp volume V 2 k}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (hKV : (V : Set _) ∩ K ⊆ U)
    (hu : ∀ᵐ x ∂volume.restrict U, x ∉ K → TauCeti.Wkp.value k u x = 0)
    (hw : (TauCeti.Wkp.value k w : _ → ℝ) =ᵐ[volume.restrict V]
      (U : Set _).indicator (TauCeti.Wkp.value k u)) : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  induction k with
  | zero =>
    have hw_norm : ‖w‖ ≤ ‖u‖ := by
      rw [← congrArg norm (TauCeti.Wkp.value_zero w), ← congrArg norm (TauCeti.Wkp.value_zero u),
        Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_congr_ae hw]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
        (eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet)
    exact pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
  | succ k ih =>
    have hlow := ih
      (by filter_upwards [hu] with x hx hnx
          rw [TauCeti.Wkp.value_succ] at hx; exact hx hnx)
      (by filter_upwards [hw] with x hx
          rwa [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_succ] at hx)
    have hgrad_norm : ‖TauCeti.Wkp.iteratedGradient k w‖ ≤ ‖TauCeti.Wkp.iteratedGradient k u‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_congr_ae
        (TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed hK hKV k hu hw)]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
        (eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet)
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k w,
      TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u]
    exact add_le_add hlow (pow_le_pow_left₀ (norm_nonneg _) hgrad_norm 2)

private lemma exists_chartFlattenLift (d : ℕ) (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) (k : ℕ) :
    ∃ (C : ℝ) (T : TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ]
        TauCeti.Wkp volume (halfSpaceEuclid d hd) 2 (k + 1)),
      0 < C ∧ (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧
        ∀ u : TauCeti.Wkp volume Ω 2 (k + 1),
          (TauCeti.Wkp.value (k + 1) (T u) : _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)]
            fun z ↦ (Ω : Set _).indicator
              (fun x ↦ A.ζ i x * TauCeti.Wkp.value (k + 1) u x)
              (localFlattenFwd hd (A.coord i) (A.graph i) z) := by
  let U := chartCylOpen A i
  let Uhat := flatChartOpen A i
  let H := halfSpaceEuclid d hd
  let V : Opens (EuclideanSpace ℝ (Fin d)) := Ω ⊓ U
  let W : Opens (EuclideanSpace ℝ (Fin d)) := H ⊓ Uhat
  let Φ := localFlattenFwd hd (A.coord i) (A.graph i)
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (A.ζ i)
  have hK : IsClosed K := isClosed_tsupport _
  have hKU : K ⊆ (U : Set _) := A.ζ_tsupport i
  have hKV : (V : Set _) ∩ K ⊆ (Ω : Set _) := fun _ hx ↦ hx.1.1
  let hHomeo := flattenHomeo hd A i
  let Kflat : Set (EuclideanSpace ℝ (Fin d)) := hHomeo '' K
  have hKflat : IsClosed Kflat := hHomeo.isClosedEmbedding.isClosed_iff_image_isClosed.mp hK
  have hΦ_cont : Continuous Φ :=
    (contDiff_localFlattenFwd hd (A.coord i) (A.graph_contDiff i)
      (A.graph_compactSupport i)).continuous
  have hKflatW : (H : Set _) ∩ Kflat ⊆ (W : Set _) := by
    rintro z ⟨hzH, ⟨x, hxK, rfl⟩⟩
    exact ⟨hzH, ⟨x, hKU hxK, rfl⟩⟩
  let smL : TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ] TauCeti.Wkp volume Ω 2 (k + 1) :=
    TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) (k + 1)
      (A.ζ_contDiff i).contDiffOn
  obtain ⟨L, hcov⟩ := isChangeOfVariables_localFlattenFwd hd (A.coord i)
    (A.graph_contDiff i) (A.graph_compactSupport i) (k + 1)
  have hchg : TauCeti.Wkp.IsChangeOfVariables (k + 1) W V Φ L 1 :=
    hcov W V (mapsTo_flattenFwd_flatChart A i)
  let compOp : TauCeti.Wkp volume V 2 (k + 1) →L[ℝ] TauCeti.Wkp volume W 2 (k + 1) :=
    TauCeti.Wkp.compL hchg ENNReal.ofNat_ne_top
  have h_step (u : TauCeti.Wkp volume Ω 2 (k + 1)) :
      ∃ w : TauCeti.Wkp volume H 2 (k + 1),
        (TauCeti.Wkp.value (k + 1) w : _ → ℝ) =ᵐ[volume.restrict H]
          (fun z ↦ (Ω : Set _).indicator (fun x ↦ A.ζ i x * TauCeti.Wkp.value (k + 1) u x) (Φ z))
          ∧ ‖w‖ ≤ (TauCeti.Wkp.compLBound 2 (k + 1) L 1 * ‖smL‖) * ‖u‖ := by
    let u1 := smL u
    have hu1_ae : (TauCeti.Wkp.value (k + 1) u1 : _ → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ A.ζ i x * TauCeti.Wkp.value (k + 1) u x :=
      TauCeti.Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _)
        (k + 1) (A.ζ_contDiff i).contDiffOn u
    have hu1_zero : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → TauCeti.Wkp.value (k + 1) u1 x = 0 := by
      filter_upwards [hu1_ae] with x hx hnx; rw [hx, image_eq_zero_of_notMem_tsupport hnx, zero_mul]
    obtain ⟨u2, hu2_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed (V := V)
      hK hKV (k + 1) u1 hu1_zero
    have hu2_norm : ‖u2‖ ≤ ‖u1‖ :=
      le_of_sq_le_sq (norm_sq_le_of_value_ae_eq_indicator hK hKV hu1_zero hu2_ae) (norm_nonneg _)
    let u3 : TauCeti.Wkp volume W 2 (k + 1) := compOp u2
    have hu3_ae : (TauCeti.Wkp.value (k + 1) u3 : _ → ℝ) =ᵐ[volume.restrict W]
        fun z ↦ (Ω : Set _).indicator (TauCeti.Wkp.value (k + 1) u1) (Φ z) :=
      (TauCeti.Wkp.value_compL_ae hchg ENNReal.ofNat_ne_top u2).trans (hchg.ae_comp hu2_ae)
    have hu3_zero : ∀ᵐ z ∂volume.restrict W, z ∉ Kflat → TauCeti.Wkp.value (k + 1) u3 z = 0 := by
      have hu1_zero_comp := hchg.ae_comp (show ∀ᵐ y ∂volume.restrict V,
          y ∉ K → TauCeti.Wkp.value (k + 1) u1 y = 0 from by
        filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hu1_zero),
          ae_restrict_mem V.isOpen.measurableSet] with y hy hyV hny; exact hy hyV.1 hny)
      filter_upwards [hu3_ae, hu1_zero_comp] with z hz h0 hnz
      rw [hz]
      have hΦnz : Φ z ∉ K := fun hm ↦ hnz ⟨Φ z, hm, localFlattenInv_localFlattenFwd hd _ _ z⟩
      by_cases hmem : Φ z ∈ (Ω : Set _)
      · rw [indicator_of_mem hmem]; exact h0 hΦnz
      · exact indicator_of_notMem hmem _
    obtain ⟨u4, hu4_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed (V := H)
      hKflat hKflatW (k + 1) u3 hu3_zero
    have hqmp_all : QuasiMeasurePreserving Φ (volume.restrict H) volume := by
      have hle : (volume.restrict H).map Φ ≤ (1 : ℝ≥0∞) • volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ, ENNReal.ofReal_one, inv_one] using
          (hcov H ⊤ (mapsTo_univ _ _)).map_restrict_le volume
      exact QuasiMeasurePreserving.of_map_le_smul hΦ_cont.measurable hle
    refine ⟨u4, ?_, ?_⟩
    · have hWsub : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) :=
        fun _ hz ↦ hz.1
      have hu3_H : ∀ᵐ z ∂volume.restrict H, z ∈ (W : Set _) → TauCeti.Wkp.value (k + 1) u3 z =
          (Ω : Set _).indicator (TauCeti.Wkp.value (k + 1) u1) (Φ z) := by
        rw [← ae_restrict_iff' W.isOpen.measurableSet, Measure.restrict_restrict_of_subset hWsub]
        exact hu3_ae
      have hΦu1 := hqmp_all.ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hu1_ae)
      filter_upwards [hu4_ae, hu3_H, hΦu1, ae_restrict_mem H.isOpen.measurableSet] with
          z hz4 hz3 hΦz hzH
      rw [hz4]
      by_cases hzW : z ∈ (W : Set _)
      · rw [indicator_of_mem hzW, hz3 hzW]
        by_cases hxΩ : Φ z ∈ (Ω : Set _)
        · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, hΦz hxΩ]
        · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
      · rw [indicator_of_notMem hzW]
        have hΦzK : Φ z ∉ K := fun hm ↦
          hzW ⟨hzH, Φ z, hKU hm, localFlattenInv_localFlattenFwd hd _ _ z⟩
        by_cases hxΩ : Φ z ∈ (Ω : Set _)
        · rw [indicator_of_mem hxΩ, image_eq_zero_of_notMem_tsupport hΦzK, zero_mul]
        · rw [indicator_of_notMem hxΩ]
    · have hu4_le : ‖u4‖ ≤ ‖u3‖ := le_of_sq_le_sq
        (norm_sq_le_of_value_ae_eq_indicator hKflat hKflatW hu3_zero hu4_ae) (norm_nonneg _)
      calc ‖u4‖ ≤ ‖u3‖ := hu4_le
        _ ≤ TauCeti.Wkp.compLBound 2 (k + 1) L 1 * ‖u2‖ := TauCeti.Wkp.norm_compL_le _ _ u2
        _ ≤ TauCeti.Wkp.compLBound 2 (k + 1) L 1 * ‖u1‖ :=
            mul_le_mul_of_nonneg_left hu2_norm (TauCeti.Wkp.compLBound_nonneg _ _ _ one_pos)
        _ ≤ TauCeti.Wkp.compLBound 2 (k + 1) L 1 * (‖smL‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (smL.le_opNorm u)
              (TauCeti.Wkp.compLBound_nonneg _ _ _ one_pos)
        _ = (TauCeti.Wkp.compLBound 2 (k + 1) L 1 * ‖smL‖) * ‖u‖ := by ring
  choose w hw_ae hw_norm using h_step
  let hcovH : TauCeti.Wkp.IsChangeOfVariables (k + 1) H ⊤ Φ L 1 := hcov H ⊤ (mapsTo_univ _ _)
  have hleH : (volume.restrict H).map Φ ≤ (1 : ℝ≥0∞) • volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, ENNReal.ofReal_one, inv_one] using
      hcovH.map_restrict_le volume
  let hqH : QuasiMeasurePreserving Φ (volume.restrict H) volume :=
    QuasiMeasurePreserving.of_map_le_smul hΦ_cont.measurable hleH
  let Cbd : ℝ := max (TauCeti.Wkp.compLBound 2 (k + 1) L 1 * ‖smL‖) 1
  let T : TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ] TauCeti.Wkp volume H 2 (k + 1) :=
    LinearMap.mkContinuous
      { toFun := w
        map_add' := fun u v ↦ TauCeti.Wkp.ext (k + 1) (Lp.ext <| by
          have haddΩ : (TauCeti.Wkp.value (k + 1) (u + v) : _ → ℝ) =ᵐ[volume.restrict Ω]
              (TauCeti.Wkp.value (k + 1) u : _ → ℝ) + TauCeti.Wkp.value (k + 1) v := by
            rw [← TauCeti.Wkp.valueL_apply, map_add, TauCeti.Wkp.valueL_apply,
              TauCeti.Wkp.valueL_apply]; exact Lp.coeFn_add _ _
          have haddW : (TauCeti.Wkp.value (k + 1) (w u + w v) : _ → ℝ) =ᵐ[volume.restrict H]
              (TauCeti.Wkp.value (k + 1) (w u) : _ → ℝ) + TauCeti.Wkp.value (k + 1) (w v) := by
            rw [← TauCeti.Wkp.valueL_apply, map_add, TauCeti.Wkp.valueL_apply,
              TauCeti.Wkp.valueL_apply]; exact Lp.coeFn_add _ _
          filter_upwards [hw_ae (u + v), hw_ae u, hw_ae v, haddW,
            hqH.ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp haddΩ)] with
              z hzuv hzu hzv hadd hΩval
          rw [hzuv, hadd, Pi.add_apply, hzu, hzv]
          by_cases hxΩ : Φ z ∈ (Ω : Set _)
          · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, indicator_of_mem hxΩ, hΩval hxΩ,
              Pi.add_apply, mul_add]
          · simp [indicator_of_notMem hxΩ])
        map_smul' := fun c u ↦ TauCeti.Wkp.ext (k + 1) (Lp.ext <| by
          have hsmΩ : (TauCeti.Wkp.value (k + 1) (c • u) : _ → ℝ) =ᵐ[volume.restrict Ω]
              fun x ↦ c * TauCeti.Wkp.value (k + 1) u x := by
            rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
            filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value (k + 1) u)] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]
          have hsmW : (TauCeti.Wkp.value (k + 1) (c • w u) : _ → ℝ) =ᵐ[volume.restrict H]
              fun z ↦ c * TauCeti.Wkp.value (k + 1) (w u) z := by
            rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
            filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value (k + 1) (w u))] with z hz
            rw [hz, Pi.smul_apply, smul_eq_mul]
          filter_upwards [hw_ae (c • u), hw_ae u, hsmW,
            hqH.ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hsmΩ)] with z hzcu hzu hsm hΩval
          simp only [RingHom.id_apply]; rw [hzcu, hsm, hzu]
          by_cases hxΩ : Φ z ∈ (Ω : Set _)
          · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, hΩval hxΩ]; ring
          · simp [indicator_of_notMem hxΩ]) }
      Cbd fun u ↦ (hw_norm u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
  exact ⟨Cbd, T, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u ↦ (hw_norm u).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)), hw_ae⟩

private lemma norm_wkpDirectionalDerivL_le_one {d k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1)
    (u : TauCeti.Wkp volume Ω 2 (k + 1)) :
    ‖wkpDirectionalDerivL (μ := volume) (Ω := Ω) (p := 2) v k u‖ ≤ ‖u‖ :=
  (norm_wkpDirectionalDerivL_two_le v k u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (norm_nonneg u))

private def tangentWkpDerivSeqL {d : ℕ} (hd : 2 ≤ d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (j : ℕ) → (Fin j → Fin (d - 1)) →
    TauCeti.Wkp volume Ω 2 (j + 1) →L[ℝ] TauCeti.Wkp volume Ω 2 1
  | 0, _ => ContinuousLinearMap.id ℝ _
  | j + 1, α => (tangentWkpDerivSeqL hd Ω j (Fin.tail α)).comp
      (wkpPartialDerivL ⟨(α 0).1 + 1, by omega⟩ (j + 1))

private lemma norm_tangentWkpDerivSeqL_le {d : ℕ} (hd : 2 ≤ d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ (j : ℕ) (α : Fin j → Fin (d - 1)) (u : TauCeti.Wkp volume Ω 2 (j + 1)),
      ‖tangentWkpDerivSeqL hd Ω j α u‖ ≤ ‖u‖
  | 0, _, u => le_rfl
  | j + 1, α, u => by
    rw [tangentWkpDerivSeqL, ContinuousLinearMap.comp_apply, wkpPartialDerivL_def]
    refine (norm_tangentWkpDerivSeqL_le hd Ω j (Fin.tail α) _).trans ?_
    exact norm_wkpDirectionalDerivL_le_one (by simp [PiLp.norm_single]) u

private def tangentWkpDerivAtL {d : ℕ} (hd : 2 ≤ d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (k j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin (d - 1)) :
    TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ] TauCeti.Wkp volume Ω 2 1 :=
  (tangentWkpDerivSeqL hd Ω j α).comp (wkpCastLEL (Nat.add_le_add_right hjk 1))

private lemma norm_tangentWkpDerivAtL_le {d : ℕ} (hd : 2 ≤ d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin (d - 1))
    (u : TauCeti.Wkp volume Ω 2 (k + 1)) :
    ‖tangentWkpDerivAtL hd Ω k j hjk α u‖ ≤ ‖u‖ :=
  (norm_tangentWkpDerivSeqL_le hd Ω j α _).trans (norm_wkpCastLEL_le _ u)

private lemma tangentWkpDerivSeqL_value_ae_of_contDiff {d : ℕ} (hd : 2 ≤ d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ (j : ℕ) (α : Fin j → Fin (d - 1)) (u : TauCeti.Wkp volume Ω 2 (j + 1))
      {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (j + 1) f →
      (TauCeti.Wkp.value (j + 1) u : _ → ℝ) =ᵐ[volume.restrict Ω] f →
      (TauCeti.Wkp.value 1 (tangentWkpDerivSeqL hd Ω j α u) : _ → ℝ) =ᵐ[volume.restrict Ω]
        iteratedCoordPartial j (fun s ↦ ⟨(α s).1 + 1, by omega⟩) f
  | 0, α, u, f, _, hu => by
    rw [tangentWkpDerivSeqL, ContinuousLinearMap.id_apply, iteratedCoordPartial_zero]
    exact hu
  | j + 1, α, u, f, hf, hu => by
    rw [tangentWkpDerivSeqL, ContinuousLinearMap.comp_apply, iteratedCoordPartial_succ]
    have hf1 : ContDiffOn ℝ 1 f Ω :=
      (hf.of_le (by exact_mod_cast (by omega : 1 ≤ j + 2))).contDiffOn
    have h1 := value_wkpPartialDerivL_ae_of_contDiffOn ⟨(α 0).1 + 1, by omega⟩ (j + 1) u hf1 hu
    have hf_tail :
        ContDiff ℝ (j + 1) (PaperLib.Analysis.PDE.partialDeriv ⟨(α 0).1 + 1, by omega⟩ f) :=
      PaperLib.Analysis.PDE.ContDiff.partialDeriv hf
        (by exact_mod_cast (by omega : j + 1 + 1 ≤ j + 2)) _
    exact tangentWkpDerivSeqL_value_ae_of_contDiff hd Ω j (Fin.tail α) _ hf_tail h1

private lemma euclidSplitEquiv_comp_zero_mk {d : ℕ} (hd : 2 ≤ d)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) :
    (TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y')) =
      ∑ r : Fin (d - 1), y' r • EuclideanSpace.single (⟨r.1 + 1, by omega⟩ : Fin d) (1 : ℝ) := by
  ext s
  rcases Nat.eq_zero_or_pos s.1 with hs0 | hspos
  · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
    rw [hs_eq]
    have hfst : ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y'))) ⟨0, by omega⟩ =
        (TauCeti.PDE.euclidSplitEquiv hd
          ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y')))).fst :=
      (TauCeti.PDE.euclidSplitEquiv_fst hd _).symm
    rw [hfst, LinearIsometryEquiv.apply_symm_apply]
    change (0 : ℝ) = WithLp.ofLp (∑ r : Fin (d - 1),
        y' r • EuclideanSpace.single (⟨r.1 + 1, by omega⟩ : Fin d) (1 : ℝ)) ⟨0, by omega⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.ext_iff]
    exact (Finset.sum_eq_zero fun r _ ↦ by simp).symm
  · let r0 : Fin (d - 1) := ⟨s.1 - 1, by omega⟩
    have hs_eq : (⟨r0.1 + 1, by omega⟩ : Fin d) = s := Fin.ext (by dsimp [r0]; omega)
    have h1 := TauCeti.PDE.euclidSplitEquiv_snd hd
      ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y'))) r0
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    change y' r0 =
      ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y'))) ⟨r0.1 + 1, by omega⟩ at h1
    rw [hs_eq] at h1
    change _ = WithLp.ofLp (∑ r : Fin (d - 1),
        y' r • EuclideanSpace.single (⟨r.1 + 1, by omega⟩ : Fin d) (1 : ℝ)) s
    rw [← h1, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.ext_iff]
    rw [Finset.sum_eq_single r0]
    · simp [show s.1 = r0.1 + 1 by dsimp [r0]; omega]
    · intro r _ hne; simp [show s.1 ≠ r.1 + 1 from fun heq ↦ hne (Fin.ext (by dsimp [r0]; omega))]
    · exact fun hmem ↦ absurd (Finset.mem_univ r0) hmem

private lemma iteratedCoordPartial_chart_comm {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    ∀ (j : ℕ) (α : Fin j → Fin (d - 1)), ContDiff ℝ j g →
      ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
        iteratedCoordPartial j α
          (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦
            g ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y)))) y' =
          iteratedCoordPartial j (fun s ↦ ⟨(α s).1 + 1, by omega⟩) g
            ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y')))
  | 0, _, _, _ => by simp [iteratedCoordPartial_zero]
  | j + 1, α, hg, y' => by
    rw [iteratedCoordPartial_succ, iteratedCoordPartial_succ]
    let e' : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (TauCeti.PDE.euclidSplitEquiv hd).symm.toContinuousLinearMap.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
            (EuclideanSpace ℝ (Fin (d - 1)))).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))))
    have he'_apply (y : EuclideanSpace ℝ (Fin (d - 1))) :
        e' y = (TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y)) := rfl
    have he'_single (r : Fin (d - 1)) :
        e' (EuclideanSpace.single r (1 : ℝ)) =
          EuclideanSpace.single (⟨r.1 + 1, by omega⟩ : Fin d) (1 : ℝ) := by
      rw [he'_apply, euclidSplitEquiv_comp_zero_mk hd, Finset.sum_eq_single r]
      · simp
      · intro s _ hne; simp [hne]
      · exact fun hmem ↦ absurd (Finset.mem_univ r) hmem
    have hstep : PaperLib.Analysis.PDE.partialDeriv (α 0)
        (fun y ↦ g ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y)))) =
        fun y ↦ PaperLib.Analysis.PDE.partialDeriv ⟨(α 0).1 + 1, by omega⟩ g
          ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y))) := by
      ext y
      change fderiv ℝ (g ∘ e') y (EuclideanSpace.single (α 0) 1) =
        fderiv ℝ g (e' y) (EuclideanSpace.single ⟨(α 0).1 + 1, by omega⟩ 1)
      have hfd : HasFDerivAt (g ∘ e') ((fderiv ℝ g (e' y)).comp e') y :=
        ((hg.differentiable (by simp) (e' y)).hasFDerivAt).comp y e'.hasFDerivAt
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply, he'_single]
    rw [hstep]
    exact iteratedCoordPartial_chart_comm hd j (Fin.tail α)
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hg
        (by norm_cast : ((j : ℕ) : WithTop ℕ∞) + 1 ≤ ((j + 1 : ℕ) : WithTop ℕ∞)) _)
      y'

private lemma halfSpaceModel_preimage (d : ℕ) (hd : 2 ≤ d) :
    (halfSpaceModel d hd : Set _) =
      (TauCeti.PDE.euclidSplitEquiv hd).symm ⁻¹' (halfSpaceEuclid d hd : Set _) := by
  ext w
  change w ∈ (halfSpaceModel d hd : Set _) ↔
    (TauCeti.PDE.euclidSplitEquiv hd).symm w ∈ (halfSpaceEuclid d hd : Set _)
  rw [halfSpaceEuclid_eq_preimage, mem_preimage, LinearIsometryEquiv.apply_symm_apply]

private def halfSpaceEuclidCompL (d : ℕ) (hd : 2 ≤ d) :
    TauCeti.W1p volume (halfSpaceEuclid d hd) 2 →L[ℝ]
      TauCeti.W1p volume (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 :=
  TauCeti.W1p.compAffineIsometryEquivL
    (TauCeti.PDE.euclidSplitEquiv hd).symm.toAffineIsometryEquiv
    (halfSpaceModel_preimage d hd)

private def halfSpaceEuclidTraceL (d : ℕ) (hd : 2 ≤ d) :
    TauCeti.Wkp volume (halfSpaceEuclid d hd) 2 1 →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) :=
  (TauCeti.W1p.halfSpaceTrace (E := EuclideanSpace ℝ (Fin (d - 1)))
    (p := 2) ENNReal.ofNat_ne_top 0).comp
    ((halfSpaceEuclidCompL d hd).comp (TauCeti.Wkp.firstOrderL 0))

private lemma halfSpaceEuclidTraceL_eq (d : ℕ) (hd : 2 ≤ d)
    (w : TauCeti.Wkp volume (halfSpaceEuclid d hd) 2 1) :
    halfSpaceEuclidTraceL d hd w =
      TauCeti.W1p.halfSpaceTrace (E := EuclideanSpace ℝ (Fin (d - 1))) (p := 2)
        ENNReal.ofNat_ne_top 0 ((halfSpaceEuclidCompL d hd).comp (TauCeti.Wkp.firstOrderL 0) w) :=
  rfl

private lemma gagliardo_halfSpaceTrace_euclid (d : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ u : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
          (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2,
        gagliardoSeminorm (d - 1) (1 / 2) 2 univ
          (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
          (TauCeti.W1p.halfSpaceTrace (E := EuclideanSpace ℝ (Fin (d - 1)))
            (p := 2) ENNReal.ofNat_ne_top 0 u) ≤ ENNReal.ofReal (C₀ * ‖u‖) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have h : ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (TauCeti.normalHalfSpace (E := E) 0) 2,
      gagliardoSeminorm (Module.finrank ℝ E) (1 / 2) 2 univ (volume : Measure E)
        (TauCeti.W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 u) ≤
          ENNReal.ofReal (C * ‖u‖) := by
    convert @TauCeti.PDE.gagliardoSeminorm_halfSpaceTrace_le E _ _ _ _ _
  rwa [finrank_euclideanSpace_fin] at h

private lemma gagliardo_halfSpaceEuclidTraceL_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : TauCeti.Wkp volume (halfSpaceEuclid d hd) 2 1,
      gagliardoSeminorm (d - 1) (1 / 2) 2 univ (volume : Measure _)
          (halfSpaceEuclidTraceL d hd w) ≤ ENNReal.ofReal (C * ‖w‖) := by
  obtain ⟨C₀, hC₀, hbd⟩ := gagliardo_halfSpaceTrace_euclid d
  let L := (halfSpaceEuclidCompL d hd).comp (TauCeti.Wkp.firstOrderL 0)
  refine ⟨max (C₀ * ‖L‖) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w ↦ ?_⟩
  rw [halfSpaceEuclidTraceL_eq]
  refine (hbd (L w)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (L.le_opNorm w) hC₀.le).trans
    ((mul_assoc C₀ ‖L‖ ‖w‖).symm ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))

private lemma halfSpaceEuclidTraceL_ae_of_contDiff {d : ℕ} (hd : 2 ≤ d)
    (w : TauCeti.Wkp volume (halfSpaceEuclid d hd) 2 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g)
    (hw : (TauCeti.Wkp.value 1 w : _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)] g) :
    (halfSpaceEuclidTraceL d hd w : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) =ᵐ[volume]
      fun y' ↦ g ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y'))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (TauCeti.PDE.euclidSplitEquiv hd).symm.toAffineIsometryEquiv
  let Φ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ g ((TauCeti.PDE.euclidSplitEquiv hd).symm z)
  let Φ_test : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
    ⟨Φ, hg.comp (TauCeti.PDE.euclidSplitEquiv hd).symm.contDiff,
      hsupp.comp_homeomorph (TauCeti.PDE.euclidSplitEquiv hd).symm.toHomeomorph, Set.subset_univ _⟩
  let u_top := TauCeti.W1p.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) Φ_test
  let u_hs := TauCeti.W1p.restrictL (le_top : halfSpaceModel d hd ≤ ⊤) u_top
  let u1 := halfSpaceEuclidCompL d hd (TauCeti.Wkp.firstOrderL 0 w)
  have hmp : MeasurePreserving (TauCeti.PDE.euclidSplitEquiv hd).symm
      (volume.restrict (halfSpaceModel d hd)) (volume.restrict (halfSpaceEuclid d hd)) := by
    have h1 := (TauCeti.PDE.euclidSplitEquiv hd).symm.measurePreserving.restrict_preimage
      (halfSpaceEuclid d hd).isOpen.measurableSet
    rwa [(halfSpaceModel_preimage d hd).symm] at h1
  have hu1_ae : (TauCeti.W1p.value u1 : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
      volume.restrict (halfSpaceModel d hd)]
      (TauCeti.W1p.value u_hs : WithLp 2 (ℝ × E) → ℝ) := by
    have hval1 : (TauCeti.Wkp.value 1 w : _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)] g := hw
    rw [← TauCeti.Wkp.value_firstOrder 0 w, ← TauCeti.Wkp.firstOrderL_apply] at hval1
    have hleft := (TauCeti.W1p.value_compAffineIsometryEquivL_ae e (halfSpaceModel_preimage d hd)
      (TauCeti.Wkp.firstOrderL 0 w)).trans (hmp.quasiMeasurePreserving.ae hval1)
    have hright : (TauCeti.W1p.value u_hs : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
        volume.restrict (halfSpaceModel d hd)] Φ := by
      refine (TauCeti.W1p.value_restrictL_ae (le_top : halfSpaceModel d hd ≤ ⊤) u_top).trans ?_
      rw [TauCeti.W1p.value_ofTestFunctionₗ]
      exact (ae_of_ae_restrict_top (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤)
        2 Φ_test)).filter_mono (ae_mono Measure.restrict_le_self)
    exact hleft.trans hright.symm
  have hu_eq : u1 = u_hs := TauCeti.W1p.ext_value (Lp.ext hu1_ae)
  have htr : halfSpaceEuclidTraceL d hd w =
      TauCeti.W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 u_top := by
    rw [halfSpaceEuclidTraceL_eq]; change TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u1 = _
    rw [hu_eq]; exact TauCeti.W1p.halfSpaceTrace_restrictL (E := E) ENNReal.ofNat_ne_top 0 u_top
  rw [htr]
  exact TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae (E := E) (p := 2)
    ENNReal.ofNat_ne_top 0 Φ_test

private lemma exists_seq_tendsto_of_denseRange {α X : Type*} [PseudoMetricSpace X]
    {f : α → X} (hd : DenseRange f) (x : X) :
    ∃ a : ℕ → α, Tendsto (fun k ↦ f (a k)) atTop (𝓝 x) := by
  choose a ha using fun k : ℕ ↦ Metric.mem_closure_range_iff.mp (hd x) (1 / ((k : ℝ) + 1))
    (by positivity)
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact lt_trans (lt_of_lt_of_le (by rw [dist_comm]; exact ha k) hle) hN

private def testFunChartPullback {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d - 1)))), ℝ) :=
  let Φ := localFlattenFwd hd (A.coord i) (A.graph i)
  let emb : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun y' ↦ (TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y'))
  let f_fun : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    fun y' ↦ A.ζ i (chartMap A i y') * (φ : _ → ℝ) (chartMap A i y')
  let F_comp : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ A.ζ i (Φ z) * (φ : _ → ℝ) (Φ z)
  have hcmp : f_fun = fun y' ↦ F_comp (emb y') :=
    funext fun y' ↦ by simp only [f_fun, F_comp, Φ, emb, localFlattenFwd_emb_eq_chartMap]
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    contDiff_localFlattenFwd hd (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  have hF_cs : HasCompactSupport F_comp :=
    ((A.ζ_compactSupport i).mul_right).comp_homeomorph (flattenHomeo hd A i).symm
  have hemb : Topology.IsClosedEmbedding emb :=
    (TauCeti.PDE.euclidSplitEquiv hd).symm.toHomeomorph.isClosedEmbedding.comp
      ((WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap
          (isEmbedding_prodMkRight (0 : ℝ)) (isClosedMap_prodMk_left (0 : ℝ))))
  ⟨f_fun,
    by rw [hcmp]
       exact (((A.ζ_contDiff i).comp hΦ_cd).mul ((φ.contDiff (n := (⊤ : ℕ∞))).comp hΦ_cd)).comp
         ((TauCeti.PDE.euclidSplitEquiv hd).symm.contDiff.comp
           ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
               (EuclideanSpace ℝ (Fin (d - 1)))).symm.contDiff.comp
             (contDiff_const.prodMk contDiff_id))),
    by rw [hcmp]; exact hF_cs.comp_isClosedEmbedding hemb, Set.subset_univ _⟩

private lemma ofTestFunctionₗ_sub_top {m : ℕ} (k : ℕ)
    (ψ₁ ψ₂ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k (ψ₁ - ψ₂) =
      TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k ψ₁ -
        TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k ψ₂ := by
  apply TauCeti.Wkp.ext k; apply Lp.ext
  have hsub1 : TauCeti.Wkp.value k
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k ψ₁ -
        TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k ψ₂) =
      TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 ψ₁ -
        TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 ψ₂ := by
    rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_ofTestFunctionₗ,
      TauCeti.Wkp.value_ofTestFunctionₗ]
  rw [TauCeti.Wkp.value_ofTestFunctionₗ, hsub1]
  filter_upwards [
    TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 (ψ₁ - ψ₂),
    TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 ψ₁,
    TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 ψ₂,
    Lp.coeFn_sub (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 ψ₁)
      (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 ψ₂)] with x h1 h2 h3 hs
  rw [h1, hs, Pi.sub_apply, h2, h3]; rfl

private lemma localFlattenFwd_qmp {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) :
    QuasiMeasurePreserving (localFlattenFwd hd (A.coord i) (A.graph i))
      (volume.restrict (halfSpaceEuclid d hd)) volume := by
  have hΦ_cd : ContDiff ℝ ∞ (localFlattenFwd hd (A.coord i) (A.graph i)) :=
    contDiff_localFlattenFwd hd (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  obtain ⟨L0, hcov0⟩ := isChangeOfVariables_localFlattenFwd hd (A.coord i)
    (A.graph_contDiff i) (A.graph_compactSupport i) 1
  have hle : (volume.restrict (halfSpaceEuclid d hd)).map
      (localFlattenFwd hd (A.coord i) (A.graph i)) ≤ (1 : ℝ≥0∞) • volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, ENNReal.ofReal_one, inv_one] using
      (hcov0 (halfSpaceEuclid d hd) ⊤ (mapsTo_univ _ _)).map_restrict_le volume
  exact QuasiMeasurePreserving.of_map_le_smul hΦ_cd.continuous.measurable hle

private lemma chartPullback_test_eq {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) (k : ℕ)
    (T : TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ]
      TauCeti.Wkp volume (halfSpaceEuclid d hd) 2 (k + 1))
    (hT_ae : ∀ u : TauCeti.Wkp volume Ω 2 (k + 1),
      (TauCeti.Wkp.value (k + 1) (T u) : _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)]
        fun z ↦ (Ω : Set _).indicator (fun x ↦ A.ζ i x * TauCeti.Wkp.value (k + 1) u x)
          (localFlattenFwd hd (A.coord i) (A.graph i) z))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let uφ := TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) (k + 1)
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ)
    let wφ := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k
      (testFunChartPullback A i φ)
    lpTopToUniv (TauCeti.Wkp.value k wφ) =
      chartPullbackRealL A i (boundaryTraceRealL hd hΩ k uφ) ∧
      ∀ (j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin (d - 1)),
        wkpPartialAtL k j hjk α wφ =
          halfSpaceEuclidTraceL d hd (tangentWkpDerivAtL hd (halfSpaceEuclid d hd) k j hjk α
            (T uφ)) := by
  intro uφ wφ
  let Φ := localFlattenFwd hd (A.coord i) (A.graph i)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    contDiff_localFlattenFwd hd (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  let F_comp : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ A.ζ i (Φ z) * (φ : _ → ℝ) (Φ z)
  have hF_cd : ContDiff ℝ ∞ F_comp :=
    ((A.ζ_contDiff i).comp hΦ_cd).mul ((φ.contDiff (n := (⊤ : ℕ∞))).comp hΦ_cd)
  have hF_cs : HasCompactSupport F_comp :=
    ((A.ζ_compactSupport i).mul_right).comp_homeomorph (flattenHomeo hd A i).symm
  have huφ_ae : (TauCeti.Wkp.value (k + 1) uφ : _ → ℝ) =ᵐ[volume.restrict Ω] (φ : _ → ℝ) := by
    have hvr := TauCeti.Wkp.value_restrictL_ae (p := (2 : ℝ≥0∞)) (le_top : Ω ≤ ⊤) (k + 1)
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) (k + 1) φ)
    have htf := ae_restrict_of_ae_restrict_of_subset (le_top : (Ω : Set _) ⊆ _)
      (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) (2 : ℝ≥0∞) φ)
    filter_upwards [hvr, htf] with x h1 h2
    rw [h1, TauCeti.Wkp.value_ofTestFunctionₗ, h2]
  have hT_uφ :
      (TauCeti.Wkp.value (k + 1) (T uφ) : _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)]
        F_comp := by
    have hq := (localFlattenFwd_qmp hd A i).ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp huφ_ae)
    filter_upwards [hT_ae uφ, hq, ae_restrict_mem (halfSpaceEuclid d hd).isOpen.measurableSet]
      with z hz1 hz2 hzH
    rw [hz1]
    by_cases hxΩ : Φ z ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, hz2 hxΩ]
    · rw [indicator_of_notMem hxΩ]
      by_contra hne
      have hnz : A.ζ i (Φ z) ≠ 0 := fun h0 ↦ hne (by simp [F_comp, h0])
      obtain ⟨w0, hw0_nc, hw0_eq⟩ := A.ζ_tsupport i (subset_tsupport _ hnz)
      have hz_pos : 0 < z ⟨0, by omega⟩ := (mem_halfSpaceEuclid_iff hd z).mp hzH
      have hw0_pos : A.graph i (WithLp.ofLp w0).2 < (WithLp.ofLp w0).1 := by
        have hz_eq : localFlattenInv hd (A.coord i) (A.graph i) (Φ z) = z :=
          localFlattenInv_localFlattenFwd hd _ _ z
        rw [← hw0_eq] at hz_eq
        have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨0, by omega⟩) hz_eq
        rw [localFlattenInv_coord_zero hd (A.coord i) (A.graph i) ((A.coord i).symm w0),
          AffineIsometryEquiv.apply_symm_apply] at hcoord
        linarith
      exact hxΩ (hw0_eq ▸ (A.mem_domain_iff i w0 hw0_nc).mpr hw0_pos)
  have hpb_ae : (chartPullbackRealL A i (boundaryTraceRealL hd hΩ k uφ) : _ → ℝ) =ᵐ[volume]
      (testFunChartPullback A i φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) := by
    have hbd_uφ : (boundaryTraceRealL hd hΩ k uφ : _ → ℝ)
        =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set _)] (φ : _ → ℝ) :=
      boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ k
        (φ.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn huφ_ae
    have hmap_le : Measure.map (chartMap A i)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i))) ≤
          (1 : ℝ≥0∞) • TauCeti.PDE.surfaceMeasure (Ω : Set _) := by
      rw [one_smul]; exact map_volume_chartMap_ball_le_surfaceMeasure A i
    have hpull_ball : (fun y' ↦ (boundaryTraceRealL hd hΩ k uφ) (chartMap A i y'))
        =ᵐ[volume.restrict (ball 0 (A.b i))] fun y' ↦ (φ : _ → ℝ) (chartMap A i y') :=
      (QuasiMeasurePreserving.of_map_le_smul
        (continuous_chartMap A i).measurable hmap_le).ae hbd_uφ
    filter_upwards [chartPullbackRealL_ae A i (boundaryTraceRealL hd hΩ k uφ),
      (ae_restrict_iff' measurableSet_ball).mp hpull_ball] with y' h1 h2
    rw [h1]
    change A.ζ i (chartMap A i y') * boundaryTraceRealL hd hΩ k uφ (chartMap A i y') =
      A.ζ i (chartMap A i y') * (φ : _ → ℝ) (chartMap A i y')
    by_cases hy' : y' ∈ ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)
    · rw [h2 hy']
    · rw [ζ_chartMap_eq_zero_of_notMem_ball A i hy', zero_mul, zero_mul]
  refine ⟨?_, ?_⟩
  · apply Lp.ext
    have h1 : (lpTopToUniv (TauCeti.Wkp.value k wφ) : _ → ℝ) =ᵐ[volume]
        (testFunChartPullback A i φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) := by
      rw [TauCeti.Wkp.value_ofTestFunctionₗ]
      exact (lpTopToUniv_ae _).trans (ae_of_ae_restrict_top
        (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2
          (testFunChartPullback A i φ)))
    exact h1.trans hpb_ae.symm
  · intro j hjk α
    apply Lp.ext
    have hleft := wkpPartialAtL_ofTestFunctionₗ_ae k j hjk α (testFunChartPullback A i φ)
    have hderiv :
        (TauCeti.Wkp.value 1 (tangentWkpDerivAtL hd (halfSpaceEuclid d hd) k j hjk α (T uφ)) :
          _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)]
          iteratedCoordPartial j (fun s ↦ ⟨(α s).1 + 1, by omega⟩) F_comp := by
      rw [tangentWkpDerivAtL, ContinuousLinearMap.comp_apply]
      have hT_cast : (TauCeti.Wkp.value (j + 1) (wkpCastLEL (Nat.add_le_add_right hjk 1)
          (T uφ)) : _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)] F_comp := by
        rw [value_wkpCastLEL]; exact hT_uφ
      exact tangentWkpDerivSeqL_value_ae_of_contDiff hd (halfSpaceEuclid d hd) j α _
        (hF_cd.of_le (by simp)) hT_cast
    have hright := halfSpaceEuclidTraceL_ae_of_contDiff hd
      (tangentWkpDerivAtL hd (halfSpaceEuclid d hd) k j hjk α (T uφ))
      (iteratedCoordPartial_contDiff j _ hF_cd) (iteratedCoordPartial_hasCompactSupport j _ hF_cs)
      hderiv
    have hcmp_ae : (fun y' ↦ iteratedCoordPartial j (fun s ↦ ⟨(α s).1 + 1, by omega⟩) F_comp
          ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y')))) =ᵐ[volume]
        iteratedCoordPartial j α
          (testFunChartPullback A i φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) := by
      refine Eventually.of_forall fun y' ↦ ?_
      have hcmp : (testFunChartPullback A i φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) =
          fun y ↦ F_comp ((TauCeti.PDE.euclidSplitEquiv hd).symm (WithLp.toLp 2 (0, y))) :=
        funext fun y ↦ by
          change A.ζ i (chartMap A i y) * (φ : _ → ℝ) (chartMap A i y) = _
          rw [← localFlattenFwd_emb_eq_chartMap A i y]
      rw [hcmp]
      exact (iteratedCoordPartial_chart_comm hd j α (hF_cd.of_le (by simp)) y').symm
    exact hleft.trans (hcmp_ae.symm.trans hright.symm)

private lemma exists_chartBoundaryPullback_mem {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) (k : ℕ)
    (T : TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ]
      TauCeti.Wkp volume (halfSpaceEuclid d hd) 2 (k + 1))
    (hT_ae : ∀ u : TauCeti.Wkp volume Ω 2 (k + 1),
      (TauCeti.Wkp.value (k + 1) (T u) : _ → ℝ) =ᵐ[volume.restrict (halfSpaceEuclid d hd)]
        fun z ↦ (Ω : Set _).indicator (fun x ↦ A.ζ i x * TauCeti.Wkp.value (k + 1) u x)
          (localFlattenFwd hd (A.coord i) (A.graph i) z))
    (u : TauCeti.Wkp volume Ω 2 (k + 1)) :
    ∃ w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) ⊤ 2 k,
      lpTopToUniv (TauCeti.Wkp.value k w) = chartPullbackRealL A i (boundaryTraceRealL hd hΩ k u) ∧
        ∀ j : ℕ, ∀ hjk : j ≤ k, ∀ α : Fin j → Fin (d - 1),
          wkpPartialAtL k j hjk α w =
            halfSpaceEuclidTraceL d hd (tangentWkpDerivAtL hd (halfSpaceEuclid d hd) k j hjk α
              (T u)) := by
  let htr_top_map (j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin (d - 1)) :
      TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ]
        Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) :=
    (halfSpaceEuclidTraceL d hd).comp
      ((tangentWkpDerivAtL hd (halfSpaceEuclid d hd) k j hjk α).comp T)
  let f_clm := (chartPullbackRealL A i).comp (boundaryTraceRealL hd hΩ k)
  obtain ⟨φ, hφ_tendsto⟩ := exists_seq_tendsto_of_denseRange
    (TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hd hΩ (k + 1)) u
  let uφ : ℕ → TauCeti.Wkp volume Ω 2 (k + 1) := fun n ↦
    TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) (k + 1)
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) (φ n))
  let w_seq : ℕ → TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) ⊤ 2 k :=
    fun n ↦ TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k
      (testFunChartPullback A i (φ n))
  have hw_cauchy : CauchySeq w_seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let K_num : ℝ := ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin (d - 1),
      ‖htr_top_map j.1 (Nat.lt_succ_iff.mp j.2) α‖
    have hK_pos : 0 < K_num + 1 := by positivity
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hφ_tendsto.cauchySeq)
      (ε / (K_num + 1)) (div_pos hε hK_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    let diff_φ := φ m - φ n
    let u_diff := TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) (k + 1)
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) diff_φ)
    have hu_diff_eq : u_diff = uφ m - uφ n := by
      dsimp only [u_diff, uφ, diff_φ]; rw [ofTestFunctionₗ_sub_top, map_sub]
    have hdiff_pb : testFunChartPullback A i diff_φ =
        testFunChartPullback A i (φ m) - testFunChartPullback A i (φ n) := by
      ext y'
      change A.ζ i (chartMap A i y') * ((φ m - φ n : 𝓓(⊤, ℝ)) : _ → ℝ) (chartMap A i y') =
        A.ζ i (chartMap A i y') * (φ m : _ → ℝ) (chartMap A i y') -
          A.ζ i (chartMap A i y') * (φ n : _ → ℝ) (chartMap A i y')
      simp [mul_sub]
    have hbd1 : ‖w_seq m - w_seq n‖ ≤ K_num * ‖uφ m - uφ n‖ := by
      rw [← ofTestFunctionₗ_sub_top, ← hdiff_pb]
      refine (norm_ofTestFunctionₗ_le_sum_wkpPartialAtL k _).trans ?_
      calc ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin (d - 1),
            ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α _‖
          = ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin (d - 1),
              ‖htr_top_map j.1 (Nat.lt_succ_iff.mp j.2) α u_diff‖ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
              congrArg norm ((chartPullback_test_eq hd hΩ A i k T hT_ae diff_φ).2
                j.1 (Nat.lt_succ_iff.mp j.2) α)
        _ ≤ ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin (d - 1),
              ‖htr_top_map j.1 (Nat.lt_succ_iff.mp j.2) α‖ * ‖u_diff‖ :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun α _ ↦
              (htr_top_map j.1 (Nat.lt_succ_iff.mp j.2) α).le_opNorm _
        _ = K_num * ‖uφ m - uφ n‖ := by rw [hu_diff_eq]; simp only [K_num, Finset.sum_mul]
    have hdist : ‖uφ m - uφ n‖ < ε / (K_num + 1) := by simpa [dist_eq_norm, uφ] using hN m hm n hn
    calc dist (w_seq m) (w_seq n) = ‖w_seq m - w_seq n‖ := dist_eq_norm _ _
      _ ≤ K_num * ‖uφ m - uφ n‖ := hbd1
      _ ≤ K_num * (ε / (K_num + 1)) := mul_le_mul_of_nonneg_left hdist.le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ < (K_num + 1) * (ε / (K_num + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one K_num) (div_pos hε hK_pos)
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  refine ⟨w, ?_, ?_⟩
  · have hc : Continuous (fun v : TauCeti.Wkp
          (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) ⊤ 2 k ↦
          lpTopToUniv (TauCeti.Wkp.value k v)) := by
      have hc0 := lpTopToUniv.continuous.comp
        (TauCeti.Wkp.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))))
          (Omega := ⊤) (p := 2) k).continuous
      simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using hc0
    have h1 : Tendsto (fun n ↦ f_clm (uφ n)) atTop
        (𝓝 (lpTopToUniv (TauCeti.Wkp.value k w))) := by
      have h0 : Tendsto (fun n ↦ lpTopToUniv (TauCeti.Wkp.value k (w_seq n))) atTop
          (𝓝 (lpTopToUniv (TauCeti.Wkp.value k w))) := (hc.tendsto w).comp hw_lim
      rwa [show (fun n ↦ lpTopToUniv (TauCeti.Wkp.value k (w_seq n))) = fun n ↦ f_clm (uφ n) from
        funext fun n ↦ (chartPullback_test_eq hd hΩ A i k T hT_ae (φ n)).1] at h0
    exact tendsto_nhds_unique h1 ((f_clm.continuous.tendsto u).comp hφ_tendsto)
  · intro j hjk α
    have h0 : Tendsto (fun n ↦ wkpPartialAtL k j hjk α (w_seq n)) atTop
        (𝓝 (wkpPartialAtL k j hjk α w)) :=
      ((wkpPartialAtL k j hjk α).continuous.tendsto w).comp hw_lim
    rw [show (fun n ↦ wkpPartialAtL k j hjk α (w_seq n)) = fun n ↦ htr_top_map j hjk α (uφ n) from
      funext fun n ↦ (chartPullback_test_eq hd hΩ A i k T hT_ae (φ n)).2 j hjk α] at h0
    exact tendsto_nhds_unique h0 (((htr_top_map j hjk α).continuous.tendsto u).comp hφ_tendsto)

private lemma exists_chartBoundaryPullback_bound (d : ℕ) (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.Wkp volume Ω 2 (k + 1),
      ∃ w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) ⊤ 2 k,
        lpTopToUniv (TauCeti.Wkp.value k w) =
          chartPullbackRealL A i (boundaryTraceRealL hd hΩ k u) ∧
          (∀ j : ℕ, ∀ hjk : j ≤ k, ∀ α : Fin j → Fin (d - 1),
            ‖wkpPartialAtL k j hjk α w‖ ≤ C * ‖u‖) ∧
          (∀ αk : Fin k → Fin (d - 1),
            gagliardoSeminorm (d - 1) (1 / 2) 2 univ (volume : Measure _)
              (wkpPartialAtL k k le_rfl αk w) ≤ ENNReal.ofReal (C * ‖u‖)) := by
  obtain ⟨CT, T, _, hT_bd, hT_ae⟩ := exists_chartFlattenLift d hd hΩ A i k
  obtain ⟨CH, hCH, hH_bd⟩ := gagliardo_halfSpaceEuclidTraceL_le d hd
  let C_fin : ℝ := max (max (CH * CT) (‖halfSpaceEuclidTraceL d hd‖ * CT)) 1
  refine ⟨C_fin, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u ↦ ?_⟩
  obtain ⟨w, hw_val, hw_part⟩ := exists_chartBoundaryPullback_mem hd hΩ A i k T hT_ae u
  have htn (j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin (d - 1)) :
      ‖tangentWkpDerivAtL hd (halfSpaceEuclid d hd) k j hjk α (T u)‖ ≤ CT * ‖u‖ :=
    (norm_tangentWkpDerivAtL_le hd (halfSpaceEuclid d hd) k j hjk α (T u)).trans (hT_bd u)
  refine ⟨w, hw_val, fun j hjk α ↦ ?_, fun α ↦ ?_⟩
  · rw [hw_part j hjk α]
    exact ((halfSpaceEuclidTraceL d hd).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (htn j hjk α) (norm_nonneg _)).trans
        ((mul_assoc _ CT ‖u‖).symm ▸ mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg u)))
  · rw [hw_part k le_rfl α]
    exact (hH_bd _).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (htn k le_rfl α) hCH.le).trans
        ((mul_assoc CH CT ‖u‖).symm ▸ mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg u))))

/-- **Agranovich Theorem 5.1.7 (atlas-dependent, real chartwise form)**: for every chart `i` of a
smooth boundary atlas `A`, the localized Dirichlet trace pullback lies in `H^{k+1/2}(ℝ^{d-1})`. -/
theorem boundaryTraceRealL_mem_boundarySobolevHalfWith {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (u : TauCeti.Wkp volume Ω 2 (k + 1)) (i : Fin A.numCharts) :
    MemRealSobolevHalf (d - 1) k (chartPullbackRealL A i (boundaryTraceRealL hd hΩ k u)) := by
  obtain ⟨_, _, hw⟩ := exists_chartBoundaryPullback_bound d hd hΩ A i k
  obtain ⟨w, hw_val, _, hgag⟩ := hw u
  exact memRealSobolevHalf_iff.mpr ⟨w, hw_val, fun α ↦ (hgag α).trans_lt ENNReal.ofReal_lt_top⟩

/-- **Agranovich Theorem 5.1.7 (atlas-dependent real form)**: real Dirichlet boundary trace maps
`W^{k+1,2}(Ω)` boundedly into `H^{k+1/2}(∂Ω; ℂ)` with respect to any smooth boundary atlas `A`. -/
theorem exists_boundarySobolevHalfNormWith_boundaryTraceRealL_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.Wkp volume Ω 2 (k + 1),
      boundarySobolevHalfNormWith A k
          (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u)) ≤ C * ‖u‖ := by
  have hchart : ∀ i : Fin A.numCharts, ∃ Ci : ℝ, 0 < Ci ∧
      ∀ u : TauCeti.Wkp volume Ω 2 (k + 1),
        sobolevHalfNormSq (d - 1) k (chartPullbackComplexL A i
            (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u))) ≤
          Ci ^ 2 * ‖u‖ ^ 2 := by
    intro i
    obtain ⟨Cbd, hCbd, hbd⟩ := exists_chartBoundaryPullback_bound d hd hΩ A i k
    let N_sum : ℝ := (∑ j : Fin (k + 1), (Fintype.card (Fin j.1 → Fin (d - 1)) : ℝ)) +
      (Fintype.card (Fin k → Fin (d - 1)) : ℝ)
    refine ⟨Real.sqrt N_sum * Cbd + 1, by positivity, fun u ↦ ?_⟩
    let trC : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u)
    let fC := chartPullbackComplexL A i trC
    have hre_pb : lpComplexReL volume fC =
        chartPullbackRealL A i (boundaryTraceRealL hd hΩ k u) := by
      rw [re_chartPullbackComplexL]; congr 1; apply Lp.ext
      filter_upwards [lpComplexReL_ae _ trC,
        Complex.ofRealCLM.coeFn_compLpL (boundaryTraceRealL hd hΩ k u)] with x h1 h2
      rw [h1, h2]; simp
    have him_pb : lpComplexImL volume fC = 0 := by
      rw [im_chartPullbackComplexL]
      have him0 : lpComplexImL _ trC = 0 := by
        apply Lp.ext
        filter_upwards [lpComplexImL_ae _ trC,
          Complex.ofRealCLM.coeFn_compLpL (boundaryTraceRealL hd hΩ k u),
          Lp.coeFn_zero ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))]
          with x h1 h2 h3
        rw [h1, h2, h3]; simp
      rw [him0, map_zero]
    obtain ⟨w, hw_val, hw_bd_all, hgag_w⟩ := hbd u
    have hzero_gag (α : Fin k → Fin (d - 1)) : gagliardoSeminorm (d - 1) (1 / 2) 2 univ
        (volume : Measure _) (wkpPartialAtL k k le_rfl α (0 : TauCeti.Wkp _ _ _ _)) = 0 := by
      rw [map_zero]
      have hz : ((0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))) : _ → ℝ)
          =ᵐ[volume.restrict univ] fun _ ↦ (0 : ℝ) := by
        rw [Measure.restrict_univ]; exact Lp.coeFn_zero ℝ 2 _
      rw [TauCeti.PDE.gagliardoSeminorm_congr_ae (d - 1) (1 / 2) 2 univ _ hz,
        gagliardoSeminorm_const (d - 1) (1 / 2) zero_lt_two]
    have him0_val : lpTopToUniv (TauCeti.Wkp.value k
        (0 : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) ⊤ 2 k)) =
        lpComplexImL volume fC := by
      rw [him_pb, ← TauCeti.Wkp.valueL_apply, map_zero, map_zero]
    rw [sobolevHalfNormSq_eq_of_witness (hw_val.trans hre_pb.symm) him0_val
      (fun α ↦ (hgag_w α).trans_lt ENNReal.ofReal_lt_top)
      (fun α ↦ by rw [hzero_gag α]; exact ENNReal.zero_lt_top)]
    have hsum1 : ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin (d - 1),
          (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α w‖ ^ 2 +
            ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α (0 : TauCeti.Wkp _ _ _ _)‖ ^ 2) ≤
        (∑ j : Fin (k + 1), (Fintype.card (Fin j.1 → Fin (d - 1)) : ℝ)) * (Cbd * ‖u‖) ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      calc ∑ α : Fin j.1 → Fin (d - 1),
            (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α w‖ ^ 2 +
              ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α (0 : TauCeti.Wkp _ _ _ _)‖ ^ 2)
          = ∑ α : Fin j.1 → Fin (d - 1),
              ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α w‖ ^ 2 :=
            Finset.sum_congr rfl fun α _ ↦ by simp
        _ ≤ ∑ _α : Fin j.1 → Fin (d - 1), (Cbd * ‖u‖) ^ 2 := Finset.sum_le_sum fun α _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hw_bd_all j.1 (Nat.lt_succ_iff.mp j.2) α) 2
        _ = (Fintype.card (Fin j.1 → Fin (d - 1)) : ℝ) * (Cbd * ‖u‖) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum2 : ∑ α : Fin k → Fin (d - 1),
          ((gagliardoSeminorm (d - 1) (1 / 2) 2 univ (volume : Measure _)
              (wkpPartialAtL k k le_rfl α w)).toReal ^ 2 +
            (gagliardoSeminorm (d - 1) (1 / 2) 2 univ (volume : Measure _)
              (wkpPartialAtL k k le_rfl α (0 : TauCeti.Wkp _ _ _ _))).toReal ^ 2) ≤
        (Fintype.card (Fin k → Fin (d - 1)) : ℝ) * (Cbd * ‖u‖) ^ 2 := by
      calc ∑ α : Fin k → Fin (d - 1),
            ((gagliardoSeminorm (d - 1) (1 / 2) 2 univ (volume : Measure _)
                (wkpPartialAtL k k le_rfl α w)).toReal ^ 2 +
              (gagliardoSeminorm (d - 1) (1 / 2) 2 univ (volume : Measure _)
                (wkpPartialAtL k k le_rfl α (0 : TauCeti.Wkp _ _ _ _))).toReal ^ 2)
          = ∑ α : Fin k → Fin (d - 1), (gagliardoSeminorm (d - 1) (1 / 2) 2 univ
              (volume : Measure _) (wkpPartialAtL k k le_rfl α w)).toReal ^ 2 :=
            Finset.sum_congr rfl fun α _ ↦ by
              rw [hzero_gag α, ENNReal.toReal_zero, zero_pow two_ne_zero, add_zero]
        _ ≤ ∑ _α : Fin k → Fin (d - 1), (Cbd * ‖u‖) ^ 2 := Finset.sum_le_sum fun α _ ↦
            pow_le_pow_left₀ ENNReal.toReal_nonneg
              ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgag_w α)).trans_eq
                (ENNReal.toReal_ofReal (mul_nonneg hCbd.le (norm_nonneg u)))) 2
        _ = (Fintype.card (Fin k → Fin (d - 1)) : ℝ) * (Cbd * ‖u‖) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hNnn : 0 ≤ N_sum := by dsimp only [N_sum]; positivity
    have hC_sq : N_sum * Cbd ^ 2 ≤ (Real.sqrt N_sum * Cbd + 1) ^ 2 := by
      rw [show N_sum * Cbd ^ 2 = (Real.sqrt N_sum * Cbd) ^ 2 by rw [mul_pow, Real.sq_sqrt hNnn]]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc _ ≤ N_sum * (Cbd * ‖u‖) ^ 2 := by
          dsimp only [N_sum]; rw [add_mul]; exact add_le_add hsum1 hsum2
      _ = (N_sum * Cbd ^ 2) * ‖u‖ ^ 2 := by ring
      _ ≤ (Real.sqrt N_sum * Cbd + 1) ^ 2 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
  choose Ci hCi_pos hCi_bd using hchart
  let C : ℝ := Real.sqrt (∑ i : Fin A.numCharts, Ci i ^ 2) + 1
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  rw [boundarySobolevHalfNormWith_def, boundarySobolevHalfNormSqWith_def]
  have hsum : (∑ i : Fin A.numCharts, sobolevHalfNormSq (d - 1) k (chartPullbackComplexL A i
        (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u)))) ≤ C ^ 2 * ‖u‖ ^ 2 := by
    have h1 := (Finset.sum_le_sum fun (i : Fin A.numCharts) _ ↦ hCi_bd i u).trans_eq
      (Finset.sum_mul (Finset.univ : Finset (Fin A.numCharts))
        (fun i ↦ Ci i ^ 2) (‖u‖ ^ 2)).symm
    have hC2 : ∑ i : Fin A.numCharts, Ci i ^ 2 ≤ C ^ 2 := by
      rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by simp [C]) 2
    exact h1.trans (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _))
  exact (Real.sqrt_le_sqrt (hsum.trans_eq (by ring))).trans_eq
    (Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg u)))

private lemma boundaryTraceComplexL_eq_re_add_I_im {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (k : ℕ) (u : WkpComplex volume Ω 2 (k + 1)) :
    boundaryTraceComplexL hd hΩ k u =
      Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.re) +
        Complex.I • Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.im) := by
  let σ := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  apply Lp.ext
  filter_upwards [re_boundaryTraceComplexL_ae hd hΩ k u, im_boundaryTraceComplexL_ae hd hΩ k u,
    Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 σ (boundaryTraceRealL hd hΩ k u.re))
      (Complex.I • Complex.ofRealCLM.compLpL 2 σ (boundaryTraceRealL hd hΩ k u.im)),
    Complex.ofRealCLM.coeFn_compLpL (boundaryTraceRealL hd hΩ k u.re),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 σ (boundaryTraceRealL hd hΩ k u.im)),
    Complex.ofRealCLM.coeFn_compLpL (boundaryTraceRealL hd hΩ k u.im)]
    with x hre him hadd hr1 hsm hi1
  rw [hadd, Pi.add_apply, hr1, hsm, Pi.smul_apply, smul_eq_mul, hi1]
  apply Complex.ext <;> simp [hre, him]

private lemma memSobolevHalf_chartPullback_ofReal {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ) (i : Fin A.numCharts)
    (v : TauCeti.Wkp volume Ω 2 (k + 1)) :
    MemSobolevHalf (d - 1) k (chartPullbackComplexL A i
        (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k v))) := by
  let tr := Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k v)
  have h1 : lpComplexReL volume (chartPullbackComplexL A i tr) =
      chartPullbackRealL A i (boundaryTraceRealL hd hΩ k v) := by
    rw [re_chartPullbackComplexL]; congr 1; apply Lp.ext
    filter_upwards [lpComplexReL_ae _ tr,
      Complex.ofRealCLM.coeFn_compLpL (boundaryTraceRealL hd hΩ k v)] with x hx1 hx2
    rw [hx1, hx2]; simp
  have h2 : lpComplexImL volume (chartPullbackComplexL A i tr) = 0 := by
    rw [im_chartPullbackComplexL]
    have him0 : lpComplexImL _ tr = 0 := by
      apply Lp.ext
      filter_upwards [lpComplexImL_ae _ tr,
        Complex.ofRealCLM.coeFn_compLpL (boundaryTraceRealL hd hΩ k v),
        Lp.coeFn_zero ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; simp
    rw [him0, map_zero]
  rw [memSobolevHalf_def, h1, h2]
  have h0 : MemRealSobolevHalf (d - 1) k 0 := by
    have h0c := (memSobolevHalf_def (d - 1) k 0).mp (memSobolevHalf_zero (d - 1) k)
    rw [map_zero] at h0c; exact h0c.1
  exact ⟨boundaryTraceRealL_mem_boundarySobolevHalfWith hd hΩ A k v i, h0⟩

/-- **Agranovich Theorem 5.1.7 (atlas-dependent complex form)**: complex Dirichlet boundary trace
`boundaryTraceComplexL` maps `W^{k+1,2}(Ω; ℂ)` into `H^{k+1/2}(∂Ω; ℂ)`. -/
theorem boundaryTraceComplexL_mem_boundarySobolevHalfWith {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (u : WkpComplex volume Ω 2 (k + 1)) :
    MemBoundarySobolevHalfWith A k (boundaryTraceComplexL hd hΩ k u) := by
  rw [memBoundarySobolevHalfWith_def]; intro i
  rw [boundaryTraceComplexL_eq_re_add_I_im hd hΩ k u, map_add, map_smul]
  exact memSobolevHalf_add (memSobolevHalf_chartPullback_ofReal hd hΩ A k i u.re)
    (memSobolevHalf_smul Complex.I (memSobolevHalf_chartPullback_ofReal hd hΩ A k i u.im))

/-- **Agranovich Theorem 5.1.7 (atlas-dependent complex norm bound)**:
`‖boundaryTraceComplexL hd hΩ k u‖_{H^{k+1/2}(∂Ω), A} ≤ C ‖u‖_{W^{k+1,2}(Ω)}`. -/
theorem exists_boundarySobolevHalfNormWith_boundaryTraceComplexL_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpComplex volume Ω 2 (k + 1),
      boundarySobolevHalfNormWith A k (boundaryTraceComplexL hd hΩ k u) ≤ C * ‖u‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_boundarySobolevHalfNormWith_boundaryTraceRealL_le hd hΩ A k
  refine ⟨2 * C₀, by positivity, fun u ↦ ?_⟩
  rw [boundaryTraceComplexL_eq_re_add_I_im hd hΩ k u]
  have hmem (v : TauCeti.Wkp volume Ω 2 (k + 1)) : MemBoundarySobolevHalfWith A k
      (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k v)) := by
    rw [memBoundarySobolevHalfWith_def]
    intro i; exact memSobolevHalf_chartPullback_ofReal hd hΩ A k i v
  calc boundarySobolevHalfNormWith A k
        (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.re) +
          Complex.I • Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.im))
      ≤ boundarySobolevHalfNormWith A k
            (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.re)) +
          boundarySobolevHalfNormWith A k
            (Complex.I • Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.im)) :=
        boundarySobolevHalfNormWith_add_le A k (hmem u.re)
          (memBoundarySobolevHalfWith_smul A k _ (hmem u.im))
    _ = boundarySobolevHalfNormWith A k
            (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.re)) +
          boundarySobolevHalfNormWith A k
            (Complex.ofRealCLM.compLpL 2 _ (boundaryTraceRealL hd hΩ k u.im)) := by
        rw [boundarySobolevHalfNormWith_smul, Complex.norm_I, one_mul]
    _ ≤ C₀ * ‖u.re‖ + C₀ * ‖u.im‖ := add_le_add (hbd u.re) (hbd u.im)
    _ ≤ C₀ * ‖u‖ + C₀ * ‖u‖ := add_le_add
        (mul_le_mul_of_nonneg_left (WkpComplex.norm_re_le u) hC₀.le)
        (mul_le_mul_of_nonneg_left (WkpComplex.norm_im_le u) hC₀.le)
    _ = 2 * C₀ * ‖u‖ := by ring

/-- **Agranovich Theorem 5.1.7 (canonical complex membership)**: complex Dirichlet boundary trace
`boundaryTraceComplexL` maps `W^{k+1,2}(Ω; ℂ)` into the canonical space `H^{k+1/2}(∂Ω; ℂ)`. -/
theorem boundaryTraceComplexL_mem_boundarySobolevHalf {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (u : WkpComplex volume Ω 2 (k + 1)) :
    MemBoundarySobolevHalf hd hΩ k (boundaryTraceComplexL hd hΩ k u) :=
  (memBoundarySobolevHalf_def hd hΩ k _).mpr
    (boundaryTraceComplexL_mem_boundarySobolevHalfWith hd hΩ (canonicalBoundaryAtlas hd hΩ) k u)

/-- **Agranovich Theorem 5.1.7 (canonical complex norm bound)**:
`‖boundaryTraceComplexL hd hΩ k u‖_{H^{k+1/2}(∂Ω)} ≤ C ‖u‖_{W^{k+1,2}(Ω)}`. -/
theorem exists_boundarySobolevHalfNorm_boundaryTraceComplexL_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpComplex volume Ω 2 (k + 1),
      boundarySobolevHalfNorm hd hΩ k (boundaryTraceComplexL hd hΩ k u) ≤ C * ‖u‖ := by
  simp_rw [boundarySobolevHalfNorm_def]
  simpa only [← boundarySobolevHalfNormWith_def] using
    exists_boundarySobolevHalfNormWith_boundaryTraceComplexL_le hd hΩ
      (canonicalBoundaryAtlas hd hΩ) k

/-- **Agranovich Theorem 5.1.9 (atlas-dependent complex normal trace membership)**: complex normal
derivative trace `normalDerivTraceComplexL` maps `W^{m+2,2}(Ω; ℂ)` into `H^{m+1/2}(∂Ω; ℂ)`. -/
theorem normalDerivTraceComplexL_mem_boundarySobolevHalfWith {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (m : ℕ) (u : WkpComplex volume Ω 2 (m + 2)) :
    MemBoundarySobolevHalfWith A m (normalDerivTraceComplexL hd hΩ m u) := by
  rw [normalDerivTraceComplexL_eq_boundaryTraceComplexL_normalExtension]
  exact boundaryTraceComplexL_mem_boundarySobolevHalfWith hd hΩ A m _

/-- **Agranovich Theorem 5.1.9 (atlas-dependent complex normal trace norm bound)**:
`‖normalDerivTraceComplexL hd hΩ m u‖_{H^{m+1/2}(∂Ω), A} ≤ C ‖u‖_{W^{m+2,2}(Ω)}`. -/
theorem exists_boundarySobolevHalfNormWith_normalDerivTraceComplexL_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpComplex volume Ω 2 (m + 2),
      boundarySobolevHalfNormWith A m (normalDerivTraceComplexL hd hΩ m u) ≤ C * ‖u‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_boundarySobolevHalfNormWith_boundaryTraceComplexL_le hd hΩ A m
  let C : ℝ := max (C₀ * ‖normalExtensionComplexL hd hΩ m‖) 1
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  rw [normalDerivTraceComplexL_eq_boundaryTraceComplexL_normalExtension]
  exact (hbd _).trans ((mul_le_mul_of_nonneg_left ((normalExtensionComplexL hd hΩ m).le_opNorm u)
    hC₀.le).trans ((mul_assoc C₀ _ ‖u‖).symm ▸
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)))

/-- **Agranovich Theorem 5.1.9 (canonical complex normal trace membership)**: complex normal
derivative trace `normalDerivTraceComplexL` maps `W^{m+2,2}(Ω; ℂ)` into the canonical space
`H^{m+1/2}(∂Ω; ℂ)`. -/
theorem normalDerivTraceComplexL_mem_boundarySobolevHalf {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    (u : WkpComplex volume Ω 2 (m + 2)) :
    MemBoundarySobolevHalf hd hΩ m (normalDerivTraceComplexL hd hΩ m u) :=
  (memBoundarySobolevHalf_def hd hΩ m _).mpr
    (normalDerivTraceComplexL_mem_boundarySobolevHalfWith hd hΩ (canonicalBoundaryAtlas hd hΩ) m u)

/-- **Agranovich Theorem 5.1.9 (canonical complex normal trace norm bound)**:
`‖normalDerivTraceComplexL hd hΩ m u‖_{H^{m+1/2}(∂Ω)} ≤ C ‖u‖_{W^{m+2,2}(Ω)}`. -/
theorem exists_boundarySobolevHalfNorm_normalDerivTraceComplexL_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpComplex volume Ω 2 (m + 2),
      boundarySobolevHalfNorm hd hΩ m (normalDerivTraceComplexL hd hΩ m u) ≤ C * ‖u‖ := by
  simp_rw [boundarySobolevHalfNorm_def]
  simpa only [← boundarySobolevHalfNormWith_def] using
    exists_boundarySobolevHalfNormWith_normalDerivTraceComplexL_le hd hΩ
      (canonicalBoundaryAtlas hd hΩ) m

/-- Non-vacuity witness on `B(0, 1) ⊂ ℝ³`: there exists `u ∈ W^{2,2}(B(0, 1); ℂ)` whose
normal-derivative trace belongs to `H^{1/2}(∂B(0, 1); ℂ)` with strictly positive
`boundarySobolevHalfNorm`. -/
theorem exists_nonzero_boundarySobolevHalf_unitBall3 :
    let ball3 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (hball : TauCeti.PDE.IsSmoothBoundedDomain (ball3 : Set (EuclideanSpace ℝ (Fin 3))))
      (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (ball3 : Set (EuclideanSpace ℝ (Fin 3))))),
      MemBoundarySobolevHalf (by decide : 2 ≤ 3) hball 0 f ∧
        0 < boundarySobolevHalfNorm (by decide : 2 ≤ 3) hball 0 f := by
  obtain ⟨hball, u, hne⟩ := exists_nonzero_normalDerivTrace_unitBall3
  refine ⟨hball, normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 u,
    normalDerivTraceComplexL_mem_boundarySobolevHalf (by decide : 2 ≤ 3) hball 0 u, ?_⟩
  have hmem := normalDerivTraceComplexL_mem_boundarySobolevHalf (by decide : 2 ≤ 3) hball 0 u
  refine lt_of_le_of_ne (boundarySobolevHalfNorm_nonneg (by decide : 2 ≤ 3) hball 0 _)
    fun h0 ↦ hne ((boundarySobolevHalfNorm_eq_zero_iff (by decide : 2 ≤ 3) hball 0 hmem).mp
      h0.symm)

end ComplexSobolev

end
