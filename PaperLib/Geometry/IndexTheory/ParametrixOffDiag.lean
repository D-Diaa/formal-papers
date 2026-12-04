/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.LocalLogInv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Off-Diagonal Parametrix Bounds and Uniform `L¹` Bounds

Proves off-diagonal `C^m` `O(t²)` derivative bounds for `parametrixTerm`, continuity helpers,
Gaussian scaling/tail lemmas, and uniform `L¹` bounds for
`formKernelHSNorm (parametrix C N t x z)`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (NormalFramePatch)

/-! ### 3. Off-diagonal `C^m` `O(t²)` bounds and continuity helpers -/

section OffDiagAndContinuity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- **Off-diagonal `C^m` `O(t²)` bound for a single parametrix term**:
if `Kx ⊆ Qx.frameCoord` is compact and `Kz ⊆ M` is closed and disjoint from `Qx.chartFromV '' Kx`,
then all `u`-derivatives up to order `m` of `kernelInFrame Qx Py (parametrixTerm C i N t) · z`
are bounded by `B * t²` uniformly for `t ∈ (0, T]`, `z ∈ Kz ∩ Py.frameSet`, and `u ∈ Kx`. -/
theorem exists_bound_iteratedFDeriv_parametrixTerm_offDiag [CompactSpace M]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord)
    {Kz : Set M} (hKz : IsClosed Kz)
    (hdisj : Disjoint (Qx.chartFromV '' Kx) Kz) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ z ∈ Kz, z ∈ Py.frameSet → ∀ u ∈ Kx, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py (parametrixTerm C i N t) u' z) u‖ ≤
        B * t ^ 2 := by
  classical
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let P := C.patch i
  let χ := C.cutoff i
  let KzP : Set M := Kz ∩ tsupport (C.pou i)
  have hKzP_comp : IsCompact KzP := (hKz.inter (isClosed_tsupport _)).isCompact
  have hKzP_sub : KzP ⊆ P.baseSet := fun _ hz ↦ C.tsupport_subset_baseSet i hz.2
  let Kv : Set V := P.chartToV '' KzP
  have hKv_comp : IsCompact Kv :=
    hKzP_comp.image_of_continuousOn
      (P.contMDiffOn_chartToV.continuousOn.mono (hKzP_sub.trans P.baseSet_subset_frameSet))
  let O : Set (V × V) :=
    {p : V × V | p.1 ∈ Qx.frameCoord ∧ p.2 ∈ P.baseCoord ∧
      (P.chartFromV p.2, Qx.chartFromV p.1) ∈ P.dom}
  have hO_open : IsOpen O := by
    have h1 : IsOpen (Qx.frameCoord ×ˢ P.baseCoord) := Qx.isOpen_frameCoord.prod P.isOpen_baseCoord
    have hcont : ContinuousOn (fun p : V × V ↦ (P.chartFromV p.2, Qx.chartFromV p.1))
        (Qx.frameCoord ×ˢ P.baseCoord) :=
      (P.contMDiffOn_chartFromV.continuousOn.comp continuousOn_snd
        fun _ (hp : _ ∈ Qx.frameCoord ×ˢ P.baseCoord) ↦ hp.2).prodMk
        (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuousOn_fst
          fun _ (hp : _ ∈ Qx.frameCoord ×ˢ P.baseCoord) ↦ hp.1)
    have hEq : O = (Qx.frameCoord ×ˢ P.baseCoord) ∩
        (fun p : V × V ↦ (P.chartFromV p.2, Qx.chartFromV p.1)) ⁻¹' P.dom := by
      ext p; simp [O, Set.mem_prod, and_assoc]
    rw [hEq]
    exact hcont.isOpen_inter_preimage h1 P.isOpen_dom
  let K_supp : Set (V × V) :=
    {p ∈ Kx ×ˢ Kv | (Qx.chartFromV p.1, P.chartFromV p.2) ∈ C.paramSupport i}
  have hK_supp_sub_O : K_supp ⊆ O := fun p hp ↦ by
    rcases hp.1.2 with ⟨z, hz, hz_eq⟩
    have hz_base : z ∈ P.baseSet := hKzP_sub hz
    have hdom : (P.chartFromV p.2, Qx.chartFromV p.1) ∈ P.dom :=
      C.paramSupport_subset_swap_dom i hp.2
    exact ⟨hKx_sub hp.1.1, hz_eq ▸ P.chartToV_mem_baseCoord hz_base, hdom⟩
  have hK_supp_comp : IsCompact K_supp := by
    have hcont : ContinuousOn (fun p : V × V ↦ (Qx.chartFromV p.1, P.chartFromV p.2))
        (Kx ×ˢ Kv) :=
      (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuousOn_fst
        fun _ (hp : _ ∈ Kx ×ˢ Kv) ↦ hKx_sub hp.1).prodMk
        (P.contMDiffOn_chartFromV.continuousOn.comp continuousOn_snd
          fun _ (hp : _ ∈ Kx ×ˢ Kv) ↦ by
            rcases hp.2 with ⟨z, hz, hz_eq⟩
            exact hz_eq ▸ P.chartToV_mem_baseCoord (hKzP_sub hz))
    have hcl : IsClosed K_supp :=
      hcont.preimage_isClosed_of_isClosed (hKx.prod hKv_comp).isClosed (C.isClosed_paramSupport i)
    exact (hKx.prod hKv_comp).of_isClosed_subset hcl fun _ hp ↦ hp.1
  let ψ : V × V → V := fun p ↦ P.logMap (P.chartFromV p.2, Qx.chartFromV p.1)
  have hψ_cd : ContDiffOn ℝ ∞ ψ O := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine P.contMDiffOn_logMap.comp ?_ fun _ (hp : _ ∈ O) ↦ hp.2.2
    exact (P.contMDiffOn_chartFromV.comp contDiff_snd.contMDiff.contMDiffOn
      fun _ (hp : _ ∈ O) ↦ hp.2.1).prodMk
      (Qx.contMDiffOn_chartFromV_frameCoord.comp contDiff_fst.contMDiff.contMDiffOn
        fun _ (hp : _ ∈ O) ↦ hp.1)
  -- Positive lower bound `δ > 0` for `‖ψ p‖` on the compact off-diagonal set `K_supp`.
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ > 0, ∀ p ∈ K_supp, δ ≤ ‖ψ p‖ := by
    by_cases hne : K_supp.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hK_supp_comp.exists_isMinOn hne
        (hψ_cd.continuousOn.norm.mono hK_supp_sub_O)
      have hpos : 0 < ‖ψ p₀‖ := by
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have heq : Qx.chartFromV p₀.1 = P.chartFromV p₀.2 :=
          (P.logMap_eq_zero_iff (hK_supp_sub_O hp₀).2.2).mp h0
        rcases hp₀.1.2 with ⟨z, hz, hzEq⟩
        have hz_eq : P.chartFromV p₀.2 = z := by
          rw [← hzEq]; exact P.chartFromV_chartToV (P.baseSet_subset_frameSet (hKzP_sub hz))
        exact Set.disjoint_left.mp hdisj ⟨p₀.1, hp₀.1.1, heq.trans hz_eq⟩ hz.1
      exact ⟨‖ψ p₀‖, hpos, fun p hp ↦ hmin hp⟩
    · exact ⟨1, one_pos, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  -- Smooth factor maps on `O` for each transport coefficient order `r : Fin (N + 1)`.
  have hpair_maps : MapsTo (fun p : V × V ↦ (p.2, ψ p)) O P.paramDom := fun p hp ↦ by
    rcases ((P.mem_dom_iff _).mp hp.2.2).2 with ⟨w, hw, hxw⟩
    change riemannianExp 𝓘(ℝ, E) M (P.chartFromV p.2) w = Qx.chartFromV p.1 at hxw
    refine ⟨hp.2.1, ?_⟩
    dsimp only [ψ]
    rw [← hxw, P.logMap_eq _ (P.chartFromV_mem_baseSet hp.2.1) w hw,
      Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hpair_cd : ContDiffOn ℝ ∞ (fun p : V × V ↦ (p.2, ψ p)) O :=
    contDiffOn_snd.prodMk hψ_cd
  have hjac_inv_cd : ContDiffOn ℝ ∞
      (fun p : V × V ↦ (Real.sqrt (P.jacobianCoord (p.2, ψ p)))⁻¹) O := by
    have hj : ContDiffOn ℝ ∞ (fun p : V × V ↦ Real.sqrt (P.jacobianCoord (p.2, ψ p))) O :=
      fun p hp ↦ (Real.contDiffAt_sqrt
        (P.jacobianCoord_pos (hpair_maps hp)).ne').comp_contDiffWithinAt
        p ((P.contDiffOn_jacobianCoord.comp hpair_cd hpair_maps) p hp)
    exact hj.inv fun p hp ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos (hpair_maps hp))).ne'
  have hQxP_cd : ContDiffOn ℝ ∞ (fun p : V × V ↦
      extMatrixAction (4 * k) (fun b a ↦ ⟪Qx.frame b (Qx.chartFromV p.1),
        P.frame a (Qx.chartFromV p.1)⟫_ℝ)) O :=
    (contDiff_extMatrixAction (4 * k)).comp_contDiffOn
      ((contDiffOn_frameInnerMatrix Qx P).comp contDiffOn_fst
        fun p hp ↦ ⟨hp.1, P.snd_mem_frameSet_of_mem_dom hp.2.2⟩)
  have hrad_cd : ContDiffOn ℝ ∞
      (fun p : V × V ↦ extMatrixAction (4 * k) (P.radialMat (p.2, ψ p))) O := by
    have hr : ContDiffOn ℝ ∞ P.radialMat P.paramDom := P.contDiffOn_radialMat
    exact (contDiff_extMatrixAction (4 * k)).comp_contDiffOn (hr.comp hpair_cd hpair_maps)
  let G : Fin (N + 1) → V × V → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
    fun r p ↦ (Real.sqrt (P.jacobianCoord (p.2, ψ p)))⁻¹ •
      ((extDegProj (4 * k) (2 * k)).comp
        ((extMatrixAction (4 * k) (fun b a ↦ ⟪Qx.frame b (Qx.chartFromV p.1),
            P.frame a (Qx.chartFromV p.1)⟫_ℝ)).comp
          ((extMatrixAction (4 * k) (P.radialMat (p.2, ψ p))).comp
            (χ (ψ p) • P.transportCoeffCoord r.1 (p.2, ψ p)))))
  have hG_cd : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (G r) O := fun r ↦
    hjac_inv_cd.smul (contDiffOn_const.clm_comp (hQxP_cd.clm_comp (hrad_cd.clm_comp
      ((χ.contDiff.comp_contDiffOn hψ_cd).smul
        ((P.contDiffOn_transportCoeffCoord r.1).comp hpair_cd hpair_maps)))))
  -- Off-diagonal Gaussian bound with weight `w(t) = ((4 * π * t)^(2k))⁻¹`.
  let w : ℝ → ℝ := fun t ↦ ((4 * Real.pi * t) ^ (2 * k))⁻¹
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by
    dsimp only [w]
    exact inv_nonneg.mpr (by rw [show 2 * k = 2 * k from rfl, pow_mul]; positivity)
  have hgauss_ann : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ t u v, (t, u, v) ∈ Set.Ioc 0 T ×ˢ K_supp → 0 < t →
      ∀ l ≤ m, w t * ‖iteratedFDeriv ℝ l (scaledGaussian (4 * k) t) (ψ (u, v))‖ ≤ Cg * t ^ 2 := by
    choose C_l hCl_nn hCl_le using fun l : Fin (m + 1) ↦
      inv_pow_mul_norm_iteratedFDeriv_scaledGaussian_annulus_le (4 * k) l.1 (2 * k) hδ_pos
    let Cmax : ℝ := ((4 * Real.pi) ^ (2 * k))⁻¹ * ∑ l : Fin (m + 1), C_l l
    refine ⟨Cmax, by
      have : 0 ≤ ∑ l : Fin (m + 1), C_l l := Finset.sum_nonneg fun l _ ↦ hCl_nn l
      positivity, fun t u v hS ht l hl ↦ ?_⟩
    have hw_eq : w t = ((4 * Real.pi) ^ (2 * k))⁻¹ * (t⁻¹) ^ (2 * k) := by
      dsimp only [w]; rw [mul_pow, mul_inv, inv_pow]
    rw [hw_eq, mul_assoc]
    have h1 := hCl_le ⟨l, Nat.lt_succ_of_le hl⟩ ht (ψ (u, v)) (hδ_le (u, v) hS.2)
    have h2 : C_l ⟨l, Nat.lt_succ_of_le hl⟩ ≤ ∑ r : Fin (m + 1), C_l r :=
      Finset.single_le_sum (f := C_l) (fun r _ ↦ hCl_nn r) (Finset.mem_univ _)
    calc ((4 * Real.pi) ^ (2 * k))⁻¹ *
            ((t⁻¹) ^ (2 * k) * ‖iteratedFDeriv ℝ l (scaledGaussian (4 * k) t) (ψ (u, v))‖)
        ≤ ((4 * Real.pi) ^ (2 * k))⁻¹ * (C_l ⟨l, Nat.lt_succ_of_le hl⟩ * t ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((4 * Real.pi) ^ (2 * k))⁻¹ * ((∑ r : Fin (m + 1), C_l r) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg t)) (by positivity)
      _ = Cmax * t ^ 2 := by dsimp only [Cmax]; ring
  choose B_r hBr_nn hBr_le using fun r : Fin (N + 1) ↦
    norm_iteratedFDeriv_smul_scaledGaussian_comp_le hO_open hK_supp_comp hK_supp_sub_O
      hψ_cd (hG_cd r) m hw_nn hgauss_ann
  obtain ⟨Corth, hCorth_nn, hCorth_le⟩ := opNorm_extMatrixAction_le_of_entry_le_one (4 * k)
  let Btot : ℝ := (Corth * ‖extDegProj (4 * k) (2 * k)‖) *
    ∑ r : Fin (N + 1), T ^ r.1 * B_r r
  have hBtot_nn : 0 ≤ Btot :=
    mul_nonneg (mul_nonneg hCorth_nn (norm_nonneg _))
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hBr_nn r))
  refine ⟨Btot, hBtot_nn, fun t ht z hzKz hzPy u huKx j hj ↦ ?_⟩
  by_cases hsupp : (Qx.chartFromV u, z) ∈ C.paramSupport i
  · have hz_tsupp : z ∈ tsupport (C.pou i) := C.snd_mem_tsupport_of_mem_paramSupport i hsupp
    have hz_base : z ∈ P.baseSet := C.tsupport_subset_baseSet i hz_tsupp
    let v : V := P.chartToV z
    have hv_eq : P.chartFromV v = z := P.chartFromV_chartToV (P.baseSet_subset_frameSet hz_base)
    have hpK : (u, v) ∈ K_supp := ⟨⟨huKx, ⟨z, ⟨hzKz, hz_tsupp⟩, rfl⟩⟩, by rwa [hv_eq]⟩
    have hpO : (u, v) ∈ O := hK_supp_sub_O hpK
    let Uv : Set V := {u' | (u', v) ∈ O}
    have hUv : IsOpen Uv := hO_open.preimage (continuous_id.prodMk continuous_const)
    have huUv : u ∈ Uv := hpO
    let Ry : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
        (ExteriorSpace (4 * k)) |>.flip
          ((extMatrixAction (4 * k) (fun b a ↦ ⟪P.frame b z, Py.frame a z⟫_ℝ)).comp
            (extDegProj (4 * k) (2 * k)))
    have hRy_norm : ‖Ry‖ ≤ Corth * ‖extDegProj (4 * k) (2 * k)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCorth_nn (norm_nonneg _)) fun L ↦ ?_
      have horth : ∀ b a, |⟪P.frame b z, Py.frame a z⟫_ℝ| ≤ 1 := fun b a ↦ by
        calc |⟪P.frame b z, Py.frame a z⟫_ℝ|
            ≤ ‖P.frame b z‖ * ‖Py.frame a z‖ := abs_real_inner_le_norm _ _
          _ = 1 * 1 := by
              rw [P.orthonormal z (P.baseSet_subset_frameSet hz_base) |>.1 b,
                Py.orthonormal z hzPy |>.1 a]
          _ = 1 := one_mul 1
      calc ‖Ry L‖
          = ‖L.comp ((extMatrixAction (4 * k) (fun b a ↦ ⟪P.frame b z, Py.frame a z⟫_ℝ)).comp
              (extDegProj (4 * k) (2 * k)))‖ := rfl
        _ ≤ ‖L‖ * ‖(extMatrixAction (4 * k) (fun b a ↦ ⟪P.frame b z, Py.frame a z⟫_ℝ)).comp
              (extDegProj (4 * k) (2 * k))‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖L‖ * (‖extMatrixAction (4 * k) (fun b a ↦ ⟪P.frame b z, Py.frame a z⟫_ℝ)‖ *
              ‖extDegProj (4 * k) (2 * k)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg L)
        _ ≤ ‖L‖ * (Corth * ‖extDegProj (4 * k) (2 * k)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hCorth_le _ horth) (norm_nonneg _)) (norm_nonneg L)
        _ = Corth * ‖extDegProj (4 * k) (2 * k)‖ * ‖L‖ := by ring
    let f : Fin (N + 1) → V → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun r u' ↦ (C.pou i z * w t * t ^ r.1) • (scaledGaussian (4 * k) t (ψ (u', v)) • G r (u', v))
    have hloc_eq : (fun u' ↦ kernelInFrame Qx Py (parametrixTerm C i N t) u' z) =ᶠ[𝓝 u]
        fun u' ↦ Ry (∑ r : Fin (N + 1), f r u') := by
      filter_upwards [hUv.mem_nhds huUv] with u' hu'
      have hdom' : (z, Qx.chartFromV u') ∈ P.dom := by rw [← hv_eq]; exact hu'.2.2
      rw [kernelInFrame_of_mem Qx Py _ hu'.1 hzPy,
        parametrixTerm_of_mem_dom C i N t hdom', frameKernelCoord_smul,
        frameKernelCoord_extEndToFormKernel_change Qx Py P (Qx.chartFromV_mem_frameSet hu'.1)
          hzPy (P.snd_mem_frameSet_of_mem_dom hdom') (P.baseSet_subset_frameSet hz_base)]
      dsimp only [Ry, f, G, w, ψ, v, P, χ,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
      rw [localParametrixFrameEnd_def, localParametrixPoly_def, hv_eq,
        ← Fin.sum_univ_eq_sum_range (fun r ↦ (t ^ r) •
          (C.patch i).transportCoeffCoord r
            ((C.patch i).chartToV z, (C.patch i).logMap (z, Qx.chartFromV u'))),
        Finset.smul_sum]
      ext α S
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine congrArg (fun x : ExteriorSpace (4 * k) ↦ x S) (Finset.sum_congr rfl fun r _ ↦ ?_)
      congr 1; ring
    have hgv : ContDiffOn ℝ ∞ (fun u' ↦ scaledGaussian (4 * k) t (ψ (u', v))) Uv :=
      (contDiff_scaledGaussian (4 * k) t).comp_contDiffOn
        (hψ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz)
    have hGv : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (fun u' ↦ G r (u', v)) Uv := fun r ↦
      (hG_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hcd_f : ∀ r : Fin (N + 1), ContDiffAt ℝ ∞ (f r) u := fun r ↦
      contDiffAt_const_smul_prod hUv huUv _ hgv (hGv r)
    have hsum_cd : ContDiffAt ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f r u') u :=
      (ContDiffAt.sum fun r _ ↦ hcd_f r).of_le (by simp)
    rw [(hloc_eq.iteratedFDeriv ℝ j).eq_of_nhds,
      show (fun u' ↦ Ry (∑ r : Fin (N + 1), f r u')) =
        Ry ∘ (fun u' ↦ ∑ r : Fin (N + 1), f r u') from rfl,
      Ry.iteratedFDeriv_comp_left hsum_cd le_rfl]
    calc ‖Ry.compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f r u') u)‖
        ≤ ‖Ry‖ * ‖iteratedFDeriv ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f r u') u‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ (Corth * ‖extDegProj (4 * k) (2 * k)‖) *
            ∑ r : Fin (N + 1), ‖iteratedFDeriv ℝ j (f r) u‖ := by
          refine mul_le_mul hRy_norm ?_ (norm_nonneg _) (mul_nonneg hCorth_nn (norm_nonneg _))
          rw [iteratedFDeriv_fun_sum_apply fun r _ ↦ (hcd_f r).of_le (by simp)]
          exact norm_sum_le _ _
      _ ≤ (Corth * ‖extDegProj (4 * k) (2 * k)‖) *
            ∑ r : Fin (N + 1), (T ^ r.1 * B_r r) * t ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_)
            (mul_nonneg hCorth_nn (norm_nonneg _))
          have hc_nn : 0 ≤ C.pou i z * w t * t ^ r.1 :=
            mul_nonneg (mul_nonneg (C.pou.nonneg i z) (hw_nn t)) (pow_nonneg ht.1.le _)
          rw [norm_iteratedFDeriv_const_smul_prod hUv huUv hc_nn hgv (hGv r) j]
          have hpou1 : C.pou i z ≤ 1 := C.pou.le_one i z
          have htpow : t ^ r.1 ≤ T ^ r.1 := pow_le_pow_left₀ ht.1.le ht.2 _
          have hbr := hBr_le r t u v ⟨ht, hpK⟩ ht.1 hpK j hj
          calc C.pou i z * w t * t ^ r.1 *
                  ‖iteratedFDeriv ℝ j (fun u' ↦ scaledGaussian (4 * k) t (ψ (u', v)) •
                    G r (u', v)) u‖
              = C.pou i z * t ^ r.1 * (w t * ‖iteratedFDeriv ℝ j
                  (fun u' ↦ scaledGaussian (4 * k) t (ψ (u', v)) • G r (u', v)) u‖) := by ring
            _ ≤ 1 * T ^ r.1 * (B_r r * t ^ 2) :=
                mul_le_mul (mul_le_mul hpou1 htpow (pow_nonneg ht.1.le _) zero_le_one)
                  hbr (mul_nonneg (hw_nn t) (norm_nonneg _)) (by positivity)
            _ = T ^ r.1 * B_r r * t ^ 2 := by ring
      _ = Btot * t ^ 2 := by dsimp only [Btot]; rw [← Finset.sum_mul]; ring
  · have hopen : IsOpen {u' ∈ Qx.frameCoord | (Qx.chartFromV u', z) ∉ C.paramSupport i} :=
      (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.prodMk
        continuousOn_const).isOpen_inter_preimage Qx.isOpen_frameCoord
        (C.isClosed_paramSupport i).isOpen_compl
    have hev : (fun u' ↦ kernelInFrame Qx Py (parametrixTerm C i N t) u' z) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hKx_sub huKx, hsupp⟩] with u' hu'
      rw [kernelInFrame_of_mem Qx Py _ hu'.1 hzPy,
        parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hu'.2, frameKernelCoord_zero]
      rfl
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hBtot_nn (sq_nonneg t)

/-- Continuity of `formToExtFrame P.frame p α` on `P.frameSet` for any `C^0` form `α`. -/
theorem continuousOn_formToExtFrame_of_isSmoothForm (P : NormalFramePatch hdim o) {p : ℕ}
    {α : RoughForm 𝓘(ℝ, E) M ℝ p} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    ContinuousOn (formToExtFrame P.frame p α) P.frameSet := by
  let _ : IsManifold 𝓘(ℝ, E) (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hEq : formToExtFrame P.frame p α = fun y ↦
      ∑ S : Finset (Fin (4 * k)), (formToExtFrame P.frame p α y S) • extBasis S :=
    funext fun y ↦ by
      ext S
      simp [extBasis_apply]
  rw [hEq]
  refine continuousOn_finsetSum _ fun S _ ↦ ?_
  have hS : (fun y ↦ formToExtFrame P.frame p α y S • extBasis S) = fun y ↦
      (if h : S.card = p then
        α y (fun i ↦ P.frame (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, h⟩ i) y) else 0) •
        extBasis S :=
    funext fun y ↦ congrArg (· • extBasis S) (formToExtFrame_apply_coord P.frame p α y S)
  rw [hS]
  by_cases hcard : S.card = p
  · simp only [hcard, ↓reduceDIte]
    have hcoeff : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 0
        (fun y ↦ α y (fun i ↦ P.frame (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩ i) y))
        P.frameSet := by
      let Ealt := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] (Bundle.Trivial M ℝ x)
      have hαb : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] ℝ)) 0
          (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] ℝ) (E := Ealt) y (α y)) P.frameSet :=
        hα.contMDiff.contMDiffOn
      have happly := ContMDiffOn.continuousAlternatingMap_bundle_apply
        (b := id) (v := fun i y ↦ P.frame (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩ i) y) hαb
        (fun i ↦ (P.isLocalFrame.contMDiffOn
          (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩ i)).of_le (by simp))
      exact fun y hy ↦ (contMDiffWithinAt_totalSpace_iff.1 (happly y hy)).2
    exact hcoeff.continuousOn.smul continuousOn_const
  · simp only [hcard, ↓reduceDIte, zero_smul]
    exact continuousOn_const

end OffDiagAndContinuity

theorem isFiniteMeasure_riemannianVolume {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) :=
  ⟨isCompact_univ.measure_lt_top⟩

section OffDiagAndContinuity2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

theorem continuous_formKernelHSNorm_of_continuousOn
    (C : NormalFrameCover hdim o)
    {A : (x y : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hA : ∀ i j : Fin C.numPatches, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame (C.patch i) (C.patch j) A p.1 ((C.patch j).chartFromV p.2))
      ((C.patch i).frameCoord ×ˢ (C.patch j).frameCoord)) :
    Continuous (fun p : M × M ↦ formKernelHSNorm (A p.1 p.2)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  obtain ⟨i, hi⟩ := C.exists_mem_support x₀
  obtain ⟨j, hj⟩ := C.exists_mem_support y₀
  let Pi := C.patch i
  let Pj := C.patch j
  have hx₀ : x₀ ∈ Pi.frameSet := Pi.baseSet_subset_frameSet (C.support_subset_baseSet i hi)
  have hy₀ : y₀ ∈ Pj.frameSet := Pj.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  have hcont_c : ContinuousOn (fun p : M × M ↦
      kernelInFrame Pi Pj A (Pi.chartToV p.1) (Pj.chartFromV (Pj.chartToV p.2)))
      (Pi.frameSet ×ˢ Pj.frameSet) :=
    (hA i j).comp
      ((Pi.contMDiffOn_chartToV.continuousOn.comp continuousOn_fst
        fun _ (hp : _ ∈ Pi.frameSet ×ˢ Pj.frameSet) ↦ hp.1).prodMk
        (Pj.contMDiffOn_chartToV.continuousOn.comp continuousOn_snd
          fun _ (hp : _ ∈ Pi.frameSet ×ˢ Pj.frameSet) ↦ hp.2))
      fun _ (hp : _ ∈ Pi.frameSet ×ˢ Pj.frameSet) ↦
        ⟨Pi.chartToV_mem_frameCoord hp.1, Pj.chartToV_mem_frameCoord hp.2⟩
  have hsum_c : ContinuousOn (fun p : M × M ↦
      Real.sqrt (∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
      ‖kernelInFrame Pi Pj A (Pi.chartToV p.1) (Pj.chartFromV (Pj.chartToV p.2))
        (extBasis s.1)‖ ^ 2)) (Pi.frameSet ×ˢ Pj.frameSet) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum _ fun s _ ↦
        (((ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k))
          (extBasis s.1)).continuous.comp_continuousOn
          hcont_c).norm).pow 2)
  refine (hsum_c.continuousAt ((Pi.isOpen_frameSet.prod Pj.isOpen_frameSet).mem_nhds
    ⟨hx₀, hy₀⟩)).congr ?_
  filter_upwards [(Pi.isOpen_frameSet.prod Pj.isOpen_frameSet).mem_nhds ⟨hx₀, hy₀⟩] with p hp
  have hsq := formKernelHSNorm_sq_eq_sum_frameKernelCoord Pi Pj hp.1 hp.2 (A p.1 p.2)
  rw [← Real.sqrt_sq (formKernelHSNorm_nonneg (A p.1 p.2)), hsq]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Pj.chartFromV_chartToV hp.2,
    kernelInFrame_of_mem Pi Pj A (Pi.chartToV_mem_frameCoord hp.1) hp.2]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Pi.frameSet), x' = p.1 →
      frameKernelCoord Pi Pj hx' hp.2 (A x' p.2) =
        frameKernelCoord Pi Pj hp.1 hp.2 (A p.1 p.2) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Pi.chartFromV_chartToV hp.1)]

theorem continuous_parametrix_apply [CompactSpace M] (C : NormalFrameCover hdim o) (N : ℕ)
    {t : ℝ} (ht : 0 < t) (x : M) {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    Continuous (fun z ↦ parametrix C N t x z (α z)) := by
  obtain ⟨i, hi⟩ := C.exists_mem_support x
  let Qx := C.patch i
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet i hi)
  have heq : (fun z ↦ parametrix C N t x z (α z)) =
      (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap ∘
        fun z ↦ formToExt (Qx.frameBasisAt hx) (2 * k) (parametrix C N t x z (α z)) :=
    funext fun z ↦ (extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) _).symm
  rw [heq]
  refine (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap.continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨j, hj⟩ := C.exists_mem_support z₀
  let Py := C.patch j
  have hz₀ : z₀ ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  have hK_c : ContinuousOn (fun z ↦ kernelInFrame Qx Py (parametrix C N t) (Qx.chartToV x) z)
      Py.frameSet := by
    have hj_c := (contDiffOn_kernelInFrame_parametrix_joint C N Qx Py).continuousOn
    have hcomp := hj_c.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk Py.contMDiffOn_chartToV.continuousOn))
      fun z hz ↦ ⟨ht, Qx.chartToV_mem_frameCoord hx, Py.chartToV_mem_frameCoord hz⟩
    exact hcomp.congr fun z hz ↦ by
      simp only [Function.comp_apply, Py.chartFromV_chartToV hz]; rfl
  have hα_c : ContinuousOn (formToExtFrame Py.frame (2 * k) α) Py.frameSet :=
    continuousOn_formToExtFrame_of_isSmoothForm Py hα
  have heval : ContinuousOn (fun z ↦
      kernelInFrame Qx Py (parametrix C N t) (Qx.chartToV x) z
        (formToExtFrame Py.frame (2 * k) α z)) Py.frameSet :=
    hK_c.clm_apply hα_c
  refine (heval.continuousAt (Py.isOpen_frameSet.mem_nhds hz₀)).congr ?_
  filter_upwards [Py.isOpen_frameSet.mem_nhds hz₀] with z hz
  rw [frameKernelCoord_comp_apply Qx Py hx hz,
    formToExtFrame_eq_formToExt Py.isLocalFrame Py.orthonormal (2 * k) α hz,
    frameOrthonormalBasis_eq_frameBasisAt Py,
    kernelInFrame_of_mem Qx Py _ (Qx.chartToV_mem_frameCoord hx) hz]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
      frameKernelCoord Qx Py hx' hz (parametrix C N t x' z) =
        frameKernelCoord Qx Py hx hz (parametrix C N t x z) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.chartFromV_chartToV hx)]

theorem continuous_parametrixTerm_apply [CompactSpace M] (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) {t : ℝ} (ht : 0 < t) (x : M)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    Continuous (fun z ↦ parametrixTerm C i N t x z (α z)) := by
  let _ := ht
  let P := C.patch i
  obtain ⟨r, hr⟩ := C.exists_mem_support x
  let Qx := C.patch r
  have hxQ : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet r hr)
  have heq : (fun z ↦ parametrixTerm C i N t x z (α z)) =
      (extToForm (Qx.frameBasisAt hxQ) (2 * k)).toContinuousLinearMap ∘
        fun z ↦ formToExt (Qx.frameBasisAt hxQ) (2 * k) (parametrixTerm C i N t x z (α z)) :=
    funext fun z ↦ (extToForm_formToExt (Qx.frameBasisAt hxQ) (2 * k) _).symm
  rw [heq]
  refine (extToForm (Qx.frameBasisAt hxQ) (2 * k)).toContinuousLinearMap.continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hdom : (z₀, x) ∈ P.dom
  · have hopen : IsOpen {z : M | (z, x) ∈ P.dom} :=
      P.isOpen_dom.preimage (continuous_id.prodMk continuous_const)
    have hlog_c : ContinuousOn (fun z ↦ (P.chartToV z, P.logMap (z, x))) {z : M | (z, x) ∈ P.dom} :=
      (P.contMDiffOn_chartToV.continuousOn.mono fun z hz ↦
          P.baseSet_subset_frameSet ((P.mem_dom_iff (z, x)).mp hz).1).prodMk
        (P.contMDiffOn_logMap.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hz ↦ hz)
    have hmaps : MapsTo (fun z ↦ (P.chartToV z, P.logMap (z, x)))
        {z : M | (z, x) ∈ P.dom} P.paramDom := fun z hz ↦ by
      rcases ((P.mem_dom_iff (z, x)).mp hz).2 with ⟨w, hw, hxw⟩
      change riemannianExp 𝓘(ℝ, E) M z w = x at hxw
      refine ⟨P.chartToV_mem_baseCoord ((P.mem_dom_iff (z, x)).mp hz).1, ?_⟩
      dsimp only
      rw [← hxw, P.logMap_eq z ((P.mem_dom_iff (z, x)).mp hz).1 w hw, Metric.mem_ball,
        dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hend_c : ContinuousOn (fun z ↦ localParametrixFrameEnd C i N t
        (P.chartToV z, P.logMap (z, x))) {z : M | (z, x) ∈ P.dom} :=
      (contDiffOn_localParametrixFrameEnd C i N t).continuousOn.comp hlog_c hmaps
    have hα_c : ContinuousOn (formToExtFrame P.frame (2 * k) α) {z : M | (z, x) ∈ P.dom} :=
      (continuousOn_formToExtFrame_of_isSmoothForm P hα).mono fun z hz ↦
        P.baseSet_subset_frameSet ((P.mem_dom_iff (z, x)).mp hz).1
    let Mx : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
      (extDegProj (4 * k) (2 * k)).comp
        (extMatrixAction (4 * k) (fun b a ↦ ⟪Qx.frame b x, P.frame a x⟫_ℝ))
    have hval_c : ContinuousOn (fun z ↦ (C.pou i z) •
        Mx (localParametrixFrameEnd C i N t (P.chartToV z, P.logMap (z, x))
          (formToExtFrame P.frame (2 * k) α z))) {z : M | (z, x) ∈ P.dom} :=
      (C.pou i).2.continuous.continuousOn.smul
        (Mx.continuous.comp_continuousOn (hend_c.clm_apply hα_c))
    refine (hval_c.continuousAt (hopen.mem_nhds hdom)).congr ?_
    filter_upwards [hopen.mem_nhds hdom] with z hz
    have hz_base : z ∈ P.baseSet := ((P.mem_dom_iff (z, x)).mp hz).1
    have hxP : x ∈ P.frameSet := P.snd_mem_frameSet_of_mem_dom hz
    rw [parametrixTerm_of_mem_dom C i N t hz, smul_apply, map_smul,
      extEndToFormKernel_eq_extMatrixAction_left (P.frameBasisAt hxP) (Qx.frameBasisAt hxQ),
      extEndToFormKernel_apply, formToExt_extToForm,
      formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) α
        (P.baseSet_subset_frameSet hz_base), frameOrthonormalBasis_eq_frameBasisAt P]
    simp only [Mx, P, ContinuousLinearMap.comp_apply, NormalFramePatch.frameBasisAt_apply]
  · have hnot : (x, z₀) ∉ C.paramSupport i := fun hm ↦ hdom (C.paramSupport_subset_swap_dom i hm)
    have hopen : IsOpen {z : M | (x, z) ∉ C.paramSupport i} :=
      (C.isClosed_paramSupport i).isOpen_compl.preimage (continuous_const.prodMk continuous_id)
    refine (continuousAt_const (y := (0 : ExteriorSpace (4 * k)))).congr ?_
    filter_upwards [hopen.mem_nhds hnot] with z hz
    rw [parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hz, zero_apply, map_zero]

end OffDiagAndContinuity2

/-! ### 4. Uniform `L¹` bound and uniform approximate identity for `parametrix C N` -/

section L1AndApproxIdentity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

theorem scaledGaussian_pos (n : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    0 < scaledGaussian n t v := by
  rw [scaledGaussian_def]
  exact stdGaussian_pos n _

theorem setIntegral_scaledGaussian_smul_eq (k : ℕ) {t r : ℝ} (ht : 0 < t)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin (4 * k)) → F) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) r,
        (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) • f ξ =
      ∫ w : EuclideanSpace ℝ (Fin (4 * k)),
        (((4 * Real.pi) ^ (2 * k))⁻¹ * stdGaussian (4 * k) w) •
          Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) r) f
            (Real.sqrt t • w) := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_pow : s ^ Module.finrank ℝ V = t ^ (2 * k) := by
    rw [finrank_euclideanSpace_fin, show 4 * k = 2 * (2 * k) by omega, pow_mul,
      Real.sq_sqrt ht.le]
  let g : V → F := Set.indicator (Metric.ball (0 : V) r)
    (fun ξ ↦ (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) • f ξ)
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure V) g s
    (hR := hs_pos.le)
  have hinv : ∫ ξ, g ξ = (s ^ Module.finrank ℝ V) • ∫ w, g (s • w) := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hs_pos.ne'), one_smul]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  change ∫ ξ, g ξ = _
  rw [hinv, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  rw [hs_pow]
  dsimp only [g]
  by_cases hw : s • w ∈ Metric.ball (0 : V) r
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, smul_smul]
    congr 1
    rw [scaledGaussian_def, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, mul_pow, mul_inv]
    have ht_ne : t ^ (2 * k) ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp [ht_ne]
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, smul_zero, smul_zero]

theorem integral_inv_four_pi_pow_mul_scaledGaussian_eq_one (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : EuclideanSpace ℝ (Fin (4 * k)),
      ((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ = 1 := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_pow : s ^ Module.finrank ℝ V = t ^ (2 * k) := by
    rw [finrank_euclideanSpace_fin, show 4 * k = 2 * (2 * k) by omega, pow_mul,
      Real.sq_sqrt ht.le]
  let g : V → ℝ := fun ξ ↦ ((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure V) g s
    (hR := hs_pos.le)
  have hinv : ∫ ξ, g ξ = (s ^ Module.finrank ℝ V) * ∫ w, g (s • w) := by
    simpa only [smul_eq_mul] using
      (by rw [hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hs_pos.ne'), one_smul] :
        ∫ ξ, g ξ = (s ^ Module.finrank ℝ V) • ∫ w, g (s • w))
  change ∫ ξ, g ξ = 1
  rw [hinv, hs_pow, ← integral_const_mul]
  have hEq : (fun w : V ↦ t ^ (2 * k) * g (s • w)) =
      fun w ↦ ((4 * Real.pi) ^ (2 * k))⁻¹ * stdGaussian (4 * k) w := funext fun w ↦ by
    dsimp only [g]
    rw [scaledGaussian_def, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, mul_pow, mul_inv]
    have ht_ne : t ^ (2 * k) ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp [ht_ne]
  rw [hEq, integral_inv_four_pi_pow_mul_stdGaussian]

theorem exists_radius_gaussian_tail_lt (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ∫ w in (Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) R)ᶜ,
        ((4 * Real.pi) ^ (2 * k))⁻¹ * stdGaussian (4 * k) w < ε := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let g : V → ℝ := fun w ↦ ((4 * Real.pi) ^ (2 * k))⁻¹ * stdGaussian (4 * k) w
  have hg_int : Integrable g := (integrable_stdGaussian (4 * k)).const_mul _
  let F : ℕ → V → ℝ := fun n ↦ Set.indicator (Metric.ball (0 : V) (n + 1 : ℝ))ᶜ g
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦
    hg_int.aestronglyMeasurable.indicator Metric.isOpen_ball.isClosed_compl.measurableSet
  have hF_le : ∀ n, ∀ᵐ w ∂(volume : Measure V), ‖F n w‖ ≤ g w := fun n ↦ ae_of_all _ fun w ↦ by
    dsimp only [F]
    by_cases hw : w ∈ (Metric.ball (0 : V) (n + 1 : ℝ))ᶜ
    · rw [Set.indicator_of_mem hw,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (stdGaussian_pos _ _).le)]
    · rw [Set.indicator_of_notMem hw, norm_zero]
      exact mul_nonneg (by positivity) (stdGaussian_pos _ _).le
  have hF_lim : ∀ᵐ w ∂(volume : Measure V), Tendsto (fun n ↦ F n w) atTop (𝓝 0) :=
    ae_of_all _ fun w ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hnot : w ∉ (Metric.ball (0 : V) (n + 1 : ℝ))ᶜ := by
        rw [Set.mem_compl_iff, not_not, Metric.mem_ball, dist_zero_right]
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (Set.indicator_of_notMem hnot g).symm
  have htend := tendsto_integral_of_dominated_convergence g hF_meas hg_int hF_le hF_lim
  simp only [integral_zero] at htend
  have hev := (Metric.tendsto_atTop.mp htend) ε hε
  rcases hev with ⟨N, hN⟩
  refine ⟨(N + 1 : ℝ), by positivity, ?_⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun w ↦ Set.indicator_nonneg
    (fun _ _ ↦ mul_nonneg (by positivity) (stdGaussian_pos _ _).le) w)] at h1
  rwa [integral_indicator Metric.isOpen_ball.isClosed_compl.measurableSet] at h1

theorem exists_bound_hsNorm_parametrixTerm_offDiag [CompactSpace M]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ) {T : ℝ} (hT : 0 < T)
    (Qx : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord)
    {Kz : Set M} (hKz : IsClosed Kz)
    (hdisj : Disjoint (Qx.chartFromV '' Kx) Kz) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ z ∈ Kz, ∀ u ∈ Kx,
      formKernelHSNorm (parametrixTerm C i N t (Qx.chartFromV u) z) ≤ B * t ^ 2 := by
  obtain ⟨B₀, hB₀_nn, hB₀_le⟩ :=
    exists_bound_iteratedFDeriv_parametrixTerm_offDiag C i N 0 hT Qx (C.patch i) hKx hKx_sub
      hKz hdisj
  let cdim : ℝ := Real.sqrt (Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k)))
  refine ⟨cdim * B₀, mul_nonneg (Real.sqrt_nonneg _) hB₀_nn, fun t ht z hzKz u huKx ↦ ?_⟩
  by_cases hz_fr : z ∈ (C.patch i).frameSet
  · have h1 := formKernelHSNorm_le_of_frameKernelCoord Qx (C.patch i)
      (Qx.chartFromV_mem_frameSet (hKx_sub huKx)) hz_fr
      (parametrixTerm C i N t (Qx.chartFromV u) z)
    have h2 := hB₀_le t ht z hzKz hz_fr u huKx 0 le_rfl
    rw [norm_iteratedFDeriv_zero, kernelInFrame_of_mem Qx (C.patch i) _ (hKx_sub huKx) hz_fr] at h2
    calc formKernelHSNorm (parametrixTerm C i N t (Qx.chartFromV u) z)
        ≤ cdim * ‖frameKernelCoord Qx (C.patch i) (Qx.chartFromV_mem_frameSet (hKx_sub huKx))
            hz_fr (parametrixTerm C i N t (Qx.chartFromV u) z)‖ := h1
      _ ≤ cdim * (B₀ * t ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = cdim * B₀ * t ^ 2 := by ring
  · have hnot : (Qx.chartFromV u, z) ∉ C.paramSupport i := fun hmem ↦
      hz_fr ((C.patch i).baseSet_subset_frameSet
        (((C.patch i).mem_dom_iff (z, Qx.chartFromV u)).mp
          (C.paramSupport_subset_swap_dom i hmem)).1)
    rw [parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot, formKernelHSNorm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB₀_nn) (sq_nonneg t)


theorem continuous_formKernelHSNorm_parametrixTerm [CompactSpace M]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Continuous (fun z ↦ formKernelHSNorm (parametrixTerm C i N t x z)) := by
  let _ := ht
  let P := C.patch i
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hdom : (z₀, x) ∈ P.dom
  · have hopen : IsOpen {z : M | (z, x) ∈ P.dom} :=
      P.isOpen_dom.preimage (continuous_id.prodMk continuous_const)
    have hlog_c : ContinuousOn (fun z ↦ (P.chartToV z, P.logMap (z, x))) {z : M | (z, x) ∈ P.dom} :=
      (P.contMDiffOn_chartToV.continuousOn.mono fun z hz ↦
          P.baseSet_subset_frameSet ((P.mem_dom_iff (z, x)).mp hz).1).prodMk
        (P.contMDiffOn_logMap.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hz ↦ hz)
    have hmaps : MapsTo (fun z ↦ (P.chartToV z, P.logMap (z, x)))
        {z : M | (z, x) ∈ P.dom} P.paramDom := fun z hz ↦ by
      rcases ((P.mem_dom_iff (z, x)).mp hz).2 with ⟨w, hw, hxw⟩
      change riemannianExp 𝓘(ℝ, E) M z w = x at hxw
      refine ⟨P.chartToV_mem_baseCoord ((P.mem_dom_iff (z, x)).mp hz).1, ?_⟩
      dsimp only
      rw [← hxw, P.logMap_eq z ((P.mem_dom_iff (z, x)).mp hz).1 w hw, Metric.mem_ball,
        dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hend_c : ContinuousOn (fun z ↦ localParametrixFrameEnd C i N t
        (P.chartToV z, P.logMap (z, x))) {z : M | (z, x) ∈ P.dom} :=
      (contDiffOn_localParametrixFrameEnd C i N t).continuousOn.comp hlog_c hmaps
    have hsum_c : ContinuousOn (fun z ↦ |C.pou i z| * Real.sqrt
        (∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
          ‖extDegProj (4 * k) (2 * k) (localParametrixFrameEnd C i N t
            (P.chartToV z, P.logMap (z, x)) (extBasis s.1))‖ ^ 2)) {z : M | (z, x) ∈ P.dom} :=
      ((C.pou i).2.continuous.abs.continuousOn).mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_finsetSum _ fun s _ ↦
            (((extDegProj (4 * k) (2 * k)).continuous.comp_continuousOn
              ((ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k))
                (extBasis s.1)).continuous.comp_continuousOn hend_c)).norm).pow 2))
    refine (hsum_c.continuousAt (hopen.mem_nhds hdom)).congr ?_
    filter_upwards [hopen.mem_nhds hdom] with z hz
    have hz_base : z ∈ P.baseSet := ((P.mem_dom_iff (z, x)).mp hz).1
    have hxP : x ∈ P.frameSet := P.snd_mem_frameSet_of_mem_dom hz
    rw [parametrixTerm_of_mem_dom C i N t hz, formKernelHSNorm_smul]
    congr 1
    rw [← Real.sqrt_sq (formKernelHSNorm_nonneg _),
      formKernelHSNorm_sq_eq_sum_frameKernelCoord P P hxP (P.baseSet_subset_frameSet hz_base),
      frameKernelCoord_extEndToFormKernel]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcard : s.1.card = 2 * k := s.2
    simp only [P, ContinuousLinearMap.comp_apply, extDegProj_apply_extBasis, hcard, ↓reduceIte]
  · have hnot : (x, z₀) ∉ C.paramSupport i := fun hm ↦ hdom (C.paramSupport_subset_swap_dom i hm)
    have hopen : IsOpen {z : M | (x, z) ∉ C.paramSupport i} :=
      (C.isClosed_paramSupport i).isOpen_compl.preimage (continuous_const.prodMk continuous_id)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hnot] with z hz
    rw [parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hz, formKernelHSNorm_zero]

private theorem exists_bound_integral_formKernelHSNorm_parametrixTerm [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ x : M,
      Integrable (fun z ↦ formKernelHSNorm (parametrixTerm C i N t x z))
        (riemannianVolume 𝓘(ℝ, E) M) ∧
      ∫ z, formKernelHSNorm (parametrixTerm C i N t x z) ∂riemannianVolume 𝓘(ℝ, E) M ≤ B := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let P := C.patch i
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let cdim : ℝ := Real.sqrt (Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k)))
  have hint : ∀ t > 0, ∀ x : M,
      Integrable (fun z ↦ formKernelHSNorm (parametrixTerm C i N t x z))
        (riemannianVolume 𝓘(ℝ, E) M) := fun t ht x ↦
    (continuous_formKernelHSNorm_parametrixTerm C i N ht x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- Locally around every `x₀ : M`, bound `∫ z, formKernelHSNorm (parametrixTerm C i N t x z)`.
  have hloc : ∀ x₀ : M, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ W,
        ∫ z, formKernelHSNorm (parametrixTerm C i N t x z) ∂riemannianVolume 𝓘(ℝ, E) M ≤ B₀ := by
    intro x₀
    by_cases hx₀_base : x₀ ∈ P.baseSet
    · let u₀ := P.chartToV x₀
      have hu₀_base : u₀ ∈ P.baseCoord := P.chartToV_mem_baseCoord hx₀_base
      have hu₀_fr : u₀ ∈ P.frameCoord :=
        P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet hx₀_base)
      obtain ⟨L⟩ := exists_localLogInv P P hu₀_fr hu₀_base rfl
      let W : Set M := P.chartFromV '' Metric.ball u₀ L.uRad
      have hW_open : IsOpen W := by
        have hEq : W = P.frameSet ∩ P.chartToV ⁻¹' Metric.ball u₀ L.uRad := by
          ext x; constructor
          · rintro ⟨u, hu, rfl⟩
            have hu_fr : u ∈ P.frameCoord := L.ball_u_subset (Metric.ball_subset_ball
              (by linarith [L.uRad_pos]) hu)
            exact ⟨P.chartFromV_mem_frameSet hu_fr, by
              rw [Set.mem_preimage, P.chartToV_chartFromV_of_frameCoord hu_fr]; exact hu⟩
          · rintro ⟨hx, hux⟩
            exact ⟨P.chartToV x, hux, P.chartFromV_chartToV hx⟩
        rw [hEq]
        exact P.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage P.isOpen_frameSet
          Metric.isOpen_ball
      have hx₀_W : x₀ ∈ W :=
        ⟨u₀, Metric.mem_ball_self L.uRad_pos,
          P.chartFromV_chartToV (P.baseSet_subset_frameSet hx₀_base)⟩
      -- Far piece: `Kz := (P.chartFromV '' ball u₀ (L.vRad / 2))ᶜ` is closed & disjoint
      -- from `P.chartFromV '' closedBall u₀ L.uRad`.
      let Uhalf : Set M := P.frameSet ∩ P.chartToV ⁻¹' Metric.ball u₀ (L.vRad / 2)
      have hUhalf_open : IsOpen Uhalf :=
        P.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage
          P.isOpen_frameSet Metric.isOpen_ball
      let Kz : Set M := Uhalfᶜ
      have hKz_closed : IsClosed Kz := hUhalf_open.isClosed_compl
      have hcb_sub : Metric.closedBall u₀ L.uRad ⊆ P.frameCoord :=
        (Metric.closedBall_subset_ball (by linarith [L.uRad_pos])).trans L.ball_u_subset
      have hdisj : Disjoint (P.chartFromV '' Metric.closedBall u₀ L.uRad) Kz := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hnot
        exact hnot ⟨P.baseSet_subset_frameSet (L.diag_mem_ball u hu).1, (L.diag_mem_ball u hu).2⟩
      obtain ⟨Bfar, hBfar_nn, hBfar_le⟩ :=
        exists_bound_hsNorm_parametrixTerm_offDiag C i N hT P (isCompact_closedBall u₀ L.uRad)
          hcb_sub hKz_closed hdisj
      -- Near piece: smooth factor bound on
      -- `K_near := closedBall u₀ L.uRad ×ˢ closedBall 0 (L.ξRad / 2)`.
      let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
      let K_near : Set (V × V) := Metric.closedBall u₀ L.uRad ×ˢ Metric.closedBall 0 (L.ξRad / 2)
      have hK_near_comp : IsCompact K_near :=
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      have hK_near_sub : K_near ⊆ B_tgt :=
        Set.prod_mono (Metric.closedBall_subset_ball (by linarith [L.uRad_pos]))
          (Metric.closedBall_subset_ball (by linarith [L.ξRad_pos]))
      have hpair_maps : MapsTo (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt P.paramDom := fun q hq ↦ by
        refine ⟨L.ψ_mem_baseCoord q hq, ?_⟩
        have hq2 : ‖q.2‖ < L.ξRad := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
        rw [Metric.mem_ball, dist_zero_right]
        linarith [L.ξRad_lt_radius, P.radius_pos]
      have hpair_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt :=
        L.contDiffOn_ψ.prodMk contDiffOn_snd
      have hvol_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ P.chartVolDensity (L.ψ q)) B_tgt :=
        P.contDiffOn_chartVolDensity.comp L.contDiffOn_ψ fun q hq ↦ by
          have hv := L.ψ_mem_baseCoord q hq
          exact P.chartToV_chartFromV hv ▸
            P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet hv))
      have hjac_sq_cd : ContDiffOn ℝ ∞
          (fun q : V × V ↦ Real.sqrt (P.jacobianCoord (L.ψ q, q.2))) B_tgt :=
        fun q hq ↦ (Real.contDiffAt_sqrt
          (P.jacobianCoord_pos (hpair_maps hq)).ne').comp_contDiffWithinAt
          q ((P.contDiffOn_jacobianCoord.comp hpair_cd hpair_maps) q hq)
      have hjac_inv_cd : ContDiffOn ℝ ∞
          (fun q : V × V ↦ (Real.sqrt (P.jacobianCoord (L.ψ q, q.2)))⁻¹) B_tgt :=
        hjac_sq_cd.inv fun q hq ↦
          (Real.sqrt_pos.mpr (P.jacobianCoord_pos (hpair_maps hq))).ne'
      have hrad_cd : ContDiffOn ℝ ∞
          (fun q : V × V ↦ extMatrixAction (4 * k) (P.radialMat (L.ψ q, q.2)))
          B_tgt := by
        have hr : ContDiffOn ℝ ∞ P.radialMat P.paramDom := P.contDiffOn_radialMat
        exact (contDiff_extMatrixAction (4 * k)).comp_contDiffOn (hr.comp hpair_cd hpair_maps)
      let Mfun : Fin (N + 1) → V × V → ℝ := fun r q ↦
        L.jac q * P.chartVolDensity (L.ψ q) * (Real.sqrt (P.jacobianCoord (L.ψ q, q.2)))⁻¹ *
          ‖extMatrixAction (4 * k) (P.radialMat (L.ψ q, q.2))‖ *
          ‖P.transportCoeffCoord r.1 (L.ψ q, q.2)‖
      have hM_bound : ∀ r : Fin (N + 1), ∃ M_r : ℝ, 0 ≤ M_r ∧ ∀ q ∈ K_near, Mfun r q ≤ M_r :=
        fun r ↦ by
          have hcont : ContinuousOn (Mfun r) K_near :=
            (((((L.contDiffOn_jac.continuousOn.mul hvol_cd.continuousOn).mul
              hjac_inv_cd.continuousOn).mul hrad_cd.continuousOn.norm).mul
              ((P.contDiffOn_transportCoeffCoord r.1).continuousOn.comp hpair_cd.continuousOn
                hpair_maps).norm)).mono hK_near_sub
          obtain ⟨M_r, hM_r⟩ := hK_near_comp.exists_bound_of_continuousOn hcont
          exact ⟨max M_r 0, le_max_right _ _, fun q hq ↦
            (le_abs_self _).trans
              ((by simpa [Real.norm_eq_abs] using hM_r q hq : |Mfun r q| ≤ M_r).trans
              (le_max_left _ _))⟩
      choose M_r hMr_nn hMr_le using hM_bound
      let Mnear : ℝ := cdim * ∑ r : Fin (N + 1), T ^ r.1 * M_r r
      have hMnear_nn : 0 ≤ Mnear := mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hMr_nn r))
      let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
      refine ⟨W, hW_open, hx₀_W, Mnear + Bfar * T ^ 2 * volM, by positivity,
        fun t ht x hxW ↦ ?_⟩
      rcases hxW with ⟨u, hu_ball, rfl⟩
      have hu_cb : u ∈ Metric.closedBall u₀ L.uRad := Metric.ball_subset_closedBall hu_ball
      have hu_open : u ∈ Metric.ball u₀ (2 * L.uRad) :=
        Metric.closedBall_subset_ball (by linarith [L.uRad_pos]) hu_cb
      -- Split `formKernelHSNorm` into `η_M(z)` (near) + `(1 - η_M(z))` (far).
      let ηM : M → ℝ := Set.indicator P.frameSet (fun z ↦ L.bump (P.chartToV z))
      have hηM_cont : Continuous ηM := L.continuous_bump_chartToV
      have hnear_int : Integrable
          (fun z ↦ ηM z * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z))
          (riemannianVolume 𝓘(ℝ, E) M) :=
        (hηM_cont.mul
          (continuous_formKernelHSNorm_parametrixTerm C i N ht.1 _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfar_int : Integrable
          (fun z ↦ (1 - ηM z) * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z))
          (riemannianVolume 𝓘(ℝ, E) M) :=
        ((continuous_const.sub hηM_cont).mul
          (continuous_formKernelHSNorm_parametrixTerm C i N ht.1 _)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hsplit : ∫ z, formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z)
            ∂riemannianVolume 𝓘(ℝ, E) M =
          (∫ z, ηM z * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z)
            ∂riemannianVolume 𝓘(ℝ, E) M) +
          (∫ z, (1 - ηM z) * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z)
            ∂riemannianVolume 𝓘(ℝ, E) M) := by
        rw [← integral_add hnear_int hfar_int]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); ring
      rw [hsplit]
      refine add_le_add ?_ ?_
      · -- Near integral ≤ `Mnear`.
        have hsupp_fr : Function.support
            (fun z ↦ ηM z * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z)) ⊆
            P.frameSet := fun z hz ↦ by
          by_contra hnot
          have : ηM z = 0 := Set.indicator_of_notMem hnot _
          exact hz (by simp [this])
        rw [P.integral_eq_setIntegral_chartFromV_of_support_subset hnear_int.aestronglyMeasurable
          hsupp_fr]
        have hEq_v : ∀ v ∈ P.frameCoord,
            P.chartVolDensity v • (ηM (P.chartFromV v) *
              formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) (P.chartFromV v))) =
            P.chartVolDensity v * L.bump v *
              formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) (P.chartFromV v)) :=
          fun v hv ↦ by
            simp only [smul_eq_mul, ηM, Set.indicator_of_mem (P.chartFromV_mem_frameSet hv),
              P.chartToV_chartFromV_of_frameCoord hv, mul_assoc]
        rw [setIntegral_congr_fun P.isOpen_frameCoord.measurableSet hEq_v]
        have hsupp_ball : Function.support (fun v ↦ P.chartVolDensity v * L.bump v *
            formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) (P.chartFromV v))) ⊆
            Metric.ball u₀ L.vRad := fun v hv ↦ by
          by_contra hnot
          have h0 : L.bump v = 0 := L.bump.zero_of_le_dist (by
            rw [L.bump_rOut]; exact not_lt.mp hnot)
          exact hv (by simp [h0])
        rw [L.integral_eq_ball hu_cb hsupp_ball]
        have hpt_le : ∀ ξ ∈ Metric.ball (0 : V) L.ξRad,
            L.jac (u, ξ) • (P.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
              formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u)
                (P.chartFromV (L.ψ (u, ξ))))) ≤
            Mnear * (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) := by
          intro ξ hξ
          simp only [smul_eq_mul]
          by_cases hmem_v : L.ψ (u, ξ) ∈ Metric.closedBall u₀ L.vRad
          · have hξ_half : ξ ∈ Metric.closedBall 0 (L.ξRad / 2) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact L.norm_le_half_ξRad_of_ψ_mem u hu_cb ξ hξ hmem_v
            have hqK : (u, ξ) ∈ K_near := ⟨hu_cb, hξ_half⟩
            have hqB : (u, ξ) ∈ B_tgt := ⟨hu_open, hξ⟩
            have hdom : (P.chartFromV (L.ψ (u, ξ)), P.chartFromV u) ∈ P.dom :=
              L.pair_mem_dom (u, ξ) hqB
            have hlog : P.logMap (P.chartFromV (L.ψ (u, ξ)), P.chartFromV u) = ξ :=
              L.logMap_ψ (u, ξ) hqB
            have hchart : P.chartToV (P.chartFromV (L.ψ (u, ξ))) = L.ψ (u, ξ) :=
              P.chartToV_chartFromV (L.ψ_mem_baseCoord (u, ξ) hqB)
            rw [parametrixTerm_of_mem_dom C i N t hdom, formKernelHSNorm_smul, hchart, hlog]
            have hhs := formKernelHSNorm_extEndToFormKernel_le
              (P.frameBasisAt (P.snd_mem_frameSet_of_mem_dom hdom))
              (P.frameBasisAt (P.baseSet_subset_frameSet ((P.mem_dom_iff _).mp hdom).1))
              (p := 2 * k) (localParametrixFrameEnd C i N t (L.ψ (u, ξ), ξ))
            have hEnd_le : ‖localParametrixFrameEnd C i N t (L.ψ (u, ξ), ξ)‖ ≤
                (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) *
                  ((Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                    ‖extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))‖ *
                    ∑ r : Fin (N + 1), T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖) := by
              rw [localParametrixFrameEnd_def, norm_smul, Real.norm_of_nonneg (by
                have hj := P.jacobianCoord_pos (hpair_maps hqB)
                have hg := scaledGaussian_pos (4 * k) t ξ
                have ht0 := ht.1
                positivity)]
              have hcomp_le := ContinuousLinearMap.opNorm_comp_le
                (extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ)))
                (localParametrixPoly C i N t (L.ψ (u, ξ), ξ))
              have hpoly_le : ‖localParametrixPoly C i N t (L.ψ (u, ξ), ξ)‖ ≤
                  ∑ r : Fin (N + 1), T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖ := by
                rw [localParametrixPoly_def, norm_smul, Real.norm_of_nonneg (C.cutoff i).nonneg]
                calc C.cutoff i ξ * ‖∑ m ∈ Finset.range (N + 1),
                        (t ^ m) • P.transportCoeffCoord m (L.ψ (u, ξ), ξ)‖
                    ≤ 1 * ∑ m ∈ Finset.range (N + 1),
                        ‖(t ^ m) • P.transportCoeffCoord m (L.ψ (u, ξ), ξ)‖ :=
                      mul_le_mul (C.cutoff i).le_one (norm_sum_le _ _) (norm_nonneg _) zero_le_one
                  _ = ∑ r : Fin (N + 1), t ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖ := by
                      rw [one_mul, ← Fin.sum_univ_eq_sum_range]
                      refine Finset.sum_congr rfl fun r _ ↦ ?_
                      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
                  _ ≤ ∑ r : Fin (N + 1), T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖ :=
                      Finset.sum_le_sum fun r _ ↦
                        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 _) (norm_nonneg _)
              have hsc_nn : 0 ≤ ((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ := by
                have hg := scaledGaussian_pos (4 * k) t ξ; have ht0 := ht.1; positivity
              have hj_nn : 0 ≤ (Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ := by positivity
              calc (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ *
                      (Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹) *
                      ‖(extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))).comp
                        (localParametrixPoly C i N t (L.ψ (u, ξ), ξ))‖
                  ≤ (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ *
                      (Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹) *
                      (‖extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))‖ *
                        ∑ r : Fin (N + 1), T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖) :=
                    mul_le_mul_of_nonneg_left
                      (hcomp_le.trans (mul_le_mul_of_nonneg_left hpoly_le (norm_nonneg _)))
                      (mul_nonneg hsc_nn hj_nn)
                _ = _ := by ring
            have hpb : |C.pou i (P.chartFromV (L.ψ (u, ξ)))| ≤ 1 := by
              rw [abs_of_nonneg (C.pou.nonneg i _)]; exact C.pou.le_one i _
            have hbu : L.bump (L.ψ (u, ξ)) ≤ 1 := L.bump.le_one
            have hfac_nn : 0 ≤ L.jac (u, ξ) * P.chartVolDensity (L.ψ (u, ξ)) :=
              mul_nonneg (L.jac_pos (u, ξ) hqB).le (P.chartVolDensity_nonneg _)
            have hsum_le : L.jac (u, ξ) * P.chartVolDensity (L.ψ (u, ξ)) *
                (cdim * ((Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                  ‖extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))‖ *
                  ∑ r : Fin (N + 1), T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖)) ≤
                Mnear := by
              have hEqS : L.jac (u, ξ) * P.chartVolDensity (L.ψ (u, ξ)) *
                  (cdim * ((Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                    ‖extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))‖ *
                    ∑ r : Fin (N + 1), T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖)) =
                  cdim * ∑ r : Fin (N + 1), T ^ r.1 * Mfun r (u, ξ) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                dsimp only [Mfun]; ring
              rw [hEqS]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hMr_le r (u, ξ) hqK)
                  (pow_nonneg hT.le _)) (Real.sqrt_nonneg _)
            have hsc_nn : 0 ≤ ((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ := by
              have hg := scaledGaussian_pos (4 * k) t ξ; have ht0 := ht.1; positivity
            calc L.jac (u, ξ) * (P.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
                    (|C.pou i (P.chartFromV (L.ψ (u, ξ)))| *
                      formKernelHSNorm (extEndToFormKernel _ _ (2 * k)
                        (localParametrixFrameEnd C i N t (L.ψ (u, ξ), ξ)))))
                ≤ L.jac (u, ξ) * (P.chartVolDensity (L.ψ (u, ξ)) * 1 *
                    (1 * (cdim * ((((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) *
                      ((Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                        ‖extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))‖ *
                        ∑ r : Fin (N + 1),
                          T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖))))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (L.jac_pos (u, ξ) hqB).le
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hbu (P.chartVolDensity_nonneg _)) ?_
                    (mul_nonneg (abs_nonneg _) (formKernelHSNorm_nonneg _))
                    (mul_nonneg (P.chartVolDensity_nonneg _) zero_le_one)
                  exact mul_le_mul hpb
                    (hhs.trans (mul_le_mul_of_nonneg_left hEnd_le (Real.sqrt_nonneg _)))
                    (formKernelHSNorm_nonneg _) zero_le_one
              _ = (L.jac (u, ξ) * P.chartVolDensity (L.ψ (u, ξ)) *
                    (cdim * ((Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                      ‖extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))‖ *
                      ∑ r : Fin (N + 1), T ^ r.1 * ‖P.transportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖))) *
                    (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) := by ring
              _ ≤ Mnear * (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) :=
                  mul_le_mul_of_nonneg_right hsum_le hsc_nn
          · have h0 : L.bump (L.ψ (u, ξ)) = 0 := L.bump.zero_of_le_dist (by
              rw [L.bump_rOut]; exact (not_le.mp hmem_v).le)
            rw [h0, mul_zero, zero_mul, mul_zero]
            have hg := scaledGaussian_pos (4 * k) t ξ; have ht0 := ht.1; positivity
        have hint_rhs : Integrable (fun ξ : V ↦
            Mnear * (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ)) := by
          have hg : Integrable (scaledGaussian (4 * k) t) := by
            have hEq : scaledGaussian (4 * k) t =
                fun ξ : V ↦ Real.exp (-(1 / (4 * t)) * ‖ξ‖ ^ 2) := funext fun ξ ↦ by
              rw [scaledGaussian_eq_exp (4 * k) ht.1 ξ]; congr 1; ring
            rw [hEq]; exact integrable_exp_neg_mul_norm_sq (4 * k) (by have := ht.1; positivity)
          exact (hg.const_mul _).const_mul _
        have hint_lhs : IntegrableOn (fun ξ : V ↦ L.jac (u, ξ) • (P.chartVolDensity (L.ψ (u, ξ)) *
            L.bump (L.ψ (u, ξ)) *
            formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) (P.chartFromV (L.ψ (u, ξ))))))
            (Metric.ball (0 : V) L.ξRad) volume := by
          refine hint_rhs.integrableOn.mono' ?_ ?_
          · have hcont_l : ContinuousOn (fun ξ : V ↦ L.jac (u, ξ) •
                (P.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
                  formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u)
                    (P.chartFromV (L.ψ (u, ξ)))))) (Metric.ball 0 L.ξRad) := by
              have hψ_c : ContinuousOn (fun ξ ↦ L.ψ (u, ξ)) (Metric.ball 0 L.ξRad) :=
                L.contDiffOn_ψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
                  fun _ hξ ↦ ⟨hu_open, hξ⟩
              have hjac_c : ContinuousOn (fun ξ ↦ L.jac (u, ξ)) (Metric.ball 0 L.ξRad) :=
                L.contDiffOn_jac.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
                  fun _ hξ ↦ ⟨hu_open, hξ⟩
              have hvol_c : ContinuousOn (fun ξ ↦ P.chartVolDensity (L.ψ (u, ξ)))
                  (Metric.ball 0 L.ξRad) :=
                hvol_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
                  fun _ hξ ↦ ⟨hu_open, hξ⟩
              have hcf_c : ContinuousOn (fun ξ ↦ P.chartFromV (L.ψ (u, ξ)))
                  (Metric.ball 0 L.ξRad) :=
                P.contMDiffOn_chartFromV.continuousOn.comp hψ_c fun ξ hξ ↦
                  L.ψ_mem_baseCoord (u, ξ) ⟨hu_open, hξ⟩
              exact hjac_c.smul ((hvol_c.mul (L.bump.continuous.comp_continuousOn hψ_c)).mul
                ((continuous_formKernelHSNorm_parametrixTerm C i N ht.1 _).comp_continuousOn hcf_c))
            exact hcont_l.aestronglyMeasurable Metric.isOpen_ball.measurableSet
          · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ξ hξ
            have hnn : 0 ≤ L.jac (u, ξ) • (P.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
                formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u)
                  (P.chartFromV (L.ψ (u, ξ))))) := by
              simp only [smul_eq_mul]
              exact mul_nonneg (L.jac_pos (u, ξ) ⟨hu_open, hξ⟩).le
                (mul_nonneg (mul_nonneg (P.chartVolDensity_nonneg _) L.bump.nonneg)
                  (formKernelHSNorm_nonneg _))
            rw [Real.norm_of_nonneg hnn]
            exact hpt_le ξ hξ
        calc ∫ ξ in Metric.ball (0 : V) L.ξRad,
                L.jac (u, ξ) • (P.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
                  formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u)
                    (P.chartFromV (L.ψ (u, ξ)))))
            ≤ ∫ ξ in Metric.ball (0 : V) L.ξRad,
                Mnear * (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) :=
              setIntegral_mono_on hint_lhs hint_rhs.integrableOn
                Metric.isOpen_ball.measurableSet hpt_le
          _ ≤ ∫ ξ : V, Mnear * (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) :=
              setIntegral_le_integral hint_rhs (ae_of_all _ fun ξ ↦ by
                have hg := scaledGaussian_pos (4 * k) t ξ; have ht0 := ht.1; positivity)
          _ = Mnear := by
              rw [integral_const_mul,
                integral_inv_four_pi_pow_mul_scaledGaussian_eq_one k ht.1, mul_one]
      · -- Far integral ≤ `Bfar * T ^ 2 * volM`.
        have hle_const : ∀ z : M,
            (1 - ηM z) * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z) ≤
              Bfar * T ^ 2 := fun z ↦ by
          by_cases hzU : z ∈ Uhalf
          · have h1 : ηM z = 1 := by
              dsimp only [ηM]; rw [Set.indicator_of_mem hzU.1]
              exact L.bump.one_of_mem_closedBall (by
                rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hzU.2)
            rw [h1, sub_self, zero_mul]; positivity
          · have h1m_le : 1 - ηM z ≤ 1 := by
              have hnn : 0 ≤ ηM z := by
                exact Set.indicator_nonneg (fun _ _ ↦ L.bump.nonneg) z
              linarith
            have hfar_pt := hBfar_le t ht z hzU u hu_cb
            have htsq : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1, ht.2]) ht.2
            calc (1 - ηM z) * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z)
                ≤ 1 * (Bfar * t ^ 2) :=
                  mul_le_mul h1m_le hfar_pt (formKernelHSNorm_nonneg _) zero_le_one
              _ ≤ Bfar * T ^ 2 := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left htsq hBfar_nn
        calc ∫ z, (1 - ηM z) * formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z)
                ∂riemannianVolume 𝓘(ℝ, E) M
            ≤ ∫ _z : M, (Bfar * T ^ 2) ∂riemannianVolume 𝓘(ℝ, E) M :=
              integral_mono hfar_int (integrable_const _) hle_const
          _ = Bfar * T ^ 2 * volM := by
              rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
    · -- Case 2: `x₀ ∉ P.baseSet`, hence `x₀ ∉ tsupport (C.pou i)`.
      have hx₀_not : x₀ ∉ tsupport (C.pou i) := fun h ↦ hx₀_base (C.tsupport_subset_baseSet i h)
      obtain ⟨r, hr⟩ := C.exists_mem_support x₀
      let Qx := C.patch r
      have hx₀_Q : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet r hr)
      let u₀ := Qx.chartToV x₀
      have hopen_u : IsOpen {u ∈ Qx.frameCoord | Qx.chartFromV u ∉ tsupport (C.pou i)} :=
        Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
          Qx.isOpen_frameCoord (isClosed_tsupport _).isOpen_compl
      have hu₀_mem : u₀ ∈ {u ∈ Qx.frameCoord | Qx.chartFromV u ∉ tsupport (C.pou i)} :=
        ⟨Qx.chartToV_mem_frameCoord hx₀_Q, by rwa [Qx.chartFromV_chartToV hx₀_Q]⟩
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (hopen_u.mem_nhds hu₀_mem)
      let W : Set M := Qx.chartFromV '' Metric.ball u₀ (ρ / 2)
      have hW_open : IsOpen W := by
        have hEq : W = Qx.frameSet ∩ Qx.chartToV ⁻¹' Metric.ball u₀ (ρ / 2) := by
          ext x; constructor
          · rintro ⟨u, hu, rfl⟩
            have hu_fr := (hρ_sub (Metric.ball_subset_ball (by linarith) hu)).1
            exact ⟨Qx.chartFromV_mem_frameSet hu_fr, by
              rw [Set.mem_preimage, Qx.chartToV_chartFromV_of_frameCoord hu_fr]; exact hu⟩
          · rintro ⟨hx, hux⟩; exact ⟨Qx.chartToV x, hux, Qx.chartFromV_chartToV hx⟩
        rw [hEq]
        exact Qx.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage Qx.isOpen_frameSet
          Metric.isOpen_ball
      have hx₀_W : x₀ ∈ W := ⟨u₀, Metric.mem_ball_self (by linarith), Qx.chartFromV_chartToV hx₀_Q⟩
      have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord := fun u hu ↦
        (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
      have hdisj : Disjoint (Qx.chartFromV '' Metric.closedBall u₀ (ρ / 2))
          (tsupport (C.pou i)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hmem
        exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).2 hmem
      obtain ⟨Boff, hBoff_nn, hBoff_le⟩ :=
        exists_bound_hsNorm_parametrixTerm_offDiag C i N hT Qx (isCompact_closedBall u₀ (ρ / 2))
          hcb_sub (isClosed_tsupport _) hdisj
      let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
      refine ⟨W, hW_open, hx₀_W, Boff * T ^ 2 * volM, by positivity, fun t ht x hxW ↦ ?_⟩
      rcases hxW with ⟨u, hu_ball, rfl⟩
      have hu_cb : u ∈ Metric.closedBall u₀ (ρ / 2) := Metric.ball_subset_closedBall hu_ball
      have hpt : ∀ z : M, formKernelHSNorm (parametrixTerm C i N t (Qx.chartFromV u) z) ≤
          Boff * T ^ 2 := fun z ↦ by
        by_cases hzt : z ∈ tsupport (C.pou i)
        · exact (hBoff_le t ht z hzt u hu_cb).trans (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [ht.1, ht.2]) ht.2) hBoff_nn)
        · have hnot : (Qx.chartFromV u, z) ∉ C.paramSupport i := fun hm ↦
            hzt (C.snd_mem_tsupport_of_mem_paramSupport i hm)
          rw [parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot, formKernelHSNorm_zero]
          positivity
      calc ∫ z, formKernelHSNorm (parametrixTerm C i N t (Qx.chartFromV u) z)
              ∂riemannianVolume 𝓘(ℝ, E) M
          ≤ ∫ _z : M, (Boff * T ^ 2) ∂riemannianVolume 𝓘(ℝ, E) M :=
            integral_mono (hint t ht.1 _) (integrable_const _) hpt
        _ = Boff * T ^ 2 * volM := by rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
  choose W hW_open hx_W B_x hBx_nn hBx_le using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hx_W x⟩
  refine ⟨∑ x₀ ∈ s, B_x x₀, Finset.sum_nonneg fun x₀ _ ↦ hBx_nn x₀, fun t ht x ↦
    ⟨hint t ht.1 x, ?_⟩⟩
  obtain ⟨x₀, hx₀s, hxW⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact (hBx_le x₀ t ht x hxW).trans
    (Finset.single_le_sum (f := B_x) (fun y _ ↦ hBx_nn y) hx₀s)

/-- **Uniform `L¹` bound for the global order-`N` heat parametrix**:
`∫ z, formKernelHSNorm (parametrix C N t x z) ∂riemannianVolume ≤ B` uniformly in `t ∈ (0, T]`
and `x : M`. -/
theorem exists_bound_integral_formKernelHSNorm_parametrix [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ x : M,
      Integrable (fun z ↦ formKernelHSNorm (parametrix C N t x z))
        (riemannianVolume 𝓘(ℝ, E) M) ∧
      ∫ z, formKernelHSNorm (parametrix C N t x z) ∂riemannianVolume 𝓘(ℝ, E) M ≤ B := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  choose B_i hBi_nn hBi_le using fun i : Fin C.numPatches ↦
    exists_bound_integral_formKernelHSNorm_parametrixTerm C i N hT
  refine ⟨∑ i : Fin C.numPatches, B_i i, Finset.sum_nonneg fun i _ ↦ hBi_nn i, fun t ht x ↦ ?_⟩
  have hcont_hs : Continuous (fun z ↦ formKernelHSNorm (parametrix C N t x z)) := by
    have hcont_all := continuous_formKernelHSNorm_of_continuousOn C (A := parametrix C N t)
      fun a b ↦ (contDiffOn_kernelInFrame_parametrix_joint C N
        (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨ht.1, hp.1, hp.2⟩
    exact hcont_all.comp (continuous_const.prodMk continuous_id)
  have hint_all : Integrable (fun z ↦ formKernelHSNorm (parametrix C N t x z))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hcont_hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint_all, ?_⟩
  have hsum_le : ∀ z : M, formKernelHSNorm (parametrix C N t x z) ≤
      ∑ i : Fin C.numPatches, formKernelHSNorm (parametrixTerm C i N t x z) := fun z ↦ by
    rw [parametrix_def]
    induction (Finset.univ : Finset (Fin C.numPatches)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (formKernelHSNorm_add_le _ _).trans (add_le_add le_rfl ih)
  calc ∫ z, formKernelHSNorm (parametrix C N t x z) ∂riemannianVolume 𝓘(ℝ, E) M
      ≤ ∫ z, (∑ i : Fin C.numPatches, formKernelHSNorm (parametrixTerm C i N t x z))
          ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_mono hint_all
          (integrable_finsetSum _ fun i _ ↦ (hBi_le i t ht x).1) hsum_le
    _ = ∑ i : Fin C.numPatches,
          ∫ z, formKernelHSNorm (parametrixTerm C i N t x z) ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_finsetSum _ fun i _ ↦ (hBi_le i t ht x).1
    _ ≤ ∑ i : Fin C.numPatches, B_i i := Finset.sum_le_sum fun i _ ↦ (hBi_le i t ht x).2

theorem isOpen_chartFromV_image_ball (P : NormalFramePatch hdim o)
    {u₀ : EuclideanSpace ℝ (Fin (4 * k))} {r : ℝ} (hsub : Metric.ball u₀ r ⊆ P.frameCoord) :
    IsOpen (P.chartFromV '' Metric.ball u₀ r) := by
  have hEq : P.chartFromV '' Metric.ball u₀ r = P.frameSet ∩ P.chartToV ⁻¹' Metric.ball u₀ r := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      have hu_fr : u ∈ P.frameCoord := hsub hu
      exact ⟨P.chartFromV_mem_frameSet hu_fr, by
        rw [Set.mem_preimage, P.chartToV_chartFromV_of_frameCoord hu_fr]; exact hu⟩
    · rintro ⟨hx, hux⟩; exact ⟨P.chartToV x, hux, P.chartFromV_chartToV hx⟩
  rw [hEq]
  exact P.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage P.isOpen_frameSet
    Metric.isOpen_ball

end L1AndApproxIdentity

end TauCeti

end
