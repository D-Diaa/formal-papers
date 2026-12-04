module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BDiffExtend
public import PaperLib.Analysis.MicrolocalRadialPropagation.CoordOpAlgebra
public import PaperLib.Analysis.MicrolocalRadialPropagation.BdryDiffOp
public import PaperLib.Analysis.MicrolocalRadialPropagation.PrincipalSymbol

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Coordinate $\mathrm{b}$-Symbols, Collar Frame, and Hadamard Primitives

Bridges global $\mathrm{b}$-differential operators $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ and
their principal symbols $\sigma_{\mathrm{b}, k}(G)$ with local `CoordDiffOp` representations:

1. **Interior local representation (`exists_intCoordDiffOp`)**: represents $G$ as a
   `CoordDiffOp (n + 1) k` on interior charts matching $\sigma_{\mathrm{b}, k}(G)$ via `intLift`.
2. **Collar frame, covector lift, and slice / Hadamard primitives (`collarFrame`, `collarLift`,
   `CoordDiffOp.sliceOp_vfComp_applySchwartz`, `exists_hadamard_leftTail_bound`)**: prepares the
   collar chart symbol lift up to $t = 0$, partial-Fourier slice intertwining, and the $O(e^R)$
   Hadamard left-tail Bessel-potential bound used by `CollarBSymbol`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: local interior principal
  symbol bridge, collar frame lift, and Hadamard left-tail estimate.
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology Bundle
open scoped ContDiff SchwartzMap InnerProductSpace LineDeriv FourierTransform Manifold
  BesselPotentialSpace

namespace Microlocal

universe u

/-! ### Section 1: Homogeneous Symbol Algebra and Interior Local Representation -/

section InteriorLocalSymbol

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

lemma homogExt_zero (m : ℝ) (p : TangentBundle (𝓡∂ (n + 1)) X) :
    UnitTangentBundle.homogExt m (0 : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) p =
      0 := by
  change ((‖p.2‖ ^ m : ℝ) : ℂ) * (0 : ℂ) = 0
  ring

lemma homogExt_add (m : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    (p : TangentBundle (𝓡∂ (n + 1)) X) :
    UnitTangentBundle.homogExt m (f + g) p =
      UnitTangentBundle.homogExt m f p + UnitTangentBundle.homogExt m g p := by
  change ((‖p.2‖ ^ m : ℝ) : ℂ) * (f (UnitTangentBundle.normalizeTangent p) +
      g (UnitTangentBundle.normalizeTangent p)) =
    ((‖p.2‖ ^ m : ℝ) : ℂ) * f (UnitTangentBundle.normalizeTangent p) +
      ((‖p.2‖ ^ m : ℝ) : ℂ) * g (UnitTangentBundle.normalizeTangent p)
  ring

lemma homogExt_smul (m : ℝ) (a : ℂ)
    (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    (p : TangentBundle (𝓡∂ (n + 1)) X) :
    UnitTangentBundle.homogExt m (a • f) p = a * UnitTangentBundle.homogExt m f p := by
  change ((‖p.2‖ ^ m : ℝ) : ℂ) * (a • f) (UnitTangentBundle.normalizeTangent p) =
    a * (((‖p.2‖ ^ m : ℝ) : ℂ) * f (UnitTangentBundle.normalizeTangent p))
  rw [ContMDiffMap.complex_smul_apply]
  ring

lemma homogExt_mul (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {p : TangentBundle (𝓡∂ (n + 1)) X} (hp : p.2 ≠ 0) :
    UnitTangentBundle.homogExt (m₁ + m₂) (f * g) p =
      UnitTangentBundle.homogExt m₁ f p * UnitTangentBundle.homogExt m₂ g p := by
  have hpos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  change ((‖p.2‖ ^ (m₁ + m₂) : ℝ) : ℂ) * (f (UnitTangentBundle.normalizeTangent p) *
      g (UnitTangentBundle.normalizeTangent p)) =
    (((‖p.2‖ ^ m₁ : ℝ) : ℂ) * f (UnitTangentBundle.normalizeTangent p)) *
      (((‖p.2‖ ^ m₂ : ℝ) : ℂ) * g (UnitTangentBundle.normalizeTangent p))
  rw [Real.rpow_add hpos, Complex.ofReal_mul]
  ring

lemma homogExt_zero_comp_baseProj
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (p : TangentBundle (𝓡∂ (n + 1)) X) :
    UnitTangentBundle.homogExt 0 (f.comp UnitTangentBundle.baseProj) p = f p.1 := by
  change ((‖p.2‖ ^ (0 : ℝ) : ℝ) : ℂ) * f (UnitTangentBundle.normalizeTangent p).proj = f p.1
  rw [Real.rpow_zero, Complex.ofReal_one, one_mul, UnitTangentBundle.normalizeTangent_proj]

lemma homogExt_ne_zero_of_ne_zero (m : ℝ)
    {f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    {p : TangentBundle (𝓡∂ (n + 1)) X} (hp : p.2 ≠ 0)
    (hf : f (UnitTangentBundle.normalizeTangent p) ≠ 0) :
    UnitTangentBundle.homogExt m f p ≠ 0 := by
  have hpos : 0 < ‖p.2‖ ^ m := Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) m
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hf

lemma intLift_realBVectorFieldSymbol [T2Space X] (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (α : X) (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) {z ξ : TauCeti.CoordinateSpace (n + 1)}
    (hz : z ∈ intChartOpen ρ α) (hξ : ξ ≠ 0) :
    (∑ j : Fin (n + 1), ((intCoordVF α δ z j : ℝ) : ℂ) * (Complex.I * (ξ j : ℂ))) =
      UnitTangentBundle.homogExt 1 (realBVectorFieldSymbol c hρ δ hδ)
        (intLift c α (z, ξ)) := by
  have hz_t : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target := intChartOpen_subset_target α hz
  have hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) α).symm z) :=
    (symm_mem_intSource_of_mem_intChartOpen hz).2
  have hx_s : (extChartAt (𝓡∂ (n + 1)) α).symm z ∈
      (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) α).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using
      (symm_mem_intSource_of_mem_intChartOpen hz).1
  have hne : (intLift c α (z, ξ)).2 ≠ 0 := intLift_snd_ne_zero c α hz_t hpos hξ
  rw [homogExt_realBVectorFieldSymbol c hρ δ hδ hne]
  change _ = Complex.I *
    (⟪(intLift c α (z, ξ)).2,
      realBVectorFieldSection c hρ δ hδ ((extChartAt (𝓡∂ (n + 1)) α).symm z)⟫_ℝ : ℂ)
  rw [intLift_inner c α hz_t, bMap_realBVectorFieldSection c hρ δ hδ]
  have htr : (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) α).continuousLinearMapAt ℝ
      ((extChartAt (𝓡∂ (n + 1)) α).symm z)
      (realDerivationVectorField δ ((extChartAt (𝓡∂ (n + 1)) α).symm z)) =
      intCoordVF α δ z :=
    (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) α).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hx_s (realDerivationVectorField δ ((extChartAt (𝓡∂ (n + 1)) α).symm z))
  rw [htr, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma contDiff_indicator_intChartOpen (hρ : IsSmoothBoundaryDefFun ρ) (α : X)
    {ψ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)}
    (hψ_sub : tsupport (ψ : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆ intChartOpen ρ α)
    {g : TauCeti.CoordinateSpace (n + 1) → ℂ} (hg : ContDiffOn ℝ ∞ g (intChartOpen ρ α)) :
    ContDiff ℝ ∞ ((intChartOpen ρ α).indicator fun y ↦ ψ y * g y) := by
  have hU : IsOpen (intChartOpen ρ α) := isOpen_intChartOpen hρ α
  have hon : ContDiffOn ℝ ∞ ((intChartOpen ρ α).indicator fun y ↦ ψ y * g y) (intChartOpen ρ α) :=
    (ψ.smooth'.contDiffOn.mul hg).congr fun z hz ↦ Set.indicator_of_mem hz _
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hzU : z ∈ intChartOpen ρ α
  · exact hon.contDiffAt (hU.mem_nhds hzU)
  · have hnz : z ∉ tsupport (ψ : TauCeti.CoordinateSpace (n + 1) → ℂ) :=
      fun hm ↦ hzU (hψ_sub hm)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnz] with y hy
    by_cases hyU : y ∈ intChartOpen ρ α
    · simp [Set.indicator_of_mem hyU, image_eq_zero_of_notMem_tsupport hy]
    · exact Set.indicator_of_notMem hyU _

/-- Local coordinate `CoordDiffOp` representation of $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ on
an interior chart, matching both the action on $\dot{C}^\infty(X)$ and the order-$k$ principal
symbol via `intLift`. -/
theorem exists_intCoordDiffOp [T2Space X] (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (α : X)
    (ψ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hψ_sub : tsupport (ψ : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆ intChartOpen ρ α)
    {W : Set (TauCeti.CoordinateSpace (n + 1))} (hW_open : IsOpen W)
    (hW_sub : W ⊆ intChartOpen ρ α) (hψ_one : ∀ z ∈ W, ψ z = 1) :
    ∀ {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      G ∈ bDiffOpSubmodule ρ k →
      ∃ P : CoordDiffOp (n + 1) k,
        (∀ (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
            {z : TauCeti.CoordinateSpace (n + 1)}, z ∈ W →
            w =ᶠ[𝓝 z] (fun y ↦ u.1 ((extChartAt (𝓡∂ (n + 1)) α).symm y)) →
            P.applySchwartz w z = (G u).1 ((extChartAt (𝓡∂ (n + 1)) α).symm z)) ∧
        (∀ {z ξ : TauCeti.CoordinateSpace (n + 1)}, z ∈ W → ξ ≠ 0 →
            P.principalPoly z ξ =
              UnitTangentBundle.homogExt (k : ℝ) (diffPrincipalSymbol c k G)
                (intLift c α (z, ξ))) := by
  let ea := extChartAt (𝓡∂ (n + 1)) α
  intro k
  induction k with
  | zero =>
    intro G hG
    rcases bDiffOpSubmodule_zero_iff.mp hG with ⟨f, rfl⟩
    have hf_cd : ContDiffOn ℝ ∞ (fun y ↦ f (ea.symm y)) (intChartOpen ρ α) :=
      contMDiffOn_iff_contDiffOn.mp
        (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm_intChartOpen α))
    let gFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
      (intChartOpen ρ α).indicator fun y ↦ ψ y * f (ea.symm y)
    have hg_cd : ContDiff ℝ ∞ gFun := contDiff_indicator_intChartOpen hρ α hψ_sub hf_cd
    refine ⟨CoordDiffOp.mulOp gFun hg_cd, ?_, ?_⟩
    · intro u w z hz hw
      rw [CoordDiffOp.mulOp_applySchwartz]
      dsimp only [gFun]
      rw [Set.indicator_of_mem (hW_sub hz), hψ_one z hz, one_mul, hw.eq_of_nhds]
      rfl
    · intro z ξ hz _
      rw [CoordDiffOp.mulOp_principalPoly]
      dsimp only [gFun]
      rw [Set.indicator_of_mem (hW_sub hz), hψ_one z hz, one_mul,
        Nat.cast_zero, diffPrincipalSymbol_mulOnVanishing c hρ, homogExt_zero_comp_baseProj]
      rfl
  | succ k ih =>
    intro G hG
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ ∃ P : CoordDiffOp (n + 1) (k + 1),
        (∀ (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
            {z : TauCeti.CoordinateSpace (n + 1)}, z ∈ W →
            w =ᶠ[𝓝 z] (fun y ↦ u.1 (ea.symm y)) →
            P.applySchwartz w z = (Q u).1 (ea.symm z)) ∧
        (∀ {z ξ : TauCeti.CoordinateSpace (n + 1)}, z ∈ W → ξ ≠ 0 →
            P.principalPoly z ξ =
              UnitTangentBundle.homogExt ((k + 1 : ℕ) : ℝ) (diffPrincipalSymbol c (k + 1) Q)
                (intLift c α (z, ξ))))
      ?_ ?_ ?_ ?_ ?_ hG
    · intro Q hQ
      obtain ⟨P, hact, _⟩ := ih hQ
      refine ⟨P.succLift, ?_, ?_⟩
      · intro u w z hz hw
        rw [CoordDiffOp.succLift_applySchwartz]
        exact hact u w hz hw
      · intro z ξ _ _
        rw [CoordDiffOp.succLift_principalPoly,
          diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k) hQ, homogExt_zero]
    · intro V hV R hR
      obtain ⟨P_R, hactR, hsymR⟩ := ih hR
      let vRe : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ := fun j ↦
        (intChartOpen ρ α).indicator fun y ↦ ψ y * ((intCoordVF α V.re y j : ℝ) : ℂ)
      let vIm : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ := fun j ↦
        (intChartOpen ρ α).indicator fun y ↦ ψ y * ((intCoordVF α V.im y j : ℝ) : ℂ)
      let v : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ :=
        fun j y ↦ vRe j y + Complex.I * vIm j y
      have hv_cd : ∀ j, ContDiff ℝ ∞ (v j) := fun j ↦ by
        have h1 : ContDiff ℝ ∞ (vRe j) := contDiff_indicator_intChartOpen hρ α hψ_sub <|
          Complex.ofRealCLM.contDiff.comp_contDiffOn <|
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (contDiffOn_intCoordVF α V.re)
        have h2 : ContDiff ℝ ∞ (vIm j) := contDiff_indicator_intChartOpen hρ α hψ_sub <|
          Complex.ofRealCLM.contDiff.comp_contDiffOn <|
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (contDiffOn_intCoordVF α V.im)
        exact h1.add (contDiff_const.mul h2)
      refine ⟨P_R.vfComp v hv_cd, ?_, ?_⟩
      · intro u w z hz hw
        rw [CoordDiffOp.vfComp_applySchwartz]
        have hev_R : P_R.applySchwartz w =ᶠ[𝓝 z] fun y ↦ (R u).1 (ea.symm y) := by
          obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hw
          filter_upwards [(hW_open.inter hUopen).mem_nhds ⟨hz, hzU⟩] with y hy
          have hwy : w =ᶠ[𝓝 y] fun y' ↦ u.1 (ea.symm y') :=
            Filter.eventually_of_mem (hUopen.mem_nhds hy.2) fun y' hy' ↦ hUsub hy'
          exact hactR u w hy.1 hwy
        rw [hev_R.fderiv_eq]
        have hfd_vec : ∀ (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯),
            ∑ j : Fin (n + 1), ((intCoordVF α δ z j : ℝ) : ℂ) *
                fderiv ℝ (fun y ↦ (R u).1 (ea.symm y)) z (EuclideanSpace.single j (1 : ℝ)) =
              Derivation.complexify δ (R u).1 (ea.symm z) := by
          intro δ
          have hbasis : intCoordVF α δ z =
              ∑ j : Fin (n + 1), (intCoordVF α δ z j) • EuclideanSpace.single j (1 : ℝ) := by
            ext b; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
          rw [← fderiv_comp_extChartAt_symm_intCoordVF hρ α δ (R u).1 (hW_sub hz)]
          conv_rhs => rw [hbasis, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Complex.real_smul]
        have hsum : ∑ j : Fin (n + 1), v j z *
              fderiv ℝ (fun y ↦ (R u).1 (ea.symm y)) z (EuclideanSpace.single j (1 : ℝ)) =
            (∑ j : Fin (n + 1), ((intCoordVF α V.re z j : ℝ) : ℂ) *
              fderiv ℝ (fun y ↦ (R u).1 (ea.symm y)) z (EuclideanSpace.single j (1 : ℝ))) +
            Complex.I * (∑ j : Fin (n + 1), ((intCoordVF α V.im z j : ℝ) : ℂ) *
              fderiv ℝ (fun y ↦ (R u).1 (ea.symm y)) z (EuclideanSpace.single j (1 : ℝ))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [v, vRe, vIm, Set.indicator_of_mem (hW_sub hz), hψ_one z hz, one_mul]
          ring
        rw [hsum, hfd_vec V.re, hfd_vec V.im]
        have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
          apply Derivation.ext_re_im <;> simp
        have hval := congrArg
          (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
              C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦
            D (R u).1 (ea.symm z)) hdec
        simp only [add_apply, smul_apply, ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply,
          Pi.add_apply] at hval
        exact hval.symm
      · intro z ξ hz hξ
        rw [CoordDiffOp.vfComp_principalPoly, hsymR hz hξ]
        have hsum : ∑ j : Fin (n + 1), v j z * (Complex.I * (ξ j : ℂ)) =
            UnitTangentBundle.homogExt 1 (bVectorFieldSymbol c hρ V hV) (intLift c α (z, ξ)) := by
          have hsp : ∑ j : Fin (n + 1), v j z * (Complex.I * (ξ j : ℂ)) =
              (∑ j : Fin (n + 1), ((intCoordVF α V.re z j : ℝ) : ℂ) * (Complex.I * (ξ j : ℂ))) +
              Complex.I * (∑ j : Fin (n + 1),
                ((intCoordVF α V.im z j : ℝ) : ℂ) * (Complex.I * (ξ j : ℂ))) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [v, vRe, vIm, Set.indicator_of_mem (hW_sub hz), hψ_one z hz, one_mul]
            ring
          rw [hsp, intLift_realBVectorFieldSymbol c hρ α V.re (isRealBVectorField_re hV)
              (hW_sub hz) hξ,
            intLift_realBVectorFieldSymbol c hρ α V.im (isRealBVectorField_im hV)
              (hW_sub hz) hξ,
            homogExt_bVectorFieldSymbol]
        have hne : (intLift c α (z, ξ)).2 ≠ 0 :=
          intLift_snd_ne_zero c α (intChartOpen_subset_target α (hW_sub hz))
            (symm_mem_intSource_of_mem_intChartOpen (hW_sub hz)).2 hξ
        have hcomp := diffPrincipalSymbol_comp c hρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR
        rw [Nat.add_comm 1 k, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] at hcomp
        rw [hsum, hcomp, show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring,
          homogExt_mul 1 (k : ℝ) _ _ hne]
    · refine ⟨CoordDiffOp.zero (n + 1) (k + 1), fun _ _ _ _ _ ↦ by simp, fun _ _ ↦ ?_⟩
      simp [diffPrincipalSymbol_zero c hρ, homogExt_zero]
    · rintro Q₁ Q₂ hQ₁ hQ₂ ⟨P₁, hact₁, hsym₁⟩ ⟨P₂, hact₂, hsym₂⟩
      refine ⟨P₁.add P₂, ?_, ?_⟩
      · intro u w z hz hw
        rw [CoordDiffOp.add_applySchwartz, hact₁ u w hz hw, hact₂ u w hz hw]
        rfl
      · intro z ξ hz hξ
        rw [CoordDiffOp.add_principalPoly, hsym₁ hz hξ, hsym₂ hz hξ,
          diffPrincipalSymbol_add c hρ hQ₁ hQ₂, homogExt_add]
    · rintro a Q hQ ⟨P, hact, hsym⟩
      refine ⟨P.smul a, ?_, ?_⟩
      · intro u w z hz hw
        rw [CoordDiffOp.smul_applySchwartz, hact u w hz hw]
        simp [LinearMap.smul_apply, ContMDiffMap.complex_smul_apply]
      · intro z ξ hz hξ
        rw [CoordDiffOp.smul_principalPoly, hsym hz hξ,
          diffPrincipalSymbol_smul c hρ a hQ, homogExt_smul]

end InteriorLocalSymbol

/-! ### Section 2A: Collar Frame, Covector Lift, and Slice / Hadamard Primitives -/

section CollarFrameAndPrimitives

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth $\mathrm{b}$-tangent frame in collar chart `i` at `q = (t, z) ∈ [0, ε) × e_i.target`,
valid up to and including the boundary $t = 0$. -/
def collarFrame (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (q : ℝ × TauCeti.CoordinateSpace n) :
    TauCeti.CoordinateSpace (n + 1) →L[ℝ]
      TangentSpace (𝓡∂ (n + 1)) (collarChartPt atlas i q).1 :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let x := collarChartPt atlas i q
  let tr := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    (atlas.bdryCov.center i)
  let L1 : TauCeti.CoordinateSpace (n + 1) →L[ℝ]
      TangentSpace (𝓡 n) (collarBdryProj c x) :=
    (tr.symmL ℝ (collarBdryProj c x)).comp (tailCLM n)
  let L2 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((collarMu c hρ x.1)⁻¹ • headCLM n).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  (collarDerivInv c x).comp (L1.prod L2)

omit [T2Space X] [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma collarFrame_injective (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q ∈ Ico (0 : ℝ) c.eps ×ˢ
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) :
    Function.Injective (collarFrame hρ atlas i q) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let x := collarChartPt atlas i q
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let tr := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    (atlas.bdryCov.center i)
  have hbase : collarBdryProj c x ∈ tr.baseSet := by
    have hmem : collarBdryProj c x ∈ ei.source := by
      rw [collarBdryProj_collarChartPt atlas i hq.1]
      exact ei.map_target hq.2
    simpa [tr, ei] using hmem
  intro w₁ w₂ hw
  have hpair := congrArg (collarDeriv c x) hw
  have hid : ∀ p : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph x),
      collarDeriv c x (collarDerivInv c x p) = p := fun p ↦ by
    simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T p) (collarDeriv_comp_collarDerivInv c x)
  change collarDeriv c x (collarDerivInv c x _) = collarDeriv c x (collarDerivInv c x _) at hpair
  rw [hid, hid] at hpair
  have h1 := congrArg Prod.fst hpair
  have h2 := congrArg Prod.snd hpair
  have hhead : w₁ 0 = w₂ 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h2
    change (((collarMu c hρ x.1)⁻¹ * w₁ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      (((collarMu c hρ x.1)⁻¹ * w₂ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 at h0
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, ite_true,
      mul_one] at h0
    exact mul_left_cancel₀ (inv_ne_zero (collarMu_pos c hρ x.1).ne') h0
  have htail : tailCoord w₁ = tailCoord w₂ := by
    have h1' := congrArg (tr.continuousLinearMapAt ℝ (collarBdryProj c x)) h1
    change tr.continuousLinearMapAt ℝ (collarBdryProj c x)
        (tr.symmL ℝ (collarBdryProj c x) (tailCoord w₁)) =
      tr.continuousLinearMapAt ℝ (collarBdryProj c x)
        (tr.symmL ℝ (collarBdryProj c x) (tailCoord w₂)) at h1'
    rw [tr.continuousLinearMapAt_symmL hbase, tr.continuousLinearMapAt_symmL hbase] at h1'
    exact h1'
  rw [← consCoord_head_tail w₁, ← consCoord_head_tail w₂, hhead, htail]

omit [RiemannianBundle fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma collarFrame_collarCoordVF (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q ∈ Ico (0 : ℝ) c.eps ×ˢ
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) :
    collarFrame hρ atlas i q (collarCoordVF atlas i δ hδ q) =
      realBVectorFieldSection c hρ δ hδ (collarChartPt atlas i q).1 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let x := collarChartPt atlas i q
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let tr := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    (atlas.bdryCov.center i)
  have hbase : collarBdryProj c x ∈ tr.baseSet := by
    have hmem : collarBdryProj c x ∈ ei.source := by
      rw [collarBdryProj_collarChartPt atlas i hq.1]
      exact ei.map_target hq.2
    simpa [tr, ei] using hmem
  have hsec : realBVectorFieldSection c hρ δ hδ x.1 =
      collarDerivInv c x
        ((collarDeriv c x (realDerivationVectorField δ x.1)).1,
          EuclideanSpace.single (0 : Fin 1) (hδ.choose x.1 / collarMu c hρ x.1)) :=
    dite_eq_left x.2
  rw [hsec]
  change collarDerivInv c x _ = collarDerivInv c x _
  congr 1
  apply Prod.ext
  · have hproj_eq : mfderiv (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c) x
        (realDerivationVectorField δ x.1) =
        (collarDeriv c x (realDerivationVectorField δ x.1)).1 := by
      have hf := (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡∂ 1) (c.toDiffeomorph x)).comp x
        ((c.toDiffeomorph.contMDiff.mdifferentiable (by simp)) x).hasMFDerivAt
      have hmf := hf.mfderiv
      exact congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x.1 →L[ℝ]
        TangentSpace (𝓡 n) (collarBdryProj c x) ↦ L (realDerivationVectorField δ x.1)) hmf
    have htail : tailCoord (collarCoordVF atlas i δ hδ q) =
        tr.continuousLinearMapAt ℝ (collarBdryProj c x)
          (mfderiv (𝓡∂ (n + 1)) (𝓡 n) (collarBdryProj c) x (realDerivationVectorField δ x.1)) := by
      change tailCoord (consCoord (collarCoordVF0 atlas i δ hδ q)
          (collarCoordVFTail atlas i δ q)) = _
      rw [tailCoord_consCoord]
      exact (tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hbase _).symm
    change tr.symmL ℝ (collarBdryProj c x) (tailCoord (collarCoordVF atlas i δ hδ q)) =
      (collarDeriv c x (realDerivationVectorField δ x.1)).1
    rw [htail, tr.symmL_continuousLinearMapAt hbase, hproj_eq]
  · ext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    change (((collarMu c hρ x.1)⁻¹ * (consCoord (collarCoordVF0 atlas i δ hδ q)
        (collarCoordVFTail atlas i δ q) 0)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      EuclideanSpace.single (0 : Fin 1) (hδ.choose x.1 / collarMu c hρ x.1) 0
    rw [consCoord_zero]
    change ((collarMu c hρ x.1)⁻¹ * hδ.choose x.1) *
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 =
      EuclideanSpace.single (0 : Fin 1) (hδ.choose x.1 / collarMu c hρ x.1) 0
    simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one, div_eq_inv_mul]

/-- Collar covector-to-$\mathrm{b}$-tangent lift valid up to $t = 0$. -/
def collarLift (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (q : ℝ × TauCeti.CoordinateSpace n) (ξ : TauCeti.CoordinateSpace (n + 1)) :
    TangentBundle (𝓡∂ (n + 1)) X :=
  let x := collarChartPt atlas i q
  ⟨x.1, collarFrame hρ atlas i q
    (Ring.inverse (gramOp x.1 (collarFrame hρ atlas i q)) ξ)⟩

omit [T2Space X] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
@[simp]
lemma collarLift_proj (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (q : ℝ × TauCeti.CoordinateSpace n) (ξ : TauCeti.CoordinateSpace (n + 1)) :
    (collarLift hρ atlas i q ξ).proj = (collarChartPt atlas i q).1 := by
  simp [collarLift]

omit [T2Space X] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma collarLift_inner (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q ∈ Ico (0 : ℝ) c.eps ×ˢ
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    (ξ w : TauCeti.CoordinateSpace (n + 1)) :
    ⟪(collarLift hρ atlas i q ξ).2, collarFrame hρ atlas i q w⟫_ℝ = ⟪ξ, w⟫_ℝ :=
  gramOp_gramInv_inner (collarChartPt atlas i q).1 (collarFrame_injective hρ atlas i hq) ξ w

omit [T2Space X] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma collarLift_snd_ne_zero (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q ∈ Ico (0 : ℝ) c.eps ×ˢ
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    {ξ : TauCeti.CoordinateSpace (n + 1)} (hξ : ξ ≠ 0) :
    (collarLift hρ atlas i q ξ).2 ≠ 0 := by
  intro h0
  have h := gramOp_gramInv_inner (collarChartPt atlas i q).1
    (collarFrame_injective hρ atlas i hq) ξ ξ
  change collarFrame hρ atlas i q
      (Ring.inverse (gramOp (collarChartPt atlas i q).1 (collarFrame hρ atlas i q)) ξ) = 0 at h0
  rw [h0, inner_zero_left] at h
  exact hξ (inner_self_eq_zero.mp h.symm)

lemma collarLift_realBVectorFieldSymbol (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q ∈ Ico (0 : ℝ) c.eps ×ˢ
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    {ξ : TauCeti.CoordinateSpace (n + 1)} (hξ : ξ ≠ 0) :
    (∑ j : Fin (n + 1), ((collarCoordVF atlas i δ hδ q j : ℝ) : ℂ) * (Complex.I * (ξ j : ℂ))) =
      UnitTangentBundle.homogExt 1 (realBVectorFieldSymbol c hρ δ hδ)
        (collarLift hρ atlas i q ξ) := by
  have hne := collarLift_snd_ne_zero hρ atlas i hq hξ
  rw [homogExt_realBVectorFieldSymbol c hρ δ hδ hne]
  change _ = Complex.I *
    (⟪(collarLift hρ atlas i q ξ).2,
      realBVectorFieldSection c hρ δ hδ (collarChartPt atlas i q).1⟫_ℝ : ℂ)
  rw [← collarFrame_collarCoordVF hρ atlas i δ hδ hq, collarLift_inner hρ atlas i hq,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

omit [T2Space X] [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma complexBCoeff_apply_eq_bCoeff (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) (x : X) :
    complexBCoeff V hV x =
      ((bCoeff V.re (isRealBVectorField_re hV) x : ℝ) : ℂ) +
        Complex.I * ((bCoeff V.im (isRealBVectorField_im hV) x : ℝ) : ℂ) := by
  let g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ContMDiffMap.ofReal (bCoeff V.re (isRealBVectorField_re hV)) +
      Complex.I • ContMDiffMap.ofReal (bCoeff V.im (isRealBVectorField_im hV))
  have hEq : complexBCoeff V hV = g := by
    apply complexBCoeff_unique hρ hV
    ext y
    have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
      apply Derivation.ext_re_im <;> simp
    have hVy := congrArg
      (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
          C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦
        D (ContMDiffMap.ofReal ρ) y) hdec
    have hre := congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ ↦ f y)
      (rho_mul_bCoeff V.re (isRealBVectorField_re hV))
    have him := congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ ↦ f y)
      (rho_mul_bCoeff V.im (isRealBVectorField_im hV))
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply] at hre him
    rw [hVy]
    simp only [g, add_apply, smul_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply, Pi.add_apply, Pi.mul_apply,
      Derivation.complexify_apply_ofReal, ← hre, ← him, Complex.ofReal_mul]
    ring
  rw [hEq]
  simp [g]

end CollarFrameAndPrimitives

section CoordOpBesselAndSlice

variable {d n k : ℕ}

lemma norm_toBessel_le_of_le {r s : ℝ} (hrs : r ≤ s)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ ^ 2 ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 := by
    rw [← paramSobolevNormSq_zero r u, ← paramSobolevNormSq_zero s u]
    have h := paramSobolevNormSq_le_of_le hrs 0 u
    simpa [Real.one_rpow] using h
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

lemma norm_toBessel_iteratedLineDerivOp_le (r : ℝ) :
    ∀ {m : ℕ} (w : Fin m → Fin d) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (m : ℝ)) 2
          (∂^{fun i : Fin m ↦ EuclideanSpace.single (w i) (1 : ℝ)} u)‖ ≤
        (2 * π) ^ m * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖
  | 0, w, u => by
    rw [Nat.cast_zero, sub_zero, pow_zero, one_mul, LineDeriv.iteratedLineDerivOp_fin_zero]
  | m + 1, w, u => by
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    have hsub : r - ((m + 1 : ℕ) : ℝ) = (r - (m : ℝ)) - 1 := by push_cast; ring
    rw [hsub]
    have h1 := norm_toBessel_coordDeriv_le (r - (m : ℝ)) (w 0)
      (∂^{Fin.tail (fun i : Fin (m + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ))} u)
    have h2 := norm_toBessel_iteratedLineDerivOp_le r (Fin.tail w) u
    have htail : Fin.tail (fun i : Fin (m + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ)) =
        fun i ↦ EuclideanSpace.single (Fin.tail w i) (1 : ℝ) := rfl
    rw [htail] at h1
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (m : ℝ) - 1) 2 _‖
        ≤ (2 * π) * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (m : ℝ)) 2 _‖ := h1
      _ ≤ (2 * π) * ((2 * π) ^ m * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * π) ^ (m + 1) * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ := by
          rw [pow_succ']; ring

/-- Apply a `CoordDiffOp` with globally bounded derivatives directly as a map on Schwartz space. -/
def CoordDiffOp.applySchwartzMap (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
  ∑ α : MultiWord d k,
    SchwartzMap.smulLeftCLM ℂ (P.coeff α)
      (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u)

lemma CoordDiffOp.applySchwartzMap_apply (P : CoordDiffOp d k)
    (hP_bdd : ∀ α m, ∃ C : ℝ, ∀ x : TauCeti.CoordinateSpace d,
      ‖iteratedFDeriv ℝ m (P.coeff α) x‖ ≤ C)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    P.applySchwartzMap u x = P.applySchwartz u x := by
  rw [CoordDiffOp.applySchwartzMap, CoordDiffOp.applySchwartz_def]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have htg := hasTemperateGrowth_of_bounded_derivs (P.smooth α) (hP_bdd α)
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  rfl

private lemma exists_schwartz_integral_one :
    ∃ ψ₀ : 𝓢(ℝ, ℂ), ∫ x : ℝ, ψ₀ x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_cs : HasCompactSupport (fun x : ℝ ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hb_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let g : 𝓢(ℝ, ℂ) := hb_cs.toSchwartzMap hb_cd
  have hg_val : ∀ x : ℝ, g x = (b x : ℂ) := HasCompactSupport.toSchwartzMap_toFun hb_cs hb_cd
  have hb_int : Integrable (fun x : ℝ ↦ b x) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hpos : 0 < ∫ x : ℝ, b x := by
    have hle : ∫ x in Icc (-1 : ℝ) 1, (1 : ℝ) ≤ ∫ x in Icc (-1 : ℝ) 1, b x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hb_int.integrableOn measurableSet_Icc fun x hx ↦ ?_
      have hx' : x ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact hx
      rw [b.one_of_mem_closedBall hx']
    have hset : ∫ x in Icc (-1 : ℝ) 1, b x ≤ ∫ x : ℝ, b x :=
      setIntegral_le_integral hb_int (.of_forall fun x ↦ b.nonneg)
    have h1 : ∫ x in Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
      norm_num
    linarith
  let c : ℂ := ((∫ x : ℝ, b x : ℝ) : ℂ)⁻¹
  refine ⟨c • g, ?_⟩
  simp only [smul_apply, smul_eq_mul, integral_const_mul, hg_val]
  have hint_coe : (∫ a : ℝ, (b a : ℂ)) = ((∫ a : ℝ, b a : ℝ) : ℂ) := integral_ofReal
  rw [hint_coe]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')

lemma partialFourierX_prodWave_eq_integral_smul (ζ : ℝ) (ψ₀ : 𝓢(ℝ, ℂ))
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    partialFourierX (prodWave ζ ψ₀ w) ζ = (∫ x : ℝ, ψ₀ x) • w := by
  ext z
  rw [partialFourierX_apply, smul_apply, smul_eq_mul, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [prodWave_apply, consCoord_zero, tailCoord_consCoord]
  simp only [Circle.smul_def, smul_eq_mul]
  have hcancel : (𝐞 (-(x * ζ)) : ℂ) * (𝐞 (ζ * x) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, show -(x * ζ) + ζ * x = 0 by ring,
      AddChar.map_zero_eq_one, Circle.coe_one]
  calc (𝐞 (-(x * ζ)) : ℂ) * ((𝐞 (ζ * x) : ℂ) * ψ₀ x * w z)
      = ((𝐞 (-(x * ζ)) : ℂ) * (𝐞 (ζ * x) : ℂ)) * (ψ₀ x * w z) := by ring
    _ = ψ₀ x * w z := by rw [hcancel, one_mul]

/-- Slice action of `N.vfComp v hv` when both `N` and `v` are $x_0$-independent with bounded
derivatives of all orders. -/
lemma CoordDiffOp.sliceOp_vfComp_applySchwartz (N : CoordDiffOp (n + 1) k)
    (hN_ind : ∀ α x z, N.coeff α (consCoord x z) = N.coeff α (consCoord 0 z))
    (hN_bdd : ∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m (N.coeff α) p‖ ≤ C)
    (v : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hv_ind : ∀ j x z, v j (consCoord x z) = v j (consCoord 0 z))
    (ζ : ℝ) (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (z : TauCeti.CoordinateSpace n) :
    ((N.vfComp v hv).sliceOp ζ).applySchwartz w z =
      v 0 (consCoord 0 z) * ((2 * π * Complex.I * (ζ : ℂ)) * (N.sliceOp ζ).applySchwartz w z) +
      ∑ j : Fin n, v j.succ (consCoord 0 z) *
        fderiv ℝ ((N.sliceOp ζ).applySchwartz w) z (EuclideanSpace.single j (1 : ℝ)) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_schwartz_integral_one
  let u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := prodWave ζ ψ₀ w
  have hu_pf : partialFourierX u ζ = w := by
    rw [partialFourierX_prodWave_eq_integral_smul, hψ₀, one_smul]
  have hvf_ind : ∀ α x y,
      (N.vfComp v hv).coeff α (consCoord x y) = (N.vfComp v hv).coeff α (consCoord 0 y) := by
    intro α x y
    rw [CoordDiffOp.vfComp_coeff, CoordDiffOp.vfComp_coeff]
    congr 1
    · by_cases h : α.1.1 < k + 1
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hv_ind j x y]
        congr 1
        have hshift : N.coeff ⟨⟨α.1.1, h⟩, α.2⟩ =
            fun p ↦ N.coeff ⟨⟨α.1.1, h⟩, α.2⟩ (p + consCoord x 0) := by
          ext p
          have h1 : p + consCoord x 0 = consCoord (p 0 + x) (tailCoord p) := by
            ext i; exact Fin.cases (by simp) (fun m ↦ by simp) i
          rw [h1, hN_ind, ← hN_ind _ (p 0) (tailCoord p), consCoord_head_tail]
        have hfd : fderiv ℝ (N.coeff ⟨⟨α.1.1, h⟩, α.2⟩) (consCoord 0 y) =
            fderiv ℝ (N.coeff ⟨⟨α.1.1, h⟩, α.2⟩) (consCoord x y) := by
          conv_lhs => rw [hshift]
          rw [fderiv_comp_add_right]
          have hadd : consCoord 0 y + consCoord x 0 = consCoord x y := by
            ext i; exact Fin.cases (by simp) (fun m ↦ by simp) i
          rw [hadd]
        rw [hfd]
      · simp [h]
    · by_cases hm : 0 < α.1.1
      · simp only [hm, ↓reduceDIte, hv_ind _ x y, hN_ind _ x y]
      · simp [hm]
  let S : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := N.applySchwartzMap u
  have hS_eq : (S : TauCeti.CoordinateSpace (n + 1) → ℂ) = N.applySchwartz u :=
    funext (N.applySchwartzMap_apply hN_bdd u)
  have hS_pf : (partialFourierX S ζ : TauCeti.CoordinateSpace n → ℂ) =
      (N.sliceOp ζ).applySchwartz w := by
    funext y
    rw [partialFourierX_apply, ← hu_pf, N.sliceOp_applySchwartz_partialFourierX hN_ind u ζ y]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    rw [hS_eq]
  have h1 := (N.vfComp v hv).sliceOp_applySchwartz_partialFourierX hvf_ind u ζ z
  rw [hu_pf] at h1
  rw [h1]
  have hpt : ∀ x : ℝ,
      𝐞 (-(x * ζ)) • (N.vfComp v hv).applySchwartz u (consCoord x z) =
        ∑ j : Fin (n + 1),
          v j (consCoord 0 z) *
            (𝐞 (-(x * ζ)) •
              (∂_{EuclideanSpace.single j (1 : ℝ)} S) (consCoord x z)) := by
    intro x
    rw [CoordDiffOp.vfComp_applySchwartz, ← hS_eq, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_ind j x z, SchwartzMap.lineDerivOp_apply_eq_fderiv, Circle.smul_def, smul_eq_mul]
    ring
  simp_rw [hpt]
  have hint : ∀ j : Fin (n + 1),
      Integrable (fun x : ℝ ↦
        v j (consCoord 0 z) *
          (𝐞 (-(x * ζ)) • (∂_{EuclideanSpace.single j (1 : ℝ)} S) (consCoord x z))) volume := by
    intro j
    let T := ∂_{EuclideanSpace.single j (1 : ℝ)} S
    have hcont : Continuous (fun x : ℝ ↦
        𝐞 (-(x * ζ)) • T (consCoord x z)) :=
      (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const).neg).smul
        (T.continuous.comp ((consCoordCLM n).continuous.comp
          (continuous_id.prodMk continuous_const)))
    obtain ⟨C₀, hC₀⟩ := T.decay' 0 0
    obtain ⟨C₂, hC₂⟩ := T.decay' 2 0
    have hdom : Integrable (fun x : ℝ ↦ (max C₀ 0 + max C₂ 0) * (1 + x ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine (hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)).const_mul _
    rw [Circle.norm_smul]
    have h0 : ‖T (consCoord x z)‖ ≤ max C₀ 0 := by
      have := hC₀ (consCoord x z); rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have h2 : x ^ 2 * ‖T (consCoord x z)‖ ≤ max C₂ 0 := by
      have hsq : x ^ 2 ≤ ‖consCoord x z‖ ^ 2 := by
        rw [norm_consCoord_sq]; nlinarith [sq_nonneg ‖z‖]
      have := hC₂ (consCoord x z); rw [norm_iteratedFDeriv_zero] at this
      exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans
        (this.trans (le_max_left _ _))
    exact (le_mul_inv_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)).mpr (by linarith)
  rw [integral_finsetSum _ (fun j _ ↦ hint j), Fin.sum_univ_succ]
  congr 1
  · rw [integral_const_mul, ← partialFourierX_apply, partialFourierX_lineDerivOp_zero,
      smul_apply, smul_eq_mul, congrFun hS_pf z]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← partialFourierX_apply, partialFourierX_lineDerivOp_succ,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, hS_pf]

lemma bounded_derivs_comp_tail_of_cs {g : TauCeti.CoordinateSpace n → ℂ}
    (hg_cs : HasCompactSupport g) (hg_cd : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ g (tailCoord p)) ∧
      ∀ m : ℕ, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
        ‖iteratedFDeriv ℝ m (fun q : TauCeti.CoordinateSpace (n + 1) ↦ g (tailCoord q)) p‖ ≤ C := by
  let gS : 𝓢(TauCeti.CoordinateSpace n, ℂ) := hg_cs.toSchwartzMap hg_cd
  have hgS_eq : (gS : TauCeti.CoordinateSpace n → ℂ) = g :=
    funext (HasCompactSupport.toSchwartzMap_toFun hg_cs hg_cd)
  exact bounded_derivs_comp_tail hg_cd fun m ↦ by
    obtain ⟨C, hC⟩ := gS.decay' 0 m
    refine ⟨C, fun z ↦ ?_⟩
    have h1 := hC z
    rw [pow_zero, one_mul] at h1
    change ‖iteratedFDeriv ℝ m (gS : TauCeti.CoordinateSpace n → ℂ) z‖ ≤ C at h1
    rwa [hgS_eq] at h1

/-- Hadamard $O(e^R)$ left-tail Bessel-potential bound for the difference between a collar
operator and its frozen boundary normal operator. -/
theorem exists_hadamard_leftTail_bound {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (c : RhoCollar ρ)
    {K : Set (TauCeti.CoordinateSpace n)} (hK : IsCompact K)
    (F : MultiWord (n + 1) k → ℝ × TauCeti.CoordinateSpace n → ℂ)
    (hF_cd : ∀ α, ContDiffOn ℝ ∞ (F α) (Ico (0 : ℝ) c.eps ×ˢ univ))
    (hF_zero : ∀ α (q : ℝ × TauCeti.CoordinateSpace n), q.2 ∉ K → F α q = 0)
    (P N : CoordDiffOp (n + 1) k)
    (hP_coeff : ∀ α p, P.coeff α p = collarRadCut c (p 0) * F α (Real.exp (p 0), tailCoord p))
    (hN_coeff : ∀ α p, N.coeff α p = F α (0, tailCoord p))
    (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R ≤ Real.log (c.eps / 5) - 2 →
      ∀ w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
                collarLeftCut R (p 0))
              (P.applySchwartzMap w - N.applySchwartzMap w))‖ ≤
          C * Real.exp R * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖ := by
  obtain ⟨η, hη_cs, _, hη_one⟩ := exists_complex_schwartz_cutoff_between hK isOpen_univ
    (subset_univ K)
  have hP_bdd : ∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m (P.coeff α) p‖ ≤ C := fun α ↦ by
    have hsub : Icc (0 : ℝ) (c.eps / 4) ×ˢ (univ : Set (TauCeti.CoordinateSpace n)) ⊆
        Ico (0 : ℝ) c.eps ×ˢ univ :=
      prod_mono (fun t ht ↦ ⟨ht.1, by linarith [c.eps_pos, ht.2]⟩) Subset.rfl
    have hbd := (bounded_derivs_collarPullback_of_contDiffOn c hK ((hF_cd α).mono hsub)
      (hF_zero α) (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
      (log_two_ninths_lt_log_div_four c) (fun x hx ↦ collarRadCut_eq_zero_of_ge c hx)).2
    have hfun : P.coeff α = fun p ↦ collarRadCut c (p 0) * F α (Real.exp (p 0), tailCoord p) :=
      funext (hP_coeff α)
    rwa [hfun]
  have hN_bdd : ∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m (N.coeff α) p‖ ≤ C := fun α ↦ by
    have h0_cd : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace n ↦ F α (0, z)) := by
      have hmap : MapsTo (fun z : TauCeti.CoordinateSpace n ↦ ((0 : ℝ), z)) univ
          (Ico (0 : ℝ) c.eps ×ˢ univ) := fun _ _ ↦ ⟨⟨le_rfl, c.eps_pos⟩, trivial⟩
      exact contDiffOn_univ.mp <| (hF_cd α).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn hmap
    have h0_cs : HasCompactSupport (fun z : TauCeti.CoordinateSpace n ↦ F α (0, z)) :=
      HasCompactSupport.intro hK fun z hz ↦ hF_zero α (0, z) hz
    have hfun : N.coeff α = fun p ↦ F α (0, tailCoord p) := funext (hN_coeff α)
    rw [hfun]
    exact (bounded_derivs_comp_tail_of_cs h0_cs h0_cd).2
  have hterm : ∀ α : MultiWord (n + 1) k, ∃ C_α : ℝ, 0 ≤ C_α ∧
      ∀ R : ℝ, R ≤ Real.log (c.eps / 5) - 2 →
        ‖smulBoundedCLM (r - (k : ℝ))
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦
              collarLeftCut R (p 0) * (P.coeff α p - N.coeff α p))‖ ≤
          C_α * Real.exp R := fun α ↦ by
    let Dα : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦ F α q - F α (0, q.2)
    have hD_cd : ContDiffOn ℝ ∞ Dα (Ico (0 : ℝ) c.eps ×ˢ univ) :=
      (hF_cd α).sub ((hF_cd α).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        fun _ _ ↦ ⟨⟨le_rfl, c.eps_pos⟩, trivial⟩)
    obtain ⟨Gα, hG_cd, hG_eq⟩ := exists_contDiffOn_smul_fst_of_zero_on_boundary
      isOpen_univ c.eps_pos hD_cd (fun y _ ↦ sub_self _)
    let Hα : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦ η q.2 * Gα q
    have hsub : Icc (0 : ℝ) (c.eps / 4) ×ˢ (univ : Set (TauCeti.CoordinateSpace n)) ⊆
        Ico (0 : ℝ) c.eps ×ˢ univ :=
      prod_mono (fun t ht ↦ ⟨ht.1, by linarith [c.eps_pos, ht.2]⟩) Subset.rfl
    have hH_cd : ContDiffOn ℝ ∞ Hα (Icc (0 : ℝ) (c.eps / 4) ×ˢ univ) :=
      (η.smooth'.comp contDiff_snd).contDiffOn.mul (hG_cd.mono hsub)
    have hH_zero : ∀ q : ℝ × TauCeti.CoordinateSpace n,
        q.2 ∉ tsupport (η : TauCeti.CoordinateSpace n → ℂ) → Hα q = 0 := fun q hq ↦ by
      simp [Hα, image_eq_zero_of_notMem_tsupport hq]
    obtain ⟨C_α, hC_α_nn, hC_α⟩ := exists_norm_smulBoundedCLM_leftTail_exp_le c (r - (k : ℝ))
      hη_cs hH_cd hH_zero
    refine ⟨C_α, hC_α_nn, fun R hR ↦ ?_⟩
    have hfun : (fun p : TauCeti.CoordinateSpace (n + 1) ↦
        collarLeftCut R (p 0) * (P.coeff α p - N.coeff α p)) =
        fun p ↦ ((Real.exp (p 0) : ℝ) : ℂ) * collarLeftCut R (p 0) *
          Hα (Real.exp (p 0), tailCoord p) := by
      ext p
      by_cases hle : p 0 ≤ R + 1
      · have hcut1 : collarRadCut c (p 0) = 1 := collarRadCut_eq_one_of_le c (by linarith)
        have hmem : (Real.exp (p 0), tailCoord p) ∈ Ico (0 : ℝ) c.eps ×ˢ univ := by
          refine ⟨⟨(Real.exp_pos _).le, ?_⟩, trivial⟩
          calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 5)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = c.eps / 5 := Real.exp_log (by linarith [c.eps_pos])
            _ < c.eps := by linarith [c.eps_pos]
        rw [hP_coeff, hN_coeff, hcut1, one_mul]
        have hfac := hG_eq (Real.exp (p 0), tailCoord p) hmem
        simp only [Dα, Complex.real_smul] at hfac
        by_cases hK_mem : tailCoord p ∈ K
        · have hη1 : η (tailCoord p) = 1 :=
            mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hη_one _ hK_mem)
          rw [hfac]
          simp only [Hα, hη1]
          ring
        · have h0L : F α (Real.exp (p 0), tailCoord p) - F α (0, tailCoord p) = 0 := by
            rw [hF_zero α _ hK_mem, hF_zero α _ hK_mem, sub_self]
          rw [h0L] at hfac
          have hG0 : Gα (Real.exp (p 0), tailCoord p) = 0 :=
            (mul_eq_zero.mp hfac.symm).resolve_left
              (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
          rw [h0L, mul_zero]
          simp [Hα, hG0]
      · have h0 : collarLeftCut R (p 0) = 0 := collarLeftCut_eq_zero_of_ge R (by linarith)
        simp [h0]
    rw [hfun]
    exact hC_α R hR
  choose C_α hC_α_nn hC_α using hterm
  refine ⟨∑ α : MultiWord (n + 1) k, C_α α * (2 * π) ^ α.1.1,
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (hC_α_nn α) (by positivity), fun R hR w ↦ ?_⟩
  obtain ⟨hLC_cd, hLC_bd⟩ := bounded_derivs_comp_head (n := n)
    (contDiff_collarLeftCut R) (bounded_derivs_collarLeftCut R)
  have hLC_tg := hasTemperateGrowth_of_bounded_derivs hLC_cd hLC_bd
  have hdiff_cd : ∀ α : MultiWord (n + 1) k,
      ContDiff ℝ ∞ (fun q ↦ P.coeff α q - N.coeff α q) :=
    fun α ↦ (P.smooth α).sub (N.smooth α)
  have hdiff_bd : ∀ (α : MultiWord (n + 1) k) (m : ℕ), ∃ C : ℝ, ∀ q,
      ‖iteratedFDeriv ℝ m (fun y ↦ P.coeff α y - N.coeff α y) q‖ ≤ C := fun α m ↦ by
    obtain ⟨C1, hC1⟩ := hP_bdd α m
    obtain ⟨C2, hC2⟩ := hN_bdd α m
    refine ⟨C1 + C2, fun q ↦ ?_⟩
    change ‖iteratedFDeriv ℝ m (P.coeff α - N.coeff α) q‖ ≤ C1 + C2
    rw [iteratedFDeriv_sub ((P.smooth α).of_le (by exact_mod_cast le_top))
      ((N.smooth α).of_le (by exact_mod_cast le_top))]
    exact (norm_sub_le _ _).trans (add_le_add (hC1 q) (hC2 q))
  have hdecomp : SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
      (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          collarLeftCut R (p 0))
        (P.applySchwartzMap w - N.applySchwartzMap w)) =
      ∑ α : MultiWord (n + 1) k,
        smulBoundedCLM (r - (k : ℝ))
          (fun p : TauCeti.CoordinateSpace (n + 1) ↦
            collarLeftCut R (p 0) * (P.coeff α p - N.coeff α p))
          (SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
            (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} w)) := by
    have hsw : SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          collarLeftCut R (p 0))
        (P.applySchwartzMap w - N.applySchwartzMap w) =
        ∑ α : MultiWord (n + 1) k,
          SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦
              collarLeftCut R (p 0) * (P.coeff α p - N.coeff α p))
            (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} w) := by
      ext p
      rw [SchwartzMap.smulLeftCLM_apply_apply hLC_tg, sub_apply,
        P.applySchwartzMap_apply hP_bdd, N.applySchwartzMap_apply hN_bdd,
        P.applySchwartz_def, N.applySchwartz_def, sum_apply, ← Finset.sum_sub_distrib,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      obtain ⟨hprod_cd, hprod_bd⟩ := bounded_derivs_mul hLC_cd (hdiff_cd α) hLC_bd (hdiff_bd α)
      rw [SchwartzMap.smulLeftCLM_apply_apply
        (hasTemperateGrowth_of_bounded_derivs hprod_cd hprod_bd)]
      simp only [smul_eq_mul]
      ring
    rw [hsw, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    obtain ⟨hprod_cd, hprod_bd⟩ := bounded_derivs_mul hLC_cd (hdiff_cd α) hLC_bd (hdiff_bd α)
    exact (smulBoundedCLM_toBessel (r - (k : ℝ)) hprod_cd hprod_bd _).symm
  rw [hdecomp]
  calc ‖∑ α : MultiWord (n + 1) k, _‖
      ≤ ∑ α : MultiWord (n + 1) k,
          ‖smulBoundedCLM (r - (k : ℝ))
              (fun p : TauCeti.CoordinateSpace (n + 1) ↦
                collarLeftCut R (p 0) * (P.coeff α p - N.coeff α p))
              (SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
                (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} w))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ α : MultiWord (n + 1) k,
          (C_α α * Real.exp R) *
            ((2 * π) ^ α.1.1 * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have hord : r - (k : ℝ) ≤ r - (α.1.1 : ℝ) := by
          have : (α.1.1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ α.1.2)
          linarith
        have hd : ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
              (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} w)‖ ≤
            (2 * π) ^ α.1.1 * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖ :=
          (norm_toBessel_le_of_le hord _).trans (norm_toBessel_iteratedLineDerivOp_le r α.2 w)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hC_α α R hR) hd (norm_nonneg _)
            (mul_nonneg (hC_α_nn α) (Real.exp_pos R).le))
    _ = (∑ α : MultiWord (n + 1) k, C_α α * (2 * π) ^ α.1.1) * Real.exp R *
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ by ring

end CoordOpBesselAndSlice

end Microlocal
