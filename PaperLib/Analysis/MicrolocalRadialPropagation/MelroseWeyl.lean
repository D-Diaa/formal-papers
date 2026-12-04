module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryElliptic
public import PaperLib.Analysis.MicrolocalRadialPropagation.InteriorElliptic
public import PaperLib.Analysis.MicrolocalRadialPropagation.SobolevDuality
public import PaperLib.Analysis.MicrolocalRadialPropagation.BDiffExtend
public import PaperLib.Analysis.MicrolocalRadialPropagation.WeylProfile

import TauCeti.Analysis.Fredholm.Proper
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Drifting Weyl Sequences and Melrose Fredholm Necessity

Proves the necessity direction of Melrose's $\mathrm{b}$-elliptic Fredholm characterization: if a
$\mathrm{b}$-elliptic differential operator $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ extends to a
Fredholm operator $H_{\mathrm{b}}^{r, \ell}(X) \to H_{\mathrm{b}}^{r - k, \ell}(X)$, then its
Mellin-reduced indicial family $\widehat{N}_\sigma(G)$ is bijective on
$C^\infty(\partial X; \mathbb{C})$ along the entire horizontal line $\mathrm{Im}\,\sigma = -\ell$.

## Main declarations

- `Microlocal.bijective_mellinNormalOp_of_isFredholm_bDiffOpExtendConst`: Fredholmness of
  `bDiffOpExtendConst` implies indicial bijectivity on $\mathrm{Im}\,\sigma = -\ell$.
-/

public section

noncomputable section

open scoped Manifold ContDiff Real InnerProductSpace FourierTransform SchwartzMap
open MeasureTheory Set Topology Filter Bundle
open TauCeti
open PaperLib.Microlocal

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Section 2: Global Drifting Weyl Sequence and Fredholm Necessity -/

section FredholmNecessity

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma hasCompactSupport_prodWave_weyl {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    HasCompactSupport (prodWave ζ₀ (weylScaledBump L x₀ hL)
      (closedLocSchwartz atlas.bdryCov i g) : TauCeti.CoordinateSpace (n + 1) → ℂ) := by
  let K : Set (TauCeti.CoordinateSpace (n + 1)) :=
    (consCoordMeasEquiv n) ''
      (Set.Icc (x₀ - L / 2) (x₀ + L / 2) ×ˢ closedChartCompact atlas.bdryCov i)
  have hcont : Continuous (consCoordMeasEquiv n :
      ℝ × TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace (n + 1)) := by
    have h1 : (consCoordMeasEquiv n : ℝ × TauCeti.CoordinateSpace n → _) = consCoordCLM n := by
      funext q
      exact (consCoordMeasEquiv_apply (n := n) q.1 q.2).trans (consCoordCLM_apply n q).symm
    rw [h1]
    exact (consCoordCLM n).continuous
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedChartCompact atlas.bdryCov i)).image hcont
  refine HasCompactSupport.intro hK_comp fun p hp ↦ ?_
  rw [prodWave_apply]
  by_cases hx : p 0 ∈ Set.Icc (x₀ - L / 2) (x₀ + L / 2)
  · have hcc : tailCoord p ∉ closedChartCompact atlas.bdryCov i := fun hmem ↦
      hp ⟨(p 0, tailCoord p), ⟨hx, hmem⟩,
        (consCoordMeasEquiv_apply (n := n) (p 0) (tailCoord p)).trans (consCoord_head_tail p)⟩
    have hg0 : closedLocSchwartz atlas.bdryCov i g (tailCoord p) = 0 := by
      rw [closedLocSchwartz_apply]
      let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
      by_cases ht : tailCoord p ∈ ei.target
      · have hnt : ei.symm (tailCoord p) ∉ tsupport (atlas.bdryCov.cutoff i : _ → ℝ) :=
          fun hm ↦ hcc ⟨ei.symm (tailCoord p), hm, ei.right_inv ht⟩
        rw [closedLocFun_apply_of_mem atlas.bdryCov i g ht,
          image_eq_zero_of_notMem_tsupport hnt]
        simp
      · exact closedLocFun_apply_of_notMem atlas.bdryCov i g ht
    rw [hg0, mul_zero]
  · rw [weylScaledBump_eq_zero_of_notMem_Icc L x₀ hL hx, smul_zero, zero_mul]

private def weylGlobal {c : RhoCollar ρ} (atlas : BChartAtlas c) (ℓ ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) : vanishingToInfiniteOrder ρ :=
  ∑ i : Fin atlas.bdryCov.count,
    bCollarReconSmooth atlas i ℓ
      (prodWave ζ₀ (weylScaledBump L x₀ hL) (closedLocSchwartz atlas.bdryCov i g))
      (hasCompactSupport_prodWave_weyl atlas i ζ₀ L x₀ hL g)

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma weylGlobal_apply_sum {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (ℓ ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) (x : X) :
    (weylGlobal atlas ℓ ζ₀ L x₀ hL g).1 x =
      ∑ i : Fin atlas.bdryCov.count,
        bCollarReconFunVal atlas i ℓ
          (prodWave ζ₀ (weylScaledBump L x₀ hL) (closedLocSchwartz atlas.bdryCov i g)) x := by
  dsimp only [weylGlobal]
  have h1 : ∀ (s : Finset (Fin atlas.bdryCov.count))
      (f : Fin atlas.bdryCov.count → vanishingToInfiniteOrder ρ),
      (∑ i ∈ s, f i).1 x = ∑ i ∈ s, (f i).1 x := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((f a).1 x + ·) ih
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ bCollarReconSmooth_apply _ _ _ _ _ x

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma weylGlobal_eq_zero_of_rho_ge {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (ℓ ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
    {x : X} (hx : Real.exp (x₀ + L / 2) < ρ x) :
    (weylGlobal atlas ℓ ζ₀ L x₀ hL g).1 x = 0 := by
  rw [weylGlobal_apply_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hsrc : x ∈ collarChartSource atlas i
  · rw [bCollarReconFunVal_apply_of_mem atlas i ℓ _ hsrc, prodWave_apply]
    have hhead : (collarLogCoord atlas i x) 0 = Real.log (ρ x) := by
      rw [collarLogCoord_of_mem atlas i hsrc.2.1, consCoord_zero]
    have hgt : x₀ + L / 2 < (collarLogCoord atlas i x) 0 := by
      rw [hhead, ← Real.log_exp (x₀ + L / 2)]
      exact Real.log_lt_log (Real.exp_pos _) hx
    have hnot : (collarLogCoord atlas i x) 0 ∉ Set.Icc (x₀ - L / 2) (x₀ + L / 2) := fun hm ↦
      not_lt.mpr hm.2 hgt
    rw [weylScaledBump_eq_zero_of_notMem_Icc L x₀ hL hnot, smul_zero, zero_mul, mul_zero]
  · exact bCollarReconFunVal_apply_of_notMem atlas i ℓ _ hsrc

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma weylGlobal_apply_collar {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (ℓ ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
    {x : X} (hx_col : x ∈ (c.collarOpens : Set X)) (hpos : 0 < ρ x) (hlt : ρ x ≤ c.eps / 10) :
    (weylGlobal atlas ℓ ζ₀ L x₀ hL g).1 x =
      ((Real.exp (ℓ * Real.log (ρ x)) : ℝ) : ℂ) *
        (𝐞 (ζ₀ * Real.log (ρ x)) • weylScaledBump L x₀ hL (Real.log (ρ x))) *
        g (collarBdryProj c ⟨x, hx_col⟩) := by
  rw [weylGlobal_apply_sum]
  let y : ↥((𝓡∂ (n + 1)).boundary X) := collarBdryProj c ⟨x, hx_col⟩
  have hrad1 : radCut0 c x = 1 := by
    rw [radCut0_apply]; exact radCutVal0_eq_one_of_le c hlt
  have hterm : ∀ i : Fin atlas.bdryCov.count,
      bCollarReconFunVal atlas i ℓ
        (prodWave ζ₀ (weylScaledBump L x₀ hL) (closedLocSchwartz atlas.bdryCov i g)) x =
      (((atlas.bdryCov.cutoff i y) ^ 2 : ℝ) : ℂ) *
        (((Real.exp (ℓ * Real.log (ρ x)) : ℝ) : ℂ) *
          (𝐞 (ζ₀ * Real.log (ρ x)) • weylScaledBump L x₀ hL (Real.log (ρ x))) * g y) := fun i ↦ by
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    by_cases hy : y ∈ ei.source
    · have hsrc : x ∈ collarChartSource atlas i := ⟨hpos, ⟨hx_col, hy⟩⟩
      rw [bCollarReconFunVal_apply_of_mem atlas i ℓ _ hsrc, prodWave_apply, closedLocSchwartz_apply]
      have hcoord : collarLogCoord atlas i x = consCoord (Real.log (ρ x)) (ei y) :=
        collarLogCoord_of_mem atlas i hx_col
      have hhead : (collarLogCoord atlas i x) 0 = Real.log (ρ x) := by
        rw [hcoord, consCoord_zero]
      have htail : tailCoord (collarLogCoord atlas i x) = ei y := by
        rw [hcoord, tailCoord_consCoord]
      have hzt : ei y ∈ ei.target := ei.map_source hy
      have hleft : ei.symm (ei y) = y := ei.left_inv hy
      have hdens_pos : 0 < √(closedChartDensity atlas.bdryCov i (ei y)) :=
        Real.sqrt_pos.mpr (closedChartDensity_pos atlas.bdryCov i hzt)
      rw [hhead, htail, closedLocFun_apply_of_mem atlas.bdryCov i g hzt, hleft, hrad1, mul_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      have hcancel : (((√(closedChartDensity atlas.bdryCov i (ei y)))⁻¹ : ℝ) : ℂ) *
          ((√(closedChartDensity atlas.bdryCov i (ei y)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hdens_pos.ne', Complex.ofReal_one]
      calc ((Real.exp (ℓ * Real.log (ρ x)) : ℝ) : ℂ) * ((atlas.bdryCov.cutoff i y : ℝ) : ℂ) *
            (((√(closedChartDensity atlas.bdryCov i (ei y)))⁻¹ : ℝ) : ℂ) *
            ((𝐞 (ζ₀ * Real.log (ρ x)) • weylScaledBump L x₀ hL (Real.log (ρ x))) *
              (((atlas.bdryCov.cutoff i y : ℝ) : ℂ) *
                ((√(closedChartDensity atlas.bdryCov i (ei y)) : ℝ) : ℂ) * g y))
          = ((((√(closedChartDensity atlas.bdryCov i (ei y)))⁻¹ : ℝ) : ℂ) *
              ((√(closedChartDensity atlas.bdryCov i (ei y)) : ℝ) : ℂ)) *
              (((atlas.bdryCov.cutoff i y : ℝ) : ℂ) ^ 2 *
                (((Real.exp (ℓ * Real.log (ρ x)) : ℝ) : ℂ) *
                  (𝐞 (ζ₀ * Real.log (ρ x)) • weylScaledBump L x₀ hL (Real.log (ρ x))) * g y)) := by
              ring
        _ = _ := by rw [hcancel, one_mul]
    · have hnsrc : x ∉ collarChartSource atlas i := fun h ↦ hy h.2.2
      have hcut0 : atlas.bdryCov.cutoff i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hy (atlas.bdryCov.tsupport_cutoff_subset i hm)
      rw [bCollarReconFunVal_apply_of_notMem atlas i ℓ _ hnsrc, hcut0]
      simp
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, atlas.bdryCov.sum_cutoff_sq y,
    Complex.ofReal_one, one_mul]
  rfl

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma bIntLocSchwartz_weylGlobal_eq_zero (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (ℓ ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (hsupp : x₀ + L / 2 < Real.log (c.eps / 10))
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) (a : Fin atlas.intCount) :
    bIntLocSchwartz hρ atlas a (weylGlobal atlas ℓ ζ₀ L x₀ hL g) = 0 := by
  ext z
  rw [bIntLocSchwartz_apply, zero_apply]
  by_cases hzI : z ∈ intChartOpen ρ (atlas.intCenter a)
  · rw [bIntLocFun_apply_of_mem atlas a _ hzI]
    let x := (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z
    by_cases hrho : ρ x ≤ c.eps / 10
    · have hrad : radCutVal1 c (ρ x) = 0 := radCutVal1_eq_zero_of_le c hrho
      have hw0 : intWeight atlas a x = 0 := by
        change radCutVal1 c (ρ x) * atlas.intCutoff a x = 0
        rw [hrad, zero_mul]
      rw [hw0]; simp
    · have hgt : Real.exp (x₀ + L / 2) < ρ x := by
        calc Real.exp (x₀ + L / 2) < Real.exp (Real.log (c.eps / 10)) :=
              Real.exp_lt_exp.mpr hsupp
          _ = c.eps / 10 := Real.exp_log (by linarith [c.eps_pos])
          _ < ρ x := not_le.mp hrho
      rw [weylGlobal_eq_zero_of_rho_ge atlas ℓ ζ₀ L x₀ hL g hgt, mul_zero]
  · exact bIntLocFun_apply_of_notMem atlas a _ hzI

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma bCollarLocSchwartz_weylGlobal (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (ℓ ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (hsupp : x₀ + L / 2 < Real.log (c.eps / 10))
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) (i : Fin atlas.bdryCov.count) :
    bCollarLocSchwartz hρ atlas i ℓ (weylGlobal atlas ℓ ζ₀ L x₀ hL g) =
      prodWave ζ₀ (weylScaledBump L x₀ hL) (closedLocSchwartz atlas.bdryCov i g) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  ext p
  rw [bCollarLocSchwartz_apply, prodWave_apply, closedLocSchwartz_apply]
  by_cases hpi : p ∈ collarLogOpen c atlas i
  · rw [bCollarLocFun_apply_of_mem atlas i ℓ _ hpi,
      closedLocFun_apply_of_mem atlas.bdryCov i g hpi.2]
    by_cases hp_lt : p 0 < Real.log (c.eps / 10)
    · have hsrc := collarRawParam_mem_collarChartSource atlas i hpi
      have hcol : collarRawParam atlas i p ∈ (c.collarOpens : Set X) := hsrc.2.1
      have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) :=
        rho_collarRawParam atlas i hpi.1
      have hpos : 0 < ρ (collarRawParam atlas i p) := by rw [hrho]; exact Real.exp_pos _
      have hle10 : ρ (collarRawParam atlas i p) ≤ c.eps / 10 := by
        rw [hrho]
        calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 10)) := Real.exp_le_exp.mpr hp_lt.le
          _ = c.eps / 10 := Real.exp_log (by linarith [c.eps_pos])
      have hrad1 : radCutVal0 c (Real.exp (p 0)) = 1 := radCutVal0_eq_one_of_le c (hrho ▸ hle10)
      have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
        ⟨(Real.exp_pos _).le, by
          calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hpi.1
            _ = c.eps := Real.exp_log c.eps_pos⟩
      have hproj : collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ = ei.symm (tailCoord p) := by
        have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
            ⟨collarParam c (ei.symm (tailCoord p)) ht, collarParam_mem_collarOpens c _ ht⟩ :=
          Subtype.ext (collarRawParam_of_lt atlas i hpi.1)
        rw [hsub]
        exact collarBdryProj_collarParam c _ ht
      rw [weylGlobal_apply_collar atlas ℓ ζ₀ L x₀ hL g hcol hpos hle10, hproj, hrho, Real.log_exp,
        hrad1, mul_one]
      simp only [Complex.ofReal_mul]
      have hexp_c : ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * ((Real.exp (ℓ * p 0) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        have h0 : -ℓ * p 0 + ℓ * p 0 = 0 := by ring
        rw [h0, Real.exp_zero, Complex.ofReal_one]
      calc ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) *
            ((atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) : ℝ) : ℂ) *
            ((√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) *
            (((Real.exp (ℓ * p 0) : ℝ) : ℂ) *
              (𝐞 (ζ₀ * p 0) • weylScaledBump L x₀ hL (p 0)) * g (ei.symm (tailCoord p)))
          = (((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * ((Real.exp (ℓ * p 0) : ℝ) : ℂ)) *
              ((𝐞 (ζ₀ * p 0) • weylScaledBump L x₀ hL (p 0)) *
                (((atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) : ℝ) : ℂ) *
                  ((√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) *
                  g (ei.symm (tailCoord p)))) := by ring
        _ = _ := by rw [hexp_c, one_mul]
    · have hgt : x₀ + L / 2 < p 0 := lt_of_lt_of_le hsupp (not_lt.mp hp_lt)
      have hnot : p 0 ∉ Set.Icc (x₀ - L / 2) (x₀ + L / 2) := fun hm ↦ not_lt.mpr hm.2 hgt
      have hrho_gt : Real.exp (x₀ + L / 2) < ρ (collarRawParam atlas i p) := by
        rw [rho_collarRawParam atlas i hpi.1]
        exact Real.exp_lt_exp.mpr hgt
      rw [weylGlobal_eq_zero_of_rho_ge atlas ℓ ζ₀ L x₀ hL g hrho_gt,
        weylScaledBump_eq_zero_of_notMem_Icc L x₀ hL hnot, smul_zero, zero_mul, mul_zero]
  · rw [bCollarLocFun_apply_of_notMem atlas i ℓ _ hpi]
    by_cases ht : tailCoord p ∈ ei.target
    · have hge : Real.log c.eps ≤ p 0 := by
        by_contra hlt; exact hpi ⟨not_le.mp hlt, ht⟩
      have hgt : x₀ + L / 2 < p 0 :=
        lt_of_lt_of_le (lt_trans hsupp
          (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))) hge
      have hnot : p 0 ∉ Set.Icc (x₀ - L / 2) (x₀ + L / 2) := fun hm ↦ not_lt.mpr hm.2 hgt
      rw [weylScaledBump_eq_zero_of_notMem_Icc L x₀ hL hnot, smul_zero, zero_mul]
    · rw [closedLocFun_apply_of_notMem atlas.bdryCov i g ht, mul_zero]

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma norm_embedDotSmoothConst_weylGlobal_sq (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (r ℓ ζ₀ L x₀ : ℝ) (hL : 1 ≤ L)
    (hsupp : x₀ + L / 2 < Real.log (c.eps / 10))
    (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    ‖embedDotSmoothConst hρ atlas r ℓ (weylGlobal atlas ℓ ζ₀ L x₀ hL g)‖ ^ 2 =
      ∑ i : Fin atlas.bdryCov.count,
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
          (prodWave ζ₀ (weylScaledBump L x₀ hL) (closedLocSchwartz atlas.bdryCov i g))‖ ^ 2 := by
  let x := (embedDotSmoothConst hρ atlas r ℓ (weylGlobal atlas ℓ ζ₀ L x₀ hL g)).val.1
  change ‖x‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have hint0 : ∑ a : Fin atlas.intCount, ‖x (Sum.inl a)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      change ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
        (bIntLocSchwartz hρ atlas a (weylGlobal atlas ℓ ζ₀ L x₀ hL g))‖ ^ 2 = 0
      rw [bIntLocSchwartz_weylGlobal_eq_zero hρ atlas ℓ ζ₀ L x₀ hL hsupp g a, map_zero,
        norm_zero, zero_pow two_ne_zero]
  rw [hint0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
      (bCollarLocSchwartz hρ atlas i ℓ (weylGlobal atlas ℓ ζ₀ L x₀ hL g))‖ ^ 2 = _
  rw [bCollarLocSchwartz_weylGlobal hρ atlas ℓ ζ₀ L x₀ hL hsupp g i]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_weylGlobal_op_bound (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (r ℓ ζ₀ : ℝ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
    (hker : mellinNormalOp c hρ G ((2 * π * ζ₀ : ℝ) - Complex.I * (ℓ : ℂ)) g = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L x₀ : ℝ) (hL : 1 ≤ L),
      x₀ + L / 2 + 1 < Real.log (c.eps / 10) - 2 →
      ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G (weylGlobal atlas ℓ ζ₀ L x₀ hL g))‖ ≤
        C * Real.exp (x₀ + L / 2 + 1) + C / L := by
  have hcol : ∀ i : Fin atlas.bdryCov.count, ∃ C_i : ℝ, 0 ≤ C_i ∧
      ∀ (L x₀ : ℝ) (hL : 1 ≤ L), x₀ + L / 2 + 1 < Real.log (c.eps / 10) - 2 →
        ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
            (bCollarLocSchwartz hρ atlas i ℓ (G (weylGlobal atlas ℓ ζ₀ L x₀ hL g)))‖ ≤
          C_i * Real.exp (x₀ + L / 2 + 1) + C_i / L := fun i ↦ by
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    obtain ⟨ψ_i, hψi_cs, hψi_tgt, hψi_1⟩ := exists_complex_schwartz_cutoff_between
      (isCompact_closedChartCompact atlas.bdryCov i) ei.open_target
      (closedChartCompact_subset_target atlas.bdryCov i)
    obtain ⟨W₀, hW₀_open, hccW₀, hψW₀⟩ := exists_open_of_eventually_eq_one_coord hψi_1
    let W_i : Set (TauCeti.CoordinateSpace n) := W₀ ∩ ei.target
    have hWi_open : IsOpen W_i := hW₀_open.inter ei.open_target
    obtain ⟨P, N, hP_bdd, hN_bdd, hN_indep, hP_act, _, _, hN_mel, hPN_had⟩ :=
      exists_collarCoordDiffOp hρ atlas i ℓ ψ_i hψi_cs hψi_tgt hWi_open inter_subset_right
        (fun z hz ↦ hψW₀ z hz.1) hG
    let wtS : 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
      closedLocSchwartz atlas.bdryCov i (ContMDiffMap.const (1 : ℂ))
    let g0 : 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
      chartMulSchwartz atlas.bdryCov i ψ_i hψi_cs hψi_tgt g
    have hwt_tail := bounded_derivs_comp_tail (bounded_derivs_schwartz wtS).1
      (bounded_derivs_schwartz wtS).2
    have hwt_tg := hasTemperateGrowth_of_bounded_derivs hwt_tail.1 hwt_tail.2
    obtain ⟨Cwt, hCwt0, hCwt⟩ :=
      exists_norm_smul_toBessel_le (r - (k : ℝ)) hwt_tail.1 hwt_tail.2
    obtain ⟨Chad, hChad0, hhad⟩ := hPN_had r
    obtain ⟨_, c₂, _, hc₂, hwg⟩ := exists_weylScaled_norm_bounds (n := n) r
    have hker_i : ∀ z : TauCeti.CoordinateSpace n,
        wtS z * (N.sliceOp ζ₀).applySchwartz g0 z = 0 := fun z ↦ by
      by_cases hcc : z ∈ closedChartCompact atlas.bdryCov i
      · have hzW : z ∈ W_i := ⟨hccW₀ hcc, closedChartCompact_subset_target atlas.bdryCov i hcc⟩
        have hev : (g0 : TauCeti.CoordinateSpace n → ℂ) =ᶠ[𝓝 z]
            fun y ↦ g (ei.symm y) := by
          filter_upwards [hWi_open.mem_nhds hzW] with y hy
          rw [chartMulSchwartz_apply, Set.indicator_of_mem hy.2, hψW₀ y hy.1, one_mul]
        rw [hN_mel ζ₀ g g0 hzW hev, hker]
        simp
      · have hwt0 : wtS z = 0 := by
          rw [show wtS z = closedLocFun atlas.bdryCov i (ContMDiffMap.const (1 : ℂ)) z from
            closedLocSchwartz_apply _ _ _ _]
          by_cases hzt : z ∈ ei.target
          · have hnt : ei.symm z ∉ tsupport (atlas.bdryCov.cutoff i : _ → ℝ) :=
              fun hm ↦ hcc ⟨ei.symm z, hm, ei.right_inv hzt⟩
            rw [closedLocFun_apply_of_mem atlas.bdryCov i _ hzt,
              image_eq_zero_of_notMem_tsupport hnt]
            simp
          · exact closedLocFun_apply_of_notMem atlas.bdryCov i _ hzt
        rw [hwt0, zero_mul]
    obtain ⟨Cdec, hCdec0, hdec⟩ :=
      exists_weylScaled_normal_decay N hN_bdd hN_indep wtS g0 ζ₀ r hker_i
    let B_g : ℝ := √(c₂ * paramSobolevNormSq r ζ₀ g0)
    let C₁ : ℝ := Cwt * Chad * B_g
    refine ⟨max C₁ Cdec, le_trans hCdec0 (le_max_right _ _), fun L x₀ hL hRlt ↦ ?_⟩
    let R : ℝ := x₀ + L / 2 + 1
    have hR5 : R ≤ Real.log (c.eps / 5) - 2 := by
      have hlog : Real.log (c.eps / 10) ≤ Real.log (c.eps / 5) :=
        Real.log_le_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
      dsimp only [R]; linarith
    have hsupp : x₀ + L / 2 < Real.log (c.eps / 10) := by linarith
    let u := weylGlobal atlas ℓ ζ₀ L x₀ hL g
    let w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
      prodWave ζ₀ (weylScaledBump L x₀ hL) g0
    have hcutR := bounded_derivs_comp_head (n := n)
      (contDiff_collarLeftCut R) (bounded_derivs_collarLeftCut R)
    have hcutR_tg := hasTemperateGrowth_of_bounded_derivs hcutR.1 hcutR.2
    have hloc_eq : bCollarLocSchwartz hρ atlas i ℓ (G u) =
        SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ wtS (tailCoord p))
          (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
              collarLeftCut R (p 0))
            (P.applySchwartzMap w - N.applySchwartzMap w)) +
        SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ wtS (tailCoord p))
          (N.applySchwartzMap w) := by
      ext p
      rw [add_apply, bCollarLocSchwartz_apply,
        SchwartzMap.smulLeftCLM_apply_apply hwt_tg,
        SchwartzMap.smulLeftCLM_apply_apply hcutR_tg,
        SchwartzMap.smulLeftCLM_apply_apply hwt_tg,
        sub_apply, P.applySchwartzMap_apply hP_bdd,
        N.applySchwartzMap_apply hN_bdd]
      simp only [smul_eq_mul]
      by_cases hpR : p 0 ≤ R
      · have hcut1 : collarLeftCut R (p 0) = 1 := collarLeftCut_eq_one_of_le R hpR
        rw [hcut1, one_mul]
        have hsimp : wtS (tailCoord p) * (P.applySchwartz w p - N.applySchwartz w p) +
            wtS (tailCoord p) * N.applySchwartz w p =
            wtS (tailCoord p) * P.applySchwartz w p := by ring
        rw [hsimp]
        by_cases hcc : tailCoord p ∈ closedChartCompact atlas.bdryCov i
        · have hzW : tailCoord p ∈ W_i :=
            ⟨hccW₀ hcc, closedChartCompact_subset_target atlas.bdryCov i hcc⟩
          have hp10 : p 0 < Real.log (c.eps / 10) := by dsimp only [R] at hpR; linarith
          have hp5 : p 0 < Real.log (c.eps / 5) :=
            lt_trans hp10 (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))
          have hpi : p ∈ collarLogOpen c atlas i :=
            ⟨lt_trans hp10 (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])),
              hzW.2⟩
          have hw_ev : (w : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p]
              fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q) := by
            have hU_open : IsOpen {q : TauCeti.CoordinateSpace (n + 1) |
                q 0 < Real.log (c.eps / 10) ∧ tailCoord q ∈ W_i} :=
              (isOpen_lt (headCLM n).continuous
                (continuous_const (y := Real.log (c.eps / 10)))).inter
                (hWi_open.preimage (tailCLM n).continuous)
            filter_upwards [hU_open.mem_nhds ⟨hp10, hzW⟩] with q ⟨hq10, hqW⟩
            have hqi : q ∈ collarLogOpen c atlas i :=
              ⟨lt_trans hq10 (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])),
                hqW.2⟩
            have hsrc := collarRawParam_mem_collarChartSource atlas i hqi
            have hcol : collarRawParam atlas i q ∈ (c.collarOpens : Set X) := hsrc.2.1
            have hrho : ρ (collarRawParam atlas i q) = Real.exp (q 0) :=
              rho_collarRawParam atlas i hqi.1
            have hpos : 0 < ρ (collarRawParam atlas i q) := by rw [hrho]; exact Real.exp_pos _
            have hle10 : ρ (collarRawParam atlas i q) ≤ c.eps / 10 := by
              rw [hrho]
              calc Real.exp (q 0) ≤ Real.exp (Real.log (c.eps / 10)) :=
                    Real.exp_le_exp.mpr hq10.le
                _ = c.eps / 10 := Real.exp_log (by linarith [c.eps_pos])
            have ht : Real.exp (q 0) ∈ Set.Ico (0 : ℝ) c.eps :=
              ⟨(Real.exp_pos _).le, by
                calc Real.exp (q 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hqi.1
                  _ = c.eps := Real.exp_log c.eps_pos⟩
            have hproj : collarBdryProj c ⟨collarRawParam atlas i q, hcol⟩ =
                ei.symm (tailCoord q) := by
              have hsub : (⟨collarRawParam atlas i q, hcol⟩ : c.collarOpens) =
                  ⟨collarParam c (ei.symm (tailCoord q)) ht,
                    collarParam_mem_collarOpens c _ ht⟩ :=
                Subtype.ext (collarRawParam_of_lt atlas i hqi.1)
              rw [hsub]
              exact collarBdryProj_collarParam c _ ht
            rw [prodWave_apply, chartMulSchwartz_apply, Set.indicator_of_mem hqW.2,
              hψW₀ _ hqW.1, one_mul,
              weylGlobal_apply_collar atlas ℓ ζ₀ L x₀ hL g hcol hpos hle10, hproj, hrho,
              Real.log_exp]
            have hexp_c : ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * ((Real.exp (ℓ * q 0) : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, ← Real.exp_add]
              have h0 : -ℓ * q 0 + ℓ * q 0 = 0 := by ring
              rw [h0, Real.exp_zero, Complex.ofReal_one]
            calc (𝐞 (ζ₀ * q 0) • weylScaledBump L x₀ hL (q 0)) * g (ei.symm (tailCoord q))
                = (((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * ((Real.exp (ℓ * q 0) : ℝ) : ℂ)) *
                    ((𝐞 (ζ₀ * q 0) • weylScaledBump L x₀ hL (q 0)) *
                      g (ei.symm (tailCoord q))) := by rw [hexp_c, one_mul]
              _ = _ := by ring
          rw [bCollarLocFun_apply_of_mem atlas i ℓ _ hpi, hP_act u w hp5 hzW hw_ev]
          have hrad1 : radCutVal0 c (Real.exp (p 0)) = 1 :=
            radCutVal0_eq_one_of_le c (by
              calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 10)) :=
                    Real.exp_le_exp.mpr hp10.le
                _ = c.eps / 10 := Real.exp_log (by linarith [c.eps_pos]))
          have hwt_val : wtS (tailCoord p) =
              ((atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) *
                √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) := by
            rw [show wtS (tailCoord p) =
                closedLocFun atlas.bdryCov i (ContMDiffMap.const (1 : ℂ)) (tailCoord p) from
                closedLocSchwartz_apply _ _ _ _,
              closedLocFun_apply_of_mem atlas.bdryCov i _ hpi.2]
            exact mul_one _
          rw [hrad1, mul_one, hwt_val]
          simp only [Complex.ofReal_mul, neg_mul]
          dsimp only [ei]
          ring
        · have hwt0 : wtS (tailCoord p) = 0 := by
            rw [show wtS (tailCoord p) =
                closedLocFun atlas.bdryCov i (ContMDiffMap.const (1 : ℂ)) (tailCoord p) from
                closedLocSchwartz_apply _ _ _ _]
            by_cases hzt : tailCoord p ∈ ei.target
            · have hnt : ei.symm (tailCoord p) ∉ tsupport (atlas.bdryCov.cutoff i : _ → ℝ) :=
                fun hm ↦ hcc ⟨ei.symm (tailCoord p), hm, ei.right_inv hzt⟩
              rw [closedLocFun_apply_of_mem atlas.bdryCov i _ hzt,
                image_eq_zero_of_notMem_tsupport hnt]
              simp
            · exact closedLocFun_apply_of_notMem atlas.bdryCov i _ hzt
          rw [hwt0, zero_mul]
          by_cases hpi : p ∈ collarLogOpen c atlas i
          · rw [bCollarLocFun_apply_of_mem atlas i ℓ _ hpi]
            have hnt : ei.symm (tailCoord p) ∉ tsupport (atlas.bdryCov.cutoff i : _ → ℝ) :=
              fun hm ↦ hcc ⟨ei.symm (tailCoord p), hm, ei.right_inv hpi.2⟩
            rw [image_eq_zero_of_notMem_tsupport hnt]
            simp
          · exact bCollarLocFun_apply_of_notMem atlas i ℓ _ hpi
      · have hp_gt : R < p 0 := not_le.mp hpR
        have hN0 : N.applySchwartz w p = 0 := by
          have hev : (w : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p]
              ((0 : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
                TauCeti.CoordinateSpace (n + 1) → ℂ) := by
            filter_upwards [(isOpen_lt (continuous_const (y := x₀ + L / 2))
              (headCLM n).continuous).mem_nhds
                (by change x₀ + L / 2 < p 0; dsimp only [R] at hp_gt; linarith)] with q hq
            have hnot : q 0 ∉ Set.Icc (x₀ - L / 2) (x₀ + L / 2) := fun hm ↦
              not_lt.mpr hm.2 hq
            rw [prodWave_apply, weylScaledBump_eq_zero_of_notMem_Icc L x₀ hL hnot, smul_zero,
              zero_mul]
            rfl
          rw [N.applySchwartz_congr_of_eventuallyEq hev]
          simp [CoordDiffOp.applySchwartz_def]
        have hP0 : P.applySchwartz w p = 0 := by
          have hev : (w : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p]
              ((0 : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
                TauCeti.CoordinateSpace (n + 1) → ℂ) := by
            filter_upwards [(isOpen_lt (continuous_const (y := x₀ + L / 2))
              (headCLM n).continuous).mem_nhds
                (by change x₀ + L / 2 < p 0; dsimp only [R] at hp_gt; linarith)] with q hq
            have hnot : q 0 ∉ Set.Icc (x₀ - L / 2) (x₀ + L / 2) := fun hm ↦
              not_lt.mpr hm.2 hq
            rw [prodWave_apply, weylScaledBump_eq_zero_of_notMem_Icc L x₀ hL hnot, smul_zero,
              zero_mul]
            rfl
          rw [P.applySchwartz_congr_of_eventuallyEq hev]
          simp [CoordDiffOp.applySchwartz_def]
        simp only [hP0, hN0, sub_self, mul_zero, add_zero]
        by_cases hpi : p ∈ collarLogOpen c atlas i
        · rw [bCollarLocFun_apply_of_mem atlas i ℓ _ hpi]
          have hGu0 : (G u).1 (collarRawParam atlas i p) = 0 := by
            have hU_open : IsOpen {x : X | Real.exp (x₀ + L / 2) < ρ x} :=
              isOpen_lt (continuous_const (y := Real.exp (x₀ + L / 2))) ρ.contMDiff.continuous
            have hmem : collarRawParam atlas i p ∈ {x : X | Real.exp (x₀ + L / 2) < ρ x} := by
              change Real.exp (x₀ + L / 2) < ρ (collarRawParam atlas i p)
              rw [rho_collarRawParam atlas i hpi.1]
              exact Real.exp_lt_exp.mpr (by dsimp only [R] at hp_gt; linarith)
            exact bDiffOpSubmodule_eq_zero_on_open hU_open hG u
              (fun y hy ↦ weylGlobal_eq_zero_of_rho_ge atlas ℓ ζ₀ L x₀ hL g hy) _ hmem
          rw [hGu0, mul_zero]
        · exact bCollarLocFun_apply_of_notMem atlas i ℓ _ hpi
    have hw_bd : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖ ≤ B_g := by
      have h2 := (hwg L x₀ hL ζ₀ g0).2
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by
        refine mul_nonneg hc₂.le ?_
        rw [paramSobolevNormSq_def]; exact integral_nonneg fun _ ↦ by positivity)]; exact h2)
        (Real.sqrt_nonneg _)
    rw [hloc_eq, map_add]
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _ +
            SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _‖
        ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _‖ +
            ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _‖ := norm_add_le _ _
      _ ≤ Cwt * (Chad * Real.exp R * B_g) + Cdec / L := by
          refine add_le_add ?_ (hdec L x₀ hL)
          calc ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _‖
              ≤ Cwt * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _‖ := hCwt _
            _ ≤ Cwt * (Chad * Real.exp R *
                  ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖) :=
                mul_le_mul_of_nonneg_left (hhad R hR5 w) hCwt0
            _ ≤ Cwt * (Chad * Real.exp R * B_g) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hw_bd (by positivity)) hCwt0
      _ = C₁ * Real.exp R + Cdec / L := by dsimp only [C₁]; ring
      _ ≤ max C₁ Cdec * Real.exp R + max C₁ Cdec / L :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
            (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  choose C_col hC_col0 hC_col using hcol
  refine ⟨∑ i : Fin atlas.bdryCov.count, C_col i, Finset.sum_nonneg fun _ _ ↦ hC_col0 _,
    fun L x₀ hL hRlt ↦ ?_⟩
  let u := weylGlobal atlas ℓ ζ₀ L x₀ hL g
  have hint0 : ∀ a : Fin atlas.intCount, bIntLocSchwartz hρ atlas a (G u) = 0 := fun a ↦ by
    ext z
    rw [bIntLocSchwartz_apply, zero_apply]
    by_cases hzI : z ∈ intChartOpen ρ (atlas.intCenter a)
    · rw [bIntLocFun_apply_of_mem atlas a _ hzI]
      let x := (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z
      by_cases hrho : ρ x ≤ c.eps / 10
      · have hw0 : intWeight atlas a x = 0 := by
          change radCutVal1 c (ρ x) * atlas.intCutoff a x = 0
          rw [radCutVal1_eq_zero_of_le c hrho, zero_mul]
        rw [hw0]; simp
      · have hU_open : IsOpen {y : X | Real.exp (x₀ + L / 2) < ρ y} :=
          isOpen_lt (continuous_const (y := Real.exp (x₀ + L / 2))) ρ.contMDiff.continuous
        have hmem : x ∈ {y : X | Real.exp (x₀ + L / 2) < ρ y} := by
          change Real.exp (x₀ + L / 2) < ρ x
          calc Real.exp (x₀ + L / 2) < Real.exp (Real.log (c.eps / 10)) :=
                Real.exp_lt_exp.mpr (by linarith)
            _ = c.eps / 10 := Real.exp_log (by linarith [c.eps_pos])
            _ < ρ x := not_le.mp hrho
        have hGu0 := bDiffOpSubmodule_eq_zero_on_open hU_open hG u
          (fun y hy ↦ weylGlobal_eq_zero_of_rho_ge atlas ℓ ζ₀ L x₀ hL g hy) x hmem
        rw [hGu0, mul_zero]
    · exact bIntLocFun_apply_of_notMem atlas a _ hzI
  calc ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖
      ≤ (∑ a : Fin atlas.intCount,
            ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
              (bIntLocSchwartz hρ atlas a (G u))‖) +
          ∑ i : Fin atlas.bdryCov.count,
            ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
              (bCollarLocSchwartz hρ atlas i ℓ (G u))‖ :=
        norm_embedDotSmoothConst_le_sum hρ atlas (r - (k : ℝ)) ℓ (G u)
    _ = ∑ i : Fin atlas.bdryCov.count,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
            (bCollarLocSchwartz hρ atlas i ℓ (G u))‖ := by
        have h0 : ∑ a : Fin atlas.intCount,
            ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
              (bIntLocSchwartz hρ atlas a (G u))‖ = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by rw [hint0 a, map_zero, norm_zero]
        rw [h0, zero_add]
    _ ≤ ∑ i : Fin atlas.bdryCov.count,
          (C_col i * Real.exp (x₀ + L / 2 + 1) + C_col i / L) :=
        Finset.sum_le_sum fun i _ ↦ hC_col i L x₀ hL hRlt
    _ = (∑ i : Fin atlas.bdryCov.count, C_col i) * Real.exp (x₀ + L / 2 + 1) +
          (∑ i : Fin atlas.bdryCov.count, C_col i) / L := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]

/-- **Melrose Fredholm necessity**: if a $\mathrm{b}$-elliptic operator
$G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ has a Fredholm extension
$H_{\mathrm{b}}^{r, \ell}(X) \to H_{\mathrm{b}}^{r - k, \ell}(X)$, then its indicial family
$\widehat{N}_\sigma(G)$ is bijective on $C^\infty(\partial X; \mathbb{C})$ for every $\sigma$
with $\mathrm{Im}\,\sigma = -\ell$. -/
theorem bijective_mellinNormalOp_of_isFredholm_bDiffOpExtendConst
    (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4))
    (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (r ℓ : ℝ) (hFred : (bDiffOpExtendConst hρ atlas hG r ℓ).IsFredholm) :
    ∀ σ : ℂ, σ.im = -ℓ → Function.Bijective (mellinNormalOp c hρ G σ) := by
  intro σ hσ_im
  by_contra hnbij
  obtain ⟨g, hg_ne, hg_ker⟩ :=
    exists_nonzero_ker_mellinNormalOp_of_not_bijective hρ hc atlas hG hell σ hnbij
  let ζ₀ : ℝ := σ.re / (2 * π)
  have hσ_eq : ((2 * π * ζ₀ : ℝ) : ℂ) - Complex.I * (ℓ : ℂ) = σ := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
      dsimp only [ζ₀]
      field_simp [Real.pi_pos.ne']
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
      exact hσ_im.symm
  rw [← hσ_eq] at hg_ker
  have hg_norm_pos : 0 < closedParamNormSq atlas.bdryCov r ζ₀ g := by
    have hnn : ∀ i : Fin atlas.bdryCov.count,
        0 ≤ paramSobolevNormSq r ζ₀ (closedLocSchwartz atlas.bdryCov i g) := fun i ↦ by
      rw [paramSobolevNormSq_def]; exact integral_nonneg fun _ ↦ by positivity
    have hne : ∃ i : Fin atlas.bdryCov.count, closedLocSchwartz atlas.bdryCov i g ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hg_ne
      ext y
      have hy0 : ∀ i : Fin atlas.bdryCov.count,
          ((atlas.bdryCov.cutoff i y) ^ 2 : ℝ) * g y = 0 := fun i ↦ by
        let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
        by_cases hys : y ∈ ei.source
        · have hval : closedLocSchwartz atlas.bdryCov i g (ei y) = 0 := by rw [hall i]; rfl
          rw [closedLocSchwartz_apply,
            closedLocFun_apply_of_mem atlas.bdryCov i g (ei.map_source hys),
            ei.left_inv hys] at hval
          have hdens_ne : ((√(closedChartDensity atlas.bdryCov i (ei y)) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr
              (Real.sqrt_pos.mpr (closedChartDensity_pos atlas.bdryCov i (ei.map_source hys))).ne'
          have hmul0 : ((atlas.bdryCov.cutoff i y : ℝ) : ℂ) * g y = 0 := by
            have h2 : (((atlas.bdryCov.cutoff i y : ℝ) : ℂ) * g y) *
                ((√(closedChartDensity atlas.bdryCov i (ei y)) : ℝ) : ℂ) = 0 := by
              calc _ = ((atlas.bdryCov.cutoff i y *
                      √(closedChartDensity atlas.bdryCov i (ei y)) : ℝ) : ℂ) * g y := by
                    simp only [Complex.ofReal_mul]; ring
                _ = 0 := hval
            exact (mul_eq_zero.mp h2).resolve_right hdens_ne
          calc ((atlas.bdryCov.cutoff i y ^ 2 : ℝ) : ℂ) * g y
              = ((atlas.bdryCov.cutoff i y : ℝ) : ℂ) *
                  (((atlas.bdryCov.cutoff i y : ℝ) : ℂ) * g y) := by
                simp only [Complex.ofReal_pow]; ring
            _ = 0 := by rw [hmul0, mul_zero]
        · have hcut0 : atlas.bdryCov.cutoff i y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hys (atlas.bdryCov.tsupport_cutoff_subset i hm)
          rw [hcut0]; simp
      have hsum : (∑ i : Fin atlas.bdryCov.count,
          ((atlas.bdryCov.cutoff i y) ^ 2 : ℝ) * g y) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hy0 i
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, atlas.bdryCov.sum_cutoff_sq y,
        Complex.ofReal_one, one_mul] at hsum
      exact hsum
    obtain ⟨i₀, hi₀⟩ := hne
    have hpos_i₀ : 0 < paramSobolevNormSq r ζ₀ (closedLocSchwartz atlas.bdryCov i₀ g) := by
      have hF_ne : ∃ η₀, 𝓕 (closedLocSchwartz atlas.bdryCov i₀ g) η₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hF0 : 𝓕 (closedLocSchwartz atlas.bdryCov i₀ g) = 0 := by ext η; exact hall η
        have h0 : closedLocSchwartz atlas.bdryCov i₀ g = 0 := by
          have h1 : 𝓕⁻ (𝓕 (closedLocSchwartz atlas.bdryCov i₀ g)) =
              closedLocSchwartz atlas.bdryCov i₀ g := FourierPair.fourierInv_fourier_eq _
          have h2 : 𝓕⁻ (𝓕 (0 : 𝓢(TauCeti.CoordinateSpace n, ℂ))) = 0 :=
            FourierPair.fourierInv_fourier_eq 0
          have hF0' : 𝓕 (0 : 𝓢(TauCeti.CoordinateSpace n, ℂ)) = 0 := FourierTransform.fourier_zero
          calc _ = 𝓕⁻ (𝓕 (closedLocSchwartz atlas.bdryCov i₀ g)) := h1.symm
            _ = 𝓕⁻ (𝓕 (0 : 𝓢(TauCeti.CoordinateSpace n, ℂ))) := congrArg 𝓕⁻ (hF0.trans hF0'.symm)
            _ = 0 := h2
        exact hi₀ h0
      obtain ⟨η₀, hη₀⟩ := hF_ne
      have hint : Integrable (fun η : TauCeti.CoordinateSpace n ↦
          (1 + ζ₀ ^ 2 + ‖η‖ ^ 2) ^ r *
            ‖𝓕 (closedLocSchwartz atlas.bdryCov i₀ g) η‖ ^ 2) volume := by
        have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r
          (closedLocSchwartz atlas.bdryCov i₀ g) 2
        have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
        have h2 : Integrable (fun η : TauCeti.CoordinateSpace n ↦
            (1 + ‖η‖ ^ 2) ^ r * ‖𝓕 (closedLocSchwartz atlas.bdryCov i₀ g) η‖ ^ 2) volume :=
          h1.congr (.of_forall fun η ↦ by
            dsimp only
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
              ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (r / 2)) 2, ← Real.rpow_mul (by positivity)]
            congr 2; ring)
        refine (h2.const_mul ((2 * (1 + ζ₀ ^ 2)) ^ |r|)).mono' ?_ (.of_forall fun η ↦ ?_)
        · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
            Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ζ₀ ^ 2 + ‖η‖ ^ 2))).mul
            ((𝓕 (closedLocSchwartz atlas.bdryCov i₀ g)).continuous.norm.pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hpe' : 1 + ζ₀ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + ζ₀ ^ 2) * (1 + ‖η‖ ^ 2) := by
            nlinarith [sq_nonneg ζ₀, sq_nonneg ‖η‖]
          have hlo : 1 + ‖η‖ ^ 2 ≤ 1 + ζ₀ ^ 2 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg ζ₀]
          by_cases hr : 0 ≤ r
          · rw [abs_of_nonneg hr, ← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) hpe' hr
          · have hr' : r ≤ 0 := le_of_not_ge hr
            rw [abs_of_nonpos hr']
            calc (1 + ζ₀ ^ 2 + ‖η‖ ^ 2) ^ r
                ≤ (1 + ‖η‖ ^ 2) ^ r := Real.rpow_le_rpow_of_nonpos (by positivity) hlo hr'
              _ ≤ (2 * (1 + ζ₀ ^ 2)) ^ (-r) * (1 + ‖η‖ ^ 2) ^ r :=
                  le_mul_of_one_le_left (by positivity)
                    (Real.one_le_rpow (by nlinarith [sq_nonneg ζ₀]) (by linarith))
      have hcont : Continuous (fun η : TauCeti.CoordinateSpace n ↦
          (1 + ζ₀ ^ 2 + ‖η‖ ^ 2) ^ r *
            ‖𝓕 (closedLocSchwartz atlas.bdryCov i₀ g) η‖ ^ 2) :=
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
          Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ζ₀ ^ 2 + ‖η‖ ^ 2))).mul
          ((𝓕 (closedLocSchwartz atlas.bdryCov i₀ g)).continuous.norm.pow 2)
      have hpos₀ : 0 < (1 + ζ₀ ^ 2 + ‖η₀‖ ^ 2) ^ r *
          ‖𝓕 (closedLocSchwartz atlas.bdryCov i₀ g) η₀‖ ^ 2 :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (sq_pos_of_pos (norm_pos_iff.mpr hη₀))
      rw [paramSobolevNormSq_def]
      exact (integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint).mpr
        (hcont.isOpen_support.measure_pos volume ⟨η₀, hpos₀.ne'⟩)
    exact lt_of_lt_of_le hpos_i₀
      (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₀))
  obtain ⟨c₁, c₂, hc₁, hc₂, hwg⟩ := exists_weylScaled_norm_bounds (n := n) r
  obtain ⟨Cop, hCop0, hop_bd⟩ := exists_weylGlobal_op_bound hρ atlas hG r ℓ ζ₀ g hg_ker
  let M₀ : ℝ := max 0 (4 - Real.log (c.eps / 10)) + 4
  let LOf : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  have hLOf : ∀ m : ℕ, 1 ≤ LOf m := fun m ↦ by
    dsimp only [LOf]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let x₀Of : ℕ → ℝ := fun m ↦ -(3 * (m : ℝ) + M₀)
  have hR_le : ∀ m : ℕ, x₀Of m + LOf m / 2 + 1 < Real.log (c.eps / 10) - 2 := fun m ↦ by
    dsimp only [x₀Of, LOf, M₀]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [le_max_right (0 : ℝ) (4 - Real.log (c.eps / 10))]
  have hsupp_m : ∀ m : ℕ, x₀Of m + LOf m / 2 < Real.log (c.eps / 10) := fun m ↦ by
    linarith [hR_le m]
  let uSeq : ℕ → vanishingToInfiniteOrder ρ :=
    fun m ↦ weylGlobal atlas ℓ ζ₀ (LOf m) (x₀Of m) (hLOf m) g
  let xSeq : ℕ → ConstBSobolevSpace hρ atlas r ℓ :=
    fun m ↦ embedDotSmoothConst hρ atlas r ℓ (uSeq m)
  have hx_lo : ∀ m : ℕ, √(c₁ * closedParamNormSq atlas.bdryCov r ζ₀ g) ≤ ‖xSeq m‖ := fun m ↦ by
    have hsq : c₁ * closedParamNormSq atlas.bdryCov r ζ₀ g ≤ ‖xSeq m‖ ^ 2 := by
      rw [norm_embedDotSmoothConst_weylGlobal_sq hρ atlas r ℓ ζ₀ (LOf m) (x₀Of m) (hLOf m)
        (hsupp_m m) g]
      change c₁ * ∑ i : Fin atlas.bdryCov.count,
          paramSobolevNormSq r ζ₀ (closedLocSchwartz atlas.bdryCov i g) ≤ _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hwg (LOf m) (x₀Of m) (hLOf m) ζ₀ _).1
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg hc₁.le hg_norm_pos.le)]; exact hsq)
      (norm_nonneg _)
  have hx_hi : ∀ m : ℕ, ‖xSeq m‖ ≤ √(c₂ * closedParamNormSq atlas.bdryCov r ζ₀ g) := fun m ↦ by
    have hsq : ‖xSeq m‖ ^ 2 ≤ c₂ * closedParamNormSq atlas.bdryCov r ζ₀ g := by
      rw [norm_embedDotSmoothConst_weylGlobal_sq hρ atlas r ℓ ζ₀ (LOf m) (x₀Of m) (hLOf m)
        (hsupp_m m) g]
      change _ ≤ c₂ * ∑ i : Fin atlas.bdryCov.count,
          paramSobolevNormSq r ζ₀ (closedLocSchwartz atlas.bdryCov i g)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hwg (LOf m) (x₀Of m) (hLOf m) ζ₀ _).2
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg hc₂.le hg_norm_pos.le)]; exact hsq)
      (Real.sqrt_nonneg _)
  have hx_bdd : Bornology.IsBounded (Set.range xSeq) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨√(c₂ * closedParamNormSq atlas.bdryCov r ζ₀ g), ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx_hi m
  let T := bDiffOpExtendConst hρ atlas hG r ℓ
  have hT_zero : Tendsto (fun m : ℕ ↦ T (xSeq m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom_zero : Tendsto (fun m : ℕ ↦
        Cop * Real.exp (x₀Of m + LOf m / 2 + 1) + Cop / LOf m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ x₀Of m + LOf m / 2 + 1) atTop atBot := by
        refine tendsto_atBot_mono (fun m : ℕ ↦ ?_)
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
            (by norm_num : (-2 : ℝ) < 0))
        dsimp only [x₀Of, LOf, M₀]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith [le_max_left (0 : ℝ) (4 - Real.log (c.eps / 10))]
      have h2 : Tendsto (fun m : ℕ ↦ Cop * Real.exp (x₀Of m + LOf m / 2 + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp h1).const_mul Cop
      have h3 : Tendsto (fun m : ℕ ↦ Cop / LOf m) atTop (𝓝 0) := by
        have hL_top : Tendsto LOf atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp hL_top).const_mul Cop
      simpa only [add_zero] using h2.add h3
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom_zero
    dsimp only [T, xSeq]
    rw [bDiffOpExtendConst_embedDotSmooth]
    exact hop_bd (LOf m) (x₀Of m) (hLOf m) (hR_le m)
  let _ : FiniteDimensional ℂ T.ker := hFred.finite_ker
  have hcompl : T.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional T.ker
  obtain ⟨v, φ, hφ_mono, hv_tendsto⟩ :=
    T.tendsto_subseq_of_isBounded hFred.isClosed_range hFred.finite_ker hcompl hx_bdd hT_zero
  have hv_norm_pos : 0 < ‖v‖ := by
    have hle : √(c₁ * closedParamNormSq atlas.bdryCov r ζ₀ g) ≤ ‖v‖ :=
      ge_of_tendsto (hv_tendsto.norm) (Filter.Eventually.of_forall fun j ↦ hx_lo (φ j))
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hc₁ hg_norm_pos)) hle
  have hv_zero : v = 0 := by
    apply ULiftHilbert.ext
    apply Subtype.ext
    refine PiLp.ext fun idx ↦ ?_
    have hcoord_tendsto : Tendsto (fun j : ℕ ↦ (xSeq (φ j)).val.1 idx) atTop (𝓝 (v.val.1 idx)) := by
      have hcont_idx : Continuous (fun w : ConstBSobolevSpace hρ atlas r ℓ ↦ w.val.1 idx) :=
        (PiLp.continuous_apply 2 _ idx).comp
          (continuous_subtype_val.comp (uliftHilbertEquiv.{u} _).continuous)
      exact hcont_idx.continuousAt.tendsto.comp hv_tendsto
    cases idx with
    | inl a =>
      have hall0 : ∀ j : ℕ, (xSeq (φ j)).val.1 (Sum.inl a) = 0 := fun j ↦ by
        change SchwartzMap.toBesselPotentialSpaceCLM r 2
          (bIntLocSchwartz hρ atlas a (uSeq (φ j))) = 0
        rw [bIntLocSchwartz_weylGlobal_eq_zero hρ atlas ℓ ζ₀ (LOf (φ j)) (x₀Of (φ j))
          (hLOf (φ j)) (hsupp_m (φ j)) g a, map_zero]
      exact tendsto_nhds_unique hcoord_tendsto (by simp only [hall0]; exact tendsto_const_nhds)
    | inr i =>
      have hpair0 : ∀ θ : {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
            HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)},
          ⟪besselRieszEquiv r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 θ.1),
            v.val.1 (Sum.inr i)⟫_ℂ = 0 := fun θ ↦ by
        rw [inner_besselRieszEquiv]
        obtain ⟨Rθ, hRθ⟩ := θ.2.isCompact.isBounded.subset_closedBall 0
        have hθ_zero : ∀ p : TauCeti.CoordinateSpace (n + 1), Rθ < ‖p‖ → θ.1 p = 0 :=
          fun p hp ↦ by
            by_contra hne
            have hmem := hRθ (subset_tsupport _ hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            linarith
        have hev0 : ∀ᶠ j : ℕ in atTop,
            besselPairing r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 θ.1)
              ((xSeq (φ j)).val.1 (Sum.inr i)) = 0 := by
          have htop : Tendsto (fun j : ℕ ↦ (φ j : ℝ)) atTop atTop :=
            (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ_mono.tendsto_atTop
          filter_upwards [htop.eventually_gt_atTop (max Rθ 0 + 1)] with j hj
          change besselPairing r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 θ.1)
            (SchwartzMap.toBesselPotentialSpaceCLM r 2
              (bCollarLocSchwartz hρ atlas i ℓ (uSeq (φ j)))) = 0
          rw [besselPairing_toBessel,
            bCollarLocSchwartz_weylGlobal hρ atlas ℓ ζ₀ (LOf (φ j)) (x₀Of (φ j))
              (hLOf (φ j)) (hsupp_m (φ j)) g i]
          refine integral_eq_zero_of_ae (.of_forall fun p ↦ ?_)
          change (starRingEnd ℂ) (θ.1 p) *
            prodWave ζ₀ (weylScaledBump (LOf (φ j)) (x₀Of (φ j)) (hLOf (φ j)))
              (closedLocSchwartz atlas.bdryCov i g) p = 0
          by_cases hpR : Rθ < ‖p‖
          · rw [hθ_zero p hpR, map_zero, zero_mul]
          · have hleR : ‖p‖ ≤ Rθ := not_lt.mp hpR
            have hp0_ge : -Rθ ≤ p 0 := by
              have habs : |p 0| ≤ ‖p‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin (n + 1))
              linarith [(abs_le.mp (habs.trans hleR)).1]
            have hgt : x₀Of (φ j) + LOf (φ j) / 2 < p 0 := by
              dsimp only [x₀Of, LOf, M₀]
              linarith [le_max_left (0 : ℝ) (4 - Real.log (c.eps / 10)), le_max_left Rθ 0]
            have hnot : p 0 ∉ Set.Icc (x₀Of (φ j) - LOf (φ j) / 2)
                (x₀Of (φ j) + LOf (φ j) / 2) := fun hm ↦ not_lt.mpr hm.2 hgt
            rw [prodWave_apply,
              weylScaledBump_eq_zero_of_notMem_Icc (LOf (φ j)) (x₀Of (φ j)) (hLOf (φ j)) hnot,
              smul_zero, zero_mul, mul_zero]
        have hlim := ((continuous_besselPairing_right r
          (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 θ.1)).continuousAt.tendsto.comp
          hcoord_tendsto)
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
      have hdense : DenseRange (fun θ : {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
            HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)} ↦
          besselRieszEquiv r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 θ.1)) :=
        (besselRieszEquiv r).surjective.denseRange.comp
          (denseRange_compactSupport_toBessel (-r)) (besselRieszEquiv r).continuous
      have hinner0 : ⟪v.val.1 (Sum.inr i), v.val.1 (Sum.inr i)⟫_ℂ = 0 :=
        congrFun (hdense.equalizer (continuous_id.inner continuous_const) continuous_const
          (funext fun θ ↦ hpair0 θ)) (v.val.1 (Sum.inr i))
      exact inner_self_eq_zero.mp hinner0
  rw [hv_zero, norm_zero] at hv_norm_pos
  exact lt_irrefl 0 hv_norm_pos

end FredholmNecessity

end Microlocal
