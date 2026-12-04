module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalAtlas

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Smooth $\mathrm{b}$-Frame Transitions and $\mathrm{b}$-Vector Field Coordinates

Smooth $\mathrm{b}$-frame transition matrices `bTrans`, cotangent cocycle `bCotrans`, and unique
smooth local $\mathrm{b}$-frame coefficients `bCoeff` for every $V \in \mathcal{V}_{\mathrm{b}}(X)$
on an `AdaptedAtlas` over a compact smooth manifold with boundary $(X, \rho)$.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.complexDerivation_apply_congr_of_eventuallyEq`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bScale`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartJac`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bTrans`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bTrans_contMDiffOn`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bTrans_self`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bTrans_mul`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bTrans_det_ne_zero`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCotrans`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCotrans_contMDiffOn`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCotrans_self`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCotrans_mul`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCoeff`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCoeff_apply_eq`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCoeff_trans`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCoeff_add`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCoeff_smul`.
-/

public section

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff Matrix

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

private lemma eq_of_eqOn_closure {X : Type u} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} {S : Set X} {x : X} (hcl : x ∈ closure S)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hEq : EqOn f g S) : f x = g x := by
  by_contra hne
  obtain ⟨u, v, hu, hv, hfx, hgx, hdisj⟩ := t2_separation hne
  have hmem := Filter.inter_mem (hf.preimage_mem_nhds (hu.mem_nhds hfx))
    (hg.preimage_mem_nhds (hv.mem_nhds hgx))
  obtain ⟨y, ⟨hfy, hgy⟩, hyS⟩ := mem_closure_iff_nhds.mp hcl _ hmem
  change f y ∈ u at hfy
  rw [hEq hyS] at hfy
  exact Set.disjoint_left.mp hdisj hfy hgy

/-- Locality for complex derivations of $C^\infty(X; \mathbb{C})$. -/
lemma complexDerivation_apply_congr_of_eventuallyEq {n : ℕ} {X : Type u}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯} {x : X}
    (hfg : (f : X → ℂ) =ᶠ[𝓝 x] g) : V f x = V g x := by
  have hre : (f.re : X → ℝ) =ᶠ[𝓝 x] g.re := hfg.mono fun y hy ↦ by
    simp only [ContMDiffMap.re_apply]
    exact congrArg Complex.re hy
  have him : (f.im : X → ℝ) =ᶠ[𝓝 x] g.im := hfg.mono fun y hy ↦ by
    simp only [ContMDiffMap.im_apply]
    exact congrArg Complex.im hy
  have h1 : V (ContMDiffMap.ofReal f.re) x = V (ContMDiffMap.ofReal g.re) x := by
    rw [← V.ofReal_re_add_I_smul_ofReal_im f.re, ← V.ofReal_re_add_I_smul_ofReal_im g.re]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
      Pi.add_apply]
    rw [Derivation.apply_congr_of_eventuallyEq V.re hre,
      Derivation.apply_congr_of_eventuallyEq V.im hre]
  have h2 : V (ContMDiffMap.ofReal f.im) x = V (ContMDiffMap.ofReal g.im) x := by
    rw [← V.ofReal_re_add_I_smul_ofReal_im f.im, ← V.ofReal_re_add_I_smul_ofReal_im g.im]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
      Pi.add_apply]
    rw [Derivation.apply_congr_of_eventuallyEq V.re him,
      Derivation.apply_congr_of_eventuallyEq V.im him]
  rw [← ContMDiffMap.ofReal_re_add_I_smul_im f, ← ContMDiffMap.ofReal_re_add_I_smul_im g,
    V.map_add, V.map_add, V.map_smul, V.map_smul]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply, Pi.add_apply]
  rw [h1, h2]

namespace AdaptedAtlas

section BScale

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- The $\mathrm{b}$-frame scaling factor: `z 0` for coordinate `0` on a boundary chart, and `1`
otherwise. -/
def bScale (i : Fin A.card) (z : EuclideanSpace ℝ (Fin (n + 1))) (a : Fin (n + 1)) : ℝ :=
  if A.isBdy i = true ∧ a = 0 then z 0 else 1

@[simp] lemma bScale_of_not_isBdy {i : Fin A.card} (hi : A.isBdy i = false)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (a : Fin (n + 1)) :
    A.bScale i z a = 1 := by
  simp [bScale, hi]

@[simp] lemma bScale_succ (i : Fin A.card) (z : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    A.bScale i z j.succ = 1 := by
  simp [bScale]

@[simp] lemma bScale_zero_of_isBdy {i : Fin A.card} (hi : A.isBdy i = true)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : A.bScale i z 0 = z 0 := by
  simp [bScale, hi]

/-- At an interior point $x \in W_i$, every $\mathrm{b}$-frame scaling factor `bScale` is
strictly positive. -/
lemma bScale_pos_of_isInteriorPoint {i : Fin A.card} {x : X}
    (hx : x ∈ A.chartOpen i) (hint : (𝓡∂ (n + 1)).IsInteriorPoint x) (a : Fin (n + 1)) :
    0 < A.bScale i (A.extChart i x) a := by
  unfold bScale
  split_ifs with h
  · exact A.extChart_zero_pos_of_isInteriorPoint hx hint
  · exact zero_lt_one

/-- Ordinary chart Jacobian entry $(J_{ij}(x))_{ab} = \partial (e_i)_a / \partial (e_j)_b$. -/
def chartJac [IsManifold (𝓡∂ (n + 1)) ∞ X] (i j : Fin A.card) (x : X) (a b : Fin (n + 1)) : ℝ :=
  (tangentCoordChange (𝓡∂ (n + 1)) (A.center j) (A.center i) x
    (EuclideanSpace.single b (1 : ℝ))) a

lemma chartJac_eq [IsManifold (𝓡∂ (n + 1)) ∞ X] (i j : Fin A.card) (x : X) (a b : Fin (n + 1)) :
    A.chartJac i j x a b =
      (tangentCoordChange (𝓡∂ (n + 1)) (A.center j) (A.center i) x
        (EuclideanSpace.single b (1 : ℝ))) a := by
  unfold chartJac; rfl

/-- Each chart Jacobian entry `(chartJac i j · a b)` is smooth on the overlap $W_i \cap W_j$. -/
lemma chartJac_contMDiffOn [IsManifold (𝓡∂ (n + 1)) ∞ X] (i j : Fin A.card) (a b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ A.chartJac i j x a b)
      (A.chartOpen i ∩ A.chartOpen j) := by
  let exti := A.extChart i
  let extj := A.extChart j
  intro x hx
  have hx_i : x ∈ exti.source := hx.1.1
  have hx_j : x ∈ extj.source := hx.2.1
  have htr_at : ContDiffWithinAt ℝ ∞ (exti ∘ extj.symm)
      (Set.range (𝓡∂ (n + 1))) (extj x) :=
    (𝓡∂ (n + 1)).contDiffWithinAt_extendCoordChange'
      (IsManifold.chart_mem_maximalAtlas (A.center j))
      (IsManifold.chart_mem_maximalAtlas (A.center i))
      (by simpa [extj, A.extChart_source_eq j] using hx_j)
      (by simpa [exti, A.extChart_source_eq i] using hx_i)
  have hfd_cd : ContDiffWithinAt ℝ ∞
      (fderivWithin ℝ (exti ∘ extj.symm) (Set.range (𝓡∂ (n + 1))))
      (Set.range (𝓡∂ (n + 1))) (extj x) :=
    htr_at.fderivWithin_right (𝓡∂ (n + 1)).uniqueDiffOn (by simp)
      (extChartAt_target_subset_range (A.center j) (extj.map_source hx_j))
  have hproj_cd : ContDiffWithinAt ℝ ∞
      (fun z ↦ (fderivWithin ℝ (exti ∘ extj.symm) (Set.range (𝓡∂ (n + 1))) z
        (EuclideanSpace.single b (1 : ℝ))) a)
      (Set.range (𝓡∂ (n + 1))) (extj x) :=
    ((EuclideanSpace.proj a).contDiff.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace.single b (1 : ℝ))).contDiff).contDiffAt.comp_contDiffWithinAt
      (extj x) hfd_cd
  have hcomp : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ (fderivWithin ℝ (exti ∘ extj.symm) (Set.range (𝓡∂ (n + 1))) (extj y)
        (EuclideanSpace.single b (1 : ℝ))) a) x := by
    have h1 := contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := ∞) (x := A.center j) (x' := x)
      (by simpa [extj, A.extChart_source_eq j] using hx_j)
    have h2 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞
        (fun z ↦ (fderivWithin ℝ (exti ∘ extj.symm) (Set.range (𝓡∂ (n + 1))) z
          (EuclideanSpace.single b (1 : ℝ))) a)
        (Set.range (𝓡∂ (n + 1))) (extj x) := hproj_cd.contMDiffWithinAt
    exact (h2.comp_of_eq h1.contMDiffWithinAt
      (fun y hy ↦ extChartAt_target_subset_range (A.center j) (extj.map_source hy))
      rfl).contMDiffAt ((isOpen_extChartAt_source (A.center j)).mem_nhds hx_j)
  have heq : (fun y ↦ A.chartJac i j y a b) =
      fun y ↦ (fderivWithin ℝ (exti ∘ extj.symm) (Set.range (𝓡∂ (n + 1))) (extj y)
        (EuclideanSpace.single b (1 : ℝ))) a := by
    funext y
    simp only [chartJac, tangentCoordChange_def, exti, extj, A.extChart_def]
  rw [heq]
  exact hcomp.contMDiffWithinAt

end BScale

section BTrans

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Smooth $\mathrm{b}$-frame transition matrix $B_{ij}(x)$ on $W_i \cap W_j$ satisfying
$B_{ij}(x) = D_i(x)^{-1} J_{ij}(x) D_j(x)$ on interior points and smooth up to $\partial X$. -/
def bTrans (i j : Fin A.card) (x : X) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦
    match A.isBdy i, A.isBdy j with
    | false, false => A.chartJac i j x a b
    | false, true => A.chartJac i j x a b * (if b = 0 then (A.extChart j x) 0 else 1)
    | true, false => (if a = 0 then ((A.extChart i x) 0)⁻¹ else 1) * A.chartJac i j x a b
    | true, true =>
      if a = 0 then
        let da := fderivWithin ℝ (fun z ↦ A.bRatio i j ((A.extChart j).symm z))
          (A.box j) (A.extChart j x) (EuclideanSpace.single b (1 : ℝ))
        if b = 0 then 1 + (A.extChart j x) 0 * (da / A.bRatio i j x)
        else da / A.bRatio i j x
      else
        (if b = 0 then (A.extChart j x) 0 else 1) * A.chartJac i j x a b

/-- Every entry of the $\mathrm{b}$-frame transition matrix `bTrans i j` is smooth on
$W_i \cap W_j$ up to and including $\partial X$. -/
lemma bTrans_contMDiffOn (i j : Fin A.card) (a b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ A.bTrans i j x a b)
      (A.chartOpen i ∩ A.chartOpen j) := by
  have hjac := A.chartJac_contMDiffOn i j a b
  have hexti : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (A.extChart i x) 0)
      (A.chartOpen i ∩ A.chartOpen j) := fun x hx ↦
    ((EuclideanSpace.proj (0 : Fin (n + 1))).contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := ∞) (x := A.center i) (x' := x)
        ((A.extChart_source_eq i).symm ▸ hx.1.1))).contMDiffWithinAt
  have hextj : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (A.extChart j x) 0)
      (A.chartOpen i ∩ A.chartOpen j) := fun x hx ↦
    ((EuclideanSpace.proj (0 : Fin (n + 1))).contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := ∞) (x := A.center j) (x' := x)
        ((A.extChart_source_eq j).symm ▸ hx.2.1))).contMDiffWithinAt
  unfold bTrans
  simp only [Matrix.of_apply]
  cases hbi : A.isBdy i <;> cases hbj : A.isBdy j <;> dsimp only
  · exact hjac
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [↓reduceIte]
      exact hjac.mul hextj
    · simp only [hb0, ↓reduceIte, mul_one]
      exact hjac
  · by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      refine (hexti.inv₀ fun x hx ↦ ?_).mul hjac
      have hint : (𝓡∂ (n + 1)).IsInteriorPoint x :=
        A.isInteriorPoint_of_not_isBdy hbj (A.chartOpen_subset_bigChartOpen j hx.2)
      exact (A.extChart_zero_pos_of_isInteriorPoint hx.1 hint).ne'
    · simp only [ha0, ↓reduceIte, one_mul]
      exact hjac
  · have hda : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ fderivWithin ℝ (fun z ↦ A.bRatio i j ((A.extChart j).symm z))
          (A.box j) (A.extChart j x) (EuclideanSpace.single b (1 : ℝ)))
        (A.chartOpen i ∩ A.chartOpen j) := by
      have hrf : ContDiffOn ℝ ∞ (fun z ↦ A.bRatio i j ((A.extChart j).symm z)) (A.box j) :=
        ((A.bRatio i j).contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt_symm (A.center j)).mono (A.box_subset_target j))).contDiffOn
      have hfd : ContDiffOn ℝ ∞
          (fun z ↦ fderivWithin ℝ (fun w ↦ A.bRatio i j ((A.extChart j).symm w))
            (A.box j) z (EuclideanSpace.single b (1 : ℝ))) (A.box j) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).contDiff.comp_contDiffOn
          (hrf.fderivWithin (A.uniqueDiffOn_box j) (by simp))
      intro x hx
      have h1 := (contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := ∞) (x := A.center j) (x' := x)
        ((A.extChart_source_eq j).symm ▸ hx.2.1)).contMDiffWithinAt
          (s := A.chartOpen i ∩ A.chartOpen j)
      exact (hfd.contMDiffOn _ hx.2.2).comp x h1 fun y hy ↦ hy.2.2
    have hdiv : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ fderivWithin ℝ (fun z ↦ A.bRatio i j ((A.extChart j).symm z))
          (A.box j) (A.extChart j x) (EuclideanSpace.single b (1 : ℝ)) / A.bRatio i j x)
        (A.chartOpen i ∩ A.chartOpen j) := by
      simp_rw [div_eq_mul_inv]
      exact hda.mul ((A.bRatio i j).contMDiff.contMDiffOn.inv₀ fun x _ ↦ (A.bRatio_pos i j x).ne')
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      by_cases hb0 : b = 0
      · subst hb0
        simp only [↓reduceIte]
        exact contMDiffOn_const.add (hextj.mul hdiv)
      · simp only [hb0, ↓reduceIte]
        exact hdiv
    · simp only [ha0, ↓reduceIte]
      by_cases hb0 : b = 0
      · subst hb0
        simp only [↓reduceIte]
        exact hextj.mul hjac
      · simp only [hb0, ↓reduceIte, one_mul]
        exact hjac

/-- On interior points $x \in W_i \cap W_j$, `bTrans i j x` equals the diagonal rescaling
$D_i(x)^{-1} J_{ij}(x) D_j(x)$ of the ordinary chart Jacobian. -/
lemma bTrans_eq_interior {i j : Fin A.card} {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j)
    (hint : (𝓡∂ (n + 1)).IsInteriorPoint x) (a b : Fin (n + 1)) :
    A.bTrans i j x a b =
      (A.bScale i (A.extChart i x) a)⁻¹ * A.chartJac i j x a b * A.bScale j (A.extChart j x) b := by
  unfold bTrans bScale
  simp only [Matrix.of_apply]
  cases hbi : A.isBdy i <;> cases hbj : A.isBdy j
  · simp
  · by_cases hb : b = 0 <;> simp [hb]
  · by_cases ha : a = 0 <;> simp [ha]
  · simp only [true_and]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      let exti := A.extChart i
      let extj := A.extChart j
      have hx0i : 0 < (exti x) 0 := A.extChart_zero_pos_of_isInteriorPoint hxi hint
      have hx0j : 0 < (extj x) 0 := A.extChart_zero_pos_of_isInteriorPoint hxj hint
      have hopen : IsOpen (A.chartOpen i ∩ A.chartOpen j) :=
        (A.isOpen_chartOpen i).inter (A.isOpen_chartOpen j)
      have hnhds_box : A.box j ∈ 𝓝 (extj x) := A.box_mem_nhds_of_isInteriorPoint hxj hint
      have hnhds_range : Set.range (𝓡∂ (n + 1)) ∈ 𝓝 (extj x) :=
        Filter.mem_of_superset hnhds_box (A.box_subset_range j)
      have hev : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (exti (extj.symm z)) 0) =ᶠ[𝓝 (extj x)]
          (fun z ↦ A.bRatio i j (extj.symm z) * z 0) := by
        have h1 : extj.symm ⁻¹' (A.chartOpen i ∩ A.chartOpen j) ∈ 𝓝 (extj x) := by
          refine (continuousAt_extChartAt_symm' hxj.1).preimage_mem_nhds ?_
          rw [(extChartAt (𝓡∂ (n + 1)) (A.center j)).left_inv hxj.1]
          exact hopen.mem_nhds ⟨hxi, hxj⟩
        filter_upwards [h1, hnhds_box] with z hz hzb
        have hzt : z ∈ extj.target := A.box_subset_target j hzb
        have hrz := extj.right_inv hzt
        have hrat := A.extChart_zero_eq_bRatio_mul hbi hbj hz.1 hz.2
        simpa [exti, extj, hrz] using hrat
      have hrf_diff : DifferentiableAt ℝ (fun z ↦ A.bRatio i j (extj.symm z)) (extj x) := by
        have hrf : ContDiffOn ℝ ∞ (fun z ↦ A.bRatio i j (extj.symm z)) (A.box j) :=
          ((A.bRatio i j).contMDiff.comp_contMDiffOn
            ((contMDiffOn_extChartAt_symm (A.center j)).mono (A.box_subset_target j))).contDiffOn
        exact (hrf.differentiableOn (by simp) _ hxj.2).differentiableAt hnhds_box
      have hprod_deriv := hrf_diff.hasFDerivAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt (x := extj x))
      have htr_deriv : HasFDerivAt (fun z ↦ (exti (extj.symm z)) 0)
          ((EuclideanSpace.proj (0 : Fin (n + 1))).comp
            (tangentCoordChange (𝓡∂ (n + 1)) (A.center j) (A.center i) x)) (extj x) := by
        have htc := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1))
          (x := A.center j) (y := A.center i) (z := x) ⟨hxj.1, hxi.1⟩
        exact ((EuclideanSpace.proj (0 : Fin (n + 1))).hasFDerivAt.comp_hasFDerivWithinAt
          (extj x) htc).hasFDerivAt hnhds_range
      have hfderiv_eq := (htr_deriv.congr_of_eventuallyEq hev.symm).unique hprod_deriv
      have hjac_eval : A.chartJac i j x 0 b =
          (A.extChart j x 0) *
            fderivWithin ℝ (fun z ↦ A.bRatio i j ((A.extChart j).symm z)) (A.box j)
              (A.extChart j x) (EuclideanSpace.single b (1 : ℝ)) +
          A.bRatio i j x *
            (EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
        have hv := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single b (1 : ℝ))) hfderiv_eq
        rw [chartJac, fderivWithin_of_mem_nhds hnhds_box]
        simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
          extj.left_inv hxj.1] at hv
        change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))
          (tangentCoordChange (𝓡∂ (n + 1)) (A.center j) (A.center i) x
            (EuclideanSpace.single b (1 : ℝ))) = _
        rw [hv, add_comm]
        rfl
      have hrat0 := A.extChart_zero_eq_bRatio_mul hbi hbj hxi hxj
      have hbr_ne : A.bRatio i j x ≠ 0 := (A.bRatio_pos i j x).ne'
      have hx0j' : (A.extChart j x) 0 ≠ 0 := hx0j.ne'
      rw [hjac_eval, hrat0]
      by_cases hb0 : b = 0
      · subst hb0
        simp only [↓reduceIte, PiLp.single_apply, mul_one]
        field_simp [hbr_ne, hx0j']
        ring
      · simp only [hb0, ↓reduceIte, mul_one, PiLp.single_apply, Ne.symm hb0, mul_zero,
          add_zero]
        field_simp [hbr_ne, hx0j']
    · simp only [ha0, ↓reduceIte, inv_one, one_mul]
      ring

/-- The $\mathrm{b}$-frame self-transition matrix $B_{ii}(x)$ is the identity matrix on $W_i$. -/
lemma bTrans_self {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) :
    A.bTrans i i x = 1 := by
  ext a b
  have hcont : ContinuousOn (fun y ↦ A.bTrans i i y a b) (A.chartOpen i) :=
    ((A.bTrans_contMDiffOn i i a b).congr (fun _ _ ↦ rfl)).continuousOn.mono
      (subset_inter le_rfl le_rfl)
  have hcl := A.chartOpen_subset_closure_interior i hx
  have hEq : EqOn (fun y ↦ A.bTrans i i y a b) (fun _ ↦ (1 : Matrix _ _ ℝ) a b)
      (A.chartOpen i ∩ {y | (𝓡∂ (n + 1)).IsInteriorPoint y}) := by
    intro y hy
    dsimp only
    rw [A.bTrans_eq_interior hy.1 hy.1 hy.2 a b]
    have hjac : A.chartJac i i y a b = (if a = b then 1 else 0) := by
      rw [chartJac, tangentCoordChange_self hy.1.1, PiLp.single_apply]
    have hpos : A.bScale i (A.extChart i y) a ≠ 0 :=
      (A.bScale_pos_of_isInteriorPoint hy.1 hy.2 a).ne'
    rw [hjac, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [hpos]
    · simp [hab]
  exact eq_of_eqOn_closure (f := fun y ↦ A.bTrans i i y a b) hcl
    (hcont.continuousAt ((A.isOpen_chartOpen i).mem_nhds hx))
    continuousAt_const hEq

/-- Cocycle multiplication identity $B_{ij}(x) B_{jk}(x) = B_{ik}(x)$ on
$W_i \cap W_j \cap W_k$. -/
lemma bTrans_mul {i j k : Fin A.card} {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j) (hxk : x ∈ A.chartOpen k) :
    A.bTrans i j x * A.bTrans j k x = A.bTrans i k x := by
  ext a c
  let U := A.chartOpen i ∩ A.chartOpen j ∩ A.chartOpen k
  have hU_open : IsOpen U :=
    ((A.isOpen_chartOpen i).inter (A.isOpen_chartOpen j)).inter (A.isOpen_chartOpen k)
  have hcontL : ContinuousOn (fun y ↦ (A.bTrans i j y * A.bTrans j k y) a c) U := by
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ
      (f := fun b y ↦ A.bTrans i j y a b * A.bTrans j k y b c) fun b _ ↦
      ((A.bTrans_contMDiffOn i j a b).continuousOn.mono
        (show U ⊆ A.chartOpen i ∩ A.chartOpen j from fun _ hy ↦ ⟨hy.1.1, hy.1.2⟩)).mul
        ((A.bTrans_contMDiffOn j k b c).continuousOn.mono
          (show U ⊆ A.chartOpen j ∩ A.chartOpen k from fun _ hy ↦ ⟨hy.1.2, hy.2⟩))
  have hcontR : ContinuousOn (fun y ↦ A.bTrans i k y a c) U :=
    (A.bTrans_contMDiffOn i k a c).continuousOn.mono fun _ hy ↦ ⟨hy.1.1, hy.2⟩
  have hEq : EqOn (fun y ↦ (A.bTrans i j y * A.bTrans j k y) a c)
      (fun y ↦ A.bTrans i k y a c) (U ∩ {y | (𝓡∂ (n + 1)).IsInteriorPoint y}) := by
    intro y ⟨⟨⟨hyi, hyj⟩, hyk⟩, hint⟩
    dsimp only
    rw [Matrix.mul_apply, A.bTrans_eq_interior hyi hyk hint a c]
    have hsum : ∑ b : Fin (n + 1), A.bTrans i j y a b * A.bTrans j k y b c =
        (A.bScale i (A.extChart i y) a)⁻¹ *
          (∑ b : Fin (n + 1), A.chartJac i j y a b * A.chartJac j k y b c) *
          A.bScale k (A.extChart k y) c := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [A.bTrans_eq_interior hyi hyj hint a b, A.bTrans_eq_interior hyj hyk hint b c]
      have hne : A.bScale j (A.extChart j y) b ≠ 0 :=
        (A.bScale_pos_of_isInteriorPoint hyj hint b).ne'
      field_simp [hne]
    rw [hsum]
    congr 2
    have hcomp : tangentCoordChange (𝓡∂ (n + 1)) (A.center k) (A.center i) y
          (EuclideanSpace.single c (1 : ℝ)) =
        tangentCoordChange (𝓡∂ (n + 1)) (A.center j) (A.center i) y
          (tangentCoordChange (𝓡∂ (n + 1)) (A.center k) (A.center j) y
            (EuclideanSpace.single c (1 : ℝ))) :=
      (tangentCoordChange_comp (I := 𝓡∂ (n + 1)) ⟨⟨hyk.1, hyj.1⟩, hyi.1⟩).symm
    have hev : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        v = ∑ b : Fin (n + 1), v b • EuclideanSpace.single b (1 : ℝ) := fun v ↦ by
      ext m; simp [Pi.single_apply]
    conv_rhs => rw [chartJac, hcomp]
    conv_rhs =>
      arg 1; arg 2
      rw [hev (tangentCoordChange (𝓡∂ (n + 1)) (A.center k) (A.center j) y
        (EuclideanSpace.single c (1 : ℝ)))]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]; rfl
  have hcl := A.dense_inter_isInteriorPoint hU_open ⟨⟨hxi, hxj⟩, hxk⟩
  exact eq_of_eqOn_closure (f := fun y ↦ (A.bTrans i j y * A.bTrans j k y) a c) hcl
    (hcontL.continuousAt (hU_open.mem_nhds ⟨⟨hxi, hxj⟩, hxk⟩))
    (hcontR.continuousAt (hU_open.mem_nhds ⟨⟨hxi, hxj⟩, hxk⟩)) hEq

/-- The $\mathrm{b}$-frame transition matrix $B_{ij}(x)$ is invertible on $W_i \cap W_j$. -/
lemma bTrans_det_ne_zero {i j : Fin A.card} {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j) :
    (A.bTrans i j x).det ≠ 0 := by
  have hmul : (A.bTrans i j x * A.bTrans j i x).det = 1 := by
    rw [A.bTrans_mul hxi hxj hxi, A.bTrans_self hxi, Matrix.det_one]
  rw [Matrix.det_mul] at hmul
  exact left_ne_zero_of_mul_eq_one hmul

/-- Smooth $\mathrm{b}$-cotangent cocycle $C_{ij}(x) = (B_{ji}(x))^{\mathsf{T}} =
(B_{ij}(x)^{\mathsf{T}})^{-1}$ on $W_i \cap W_j$. -/
def bCotrans (i j : Fin A.card) (x : X) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (A.bTrans j i x)ᵀ

@[simp] lemma bCotrans_apply (i j : Fin A.card) (x : X) (a b : Fin (n + 1)) :
    A.bCotrans i j x a b = A.bTrans j i x b a := by
  unfold bCotrans; rfl

/-- Every entry of the $\mathrm{b}$-cotangent cocycle `bCotrans i j` is smooth on
$W_i \cap W_j$. -/
lemma bCotrans_contMDiffOn (i j : Fin A.card) (a b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ A.bCotrans i j x a b)
      (A.chartOpen i ∩ A.chartOpen j) := by
  simpa [bCotrans, inter_comm] using A.bTrans_contMDiffOn j i b a

/-- The $\mathrm{b}$-cotangent self-transition matrix $C_{ii}(x)$ is the identity on $W_i$. -/
lemma bCotrans_self {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) :
    A.bCotrans i i x = 1 := by
  simp [bCotrans, A.bTrans_self hx]

/-- Cocycle multiplication identity $C_{ij}(x) C_{jk}(x) = C_{ik}(x)$ on
$W_i \cap W_j \cap W_k$. -/
lemma bCotrans_mul {i j k : Fin A.card} {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j) (hxk : x ∈ A.chartOpen k) :
    A.bCotrans i j x * A.bCotrans j k x = A.bCotrans i k x := by
  simp only [bCotrans, ← Matrix.transpose_mul, A.bTrans_mul hxk hxj hxi]

end BTrans

section BFrameAndCoeffs

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

omit [T2Space X] in
/-- Smooth global $\mathrm{b}$-frame coordinate coefficient of a smooth $\mathrm{b}$-vector field
$V \in \mathcal{V}_{\mathrm{b}}(X)$ on chart `i`. On `chartOpen i`, these coefficients are
uniquely determined by `V` and represent `V` in the local $\mathrm{b}$-frame. -/
def bCoeff (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (i : Fin A.card) (a : Fin (n + 1)) : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  if A.isBdy i = true ∧ a = 0 then
    Classical.choose hV -
      ContMDiffMap.ofReal
        (⟨fun x ↦ (A.bGlobal i x)⁻¹,
          (A.bGlobal i).contMDiff.inv₀ fun x ↦ (A.bGlobal_pos i x).ne'⟩ :
          C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) *
        V (ContMDiffMap.ofReal (A.bGlobal i))
  else
    V (ContMDiffMap.ofReal (A.coordFun i a))

/-- On `chartOpen i`, multiplying the $\mathrm{b}$-frame coefficient `bCoeff V hV i a x` by
`bScale i (extChart i x) a` recovers $V(x_a)(x)$. -/
lemma bCoeff_mul_bScale_eq {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) (a : Fin (n + 1)) :
    A.bCoeff V hV i a x * (A.bScale i (A.extChart i x) a : ℂ) =
      V (ContMDiffMap.ofReal (A.coordFun i a)) x := by
  unfold bCoeff bScale
  split_ifs with h
  · rcases h with ⟨hi, rfl⟩
    let g := Classical.choose hV
    have hg : V (ContMDiffMap.ofReal ρ) = ContMDiffMap.ofReal ρ * g := Classical.choose_spec hV
    have hev : (ContMDiffMap.ofReal ρ : X → ℂ) =ᶠ[𝓝 x]
        (ContMDiffMap.ofReal (A.coordFun i 0) * ContMDiffMap.ofReal (A.bGlobal i) :
          C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) := by
      filter_upwards [(A.isOpen_chartOpen i).mem_nhds hx] with y hy
      simp only [ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Pi.mul_apply]
      rw [A.rho_eq_coordFun_mul_bGlobal hi hy, Complex.ofReal_mul]
    have hVeq := complexDerivation_apply_congr_of_eventuallyEq V hev
    rw [hg, V.leibniz] at hVeq
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_add, ContMDiffMap.ofReal_apply,
      Pi.mul_apply, Pi.add_apply, smul_eq_mul] at hVeq
    rw [A.rho_eq_coordFun_mul_bGlobal hi hx, A.coordFun_apply_of_mem hx, Complex.ofReal_mul] at hVeq
    have hbi : (A.bGlobal i x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A.bGlobal_pos i x).ne'
    let bInv : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
      ⟨fun y ↦ (A.bGlobal i y)⁻¹, (A.bGlobal i).contMDiff.inv₀ fun y ↦ (A.bGlobal_pos i y).ne'⟩
    have hof : (ContMDiffMap.ofReal bInv) x = (A.bGlobal i x : ℂ)⁻¹ := by
      rw [ContMDiffMap.ofReal_apply]
      exact Complex.ofReal_inv (A.bGlobal i x)
    have h1 : (Classical.choose hV -
        ContMDiffMap.ofReal bInv * V (ContMDiffMap.ofReal (A.bGlobal i))) x =
        g x - (A.bGlobal i x : ℂ)⁻¹ * V (ContMDiffMap.ofReal (A.bGlobal i)) x := by
      rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hof]
    change (Classical.choose hV -
        ContMDiffMap.ofReal bInv * V (ContMDiffMap.ofReal (A.bGlobal i))) x *
        ((A.extChart i x) 0 : ℂ) = _
    rw [h1]
    field_simp [hbi]
    linear_combination hVeq
  · simp

/-- Local $\mathrm{b}$-frame coordinate representation of any smooth $\mathrm{b}$-vector field
$V \in \mathcal{V}_{\mathrm{b}}(X)$ on `chartOpen i`, valid up to and including $\partial X$. -/
theorem bCoeff_apply_eq {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) {i : Fin A.card}
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {x : X} (hx : x ∈ A.chartOpen i) :
    V f x = ∑ a : Fin (n + 1),
      A.bCoeff V hV i a x * (A.bScale i (A.extChart i x) a : ℂ) *
        fderivWithin ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) (A.extChart i x)
          (EuclideanSpace.single a (1 : ℝ)) := by
  have hfd_cont : ∀ a : Fin (n + 1), ContinuousOn
      (fun y ↦ fderivWithin ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
        (EuclideanSpace.single a (1 : ℝ))) (A.chartOpen i) := fun a ↦ by
    have hf_cd : ContDiffOn ℝ ∞ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) :=
      (f.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
    have h1 : ContinuousOn
        (fun z ↦ fderivWithin ℝ (fun w ↦ f ((A.extChart i).symm w)) (A.box i) z
          (EuclideanSpace.single a (1 : ℝ))) (A.box i) :=
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a (1 : ℝ))).continuous.comp_continuousOn
        (hf_cd.continuousOn_fderivWithin (A.uniqueDiffOn_box i) (by simp))
    exact h1.comp ((continuousOn_extChartAt (A.center i)).mono (A.chartOpen_subset_source i))
      fun y hy ↦ hy.2
  have hcontL : ContinuousOn (fun y ↦ V f y) (A.chartOpen i) :=
    (V f).contMDiff.continuous.continuousOn
  have hcontR : ContinuousOn (fun y ↦ ∑ a : Fin (n + 1),
      A.bCoeff V hV i a y * (A.bScale i (A.extChart i y) a : ℂ) *
        fderivWithin ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ))) (A.chartOpen i) := by
    refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
    have hsc : ContinuousOn (fun y ↦ (A.bScale i (A.extChart i y) a : ℂ)) (A.chartOpen i) := by
      unfold bScale
      split_ifs
      · exact Complex.continuous_ofReal.comp_continuousOn
          ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.comp_continuousOn
            ((continuousOn_extChartAt (A.center i)).mono (A.chartOpen_subset_source i)))
      · exact continuousOn_const
    exact (((A.bCoeff V hV i a).contMDiff.continuous.continuousOn).mul hsc).mul (hfd_cont a)
  have hreal_int : ∀ (D : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
      (u : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) {y : X} (hy : y ∈ A.chartOpen i)
      (hint : (𝓡∂ (n + 1)).IsInteriorPoint y),
      D u y = ∑ a : Fin (n + 1), D (A.coordFun i a) y *
        fderivWithin ℝ (fun z ↦ u ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ)) := by
    intro D u y hy hint
    obtain ⟨v, hv⟩ := tangentToPointDerivation_surjective y hint (Derivation.evalAt y D)
    have hDu : D u y = mvfderiv (𝓡∂ (n + 1)) u y v := by
      have h := congrArg (fun d : PointDerivation (𝓡∂ (n + 1)) y ↦ d u) hv.symm
      simpa [Derivation.evalAt_apply] using h
    have hy_chart : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) (A.center i)).source :=
      (A.extChart_source_eq i).symm ▸ hy.1
    let L := mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (chartAt (EuclideanHalfSpace (n + 1)) (A.center i)) y
    have hext_md : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (A.extChart i) y L := hasMFDerivAt_extChartAt hy_chart
    let w : EuclideanSpace ℝ (Fin (n + 1)) := L v
    have hDc : ∀ a : Fin (n + 1), D (A.coordFun i a) y = w a := fun a ↦ by
      have h1 : D (A.coordFun i a) y = mvfderiv (𝓡∂ (n + 1)) (A.coordFun i a) y v := by
        have h := congrArg (fun d : PointDerivation (𝓡∂ (n + 1)) y ↦ d (A.coordFun i a)) hv.symm
        simpa [Derivation.evalAt_apply] using h
      rw [h1]
      have hev : (A.coordFun i a : X → ℝ) =ᶠ[𝓝 y] (EuclideanSpace.proj a ∘ A.extChart i) := by
        filter_upwards [(A.isOpen_chartOpen i).mem_nhds hy] with z hz
        exact A.coordFun_apply_of_mem hz
      have hmd : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (EuclideanSpace.proj a ∘ A.extChart i) y
          ((EuclideanSpace.proj a).comp L) :=
        (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.hasMFDerivAt.comp y hext_md
      rw [mvfderiv, ContinuousLinearMap.comp_apply, (hmd.congr_of_eventuallyEq hev).mfderiv]
      rfl
    have hbox_nhds : A.box i ∈ 𝓝 (A.extChart i y) :=
      A.box_mem_nhds_of_isInteriorPoint hy hint
    have hu_cd : ContDiffOn ℝ ∞ (fun z ↦ u ((A.extChart i).symm z)) (A.box i) :=
      (u.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
    have hufd : HasFDerivAt (fun z ↦ u ((A.extChart i).symm z))
        (fderivWithin ℝ (fun z ↦ u ((A.extChart i).symm z)) (A.box i) (A.extChart i y))
        (A.extChart i y) :=
      (hu_cd.differentiableOn (by simp) _ hy.2).hasFDerivWithinAt.hasFDerivAt hbox_nhds
    have humf : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) u y
        ((fderivWithin ℝ (fun z ↦ u ((A.extChart i).symm z)) (A.box i)
          (A.extChart i y)).comp L) := by
      have hcomp := hufd.hasMFDerivAt.comp y hext_md
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (A.center i)).mem_nhds hy.1] with z hz
      simp [(A.extChart i).left_inv hz]
    rw [hDu, mvfderiv, ContinuousLinearMap.comp_apply, humf.mfderiv]
    change (fderivWithin ℝ (fun z ↦ u ((A.extChart i).symm z)) (A.box i) (A.extChart i y)) w = _
    have hw : w = ∑ a : Fin (n + 1), w a • EuclideanSpace.single a (1 : ℝ) := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul, hDc a]
  have hEq : EqOn (fun y ↦ V f y) (fun y ↦ ∑ a : Fin (n + 1),
      A.bCoeff V hV i a y * (A.bScale i (A.extChart i y) a : ℂ) *
        fderivWithin ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ)))
      (A.chartOpen i ∩ {y | (𝓡∂ (n + 1)).IsInteriorPoint y}) := by
    intro y ⟨hy, hint⟩
    have hre_f : ∀ a, (fderivWithin ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ))).re =
        fderivWithin ℝ (fun z ↦ f.re ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ)) := fun a ↦ by
      have hf_cd : ContDiffOn ℝ ∞ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) :=
        (f.contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
      have hfd := (hf_cd.differentiableOn (by simp) _ hy.2).hasFDerivWithinAt
      have hcomp := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt (A.extChart i y) hfd
      have heq := hcomp.fderivWithin (A.uniqueDiffOn_box i _ hy.2)
      have hv := (congrArg (fun L ↦ L (EuclideanSpace.single a (1 : ℝ))) heq).symm
      simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Function.comp_def,
        ContMDiffMap.re_apply] using hv
    have him_f : ∀ a, (fderivWithin ℝ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ))).im =
        fderivWithin ℝ (fun z ↦ f.im ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ)) := fun a ↦ by
      have hf_cd : ContDiffOn ℝ ∞ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) :=
        (f.contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
      have hfd := (hf_cd.differentiableOn (by simp) _ hy.2).hasFDerivWithinAt
      have hcomp := Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt (A.extChart i y) hfd
      have heq := hcomp.fderivWithin (A.uniqueDiffOn_box i _ hy.2)
      have hv := (congrArg (fun L ↦ L (EuclideanSpace.single a (1 : ℝ))) heq).symm
      simpa only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Function.comp_def,
        ContMDiffMap.im_apply] using hv
    have hsplit_V : V f y =
        ((V.re f.re y - V.im f.im y : ℝ) : ℂ) +
        Complex.I * ((V.im f.re y + V.re f.im y : ℝ) : ℂ) := by
      rw [← ContMDiffMap.ofReal_re_add_I_smul_im f, V.map_add, V.map_smul,
        ← V.ofReal_re_add_I_smul_ofReal_im f.re, ← V.ofReal_re_add_I_smul_ofReal_im f.im]
      simp only [ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
        Pi.add_apply]
      apply Complex.ext <;> simp
      ring
    dsimp only
    simp_rw [A.bCoeff_mul_bScale_eq hV hy]
    rw [hsplit_V, hreal_int V.re f.re hy hint, hreal_int V.im f.im hy hint,
      hreal_int V.im f.re hy hint, hreal_int V.re f.im hy hint]
    apply Complex.ext
    · rw [Complex.re_sum]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hre_f a, him_f a]
      simp only [Derivation.re_apply, Derivation.im_apply,
        ContMDiffMap.re_apply, ContMDiffMap.im_apply]
    · rw [Complex.im_sum]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hre_f a, him_f a]
      simp only [Derivation.re_apply, Derivation.im_apply,
        ContMDiffMap.re_apply, ContMDiffMap.im_apply]
      ring
  exact eq_of_eqOn_closure (A.chartOpen_subset_closure_interior i hx)
    (hcontL.continuousAt ((A.isOpen_chartOpen i).mem_nhds hx))
    (hcontR.continuousAt ((A.isOpen_chartOpen i).mem_nhds hx)) hEq

/-- Coordinate transformation law for the $\mathrm{b}$-frame coefficients of $V$ across
overlapping charts $W_i \cap W_j$. -/
theorem bCoeff_trans {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) {i j : Fin A.card} {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j) (a : Fin (n + 1)) :
    A.bCoeff V hV i a x =
      ∑ b : Fin (n + 1), ((A.bTrans i j x a b : ℝ) : ℂ) * A.bCoeff V hV j b x := by
  let U := A.chartOpen i ∩ A.chartOpen j
  have hU : IsOpen U := (A.isOpen_chartOpen i).inter (A.isOpen_chartOpen j)
  have hcontL : ContinuousOn (fun y ↦ A.bCoeff V hV i a y) U :=
    (A.bCoeff V hV i a).contMDiff.continuous.continuousOn
  have hcontR : ContinuousOn (fun y ↦ ∑ b : Fin (n + 1),
      ((A.bTrans i j y a b : ℝ) : ℂ) * A.bCoeff V hV j b y) U :=
    continuousOn_finsetSum Finset.univ fun b _ ↦
      (Complex.continuous_ofReal.comp_continuousOn
        (A.bTrans_contMDiffOn i j a b).continuousOn).mul
        (A.bCoeff V hV j b).contMDiff.continuous.continuousOn
  have hEq : EqOn (fun y ↦ A.bCoeff V hV i a y)
      (fun y ↦ ∑ b : Fin (n + 1), ((A.bTrans i j y a b : ℝ) : ℂ) * A.bCoeff V hV j b y)
      (U ∩ {y | (𝓡∂ (n + 1)).IsInteriorPoint y}) := by
    intro y ⟨⟨hyi, hyj⟩, hint⟩
    dsimp only
    have hsi : (A.bScale i (A.extChart i y) a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (A.bScale_pos_of_isInteriorPoint hyi hint a).ne'
    have h1 := A.bCoeff_mul_bScale_eq hV hyi a
    have h2 := A.bCoeff_apply_eq hV (ContMDiffMap.ofReal (A.coordFun i a)) hyj
    have hfd_eq : ∀ b : Fin (n + 1),
        fderivWithin ℝ (fun z ↦ (ContMDiffMap.ofReal (A.coordFun i a)) ((A.extChart j).symm z))
          (A.box j) (A.extChart j y) (EuclideanSpace.single b (1 : ℝ)) =
        ((A.chartJac i j y a b : ℝ) : ℂ) := fun b ↦ by
      have hbox_nhds : A.box j ∈ 𝓝 (A.extChart j y) :=
        A.box_mem_nhds_of_isInteriorPoint hyj hint
      have hrange_nhds : Set.range (𝓡∂ (n + 1)) ∈ 𝓝 (A.extChart j y) :=
        Filter.mem_of_superset hbox_nhds (A.box_subset_range j)
      have hev : (fun z ↦ (ContMDiffMap.ofReal (A.coordFun i a)) ((A.extChart j).symm z))
          =ᶠ[𝓝 (A.extChart j y)]
          (fun z ↦ (((A.extChart i ((A.extChart j).symm z)) a : ℝ) : ℂ)) := by
        have h1' : (A.extChart j).symm ⁻¹' A.chartOpen i ∈ 𝓝 (A.extChart j y) := by
          refine (continuousAt_extChartAt_symm' hyj.1).preimage_mem_nhds ?_
          rw [(extChartAt (𝓡∂ (n + 1)) (A.center j)).left_inv hyj.1]
          exact (A.isOpen_chartOpen i).mem_nhds hyi
        filter_upwards [h1'] with z hz
        simp [A.coordFun_apply_of_mem hz]
      have htc := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1))
        (x := A.center j) (y := A.center i) (z := y) ⟨hyj.1, hyi.1⟩
      have hcomp :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj a)).hasFDerivAt.comp_hasFDerivWithinAt
          (A.extChart j y) htc
      have hd := (hcomp.hasFDerivAt hrange_nhds).congr_of_eventuallyEq hev
      rw [fderivWithin_of_mem_nhds hbox_nhds, hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      rw [chartJac]
      rfl
    have hmul : A.bCoeff V hV i a y * (A.bScale i (A.extChart i y) a : ℂ) =
        (∑ b : Fin (n + 1), ((A.bTrans i j y a b : ℝ) : ℂ) * A.bCoeff V hV j b y) *
          (A.bScale i (A.extChart i y) a : ℂ) := by
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hfd_eq b, A.bTrans_eq_interior hyi hyj hint a b]
      push_cast
      field_simp [hsi]
    exact mul_right_cancel₀ hsi hmul
  exact eq_of_eqOn_closure (A.dense_inter_isInteriorPoint hU ⟨hxi, hxj⟩)
    (hcontL.continuousAt (hU.mem_nhds ⟨hxi, hxj⟩))
    (hcontR.continuousAt (hU.mem_nhds ⟨hxi, hxj⟩)) hEq

omit [T2Space X] in
/-- Uniqueness of `bCoeff`: equal derivations have identical `bCoeff`s. -/
lemma bCoeff_congr {V₁ V₂ : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV₁ : IsBVectorField ρ V₁) (hV₂ : IsBVectorField ρ V₂) (hV : V₁ = V₂)
    (i : Fin A.card) (x : X) (a : Fin (n + 1)) :
    A.bCoeff V₁ hV₁ i a x = A.bCoeff V₂ hV₂ i a x := by
  subst hV
  rfl

/-- Additivity of the $\mathrm{b}$-frame coefficients on `chartOpen i`. -/
lemma bCoeff_add {V₁ V₂ : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV₁ : IsBVectorField ρ V₁) (hV₂ : IsBVectorField ρ V₂)
    {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) (a : Fin (n + 1)) :
    A.bCoeff (V₁ + V₂) (isBVectorField_add hV₁ hV₂) i a x =
      A.bCoeff V₁ hV₁ i a x + A.bCoeff V₂ hV₂ i a x := by
  have hEq : EqOn (fun y ↦ A.bCoeff (V₁ + V₂) (isBVectorField_add hV₁ hV₂) i a y)
      (fun y ↦ A.bCoeff V₁ hV₁ i a y + A.bCoeff V₂ hV₂ i a y)
      (A.chartOpen i ∩ {y | (𝓡∂ (n + 1)).IsInteriorPoint y}) := by
    intro y ⟨hy, hint⟩
    dsimp only
    have hsi : (A.bScale i (A.extChart i y) a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (A.bScale_pos_of_isInteriorPoint hy hint a).ne'
    apply mul_right_cancel₀ hsi
    rw [add_mul, A.bCoeff_mul_bScale_eq _ hy a, A.bCoeff_mul_bScale_eq hV₁ hy a,
      A.bCoeff_mul_bScale_eq hV₂ hy a]
    rfl
  exact eq_of_eqOn_closure (A.chartOpen_subset_closure_interior i hx)
    (A.bCoeff (V₁ + V₂) (isBVectorField_add hV₁ hV₂) i a).contMDiff.continuous.continuousAt
    ((A.bCoeff V₁ hV₁ i a).contMDiff.continuous.add
      (A.bCoeff V₂ hV₂ i a).contMDiff.continuous).continuousAt hEq

/-- $C^\infty(X; \mathbb{C})$-linearity of the $\mathrm{b}$-frame coefficients on `chartOpen i`. -/
lemma bCoeff_smul (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _} (hV : IsBVectorField ρ V)
    {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) (a : Fin (n + 1)) :
    A.bCoeff (f • V) (isBVectorField_smul f hV) i a x = f x * A.bCoeff V hV i a x := by
  have hEq : EqOn (fun y ↦ A.bCoeff (f • V) (isBVectorField_smul f hV) i a y)
      (fun y ↦ f y * A.bCoeff V hV i a y)
      (A.chartOpen i ∩ {y | (𝓡∂ (n + 1)).IsInteriorPoint y}) := by
    intro y ⟨hy, hint⟩
    dsimp only
    have hsi : (A.bScale i (A.extChart i y) a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (A.bScale_pos_of_isInteriorPoint hy hint a).ne'
    apply mul_right_cancel₀ hsi
    rw [mul_assoc, A.bCoeff_mul_bScale_eq _ hy a, A.bCoeff_mul_bScale_eq hV hy a]
    rfl
  exact eq_of_eqOn_closure (A.chartOpen_subset_closure_interior i hx)
    (A.bCoeff (f • V) (isBVectorField_smul f hV) i a).contMDiff.continuous.continuousAt
    (f.contMDiff.continuous.mul (A.bCoeff V hV i a).contMDiff.continuous).continuousAt hEq

end BFrameAndCoeffs

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
