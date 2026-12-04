module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalCommutator

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Semiclassical Boundary $\mathrm{b}$-Poisson Bracket

This module constructs the global smooth order-indexed semiclassical $\mathrm{b}$-Poisson bracket
`AdaptedAtlas.bPoissonBracket` on the compactified $\mathrm{b}$-cotangent bundle
`AdaptedAtlas.Phase` via the Sherman--Morrison desingularization of the radial compactification map
$\xi \mapsto \exp((1 - \|\xi\|^2)^{-1}) M_i(z)^{-1} \xi$, and proves the global commutator
Poisson-bracket identity `AdaptedAtlas.principalSymbol_comm`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.shermanD`: smooth Sherman--Morrison vector transform on
  $\mathbb{R}^{n+1}$ desingularizing the radial compactification derivative.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bPoissonBracket`: smooth order-indexed
  semiclassical $\mathrm{b}$-Poisson bracket on `A.Phase`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.principalSymbol_comm`: global commutator
  Poisson-bracket identity
  $i \, \sigma_{\mathrm{b}, h, m_1 + m_2 - 1}(h^{-1}[F_h, G_h]) =
  \{\sigma_{\mathrm{b}, h, m_1}(F), \sigma_{\mathrm{b}, h, m_2}(G)\}_{\mathrm{b}, h}$.
-/

@[expose] public section

open Set Topology Filter Matrix
open scoped Manifold ContDiff RealInnerProductSpace

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

local notation "𝓡c" => modelWithCornersEuclideanQuadrant

/-! ### Section 1: Sherman--Morrison Radial Desingularization -/

section ShermanMorrison

variable {n : ℕ}

/-- Smooth Sherman--Morrison vector transform
$D(\xi) y = y - \frac{2}{1 + \|\xi\|^4} \langle \xi, y \rangle \xi$, globally smooth on
$\mathbb{R}^{n+1} \times \mathbb{R}^{n+1}$ and inverting
$I + \frac{2}{(1 - \|\xi\|^2)^2} \xi \otimes \xi$ on the open unit ball $\|\xi\| < 1$. -/
noncomputable def shermanD (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  y - (2 / (1 + ‖ξ‖ ^ 4)) • (⟪ξ, y⟫ • ξ)

@[simp] lemma shermanD_zero (y : EuclideanSpace ℝ (Fin (n + 1))) :
    shermanD (0 : EuclideanSpace ℝ (Fin (n + 1))) y = y := by
  simp [shermanD]

/-- Inner product of $\xi$ with the Sherman--Morrison transform $D(\xi) y$. -/
lemma inner_shermanD (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪ξ, shermanD ξ y⟫ = ((1 - ‖ξ‖ ^ 2) ^ 2 / (1 + ‖ξ‖ ^ 4)) * ⟪ξ, y⟫ := by
  unfold shermanD
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hden : 1 + ‖ξ‖ ^ 4 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- On the open unit ball $\|\xi\| < 1$, $D(\xi)$ is a right inverse of
$I + \frac{2}{(1 - \|\xi\|^2)^2} \xi \otimes \xi$. -/
lemma shermanD_inv {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ‖ξ‖ < 1)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    shermanD ξ y + (2 / (1 - ‖ξ‖ ^ 2) ^ 2) • (⟪ξ, shermanD ξ y⟫ • ξ) = y := by
  have h1m : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have h1m2 : (1 - ‖ξ‖ ^ 2) ^ 2 ≠ 0 := by positivity
  have hden : 1 + ‖ξ‖ ^ 4 ≠ 0 := by positivity
  rw [inner_shermanD]
  unfold shermanD
  have hcoeff :
      (2 / (1 - ‖ξ‖ ^ 2) ^ 2) * (((1 - ‖ξ‖ ^ 2) ^ 2 / (1 + ‖ξ‖ ^ 4)) * ⟪ξ, y⟫) =
        (2 / (1 + ‖ξ‖ ^ 4)) * ⟪ξ, y⟫ := by
    field_simp [h1m2, hden]
  rw [smul_smul, smul_smul, hcoeff, sub_add_cancel]

/-- Global $C^\infty$ smoothness of the Sherman--Morrison transform
$(\xi, y) \mapsto D(\xi) y$. -/
lemma contDiff_shermanD :
    ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        shermanD p.1 p.2) := by
  have hnorm4 : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ‖p.1‖ ^ 4) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ‖p.1‖ ^ 4) = fun p ↦ (⟪p.1, p.1⟫) ^ 2 := by
      funext p
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    exact ((contDiff_inner (𝕜 := ℝ)).comp (contDiff_fst.prodMk contDiff_fst)).pow 2
  have hrat : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        2 / (1 + ‖p.1‖ ^ 4)) :=
    contDiff_const.div (contDiff_const.add hnorm4) fun p ↦ by positivity
  have hinner : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ⟪p.1, p.2⟫) :=
    (contDiff_inner (𝕜 := ℝ)).comp (contDiff_fst.prodMk contDiff_snd)
  exact contDiff_snd.sub (hrat.smul (hinner.smul contDiff_fst))

end ShermanMorrison

/-! ### Section 2: Chart-Local Bracket Operators and Smoothness -/

namespace AdaptedAtlas

section LocalBracket

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

private lemma contDiffOn_toLp_of_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {g : Fin (n + 1) → E → ℝ}
    (hg : ∀ b : Fin (n + 1), ContDiffOn ℝ ∞ (g b) s) :
    ContDiffOn ℝ ∞ (fun p ↦ WithLp.toLp 2 (fun b : Fin (n + 1) ↦ g b p)) s := by
  have heq : (fun p ↦ WithLp.toLp 2 (fun b : Fin (n + 1) ↦ g b p)) =
      fun p ↦ ∑ b : Fin (n + 1), g b p • EuclideanSpace.single b (1 : ℝ) := by
    funext p
    ext a
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [heq]
  exact ContDiffOn.sum fun b _ ↦ (hg b).smul contDiffOn_const

private lemma contDiffOn_cotFrameMat_local (i : Fin A.card) (b c : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ A.cotFrameMat i ((A.extChart i).symm z) b c) (A.box i) := by
  have h1 : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ, ℝ) ∞
      (fun z ↦ A.cotFrameMat i ((A.extChart i).symm z) b c) (A.box i) :=
    (A.cotFrameMat_contMDiffOn i b c).comp
      ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))
      (fun z hz ↦ A.mem_chartOpen_symm hz)
  exact h1.contDiffOn

private lemma contDiffOn_cotFrameMat_inv_local (i : Fin A.card) (b c : Fin (n + 1)) :
    ContDiffOn ℝ ∞
      (fun z ↦ (A.cotFrameMat i ((A.extChart i).symm z))⁻¹ b c) (A.box i) := by
  have h1 : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ, ℝ) ∞
      (fun z ↦ (A.cotFrameMat i ((A.extChart i).symm z))⁻¹ b c) (A.box i) :=
    (A.cotFrameMat_inv_contMDiffOn i b c).comp
      ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))
      (fun z hz ↦ A.mem_chartOpen_symm hz)
  exact h1.contDiffOn

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma contDiff_bScale (i : Fin A.card) (a : Fin (n + 1)) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ A.bScale i z a) := by
  cases hbi : A.isBdy i
  · have heq : (fun z ↦ A.bScale i z a) = fun _ ↦ (1 : ℝ) := by
      funext z; exact A.bScale_of_not_isBdy hbi z a
    rw [heq]; exact contDiff_const
  · refine Fin.cases ?_ ?_ a
    · have heq : (fun z ↦ A.bScale i z 0) = fun z ↦ z 0 := by
        funext z; exact A.bScale_zero_of_isBdy hbi z
      rw [heq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff
    · intro j
      have heq : (fun z ↦ A.bScale i z j.succ) = fun _ ↦ (1 : ℝ) := by
        funext z; exact A.bScale_succ i z j
      rw [heq]; exact contDiff_const

/-- The $a$-th column of the local cotangent-frame matrix $M_i(z)$ on `A.box i`. -/
noncomputable def frameVec (i : Fin A.card) (a : Fin (n + 1))
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun b : Fin (n + 1) ↦ A.cotFrameMat i ((A.extChart i).symm z) b a

/-- Coordinate $\mathrm{b}$-derivative of the local cotangent-frame matrix $M_i(z)$ along the
$a$-th $\mathrm{b}$-direction. -/
noncomputable def frameDerivMat (i : Fin A.card) (a : Fin (n + 1))
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun b c ↦
    A.bScale i z a *
      fderivWithin ℝ (fun z' ↦ A.cotFrameMat i ((A.extChart i).symm z') b c)
        (A.box i) z (EuclideanSpace.single a 1)

/-- Frame-connection shift vector $(E_a M_i)(z) M_i(z)^{-1} \xi$. -/
noncomputable def frameShiftVec (i : Fin A.card) (a : Fin (n + 1))
    (z ξ : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2
    (A.frameDerivMat i a z *ᵥ
      ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ)))

private lemma frameVec_contDiffOn (i : Fin A.card) (a : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (A.frameVec i a) (A.box i) :=
  contDiffOn_toLp_of_coord fun b ↦ A.contDiffOn_cotFrameMat_local i b a

private lemma frameDerivMat_contDiffOn (i : Fin A.card) (a b c : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ A.frameDerivMat i a z b c) (A.box i) := by
  have hcd := A.contDiffOn_cotFrameMat_local i b c
  have hfd : ContDiffOn ℝ ∞
      (fun z ↦ fderivWithin ℝ (fun z' ↦ A.cotFrameMat i ((A.extChart i).symm z') b c)
        (A.box i) z) (A.box i) :=
    hcd.fderivWithin (A.uniqueDiffOn_box i) (by simp)
  exact (A.contDiff_bScale i a).contDiffOn.mul (hfd.clm_apply contDiffOn_const)

private lemma frameShiftVec_contDiffOn (i : Fin A.card) (a : Fin (n + 1)) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        A.frameShiftVec i a p.1 p.2)
      (A.box i ×ˢ Metric.closedBall 0 1) := by
  refine contDiffOn_toLp_of_coord fun b ↦ ?_
  have heq : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      (A.frameDerivMat i a p.1 *ᵥ
        ((A.cotFrameMat i ((A.extChart i).symm p.1))⁻¹ *ᵥ (p.2 : Fin (n + 1) → ℝ))) b) =
      fun p ↦ ∑ c : Fin (n + 1), A.frameDerivMat i a p.1 b c *
        ∑ d : Fin (n + 1), (A.cotFrameMat i ((A.extChart i).symm p.1))⁻¹ c d * p.2 d := by
    funext p
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  have hfst : ContDiffOn ℝ ∞
      (Prod.fst : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → _)
      (A.box i ×ˢ Metric.closedBall 0 1) := contDiffOn_fst
  refine ContDiffOn.sum fun c _ ↦ ?_
  refine ((A.frameDerivMat_contDiffOn i a b c).comp hfst fun _ hp ↦ hp.1).mul ?_
  refine ContDiffOn.sum fun d _ ↦ ?_
  exact ((A.contDiffOn_cotFrameMat_inv_local i c d).comp hfst fun _ hp ↦ hp.1).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp contDiff_snd).contDiffOn

/-- Chart-local fiber-derivative factor of the desingularized $\mathrm{b}$-Poisson bracket. -/
noncomputable def bracketP (i : Fin A.card) (a : Fin (n + 1)) (m : ℝ)
    (f : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  ((2 * m / (1 + ‖p.2‖ ^ 4) * ⟪p.2, A.frameVec i a p.1⟫ : ℝ) : ℂ) *
      A.phaseLocalRep f i p +
    fderivWithin ℝ (A.phaseLocalRep f i) (A.box i ×ˢ Metric.closedBall 0 1) p
      (0, shermanD p.2 (A.frameVec i a p.1))

/-- Chart-local horizontal $\mathrm{b}$-derivative factor of the desingularized
$\mathrm{b}$-Poisson bracket. -/
noncomputable def bracketX (i : Fin A.card) (a : Fin (n + 1)) (m : ℝ)
    (f : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  ((2 * m / (1 + ‖p.2‖ ^ 4) * ⟪p.2, A.frameShiftVec i a p.1 p.2⟫ : ℝ) : ℂ) *
      A.phaseLocalRep f i p +
    (A.bScale i p.1 a : ℂ) *
      fderivWithin ℝ (A.phaseLocalRep f i) (A.box i ×ˢ Metric.closedBall 0 1) p
        (EuclideanSpace.single a 1, 0) +
    fderivWithin ℝ (A.phaseLocalRep f i) (A.box i ×ˢ Metric.closedBall 0 1) p
      (0, shermanD p.2 (A.frameShiftVec i a p.1 p.2))

/-- Chart-local representative of the desingularized semiclassical $\mathrm{b}$-Poisson bracket
on `A.box i ×ˢ closedBall 0 1`. -/
noncomputable def localBracketRep (i : Fin A.card) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  ∑ a : Fin (n + 1),
    (A.bracketP i a m₁ f p * A.bracketX i a m₂ g p -
      A.bracketX i a m₁ f p * A.bracketP i a m₂ g p)

private lemma contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun p ↦ (g p : ℂ)) s :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hg

private lemma contDiff_norm_pow_four_snd :
    ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ‖p.2‖ ^ 4) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖p.2‖ ^ 4) = fun p ↦ (⟪p.2, p.2⟫) ^ 2 := by
    funext p
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [heq]
  exact ((contDiff_inner (𝕜 := ℝ)).comp (contDiff_snd.prodMk contDiff_snd)).pow 2

private lemma bracketP_contDiffOn (i : Fin A.card) (a : Fin (n + 1)) (m : ℝ)
    (f : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContDiffOn ℝ ∞ (A.bracketP i a m f) (A.box i ×ˢ Metric.closedBall 0 1) := by
  have hf_cd : ContDiffOn ℝ ∞ (A.phaseLocalRep f i) (A.box i ×ˢ Metric.closedBall 0 1) :=
    A.phaseLocalRep_contDiffOn f.contMDiff i
  have hfd_cd : ContDiffOn ℝ ∞
      (fderivWithin ℝ (A.phaseLocalRep f i) (A.box i ×ˢ Metric.closedBall 0 1))
      (A.box i ×ˢ Metric.closedBall 0 1) :=
    hf_cd.fderivWithin (A.uniqueDiffOn_box_prod_closedBall i) (by simp)
  have hv_cd : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        A.frameVec i a p.1) (A.box i ×ˢ Metric.closedBall 0 1) :=
    (A.frameVec_contDiffOn i a).comp contDiffOn_fst fun _ hp ↦ hp.1
  have hrat : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        2 * m / (1 + ‖p.2‖ ^ 4)) (A.box i ×ˢ Metric.closedBall 0 1) :=
    (contDiff_const.div (contDiff_const.add contDiff_norm_pow_four_snd)
      fun p ↦ by positivity).contDiffOn
  have hinner : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ⟪p.2, A.frameVec i a p.1⟫) (A.box i ×ˢ Metric.closedBall 0 1) :=
    (contDiff_inner (𝕜 := ℝ)).comp_contDiffOn (contDiffOn_snd.prodMk hv_cd)
  have hsh : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ((0 : EuclideanSpace ℝ (Fin (n + 1))), shermanD p.2 (A.frameVec i a p.1)))
      (A.box i ×ˢ Metric.closedBall 0 1) :=
    contDiffOn_const.prodMk (contDiff_shermanD.comp_contDiffOn (contDiffOn_snd.prodMk hv_cd))
  exact ((contDiff_ofReal_comp (hrat.mul hinner)).mul hf_cd).add (hfd_cd.clm_apply hsh)

private lemma bracketX_contDiffOn (i : Fin A.card) (a : Fin (n + 1)) (m : ℝ)
    (f : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContDiffOn ℝ ∞ (A.bracketX i a m f) (A.box i ×ˢ Metric.closedBall 0 1) := by
  have hf_cd : ContDiffOn ℝ ∞ (A.phaseLocalRep f i) (A.box i ×ˢ Metric.closedBall 0 1) :=
    A.phaseLocalRep_contDiffOn f.contMDiff i
  have hfd_cd : ContDiffOn ℝ ∞
      (fderivWithin ℝ (A.phaseLocalRep f i) (A.box i ×ˢ Metric.closedBall 0 1))
      (A.box i ×ˢ Metric.closedBall 0 1) :=
    hf_cd.fderivWithin (A.uniqueDiffOn_box_prod_closedBall i) (by simp)
  have hw_cd : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        A.frameShiftVec i a p.1 p.2) (A.box i ×ˢ Metric.closedBall 0 1) :=
    A.frameShiftVec_contDiffOn i a
  have hrat : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        2 * m / (1 + ‖p.2‖ ^ 4)) (A.box i ×ˢ Metric.closedBall 0 1) :=
    (contDiff_const.div (contDiff_const.add contDiff_norm_pow_four_snd)
      fun p ↦ by positivity).contDiffOn
  have hinner : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ⟪p.2, A.frameShiftVec i a p.1 p.2⟫) (A.box i ×ˢ Metric.closedBall 0 1) :=
    (contDiff_inner (𝕜 := ℝ)).comp_contDiffOn (contDiffOn_snd.prodMk hw_cd)
  have hsh : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ((0 : EuclideanSpace ℝ (Fin (n + 1))), shermanD p.2 (A.frameShiftVec i a p.1 p.2)))
      (A.box i ×ˢ Metric.closedBall 0 1) :=
    contDiffOn_const.prodMk (contDiff_shermanD.comp_contDiffOn (contDiffOn_snd.prodMk hw_cd))
  have hbsc : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        (A.bScale i p.1 a : ℂ)) (A.box i ×ˢ Metric.closedBall 0 1) :=
    contDiff_ofReal_comp ((A.contDiff_bScale i a).comp contDiff_fst).contDiffOn
  exact (((contDiff_ofReal_comp (hrat.mul hinner)).mul hf_cd).add
    (hbsc.mul (hfd_cd.clm_apply contDiffOn_const))).add (hfd_cd.clm_apply hsh)

/-- Smoothness of the chart-local $\mathrm{b}$-Poisson bracket representative on
`A.box i ×ˢ Metric.closedBall 0 1`. -/
lemma localBracketRep_contDiffOn (i : Fin A.card) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContDiffOn ℝ ∞ (A.localBracketRep i m₁ m₂ f g) (A.box i ×ˢ Metric.closedBall 0 1) :=
  ContDiffOn.sum fun a _ ↦
    ((A.bracketP_contDiffOn i a m₁ f).mul (A.bracketX_contDiffOn i a m₂ g)).sub
      ((A.bracketX_contDiffOn i a m₁ f).mul (A.bracketP_contDiffOn i a m₂ g))

/-! ### Section 3: Smooth Partition-of-Unity Gluing and Global `bPoissonBracket` -/

/-- Smoothly cut off a chart-local phase-space function `H` by `(A.chi i)^2` and extend by `0`
globally to `A.Phase`. -/
noncomputable def chiSqPhaseFun (i : Fin A.card)
    (H : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (q : A.Phase) : ℂ :=
  @dite _ (q.base ∈ A.chartOpen i) (Classical.propDecidable _)
    (fun _ ↦ ((A.chi i q.base ^ 2 : ℝ) : ℂ) * H (A.extChart i q.base, q.fiberCoord i))
    (fun _ ↦ 0)

/-- Global $C^\infty$ smoothness on `A.Phase` of the `(A.chi i)^2`-weighted cutoff extension
`chiSqPhaseFun`. -/
lemma contMDiff_chiSqPhaseFun (i : Fin A.card)
    {H : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hH : ContDiffOn ℝ ∞ H (A.box i ×ˢ Metric.closedBall 0 1)) :
    ContMDiff (𝓡c (2 * n + 2)) 𝓘(ℝ, ℂ) ∞ (A.chiSqPhaseFun i H) := by
  refine A.contMDiff_phase_of_local fun j ↦ ?_
  let F_j : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ :=
    fun p ↦
      @dite _ ((A.extChart j).symm p.1 ∈ A.chartOpen i) (Classical.propDecidable _)
        (fun _ ↦ ((A.chi i ((A.extChart j).symm p.1) ^ 2 : ℝ) : ℂ) *
          H (A.extChart i ((A.extChart j).symm p.1),
            A.orthoRot i j ((A.extChart j).symm p.1) p.2))
        (fun _ ↦ 0)
  refine ⟨F_j, ?_, ?_⟩
  · rintro ⟨z, ξ⟩ ⟨hz, hξ⟩
    have hx_j : (A.extChart j).symm z ∈ A.chartOpen j := A.mem_chartOpen_symm hz
    have hcont_symm : ContinuousWithinAt (A.extChart j).symm (A.box j) z :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞)
        (A.center j)).continuousOn.mono (A.box_subset_target j)).continuousWithinAt hz
    by_cases hxi : (A.extChart j).symm z ∈ A.chartOpen i
    · let U : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        ((A.extChart j).symm ⁻¹' A.chartOpen i) ∩ A.box j
      have hU_nhds : U ∈ 𝓝[A.box j] z :=
        Filter.inter_mem
          (hcont_symm.preimage_mem_nhdsWithin ((A.isOpen_chartOpen i).mem_nhds hxi))
          self_mem_nhdsWithin
      have hUprod_nhds :
          U ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∈
            𝓝[A.box j ×ˢ Metric.closedBall 0 1] (z, ξ) := by
        rw [nhdsWithin_prod_eq]
        exact Filter.prod_mem_prod hU_nhds self_mem_nhdsWithin
      have hsymm_U : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (𝓡∂ (n + 1)) ∞
          (A.extChart j).symm U :=
        (contMDiffOn_extChartAt_symm (A.center j)).mono (inter_subset_right.trans
          (A.box_subset_target j))
      have htrans_cd : ContDiffOn ℝ ∞ (fun z' ↦ A.extChart i ((A.extChart j).symm z')) U := by
        have h1 : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
            (fun z' ↦ A.extChart i ((A.extChart j).symm z')) U := by
          rw [A.extChart_def i]
          exact (contMDiffOn_extChartAt (x := A.center i)).comp hsymm_U fun z' hz' ↦ by
            simpa [extChart_def] using hz'.1.1
        exact h1.contDiffOn
      have hchi_cd :
          ContDiffOn ℝ ∞ (fun z' ↦ (A.chi i ((A.extChart j).symm z') ^ 2 : ℝ)) U :=
        (((A.chi i).contMDiff.comp_contMDiffOn hsymm_U).contDiffOn).pow 2
      have hrot_cd : ContDiffOn ℝ ∞
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            A.orthoRot i j ((A.extChart j).symm p.1) p.2)
          (U ×ˢ Metric.closedBall 0 1) := by
        have heq : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            A.orthoRot i j ((A.extChart j).symm p.1) p.2) =
            fun p ↦ WithLp.toLp 2 (fun a : Fin (n + 1) ↦
              ∑ b : Fin (n + 1),
                ⟪A.orthoVec i ((A.extChart j).symm p.1) a,
                  A.orthoVec j ((A.extChart j).symm p.1) b⟫ * p.2 b) := by
          funext p; ext a; exact A.orthoRot_apply_coord i j _ p.2 a
        rw [heq]
        refine contDiffOn_toLp_of_coord fun a ↦ ContDiffOn.sum fun b _ ↦ ?_
        have hentry : ContDiffOn ℝ ∞
            (fun z' ↦ ⟪A.orthoVec i ((A.extChart j).symm z') a,
              A.orthoVec j ((A.extChart j).symm z') b⟫) U :=
          ((A.orthoRot_entry_contMDiffOn i j a b).comp hsymm_U fun z' hz' ↦
            ⟨hz'.1, A.mem_chartOpen_symm hz'.2⟩).contDiffOn
        have hfst_U : ContDiffOn ℝ ∞
            (Prod.fst : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → _)
            (U ×ˢ Metric.closedBall 0 1) := contDiffOn_fst
        exact (hentry.comp hfst_U fun _ hp ↦ hp.1).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp contDiff_snd).contDiffOn
      have hmaps : MapsTo
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            (A.extChart i ((A.extChart j).symm p.1),
              A.orthoRot i j ((A.extChart j).symm p.1) p.2))
          (U ×ˢ Metric.closedBall 0 1) (A.box i ×ˢ Metric.closedBall 0 1) := by
        rintro ⟨z', ξ'⟩ ⟨hz', hξ'⟩
        refine ⟨hz'.1.2, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right,
          A.norm_orthoRot hz'.1 (A.mem_chartOpen_symm hz'.2)]
        simpa [Metric.mem_closedBall, dist_zero_right] using hξ'
      have hfst_U : ContDiffOn ℝ ∞
          (Prod.fst : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → _)
          (U ×ˢ Metric.closedBall 0 1) := contDiffOn_fst
      have hG_cd : ContDiffOn ℝ ∞
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            ((A.chi i ((A.extChart j).symm p.1) ^ 2 : ℝ) : ℂ) *
              H (A.extChart i ((A.extChart j).symm p.1),
                A.orthoRot i j ((A.extChart j).symm p.1) p.2))
          (U ×ˢ Metric.closedBall 0 1) :=
        (contDiff_ofReal_comp (hchi_cd.comp hfst_U fun _ hp ↦ hp.1)).mul
          (hH.comp ((htrans_cd.comp hfst_U fun _ hp ↦ hp.1).prodMk hrot_cd) hmaps)
      have hEq : EqOn F_j
          (fun p ↦ ((A.chi i ((A.extChart j).symm p.1) ^ 2 : ℝ) : ℂ) *
            H (A.extChart i ((A.extChart j).symm p.1),
              A.orthoRot i j ((A.extChart j).symm p.1) p.2))
          (U ×ˢ Metric.closedBall 0 1) := by
        rintro ⟨z', ξ'⟩ ⟨hz', _⟩
        have hmem : (A.extChart j).symm z' ∈ A.chartOpen i := hz'.1
        dsimp only [F_j]
        simp only [hmem, ↓reduceDIte]
      have hzU : (z, ξ) ∈ U ×ˢ Metric.closedBall 0 1 := ⟨⟨hxi, hz⟩, hξ⟩
      exact ((hG_cd (z, ξ) hzU).congr hEq (hEq hzU)).mono_of_mem_nhdsWithin hUprod_nhds
    · have hnot : (A.extChart j).symm z ∉ tsupport (A.chi i) :=
        fun hmem ↦ hxi (A.tsupport_chi_subset i hmem)
      let V : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        ((A.extChart j).symm ⁻¹' (tsupport (A.chi i))ᶜ) ∩ A.box j
      have hV_nhds : V ∈ 𝓝[A.box j] z :=
        Filter.inter_mem
          (hcont_symm.preimage_mem_nhdsWithin
            ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot))
          self_mem_nhdsWithin
      have hVprod_nhds :
          V ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∈
            𝓝[A.box j ×ˢ Metric.closedBall 0 1] (z, ξ) := by
        rw [nhdsWithin_prod_eq]
        exact Filter.prod_mem_prod hV_nhds self_mem_nhdsWithin
      have hEq : EqOn F_j (fun _ ↦ (0 : ℂ)) (V ×ˢ Metric.closedBall 0 1) := by
        rintro ⟨z', ξ'⟩ ⟨hz', _⟩
        dsimp only [F_j]
        split_ifs with hmem
        · rw [image_eq_zero_of_notMem_tsupport hz'.1]
          simp
        · rfl
      have hzV : (z, ξ) ∈ V ×ˢ Metric.closedBall 0 1 := ⟨⟨hnot, hz⟩, hξ⟩
      exact (contDiffWithinAt_const.congr hEq (hEq hzV)).mono_of_mem_nhdsWithin hVprod_nhds
  · intro q hqj
    have hleft : (A.extChart j).symm (A.extChart j q.base) = q.base :=
      (A.extChart j).left_inv hqj.1
    dsimp only [chiSqPhaseFun, F_j]
    rw [hleft]
    split_ifs with hqi
    · congr 2
      have hrot : A.orthoRot i j q.base (q.fiberCoord j) = q.fiberCoord i := by
        have h1 : A.orthoFrame j q.base (q.fiberCoord j) =
            A.orthoFrame i q.base (q.fiberCoord i) := by
          rw [q.orthoFrame_fiberCoord hqj, q.orthoFrame_fiberCoord hqi]
        have h2 := congrArg (A.orthoFrameAdj i q.base) h1
        rw [A.orthoFrameAdj_orthoFrame hqi] at h2
        rw [← h2]
        ext a
        rw [A.orthoRot_apply_coord, A.orthoFrameAdj_apply, A.orthoFrame_apply, inner_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [real_inner_smul_right, mul_comm]
      rw [hrot]
    · rfl

/-- Bundled smooth map on `A.Phase` obtained by cutting off a chart-local smooth function `H`
by `(A.chi i)^2`. -/
noncomputable def chiSqPhaseMap (i : Fin A.card)
    (H : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (hH : ContDiffOn ℝ ∞ H (A.box i ×ˢ Metric.closedBall 0 1)) :
    C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨A.chiSqPhaseFun i H, A.contMDiff_chiSqPhaseFun i hH⟩

/-- Global smooth order-indexed semiclassical $\mathrm{b}$-Poisson bracket on `A.Phase`. -/
noncomputable def bPoissonBracket (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯ :=
  if m₁ < 0 ∨ m₂ < 0 ∨ m₁ + m₂ - 1 < 0 then 0
  else ∑ i : Fin A.card,
    A.chiSqPhaseMap i (A.localBracketRep i m₁ m₂ f g)
      (A.localBracketRep_contDiffOn i m₁ m₂ f g)

@[simp] lemma bPoissonBracket_of_neg_left {m₁ m₂ : ℝ} (hm₁ : m₁ < 0)
    (f g : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    A.bPoissonBracket m₁ m₂ f g = 0 := by
  unfold bPoissonBracket
  simp [hm₁]

@[simp] lemma bPoissonBracket_of_neg_right {m₁ m₂ : ℝ} (hm₂ : m₂ < 0)
    (f g : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    A.bPoissonBracket m₁ m₂ f g = 0 := by
  unfold bPoissonBracket
  simp [hm₂]

/-- The semiclassical $\mathrm{b}$-Poisson bracket vanishes whenever $m_1 + m_2 - 1 < 0$. -/
@[simp] lemma bPoissonBracket_of_neg_sub {m₁ m₂ : ℝ} (hsum : m₁ + m₂ - 1 < 0)
    (f g : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    A.bPoissonBracket m₁ m₂ f g = 0 := by
  unfold bPoissonBracket
  simp [hsum]

/-- Pointwise partition-of-unity formula for `bPoissonBracket` in the nondegenerate order range
$m_1 \ge 0$, $m_2 \ge 0$, $m_1 + m_2 - 1 \ge 0$. -/
lemma bPoissonBracket_apply_of_nonneg {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hsum : 0 ≤ m₁ + m₂ - 1)
    (f g : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) (q : A.Phase) :
    A.bPoissonBracket m₁ m₂ f g q =
      ∑ i : Fin A.card, A.chiSqPhaseFun i (A.localBracketRep i m₁ m₂ f g) q := by
  unfold bPoissonBracket
  have hcond : ¬(m₁ < 0 ∨ m₂ < 0 ∨ m₁ + m₂ - 1 < 0) := by
    rintro (h | h | h) <;> linarith
  simp only [hcond, ↓reduceIte, ContMDiffMap.coe_sum, Finset.sum_apply]
  rfl

/-! ### Section 4: Interior Chain Rules and Global Commutator Identity -/

private lemma hasDerivAt_inv_one_sub_norm_sq {ξ v : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ‖ξ‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - ‖ξ + t • v‖ ^ 2)⁻¹)
      (2 * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add ξ
    simpa only [one_smul] using h1
  have hnorm : HasDerivAt (fun t : ℝ ↦ ‖ξ + t • v‖ ^ 2) (2 * ⟪ξ, v⟫) 0 := by
    have heq : (fun t : ℝ ↦ ‖ξ + t • v‖ ^ 2) =
        fun t ↦ ⟪ξ + t • v, ξ + t • v⟫ := by
      funext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    have h1 := hγ.inner ℝ hγ
    simp only [zero_smul, add_zero] at h1
    have h2 : ⟪ξ, v⟫ + ⟪v, ξ⟫ = 2 * ⟪ξ, v⟫ := by
      rw [real_inner_comm v ξ, two_mul]
    have h3 : ⟪v, ξ⟫ + ⟪ξ, v⟫ = 2 * ⟪ξ, v⟫ := by
      rw [real_inner_comm v ξ, two_mul]
    simpa only [h2, h3] using h1
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - ‖ξ + t • v‖ ^ 2) (-(2 * ⟪ξ, v⟫)) 0 :=
    hnorm.const_sub (1 : ℝ)
  have h1m : 1 - ‖ξ + (0 : ℝ) • v‖ ^ 2 ≠ 0 := by
    simp only [zero_smul, add_zero]
    nlinarith [norm_nonneg ξ]
  have hinv := hsub.inv h1m
  simp only [zero_smul, add_zero, neg_neg] at hinv
  exact hinv

private lemma hasDerivAt_exp_radial (c : ℝ) {ξ v : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ‖ξ‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * (1 - ‖ξ + t • v‖ ^ 2)⁻¹))
      (Real.exp (c / (1 - ‖ξ‖ ^ 2)) * (2 * c * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2)) 0 := by
  have h1 := ((hasDerivAt_inv_one_sub_norm_sq (v := v) hξ).const_mul c).exp
  simp only [zero_smul, add_zero, div_eq_mul_inv] at h1 ⊢
  convert h1 using 1
  ring

private lemma phaseLocalRep_principalSymbol_eq [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    {i : Fin A.card} {z ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ A.box i) (hξ : ‖ξ‖ < 1) :
    A.phaseLocalRep (A.principalSymbol m F) i (z, ξ) =
      (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        A.localFullSymbol i m F z
          (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) •
            WithLp.toLp 2
              ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ
                (ξ : Fin (n + 1) → ℝ))) := by
  let x : X := (A.extChart i).symm z
  have hx : x ∈ A.chartOpen i := A.mem_chartOpen_symm hz
  let q : A.Phase := A.mkOrtho i x hx ξ hξ.le
  have hq_norm : ‖q.fiber‖ = ‖ξ‖ := by
    simp only [q, mkOrtho_fiber, A.norm_orthoFrame hx]
  have hq_lt : ‖q.fiber‖ < 1 := by rwa [hq_norm]
  have hq_open : q.base ∈ A.chartOpen i := by simpa [q] using hx
  have hrz : A.extChart i q.base = z := by
    simpa [q, x] using (A.extChart i).right_inv (A.box_subset_target i hz)
  have hrm : A.radialWeight m q = Real.exp (-m / (1 - ‖ξ‖ ^ 2)) := by
    by_cases hm_pos : 0 < m
    · rw [A.radialWeight_eq_exp hm_pos hq_lt, hq_norm]
    · have hm0 : m = 0 := le_antisymm (not_lt.mp hm_pos) hm
      subst hm0; simp
  have hr1 : (A.radialWeight 1 q)⁻¹ = Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) := by
    rw [A.radialWeight_eq_exp zero_lt_one hq_lt, hq_norm, ← Real.exp_neg]
    congr 1; ring
  rw [A.phaseLocalRep_eq _ hz hξ.le]
  change A.principalSymbol m F q = _
  rw [A.principalSymbol_eq_radialWeight_mul_localFullSymbol hρ hm F hq_open hq_lt,
    hrm, hr1, hrz]
  simp only [q, bCotCoord_mkOrtho, x]

private lemma sherman_deriv_identity [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    {i : Fin A.card} {z ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz_nhds : A.box i ∈ 𝓝 z) (hξ : ‖ξ‖ < 1)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    let η : EuclideanSpace ℝ (Fin (n + 1)) :=
      Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) •
        WithLp.toLp 2
          ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ))
    let w : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2
        ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ (y : Fin (n + 1) → ℝ))
    ((2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ : ℝ) : ℂ) *
        A.phaseLocalRep (A.principalSymbol m F) i (z, ξ) +
      fderivWithin ℝ (A.phaseLocalRep (A.principalSymbol m F) i)
        (A.box i ×ˢ Metric.closedBall 0 1) (z, ξ) (0, shermanD ξ y) =
      (Real.exp (-(m - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η w := by
  intro η w
  have hz : z ∈ A.box i := mem_of_mem_nhds hz_nhds
  let v : EuclideanSpace ℝ (Fin (n + 1)) := shermanD ξ y
  let f_i := A.phaseLocalRep (A.principalSymbol m F) i
  let D_i := A.box i ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hD_nhds : D_i ∈ 𝓝 (z, ξ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hz_nhds
      (Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hξ))
  have hf_diff : DifferentiableAt ℝ f_i (z, ξ) :=
    ((A.phaseLocalRep_contDiffOn (A.principalSymbol m F).contMDiff i).differentiableOn
      (by simp) (z, ξ) ⟨hz, by simpa [Metric.mem_closedBall, dist_zero_right] using hξ.le⟩
      ).differentiableAt hD_nhds
  have hγ : HasDerivAt (fun t : ℝ ↦ (z, ξ + t • v)) (0, v) 0 := by
    have hv : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add ξ
    exact (hasDerivAt_const (0 : ℝ) z).prodMk hv
  have hLHS_deriv : HasDerivAt (fun t : ℝ ↦ f_i (z, ξ + t • v))
      (fderivWithin ℝ f_i D_i (z, ξ) (0, v)) 0 := by
    rw [fderivWithin_of_mem_nhds hD_nhds]
    have hf0 : HasFDerivAt f_i (fderiv ℝ f_i (z, ξ)) (z, ξ + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf_diff.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hγ
  let M_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (A.cotFrameMat i ((A.extChart i).symm z))⁻¹
  let L_inv : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 (M_inv *ᵥ (u : Fin (n + 1) → ℝ))
        map_add' := fun u₁ u₂ ↦ by ext b; simp [Matrix.mulVec_add]
        map_smul' := fun r u ↦ by ext b; simp [Matrix.mulVec_smul] }
  let Φ : ℝ → ℂ := fun t ↦
    (Real.exp (-m * (1 - ‖ξ + t • v‖ ^ 2)⁻¹) : ℂ) *
      A.localFullSymbol i m F z
        (Real.exp ((1 - ‖ξ + t • v‖ ^ 2)⁻¹) • L_inv (ξ + t • v))
  have hev : (fun t : ℝ ↦ f_i (z, ξ + t • v)) =ᶠ[𝓝 0] Φ := by
    have hball : ∀ᶠ t : ℝ in 𝓝 0, ‖ξ + t • v‖ < 1 := by
      have hcont : Continuous (fun t : ℝ ↦ ‖ξ + t • v‖) :=
        (continuous_const.add (continuous_id.smul continuous_const)).norm
      exact (isOpen_Iio.preimage hcont).mem_nhds (by simpa using hξ)
    filter_upwards [hball] with t ht
    simpa [f_i, Φ, L_inv, M_inv, div_eq_mul_inv] using
      A.phaseLocalRep_principalSymbol_eq hρ hm F hz ht
  have hW_deriv :
      HasDerivAt (fun t : ℝ ↦ (Real.exp (-m * (1 - ‖ξ + t • v‖ ^ 2)⁻¹) : ℂ))
      ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) *
        (2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) : ℝ) : ℂ) 0 :=
    (hasDerivAt_exp_radial (-m) hξ).ofReal_comp
  have hη_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.exp ((1 - ‖ξ + t • v‖ ^ 2)⁻¹) • L_inv (ξ + t • v))
      (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • w) 0 := by
    have h1 := hasDerivAt_exp_radial (1 : ℝ) (v := v) hξ
    have h1' : HasDerivAt (fun t : ℝ ↦ Real.exp ((1 - ‖ξ + t • v‖ ^ 2)⁻¹))
        (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) * (2 * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2)) 0 := by
      simpa only [one_mul, mul_one, one_div] using h1
    have h2 : HasDerivAt (fun t : ℝ ↦ L_inv (ξ + t • v)) (L_inv v) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add ξ
      exact L_inv.hasFDerivAt.comp_hasDerivAt 0 hlin
    have hsm := h1'.fun_smul h2
    simp only [zero_smul, add_zero] at hsm
    have hvec :
        Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • L_inv v +
          (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) *
            (2 * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2)) • L_inv ξ =
        Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • w := by
      rw [mul_smul, ← smul_add, ← map_smul, ← map_add]
      congr 1
      change L_inv (v + (2 * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) • ξ) = L_inv y
      congr 1
      have hinv := shermanD_inv hξ y
      have hsc : (2 * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) • ξ =
          (2 / (1 - ‖ξ‖ ^ 2) ^ 2) • (⟪ξ, v⟫ • ξ) := by
        rw [smul_smul]; congr 1; ring
      rw [hsc]
      exact hinv
    rwa [hvec] at hsm
  have ha_diff : DifferentiableAt ℝ (fun η' ↦ A.localFullSymbol i m F z η') η :=
    ((A.localFullSymbol_contDiffOn hρ i m F).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ ↦ ⟨hz, trivial⟩)
      ).differentiableOn (by simp) η trivial |>.differentiableAt Filter.univ_mem
  have ha_deriv : HasDerivAt
      (fun t : ℝ ↦ A.localFullSymbol i m F z
        (Real.exp ((1 - ‖ξ + t • v‖ ^ 2)⁻¹) • L_inv (ξ + t • v)))
      (fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
        (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • w)) 0 := by
    have hη0 : Real.exp ((1 - ‖ξ + (0 : ℝ) • v‖ ^ 2)⁻¹) • L_inv (ξ + (0 : ℝ) • v) = η := by
      simp [η, L_inv, M_inv]
    have ha0 : HasFDerivAt (fun η' ↦ A.localFullSymbol i m F z η')
        (fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η)
        (Real.exp ((1 - ‖ξ + (0 : ℝ) • v‖ ^ 2)⁻¹) • L_inv (ξ + (0 : ℝ) • v)) := by
      rw [hη0]; exact ha_diff.hasFDerivAt
    exact ha0.comp_hasDerivAt 0 hη_deriv
  have hΦ_deriv := hW_deriv.mul ha_deriv
  have huniq : fderivWithin ℝ f_i D_i (z, ξ) (0, v) =
      ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) *
          (2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) : ℝ) : ℂ) *
        A.localFullSymbol i m F z η +
      (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
          (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • w) := by
    have h0 : HasDerivAt Φ (fderivWithin ℝ f_i D_i (z, ξ) (0, v)) 0 :=
      hLHS_deriv.congr_of_eventuallyEq hev.symm
    have heq := h0.unique hΦ_deriv
    simpa [η, L_inv, M_inv, div_eq_mul_inv] using heq
  rw [huniq, A.phaseLocalRep_principalSymbol_eq hρ hm F hz hξ, map_smul,
    Complex.real_smul]
  have hcancel :
      2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ +
        2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2 = 0 := by
    have h1m : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    have h1m2 : (1 - ‖ξ‖ ^ 2) ^ 2 ≠ 0 := by positivity
    have hden : 1 + ‖ξ‖ ^ 4 ≠ 0 := by positivity
    dsimp only [v]
    rw [inner_shermanD]
    field_simp [h1m2, hden]
    ring
  have hterm1 :
      ((2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ : ℝ) : ℂ) *
          ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) * A.localFullSymbol i m F z η) +
        ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) *
          (2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) : ℝ) : ℂ) *
          A.localFullSymbol i m F z η = 0 := by
    have hsum :
        ((2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ : ℝ) : ℂ) *
          (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) +
        ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) *
          (2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
      have hfac :
          2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ * Real.exp (-m / (1 - ‖ξ‖ ^ 2)) +
            Real.exp (-m / (1 - ‖ξ‖ ^ 2)) * (2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) =
          Real.exp (-m / (1 - ‖ξ‖ ^ 2)) *
            (2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ +
              2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) := by
        ring
      rw [hfac, hcancel, mul_zero, Complex.ofReal_zero]
    calc _ = (((2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ : ℝ) : ℂ) *
              (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) +
            ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) *
              (2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) : ℝ) : ℂ)) *
            A.localFullSymbol i m F z η := by ring
      _ = 0 := by rw [hsum, zero_mul]
  have hexp :
      (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) * (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) : ℂ) =
        (Real.exp (-(m - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  calc _ = (((2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, y⟫ : ℝ) : ℂ) *
              ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) * A.localFullSymbol i m F z η) +
            ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) *
              (2 * (-m) * ⟪ξ, v⟫ / (1 - ‖ξ‖ ^ 2) ^ 2) : ℝ) : ℂ) *
              A.localFullSymbol i m F z η) +
            ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
              (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) : ℂ)) *
              fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η w := by ring
    _ = _ := by rw [hterm1, zero_add, hexp]

private lemma bracketP_principalSymbol [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    {i : Fin A.card} (a : Fin (n + 1)) {z ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz_nhds : A.box i ∈ 𝓝 z) (hξ : ‖ξ‖ < 1) :
    let η : EuclideanSpace ℝ (Fin (n + 1)) :=
      Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) •
        WithLp.toLp 2
          ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ))
    A.bracketP i a m (A.principalSymbol m F) (z, ξ) =
      (Real.exp (-(m - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        dEta a (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η) := by
  intro η
  have hz : z ∈ A.box i := mem_of_mem_nhds hz_nhds
  have hdet : IsUnit (A.cotFrameMat i ((A.extChart i).symm z)).det :=
    isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero (A.mem_chartOpen_symm hz))
  have hw : WithLp.toLp 2
      ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ
        (A.frameVec i a z : Fin (n + 1) → ℝ)) = EuclideanSpace.single a (1 : ℝ) := by
    ext c
    have hmul : (A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *
        A.cotFrameMat i ((A.extChart i).symm z) = 1 :=
      Matrix.nonsing_inv_mul _ hdet
    have hent := congrFun (congrFun hmul c) a
    simpa [frameVec, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply, eq_comm] using hent
  rw [dEta_def]
  simpa [bracketP, hw] using
    A.sherman_deriv_identity hρ hm F hz_nhds hξ (A.frameVec i a z)

private lemma bracketX_principalSymbol [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {m : ℝ} (hm : 0 ≤ m)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    {i : Fin A.card} (a : Fin (n + 1)) {z ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz_nhds : A.box i ∈ 𝓝 z) (hξ : ‖ξ‖ < 1) :
    let η : EuclideanSpace ℝ (Fin (n + 1)) :=
      Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) •
        WithLp.toLp 2
          ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ))
    A.bracketX i a m (A.principalSymbol m F) (z, ξ) =
      (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        A.bDeriv i a (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η) := by
  intro η
  have hz : z ∈ A.box i := mem_of_mem_nhds hz_nhds
  let e_a : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single a 1
  let f_i := A.phaseLocalRep (A.principalSymbol m F) i
  let D_i := A.box i ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hD_nhds : D_i ∈ 𝓝 (z, ξ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hz_nhds
      (Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hξ))
  have hf_diff : DifferentiableAt ℝ f_i (z, ξ) :=
    ((A.phaseLocalRep_contDiffOn (A.principalSymbol m F).contMDiff i).differentiableOn
      (by simp) (z, ξ) ⟨hz, by simpa [Metric.mem_closedBall, dist_zero_right] using hξ.le⟩
      ).differentiableAt hD_nhds
  let α : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ z + t • e_a
  have hα0 : α 0 = z := by simp [α]
  have hα : HasDerivAt α e_a 0 := by
    simpa only [α, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e_a).const_add z
  have hα_mem : ∀ᶠ t : ℝ in 𝓝 0, α t ∈ A.box i :=
    (hα.continuousAt).preimage_mem_nhds (by simpa [α] using hz_nhds)
  let M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun z' ↦ A.cotFrameMat i ((A.extChart i).symm z')
  let v_inv : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z' ↦ WithLp.toLp 2 ((M z')⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ))
  have hM_diff : ∀ b c : Fin (n + 1), DifferentiableAt ℝ (fun z' ↦ M z' b c) z := fun b c ↦
    ((A.contDiffOn_cotFrameMat_local i b c).differentiableOn (by simp) z hz).differentiableAt
      hz_nhds
  have hMinv_diff : ∀ b c : Fin (n + 1), DifferentiableAt ℝ (fun z' ↦ (M z')⁻¹ b c) z :=
    fun b c ↦
      ((A.contDiffOn_cotFrameMat_inv_local i b c).differentiableOn (by simp) z hz
        ).differentiableAt hz_nhds
  have hv_cd : ContDiffOn ℝ ∞ v_inv (A.box i) := by
    refine contDiffOn_toLp_of_coord fun c ↦ ?_
    have heq : (fun z' ↦ ((M z')⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ)) c) =
        fun z' ↦ ∑ d : Fin (n + 1), (M z')⁻¹ c d * ξ d := by
      funext z'; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiffOn.sum fun d _ ↦
      (A.contDiffOn_cotFrameMat_inv_local i c d).mul contDiffOn_const
  have hv_diff : DifferentiableAt ℝ v_inv z :=
    (hv_cd.differentiableOn (by simp) z hz).differentiableAt hz_nhds
  let v' : EuclideanSpace ℝ (Fin (n + 1)) := fderiv ℝ v_inv z e_a
  have hv_deriv : HasDerivAt (fun t : ℝ ↦ v_inv (α t)) v' 0 := by
    have hv0 : HasFDerivAt v_inv (fderiv ℝ v_inv z) (α 0) := by
      rw [hα0]; exact hv_diff.hasFDerivAt
    exact hv0.comp_hasDerivAt 0 hα
  have hv'_eq : A.bScale i z a • v' =
      -WithLp.toLp 2 ((M z)⁻¹ *ᵥ (A.frameShiftVec i a z ξ : Fin (n + 1) → ℝ)) := by
    have hprod_eq : ∀ b : Fin (n + 1),
        (fun t : ℝ ↦ ∑ c : Fin (n + 1), M (α t) b c * v_inv (α t) c) =ᶠ[𝓝 0]
          fun _ ↦ ξ b := by
      intro b
      filter_upwards [hα_mem] with t ht
      have hdet : IsUnit (M (α t)).det :=
        isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero (A.mem_chartOpen_symm ht))
      have h1 : M (α t) *ᵥ ((M (α t))⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ)) = ξ := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      simpa [v_inv, Matrix.mulVec, dotProduct] using congrFun h1 b
    have hrow : ∀ b : Fin (n + 1),
        (A.frameShiftVec i a z ξ) b +
          (M z *ᵥ ((A.bScale i z a • v') : Fin (n + 1) → ℝ)) b = 0 := by
      intro b
      have hsum_d : HasDerivAt
          (fun t : ℝ ↦ ∑ c : Fin (n + 1), M (α t) b c * v_inv (α t) c)
          (∑ c : Fin (n + 1),
            (fderiv ℝ (fun z' ↦ M z' b c) z e_a * v_inv z c + M z b c * v' c)) 0 := by
        have hterm : ∀ c : Fin (n + 1), HasDerivAt (fun t : ℝ ↦ M (α t) b c * v_inv (α t) c)
            (fderiv ℝ (fun z' ↦ M z' b c) z e_a * v_inv z c + M z b c * v' c) 0 := by
          intro c
          have hm_d : HasDerivAt (fun t : ℝ ↦ M (α t) b c)
              (fderiv ℝ (fun z' ↦ M z' b c) z e_a) 0 := by
            have hm0 : HasFDerivAt (fun z' ↦ M z' b c)
                (fderiv ℝ (fun z' ↦ M z' b c) z) (α 0) := by
              rw [hα0]; exact (hM_diff b c).hasFDerivAt
            exact hm0.comp_hasDerivAt 0 hα
          have hv_c : HasDerivAt (fun t : ℝ ↦ v_inv (α t) c) (v' c) 0 :=
            (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp_hasDerivAt 0 hv_deriv
          simpa only [hα0] using hm_d.fun_mul hv_c
        simpa using HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ hterm c
      have hzero : ∑ c : Fin (n + 1),
          (fderiv ℝ (fun z' ↦ M z' b c) z e_a * v_inv z c + M z b c * v' c) = 0 :=
        (hsum_d.congr_of_eventuallyEq (hprod_eq b).symm).unique
          (hasDerivAt_const (0 : ℝ) (ξ b))
      have hsc : A.bScale i z a * ∑ c : Fin (n + 1),
          (fderiv ℝ (fun z' ↦ M z' b c) z e_a * v_inv z c + M z b c * v' c) = 0 := by
        rw [hzero, mul_zero]
      rw [Finset.mul_sum] at hsc
      have hsplit : (A.frameShiftVec i a z ξ) b +
          (M z *ᵥ ((A.bScale i z a • v') : Fin (n + 1) → ℝ)) b =
          ∑ c : Fin (n + 1), A.bScale i z a *
            (fderiv ℝ (fun z' ↦ M z' b c) z e_a * v_inv z c + M z b c * v' c) := by
        simp only [frameShiftVec, frameDerivMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [fderivWithin_of_mem_nhds hz_nhds]
        dsimp only [M, v_inv, e_a]
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsplit, hsc]
    have hdet : IsUnit (M z).det :=
      isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero (A.mem_chartOpen_symm hz))
    have hvec0 : M z *ᵥ ((A.bScale i z a • v') : Fin (n + 1) → ℝ) =
        -(A.frameShiftVec i a z ξ : Fin (n + 1) → ℝ) := by
      funext b; simp only [Pi.neg_apply]; linarith [hrow b]
    ext c
    have hmul := congrFun (congrArg ((M z)⁻¹ *ᵥ ·) hvec0) c
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
    exact hmul
  have hLHS_deriv : HasDerivAt (fun t : ℝ ↦ f_i (α t, ξ))
      (fderivWithin ℝ f_i D_i (z, ξ) (e_a, 0)) 0 := by
    rw [fderivWithin_of_mem_nhds hD_nhds]
    have hf0 : HasFDerivAt f_i (fderiv ℝ f_i (z, ξ)) (α 0, ξ) := by
      rw [hα0]; exact hf_diff.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 (hα.prodMk (hasDerivAt_const (0 : ℝ) ξ))
  let Ψ : ℝ → ℂ := fun t ↦
    (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
      A.localFullSymbol i m F (α t) (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v_inv (α t))
  have hev : (fun t : ℝ ↦ f_i (α t, ξ)) =ᶠ[𝓝 0] Ψ := by
    filter_upwards [hα_mem] with t ht
    exact A.phaseLocalRep_principalSymbol_eq hρ hm F ht hξ
  have ha_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        A.localFullSymbol i m F p.1 p.2) (z, η) :=
    ((A.localFullSymbol_contDiffOn hρ i m F).differentiableOn (by simp) (z, η)
      ⟨hz, trivial⟩).differentiableAt
      (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hz_nhds Filter.univ_mem)
  have hpair_deriv : HasDerivAt
      (fun t : ℝ ↦ (α t, Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v_inv (α t)))
      (e_a, Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v') 0 :=
    hα.prodMk (hv_deriv.const_smul (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹)))
  have hΨ_deriv : HasDerivAt Ψ
      ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        fderiv ℝ (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η)
          (e_a, Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v')) 0 := by
    have hpair0 : (α 0, Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v_inv (α 0)) = (z, η) := by
      simp [α, η, v_inv, M]
    have ha0 : HasFDerivAt (fun p ↦ A.localFullSymbol i m F p.1 p.2)
        (fderiv ℝ (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η))
        (α 0, Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v_inv (α 0)) := by
      rw [hpair0]; exact ha_diff.hasFDerivAt
    have hcomp := ha0.comp_hasDerivAt 0 hpair_deriv
    exact hcomp.const_mul (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ)
  have hfd_eq : fderivWithin ℝ f_i D_i (z, ξ) (e_a, 0) =
      (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        (fderiv ℝ (fun u ↦ A.localFullSymbol i m F u η) z e_a +
          fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
            (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v')) := by
    have huniq := (hLHS_deriv.congr_of_eventuallyEq hev.symm).unique hΨ_deriv
    have hsplit_pair :
        (e_a, Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v') =
          (e_a, (0 : EuclideanSpace ℝ (Fin (n + 1)))) +
            ((0 : EuclideanSpace ℝ (Fin (n + 1))),
              Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v') := by
      ext <;> simp
    have h1 : fderiv ℝ (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η) (e_a, 0) =
        fderiv ℝ (fun u ↦ A.localFullSymbol i m F u η) z e_a := by
      have hcomp := ha_diff.hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const η z))
      have hval := congrArg (fun L ↦ L e_a) hcomp.fderiv.symm
      exact hval
    have h2 : fderiv ℝ (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η)
          (0, Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v') =
        fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
          (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v') := by
      have hcomp := ha_diff.hasFDerivAt.comp η
        ((hasFDerivAt_const z η).prodMk (hasFDerivAt_id (𝕜 := ℝ) η))
      have hval := congrArg (fun L ↦ L (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v')) hcomp.fderiv.symm
      exact hval
    rw [huniq, hsplit_pair, map_add, h1, h2]
  have hsh := A.sherman_deriv_identity hρ hm F hz_nhds hξ (A.frameShiftVec i a z ξ)
  dsimp only at hsh
  have hbsc_eq : (A.bScale i z a : ℂ) *
      fderivWithin ℝ f_i D_i (z, ξ) (e_a, 0) =
      (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        A.bDeriv i a (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η) -
      (Real.exp (-(m - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
          (WithLp.toLp 2 ((M z)⁻¹ *ᵥ (A.frameShiftVec i a z ξ : Fin (n + 1) → ℝ))) := by
    rw [hfd_eq]
    have hbd : (A.bScale i z a : ℂ) *
        fderiv ℝ (fun u ↦ A.localFullSymbol i m F u η) z e_a =
        A.bDeriv i a (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η) := by
      rw [A.bDeriv_def, fderivWithin_of_mem_nhds hz_nhds]
    have hsec : (A.bScale i z a : ℂ) *
        fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
          (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v') =
        -(Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) : ℂ) *
          fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
            (WithLp.toLp 2 ((M z)⁻¹ *ᵥ (A.frameShiftVec i a z ξ : Fin (n + 1) → ℝ))) := by
      rw [← Complex.real_smul, ← map_smul, smul_comm, hv'_eq, smul_neg, map_neg, map_smul,
        Complex.real_smul, neg_mul]
    have hexp :
        (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) * (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) : ℂ) =
          (Real.exp (-(m - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    calc (A.bScale i z a : ℂ) *
          ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
            (fderiv ℝ (fun u ↦ A.localFullSymbol i m F u η) z e_a +
              fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
                (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v')))
        = (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
            ((A.bScale i z a : ℂ) * fderiv ℝ (fun u ↦ A.localFullSymbol i m F u η) z e_a +
              (A.bScale i z a : ℂ) * fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
                (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) • v')) := by ring
      _ = (Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
            A.bDeriv i a (fun p ↦ A.localFullSymbol i m F p.1 p.2) (z, η) -
          ((Real.exp (-m / (1 - ‖ξ‖ ^ 2)) : ℂ) *
            (Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) : ℂ)) *
            fderiv ℝ (fun η' ↦ A.localFullSymbol i m F z η') η
              (WithLp.toLp 2
                ((M z)⁻¹ *ᵥ (A.frameShiftVec i a z ξ : Fin (n + 1) → ℝ))) := by
            rw [hbd, hsec]; ring
      _ = _ := by rw [hexp]
  unfold bracketX
  calc ((2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, A.frameShiftVec i a z ξ⟫ : ℝ) : ℂ) *
          f_i (z, ξ) +
        (A.bScale i z a : ℂ) * fderivWithin ℝ f_i D_i (z, ξ) (e_a, 0) +
        fderivWithin ℝ f_i D_i (z, ξ) (0, shermanD ξ (A.frameShiftVec i a z ξ))
      = (((2 * m / (1 + ‖ξ‖ ^ 4) * ⟪ξ, A.frameShiftVec i a z ξ⟫ : ℝ) : ℂ) *
            f_i (z, ξ) +
          fderivWithin ℝ f_i D_i (z, ξ) (0, shermanD ξ (A.frameShiftVec i a z ξ))) +
        (A.bScale i z a : ℂ) * fderivWithin ℝ f_i D_i (z, ξ) (e_a, 0) := by ring
    _ = _ := by rw [hsh, hbsc_eq]; ring

private lemma localBracketRep_principalSymbol [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hsum : 0 ≤ m₁ + m₂ - 1)
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂)
    {i : Fin A.card} {q : A.Phase}
    (hqi : q.base ∈ A.chartOpen i) (hint : (𝓡∂ (n + 1)).IsInteriorPoint q.base)
    (hq_lt : ‖q.fiber‖ < 1) :
    A.localBracketRep i m₁ m₂ (A.principalSymbol m₁ F) (A.principalSymbol m₂ G)
        (A.extChart i q.base, q.fiberCoord i) =
      Complex.I * A.principalSymbol (m₁ + m₂ - 1)
        (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) q := by
  let z : EuclideanSpace ℝ (Fin (n + 1)) := A.extChart i q.base
  let ξ : EuclideanSpace ℝ (Fin (n + 1)) := q.fiberCoord i
  have hz_nhds : A.box i ∈ 𝓝 z := A.box_mem_nhds_of_isInteriorPoint hqi hint
  have hz : z ∈ A.box i := hqi.2
  have hξ_norm : ‖ξ‖ = ‖q.fiber‖ := q.norm_fiberCoord hqi
  have hξ_lt : ‖ξ‖ < 1 := by rwa [hξ_norm]
  let η : EuclideanSpace ℝ (Fin (n + 1)) :=
    Real.exp ((1 - ‖ξ‖ ^ 2)⁻¹) •
      WithLp.toLp 2
        ((A.cotFrameMat i ((A.extChart i).symm z))⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ))
  have hexp :
      (Real.exp (-(m₁ - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        (Real.exp (-m₂ / (1 - ‖ξ‖ ^ 2)) : ℂ) =
        (Real.exp (-(m₁ + m₂ - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hexp2 :
      (Real.exp (-m₁ / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        (Real.exp (-(m₂ - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) =
        (Real.exp (-(m₁ + m₂ - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hloc : A.localBracketRep i m₁ m₂ (A.principalSymbol m₁ F) (A.principalSymbol m₂ G)
      (z, ξ) =
      (Real.exp (-(m₁ + m₂ - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) *
        A.localPolyBracket i
          (fun p ↦ A.localFullSymbol i m₁ F p.1 p.2)
          (fun p ↦ A.localFullSymbol i m₂ G p.1 p.2) z η := by
    unfold localBracketRep
    rw [A.localPolyBracket_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [A.bracketP_principalSymbol hρ hm₁ F a hz_nhds hξ_lt,
      A.bracketX_principalSymbol hρ hm₂ G a hz_nhds hξ_lt,
      A.bracketX_principalSymbol hρ hm₁ F a hz_nhds hξ_lt,
      A.bracketP_principalSymbol hρ hm₂ G a hz_nhds hξ_lt]
    calc _ = ((Real.exp (-(m₁ - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ) *
              (Real.exp (-m₂ / (1 - ‖ξ‖ ^ 2)) : ℂ)) *
              (dEta a (fun p ↦ A.localFullSymbol i m₁ F p.1 p.2) (z, η) *
                A.bDeriv i a (fun p ↦ A.localFullSymbol i m₂ G p.1 p.2) (z, η)) -
            ((Real.exp (-m₁ / (1 - ‖ξ‖ ^ 2)) : ℂ) *
              (Real.exp (-(m₂ - 1) / (1 - ‖ξ‖ ^ 2)) : ℂ)) *
              (A.bDeriv i a (fun p ↦ A.localFullSymbol i m₁ F p.1 p.2) (z, η) *
                dEta a (fun p ↦ A.localFullSymbol i m₂ G p.1 p.2) (z, η)) := by ring
      _ = _ := by rw [hexp, hexp2]; ring
  have hcomm := A.localFullSymbol_comm hρ hm₁ hm₂ hsum hF hG hz η
  have hcomm_eq :
      A.phaseLocalRep (A.principalSymbol (m₁ + m₂ - 1)
        (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h)))) i (z, ξ) =
      A.principalSymbol (m₁ + m₂ - 1)
        (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) q :=
    A.phaseLocalRep_apply_phase _ hqi
  rw [hloc, ← hcomm, ← hcomm_eq,
    A.phaseLocalRep_principalSymbol_eq hρ hsum _ hz hξ_lt]
  ring

private lemma principalSymbol_eq_zero_of_eq_zero_on_Ioo [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    {H : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hH : ∀ h ∈ Set.Ioo (0 : ℝ) 1, H h = 0) (q : A.Phase) :
    A.principalSymbol m H q = 0 := by
  by_cases hm : m < 0
  · rw [A.principalSymbol_of_neg hm]; rfl
  · have hm0 : 0 ≤ m := not_lt.mp hm
    rw [A.principalSymbol_apply_of_nonneg hm0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ ⌊m⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h0 : psiBhCoeff ρ m H k = 0 :=
      psiBhCoeff_eq_of_eq ρ hm0 (fun _ ↦ 0) (fun _ _ ↦ Submodule.zero_mem _)
        (fun h hh ↦ by simp [hH h hh]) k hkle
    rw [h0, A.homSymbol_zero hρ, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]

/-- Global semiclassical commutator Poisson-bracket identity: for all
$F \in \Psi_{\mathrm{b}, h}^{m_1}(X)$, $G \in \Psi_{\mathrm{b}, h}^{m_2}(X)$, and every point
$q \in {}^{\mathrm{b}}\overline{T}^* X$,
$i \, \sigma_{\mathrm{b}, h, m_1 + m_2 - 1}(h^{-1}[F_h, G_h])(q) =
\{\sigma_{\mathrm{b}, h, m_1}(F), \sigma_{\mathrm{b}, h, m_2}(G)\}_{\mathrm{b}, h}(q)$. -/
theorem principalSymbol_comm [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ) {m₁ m₂ : ℝ}
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) (q : A.Phase) :
    Complex.I * A.principalSymbol (m₁ + m₂ - 1)
        (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) q =
      A.bPoissonBracket m₁ m₂ (A.principalSymbol m₁ F) (A.principalSymbol m₂ G) q := by
  by_cases hm₁ : m₁ < 0
  · rw [A.bPoissonBracket_of_neg_left hm₁, ContMDiffMap.coe_zero, Pi.zero_apply,
      A.principalSymbol_eq_zero_of_eq_zero_on_Ioo hρ (fun h hh ↦ by
        rw [(mem_psiBhOp_of_neg ρ hm₁).mp hF h hh]; simp) q, mul_zero]
  by_cases hm₂ : m₂ < 0
  · rw [A.bPoissonBracket_of_neg_right hm₂, ContMDiffMap.coe_zero, Pi.zero_apply,
      A.principalSymbol_eq_zero_of_eq_zero_on_Ioo hρ (fun h hh ↦ by
        rw [(mem_psiBhOp_of_neg ρ hm₂).mp hG h hh]; simp) q, mul_zero]
  by_cases hsum : m₁ + m₂ - 1 < 0
  · rw [A.bPoissonBracket_of_neg_sub hsum, A.principalSymbol_of_neg hsum]
    simp
  have hm₁0 : 0 ≤ m₁ := not_lt.mp hm₁
  have hm₂0 : 0 ≤ m₂ := not_lt.mp hm₂
  have hsum0 : 0 ≤ m₁ + m₂ - 1 := not_lt.mp hsum
  let lhsFun : A.Phase → ℂ := fun p ↦
    Complex.I * A.principalSymbol (m₁ + m₂ - 1)
      (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) p
  let rhsFun : A.Phase → ℂ :=
    A.bPoissonBracket m₁ m₂ (A.principalSymbol m₁ F) (A.principalSymbol m₂ G)
  have hlhs_cont : Continuous lhsFun :=
    continuous_const.mul (A.principalSymbol (m₁ + m₂ - 1) _).contMDiff.continuous
  have hrhs_cont : Continuous rhsFun :=
    (A.bPoissonBracket m₁ m₂
      (A.principalSymbol m₁ F) (A.principalSymbol m₂ G)).contMDiff.continuous
  have hEq : lhsFun = rhsFun :=
    Continuous.ext_on A.dense_isInteriorPoint_and_fiberNorm_lt_one hlhs_cont hrhs_cont
      fun p ⟨hint, hlt⟩ ↦ by
        change Complex.I * A.principalSymbol (m₁ + m₂ - 1)
            (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) p =
          A.bPoissonBracket m₁ m₂ (A.principalSymbol m₁ F) (A.principalSymbol m₂ G) p
        rw [A.bPoissonBracket_apply_of_nonneg hm₁0 hm₂0 hsum0]
        symm
        have hterm : ∀ i : Fin A.card,
            A.chiSqPhaseFun i
              (A.localBracketRep i m₁ m₂
                (A.principalSymbol m₁ F) (A.principalSymbol m₂ G)) p =
            ((A.chi i p.base ^ 2 : ℝ) : ℂ) * (Complex.I * A.principalSymbol (m₁ + m₂ - 1)
              (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) p) := by
          intro i
          dsimp only [chiSqPhaseFun]
          split_ifs with hpi
          · rw [A.localBracketRep_principalSymbol hρ hm₁0 hm₂0 hsum0 hF hG hpi hint hlt]
          · have hnot : p.base ∉ tsupport (A.chi i) :=
              fun hmem ↦ hpi (A.tsupport_chi_subset i hmem)
            rw [image_eq_zero_of_notMem_tsupport hnot]
            simp
        simp_rw [hterm]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, A.sum_chi_sq p.base, Complex.ofReal_one,
          one_mul]
  exact congrFun hEq q

end LocalBracket

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
