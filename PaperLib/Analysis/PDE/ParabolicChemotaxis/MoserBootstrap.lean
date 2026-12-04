module

public import PaperLib.Analysis.PDE.ParabolicChemotaxis.Defs

import PaperLib.Analysis.Sobolev.StarShapedSobolev.EhrlingNeumann
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Moser--Alikakos Bootstrap and $L^\infty \leftrightarrow L^2$ Blow-Up Equivalence

Establishes the standard Lean axioms two-stage elliptic--parabolic Moser--Alikakos
$L^2 \to L^\infty$ bootstrap for classical attraction--repulsion chemotaxis solutions on bounded
Lipschitz Gauss--Green domains in $\mathbb{R}^2$, together with the unconditional equivalence
between $L^\infty(\Omega)$ and $L^2(\Omega)$ finite-time blow-up.

## Main results

- `exists_planar_w11_to_l2`, `exists_planar_ladyzhenskaya_and_absorption`,
  `exists_planar_ladyzhenskaya_l4`, `exists_planar_gn_l2_absorption`,
  `exists_planar_gn_l4_absorption` (in `PaperLib.Analysis.PDE.ParabolicChemotaxis`): planar
  $W^{1,1}(\Omega) \hookrightarrow L^2(\Omega)$ inequality, Ladyzhenskaya $L^4$ inequality, and
  $L^2$/$L^4$--$H^1$--$L^1$ Gagliardo--Nirenberg absorption estimates on bounded Lipschitz planar
  domains.
- `exists_planar_screenedNeumann_linfty_of_l2`,
  `IsSmoothNeumannDomain.exists_planar_screenedNeumann_linfty_of_l2`: dyadic elliptic Moser
  iteration upgrading $L^2(\Omega)$ source bounds to uniform $L^\infty(\overline{\Omega})$
  bounds for screened Neumann solutions $-\Delta w + \delta w = \gamma g$ in $\mathbb{R}^2$.
- `exists_linfty_bound_of_l2_bound_planar`,
  `IsSmoothNeumannDomain.exists_linfty_bound_of_l2_bound_planar`: planar parabolic
  Moser--Alikakos $L^2(\Omega) \to L^\infty(\Omega)$ bootstrap for classical attraction--repulsion
  chemotaxis solutions on $[0, T)$.
- `hasLInftyBlowUp_of_l2_limsup_top`, `hasLInftyBlowUp_iff_l2_blowUp_planar`,
  `IsSmoothNeumannDomain.hasLInftyBlowUp_iff_l2_blowUp_planar`,
  `l2_blowUp_of_isLocalBlowUpChemotaxisSolution_planar`,
  `IsSmoothNeumannDomain.l2_blowUp_of_isLocalBlowUpChemotaxisSolution_planar`: general-dimension
  $L^2 \Rightarrow L^\infty$ blow-up implication and unconditional planar
  $L^\infty(\Omega) \leftrightarrow L^2(\Omega)$ blow-up equivalence.

## References

- N. D. Alikakos, *An application of the invariance principle to reaction-diffusion equations*,
  J. Differential Equations **33** (1979), no. 2, 201--225, DOI `10.1016/0022-0396(79)90088-3`.
- O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs, Vol. 23, American Mathematical
  Society, Providence, RI, 1968, DOI `10.1090/mmono/023`.
- D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations **215** (2005), no. 1, 52--107, DOI `10.1016/j.jde.2004.10.022`.
- P. Quittner and P. Souplet, *Superlinear Parabolic Problems*, Birkhäuser, Cham, 2019,
  DOI `10.1007/978-3-030-18222-9`.

## Tags

chemotaxis, Moser-Alikakos bootstrap, Ladyzhenskaya, Gagliardo-Nirenberg, screened Neumann
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

namespace PaperLib.Analysis.PDE.ParabolicChemotaxis

open PaperLib.StarShapedSobolev TauCeti TauCeti.PDE

/-! ### Section 1: Planar Ladyzhenskaya and Gagliardo--Nirenberg Absorption Inequalities -/

section LadyzhenskayaAbsorption

private lemma integrableOn_of_continuousOn_closure_bdd {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f Ω volume :=
  (hf.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private lemma setIntegral_mul_le_sqrt_mul_sqrt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hmeas : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hf_nn : ∀ x ∈ Ω, 0 ≤ f x) (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) :
    ∫ x in Ω, f x * g x ≤
      Real.sqrt (∫ x in Ω, f x ^ 2) * Real.sqrt (∫ x in Ω, g x ^ 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hmem_f : MemLp f (ENNReal.ofReal 2) μ := by
    rw [h2]
    exact hf.memLp_restrict_of_subset_isCompact hbdd.isCompact_closure hmeas subset_closure 2
  have hmem_g : MemLp g (ENNReal.ofReal 2) μ := by
    rw [h2]
    exact hg.memLp_restrict_of_subset_isCompact hbdd.isCompact_closure hmeas subset_closure 2
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    ((ae_restrict_iff' hmeas).mpr (Eventually.of_forall hf_nn))
    ((ae_restrict_iff' hmeas).mpr (Eventually.of_forall hg_nn)) hmem_f hmem_g
  have hsq : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ, (∫ x, h x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ x in Ω, h x ^ 2) := fun h ↦ by
    rw [Real.sqrt_eq_rpow]
    exact congrArg (· ^ (1 / 2 : ℝ)) (integral_congr_ae (ae_of_all μ fun x ↦ Real.rpow_two (h x)))
  rwa [hsq f, hsq g] at hhold

private lemma gradient_pow_nat_eq {n : ℕ} (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ f y ^ m) x = ((m : ℝ) * f x ^ (m - 1)) • gradient f x := by
  have hcomp : HasFDerivAt (fun y ↦ f y ^ m) (((m : ℝ) * f x ^ (m - 1)) • fderiv ℝ f x) x :=
    (hasDerivAt_pow m (f x)).comp_hasFDerivAt x (hf x).hasFDerivAt
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [map_smul, toDual_gradient, toDual_gradient, hcomp.fderiv]

private lemma planar_gn_algebra {c₁ C₀ I₁ I₂ I₃ I₄ G : ℝ}
    (hc₁ : 0 < c₁) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂) (hI₃ : 0 ≤ I₃) (hG : 0 ≤ G)
    (hc₁_le : c₁ ≤ C₀) (hc₁sq_le : c₁ ^ 2 ≤ C₀) (hd₁_le : c₁ ^ 3 ≤ C₀)
    (hd₂_le : (3 * c₁ ^ 2) ^ 2 / 2 ≤ C₀)
    (hd₃_le : 27 * (c₁ * Real.sqrt (2 * c₁)) ^ 4 / 32 ≤ C₀)
    (hL4 : Real.sqrt I₄ ≤ c₁ * I₂ + c₁ * Real.sqrt I₂ * Real.sqrt G)
    (hcs1 : I₂ ≤ Real.sqrt I₁ * Real.sqrt I₃)
    (hcs2 : I₃ ≤ Real.sqrt I₂ * Real.sqrt I₄) :
    Real.sqrt I₄ ≤ C₀ * I₂ + C₀ * Real.sqrt I₂ * Real.sqrt G ∧
      (∀ {K ε : ℝ}, 0 < K → 0 < ε → K * I₂ ≤ ε * G + C₀ * (K + K ^ 2 / ε) * I₁ ^ 2) ∧
      (∀ {K ε : ℝ}, 0 < K → 0 < ε →
        K * Real.sqrt I₄ ≤ ε * G + C₀ * (K + K ^ 2 / ε + K ^ 4 / ε ^ 3) * I₁ ^ 2) := by
  have hI₂_sq_le : I₂ ^ 2 ≤ I₁ * (Real.sqrt I₂ * Real.sqrt I₄) := by
    have hsq : I₂ ^ 2 ≤ I₁ * I₃ :=
      (pow_le_pow_left₀ hI₂ hcs1 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hI₁, Real.sq_sqrt hI₃])
    exact hsq.trans (mul_le_mul_of_nonneg_left hcs2 hI₁)
  have hInterp : I₂ * Real.sqrt I₂ ≤ I₁ * Real.sqrt I₄ := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg I₂) with hs0 | hs_pos
    · have hI₂0 : I₂ = 0 := by rw [← Real.sq_sqrt hI₂, ← hs0]; ring
      rw [hI₂0, zero_mul]; exact mul_nonneg hI₁ (Real.sqrt_nonneg _)
    · refine le_of_mul_le_mul_left ?_ hs_pos
      have hid : Real.sqrt I₂ * (I₂ * Real.sqrt I₂) = I₂ ^ 2 := by
        have hs := Real.sq_sqrt hI₂; nlinarith
      linarith
  have hI₂_bound : I₂ ≤ c₁ ^ 2 * I₁ ^ 2 + 2 * c₁ * I₁ * Real.sqrt G := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg I₂) with hs0 | hs_pos
    · have hI₂0 : I₂ = 0 := by rw [← Real.sq_sqrt hI₂, ← hs0]; ring
      rw [hI₂0]; positivity
    · have hm := hInterp.trans (mul_le_mul_of_nonneg_left hL4 hI₁)
      have hid : Real.sqrt I₂ * (c₁ * I₁ * Real.sqrt I₂ + c₁ * I₁ * Real.sqrt G) =
          I₁ * (c₁ * I₂ + c₁ * Real.sqrt I₂ * Real.sqrt G) := by
        calc Real.sqrt I₂ * (c₁ * I₁ * Real.sqrt I₂ + c₁ * I₁ * Real.sqrt G)
          _ = I₁ * (c₁ * (Real.sqrt I₂ ^ 2) + c₁ * Real.sqrt I₂ * Real.sqrt G) := by ring
          _ = I₁ * (c₁ * I₂ + c₁ * Real.sqrt I₂ * Real.sqrt G) := by rw [Real.sq_sqrt hI₂]
      have : Real.sqrt I₂ * I₂ = I₂ * Real.sqrt I₂ := mul_comm _ _
      have := le_of_mul_le_mul_left (by linarith) hs_pos
      nlinarith [sq_nonneg (Real.sqrt I₂ - c₁ * I₁), Real.sq_sqrt hI₂]
  refine ⟨?_, fun {K ε} hK hε ↦ ?_, fun {K ε} hK hε ↦ ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hc₁_le hI₂,
      mul_le_mul_of_nonneg_right hc₁_le (mul_nonneg (Real.sqrt_nonneg I₂) (Real.sqrt_nonneg G))]
  · have hK_mul := mul_le_mul_of_nonneg_left hI₂_bound hK.le
    have hyoung : 2 * c₁ * K * I₁ * Real.sqrt G ≤ ε * G + (c₁ ^ 2 * K ^ 2 / ε) * I₁ ^ 2 := by
      have hnn : 0 ≤ (ε * Real.sqrt G - c₁ * K * I₁) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
      have hid : ε * G + (c₁ ^ 2 * K ^ 2 / ε) * I₁ ^ 2 - 2 * c₁ * K * I₁ * Real.sqrt G =
          (ε * Real.sqrt G - c₁ * K * I₁) ^ 2 / ε := by
        have hs := Real.sq_sqrt hG; field_simp; nlinarith
      linarith
    have : K * (c₁ ^ 2 * I₁ ^ 2 + 2 * c₁ * I₁ * Real.sqrt G) =
        c₁ ^ 2 * K * I₁ ^ 2 + 2 * c₁ * K * I₁ * Real.sqrt G := by ring
    have hsum : c₁ ^ 2 * K * I₁ ^ 2 + (c₁ ^ 2 * K ^ 2 / ε) * I₁ ^ 2 =
        c₁ ^ 2 * (K + K ^ 2 / ε) * I₁ ^ 2 := by ring
    have hmono := mul_le_mul_of_nonneg_right hc₁sq_le (by positivity : 0 ≤ (K + K ^ 2 / ε) * I₁ ^ 2)
    linarith
  · let d₁ : ℝ := c₁ ^ 3
    let d₂ : ℝ := 3 * c₁ ^ 2
    let d₃ : ℝ := c₁ * Real.sqrt (2 * c₁)
    let r : ℝ := Real.sqrt I₁
    let q : ℝ := Real.sqrt (Real.sqrt G)
    have : 0 ≤ r := Real.sqrt_nonneg _
    have : 0 ≤ q := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = I₁ := Real.sq_sqrt hI₁
    have hr4 : r ^ 4 = I₁ ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    have hq2 : q ^ 2 = Real.sqrt G := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hq4 : q ^ 4 = G := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2, Real.sq_sqrt hG]
    have hI₂_rq : I₂ ≤ c₁ ^ 2 * r ^ 4 + 2 * c₁ * r ^ 2 * q ^ 2 := by rwa [hr4, hr2, hq2]
    have hsqrtI₂ : Real.sqrt I₂ ≤ c₁ * r ^ 2 + Real.sqrt (2 * c₁) * r * q := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hs2c : (Real.sqrt (2 * c₁)) ^ 2 = 2 * c₁ := Real.sq_sqrt (by positivity)
      have hmid : 0 ≤ 2 * c₁ * Real.sqrt (2 * c₁) * r ^ 3 * q := by positivity
      calc I₂ ≤ c₁ ^ 2 * r ^ 4 + 2 * c₁ * r ^ 2 * q ^ 2 := hI₂_rq
        _ ≤ c₁ ^ 2 * r ^ 4 + 2 * c₁ * Real.sqrt (2 * c₁) * r ^ 3 * q +
              (Real.sqrt (2 * c₁)) ^ 2 * r ^ 2 * q ^ 2 := by rw [hs2c]; linarith
        _ = (c₁ * r ^ 2 + Real.sqrt (2 * c₁) * r * q) ^ 2 := by ring
    have hL4_rq : Real.sqrt I₄ ≤ d₁ * r ^ 4 + d₂ * r ^ 2 * q ^ 2 + d₃ * r * q ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hI₂_rq hc₁.le
      have h2 : c₁ * Real.sqrt I₂ * Real.sqrt G ≤
          c₁ * (c₁ * r ^ 2 + Real.sqrt (2 * c₁) * r * q) * q ^ 2 := by
        rw [← hq2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtI₂ hc₁.le) (sq_nonneg q)
      dsimp only [d₁, d₂, d₃]; linarith
    have hK_L4 := mul_le_mul_of_nonneg_left hL4_rq hK.le
    have hy2 : K * (d₂ * r ^ 2 * q ^ 2) ≤
        (ε / 2) * q ^ 4 + (d₂ ^ 2 / 2) * (K ^ 2 / ε) * r ^ 4 := by
      have hnn : 0 ≤ (ε * q ^ 2 - d₂ * K * r ^ 2) ^ 2 / (2 * ε) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (ε / 2) * q ^ 4 + (d₂ ^ 2 / 2) * (K ^ 2 / ε) * r ^ 4 -
          K * (d₂ * r ^ 2 * q ^ 2) = (ε * q ^ 2 - d₂ * K * r ^ 2) ^ 2 / (2 * ε) := by
        field_simp; ring
      linarith
    let s : ℝ := Real.sqrt (Real.sqrt (ε / 6))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hs4 : s ^ 4 = ε / 6 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have hs12 : s ^ 12 = (ε / 6) ^ 3 := by rw [show s ^ 12 = (s ^ 4) ^ 3 by ring, hs4]
    have hy3 : K * (d₃ * r * q ^ 3) ≤
        (ε / 2) * q ^ 4 + (27 * d₃ ^ 4 / 32) * (K ^ 4 / ε ^ 3) * r ^ 4 := by
      let X : ℝ := d₃ * K * r / (4 * s ^ 3)
      let Y : ℝ := s * q
      have hquart : 4 * X * Y ^ 3 ≤ X ^ 4 + 3 * Y ^ 4 := by
        nlinarith [mul_nonneg (sq_nonneg (X - Y)) (by positivity : 0 ≤ (X + Y) ^ 2 + 2 * Y ^ 2)]
      have hXY : 4 * X * Y ^ 3 = K * (d₃ * r * q ^ 3) := by dsimp [X, Y]; field_simp [hs_pos.ne']
      have hY4 : 3 * Y ^ 4 = (ε / 2) * q ^ 4 := by dsimp [Y]; rw [mul_pow, hs4]; ring
      have hX4 : X ^ 4 = (27 * d₃ ^ 4 / 32) * (K ^ 4 / ε ^ 3) * r ^ 4 := by
        dsimp [X]
        rw [div_pow, mul_pow, show (4 * s ^ 3) ^ 4 = 256 * s ^ 12 by ring, hs12]
        field_simp [hε.ne']; ring
      linarith
    have hcoeff : d₁ * K + (d₂ ^ 2 / 2) * (K ^ 2 / ε) + (27 * d₃ ^ 4 / 32) * (K ^ 4 / ε ^ 3) ≤
        C₀ * (K + K ^ 2 / ε + K ^ 4 / ε ^ 3) := by
      have m1 := mul_le_mul_of_nonneg_right hd₁_le hK.le
      have m2 := mul_le_mul_of_nonneg_right hd₂_le (by positivity : 0 ≤ K ^ 2 / ε)
      have m3 := mul_le_mul_of_nonneg_right hd₃_le (by positivity : 0 ≤ K ^ 4 / ε ^ 3)
      dsimp only [d₁, d₂, d₃]; linarith
    have hfin := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg I₁)
    rw [← hq4]
    have : K * (d₁ * r ^ 4 + d₂ * r ^ 2 * q ^ 2 + d₃ * r * q ^ 3) =
        d₁ * K * r ^ 4 + K * (d₂ * r ^ 2 * q ^ 2) + K * (d₃ * r * q ^ 3) := by ring
    have hr_collect : d₁ * K * r ^ 4 + (d₂ ^ 2 / 2) * (K ^ 2 / ε) * r ^ 4 +
        (27 * d₃ ^ 4 / 32) * (K ^ 4 / ε ^ 3) * r ^ 4 =
        (d₁ * K + (d₂ ^ 2 / 2) * (K ^ 2 / ε) + (27 * d₃ ^ 4 / 32) * (K ^ 4 / ε ^ 3)) * I₁ ^ 2 := by
      rw [hr4]; ring
    linarith

/-- **Planar $W^{1,1}(\Omega) \hookrightarrow L^2(\Omega)$ Sobolev inequality**: on every bounded
Lipschitz domain $\Omega \subset \mathbb{R}^2$, there exists $c_S > 0$ such that
$\sqrt{\int_\Omega \varphi^2} \le c_S \bigl(\int_\Omega |\varphi| + \int_\Omega \|\nabla \varphi\|
\bigr)$ for all $\varphi \in C^1(\mathbb{R}^2)$. -/
theorem exists_planar_w11_to_l2 {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ cS : ℝ, 0 < cS ∧ ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 φ →
      Real.sqrt (∫ x in Ω, φ x ^ 2) ≤
        cS * ((∫ x in Ω, |φ x|) + ∫ x in Ω, ‖gradient φ x‖) := by
  have hd : 0 < 2 := by decide
  have hopen : IsOpen Ω := hΩ.isOpen
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨L, hLD, hbdd'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Ω, hopen⟩
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))) :=
    ⟨euclideanSplitEquiv hd '' Ω, (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ hopen⟩
  have hpre : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))) =
      e.symm ⁻¹' (U : Set (EuclideanSpace ℝ (Fin 2))) :=
    (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have hpre_e : Ω = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))) :=
    ((euclideanSplitEquiv hd).injective.preimage_image _).symm
  have hmp : MeasurePreserving e (volume.restrict Ω)
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))))) := by
    rw [hpre_e]
    exact e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))) = 2 := by
    rw [← (euclideanSplitEquiv hd).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hexp : (2 : ℝ≥0∞)⁻¹ +
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))) : ℝ≥0∞)⁻¹ =
      (1 : ℝ≥0∞)⁻¹ := by
    rw [hfin]; norm_cast; rw [ENNReal.inv_two_add_inv_two, inv_one]
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith (Ω := Ω')
    (p := 1) (pstar := 2) (by norm_num) hexp hLD hbdd'
  let pullL : W1p volume U 1 →L[ℝ] W1p volume Ω' 1 :=
    W1p.compAffineIsometryEquivL (p := 1) e.symm hpre
  let backL : Lp ℝ 2
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict Ω) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp).toContinuousLinearMap
  let T : W1p volume U 1 →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := backL.comp (S.comp pullL)
  refine ⟨max ‖T‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun φ hφ ↦ ?_⟩
  obtain ⟨u, huv, hug⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := U) (p := 1) isOpen_univ hφ.contDiffOn
    hbdd.isCompact_closure subset_closure (subset_univ _)
  have hTu_ae : (T u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] φ := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (S (pullL u)) hmp,
      hmp.quasiMeasurePreserving.ae (hS (pullL u)),
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae (p := 1) e.symm hpre u),
      huv] with x hx1 hx2 hx3 hx4
    change (Lp.compMeasurePreserving e hmp (S (pullL u))) x = φ x
    rw [hx1, Function.comp_apply, hx2, hx3]
    change (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) (e.symm (e x)) = φ x
    rw [e.symm_apply_apply, hx4]
  have hTu_norm : Real.sqrt (∫ x in Ω, φ x ^ 2) = ‖T u‖ := by
    have hsq : ∫ x in Ω, φ x ^ 2 = ‖T u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (T u)]
      exact integral_congr_ae
        (hTu_ae.mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
    rw [hsq, Real.sqrt_sq (norm_nonneg (T u))]
  have hv_norm : ‖W1p.value u‖ = ∫ x in Ω, |φ x| := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (huv.mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs])
  have hg_norm : ‖W1p.gradient u‖ = ∫ x in Ω, ‖gradient φ x‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hug.mono fun x hx ↦ by dsimp only; rw [hx])
  have hu_le : ‖u‖ ≤ (∫ x in Ω, |φ x|) + ∫ x in Ω, ‖gradient φ x‖ := by
    have h1 := W1p.norm_le_norm_value_add_norm_gradient u
    rwa [hv_norm, hg_norm] at h1
  rw [hTu_norm]
  exact (T.le_opNorm u).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)).trans
    (mul_le_mul_of_nonneg_left hu_le (zero_le_one.trans (le_max_right _ _))))

/-- **Planar Ladyzhenskaya $L^4$ and $L^2$/$L^4$--$H^1$--$L^1$ Gagliardo--Nirenberg absorption
inequalities**: on every bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$, there exists a
domain constant $C_0 > 0$ simultaneously satisfying the Ladyzhenskaya $L^4$ estimate and the
$L^2$/$L^4$--$H^1$--$L^1$ absorption inequalities for all $V \in C^1(\mathbb{R}^2)$. -/
theorem exists_planar_ladyzhenskaya_and_absorption {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V →
        Real.sqrt (∫ x in Ω, V x ^ 4) ≤
          C₀ * (∫ x in Ω, V x ^ 2) +
            C₀ * Real.sqrt (∫ x in Ω, V x ^ 2) *
              Real.sqrt (∫ x in Ω, ‖gradient V x‖ ^ 2)) ∧
      (∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V → ∀ {K ε : ℝ}, 0 < K → 0 < ε →
        K * (∫ x in Ω, V x ^ 2) ≤
          ε * (∫ x in Ω, ‖gradient V x‖ ^ 2) +
            C₀ * (K + K ^ 2 / ε) * (∫ x in Ω, |V x|) ^ 2) ∧
      (∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V → ∀ {K ε : ℝ}, 0 < K → 0 < ε →
        K * Real.sqrt (∫ x in Ω, V x ^ 4) ≤
          ε * (∫ x in Ω, ‖gradient V x‖ ^ 2) +
            C₀ * (K + K ^ 2 / ε + K ^ 4 / ε ^ 3) * (∫ x in Ω, |V x|) ^ 2) := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨cS, hcS, hw11⟩ := exists_planar_w11_to_l2 hΩ
  let c₁ : ℝ := 2 * cS
  have hc₁ : 0 < c₁ := by positivity
  let d₁ : ℝ := c₁ ^ 3
  let d₂ : ℝ := 3 * c₁ ^ 2
  let d₃ : ℝ := c₁ * Real.sqrt (2 * c₁)
  let C₀ : ℝ := max c₁ (max (c₁ ^ 2) (max d₁ (max (d₂ ^ 2 / 2) (27 * d₃ ^ 4 / 32))))
  have hall : ∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V →
      Real.sqrt (∫ x in Ω, V x ^ 4) ≤
        C₀ * (∫ x in Ω, V x ^ 2) +
          C₀ * Real.sqrt (∫ x in Ω, V x ^ 2) * Real.sqrt (∫ x in Ω, ‖gradient V x‖ ^ 2) ∧
      (∀ {K ε : ℝ}, 0 < K → 0 < ε →
        K * (∫ x in Ω, V x ^ 2) ≤
          ε * (∫ x in Ω, ‖gradient V x‖ ^ 2) + C₀ * (K + K ^ 2 / ε) * (∫ x in Ω, |V x|) ^ 2) ∧
      (∀ {K ε : ℝ}, 0 < K → 0 < ε →
        K * Real.sqrt (∫ x in Ω, V x ^ 4) ≤
          ε * (∫ x in Ω, ‖gradient V x‖ ^ 2) +
            C₀ * (K + K ^ 2 / ε + K ^ 4 / ε ^ 3) * (∫ x in Ω, |V x|) ^ 2) := by
    intro V hV
    have hstep_w11 := hw11 (fun x ↦ V x ^ 2) (hV.pow 2)
    have hsq_sq : ∫ x in Ω, (V x ^ 2) ^ 2 = ∫ x in Ω, V x ^ 4 :=
      setIntegral_congr_fun hmeas fun _ _ ↦ by ring
    have habs_sq : ∫ x in Ω, |V x ^ 2| = ∫ x in Ω, V x ^ 2 :=
      setIntegral_congr_fun hmeas fun x _ ↦ abs_of_nonneg (sq_nonneg (V x))
    have hgrad_sq_norm : ∫ x in Ω, ‖gradient (fun y ↦ V y ^ 2) x‖ =
        2 * ∫ x in Ω, |V x| * ‖gradient V x‖ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hmeas fun x _ ↦ ?_
      rw [gradient_pow_nat_eq 2 (hV.differentiable one_ne_zero) x, norm_smul, Real.norm_eq_abs,
        abs_mul]
      norm_num; ring
    have hcs_vg : ∫ x in Ω, |V x| * ‖gradient V x‖ ≤
        Real.sqrt (∫ x in Ω, V x ^ 2) * Real.sqrt (∫ x in Ω, ‖gradient V x‖ ^ 2) := by
      have h := setIntegral_mul_le_sqrt_mul_sqrt (f := fun x ↦ |V x|)
        (g := fun x ↦ ‖gradient V x‖) hmeas hbdd hV.continuous.abs.continuousOn
        (contDiff_gradient (k := 0) hV).continuous.norm.continuousOn
        (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ norm_nonneg _)
      have hV2 : ∫ x in Ω, |V x| ^ 2 = ∫ x in Ω, V x ^ 2 :=
        setIntegral_congr_fun hmeas fun x _ ↦ sq_abs (V x)
      rwa [hV2] at h
    have hL4 : Real.sqrt (∫ x in Ω, V x ^ 4) ≤
        c₁ * (∫ x in Ω, V x ^ 2) +
          c₁ * Real.sqrt (∫ x in Ω, V x ^ 2) * Real.sqrt (∫ x in Ω, ‖gradient V x‖ ^ 2) := by
      rw [hsq_sq, habs_sq, hgrad_sq_norm] at hstep_w11
      have h1 := mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hcs_vg zero_le_two) (∫ x in Ω, V x ^ 2))
        hcS.le
      have h2 : 0 ≤ cS * ∫ x in Ω, V x ^ 2 :=
        mul_nonneg hcS.le (integral_nonneg fun _ ↦ sq_nonneg _)
      dsimp only [c₁]; linarith
    have hcs1 : ∫ x in Ω, V x ^ 2 ≤
        Real.sqrt (∫ x in Ω, |V x|) * Real.sqrt (∫ x in Ω, |V x| ^ 3) := by
      have hsc : Continuous fun x ↦ Real.sqrt |V x| := Real.continuous_sqrt.comp hV.continuous.abs
      have h := setIntegral_mul_le_sqrt_mul_sqrt (f := fun x ↦ Real.sqrt |V x|)
        (g := fun x ↦ (Real.sqrt |V x|) ^ 3) hmeas hbdd hsc.continuousOn
        (hsc.pow 3).continuousOn (fun _ _ ↦ Real.sqrt_nonneg _)
        (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) 3)
      have hlhs : ∫ x in Ω, Real.sqrt |V x| * (Real.sqrt |V x|) ^ 3 = ∫ x in Ω, V x ^ 2 :=
        setIntegral_congr_fun hmeas fun x _ ↦ by
          rw [show Real.sqrt |V x| * (Real.sqrt |V x|) ^ 3 = ((Real.sqrt |V x|) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (abs_nonneg (V x)), sq_abs]
      have hr1 : ∫ x in Ω, (Real.sqrt |V x|) ^ 2 = ∫ x in Ω, |V x| :=
        setIntegral_congr_fun hmeas fun x _ ↦ Real.sq_sqrt (abs_nonneg (V x))
      have hr2 : ∫ x in Ω, ((Real.sqrt |V x|) ^ 3) ^ 2 = ∫ x in Ω, |V x| ^ 3 :=
        setIntegral_congr_fun hmeas fun x _ ↦ by
          rw [show ((Real.sqrt |V x|) ^ 3) ^ 2 = ((Real.sqrt |V x|) ^ 2) ^ 3 by ring,
            Real.sq_sqrt (abs_nonneg (V x))]
      rwa [hlhs, hr1, hr2] at h
    have hcs2 : ∫ x in Ω, |V x| ^ 3 ≤
        Real.sqrt (∫ x in Ω, V x ^ 2) * Real.sqrt (∫ x in Ω, V x ^ 4) := by
      have h := setIntegral_mul_le_sqrt_mul_sqrt (f := fun x ↦ |V x|) (g := fun x ↦ V x ^ 2)
        hmeas hbdd hV.continuous.abs.continuousOn (hV.continuous.pow 2).continuousOn
        (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ sq_nonneg _)
      have hlhs : ∫ x in Ω, |V x| * V x ^ 2 = ∫ x in Ω, |V x| ^ 3 :=
        setIntegral_congr_fun hmeas fun x _ ↦ by rw [← sq_abs (V x)]; ring
      have hr1 : ∫ x in Ω, |V x| ^ 2 = ∫ x in Ω, V x ^ 2 :=
        setIntegral_congr_fun hmeas fun x _ ↦ sq_abs (V x)
      rwa [hlhs, hr1, hsq_sq] at h
    exact planar_gn_algebra hc₁
      (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      hL4 hcs1 hcs2
  exact ⟨C₀, lt_of_lt_of_le hc₁ (le_max_left _ _),
    fun V hV ↦ (hall V hV).1, fun V hV _ _ hK hε ↦ (hall V hV).2.1 hK hε,
    fun V hV _ _ hK hε ↦ (hall V hV).2.2 hK hε⟩

/-- **Planar Ladyzhenskaya $L^4$ inequality** on bounded Lipschitz $\Omega \subset \mathbb{R}^2$. -/
theorem exists_planar_ladyzhenskaya_l4 {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V →
      Real.sqrt (∫ x in Ω, V x ^ 4) ≤
        C₀ * (∫ x in Ω, V x ^ 2) +
          C₀ * Real.sqrt (∫ x in Ω, V x ^ 2) * Real.sqrt (∫ x in Ω, ‖gradient V x‖ ^ 2) := by
  obtain ⟨C₀, hC₀, h1, _, _⟩ := exists_planar_ladyzhenskaya_and_absorption hΩ
  exact ⟨C₀, hC₀, h1⟩

/-- **Planar $L^2$--$H^1$--$L^1$ Gagliardo--Nirenberg absorption inequality** on a bounded
Lipschitz domain $\Omega \subset \mathbb{R}^2$. -/
theorem exists_planar_gn_l2_absorption {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V →
      ∀ {K ε : ℝ}, 0 < K → 0 < ε →
      K * (∫ x in Ω, V x ^ 2) ≤
        ε * (∫ x in Ω, ‖gradient V x‖ ^ 2) +
          C₀ * (K + K ^ 2 / ε) * (∫ x in Ω, |V x|) ^ 2 := by
  obtain ⟨C₀, hC₀, _, h2, _⟩ := exists_planar_ladyzhenskaya_and_absorption hΩ
  exact ⟨C₀, hC₀, h2⟩

/-- **Planar $L^4$--$H^1$--$L^1$ absorption inequality** on a bounded Lipschitz domain
$\Omega \subset \mathbb{R}^2$. -/
theorem exists_planar_gn_l4_absorption {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V →
      ∀ {K ε : ℝ}, 0 < K → 0 < ε →
      K * Real.sqrt (∫ x in Ω, V x ^ 4) ≤
        ε * (∫ x in Ω, ‖gradient V x‖ ^ 2) +
          C₀ * (K + K ^ 2 / ε + K ^ 4 / ε ^ 3) * (∫ x in Ω, |V x|) ^ 2 := by
  obtain ⟨C₀, hC₀, _, _, h3⟩ := exists_planar_ladyzhenskaya_and_absorption hΩ
  exact ⟨C₀, hC₀, h3⟩

end LadyzhenskayaAbsorption

/-! ### Section 2: Planar Screened Elliptic $L^2 \to L^\infty$ Moser Iteration -/

section EllipticMoser

private lemma dyadic_moser_recursion {B A : ℝ} (hB : 1 ≤ B) (hA : 1 ≤ A)
    {N : ℕ → ℝ} (hN_nn : ∀ k, 0 ≤ N k)
    (hstep : ∀ k, N (k + 1) ≤ A * B ^ (k + 1) * N k ^ 2) (k : ℕ) :
    N k ≤ (B ^ 2 * A * N 0) ^ (2 ^ k) := by
  have hscaled : ∀ j, B ^ (j + 2) * A * N j ≤ (B ^ 2 * A * N 0) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : 0 ≤ B := zero_le_one.trans hB
      have hNj := hN_nn j
      have hBA_nn : 0 ≤ B ^ (j + 3) * A := by positivity
      have hlhs_nn : 0 ≤ B ^ (j + 2) * A * N j := by positivity
      calc B ^ (j + 1 + 2) * A * N (j + 1)
        _ ≤ B ^ (j + 3) * A * (A * B ^ (j + 1) * N j ^ 2) :=
            mul_le_mul_of_nonneg_left (hstep j) hBA_nn
        _ = (B ^ (j + 2) * A * N j) ^ 2 := by
            have hpow : B ^ (j + 3) * B ^ (j + 1) = (B ^ (j + 2)) ^ 2 := by
              rw [← pow_add, ← pow_mul]; congr 1; omega
            calc B ^ (j + 3) * A * (A * B ^ (j + 1) * N j ^ 2)
              _ = (B ^ (j + 3) * B ^ (j + 1)) * A ^ 2 * N j ^ 2 := by ring
              _ = (B ^ (j + 2)) ^ 2 * A ^ 2 * N j ^ 2 := by rw [hpow]
              _ = (B ^ (j + 2) * A * N j) ^ 2 := by ring
        _ ≤ ((B ^ 2 * A * N 0) ^ (2 ^ j)) ^ 2 := pow_le_pow_left₀ hlhs_nn ih 2
        _ = (B ^ 2 * A * N 0) ^ (2 ^ (j + 1)) := by
            rw [← pow_mul]; exact congrArg _ (pow_succ 2 j).symm
  have h1_le : 1 ≤ B ^ (k + 2) * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hA
  exact (one_mul (N k)).symm.le.trans
    ((mul_le_mul_of_nonneg_right h1_le (hN_nn k)).trans (hscaled k))

private lemma one_add_nat_mul_le_pow {η : ℝ} (hη : 0 ≤ η) (m : ℕ) :
    1 + (m : ℝ) * η ≤ (1 + η) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + η)
    have hsq : 0 ≤ (m : ℝ) * η ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg η)
    linarith

private lemma le_on_closure_of_integral_pow_two_pow_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω)) (hf_nn : ∀ x ∈ Ω, 0 ≤ f x)
    {M : ℝ} (hM : 0 ≤ M) (hpow : ∀ k : ℕ, ∫ x in Ω, f x ^ (2 ^ k) ≤ M ^ (2 ^ k)) :
    ∀ x ∈ closure Ω, f x ≤ M := by
  intro x₀ hx₀
  by_contra! hgt
  let c : ℝ := (M + f x₀) / 2
  have hMc : M < c := by dsimp [c]; linarith
  have hcf : c < f x₀ := by dsimp [c]; linarith
  have hc_pos : 0 < c := hM.trans_lt hMc
  have hmem : {y | c < f y} ∈ 𝓝[closure Ω] x₀ :=
    (hf x₀ hx₀).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hcf)
  obtain ⟨V, hV_open, hx₀V, hV_sub⟩ := mem_nhdsWithin.mp hmem
  obtain ⟨y₀, hy₀V, hy₀Ω⟩ := mem_closure_iff.mp hx₀ V hV_open hx₀V
  let W : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ V
  have hW_open : IsOpen W := hopen.inter hV_open
  have hW_sub : W ⊆ Ω := inter_subset_left
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨y₀, hy₀Ω, hy₀V⟩
  have hW_fin : volume W ≠ ⊤ := ne_top_of_le_ne_top hbdd.measure_lt_top.ne (measure_mono hW_sub)
  let μ₀ : ℝ := volume.real W
  have hμ₀_pos : 0 < μ₀ := ENNReal.toReal_pos hW_pos.ne' hW_fin
  have hstep : ∀ k : ℕ, μ₀ * c ^ (2 ^ k) ≤ M ^ (2 ^ k) := by
    intro k
    have hint : IntegrableOn (fun x ↦ f x ^ (2 ^ k)) Ω volume :=
      integrableOn_of_continuousOn_closure_bdd hbdd (hf.pow (2 ^ k))
    have hcW : μ₀ * c ^ (2 ^ k) = ∫ _ in W, c ^ (2 ^ k) := by rw [setIntegral_const, smul_eq_mul]
    rw [hcW]
    exact (setIntegral_mono_on (integrableOn_const (hs := hW_fin)) (hint.mono_set hW_sub)
      hW_open.measurableSet fun x hx ↦ pow_le_pow_left₀ hc_pos.le
        (hV_sub ⟨hx.2, subset_closure hx.1⟩).le _).trans
      ((setIntegral_mono_set hint ((ae_restrict_iff' hopen.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ pow_nonneg (hf_nn x hx) _)) hW_sub.eventuallySubset).trans
        (hpow k))
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have h0 := hstep 0
    simp only [pow_zero, pow_one] at h0; nlinarith
  · let η : ℝ := c / M - 1
    have hη_pos : 0 < η := sub_pos.mpr ((one_lt_div hM_pos).mpr hMc)
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 / μ₀) / η)
    have hdiv : (1 + η) ^ (2 ^ k) ≤ 1 / μ₀ := by
      rw [show 1 + η = c / M by dsimp [η]; ring, div_pow,
        div_le_div_iff₀ (pow_pos hM_pos _) hμ₀_pos]
      linarith [hstep k]
    have hbern := one_add_nat_mul_le_pow hη_pos.le (2 ^ k)
    have hk_le : (k : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hgt_inv : 1 / μ₀ < (k : ℝ) * η := (div_lt_iff₀ hη_pos).mp hk
    have hmul_le := mul_le_mul_of_nonneg_right hk_le hη_pos.le
    linarith

private lemma pow_le_one_add_pow_of_le {s : ℝ} (hs : 0 ≤ s) {a b : ℕ} (hab : a ≤ b) :
    s ^ a ≤ 1 + s ^ b := by
  rcases le_total s 1 with hle | hge
  · linarith [pow_le_one₀ (n := a) hs hle, pow_nonneg hs b]
  · linarith [pow_le_pow_right₀ hge hab]

private lemma screenedNeumann_dyadic_step {D : GaussGreenBundle 2}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {δ γ M₀ C₀ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (hC₀ : 0 < C₀)
    (hgn4 : ∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V → ∀ {K ε : ℝ}, 0 < K → 0 < ε →
      K * Real.sqrt (∫ x in D.interiorSet, V x ^ 4) ≤
        ε * (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2) +
          C₀ * (K + K ^ 2 / ε + K ^ 4 / ε ^ 3) * (∫ x in D.interiorSet, |V x|) ^ 2)
    {g w : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : ContinuousOn g (closure D.interiorSet))
    (hg_nn : ∀ x ∈ D.interiorSet, 0 ≤ g x)
    (hg_l2 : ∫ x in D.interiorSet, g x ^ 2 ≤ M₀)
    (hg_int1 : ∫ x in D.interiorSet, g x ≤ Real.sqrt (volume.real D.interiorSet) * Real.sqrt M₀)
    (hw_nn : ∀ x ∈ closure D.interiorSet, 0 ≤ w x)
    (hw_sol : IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * g x) w) (k : ℕ) :
    let K := γ * Real.sqrt M₀ + 1
    let A_w := 1 + (γ * Real.sqrt (volume.real D.interiorSet) * Real.sqrt M₀ +
      C₀ * (K + K ^ 2 + K ^ 4)) / δ
    max 1 (∫ x in D.interiorSet, w x ^ (2 ^ (k + 1))) ≤
      A_w * (8 : ℝ) ^ (k + 1) * (max 1 (∫ x in D.interiorSet, w x ^ (2 ^ k))) ^ 2 := by
  intro K A_w
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := D.interiorSet
  obtain ⟨hw2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hw_sol
  have hw1 : ContDiff ℝ 1 w := hw2.of_le (by norm_num)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hAw_ge1 : 1 ≤ A_w := by
    have hnum : 0 ≤ (γ * Real.sqrt (volume.real Ω) * Real.sqrt M₀ +
        C₀ * (K + K ^ 2 + K ^ 4)) / δ := by positivity
    dsimp [A_w, Ω] at hnum ⊢; linarith
  let Nk : ℝ := max 1 (∫ x in Ω, w x ^ (2 ^ k))
  have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hNk2_ge1 : 1 ≤ Nk ^ 2 := one_le_pow₀ (le_max_left 1 _)
  refine max_le ?_ ?_
  · have h1 := mul_le_mul hAw_ge1 h8_ge1 zero_le_one (zero_le_one.trans hAw_ge1)
    simpa [Nk] using mul_le_mul h1 hNk2_ge1 zero_le_one (by positivity)
  · let m : ℕ := 2 ^ k
    have hm_ge1 : 1 ≤ m := Nat.one_le_two_pow
    let q : ℕ := 2 * m - 1
    let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x ^ m
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x ^ q
    have hW1 : ContDiff ℝ 1 W := hw1.pow m
    have hψ1 : ContDiff ℝ 1 ψ := hw1.pow q
    have hcont_int {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
        IntegrableOn f Ω volume :=
      integrableOn_of_continuousOn_closure_bdd hbdd hf.continuousOn
    have hgreen := integral_gaussGreen_test_eq_zero hopen hbdd hGG hψ1 hw2 hbc
    have hint_gψ := hcont_int (f := fun x ↦ ⟪gradient ψ x, gradient w x⟫_ℝ)
      ((contDiff_gradient (k := 0) hψ1).continuous.inner
        (contDiff_gradient (k := 0) hw1).continuous)
    have hint_gW := hcont_int (f := fun x ↦ ‖gradient W x‖ ^ 2)
      ((contDiff_gradient (k := 0) hW1).continuous.norm.pow 2)
    have hint_lap := hcont_int (f := fun x ↦ ψ x * Δ w x)
      (hψ1.continuous.mul (continuous_laplacian_of_contDiff hw2))
    have hint_W2 := hcont_int (f := fun x ↦ W x ^ 2) (hW1.continuous.pow 2)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
    have hgrad_le : (1 / (m : ℝ)) * (∫ x in Ω, ‖gradient W x‖ ^ 2) ≤
        ∫ x in Ω, ⟪gradient ψ x, gradient w x⟫_ℝ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_gW.const_mul _) hint_gψ hopen.measurableSet fun x hx ↦ ?_
      have hwx : 0 ≤ w x := hw_nn x (subset_closure hx)
      change (1 / (m : ℝ)) * ‖gradient (fun y ↦ w y ^ m) x‖ ^ 2 ≤
        ⟪gradient (fun y ↦ w y ^ q) x, gradient w x⟫_ℝ
      rw [gradient_pow_nat_eq q (hw1.differentiable one_ne_zero) x,
        gradient_pow_nat_eq m (hw1.differentiable one_ne_zero) x,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hwx _)),
        mul_pow, mul_pow, ← pow_mul, mul_comm (m - 1) 2,
        ← (by omega : q - 1 = 2 * (m - 1))]
      have hcancel : (1 / (m : ℝ)) * ((m : ℝ) ^ 2 * w x ^ (q - 1) * ‖gradient w x‖ ^ 2) =
          (m : ℝ) * (w x ^ (q - 1) * ‖gradient w x‖ ^ 2) := by field_simp [hm_pos.ne']
      have hm_le_q : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : m ≤ q)
      linarith [mul_le_mul_of_nonneg_right hm_le_q
        (mul_nonneg (pow_nonneg hwx (q - 1)) (sq_nonneg ‖gradient w x‖))]
    have hibp : (∫ x in Ω, ⟪gradient ψ x, gradient w x⟫_ℝ) + δ * ∫ x in Ω, W x ^ 2 =
        γ * ∫ x in Ω, g x * ψ x := by
      have h1 : (∫ x in Ω, -(ψ x * Δ w x)) + ∫ x in Ω, δ * W x ^ 2 =
          ∫ x in Ω, ψ x * (-Δ w x + δ * w x) := by
        rw [← integral_add hint_lap.fun_neg (hint_W2.const_mul δ)]
        refine setIntegral_congr_fun hopen.measurableSet fun x _ ↦ ?_
        dsimp only [ψ, W]
        have hpow : w x ^ q * w x = (w x ^ m) ^ 2 := by
          rw [← pow_succ, (by omega : q + 1 = 2 * m), mul_comm 2 m, pow_mul]
        rw [← hpow]; ring
      have h2 : ∫ x in Ω, ψ x * (-Δ w x + δ * w x) = γ * ∫ x in Ω, g x * ψ x := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hopen.measurableSet fun x hx ↦ by rw [hpde x hx]; ring
      rw [integral_neg, integral_const_mul] at h1; linarith
    have hrhs_le : γ * ∫ x in Ω, g x * ψ x ≤
        γ * Real.sqrt (volume.real Ω) * Real.sqrt M₀ + K * Real.sqrt (∫ x in Ω, W x ^ 4) := by
      have hint_g : IntegrableOn g Ω volume := integrableOn_of_continuousOn_closure_bdd hbdd hg_cont
      have hint_gψ_f : IntegrableOn (fun x ↦ g x * ψ x) Ω volume :=
        integrableOn_of_continuousOn_closure_bdd hbdd (hg_cont.mul hψ1.continuous.continuousOn)
      have hint_gW2 : IntegrableOn (fun x ↦ g x * W x ^ 2) Ω volume :=
        integrableOn_of_continuousOn_closure_bdd hbdd
          (hg_cont.mul (hW1.continuous.pow 2).continuousOn)
      have hint_sum : IntegrableOn (fun x ↦ g x + g x * W x ^ 2) Ω volume := hint_g.add hint_gW2
      have hpt_le : ∫ x in Ω, g x * ψ x ≤ (∫ x in Ω, g x) + ∫ x in Ω, g x * W x ^ 2 := by
        rw [← integral_add hint_g hint_gW2]
        refine setIntegral_mono_on hint_gψ_f hint_sum hopen.measurableSet fun x hx ↦ ?_
        have hwx : 0 ≤ w x := hw_nn x (subset_closure hx)
        have hpow_le : ψ x ≤ 1 + W x ^ 2 := by
          dsimp only [ψ, W]; rw [← pow_mul]; exact pow_le_one_add_pow_of_le hwx (by omega)
        nlinarith [hg_nn x hx]
      have hcs_gW : ∫ x in Ω, g x * W x ^ 2 ≤ Real.sqrt M₀ * Real.sqrt (∫ x in Ω, W x ^ 4) := by
        have h := setIntegral_mul_le_sqrt_mul_sqrt (f := g) (g := fun x ↦ W x ^ 2)
          hopen.measurableSet hbdd hg_cont (hW1.continuous.pow 2).continuousOn hg_nn
          (fun _ _ ↦ sq_nonneg _)
        have hr : ∫ x in Ω, (W x ^ 2) ^ 2 = ∫ x in Ω, W x ^ 4 :=
          setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ by ring
        rw [hr] at h
        exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg_l2) (Real.sqrt_nonneg _))
      have hmul_γ := mul_le_mul_of_nonneg_left (hpt_le.trans (add_le_add hg_int1 hcs_gW)) hγ
      have hK_extra : 0 ≤ Real.sqrt (∫ x in Ω, W x ^ 4) := Real.sqrt_nonneg _
      dsimp only [K]; linarith
    have habs_W : ∫ x in Ω, |W x| = ∫ x in Ω, w x ^ (2 ^ k) :=
      setIntegral_congr_fun hopen.measurableSet fun x hx ↦
        abs_of_nonneg (pow_nonneg (hw_nn x (subset_closure hx)) _)
    have hgn_step := hgn4 W hW1 hK_pos (div_pos zero_lt_one hm_pos)
    rw [habs_W] at hgn_step
    have hcoeff_m : K + K ^ 2 / (1 / (m : ℝ)) + K ^ 4 / (1 / (m : ℝ)) ^ 3 ≤
        (K + K ^ 2 + K ^ 4) * (8 : ℝ) ^ (k + 1) := by
      have hm_eq : (m : ℝ) = (2 : ℝ) ^ k := by dsimp [m]; norm_cast
      have hdiv1 : K ^ 2 / (1 / (m : ℝ)) = K ^ 2 * (2 : ℝ) ^ k := by rw [hm_eq]; field_simp
      have hdiv3 : K ^ 4 / (1 / (m : ℝ)) ^ 3 = K ^ 4 * (8 : ℝ) ^ k := by
        rw [hm_eq]
        have h28 : ((2 : ℝ) ^ k) ^ 3 = (8 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
        field_simp; linarith
      rw [hdiv1, hdiv3]
      have h2_le8 : (2 : ℝ) ^ k ≤ (8 : ℝ) ^ (k + 1) :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 8) k).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      have h8_le8 : (8 : ℝ) ^ k ≤ (8 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      nlinarith [sq_pos_of_pos hK_pos, pow_pos hK_pos 4]
    have hW2_eq : ∫ x in Ω, W x ^ 2 = ∫ x in Ω, w x ^ (2 ^ (k + 1)) :=
      setIntegral_congr_fun hopen.measurableSet fun x _ ↦ by
        dsimp only [W, m]; rw [← pow_mul, ← pow_succ]
    have hNk_sq : (∫ x in Ω, w x ^ (2 ^ k)) ^ 2 ≤ Nk ^ 2 :=
      pow_le_pow_left₀ (setIntegral_nonneg hopen.measurableSet fun x hx ↦
        pow_nonneg (hw_nn x (subset_closure hx)) _) (le_max_right 1 _) 2
    have hδ_bound : δ * ∫ x in Ω, w x ^ (2 ^ (k + 1)) ≤
        (γ * Real.sqrt (volume.real Ω) * Real.sqrt M₀ + C₀ * (K + K ^ 2 + K ^ 4)) *
          (8 : ℝ) ^ (k + 1) * Nk ^ 2 := by
      rw [← hW2_eq]
      have hm1 : C₀ * (K + K ^ 2 / (1 / (m : ℝ)) + K ^ 4 / (1 / (m : ℝ)) ^ 3) *
          (∫ x in Ω, w x ^ (2 ^ k)) ^ 2 ≤
          C₀ * (K + K ^ 2 + K ^ 4) * (8 : ℝ) ^ (k + 1) * Nk ^ 2 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hcoeff_m hC₀.le) hNk_sq
          (sq_nonneg _) (by positivity)).trans_eq (by ring)
      have hm2 : γ * Real.sqrt (volume.real Ω) * Real.sqrt M₀ ≤
          γ * Real.sqrt (volume.real Ω) * Real.sqrt M₀ * ((8 : ℝ) ^ (k + 1) * Nk ^ 2) :=
        (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h8_ge1 hNk2_ge1))
      dsimp only [Ω] at hgn_step ⊢; linarith
    have hdiv_δ := ((le_div_iff₀' hδ).mpr hδ_bound).trans_eq (by ring :
      (γ * Real.sqrt (volume.real Ω) * Real.sqrt M₀ + C₀ * (K + K ^ 2 + K ^ 4)) *
        (8 : ℝ) ^ (k + 1) * Nk ^ 2 / δ =
      ((γ * Real.sqrt (volume.real Ω) * Real.sqrt M₀ + C₀ * (K + K ^ 2 + K ^ 4)) / δ) *
        (8 : ℝ) ^ (k + 1) * Nk ^ 2)
    have hextra : 0 ≤ (8 : ℝ) ^ (k + 1) * Nk ^ 2 := by positivity
    dsimp only [A_w, Nk, Ω] at hdiv_δ hextra ⊢; linarith

/-- **Planar screened elliptic $L^2 \to L^\infty$ Moser iteration**: on any bounded Lipschitz
Gauss--Green domain $D$ in $\mathbb{R}^2$ with $\delta > 0$, $\gamma \ge 0$, and $M_0 \in
\mathbb{R}$, there exists $W_\infty \ge 0$ depending only on $D, \delta, \gamma, M_0$ such that
every nonnegative source $g \in C^0(\overline{\Omega})$ with $\int_\Omega g^2 \le M_0$ and every
classical solution $w$ of $-\Delta w + \delta w = \gamma g$ with homogeneous Neumann boundary
condition satisfy $0 \le w \le W_\infty$ on $\overline{\Omega}$. -/
theorem exists_planar_screenedNeumann_linfty_of_l2 {D : GaussGreenBundle 2}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hΩ : IsBoundedLipschitzDomain D.interiorSet)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (M₀ : ℝ) :
    ∃ W_inf : ℝ, 0 ≤ W_inf ∧
      ∀ {g w : EuclideanSpace ℝ (Fin 2) → ℝ},
        ContinuousOn g (closure D.interiorSet) →
        (∀ x ∈ D.interiorSet, 0 ≤ g x) →
        (∫ x in D.interiorSet, g x ^ 2 ≤ M₀) →
        IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * g x) w →
        ∀ x ∈ closure D.interiorSet, 0 ≤ w x ∧ w x ≤ W_inf := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := D.interiorSet
  have hopen : IsOpen Ω := hΩ.isOpen
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨C₀, hC₀, _, _, hgn4⟩ := exists_planar_ladyzhenskaya_and_absorption hΩ
  let K : ℝ := γ * Real.sqrt M₀ + 1
  let vol : ℝ := volume.real Ω
  let A_w : ℝ := 1 + (γ * Real.sqrt vol * Real.sqrt M₀ + C₀ * (K + K ^ 2 + K ^ 4)) / δ
  have hAw_ge1 : 1 ≤ A_w := by
    have hnum : 0 ≤ (γ * Real.sqrt vol * Real.sqrt M₀ + C₀ * (K + K ^ 2 + K ^ 4)) / δ := by
      dsimp [K]; positivity
    dsimp [A_w]; linarith
  let N0_max : ℝ := 1 + (γ / δ) * (Real.sqrt vol * Real.sqrt M₀)
  have hN0_ge1 : 1 ≤ N0_max := by
    have hterm : 0 ≤ (γ / δ) * (Real.sqrt vol * Real.sqrt M₀) := by positivity
    dsimp [N0_max]; linarith
  let W_inf : ℝ := 8 ^ 2 * A_w * N0_max
  have hW_nn : 0 ≤ W_inf := by positivity
  refine ⟨W_inf, hW_nn, fun {g w} hg_cont hg_nn hg_l2 hw_sol ↦ ?_⟩
  have hw_nn := nonneg_of_isClassicalScreenedNeumannSolution hopen hbdd hGG hδ hγ hg_nn hw_sol
  obtain ⟨hw2, hpde, hbc⟩ := isClassicalScreenedNeumannSolution_iff.mp hw_sol
  have hg_int1 : ∫ x in Ω, g x ≤ Real.sqrt vol * Real.sqrt M₀ := by
    have hcs := setIntegral_mul_le_sqrt_mul_sqrt (f := fun _ ↦ 1) (g := g)
      hopen.measurableSet hbdd continuousOn_const hg_cont (fun _ _ ↦ zero_le_one) hg_nn
    have hl : ∫ x in Ω, (1 : ℝ) * g x = ∫ x in Ω, g x :=
      setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ one_mul _
    have hr1 : ∫ _ in Ω, (1 : ℝ) ^ 2 = vol := by simp [vol]
    rw [hl, hr1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_l2) (Real.sqrt_nonneg _))
  let N : ℕ → ℝ := fun k ↦ max 1 (∫ x in Ω, w x ^ (2 ^ k))
  have hN0_le : N 0 ≤ N0_max := by
    refine max_le hN0_ge1 ?_
    simp only [pow_zero, pow_one]
    have hgreen0 := integral_gaussGreen_test_eq_zero hopen hbdd hGG
      (contDiff_const (c := (1 : ℝ))) hw2 hbc
    have hg0 :
        ∫ x in Ω, ⟪gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x, gradient w x⟫_ℝ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        have hz : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x = 0 :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by simp)
        rw [hz, inner_zero_left]
    have hlap0 : ∫ x in Ω, Δ w x = 0 := by
      have h1 : ∫ x in Ω, (1 : ℝ) * Δ w x = ∫ x in Ω, Δ w x :=
        setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ one_mul _
      linarith
    have hint_lap : IntegrableOn (Δ w) Ω volume :=
      integrableOn_of_continuousOn_closure_bdd hbdd
        (continuous_laplacian_of_contDiff hw2).continuousOn
    have hint_w : IntegrableOn w Ω volume :=
      integrableOn_of_continuousOn_closure_bdd hbdd hw2.continuous.continuousOn
    have hbal : δ * ∫ x in Ω, w x = γ * ∫ x in Ω, g x := by
      have heq : ∫ x in Ω, (-Δ w x + δ * w x) = ∫ x in Ω, (γ * g x) :=
        setIntegral_congr_fun hopen.measurableSet fun x hx ↦ hpde x hx
      rw [integral_add hint_lap.fun_neg (hint_w.const_mul δ), integral_neg, hlap0, neg_zero,
        zero_add, integral_const_mul, integral_const_mul] at heq
      exact heq
    have hdiv := (le_div_iff₀' hδ).mpr (hbal.le.trans (mul_le_mul_of_nonneg_left hg_int1 hγ))
    have hrw : γ * (Real.sqrt vol * Real.sqrt M₀) / δ =
        (γ / δ) * (Real.sqrt vol * Real.sqrt M₀) := by ring
    dsimp only [N0_max]; linarith
  have hstep : ∀ k : ℕ, N (k + 1) ≤ A_w * (8 : ℝ) ^ (k + 1) * N k ^ 2 := fun k ↦
    screenedNeumann_dyadic_step hGG hopen hbdd hδ hγ hC₀ hgn4 hg_cont hg_nn hg_l2 hg_int1
      hw_nn hw_sol k
  have hrec : ∀ k : ℕ, ∫ x in Ω, w x ^ (2 ^ k) ≤ W_inf ^ (2 ^ k) := fun k ↦ by
    have hd := dyadic_moser_recursion (N := N) (by norm_num : (1 : ℝ) ≤ 8) hAw_ge1
      (fun j ↦ zero_le_one.trans (le_max_left 1 _)) hstep k
    have hbase_le : 8 ^ 2 * A_w * N 0 ≤ W_inf :=
      mul_le_mul_of_nonneg_left hN0_le (by positivity)
    exact (le_max_right 1 _).trans (hd.trans (pow_le_pow_left₀ (by positivity) hbase_le (2 ^ k)))
  have hw_le := le_on_closure_of_integral_pow_two_pow_le hopen hbdd
    hw2.continuous.continuousOn (fun x hx ↦ hw_nn x (subset_closure hx)) hW_nn hrec
  exact fun x hx ↦ ⟨hw_nn x hx, hw_le x hx⟩

/-- Smooth $C^{2,\theta}$ Neumann domain specialization of
`exists_planar_screenedNeumann_linfty_of_l2`. -/
theorem IsSmoothNeumannDomain.exists_planar_screenedNeumann_linfty_of_l2 {θ : ℝ}
    {D : GaussGreenBundle 2} (hD : IsSmoothNeumannDomain θ D)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (M₀ : ℝ) :
    ∃ W_inf : ℝ, 0 ≤ W_inf ∧
      ∀ {g w : EuclideanSpace ℝ (Fin 2) → ℝ},
        ContinuousOn g (closure D.interiorSet) →
        (∀ x ∈ D.interiorSet, 0 ≤ g x) →
        (∫ x in D.interiorSet, g x ^ 2 ≤ M₀) →
        IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * g x) w →
        ∀ x ∈ closure D.interiorSet, 0 ≤ w x ∧ w x ≤ W_inf :=
  PaperLib.Analysis.PDE.ParabolicChemotaxis.exists_planar_screenedNeumann_linfty_of_l2
    hD.isGaussGreen (IsSmoothNeumannDomain.isBoundedLipschitzDomain hD) hδ hγ M₀

end EllipticMoser

/-! ### Section 3: Planar Parabolic Moser--Alikakos $L^2 \to L^\infty$ Bootstrap -/

section ParabolicMoserBootstrap

private lemma parabolic_moser_absorb_algebra {α χ ξ δ M₀ W_inf C₀ dI Ip G U4 Ik : ℝ} (k : ℕ)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ) (hW_nn : 0 ≤ W_inf) (hC₀ : 0 < C₀)
    (hibp : dI + Ip + 2 * G ≤
      ((2 ^ (k + 1) : ℕ) : ℝ) * α * χ * Real.sqrt M₀ * Real.sqrt U4 +
        (((2 ^ (k + 1) : ℕ) : ℝ) * ξ * δ * W_inf + 1) * Ip)
    (habs4 : ∀ K : ℝ, 0 < K → K * Real.sqrt U4 ≤ G + C₀ * (K + K ^ 2 + K ^ 4) * Ik ^ 2)
    (habs2 : ∀ K : ℝ, 0 < K → K * Ip ≤ G + C₀ * (K + K ^ 2) * Ik ^ 2) :
    dI + Ip ≤ C₀ * (2 * (α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1) +
        2 * (α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1) ^ 2 +
        (α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1) ^ 4) * (16 : ℝ) ^ (k + 1) * Ik ^ 2 := by
  let Λ : ℝ := α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1
  let pr : ℝ := ((2 ^ (k + 1) : ℕ) : ℝ)
  have hpr_ge1 : 1 ≤ pr := by dsimp [pr]; exact_mod_cast (Nat.one_le_two_pow (n := k + 1))
  let K₁ : ℝ := pr * α * χ * Real.sqrt M₀ + 1
  let K₂ : ℝ := pr * ξ * δ * W_inf + 1
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hg4 := habs4 K₁ hK₁_pos
  have hg2 := habs2 K₂ hK₂_pos
  have hextra4 : pr * α * χ * Real.sqrt M₀ * Real.sqrt U4 ≤ K₁ * Real.sqrt U4 := by
    have hs : 0 ≤ Real.sqrt U4 := Real.sqrt_nonneg _
    dsimp [K₁]; linarith
  have hraw : dI + Ip ≤ C₀ * ((K₁ + K₁ ^ 2 + K₁ ^ 4) + (K₂ + K₂ ^ 2)) * Ik ^ 2 := by
    dsimp only [pr, K₂] at hibp hextra4 hg2 ⊢; linarith
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hK₁_le : K₁ ≤ Λ * pr := by
    have h1 : 0 ≤ ξ * δ * W_inf * pr := by positivity
    dsimp [K₁, Λ]; nlinarith
  have hK₂_le : K₂ ≤ Λ * pr := by
    have h1 : 0 ≤ α * χ * Real.sqrt M₀ * pr := by positivity
    dsimp [K₂, Λ]; nlinarith
  have hpr4 : pr ^ 4 = (16 : ℝ) ^ (k + 1) := by
    have hpr_eq : pr = (2 : ℝ) ^ (k + 1) := by dsimp [pr]; norm_cast
    rw [hpr_eq, ← pow_mul, mul_comm (k + 1) 4, pow_mul]; norm_num
  have hpoly : (K₁ + K₁ ^ 2 + K₁ ^ 4) + (K₂ + K₂ ^ 2) ≤
      (2 * Λ + 2 * Λ ^ 2 + Λ ^ 4) * (16 : ℝ) ^ (k + 1) := by
    have hp2 : pr ^ 2 ≤ pr ^ 4 := pow_le_pow_right₀ hpr_ge1 (by decide)
    have : pr ≤ pr ^ 4 := by simpa using pow_le_pow_right₀ hpr_ge1 (by decide : 1 ≤ 4)
    have hK₁_2 : K₁ ^ 2 ≤ Λ ^ 2 * pr ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hK₁_pos.le hK₁_le 2
    have hK₁_4 : K₁ ^ 4 ≤ Λ ^ 4 * pr ^ 4 := by
      simpa [mul_pow] using pow_le_pow_left₀ hK₁_pos.le hK₁_le 4
    have hK₂_2 : K₂ ^ 2 ≤ Λ ^ 2 * pr ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hK₂_pos.le hK₂_le 2
    rw [← hpr4]; nlinarith [sq_pos_of_pos hΛ_pos, pow_pos hΛ_pos 4]
  calc dI + Ip ≤ C₀ * ((K₁ + K₁ ^ 2 + K₁ ^ 4) + (K₂ + K₂ ^ 2)) * Ik ^ 2 := hraw
    _ ≤ C₀ * ((2 * Λ + 2 * Λ ^ 2 + Λ ^ 4) * (16 : ℝ) ^ (k + 1)) * Ik ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC₀.le) (sq_nonneg Ik)
    _ = C₀ * (2 * Λ + 2 * Λ ^ 2 + Λ ^ 4) * (16 : ℝ) ^ (k + 1) * Ik ^ 2 := by ring

private lemma chemotaxis_flux_power_ibp {D : GaussGreenBundle 2}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {χ ξ : ℝ} {ut vt wt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu2 : ContDiff ℝ 2 ut) (hv2 : ContDiff ℝ 2 vt) (hw2 : ContDiff ℝ 2 wt)
    (hbc_J : ∀ x ∈ D.boundarySet, ⟪chemotaxisFlux χ ξ ut vt wt x, D.outwardNormal x⟫_ℝ = 0)
    (hut_nn : ∀ x ∈ closure D.interiorSet, 0 ≤ ut x) (k : ℕ) :
    ∫ x in D.interiorSet, ((2 ^ (k + 1) : ℕ) : ℝ) * ut x ^ (2 ^ (k + 1) - 1) *
        chemotaxisParabolicRHS χ ξ ut vt wt x ≤
      -2 * (∫ x in D.interiorSet, ‖gradient (fun y ↦ ut y ^ (2 ^ k)) x‖ ^ 2) +
        ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * χ *
          (∫ x in D.interiorSet, ⟪gradient (fun y ↦ ut y ^ (2 ^ (k + 1))) x, gradient vt x⟫_ℝ) -
        ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * ξ *
          (∫ x in D.interiorSet, ⟪gradient (fun y ↦ ut y ^ (2 ^ (k + 1))) x, gradient wt x⟫_ℝ) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := D.interiorSet
  have hu1 : ContDiff ℝ 1 ut := hu2.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 vt := hv2.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 wt := hw2.of_le (by norm_num)
  let m : ℕ := 2 ^ k
  have hm_ge1 : 1 ≤ m := Nat.one_le_two_pow
  let p : ℕ := 2 ^ (k + 1)
  have hp_eq : p = 2 * m := by dsimp [p, m]; rw [pow_succ]; ring
  let q : ℕ := p - 1
  have hq1 : q + 1 = p := by omega
  have hq_sub : q - 1 = 2 * (m - 1) := by omega
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ut x ^ m
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ut x ^ q
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := chemotaxisFlux χ ξ ut vt wt
  have hU1 : ContDiff ℝ 1 U := hu1.pow m
  have hψ1 : ContDiff ℝ 1 ψ := hu1.pow q
  have hJ1 : ContDiff ℝ 1 J := contDiff_chemotaxisFlux χ ξ hu2 hv2 hw2
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  obtain ⟨_, _, hgreen_J⟩ := hgg.2.2.2.2.2.2.2 (fun y ↦ ψ y • J y) (hψ1.smul hJ1)
  have hbnd_J : ∫ x in frontier Ω, ⟪ψ x • J x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    rw [← hgg.2.1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [real_inner_smul_left, hbc_J x hx, mul_zero]
  have hcont_int {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) : IntegrableOn f Ω volume :=
    integrableOn_of_continuousOn_closure_bdd hbdd hf.continuousOn
  have hint_gJ := hcont_int ((contDiff_gradient (k := 0) hψ1).continuous.inner hJ1.continuous)
  have hint_rhs : IntegrableOn (fun x ↦ ψ x * chemotaxisParabolicRHS χ ξ ut vt wt x) Ω volume := by
    have hcont_rhs : Continuous (chemotaxisParabolicRHS χ ξ ut vt wt) := by
      rw [chemotaxisParabolicRHS_def, fderivDivergence_def]
      exact continuous_finsetSum _ fun j _ ↦
        (((EuclideanSpace.proj j :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hJ1).continuous_fderiv
          one_ne_zero).clm_apply continuous_const
    exact hcont_int (hψ1.continuous.mul hcont_rhs)
  have hibp_J : (∫ x in Ω, ⟪gradient ψ x, J x⟫_ℝ) +
      ∫ x in Ω, ψ x * chemotaxisParabolicRHS χ ξ ut vt wt x = 0 := by
    rw [← integral_add hint_gJ hint_rhs]
    refine (setIntegral_congr_fun hopen.measurableSet fun x _ ↦ ?_).trans
      (hgreen_J.trans hbnd_J)
    rw [fderivDivergence_smul_eq hψ1 hJ1 x, chemotaxisParabolicRHS_apply]
  have hmul_p : ∫ x in Ω, (p : ℝ) * ψ x * chemotaxisParabolicRHS χ ξ ut vt wt x =
      ∫ x in Ω, -(p : ℝ) * ⟪gradient ψ x, J x⟫_ℝ := by
    have h1 : ∫ x in Ω, (p : ℝ) * ψ x * chemotaxisParabolicRHS χ ξ ut vt wt x =
        (p : ℝ) * ∫ x in Ω, ψ x * chemotaxisParabolicRHS χ ξ ut vt wt x := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ by ring
    rw [h1, integral_const_mul]; nlinarith
  have hpt_decomp : ∀ x ∈ Ω, -(p : ℝ) * ⟪gradient ψ x, J x⟫_ℝ ≤
      -2 * ‖gradient U x‖ ^ 2 +
        (q : ℝ) * χ * ⟪gradient (fun y ↦ ut y ^ p) x, gradient vt x⟫_ℝ -
        (q : ℝ) * ξ * ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ := by
    intro x hx
    have hux : 0 ≤ ut x := hut_nn x (subset_closure hx)
    have hexp_J : (p : ℝ) * ⟪gradient ψ x, J x⟫_ℝ =
        (p : ℝ) * (q : ℝ) * ut x ^ (q - 1) * ‖gradient ut x‖ ^ 2 -
          (q : ℝ) * χ * ⟪gradient (fun y ↦ ut y ^ p) x, gradient vt x⟫_ℝ +
          (q : ℝ) * ξ * ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ := by
      change (p : ℝ) * ⟪gradient (fun y ↦ ut y ^ q) x, chemotaxisFlux χ ξ ut vt wt x⟫_ℝ = _
      rw [gradient_pow_nat_eq q (hu1.differentiable one_ne_zero) x,
        gradient_pow_nat_eq p (hu1.differentiable one_ne_zero) x,
        chemotaxisFlux_apply, inner_add_right, inner_sub_right]
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hpow_q : ut x ^ (q - 1) * ut x = ut x ^ (p - 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      rw [← hpow_q]; ring
    have hdiff_ge : 2 * ‖gradient U x‖ ^ 2 ≤
        (p : ℝ) * (q : ℝ) * ut x ^ (q - 1) * ‖gradient ut x‖ ^ 2 := by
      change 2 * ‖gradient (fun y ↦ ut y ^ m) x‖ ^ 2 ≤ _
      rw [gradient_pow_nat_eq m (hu1.differentiable one_ne_zero) x, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hux _)),
        mul_pow, mul_pow, ← pow_mul, mul_comm (m - 1) 2, ← hq_sub]
      have hm_ineq : 2 * (m : ℝ) ^ 2 ≤ (p : ℝ) * (q : ℝ) := by
        have hp_c : (p : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hp_eq
        have hq_c : (q : ℝ) = 2 * (m : ℝ) - 1 := by
          have h1 : (q : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hq1
          linarith
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        rw [hp_c, hq_c]; nlinarith
      linarith [mul_le_mul_of_nonneg_right hm_ineq
        (mul_nonneg (pow_nonneg hux (q - 1)) (sq_nonneg ‖gradient ut x‖))]
    linarith
  have hup1 : ContDiff ℝ 1 (fun y ↦ ut y ^ p) := hu1.pow p
  have hi1 := (hcont_int (f := fun x ↦ ‖gradient U x‖ ^ 2)
    ((contDiff_gradient (k := 0) hU1).continuous.norm.pow 2)).const_mul (-2)
  have hi2 := (hcont_int (f := fun x ↦ ⟪gradient (fun y ↦ ut y ^ p) x, gradient vt x⟫_ℝ)
    ((contDiff_gradient (k := 0) hup1).continuous.inner
      (contDiff_gradient (k := 0) hv1).continuous)).const_mul ((q : ℝ) * χ)
  have hi3 := (hcont_int (f := fun x ↦ ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ)
    ((contDiff_gradient (k := 0) hup1).continuous.inner
      (contDiff_gradient (k := 0) hw1).continuous)).const_mul ((q : ℝ) * ξ)
  have hi12 : IntegrableOn (fun x ↦ -2 * ‖gradient U x‖ ^ 2 +
      (q : ℝ) * χ * ⟪gradient (fun y ↦ ut y ^ p) x, gradient vt x⟫_ℝ) Ω volume := hi1.add hi2
  have hi123 : IntegrableOn (fun x ↦ -2 * ‖gradient U x‖ ^ 2 +
      (q : ℝ) * χ * ⟪gradient (fun y ↦ ut y ^ p) x, gradient vt x⟫_ℝ -
      (q : ℝ) * ξ * ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ) Ω volume := hi12.sub hi3
  change ∫ x in Ω, (p : ℝ) * ψ x * chemotaxisParabolicRHS χ ξ ut vt wt x ≤ _
  rw [hmul_p]
  refine (setIntegral_mono_on (hint_gJ.const_mul (-(p : ℝ))) hi123
    hopen.measurableSet hpt_decomp).trans_eq ?_
  rw [integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul, integral_const_mul]

private lemma chemotaxis_parabolic_lp_slice_le {D : GaussGreenBundle 2}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {α β γ δ χ ξ M₀ W_inf C₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ)
    (hW_nn : 0 ≤ W_inf) (hC₀ : 0 < C₀)
    (hgn2 : ∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V → ∀ {K ε : ℝ}, 0 < K → 0 < ε →
      K * (∫ x in D.interiorSet, V x ^ 2) ≤ ε * (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2) +
        C₀ * (K + K ^ 2 / ε) * (∫ x in D.interiorSet, |V x|) ^ 2)
    (hgn4 : ∀ V : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 V → ∀ {K ε : ℝ}, 0 < K → 0 < ε →
      K * Real.sqrt (∫ x in D.interiorSet, V x ^ 4) ≤
        ε * (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2) +
          C₀ * (K + K ^ 2 / ε + K ^ 4 / ε ^ 3) * (∫ x in D.interiorSet, |V x|) ^ 2)
    {ut vt wt : EuclideanSpace ℝ (Fin 2) → ℝ} (hu2 : ContDiff ℝ 2 ut)
    (hvs : IsClassicalScreenedNeumannSolution D β (fun x ↦ α * ut x) vt)
    (hws : IsClassicalScreenedNeumannSolution D δ (fun x ↦ γ * ut x) wt)
    (hbc_J : ∀ x ∈ D.boundarySet, ⟪chemotaxisFlux χ ξ ut vt wt x, D.outwardNormal x⟫_ℝ = 0)
    (hut_nn : ∀ x ∈ closure D.interiorSet, 0 ≤ ut x)
    (hvt_nn : ∀ x ∈ closure D.interiorSet, 0 ≤ vt x)
    (hwt_le : ∀ x ∈ closure D.interiorSet, wt x ≤ W_inf)
    (hut_l2 : ∫ x in D.interiorSet, ut x ^ 2 ≤ M₀) (k : ℕ) :
    (∫ x in D.interiorSet, ((2 ^ (k + 1) : ℕ) : ℝ) * ut x ^ (2 ^ (k + 1) - 1) *
        chemotaxisParabolicRHS χ ξ ut vt wt x) + (∫ x in D.interiorSet, ut x ^ (2 ^ (k + 1))) ≤
      C₀ * (2 * (α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1) +
          2 * (α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1) ^ 2 +
          (α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1) ^ 4) *
        (16 : ℝ) ^ (k + 1) * (∫ x in D.interiorSet, ut x ^ (2 ^ k)) ^ 2 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := D.interiorSet
  obtain ⟨hv2, hpde_v, hbc_v⟩ := isClassicalScreenedNeumannSolution_iff.mp hvs
  obtain ⟨hw2, hpde_w, hbc_w⟩ := isClassicalScreenedNeumannSolution_iff.mp hws
  have hu1 : ContDiff ℝ 1 ut := hu2.of_le (by norm_num)
  let m : ℕ := 2 ^ k
  let p : ℕ := 2 ^ (k + 1)
  have hp_eq : p = 2 * m := by dsimp [p, m]; rw [pow_succ]; ring
  let q : ℕ := p - 1
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ut x ^ m
  have hU1 : ContDiff ℝ 1 U := hu1.pow m
  have hup1 : ContDiff ℝ 1 (fun y ↦ ut y ^ p) := hu1.pow p
  have hcont_int {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) : IntegrableOn f Ω volume :=
    integrableOn_of_continuousOn_closure_bdd hbdd hf.continuousOn
  have hint_rhs_bound := chemotaxis_flux_power_ibp hGG hopen hbdd hu2 hv2 hw2 hbc_J hut_nn k
  have hgreen_v := integral_gaussGreen_test_eq_zero hopen hbdd hGG hup1 hv2 hbc_v
  have hgreen_w := integral_gaussGreen_test_eq_zero hopen hbdd hGG hup1 hw2 hbc_w
  have hint_up1 := hcont_int (f := fun x ↦ ut x ^ (p + 1)) (hu1.continuous.pow (p + 1))
  have hint_U2 := hcont_int (f := fun x ↦ U x ^ 2) (hU1.continuous.pow 2)
  have hq_le_p : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
  have hv_term : (q : ℝ) * χ * (∫ x in Ω, ⟪gradient (fun y ↦ ut y ^ p) x, gradient vt x⟫_ℝ) ≤
      (p : ℝ) * α * χ * ∫ x in Ω, ut x ^ (p + 1) := by
    have heq : -∫ x in Ω, ut x ^ p * Δ vt x = ∫ x in Ω, ut x ^ p * (α * ut x - β * vt x) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hopen.measurableSet fun x hx ↦ by
        rw [show Δ vt x = β * vt x - α * ut x by linarith [hpde_v x hx]]; ring
    have hint_src_v := hcont_int (f := fun x ↦ ut x ^ p * (α * ut x - β * vt x))
      ((hu1.continuous.pow p).mul
        ((continuous_const.mul hu1.continuous).sub (continuous_const.mul hv2.continuous)))
    have hle_v : ∫ x in Ω, ut x ^ p * (α * ut x - β * vt x) ≤ α * ∫ x in Ω, ut x ^ (p + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_src_v (hint_up1.const_mul α) hopen.measurableSet fun x hx ↦ ?_
      have hβv := mul_nonneg (pow_nonneg (hut_nn x (subset_closure hx)) p)
        (mul_nonneg hβ.le (hvt_nn x (subset_closure hx)))
      have hpow_succ : ut x ^ p * (α * ut x) = α * ut x ^ (p + 1) := by rw [pow_succ]; ring
      linarith
    have hup1_nn : 0 ≤ ∫ x in Ω, ut x ^ (p + 1) :=
      setIntegral_nonneg hopen.measurableSet fun x hx ↦ pow_nonneg (hut_nn x (subset_closure hx)) _
    rw [show ∫ x in Ω, ⟪gradient (fun y ↦ ut y ^ p) x, gradient vt x⟫_ℝ =
      ∫ x in Ω, ut x ^ p * (α * ut x - β * vt x) by linarith]
    linarith [mul_le_mul_of_nonneg_left hle_v (mul_nonneg (Nat.cast_nonneg q) hχ),
      mul_le_mul_of_nonneg_right hq_le_p (by positivity : 0 ≤ α * χ * ∫ x in Ω, ut x ^ (p + 1))]
  have hw_term : -(q : ℝ) * ξ * (∫ x in Ω, ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ) ≤
      (p : ℝ) * ξ * δ * W_inf * ∫ x in Ω, U x ^ 2 := by
    have heq : ∫ x in Ω, ut x ^ p * Δ wt x = ∫ x in Ω, ut x ^ p * (δ * wt x - γ * ut x) :=
      setIntegral_congr_fun hopen.measurableSet fun x hx ↦ by
        rw [show Δ wt x = δ * wt x - γ * ut x by linarith [hpde_w x hx]]
    have hint_src_w := hcont_int (f := fun x ↦ ut x ^ p * (δ * wt x - γ * ut x))
      ((hu1.continuous.pow p).mul
        ((continuous_const.mul hw2.continuous).sub (continuous_const.mul hu1.continuous)))
    have hle_w : ∫ x in Ω, ut x ^ p * (δ * wt x - γ * ut x) ≤ (δ * W_inf) * ∫ x in Ω, U x ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_src_w (hint_U2.const_mul (δ * W_inf)) hopen.measurableSet
        fun x hx ↦ ?_
      have hux : 0 ≤ ut x := hut_nn x (subset_closure hx)
      have hγu : 0 ≤ ut x ^ p * (γ * ut x) := mul_nonneg (pow_nonneg hux p) (mul_nonneg hγ hux)
      have hU2_pt : ut x ^ p = U x ^ 2 := by dsimp [U]; rw [hp_eq, mul_comm 2 m, pow_mul]
      have hδw : ut x ^ p * (δ * wt x) ≤ (δ * W_inf) * U x ^ 2 := by
        rw [hU2_pt, mul_comm (U x ^ 2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hwt_le x (subset_closure hx)) hδ.le) (sq_nonneg _)
      linarith
    have : 0 ≤ ∫ x in Ω, U x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hlap_w : -∫ x in Ω, ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ =
        ∫ x in Ω, ut x ^ p * (δ * wt x - γ * ut x) := by linarith
    rw [show -(q : ℝ) * ξ * (∫ x in Ω, ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ) =
      (q : ℝ) * ξ * (-∫ x in Ω, ⟪gradient (fun y ↦ ut y ^ p) x, gradient wt x⟫_ℝ) by ring, hlap_w]
    linarith [mul_le_mul_of_nonneg_left hle_w (mul_nonneg (Nat.cast_nonneg q) hξ),
      mul_le_mul_of_nonneg_right hq_le_p
        (by positivity : 0 ≤ ξ * δ * W_inf * ∫ x in Ω, U x ^ 2)]
  have hcs_up1 : ∫ x in Ω, ut x ^ (p + 1) ≤ Real.sqrt M₀ * Real.sqrt (∫ x in Ω, U x ^ 4) := by
    have h := setIntegral_mul_le_sqrt_mul_sqrt (f := ut) (g := fun x ↦ U x ^ 2)
      hopen.measurableSet hbdd hu1.continuous.continuousOn (hU1.continuous.pow 2).continuousOn
      (fun x hx ↦ hut_nn x (subset_closure hx)) (fun _ _ ↦ sq_nonneg _)
    have hl : ∫ x in Ω, ut x * U x ^ 2 = ∫ x in Ω, ut x ^ (p + 1) :=
      setIntegral_congr_fun hopen.measurableSet fun x _ ↦ by
        dsimp [U]; rw [← pow_mul, mul_comm m 2, ← hp_eq, pow_succ, mul_comm]
    have hr : ∫ x in Ω, (U x ^ 2) ^ 2 = ∫ x in Ω, U x ^ 4 :=
      setIntegral_congr_fun hopen.measurableSet fun _ _ ↦ by ring
    rw [hl, hr] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hut_l2) (Real.sqrt_nonneg _))
  have hU2_eq_up : ∫ x in Ω, U x ^ 2 = ∫ x in Ω, ut x ^ p :=
    setIntegral_congr_fun hopen.measurableSet fun x _ ↦ by
      dsimp [U]; rw [hp_eq, mul_comm 2 m, pow_mul]
  have habs_U : ∫ x in Ω, |U x| = ∫ x in Ω, ut x ^ (2 ^ k) :=
    setIntegral_congr_fun hopen.measurableSet fun x hx ↦
      abs_of_nonneg (pow_nonneg (hut_nn x (subset_closure hx)) _)
  refine parabolic_moser_absorb_algebra (G := ∫ x in Ω, ‖gradient U x‖ ^ 2)
    (U4 := ∫ x in Ω, U x ^ 4) k hα hδ hχ hξ hW_nn hC₀ ?_ (fun K hK ↦ ?_) (fun K hK ↦ ?_)
  · have hm_cs := mul_le_mul_of_nonneg_left hcs_up1 (by positivity : 0 ≤ (p : ℝ) * α * χ)
    rw [hU2_eq_up] at hw_term
    dsimp only [p, q, U, m, Ω] at hint_rhs_bound hv_term hw_term hm_cs ⊢; linarith
  · have h := hgn4 U hU1 hK zero_lt_one; rwa [habs_U, div_one, one_pow, div_one, one_mul] at h
  · have h := hgn2 U hU1 hK zero_lt_one; rwa [hU2_eq_up, habs_U, div_one, one_mul] at h

private lemma le_of_deriv_add_self_le_const {Ip : ℝ → ℝ} {T C : ℝ}
    (h0 : Ip 0 ≤ C) (hcont : ContinuousOn Ip (Ico 0 T))
    (hderiv : ∀ s ∈ Ioo 0 T, ∃ dIp : ℝ, HasDerivAt Ip dIp s ∧ dIp + Ip s ≤ C) :
    ∀ t₀ ∈ Ico 0 T, Ip t₀ ≤ C := by
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · exact h0
  · let G : ℝ → ℝ := fun s ↦ Real.exp s * (Ip s - C)
    have hG_cont : ContinuousOn G (Icc 0 t₀) :=
      Real.continuous_exp.continuousOn.mul
        ((hcont.mono (Icc_subset_Ico_right ht₀.2)).sub continuousOn_const)
    have hG_anti : G t₀ ≤ G 0 := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀) hG_cont
        (f' := fun s ↦ Real.exp s * (deriv Ip s + Ip s - C))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le) ht₀_pos.le
      · rw [interior_Icc] at hs
        obtain ⟨dIp, hd, _⟩ := hderiv s ⟨hs.1, hs.2.trans ht₀.2⟩
        rw [hd.deriv]
        exact (((Real.hasDerivAt_exp s).mul (hd.sub_const C)).congr_deriv
          (by ring)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨dIp, hd, hle⟩ := hderiv s ⟨hs.1, hs.2.trans ht₀.2⟩
        rw [hd.deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le (by linarith)
    have hG0 : G 0 ≤ 0 := by dsimp [G]; rw [Real.exp_zero, one_mul]; linarith
    linarith [nonpos_of_mul_nonpos_right (hG_anti.trans hG0) (Real.exp_pos t₀)]

private lemma moser_majorant_bounds {A_u N₀ V_vol M_init : ℝ} {N : ℕ → ℝ}
    (hAu : 1 ≤ A_u) (hN₀ : 1 ≤ N₀) (hV : 1 ≤ V_vol) (hM : 1 ≤ M_init)
    (h0 : V_vol * M_init ^ 2 ≤ N₀) (hN0 : N 0 = N₀)
    (hNsucc : ∀ j, N (j + 1) = (16 * A_u) * (16 : ℝ) ^ (j + 1) * N j ^ 2) :
    (∀ j, 1 ≤ N j) ∧ (∀ j, V_vol * M_init ^ (2 ^ (j + 1)) ≤ N j) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · induction j with
    | zero => rw [hN0]; exact hN₀
    | succ j ih =>
      rw [hNsucc]
      have hp : (1 : ℝ) ≤ (16 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ ih)
  · induction j with
    | zero => rw [hN0, Nat.zero_add, pow_one]; exact h0
    | succ j ih =>
      rw [hNsucc]
      have hpow : M_init ^ (2 ^ (j + 2)) = (M_init ^ (2 ^ (j + 1))) ^ 2 := by
        rw [← pow_mul]; exact congrArg _ (pow_succ 2 (j + 1))
      have hsq : V_vol * M_init ^ (2 ^ (j + 2)) ≤ N j ^ 2 := by
        rw [hpow]
        have hv : V_vol * (M_init ^ (2 ^ (j + 1))) ^ 2 ≤
            (V_vol * M_init ^ (2 ^ (j + 1))) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        have hpos : 0 ≤ V_vol * M_init ^ (2 ^ (j + 1)) :=
          mul_nonneg (zero_le_one.trans hV) (pow_nonneg (zero_le_one.trans hM) _)
        exact hv.trans (pow_le_pow_left₀ hpos ih 2)
      have hp : (1 : ℝ) ≤ (16 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      exact (hsq.trans_eq (one_mul _).symm).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

/-- **Planar parabolic Moser--Alikakos $L^2 \to L^\infty$ bootstrap**: on any bounded Lipschitz
Gauss--Green domain $D$ in $\mathbb{R}^2$ with $\alpha \ge 0$, $\beta > 0$, $\gamma \ge 0$,
$\delta > 0$, $\chi \ge 0$, and $\xi \ge 0$, if a classical attraction--repulsion chemotaxis
solution $(u, v, w)$ on $[0, T)$ satisfies a uniform $L^2(\Omega)$ bound
$\int_\Omega u(x, t)^2\,dx \le M_0$ for all $t \in [0, T)$, then there exists $U_\infty \ge 0$
such that $0 \le u(x, t) \le U_\infty$ on $\overline{\Omega} \times [0, T)$ and
$\|u(\cdot, t)\|_{L^\infty(\Omega)} \le U_\infty$ for all $t \in [0, T)$. -/
theorem exists_linfty_bound_of_l2_bound_planar {D : GaussGreenBundle 2}
    {α β γ δ χ ξ T M₀ : ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hΩ : IsBoundedLipschitzDomain D.interiorSet)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ)
    (hsol : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T)
    (hl2 : ∀ t ∈ Ico 0 T, ∫ x in D.interiorSet, u x t ^ 2 ≤ M₀) :
    ∃ U_inf : ℝ, 0 ≤ U_inf ∧
      (∀ x ∈ closure D.interiorSet, ∀ t ∈ Ico 0 T, 0 ≤ u x t ∧ u x t ≤ U_inf) ∧
      ∀ t ∈ Ico 0 T, eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict D.interiorSet) ≤
        ENNReal.ofReal U_inf := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := D.interiorSet
  have hopen : IsOpen Ω := hΩ.isOpen
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨W_inf, hW_nn, hW_bound⟩ :=
    exists_planar_screenedNeumann_linfty_of_l2 hGG hΩ hδ hγ M₀
  have hw_le : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, w x t ≤ W_inf := fun t ht x hx ↦
    (hW_bound (hsol.contDiff_u ht).continuous.continuousOn
      (fun y hy ↦ hsol.u_nonneg (subset_closure hy) ⟨ht.1.le, ht.2⟩)
      (hl2 t ⟨ht.1.le, ht.2⟩) (hsol.screenedNeumann_w ht) x hx).2
  have hu0_cont : ContinuousOn (fun x ↦ u x 0) (closure Ω) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, le_rfl, hsol.horizon_pos⟩
  obtain ⟨B₀, hB₀⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hu0_cont
  let M_init : ℝ := max 1 B₀
  have hM_init_ge1 : 1 ≤ M_init := le_max_left _ _
  have hu0_le : ∀ x ∈ closure Ω, u x 0 ≤ M_init := fun x hx ↦
    (le_abs_self (u x 0)).trans ((Real.norm_eq_abs _ ▸ hB₀ x hx).trans (le_max_right 1 B₀))
  let V_vol : ℝ := volume.real Ω + 1
  have hV_ge1 : 1 ≤ V_vol := by linarith [show 0 ≤ volume.real Ω from measureReal_nonneg]
  obtain ⟨C₀, hC₀, _, hgn2, hgn4⟩ := exists_planar_ladyzhenskaya_and_absorption hΩ
  let Λ : ℝ := α * χ * Real.sqrt M₀ + ξ * δ * W_inf + 1
  let A_raw : ℝ := C₀ * (2 * Λ + 2 * Λ ^ 2 + Λ ^ 4)
  let A_u : ℝ := max 1 A_raw
  have hAu_ge1 : 1 ≤ A_u := le_max_left _ _
  let N₀ : ℝ := max 1 (max (volume.real Ω + M₀) (V_vol * M_init ^ 2))
  let N : ℕ → ℝ := Nat.rec N₀ (fun j Nj ↦ (16 * A_u) * (16 : ℝ) ^ (j + 1) * Nj ^ 2)
  obtain ⟨hN_ge1, hinit_le_N⟩ := moser_majorant_bounds hAu_ge1 (le_max_left 1 _) hV_ge1
    hM_init_ge1 ((le_max_right _ _).trans (le_max_right 1 _)) (rfl : N 0 = N₀) (fun _ ↦ rfl)
  have hIp_bound : ∀ j : ℕ, ∀ t ∈ Ico 0 T, ∫ x in Ω, u x t ^ (2 ^ (j + 1)) ≤ N j := by
    intro j
    induction j with
    | zero =>
      intro t ht; simp only [Nat.zero_add, pow_one]
      exact (hl2 t ht).trans ((le_add_of_nonneg_left measureReal_nonneg).trans
        ((le_max_left _ _).trans (le_max_right 1 _)))
    | succ j ih =>
      let p : ℕ := 2 ^ (j + 2)
      let Ip : ℝ → ℝ := fun s ↦ ∫ x in Ω, u x s ^ p
      have hIp0 : Ip 0 ≤ N (j + 1) := by
        have hconst : Ip 0 ≤ volume.real Ω * M_init ^ p := by
          rw [show volume.real Ω * M_init ^ p = ∫ _ in Ω, M_init ^ p by
            rw [setIntegral_const, smul_eq_mul]]
          exact setIntegral_mono_on (integrableOn_of_continuousOn_closure_bdd hbdd (hu0_cont.pow p))
            (integrableOn_const (hs := hbdd.measure_lt_top.ne)) hopen.measurableSet fun x hx ↦
              pow_le_pow_left₀ (hsol.u_nonneg (subset_closure hx) ⟨le_rfl, hsol.horizon_pos⟩)
                (hu0_le x (subset_closure hx)) p
        exact (hconst.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (pow_nonneg (zero_le_one.trans hM_init_ge1) p))).trans (hinit_le_N (j + 1))
      refine le_of_deriv_add_self_le_const hIp0
        (continuousOn_setIntegral_of_continuousOn_prod hopen hbdd (hsol.continuousOn_u.pow p))
        fun s hs ↦ ?_
      have hu_ioo := hsol.continuousOn_u.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
      have hdIp := hasDerivAt_setIntegral_of_continuousOn_prod hopen hbdd
        (f := fun x τ ↦ u x τ ^ p)
        (f' := fun x τ ↦ (p : ℝ) * u x τ ^ (p - 1) *
          chemotaxisParabolicRHS χ ξ (fun y ↦ u y τ) (fun y ↦ v y τ) (fun y ↦ w y τ) x)
        (hsol.continuousOn_u.pow p)
        ((continuousOn_const.mul (hu_ioo.pow (p - 1))).mul hsol.continuousOn_rhs)
        (fun x hx r hr ↦ (hasDerivAt_pow p (u x r)).comp r (hsol.hasDerivAt_u hx hr)) hs
      have hslice := chemotaxis_parabolic_lp_slice_le hGG hopen hbdd
        hα hβ hγ hδ hχ hξ hW_nn hC₀ hgn2 hgn4
        (hsol.contDiff_u hs) (hsol.screenedNeumann_v hs) (hsol.screenedNeumann_w hs)
        (fun x hx ↦ hsol.normal_chemotaxisFlux_eq_zero hx hs)
        (fun x hx ↦ hsol.u_nonneg hx ⟨hs.1.le, hs.2⟩)
        (fun x hx ↦ hsol.v_nonneg hx ⟨hs.1.le, hs.2⟩)
        (hw_le s hs) (hl2 s ⟨hs.1.le, hs.2⟩) (j + 1)
      have hprev_sq : (∫ x in Ω, u x s ^ (2 ^ (j + 1))) ^ 2 ≤ N j ^ 2 :=
        pow_le_pow_left₀ (setIntegral_nonneg hopen.measurableSet fun x hx ↦
          pow_nonneg (hsol.u_nonneg (subset_closure hx) ⟨hs.1.le, hs.2⟩) _)
          (ih s ⟨hs.1.le, hs.2⟩) 2
      have hrhs_Nj : A_raw * (16 : ℝ) ^ (j + 2) *
          (∫ x in Ω, u x s ^ (2 ^ (j + 1))) ^ 2 ≤ N (j + 1) := by
        change A_raw * (16 : ℝ) ^ (j + 2) * (∫ x in Ω, u x s ^ (2 ^ (j + 1))) ^ 2 ≤
          (16 * A_u) * (16 : ℝ) ^ (j + 1) * N j ^ 2
        rw [← (by rw [pow_succ]; ring : A_u * (16 : ℝ) ^ (j + 2) = (16 * A_u) * (16 : ℝ) ^ (j + 1))]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 A_raw) (by positivity))
          hprev_sq (sq_nonneg _) (by positivity)
      exact ⟨_, hdIp, hslice.trans hrhs_Nj⟩
  let U_inf : ℝ := 16 ^ 2 * (16 * A_u) * N 0
  have hU_ge1 : 1 ≤ U_inf := by have h2 : 1 ≤ N 0 := hN_ge1 0; dsimp [U_inf]; nlinarith
  have hrec : ∀ j : ℕ, N j ≤ U_inf ^ (2 ^ j) := fun j ↦
    dyadic_moser_recursion (by norm_num : (1 : ℝ) ≤ 16) (by linarith : 1 ≤ 16 * A_u)
      (fun i ↦ zero_le_one.trans (hN_ge1 i)) (fun _ ↦ le_rfl) j
  have hu_pt : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u x t ≤ U_inf := by
    intro t ht
    have hslice_cont : ContinuousOn (fun x ↦ u x t) (closure Ω) :=
      hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, ht⟩
    refine le_on_closure_of_integral_pow_two_pow_le hopen hbdd hslice_cont
      (fun x hx ↦ hsol.u_nonneg (subset_closure hx) ht) (zero_le_one.trans hU_ge1) fun k ↦ ?_
    cases k with
    | zero =>
      simp only [pow_zero, pow_one]
      have hint_1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) Ω volume :=
        integrableOn_const (hs := hbdd.measure_lt_top.ne)
      have hint_u : IntegrableOn (fun x ↦ u x t) Ω volume :=
        integrableOn_of_continuousOn_closure_bdd hbdd hslice_cont
      have hint_u2 : IntegrableOn (fun x ↦ u x t ^ 2) Ω volume :=
        integrableOn_of_continuousOn_closure_bdd hbdd (hslice_cont.pow 2)
      have hle12 : ∫ x in Ω, u x t ≤ ∫ x in Ω, (1 + u x t ^ 2) :=
        setIntegral_mono_on hint_u (hint_1.add hint_u2) hopen.measurableSet fun x _ ↦ by
          nlinarith [sq_nonneg (u x t - 1)]
      rw [integral_add hint_1 hint_u2, setIntegral_const, smul_eq_mul, mul_one] at hle12
      have hN0_le_U : N 0 ≤ U_inf := by simpa using hrec 0
      exact (by linarith [hl2 t ht] : ∫ x in Ω, u x t ≤ volume.real Ω + M₀).trans
        (((le_max_left _ _).trans (le_max_right 1 _)).trans hN0_le_U)
    | succ j =>
      exact ((hIp_bound j t ht).trans (hrec j)).trans
        (pow_le_pow_right₀ hU_ge1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
  refine ⟨U_inf, zero_le_one.trans hU_ge1,
    fun x hx t ht ↦ ⟨hsol.u_nonneg hx ht, hu_pt t ht x hx⟩, fun t ht ↦ ?_⟩
  have hmeas_u : AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict Ω) :=
    ((hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩).mono subset_closure).aestronglyMeasurable hopen.measurableSet
  rw [eLpNorm_exponent_top hmeas_u]
  refine eLpNormEssSup_le_of_ae_bound
    ((ae_restrict_iff' hopen.measurableSet).mpr <| Eventually.of_forall fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (hsol.u_nonneg (subset_closure hx) ht)]
  exact hu_pt t ht x (subset_closure hx)

/-- Smooth $C^{2,\theta}$ Neumann domain specialization of
`exists_linfty_bound_of_l2_bound_planar`. -/
theorem IsSmoothNeumannDomain.exists_linfty_bound_of_l2_bound_planar {θ : ℝ}
    {D : GaussGreenBundle 2} {α β γ δ χ ξ T M₀ : ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hD : IsSmoothNeumannDomain θ D)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ)
    (hsol : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w T)
    (hl2 : ∀ t ∈ Ico 0 T, ∫ x in D.interiorSet, u x t ^ 2 ≤ M₀) :
    ∃ U_inf : ℝ, 0 ≤ U_inf ∧
      (∀ x ∈ closure D.interiorSet, ∀ t ∈ Ico 0 T, 0 ≤ u x t ∧ u x t ≤ U_inf) ∧
      ∀ t ∈ Ico 0 T, eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict D.interiorSet) ≤
        ENNReal.ofReal U_inf :=
  PaperLib.Analysis.PDE.ParabolicChemotaxis.exists_linfty_bound_of_l2_bound_planar
    hD.isGaussGreen (IsSmoothNeumannDomain.isBoundedLipschitzDomain hD) hα hβ hγ hδ hχ hξ hsol
    hl2

end ParabolicMoserBootstrap

/-! ### Section 4: Equivalence of $L^\infty$ and $L^2$ Finite-Time Blow-Up in Two Dimensions -/

section BlowUpEquivalence

/-- **General-dimension $L^2(\Omega) \Rightarrow L^\infty(\Omega)$ finite-time blow-up**: on any
bounded open domain $\Omega \subset \mathbb{R}^n$, if $u$ is continuous on
$\overline{\Omega} \times [0, t^*)$ ($t^* > 0$) and $\limsup_{t \to (t^*)^-} \int_\Omega u(x, t)^2
\,dx = +\infty$, then $u$ blows up in $L^\infty(\Omega)$ at $t^*$. -/
theorem hasLInftyBlowUp_of_l2_limsup_top {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {tStar : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hu : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u p.1 p.2)
      (closure Ω ×ˢ Ico 0 tStar))
    (htStar : 0 < tStar)
    (hl2 : Filter.limsup (fun t ↦ ENNReal.ofReal (∫ x in Ω, u x t ^ 2)) (𝓝[<] tStar) = ⊤) :
    HasLInftyBlowUp Ω u tStar := by
  rw [hasLInftyBlowUp_iff]
  refine ⟨htStar, ?_⟩
  let f_inf : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (fun x ↦ u x t) ⊤ (volume.restrict Ω)
  by_contra hne_top
  let B : ℝ≥0∞ := Filter.limsup f_inf (𝓝[<] tStar) + 1
  have hB_ne_top : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hne_top, ENNReal.one_ne_top⟩
  have hev_B : ∀ᶠ t in 𝓝[<] tStar, f_inf t < B :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hne_top one_ne_zero)
      (by isBoundedDefault)
  let c : ℝ := B.toReal
  have hev_l2 : ∀ᶠ t in 𝓝[<] tStar,
      ENNReal.ofReal (∫ x in Ω, u x t ^ 2) ≤ ENNReal.ofReal (volume.real Ω * c ^ 2) := by
    filter_upwards [hev_B, Ico_mem_nhdsLT htStar] with t htB ht_mem
    have hslice : ContinuousOn (fun x ↦ u x t) (closure Ω) :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht_mem⟩
    have hmeas_u : AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict Ω) :=
      (hslice.mono subset_closure).aestronglyMeasurable hopen.measurableSet
    have hess_le : eLpNormEssSup (fun x ↦ u x t) (volume.restrict Ω) ≤ B := by
      dsimp only [f_inf] at htB; rw [eLpNorm_exponent_top hmeas_u] at htB; exact htB.le
    have hae_sq : ∀ᵐ x ∂volume.restrict Ω, u x t ^ 2 ≤ c ^ 2 := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ u x t) (μ := volume.restrict Ω)] with x hx
      have h2 : |u x t| ≤ c := by
        simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), c] using
          ENNReal.toReal_mono hB_ne_top (hx.trans hess_le)
      rw [← sq_abs (u x t)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hfin : volume Ω ≠ ⊤ := hbdd.measure_lt_top.ne
    have hint_le : ∫ x in Ω, u x t ^ 2 ≤ volume.real Ω * c ^ 2 := by
      rw [show volume.real Ω * c ^ 2 = ∫ _ in Ω, c ^ 2 by rw [setIntegral_const, smul_eq_mul]]
      exact integral_mono_ae
        (integrableOn_of_continuousOn_closure_bdd hbdd (hslice.pow 2)).integrable
        (integrableOn_const (hs := hfin)).integrable hae_sq
    exact ENNReal.ofReal_le_ofReal hint_le
  have hlim_le := Filter.limsup_le_of_le (by isBoundedDefault) hev_l2
  rw [hl2] at hlim_le
  exact (top_le_iff.mp hlim_le ▸ ENNReal.ofReal_lt_top).false

/-- **Equivalence of $L^\infty(\Omega)$ and $L^2(\Omega)$ finite-time blow-up in 2D**: for any
classical attraction--repulsion chemotaxis solution $(u, v, w)$ on $[0, t^*)$ over a bounded
Lipschitz Gauss--Green domain $D$ in $\mathbb{R}^2$ ($\alpha \ge 0$, $\beta > 0$, $\gamma \ge 0$,
$\delta > 0$, $\chi \ge 0$, $\xi \ge 0$), $u$ blows up in $L^\infty(\Omega)$ at $t^*$ if and only
if $\limsup_{t \to (t^*)^-} \int_\Omega u(x, t)^2\,dx = +\infty$. -/
theorem hasLInftyBlowUp_iff_l2_blowUp_planar {D : GaussGreenBundle 2}
    {α β γ δ χ ξ tStar : ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hΩ : IsBoundedLipschitzDomain D.interiorSet)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ)
    (hsol : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar) :
    HasLInftyBlowUp D.interiorSet u tStar ↔
      (0 < tStar ∧
        Filter.limsup (fun t ↦ ENNReal.ofReal (∫ x in D.interiorSet, u x t ^ 2))
          (𝓝[<] tStar) = ⊤) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := D.interiorSet
  have hopen : IsOpen Ω := hΩ.isOpen
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  refine ⟨fun hbu ↦ ?_, fun ⟨htStar, hl2⟩ ↦
    hasLInftyBlowUp_of_l2_limsup_top hopen hbdd hsol.continuousOn_u htStar hl2⟩
  obtain ⟨htStar, hlim_inf⟩ := hasLInftyBlowUp_iff.mp hbu
  refine ⟨htStar, ?_⟩
  let g_l2 : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (∫ x in Ω, u x t ^ 2)
  by_contra hne_top
  let B : ℝ≥0∞ := Filter.limsup g_l2 (𝓝[<] tStar) + 1
  have hB_ne_top : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hne_top, ENNReal.one_ne_top⟩
  have hev_B : ∀ᶠ t in 𝓝[<] tStar, g_l2 t < B :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hne_top one_ne_zero)
      (by isBoundedDefault)
  obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_B
  obtain ⟨r, hr_pos, hball_V⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let t₁ : ℝ := max (tStar / 2) (tStar - r / 2)
  have ht₁_lt : t₁ < tStar := max_lt (by linarith) (by linarith)
  have hl2_cont : ContinuousOn (fun t ↦ ∫ x in Ω, u x t ^ 2) (Ico 0 tStar) :=
    continuousOn_setIntegral_of_continuousOn_prod hopen hbdd (hsol.continuousOn_u.pow 2)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hl2_cont.mono (Icc_subset_Ico_right ht₁_lt))
  let M₀ : ℝ := max 0 (max B₁ B.toReal)
  have hl2_unif : ∀ t ∈ Ico 0 tStar, ∫ x in Ω, u x t ^ 2 ≤ M₀ := by
    intro t ht
    rcases le_or_gt t t₁ with hle | hgt
    · have hb := hB₁ t ⟨ht.1, hle⟩
      exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hb)).trans
        ((le_max_left _ _).trans (le_max_right 0 _))
    · have ht_ball : t ∈ ball tStar r := by
        rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]
        linarith [(le_max_right _ _).trans_lt hgt]
      have hm := ENNReal.toReal_mono hB_ne_top (hV_sub ⟨hball_V ht_ball, ht.2⟩).le
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hm
      exact hm.trans ((le_max_right _ _).trans (le_max_right 0 _))
  obtain ⟨U_inf, _, _, heLp⟩ := exists_linfty_bound_of_l2_bound_planar
    hGG hΩ hα hβ hγ hδ hχ hξ hsol hl2_unif
  have hlim_le := Filter.limsup_le_of_le (by isBoundedDefault)
    (eventually_of_mem (Ico_mem_nhdsLT htStar) fun t ht ↦ heLp t ht)
  rw [hlim_inf] at hlim_le
  exact (top_le_iff.mp hlim_le ▸ ENNReal.ofReal_lt_top).false

/-- Smooth $C^{2,\theta}$ Neumann domain specialization of
`hasLInftyBlowUp_iff_l2_blowUp_planar`. -/
theorem IsSmoothNeumannDomain.hasLInftyBlowUp_iff_l2_blowUp_planar {θ : ℝ}
    {D : GaussGreenBundle 2} {α β γ δ χ ξ tStar : ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hD : IsSmoothNeumannDomain θ D)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ)
    (hsol : IsClassicalChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar) :
    HasLInftyBlowUp D.interiorSet u tStar ↔
      (0 < tStar ∧
        Filter.limsup (fun t ↦ ENNReal.ofReal (∫ x in D.interiorSet, u x t ^ 2))
          (𝓝[<] tStar) = ⊤) :=
  PaperLib.Analysis.PDE.ParabolicChemotaxis.hasLInftyBlowUp_iff_l2_blowUp_planar
    hD.isGaussGreen (IsSmoothNeumannDomain.isBoundedLipschitzDomain hD) hα hβ hγ hδ hχ hξ hsol

/-- Every local finite-time blowing-up classical chemotaxis solution on a bounded Lipschitz
Gauss--Green planar domain blows up in $L^2(\Omega)$ at $t^*$. -/
theorem l2_blowUp_of_isLocalBlowUpChemotaxisSolution_planar {D : GaussGreenBundle 2}
    {α β γ δ χ ξ tStar : ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hΩ : IsBoundedLipschitzDomain D.interiorSet)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ)
    (hsol : IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (∫ x in D.interiorSet, u x t ^ 2))
      (𝓝[<] tStar) = ⊤ := by
  obtain ⟨hc, hbu⟩ := isLocalBlowUpChemotaxisSolution_iff.mp hsol
  exact ((hasLInftyBlowUp_iff_l2_blowUp_planar hGG hΩ hα hβ hγ hδ hχ hξ hc).mp hbu).2

/-- Smooth $C^{2,\theta}$ Neumann domain specialization of
`l2_blowUp_of_isLocalBlowUpChemotaxisSolution_planar`. -/
theorem IsSmoothNeumannDomain.l2_blowUp_of_isLocalBlowUpChemotaxisSolution_planar {θ : ℝ}
    {D : GaussGreenBundle 2} {α β γ δ χ ξ tStar : ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hD : IsSmoothNeumannDomain θ D)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hχ : 0 ≤ χ) (hξ : 0 ≤ ξ)
    (hsol : IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ u₀ u v w tStar) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (∫ x in D.interiorSet, u x t ^ 2))
      (𝓝[<] tStar) = ⊤ :=
  PaperLib.Analysis.PDE.ParabolicChemotaxis.l2_blowUp_of_isLocalBlowUpChemotaxisSolution_planar
    hD.isGaussGreen (IsSmoothNeumannDomain.isBoundedLipschitzDomain hD) hα hβ hγ hδ hχ hξ hsol

end BlowUpEquivalence

end PaperLib.Analysis.PDE.ParabolicChemotaxis
end
