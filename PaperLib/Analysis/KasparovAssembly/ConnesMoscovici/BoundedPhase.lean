/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.K0Extension
public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.DecoupleIndex
public import PaperLib.Analysis.KasparovAssembly.SpectralResidue

import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.ChainFactor
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Bounded Phase Fredholm Module and Spectral-Invariance Extension

Constructs the bounded even Fredholm module $F = D(1 + D^2)^{-1/2}$ over a $C^*$-algebra $A$
attached to a unital compact-resolvent even spectral triple $(\mathcal{A}, H, D, \gamma)$ and a
dense matrix-spectrally-invariant `⋆`-subalgebra inclusion $\iota : \mathcal{A} \hookrightarrow A$:

1. **Spectral contractivity & continuous extension (`repExtend`)**: spectral invariance forces
   $\|\pi(a)\| \le \|\iota(a)\|$ for all $a \in \mathcal{A}$, extending $\pi$ to a contractive
   unital `⋆`-representation $A \to^{\star} \mathcal{B}(H)$.
2. **Bounded phase (`boundedPhase`) and Balakrishnan compactness**: for any two compact-resolvent
   self-adjoint operators $D_1, D_2$ and bounded $B$ with $D_1 B - B D_2 = K$ bounded, the
   Balakrishnan integral identity proves that $F(D_1) B - B F(D_2)$ is compact, yielding both
   compact commutators $[F(D), \pi(a)]$ (and hence $[F(D), \tilde{\pi}(x)]$ on all of $A$) and
   compactness of $F(D + V) - F(D)$ under bounded self-adjoint perturbations.
3. **Fredholm index identification**: for every matrix star projection $e \in M_r(\mathcal{A})$,
   perturbation invariance and the $t \to \infty$ heat-kernel limit identify the matrix-amplified
   Fredholm index pairing $\langle [M_A], [e.\mathrm{map}\,\iota] \rangle$ with the algebraic index
   of `projChiralDirac (evenMatrixAmplify E r) (matrixSpectralRep E.toSpectralTriple r e)`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule Matrix lp

namespace TauCeti
namespace ConnesMoscovici

section SpectralContractivity

variable {𝒜 A H : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Under a dense matrix-spectrally-invariant inclusion `ι : 𝒜 →⋆ₐ[ℂ] A`, any unital
`⋆`-representation of `𝒜` is contractive for the `C*`-norm of `A`. -/
theorem norm_rep_le_norm_apply (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (a : 𝒜) :
    ‖S.rep a‖ ≤ ‖ι a‖ := by
  let repU : 𝒜 →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := S.rep
      map_one' := h1
      map_mul' := S.rep.map_mul'
      map_zero' := S.rep.map_zero'
      map_add' := S.rep.map_add'
      commutes' := fun c ↦ by
        change S.rep (algebraMap ℂ 𝒜 c) = algebraMap ℂ (H →L[ℂ] H) c
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one]
      map_star' := S.rep.map_star' }
  set b : 𝒜 := star a * a
  have hsA : IsSelfAdjoint (ι b) := by
    change IsSelfAdjoint (ι (star a * a))
    rw [map_mul, map_star]
    exact IsSelfAdjoint.star_mul_self (ι a)
  have hsB : IsSelfAdjoint (repU b) := by
    change IsSelfAdjoint (repU (star a * a))
    rw [map_mul, map_star]
    exact IsSelfAdjoint.star_mul_self (repU a)
  have hspec : spectrum ℂ (repU b) ⊆ spectrum ℂ (ι b) :=
    (AlgHom.spectrum_apply_subset repU.toAlgHom b).trans (hι.spectrum_eq b).symm.subset
  have hqspec : quasispectrum ℂ (repU b) ⊆ quasispectrum ℂ (ι b) := by
    rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero]
    exact Set.union_subset_union_left _ hspec
  have hrad : spectralRadius ℂ (repU b) ≤ spectralRadius ℂ (ι b) :=
    iSup_le_iSup_of_subset hqspec
  rw [hsB.spectralRadius_eq_nnNorm, hsA.spectralRadius_eq_nnNorm, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at hrad
  change ‖S.rep (star a * a)‖ ≤ ‖ι (star a * a)‖ at hrad
  rw [map_mul, map_star, CStarRing.norm_star_mul_self,
    map_mul, map_star, CStarRing.norm_star_mul_self] at hrad
  nlinarith [norm_nonneg (S.rep a), norm_nonneg (ι a)]

private def repExtendCLM (S : SpectralTriple 𝒜 H) (ι : 𝒜 →⋆ₐ[ℂ] A) :
    A →L[ℂ] (H →L[ℂ] H) :=
  ({ toFun := S.rep
     map_add' := S.rep.map_add'
     map_smul' := S.rep.map_smul' } : 𝒜 →ₗ[ℂ] (H →L[ℂ] H)).extendOfNorm ι.toLinearMap

private lemma repExtendCLM_apply_incl (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (a : 𝒜) :
    repExtendCLM S ι (ι a) = S.rep a :=
  LinearMap.extendOfNorm_eq ((isDenseMatrixSpectrallyInvariantSubalgebra_iff ι).mp hι).2.1
    ⟨1, fun x ↦ by
      change ‖S.rep x‖ ≤ 1 * ‖ι x‖
      simpa only [one_mul] using norm_rep_le_norm_apply S h1 ι hι x⟩ a

private lemma norm_repExtendCLM_le (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (x : A) :
    ‖repExtendCLM S ι x‖ ≤ ‖x‖ := by
  unfold repExtendCLM
  simpa only [one_mul] using
    LinearMap.norm_extendOfNorm_apply_le
      ((isDenseMatrixSpectrallyInvariantSubalgebra_iff ι).mp hι).2.1 1
      (fun a ↦ by
        change ‖S.rep a‖ ≤ 1 * ‖ι a‖
        simpa only [one_mul] using norm_rep_le_norm_apply S h1 ι hι a) x

/-- Continuous unital `⋆`-algebra extension of `S.rep` along a dense matrix-spectrally-invariant
inclusion `ι : 𝒜 →⋆ₐ[ℂ] A`. -/
def repExtend (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) :
    A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := repExtendCLM S ι
  map_one' := by
    rw [← map_one ι, repExtendCLM_apply_incl S h1 ι hι 1, h1]
  map_mul' x y := by
    have hcl : IsClosed {q : A × A | repExtendCLM S ι (q.1 * q.2) =
        repExtendCLM S ι q.1 * repExtendCLM S ι q.2} :=
      isClosed_eq ((repExtendCLM S ι).continuous.comp continuous_mul)
        (((repExtendCLM S ι).continuous.comp continuous_fst).mul
          ((repExtendCLM S ι).continuous.comp continuous_snd))
    exact ((isDenseMatrixSpectrallyInvariantSubalgebra_iff ι).mp hι).2.1.induction_on₂ hcl
      (fun a b ↦ by
        rw [← map_mul ι, repExtendCLM_apply_incl S h1 ι hι, repExtendCLM_apply_incl S h1 ι hι,
          repExtendCLM_apply_incl S h1 ι hι, map_mul]) x y
  map_zero' := map_zero (repExtendCLM S ι)
  map_add' := map_add (repExtendCLM S ι)
  commutes' c := by
    change repExtendCLM S ι (algebraMap ℂ A c) = algebraMap ℂ (H →L[ℂ] H) c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← map_one ι,
      repExtendCLM_apply_incl S h1 ι hι 1, h1, Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    have hcl : IsClosed {y : A | repExtendCLM S ι (star y) = star (repExtendCLM S ι y)} :=
      isClosed_eq ((repExtendCLM S ι).continuous.comp continuous_star)
        (continuous_star.comp (repExtendCLM S ι).continuous)
    exact ((isDenseMatrixSpectrallyInvariantSubalgebra_iff ι).mp hι).2.1.induction_on x hcl
      fun a ↦ by
        rw [← map_star ι, repExtendCLM_apply_incl S h1 ι hι, repExtendCLM_apply_incl S h1 ι hι,
          map_star]

@[simp] theorem repExtend_apply_incl (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (a : 𝒜) :
    repExtend S h1 ι hι (ι a) = S.rep a :=
  repExtendCLM_apply_incl S h1 ι hι a

theorem continuous_repExtend (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) :
    Continuous (repExtend S h1 ι hι) :=
  (repExtendCLM S ι).continuous

theorem norm_repExtend_le (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (x : A) :
    ‖repExtend S h1 ι hι x‖ ≤ ‖x‖ :=
  norm_repExtendCLM_le S h1 ι hι x

theorem commute_grading_repExtend (E : EvenSpectralTriple 𝒜 H) (h1 : E.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (x : A) :
    Commute E.grading (repExtend E.toSpectralTriple h1 ι hι x) := by
  have hcont := continuous_repExtend E.toSpectralTriple h1 ι hι
  have hcl : IsClosed {y : A | E.grading * repExtend E.toSpectralTriple h1 ι hι y =
      repExtend E.toSpectralTriple h1 ι hι y * E.grading} :=
    isClosed_eq (continuous_const.mul hcont) (hcont.mul continuous_const)
  exact ((isDenseMatrixSpectrallyInvariantSubalgebra_iff ι).mp hι).2.1.induction_on x hcl fun a ↦ by
    rw [repExtend_apply_incl]
    exact (E.commute_grading_rep a).eq

theorem isCompactOperator_commutator_repExtend (S : SpectralTriple 𝒜 H) (h1 : S.rep 1 = 1)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι)
    {F : H →L[ℂ] H}
    (hcomm : ∀ a : 𝒜, IsCompactOperator ⇑(F * S.rep a - S.rep a * F)) (x : A) :
    IsCompactOperator ⇑(F * repExtend S h1 ι hι x - repExtend S h1 ι hι x * F) := by
  let g : A → (H →L[ℂ] H) := fun y ↦ F * repExtend S h1 ι hι y - repExtend S h1 ι hι y * F
  have hg : Continuous g :=
    (continuous_const.mul (continuous_repExtend S h1 ι hι)).sub
      ((continuous_repExtend S h1 ι hι).mul continuous_const)
  have hcl : IsClosed {y : A | IsCompactOperator ⇑(g y)} :=
    isClosed_setOfPred_isCompactOperator.preimage hg
  exact ((isDenseMatrixSpectrallyInvariantSubalgebra_iff ι).mp hι).2.1.induction_on x hcl fun a ↦ by
    change IsCompactOperator ⇑(F * repExtend S h1 ι hι (ι a) - repExtend S h1 ι hι (ι a) * F)
    rw [repExtend_apply_incl]
    exact hcomm a

end SpectralContractivity

section BoundedPhaseOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma abs_div_sqrt_one_add_sq_le_one (x : ℝ) :
    |x / Real.sqrt (1 + x ^ 2)| ≤ 1 := by
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  calc |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- Bounded phase operator `F = D (1 + D²)⁻¹/²` diagonal in a Hilbert eigenbasis `(b, lam)`. -/
def boundedPhase {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) : H →L[ℂ] H :=
  hilbertDiag b (mkLinfty (fun k ↦ ((lam k / Real.sqrt (1 + lam k ^ 2) : ℝ) : ℂ)) (M := 1)
    fun k ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_div_sqrt_one_add_sq_le_one (lam k))

@[simp] theorem boundedPhase_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (k : κ) :
    boundedPhase b lam (b k) = ((lam k / Real.sqrt (1 + lam k ^ 2) : ℝ) : ℂ) • b k := by
  rw [boundedPhase, hilbertDiag_apply_basis, mkLinfty_apply]

theorem inner_basis_boundedPhase {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (k : κ) (x : H) :
    ⟪b k, boundedPhase b lam x⟫_ℂ =
      ((lam k / Real.sqrt (1 + lam k ^ 2) : ℝ) : ℂ) * ⟪b k, x⟫_ℂ := by
  rw [boundedPhase, inner_basis_hilbertDiag, mkLinfty_apply]

theorem isSelfAdjoint_boundedPhase {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    IsSelfAdjoint (boundedPhase b lam) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, boundedPhase]
  exact hilbertDiag_adjoint b _ _ fun k ↦ by simp

theorem grading_mul_boundedPhase {𝒜 κ : Type*} [NonUnitalNonAssocSemiring 𝒜] [Module ℂ 𝒜]
    [Star 𝒜] (E : EvenSpectralTriple 𝒜 H) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    E.grading * boundedPhase b lam = -(boundedPhase b lam * E.grading) := by
  have h := hilbertDiag_grading_comm E.isSelfAdjoint_dirac b lam heig E.grading_mem_domain
    E.dirac_grading (fun x ↦ ((x / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)) (M := 1)
    (fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_div_sqrt_one_add_sq_le_one x)
    (-1) (fun x ↦ by
      simp only [neg_sq, neg_div, Complex.ofReal_neg, neg_one_mul])
  rw [neg_one_smul] at h
  rw [boundedPhase]
  exact neg_eq_iff_eq_neg.mp h.symm

theorem boundedPhase_matrixHilbertBasis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (r : ℕ) :
    boundedPhase (matrixHilbertBasis b r) (matrixEigenval lam r) =
      PiLp.diagStarAlgHom ℂ H (Fin r) (boundedPhase b lam) := by
  refine ext_on_hilbertBasis (matrixHilbertBasis b r) fun p ↦ ?_
  rw [boundedPhase_apply_basis, matrixEigenval_apply]
  ext i
  rw [PiLp.diagStarAlgHom_apply, PiLp.smul_apply, matrixHilbertBasis_apply]
  by_cases hi : i = p.2
  · subst hi; simp [boundedPhase_apply_basis]
  · simp [hi]

/-- A diagonal operator `hilbertDiag b d` is compact whenever `‖d k‖ → 0` along `cofinite`. -/
theorem isCompactOperator_hilbertDiag_of_tendsto_zero {κ : Type*} (b : HilbertBasis κ ℂ H)
    (d : ℓ^∞(κ, ℂ)) (hd : Tendsto (fun k ↦ ‖d k‖) cofinite (𝓝 0)) :
    IsCompactOperator ⇑(hilbertDiag b d) := by
  have hdiag : IsCompactOperator ⇑(lp.diagonalCLM (p := 2) d) :=
    lp.isCompactOperator_diagonalCLM d hd
  have heq : hilbertDiag b d =
      b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L lp.diagonalCLM (p := 2) d ∘L
        b.repr.toLinearIsometry.toContinuousLinearMap := by
    ext x
    rw [hilbertDiag_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    rfl
  rw [heq]
  exact (hdiag.comp_clm b.repr.toLinearIsometry.toContinuousLinearMap).clm_comp
    b.repr.symm.toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace H] in
private lemma tendsto_inv_one_add_sq_cofinite {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hcomp : D.HasCompactResolvent) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    Tendsto (fun k ↦ (1 + lam k ^ 2)⁻¹) cofinite (𝓝 0) := by
  have hnorth := hcomp.northcott_norm_of_orthonormal b.orthonormal heig
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  have hfin : {k : κ | ‖(lam k : ℂ)‖ ≤ Real.sqrt ε⁻¹}.Finite := hnorth.finite_le (Real.sqrt ε⁻¹)
  refine hfin.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [Set.mem_ofPred_eq, dist_zero_right, Real.norm_of_nonneg (by positivity), not_lt] at hk
  have h1 : 1 + lam k ^ 2 ≤ ε⁻¹ := by
    have := inv_anti₀ hε hk
    rwa [inv_inv] at this
  have hsq : lam k ^ 2 ≤ ε⁻¹ := by linarith
  calc |lam k| = Real.sqrt (lam k ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ε⁻¹ := Real.sqrt_le_sqrt hsq

theorem isCompactOperator_boundedPhase_mul_self_sub_one {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hcomp : D.HasCompactResolvent) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    IsCompactOperator ⇑(boundedPhase b lam * boundedPhase b lam - 1) := by
  let d : ℓ^∞(κ, ℂ) := mkLinfty (fun k ↦ -(((1 + lam k ^ 2)⁻¹ : ℝ) : ℂ)) (M := 1) fun k ↦ by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (lam k)])
  have heq : boundedPhase b lam * boundedPhase b lam - 1 = hilbertDiag b d := by
    refine ext_on_hilbertBasis b fun k ↦ ?_
    have hsub : ∀ (c : ℂ) (v : H), c • v - v = (c - 1) • v := fun c v ↦ by
      rw [sub_smul, one_smul]
    rw [sub_apply, mul_apply_eq_comp, one_apply_eq_self, boundedPhase_apply_basis,
      map_smul, boundedPhase_apply_basis, smul_smul, hilbertDiag_apply_basis, mkLinfty_apply, hsub]
    congr 1
    have hpos : (0 : ℝ) < 1 + lam k ^ 2 := by positivity
    have hsq : Real.sqrt (1 + lam k ^ 2) * Real.sqrt (1 + lam k ^ 2) = 1 + lam k ^ 2 :=
      Real.mul_self_sqrt hpos.le
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg]
    congr 1
    rw [div_mul_div_comm, hsq]
    field_simp [hpos.ne']
    ring
  rw [heq]
  refine isCompactOperator_hilbertDiag_of_tendsto_zero b d ?_
  have ht := tendsto_inv_one_add_sq_cofinite hcomp b lam heig
  refine ht.congr fun k ↦ ?_
  have hnn : 0 ≤ (1 + lam k ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
  simp only [d, mkLinfty_apply, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn]

/-! ### Balakrishnan Integral and Universal Intertwining Compactness -/

private lemma integrableOn_and_integral_balakrishnan (lam : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (Real.sqrt u)⁻¹ / (1 + u + lam ^ 2)) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), (Real.sqrt u)⁻¹ / (1 + u + lam ^ 2) =
      Real.pi / Real.sqrt (1 + lam ^ 2) := by
  set s : ℝ := Real.sqrt (1 + lam ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  let g : ℝ → ℝ := fun u ↦ (2 / s) * Real.arctan (Real.sqrt u / s)
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    ((continuous_const.mul (Real.continuous_arctan.comp
      (Real.continuous_sqrt.div_const s))).continuousAt).continuousWithinAt
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g ((Real.sqrt u)⁻¹ / (1 + u + lam ^ 2)) u := by
    intro u hu
    have hu' : (u : ℝ) ≠ 0 := ne_of_gt hu
    have hru : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have h1 : HasDerivAt (fun x ↦ Real.sqrt x / s) (1 / (2 * Real.sqrt u) / s) u :=
      (Real.hasDerivAt_sqrt hu').div_const s
    have h2 := (Real.hasDerivAt_arctan' (Real.sqrt u / s)).comp u h1
    have h3 := h2.const_mul (2 / s)
    refine h3.congr_deriv ?_
    have hden : 1 + (Real.sqrt u / s) ^ 2 = (1 + u + lam ^ 2) / s ^ 2 := by
      rw [div_pow, Real.sq_sqrt hu.le, hs2]
      field_simp [hs.ne']
      ring
    rw [hden]
    have hu0 : 0 ≤ u := hu.le
    have hpos_d : (0 : ℝ) < 1 + u + lam ^ 2 := by positivity
    field_simp [hs.ne', hru.ne', hpos_d.ne']
  have hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ (Real.sqrt u)⁻¹ / (1 + u + lam ^ 2) := fun u hu ↦ by
    have : 0 ≤ u := le_of_lt hu
    positivity
  have hg_lim : Tendsto g atTop (𝓝 (Real.pi / s)) := by
    have hdiv : Tendsto (fun u ↦ Real.sqrt u / s) atTop atTop :=
      Real.tendsto_sqrt_atTop.atTop_div_const hs
    have harctan : Tendsto (fun u ↦ Real.arctan (Real.sqrt u / s)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
    have hmul := harctan.const_mul (2 / s)
    have hval : (2 / s) * (Real.pi / 2) = Real.pi / s := by field_simp [hs.ne']
    rwa [hval] at hmul
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg_nn hg_lim, ?_⟩
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg_nn hg_lim
  have hg0 : g 0 = 0 := by simp [g]
  rwa [hg0, sub_zero] at hint

private lemma balakrishnan_scalar_id (u x y : ℝ) (hu : 0 < u) :
    (x - y) * ((1 + u) * (1 + u + x ^ 2)⁻¹ * (1 + u + y ^ 2)⁻¹ -
      (x / (1 + u + x ^ 2)) * (y / (1 + u + y ^ 2))) =
    x / (1 + u + x ^ 2) - y / (1 + u + y ^ 2) := by
  have hx : (0 : ℝ) < 1 + u + x ^ 2 := by positivity
  have hy : (0 : ℝ) < 1 + u + y ^ 2 := by positivity
  field_simp [hx.ne', hy.ne']
  ring

private lemma abs_div_one_add_le_inv_sqrt (u x : ℝ) (hu : 0 ≤ u) :
    |x / (1 + u + x ^ 2)| ≤ (Real.sqrt (1 + u))⁻¹ := by
  have hden : 0 < 1 + u + x ^ 2 := by positivity
  have h1u : 0 < 1 + u := by linarith
  have hsq_le : (x / (1 + u + x ^ 2)) ^ 2 ≤ ((Real.sqrt (1 + u))⁻¹) ^ 2 := by
    rw [div_pow, inv_pow, Real.sq_sqrt h1u.le]
    have hle1 : x ^ 2 ≤ 1 + u + x ^ 2 := by linarith
    calc x ^ 2 / (1 + u + x ^ 2) ^ 2
        ≤ (1 + u + x ^ 2) / (1 + u + x ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hle1 (by positivity)
      _ = (1 + u + x ^ 2)⁻¹ := by rw [pow_two (1 + u + x ^ 2), div_mul_cancel_left₀ hden.ne']
      _ ≤ (1 + u)⁻¹ := inv_anti₀ h1u (by linarith [sq_nonneg x])
  have habs := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at habs

private lemma abs_inv_sub_inv_le (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 + a + x ^ 2)⁻¹ - (1 + b + x ^ 2)⁻¹| ≤ |a - b| := by
  have h1 : 1 ≤ 1 + a + x ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : 1 ≤ 1 + b + x ^ 2 := by nlinarith [sq_nonneg x]
  have h1p : 0 < 1 + a + x ^ 2 := by linarith
  have h2p : 0 < 1 + b + x ^ 2 := by linarith
  have heq : (1 + a + x ^ 2)⁻¹ - (1 + b + x ^ 2)⁻¹ =
      (b - a) / ((1 + a + x ^ 2) * (1 + b + x ^ 2)) := by
    field_simp [h1p.ne', h2p.ne']; ring
  rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos h1p h2p)]
  exact div_le_self (abs_nonneg _) (by nlinarith)

private lemma abs_x_div_sub_x_div_le (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |x / (1 + a + x ^ 2) - x / (1 + b + x ^ 2)| ≤ |a - b| := by
  have h1 : 1 ≤ 1 + a + x ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : 1 ≤ 1 + b + x ^ 2 := by nlinarith [sq_nonneg x]
  have h1p : 0 < 1 + a + x ^ 2 := by linarith
  have h2p : 0 < 1 + b + x ^ 2 := by linarith
  have heq : x / (1 + a + x ^ 2) - x / (1 + b + x ^ 2) =
      (x / (1 + a + x ^ 2)) * ((b - a) / (1 + b + x ^ 2)) := by
    field_simp [h1p.ne', h2p.ne']; ring
  rw [heq, abs_mul, abs_div (b - a), abs_sub_comm, abs_of_pos h2p]
  have hx1 : |x / (1 + a + x ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos h1p, div_le_one h1p]
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  calc |x / (1 + a + x ^ 2)| * (|a - b| / (1 + b + x ^ 2))
      ≤ 1 * (|a - b| / (1 + b + x ^ 2)) :=
        mul_le_mul_of_nonneg_right hx1 (by positivity)
    _ = |a - b| / (1 + b + x ^ 2) := one_mul _
    _ ≤ |a - b| := div_le_self (abs_nonneg _) h2

/-- **Universal Balakrishnan compactness theorem**: if `D₁, D₂` are compact-resolvent self-adjoint
operators with eigenbases `(b₁, lam₁)`, `(b₂, lam₂)` and `B` maps `D₂.domain` into `D₁.domain`
with bounded intertwining defect `D₁ (B x) - B (D₂ x) = K x`, then
`boundedPhase b₁ lam₁ * B - B * boundedPhase b₂ lam₂` is compact. -/
theorem isCompactOperator_boundedPhase_intertwine {κ₁ κ₂ : Type*}
    {D₁ D₂ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁)
    (hcomp₁ : D₁.HasCompactResolvent)
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ k, ∃ hk : b₂ k ∈ D₂.domain, D₂ ⟨b₂ k, hk⟩ = (lam₂ k : ℂ) • b₂ k)
    {B K : H →L[ℂ] H} (hBdom : ∀ x : D₂.domain, B x ∈ D₁.domain)
    (hBK : ∀ x : D₂.domain, D₁ ⟨B x, hBdom x⟩ - B (D₂ x) = K x) :
    IsCompactOperator ⇑(boundedPhase b₁ lam₁ * B - B * boundedPhase b₂ lam₂) := by
  let R₁ : ℝ → (H →L[ℂ] H) := fun u ↦
    hilbertDiag b₁ (mkLinfty (fun k ↦ (((1 + max u 0 + lam₁ k ^ 2)⁻¹ : ℝ) : ℂ)) (M := 1) fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [le_max_right u 0, sq_nonneg (lam₁ k)]))
  let R₂ : ℝ → (H →L[ℂ] H) := fun u ↦
    hilbertDiag b₂ (mkLinfty (fun k ↦ (((1 + max u 0 + lam₂ k ^ 2)⁻¹ : ℝ) : ℂ)) (M := 1) fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [le_max_right u 0, sq_nonneg (lam₂ k)]))
  let DR₁ : ℝ → (H →L[ℂ] H) := fun u ↦
    hilbertDiag b₁ (mkLinfty (fun k ↦ ((lam₁ k / (1 + max u 0 + lam₁ k ^ 2) : ℝ) : ℂ)) (M := 1)
      fun k ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 : (1 : ℝ) ≤ 1 + max u 0 + lam₁ k ^ 2 := by
          nlinarith [le_max_right u 0, sq_nonneg (lam₁ k)]
        have hpos : (0 : ℝ) < 1 + max u 0 + lam₁ k ^ 2 := by linarith
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        nlinarith [sq_abs (lam₁ k), sq_nonneg (|lam₁ k| - 1), le_max_right u 0])
  let DR₂ : ℝ → (H →L[ℂ] H) := fun u ↦
    hilbertDiag b₂ (mkLinfty (fun k ↦ ((lam₂ k / (1 + max u 0 + lam₂ k ^ 2) : ℝ) : ℂ)) (M := 1)
      fun k ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 : (1 : ℝ) ≤ 1 + max u 0 + lam₂ k ^ 2 := by
          nlinarith [le_max_right u 0, sq_nonneg (lam₂ k)]
        have hpos : (0 : ℝ) < 1 + max u 0 + lam₂ k ^ 2 := by linarith
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        nlinarith [sq_abs (lam₂ k), sq_nonneg (|lam₂ k| - 1), le_max_right u 0])
  have hR₁_cont : Continuous R₁ := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : R₁ v - R₁ u = hilbertDiag b₁ (mkLinfty
        (fun k ↦ ((((1 + max v 0 + lam₁ k ^ 2)⁻¹ - (1 + max u 0 + lam₁ k ^ 2)⁻¹ : ℝ)) : ℂ))
        (M := |v - u|) fun k ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_inv_sub_inv_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
            (abs_max_sub_max_le_abs v u 0)) :=
      ext_on_hilbertBasis b₁ fun k ↦ by
        simp [R₁, sub_apply, hilbertDiag_apply_basis, mkLinfty_apply, sub_smul]
    rw [hsub]
    exact (norm_hilbertDiag_le b₁ _ (abs_nonneg _) fun k ↦ by
      rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_inv_sub_inv_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
        (abs_max_sub_max_le_abs v u 0)).trans_lt (by simpa [Real.dist_eq] using hv)
  have hR₂_cont : Continuous R₂ := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : R₂ v - R₂ u = hilbertDiag b₂ (mkLinfty
        (fun k ↦ ((((1 + max v 0 + lam₂ k ^ 2)⁻¹ - (1 + max u 0 + lam₂ k ^ 2)⁻¹ : ℝ)) : ℂ))
        (M := |v - u|) fun k ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_inv_sub_inv_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
            (abs_max_sub_max_le_abs v u 0)) :=
      ext_on_hilbertBasis b₂ fun k ↦ by
        simp [R₂, sub_apply, hilbertDiag_apply_basis, mkLinfty_apply, sub_smul]
    rw [hsub]
    exact (norm_hilbertDiag_le b₂ _ (abs_nonneg _) fun k ↦ by
      rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_inv_sub_inv_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
        (abs_max_sub_max_le_abs v u 0)).trans_lt (by simpa [Real.dist_eq] using hv)
  have hDR₁_cont : Continuous DR₁ := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : DR₁ v - DR₁ u = hilbertDiag b₁ (mkLinfty
        (fun k ↦ (((lam₁ k / (1 + max v 0 + lam₁ k ^ 2) -
            lam₁ k / (1 + max u 0 + lam₁ k ^ 2) : ℝ)) : ℂ))
        (M := |v - u|) fun k ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_x_div_sub_x_div_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
            (abs_max_sub_max_le_abs v u 0)) :=
      ext_on_hilbertBasis b₁ fun k ↦ by
        simp [DR₁, sub_apply, hilbertDiag_apply_basis, mkLinfty_apply, sub_smul]
    rw [hsub]
    exact (norm_hilbertDiag_le b₁ _ (abs_nonneg _) fun k ↦ by
      rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_x_div_sub_x_div_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
        (abs_max_sub_max_le_abs v u 0)).trans_lt (by simpa [Real.dist_eq] using hv)
  have hDR₂_cont : Continuous DR₂ := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : DR₂ v - DR₂ u = hilbertDiag b₂ (mkLinfty
        (fun k ↦ (((lam₂ k / (1 + max v 0 + lam₂ k ^ 2) -
            lam₂ k / (1 + max u 0 + lam₂ k ^ 2) : ℝ)) : ℂ))
        (M := |v - u|) fun k ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_x_div_sub_x_div_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
            (abs_max_sub_max_le_abs v u 0)) :=
      ext_on_hilbertBasis b₂ fun k ↦ by
        simp [DR₂, sub_apply, hilbertDiag_apply_basis, mkLinfty_apply, sub_smul]
    rw [hsub]
    exact (norm_hilbertDiag_le b₂ _ (abs_nonneg _) fun k ↦ by
      rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_x_div_sub_x_div_le _ _ _ (le_max_right v 0) (le_max_right u 0)).trans
        (abs_max_sub_max_le_abs v u 0)).trans_lt (by simpa [Real.dist_eq] using hv)
  have hR₁_comp : ∀ u : ℝ, IsCompactOperator ⇑(R₁ u) := fun u ↦ by
    refine isCompactOperator_hilbertDiag_of_tendsto_zero b₁ _ ?_
    have ht := tendsto_inv_one_add_sq_cofinite hcomp₁ b₁ lam₁ heig₁
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) ht
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by linarith [le_max_right u 0])
  have hDR₁_comp : ∀ u : ℝ, IsCompactOperator ⇑(DR₁ u) := fun u ↦ by
    refine isCompactOperator_hilbertDiag_of_tendsto_zero b₁ _ ?_
    have ht := (tendsto_inv_one_add_sq_cofinite hcomp₁ b₁ lam₁ heig₁).sqrt
    rw [Real.sqrt_zero] at ht
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) ht
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs]
    have hden : 0 < 1 + max u 0 + lam₁ k ^ 2 := by positivity
    have hsq : (lam₁ k / (1 + max u 0 + lam₁ k ^ 2)) ^ 2 ≤ (1 + lam₁ k ^ 2)⁻¹ := by
      rw [div_pow]
      have h1 : lam₁ k ^ 2 ≤ 1 + max u 0 + lam₁ k ^ 2 := by linarith [le_max_right u 0]
      calc lam₁ k ^ 2 / (1 + max u 0 + lam₁ k ^ 2) ^ 2
          ≤ (1 + max u 0 + lam₁ k ^ 2) / (1 + max u 0 + lam₁ k ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (1 + max u 0 + lam₁ k ^ 2)⁻¹ := by
              rw [pow_two (1 + max u 0 + lam₁ k ^ 2), div_mul_cancel_left₀ hden.ne']
        _ ≤ (1 + lam₁ k ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith [le_max_right u 0])
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  let f : ℝ → (H →L[ℂ] H) := fun u ↦
    (((Real.sqrt u)⁻¹ : ℝ) : ℂ) •
      ((((1 + u : ℝ) : ℂ) • (R₁ u * K * R₂ u)) - DR₁ u * K * DR₂ u)
  have hf_comp : ∀ u : ℝ, IsCompactOperator ⇑(f u) := fun u ↦ by
    have h1 : IsCompactOperator ⇑(R₁ u * K * R₂ u) :=
      ((hR₁_comp u).comp_clm K).comp_clm (R₂ u)
    have h2 : IsCompactOperator ⇑(DR₁ u * K * DR₂ u) :=
      ((hDR₁_comp u).comp_clm K).comp_clm (DR₂ u)
    exact ((h1.smul _).sub h2).smul _
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    have hsqrt_inv : ContinuousOn (fun u : ℝ ↦ (((Real.sqrt u)⁻¹ : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        ((Real.continuous_sqrt.continuousOn.inv₀ fun u hu ↦
          (Real.sqrt_pos.mpr hu).ne')) (Set.mapsTo_univ _ _)
    have h1u : ContinuousOn (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
    exact hsqrt_inv.smul
      ((h1u.smul ((hR₁_cont.continuousOn.mul continuousOn_const).mul hR₂_cont.continuousOn)).sub
        ((hDR₁_cont.continuousOn.mul continuousOn_const).mul hDR₂_cont.continuousOn))
  have hf_norm : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖f u‖ ≤ (2 * ‖K‖) * ((Real.sqrt u)⁻¹ / (1 + u)) := by
    intro u hu
    have h1u : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ioi.mp hu]
    have hR₁_bd : ‖R₁ u‖ ≤ (1 + u)⁻¹ := norm_hilbertDiag_le b₁ _ (by positivity) fun k ↦ by
      rw [mkLinfty_apply, max_eq_left (le_of_lt hu), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ h1u (by linarith [sq_nonneg (lam₁ k)])
    have hR₂_bd : ‖R₂ u‖ ≤ (1 + u)⁻¹ := norm_hilbertDiag_le b₂ _ (by positivity) fun k ↦ by
      rw [mkLinfty_apply, max_eq_left (le_of_lt hu), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ h1u (by linarith [sq_nonneg (lam₂ k)])
    have hDR₁_bd : ‖DR₁ u‖ ≤ (Real.sqrt (1 + u))⁻¹ :=
      norm_hilbertDiag_le b₁ _ (by positivity) fun k ↦ by
        rw [mkLinfty_apply, max_eq_left (le_of_lt hu), Complex.norm_real, Real.norm_eq_abs]
        exact abs_div_one_add_le_inv_sqrt u (lam₁ k) (le_of_lt hu)
    have hDR₂_bd : ‖DR₂ u‖ ≤ (Real.sqrt (1 + u))⁻¹ :=
      norm_hilbertDiag_le b₂ _ (by positivity) fun k ↦ by
        rw [mkLinfty_apply, max_eq_left (le_of_lt hu), Complex.norm_real, Real.norm_eq_abs]
        exact abs_div_one_add_le_inv_sqrt u (lam₂ k) (le_of_lt hu)
    have hterm1 : ‖((1 + u : ℝ) : ℂ) • (R₁ u * K * R₂ u)‖ ≤ ‖K‖ * (1 + u)⁻¹ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1u.le]
      have hmul : ‖R₁ u * K * R₂ u‖ ≤ (1 + u)⁻¹ * ‖K‖ * (1 + u)⁻¹ :=
        (opNorm_comp_le _ _).trans <|
          (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_right hR₁_bd (norm_nonneg K)) hR₂_bd (norm_nonneg _)
            (by positivity)
      calc (1 + u) * ‖R₁ u * K * R₂ u‖
          ≤ (1 + u) * ((1 + u)⁻¹ * ‖K‖ * (1 + u)⁻¹) :=
            mul_le_mul_of_nonneg_left hmul h1u.le
        _ = ‖K‖ * (1 + u)⁻¹ := by field_simp [h1u.ne']
    have hterm2 : ‖DR₁ u * K * DR₂ u‖ ≤ ‖K‖ * (1 + u)⁻¹ := by
      have hmul : ‖DR₁ u * K * DR₂ u‖ ≤ (Real.sqrt (1 + u))⁻¹ * ‖K‖ * (Real.sqrt (1 + u))⁻¹ :=
        (opNorm_comp_le _ _).trans <|
          (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_right hDR₁_bd (norm_nonneg K)) hDR₂_bd (norm_nonneg _)
            (by positivity)
      refine hmul.trans_eq ?_
      have hsq : (Real.sqrt (1 + u))⁻¹ * (Real.sqrt (1 + u))⁻¹ = (1 + u)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt h1u.le]
      calc (Real.sqrt (1 + u))⁻¹ * ‖K‖ * (Real.sqrt (1 + u))⁻¹
          = ‖K‖ * ((Real.sqrt (1 + u))⁻¹ * (Real.sqrt (1 + u))⁻¹) := by ring
        _ = ‖K‖ * (1 + u)⁻¹ := by rw [hsq]
    dsimp only [f]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (Real.sqrt u)⁻¹ * ‖((1 + u : ℝ) : ℂ) • (R₁ u * K * R₂ u) - DR₁ u * K * DR₂ u‖
        ≤ (Real.sqrt u)⁻¹ *
            (‖((1 + u : ℝ) : ℂ) • (R₁ u * K * R₂ u)‖ + ‖DR₁ u * K * DR₂ u‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (Real.sqrt u)⁻¹ * (‖K‖ * (1 + u)⁻¹ + ‖K‖ * (1 + u)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = (2 * ‖K‖) * ((Real.sqrt u)⁻¹ / (1 + u)) := by ring
  have hdom_int : IntegrableOn (fun u : ℝ ↦ (2 * ‖K‖) * ((Real.sqrt u)⁻¹ / (1 + u))) (Set.Ioi 0) :=
    ((integrableOn_and_integral_balakrishnan 0).1.congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi).const_mul (2 * ‖K‖)
  -- Lift `f` into the closed Banach subspace of compact operators to show `∫ f` is compact.
  let Ksub : Submodule ℂ (H →L[ℂ] H) := compactOperator (RingHom.id ℂ) H H
  let _ : CompleteSpace Ksub := isClosed_setOfPred_isCompactOperator.completeSpace_coe
  let fK : ℝ → Ksub := fun u ↦ ⟨f u, hf_comp u⟩
  have hfK_cont : ContinuousOn fK (Set.Ioi 0) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hf_cont
  have hfK_int : IntegrableOn fK (Set.Ioi 0) :=
    hdom_int.mono' (hfK_cont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu ↦ hf_norm u hu))
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    hdom_int.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu ↦ hf_norm u hu))
  have hI_eq_coe :
      (∫ u in Set.Ioi (0 : ℝ), f u) = ((∫ u in Set.Ioi (0 : ℝ), fK u : Ksub) : H →L[ℂ] H) :=
    Ksub.subtypeL.integral_comp_comm hfK_int
  have hI_comp : IsCompactOperator ⇑(∫ u in Set.Ioi (0 : ℝ), f u) := by
    rw [hI_eq_coe]; exact (∫ u in Set.Ioi (0 : ℝ), fK u).2
  -- Identify `boundedPhase b₁ lam₁ * B - B * boundedPhase b₂ lam₂` with `π⁻¹ • ∫ f`.
  have hK_mat : ∀ (m : κ₁) (n : κ₂),
      ⟪b₁ m, K (b₂ n)⟫_ℂ = ((lam₁ m - lam₂ n : ℝ) : ℂ) * ⟪b₁ m, B (b₂ n)⟫_ℂ := fun m n ↦ by
    obtain ⟨hm, hem⟩ := heig₁ m
    obtain ⟨hn, hen⟩ := heig₂ n
    have h1 := hBK ⟨b₂ n, hn⟩
    rw [← h1, inner_sub_right, hen, map_smul, inner_smul_right,
      ← hD₁.isFormalAdjoint ⟨b₁ m, hm⟩ ⟨B (b₂ n), hBdom ⟨b₂ n, hn⟩⟩, hem, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  have hident : boundedPhase b₁ lam₁ * B - B * boundedPhase b₂ lam₂ =
      ((Real.pi⁻¹ : ℝ) : ℂ) • ∫ u in Set.Ioi (0 : ℝ), f u := by
    refine ext_on_hilbertBasis b₂ fun n ↦ hilbertBasis_ext b₁ fun m ↦ ?_
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, inner_sub_right,
      inner_smul_right, inner_basis_boundedPhase, boundedPhase_apply_basis, map_smul,
      inner_smul_right]
    let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
      (innerSL ℂ (b₁ m)).comp (ContinuousLinearMap.apply ℂ H (b₂ n))
    have hLint : ⟪b₁ m, (∫ u in Set.Ioi (0 : ℝ), f u) (b₂ n)⟫_ℂ =
        ∫ u in Set.Ioi (0 : ℝ), ⟪b₁ m, f u (b₂ n)⟫_ℂ :=
      (L.integral_comp_comm hf_int).symm
    rw [hLint]
    have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
        ⟪b₁ m, f u (b₂ n)⟫_ℂ =
          ((((lam₁ m * ((Real.sqrt u)⁻¹ / (1 + u + lam₁ m ^ 2)) -
              lam₂ n * ((Real.sqrt u)⁻¹ / (1 + u + lam₂ n ^ 2))) : ℝ)) : ℂ) *
            ⟪b₁ m, B (b₂ n)⟫_ℂ := by
      intro u hu
      have hmax : max u 0 = u := max_eq_left (le_of_lt hu)
      dsimp only [f]
      rw [smul_apply, sub_apply, smul_apply, inner_smul_right, inner_sub_right, inner_smul_right]
      have hR : ⟪b₁ m, (R₁ u * K * R₂ u) (b₂ n)⟫_ℂ =
          ((((1 + u + lam₁ m ^ 2)⁻¹ * (1 + u + lam₂ n ^ 2)⁻¹ : ℝ)) : ℂ) * ⟪b₁ m, K (b₂ n)⟫_ℂ := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp]
        dsimp only [R₁, R₂]
        rw [inner_basis_hilbertDiag, mkLinfty_apply, hilbertDiag_apply_basis, mkLinfty_apply,
          map_smul, inner_smul_right, hmax]
        push_cast; ring
      have hDR : ⟪b₁ m, (DR₁ u * K * DR₂ u) (b₂ n)⟫_ℂ =
          (((lam₁ m / (1 + u + lam₁ m ^ 2) * (lam₂ n / (1 + u + lam₂ n ^ 2)) : ℝ)) : ℂ) *
            ⟪b₁ m, K (b₂ n)⟫_ℂ := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp]
        dsimp only [DR₁, DR₂]
        rw [inner_basis_hilbertDiag, mkLinfty_apply, hilbertDiag_apply_basis, mkLinfty_apply,
          map_smul, inner_smul_right, hmax]
        push_cast; ring
      rw [hR, hDR, hK_mat m n]
      have hsc := balakrishnan_scalar_id u (lam₁ m) (lam₂ n) hu
      have hsc' : (Real.sqrt u)⁻¹ * ((lam₁ m - lam₂ n) *
          ((1 + u) * (1 + u + lam₁ m ^ 2)⁻¹ * (1 + u + lam₂ n ^ 2)⁻¹ -
            (lam₁ m / (1 + u + lam₁ m ^ 2)) * (lam₂ n / (1 + u + lam₂ n ^ 2)))) =
          lam₁ m * ((Real.sqrt u)⁻¹ / (1 + u + lam₁ m ^ 2)) -
            lam₂ n * ((Real.sqrt u)⁻¹ / (1 + u + lam₂ n ^ 2)) := by
        rw [hsc]; ring
      have hscC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsc'
      push_cast at hscC ⊢
      linear_combination hscC * ⟪b₁ m, B (b₂ n)⟫_ℂ
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const]
    have hreal : (∫ u in Set.Ioi (0 : ℝ),
        (((lam₁ m * ((Real.sqrt u)⁻¹ / (1 + u + lam₁ m ^ 2)) -
            lam₂ n * ((Real.sqrt u)⁻¹ / (1 + u + lam₂ n ^ 2))) : ℝ) : ℂ)) =
        (((lam₁ m * (Real.pi / Real.sqrt (1 + lam₁ m ^ 2)) -
            lam₂ n * (Real.pi / Real.sqrt (1 + lam₂ n ^ 2))) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]
      congr 1
      have h1 := integrableOn_and_integral_balakrishnan (lam₁ m)
      have h2 := integrableOn_and_integral_balakrishnan (lam₂ n)
      rw [integral_sub (h1.1.const_mul _) (h2.1.const_mul _),
        integral_const_mul, integral_const_mul, h1.2, h2.2]
    rw [hreal]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    have hcal : (Real.pi⁻¹ : ℂ) *
        ((lam₁ m : ℂ) * ((Real.pi : ℂ) / (Real.sqrt (1 + lam₁ m ^ 2) : ℂ)) -
          (lam₂ n : ℂ) * ((Real.pi : ℂ) / (Real.sqrt (1 + lam₂ n ^ 2) : ℂ))) =
        (lam₁ m : ℂ) / (Real.sqrt (1 + lam₁ m ^ 2) : ℂ) -
          (lam₂ n : ℂ) / (Real.sqrt (1 + lam₂ n ^ 2) : ℂ) := by
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
      field_simp [hpiC]
    linear_combination -hcal * ⟪b₁ m, B (b₂ n)⟫_ℂ
  rw [hident]
  exact hI_comp.smul _

end BoundedPhaseOp

section FredholmModuleConstruction

variable {𝒜 A H : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **bounded even Fredholm module** `(repExtend, boundedPhase b lam, E.grading)` over a
unital `C*`-algebra `A` obtained from a unital compact-resolvent even spectral triple `E` along a
dense matrix-spectrally-invariant inclusion `ι : 𝒜 →⋆ₐ[ℂ] A`. -/
def evenFredholmModuleOfSpectralTriple {κ : Type*} (E : EvenSpectralTriple 𝒜 H)
    (h1 : E.rep 1 = 1) (hc : E.toSpectralTriple.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) :
    EvenFredholmModule A H where
  rep := (repExtend E.toSpectralTriple h1 ι hι).toNonUnitalStarAlgHom
  operator := boundedPhase b lam
  isSelfAdjoint_operator := isSelfAdjoint_boundedPhase b lam
  isCompactOperator_commutator x :=
    isCompactOperator_commutator_repExtend E.toSpectralTriple h1 ι hι (fun a ↦
      isCompactOperator_boundedPhase_intertwine E.isSelfAdjoint_dirac hc b lam heig b lam heig
        (fun y ↦ (E.isOperatorLipschitz_rep a).map_mem_domain y)
        (fun y ↦ (E.dirac.commutatorCLM_apply_coe E.dense_domain
          (E.isOperatorLipschitz_rep a) y).symm)) x
  isCompactOperator_mul_self_sub_one_mul _ :=
    (isCompactOperator_boundedPhase_mul_self_sub_one hc b lam heig).comp_clm _
  grading := E.grading
  isSelfAdjoint_grading := E.isSelfAdjoint_grading
  grading_mul_grading := E.grading_mul_grading
  commute_grading_rep x := commute_grading_repExtend E h1 ι hι x
  grading_mul_operator := grading_mul_boundedPhase E b lam heig

@[simp] theorem evenFredholmModuleOfSpectralTriple_rep {κ : Type*} (E : EvenSpectralTriple 𝒜 H)
    (h1 : E.rep 1 = 1) (hc : E.toSpectralTriple.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (x : A) :
    (evenFredholmModuleOfSpectralTriple E h1 hc b lam heig ι hι).rep x =
      repExtend E.toSpectralTriple h1 ι hι x := by
  rw [evenFredholmModuleOfSpectralTriple]; rfl

@[simp] theorem evenFredholmModuleOfSpectralTriple_operator {κ : Type*}
    (E : EvenSpectralTriple 𝒜 H) (h1 : E.rep 1 = 1) (hc : E.toSpectralTriple.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) :
    (evenFredholmModuleOfSpectralTriple E h1 hc b lam heig ι hι).operator =
      boundedPhase b lam := by
  rw [evenFredholmModuleOfSpectralTriple]

@[simp] theorem evenFredholmModuleOfSpectralTriple_grading {κ : Type*}
    (E : EvenSpectralTriple 𝒜 H) (h1 : E.rep 1 = 1) (hc : E.toSpectralTriple.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) :
    (evenFredholmModuleOfSpectralTriple E h1 hc b lam heig ι hι).grading = E.grading := by
  rw [evenFredholmModuleOfSpectralTriple]

private lemma indexPairing_perturb_eq_hilbertTrace_kerProj {A₀ B₀ H₀ κ₁ : Type*}
    [Ring A₀] [StarRing A₀] [Algebra ℂ A₀] [Ring B₀] [StarRing B₀] [Algebra ℂ B₀]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (M_r : EvenFredholmModule A₀ H₀) (eA : A₀) (heA : IsStarProjection eA)
    (E₁ : EvenSpectralTriple B₀ H₀) (P : H₀ →L[ℂ] H₀)
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E₁.grading P)
    (hP_dom : ∀ x : E₁.dirac.domain, P x ∈ E₁.dirac.domain)
    (hP_comm : ∀ x : E₁.dirac.domain, E₁.dirac ⟨P x, hP_dom x⟩ = P (E₁.dirac x))
    (hMr_rep : M_r.rep eA = P) (hMr_grad : M_r.grading = E₁.grading)
    (b₁ : HilbertBasis κ₁ ℂ H₀) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ E₁.dirac.domain, E₁.dirac ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (hKF_comp : IsCompactOperator ⇑(boundedPhase b₁ lam₁ - M_r.operator)) :
    (M_r.indexPairing eA : ℂ) = hilbertTrace (E₁.grading * P * kerProj b₁ lam₁) ∧
      IsTraceClass (E₁.grading * P * kerProj b₁ lam₁) := by
  classical
  let F₁ := boundedPhase b₁ lam₁
  let K_F := F₁ - M_r.operator
  have hKF_sa : IsSelfAdjoint K_F :=
    (isSelfAdjoint_boundedPhase b₁ lam₁).sub M_r.isSelfAdjoint_operator
  have hKF_γ : M_r.grading * K_F = -(K_F * M_r.grading) := by
    dsimp only [K_F]
    rw [hMr_grad, mul_sub, sub_mul, grading_mul_boundedPhase E₁ b₁ lam₁ heig₁,
      ← hMr_grad, M_r.grading_mul_operator]
    abel
  have hKF_mul : ∀ a : A₀, IsCompactOperator ⇑(K_F * M_r.rep a) :=
    fun a ↦ hKF_comp.comp_clm (M_r.rep a)
  let M' := M_r.perturb K_F hKF_sa hKF_mul hKF_γ
  have hidx_pert : M_r.indexPairing eA = M'.indexPairing eA :=
    (M_r.indexPairing_perturb K_F hKF_sa hKF_mul hKF_γ heA).symm
  have hM'_op : M'.operator = F₁ := by
    dsimp only [M']
    rw [EvenFredholmModule.perturb_toFredholmModule, FredholmModule.perturb_operator]
    dsimp only [K_F]
    abel
  have hM'_rep : M'.rep eA = P := by
    dsimp only [M']
    rw [EvenFredholmModule.perturb_toFredholmModule, FredholmModule.perturb_rep, hMr_rep]
  have hM'_grad : M'.grading = E₁.grading := by
    dsimp only [M']
    rw [EvenFredholmModule.perturb_grading, hMr_grad]
  have hF₁_P : P * F₁ = F₁ * P :=
    hilbertDiag_commute_of_commute_dirac E₁.isSelfAdjoint_dirac b₁ lam₁ heig₁
      hP_dom hP_comm (fun x ↦ ((x / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)) (M := 1) fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_div_sqrt_one_add_sq_le_one x
  have hF₁_γ : E₁.grading * F₁ = -(F₁ * E₁.grading) :=
    grading_mul_boundedPhase E₁ b₁ lam₁ heig₁
  let K₀ := kerProj b₁ lam₁
  have hK₀_eq : K₀ = hilbertDiag b₁ (mkLinfty (fun k ↦ if lam₁ k = 0 then (1 : ℂ) else 0)
      (M := 1) fun k ↦ by split_ifs <;> simp) :=
    ext_on_hilbertBasis b₁ fun k ↦ by
      rw [kerProj_apply_basis, hilbertDiag_apply_basis, mkLinfty_apply]
  have hK₀_sa : IsSelfAdjoint K₀ := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hK₀_eq]
    exact hilbertDiag_adjoint b₁ _ _ fun k ↦ by rw [mkLinfty_apply]; split_ifs <;> simp
  have hK₀_idemp : K₀ * K₀ = K₀ := ext_on_hilbertBasis b₁ fun k ↦ by
    simp only [K₀, mul_apply_eq_comp, kerProj_apply_basis, map_smul, smul_smul]
    split_ifs <;> simp
  have hK₀_P : P * K₀ = K₀ * P := by
    rw [hK₀_eq]
    exact hilbertDiag_commute_of_commute_dirac E₁.isSelfAdjoint_dirac b₁ lam₁ heig₁
      hP_dom hP_comm (fun x ↦ if x = 0 then (1 : ℂ) else 0) (M := 1) fun x ↦ by split_ifs <;> simp
  have hK₀_γ : K₀ * E₁.grading = E₁.grading * K₀ := by
    have h := hilbertDiag_grading_comm E₁.isSelfAdjoint_dirac b₁ lam₁ heig₁
      E₁.grading_mem_domain E₁.dirac_grading (fun x ↦ if x = 0 then (1 : ℂ) else 0) (M := 1)
      (fun x ↦ by split_ifs <;> simp) 1 (fun x ↦ by simp)
    rw [hK₀_eq]
    simpa only [one_smul] using h
  let Qp := M'.projPos eA * K₀
  let Qm := M'.projNeg eA * K₀
  have hprojPos_sa : IsSelfAdjoint (M'.projPos eA) := by
    rw [EvenFredholmModule.projPos_def, EvenFredholmModule.posProj_def, hM'_rep, hM'_grad,
      IsSelfAdjoint, star_mul, star_smul, star_add, star_one, hP_sa.star_eq,
      E₁.isSelfAdjoint_grading.star_eq]
    simp only [star_inv₀, RCLike.star_def, map_ofNat, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, mul_one, one_mul, hγP.eq]
  have hprojNeg_sa : IsSelfAdjoint (M'.projNeg eA) := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.negProj_def, hM'_rep, hM'_grad,
      IsSelfAdjoint, star_mul, star_smul, star_sub, star_one, hP_sa.star_eq,
      E₁.isSelfAdjoint_grading.star_eq]
    simp only [star_inv₀, RCLike.star_def, map_ofNat, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul, mul_one, one_mul, hγP.eq]
  have hprojPos_idemp : M'.projPos eA * M'.projPos eA = M'.projPos eA := by
    rw [EvenFredholmModule.projPos_def, EvenFredholmModule.posProj_def, hM'_rep, hM'_grad]
    have hsq : (1 + E₁.grading) * (1 + E₁.grading) = (2 : ℂ) • (1 + E₁.grading) := by
      simp only [add_mul, mul_add, one_mul, mul_one, E₁.grading_mul_grading, two_smul]; abel
    calc P * ((2⁻¹ : ℂ) • (1 + E₁.grading)) * (P * ((2⁻¹ : ℂ) • (1 + E₁.grading)))
        = (2⁻¹ * 2⁻¹ : ℂ) • (P * (1 + E₁.grading) * P * (1 + E₁.grading)) := by
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = (2⁻¹ * 2⁻¹ : ℂ) • ((P * P) * ((1 + E₁.grading) * (1 + E₁.grading))) := by
            congr 1
            have hcomm : (1 + E₁.grading) * P = P * (1 + E₁.grading) := by
              rw [add_mul, mul_add, one_mul, mul_one, hγP.eq]
            calc P * (1 + E₁.grading) * P * (1 + E₁.grading)
                = P * ((1 + E₁.grading) * P) * (1 + E₁.grading) := by simp only [mul_assoc]
              _ = (P * P) * ((1 + E₁.grading) * (1 + E₁.grading)) := by
                  rw [hcomm]; simp only [mul_assoc]
      _ = (2⁻¹ * 2⁻¹ : ℂ) • (P * ((2 : ℂ) • (1 + E₁.grading))) := by rw [hP_idemp, hsq]
      _ = P * ((2⁻¹ : ℂ) • (1 + E₁.grading)) := by
            rw [mul_smul_comm, smul_smul, show (2⁻¹ * 2⁻¹ : ℂ) * 2 = 2⁻¹ by norm_num,
              mul_smul_comm]
  have hprojNeg_idemp : M'.projNeg eA * M'.projNeg eA = M'.projNeg eA := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.negProj_def, hM'_rep, hM'_grad]
    have hsq : (1 - E₁.grading) * (1 - E₁.grading) = (2 : ℂ) • (1 - E₁.grading) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, E₁.grading_mul_grading, two_smul]; abel
    calc P * ((2⁻¹ : ℂ) • (1 - E₁.grading)) * (P * ((2⁻¹ : ℂ) • (1 - E₁.grading)))
        = (2⁻¹ * 2⁻¹ : ℂ) • (P * (1 - E₁.grading) * P * (1 - E₁.grading)) := by
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = (2⁻¹ * 2⁻¹ : ℂ) • ((P * P) * ((1 - E₁.grading) * (1 - E₁.grading))) := by
            congr 1
            have hcomm : (1 - E₁.grading) * P = P * (1 - E₁.grading) := by
              rw [sub_mul, mul_sub, one_mul, mul_one, hγP.eq]
            calc P * (1 - E₁.grading) * P * (1 - E₁.grading)
                = P * ((1 - E₁.grading) * P) * (1 - E₁.grading) := by simp only [mul_assoc]
              _ = (P * P) * ((1 - E₁.grading) * (1 - E₁.grading)) := by
                  rw [hcomm]; simp only [mul_assoc]
      _ = (2⁻¹ * 2⁻¹ : ℂ) • (P * ((2 : ℂ) • (1 - E₁.grading))) := by rw [hP_idemp, hsq]
      _ = P * ((2⁻¹ : ℂ) • (1 - E₁.grading)) := by
            rw [mul_smul_comm, smul_smul, show (2⁻¹ * 2⁻¹ : ℂ) * 2 = 2⁻¹ by norm_num,
              mul_smul_comm]
  have hK₀_projPos : M'.projPos eA * K₀ = K₀ * M'.projPos eA := by
    rw [EvenFredholmModule.projPos_def, EvenFredholmModule.posProj_def, hM'_rep, hM'_grad]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one]
    congr 1
    calc P * K₀ + P * E₁.grading * K₀ = K₀ * P + P * (K₀ * E₁.grading) := by
          rw [hK₀_P, mul_assoc P, ← hK₀_γ]
      _ = K₀ * P + K₀ * (P * E₁.grading) := by rw [← mul_assoc P, hK₀_P, mul_assoc]
  have hK₀_projNeg : M'.projNeg eA * K₀ = K₀ * M'.projNeg eA := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.negProj_def, hM'_rep, hM'_grad]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one]
    congr 1
    calc P * K₀ - P * E₁.grading * K₀ = K₀ * P - P * (K₀ * E₁.grading) := by
          rw [hK₀_P, mul_assoc P, ← hK₀_γ]
      _ = K₀ * P - K₀ * (P * E₁.grading) := by rw [← mul_assoc P, hK₀_P, mul_assoc]
  have hQp_sa : IsSelfAdjoint Qp := by
    rw [IsSelfAdjoint, star_mul, hK₀_sa.star_eq, hprojPos_sa.star_eq, ← hK₀_projPos]
  have hQm_sa : IsSelfAdjoint Qm := by
    rw [IsSelfAdjoint, star_mul, hK₀_sa.star_eq, hprojNeg_sa.star_eq, ← hK₀_projNeg]
  have hQp_idemp : Qp * Qp = Qp := by
    calc Qp * Qp = M'.projPos eA * (K₀ * M'.projPos eA) * K₀ := by simp only [Qp, mul_assoc]
      _ = (M'.projPos eA * M'.projPos eA) * (K₀ * K₀) := by
            rw [← hK₀_projPos]; simp only [mul_assoc]
      _ = Qp := by rw [hprojPos_idemp, hK₀_idemp]
  have hQm_idemp : Qm * Qm = Qm := by
    calc Qm * Qm = M'.projNeg eA * (K₀ * M'.projNeg eA) * K₀ := by simp only [Qm, mul_assoc]
      _ = (M'.projNeg eA * M'.projNeg eA) * (K₀ * K₀) := by
            rw [← hK₀_projNeg]; simp only [mul_assoc]
      _ = Qm := by rw [hprojNeg_idemp, hK₀_idemp]
  have hF₁_inter_pos : M'.projNeg eA * F₁ = F₁ * M'.projPos eA := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.projPos_def,
      EvenFredholmModule.negProj_def, EvenFredholmModule.posProj_def, hM'_rep, hM'_grad]
    simp only [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc P * (1 - E₁.grading) * F₁ = P * (F₁ - E₁.grading * F₁) := by
          rw [mul_assoc, sub_mul, one_mul]
      _ = P * (F₁ + F₁ * E₁.grading) := by rw [hF₁_γ, sub_neg_eq_add]
      _ = (P * F₁) * (1 + E₁.grading) := by rw [mul_add, mul_add, mul_one, mul_assoc]
      _ = F₁ * (P * (1 + E₁.grading)) := by rw [hF₁_P, mul_assoc]
  have hF₁_inter_neg : M'.projPos eA * F₁ = F₁ * M'.projNeg eA := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.projPos_def,
      EvenFredholmModule.negProj_def, EvenFredholmModule.posProj_def, hM'_rep, hM'_grad]
    simp only [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc P * (1 + E₁.grading) * F₁ = P * (F₁ + E₁.grading * F₁) := by
          rw [mul_assoc, add_mul, one_mul]
      _ = P * (F₁ - F₁ * E₁.grading) := by rw [hF₁_γ, ← sub_eq_add_neg]
      _ = (P * F₁) * (1 - E₁.grading) := by rw [mul_sub, mul_sub, mul_one, mul_assoc]
      _ = F₁ * (P * (1 - E₁.grading)) := by rw [hF₁_P, mul_assoc]
  have hF₁_zero_iff : ∀ x, F₁ x = 0 ↔ K₀ x = x := fun x ↦ by
    constructor
    · intro hx
      refine hilbertBasis_ext b₁ fun k ↦ ?_
      rw [inner_basis_kerProj]
      by_cases hk : lam₁ k = 0
      · simp [hk]
      · simp only [hk, ite_false, zero_mul]
        have h0 := congrArg (fun y ↦ ⟪b₁ k, y⟫_ℂ) hx
        rw [inner_zero_right, inner_basis_boundedPhase] at h0
        have hne : ((lam₁ k / Real.sqrt (1 + lam₁ k ^ 2) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (div_ne_zero hk (Real.sqrt_pos.mpr (by positivity)).ne')
        exact ((mul_eq_zero.mp h0).resolve_left hne).symm
    · intro hx
      refine hilbertBasis_ext b₁ fun k ↦ ?_
      rw [inner_zero_right, inner_basis_boundedPhase]
      by_cases hk : lam₁ k = 0
      · simp [hk]
      · have h0 := congrArg (fun y ↦ ⟪b₁ k, y⟫_ℂ) hx
        rw [inner_basis_kerProj] at h0
        simp only [hk, ite_false, zero_mul] at h0
        rw [← h0, mul_zero]
  have hmem_pos_fix : ∀ ξ : M'.chiralSubspacePos eA, M'.projPos eA ξ = ξ := fun ξ ↦ by
    obtain ⟨x, hx⟩ := (M'.mem_chiralSubspacePos_iff eA ξ).1 ξ.2
    rw [← hx, ← mul_apply_eq_comp, hprojPos_idemp]
  have hmem_neg_fix : ∀ η : M'.chiralSubspaceNeg eA, M'.projNeg eA η = η := fun η ↦ by
    obtain ⟨x, hx⟩ := (M'.mem_chiralSubspaceNeg_iff eA η).1 η.2
    rw [← hx, ← mul_apply_eq_comp, hprojNeg_idemp]
  let fPos : LinearMap.ker (M'.chiralCompressionPos eA :
      M'.chiralSubspacePos eA →ₗ[ℂ] M'.chiralSubspaceNeg eA) →ₗ[ℂ]
      LinearMap.range (Qp : H₀ →ₗ[ℂ] H₀) :=
    { toFun := fun ξ ↦ ⟨ξ.1.1, ⟨ξ.1.1, by
        have hker : M'.projNeg eA (F₁ ξ.1.1) = 0 := by
          have h0 := congrArg Subtype.val ξ.2
          simpa only [ContinuousLinearMap.coe_coe,
            EvenFredholmModule.coe_chiralCompressionPos_apply, hM'_op, Submodule.coe_zero] using h0
        have hF0 : F₁ ξ.1.1 = 0 := by
          rw [← mul_apply_eq_comp, hF₁_inter_pos, mul_apply_eq_comp, hmem_pos_fix] at hker
          exact hker
        change M'.projPos eA (K₀ ξ.1.1) = ξ.1.1
        rw [(hF₁_zero_iff _).1 hF0, hmem_pos_fix]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eKerPos : LinearMap.ker (M'.chiralCompressionPos eA :
      M'.chiralSubspacePos eA →ₗ[ℂ] M'.chiralSubspaceNeg eA) ≃ₗ[ℂ]
      LinearMap.range (Qp : H₀ →ₗ[ℂ] H₀) :=
    LinearEquiv.ofBijective fPos
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (fun z : LinearMap.range (Qp : H₀ →ₗ[ℂ] H₀) ↦ z.1) h)), by
        rintro ⟨v, x, rfl⟩
        have hv_pos : Qp x ∈ M'.chiralSubspacePos eA :=
          (M'.mem_chiralSubspacePos_iff eA _).2 ⟨K₀ x, rfl⟩
        have hv_K0 : K₀ (Qp x) = Qp x := by
          change (K₀ * (M'.projPos eA * K₀)) x = (M'.projPos eA * K₀) x
          rw [← mul_assoc, ← hK₀_projPos, mul_assoc, hK₀_idemp]
        have hv_ker : (⟨Qp x, hv_pos⟩ : M'.chiralSubspacePos eA) ∈
            LinearMap.ker (M'.chiralCompressionPos eA :
              M'.chiralSubspacePos eA →ₗ[ℂ] M'.chiralSubspaceNeg eA) := by
          apply Subtype.ext
          rw [ContinuousLinearMap.coe_coe, EvenFredholmModule.coe_chiralCompressionPos_apply,
            hM'_op, Submodule.coe_zero, ← mul_apply_eq_comp, hF₁_inter_pos, mul_apply_eq_comp,
            hmem_pos_fix]
          exact (hF₁_zero_iff _).2 hv_K0
        exact ⟨⟨⟨Qp x, hv_pos⟩, hv_ker⟩, Subtype.ext rfl⟩⟩
  let fNeg : LinearMap.ker (M'.chiralCompressionNeg eA :
      M'.chiralSubspaceNeg eA →ₗ[ℂ] M'.chiralSubspacePos eA) →ₗ[ℂ]
      LinearMap.range (Qm : H₀ →ₗ[ℂ] H₀) :=
    { toFun := fun η ↦ ⟨η.1.1, ⟨η.1.1, by
        have hker : M'.projPos eA (F₁ η.1.1) = 0 := by
          have h0 := congrArg Subtype.val η.2
          simpa only [ContinuousLinearMap.coe_coe,
            EvenFredholmModule.coe_chiralCompressionNeg_apply, hM'_op, Submodule.coe_zero] using h0
        have hF0 : F₁ η.1.1 = 0 := by
          rw [← mul_apply_eq_comp, hF₁_inter_neg, mul_apply_eq_comp, hmem_neg_fix] at hker
          exact hker
        change M'.projNeg eA (K₀ η.1.1) = η.1.1
        rw [(hF₁_zero_iff _).1 hF0, hmem_neg_fix]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eKerNeg : LinearMap.ker (M'.chiralCompressionNeg eA :
      M'.chiralSubspaceNeg eA →ₗ[ℂ] M'.chiralSubspacePos eA) ≃ₗ[ℂ]
      LinearMap.range (Qm : H₀ →ₗ[ℂ] H₀) :=
    LinearEquiv.ofBijective fNeg
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (fun z : LinearMap.range (Qm : H₀ →ₗ[ℂ] H₀) ↦ z.1) h)), by
        rintro ⟨v, x, rfl⟩
        have hv_neg : Qm x ∈ M'.chiralSubspaceNeg eA :=
          (M'.mem_chiralSubspaceNeg_iff eA _).2 ⟨K₀ x, rfl⟩
        have hv_K0 : K₀ (Qm x) = Qm x := by
          change (K₀ * (M'.projNeg eA * K₀)) x = (M'.projNeg eA * K₀) x
          rw [← mul_assoc, ← hK₀_projNeg, mul_assoc, hK₀_idemp]
        have hv_ker : (⟨Qm x, hv_neg⟩ : M'.chiralSubspaceNeg eA) ∈
            LinearMap.ker (M'.chiralCompressionNeg eA :
              M'.chiralSubspaceNeg eA →ₗ[ℂ] M'.chiralSubspacePos eA) := by
          apply Subtype.ext
          rw [ContinuousLinearMap.coe_coe, EvenFredholmModule.coe_chiralCompressionNeg_apply,
            hM'_op, Submodule.coe_zero, ← mul_apply_eq_comp, hF₁_inter_neg, mul_apply_eq_comp,
            hmem_neg_fix]
          exact (hF₁_zero_iff _).2 hv_K0
        exact ⟨⟨⟨Qm x, hv_neg⟩, hv_ker⟩, Subtype.ext rfl⟩⟩
  have hQp_fin : FiniteDimensional ℂ (LinearMap.range (Qp : H₀ →ₗ[ℂ] H₀)) := by
    let _ := M'.finiteDimensional_ker_chiralCompressionPos heA
    exact eKerPos.finiteDimensional
  have hQm_fin : FiniteDimensional ℂ (LinearMap.range (Qm : H₀ →ₗ[ℂ] H₀)) := by
    let _ := M'.finiteDimensional_ker_chiralCompressionNeg heA
    exact eKerNeg.finiteDimensional
  have hQp_tc : IsTraceClass Qp := isTraceClass_of_finiteDimensional_range hQp_fin
  have hQm_tc : IsTraceClass Qm := isTraceClass_of_finiteDimensional_range hQm_fin
  have hQp_sub_Qm : Qp - Qm = E₁.grading * P * K₀ := by
    rw [show Qp - Qm = (M'.projPos eA - M'.projNeg eA) * K₀ from (sub_mul _ _ _).symm]
    congr 1
    rw [EvenFredholmModule.projPos_def, EvenFredholmModule.projNeg_def,
      EvenFredholmModule.posProj_def, EvenFredholmModule.negProj_def, hM'_rep, hM'_grad,
      ← mul_sub, ← smul_sub]
    have hdiff : (1 + E₁.grading) - (1 - E₁.grading) = (2 : ℂ) • E₁.grading := by
      rw [two_smul]; abel
    rw [hdiff, smul_smul]
    norm_num
    rw [hγP.eq]
  refine ⟨?_, hQp_sub_Qm ▸ isTraceClass_sub hQp_tc hQm_tc⟩
  rw [hidx_pert, M'.indexPairing_eq_finrank_ker_sub heA, eKerPos.finrank_eq, eKerNeg.finrank_eq,
    ← hQp_sub_Qm, hilbertTrace_sub hQp_tc hQm_tc,
    hilbertTrace_of_isOrthogonalProjection b₁ hQp_sa hQp_idemp hQp_fin,
    hilbertTrace_of_isOrthogonalProjection b₁ hQm_sa hQm_idemp hQm_fin]
  push_cast; rfl

/-- **Identification of the bounded Fredholm index pairing with the algebraic chiral Dirac index**:
for every `r : ℕ` and star projection `e : Matrix (Fin r) (Fin r) 𝒜`, the matrix-amplified
Fredholm index pairing of `evenFredholmModuleOfSpectralTriple` at `e.map ι` equals the algebraic
index of `projChiralDirac (evenMatrixAmplify E r) (matrixSpectralRep E.toSpectralTriple r e)`. -/
theorem indexPairing_evenFredholmMatrixAmplify_eq_index_projChiralDirac {κ : Type*}
    (E : EvenSpectralTriple 𝒜 H) (h1 : E.rep 1 = 1) (hc : E.toSpectralTriple.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι)
    (r : ℕ) (e : Matrix (Fin r) (Fin r) 𝒜) (he : IsStarProjection e) :
    let E_r := evenMatrixAmplify E r
    let P := matrixSpectralRep E.toSpectralTriple r e
    let hP_idemp : P * P = P := by
      change matrixSpectralRep E.toSpectralTriple r e *
          matrixSpectralRep E.toSpectralTriple r e = _
      rw [← map_mul, he.isIdempotentElem.eq]
    let hγP : Commute E_r.grading P := by
      simpa only [E_r, P, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep] using
        E_r.commute_grading_rep e
    (evenFredholmMatrixAmplify
      (evenFredholmModuleOfSpectralTriple E h1 hc b lam heig ι hι) r).indexPairing (e.map ι) =
      (projChiralDirac E_r P hP_idemp hγP).index := by
  classical
  intro E_r P hP_idemp hγP
  let M_A := evenFredholmModuleOfSpectralTriple E h1 hc b lam heig ι hι
  let M_r := evenFredholmMatrixAmplify M_A r
  let eA : Matrix (Fin r) (Fin r) A := e.map ι
  have heA : IsStarProjection eA := StarProjection.MatrixProjection.isStarProjection_map_matrix ι he
  have hP_sa : IsSelfAdjoint P := by
    change star (matrixSpectralRep E.toSpectralTriple r e) = _
    rw [← map_star, he.isSelfAdjoint.star_eq]
  have hP : E_r.dirac.IsOperatorLipschitz P := by
    simpa only [E_r, P, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_rep] using
      E_r.isOperatorLipschitz_rep e
  have hMr_rep : M_r.rep eA = P := by
    ext x i
    simp [M_r, M_A, eA, P, matrixFredholmRep_apply, matrixSpectralRep_apply]
  have hMr_op : M_r.operator = boundedPhase (matrixHilbertBasis b r) (matrixEigenval lam r) := by
    rw [evenFredholmMatrixAmplify_operator, evenFredholmModuleOfSpectralTriple_operator,
      boundedPhase_matrixHilbertBasis]
  have hMr_grad : M_r.grading = E_r.grading := by
    rw [evenFredholmMatrixAmplify_grading, evenFredholmModuleOfSpectralTriple_grading,
      evenMatrixAmplify_grading]
  let b_r := matrixHilbertBasis b r
  let lam_r := matrixEigenval lam r
  have hdirac_r : E_r.dirac = matrixDirac E.dirac r := by
    simp only [E_r, evenMatrixAmplify_toSpectralTriple, matrixAmplifySpectral_dirac]
  have heig_r : ∀ p, ∃ hp : b_r p ∈ E_r.dirac.domain,
      E_r.dirac ⟨b_r p, hp⟩ = (lam_r p : ℂ) • b_r p :=
    hdirac_r.symm ▸ matrixHilbertBasis_eigenvector b lam heig r
  have hfin_r := matrixEigenval_finite_zero hfin r
  have hsumm_r := matrixEigenval_summable hsumm r
  have hcomp_r : E_r.dirac.HasCompactResolvent :=
    hdirac_r.symm ▸ hasCompactResolvent_matrixDirac E.isSelfAdjoint_dirac hc r
  let hV := isSelfAdjoint_decouplingPerturb E_r hP_sa hP_idemp hP
  let E₁ := decoupledTriple E_r P hP_sa hP_idemp hγP hP
  obtain ⟨hfin₁, hsumm₁⟩ := perturbEig_summable E_r.isSelfAdjoint_dirac hcomp_r b_r lam_r
    heig_r hfin_r hs₀ hsumm_r hV 1
  let b₁ := perturbBasis E_r.isSelfAdjoint_dirac hcomp_r hV 1
  let lam₁ := perturbEig E_r.isSelfAdjoint_dirac hcomp_r hV 1
  have heig₁ : ∀ k, ∃ hk : b₁ k ∈ E₁.dirac.domain, E₁.dirac ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k := by
    intro k
    obtain ⟨hk, heq⟩ := perturbEig_spec E_r.isSelfAdjoint_dirac hcomp_r hV 1 k
    have hkD : b₁ k ∈ E_r.dirac.domain := hk
    have happ := perturbDirac_apply E_r.dirac (decouplingPerturb E_r P hP) 1 ⟨_, hkD⟩
    rw [one_smul] at happ
    refine ⟨hkD, ?_⟩
    change decouplingPerturb E_r P hP (b₁ k) + E_r.dirac ⟨_, hkD⟩ = _
    exact happ.symm.trans heq
  have hcomp₁ : E₁.dirac.HasCompactResolvent := by
    have h := hasCompactResolvent_perturbDirac E_r.isSelfAdjoint_dirac hcomp_r hV 1
    have hE₁ : E₁.dirac = perturbDirac E_r.dirac (decouplingPerturb E_r P hP) 1 := by
      rw [perturbDirac_one]; rfl
    rwa [hE₁]
  have hKF_comp : IsCompactOperator ⇑(boundedPhase b₁ lam₁ - M_r.operator) := by
    have hB : IsCompactOperator ⇑(boundedPhase b₁ lam₁ * 1 - 1 * boundedPhase b_r lam_r) :=
      isCompactOperator_boundedPhase_intertwine E₁.isSelfAdjoint_dirac hcomp₁ b₁ lam₁ heig₁
        b_r lam_r heig_r (B := 1) (K := decouplingPerturb E_r P hP) (fun x ↦ x.2) fun x ↦ by
          change (decouplingPerturb E_r P hP x.1 + E_r.dirac x) - E_r.dirac x = _
          abel
    simpa only [hMr_op, mul_one, one_mul] using hB
  obtain ⟨hMr_tr, hK₀_tc⟩ := indexPairing_perturb_eq_hilbertTrace_kerProj M_r eA heA E₁ P
    hP_sa hP_idemp hγP (fun x ↦ hP.map_mem_domain x)
    (decoupledTriple_dirac_comm_proj E_r hP_sa hP_idemp hγP hP) hMr_rep hMr_grad
    b₁ lam₁ heig₁ hKF_comp
  let K₀ := kerProj b₁ lam₁
  have hMr_tr' : (M_r.indexPairing eA : ℂ) = hilbertTrace (E_r.grading * P * K₀) := hMr_tr
  have hK₀_tc' : IsTraceClass (E_r.grading * P * K₀) := hK₀_tc
  have hms : ∀ {t : ℝ}, 0 < t →
      hilbertTrace (E_r.grading * P * heatOp b₁ lam₁ t) =
        ((projChiralDirac E_r P hP_idemp hγP).index : ℂ) :=
    (fredholm_and_mckeanSinger_decoupled E_r hP_sa hP_idemp hγP hP b₁ lam₁ heig₁
      hfin₁ (by linarith : 0 ≤ s₀ + 2) hsumm₁).2.2
  have hK₀_tr_tsum : hilbertTrace (E_r.grading * P * K₀) =
      ∑' k, (if lam₁ k = 0 then (1 : ℂ) else 0) * ⟪b₁ k, E_r.grading (P (b₁ k))⟫_ℂ := by
    rw [← operatorTraceOn_eq_hilbertTrace hK₀_tc' b₁, operatorTraceOn_def]
    refine tsum_congr fun k ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, kerProj_apply_basis, map_smul, map_smul,
      inner_smul_right]
  have hheat_tsum : ∀ {t : ℝ}, 0 < t →
      hilbertTrace (E_r.grading * P * heatOp b₁ lam₁ t) =
        ∑' k, ((Real.exp (-t * lam₁ k ^ 2) : ℝ) : ℂ) * ⟪b₁ k, E_r.grading (P (b₁ k))⟫_ℂ := by
    intro t ht
    have htc : IsTraceClass (E_r.grading * P * heatOp b₁ lam₁ t) :=
      isTraceClass_mul_left (E_r.grading * P)
        (isTraceClass_heatOp b₁ lam₁ hfin₁ (by linarith) hsumm₁ ht)
    rw [← operatorTraceOn_eq_hilbertTrace htc b₁, operatorTraceOn_def]
    refine tsum_congr fun k ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, heatOp_apply_basis b₁ lam₁ ht.le,
      map_smul, map_smul, inner_smul_right]
  have hbound_summ : Summable (fun k ↦ Real.exp (-lam₁ k ^ 2) * (‖E_r.grading‖ * ‖P‖)) := by
    have h0 := (summable_and_tsum_abs_pow_mul_exp_neg_sq lam₁ hfin₁ (by linarith) hsumm₁
      0 zero_lt_one).1
    have h0' : Summable (fun k ↦ Real.exp (-lam₁ k ^ 2)) := h0.congr fun k ↦ by simp
    exact h0'.mul_right (‖E_r.grading‖ * ‖P‖)
  have htend_tsum : Tendsto
      (fun t : ℝ ↦ ∑' k, ((Real.exp (-t * lam₁ k ^ 2) : ℝ) : ℂ) * ⟪b₁ k, E_r.grading (P (b₁ k))⟫_ℂ)
      atTop (𝓝 (hilbertTrace (E_r.grading * P * K₀))) := by
    rw [hK₀_tr_tsum]
    refine tendsto_tsum_of_dominated_convergence hbound_summ (fun k ↦ ?_) ?_
    · by_cases hk : lam₁ k = 0
      · simp only [hk, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Real.exp_zero, Complex.ofReal_one, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hk, ↓reduceIte, zero_mul]
        have hsq : 0 < lam₁ k ^ 2 := sq_pos_of_ne_zero hk
        have hlin : Tendsto (fun t : ℝ ↦ -t * lam₁ k ^ 2) atTop atBot := by
          simpa only [neg_mul, Function.comp_def, id_eq] using
            tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hsq)
        have hexp : Tendsto (fun t : ℝ ↦ ((Real.exp (-t * lam₁ k ^ 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa only [Complex.ofReal_zero, Function.comp_def] using
            (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hlin)
        simpa only [zero_mul] using hexp.mul_const ⟪b₁ k, E_r.grading (P (b₁ k))⟫_ℂ
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-t * lam₁ k ^ 2) ≤ Real.exp (-lam₁ k ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (lam₁ k)])
      have hinner_le : ‖⟪b₁ k, E_r.grading (P (b₁ k))⟫_ℂ‖ ≤ ‖E_r.grading‖ * ‖P‖ := by
        calc ‖⟪b₁ k, E_r.grading (P (b₁ k))⟫_ℂ‖
            ≤ ‖b₁ k‖ * ‖E_r.grading (P (b₁ k))‖ := norm_inner_le_norm _ _
          _ = ‖E_r.grading (P (b₁ k))‖ := by rw [b₁.orthonormal.1 k, one_mul]
          _ ≤ ‖E_r.grading‖ * ‖P (b₁ k)‖ := E_r.grading.le_opNorm _
          _ ≤ ‖E_r.grading‖ * (‖P‖ * ‖b₁ k‖) :=
              mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
          _ = ‖E_r.grading‖ * ‖P‖ := by rw [b₁.orthonormal.1 k, mul_one]
      exact mul_le_mul hexp_le hinner_le (norm_nonneg _) (Real.exp_pos _).le
  have htend_const : Tendsto
      (fun t : ℝ ↦ ∑' k, ((Real.exp (-t * lam₁ k ^ 2) : ℝ) : ℂ) * ⟪b₁ k, E_r.grading (P (b₁ k))⟫_ℂ)
      atTop (𝓝 ((projChiralDirac E_r P hP_idemp hγP).index : ℂ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← hheat_tsum ht, hms ht])
  have hcast : (M_r.indexPairing eA : ℂ) = ((projChiralDirac E_r P hP_idemp hγP).index : ℂ) := by
    rw [hMr_tr']
    exact tendsto_nhds_unique htend_tsum htend_const
  exact Int.cast_injective hcast

end FredholmModuleConstruction

end ConnesMoscovici
end TauCeti
end
