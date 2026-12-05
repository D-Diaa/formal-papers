module

public import PaperLib.Analysis.InnerProductSpace.DualFrameErasure.DualFrame
public import PaperLib.Analysis.EquiangularTightFrame.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Dual-Frame Minimization, Benedetto--Fickus Frame Potential, and Bodmann--Haas `p`-Potentials

Overlap-operator idempotence and canonical dual `ℓ²`-coefficient minimization for finite dual frame
pairs (extending `PaperLib.FiniteFrame.IsDual` from
`PaperLib.Analysis.InnerProductSpace.DualFrameErasure.DualFrame`), the Benedetto--Fickus quadratic
frame potential, the Parseval Gramian diagonal bound, and the Bodmann--Haas `p`-th frame potential
lower bound and equiangular tight frame characterization over `𝕜` (`[RCLike 𝕜]`), proved under
standard Lean axioms.

## Main declarations & source correspondence

* `\label{prop:fp-dual-overlap-idempotent}`: `FiniteFrame.IsDual.synthesisMap_comp_analysisMap`,
  `FiniteFrame.IsDual.isIdempotentElem_overlapOperator`,
  `FiniteFrame.IsDual.analysisMap_comp_synthesisMap_idempotent`.
* `\label{thm:fp-canonical-dual-minimization}`:
  `FiniteFrame.adjoint_overlapOperator_canonicalDual`,
  `FiniteFrame.IsFrame.isIdempotentElem_overlapOperator_canonicalDual`,
  `FiniteFrame.IsDual.sum_norm_inner_sq_eq_canonicalDual_add_sub`,
  `FiniteFrame.IsDual.sum_norm_inner_canonicalDual_le`,
  `FiniteFrame.IsDual.forall_sum_norm_inner_eq_canonicalDual_iff`.
* `\label{def:fp-frame-potential}`: `FiniteFrame.framePotential`,
  `FiniteFrame.framePotential_def`, `FiniteFrame.framePotential_apply`,
  `FiniteFrame.framePotential_nonneg`, `FiniteFrame.framePotential_comp_linearIsometryEquiv`.
* `\label{thm:fp-benedetto-fickus}`: `FiniteFrame.sum_norm_sq_eq_re_trace_frameOperator`,
  `FiniteFrame.framePotential_eq_re_trace_frameOperator_sq`,
  `FiniteFrame.sq_sum_norm_sq_div_finrank_le_framePotential`,
  `FiniteFrame.framePotential_eq_sq_sum_norm_sq_div_finrank_iff_frameOp`,
  `FiniteFrame.framePotential_eq_sq_sum_norm_sq_div_finrank_iff_exists_isTight`,
  `FiniteFrame.IsFrame.framePotential_eq_sq_sum_norm_sq_div_finrank_iff`.
* `\label{thm:fp-parseval-diagonal-bound}`:
  `FiniteFrame.IsParseval.finrank_sq_div_card_le_sum_norm_inner_self_sq`,
  `FiniteFrame.IsParseval.sum_norm_inner_self_sq_eq_iff_norm_sq`,
  `FiniteFrame.IsParseval.sum_norm_inner_self_sq_eq_iff`.
* `\label{def:fp-pth-frame-potential}`: `FiniteFrame.pthFramePotential`,
  `FiniteFrame.pthFramePotential_def`, `FiniteFrame.pthFramePotential_apply`,
  `FiniteFrame.pthFramePotential_nonneg`, `FiniteFrame.pthFramePotential_one_eq_framePotential`,
  `FiniteFrame.pthFramePotential_comp_linearIsometryEquiv`.
* `\label{thm:fp-bodmann-haas}`: `FiniteFrame.pthFramePotential_ge_bodmannHaas`,
  `FiniteFrame.pthFramePotential_eq_bodmannHaas_iff`.
* `\label{ex:fp-euclidean-witnesses}`:
  `FiniteFrame.hasConstantCoherence_mercedesBenzParsevalFrameFinTwo`,
  `FiniteFrame.pthFramePotential_mercedesBenzParsevalFrameFinTwo_eq_bodmannHaas`,
  `FiniteFrame.framePotential_mercedesBenzParsevalFrameFinTwo`,
  `FiniteFrame.framePotential_anisotropicFrameFinTwo`,
  `FiniteFrame.sq_sum_norm_sq_div_finrank_lt_framePotential_anisotropicFrameFinTwo`.

## References

* J. J. Benedetto and M. Fickus, *Finite normalized tight frames*, Adv. Comput. Math. **18**
  (2003), 357--385.
* P. G. Casazza and G. Kutyniok (eds.), *Finite Frames: Theory and Applications*, Birkhäuser,
  2013.
* B. G. Bodmann and J. Haas, *Frame potentials for finite-dimensional Hilbert spaces and
  equiangular tight frames*, Linear Algebra Appl. (2014); *Achieving the Welch bound with
  difference sets*, Linear Algebra Appl. **511** (2016), 54--71.
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace FiniteFrame

open PaperLib.FiniteFrame

private lemma sum_sq_sub_sq_sum_div {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (∑ i : α, f i ^ 2) - (∑ i : α, f i) ^ 2 / (Fintype.card α : ℝ) =
      ∑ i : α, (f i - (∑ j : α, f j) / (Fintype.card α : ℝ)) ^ 2 := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := (∑ j : α, f j) / (Fintype.card α : ℝ)
  have hsum : ∑ i : α, f i = (Fintype.card α : ℝ) * μ := (mul_div_cancel₀ _ hN.ne').symm
  have hμ_sq : (∑ i : α, f i) ^ 2 / (Fintype.card α : ℝ) = (Fintype.card α : ℝ) * μ ^ 2 := by
    rw [hsum]; field_simp [hN.ne']
  simp_rw [show ∀ i : α, (f i - μ) ^ 2 = f i ^ 2 - (2 * μ) * f i + μ ^ 2 from fun _ ↦ by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hμ_sq, hsum]; ring

/-! ### 1. Dual-Frame Overlap Idempotence and Canonical Dual Coefficient Minimization -/

section DualFrames
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Operator form `TauCeti.synthesisMap 𝕜 Φ ∘ₗ TauCeti.analysisMap 𝕜 Ψ = LinearMap.id`. -/
theorem IsDual.synthesisMap_comp_analysisMap {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    TauCeti.synthesisMap 𝕜 Φ ∘ₗ TauCeti.analysisMap 𝕜 Ψ = LinearMap.id :=
  isDual_iff_synthesisMap_comp_analysisMap_right.mp h

/-- For a dual frame pair `(Φ, Ψ)`, `TauCeti.overlapOperator 𝕜 Φ Ψ` is idempotent. -/
theorem IsDual.isIdempotentElem_overlapOperator {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    IsIdempotentElem (TauCeti.overlapOperator 𝕜 Φ Ψ) := by
  change TauCeti.overlapOperator 𝕜 Φ Ψ ∘ₗ TauCeti.overlapOperator 𝕜 Φ Ψ =
    TauCeti.overlapOperator 𝕜 Φ Ψ
  rw [TauCeti.overlapOperator_def, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (TauCeti.synthesisMap 𝕜 Ψ),
    IsDual.synthesisMap_comp_analysisMap (PaperLib.FiniteFrame.IsDual.symm h),
    LinearMap.id_comp]

/-- Both cross-Gramian overlap operators of a dual frame pair `(Φ, Ψ)` are idempotent. -/
theorem IsDual.analysisMap_comp_synthesisMap_idempotent {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    IsIdempotentElem (TauCeti.overlapOperator 𝕜 Φ Ψ) ∧
      IsIdempotentElem (TauCeti.overlapOperator 𝕜 Ψ Φ) :=
  ⟨IsDual.isIdempotentElem_overlapOperator h,
    IsDual.isIdempotentElem_overlapOperator (PaperLib.FiniteFrame.IsDual.symm h)⟩

section CanonicalDualMinimization
variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- The overlap operator `TauCeti.overlapOperator 𝕜 Φ (canonicalDual 𝕜 Φ)` is self-adjoint. -/
theorem adjoint_overlapOperator_canonicalDual (Φ : ι → E) :
    LinearMap.adjoint (TauCeti.overlapOperator 𝕜 Φ (canonicalDual 𝕜 Φ)) =
      TauCeti.overlapOperator 𝕜 Φ (canonicalDual 𝕜 Φ) := by
  rw [TauCeti.adjoint_overlapOperator]; ext a i
  simp only [TauCeti.overlapOperator_apply, canonicalDual_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_invSqrt]

/-- For a frame `Φ`, `TauCeti.overlapOperator 𝕜 Φ (canonicalDual 𝕜 Φ)` is idempotent. -/
theorem IsFrame.isIdempotentElem_overlapOperator_canonicalDual {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsIdempotentElem (TauCeti.overlapOperator 𝕜 Φ (canonicalDual 𝕜 Φ)) :=
  IsDual.isIdempotentElem_overlapOperator (PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual hΦ)

/-- **Pythagorean identity for dual frame coefficients.** Decomposes `∑ i, ‖⟪Ψ i, x⟫_𝕜‖ ^ 2` into
the canonical dual energy plus `∑ i, ‖⟪Ψ i - canonicalDual 𝕜 Φ i, x⟫_𝕜‖ ^ 2`. -/
theorem IsDual.sum_norm_inner_sq_eq_canonicalDual_add_sub {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ)
    (x : E) : ∑ i, ‖⟪Ψ i, x⟫_𝕜‖ ^ 2 = ∑ i, ‖⟪canonicalDual 𝕜 Φ i, x⟫_𝕜‖ ^ 2 +
      ∑ i, ‖⟪Ψ i - canonicalDual 𝕜 Φ i, x⟫_𝕜‖ ^ 2 := by
  let a : EuclideanSpace 𝕜 ι := TauCeti.analysisMap 𝕜 (canonicalDual 𝕜 Φ) x
  let b : EuclideanSpace 𝕜 ι := TauCeti.analysisMap 𝕜 Ψ x
  let R : E →L[𝕜] E := (frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt
  have haR : a = TauCeti.analysisMap 𝕜 Φ (R x) := by
    ext i; rw [TauCeti.analysisMap_apply, TauCeti.analysisMap_apply, canonicalDual_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_invSqrt]
  have hba : b - a = TauCeti.analysisMap 𝕜 (fun i ↦ Ψ i - canonicalDual 𝕜 Φ i) x := by
    ext i; simp [a, b, TauCeti.analysisMap_apply, inner_sub_left]
  have hb_syn : TauCeti.synthesisMap 𝕜 Φ b = x := by
    simpa only [b, LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (IsDual.synthesisMap_comp_analysisMap h) x
  have ha_syn : TauCeti.synthesisMap 𝕜 Φ a = x := by
    simpa only [a, LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun
        (IsDual.synthesisMap_comp_analysisMap
          (PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual
            (PaperLib.FiniteFrame.IsDual.isFrame_left h))) x
  have horth_ba : ⟪b - a, a⟫_𝕜 = 0 := by
    nth_rw 2 [haR]; rw [← TauCeti.inner_synthesisMap_left, map_sub, hb_syn, ha_syn, sub_self,
      inner_zero_left]
  have h1 : ‖a + (b - a)‖ ^ 2 = ‖a‖ ^ 2 + ‖b - a‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), ← inner_conj_symm, horth_ba, map_zero, map_zero, mul_zero, add_zero]
  rw [add_sub_cancel] at h1
  rw [← TauCeti.norm_analysisMap_sq Ψ x, ← TauCeti.norm_analysisMap_sq (canonicalDual 𝕜 Φ) x,
    ← TauCeti.norm_analysisMap_sq (fun i ↦ Ψ i - canonicalDual 𝕜 Φ i) x, ← hba]; exact h1

/-- **Canonical dual coefficient minimization.** `canonicalDual 𝕜 Φ` minimizes
`∑ i, ‖⟪Ψ i, x⟫_𝕜‖ ^ 2` at every `x : E` over all dual frames `Ψ` of `Φ`. -/
theorem IsDual.sum_norm_inner_canonicalDual_le {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) (x : E) :
    ∑ i, ‖⟪canonicalDual 𝕜 Φ i, x⟫_𝕜‖ ^ 2 ≤ ∑ i, ‖⟪Ψ i, x⟫_𝕜‖ ^ 2 := by
  rw [IsDual.sum_norm_inner_sq_eq_canonicalDual_add_sub h x]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Uniqueness of minimal-norm dual coefficients.** A dual frame `Ψ` of `Φ` attains the same
coefficient `ℓ²` norm as `canonicalDual 𝕜 Φ` for all `x : E` iff `Ψ = canonicalDual 𝕜 Φ`. -/
theorem IsDual.forall_sum_norm_inner_eq_canonicalDual_iff {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    (∀ x : E, ∑ i, ‖⟪canonicalDual 𝕜 Φ i, x⟫_𝕜‖ ^ 2 = ∑ i, ‖⟪Ψ i, x⟫_𝕜‖ ^ 2) ↔
      Ψ = canonicalDual 𝕜 Φ := by
  refine ⟨fun heq ↦ funext fun i ↦ ?_, fun hEq ↦ hEq ▸ fun _ ↦ rfl⟩
  have hzero : ∑ j, ‖⟪Ψ j - canonicalDual 𝕜 Φ j, Ψ i - canonicalDual 𝕜 Φ i⟫_𝕜‖ ^ 2 = 0 := by
    linarith [IsDual.sum_norm_inner_sq_eq_canonicalDual_add_sub h (Ψ i - canonicalDual 𝕜 Φ i),
      heq (Ψ i - canonicalDual 𝕜 Φ i)]
  have hi :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi)))

end CanonicalDualMinimization
end DualFrames

/-! ### 2. Benedetto--Fickus Frame Potential -/

section FramePotential
variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι]

variable (𝕜) in
/-- The Benedetto--Fickus quadratic frame potential `FP(Φ) = ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2`. -/
def framePotential (Φ : ι → E) : ℝ := ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2

variable (𝕜) in
/-- Unapplied definitional equation for `FiniteFrame.framePotential`. -/
theorem framePotential_def :
    framePotential 𝕜 (E := E) (ι := ι) = fun Φ ↦ ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := by rfl

@[simp, grind =]
theorem framePotential_apply (Φ : ι → E) :
    framePotential 𝕜 Φ = ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := by rfl

/-- The Benedetto--Fickus frame potential is always nonnegative. -/
theorem framePotential_nonneg (Φ : ι → E) : 0 ≤ framePotential 𝕜 Φ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Invariance of `framePotential` under any `𝕜`-linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F`. -/
theorem framePotential_comp_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    framePotential 𝕜 (fun i ↦ U (Φ i)) = framePotential 𝕜 Φ := by
  simp only [framePotential_apply, U.inner_map_map]

section FiniteDimensionalPotential
variable [FiniteDimensional 𝕜 E]

private lemma sum_eigenvalues_frameOperator (Φ : ι → E) :
    ∑ i, ‖Φ i‖ ^ 2 = ∑ k : Fin (finrank 𝕜 E),
      (TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ).eigenvalues rfl k := by
  let hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
  let b := hsym.eigenvectorBasis rfl
  have hexpand : ∀ i : ι, ‖Φ i‖ ^ 2 = ∑ k : Fin (finrank 𝕜 E), ‖⟪Φ i, b k⟫_𝕜‖ ^ 2 := fun i ↦ by
    rw [← b.sum_sq_norm_inner_right (Φ i)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_inner_symm]
  simp_rw [hexpand]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← TauCeti.re_inner_frameOperator_apply_self Φ (b k), hsym.apply_eigenvectorBasis rfl k,
    inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one k, one_pow, mul_one]

private lemma sum_sq_eigenvalues_frameOperator (Φ : ι → E) :
    framePotential 𝕜 Φ = ∑ k : Fin (finrank 𝕜 E),
      ((TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ).eigenvalues rfl k) ^ 2 := by
  let hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
  let b := hsym.eigenvectorBasis rfl
  have hrow : ∀ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 =
      ∑ k : Fin (finrank 𝕜 E), hsym.eigenvalues rfl k * ‖⟪Φ i, b k⟫_𝕜‖ ^ 2 := fun i ↦ by
    have hsym_norm : ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = ∑ j : ι, ‖⟪Φ j, Φ i⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]
    rw [hsym_norm, ← TauCeti.re_inner_frameOperator_apply_self Φ (Φ i),
      ← b.sum_inner_mul_inner (TauCeti.frameOperator 𝕜 Φ (Φ i)) (Φ i), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsym (Φ i) (b k), hsym.apply_eigenvectorBasis rfl k, inner_smul_right, mul_assoc,
      ← inner_conj_symm (Φ i) (b k), RCLike.conj_mul, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re, RCLike.norm_conj, norm_inner_symm]
  rw [framePotential_apply]; simp_rw [hrow]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← TauCeti.re_inner_frameOperator_apply_self Φ (b k),
    hsym.apply_eigenvectorBasis rfl k, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq, b.orthonormal.norm_eq_one k, one_pow, mul_one, sq]

private lemma frameOp_eq_smul_one_iff_eigenvalues (Φ : ι → E) (μ : ℝ) :
    frameOp 𝕜 Φ = (μ : 𝕜) • (1 : E →L[𝕜] E) ↔ ∀ k : Fin (finrank 𝕜 E),
      (TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ).eigenvalues rfl k = μ := by
  let hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
  set b := hsym.eigenvectorBasis rfl
  have hcoe : ∀ k, frameOp 𝕜 Φ (b k) = TauCeti.frameOperator 𝕜 Φ (b k) := fun k ↦
    DFunLike.congr_fun (toLinearMap_frameOp Φ) (b k)
  refine ⟨fun hop k ↦ ?_, fun hall ↦ ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun k ↦ ?_)⟩
  · have hbk : TauCeti.frameOperator 𝕜 Φ (b k) = (μ : 𝕜) • b k := by
      rw [← hcoe k, hop, smul_apply, one_apply_eq_self]
    have hinner := congrArg (fun v ↦ ⟪b k, v⟫_𝕜)
      ((hsym.apply_eigenvectorBasis rfl k).symm.trans hbk)
    simp only [b, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (hsym.eigenvectorBasis rfl).orthonormal.norm_eq_one k, RCLike.ofReal_one, one_pow,
      mul_one] at hinner
    exact RCLike.ofReal_inj.mp hinner
  · simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, smul_apply,
      one_apply_eq_self]
    rw [hcoe k, hsym.apply_eigenvectorBasis rfl k, hall k]

/-- **Frame operator trace formula.** `∑ i, ‖Φ i‖ ^ 2 = re (trace (frameOperator 𝕜 Φ))`. -/
theorem sum_norm_sq_eq_re_trace_frameOperator (Φ : ι → E) :
    ∑ i, ‖Φ i‖ ^ 2 = RCLike.re (LinearMap.trace 𝕜 E (TauCeti.frameOperator 𝕜 Φ)) := by
  let hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
  rw [sum_eigenvalues_frameOperator (𝕜 := 𝕜) Φ,
    LinearMap.trace_eq_sum_inner _ (hsym.eigenvectorBasis rfl), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsym.apply_eigenvectorBasis rfl k, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (hsym.eigenvectorBasis rfl).orthonormal.norm_eq_one k, RCLike.ofReal_one, one_pow, mul_one,
    RCLike.ofReal_re]

/-- **Frame potential trace formula.** `FP(Φ) = re (trace (frameOperator 𝕜 Φ ^ 2))`. -/
theorem framePotential_eq_re_trace_frameOperator_sq (Φ : ι → E) :
    framePotential 𝕜 Φ = RCLike.re (LinearMap.trace 𝕜 E
      (TauCeti.frameOperator 𝕜 Φ ∘ₗ TauCeti.frameOperator 𝕜 Φ)) := by
  let hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
  rw [sum_sq_eigenvalues_frameOperator (𝕜 := 𝕜) Φ,
    LinearMap.trace_eq_sum_inner _ (hsym.eigenvectorBasis rfl), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.comp_apply, hsym.apply_eigenvectorBasis rfl k, map_smul,
    hsym.apply_eigenvectorBasis rfl k, smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (hsym.eigenvectorBasis rfl).orthonormal.norm_eq_one k, RCLike.ofReal_one, one_pow, mul_one,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, sq]

private lemma framePotential_sub_sq_div_eq_sum_sq [Nontrivial E] (Φ : ι → E) :
    framePotential 𝕜 Φ - (∑ i, ‖Φ i‖ ^ 2) ^ 2 / (finrank 𝕜 E : ℝ) =
      ∑ k : Fin (finrank 𝕜 E), ((TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ).eigenvalues rfl k -
        (∑ i, ‖Φ i‖ ^ 2) / (finrank 𝕜 E : ℝ)) ^ 2 := by
  have hne : Nonempty (Fin (finrank 𝕜 E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have h := sum_sq_sub_sq_sum_div ((TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ).eigenvalues rfl)
  rwa [← sum_sq_eigenvalues_frameOperator (𝕜 := 𝕜) Φ,
    ← sum_eigenvalues_frameOperator (𝕜 := 𝕜) Φ, Fintype.card_fin] at h

/-- **Benedetto--Fickus frame potential lower bound.** `(∑ i, ‖Φ i‖ ^ 2) ^ 2 / d ≤ FP(Φ)`. -/
theorem sq_sum_norm_sq_div_finrank_le_framePotential (Φ : ι → E) :
    (∑ i, ‖Φ i‖ ^ 2) ^ 2 / (finrank 𝕜 E : ℝ) ≤ framePotential 𝕜 Φ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, div_zero]
    exact framePotential_nonneg Φ
  · have hnonneg : 0 ≤ framePotential 𝕜 Φ - (∑ i, ‖Φ i‖ ^ 2) ^ 2 / (finrank 𝕜 E : ℝ) := by
      rw [framePotential_sub_sq_div_eq_sum_sq (𝕜 := 𝕜) Φ]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- **Benedetto--Fickus equality characterization (operator form).** On nontrivial `E`, `FP(Φ)`
attains the lower bound iff `frameOp 𝕜 Φ = (((∑ i, ‖Φ i‖ ^ 2) / finrank 𝕜 E : ℝ) : 𝕜) • 1`. -/
theorem framePotential_eq_sq_sum_norm_sq_div_finrank_iff_frameOp [Nontrivial E] (Φ : ι → E) :
    framePotential 𝕜 Φ = (∑ i, ‖Φ i‖ ^ 2) ^ 2 / (finrank 𝕜 E : ℝ) ↔
      frameOp 𝕜 Φ = (((∑ i, ‖Φ i‖ ^ 2) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [← sub_eq_zero, framePotential_sub_sq_div_eq_sum_sq (𝕜 := 𝕜) Φ,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, frameOp_eq_smul_one_iff_eigenvalues]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- **Benedetto--Fickus equality characterization for nonzero families.** On nontrivial `E`, a
family `Φ` with `∃ i, Φ i ≠ 0` minimizes `framePotential 𝕜 Φ` iff `Φ` is a tight frame. -/
theorem framePotential_eq_sq_sum_norm_sq_div_finrank_iff_exists_isTight [Nontrivial E]
    {Φ : ι → E} (hne : ∃ i, Φ i ≠ 0) :
    framePotential 𝕜 Φ = (∑ i, ‖Φ i‖ ^ 2) ^ 2 / (finrank 𝕜 E : ℝ) ↔ ∃ A, IsTight 𝕜 A Φ := by
  rw [framePotential_eq_sq_sum_norm_sq_div_finrank_iff_frameOp,
    frameOp_eq_smul_one_iff_eigenvalues]
  have hd : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨fun hall ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hne
    have hsum_pos : 0 < ∑ i, ‖Φ i‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (f := fun i ↦ ‖Φ i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    have hop := (frameOp_eq_smul_one_iff_eigenvalues Φ _).mpr hall
    refine ⟨(∑ i, ‖Φ i‖ ^ 2) / (finrank 𝕜 E : ℝ),
      isTight_iff.mpr ⟨div_pos hsum_pos hd, fun x ↦ ?_⟩⟩
    rw [← re_inner_frameOp_self, hop, smul_apply, one_apply_eq_self, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  · obtain ⟨_, hAsum⟩ := isTight_iff.mp hA
    let hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
    let b := hsym.eigenvectorBasis rfl
    have heig : ∀ k : Fin (finrank 𝕜 E), hsym.eigenvalues rfl k = A := fun k ↦ by
      have hk := hAsum (b k)
      rw [← TauCeti.re_inner_frameOperator_apply_self, hsym.apply_eigenvectorBasis rfl k,
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one k, one_pow, mul_one, mul_one] at hk; exact hk
    have htr : ∑ i, ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) * A := by
      rw [sum_eigenvalues_frameOperator (𝕜 := 𝕜) Φ]; simp_rw [heig]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    intro k; rw [heig k, htr, mul_div_cancel_left₀ A hd.ne']

/-- **Benedetto--Fickus equality characterization for frames.** On nontrivial `E`, a frame `Φ`
attains the Benedetto--Fickus lower bound if and only if `Φ` is tight. -/
theorem IsFrame.framePotential_eq_sq_sum_norm_sq_div_finrank_iff [Nontrivial E] {Φ : ι → E}
    (hΦ : IsFrame 𝕜 Φ) :
    framePotential 𝕜 Φ = (∑ i, ‖Φ i‖ ^ 2) ^ 2 / (finrank 𝕜 E : ℝ) ↔ ∃ A, IsTight 𝕜 A Φ := by
  refine framePotential_eq_sq_sum_norm_sq_div_finrank_iff_exists_isTight ?_
  obtain ⟨A, _, hAB⟩ := isFrame_iff.mp hΦ
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos := lt_of_lt_of_le (mul_pos hAB.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hx)))
    (hAB.lower_bound x)
  by_contra! hall
  have hzero : ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hall i, inner_zero_left, norm_zero, sq, mul_zero]
  exact lt_irrefl 0 (hzero ▸ hpos)

end FiniteDimensionalPotential
end FramePotential

/-! ### 3. Bodmann--Haas Parseval Diagonal Bound and `p`-th Frame Potential -/

section BodmannHaas
variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι]

section ParsevalDiagonal
variable [FiniteDimensional 𝕜 E] [Nonempty ι]

private lemma sum_norm_inner_self_sq_sub_eq_sum_sq {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) :
    (∑ i : ι, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2) - (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) =
      ∑ i : ι, (‖Φ i‖ ^ 2 - (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 := by
  simp_rw [show ∀ i : ι, ‖⟪Φ i, Φ i⟫_𝕜‖ = ‖Φ i‖ ^ 2 from fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]]
  have h := sum_sq_sub_sq_sum_div (fun i : ι ↦ ‖Φ i‖ ^ 2)
  rwa [hΦ.sum_norm_sq_eq_finrank] at h

/-- **Parseval Gramian diagonal lower bound.** For any Parseval frame `Φ : ι → E` on nonempty `ι`,
`(finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) ≤ ∑ i, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2`. -/
theorem IsParseval.finrank_sq_div_card_le_sum_norm_inner_self_sq {Φ : ι → E}
    (hΦ : IsParseval 𝕜 Φ) :
    (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) ≤ ∑ i, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 := by
  have h0 : 0 ≤ (∑ i : ι, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2) - (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) := by
    rw [sum_norm_inner_self_sq_sub_eq_sum_sq hΦ]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Squared-norm equality characterization for the Parseval Gramian diagonal lower bound. -/
theorem IsParseval.sum_norm_inner_self_sq_eq_iff_norm_sq {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) :
    ∑ i, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 = (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) ↔
      ∀ i, ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  rw [← sub_eq_zero, sum_norm_inner_self_sq_sub_eq_sum_sq hΦ,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- Inner-product equality characterization for the Parseval Gramian diagonal lower bound. -/
theorem IsParseval.sum_norm_inner_self_sq_eq_iff {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) :
    ∑ i, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 = (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) ↔
      ∀ i, ⟪Φ i, Φ i⟫_𝕜 = (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) := by
  rw [hΦ.sum_norm_inner_self_sq_eq_iff_norm_sq]; refine forall_congr' fun i ↦ ?_
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_inj]

end ParsevalDiagonal

variable (𝕜) in
/-- The `p`-th frame potential `FP_p(Φ) = ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ (2 * p)`. -/
def pthFramePotential (p : ℝ) (Φ : ι → E) : ℝ := ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ (2 * p)

variable (𝕜) in
/-- Unapplied definitional equation for `FiniteFrame.pthFramePotential`. -/
theorem pthFramePotential_def (p : ℝ) :
    pthFramePotential 𝕜 (E := E) (ι := ι) p = fun Φ ↦ ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ (2 * p) := by rfl

@[simp, grind =]
theorem pthFramePotential_apply (p : ℝ) (Φ : ι → E) :
    pthFramePotential 𝕜 p Φ = ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ (2 * p) := by rfl

/-- Nonnegativity of `pthFramePotential 𝕜 p Φ` for every `p : ℝ`. -/
theorem pthFramePotential_nonneg (p : ℝ) (Φ : ι → E) : 0 ≤ pthFramePotential 𝕜 p Φ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- At `p = 1`, `pthFramePotential 𝕜 1 Φ` coincides with `framePotential 𝕜 Φ`. -/
theorem pthFramePotential_one_eq_framePotential (Φ : ι → E) :
    pthFramePotential 𝕜 1 Φ = framePotential 𝕜 Φ := by
  simp only [pthFramePotential_apply, framePotential_apply, mul_one]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Real.rpow_natCast _ 2

/-- Invariance of `pthFramePotential` under any `𝕜`-linear isometric equivalence `U`. -/
theorem pthFramePotential_comp_linearIsometryEquiv (p : ℝ) (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    pthFramePotential 𝕜 p (fun i ↦ U (Φ i)) = pthFramePotential 𝕜 p Φ := by
  simp only [pthFramePotential_apply, U.inner_map_map]

private lemma finrank_le_card_of_isFrame {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    finrank 𝕜 E ≤ Fintype.card ι := by
  obtain ⟨A, _, hAB⟩ := isFrame_iff.mp hΦ
  have hinj : Function.Injective (TauCeti.analysisMap 𝕜 Φ) := fun x y hxy ↦ by
    have hsub : TauCeti.analysisMap 𝕜 Φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : ∑ i, ‖⟪Φ i, x - y⟫_𝕜‖ ^ 2 = 0 := by
      rw [← TauCeti.norm_analysisMap_sq, hsub, norm_zero, sq, mul_zero]
    have hnorm0 := le_antisymm
      (nonpos_of_mul_nonpos_right (h0 ▸ hAB.lower_bound (x - y)) hAB.pos_lower) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq finrank_euclideanSpace

section BodmannHaasBound
variable [FiniteDimensional 𝕜 E] [Nontrivial E]

private lemma bodmannHaas_offDiag_algebra {d N p : ℝ} (hd : 0 < d) (hN1 : 1 < N) (hdN : d ≤ N) :
    N * (N - 1) * ((d - d ^ 2 / N) / (N * (N - 1))) ^ p =
      (d ^ p * (N - d) ^ p) / ((N - 1) ^ (p - 1) * N ^ (2 * p - 1)) := by
  have hN : 0 < N := by linarith
  have hN_sub : 0 < N - 1 := by linarith
  have hdN_sub : 0 ≤ N - d := by linarith
  have hbase : (d - d ^ 2 / N) / (N * (N - 1)) = (d * (N - d)) / (N ^ 2 * (N - 1)) := by
    field_simp [hN.ne', hN_sub.ne']
  rw [hbase, Real.div_rpow (mul_nonneg hd.le hdN_sub) (by positivity),
    Real.mul_rpow hd.le hdN_sub, Real.mul_rpow (sq_nonneg N) hN_sub.le,
    ← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le, Nat.cast_two,
    Real.rpow_sub hN_sub, Real.rpow_one, Real.rpow_sub hN, Real.rpow_one]
  field_simp [hN.ne', hN_sub.ne', (Real.rpow_pos_of_pos hN (2 * p)).ne',
    (Real.rpow_pos_of_pos hN_sub p).ne']

private lemma bodmannHaas_core {p : ℝ} {Φ : ι → E} (hp : 1 ≤ p) (hcard : 1 < Fintype.card ι)
    (hΦ : IsFrame 𝕜 Φ) (hnorm : ∀ i, ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) :
    let d : ℝ := (finrank 𝕜 E : ℝ); let N : ℝ := (Fintype.card ι : ℝ)
    let B : ℝ := (d ^ (2 * p) * (N - 1) ^ (p - 1) + d ^ p * (N - d) ^ p) /
      ((N - 1) ^ (p - 1) * N ^ (2 * p - 1))
    B ≤ pthFramePotential 𝕜 p Φ ∧ (1 < p → (pthFramePotential 𝕜 p Φ = B ↔
      IsParseval 𝕜 Φ ∧ ∃ a, InnerProductSpace.HasConstantCoherence 𝕜 Φ a)) := by
  classical
  have hd : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hN1 : (1 : ℝ) < (Fintype.card ι : ℝ) := Nat.one_lt_cast.mpr hcard
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hN_sub : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hdN : (finrank 𝕜 E : ℝ) ≤ (Fintype.card ι : ℝ) :=
    Nat.cast_le.mpr (finrank_le_card_of_isFrame hΦ)
  set d : ℝ := (finrank 𝕜 E : ℝ); set N : ℝ := (Fintype.card ι : ℝ)
  let S : Finset (ι × ι) := (Finset.univ : Finset ι).offDiag
  have huniv : (Finset.univ : Finset (ι × ι)) = (Finset.univ : Finset ι).diag ∪ S := by
    ext ⟨i, j⟩; simp [S]
  have hM_eq : (S.card : ℝ) = N * (N - 1) := by
    have hnat : Fintype.card ι * Fintype.card ι = Fintype.card ι + S.card := by
      rw [← Fintype.card_prod, ← Finset.card_univ, huniv,
        Finset.card_union_of_disjoint (Finset.disjoint_diag_offDiag _), Finset.diag_card,
        Finset.card_univ]
    have hreal : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) =
        (Fintype.card ι : ℝ) + (S.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hM : 0 < (S.card : ℝ) := hM_eq ▸ mul_pos hN hN_sub
  have hsplit : ∀ q : ℝ, pthFramePotential 𝕜 q Φ =
      d ^ (2 * q) / N ^ (2 * q - 1) + ∑ x ∈ S, (‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) ^ q := fun q ↦ by
    have hprod : pthFramePotential 𝕜 q Φ = ∑ x : ι × ι, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ (2 * q) := by
      rw [pthFramePotential_apply, ← Finset.sum_product']; rfl
    rw [hprod, huniv, Finset.sum_union (Finset.disjoint_diag_offDiag _)]; congr 1
    · have hdiag_sum : ∑ x ∈ (Finset.univ : Finset ι).diag, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ (2 * q) =
          ∑ i : ι, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ (2 * q) :=
        Finset.sum_bij (fun x _ ↦ x.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun x hx y hy hxy ↦ Prod.ext hxy ((Finset.mem_diag.mp hx).2.symm.trans
            (hxy ▸ (Finset.mem_diag.mp hy).2)))
          (fun i _ ↦ ⟨(i, i), Finset.mem_diag.mpr ⟨Finset.mem_univ i, rfl⟩, rfl⟩)
          (fun x hx ↦ by rw [(Finset.mem_diag.mp hx).2])
      have hterm : ∀ i : ι, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ (2 * q) = (d / N) ^ (2 * q) := fun i ↦ by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, hnorm i]
      rw [hdiag_sum]; simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show ((Fintype.card ι : ℝ)) = N from rfl, Real.div_rpow hd.le hN.le,
        Real.rpow_sub hN, Real.rpow_one]
      field_simp [hN.ne', (Real.rpow_pos_of_pos hN (2 * q)).ne']
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Real.rpow_natCast (‖⟪Φ x.1, Φ x.2⟫_𝕜‖) 2, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_two]
  have hsum_norm : ∑ i : ι, ‖Φ i‖ ^ 2 = d := by
    simp_rw [hnorm]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ d hN.ne'
  have hfp1 : framePotential 𝕜 Φ = d ^ 2 / N + ∑ x ∈ S, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2 := by
    have h1 := hsplit 1; rw [pthFramePotential_one_eq_framePotential] at h1; rw [h1]; norm_num
  have hbf : d ≤ framePotential 𝕜 Φ := by
    have hle := sq_sum_norm_sq_div_finrank_le_framePotential (𝕜 := 𝕜) Φ
    change (∑ i, ‖Φ i‖ ^ 2) ^ 2 / d ≤ framePotential 𝕜 Φ at hle
    rwa [hsum_norm, sq, mul_div_cancel_right₀ d hd.ne'] at hle
  have hd_sub_nonneg : 0 ≤ d - d ^ 2 / N := by
    rw [show d - d ^ 2 / N = d * (N - d) / N by field_simp [hN.ne']]
    exact div_nonneg (mul_nonneg hd.le (by linarith)) hN.le
  have hmono : (S.card : ℝ) * ((d - d ^ 2 / N) / (S.card : ℝ)) ^ p ≤
      (S.card : ℝ) * ((∑ x ∈ S, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) / (S.card : ℝ)) ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hd_sub_nonneg hM.le)
      (div_le_div_of_nonneg_right (by linarith) hM.le) (by linarith)) hM.le
  have hjensen : (S.card : ℝ) * ((∑ x ∈ S, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) / (S.card : ℝ)) ^ p ≤
      ∑ x ∈ S, (‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) ^ p := by
    have hconv := (convexOn_rpow hp).map_sum_le (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹)
      (p := fun x ↦ ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) (fun _ _ ↦ inv_nonneg.mpr hM.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hM.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] at hconv ⊢
    exact (le_inv_mul_iff₀ hM).mp hconv
  have hB_eq : (d ^ (2 * p) * (N - 1) ^ (p - 1) + d ^ p * (N - d) ^ p) /
      ((N - 1) ^ (p - 1) * N ^ (2 * p - 1)) =
      d ^ (2 * p) / N ^ (2 * p - 1) + (S.card : ℝ) * ((d - d ^ 2 / N) / (S.card : ℝ)) ^ p := by
    rw [add_div, mul_comm (d ^ (2 * p)),
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hN_sub (p - 1)).ne',
      ← bodmannHaas_offDiag_algebra hd hN1 hdN, ← hM_eq]
  refine ⟨by rw [hsplit p, hB_eq]; exact add_le_add le_rfl (hmono.trans hjensen), fun hp1 ↦ ?_⟩
  have hjensen_eq_iff := (strictConvexOn_rpow hp1).map_sum_eq_iff_of_pos (t := S)
    (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := fun x ↦ ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2)
    (fun _ _ ↦ inv_pos.mpr hM) (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hM.ne'])
    (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
  have hparseval_iff : framePotential 𝕜 Φ = d ↔ IsParseval 𝕜 Φ := by
    have hsq : d = (∑ i, ‖Φ i‖ ^ 2) ^ 2 / (finrank 𝕜 E : ℝ) := by
      change d = (∑ i, ‖Φ i‖ ^ 2) ^ 2 / d; rw [hsum_norm, sq, mul_div_cancel_right₀ d hd.ne']
    rw [hsq, framePotential_eq_sq_sum_norm_sq_div_finrank_iff_frameOp, hsum_norm,
      show d / (finrank 𝕜 E : ℝ) = 1 from div_self hd.ne']
    refine ⟨fun hop ↦ isParseval_iff.mpr fun x ↦ ?_,
      fun hP ↦ (frameOp_eq_smul_one_iff_eigenvalues Φ 1).mpr fun k ↦ ?_⟩
    · rw [← re_inner_frameOp_self, hop, RCLike.ofReal_one, one_smul, one_apply_eq_self,
        inner_self_eq_norm_sq]
    · let hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
      have h1 := isParseval_iff.mp hP (hsym.eigenvectorBasis rfl k)
      rw [← TauCeti.re_inner_frameOperator_apply_self, hsym.apply_eigenvectorBasis rfl k,
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
        (hsym.eigenvectorBasis rfl).orthonormal.norm_eq_one k, one_pow, mul_one] at h1; exact h1
  rw [hsplit p, hB_eq, add_right_inj]; refine ⟨fun heq ↦ ?_, fun ⟨hP, a, ha⟩ ↦ ?_⟩
  · have hboth1 : (S.card : ℝ) * ((d - d ^ 2 / N) / (S.card : ℝ)) ^ p =
        (S.card : ℝ) * ((∑ x ∈ S, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) / (S.card : ℝ)) ^ p := by linarith
    have hmul_eq : (S.card : ℝ) * ((∑ x ∈ S, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) / (S.card : ℝ)) ^ p =
        ∑ x ∈ S, (‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) ^ p := by linarith
    have hboth2 : ((∑ x ∈ S, (S.card : ℝ)⁻¹ • (‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2)) ^ p) =
        ∑ x ∈ S, (S.card : ℝ)⁻¹ • ((‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) ^ p) := by
      simp only [smul_eq_mul]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul]
      exact (eq_inv_mul_iff_mul_eq₀ hM.ne').mpr hmul_eq
    have hrpow_eq := mul_left_cancel₀ hM.ne' hboth1
    have harg_eq : (d - d ^ 2 / N) / (S.card : ℝ) =
        (∑ x ∈ S, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2) / (S.card : ℝ) := by
      by_contra hne
      exact (Real.rpow_lt_rpow (div_nonneg hd_sub_nonneg hM.le)
        (lt_of_le_of_ne (div_le_div_of_nonneg_right (by linarith) hM.le) hne)
        (by linarith)).ne hrpow_eq
    have hS1_eq := (div_left_inj₀ hM.ne').mp harg_eq
    have hall := hjensen_eq_iff.mp hboth2
    obtain ⟨x₀, hx₀⟩ : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hM)
    refine ⟨hparseval_iff.mp (by linarith), ‖⟪Φ x₀.1, Φ x₀.2⟫_𝕜‖,
      InnerProductSpace.hasConstantCoherence_iff.mpr ⟨norm_nonneg _, fun i j hij ↦ ?_⟩⟩
    have hijS : (i, j) ∈ S := Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hall hijS hx₀)
  · have hfp_eq : framePotential 𝕜 Φ = d := hparseval_iff.mpr hP
    have hS1_eq : ∑ x ∈ S, ‖⟪Φ x.1, Φ x.2⟫_𝕜‖ ^ 2 = d - d ^ 2 / N := by linarith
    have hall : ∀ ⦃u : ι × ι⦄, u ∈ S → ∀ ⦃v : ι × ι⦄, v ∈ S →
        ‖⟪Φ u.1, Φ u.2⟫_𝕜‖ ^ 2 = ‖⟪Φ v.1, Φ v.2⟫_𝕜‖ ^ 2 := fun u hu v hv ↦ by
      rw [(InnerProductSpace.hasConstantCoherence_iff.mp ha).2 u.1 u.2
          (Finset.mem_offDiag.mp hu).2.2,
        (InnerProductSpace.hasConstantCoherence_iff.mp ha).2 v.1 v.2
          (Finset.mem_offDiag.mp hv).2.2]
    have hboth2 := hjensen_eq_iff.mpr hall
    simp only [smul_eq_mul] at hboth2
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul] at hboth2
    rw [← (eq_inv_mul_iff_mul_eq₀ hM.ne').mp hboth2, hS1_eq]

/-- **Bodmann--Haas `p`-th frame potential lower bound.** Lower-bounds `pthFramePotential 𝕜 p Φ`
for any frame `Φ` with `1 ≤ p`, `1 < Fintype.card ι`, and squared norms `finrank 𝕜 E / card ι`. -/
theorem pthFramePotential_ge_bodmannHaas {p : ℝ} {Φ : ι → E} (hp : 1 ≤ p)
    (hcard : 1 < Fintype.card ι) (hΦ : IsFrame 𝕜 Φ)
    (hnorm : ∀ i, ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) :
    (((finrank 𝕜 E : ℝ) ^ (2 * p) * ((Fintype.card ι : ℝ) - 1) ^ (p - 1) +
        (finrank 𝕜 E : ℝ) ^ p * ((Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ)) ^ p) /
        (((Fintype.card ι : ℝ) - 1) ^ (p - 1) * (Fintype.card ι : ℝ) ^ (2 * p - 1))) ≤
      pthFramePotential 𝕜 p Φ := (bodmannHaas_core hp hcard hΦ hnorm).1

/-- **Bodmann--Haas equality characterization (`p > 1`).** For `1 < p`, `pthFramePotential 𝕜 p Φ`
attains the Bodmann--Haas lower bound iff `Φ` is Parseval with constant coherence. -/
theorem pthFramePotential_eq_bodmannHaas_iff {p : ℝ} {Φ : ι → E} (hp : 1 < p)
    (hcard : 1 < Fintype.card ι) (hΦ : IsFrame 𝕜 Φ)
    (hnorm : ∀ i, ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) :
    pthFramePotential 𝕜 p Φ =
      (((finrank 𝕜 E : ℝ) ^ (2 * p) * ((Fintype.card ι : ℝ) - 1) ^ (p - 1) +
        (finrank 𝕜 E : ℝ) ^ p * ((Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ)) ^ p) /
        (((Fintype.card ι : ℝ) - 1) ^ (p - 1) * (Fintype.card ι : ℝ) ^ (2 * p - 1))) ↔
      IsParseval 𝕜 Φ ∧ ∃ a, InnerProductSpace.HasConstantCoherence 𝕜 Φ a :=
  (bodmannHaas_core hp.le hcard hΦ hnorm).2 hp

end BodmannHaasBound
end BodmannHaas

/-! ### 4. Concrete Examples on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def mbVec : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![-1 / 2, Real.sqrt 3 / 2]
  | 2 => ![-1 / 2, -Real.sqrt 3 / 2]

private lemma mercedesBenz_eq_smul_mbVec (i : Fin 3) :
    mercedesBenzParsevalFrameFinTwo i = Real.sqrt (2 / 3) • WithLp.toLp 2 (mbVec i) := by
  fin_cases i <;> rfl

/-- The Mercedes--Benz equal-norm Parseval frame on `EuclideanSpace ℝ (Fin 2)` has constant
off-diagonal coherence `1 / 3`. -/
theorem hasConstantCoherence_mercedesBenzParsevalFrameFinTwo :
    InnerProductSpace.HasConstantCoherence ℝ mercedesBenzParsevalFrameFinTwo (1 / 3) := by
  rw [InnerProductSpace.hasConstantCoherence_iff]; refine ⟨by norm_num, fun i j hij ↦ ?_⟩
  have hs23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinner : ⟪mercedesBenzParsevalFrameFinTwo i, mercedesBenzParsevalFrameFinTwo j⟫_ℝ =
      -(1 / 3) := by
    rw [mercedesBenz_eq_smul_mbVec i, mercedesBenz_eq_smul_mbVec j]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim |
        (simp only [mbVec, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hs23, hs3])
  rw [hinner, Real.norm_eq_abs]; norm_num

/-- For every `p > 1`, `mercedesBenzParsevalFrameFinTwo` attains the Bodmann--Haas `p`-th frame
potential lower bound on `EuclideanSpace ℝ (Fin 2)`. -/
theorem pthFramePotential_mercedesBenzParsevalFrameFinTwo_eq_bodmannHaas {p : ℝ} (hp : 1 < p) :
    pthFramePotential ℝ p mercedesBenzParsevalFrameFinTwo =
      (((finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) ^ (2 * p) *
          ((Fintype.card (Fin 3) : ℝ) - 1) ^ (p - 1) +
        (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) ^ p *
          ((Fintype.card (Fin 3) : ℝ) - (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) ^ p) /
        (((Fintype.card (Fin 3) : ℝ) - 1) ^ (p - 1) *
          (Fintype.card (Fin 3) : ℝ) ^ (2 * p - 1))) :=
  (pthFramePotential_eq_bodmannHaas_iff (𝕜 := ℝ) hp (by decide)
    isEqualNormParseval_mercedesBenzParsevalFrameFinTwo.isFrame
    isEqualNormParseval_mercedesBenzParsevalFrameFinTwo.norm_sq_eq_finrank_div_card).mpr
    ⟨isEqualNormParseval_mercedesBenzParsevalFrameFinTwo.isParseval, 1 / 3,
      hasConstantCoherence_mercedesBenzParsevalFrameFinTwo⟩

/-- The Benedetto--Fickus frame potential of `mercedesBenzParsevalFrameFinTwo` equals `2`. -/
theorem framePotential_mercedesBenzParsevalFrameFinTwo :
    framePotential ℝ mercedesBenzParsevalFrameFinTwo = 2 := by
  have hP := isEqualNormParseval_mercedesBenzParsevalFrameFinTwo.isParseval
  rw [hP.isFrame.framePotential_eq_sq_sum_norm_sq_div_finrank_iff.mpr ⟨1, hP.isTight⟩,
    hP.sum_norm_sq_eq_finrank, finrank_euclideanSpace, Fintype.card_fin]; norm_num

/-- The quadratic frame potential of `anisotropicFrameFinTwo` on `EuclideanSpace ℝ (Fin 2)` is
`17`. -/
theorem framePotential_anisotropicFrameFinTwo :
    framePotential ℝ anisotropicFrameFinTwo = 17 := by
  have ha0 : anisotropicFrameFinTwo 0 = WithLp.toLp 2 ![1, 0] := rfl
  have ha1 : anisotropicFrameFinTwo 1 = WithLp.toLp 2 ![0, 2] := rfl
  rw [framePotential_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ha0, ha1]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; norm_num

/-- `anisotropicFrameFinTwo` is a frame on `EuclideanSpace ℝ (Fin 2)` whose
frame potential strictly exceeds the Benedetto--Fickus lower bound. -/
theorem sq_sum_norm_sq_div_finrank_lt_framePotential_anisotropicFrameFinTwo :
    (∑ i, ‖anisotropicFrameFinTwo i‖ ^ 2) ^ 2 / (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) <
      framePotential ℝ anisotropicFrameFinTwo := by
  refine lt_of_le_of_ne (sq_sum_norm_sq_div_finrank_le_framePotential anisotropicFrameFinTwo)
    fun heq ↦ ?_
  obtain ⟨A, hA⟩ :=
    isFrame_anisotropicFrameFinTwo.framePotential_eq_sq_sum_norm_sq_div_finrank_iff.mp heq.symm
  exact not_isTight_anisotropicFrameFinTwo A hA

end Witnesses
end FiniteFrame
