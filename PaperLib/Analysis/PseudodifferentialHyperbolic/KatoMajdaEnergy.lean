/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaSystem
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mollified Quasilinear Symmetric Hyperbolic Energy and Cauchy Estimates

This module constructs the Sobolev-space matrix operators, frequency-mollified quasilinear ODE
vector field, and uniform energy/Cauchy estimates for a globally localized symmetric hyperbolic
system `S : KmGlobalCoeff d M`:

* `TauCeti.kmRep`, `TauCeti.kmMatBessel₀`, `TauCeti.kmMatBessel`, `TauCeti.kmMatBesselInv`,
  `TauCeti.kmVecBesselF`, `TauCeti.kmApplyMatBessel`: `H^r` (`r > d / 2`) coefficient operators
  and exact matrix inversion `A₀(U) (A₀(U)⁻¹ V) = V`.
* `TauCeti.kmMollFlux`, `TauCeti.kmMollRhs`: frequency-mollified quasilinear ODE right-hand side
  `A₀(U)⁻¹ (F(U) - ∑_j J_ε (A_j(U) J_ε ∂_j U))`, with uniform-in-`ε` `H^{s-1}` bounds and
  fixed-`ε` closed-ball Lipschitz bounds.
* `TauCeti.exists_hasDerivWithinAt_toZeroAtInftyCLM_besselCompS`,
  `TauCeti.hasDerivWithinAt_kmWeightedEnergy`: time differentiation of nonlinear compositions in
  `C₀` (with sharp `C₀`-norm derivative bound) and of weighted `L²` energies.
* `TauCeti.gronwall_of_hasDerivWithinAt`: scalar Gronwall inequality from `HasDerivWithinAt` on
  a closed interval.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv InnerProductSpace
  ZeroAtInfty

namespace TauCeti

section BesselOps

variable {d M : ℕ}

/-- Compatibility of `toZeroAtInftyCLM` with Sobolev inclusions (`dim E < 2 r ≤ 2 s`). -/
theorem toZeroAtInftyCLM_inclusion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r s : ℝ} (hr : Module.finrank ℝ E < 2 * r) (hrs : r ≤ s) (u : H^{s}(E, ℂ)) :
    toZeroAtInftyCLM hr (inclusion hrs u) = toZeroAtInftyCLM (by linarith) u := by
  have hs : Module.finrank ℝ E < 2 * s := by linarith
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine ZeroAtInftyContinuousMap.ext fun x ↦ congrFun ?_ x
  refine (Continuous.ae_eq_iff_eq (volume : Measure E)
    (toZeroAtInftyCLM hr (inclusion hrs u)).continuous (toZeroAtInftyCLM hs u).continuous).mp ?_
  filter_upwards [ae_eq_toZeroAtInftyCLM hr (inclusion hrs u), ae_eq_toZeroAtInftyCLM hs u]
    with y h1 h2
  have hinc : inclusion hr0 (inclusion hrs u) = inclusion (hr0.trans hrs) u :=
    BesselPotentialSpace.inclusion_inclusion hrs hr0 u
  rw [hinc] at h1
  exact h1.symm.trans h2

/-- Pointwise directional derivative `C₀` bound by `kmGradBound` and direction norm. -/
theorem norm_toZeroAtInftyCLM_lineDeriv_le_kmGradBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1)) (w : E) (u : H^{s}(E, ℂ)) :
    ‖toZeroAtInftyCLM hs1 (besselLineDerivCLM s w u)‖ ≤ kmGradBound hs1 u * ‖w‖ := by
  refine norm_zeroAtInfty_le (mul_nonneg (kmGradBound_nonneg hs1 u) (norm_nonneg w)) fun x ↦ ?_
  rw [← fderiv_toZeroAtInftyCLM_apply hs1 u x w]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_toZeroAtInftyCLM_le_kmGradBound hs1 u x)
      (norm_nonneg w))

/-- `kmGradBound` is bounded linearly by the `H^s` norm. -/
theorem exists_kmGradBound_le_mul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(E, ℂ), kmGradBound hs1 u ≤ C * ‖u‖ := by
  set Cinf : ℝ := ‖toZeroAtInftyCLM (E := E) (F := ℂ) hs1‖
  set C : ℝ := (Module.finrank ℝ E : ℝ) * Cinf * (2 * Real.pi)
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  rw [kmGradBound_def]
  calc ∑ i : Fin (Module.finrank ℝ E),
          ‖toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u)‖
      ≤ ∑ _i : Fin (Module.finrank ℝ E), (Cinf * (2 * Real.pi) * ‖u‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := (toZeroAtInftyCLM (E := E) (F := ℂ) hs1).le_opNorm
          (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u)
        have h2 := (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i)).le_opNorm u
        have h3 : ‖besselLineDerivCLM (E := E) (F := ℂ) s (stdOrthonormalBasis ℝ E i)‖ ≤
            2 * Real.pi := by
          simpa [(stdOrthonormalBasis ℝ E).orthonormal.1 i] using
            norm_besselLineDerivCLM_le (E := E) (F := ℂ) s (stdOrthonormalBasis ℝ E i)
        calc ‖toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u)‖
            ≤ Cinf * (‖besselLineDerivCLM s (stdOrthonormalBasis ℝ E i)‖ * ‖u‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          _ ≤ Cinf * (2 * Real.pi * ‖u‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg u))
                (norm_nonneg _)
          _ = Cinf * (2 * Real.pi) * ‖u‖ := by ring
    _ = C * ‖u‖ := by simp [C]; ring

/-- Continuous vector representative `ℝ^d → ℂ^M` of `U : Fin M → H^r` (`r > d / 2`). -/
@[expose] def kmRep {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) (α : Fin M) : ℂ :=
  toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (U α) x

/-- Pointwise evaluation of `kmRep`. -/
@[simp]
theorem kmRep_apply {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) (α : Fin M) :
    kmRep hr U x α = toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (U α) x := rfl

/-- `H^r` perturbation matrix `G₀(U)` of a globally localized system `S`. -/
@[expose] def kmMatBessel₀ (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) : H^{r}(CoordinateSpace d, ℂ) :=
  besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.G₀ α β) U

/-- Entry unfolding of `kmMatBessel₀`. -/
@[simp]
theorem kmMatBessel₀_apply (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) :
    kmMatBessel₀ S hr U α β =
      besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.G₀ α β) U := rfl

/-- `H^r` spatial flux perturbation matrix `G j (U)` of a globally localized system `S`. -/
@[expose] def kmMatBessel (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (j : Fin d) (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) :
    H^{r}(CoordinateSpace d, ℂ) :=
  besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.G j α β) U

/-- Entry unfolding of `kmMatBessel`. -/
@[simp]
theorem kmMatBessel_apply (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (j : Fin d) (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) :
    kmMatBessel S hr j U α β =
      besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.G j α β) U := rfl

/-- `H^r` inverse perturbation matrix `gInv(U)` of a globally localized system `S`. -/
@[expose] def kmMatBesselInv (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) : H^{r}(CoordinateSpace d, ℂ) :=
  besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.gInv α β) U

/-- Entry unfolding of `kmMatBesselInv`. -/
@[simp]
theorem kmMatBesselInv_apply (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) :
    kmMatBesselInv S hr U α β =
      besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.gInv α β) U := rfl

/-- `H^r` forcing vector `gF(U)` of a globally localized system `S`. -/
@[expose] def kmVecBesselF (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) : H^{r}(CoordinateSpace d, ℂ) :=
  besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.gF α) U

/-- Component unfolding of `kmVecBesselF`. -/
@[simp]
theorem kmVecBesselF_apply (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    kmVecBesselF S hr U α =
      besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (S.gF α) U := rfl

/-- Matrix-vector action `(Ac + B) V` in `H^r(ℝ^d, ℂ)^M` (`r > d / 2`). -/
@[expose] def kmApplyMatBessel {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (B : Fin M → Fin M → H^{r}(CoordinateSpace d, ℂ))
    (V : Fin M → H^{r}(CoordinateSpace d, ℂ)) : Fin M → H^{r}(CoordinateSpace d, ℂ) :=
  fun α ↦ ∑ β : Fin M,
    (Ac α β • V β + besselMul (by rw [finrank_euclideanSpace_fin]; linarith) (B α β) (V β))

/-- Component unfolding of `kmApplyMatBessel`. -/
@[simp]
theorem kmApplyMatBessel_apply {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (B : Fin M → Fin M → H^{r}(CoordinateSpace d, ℂ))
    (V : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    kmApplyMatBessel hr Ac B V α = ∑ β : Fin M,
      (Ac α β • V β + besselMul (by rw [finrank_euclideanSpace_fin]; linarith) (B α β) (V β)) :=
  rfl

/-- Pointwise evaluation of `kmApplyMatBessel` via `toZeroAtInftyCLM`. -/
theorem toZeroAtInftyCLM_kmApplyMatBessel_apply {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (B : Fin M → Fin M → H^{r}(CoordinateSpace d, ℂ))
    (V : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) (x : CoordinateSpace d) :
    toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmApplyMatBessel hr Ac B V α) x =
      ∑ β : Fin M, (Ac α β + toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
          (B α β) x) *
        toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (V β) x := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  let ev : H^{r}(CoordinateSpace d, ℂ) →L[ℂ] ℂ := (evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hr')
  change ev (kmApplyMatBessel hr Ac B V α) = _
  rw [kmApplyMatBessel_apply, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_add, map_smul, smul_eq_mul]
  change Ac α β * toZeroAtInftyCLM hr' (V β) x +
      toZeroAtInftyCLM hr' (besselMul hr' (B α β) (V β)) x = _
  rw [toZeroAtInftyCLM_besselMul_apply]
  ring

/-- Pointwise evaluation of `kmMatBessel₀`. -/
theorem toZeroAtInftyCLM_kmMatBessel₀_apply (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) (x : CoordinateSpace d) :
    toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (kmMatBessel₀ S hr U α β) x =
      S.G₀ α β (kmStateEquiv M (kmRep hr U x)) :=
  toZeroAtInftyCLM_besselCompS_apply _ (S.hG₀0 α β) U x

/-- Pointwise evaluation of `kmMatBessel`. -/
theorem toZeroAtInftyCLM_kmMatBessel_apply (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (j : Fin d) (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) (x : CoordinateSpace d) :
    toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel S hr j U α β) x =
      S.G j α β (kmStateEquiv M (kmRep hr U x)) :=
  toZeroAtInftyCLM_besselCompS_apply _ (S.hG0 j α β) U x

/-- Pointwise evaluation of `kmMatBesselInv`. -/
theorem toZeroAtInftyCLM_kmMatBesselInv_apply (S : KmGlobalCoeff d M) {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M)
    (x : CoordinateSpace d) :
    toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBesselInv S hr U α β) x =
      S.gInv α β (kmStateEquiv M (kmRep hr U x)) :=
  toZeroAtInftyCLM_besselCompS_apply _ (S.hG_inv0 α β) U x

/-- Pointwise evaluation of `kmVecBesselF`. -/
theorem toZeroAtInftyCLM_kmVecBesselF_apply (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) (x : CoordinateSpace d) :
    toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (kmVecBesselF S hr U α) x =
      S.gF α (kmStateEquiv M (kmRep hr U x)) :=
  toZeroAtInftyCLM_besselCompS_apply _ (S.hG_F0 α) U x

/-- Exact right inversion in `H^r`: `A₀(U) (A₀(U)⁻¹ V) = V`. -/
theorem kmApplyMatBessel_mat₀_matInv (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U V : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    kmApplyMatBessel hr S.a0Const (kmMatBessel₀ S hr U)
        (kmApplyMatBessel hr S.a0InvConst (kmMatBesselInv S hr U) V) = V := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  funext α
  refine toZeroAtInftyCLM_injective hr' (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [toZeroAtInftyCLM_kmApplyMatBessel_apply]
  have hinner : ∀ β, toZeroAtInftyCLM hr'
      (kmApplyMatBessel hr S.a0InvConst (kmMatBesselInv S hr U) V β) x =
      ((S.matInv (kmRep hr U x)).mulVec (kmRep hr V x)) β := by
    intro β
    rw [toZeroAtInftyCLM_kmApplyMatBessel_apply]
    simp only [Matrix.mulVec, dotProduct, KmGlobalCoeff.matInv_apply, kmRep_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [toZeroAtInftyCLM_kmMatBesselInv_apply]
  have hlhs : (∑ β : Fin M, (S.a0Const α β + toZeroAtInftyCLM hr' (kmMatBessel₀ S hr U α β) x) *
      toZeroAtInftyCLM hr' (kmApplyMatBessel hr S.a0InvConst (kmMatBesselInv S hr U) V β) x) =
      ((S.mat₀ (kmRep hr U x) * S.matInv (kmRep hr U x)).mulVec (kmRep hr V x)) α := by
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, KmGlobalCoeff.mat₀_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [toZeroAtInftyCLM_kmMatBessel₀_apply, hinner β]
    simp only [Matrix.mulVec, dotProduct]
  have hmul : S.mat₀ (kmRep hr U x) * S.matInv (kmRep hr U x) = 1 := S.hMul_inv (kmRep hr U x)
  rw [hlhs, hmul, Matrix.one_mulVec, kmRep_apply]

/-- Exact left inversion in `H^r`: `A₀(U)⁻¹ (A₀(U) V) = V`. -/
theorem kmApplyMatBessel_matInv_mat₀ (S : KmGlobalCoeff d M) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (U V : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    kmApplyMatBessel hr S.a0InvConst (kmMatBesselInv S hr U)
        (kmApplyMatBessel hr S.a0Const (kmMatBessel₀ S hr U) V) = V := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  funext α
  refine toZeroAtInftyCLM_injective hr' (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [toZeroAtInftyCLM_kmApplyMatBessel_apply]
  have hinner : ∀ β, toZeroAtInftyCLM hr'
      (kmApplyMatBessel hr S.a0Const (kmMatBessel₀ S hr U) V β) x =
      ((S.mat₀ (kmRep hr U x)).mulVec (kmRep hr V x)) β := by
    intro β
    rw [toZeroAtInftyCLM_kmApplyMatBessel_apply]
    simp only [Matrix.mulVec, dotProduct, KmGlobalCoeff.mat₀_apply, kmRep_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
  have hlhs : (∑ β : Fin M, (S.a0InvConst α β +
      toZeroAtInftyCLM hr' (kmMatBesselInv S hr U α β) x) *
      toZeroAtInftyCLM hr' (kmApplyMatBessel hr S.a0Const (kmMatBessel₀ S hr U) V β) x) =
      ((S.matInv (kmRep hr U x) * S.mat₀ (kmRep hr U x)).mulVec (kmRep hr V x)) α := by
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, KmGlobalCoeff.matInv_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [toZeroAtInftyCLM_kmMatBesselInv_apply, hinner β]
    simp only [Matrix.mulVec, dotProduct]
  have hmul : S.matInv (kmRep hr U x) * S.mat₀ (kmRep hr U x) = 1 := S.hInv_mul (kmRep hr U x)
  rw [hlhs, hmul, Matrix.one_mulVec, kmRep_apply]

/-- `kmApplyMatBessel` commutes with Sobolev inclusions (`d / 2 < r ≤ s`). -/
theorem inclusion_kmApplyMatBessel {r s : ℝ} (hr : (d : ℝ) / 2 < r) (hrs : r ≤ s)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (B : Fin M → Fin M → H^{s}(CoordinateSpace d, ℂ))
    (V : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M) :
    inclusion hrs (kmApplyMatBessel (by linarith) Ac B V α) =
      kmApplyMatBessel hr Ac (fun α β ↦ inclusion hrs (B α β)) (fun β ↦ inclusion hrs (V β)) α := by
  simp only [kmApplyMatBessel_apply, map_sum, map_add, map_smul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [inclusion_besselMul (by rw [finrank_euclideanSpace_fin]; linarith) hrs]

/-- `L²` identification of `kmApplyMatBessel`: `(inclusion hr0 ((Ac + B) V α)).toLp` equals
`kmMatMulLp Ac (toZeroAtInftyCLM B) (inclusion hr0 V).toLp α`. -/
theorem toLp_inclusion_kmApplyMatBessel {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (B : Fin M → Fin M → H^{r}(CoordinateSpace d, ℂ))
    (V : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    let hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) d]
    (inclusion hr0 (kmApplyMatBessel hr Ac B V α)).toLp =
      kmMatMulLp Ac (fun α β ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
          (B α β))
        (fun β ↦ (inclusion hr0 (V β)).toLp) α := by
  intro hr0
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  rw [← BesselPotentialSpace.toLpₗᵢ_apply]
  simp only [kmApplyMatBessel_apply, kmMatMulLp_apply, map_sum, map_add, map_smul,
    BesselPotentialSpace.toLpₗᵢ_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  refine Lp.ext ?_
  filter_upwards [ae_eq_toLp_inclusion_besselMul hr' (B α β) (V β),
    coeFn_c0MulLp (toZeroAtInftyCLM hr' (B α β)) (inclusion hr0 (V β)).toLp,
    ae_eq_toZeroAtInftyCLM hr' (B α β)] with x h1 h2 h3
  rw [h1, h2, h3]

/-- Closed-ball `H^r` norm bound for `besselCompS`: uniform linear growth in `∑ α, ‖U α‖` on the
ball `∀ α, ‖U α‖ ≤ R`. -/
theorem exists_norm_besselCompS_ball_le {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (G : 𝓢(kmStateSpace M, ℂ)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Fin M → H^{r}(CoordinateSpace d, ℂ),
      (∀ α, ‖U α‖ ≤ R) →
      ‖besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) G U‖ ≤
        C * ∑ α : Fin M, ‖U α‖ := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  obtain ⟨C₀, p, hC₀, hbd⟩ := exists_norm_besselCompS_le (E := CoordinateSpace d) hr' G
  set R' : ℝ := max R 0
  set C_inf : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hr'‖
  set K : ℝ := C₀ * (1 + (M : ℝ) * C_inf * R') ^ p
  refine ⟨K, by positivity, fun U hU ↦ (hbd U).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p) hC₀
  have hsum : (∑ α : Fin M, ‖toZeroAtInftyCLM hr' (U α)‖) ≤ (M : ℝ) * C_inf * R' := by
    calc ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (U α)‖
        ≤ ∑ _α : Fin M, C_inf * R' :=
          Finset.sum_le_sum fun α _ ↦ ((toZeroAtInftyCLM hr').le_opNorm (U α)).trans
            (mul_le_mul_of_nonneg_left ((hU α).trans (le_max_left R 0)) (norm_nonneg _))
      _ = (M : ℝ) * C_inf * R' := by simp [mul_assoc]
  linarith

/-- Closed-ball `H^r` Lipschitz difference bound for `besselCompS` on `∀ α, ‖U α‖ ≤ R`. -/
theorem exists_norm_besselCompS_sub_ball_le {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (G : 𝓢(kmStateSpace M, ℂ)) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ U V : Fin M → H^{r}(CoordinateSpace d, ℂ),
      (∀ α, ‖U α‖ ≤ R) → (∀ α, ‖V α‖ ≤ R) →
      ‖besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) G U -
          besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) G V‖ ≤
        L * ∑ α : Fin M, ‖U α - V α‖ := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  obtain ⟨C₀, p, hC₀, hbd⟩ := exists_norm_besselCompS_sub_le (E := CoordinateSpace d) hr' G
  set R' : ℝ := max R 0
  set C_inf : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hr'‖
  set A₁ : ℝ := (1 + (M : ℝ) * C_inf * (2 * R')) ^ p
  set A₂ : ℝ := (1 + (M : ℝ) * C_inf * R') ^ p * ((M : ℝ) * R') * C_inf
  refine ⟨C₀ * (A₁ + A₂), by positivity, fun U V hU hV ↦ (hbd U V).trans ?_⟩
  have hsum_diff_inf : (∑ α : Fin M, ‖toZeroAtInftyCLM hr' (U α - V α)‖) ≤
      C_inf * ∑ α : Fin M, ‖U α - V α‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ ↦ (toZeroAtInftyCLM hr').le_opNorm (U α - V α)
  have hsum_diff_2R : (∑ α : Fin M, ‖toZeroAtInftyCLM hr' (U α - V α)‖) ≤
      (M : ℝ) * C_inf * (2 * R') := by
    calc ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (U α - V α)‖
        ≤ ∑ _α : Fin M, C_inf * (2 * R') := Finset.sum_le_sum fun α _ ↦
          ((toZeroAtInftyCLM hr').le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((norm_sub_le (U α) (V α)).trans (by linarith [hU α, hV α, le_max_left R 0]))
            (norm_nonneg _))
      _ = (M : ℝ) * C_inf * (2 * R') := by simp [mul_assoc]
  have hsum_V : (∑ α : Fin M, ‖V α‖) ≤ (M : ℝ) * R' := by
    calc ∑ α : Fin M, ‖V α‖ ≤ ∑ _α : Fin M, R' :=
          Finset.sum_le_sum fun α _ ↦ (hV α).trans (le_max_left R 0)
      _ = (M : ℝ) * R' := by simp
  have hsum_V_inf : (∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α)‖) ≤ (M : ℝ) * C_inf * R' := by
    calc ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α)‖
        ≤ ∑ _α : Fin M, C_inf * R' := Finset.sum_le_sum fun α _ ↦
          ((toZeroAtInftyCLM hr').le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((hV α).trans (le_max_left R 0)) (norm_nonneg _))
      _ = (M : ℝ) * C_inf * R' := by simp [mul_assoc]
  have ht1 : (1 + ∑ α, ‖toZeroAtInftyCLM hr' (U α - V α)‖) ^ p * ∑ α, ‖U α - V α‖ ≤
      A₁ * ∑ α, ‖U α - V α‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) p)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have ht2 : (1 + ∑ α, ‖toZeroAtInftyCLM hr' (V α)‖) ^ p * (∑ α, ‖V α‖) *
      (∑ α, ‖toZeroAtInftyCLM hr' (U α - V α)‖) ≤ A₂ * ∑ α, ‖U α - V α‖ := by
    have hpow : (1 + ∑ α, ‖toZeroAtInftyCLM hr' (V α)‖) ^ p ≤
        (1 + (M : ℝ) * C_inf * R') ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
    have h12 : (1 + ∑ α, ‖toZeroAtInftyCLM hr' (V α)‖) ^ p * (∑ α, ‖V α‖) ≤
        (1 + (M : ℝ) * C_inf * R') ^ p * ((M : ℝ) * R') :=
      mul_le_mul hpow hsum_V (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    calc (1 + ∑ α, ‖toZeroAtInftyCLM hr' (V α)‖) ^ p * (∑ α, ‖V α‖) *
            (∑ α, ‖toZeroAtInftyCLM hr' (U α - V α)‖)
        ≤ ((1 + (M : ℝ) * C_inf * R') ^ p * ((M : ℝ) * R')) *
            (C_inf * ∑ α, ‖U α - V α‖) :=
          mul_le_mul h12 hsum_diff_inf (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = A₂ * ∑ α, ‖U α - V α‖ := by simp only [A₂]; ring
  calc C₀ * ((1 + ∑ α, ‖toZeroAtInftyCLM hr' (U α - V α)‖) ^ p * (∑ α, ‖U α - V α‖) +
          (1 + ∑ α, ‖toZeroAtInftyCLM hr' (V α)‖) ^ p * (∑ α, ‖V α‖) *
            (∑ α, ‖toZeroAtInftyCLM hr' (U α - V α)‖))
      ≤ C₀ * (A₁ * ∑ α, ‖U α - V α‖ + A₂ * ∑ α, ‖U α - V α‖) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC₀
    _ = C₀ * (A₁ + A₂) * ∑ α, ‖U α - V α‖ := by ring

end BesselOps

section MollifiedODE

variable {d M : ℕ}

/-- Uniform closed-ball norm bound for a matrix operator `kmApplyMatBessel` whose variable entries
are Schwartz compositions `besselCompS _ (G α β) U`. -/
theorem exists_norm_kmApplyMatBessel_ball_le {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (G : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V : Fin M → H^{r}(CoordinateSpace d, ℂ)), (∀ α, ‖U α‖ ≤ R) →
      ∀ α : Fin M, ‖kmApplyMatBessel hr Ac
          (fun p q ↦ besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (G p q) U) V α‖ ≤
        C * ∑ β : Fin M, ‖V β‖ := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  choose Cg hCg0 hCg using fun α β ↦ exists_norm_besselCompS_ball_le (d := d) hr (G α β) R
  set R' : ℝ := max R 0
  set K_mat : ℝ := ∑ α : Fin M, ∑ β : Fin M, ‖Ac α β‖
  set K_G : ℝ := ∑ α : Fin M, ∑ β : Fin M, Cg α β
  have hKG0 : 0 ≤ K_G := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCg0 _ _
  set C_mul : ℝ := ‖besselMul (E := CoordinateSpace d) hr'‖
  set C : ℝ := K_mat + C_mul * K_G * ((M : ℝ) * R')
  refine ⟨C, by positivity, fun U V hU α ↦ ?_⟩
  rw [kmApplyMatBessel_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  have hAc_le : ‖Ac α β‖ ≤ K_mat :=
    (Finset.single_le_sum (fun q _ ↦ norm_nonneg (Ac α q)) (Finset.mem_univ β)).trans
      (Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ norm_nonneg (Ac p q))
        (Finset.mem_univ α))
  have hCg_le : Cg α β ≤ K_G :=
    (Finset.single_le_sum (fun q _ ↦ hCg0 α q) (Finset.mem_univ β)).trans
      (Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hCg0 p q) (Finset.mem_univ α))
  have hsumU : ∑ γ : Fin M, ‖U γ‖ ≤ (M : ℝ) * R' := by
    calc ∑ γ : Fin M, ‖U γ‖ ≤ ∑ _γ : Fin M, R' :=
          Finset.sum_le_sum fun γ _ ↦ (hU γ).trans (le_max_left R 0)
      _ = (M : ℝ) * R' := by simp
  have hG_bd : ‖besselCompS hr' (G α β) U‖ ≤ K_G * ((M : ℝ) * R') :=
    (hCg α β U hU).trans (mul_le_mul hCg_le hsumU (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hKG0)
  have hmul : ‖besselMul hr' (besselCompS hr' (G α β) U) (V β)‖ ≤
      C_mul * (K_G * ((M : ℝ) * R')) * ‖V β‖ :=
    ((besselMul hr').le_opNorm₂ (besselCompS hr' (G α β) U) (V β)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG_bd (norm_nonneg _)) (norm_nonneg _))
  calc ‖Ac α β • V β + besselMul hr' (besselCompS hr' (G α β) U) (V β)‖
      ≤ ‖Ac α β • V β‖ + ‖besselMul hr' (besselCompS hr' (G α β) U) (V β)‖ := norm_add_le _ _
    _ ≤ K_mat * ‖V β‖ + C_mul * (K_G * ((M : ℝ) * R')) * ‖V β‖ := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_right hAc_le (norm_nonneg _)) hmul
    _ = C * ‖V β‖ := by simp only [C]; ring

/-- Closed-ball Lipschitz difference bound for `(U, V) ↦ kmApplyMatBessel hr Ac (G U) V`. -/
theorem exists_norm_kmApplyMatBessel_sub_ball_le {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (G : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ)) (R Rv : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (U₁ U₂ V₁ V₂ : Fin M → H^{r}(CoordinateSpace d, ℂ)),
      (∀ α, ‖U₁ α‖ ≤ R) → (∀ α, ‖U₂ α‖ ≤ R) → (∀ α, ‖V₁ α‖ ≤ Rv) →
      ∀ α : Fin M,
        ‖kmApplyMatBessel hr Ac
            (fun p q ↦ besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (G p q) U₁)
            V₁ α -
          kmApplyMatBessel hr Ac
            (fun p q ↦ besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (G p q) U₂)
            V₂ α‖ ≤
          L * (∑ β : Fin M, ‖U₁ β - U₂ β‖ + ∑ β : Fin M, ‖V₁ β - V₂ β‖) := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_kmApplyMatBessel_ball_le (d := d) hr Ac G R
  choose Lg hLg0 hLg using fun α β ↦ exists_norm_besselCompS_sub_ball_le (d := d) hr (G α β) R
  set Rv' : ℝ := max Rv 0
  set C_mul : ℝ := ‖besselMul (E := CoordinateSpace d) hr'‖
  set K_L : ℝ := ∑ α : Fin M, ∑ β : Fin M, Lg α β
  have hKL0 : 0 ≤ K_L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hLg0 _ _
  set L : ℝ := max Cb (C_mul * K_L * ((M : ℝ) * Rv'))
  refine ⟨L, le_trans hCb0 (le_max_left _ _), fun U₁ U₂ V₁ V₂ hU₁ hU₂ hV₁ α ↦ ?_⟩
  have hsplit : kmApplyMatBessel hr Ac (fun p q ↦ besselCompS hr' (G p q) U₁) V₁ α -
      kmApplyMatBessel hr Ac (fun p q ↦ besselCompS hr' (G p q) U₂) V₂ α =
      (∑ β : Fin M, besselMul hr' (besselCompS hr' (G α β) U₁ - besselCompS hr' (G α β) U₂)
        (V₁ β)) +
      kmApplyMatBessel hr Ac (fun p q ↦ besselCompS hr' (G p q) U₂)
        (fun β ↦ V₁ β - V₂ β) α := by
    simp only [kmApplyMatBessel_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [smul_sub, map_sub, sub_apply]
    abel
  rw [hsplit]
  have h1 : ‖∑ β : Fin M, besselMul hr'
      (besselCompS hr' (G α β) U₁ - besselCompS hr' (G α β) U₂) (V₁ β)‖ ≤
      C_mul * K_L * ((M : ℝ) * Rv') * ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ β : Fin M, ‖besselMul hr'
            (besselCompS hr' (G α β) U₁ - besselCompS hr' (G α β) U₂) (V₁ β)‖
        ≤ ∑ _β : Fin M, (C_mul * (K_L * ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖) * Rv') := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          have hLg_le : Lg α β ≤ K_L :=
            (Finset.single_le_sum (fun q _ ↦ hLg0 α q) (Finset.mem_univ β)).trans
              (Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hLg0 p q)
                (Finset.mem_univ α))
          have hdiff : ‖besselCompS hr' (G α β) U₁ - besselCompS hr' (G α β) U₂‖ ≤
              K_L * ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ :=
            (hLg α β U₁ U₂ hU₁ hU₂).trans
              (mul_le_mul_of_nonneg_right hLg_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          exact ((besselMul hr').le_opNorm₂ _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _))
              ((hV₁ β).trans (le_max_left Rv 0)) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (mul_nonneg hKL0
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))))
      _ = C_mul * K_L * ((M : ℝ) * Rv') * ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ := by simp; ring
  have h2 : ‖kmApplyMatBessel hr Ac (fun p q ↦ besselCompS hr' (G p q) U₂)
      (fun β ↦ V₁ β - V₂ β) α‖ ≤ Cb * ∑ β : Fin M, ‖V₁ β - V₂ β‖ :=
    hCb U₂ (fun β ↦ V₁ β - V₂ β) hU₂ α
  calc ‖(∑ β : Fin M, besselMul hr'
          (besselCompS hr' (G α β) U₁ - besselCompS hr' (G α β) U₂) (V₁ β)) +
        kmApplyMatBessel hr Ac (fun p q ↦ besselCompS hr' (G p q) U₂) (fun β ↦ V₁ β - V₂ β) α‖
      ≤ C_mul * K_L * ((M : ℝ) * Rv') * ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ +
          Cb * ∑ β : Fin M, ‖V₁ β - V₂ β‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ L * ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ + L * ∑ β : Fin M, ‖V₁ β - V₂ β‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    _ = L * (∑ β : Fin M, ‖U₁ β - U₂ β‖ + ∑ β : Fin M, ‖V₁ β - V₂ β‖) := by ring

/-- Frequency-mollified spatial flux `∑_j J_ε (A_j(U) J_ε ∂_j U)` in `H^s(ℝ^d, ℂ)^M`. -/
@[expose] def kmMollFlux (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    Fin M → H^{s}(CoordinateSpace d, ℂ) :=
  fun α ↦ ∑ j : Fin d, kmMollCLM s ε (kmApplyMatBessel (by linarith) (S.aConst j)
    (kmMatBessel S (by linarith) j U)
    (fun β ↦ kmMollLiftCLM s ε hε
      (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β))) α)

/-- Component unfolding of `kmMollFlux`. -/
@[simp]
theorem kmMollFlux_apply (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M) :
    kmMollFlux S hs ε hε U α = ∑ j : Fin d, kmMollCLM s ε
      (kmApplyMatBessel (by linarith) (S.aConst j) (kmMatBessel S (by linarith) j U)
        (fun β ↦ kmMollLiftCLM s ε hε
          (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β))) α) := rfl

/-- Frequency-mollified quasilinear ODE vector field
`A₀(U)⁻¹ (F(U) - ∑_j J_ε (A_j(U) J_ε ∂_j U))` on `H^s(ℝ^d, ℂ)^M`. -/
@[expose] def kmMollRhs (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    Fin M → H^{s}(CoordinateSpace d, ℂ) :=
  kmApplyMatBessel (by linarith) S.a0InvConst (kmMatBesselInv S (by linarith) U)
    (fun α ↦ kmVecBesselF S (by linarith) U α - kmMollFlux S hs ε hε U α)

/-- Component unfolding of `kmMollRhs`. -/
@[simp]
theorem kmMollRhs_apply (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M) :
    kmMollRhs S hs ε hε U α = kmApplyMatBessel (by linarith) S.a0InvConst
      (kmMatBesselInv S (by linarith) U)
      (fun β ↦ kmVecBesselF S (by linarith) U β - kmMollFlux S hs ε hε U β) α := rfl

/-- Multiplying `kmMollRhs` by `A₀(U)` recovers `F(U) - kmMollFlux S hs ε hε U` in `H^s`. -/
theorem kmApplyMatBessel_mat₀_kmMollRhs (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    kmApplyMatBessel (by linarith) S.a0Const (kmMatBessel₀ S (by linarith) U)
        (kmMollRhs S hs ε hε U) =
      fun α ↦ kmVecBesselF S (by linarith) U α - kmMollFlux S hs ε hε U α :=
  kmApplyMatBessel_mat₀_matInv S (by linarith) U _

/-- Uniform-in-`ε` `H^{s-1}` bound for `kmMollRhs` on any closed `H^s` ball `∀ α, ‖U α‖ ≤ R`. -/
theorem exists_norm_inclusion_kmMollRhs_le (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)),
      (∀ α, ‖U α‖ ≤ R) → ∀ α : Fin M,
        ‖inclusion (sub_le_self s zero_le_one) (kmMollRhs S hs ε hε U α)‖ ≤ C := by
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  set R' : ℝ := max R 0
  obtain ⟨Cinv, hCinv0, hCinv⟩ :=
    exists_norm_kmApplyMatBessel_ball_le (d := d) hs1 S.a0InvConst S.gInv R'
  choose Cj hCj0 hCj using fun j : Fin d ↦
    exists_norm_kmApplyMatBessel_ball_le (d := d) hs1 (S.aConst j) (S.G j) R'
  choose CF hCF0 hCF using fun α : Fin M ↦
    exists_norm_besselCompS_ball_le (d := d) hs1 (S.gF α) R'
  set KF : ℝ := ∑ α : Fin M, CF α
  set KJ : ℝ := ∑ j : Fin d, Cj j
  have hKF0 : 0 ≤ KF := Finset.sum_nonneg fun _ _ ↦ hCF0 _
  have hKJ0 : 0 ≤ KJ := Finset.sum_nonneg fun _ _ ↦ hCj0 _
  set B_in : ℝ := KF * ((M : ℝ) * R') + KJ * ((M : ℝ) * (2 * Real.pi * R'))
  refine ⟨Cinv * ((M : ℝ) * B_in), by positivity, fun ε hε U hU α ↦ ?_⟩
  let U1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  have hU1 : ∀ β, ‖U1 β‖ ≤ R' := fun β ↦
    (BesselPotentialSpace.norm_inclusion_apply_le hle (U β)).trans
      ((hU β).trans (le_max_left R 0))
  have hinc_rhs : inclusion hle (kmMollRhs S hs ε hε U α) =
      kmApplyMatBessel hs1 S.a0InvConst (fun p q ↦ besselCompS hs1' (S.gInv p q) U1)
        (fun β ↦ inclusion hle
          (kmVecBesselF S (by linarith) U β - kmMollFlux S hs ε hε U β)) α := by
    rw [kmMollRhs_apply, inclusion_kmApplyMatBessel hs1 hle]
    congr 1; funext p q
    exact inclusion_besselCompS hs1' hle (S.hG_inv0 p q) U
  rw [hinc_rhs]
  refine (hCinv U1 _ hU1 α).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hCinv0
  calc ∑ β : Fin M, ‖inclusion hle (kmVecBesselF S (by linarith) U β - kmMollFlux S hs ε hε U β)‖
      ≤ ∑ _β : Fin M, B_in := by
        refine Finset.sum_le_sum fun β _ ↦ ?_
        rw [map_sub]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [kmVecBesselF_apply, inclusion_besselCompS hs1' hle (S.hG_F0 β) U]
          have hCF_le : CF β ≤ KF := Finset.single_le_sum (fun γ _ ↦ hCF0 γ) (Finset.mem_univ β)
          have hsumU1 : ∑ γ : Fin M, ‖U1 γ‖ ≤ (M : ℝ) * R' := by
            calc ∑ γ : Fin M, ‖U1 γ‖ ≤ ∑ _γ : Fin M, R' := Finset.sum_le_sum fun γ _ ↦ hU1 γ
              _ = (M : ℝ) * R' := by simp
          exact (hCF β U1 hU1).trans (mul_le_mul hCF_le hsumU1
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hKF0)
        · rw [kmMollFlux_apply, map_sum]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j : Fin d, ‖inclusion hle (kmMollCLM s ε (kmApplyMatBessel (by linarith)
                  (S.aConst j) (kmMatBessel S (by linarith) j U)
                  (fun γ ↦ kmMollLiftCLM s ε hε
                    (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U γ))) β))‖
              ≤ ∑ j : Fin d, Cj j * ((M : ℝ) * (2 * Real.pi * R')) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [inclusion_kmMollCLM hle]
                refine (norm_kmMollCLM_apply_le (s - 1) ε _).trans ?_
                rw [inclusion_kmApplyMatBessel hs1 hle]
                have hGeq : (fun p q ↦ inclusion hle (kmMatBessel S (by linarith) j U p q)) =
                    fun p q ↦ besselCompS hs1' (S.G j p q) U1 := by
                  funext p q; exact inclusion_besselCompS hs1' hle (S.hG0 j p q) U
                rw [hGeq]
                refine (hCj j U1 _ hU1 β).trans (mul_le_mul_of_nonneg_left ?_ (hCj0 j))
                calc ∑ γ : Fin M, ‖inclusion hle (kmMollLiftCLM s ε hε
                        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U γ)))‖
                    ≤ ∑ _γ : Fin M, (2 * Real.pi * R') := by
                      refine Finset.sum_le_sum fun γ _ ↦ ?_
                      rw [inclusion_kmMollLiftCLM]
                      refine (norm_kmMollCLM_apply_le (s - 1) ε _).trans ?_
                      have hnd : ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
                          (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * Real.pi := by
                        simpa using norm_besselLineDerivCLM_le (E := CoordinateSpace d) (F := ℂ) s
                          (EuclideanSpace.single j (1 : ℝ))
                      exact ((besselLineDerivCLM s _).le_opNorm (U γ)).trans
                        (mul_le_mul hnd ((hU γ).trans (le_max_left R 0)) (norm_nonneg _)
                          (by positivity))
                  _ = (M : ℝ) * (2 * Real.pi * R') := by simp
            _ = KJ * ((M : ℝ) * (2 * Real.pi * R')) := by rw [← Finset.sum_mul]
    _ = (M : ℝ) * B_in := by simp

/-- For fixed `ε > 0` and radius `R ≥ 0`, `kmMollRhs S hs ε hε` is bounded and Lipschitz on
`Metric.closedBall 0 R` in `Fin M → H^{s}(CoordinateSpace d, ℂ)`. -/
theorem exists_lipschitzOn_kmMollRhs (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (Mr : ℝ) (K : NNReal), 0 ≤ Mr ∧
      (∀ U ∈ Metric.closedBall (0 : Fin M → H^{s}(CoordinateSpace d, ℂ)) R,
        ‖kmMollRhs S hs ε hε U‖ ≤ Mr) ∧
      LipschitzOnWith K (kmMollRhs S hs ε hε)
        (Metric.closedBall (0 : Fin M → H^{s}(CoordinateSpace d, ℂ)) R) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  set C_lift : ℝ := ‖kmMollLiftCLM (E := CoordinateSpace d) s ε hε‖
  set C_d : ℝ := C_lift * (2 * Real.pi)
  have hlift_bd (j : Fin d) (w : H^{s}(CoordinateSpace d, ℂ)) :
      ‖kmMollLiftCLM s ε hε (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) w)‖ ≤
        C_d * ‖w‖ := by
    have hnd : ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * Real.pi := by
      simpa using norm_besselLineDerivCLM_le (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))
    calc ‖kmMollLiftCLM s ε hε (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) w)‖
        ≤ C_lift * ‖besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) w‖ :=
          (kmMollLiftCLM s ε hε).le_opNorm _
      _ ≤ C_lift * (2 * Real.pi * ‖w‖) := mul_le_mul_of_nonneg_left
          (((besselLineDerivCLM s _).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right hnd (norm_nonneg w))) (norm_nonneg _)
      _ = C_d * ‖w‖ := by ring
  choose CF hCF0 hCF using fun α : Fin M ↦ exists_norm_besselCompS_ball_le (d := d) hs0 (S.gF α) R
  choose LF hLF0 hLF using fun α : Fin M ↦
    exists_norm_besselCompS_sub_ball_le (d := d) hs0 (S.gF α) R
  choose Cj hCj0 hCj using fun j : Fin d ↦
    exists_norm_kmApplyMatBessel_ball_le (d := d) hs0 (S.aConst j) (S.G j) R
  choose Lj hLj0 hLj using fun j : Fin d ↦
    exists_norm_kmApplyMatBessel_sub_ball_le (d := d) hs0 (S.aConst j) (S.G j) R (C_d * R)
  set KF : ℝ := ∑ α : Fin M, CF α
  set KJ : ℝ := ∑ j : Fin d, Cj j
  have hKF0 : 0 ≤ KF := Finset.sum_nonneg fun _ _ ↦ hCF0 _
  have hKJ0 : 0 ≤ KJ := Finset.sum_nonneg fun _ _ ↦ hCj0 _
  set Rv : ℝ := KF * ((M : ℝ) * R) + KJ * ((M : ℝ) * (C_d * R))
  have hRv0 : 0 ≤ Rv := by positivity
  obtain ⟨Cinv, hCinv0, hCinv⟩ :=
    exists_norm_kmApplyMatBessel_ball_le (d := d) hs0 S.a0InvConst S.gInv R
  obtain ⟨Linv, hLinv0, hLinv⟩ :=
    exists_norm_kmApplyMatBessel_sub_ball_le (d := d) hs0 S.a0InvConst S.gInv R Rv
  set Mr : ℝ := Cinv * ((M : ℝ) * Rv)
  have hMr0 : 0 ≤ Mr := by positivity
  set KL_F : ℝ := ∑ α : Fin M, LF α
  set KL_J : ℝ := ∑ j : Fin d, Lj j
  have hKLF0 : 0 ≤ KL_F := Finset.sum_nonneg fun _ _ ↦ hLF0 _
  have hKLJ0 : 0 ≤ KL_J := Finset.sum_nonneg fun _ _ ↦ hLj0 _
  set L_in : ℝ := KL_F + KL_J * (1 + C_d)
  set L_tot : ℝ := Linv * ((M : ℝ) + (M : ℝ) * (L_in * (M : ℝ)))
  have hL_tot0 : 0 ≤ L_tot := by positivity
  have hV_bd (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (hU' : ∀ α, ‖U α‖ ≤ R) (β : Fin M) :
      ‖kmVecBesselF S hs0 U β - kmMollFlux S hs ε hε U β‖ ≤ Rv := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have hsumU : ∑ γ : Fin M, ‖U γ‖ ≤ (M : ℝ) * R := by
        calc ∑ γ : Fin M, ‖U γ‖ ≤ ∑ _γ : Fin M, R := Finset.sum_le_sum fun γ _ ↦ hU' γ
          _ = (M : ℝ) * R := by simp
      exact (hCF β U hU').trans (mul_le_mul
        (Finset.single_le_sum (fun γ _ ↦ hCF0 γ) (Finset.mem_univ β)) hsumU
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hKF0)
    · rw [kmMollFlux_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin d, ‖kmMollCLM s ε _‖
          ≤ ∑ j : Fin d, Cj j * ((M : ℝ) * (C_d * R)) := Finset.sum_le_sum fun j _ ↦
            (norm_kmMollCLM_apply_le s ε _).trans ((hCj j U _ hU' β).trans
              (mul_le_mul_of_nonneg_left (by
                calc ∑ γ : Fin M, ‖kmMollLiftCLM s ε hε _‖
                    ≤ ∑ _γ : Fin M, (C_d * R) := Finset.sum_le_sum fun γ _ ↦
                      (hlift_bd j (U γ)).trans (mul_le_mul_of_nonneg_left (hU' γ) (by positivity))
                  _ = (M : ℝ) * (C_d * R) := by simp) (hCj0 j)))
        _ = KJ * ((M : ℝ) * (C_d * R)) := by rw [← Finset.sum_mul]
  let L_nn : NNReal := ⟨L_tot, hL_tot0⟩
  refine ⟨Mr, L_nn, hMr0, ?_, ?_⟩
  · intro U hU
    have hU' : ∀ α, ‖U α‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR] at hU; exact hU
    rw [pi_norm_le_iff_of_nonneg hMr0]
    intro α
    refine (hCinv U _ hU' α).trans (mul_le_mul_of_nonneg_left ?_ hCinv0)
    calc ∑ β : Fin M, ‖kmVecBesselF S hs0 U β - kmMollFlux S hs ε hε U β‖
        ≤ ∑ _β : Fin M, Rv := Finset.sum_le_sum fun β _ ↦ hV_bd U hU' β
      _ = (M : ℝ) * Rv := by simp
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro U₁ hU₁ U₂ hU₂
    have hU₁' : ∀ α, ‖U₁ α‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR] at hU₁; exact hU₁
    have hU₂' : ∀ α, ‖U₂ α‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR] at hU₂; exact hU₂
    have hV₁_bd : ∀ β, ‖kmVecBesselF S hs0 U₁ β - kmMollFlux S hs ε hε U₁ β‖ ≤ Rv := hV_bd U₁ hU₁'
    have hsum_diff : ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ ≤ (M : ℝ) * ‖U₁ - U₂‖ := by
      calc ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ ≤ ∑ _γ : Fin M, ‖U₁ - U₂‖ :=
            Finset.sum_le_sum fun γ _ ↦ norm_le_pi_norm (U₁ - U₂) γ
        _ = (M : ℝ) * ‖U₁ - U₂‖ := by simp
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg L_nn.coe_nonneg (norm_nonneg _))]
    intro α
    refine (hLinv U₁ U₂ _ _ hU₁' hU₂' hV₁_bd α).trans ?_
    have hV_diff (β : Fin M) : ‖(kmVecBesselF S hs0 U₁ β - kmMollFlux S hs ε hε U₁ β) -
        (kmVecBesselF S hs0 U₂ β - kmMollFlux S hs ε hε U₂ β)‖ ≤
        L_in * ((M : ℝ) * ‖U₁ - U₂‖) := by
      have hrearr : (kmVecBesselF S hs0 U₁ β - kmMollFlux S hs ε hε U₁ β) -
          (kmVecBesselF S hs0 U₂ β - kmMollFlux S hs ε hε U₂ β) =
          (kmVecBesselF S hs0 U₁ β - kmVecBesselF S hs0 U₂ β) -
          (kmMollFlux S hs ε hε U₁ β - kmMollFlux S hs ε hε U₂ β) := by abel
      rw [hrearr]
      refine (norm_sub_le _ _).trans ?_
      have hF_d : ‖kmVecBesselF S hs0 U₁ β - kmVecBesselF S hs0 U₂ β‖ ≤
          KL_F * ((M : ℝ) * ‖U₁ - U₂‖) :=
        (hLF β U₁ U₂ hU₁' hU₂').trans (mul_le_mul
          (Finset.single_le_sum (fun γ _ ↦ hLF0 γ) (Finset.mem_univ β)) hsum_diff
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
      have hFl_d : ‖kmMollFlux S hs ε hε U₁ β - kmMollFlux S hs ε hε U₂ β‖ ≤
          KL_J * (1 + C_d) * ((M : ℝ) * ‖U₁ - U₂‖) := by
        rw [kmMollFlux_apply, kmMollFlux_apply, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin d, ‖kmMollCLM s ε _ - kmMollCLM s ε _‖
            ≤ ∑ j : Fin d, Lj j * ((1 + C_d) * ((M : ℝ) * ‖U₁ - U₂‖)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← map_sub]
              refine (norm_kmMollCLM_apply_le s ε _).trans ?_
              have hdu₁ : ∀ γ, ‖kmMollLiftCLM s ε hε
                  (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U₁ γ))‖ ≤ C_d * R :=
                fun γ ↦ (hlift_bd j (U₁ γ)).trans
                  (mul_le_mul_of_nonneg_left (hU₁' γ) (by positivity))
              refine (hLj j U₁ U₂ _ _ hU₁' hU₂' hdu₁ β).trans
                (mul_le_mul_of_nonneg_left ?_ (hLj0 j))
              have hsum_d : ∑ γ : Fin M, ‖kmMollLiftCLM s ε hε
                  (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U₁ γ)) -
                  kmMollLiftCLM s ε hε
                  (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U₂ γ))‖ ≤
                  C_d * ((M : ℝ) * ‖U₁ - U₂‖) := by
                calc ∑ γ : Fin M, ‖kmMollLiftCLM s ε hε
                        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U₁ γ)) -
                        kmMollLiftCLM s ε hε
                        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U₂ γ))‖
                    ≤ ∑ γ : Fin M, C_d * ‖U₁ γ - U₂ γ‖ := Finset.sum_le_sum fun γ _ ↦ by
                      rw [← map_sub, ← map_sub]; exact hlift_bd j (U₁ γ - U₂ γ)
                  _ = C_d * ∑ γ : Fin M, ‖U₁ γ - U₂ γ‖ := (Finset.mul_sum _ _ _).symm
                  _ ≤ C_d * ((M : ℝ) * ‖U₁ - U₂‖) :=
                      mul_le_mul_of_nonneg_left hsum_diff (by positivity)
              linarith
          _ = KL_J * (1 + C_d) * ((M : ℝ) * ‖U₁ - U₂‖) := by rw [← Finset.sum_mul]; ring
      calc ‖kmVecBesselF S hs0 U₁ β - kmVecBesselF S hs0 U₂ β‖ +
              ‖kmMollFlux S hs ε hε U₁ β - kmMollFlux S hs ε hε U₂ β‖
          ≤ KL_F * ((M : ℝ) * ‖U₁ - U₂‖) + KL_J * (1 + C_d) * ((M : ℝ) * ‖U₁ - U₂‖) :=
            add_le_add hF_d hFl_d
        _ = L_in * ((M : ℝ) * ‖U₁ - U₂‖) := by simp only [L_in]; ring
    have hsum_V : ∑ β : Fin M, ‖(kmVecBesselF S hs0 U₁ β - kmMollFlux S hs ε hε U₁ β) -
        (kmVecBesselF S hs0 U₂ β - kmMollFlux S hs ε hε U₂ β)‖ ≤
        (M : ℝ) * (L_in * ((M : ℝ) * ‖U₁ - U₂‖)) := by
      calc _ ≤ ∑ _β : Fin M, (L_in * ((M : ℝ) * ‖U₁ - U₂‖)) := Finset.sum_le_sum fun β _ ↦ hV_diff β
        _ = (M : ℝ) * (L_in * ((M : ℝ) * ‖U₁ - U₂‖)) := by simp
    calc Linv * (∑ β, ‖U₁ β - U₂ β‖ + ∑ β, ‖(kmVecBesselF S hs0 U₁ β - kmMollFlux S hs ε hε U₁ β) -
            (kmVecBesselF S hs0 U₂ β - kmMollFlux S hs ε hε U₂ β)‖)
        ≤ Linv * ((M : ℝ) * ‖U₁ - U₂‖ + (M : ℝ) * (L_in * ((M : ℝ) * ‖U₁ - U₂‖))) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_diff hsum_V) hLinv0
      _ = (L_nn : ℝ) * ‖U₁ - U₂‖ := by change _ = L_tot * ‖U₁ - U₂‖; simp only [L_tot]; ring

end MollifiedODE

section TimeDiffEnergy

variable {d M : ℕ}

/-- First-order Taylor remainder bound for a Schwartz function `G`:
`‖G b - G a - fderiv ℝ G a (b - a)‖ ≤ SchwartzMap.seminorm ℝ 0 2 G * ‖b - a‖ ^ 2`. -/
theorem norm_schwartz_taylor_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : 𝓢(V, ℂ)) (a b : V) :
    ‖G b - G a - fderiv ℝ (G : V → ℂ) a (b - a)‖ ≤ SchwartzMap.seminorm ℝ 0 2 G * ‖b - a‖ ^ 2 := by
  have hfd_bd (z : V) (hz : z ∈ Metric.closedBall a ‖b - a‖) :
      ‖fderiv ℝ (G : V → ℂ) z - fderiv ℝ (G : V → ℂ) a‖ ≤
        SchwartzMap.seminorm ℝ 0 2 G * ‖b - a‖ := by
    have hcur (w : V) :
        fderiv ℝ (G : V → ℂ) w =
          continuousMultilinearCurryFin1 ℝ V ℂ (iteratedFDeriv ℝ 1 (G : V → ℂ) w) := by
      ext v; simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    have hnorm_eq : ‖fderiv ℝ (G : V → ℂ) z - fderiv ℝ (G : V → ℂ) a‖ =
        ‖iteratedFDeriv ℝ 1 (G : V → ℂ) z - iteratedFDeriv ℝ 1 (G : V → ℂ) a‖ := by
      rw [hcur z, hcur a, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hnorm_eq]
    have hfd_diff : ∀ w : V, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (G : V → ℂ)) w := fun w ↦
      ((G.smooth 2).iteratedFDeriv_right (m := 1) (by norm_num)).differentiable one_ne_zero w
    have hfd2 : ∀ w ∈ Metric.closedBall a ‖b - a‖,
        ‖fderiv ℝ (iteratedFDeriv ℝ 1 (G : V → ℂ)) w‖ ≤ SchwartzMap.seminorm ℝ 0 2 G := fun w _ ↦ by
      rw [norm_fderiv_iteratedFDeriv]
      simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 2 G w
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hfd_diff w) hfd2
      (convex_closedBall a ‖b - a‖) (Metric.mem_closedBall_self (norm_nonneg _)) hz
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _))
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hb_mem : b ∈ Metric.closedBall a ‖b - a‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
  have hmvt' := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ ↦ G.differentiableAt)
    hfd_bd (convex_closedBall a ‖b - a‖) (Metric.mem_closedBall_self (norm_nonneg _)) hb_mem
  exact hmvt'.trans_eq (by ring)

/-- Helper: finite sums of convergent real-valued maps converge to the sum of limits. -/
private lemma tendsto_sum_fin {α : Type*} {l : Filter α} {n : ℕ}
    {f : Fin n → α → ℝ} {L : Fin n → ℝ} (h : ∀ i, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i : Fin n, f i x) l (𝓝 (∑ i : Fin n, L i)) := by
  have hS : ∀ (S : Finset (Fin n)), Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, L i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a).add ih
  exact hS Finset.univ

/-- Time differentiation of `τ ↦ toZeroAtInftyCLM hr (besselCompS hr G (U τ))` in `C₀(E, ℂ)` with
sharp `C₀`-norm derivative bound independent of `‖U‖_{H^r}`. -/
theorem exists_hasDerivWithinAt_toZeroAtInftyCLM_besselCompS {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r' r : ℝ} (hr' : Module.finrank ℝ E < 2 * r') (hrs : r' ≤ r)
    {G : 𝓢(kmStateSpace M, ℂ)} (hG0 : G 0 = 0) {s_t : Set ℝ} {t : ℝ}
    {U : ℝ → Fin M → H^{r}(E, ℂ)} {V : Fin M → H^{r'}(E, ℂ)}
    (hU : ∀ α, HasDerivWithinAt (fun τ ↦ inclusion hrs (U τ α)) (V α) s_t t) :
    ∃ dG : C₀(E, ℂ),
      HasDerivWithinAt (fun τ ↦ toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * r)
          (besselCompS (by linarith) G (U τ))) dG s_t t ∧
      ‖dG‖ ≤ SchwartzMap.seminorm ℝ 0 1 G *
        ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M)‖ *
        ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α)‖ := by
  have hr : Module.finrank ℝ E < 2 * r := by linarith
  set L1 : ℝ := SchwartzMap.seminorm ℝ 0 1 G
  set L2 : ℝ := SchwartzMap.seminorm ℝ 0 2 G
  set Ceq : ℝ := ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M)‖
  let a : E → kmStateSpace M := fun x ↦ kmStateEquiv M fun α ↦ toZeroAtInftyCLM hr (U t α) x
  let v : E → kmStateSpace M := fun x ↦ kmStateEquiv M fun α ↦ toZeroAtInftyCLM hr' (V α) x
  have ha_cont : Continuous a := (kmStateEquiv M).continuous.comp
    (continuous_pi fun α ↦ (toZeroAtInftyCLM hr (U t α)).continuous)
  have hv_cont : Continuous v := (kmStateEquiv M).continuous.comp
    (continuous_pi fun α ↦ (toZeroAtInftyCLM hr' (V α)).continuous)
  let dG_fun : E → ℂ := fun x ↦ fderiv ℝ (G : kmStateSpace M → ℂ) (a x) (v x)
  have hdG_cont : Continuous dG_fun :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp
      ((((G.smooth 1).continuous_fderiv one_ne_zero).comp ha_cont).prodMk hv_cont)
  have hv_le (x : E) : ‖v x‖ ≤ Ceq * ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α) x‖ := by
    refine ((kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact fun α ↦ Finset.single_le_sum (f := fun β ↦ ‖toZeroAtInftyCLM hr' (V β) x‖)
      (fun β _ ↦ norm_nonneg _) (Finset.mem_univ α)
  have hdG_le_pt (x : E) :
      ‖dG_fun x‖ ≤ L1 * Ceq * ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α) x‖ := by
    have hfd : ‖fderiv ℝ (G : kmStateSpace M → ℂ) (a x)‖ ≤ L1 := by
      simpa [norm_iteratedFDeriv_one, L1] using SchwartzMap.le_seminorm ℝ 0 1 G (a x)
    calc ‖dG_fun x‖ ≤ ‖fderiv ℝ (G : kmStateSpace M → ℂ) (a x)‖ * ‖v x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L1 * (Ceq * ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α) x‖) :=
          mul_le_mul hfd (hv_le x) (norm_nonneg _) (apply_nonneg _ _)
      _ = L1 * Ceq * ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α) x‖ := by ring
  have hdG_zero : Tendsto dG_fun (cocompact E) (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ hdG_le_pt x) ?_
    have hsum : Tendsto (fun x : E ↦ ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α) x‖)
        (cocompact E) (𝓝 0) := by
      simpa using tendsto_sum_fin fun α ↦ (toZeroAtInftyCLM hr' (V α)).zero_at_infty'.norm
    simpa using hsum.const_mul (L1 * Ceq)
  let dG : C₀(E, ℂ) := ⟨⟨dG_fun, hdG_cont⟩, hdG_zero⟩
  refine ⟨dG, ?_, norm_zeroAtInfty_le (by positivity) fun x ↦ (hdG_le_pt x).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ norm_zeroAtInfty_apply_le _ x)
      (by positivity))⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_U (α : Fin M) : Tendsto (fun τ ↦ (τ - t)⁻¹ •
      (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α))))
      (𝓝[s_t \ {t}] t) (𝓝 (toZeroAtInftyCLM hr' (V α))) := by
    have h := ((toZeroAtInftyCLM hr').restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hU α)
    rw [hasDerivWithinAt_iff_tendsto_slope] at h
    have hslope : slope (⇑((toZeroAtInftyCLM hr').restrictScalars ℝ) ∘
        fun τ ↦ inclusion hrs (U τ α)) t =
        fun τ ↦ (τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α))) :=
      funext fun τ ↦ by
        simp only [slope_def_module, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rwa [hslope] at h
  have hdiff_U (α : Fin M) : Tendsto (fun τ ↦
      toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α)))
      (𝓝[s_t \ {t}] t) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun τ ↦ toZeroAtInftyCLM hr' (inclusion hrs (U τ α)))
        (s_t \ {t}) t :=
      (toZeroAtInftyCLM hr').continuous.continuousWithinAt.comp
        ((hU α).continuousWithinAt.mono Set.sdiff_subset) (Set.mapsTo_univ _ _)
    simpa only [Function.comp_apply, sub_self] using
      hcont.tendsto.sub (tendsto_const_nhds (x := toZeroAtInftyCLM hr' (inclusion hrs (U t α))))
  have hlim_sum : Tendsto (fun τ ↦
      L2 * Ceq ^ 2 *
        (∑ α : Fin M, ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α)))‖) *
        (∑ α : Fin M, ‖toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α))‖) +
      L1 * Ceq *
        (∑ α : Fin M, ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α))) - toZeroAtInftyCLM hr' (V α)‖))
      (𝓝[s_t \ {t}] t) (𝓝 0) := by
    have h1 : Tendsto (fun τ ↦ ∑ α : Fin M, ‖(τ - t)⁻¹ •
        (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α)))‖)
        (𝓝[s_t \ {t}] t) (𝓝 (∑ α : Fin M, ‖toZeroAtInftyCLM hr' (V α)‖)) :=
      tendsto_sum_fin fun α ↦ (hslope_U α).norm
    have h2 : Tendsto (fun τ ↦ ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α))‖) (𝓝[s_t \ {t}] t) (𝓝 0) := by
      simpa using tendsto_sum_fin fun α ↦ (hdiff_U α).norm
    have h3 : Tendsto (fun τ ↦ ∑ α : Fin M, ‖(τ - t)⁻¹ •
        (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α))) - toZeroAtInftyCLM hr' (V α)‖)
        (𝓝[s_t \ {t}] t) (𝓝 0) := by
      simpa using tendsto_sum_fin fun α ↦
        ((hslope_U α).sub (tendsto_const_nhds (x := toZeroAtInftyCLM hr' (V α)))).norm
    simpa using (((h1.const_mul (L2 * Ceq ^ 2)).mul h2).add (h3.const_mul (L1 * Ceq)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim_sum
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine norm_zeroAtInfty_le (by positivity) fun x ↦ ?_
  let b : kmStateSpace M := kmStateEquiv M fun α ↦ toZeroAtInftyCLM hr (U τ α) x
  have hba : b - a x = kmStateEquiv M fun α ↦
      (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α))) x := by
    rw [← map_sub]; congr 1; ext α
    simp [toZeroAtInftyCLM_inclusion hr' hrs]
  have hba_le : ‖b - a x‖ ≤ Ceq * ∑ α : Fin M, ‖toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
      toZeroAtInftyCLM hr' (inclusion hrs (U t α))‖ := by
    rw [hba]
    refine ((kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact fun α ↦ (norm_zeroAtInfty_apply_le _ x).trans
      (Finset.single_le_sum (f := fun β ↦ ‖toZeroAtInftyCLM hr' (inclusion hrs (U τ β)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t β))‖) (fun β _ ↦ norm_nonneg _)
        (Finset.mem_univ α))
  have hsl_ba : (τ - t)⁻¹ • (b - a x) = kmStateEquiv M fun α ↦
      ((τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α)))) x := by
    rw [hba, ← map_smul]; rfl
  have hsl_ba_le : ‖(τ - t)⁻¹ • (b - a x)‖ ≤ Ceq * ∑ α : Fin M,
      ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α)))‖ := by
    rw [hsl_ba]
    refine ((kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact fun α ↦ (norm_zeroAtInfty_apply_le _ x).trans
      (Finset.single_le_sum (f := fun β ↦ ‖(τ - t)⁻¹ •
        (toZeroAtInftyCLM hr' (inclusion hrs (U τ β)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t β)))‖) (fun β _ ↦ norm_nonneg _)
        (Finset.mem_univ α))
  have hdiff_v : ‖(τ - t)⁻¹ • (b - a x) - v x‖ ≤ Ceq * ∑ α : Fin M,
      ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α))) - toZeroAtInftyCLM hr' (V α)‖ := by
    have heq_sub : (τ - t)⁻¹ • (b - a x) - v x = kmStateEquiv M fun α ↦
        ((τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α))) - toZeroAtInftyCLM hr' (V α)) x := by
      rw [hsl_ba]; change kmStateEquiv M _ - kmStateEquiv M _ = _; rw [← map_sub]; rfl
    rw [heq_sub]
    refine ((kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact fun α ↦ (norm_zeroAtInfty_apply_le _ x).trans
      (Finset.single_le_sum (f := fun β ↦ ‖(τ - t)⁻¹ •
        (toZeroAtInftyCLM hr' (inclusion hrs (U τ β)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t β))) - toZeroAtInftyCLM hr' (V β)‖)
        (fun β _ ↦ norm_nonneg _) (Finset.mem_univ α))
  have hval : (slope (fun τ ↦ toZeroAtInftyCLM hr (besselCompS hr G (U τ))) t τ - dG) x =
      (τ - t)⁻¹ • (G b - G (a x) - fderiv ℝ (G : kmStateSpace M → ℂ) (a x) (b - a x)) +
      fderiv ℝ (G : kmStateSpace M → ℂ) (a x) ((τ - t)⁻¹ • (b - a x) - v x) := by
    simp only [slope_def_module, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      toZeroAtInftyCLM_besselCompS_apply hr hG0, dG, dG_fun, map_sub, map_smul, smul_sub, b, a, v]
    abel
  rw [hval]
  have ht1 : ‖(τ - t)⁻¹ • (G b - G (a x) - fderiv ℝ (G : kmStateSpace M → ℂ) (a x) (b - a x))‖ ≤
      L2 * Ceq ^ 2 *
        (∑ α : Fin M, ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α)))‖) *
        (∑ α : Fin M, ‖toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
          toZeroAtInftyCLM hr' (inclusion hrs (U t α))‖) := by
    have htay := norm_schwartz_taylor_sub_le G (a x) b
    have hsm : ‖(τ - t)⁻¹ • (b - a x)‖ = |(τ - t)⁻¹| * ‖b - a x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    calc ‖(τ - t)⁻¹ • (G b - G (a x) - fderiv ℝ (G : kmStateSpace M → ℂ) (a x) (b - a x))‖
        = |(τ - t)⁻¹| * ‖G b - G (a x) - fderiv ℝ (G : kmStateSpace M → ℂ) (a x) (b - a x)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |(τ - t)⁻¹| * (L2 * ‖b - a x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htay (abs_nonneg _)
      _ = L2 * (|(τ - t)⁻¹| * ‖b - a x‖) * ‖b - a x‖ := by ring
      _ = L2 * ‖(τ - t)⁻¹ • (b - a x)‖ * ‖b - a x‖ := by rw [hsm]
      _ ≤ L2 * (Ceq * ∑ α, ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
            toZeroAtInftyCLM hr' (inclusion hrs (U t α)))‖) *
          (Ceq * ∑ α, ‖toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
            toZeroAtInftyCLM hr' (inclusion hrs (U t α))‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsl_ba_le (apply_nonneg _ _)) hba_le
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have ht2 : ‖fderiv ℝ (G : kmStateSpace M → ℂ) (a x) ((τ - t)⁻¹ • (b - a x) - v x)‖ ≤
      L1 * Ceq * ∑ α : Fin M, ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
        toZeroAtInftyCLM hr' (inclusion hrs (U t α))) - toZeroAtInftyCLM hr' (V α)‖ := by
    have hfd : ‖fderiv ℝ (G : kmStateSpace M → ℂ) (a x)‖ ≤ L1 := by
      simpa [norm_iteratedFDeriv_one, L1] using SchwartzMap.le_seminorm ℝ 0 1 G (a x)
    calc ‖fderiv ℝ (G : kmStateSpace M → ℂ) (a x) ((τ - t)⁻¹ • (b - a x) - v x)‖
        ≤ ‖fderiv ℝ (G : kmStateSpace M → ℂ) (a x)‖ * ‖(τ - t)⁻¹ • (b - a x) - v x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L1 * (Ceq * ∑ α, ‖(τ - t)⁻¹ • (toZeroAtInftyCLM hr' (inclusion hrs (U τ α)) -
            toZeroAtInftyCLM hr' (inclusion hrs (U t α))) - toZeroAtInftyCLM hr' (V α)‖) :=
          mul_le_mul hfd hdiff_v (norm_nonneg _) (apply_nonneg _ _)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

/-- Product rule for `c0MulLp` along `s_t` at `t`. -/
private lemma hasDerivWithinAt_c0MulLp {d : ℕ} {s_t : Set ℝ} {t : ℝ}
    {f : ℝ → C₀(CoordinateSpace d, ℂ)} {df : C₀(CoordinateSpace d, ℂ)}
    (hf : HasDerivWithinAt f df s_t t)
    {u : ℝ → Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    {du : Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    (hu : HasDerivWithinAt u du s_t t) :
    HasDerivWithinAt (fun τ ↦ c0MulLp (f τ) (u τ))
      (c0MulLp df (u t) + c0MulLp (f t) du) s_t t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf hu ⊢
  have hu_cont : Tendsto u (𝓝[s_t \ {t}] t) (𝓝 (u t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mpr hu).continuousWithinAt.mono Set.sdiff_subset
  have h1 : Tendsto (fun τ ↦ c0MulLp (slope f t τ) (u τ))
      (𝓝[s_t \ {t}] t) (𝓝 (c0MulLp df (u t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun τ ↦ ‖slope f t τ - df‖ * ‖u τ‖ + ‖df‖ * ‖u τ - u t‖)
      (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) ?_
    · calc ‖c0MulLp (slope f t τ) (u τ) - c0MulLp df (u t)‖
          = ‖c0MulLp (slope f t τ - df) (u τ) + c0MulLp df (u τ - u t)‖ := by
            congr 1; simp [map_sub]
        _ ≤ ‖c0MulLp (slope f t τ - df) (u τ)‖ + ‖c0MulLp df (u τ - u t)‖ := norm_add_le _ _
        _ ≤ ‖slope f t τ - df‖ * ‖u τ‖ + ‖df‖ * ‖u τ - u t‖ :=
            add_le_add (norm_c0MulLp_le _ _) (norm_c0MulLp_le _ _)
    · have hsf := tendsto_iff_norm_sub_tendsto_zero.mp hf
      have hsu := tendsto_iff_norm_sub_tendsto_zero.mp hu_cont
      simpa using (hsf.mul hu_cont.norm).add (tendsto_const_nhds.mul hsu)
  have h2 : Tendsto (fun τ ↦ c0MulLp (f t) (slope u t τ))
      (𝓝[s_t \ {t}] t) (𝓝 (c0MulLp (f t) du)) :=
    ((c0MulLp (f t)).continuous.tendsto du).comp hu
  have heq : slope (fun τ ↦ c0MulLp (f τ) (u τ)) t =
      fun τ ↦ c0MulLp (slope f t τ) (u τ) + c0MulLp (f t) (slope u t τ) := by
    funext τ
    simp only [slope_def_module]
    ext1
    filter_upwards [Lp.coeFn_smul (τ - t)⁻¹ (c0MulLp (f τ) (u τ) - c0MulLp (f t) (u t)),
      Lp.coeFn_sub (c0MulLp (f τ) (u τ)) (c0MulLp (f t) (u t)),
      coeFn_c0MulLp (f τ) (u τ), coeFn_c0MulLp (f t) (u t),
      Lp.coeFn_add (c0MulLp ((τ - t)⁻¹ • (f τ - f t)) (u τ))
        (c0MulLp (f t) ((τ - t)⁻¹ • (u τ - u t))),
      coeFn_c0MulLp ((τ - t)⁻¹ • (f τ - f t)) (u τ),
      coeFn_c0MulLp (f t) ((τ - t)⁻¹ • (u τ - u t)),
      Lp.coeFn_smul (τ - t)⁻¹ (u τ - u t), Lp.coeFn_sub (u τ) (u t)] with
      x h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      FunLike.coe_smul, FunLike.coe_sub, Complex.real_smul]
    ring
  rw [heq]
  exact h1.add h2

/-- Product rule for `τ ↦ (⟪u τ, v τ⟫_ℂ).re` along `s_t` at `t`. -/
private lemma hasDerivWithinAt_re_inner_lp {d : ℕ} {s_t : Set ℝ} {t : ℝ}
    {u : ℝ → Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    {du : Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    (hu : HasDerivWithinAt u du s_t t)
    {v : ℝ → Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    {dv : Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    (hv : HasDerivWithinAt v dv s_t t) :
    HasDerivWithinAt (fun τ ↦ (⟪u τ, v τ⟫_ℂ).re)
      ((⟪du, v t⟫_ℂ).re + (⟪u t, dv⟫_ℂ).re) s_t t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hu hv ⊢
  have hv_cont : Tendsto v (𝓝[s_t \ {t}] t) (𝓝 (v t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mpr hv).continuousWithinAt.mono Set.sdiff_subset
  have h1 : Tendsto (fun τ ↦ (⟪slope u t τ, v τ⟫_ℂ).re)
      (𝓝[s_t \ {t}] t) (𝓝 (⟪du, v t⟫_ℂ).re) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun τ ↦ ‖slope u t τ - du‖ * ‖v τ‖ + ‖du‖ * ‖v τ - v t‖)
      (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) ?_
    · rw [Real.norm_eq_abs, ← Complex.sub_re]
      calc |(⟪slope u t τ, v τ⟫_ℂ - ⟪du, v t⟫_ℂ).re|
          ≤ ‖⟪slope u t τ, v τ⟫_ℂ - ⟪du, v t⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ = ‖⟪slope u t τ - du, v τ⟫_ℂ + ⟪du, v τ - v t⟫_ℂ‖ := by
            congr 1; simp [inner_sub_left, inner_sub_right]
        _ ≤ ‖⟪slope u t τ - du, v τ⟫_ℂ‖ + ‖⟪du, v τ - v t⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖slope u t τ - du‖ * ‖v τ‖ + ‖du‖ * ‖v τ - v t‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    · have hsu := tendsto_iff_norm_sub_tendsto_zero.mp hu
      have hsv := tendsto_iff_norm_sub_tendsto_zero.mp hv_cont
      simpa using (hsu.mul hv_cont.norm).add (tendsto_const_nhds.mul hsv)
  have h2 : Tendsto (fun τ ↦ (⟪u t, slope v t τ⟫_ℂ).re)
      (𝓝[s_t \ {t}] t) (𝓝 (⟪u t, dv⟫_ℂ).re) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun τ ↦ ‖u t‖ * ‖slope v t τ - dv‖)
      (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) ?_
    · rw [Real.norm_eq_abs, ← Complex.sub_re, ← inner_sub_right]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    · simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  have heq : slope (fun τ ↦ (⟪u τ, v τ⟫_ℂ).re) t =
      fun τ ↦ (⟪slope u t τ, v τ⟫_ℂ).re + (⟪u t, slope v t τ⟫_ℂ).re := by
    funext τ
    simp only [slope_def_module, smul_eq_mul]
    rw [← algebraMap_smul ℂ (τ - t)⁻¹, ← algebraMap_smul ℂ (τ - t)⁻¹,
      inner_smul_left, inner_smul_right, Complex.coe_algebraMap, Complex.conj_ofReal]
    simp only [inner_sub_left, inner_sub_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
    ring
  rw [heq]
  exact h1.add h2

/-- Constant complex scalar multiplication rule along `s_t` at `t`. -/
private lemma hasDerivWithinAt_const_csmul_lp {d : ℕ} {s_t : Set ℝ} {t : ℝ} (c : ℂ)
    {u : ℝ → Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    {du : Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    (hu : HasDerivWithinAt u du s_t t) :
    HasDerivWithinAt (fun τ ↦ c • u τ) (c • du) s_t t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hu ⊢
  have heq : slope (fun τ ↦ c • u τ) t = fun τ ↦ c • slope u t τ := by
    funext τ
    simp only [slope_def_module]
    rw [← smul_sub, ← algebraMap_smul ℂ (τ - t)⁻¹, ← algebraMap_smul ℂ (τ - t)⁻¹,
      smul_comm]
  rw [heq]
  exact (continuous_const_smul c |>.tendsto du).comp hu

/-- Time differentiation of `kmWeightedEnergy Ac (B τ) (u τ)` along `s_t` at `t`. -/
theorem hasDerivWithinAt_kmWeightedEnergy (Ac : Matrix (Fin M) (Fin M) ℂ)
    {s_t : Set ℝ} {t : ℝ}
    {B : ℝ → Fin M → Fin M → C₀(CoordinateSpace d, ℂ)}
    {dB : Fin M → Fin M → C₀(CoordinateSpace d, ℂ)}
    (hB : ∀ α β, HasDerivWithinAt (fun τ ↦ B τ α β) (dB α β) s_t t)
    (hHerm : ∀ x : CoordinateSpace d, (Matrix.of fun α β ↦ Ac α β + B t α β x).IsHermitian)
    {u : ℝ → Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    {du : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    (hu : ∀ α, HasDerivWithinAt (fun τ ↦ u τ α) (du α) s_t t) :
    HasDerivWithinAt (fun τ ↦ kmWeightedEnergy Ac (B τ) (u τ))
      ((∑ α : Fin M, ∑ β : Fin M, (⟪u t α, c0MulLp (dB α β) (u t β)⟫_ℂ).re) +
        2 * (∑ α : Fin M, (⟪u t α, kmMatMulLp Ac (B t) du α⟫_ℂ).re)) s_t t := by
  have hmat (α : Fin M) : HasDerivWithinAt (fun τ ↦ kmMatMulLp Ac (B τ) (u τ) α)
      (kmMatMulLp Ac (B t) du α + ∑ β : Fin M, c0MulLp (dB α β) (u t β)) s_t t := by
    have hterm (β : Fin M) : HasDerivWithinAt
        (fun τ ↦ Ac α β • u τ β + c0MulLp (B τ α β) (u τ β))
        ((Ac α β • du β + c0MulLp (B t α β) (du β)) + c0MulLp (dB α β) (u t β)) s_t t := by
      have h1 := hasDerivWithinAt_const_csmul_lp (Ac α β) (hu β)
      have h2 := hasDerivWithinAt_c0MulLp (hB α β) (hu β)
      have hsum12 := h1.add h2
      have hval12 : Ac α β • du β + (c0MulLp (dB α β) (u t β) + c0MulLp (B t α β) (du β)) =
          (Ac α β • du β + c0MulLp (B t α β) (du β)) + c0MulLp (dB α β) (u t β) := by abel
      rwa [hval12] at hsum12
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun β _ ↦ hterm β
    have hval : ∑ β : Fin M,
          (Ac α β • du β + c0MulLp (B t α β) (du β) + c0MulLp (dB α β) (u t β)) =
        kmMatMulLp Ac (B t) du α + ∑ β : Fin M, c0MulLp (dB α β) (u t β) := by
      simp [kmMatMulLp_apply, Finset.sum_add_distrib]
    exact hsum.congr_deriv hval
  have hcomp (α : Fin M) : HasDerivWithinAt (fun τ ↦ (⟪u τ α, kmMatMulLp Ac (B τ) (u τ) α⟫_ℂ).re)
      ((⟪du α, kmMatMulLp Ac (B t) (u t) α⟫_ℂ).re +
        (⟪u t α, kmMatMulLp Ac (B t) du α⟫_ℂ).re +
        ∑ β : Fin M, (⟪u t α, c0MulLp (dB α β) (u t β)⟫_ℂ).re) s_t t := by
    have hin := hasDerivWithinAt_re_inner_lp (hu α) (hmat α)
    refine hin.congr_deriv ?_
    simp only [inner_add_right, inner_sum, Complex.add_re, Complex.re_sum]
    ring
  have htot := HasDerivWithinAt.fun_sum (u := Finset.univ) fun α _ ↦ hcomp α
  have hsymm := kmWeightedInner_symm Ac (B t) hHerm du (u t)
  refine htot.congr_deriv ?_
  simp only [Finset.sum_add_distrib]
  linarith

/-- Scalar Gronwall helper from `HasDerivWithinAt` on `Set.Icc a b`. -/
theorem gronwall_of_hasDerivWithinAt {f : ℝ → ℝ} {δ K ε a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (ha : f a ≤ δ)
    (hd : ∀ x ∈ Set.Ico a b, ∃ d : ℝ, HasDerivWithinAt f d (Set.Icc a b) x ∧ d ≤ K * f x + ε) :
    ∀ x ∈ Set.Icc a b, f x ≤ gronwallBound δ K ε (x - a) := by
  let f' : ℝ → ℝ := fun x ↦ if h : x ∈ Set.Ico a b then (hd x h).choose else 0
  refine le_gronwallBound_of_liminf_deriv_right_le (f' := f') hf ?_ ha ?_
  · intro x hx r hr
    have hspec := (hd x hx).choose_spec
    have hfx : f' x = (hd x hx).choose := by simp only [f', hx, ↓reduceDIte]
    rw [hfx] at hr
    have hmem : Set.Icc a b ∈ 𝓝[>] x :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2) fun z hz ↦ ⟨hx.1.trans hz.1.le, hz.2.le⟩
    have hright : HasDerivWithinAt f (hd x hx).choose (Set.Ioi x) x :=
      hspec.1.mono_of_mem_nhdsWithin hmem
    rw [hasDerivWithinAt_iff_tendsto_slope] at hright
    have hev : ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r := by
      have hioi : Set.Ioi x \ {x} = Set.Ioi x :=
        Set.sdiff_singleton_eq_self fun h ↦ lt_irrefl x h
      rw [hioi] at hright
      have h1 := hright.eventually (Iio_mem_nhds hr)
      filter_upwards [h1] with z hz
      simpa [slope_def_field, div_eq_inv_mul] using hz
    exact hev.frequently
  · intro x hx
    simp only [f', hx, ↓reduceDIte]
    exact (hd x hx).choose_spec.2

end TimeDiffEnergy

end TauCeti
