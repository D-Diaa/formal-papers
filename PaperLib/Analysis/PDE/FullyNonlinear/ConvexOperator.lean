module

public import PaperLib.Analysis.PDE.FullyNonlinear.SpectralTrace
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity

import PaperLib.Analysis.PDE.FullyNonlinear.KrylovSafonov
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Convex Uniformly Elliptic Fully Nonlinear Operators and Linearization

Autonomous uniformly elliptic fully nonlinear operators `F : Matrix ι ι ℝ → ℝ`, the
Caffarelli–Cabré positive-semidefinite increment equivalence, level-set spectral trace
comparability, pure directional second derivatives `pureSecondDeriv`, symmetric difference quotient
limits, fourth-order Schwarz symmetry, and convexity linearization both without `C¹` regularity of
`F` (via `pucciMin`) and with differentiability of `F` (via `linearizedMatrix F M`).

## Main declarations

* `PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic` (`_def`, `_iff`, `.pos`, `.le`,
  `.upper_pos`, `.bounds`, `.lower_bound`, `.upper_bound`, `.mono`, `.add_const`, `.smul`,
  `.neg_neg`, `.mono_loewner`, `.continuousOn_symm`), `isUniformlyElliptic_iff_posSemidef`,
  `isUniformlyElliptic_trace`, `isUniformlyElliptic_pucciMax`, `isUniformlyElliptic_pucciMin`,
  `convexOn_univ_pucciMax`, `convexOn_symm_pucciMax`.
* `pucciMin_sub_nonpos_of_eq`, `pucciMax_sub_nonneg_of_eq`, `matrixPosPartTrace_le_of_eq`,
  `mul_matrixPosPartTrace_le_of_eq`, `matrixNegPartTrace_le_of_eq`,
  `mul_matrixNegPartTrace_le_of_eq`.
* `pureSecondDeriv` (`_def`, `_zero_dir`, `_neg_dir`, `_smul_dir`, `_add_const`, `_const_smul`,
  `_neg`, `_comp_add_smul`), `contDiffOn_pureSecondDeriv`, `tendsto_secondSymmDiffQuot`,
  `fderiv_fderiv_pureSecondDeriv_eq`, `tendsto_hessian_secondSymmDiffQuot`.
* `pucciMin_hessian_sum_pureSecondDeriv_nonpos`,
  `pucciMin_hessian_sum_pureSecondDeriv_nonpos_of_convexOn_univ`,
  `exists_uniformlyEllipticOn_sum_pureSecondDeriv_nonpos`.
* `linearizedMatrix` (`_def`, `_apply`, `_isSymm`), `fderiv_sub_le_sub_of_convexOn_symm`,
  `trace_linearizedMatrix_mul_eq_fderiv`, `linearizedMatrix_mem_pucciAdmissibleSet`,
  `uniformlyEllipticOn_linearizedMatrix`, `sum_linearizedMatrix_hessian_sum_pureSecondDeriv_nonpos`.
-/

public section

noncomputable section

namespace PaperLib.FullyNonlinearElliptic

open Filter Matrix Set TauCeti.PDE Unitary
open scoped MatrixOrder Topology

/-! ### Private spectral, calculus, and convexity helpers -/

section PrivateHelpers

private lemma convex_symm {ι : Type*} : Convex ℝ {M : Matrix ι ι ℝ | M.IsSymm} :=
  fun _ hM _ hN a b _ _ _ ↦ (hM.smul a).add (hN.smul b)

private lemma tendsto_sum_real {α κ : Type*} {l : Filter α} (s : Finset κ) {f : κ → α → ℝ}
    {a : κ → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (𝓝 (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert k s hk ih =>
    simpa [Finset.sum_insert hk] using (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_slope_add_smul_matrix {ι : Type*} {F : Matrix ι ι ℝ → ℝ}
    {M H : Matrix ι ι ℝ} (hd : DifferentiableAt ℝ F M) :
    Tendsto (fun t : ℝ ↦ (F (M + t • H) - F M) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ F M H)) := by
  let L : ℝ →L[ℝ] Matrix ι ι ℝ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H
  have hcont : Tendsto (fun t : ℝ ↦ M + t • H) (𝓝 (0 : ℝ)) (𝓝 M) := by
    have hc : ContinuousAt (fun t : ℝ ↦ M + t • H) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa using hc.tendsto
  have hbig : (fun t : ℝ ↦ M + t • H - M) =O[ℝ; 𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) := by
    rw [show (fun t : ℝ ↦ M + t • H - M) = L ∘ id from funext fun _ ↦ by simp [L]]
    exact L.isBigOTVS_comp
  have ho : (fun t : ℝ ↦ F (M + t • H) - F M - t * fderiv ℝ F M H) =o[ℝ; 𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t) :=
    ((hd.hasFDerivAt.isLittleOTVS.comp_tendsto hcont).trans_isBigOTVS hbig).congr'
      (Eventually.of_forall fun _ ↦ by simp [add_sub_cancel_left, map_smul]) EventuallyEq.rfl
  have hder : HasDerivAt (fun t : ℝ ↦ F (M + t • H)) (fderiv ℝ F M H) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa [zero_smul, add_zero, sub_zero, smul_eq_mul] using
      Asymptotics.isLittleOTVS_iff_isLittleO.mp ho
  simpa [slope_def_field, div_eq_inv_mul, zero_smul, add_zero] using
    hder.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht ↦ ne_of_gt ht))

private lemma fderiv_const_smul_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E → F) (x : E) :
    fderiv ℝ (fun y ↦ c • f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_smul hf c
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ c • f y) x := fun h ↦ hf <| by
        rw [show f = fun y ↦ c⁻¹ • (c • f y) from funext fun y ↦ (inv_smul_smul₀ hc _).symm]
        exact h.const_smul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

private lemma fderiv_comp_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x₀ y : E) {R : ℝ} (hR : R ≠ 0) :
    fderiv ℝ (fun z ↦ f (x₀ + R • z)) y = R • fderiv ℝ f (x₀ + R • y) := by
  set g : E → E := fun z ↦ x₀ + R • z
  by_cases hf : DifferentiableAt ℝ f (g y)
  · have hg : HasFDerivAt g (R • ContinuousLinearMap.id ℝ E) y := by
      simpa [g] using ((hasFDerivAt_id y).const_smul R).const_add x₀
    change fderiv ℝ (f ∘ g) y = R • fderiv ℝ f (x₀ + R • y)
    rw [(hf.hasFDerivAt.comp y hg).fderiv]; ext v; simp [g]
  · have hnd : ¬ DifferentiableAt ℝ (f ∘ g) y := fun h ↦ hf <| by
      set ginv : E → E := fun w ↦ R⁻¹ • (w - x₀)
      rw [show f = (f ∘ g) ∘ ginv from funext fun w ↦ by simp [g, ginv, smul_inv_smul₀ hR]]
      exact ((show ginv (g y) = y by simp [g, ginv, inv_smul_smul₀ hR]) ▸ h).comp (g y)
        ((differentiableAt_id.sub (differentiableAt_const x₀)).const_smul R⁻¹)
    rw [show (fun z ↦ f (x₀ + R • z)) = f ∘ g from rfl,
      fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hf, smul_zero]

private lemma tendsto_secondSymmDiffQuot_real {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    Tendsto (fun h : ℝ ↦ (g h - 2 * g 0 + g (-h)) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (deriv (deriv g) 0)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg.eventually (by simp))
  set s := Metric.ball (0 : ℝ) δ; have hs_open : IsOpen s := Metric.isOpen_ball
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hδ_pos
  have htay (t : ℝ) : taylorWithinEval g 2 s 0 t =
      g 0 + t * deriv g 0 + t ^ 2 / 2 * deriv (deriv g) 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, sub_zero, pow_zero, pow_one, smul_eq_mul, Nat.cast_one, inv_one,
      Nat.cast_mul, mul_one, one_mul, iteratedDerivWithin_of_isOpen hs_open h0s,
      iteratedDeriv_zero, iteratedDeriv_succ]; ring
  have hlim0 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * (g t - taylorWithinEval g 2 s 0 t))
      (𝓝 0) (𝓝 0) := by
    have h := taylor_tendsto (convex_ball 0 δ) h0s fun t ht ↦ (hδ ht).contDiffWithinAt
    rw [hs_open.nhdsWithin_eq h0s] at h; simpa [sub_zero, smul_eq_mul] using h
  have hadd : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * (g t - taylorWithinEval g 2 s 0 t) +
      ((-t) ^ 2)⁻¹ * (g (-t) - taylorWithinEval g 2 s 0 (-t))) (𝓝[≠] 0) (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
    simpa using (hlim0.add (hlim0.comp hneg)).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun h : ℝ ↦ (g h - 2 * g 0 + g (-h)) / h ^ 2 - deriv (deriv g) 0)
      (𝓝[≠] 0) (𝓝 0) := hadd.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [htay h, htay (-h)]; field_simp [hh]; ring
  simpa using hsum.add (tendsto_const_nhds (x := deriv (deriv g) 0))

private lemma diffAt_fderiv_of_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)

private lemma dirDeriv_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a b x : E) (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y a) x b = fderiv ℝ (fderiv ℝ f) x b a :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L b)
    (((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x hf.hasFDerivAt).fderiv)

private lemma contDiffAt_dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n + 1) f x) (a : E) :
    ContDiffAt ℝ n (fun y ↦ fderiv ℝ f y a) x :=
  (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contDiffAt.comp x (hf.fderiv_right le_rfl)

private lemma dirDeriv_swap_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y a) x b = fderiv ℝ (fun y ↦ fderiv ℝ f y b) x a := by
  rw [dirDeriv_eq_fderiv f a b x (diffAt_fderiv_of_c2 hf),
    dirDeriv_eq_fderiv f b a x (diffAt_fderiv_of_c2 hf)]
  exact hf.isSymmSndFDerivAt (by simp) b a

private lemma dirDeriv_swap_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z a) y b) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y a) :=
  (hf.eventually (by simp)).mono fun _ hy ↦ dirDeriv_swap_at hy a b

private lemma eventually_add_sub_smul_mem {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) (s : Finset κ) (σ : κ → E) :
    ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ s, x + h • σ j ∈ Ω ∧ x - h • σ j ∈ Ω := by
  refine s.eventually_all.mpr fun j _ ↦ ?_
  have h1 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), x + h • σ j ∈ Ω :=
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).preimage_mem_nhds
      (by simpa using hΩ.mem_nhds hx)
  have h2 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), x - h • σ j ∈ Ω :=
    (continuousAt_const.sub (continuousAt_id.smul continuousAt_const)).preimage_mem_nhds
      (by simpa using hΩ.mem_nhds hx)
  exact h1.and h2

private lemma sum_mul_fderiv_eq_trace_mul_hessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {ℓ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hsym : (spatialHessianMatrix (fun _ ↦ ℓ) 0 x).IsSymm) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ ℓ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (A * spatialHessianMatrix (fun _ ↦ ℓ) 0 x).trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    congr 1; rw [← spatialHessianMatrix_apply (fun _ ↦ ℓ) 0 x i j]; exact hsym.apply j i

end PrivateHelpers

/-! ### Autonomous uniformly elliptic operators -/

section UniformEllipticity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Autonomous `(λ, Λ)`-uniform ellipticity: `0 < λ ≤ Λ` and
`ℳ⁻_{λ,Λ}(M - N) ≤ F(M) - F(N) ≤ ℳ⁺_{λ,Λ}(M - N)` for all symmetric `M, N`. -/
def IsUniformlyElliptic (lam Lam : ℝ) (F : Matrix ι ι ℝ → ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ ∀ ⦃M N : Matrix ι ι ℝ⦄, M.IsSymm → N.IsSymm →
    pucciMin lam Lam (M - N) ≤ F M - F N ∧ F M - F N ≤ pucciMax lam Lam (M - N)

/-- Definitional unfolding of `PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic`. -/
theorem isUniformlyElliptic_def (lam Lam : ℝ) (F : Matrix ι ι ℝ → ℝ) :
    IsUniformlyElliptic lam Lam F =
      (0 < lam ∧ lam ≤ Lam ∧ ∀ ⦃M N : Matrix ι ι ℝ⦄, M.IsSymm → N.IsSymm →
        pucciMin lam Lam (M - N) ≤ F M - F N ∧ F M - F N ≤ pucciMax lam Lam (M - N)) := by
  rw [IsUniformlyElliptic]

/-- Characterization of `PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic`. -/
@[grind =] theorem isUniformlyElliptic_iff {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ} :
    IsUniformlyElliptic lam Lam F ↔
      0 < lam ∧ lam ≤ Lam ∧ ∀ ⦃M N : Matrix ι ι ℝ⦄, M.IsSymm → N.IsSymm →
        pucciMin lam Lam (M - N) ≤ F M - F N ∧ F M - F N ≤ pucciMax lam Lam (M - N) := by
  rw [isUniformlyElliptic_def]

namespace IsUniformlyElliptic

variable {lam Lam lam' Lam' : ℝ} {F : Matrix ι ι ℝ → ℝ}

/-- The lower ellipticity constant is strictly positive. -/
@[grind →] theorem pos (h : IsUniformlyElliptic lam Lam F) : 0 < lam := h.1

/-- The lower ellipticity constant is at most the upper ellipticity constant. -/
@[grind →] theorem le (h : IsUniformlyElliptic lam Lam F) : lam ≤ Lam := h.2.1

/-- The upper ellipticity constant is strictly positive. -/
theorem upper_pos (h : IsUniformlyElliptic lam Lam F) : 0 < Lam := h.pos.trans_le h.le

/-- Two-sided Pucci increment bounds for symmetric matrices `M, N`. -/
theorem bounds (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hN : N.IsSymm) :
    pucciMin lam Lam (M - N) ≤ F M - F N ∧ F M - F N ≤ pucciMax lam Lam (M - N) := h.2.2 hM hN

/-- Lower Pucci increment bound for symmetric matrices `M, N`. -/
theorem lower_bound (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hN : N.IsSymm) : pucciMin lam Lam (M - N) ≤ F M - F N := (h.bounds hM hN).1

/-- Upper Pucci increment bound for symmetric matrices `M, N`. -/
theorem upper_bound (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hN : N.IsSymm) : F M - F N ≤ pucciMax lam Lam (M - N) := (h.bounds hM hN).2

/-- Widening `[lam, Lam]` to `[lam', Lam']` preserves uniform ellipticity. -/
theorem mono (h : IsUniformlyElliptic lam Lam F) (hlam' : 0 < lam')
    (hlo : lam' ≤ lam) (hhi : Lam ≤ Lam') : IsUniformlyElliptic lam' Lam' F := by
  rw [isUniformlyElliptic_iff]
  refine ⟨hlam', hlo.trans (h.le.trans hhi), fun {M N} hM hN ↦ ?_⟩
  have hb := h.bounds hM hN
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub] at hb ⊢
  exact ⟨by nlinarith [matrixPosPartTrace_nonneg (M - N), matrixNegPartTrace_nonneg (M - N)],
    by nlinarith [matrixPosPartTrace_nonneg (M - N), matrixNegPartTrace_nonneg (M - N)]⟩

/-- Shifting `F` by an additive constant preserves uniform ellipticity. -/
theorem add_const (h : IsUniformlyElliptic lam Lam F) (c : ℝ) :
    IsUniformlyElliptic lam Lam (fun M ↦ F M + c) :=
  isUniformlyElliptic_iff.mpr
    ⟨h.pos, h.le, fun {_ _} hM hN ↦ by simpa [add_sub_add_right_eq_sub] using h.bounds hM hN⟩

/-- Scaling `F` by `c > 0` scales the ellipticity constants by `c`. -/
theorem smul (h : IsUniformlyElliptic lam Lam F) {c : ℝ} (hc : 0 < c) :
    IsUniformlyElliptic (c * lam) (c * Lam) (fun M ↦ c * F M) := by
  rw [isUniformlyElliptic_iff]
  refine ⟨mul_pos hc h.pos, mul_le_mul_of_nonneg_left h.le hc.le, fun {M N} hM hN ↦ ?_⟩
  have hb := h.bounds hM hN
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub] at hb ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- Dual reflection `M ↦ -F (-M)` preserves `(λ, Λ)`-uniform ellipticity. -/
theorem neg_neg (h : IsUniformlyElliptic lam Lam F) :
    IsUniformlyElliptic lam Lam (fun M ↦ -F (-M)) := by
  rw [isUniformlyElliptic_iff]; refine ⟨h.pos, h.le, fun {M N} hM hN ↦ ?_⟩
  have hb := h.bounds hN.neg hM.neg
  rw [show -N - -M = M - N by abel] at hb; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Uniformly elliptic operators are monotone in the Loewner order on symmetric matrices. -/
theorem mono_loewner (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hle : M ≤ N) : F M ≤ F N := by
  linarith [mul_trace_le_pucciMin_and_nonneg_of_nonneg h.pos.le h.le
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.le_iff.mp hle)), h.lower_bound hN hM]

/-- Uniformly elliptic operators are continuous on the subspace of symmetric matrices. -/
theorem continuousOn_symm (h : IsUniformlyElliptic lam Lam F) :
    ContinuousOn F {M : Matrix ι ι ℝ | M.IsSymm} := by
  intro M hM; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim {G : Matrix ι ι ℝ → ℝ} (hGc : Continuous G) (hG0 : G 0 = 0) :
      Tendsto (fun N : Matrix ι ι ℝ ↦ G (N - M)) (𝓝[{N | N.IsSymm}] M) (𝓝 0) := by
    have hc : Continuous fun N : Matrix ι ι ℝ ↦ G (N - M) :=
      hGc.comp (continuous_id.sub continuous_const)
    simpa [sub_self, hG0] using (hc.continuousAt (x := M).tendsto).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ <| by
    simpa using (hlim (continuous_pucciMin lam Lam) (pucciMin_zero lam Lam)).neg.max
      (hlim (continuous_pucciMax lam Lam) (pucciMax_zero lam Lam))
  filter_upwards [self_mem_nhdsWithin] with N hN
  obtain ⟨hb1, hb2⟩ := h.bounds hN hM; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [le_max_left (-pucciMin lam Lam (N - M)) (pucciMax lam Lam (N - M))],
    hb2.trans (le_max_right _ _)⟩

end IsUniformlyElliptic

/-- Caffarelli–Cabré equivalence: autonomous `(λ, Λ)`-uniform ellipticity is equivalent to
`0 < λ ≤ Λ` and `λ · tr(P) ≤ F(M + P) - F(M) ≤ Λ · tr(P)` for symmetric `M` and PSD `P`. -/
theorem isUniformlyElliptic_iff_posSemidef {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ} :
    IsUniformlyElliptic lam Lam F ↔
      0 < lam ∧ lam ≤ Lam ∧ ∀ ⦃M P : Matrix ι ι ℝ⦄, M.IsSymm → P.PosSemidef →
        lam * P.trace ≤ F (M + P) - F M ∧ F (M + P) - F M ≤ Lam * P.trace := by
  rw [isUniformlyElliptic_iff]; constructor
  · rintro ⟨hlam, hle, hb⟩; refine ⟨hlam, hle, fun {M P} hM hP ↦ ?_⟩
    have h1 := hb (hM.add (isHermitian_iff_isSymm.mp hP.isHermitian)) hM
    rwa [add_sub_cancel_left, pucciMin_eq_mul_matrixPosPartTrace_sub,
      pucciMax_eq_mul_matrixPosPartTrace_sub, matrixPosPartTrace_eq_trace_of_posSemidef hP,
      matrixNegPartTrace_eq_zero_of_posSemidef hP, mul_zero, mul_zero, sub_zero, sub_zero] at h1
  · rintro ⟨hlam, hle, hb⟩; refine ⟨hlam, hle, fun {M N} hM hN ↦ ?_⟩
    set D := M - N; set hD := isHermitian_coefficientSymmetricPart D
    set U : Matrix ι ι ℝ := (hD.eigenvectorUnitary : Matrix ι ι ℝ)
    set dp : ι → ℝ := fun k ↦ max (hD.eigenvalues k) 0
    set dm : ι → ℝ := fun k ↦ max (-hD.eigenvalues k) 0
    set Dp := U * diagonal dp * Uᵀ; set Dm := U * diagonal dm * Uᵀ
    have hpsd (d : ι → ℝ) (hd : ∀ k, 0 ≤ d k) : (U * diagonal d * Uᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (PosSemidef.diagonal hd).mul_mul_conjTranspose_same U
    have htr (d : ι → ℝ) : (U * diagonal d * Uᵀ).trace = ∑ k, d k := by
      have hU : Uᵀ * U = 1 := by
        simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hD.eigenvectorUnitary
      rw [trace_mul_cycle, hU, one_mul, trace_diagonal]
    have hspec : coefficientSymmetricPart D = U * diagonal hD.eigenvalues * Uᵀ := by
      simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose] using hD.spectral_theorem
    have hdiff : Dp - Dm = D := by
      calc Dp - Dm = U * (diagonal dp - diagonal dm) * Uᵀ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * diagonal hD.eigenvalues * Uᵀ := by
              congr 2; ext i j; by_cases hij : i = j
              · subst hij; simp [dp, dm]
              · simp [hij]
        _ = D := hspec.symm.trans (coefficientSymmetricPart_eq_self_of_isSymm (hM.sub hN))
    have heq_mat : N + Dp = M + Dm := by
      rw [show N + Dp = N + (Dp - Dm) + Dm by abel, hdiff]; simp only [D]; abel
    obtain ⟨hp_lo, hp_hi⟩ := hb hN (hpsd dp fun _ ↦ le_max_right _ _)
    obtain ⟨hm_lo, hm_hi⟩ := hb hM (hpsd dm fun _ ↦ le_max_right _ _)
    rw [heq_mat, htr dp, ← matrixPosPartTrace_def D] at hp_lo hp_hi
    rw [htr dm, ← matrixNegPartTrace_def D] at hm_lo hm_hi
    rw [pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub]
    exact ⟨by linarith, by linarith⟩

/-- The matrix trace is `(λ, Λ)`-uniformly elliptic whenever `0 < λ ≤ 1 ≤ Λ`. -/
theorem isUniformlyElliptic_trace {lam Lam : ℝ} (hlam : 0 < lam) (hlo : lam ≤ 1) (hhi : 1 ≤ Lam) :
    IsUniformlyElliptic lam Lam (Matrix.trace (n := ι) (R := ℝ)) := by
  rw [isUniformlyElliptic_iff]; refine ⟨hlam, hlo.trans hhi, fun {M N} _ _ ↦ ?_⟩
  rw [← trace_sub, trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace,
    pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub]
  exact ⟨by nlinarith [matrixPosPartTrace_nonneg (M - N), matrixNegPartTrace_nonneg (M - N)],
    by nlinarith [matrixPosPartTrace_nonneg (M - N), matrixNegPartTrace_nonneg (M - N)]⟩

/-- Pucci's maximal operator `pucciMax lam Lam` is `(λ, Λ)`-uniformly elliptic for `0 < λ ≤ Λ`. -/
theorem isUniformlyElliptic_pucciMax {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    IsUniformlyElliptic lam Lam (pucciMax (ι := ι) lam Lam) :=
  isUniformlyElliptic_iff.mpr ⟨hlam, hle, fun {_ _} _ _ ↦
    ⟨pucciMin_sub_le_pucciMax_sub_pucciMax hle _ _,
      pucciMax_sub_pucciMax_le_pucciMax_sub hle _ _⟩⟩

/-- Pucci's minimal operator `pucciMin lam Lam` is `(λ, Λ)`-uniformly elliptic for `0 < λ ≤ Λ`. -/
theorem isUniformlyElliptic_pucciMin {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    IsUniformlyElliptic lam Lam (pucciMin (ι := ι) lam Lam) :=
  isUniformlyElliptic_iff.mpr ⟨hlam, hle, fun {_ _} _ _ ↦
    ⟨pucciMin_sub_le_pucciMin_sub_pucciMin hle _ _,
      pucciMin_sub_pucciMin_le_pucciMax_sub hle _ _⟩⟩

/-- Pucci's maximal operator `pucciMax lam Lam` is convex on `Set.univ` whenever `lam ≤ Lam`. -/
theorem convexOn_univ_pucciMax {lam Lam : ℝ} (hle : lam ≤ Lam) :
    ConvexOn ℝ Set.univ (pucciMax (ι := ι) lam Lam) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ (pucciMax_add_le hle _ _).trans_eq (by
    rw [pucciMax_smul_of_nonneg hle ha, pucciMax_smul_of_nonneg hle hb]; simp [smul_eq_mul])⟩

/-- Pucci's maximal operator `pucciMax lam Lam` is convex on symmetric matrices when `lam ≤ Lam`. -/
theorem convexOn_symm_pucciMax {lam Lam : ℝ} (hle : lam ≤ Lam) :
    ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} (pucciMax (ι := ι) lam Lam) :=
  (convexOn_univ_pucciMax hle).subset (subset_univ _) convex_symm

end UniformEllipticity

/-! ### Level-set spectral trace comparability -/

section LevelSetComparability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ} {M₁ M₂ : Matrix ι ι ℝ}

/-- On any level set `F M₁ = F M₂` of a uniformly elliptic operator, `ℳ⁻(M₂ - M₁) ≤ 0`. -/
theorem pucciMin_sub_nonpos_of_eq (hF : IsUniformlyElliptic lam Lam F) (hM₁ : M₁.IsSymm)
    (hM₂ : M₂.IsSymm) (heq : F M₁ = F M₂) : pucciMin lam Lam (M₂ - M₁) ≤ 0 := by
  linarith [hF.lower_bound hM₂ hM₁]

/-- On any level set `F M₁ = F M₂` of a uniformly elliptic operator, `0 ≤ ℳ⁺(M₂ - M₁)`. -/
theorem pucciMax_sub_nonneg_of_eq (hF : IsUniformlyElliptic lam Lam F) (hM₁ : M₁.IsSymm)
    (hM₂ : M₂.IsSymm) (heq : F M₁ = F M₂) : 0 ≤ pucciMax lam Lam (M₂ - M₁) := by
  linarith [hF.upper_bound hM₂ hM₁]

/-- Level-set spectral trace comparability: `tr⁺(M₂ - M₁) ≤ (Λ / λ) · tr⁻(M₂ - M₁)`. -/
theorem matrixPosPartTrace_le_of_eq (hF : IsUniformlyElliptic lam Lam F) (hM₁ : M₁.IsSymm)
    (hM₂ : M₂.IsSymm) (heq : F M₁ = F M₂) :
    matrixPosPartTrace (M₂ - M₁) ≤ (Lam / lam) * matrixNegPartTrace (M₂ - M₁) :=
  matrixPosPartTrace_le_of_pucciMin_nonpos hF.pos (pucciMin_sub_nonpos_of_eq hF hM₁ hM₂ heq)

/-- Level-set spectral trace comparability: `(λ / Λ) · tr⁺(M₂ - M₁) ≤ tr⁻(M₂ - M₁)`. -/
theorem mul_matrixPosPartTrace_le_of_eq (hF : IsUniformlyElliptic lam Lam F) (hM₁ : M₁.IsSymm)
    (hM₂ : M₂.IsSymm) (heq : F M₁ = F M₂) :
    (lam / Lam) * matrixPosPartTrace (M₂ - M₁) ≤ matrixNegPartTrace (M₂ - M₁) :=
  mul_matrixPosPartTrace_le_of_pucciMin_nonpos hF.upper_pos
    (pucciMin_sub_nonpos_of_eq hF hM₁ hM₂ heq)

/-- Level-set spectral trace comparability: `tr⁻(M₂ - M₁) ≤ (Λ / λ) · tr⁺(M₂ - M₁)`. -/
theorem matrixNegPartTrace_le_of_eq (hF : IsUniformlyElliptic lam Lam F) (hM₁ : M₁.IsSymm)
    (hM₂ : M₂.IsSymm) (heq : F M₁ = F M₂) :
    matrixNegPartTrace (M₂ - M₁) ≤ (Lam / lam) * matrixPosPartTrace (M₂ - M₁) :=
  matrixNegPartTrace_le_of_pucciMax_nonneg hF.pos (pucciMax_sub_nonneg_of_eq hF hM₁ hM₂ heq)

/-- Level-set spectral trace comparability: `(λ / Λ) · tr⁻(M₂ - M₁) ≤ tr⁺(M₂ - M₁)`. -/
theorem mul_matrixNegPartTrace_le_of_eq (hF : IsUniformlyElliptic lam Lam F) (hM₁ : M₁.IsSymm)
    (hM₂ : M₂.IsSymm) (heq : F M₁ = F M₂) :
    (lam / Lam) * matrixNegPartTrace (M₂ - M₁) ≤ matrixPosPartTrace (M₂ - M₁) :=
  mul_matrixNegPartTrace_le_of_pucciMax_nonneg hF.upper_pos
    (pucciMax_sub_nonneg_of_eq hF hM₁ hM₂ heq)

end LevelSetComparability

/-! ### Pure directional second derivatives and symmetric difference quotients -/

section PureSecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure directional second derivative `u_{σσ}(x) := D²u(x)(σ, σ)`. -/
def pureSecondDeriv (u : E → ℝ) (σ : E) (x : E) : ℝ := fderiv ℝ (fderiv ℝ u) x σ σ

/-- Definitional unfolding of `PaperLib.FullyNonlinearElliptic.pureSecondDeriv`. -/
theorem pureSecondDeriv_def (u : E → ℝ) (σ : E) (x : E) :
    pureSecondDeriv u σ x = fderiv ℝ (fderiv ℝ u) x σ σ := by rw [pureSecondDeriv]

/-- Evaluating `pureSecondDeriv` in the zero direction gives `0`. -/
@[simp, grind =] theorem pureSecondDeriv_zero_dir (u : E → ℝ) (x : E) :
    pureSecondDeriv u 0 x = 0 := by rw [pureSecondDeriv_def]; simp

/-- Negating the direction leaves `pureSecondDeriv` unchanged. -/
@[simp, grind =] theorem pureSecondDeriv_neg_dir (u : E → ℝ) (σ x : E) :
    pureSecondDeriv u (-σ) x = pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def]; simp

/-- Scaling the direction by `c` scales `pureSecondDeriv` by `c²`. -/
theorem pureSecondDeriv_smul_dir (u : E → ℝ) (c : ℝ) (σ x : E) :
    pureSecondDeriv u (c • σ) x = c ^ 2 * pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def]; simp only [map_smul, smul_apply, smul_eq_mul]; ring

/-- Adding a constant to `u` leaves `pureSecondDeriv` unchanged. -/
@[simp] theorem pureSecondDeriv_add_const (u : E → ℝ) (c : ℝ) (σ x : E) :
    pureSecondDeriv (fun y ↦ u y + c) σ x = pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def,
    show fderiv ℝ (fun y ↦ u y + c) = fderiv ℝ u from funext fun _ ↦ fderiv_add_const c]

/-- Scaling `u` by `c` scales `pureSecondDeriv` by `c`. -/
theorem pureSecondDeriv_const_smul (u : E → ℝ) (c : ℝ) (σ x : E) :
    pureSecondDeriv (fun y ↦ c * u y) σ x = c * pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def,
    show fderiv ℝ (fun y ↦ c * u y) = fun y ↦ c • fderiv ℝ u y from
      funext fun y ↦ fderiv_const_smul_fun c u y, fderiv_const_smul_fun]; simp [smul_eq_mul]

/-- Negating `u` negates `pureSecondDeriv`. -/
@[simp] theorem pureSecondDeriv_neg (u : E → ℝ) (σ x : E) :
    pureSecondDeriv (fun y ↦ -u y) σ x = -pureSecondDeriv u σ x := by
  simpa using pureSecondDeriv_const_smul u (-1) σ x

/-- Translation and scaling rule for `pureSecondDeriv`, unconditional in `u` and `R`. -/
theorem pureSecondDeriv_comp_add_smul (u : E → ℝ) (x₀ σ y : E) (R : ℝ) :
    pureSecondDeriv (fun z ↦ u (x₀ + R • z)) σ y = R ^ 2 * pureSecondDeriv u σ (x₀ + R • y) := by
  by_cases hR : R = 0
  · subst hR
    rw [pureSecondDeriv_def, show (fun z : E ↦ u (x₀ + (0 : ℝ) • z)) = fun _ ↦ u x₀ by ext; simp,
      show fderiv ℝ (fun _ : E ↦ u x₀) = fun _ ↦ 0 by ext; simp]; simp
  · rw [pureSecondDeriv_def, pureSecondDeriv_def,
      show fderiv ℝ (fun z ↦ u (x₀ + R • z)) = fun z ↦ R • fderiv ℝ u (x₀ + R • z) from
        funext fun z ↦ fderiv_comp_add_smul u x₀ z hR,
      fderiv_const_smul_fun, fderiv_comp_add_smul (fderiv ℝ u) x₀ y hR]
    simp [smul_eq_mul]; ring

/-- If `u` is `C^{n+2}` on an open set `Ω`, then `pureSecondDeriv u σ` is `C^n` on `Ω`. -/
theorem contDiffOn_pureSecondDeriv {n : WithTop ℕ∞} {u : E → ℝ} {Ω : Set E}
    (hu : ContDiffOn ℝ (n + 2) u Ω) (hΩ : IsOpen Ω) (σ : E) :
    ContDiffOn ℝ n (pureSecondDeriv u σ) Ω := by
  have h2 : ContDiffOn ℝ n (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu.fderiv_of_isOpen hΩ (by simp [add_assoc, one_add_one_eq_two])).fderiv_of_isOpen hΩ le_rfl
  rw [show pureSecondDeriv u σ = fun x ↦ ContinuousLinearMap.apply ℝ ℝ σ
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) σ (fderiv ℝ (fderiv ℝ u) x)) from
    funext fun x ↦ pureSecondDeriv_def u σ x]
  exact ((ContinuousLinearMap.apply ℝ ℝ σ).contDiff.comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) σ).contDiff).comp_contDiffOn h2

/-- Second symmetric difference quotient limit: if `f : E → ℝ` is `C²` at `x`, then
`(f (x + h • σ) - 2 • f x + f (x - h • σ)) / h² → D²f(x)(σ, σ)` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_secondSymmDiffQuot {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (σ : E) :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • (f (x + h • σ) - 2 • f x + f (x - h • σ)))
      (𝓝[≠] 0) (𝓝 (fderiv ℝ (fderiv ℝ f) x σ σ)) := by
  set γ : ℝ → E := fun t ↦ x + t • σ; set g : ℝ → ℝ := fun t ↦ f (γ t)
  have hγ_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) γ :=
    (contDiff_const (c := x)).add (contDiff_id.smul (contDiff_const (c := σ)))
  have h0 : γ 0 = x := by simp [γ]
  have hg : ContDiffAt ℝ 2 g 0 := (h0 ▸ hf).comp 0 (hγ_sm.contDiffAt.of_le (by simp))
  have hγ_d (t : ℝ) : HasDerivAt γ σ t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const σ).const_add x
  have hdg_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ f (γ t) σ :=
    ((show Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) by
        simpa [γ] using hγ_sm.continuous.continuousAt (x := (0 : ℝ)).tendsto).eventually
      ((hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))).mono
      fun t ht ↦ (HasFDerivAt.comp_hasDerivAt t ht.hasFDerivAt (hγ_d t)).deriv
  have hddg : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) x σ σ := by
    rw [hdg_ev.deriv_eq]
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ σ
    have hfg : HasFDerivAt (⇑ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) (γ 0) :=
      h0.symm ▸ (ev.hasFDerivAt.comp x (diffAt_fderiv_of_c2 hf).hasFDerivAt)
    exact (HasFDerivAt.comp_hasDerivAt 0 hfg (hγ_d 0)).deriv
  refine (hddg ▸ tendsto_secondSymmDiffQuot_real hg).congr fun h ↦ ?_
  simp only [g, γ, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]; ring

/-- Fourth-order Schwarz symmetry: for `ContDiffAt ℝ 4 u x`, the Hessian of `pureSecondDeriv u σ`
equals the `σ`-directional second derivative of the `(v, w)` second derivative of `u`. -/
theorem fderiv_fderiv_pureSecondDeriv_eq {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 4 u x)
    (σ v w : E) :
    fderiv ℝ (fderiv ℝ (pureSecondDeriv u σ)) x v w =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w)) x σ σ := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hDσ : ContDiffAt ℝ 3 _ x := contDiffAt_dirDeriv (hu.of_le (by norm_num)) σ
  have hDw : ContDiffAt ℝ 3 _ x := contDiffAt_dirDeriv (hu.of_le (by norm_num)) w
  have h_pure : pureSecondDeriv u σ =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z σ) y σ) :=
    (hu2.eventually (by simp)).mono fun y hy ↦ by
      rw [pureSecondDeriv_def]; exact (dirDeriv_eq_fderiv u σ σ y (diffAt_fderiv_of_c2 hy)).symm
  have h_vw : (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z w) y v) :=
    (hu2.eventually (by simp)).mono fun y hy ↦
      (dirDeriv_eq_fderiv u w v y (diffAt_fderiv_of_c2 hy)).symm
  rw [h_pure.fderiv.fderiv_eq, h_vw.fderiv.fderiv_eq,
    ← dirDeriv_eq_fderiv _ w v x (diffAt_fderiv_of_c2 (contDiffAt_dirDeriv hDσ σ)),
    ← dirDeriv_eq_fderiv _ σ σ x (diffAt_fderiv_of_c2 (contDiffAt_dirDeriv hDw v))]
  have h2 := (dirDeriv_swap_eventually hu2 σ w).fderiv.mono fun _ hy ↦
    congrArg (fun L : E →L[ℝ] ℝ ↦ L σ) hy
  calc fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ u t σ) z σ) y w) x v
      = fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ u t w) z σ) y σ) x v := by
        rw [((dirDeriv_swap_eventually (hDσ.of_le (by norm_num)) σ w).trans h2).fderiv_eq]
    _ = fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ u t w) z σ) y v) x σ :=
        dirDeriv_swap_at (contDiffAt_dirDeriv hDw σ) σ v
    _ = fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ u t w) z v) y σ) x σ := by
        rw [(dirDeriv_swap_eventually (hDw.of_le (by norm_num)) σ v).fderiv_eq]

end PureSecondDeriv

section HessianDifferenceLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise Hessian difference-quotient limit for `ℓ(x) = ∑ j ∈ s, pureSecondDeriv u (σ j) x`. -/
theorem tendsto_hessian_secondSymmDiffQuot {κ : Type*} {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    Tendsto (fun h : ℝ ↦ ∑ j ∈ s, (h ^ 2)⁻¹ •
      (spatialHessianMatrix (fun _ ↦ u) 0 (x + h • σ j) -
        2 • spatialHessianMatrix (fun _ ↦ u) 0 x +
        spatialHessianMatrix (fun _ ↦ u) 0 (x - h • σ j)))
      (𝓝[≠] 0)
      (𝓝 (spatialHessianMatrix (fun _ ↦ fun y ↦ ∑ j ∈ s, pureSecondDeriv u (σ j) y) 0 x)) := by
  have hux : ContDiffAt ℝ 4 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hcj (j : κ) : ContDiffOn ℝ 2 (pureSecondDeriv u (σ j)) Ω :=
    contDiffOn_pureSecondDeriv (n := 2) (hu.of_le (by norm_num)) hΩ (σ j)
  have hsum_entry (i k : ι) :
      spatialHessianMatrix (fun _ ↦ fun y ↦ ∑ j ∈ s, pureSecondDeriv u (σ j) y) 0 x i k =
        ∑ j ∈ s, spatialHessianMatrix (fun _ ↦ pureSecondDeriv u (σ j)) 0 x i k := by
    simp only [spatialHessianMatrix_apply]
    have hev : fderiv ℝ (fun z ↦ ∑ j ∈ s, pureSecondDeriv u (σ j) z) =ᶠ[𝓝 x]
        fun y ↦ ∑ j ∈ s, fderiv ℝ (pureSecondDeriv u (σ j)) y :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ fderiv_fun_sum fun j _ ↦
        ((hcj j).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_fun_sum fun j _ ↦
      diffAt_fderiv_of_c2 ((hcj j).contDiffAt (hΩ.mem_nhds hx))]; simp
  have hpi : Tendsto (fun h : ℝ ↦ fun i k : ι ↦ (∑ j ∈ s, (h ^ 2)⁻¹ •
      (spatialHessianMatrix (fun _ ↦ u) 0 (x + h • σ j) -
        2 • spatialHessianMatrix (fun _ ↦ u) 0 x +
        spatialHessianMatrix (fun _ ↦ u) 0 (x - h • σ j))) i k) (𝓝[≠] 0)
      (𝓝 (fun i k : ι ↦
        spatialHessianMatrix (fun _ ↦ fun y ↦ ∑ j ∈ s, pureSecondDeriv u (σ j) y) 0 x i k)) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro k; rw [hsum_entry i k]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, spatialHessianMatrix_apply]
    refine tendsto_sum_real s fun j _ ↦ ?_
    let f : EuclideanSpace ℝ ι → ℝ := fun y ↦
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
    have hf_c2 : ContDiffAt ℝ 2 f x :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ))).contDiff).contDiffAt.comp x
        ((hux.fderiv_right (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).fderiv_right
          (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3))
    have hlim := tendsto_secondSymmDiffQuot hf_c2 (σ j)
    rwa [show fderiv ℝ (fderiv ℝ f) x (σ j) (σ j) =
      fderiv ℝ (fderiv ℝ (pureSecondDeriv u (σ j))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) from
      (fderiv_fderiv_pureSecondDeriv_eq hux (σ j)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).symm] at hlim
  have hof : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact ((hof.continuousAt.tendsto).comp hpi).congr fun _ ↦ by ext _ _; rfl

end HessianDifferenceLimit

/-! ### Convexity linearization: general (`pucciMin`) and differentiable (`linearizedMatrix`) -/

section ConvexLinearizationGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General convexity linearization without `C¹` regularity of `F`: if `F` is uniformly elliptic and
convex on symmetric matrices, and `u` is a `C⁴` solution of `F(D² u) = c₀` on open `Ω`, then any
finite sum `ℓ(x) = ∑ j ∈ s, u_{σ_j σ_j}(x)` satisfies `ℳ⁻_{λ,Λ}(D² ℓ(x)) ≤ 0` everywhere in `Ω`. -/
theorem pucciMin_hessian_sum_pureSecondDeriv_nonpos {κ : Type*} {lam Lam c₀ : ℝ}
    {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) (hconv : ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} F)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (spatialHessianMatrix (fun _ ↦ u) 0 x) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    pucciMin lam Lam
      (spatialHessianMatrix (fun _ ↦ fun y ↦ ∑ j ∈ s, pureSecondDeriv u (σ j) y) 0 x) ≤ 0 := by
  by_cases hs : s.Nonempty
  · set H := fun y ↦ spatialHessianMatrix (fun _ ↦ u) 0 y
    have hH_sym (y : EuclideanSpace ℝ ι) (hy : y ∈ Ω) : (H y).IsSymm :=
      spatialHessianMatrix_isSymm ((hu.contDiffAt (hΩ.mem_nhds hy)).of_le (by norm_num))
    set N : ℝ := (s.card : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr hs.card_pos
    refine le_of_tendsto (((continuous_pucciMin lam Lam).continuousAt.tendsto).comp
      (tendsto_hessian_secondSymmDiffQuot hΩ hu s σ hx)) ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_add_sub_smul_mem hΩ hx s σ),
      self_mem_nhdsWithin] with h hmem (hne : h ≠ 0)
    dsimp only [Function.comp_apply]
    set M_mid : κ → Matrix ι ι ℝ := fun j ↦
      (1 / 2 : ℝ) • H (x + h • σ j) + (1 / 2 : ℝ) • H (x - h • σ j)
    have hM_sym (j : κ) (hj : j ∈ s) : (M_mid j).IsSymm :=
      ((hH_sym _ (hmem j hj).1).smul _).add ((hH_sym _ (hmem j hj).2).smul _)
    have hM_le (j : κ) (hj : j ∈ s) : F (M_mid j) ≤ c₀ := by
      have hcj := hconv.2 (hH_sym _ (hmem j hj).1) (hH_sym _ (hmem j hj).2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hsol _ (hmem j hj).1, hsol _ (hmem j hj).2] at hcj
      exact hcj.trans (by simp only [smul_eq_mul]; linarith)
    set A : Matrix ι ι ℝ := ∑ j ∈ s, N⁻¹ • M_mid j
    have hsum_w : ∑ _j ∈ s, N⁻¹ = 1 := by simp [N, Finset.sum_const, nsmul_eq_mul, hN_pos.ne']
    have hFA_le : F A ≤ c₀ :=
      (hconv.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) hsum_w hM_sym).trans <|
        (Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hM_le j hj) (inv_nonneg.mpr hN_pos.le)).trans_eq
          (by rw [← Finset.sum_mul, hsum_w, one_mul])
    have hmin_A : pucciMin lam Lam (A - H x) ≤ 0 := by
      have hb := hF.lower_bound
        (convex_symm.sum_mem (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) hsum_w hM_sym) (hH_sym x hx)
      rw [hsol x hx] at hb; linarith
    have hscale : ∑ j ∈ s, (h ^ 2)⁻¹ • (H (x + h • σ j) - 2 • H x + H (x - h • σ j)) =
        (2 * N * (h ^ 2)⁻¹) • (A - H x) := by
      ext a b
      have hsum_hx : ∑ _j ∈ s, N⁻¹ * H x a b = H x a b := by
        rw [← Finset.sum_mul, hsum_w, one_mul]
      simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, A, M_mid]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      conv_rhs => rw [← hsum_hx, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hN_pos.ne', hne]; ring
    rw [show ∑ j ∈ s, (h ^ 2)⁻¹ • (spatialHessianMatrix (fun _ ↦ u) 0 (x + h • σ j) -
        2 • spatialHessianMatrix (fun _ ↦ u) 0 x +
        spatialHessianMatrix (fun _ ↦ u) 0 (x - h • σ j)) =
        (2 * N * (h ^ 2)⁻¹) • (A - H x) from hscale,
      pucciMin_smul_of_nonneg hF.le (by positivity)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin_A
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hs; subst hemp
    simp only [Finset.sum_empty]
    have hzero : spatialHessianMatrix (fun _ ↦ fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) 0 x = 0 := by
      ext i k; simp [spatialHessianMatrix_apply]
    simp [hzero]

/-- Corollary of `pucciMin_hessian_sum_pureSecondDeriv_nonpos` for `ConvexOn ℝ Set.univ F`. -/
theorem pucciMin_hessian_sum_pureSecondDeriv_nonpos_of_convexOn_univ {κ : Type*} {lam Lam c₀ : ℝ}
    {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) (hconv : ConvexOn ℝ Set.univ F)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (spatialHessianMatrix (fun _ ↦ u) 0 x) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    pucciMin lam Lam
      (spatialHessianMatrix (fun _ ↦ fun y ↦ ∑ j ∈ s, pureSecondDeriv u (σ j) y) 0 x) ≤ 0 :=
  pucciMin_hessian_sum_pureSecondDeriv_nonpos hF (hconv.subset (subset_univ _) convex_symm)
    hΩ hu hsol s σ hx

/-- Existence of a uniformly elliptic coefficient field `a` on `Ω` (without requiring `F ∈ C¹`) for
which `ℓ(x) = ∑ j ∈ s, u_{σ_j σ_j}(x)` is a supersolution `∑ i, ∑ j, a x i j * D_{ij} ℓ(x) ≤ 0`. -/
theorem exists_uniformlyEllipticOn_sum_pureSecondDeriv_nonpos {κ : Type*} {lam Lam c₀ : ℝ}
    {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) (hconv : ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} F)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (spatialHessianMatrix (fun _ ↦ u) 0 x) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) :
    ∃ a : EuclideanSpace ℝ ι → Matrix ι ι ℝ, UniformlyEllipticOn Ω a lam Lam ∧
      ∀ x ∈ Ω, ∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 := by
  let ℓ := fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y
  let spec := fun x ↦ exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hF.le
    (spatialHessianMatrix (fun _ ↦ ℓ) 0 x)
  refine ⟨fun x ↦ Classical.choose (spec x),
    uniformlyEllipticOn_of_mem_pucciAdmissibleSet hF.pos hF.le fun x _ ↦
      (Classical.choose_spec (spec x)).1, fun x hx ↦ ?_⟩
  rw [sum_mul_fderiv_eq_trace_mul_hessian _ (spatialHessianMatrix_isSymm
    ((ContDiffOn.sum fun k _ ↦ contDiffOn_pureSecondDeriv (n := 2)
      (hu.of_le (by norm_num)) hΩ (σ k)).contDiffAt (hΩ.mem_nhds hx))),
    (Classical.choose_spec (spec x)).2]
  exact pucciMin_hessian_sum_pureSecondDeriv_nonpos hF hconv hΩ hu hsol s σ hx

end ConvexLinearizationGeneral

section LinearizedMatrixDef

variable {ι : Type*} [DecidableEq ι]

/-- Symmetrized Fréchet linearization matrix `a_{ij}(M) = (F_{ij}(M) + F_{ji}(M)) / 2`. -/
def linearizedMatrix (F : Matrix ι ι ℝ → ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  coefficientSymmetricPart (Matrix.of fun i j ↦ fderiv ℝ F M (Matrix.single i j 1))

/-- Definitional unfolding of `PaperLib.FullyNonlinearElliptic.linearizedMatrix`. -/
theorem linearizedMatrix_def (F : Matrix ι ι ℝ → ℝ) (M : Matrix ι ι ℝ) :
    linearizedMatrix F M =
      coefficientSymmetricPart (Matrix.of fun i j ↦ fderiv ℝ F M (Matrix.single i j 1)) := by
  rw [linearizedMatrix]

/-- Entry evaluation of `PaperLib.FullyNonlinearElliptic.linearizedMatrix`. -/
@[simp, grind =] theorem linearizedMatrix_apply (F : Matrix ι ι ℝ → ℝ) (M : Matrix ι ι ℝ)
    (i j : ι) :
    linearizedMatrix F M i j =
      (fderiv ℝ F M (Matrix.single i j 1) + fderiv ℝ F M (Matrix.single j i 1)) / 2 := by
  rw [linearizedMatrix_def, coefficientSymmetricPart_apply, Matrix.of_apply, Matrix.of_apply]

/-- The linearized matrix `linearizedMatrix F M` is always symmetric. -/
theorem linearizedMatrix_isSymm (F : Matrix ι ι ℝ → ℝ) (M : Matrix ι ι ℝ) :
    (linearizedMatrix F M).IsSymm := by
  rw [linearizedMatrix_def]; exact coefficientSymmetricPart_isSymm _

end LinearizedMatrixDef

section SupportingHyperplane

/-- Supporting hyperplane inequality for a convex differentiable function on symmetric matrices:
`fderiv ℝ F M (N - M) ≤ F N - F M`. -/
theorem fderiv_sub_le_sub_of_convexOn_symm {ι : Type*} {F : Matrix ι ι ℝ → ℝ}
    (hconv : ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} F)
    {M N : Matrix ι ι ℝ} (hM : M.IsSymm) (hN : N.IsSymm) (hd : DifferentiableAt ℝ F M) :
    fderiv ℝ F M (N - M) ≤ F N - F M := by
  refine le_of_tendsto (tendsto_slope_add_smul_matrix (H := N - M) hd) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht1 ht0
  have hc := hconv.2 hM hN (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  rw [← show M + t • (N - M) = (1 - t) • M + t • N by ext i j; simp; ring,
    smul_eq_mul, smul_eq_mul] at hc; rw [div_le_iff₀ ht0]; linarith

end SupportingHyperplane

section LinearizedMatrixTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace pairing identity: for every symmetric matrix `H`,
`(linearizedMatrix F M * H).trace = fderiv ℝ F M H`. -/
theorem trace_linearizedMatrix_mul_eq_fderiv (F : Matrix ι ι ℝ → ℝ) (M : Matrix ι ι ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    (linearizedMatrix F M * H).trace = fderiv ℝ F M H := by
  set L := fderiv ℝ F M
  have hLH : L H = ∑ i, ∑ j, H i j * L (Matrix.single i j 1) := by
    have hHsum : H = ∑ i, ∑ j, H i j • Matrix.single i j (1 : ℝ) := by
      ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
        Finset.sum_eq_single b (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ b)).elim)]
      simp
    conv_lhs => rw [hHsum]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hLH, Matrix.trace]
  have hsplit : ∑ i, (linearizedMatrix F M * H).diag i =
      (1 / 2 : ℝ) * ∑ i, ∑ j, H i j * L (Matrix.single i j 1) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, H j i * L (Matrix.single j i 1) := by
    simp only [Matrix.diag_apply, Matrix.mul_apply, linearizedMatrix_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hH.apply j i]; ring
  rw [hsplit, Finset.sum_comm (f := fun i j ↦ H j i * L (Matrix.single j i 1))]; ring

/-- For a differentiable uniformly elliptic operator `F`, `linearizedMatrix F M` lies in
`pucciAdmissibleSet ι lam Lam` at every symmetric matrix `M`. -/
theorem linearizedMatrix_mem_pucciAdmissibleSet {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hd : DifferentiableAt ℝ F M) : linearizedMatrix F M ∈ pucciAdmissibleSet ι lam Lam := by
  rw [mem_pucciAdmissibleSet_iff_toQuadraticForm']
  refine ⟨linearizedMatrix_isSymm F M, fun ξ ↦ ?_⟩
  let P : Matrix ι ι ℝ := Matrix.of fun i j ↦ ξ.ofLp i * ξ.ofLp j
  have hPsym : P.IsSymm := by ext i j; simp [P, mul_comm]
  have hPpsd : P.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hPsym) fun v ↦ by
      rw [star_trivial, show v ⬝ᵥ (P *ᵥ v) = (∑ i, v i * ξ.ofLp i) ^ 2 by
        simp only [dotProduct, mulVec, P, Matrix.of_apply, Finset.mul_sum, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact sq_nonneg _
  have hPtr : P.trace = ‖ξ‖ ^ 2 := by
    simpa [Matrix.trace, Matrix.diag_apply, P, sq] using (EuclideanSpace.real_norm_sq_eq ξ).symm
  have hquad : (linearizedMatrix F M * P).trace = (linearizedMatrix F M).toQuadraticForm' ξ := by
    rw [Matrix.toQuadraticForm'_apply, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, P, Matrix.of_apply, dotProduct, mulVec,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hslope := tendsto_slope_add_smul_matrix (H := P) hd
  have hpsd := (isUniformlyElliptic_iff_posSemidef.mp hF).2.2
  rw [← hquad, trace_linearizedMatrix_mul_eq_fderiv F M hPsym]
  refine ⟨ge_of_tendsto hslope ?_, le_of_tendsto hslope ?_⟩ <;>
    filter_upwards [self_mem_nhdsWithin] with t ht
  · have hb := (hpsd hM (hPpsd.smul ht.le)).1
    rw [trace_smul, smul_eq_mul, hPtr] at hb; rw [le_div_iff₀ ht]; linarith
  · have hb := (hpsd hM (hPpsd.smul ht.le)).2
    rw [trace_smul, smul_eq_mul, hPtr] at hb; rw [div_le_iff₀ ht]; linarith

/-- The linearized coefficient matrix field `x ↦ linearizedMatrix F (D² u(x))` is uniformly
elliptic on open `Ω` when `u` is `C²` on `Ω` and `F` is uniformly elliptic and differentiable
along `D² u(Ω)`. -/
theorem uniformlyEllipticOn_linearizedMatrix {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ F (spatialHessianMatrix (fun _ ↦ u) 0 x)) :
    UniformlyEllipticOn Ω (fun x ↦ linearizedMatrix F (spatialHessianMatrix (fun _ ↦ u) 0 x))
      lam Lam :=
  uniformlyEllipticOn_of_mem_pucciAdmissibleSet hF.pos hF.le fun x hx ↦
    linearizedMatrix_mem_pucciAdmissibleSet hF
      (spatialHessianMatrix_isSymm (hu.contDiffAt (hΩ.mem_nhds hx))) (hdiff x hx)

/-- Differentiable convexity linearization (`a_{ij}(x) D_{ij} ℓ(x) ≤ 0`): if `F` is convex on
symmetric matrices and differentiable at `D² u(x)`, and `u` is a `C⁴` solution of `F(D² u) = c₀`
on open `Ω`, then `ℓ(x) = ∑ k ∈ s, u_{σ_k σ_k}(x)` satisfies `a_{ij} D_{ij} ℓ ≤ 0`. -/
theorem sum_linearizedMatrix_hessian_sum_pureSecondDeriv_nonpos {κ : Type*} {c₀ : ℝ}
    {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    (hconv : ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} F) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ y ∈ Ω, F (spatialHessianMatrix (fun _ ↦ u) 0 y) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ F (spatialHessianMatrix (fun _ ↦ u) 0 x)) :
    ∑ i, ∑ j, linearizedMatrix F (spatialHessianMatrix (fun _ ↦ u) 0 x) i j *
      fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 := by
  set H := fun y ↦ spatialHessianMatrix (fun _ ↦ u) 0 y
  have hH_sym (y : EuclideanSpace ℝ ι) (hy : y ∈ Ω) : (H y).IsSymm :=
    spatialHessianMatrix_isSymm ((hu.contDiffAt (hΩ.mem_nhds hy)).of_le (by norm_num))
  have hℓ_sym : (spatialHessianMatrix (fun _ ↦ fun y ↦
      ∑ k ∈ s, pureSecondDeriv u (σ k) y) 0 x).IsSymm :=
    spatialHessianMatrix_isSymm ((ContDiffOn.sum fun k _ ↦
      contDiffOn_pureSecondDeriv (n := 2) (hu.of_le (by norm_num)) hΩ (σ k)).contDiffAt
      (hΩ.mem_nhds hx))
  rw [sum_mul_fderiv_eq_trace_mul_hessian _ hℓ_sym,
    trace_linearizedMatrix_mul_eq_fderiv F (H x) hℓ_sym]
  refine le_of_tendsto (((fderiv ℝ F (H x)).continuous.continuousAt.tendsto).comp
    (tendsto_hessian_secondSymmDiffQuot hΩ hu s σ hx)) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_add_sub_smul_mem hΩ hx s σ)] with h hmem
  dsimp only [Function.comp_apply]
  change fderiv ℝ F (H x) (∑ k ∈ s, ((h ^ 2)⁻¹ •
    (H (x + h • σ k) - 2 • H x + H (x - h • σ k)) : Matrix ι ι ℝ)) ≤ 0
  rw [map_sum]; refine Finset.sum_nonpos fun k hk ↦ ?_
  rw [map_smul, smul_eq_mul, show H (x + h • σ k) - 2 • H x + H (x - h • σ k) =
    (H (x + h • σ k) - H x) + (H (x - h • σ k) - H x) by abel, map_add]
  have hp := fderiv_sub_le_sub_of_convexOn_symm hconv (hH_sym x hx) (hH_sym _ (hmem k hk).1) hdiff
  have hm := fderiv_sub_le_sub_of_convexOn_symm hconv (hH_sym x hx) (hH_sym _ (hmem k hk).2) hdiff
  rw [hsol _ (hmem k hk).1, hsol x hx, sub_self] at hp
  rw [hsol _ (hmem k hk).2, hsol x hx, sub_self] at hm
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg h)) (by linarith)

end LinearizedMatrixTheory

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private def fin2Diag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -1

private lemma fin2Diag_traces :
    matrixPosPartTrace fin2Diag = 1 ∧ matrixNegPartTrace fin2Diag = 1 :=
  ⟨by rw [fin2Diag, matrixPosPartTrace_diagonal, Fin.sum_univ_two]; norm_num,
    by rw [fin2Diag, matrixNegPartTrace_diagonal, Fin.sum_univ_two]; norm_num⟩

/-- Positive linear witness on `Fin 2`: `Matrix.trace` is `(1, 1)`-uniformly elliptic, convex on
symmetric matrices, and has linearized matrix identically equal to `1`. -/
private theorem fin2_trace_witness :
    IsUniformlyElliptic 1 1 (Matrix.trace (n := Fin 2) (R := ℝ)) ∧
      ConvexOn ℝ {M : Matrix (Fin 2) (Fin 2) ℝ | M.IsSymm} Matrix.trace ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        linearizedMatrix (Matrix.trace (n := Fin 2) (R := ℝ)) M = 1 := by
  refine ⟨isUniformlyElliptic_trace zero_lt_one le_rfl le_rfl,
    ⟨convex_symm, fun _ _ _ _ _ _ _ _ _ ↦ by
      rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]⟩, fun M ↦ ?_⟩
  let trCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
  have hfd : fderiv ℝ (Matrix.trace (n := Fin 2) (R := ℝ)) M = trCLM := trCLM.fderiv
  ext i j; rw [linearizedMatrix_apply, hfd]
  change ((Matrix.single i j (1 : ℝ)).trace + (Matrix.single j i (1 : ℝ)).trace) / 2 =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp

/-- Positive genuinely nonlinear convex witness on `Fin 2`: `pucciMax 1 2` is `(1, 2)`-uniformly
elliptic, convex on symmetric matrices, and strictly subadditive on `diag(1, -1)` and
`diag(-1, 1)`. -/
private theorem fin2_pucciMax_convex_witness :
    IsUniformlyElliptic 1 2 (pucciMax (ι := Fin 2) 1 2) ∧
      ConvexOn ℝ {M : Matrix (Fin 2) (Fin 2) ℝ | M.IsSymm} (pucciMax (ι := Fin 2) 1 2) ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ B.IsSymm ∧
        pucciMax 1 2 (A + B) < pucciMax 1 2 A + pucciMax 1 2 B := by
  obtain ⟨hAp, hAn⟩ := fin2Diag_traces; have hAsym : fin2Diag.IsSymm := isSymm_diagonal _
  refine ⟨isUniformlyElliptic_pucciMax zero_lt_one (by norm_num),
    convexOn_symm_pucciMax (by norm_num), fin2Diag, -fin2Diag, hAsym, hAsym.neg, ?_⟩
  rw [add_neg_cancel, pucciMax_zero, pucciMax_eq_mul_matrixPosPartTrace_sub,
    pucciMax_eq_mul_matrixPosPartTrace_sub, matrixPosPartTrace_neg, matrixNegPartTrace_neg,
    hAp, hAn]; norm_num

/-- Negative ellipticity witness on `Fin 2`: `-Matrix.trace` is not uniformly elliptic for any
constants `lam, Lam : ℝ`. -/
private theorem fin2_neg_trace_not_elliptic_witness (lam Lam : ℝ) :
    ¬ IsUniformlyElliptic lam Lam (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ -M.trace) := by
  intro h; obtain ⟨hlam, _, hb⟩ := isUniformlyElliptic_iff_posSemidef.mp h
  have h1 := (hb (M := 0) (P := 1) isSymm_zero PosSemidef.one).1
  rw [zero_add, trace_zero, neg_zero, sub_zero,
    show (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 by simp [Matrix.trace]] at h1; linarith

/-- Negative convexity witness on `Fin 2`: `pucciMin 1 2` is `(1, 2)`-uniformly elliptic yet fails
convexity on symmetric matrices, witnessed by `diag(1, -1)` and `diag(-1, 1)`. -/
private theorem fin2_pucciMin_not_convex_witness :
    IsUniformlyElliptic 1 2 (pucciMin (ι := Fin 2) 1 2) ∧
      ¬ ConvexOn ℝ {M : Matrix (Fin 2) (Fin 2) ℝ | M.IsSymm} (pucciMin (ι := Fin 2) 1 2) := by
  refine ⟨isUniformlyElliptic_pucciMin zero_lt_one (by norm_num), fun hconv ↦ ?_⟩
  obtain ⟨hAp, hAn⟩ := fin2Diag_traces; have hAsym : fin2Diag.IsSymm := isSymm_diagonal _
  have hc := hconv.2 hAsym hAsym.neg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • fin2Diag + (1 / 2 : ℝ) • -fin2Diag = 0 by simp [smul_neg],
    pucciMin_zero, pucciMin_eq_mul_matrixPosPartTrace_sub,
    pucciMin_eq_mul_matrixPosPartTrace_sub, matrixPosPartTrace_neg, matrixNegPartTrace_neg,
    hAp, hAn] at hc; norm_num at hc

end Witnesses

end PaperLib.FullyNonlinearElliptic
