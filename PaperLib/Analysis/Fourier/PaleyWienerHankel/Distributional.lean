module

public import PaperLib.Analysis.Fourier.PaleyWienerHankel.BoundedSymbol
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SchwartzKernel
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity

/-!
# Distributional Characterization and Closedness of Paley–Wiener Hankel Operators

On a finite-dimensional real inner product space `E` with Lebesgue measure and a convex frequency
domain `Ω ⊆ E`, this module proves Carlsson–Perfekt Proposition 5.1:

1. `isPaleyWienerHankel_iff_forall_lineDeriv`: a bounded operator `H : PW(Ω) →L[ℂ] PW(Ω)` satisfies
   `IsPaleyWienerHankel Ω H` iff `⟪pwOfTestFunc (∂_e v), H (pwOfTestFunc u)⟫ =
   ⟪pwOfTestFunc v, H (pwOfTestFunc (∂_e u))⟫` for all `u, v ∈ 𝓓(interior Ω, ℂ)` and `e ∈ E`.
2. `isClosed_setOf_isPaleyWienerHankel`: the subspace `{H | IsPaleyWienerHankel Ω H}` is closed in
   the operator norm topology on `PW(Ω) →L[ℂ] PW(Ω)`.

## Main declarations

* `MeasureTheory.Lp.starTest_lineDerivOp`
* `MeasureTheory.Lp.isPaleyWienerHankel_iff_forall_lineDeriv`
* `MeasureTheory.Lp.isClosed_setOf_isPaleyWienerHankel`
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal Pointwise
  RealInnerProductSpace Topology

namespace MeasureTheory
namespace Lp

private def coordEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (((stdOrthonormalBasis ℝ E).repr.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ))).toContinuousLinearEquiv

private def shearEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) ≃L[ℝ] (E × E) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  map_add' _ _ := by ext <;> simp [add_add_add_comm]
  map_smul' _ _ := by ext <;> simp [smul_add]
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section DistributionalCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Complex conjugation on test functions commutes with directional differentiation. -/
@[simp] theorem starTest_lineDerivOp {U : Opens E} (v : 𝓓(U, ℂ)) (e : E) :
    starTest (∂_{e} v) = ∂_{e} (starTest v) := by
  change TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap (∂_{e} v) =
    ∂_{e} (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap v)
  rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ]
  exact (TestFunction.lineDerivCLM_postcompCLM Complex.conjCLE.toContinuousLinearMap e v).symm

private lemma integral_lineDeriv_eq_zero_complex {U : Opens E} (Φ : 𝓓(U, ℂ)) (e : E) :
    ∫ x : E, lineDeriv ℝ (Φ : E → ℂ) x e ∂volume = 0 := by
  let Φre := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM Φ
  let Φim := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM Φ
  have hsplit (x : E) : lineDeriv ℝ (Φ : E → ℂ) x e =
      Complex.ofRealCLM (lineDeriv ℝ (Φre : E → ℝ) x e) +
        Complex.I * Complex.ofRealCLM (lineDeriv ℝ (Φim : E → ℝ) x e) := by
    have hd := ((Φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
      one_ne_zero x).hasFDerivAt
    have hcomp (L : ℂ →L[ℝ] ℝ) : lineDeriv ℝ (TestFunction.postcompCLM (𝕜 := ℝ) L Φ : E → ℝ) x e =
        L (lineDeriv ℝ (Φ : E → ℂ) x e) := by
      rw [show (TestFunction.postcompCLM (𝕜 := ℝ) L Φ : E → ℝ) = L ∘ ⇑Φ from rfl,
        ((L.hasFDerivAt.comp x hd).hasLineDerivAt e).lineDeriv,
        comp_apply, (hd.hasLineDerivAt e).lineDeriv]
    rw [hcomp Complex.reCLM, hcomp Complex.imCLM]; simp only [Complex.ofRealCLM_apply]
    exact ((Complex.re_add_im _).symm).trans (by simp [mul_comm Complex.I])
  have hint (Ψ : 𝓓(U, ℝ)) : Integrable (fun x : E ↦ lineDeriv ℝ (Ψ : E → ℝ) x e) volume :=
    ((TestFunction.lineDerivCLM ℝ e Ψ).continuous.integrable_of_hasCompactSupport
      (TestFunction.lineDerivCLM ℝ e Ψ).hasCompactSupport).congr (.of_forall fun x ↦ by
        rw [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_apply])
  simp_rw [hsplit]
  rw [integral_add (Complex.ofRealCLM.integrable_comp (hint Φre))
    ((Complex.ofRealCLM.integrable_comp (hint Φim)).const_mul Complex.I)]
  simp only [Complex.ofRealCLM_apply, integral_complex_ofReal, integral_const_mul,
    TestFunction.integral_lineDeriv_eq_zero, Complex.ofReal_zero, mul_zero, add_zero]

private lemma testConv_integrable {U V : Opens E} (u : 𝓓(U, ℂ)) (v : 𝓓(V, ℂ)) (z : E) :
    Integrable (fun x : E ↦ u x * v (z - x)) volume :=
  (u.continuous.mul (v.continuous.comp (continuous_const.sub continuous_id)))
    |>.integrable_of_hasCompactSupport u.hasCompactSupport.mul_right

private lemma testConv_lineDerivOp_left {U V : Opens E} (w : 𝓓(U, ℂ)) (u : 𝓓(V, ℂ)) (e : E) :
    testConv (∂_{e} w) u = testConv w (∂_{e} u) := by
  ext z; simp only [testConv_apply]
  let Φ : 𝓓((⊤ : Opens E), ℂ) := ⟨fun x : E ↦ w x * u (z - x),
    w.contDiff.mul (u.contDiff.comp (contDiff_const.sub contDiff_id)),
    w.hasCompactSupport.mul_right, fun _ _ ↦ trivial⟩
  have hderiv (x : E) :
      lineDeriv ℝ (Φ : E → ℂ) x e = (∂_{e} w x) * u (z - x) - w x * (∂_{e} u (z - x)) := by
    have hw_fd :=
      ((w.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x).hasFDerivAt
    have hu_fd := ((u.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero
      (z - x)).hasFDerivAt
    have hmul := (hw_fd.mul (hu_fd.comp x ((hasFDerivAt_id x).const_sub z))).hasLineDerivAt e
    rw [show lineDeriv ℝ (Φ : E → ℂ) x e = _ from hmul.lineDeriv]
    simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, neg_apply, id_apply, map_neg,
      ← (hw_fd.hasLineDerivAt e).lineDeriv, ← (hu_fd.hasLineDerivAt e).lineDeriv,
      ← TestFunction.lineDerivOp_apply, Function.comp_apply]
    ring
  have h0 := integral_lineDeriv_eq_zero_complex Φ e; simp_rw [hderiv] at h0
  rw [integral_sub (testConv_integrable (∂_{e} w) u z) (testConv_integrable w (∂_{e} u) z)] at h0
  exact sub_eq_zero.mp h0

private lemma isPaleyWienerHankel_imp_forall_lineDeriv {Ω : Set E}
    {H : paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω}
    (hH : IsPaleyWienerHankel Ω H) :
    ∀ (u v : 𝓓(intOpen Ω, ℂ)) (e : E),
      ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} v),
          H (pwOfTestFunc (U := intOpen Ω) interior_subset u)⟫_ℂ =
        ⟪pwOfTestFunc (U := intOpen Ω) interior_subset v,
          H (pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u))⟫_ℂ := by
  obtain ⟨Λ, hΛ⟩ := hH; intro u v e
  rw [hΛ u (∂_{e} v), hΛ (∂_{e} u) v, starTest_lineDerivOp, testConv_lineDerivOp_left]

private def coordSupportedInToIntTest {Ω : Set E} {K : Compacts (Fin (Module.finrank ℝ E) → ℝ)}
    (eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
    (hK : eE.symm '' (K : Set (Fin (Module.finrank ℝ E) → ℝ)) ⊆ interior Ω) :
    𝓓_{K}(Fin (Module.finrank ℝ E) → ℝ, ℂ) →ₗ[ℂ] 𝓓(intOpen Ω, ℂ) where
  toFun φ := ⟨fun x ↦ φ (eE x), φ.contDiff.comp eE.contDiff,
    by simpa [Function.comp_def] using φ.hasCompactSupport.comp_homeomorph eE.toHomeomorph,
    (tsupport_comp_subset_preimage _ eE.continuous).trans fun x hx ↦
      hK ⟨eE x, φ.tsupport_subset hx, eE.symm_apply_apply x⟩⟩
  map_add' _ _ := TestFunction.ext fun _ ↦ rfl
  map_smul' _ _ := TestFunction.ext fun _ ↦ rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] private lemma coordSupportedInToIntTest_apply {Ω : Set E}
    {K : Compacts (Fin (Module.finrank ℝ E) → ℝ)}
    (eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
    (hK : eE.symm '' (K : Set (Fin (Module.finrank ℝ E) → ℝ)) ⊆ interior Ω)
    (φ : 𝓓_{K}(Fin (Module.finrank ℝ E) → ℝ, ℂ)) (x : E) :
    coordSupportedInToIntTest eE hK φ x = φ (eE x) := rfl

private lemma norm_ambientToLp_coordSupportedIn {Ω : Set E}
    {K : Compacts (Fin (Module.finrank ℝ E) → ℝ)}
    (eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
    (hK : eE.symm '' (K : Set (Fin (Module.finrank ℝ E) → ℝ)) ⊆ interior Ω)
    (φ : 𝓓_{K}(Fin (Module.finrank ℝ E) → ℝ, ℂ)) :
    ‖TestFunction.ambientToLp 2 (volume : Measure E) (coordSupportedInToIntTest eE hK φ)‖ ≤
      (volume.real (eE.symm '' (K : Set (Fin (Module.finrank ℝ E) → ℝ))) ^ (2⁻¹ : ℝ)) *
        ContDiffMapSupportedIn.supSeminorm ℂ (Fin (Module.finrank ℝ E) → ℝ) ℂ ⊤ K 0 φ := by
  let K' : Set E := eE.symm '' (K : Set (Fin (Module.finrank ℝ E) → ℝ))
  have hK'_comp : IsCompact K' := K.isCompact.image eE.symm.continuous
  let u := coordSupportedInToIntTest eE hK φ
  let M : ℝ := ContDiffMapSupportedIn.supSeminorm ℂ (Fin (Module.finrank ℝ E) → ℝ) ℂ ⊤ K 0 φ
  have hsq : ‖TestFunction.ambientToLp 2 (volume : Measure E) u‖ ^ 2 ≤
      (volume.real K' ^ (2⁻¹ : ℝ) * M) ^ 2 := by
    rw [TestFunction.norm_ambientToLp_sq, mul_pow, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul measureReal_nonneg, show (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') (fun x hx ↦ by
        dsimp only [u]; simp [φ.zero_on_compl fun hm ↦ hx ⟨eE x, hm, eE.symm_apply_apply x⟩])]
    have hint_on : IntegrableOn (fun x : E ↦ ‖u x‖ ^ 2) K' volume :=
      ((u.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK'_comp fun x hx ↦
          ⟨eE x, φ.support_subset (mt (fun h ↦ by simp [u, h]) hx),
            eE.symm_apply_apply x⟩)).integrableOn
    refine (setIntegral_mono_on hint_on (integrableOn_const (C := M ^ 2) hK'_comp.measure_ne_top)
      hK'_comp.measurableSet fun x _ ↦ ?_).trans_eq (by simp [smul_eq_mul])
    have h0 := ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top
      (𝕜 := ℝ) (f := φ) (i := 0) (x := eE x)
    rw [norm_iteratedFDeriv_zero] at h0
    exact pow_le_pow_left₀ (norm_nonneg _)
      (h0.trans (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr le_rfl))) 2
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (apply_nonneg _ _)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_local_coord_ball {Ω : Set E}
    (eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) {z : E} (hz : z ∈ interior Ω) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ eE.symm '' Metric.closedBall (eE z) δ ⊆ interior Ω := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (eE.toHomeomorph.isOpenMap _ isOpen_interior) (eE z) (mem_image_of_mem _ hz)
  refine ⟨min (r / 2) (1 / 4), lt_min (half_pos hr) (by norm_num), min_le_right _ _, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq, hqw⟩ := hball ((Metric.mem_closedBall.mp hw).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hr)))
  simpa [← hqw] using hq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def toCoordComplexSupportedIn {d : ℕ} (eE : E ≃L[ℝ] (Fin d → ℝ))
    {U : Opens E} {K : Compacts (Fin d → ℝ)}
    (hUK : ∀ x ∈ (U : Set E), eE x ∈ (K : Set (Fin d → ℝ))) (v : 𝓓(U, ℝ)) :
    𝓓_{K}(Fin d → ℝ, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset
    (Complex.ofRealCLM.contDiff.comp (v.contDiff.comp eE.symm.contDiff))
    fun a ha ↦ by_contra fun hnot ↦ ha <| by
      have hv0 : v (eE.symm a) = 0 :=
        v.zero_on_compl fun hm ↦ hnot (eE.apply_symm_apply a ▸ hUK _ hm)
      change Complex.ofRealCLM (v (eE.symm a)) = 0; rw [hv0, map_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coordSupportedInToIntTest_mono_toCoordComplex {Ω : Set E}
    (eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
    {U : Opens E} (hU : U ≤ intOpen Ω)
    {K K' : Compacts (Fin (Module.finrank ℝ E) → ℝ)} (hKK' : K ≤ K')
    (hUK : ∀ x ∈ (U : Set E), eE x ∈ (K : Set (Fin (Module.finrank ℝ E) → ℝ)))
    (hK'_sub : eE.symm '' (K' : Set (Fin (Module.finrank ℝ E) → ℝ)) ⊆ interior Ω)
    (v : 𝓓(U, ℝ)) :
    coordSupportedInToIntTest eE hK'_sub
        (ContDiffMapSupportedIn.monoCLM ℂ (toCoordComplexSupportedIn eE hUK v)) =
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        (TestFunction.monoCLM ℝ v : 𝓓(intOpen Ω, ℝ)) := by
  ext x; change (ContDiffMapSupportedIn.monoCLM ℂ (toCoordComplexSupportedIn eE hUK v) :
    𝓓_{K'}(_, ℂ)) (eE x) = _
  simp only [ContDiffMapSupportedIn.monoCLM_apply, TestFunction.postcompCLM_apply,
    Function.comp_apply, TestFunction.monoCLM_apply, le_rfl, true_and, hKK', hU, ↓reduceIte]
  rw [show (toCoordComplexSupportedIn eE hUK v) (eE x) =
      Complex.ofRealCLM (v (eE.symm (eE x))) from rfl, eE.symm_apply_apply]

private lemma exists_schwartzKernel_on_ball {Ω : Set E}
    (H : paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω)
    (eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
    {x₀ y₀ : E} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 4)
    (hδ₂ : 0 < δ₂) (hδ₂_le : δ₂ ≤ 1 / 4)
    (hK₁'_sub : eE.symm '' Metric.closedBall (eE x₀) δ₁ ⊆ interior Ω)
    (hK₂'_sub : eE.symm '' Metric.closedBall (eE y₀) δ₂ ⊆ interior Ω) :
    let U₁ : Opens E :=
      ⟨eE ⁻¹' Metric.ball (eE x₀) (δ₁ / 2), Metric.isOpen_ball.preimage eE.continuous⟩
    let U₂ : Opens E :=
      ⟨eE ⁻¹' Metric.ball (eE y₀) (δ₂ / 2), Metric.isOpen_ball.preimage eE.continuous⟩
    ∃ Kloc : 𝓓'((⟨(U₁ : Set E) ×ˢ (U₂ : Set E), U₁.isOpen.prod U₂.isOpen⟩ : Opens (E × E)), ℂ),
      ∀ (v : 𝓓(U₁, ℝ)) (u : 𝓓(U₂, ℝ)),
        Kloc (TestFunction.prodSMulCLM u subset_rfl v) =
          ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (starTest (TestFunction.postcompCLM
              (𝕜 := ℝ) Complex.ofRealCLM (TestFunction.monoCLM ℝ v : 𝓓(intOpen Ω, ℝ)))),
            H (pwOfTestFunc (U := intOpen Ω) interior_subset (TestFunction.postcompCLM (𝕜 := ℝ)
              Complex.ofRealCLM (TestFunction.monoCLM ℝ u : 𝓓(intOpen Ω, ℝ))))⟫_ℂ := by
  intro U₁ U₂; let d := Module.finrank ℝ E
  let K₁' : Compacts (Fin d → ℝ) := ⟨Metric.closedBall (eE x₀) δ₁, isCompact_closedBall _ _⟩
  let K₂' : Compacts (Fin d → ℝ) := ⟨Metric.closedBall (eE y₀) δ₂, isCompact_closedBall _ _⟩
  let K₁ : Compacts (Fin d → ℝ) := ⟨Metric.closedBall (eE x₀) (δ₁ / 2), isCompact_closedBall _ _⟩
  let K₂ : Compacts (Fin d → ℝ) := ⟨Metric.closedBall (eE y₀) (δ₂ / 2), isCompact_closedBall _ _⟩
  have hlat (c : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
      ∀ a ∈ (⟨Metric.closedBall c δ, isCompact_closedBall _ _⟩ : Compacts (Fin d → ℝ)),
        ∀ ℓ : Fin d → ℤ, a + (fun i ↦ (ℓ i : ℝ)) ∈ Metric.closedBall c δ → ℓ = 0 :=
    fun a ha ℓ haℓ ↦ UnitAddTorus.eq_zero_of_add_mem_of_diam_lt_one Metric.isBounded_closedBall
      ((Metric.diam_closedBall hδ.le).trans_lt (by linarith)) ha haℓ
  let Bfn (φ : 𝓓_{K₁'}(Fin d → ℝ, ℂ)) (ψ : 𝓓_{K₂'}(Fin d → ℝ, ℂ)) : ℂ :=
    ⟪pwOfTestFunc (U := intOpen Ω) interior_subset
        (starTest (coordSupportedInToIntTest eE hK₁'_sub φ)),
      H (pwOfTestFunc (U := intOpen Ω) interior_subset (coordSupportedInToIntTest eE hK₂'_sub ψ))⟫_ℂ
  let B : 𝓓_{K₁'}(Fin d → ℝ, ℂ) →ₗ[ℂ] 𝓓_{K₂'}(Fin d → ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦
        { toFun := Bfn φ
          map_add' := fun _ _ ↦ by simp [Bfn, map_add, inner_add_right]
          map_smul' := fun c ψ ↦ by
            change Bfn φ (c • ψ) = c * Bfn φ ψ; dsimp only [Bfn]
            rw [show coordSupportedInToIntTest eE hK₂'_sub (c • ψ) =
                c • coordSupportedInToIntTest eE hK₂'_sub ψ from rfl,
              pwOfTestFunc_smul (U := intOpen Ω) interior_subset, map_smul, inner_smul_right] }
      map_add' := fun _ _ ↦ by ext; simp [Bfn, map_add, inner_add_left]
      map_smul' := fun c φ ↦ by
        ext ψ; change Bfn (c • φ) ψ = c * Bfn φ ψ; dsimp only [Bfn]
        rw [show starTest (coordSupportedInToIntTest eE hK₁'_sub (c • φ)) =
            (star c) • starTest (coordSupportedInToIntTest eE hK₁'_sub φ) by
              ext x; simp [coordSupportedInToIntTest],
          pwOfTestFunc_smul (U := intOpen Ω) interior_subset, inner_smul_left,
          starRingEnd_apply, star_star] }
  have hB : ∃ (C : ℝ) (k : ℕ), ∀ φ ψ, ‖B φ ψ‖ ≤
      C * ContDiffMapSupportedIn.supSeminorm ℂ _ ℂ ⊤ K₁' k φ *
        ContDiffMapSupportedIn.supSeminorm ℂ _ ℂ ⊤ K₂' k ψ := by
    refine ⟨‖H‖ * (volume.real (eE.symm '' (K₁' : Set (Fin d → ℝ))) ^ (2⁻¹ : ℝ)) *
        (volume.real (eE.symm '' (K₂' : Set (Fin d → ℝ))) ^ (2⁻¹ : ℝ)), 0, fun φ ψ ↦ ?_⟩
    have hst_norm : ‖TestFunction.ambientToLp 2 (volume : Measure E)
          (starTest (coordSupportedInToIntTest eE hK₁'_sub φ))‖ =
        ‖TestFunction.ambientToLp 2 (volume : Measure E)
          (coordSupportedInToIntTest eE hK₁'_sub φ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), TestFunction.norm_ambientToLp_sq,
        TestFunction.norm_ambientToLp_sq]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp)
    have h1 := (norm_inner_le_norm (𝕜 := ℂ)
        (pwOfTestFunc (U := intOpen Ω) interior_subset
          (starTest (coordSupportedInToIntTest eE hK₁'_sub φ)))
        (H (pwOfTestFunc (U := intOpen Ω) interior_subset
          (coordSupportedInToIntTest eE hK₂'_sub ψ)))).trans
      (mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg _))
    rw [norm_pwOfTestFunc, hst_norm, norm_pwOfTestFunc] at h1
    refine h1.trans <| (mul_le_mul (norm_ambientToLp_coordSupportedIn eE hK₁'_sub φ)
      (mul_le_mul_of_nonneg_left (norm_ambientToLp_coordSupportedIn eE hK₂'_sub ψ)
        (norm_nonneg _)) (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨T, hT_tensor, -⟩ := LinearMap.exists_schwartzKernel_supportedIn B hB
    (hlat (eE x₀) hδ₁ hδ₁_le) (hlat (eE y₀) hδ₂ hδ₂_le) (K₁ := K₁) (K₂ := K₂)
    ((Metric.closedBall_subset_ball (half_lt_self hδ₁)).trans
      Metric.ball_subset_interior_closedBall)
    ((Metric.closedBall_subset_ball (half_lt_self hδ₂)).trans
      Metric.ball_subset_interior_closedBall)
  let U : Opens ((Fin d → ℝ) × (Fin d → ℝ)) :=
    ⟨Metric.ball (eE x₀) (δ₁ / 2) ×ˢ Metric.ball (eE y₀) (δ₂ / 2),
      Metric.isOpen_ball.prod Metric.isOpen_ball⟩
  let T_loc (L : Compacts ((Fin d → ℝ) × (Fin d → ℝ)))
      (_ : (L : Set _) ⊆ (U : Set ((Fin d → ℝ) × (Fin d → ℝ)))) :
      𝓓_{L}((Fin d → ℝ) × (Fin d → ℝ), ℝ) →L[ℝ] ℂ :=
    (T.restrictScalars ℝ).comp ((ContDiffMapSupportedIn.monoCLM ℝ (K₁ := L)
      (K₂ := K₁ ×ˢ K₂)).comp (ContDiffMapSupportedIn.postcompCLM Complex.ofRealCLM))
  let T_dist : 𝓓'(U, ℂ) := TestFunction.limitCLM ℝ
    (fun Φ : 𝓓(U, ℝ) ↦ T_loc ⟨tsupport (Φ : _ → ℝ), Φ.hasCompactSupport.isCompact⟩
      Φ.tsupport_subset (ContDiffMapSupportedIn.of_support_subset Φ.contDiff subset_closure))
    T_loc (fun L hL f ↦ by
      simp only [T_loc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
      have hLK₂ : L ≤ K₁ ×ˢ K₂ := fun _ hp ↦
        ⟨Metric.ball_subset_closedBall (hL hp).1, Metric.ball_subset_closedBall (hL hp).2⟩
      have hfK₂ : ⟨tsupport (TestFunction.ofSupportedIn hL f : _ → ℝ),
          (TestFunction.ofSupportedIn hL f).hasCompactSupport.isCompact⟩ ≤ K₁ ×ˢ K₂ :=
        fun z hz ↦ by
          have hz1 : z ∈ tsupport (TestFunction.ofSupportedIn hL f : _ → ℝ) := hz
          rw [TestFunction.coe_ofSupportedIn] at hz1
          exact ⟨Metric.ball_subset_closedBall (hL (f.tsupport_subset hz1)).1,
            Metric.ball_subset_closedBall (hL (f.tsupport_subset hz1)).2⟩
      congr 1; ext p; simp only [ContDiffMapSupportedIn.monoCLM_apply]
      split_ifs with h1 h2 h2 <;> [simp [TestFunction.coe_ofSupportedIn];
        exact (h2 ⟨le_rfl, hLK₂⟩).elim; exact (h1 ⟨le_rfl, hfK₂⟩).elim; rfl])
  have hU_sub {U' : Opens E} {z₀ : E} {δ : ℝ} (hδ : 0 < δ)
      (hU' : (U' : Set E) = eE ⁻¹' Metric.ball (eE z₀) (δ / 2))
      (hK' : eE.symm '' Metric.closedBall (eE z₀) δ ⊆ interior Ω) : U' ≤ intOpen Ω := by
    intro y hy; have hy' : y ∈ (U' : Set E) := hy; rw [hU'] at hy'
    exact hK' ⟨eE y, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self hδ.le) hy'), eE.symm_apply_apply y⟩
  have hU₁K₁ : ∀ x ∈ (U₁ : Set E), eE x ∈ (K₁ : Set (Fin d → ℝ)) :=
    fun _ hx ↦ Metric.ball_subset_closedBall hx
  have hU₂K₂ : ∀ x ∈ (U₂ : Set E), eE x ∈ (K₂ : Set (Fin d → ℝ)) :=
    fun _ hx ↦ Metric.ball_subset_closedBall hx
  let eProd : (E × E) ≃L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) := eE.prodCongr eE
  let V : Opens (E × E) := ⟨(U₁ : Set E) ×ˢ (U₂ : Set E), U₁.isOpen.prod U₂.isOpen⟩
  have hVU : MapsTo eProd (V : Set (E × E)) U := fun _ hp ↦ ⟨hp.1, hp.2⟩
  refine ⟨Distribution.transportCLM eProd hVU T_dist, fun v u ↦ ?_⟩
  let vK : 𝓓_{K₁}(Fin d → ℝ, ℂ) := toCoordComplexSupportedIn eE hU₁K₁ v
  let uK : 𝓓_{K₂}(Fin d → ℝ, ℂ) := toCoordComplexSupportedIn eE hU₂K₂ u
  let Φ : 𝓓(U, ℝ) := eProd.transportTestFunction hVU (TestFunction.prodSMulCLM u subset_rfl v)
  have hT_dist_eq : T_dist Φ = T (vK.tensor uK) := by
    dsimp only [T_dist]; refine (TestFunction.limitCLM_apply ℝ _ _ _ Φ).trans ?_
    simp only [T_loc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    congr 1; ext p; rw [ContDiffMapSupportedIn.monoCLM_apply]; split_ifs with h1
    swap; · exact (h1 ⟨le_rfl, fun _ hp ↦ ⟨Metric.ball_subset_closedBall (Φ.tsupport_subset hp).1,
      Metric.ball_subset_closedBall (Φ.tsupport_subset hp).2⟩⟩).elim
    simp only [ContDiffMapSupportedIn.postcompCLM_apply, Function.comp_apply,
      ContDiffMapSupportedIn.tensor_apply]
    rw [show (ContDiffMapSupportedIn.of_support_subset Φ.contDiff subset_closure :
        𝓓_{⟨tsupport ⇑Φ, Φ.hasCompactSupport.isCompact⟩}(_, ℝ)) p = Φ p from rfl,
      show vK p.1 = Complex.ofRealCLM (v (eE.symm p.1)) from rfl,
      show uK p.2 = Complex.ofRealCLM (u (eE.symm p.2)) from rfl]
    dsimp only [Φ]; rw [ContinuousLinearEquiv.transportTestFunction_apply,
      TestFunction.prodSMulCLM_apply]
    change Complex.ofRealCLM (u (eProd.symm p).2 • v (eProd.symm p).1) = _
    rw [show (eProd.symm p).1 = eE.symm p.1 from rfl, show (eProd.symm p).2 = eE.symm p.2 from rfl,
      smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_mul, mul_comm]
  rw [Distribution.transportCLM_apply]
  change T_dist Φ = _; rw [hT_dist_eq, hT_tensor vK uK]
  change Bfn (ContDiffMapSupportedIn.monoCLM ℂ vK) (ContDiffMapSupportedIn.monoCLM ℂ uK) = _
  dsimp only [Bfn]
  rw [coordSupportedInToIntTest_mono_toCoordComplex eE (hU_sub hδ₁ rfl hK₁'_sub)
      ((Metric.closedBall_subset_ball (half_lt_self hδ₁)).trans Metric.ball_subset_closedBall)
      hU₁K₁ hK₁'_sub v,
    coordSupportedInToIntTest_mono_toCoordComplex eE (hU_sub hδ₂ rfl hK₂'_sub)
      ((Metric.closedBall_subset_ball (half_lt_self hδ₂)).trans Metric.ball_subset_closedBall)
      hU₂K₂ hK₂'_sub u]

private def prodTestC {U₁ U₂ : Opens E} (v : 𝓓(U₁, ℂ)) (u : 𝓓(U₂, ℂ)) :
    𝓓(⟨(U₁ : Set E) ×ˢ (U₂ : Set E), U₁.isOpen.prod U₂.isOpen⟩, ℂ) where
  toFun p := v p.1 * u p.2
  contDiff' := (v.contDiff.comp contDiff_fst).mul (u.contDiff.comp contDiff_snd)
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (v.hasCompactSupport.isCompact.prod u.hasCompactSupport.isCompact) fun _ hp ↦
      ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  tsupport_subset' _ hp := prod_mono v.tsupport_subset u.tsupport_subset
    (closure_minimal (fun _ hq ↦ Set.mem_prod.mpr
      ⟨subset_tsupport (v : E → ℂ) (left_ne_zero_of_mul hq),
       subset_tsupport (u : E → ℂ) (right_ne_zero_of_mul hq)⟩)
      ((isClosed_tsupport _).prod (isClosed_tsupport _)) hp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma complexPairing_prodTestC {U₁ U₂ : Opens E}
    (T : 𝓓'(⟨(U₁ : Set E) ×ˢ (U₂ : Set E), U₁.isOpen.prod U₂.isOpen⟩, ℂ))
    (B : 𝓓(U₁, ℂ) → 𝓓(U₂, ℂ) → ℂ)
    (hB_add₁ : ∀ v₁ v₂ u, B (v₁ + v₂) u = B v₁ u + B v₂ u)
    (hB_smul₁ : ∀ (c : ℂ) v u, B (c • v) u = c * B v u)
    (hB_add₂ : ∀ v u₁ u₂, B v (u₁ + u₂) = B v u₁ + B v u₂)
    (hB_smul₂ : ∀ (c : ℂ) v u, B v (c • u) = c * B v u)
    (hreal : ∀ (v : 𝓓(U₁, ℝ)) (u : 𝓓(U₂, ℝ)), T (TestFunction.prodSMulCLM u subset_rfl v) =
      B (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM v)
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM u))
    (v : 𝓓(U₁, ℂ)) (u : 𝓓(U₂, ℂ)) : T.complexPairing (prodTestC v u) = B v u := by
  let vr := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM v
  let vi := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM v
  let ur := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM u
  let ui := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM u
  have hre : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (prodTestC v u) =
      TestFunction.prodSMulCLM ur subset_rfl vr - TestFunction.prodSMulCLM ui subset_rfl vi := by
    ext p; change (v p.1 * u p.2).re = _; simp [vr, vi, ur, ui]; ring
  have him : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM (prodTestC v u) =
      TestFunction.prodSMulCLM ui subset_rfl vr + TestFunction.prodSMulCLM ur subset_rfl vi := by
    ext p; change (v p.1 * u p.2).im = _; simp [vr, vi, ur, ui]; ring
  rw [Distribution.complexPairing_apply, hre, him, map_sub, map_add, hreal, hreal, hreal, hreal]
  conv_rhs =>
    rw [show v = TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM vr +
        Complex.I • TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM vi by
          ext x; simp [vr, vi, mul_comm Complex.I, Complex.re_add_im],
      show u = TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ur +
        Complex.I • TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ui by
          ext x; simp [ur, ui, mul_comm Complex.I, Complex.re_add_im],
      hB_add₁, hB_add₂, hB_add₂, hB_smul₁, hB_smul₂, hB_smul₂, hB_smul₁]
  ring_nf; rw [Complex.I_sq]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma monoCLM_prodSMulCLM {A₁ A₂ B₁ B₂ : Opens E} {W₁ W₂ : Opens (E × E)}
    (hW : W₁ ≤ W₂) (hS₁ : (A₁ : Set E) ×ˢ (A₂ : Set E) ⊆ W₁)
    (hS₂ : (B₁ : Set E) ×ˢ (B₂ : Set E) ⊆ W₂)
    (hAB : (A₁ : Set E) ×ˢ (A₂ : Set E) ⊆ (B₁ : Set E) ×ˢ (B₂ : Set E))
    (ψ : 𝓓(A₂, ℝ)) (φ : 𝓓(A₁, ℝ)) :
    TestFunction.monoCLM ℝ (TestFunction.prodSMulCLM ψ hS₁ φ) =
      TestFunction.prodSMulCLM (TestFunction.monoCLM ℝ ψ : 𝓓(B₂, ℝ)) hS₂
        (TestFunction.monoCLM ℝ φ : 𝓓(B₁, ℝ)) := by
  ext ⟨x, y⟩
  simp only [TestFunction.monoCLM_apply, le_rfl, true_and, hW, ↓reduceIte,
    TestFunction.prodSMulCLM_apply]
  by_cases hx : x ∈ A₁
  · by_cases hy : y ∈ A₂
    · have hA₂ : A₂ ≤ B₂ := fun b hb ↦ (hAB (Set.mk_mem_prod hx hb)).2
      have hA₁ : A₁ ≤ B₁ := fun a ha ↦ (hAB (Set.mk_mem_prod ha hy)).1
      simp only [le_rfl, hA₂, hA₁, and_self, ↓reduceIte]
    · split_ifs <;> simp [ψ.zero_on_compl hy]
  · split_ifs <;> simp [φ.zero_on_compl hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma postcomp_ofReal_monoCLM {A B : Opens E} (v : 𝓓(A, ℝ)) :
    TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (TestFunction.monoCLM ℝ v : 𝓓(B, ℝ)) =
      (TestFunction.monoCLM ℝ (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM v) :
        𝓓(B, ℂ)) := by
  ext x; simp only [TestFunction.postcompCLM_apply, Function.comp_apply,
    TestFunction.monoCLM_apply, Complex.ofRealCLM_apply]; split_ifs <;> simp

private lemma exists_global_kernel_of_equiv {Ω : Set E}
    (H : paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω)
    (eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) :
    ∃ K : 𝓓'(⟨interior Ω ×ˢ interior Ω, isOpen_interior.prod isOpen_interior⟩, ℂ),
      ∀ u v : 𝓓(intOpen Ω, ℂ),
        ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (starTest v),
            H (pwOfTestFunc (U := intOpen Ω) interior_subset u)⟫_ℂ =
          Distribution.complexPairing K (prodTestC v u) := by
  let P : Opens (E × E) := ⟨interior Ω ×ˢ interior Ω, isOpen_interior.prod isOpen_interior⟩
  let ι := {p : E // p ∈ interior Ω}
  choose δ hδ_pos hδ_le hK_sub using fun i : ι ↦ exists_local_coord_ball eE i.2
  let V (i : ι) : Opens E :=
    ⟨eE ⁻¹' Metric.ball (eE i.1) (δ i / 2), Metric.isOpen_ball.preimage eE.continuous⟩
  have hiV (i : ι) : i.1 ∈ V i := Metric.mem_ball_self (half_pos (hδ_pos i))
  have hVi_sub (i : ι) : V i ≤ intOpen Ω := fun y hy ↦ hK_sub i ⟨eE y,
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self (hδ_pos i).le) hy),
    eE.symm_apply_apply y⟩
  choose Kloc hKloc using fun p : ι × ι ↦
    exists_schwartzKernel_on_ball H eE (hδ_pos p.1) (hδ_le p.1) (hδ_pos p.2) (hδ_le p.2)
      (hK_sub p.1) (hK_sub p.2)
  let W (p : ι × ι) : Opens (E × E) :=
    ⟨(V p.1 : Set E) ×ˢ (V p.2 : Set E), (V p.1).isOpen.prod (V p.2).isOpen⟩
  have hW_cover : (⨆ p : ι × ι, W p) = P := by
    refine le_antisymm (iSup_le fun p _ hq ↦ ⟨hVi_sub p.1 hq.1, hVi_sub p.2 hq.2⟩) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [Opens.mem_iSup]; exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hiV _, hiV _⟩
  have hcompat : ∀ p q (Φ : 𝓓(W p ⊓ W q, ℝ)),
      Kloc p (TestFunction.monoCLM ℝ Φ) = Kloc q (TestFunction.monoCLM ℝ Φ) := fun p q Φ ↦ by
    have hinf : ((W p ⊓ W q : Opens (E × E)) : Set (E × E)) =
        ((V p.1 ⊓ V q.1 : Opens E) : Set E) ×ˢ ((V p.2 ⊓ V q.2 : Opens E) : Set E) :=
      Set.prod_inter_prod
    refine DFunLike.congr_fun (TestFunction.ext_prodSMulCLM
      (Ω := V p.1 ⊓ V q.1) (O := V p.2 ⊓ V q.2) (V := W p ⊓ W q)
      (T₁ := (Kloc p).comp (TestFunction.monoCLM ℝ))
      (T₂ := (Kloc q).comp (TestFunction.monoCLM ℝ)) hinf fun ψ φ ↦ ?_) Φ
    change Kloc p (TestFunction.monoCLM ℝ _) = Kloc q (TestFunction.monoCLM ℝ _)
    rw [monoCLM_prodSMulCLM inf_le_left hinf.symm.subset Subset.rfl
        (fun _ h ↦ (hinf.symm.subset h).1) ψ φ,
      monoCLM_prodSMulCLM inf_le_right hinf.symm.subset Subset.rfl
        (fun _ h ↦ (hinf.symm.subset h).2) ψ φ, hKloc p, hKloc q]
    have hmono {A B C : Opens E} (hAB : A ≤ B) (hBC : B ≤ C) (f : 𝓓(A, ℝ)) :
        (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ f : 𝓓(B, ℝ)) : 𝓓(C, ℝ)) =
          TestFunction.monoCLM ℝ f := by
      ext z; simp [TestFunction.monoCLM_apply, hAB, hBC, hAB.trans hBC]
    rw [hmono inf_le_left (hVi_sub p.1), hmono inf_le_right (hVi_sub q.1),
      hmono inf_le_left (hVi_sub p.2), hmono inf_le_right (hVi_sub q.2)]
  obtain ⟨(K : 𝓓'(P, ℂ)), hK_glue, -⟩ := Distribution.existsUnique_gluing hW_cover hcompat
  refine ⟨K, fun u v ↦ ?_⟩
  have hcov (w : 𝓓(intOpen Ω, ℂ)) : tsupport (w : E → ℂ) ⊆ ⋃ i : ι, (V i : Set E) :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, w.tsupport_subset hx⟩, hiV _⟩
  obtain ⟨s₁, v_loc, hv_supp, hv_sum, -⟩ := TestFunction.exists_sum_subordinate v
    (fun i : ι ↦ (V i : Set E)) (fun i ↦ (V i).isOpen) (hcov v)
  obtain ⟨s₂, u_loc, hu_supp, hu_sum, -⟩ := TestFunction.exists_sum_subordinate u
    (fun j : ι ↦ (V j : Set E)) (fun j ↦ (V j).isOpen) (hcov u)
  let v_in (i : s₁) : 𝓓(V i.1, ℂ) :=
    ⟨v_loc i, (v_loc i).contDiff, (v_loc i).hasCompactSupport, hv_supp i⟩
  let u_in (j : s₂) : 𝓓(V j.1, ℂ) :=
    ⟨u_loc j, (u_loc j).contDiff, (u_loc j).hasCompactSupport, hu_supp j⟩
  have hprod_sum : prodTestC v u = ∑ i : s₁, ∑ j : s₂,
      TestFunction.monoCLM ℝ (prodTestC (v_in i) (u_in j)) := by
    ext ⟨x, y⟩
    change v x * u y =
      ((∑ i : s₁, ∑ j : s₂, TestFunction.monoCLM ℝ (prodTestC (v_in i) (u_in j)) : 𝓓(P, ℂ)) :
        E × E → ℂ) (x, y)
    rw [show v x = ∑ i : s₁, v_loc i x by
        simpa [FunLike.coe_sum, Finset.sum_apply] using congrArg (· x) hv_sum.symm,
      show u y = ∑ j : s₂, u_loc j y by
        simpa [FunLike.coe_sum, Finset.sum_apply] using congrArg (· y) hu_sum.symm,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, FunLike.coe_sum, Finset.sum_apply, TestFunction.monoCLM_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with h <;> [rfl; exact (h ⟨le_rfl, hW_cover ▸ le_iSup W (i.1, j.1)⟩).elim]
  have hK_pair (i : s₁) (j : s₂) :
      Distribution.complexPairing K (TestFunction.monoCLM ℝ (prodTestC (v_in i) (u_in j))) =
        ⟪pwOfTestFunc (U := intOpen Ω) interior_subset
            (starTest (TestFunction.monoCLM ℝ (v_in i) : 𝓓(intOpen Ω, ℂ))),
          H (pwOfTestFunc (U := intOpen Ω) interior_subset
            (TestFunction.monoCLM ℝ (u_in j) : 𝓓(intOpen Ω, ℂ)))⟫_ℂ := by
    have hcomm (L : ℂ →L[ℝ] ℝ) : TestFunction.postcompCLM (𝕜 := ℝ) L
        (TestFunction.monoCLM ℝ (prodTestC (v_in i) (u_in j)) : 𝓓(P, ℂ)) =
        TestFunction.monoCLM ℝ
          (TestFunction.postcompCLM (𝕜 := ℝ) L (prodTestC (v_in i) (u_in j))) := by
      ext ⟨x, y⟩; simp only [TestFunction.postcompCLM_apply, Function.comp_apply,
        TestFunction.monoCLM_apply]; split_ifs <;> simp [map_zero]
    have hsmul_mono {A : Opens E} (hA : A ≤ intOpen Ω) (c : ℂ) (w : 𝓓(A, ℂ)) :
        (TestFunction.monoCLM ℝ (c • w) : 𝓓(intOpen Ω, ℂ)) =
          c • (TestFunction.monoCLM ℝ w : 𝓓(intOpen Ω, ℂ)) := by
      ext z; simp [TestFunction.monoCLM_apply, hA]
    have hk (w : 𝓓(W (i.1, j.1), ℝ)) : K (TestFunction.monoCLM ℝ w) = Kloc (i.1, j.1) w :=
      DFunLike.congr_fun (hK_glue (i.1, j.1)) w
    rw [Distribution.complexPairing_apply, hcomm Complex.reCLM, hcomm Complex.imCLM, hk, hk,
      ← Distribution.complexPairing_apply]
    exact complexPairing_prodTestC (Kloc (i.1, j.1))
      (fun v' u' ↦ ⟪pwOfTestFunc (U := intOpen Ω) interior_subset
          (starTest (TestFunction.monoCLM ℝ v')),
        H (pwOfTestFunc (U := intOpen Ω) interior_subset (TestFunction.monoCLM ℝ u'))⟫_ℂ)
      (fun _ _ _ ↦ by simp only [map_add, inner_add_left])
      (fun c v' u' ↦ by
        rw [hsmul_mono (hVi_sub i.1),
          show starTest (c • (TestFunction.monoCLM ℝ v' : 𝓓(intOpen Ω, ℂ))) =
            (star c) • starTest (TestFunction.monoCLM ℝ v' : 𝓓(intOpen Ω, ℂ)) by ext x; simp,
          pwOfTestFunc_smul, inner_smul_left, starRingEnd_apply, star_star])
      (fun _ _ _ ↦ by rw [map_add, map_add, map_add, inner_add_right])
      (fun c v' u' ↦ by
        rw [hsmul_mono (hVi_sub j.1), pwOfTestFunc_smul, map_smul, inner_smul_right])
      (fun v' u' ↦ by
        rw [← postcomp_ofReal_monoCLM, ← postcomp_ofReal_monoCLM]; exact hKloc (i.1, j.1) v' u')
      (v_in i) (u_in j)
  rw [hprod_sum]; simp_rw [map_sum, hK_pair]
  conv_lhs =>
    rw [show v = ∑ i : s₁, (TestFunction.monoCLM ℝ (v_in i) : 𝓓(intOpen Ω, ℂ)) from
        hv_sum.symm.trans <| Finset.sum_congr rfl fun i _ ↦ by
          ext x; simp [TestFunction.monoCLM_apply, hVi_sub i.1, v_in],
      show u = ∑ j : s₂, (TestFunction.monoCLM ℝ (u_in j) : 𝓓(intOpen Ω, ℂ)) from
        hu_sum.symm.trans <| Finset.sum_congr rfl fun j _ ↦ by
          ext y; simp [TestFunction.monoCLM_apply, hVi_sub j.1, u_in]]
  simp only [map_sum, inner_sum, sum_inner]; exact Finset.sum_comm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_tube_ball_prod_subset {L : Set E} (hL : IsCompact L) {z₀ : E}
    {Q : Set (E × E)} (hQ : IsOpen Q) (hLQ : L ×ˢ {z₀} ⊆ Q) :
    ∃ ε > 0, (L + Metric.ball (0 : E) ε) ×ˢ Metric.ball z₀ ε ⊆ Q := by
  have h1 (x : L) : ∃ δ > 0, Metric.ball x.1 (2 * δ) ×ˢ Metric.ball z₀ (2 * δ) ⊆ Q := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hQ (x.1, z₀) (hLQ ⟨x.2, rfl⟩)
    refine ⟨r / 2, half_pos hr, fun p hp ↦ hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, mul_div_cancel₀ _ two_ne_zero] at *; exact hp
  choose δ hδ hδ_sub using h1
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun x : L ↦ Metric.ball x.1 (δ x))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ _)⟩
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · simp only [Finset.notMem_empty, Set.iUnion_of_empty] at ht
    have hL0 : L = ∅ := eq_empty_of_subset_empty (ht.trans (by simp))
    subst hL0; exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
  let ε := t.inf' ht_ne δ
  refine ⟨ε, (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hδ x, fun ⟨x, z⟩ ⟨⟨a, ha, b, hb, h⟩, hz⟩ ↦ ?_⟩
  subst h; obtain ⟨x', hx't, hax'⟩ := mem_iUnion₂.mp (ht ha)
  refine hδ_sub x' ⟨?_, Metric.ball_subset_ball
    ((Finset.inf'_le δ hx't).trans (le_mul_of_one_le_left (hδ x').le (by norm_num))) hz⟩
  rw [Metric.mem_ball, dist_eq_norm_sub] at hax' ⊢; rw [mem_ball_zero_iff] at hb
  rw [show a + b - x'.1 = (a - x'.1) + b by abel]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add hax' hb).trans_le (by linarith [Finset.inf'_le δ hx't]))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_iteratedFDeriv_swap (f : E × E → ℝ) (hf : ContDiff ℝ ∞ f) (j : ℕ) (p : E × E) :
    ‖iteratedFDeriv ℝ j (fun q : E × E ↦ f (q.2, q.1)) p‖ ≤ ‖iteratedFDeriv ℝ j f (p.2, p.1)‖ := by
  rw [show (fun q : E × E ↦ f (q.2, q.1)) =
        f ∘ (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hf _ (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans <|
    mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) <| ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦
        by simpa [Prod.norm_def, one_mul] using (max_comm ‖q.2‖ ‖q.1‖).le)

private def integrateSndCLM {Ω : Set E}
    (Q : Opens (E × E)) (hQ : ∀ p ∈ Q, p.1 ∈ interior Ω ∧ p.2 - p.1 ∈ interior Ω) :
    𝓓(Q, ℝ) →L[ℝ] 𝓓(⟨interior Ω + interior Ω, isOpen_interior.add_left⟩, ℝ) :=
  let U₂ : Opens E := ⟨interior Ω + interior Ω, isOpen_interior.add_left⟩
  let integrateK (K : Compacts (E × E)) (hK : (K : Set (E × E)) ⊆ Q) :
      𝓓_{K}(E × E, ℝ) →L[ℝ] 𝓓(U₂, ℝ) :=
    let K₁ : Compacts E := K.map Prod.fst continuous_fst
    let K₂ : Compacts E := K.map Prod.snd continuous_snd
    let hK₂U : (K₂ : Set E) ⊆ U₂ := by
      rintro _ ⟨⟨x, z⟩, hp, rfl⟩
      have hxz := hQ (x, z) (hK hp); exact ⟨x, hxz.1, z - x, hxz.2, add_sub_cancel x z⟩
    let intg (ψ : 𝓓_{K}(E × E, ℝ)) (z : E) : Integrable (fun x : E ↦ ψ (x, z)) volume :=
      (ψ.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact K₁.isCompact fun x hx ↦
          Set.mem_image_of_mem Prod.fst (ψ.support_subset hx))
    let L : 𝓓_{K}(E × E, ℝ) →ₗ[ℝ] 𝓓_{K₂}(E, ℝ) :=
      { toFun := fun φ ↦
          { toFun := fun z ↦ ∫ x : E, φ (x, z)
            contDiff' := by
              rw [show (fun z ↦ ∫ x : E, φ (x, z)) = fun z ↦ ∫ x in K₁, φ (x, z) from funext
                fun z ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
                  φ.zero_on_compl fun hm ↦ hx (Set.mem_image_of_mem Prod.fst hm)).symm]
              exact (φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).parametric_integral
                K₁.isCompact Subset.rfl K₁.isCompact.measure_ne_top
            zero_on_compl' := fun z hz ↦ integral_eq_zero_of_ae (.of_forall fun x ↦
              φ.zero_on_compl fun hm ↦ hz (Set.mem_image_of_mem Prod.snd hm)) }
        map_add' := fun φ₁ φ₂ ↦ ContDiffMapSupportedIn.ext fun z ↦
          integral_add (intg φ₁ z) (intg φ₂ z)
        map_smul' := fun c φ ↦ ContDiffMapSupportedIn.ext fun z ↦ integral_smul c _ }
    let Lclm : 𝓓_{K}(E × E, ℝ) →L[ℝ] 𝓓_{K₂}(E, ℝ) :=
      { toLinearMap := L
        cont := by
          refine WithSeminorms.continuous_of_isBounded
            (ContDiffMapSupportedIn.withSeminorms ℝ (E × E) ℝ ⊤ K)
            (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K₂) L (.of_real fun i ↦ ?_)
          refine ⟨{i}, volume.real (K₁ : Set E), fun φ ↦
            ((L φ).seminorm_le_iff ℝ (mul_nonneg measureReal_nonneg (apply_nonneg _ _)) i).2
              fun _ z _ ↦ ?_⟩
          let F : E → E → ℝ := fun z x ↦ φ (x, z)
          have hF_cd : ContDiff ℝ ∞ F.uncurry := φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
          have hpar := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (μ := (volume : Measure E))
            (s := univ) (t := K₁) isOpen_univ K₁.isCompact.isSeparable K₁.isCompact.measurableSet
            K₁.isCompact.measure_ne_top
            ((hF_cd.contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ).mono (subset_univ _))
            (C := fun j ↦ ContDiffMapSupportedIn.seminorm ℝ (E × E) ℝ ⊤ K j φ)
            fun z' _ x' _ j _ ↦ by
              change ‖ftaylorSeriesWithin ℝ F.uncurry univ (z', x') j‖ ≤ _
              rw [ftaylorSeriesWithin_univ]
              exact (norm_iteratedFDeriv_swap φ φ.contDiff j (z', x')).trans
                (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
          have hderiv := hpar.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := i) (mod_cast le_top)
            uniqueDiffOn_univ (mem_univ z)
          rw [iteratedFDerivWithin_univ] at hderiv
          rw [show (L φ : E → ℝ) = fun w ↦ ∫ x in K₁, F w x from funext fun w ↦
              (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
                φ.zero_on_compl fun hm ↦ hx (Set.mem_image_of_mem Prod.fst hm)).symm, ← hderiv]
          refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on ?_
            (integrableOn_const (C := ContDiffMapSupportedIn.seminorm ℝ (E × E) ℝ ⊤ K i φ)
              K₁.isCompact.measure_ne_top) K₁.isCompact.measurableSet fun x _ ↦ ?_).trans_eq
            (by simp [smul_eq_mul])
          · simp_rw [ftaylorSeriesWithin_univ]
            exact (Continuous.norm <| ((ContinuousMultilinearMap.compContinuousLinearMapL
              (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ E E)).continuous).comp
              ((hF_cd.continuous_iteratedFDeriv (mod_cast le_top)).comp
                (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact
              K₁.isCompact
          · refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
            rw [ftaylorSeriesWithin_univ, Finset.prod_const]
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E E))).trans
              ((norm_iteratedFDeriv_swap φ φ.contDiff i (z, x)).trans
                (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)) }
    (TestFunction.ofSupportedInCLM ℝ hK₂U).comp Lclm
  TestFunction.limitCLM ℝ (fun φ : 𝓓(Q, ℝ) ↦
    let out := integrateK ⟨tsupport φ, φ.hasCompactSupport⟩ φ.tsupport_subset
      (ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure)
    ⟨fun z ↦ ∫ x : E, φ (x, z), out.contDiff, out.hasCompactSupport, out.tsupport_subset⟩)
    integrateK (fun _ _ _ ↦ by ext z; rfl)

/-- **Derivative-symmetry characterization of Hankel operators:** on a convex set `Ω`,
`H : PW(Ω) →L[ℂ] PW(Ω)` is a Hankel operator iff `⟪pwOfTestFunc (∂_e v), H (pwOfTestFunc u)⟫ =
⟪pwOfTestFunc v, H (pwOfTestFunc (∂_e u))⟫` for all `u, v ∈ 𝓓(interior Ω, ℂ)` and `e ∈ E`. -/
theorem isPaleyWienerHankel_iff_forall_lineDeriv {Ω : Set E} (hΩ : Convex ℝ Ω)
    (H : paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω) :
    IsPaleyWienerHankel Ω H ↔
      ∀ (u v : 𝓓(intOpen Ω, ℂ)) (e : E),
        ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} v),
            H (pwOfTestFunc (U := intOpen Ω) interior_subset u)⟫_ℂ =
          ⟪pwOfTestFunc (U := intOpen Ω) interior_subset v,
            H (pwOfTestFunc (U := intOpen Ω) interior_subset (∂_{e} u))⟫_ℂ := by
  refine ⟨isPaleyWienerHankel_imp_forall_lineDeriv, fun hderiv ↦ ?_⟩
  rcases (interior Ω).eq_empty_or_nonempty with hemp | _
  · refine ⟨0, fun u v ↦ ?_⟩
    have hz (w : 𝓓(intOpen Ω, ℂ)) : w = 0 := TestFunction.ext fun _ ↦
      image_eq_zero_of_notMem_tsupport (fun hx ↦ hemp.subset (w.tsupport_subset hx))
    rw [hz u, hz v, Distribution.complexPairing_apply]; simp
  obtain ⟨K, hK⟩ := exists_global_kernel_of_equiv H (coordEquiv E)
  let P : Opens (E × E) :=
    ⟨(intOpen Ω : Set E) ×ˢ (intOpen Ω : Set E), isOpen_interior.prod isOpen_interior⟩
  let A := shearEquiv E
  let Q : Opens (E × E) := ⟨A.symm ⁻¹' (P : Set (E × E)), P.isOpen.preimage A.symm.continuous⟩
  have hQP : MapsTo A.symm Q P := fun _ hp ↦ hp
  let M : 𝓓'(Q, ℂ) := Distribution.transportCLM A.symm hQP K
  have hfdE {U : Opens E} (g : 𝓓(U, ℝ)) (p : E) :=
    ((g.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero p).hasFDerivAt
  have hfdP {U : Opens (E × E)} (g : 𝓓(U, ℝ)) (p : E × E) :=
    ((g.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero p).hasFDerivAt
  have hK_deriv (w : E) : ∂_{((w, -w) : E × E)} K = 0 := by
    refine TestFunction.ext_prodSMulCLM (Ω := intOpen Ω) (O := intOpen Ω) (V := P)
      (by ext ⟨x, y⟩; rfl) fun u v ↦ ?_
    simp only [zero_apply, Distribution.lineDerivOp_apply_apply]
    let ofR := Complex.ofRealCLM
    have hPsub : ((intOpen Ω : Set E) ×ˢ (intOpen Ω : Set E)) ⊆ P := subset_rfl
    have hld : ∂_{((w, -w) : E × E)} (TestFunction.prodSMulCLM u hPsub v) =
        TestFunction.prodSMulCLM u hPsub (∂_{w} v) -
          TestFunction.prodSMulCLM (∂_{w} u) hPsub v := by
      ext ⟨x, y⟩
      rw [TestFunction.lineDerivOp_apply, FunLike.coe_sub, Pi.sub_apply,
        TestFunction.prodSMulCLM_apply, TestFunction.prodSMulCLM_apply,
        TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_apply]
      have hp_fd := (((hfdE u y).comp (x, y) (ContinuousLinearMap.snd ℝ E E).hasFDerivAt).smul
        ((hfdE v x).comp (x, y) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt)).hasLineDerivAt
        (w, -w)
      rw [show ⇑(TestFunction.prodSMulCLM u hPsub v) = (⇑u ∘ Prod.snd) * (⇑v ∘ Prod.fst) from
        funext fun p ↦ by rw [TestFunction.prodSMulCLM_apply]; rfl]
      simpa [smul_eq_mul, mul_comm, sub_eq_add_neg, mul_neg,
        ((hfdE v x).hasLineDerivAt w).lineDeriv, ((hfdE u y).hasLineDerivAt w).lineDeriv, map_neg]
        using hp_fd.lineDeriv
    have hK_real (a b : 𝓓(intOpen Ω, ℝ)) : K (TestFunction.prodSMulCLM b hPsub a) =
        ⟪pwOfTestFunc (U := intOpen Ω) interior_subset (starTest (TestFunction.postcompCLM ofR a)),
          H (pwOfTestFunc (U := intOpen Ω) interior_subset
            (TestFunction.postcompCLM ofR b))⟫_ℂ := by
      have hc := hK (TestFunction.postcompCLM ofR b) (TestFunction.postcompCLM ofR a)
      rw [show prodTestC (TestFunction.postcompCLM ofR a) (TestFunction.postcompCLM ofR b) =
          TestFunction.postcompCLM ofR (TestFunction.prodSMulCLM b hPsub a) by
          ext p; change (a p.1 : ℂ) * (b p.2 : ℂ) = _; simp [ofR, mul_comm],
        Distribution.complexPairing_postcompCLM_ofRealCLM] at hc; exact hc.symm
    have hpost (f : 𝓓(intOpen Ω, ℝ)) :
        TestFunction.postcompCLM ofR (∂_{w} f) = ∂_{w} (TestFunction.postcompCLM ofR f) := by
      simp only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ]
      exact (TestFunction.lineDerivCLM_postcompCLM ofR w f).symm
    rw [map_neg, hld, map_sub, neg_eq_zero, sub_eq_zero, hK_real (∂_{w} v) u,
      hK_real v (∂_{w} u), hpost v, hpost u, starTest_lineDerivOp]
    exact hderiv (TestFunction.postcompCLM ofR u) (starTest (TestFunction.postcompCLM ofR v)) w
  have hM_deriv (w : E) : ∂_{((w, 0) : E × E)} M = 0 := by
    ext Φ; rw [zero_apply, Distribution.lineDerivOp_apply_apply]
    have htr : A.symm.transportTestFunction hQP (∂_{((w, 0) : E × E)} Φ) =
        ∂_{((w, -w) : E × E)} (A.symm.transportTestFunction hQP Φ) := by
      ext ⟨x, y⟩; rw [ContinuousLinearEquiv.transportTestFunction_apply,
        TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_apply]
      have hA_fd := ((hfdP Φ (A (x, y))).comp (x, y) A.hasFDerivAt).hasLineDerivAt (w, -w)
      have hΦw : lineDeriv ℝ (⇑Φ) (A (x, y)) (w, 0) =
          (fderiv ℝ (⇑Φ) (A (x, y))) (A (w, -w)) := by
        rw [show A (w, -w) = (w, 0) by simp [A, shearEquiv]]
        exact ((hfdP Φ (A (x, y))).hasLineDerivAt (w, 0)).lineDeriv
      change lineDeriv ℝ (⇑Φ) (A (x, y)) (w, 0) = _; rw [hΦw]
      rw [show ⇑(A.symm.transportTestFunction hQP Φ) = fun p ↦ Φ (A p) from
        funext fun p ↦ by rw [ContinuousLinearEquiv.transportTestFunction_apply]; rfl]
      simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hA_fd.lineDeriv.symm
    have hk := DFunLike.congr_fun (hK_deriv w) (A.symm.transportTestFunction hQP Φ)
    rw [zero_apply, Distribution.lineDerivOp_apply_apply, map_neg, neg_eq_zero] at hk
    rw [map_neg, Distribution.transportCLM_apply, htr, hk, neg_zero]
  let U₂ : Opens E := ⟨interior Ω + interior Ω, isOpen_interior.add_left⟩
  have hQ_mem : ∀ p ∈ Q, p.1 ∈ interior Ω ∧ p.2 - p.1 ∈ interior Ω := fun _ hp ↦ hp
  let ι := {p : E × E // p ∈ (Q : Set (E × E))}
  choose r hr_pos hr_sub using fun i : ι ↦ Metric.isOpen_iff.mp Q.isOpen i.1 i.2
  let B₁ (i : ι) : Opens E := ⟨Metric.ball i.1.1 (r i), Metric.isOpen_ball⟩
  let B₂ (i : ι) : Opens E := ⟨Metric.ball i.1.2 (r i), Metric.isOpen_ball⟩
  have hrect (i : ι) : (B₁ i : Set E) ×ˢ (B₂ i : Set E) ⊆ Q := fun _ hp ↦
    hr_sub i (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact hp)
  choose χ _ _ hχ_int using fun i : ι ↦
    TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (μ := (volume : Measure E))
      (B₁ i).isOpen ⟨i.1.1, Metric.mem_ball_self (hr_pos i)⟩ Subset.rfl
  let eSwap : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.prodComm ℝ E E
  let Qswap : Opens (E × E) := ⟨eSwap ⁻¹' (Q : Set (E × E)), Q.isOpen.preimage eSwap.continuous⟩
  have hQswap : MapsTo eSwap Qswap Q := fun _ h ↦ h
  have hrect_swap (i : ι) : (B₂ i : Set E) ×ˢ (B₁ i : Set E) ⊆ Qswap := fun _ hp ↦
    hrect i ⟨hp.2, hp.1⟩
  let Λ_loc (i : ι) : 𝓓'(B₂ i, ℂ) :=
    (TestFunction.prodSMulCLM (χ i) (hrect_swap i)).precompCompactConvergenceCLM ℂ
      (Distribution.transportCLM eSwap hQswap M)
  have hΛ_loc (i : ι) (φ₂ : 𝓓(B₂ i, ℝ)) :
      Λ_loc i φ₂ = M (TestFunction.prodSMulCLM φ₂ (hrect i) (χ i)) := by
    change (Distribution.transportCLM eSwap hQswap M)
      (TestFunction.prodSMulCLM (χ i) (hrect_swap i) φ₂) = _
    rw [Distribution.transportCLM_apply]; apply congrArg M; ext ⟨x, z⟩
    rw [ContinuousLinearEquiv.transportTestFunction_apply, TestFunction.prodSMulCLM_apply,
      TestFunction.prodSMulCLM_apply]; simp [eSwap, mul_comm]
  have hslice_const {U₁ U₂' : Opens E} (hU_conn : IsConnected (U₁ : Set E))
      (hU_sub : (U₁ : Set E) ×ˢ (U₂' : Set E) ⊆ Q) (φ₂ : 𝓓(U₂', ℝ)) :
      ∃ c : ℂ, ∀ φ₁ : 𝓓(U₁, ℝ), M (TestFunction.prodSMulCLM φ₂ hU_sub φ₁) = (∫ x, φ₁ x) • c := by
    let Tslice : 𝓓'(U₁, ℂ) := (TestFunction.prodSMulCLM φ₂ hU_sub).precompCompactConvergenceCLM ℂ M
    have hTslice (w : E) : ∂_{w} Tslice = 0 := by
      ext φ₁; rw [zero_apply, Distribution.lineDerivOp_apply_apply]
      change M (TestFunction.prodSMulCLM φ₂ hU_sub (-∂_{w} φ₁)) = 0
      have hld : TestFunction.prodSMulCLM φ₂ hU_sub (∂_{w} φ₁) =
          ∂_{((w, 0) : E × E)} (TestFunction.prodSMulCLM φ₂ hU_sub φ₁) := by
        ext ⟨x, z⟩; rw [TestFunction.lineDerivOp_apply, TestFunction.prodSMulCLM_apply,
          TestFunction.lineDerivOp_apply]
        have hsm := (((hfdE φ₂ z).comp (x, z) (ContinuousLinearMap.snd ℝ E E).hasFDerivAt).smul
          ((hfdE φ₁ x).comp (x, z) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt)).hasLineDerivAt
          (w, 0)
        rw [show ⇑(TestFunction.prodSMulCLM φ₂ hU_sub φ₁) = (⇑φ₂ ∘ Prod.snd) * (⇑φ₁ ∘ Prod.fst) from
          funext fun p ↦ by rw [TestFunction.prodSMulCLM_apply]; rfl]
        simpa [smul_eq_mul, ((hfdE φ₁ x).hasLineDerivAt w).lineDeriv] using hsm.lineDeriv.symm
      have hm := DFunLike.congr_fun (hM_deriv w) (TestFunction.prodSMulCLM φ₂ hU_sub φ₁)
      rw [zero_apply, Distribution.lineDerivOp_apply_apply, map_neg, neg_eq_zero] at hm
      simpa [hld] using hm
    obtain ⟨c, hc, -⟩ := Tslice.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero
      (volume : Measure E) hU_conn hTslice
    refine ⟨c, fun φ₁ ↦ ?_⟩
    change Tslice φ₁ = _; rw [hc, Distribution.ofFun_apply (locallyIntegrableOn_const c)]
    simp [integral_mul_const, integral_complex_ofReal]
  have hconst_rect {U₁ U₂' : Opens E} (hU_conn : IsConnected (U₁ : Set E))
      (hU_sub : (U₁ : Set E) ×ˢ (U₂' : Set E) ⊆ Q) (φ₂ : 𝓓(U₂', ℝ))
      (ψ₁ ψ₂ : 𝓓(U₁, ℝ)) (h1 : ∫ x, ψ₁ x = 1) (h2 : ∫ x, ψ₂ x = 1) :
      M (TestFunction.prodSMulCLM φ₂ hU_sub ψ₁) = M (TestFunction.prodSMulCLM φ₂ hU_sub ψ₂) := by
    obtain ⟨c, hc⟩ := hslice_const hU_conn hU_sub φ₂; rw [hc ψ₁, hc ψ₂, h1, h2]
  have hB₂_cov : (⨆ i : ι, B₂ i) = U₂ := by
    refine le_antisymm (iSup_le fun i z hz ↦ ?_) fun z ⟨x, hx, y, hy, hxy⟩ ↦ ?_
    · have hxz := hQ_mem (i.1.1, z) (hrect i ⟨Metric.mem_ball_self (hr_pos i), hz⟩)
      exact ⟨i.1.1, hxz.1, z - i.1.1, hxz.2, add_sub_cancel _ _⟩
    · rw [Opens.mem_iSup]
      have hxz : (x, z) ∈ (Q : Set (E × E)) :=
        show x ∈ interior Ω ∧ z - x ∈ interior Ω from ⟨hx, by simpa [← hxy] using hy⟩
      exact ⟨⟨(x, z), hxz⟩, Metric.mem_ball_self (hr_pos ⟨(x, z), hxz⟩)⟩
  have hcompat_Λ : ∀ i j (φ : 𝓓(B₂ i ⊓ B₂ j, ℝ)),
      Λ_loc i (TestFunction.monoCLM ℝ φ) = Λ_loc j (TestFunction.monoCLM ℝ φ) := by
    intro i j φ; let Bij := B₂ i ⊓ B₂ j
    have htube (z₀ : {z : E // z ∈ (Bij : Set E)}) :
        ∃ ε > 0, (segment ℝ i.1.1 j.1.1 + Metric.ball (0 : E) ε) ×ˢ Metric.ball z₀.1 ε ⊆ Q := by
      refine exists_tube_ball_prod_subset
        (by rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)) Q.isOpen ?_
      rintro ⟨x, _⟩ ⟨⟨t, s, ht, hs, hts, rfl⟩, rfl⟩
      have hzi := hQ_mem (i.1.1, z₀.1) (hrect i ⟨Metric.mem_ball_self (hr_pos i), z₀.2.1⟩)
      have hzj := hQ_mem (j.1.1, z₀.1) (hrect j ⟨Metric.mem_ball_self (hr_pos j), z₀.2.2⟩)
      refine ⟨hΩ.interior hzi.1 hzj.1 ht hs hts, ?_⟩
      change z₀.1 - (t • i.1.1 + s • j.1.1) ∈ interior Ω
      rw [show z₀.1 - (t • i.1.1 + s • j.1.1) = t • (z₀.1 - i.1.1) + s • (z₀.1 - j.1.1) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hts, one_smul]]
      exact hΩ.interior hzi.2 hzj.2 ht hs hts
    choose ε hε hε_sub using htube
    let Vz (z₀ : {z : E // z ∈ (Bij : Set E)}) : Opens E :=
      ⟨Metric.ball z₀.1 (ε z₀), Metric.isOpen_ball⟩ ⊓ Bij
    obtain ⟨s, φ_loc, hφ_supp, hφ_sum, -⟩ := TestFunction.exists_sum_subordinate φ
      (fun z₀ ↦ (Vz z₀ : Set E)) (fun z₀ ↦ (Vz z₀).isOpen) fun z hz ↦
        mem_iUnion.mpr
          ⟨⟨z, φ.tsupport_subset hz⟩, Metric.mem_ball_self (hε _), φ.tsupport_subset hz⟩
    let φ_in (k : s) : 𝓓(Vz k.1, ℝ) :=
      ⟨φ_loc k, (φ_loc k).contDiff, (φ_loc k).hasCompactSupport, hφ_supp k⟩
    have hloc (z₀ : {z : E // z ∈ (Bij : Set E)}) (ψz : 𝓓(Vz z₀, ℝ)) :
        Λ_loc i (TestFunction.monoCLM ℝ ψz) = Λ_loc j (TestFunction.monoCLM ℝ ψz) := by
      let U₁ : Opens E :=
        ⟨segment ℝ i.1.1 j.1.1 + Metric.ball (0 : E) (ε z₀), Metric.isOpen_ball.add_left⟩
      have hU₁_conn : IsConnected (U₁ : Set E) :=
        ⟨⟨i.1.1, i.1.1, left_mem_segment ℝ _ _, 0, Metric.mem_ball_self (hε z₀), add_zero _⟩,
          ((convex_segment _ _).add (convex_ball _ _)).isPreconnected⟩
      have hU₁_sub : (U₁ : Set E) ×ˢ (Vz z₀ : Set E) ⊆ Q :=
        (prod_mono Subset.rfl inter_subset_left).trans (hε_sub z₀)
      have hBi_sub : (B₁ i : Set E) ×ˢ (Vz z₀ : Set E) ⊆ Q :=
        (prod_mono Subset.rfl (inter_subset_right.trans inf_le_left)).trans (hrect i)
      have hBj_sub : (B₁ j : Set E) ×ˢ (Vz z₀ : Set E) ⊆ Q :=
        (prod_mono Subset.rfl (inter_subset_right.trans inf_le_right)).trans (hrect j)
      obtain ⟨η₁, _, _, hη₁_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤)
        (μ := (volume : Measure E)) (B₁ i ⊓ U₁).isOpen ⟨i.1.1, Metric.mem_ball_self (hr_pos i),
          i.1.1, left_mem_segment ℝ _ _, 0, Metric.mem_ball_self (hε z₀), add_zero _⟩ Subset.rfl
      obtain ⟨η₂, _, _, hη₂_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤)
        (μ := (volume : Measure E)) (B₁ j ⊓ U₁).isOpen ⟨j.1.1, Metric.mem_ball_self (hr_pos j),
          j.1.1, right_mem_segment ℝ _ _, 0, Metric.mem_ball_self (hε z₀), add_zero _⟩ Subset.rfl
      have hps {B₁' B₂' : Opens E}
          (h1 : (B₁' : Set E) ×ˢ (Vz z₀ : Set E) ⊆ Q) (h2 : (B₂' : Set E) ×ˢ (Vz z₀ : Set E) ⊆ Q)
          (η : 𝓓(B₁' ⊓ U₁, ℝ)) (hB1 : B₁' ⊓ U₁ ≤ B₁') (hB2 : B₁' ⊓ U₁ ≤ B₂') :
          TestFunction.prodSMulCLM ψz h1 (TestFunction.monoCLM ℝ η : 𝓓(B₁', ℝ)) =
            TestFunction.prodSMulCLM ψz h2 (TestFunction.monoCLM ℝ η : 𝓓(B₂', ℝ)) := by
        ext ⟨x, z⟩; simp [TestFunction.prodSMulCLM_apply, TestFunction.monoCLM_apply, hB1, hB2]
      have hps_loc {m : ι} (hm : Vz z₀ ≤ B₂ m) (hm' : (B₁ m : Set E) ×ˢ (Vz z₀ : Set E) ⊆ Q) :
          TestFunction.prodSMulCLM (TestFunction.monoCLM ℝ ψz : 𝓓(B₂ m, ℝ)) (hrect m) (χ m) =
            TestFunction.prodSMulCLM ψz hm' (χ m) := by
        ext ⟨x, z⟩; simp [TestFunction.prodSMulCLM_apply, TestFunction.monoCLM_apply, hm]
      have hi_le : Vz z₀ ≤ B₂ i := inter_subset_right.trans inf_le_left
      have hj_le : Vz z₀ ≤ B₂ j := inter_subset_right.trans inf_le_right
      rw [hΛ_loc i, hps_loc hi_le hBi_sub,
        hconst_rect ((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr (hr_pos i)))
          hBi_sub ψz (χ i) (TestFunction.monoCLM ℝ η₁) (hχ_int i)
          (by simpa [TestFunction.monoCLM_apply, inf_le_left] using hη₁_int),
        hps hBi_sub hU₁_sub η₁ inf_le_left inf_le_right,
        hconst_rect hU₁_conn hU₁_sub ψz (TestFunction.monoCLM ℝ η₁) (TestFunction.monoCLM ℝ η₂)
          (by simpa [TestFunction.monoCLM_apply, inf_le_right] using hη₁_int)
          (by simpa [TestFunction.monoCLM_apply, inf_le_right] using hη₂_int),
        (hps hBj_sub hU₁_sub η₂ inf_le_left inf_le_right).symm,
        hconst_rect ((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr (hr_pos j)))
          hBj_sub ψz (TestFunction.monoCLM ℝ η₂) (χ j)
          (by simpa [TestFunction.monoCLM_apply, inf_le_left] using hη₂_int) (hχ_int j),
        ← hps_loc hj_le hBj_sub, ← hΛ_loc j]
    have hmono_trans (k : s) (m : ι) (hm : Bij ≤ B₂ m) :
        (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ (φ_in k) : 𝓓(Bij, ℝ)) : 𝓓(B₂ m, ℝ)) =
          TestFunction.monoCLM ℝ (φ_in k) := by
      ext z; simp [TestFunction.monoCLM_apply, hm, show Vz k.1 ≤ Bij from inf_le_right,
        show Vz k.1 ≤ B₂ m from inf_le_right.trans hm]
    rw [show φ = ∑ k : s, TestFunction.monoCLM ℝ (φ_in k) from hφ_sum.symm.trans <|
        Finset.sum_congr rfl fun k _ ↦ by
          ext z; simp [TestFunction.monoCLM_apply, show Vz k.1 ≤ B₂ i ⊓ B₂ j from inf_le_right,
            φ_in],
      map_sum, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmono_trans k i inf_le_left, hmono_trans k j inf_le_right]; exact hloc k.1 (φ_in k)
  obtain ⟨(Λ : 𝓓'(U₂, ℂ)), hΛ_glue, -⟩ := Distribution.existsUnique_gluing hB₂_cov hcompat_Λ
  let intSnd := integrateSndCLM Q hQ_mem
  have hM_eq (Φ : 𝓓(Q, ℝ)) : M Φ = Λ (intSnd Φ) := by
    let WQ (i : ι) : Opens (E × E) :=
      ⟨(B₁ i : Set E) ×ˢ (B₂ i : Set E), (B₁ i).isOpen.prod (B₂ i).isOpen⟩
    obtain ⟨s, Φ_loc, hΦ_supp, hΦ_sum, -⟩ := TestFunction.exists_sum_subordinate Φ
      (fun i : ι ↦ (WQ i : Set (E × E))) (fun i ↦ (WQ i).isOpen) fun p hp ↦
        mem_iUnion.mpr ⟨⟨p, Φ.tsupport_subset hp⟩, Metric.mem_ball_self (hr_pos _),
          Metric.mem_ball_self (hr_pos _)⟩
    let Φ_in (k : s) : 𝓓(WQ k.1, ℝ) :=
      ⟨Φ_loc k, (Φ_loc k).contDiff, (Φ_loc k).hasCompactSupport, hΦ_supp k⟩
    have hrect_eq (i : ι) : (M : 𝓓(Q, ℝ) →L[ℝ] ℂ).comp
          (TestFunction.monoCLM ℝ : 𝓓(WQ i, ℝ) →L[ℝ] 𝓓(Q, ℝ)) =
        ((Λ : 𝓓(U₂, ℝ) →L[ℝ] ℂ).comp intSnd).comp
          (TestFunction.monoCLM ℝ : 𝓓(WQ i, ℝ) →L[ℝ] 𝓓(Q, ℝ)) := by
      refine TestFunction.ext_prodSMulCLM (Ω := B₁ i) (O := B₂ i) (V := WQ i)
        (by ext ⟨x, z⟩; simp [WQ]) fun φ₂ φ₁ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      have hsub : (B₁ i : Set E) ×ˢ (B₂ i : Set E) ⊆ WQ i := Subset.rfl
      have hm1 : TestFunction.monoCLM ℝ (TestFunction.prodSMulCLM φ₂ hsub φ₁) =
          TestFunction.prodSMulCLM φ₂ (hrect i) φ₁ := by
        ext ⟨x, z⟩; simp [TestFunction.monoCLM_apply, show WQ i ≤ Q from hrect i,
          TestFunction.prodSMulCLM_apply]
      have hm2 : intSnd (TestFunction.monoCLM ℝ (TestFunction.prodSMulCLM φ₂ hsub φ₁)) =
          (∫ x : E, φ₁ x) • (TestFunction.monoCLM ℝ φ₂ : 𝓓(U₂, ℝ)) := by
        ext z; change (∫ x : E, (TestFunction.monoCLM ℝ
          (TestFunction.prodSMulCLM φ₂ hsub φ₁)) (x, z)) = _
        simp [TestFunction.monoCLM_apply, show WQ i ≤ Q from hrect i, hB₂_cov ▸ le_iSup B₂ i,
          integral_mul_const, smul_eq_mul, mul_comm]
      change M (TestFunction.monoCLM ℝ _) = Λ (intSnd (TestFunction.monoCLM ℝ _))
      rw [hm2, hm1, map_smul]
      obtain ⟨c, hc⟩ := hslice_const
        ((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr (hr_pos i))) (hrect i) φ₂
      rw [hc φ₁, show c = Λ (TestFunction.monoCLM ℝ φ₂) from by
        have h1 := hc (χ i); rw [hχ_int i, one_smul, ← hΛ_loc i] at h1
        exact h1.symm.trans (congrArg (fun T : 𝓓'(B₂ i, ℂ) ↦ T φ₂) (hΛ_glue i)).symm]
    rw [show Φ = ∑ k : s, TestFunction.monoCLM ℝ (Φ_in k) from hΦ_sum.symm.trans <|
      Finset.sum_congr rfl fun k _ ↦ by
        ext p; simp [TestFunction.monoCLM_apply, show WQ k.1 ≤ Q from hrect k.1, Φ_in],
      map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ DFunLike.congr_fun (hrect_eq k.1) (Φ_in k)
  refine ⟨Λ, fun u v ↦ ?_⟩
  have h1 := hK u (starTest v); rw [show starTest (starTest v) = v by ext x; simp] at h1; rw [h1]
  have hPQ : MapsTo A P Q := fun p hp ↦ by
    change A.symm (A p) ∈ (P : Set (E × E)); rwa [A.symm_apply_apply]
  let ΦC : 𝓓(Q, ℂ) := A.transportTestFunction hPQ (prodTestC (starTest v) u)
  have hint_part (L : ℂ →L[ℝ] ℝ) : intSnd (TestFunction.postcompCLM (𝕜 := ℝ) L ΦC) =
      TestFunction.postcompCLM (𝕜 := ℝ) L (testConv (starTest v) u) := by
    ext z; change (∫ x : E, L (ΦC (x, z))) = L (∫ x : E, starTest v x * u (z - x))
    rw [show (fun x ↦ L (ΦC (x, z))) = fun x ↦ L (starTest v x * u (z - x)) from funext fun x ↦ by
      dsimp only [ΦC]; rw [ContinuousLinearEquiv.transportTestFunction_apply,
        show A.symm (x, z) = (x, z - x) from rfl]; rfl]
    exact L.integral_comp_comm (testConv_integrable (starTest v) u z)
  rw [show Distribution.complexPairing K (prodTestC (starTest v) u) =
      Distribution.complexPairing M ΦC from by
        rw [Distribution.complexPairing_transportCLM]; congr 1; ext ⟨x, y⟩; simp [ΦC],
    Distribution.complexPairing_apply, Distribution.complexPairing_apply,
    hM_eq, hM_eq, hint_part Complex.reCLM, hint_part Complex.imCLM]

/-- **Operator-norm closedness of Hankel operators:** for any convex set `Ω ⊆ E`, the subspace
of Hankel operators on `PW(Ω)` is closed in the operator norm topology. -/
theorem isClosed_setOf_isPaleyWienerHankel {Ω : Set E} (hΩ : Convex ℝ Ω) :
    IsClosed {H : paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω |
      IsPaleyWienerHankel Ω H} := by
  simp_rw [isPaleyWienerHankel_iff_forall_lineDeriv hΩ, Set.ofPred_forall]
  have hc (w : 𝓓(intOpen Ω, ℂ)) : Continuous fun H : paleyWienerSubmodule Ω →L[ℂ]
      paleyWienerSubmodule Ω ↦ H (pwOfTestFunc (U := intOpen Ω) interior_subset w) :=
    (ContinuousLinearMap.apply ℂ _ (pwOfTestFunc (U := intOpen Ω) interior_subset w)).continuous
  exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun e ↦ isClosed_eq
    (Continuous.inner continuous_const (hc u)) (Continuous.inner continuous_const (hc (∂_{e} u)))

end DistributionalCharacterization

end Lp
end MeasureTheory
