module

public import PaperLib.Analysis.PDE.BesselSchrodinger
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Linear Schrödinger Equations with Bounded Real Potentials on `L²`

Global well-posedness, Stone–Duhamel equivalence, strong domain differentiability, and exact `L²`
norm conservation for the time-dependent linear Schrödinger initial value problem
`i ∂_t u + Δ u = V(x) u`, `u(0) = u₀`, with essentially bounded real potential
`V ∈ L^∞(E, ℝ)` and initial state `u₀ ∈ L²(E, ℂ)` on any finite-dimensional real inner product
space `E` (specializing automatically to `E = ℝ`).

## Main declarations

* `SchrodingerPotential.potentialMulCLM`, `SchrodingerPotential.potentialMulCLM_apply_ae`,
  `SchrodingerPotential.isSelfAdjoint_potentialMulCLM`,
  `SchrodingerPotential.norm_potentialMulCLM_apply_le`,
  `SchrodingerPotential.norm_potentialMulCLM_le`, `SchrodingerPotential.potentialMulCLM_zero`:
  bounded self-adjoint multiplication operator `f ↦ V · f` on `L²(E, ℂ)` for `V ∈ L^∞(E, ℝ)`.
* `SchrodingerPotential.isStronglyContinuousIsometricGroup_schrodingerPropagator`,
  `SchrodingerPotential.freeSchrodingerOp`, `SchrodingerPotential.isSelfAdjoint_freeSchrodingerOp`,
  `SchrodingerPotential.isClosed_freeSchrodingerOp`,
  `SchrodingerPotential.dense_freeSchrodingerOp_domain`,
  `SchrodingerPotential.isNonnegative_freeSchrodingerOp`,
  `SchrodingerPotential.schwartz_toLp_mem_freeSchrodingerOp_domain`,
  `SchrodingerPotential.freeSchrodingerOp_schwartz_toLp`,
  `SchrodingerPotential.realSpectralPVM_freeSchrodingerOp`,
  `SchrodingerPotential.integral_expISymbol_neg_freeSchrodingerOp`,
  `SchrodingerPotential.pvmUnitaryGroup_freeSchrodingerOp_neg_apply`,
  `SchrodingerPotential.pvmUnitaryGroup_freeSchrodingerOp_neg`:
  maximal self-adjoint free Schrödinger operator `H₀ = -Δ` on `L²(E, ℂ)` and identification of its
  negated Stone unitary group with `TauCeti.schrodingerPropagator ℂ`.
* `SchrodingerPotential.schrodingerHamiltonian`,
  `SchrodingerPotential.schrodingerHamiltonian_domain`,
  `SchrodingerPotential.isSelfAdjoint_schrodingerHamiltonian`,
  `SchrodingerPotential.isClosed_schrodingerHamiltonian`,
  `SchrodingerPotential.dense_schrodingerHamiltonian_domain`,
  `SchrodingerPotential.schrodingerGroup`,
  `SchrodingerPotential.pvmUnitaryGroup_schrodingerHamiltonian_neg_apply`,
  `SchrodingerPotential.schrodingerGroup_zero`, `SchrodingerPotential.schrodingerGroup_add`,
  `SchrodingerPotential.adjoint_schrodingerGroup`,
  `SchrodingerPotential.inner_schrodingerGroup_apply`,
  `SchrodingerPotential.norm_schrodingerGroup_apply`,
  `SchrodingerPotential.continuous_schrodingerGroup_apply`,
  `SchrodingerPotential.isStronglyContinuousIsometricGroup_schrodingerGroup`,
  `SchrodingerPotential.schrodingerGroup_mem_domain`,
  `SchrodingerPotential.hasDerivAt_schrodingerGroup_of_mem_domain`:
  Kato–Rellich self-adjoint perturbed Hamiltonian `H_V = -Δ + V` and its unitary `C₀`-group
  `U_V(t) = exp(-i t H_V)`.
* `SchrodingerPotential.IsMildSchrodingerPotentialSol`,
  `SchrodingerPotential.IsGlobalMildSchrodingerPotentialSol`,
  `SchrodingerPotential.isGlobalMildSchrodingerPotentialSol_schrodingerGroup`,
  `SchrodingerPotential.isMildSchrodingerPotentialSol_schrodingerGroup`,
  `SchrodingerPotential.eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol`,
  `SchrodingerPotential.eq_schrodingerGroup_of_isGlobalMildSchrodingerPotentialSol`,
  `SchrodingerPotential.existsUnique_isMildSchrodingerPotentialSol`,
  `SchrodingerPotential.existsUnique_isGlobalMildSchrodingerPotentialSol`,
  `SchrodingerPotential.existsUnique_continuousMap_Ici_isMildSchrodingerPotentialSol`,
  `SchrodingerPotential.norm_eq_of_isMildSchrodingerPotentialSol`,
  `SchrodingerPotential.norm_eq_of_isGlobalMildSchrodingerPotentialSol`,
  `SchrodingerPotential.norm_sub_eq_of_isMildSchrodingerPotentialSol`,
  `SchrodingerPotential.hasDerivWithinAt_isMildSchrodingerPotentialSol_of_mem_domain`,
  `SchrodingerPotential.hasDerivAt_isMildSchrodingerPotentialSol_of_mem_domain`,
  `SchrodingerPotential.hasDerivAt_isGlobalMildSchrodingerPotentialSol_of_mem_domain`:
  global existence, uniqueness, Stone–Duhamel equivalence, exact `L²`-norm conservation, and strong
  differentiability on `D(H_V)`.
* `SchrodingerPotential.exists_mildSchrodingerPotentialSol_cos_wavePacket_real`,
  `SchrodingerPotential.exists_classicalSchrodingerPotentialSol_cos_gaussian_real`,
  `SchrodingerPotential.exists_not_isMildSchrodingerPotentialSol_const_real`,
  `SchrodingerPotential.exists_duhamelMild_dissipative_norm_strict_decay_real`:
  positive and negative non-vacuity and sharpness witnesses on `E = ℝ`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology FourierTransform
open scoped ENNReal NNReal InnerProductSpace SchwartzMap Laplacian LinearPMap

namespace SchrodingerPotential

open TauCeti.PDE

/-! ### Bounded real potential multiplication on `L²` -/

section PotentialMul

variable {E : Type*} [MeasureSpace E]

private lemma ae_norm_le_toReal_eLpNorm_top {V : E → ℝ} (hV : MemLp V ∞ (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ (eLpNorm V ∞ (volume : Measure E)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with x hx
  rw [← eLpNorm_exponent_top hV.aestronglyMeasurable, ← ofReal_norm] at hx
  exact (ENNReal.toReal_mono hV.eLpNorm_lt_top.ne hx).trans_eq'
    (ENNReal.toReal_ofReal (norm_nonneg (V x)))

private lemma memLp_potentialMul {V : E → ℝ} (hV : MemLp V ∞ (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun x ↦ (V x : ℂ) * f x) 2 (volume : Measure E) :=
  ((Lp.memLp f).norm.const_mul (eLpNorm V ∞ (volume : Measure E)).toReal).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f))
    (by
      filter_upwards [ae_norm_le_toReal_eLpNorm_top hV] with x hx
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma eLpNorm_potentialMul_le {V : E → ℝ} (hV : MemLp V ∞ (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (fun x ↦ (V x : ℂ) * f x) 2 (volume : Measure E) ≤
      eLpNorm V ∞ (volume : Measure E) * eLpNorm (f : E → ℂ) 2 (volume : Measure E) := by
  let C : ℝ := (eLpNorm V ∞ (volume : Measure E)).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hC_eq : ENNReal.ofReal C = eLpNorm V ∞ (volume : Measure E) :=
    ENNReal.ofReal_toReal hV.eLpNorm_lt_top.ne
  rw [← hC_eq]
  calc eLpNorm (fun x ↦ (V x : ℂ) * f x) 2 (volume : Measure E)
      ≤ eLpNorm (fun x ↦ (C : ℂ) * f x) 2 (volume : Measure E) := by
        refine eLpNorm_mono_ae
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable).mul
            (Lp.aestronglyMeasurable f)) ?_
        filter_upwards [ae_norm_le_toReal_eLpNorm_top hV] with x hx
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ENNReal.ofReal C * eLpNorm (f : E → ℂ) 2 (volume : Measure E) := by
        change eLpNorm ((C : ℂ) • (f : E → ℂ)) 2 (volume : Measure E) = _
        rw [eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hC,
          ENNReal.ofReal_eq_coe_nnreal hC]

/-- **Bounded real potential multiplication operator** `f ↦ V · f` on `L²(E, ℂ)` for an
essentially bounded real-valued potential `V ∈ L^∞(E, ℝ)`. -/
def potentialMulCLM (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_potentialMul hV f).toLp (fun x ↦ (V x : ℂ) * f x)
      map_add' := fun f₁ f₂ ↦ Lp.ext (by
        filter_upwards [(memLp_potentialMul hV (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((memLp_potentialMul hV f₁).toLp _) ((memLp_potentialMul hV f₂).toLp _),
          (memLp_potentialMul hV f₁).coeFn_toLp, (memLp_potentialMul hV f₂).coeFn_toLp]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(memLp_potentialMul hV (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_potentialMul hV f).toLp _),
          (memLp_potentialMul hV f).coeFn_toLp] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring) }
    (eLpNorm V ∞ (volume : Measure E)).toReal fun f ↦ by
      change ‖(memLp_potentialMul hV f).toLp (fun x ↦ (V x : ℂ) * f x)‖ ≤
        (eLpNorm V ∞ (volume : Measure E)).toReal * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top hV.eLpNorm_lt_top.ne (Lp.eLpNorm_ne_top f))
        (eLpNorm_potentialMul_le hV f)

/-- Definitional characterization of `SchrodingerPotential.potentialMulCLM` on `L²` elements. -/
theorem potentialMulCLM_def (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E))
    (hmem : MemLp (fun x ↦ (V x : ℂ) * f x) 2 (volume : Measure E)) :
    potentialMulCLM V hV f = hmem.toLp (fun x ↦ (V x : ℂ) * f x) := by rfl

/-- Almost-everywhere evaluation formula `(potentialMulCLM V hV f)(x) = V(x) f(x)`. -/
theorem potentialMulCLM_apply_ae (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) :
    (potentialMulCLM V hV f : E → ℂ) =ᵐ[volume] fun x ↦ (V x : ℂ) * f x :=
  (memLp_potentialMul hV f).coeFn_toLp

@[simp]
theorem potentialMulCLM_zero (h0 : MemLp (0 : E → ℝ) ∞ (volume : Measure E)) :
    potentialMulCLM (0 : E → ℝ) h0 = 0 := by
  ext1 f; apply Lp.ext
  filter_upwards [potentialMulCLM_apply_ae 0 h0 f,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx h0x
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul] at hx h0x ⊢
  exact hx.trans h0x.symm

/-- Because `V` is real-valued, `potentialMulCLM V hV` is self-adjoint on `L²(E, ℂ)`. -/
theorem isSelfAdjoint_potentialMulCLM (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    IsSelfAdjoint (potentialMulCLM V hV) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [potentialMulCLM_apply_ae V hV f, potentialMulCLM_apply_ae V hV g] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- Operator-norm bound `‖potentialMulCLM V hV‖ ≤ ‖V‖_{L^∞}`. -/
theorem norm_potentialMulCLM_le (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    ‖potentialMulCLM V hV‖ ≤ (eLpNorm V ∞ (volume : Measure E)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Pointwise `L²` norm bound `‖potentialMulCLM V hV f‖ ≤ ‖V‖_{L^∞} ‖f‖`. -/
theorem norm_potentialMulCLM_apply_le (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (f : Lp ℂ 2 (volume : Measure E)) :
    ‖potentialMulCLM V hV f‖ ≤ (eLpNorm V ∞ (volume : Measure E)).toReal * ‖f‖ :=
  ((potentialMulCLM V hV).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_potentialMulCLM_le V hV) (norm_nonneg f))

end PotentialMul

/-! ### Abstract Stone-group derivative and Duhamel differentiation helpers -/

private lemma pmap_apply_eq_of_eq {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {B C : X →ₗ.[𝕜] X} (hBC : B = C) {z : X} (hzB : z ∈ B.domain) (hzC : z ∈ C.domain) :
    B ⟨z, hzB⟩ = C ⟨z, hzC⟩ := by
  cases hBC; rfl

section AbstractStoneHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem pvmUnitaryGroup_neg_mem_and_hasDerivAt {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {x : H} (hx : x ∈ A.domain) (t : ℝ) :
    let P := A.realSpectralPVM hA
    ∃ hxt : P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) x ∈ A.domain,
      HasDerivAt (fun s : ℝ ↦ P.integral (TauCeti.ProjValMeasure.expISymbol (-s)) x)
        ((-Complex.I) • A ⟨P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) x, hxt⟩) t ∧
      P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) ((-Complex.I) • A ⟨x, hx⟩) =
        (-Complex.I) • A ⟨P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) x, hxt⟩ := by
  intro P
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup P
  have hU : U.IsUnitary := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup P
  have hcgen : U.complexGenerator hU = Complex.I • A :=
    LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM hA
  have hdom_eq : ∀ z : H, z ∈ U.domain ↔ z ∈ A.domain := fun z ↦ by
    rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hcgen,
      LinearPMap.smul_domain]
  have hgen_val : ∀ (z : H) (hzA : z ∈ A.domain),
      U.generator ⟨z, by rw [U.generator_domain, hdom_eq]; exact hzA⟩ =
        Complex.I • A ⟨z, hzA⟩ := fun z hzA ↦ by
    have hzc : z ∈ (U.complexGenerator hU).domain := by
      rw [hcgen, LinearPMap.smul_domain]; exact hzA
    have h1 := U.complexGenerator_apply hU ⟨z, hzc⟩
    rw [← h1]
    have h2 : z ∈ (Complex.I • A).domain := by rw [LinearPMap.smul_domain]; exact hzA
    exact (pmap_apply_eq_of_eq hcgen hzc h2).trans (LinearPMap.smul_apply Complex.I A ⟨z, h2⟩)
  set G := U.reflect
  have hGs : ∀ (s : ℝ) (y : H),
      G s y = P.integral (TauCeti.ProjValMeasure.expISymbol (-s)) y := fun s y ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousGroup.reflect_apply,
      TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
  have hxG : x ∈ G.domain := by rw [U.reflect_domain, hdom_eq]; exact hx
  have hxtG : G t x ∈ G.domain := G.map_mem_domain ⟨x, hxG⟩ t
  have hxtA' : G t x ∈ A.domain := by rwa [U.reflect_domain, hdom_eq] at hxtG
  have hxtA : P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) x ∈ A.domain := by
    rwa [← hGs t x]
  have hGgen_val : ∀ (z : H) (hzG : z ∈ G.domain) (hzA : z ∈ A.domain),
      G.generator ⟨z, by rw [G.generator_domain]; exact hzG⟩ = (-Complex.I) • A ⟨z, hzA⟩ :=
    fun z hzG hzA ↦ by
      have hzU : z ∈ U.generator.domain := by rw [U.generator_domain, hdom_eq]; exact hzA
      have hzneg : z ∈ (-U.generator).domain := by rwa [LinearPMap.neg_domain]
      calc G.generator ⟨z, by rw [G.generator_domain]; exact hzG⟩
          = (-U.generator) ⟨z, hzneg⟩ :=
            pmap_apply_eq_of_eq U.reflect_generator (by rw [G.generator_domain]; exact hzG) hzneg
        _ = -(U.generator ⟨z, hzU⟩) := LinearPMap.neg_apply U.generator ⟨z, hzneg⟩
        _ = -(Complex.I • A ⟨z, hzA⟩) := by rw [hgen_val z hzA]
        _ = (-Complex.I) • A ⟨z, hzA⟩ := (neg_smul Complex.I _).symm
  have hd : HasDerivAt (fun s : ℝ ↦ G s x)
      (G t (G.generator ⟨x, by rw [G.generator_domain]; exact hxG⟩)) t := G.hasDerivAt ⟨x, hxG⟩ t
  have hcomm : G t (G.generator ⟨x, by rw [G.generator_domain]; exact hxG⟩) =
      G.generator ⟨G t x, by rw [G.generator_domain]; exact hxtG⟩ :=
    (G.generator_map ⟨x, hxG⟩ t).symm
  rw [hGgen_val x hxG hx, hGgen_val (G t x) hxtG hxtA'] at hcomm
  have hsub : (⟨G t x, hxtA'⟩ : A.domain) =
      ⟨P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) x, hxtA⟩ := Subtype.ext (hGs t x)
  rw [hGs t _, hsub] at hcomm
  rw [hGgen_val x hxG hx, hGs t _, hcomm] at hd
  have hfun : (fun s : ℝ ↦ G s x) =
      fun s : ℝ ↦ P.integral (TauCeti.ProjValMeasure.expISymbol (-s)) x :=
    funext fun s ↦ hGs s x
  rw [hfun] at hd
  exact ⟨hxtA, hd, hcomm⟩

end AbstractStoneHelpers

/-- Product differentiation along a strongly continuous isometric group `S`: if `w` has
derivative `w'` at `s` and `r ↦ S (-r) (w s)` has derivative `z` at `s`, then
`r ↦ S (-r) (w r)` has derivative `S (-s) w' + z` at `s`. -/
theorem hasDerivAt_isometricGroup_neg_apply {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {S : ℝ → (H →L[ℂ] H)} (hS : IsStronglyContinuousIsometricGroup S)
    {w : ℝ → H} {w' z : H} {s : ℝ}
    (hw : HasDerivAt w w' s) (hSw : HasDerivAt (fun r : ℝ ↦ S (-r) (w s)) z s) :
    HasDerivAt (fun r : ℝ ↦ S (-r) (w r)) (S (-s) w' + z) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hw hSw ⊢
  have hneg : Tendsto (fun δ : ℝ ↦ -(s + δ)) (𝓝[≠] 0) (𝓝 (-s)) := by
    have h0 : Tendsto (fun δ : ℝ ↦ -(s + δ)) (𝓝 0) (𝓝 (-(s + 0))) :=
      ((continuous_const.add continuous_id).neg).tendsto 0
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun δ : ℝ ↦ S (-(s + δ)) (δ⁻¹ • (w (s + δ) - w s)))
      (𝓝[≠] 0) (𝓝 (S (-s) w')) :=
    (hS.continuous_uncurry.tendsto (-s, w')).comp (hneg.prodMk_nhds hw)
  refine (h1.add hSw).congr fun δ ↦ ?_
  change ((S (-(s + δ))).restrictScalars ℝ) (δ⁻¹ • (w (s + δ) - w s)) +
      δ⁻¹ • (S (-(s + δ)) (w s) - S (-s) (w s)) =
    δ⁻¹ • (S (-(s + δ)) (w (s + δ)) - S (-s) (w s))
  rw [map_smul, ContinuousLinearMap.coe_restrictScalars', ← smul_add, map_sub]
  congr 1; abel

private lemma mulRealLp_realSpectralPVM_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Measurable f) :
    (MeasureTheory.mulRealLp μ f).realSpectralPVM
        (MeasureTheory.isSelfAdjoint_mulRealLp μ f hf.aemeasurable) =
      MeasureTheory.mulRealLpPVM μ f hf := by
  have hz : (-Complex.I).im ≠ 0 := by simp
  exact (LinearPMap.eq_realSpectralPVM_of_integral_resolvent
    (MeasureTheory.isSelfAdjoint_mulRealLp μ f hf.aemeasurable) (hz := hz)
    (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM μ f hf hz).symm).symm

/-! ### Free Schrödinger operator `H₀ = -Δ` and its Stone unitary group -/

section FreeSchrodinger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The free Schrödinger propagator `TauCeti.schrodingerPropagator ℂ` is a strongly continuous
isometric group on `L²(E, ℂ)`.** -/
theorem isStronglyContinuousIsometricGroup_schrodingerPropagator :
    IsStronglyContinuousIsometricGroup (TauCeti.schrodingerPropagator (E := E) ℂ) := by
  rw [isStronglyContinuousIsometricGroup_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_zero]
  · intro s t
    rw [TauCeti.schrodingerPropagator_def, TauCeti.schrodingerPropagator_def,
      TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_add]
  · intro t u
    rw [TauCeti.schrodingerPropagator_def, TauCeti.norm_phasePropagator_apply]
  · intro u
    simpa only [TauCeti.schrodingerPropagator_def] using
      TauCeti.continuous_phasePropagator_apply TauCeti.laplacianSymbol u

variable (E) in
/-- The **free Schrödinger operator** `H₀ = -Δ` on `L²(E, ℂ)`, defined on its maximal `H²` domain
as the inverse-Fourier unitary conjugate of multiplication by `ξ ↦ 4π² ‖ξ‖²`. -/
def freeSchrodingerOp :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (MeasureTheory.mulRealLp (volume : Measure E)
    (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm

/-- Definitional unfolding of `SchrodingerPotential.freeSchrodingerOp`. -/
theorem freeSchrodingerOp_def :
    freeSchrodingerOp E =
      (MeasureTheory.mulRealLp (volume : Measure E)
        (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm := by
  rfl

@[simp, grind =]
theorem mem_freeSchrodingerOp_domain_iff (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (freeSchrodingerOp E).domain ↔
      MemLp (fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ) 2 (volume : Measure E) := by
  rw [freeSchrodingerOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm,
    show (Lp.fourierTransformₗᵢ E ℂ) u = 𝓕 u from rfl,
    MeasureTheory.mem_mulRealLp_domain_iff]

variable (E) in
/-- **Self-adjointness of the free Schrödinger operator** `H₀ = -Δ` on `L²(E, ℂ)`. -/
theorem isSelfAdjoint_freeSchrodingerOp : IsSelfAdjoint (freeSchrodingerOp E) := by
  rw [freeSchrodingerOp_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp _ _ (by fun_prop))

variable (E) in
/-- `freeSchrodingerOp E` is a closed unbounded operator on `L²(E, ℂ)`. -/
theorem isClosed_freeSchrodingerOp : (freeSchrodingerOp E).IsClosed :=
  (isSelfAdjoint_freeSchrodingerOp E).isClosed

variable (E) in
/-- The domain of `freeSchrodingerOp E` is dense in `L²(E, ℂ)`. -/
theorem dense_freeSchrodingerOp_domain :
    Dense ((freeSchrodingerOp E).domain : Set (Lp ℂ 2 (volume : Measure E))) :=
  (isSelfAdjoint_freeSchrodingerOp E).dense_domain

variable (E) in
/-- The free Schrödinger operator `H₀ = -Δ` is nonnegative (`⟪u, H₀ u⟫ ≥ 0`). -/
theorem isNonnegative_freeSchrodingerOp : (freeSchrodingerOp E).IsNonnegative := by
  rw [freeSchrodingerOp_def, LinearPMap.isNonnegative_unitaryConj_iff,
    LinearPMap.isNonnegative_iff]
  intro g
  rw [MeasureTheory.inner_mulRealLp_eq_integral_diag (volume : Measure E) _ (by fun_prop) g,
    integral_complex_ofReal]
  change 0 ≤ ((∫ x : ℝ, x ∂(MeasureTheory.mulRealLpPVM (volume : Measure E)
      (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (by fun_prop)).diag ↑g : ℝ) : ℂ).re
  rw [Complex.ofReal_re]
  refine integral_nonneg_of_ae ?_
  rw [MeasureTheory.mulRealLpPVM_diag]
  exact ae_map_iff (by fun_prop : Measurable fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2).aemeasurable
    measurableSet_Ici |>.2 (.of_forall fun ξ ↦ by positivity)

/-- Every Schwartz function `φ : 𝓢(E, ℂ)` belongs to the domain of `freeSchrodingerOp E`. -/
theorem schwartz_toLp_mem_freeSchrodingerOp_domain (φ : 𝓢(E, ℂ)) :
    φ.toLp 2 (volume : Measure E) ∈ (freeSchrodingerOp E).domain := by
  rw [mem_freeSchrodingerOp_domain_iff, SchwartzMap.toLp_fourier_eq]
  set σ : E → ℂ := fun ξ ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hσ : σ.HasTemperateGrowth := by dsimp [σ]; fun_prop
  refine ((SchwartzMap.smulLeftCLM ℂ σ (𝓕 φ)).memLp 2 volume).ae_eq ?_
  filter_upwards [(𝓕 φ).coeFn_toLp 2 volume] with ξ h1
  rw [SchwartzMap.smulLeftCLM_apply_apply hσ, smul_eq_mul, h1]

/-- On Schwartz functions `φ : 𝓢(E, ℂ)`, `freeSchrodingerOp E` acts as the negative classical
Laplacian `-(Δ φ).toLp 2`. -/
theorem freeSchrodingerOp_schwartz_toLp (φ : 𝓢(E, ℂ)) :
    freeSchrodingerOp E ⟨φ.toLp 2 (volume : Measure E),
      schwartz_toLp_mem_freeSchrodingerOp_domain φ⟩ = -((Δ φ).toLp 2 (volume : Measure E)) := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  have hmem_f : 𝓕 (φ.toLp 2 (volume : Measure E)) ∈
      (MeasureTheory.mulRealLp (volume : Measure E)
        (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).domain :=
    (MeasureTheory.mem_mulRealLp_domain_iff _ _ _).mpr
      ((mem_freeSchrodingerOp_domain_iff _).mp (schwartz_toLp_mem_freeSchrodingerOp_domain φ))
  have hlhs : (Lp.fourierTransformₗᵢ E ℂ)
      (freeSchrodingerOp E ⟨φ.toLp 2 (volume : Measure E),
        schwartz_toLp_mem_freeSchrodingerOp_domain φ⟩) =
      MeasureTheory.mulRealLp (volume : Measure E) (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)
        ⟨𝓕 (φ.toLp 2 (volume : Measure E)), hmem_f⟩ := by
    have hdom_u : φ.toLp 2 (volume : Measure E) ∈
        ((MeasureTheory.mulRealLp (volume : Measure E)
          (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).unitaryConj
          (Lp.fourierTransformₗᵢ E ℂ).symm).domain := by
      rw [← freeSchrodingerOp_def]
      exact schwartz_toLp_mem_freeSchrodingerOp_domain φ
    rw [pmap_apply_eq_of_eq freeSchrodingerOp_def
      (schwartz_toLp_mem_freeSchrodingerOp_domain φ) hdom_u, LinearPMap.unitaryConj_apply,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hlhs, map_neg]
  change MeasureTheory.mulRealLp (volume : Measure E) (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)
      ⟨𝓕 (φ.toLp 2 (volume : Measure E)), hmem_f⟩ = -𝓕 ((Δ φ).toLp 2 (volume : Measure E))
  rw [SchwartzMap.toLp_fourier_eq (Δ φ),
    SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  have hlap : (TauCeti.laplacianSymbol : E → ℝ).HasTemperateGrowth := by
    have h1 : (TauCeti.laplacianSymbol : E → ℝ) = fun ξ : E ↦ -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) :=
      funext TauCeti.laplacianSymbol_apply
    rw [h1]; fun_prop
  apply Lp.ext
  have hcoe_f :
      ((𝓕 (φ.toLp 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ (𝓕 φ : 𝓢(E, ℂ)) ξ := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 φ).coeFn_toLp 2 volume
  filter_upwards [MeasureTheory.coeFn_mulRealLp_apply (volume : Measure E)
      (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ⟨𝓕 (φ.toLp 2 (volume : Measure E)), hmem_f⟩,
    hcoe_f,
    Lp.coeFn_neg ((SchwartzMap.smulLeftCLM ℂ (TauCeti.laplacianSymbol : E → ℝ) (𝓕 φ)).toLp 2
      volume),
    (SchwartzMap.smulLeftCLM ℂ (TauCeti.laplacianSymbol : E → ℝ) (𝓕 φ)).coeFn_toLp 2 volume]
    with ξ h1 h2 h3 h4
  rw [h1, h2, h3, Pi.neg_apply, h4, SchwartzMap.smulLeftCLM_apply_apply hlap,
    TauCeti.laplacianSymbol_apply, Complex.real_smul]
  push_cast; ring

variable (E) in
/-- Explicit spectral PVM of `freeSchrodingerOp E` as the inverse-Fourier unitary conjugate of
`mulRealLpPVM`. -/
theorem realSpectralPVM_freeSchrodingerOp :
    (freeSchrodingerOp E).realSpectralPVM (isSelfAdjoint_freeSchrodingerOp E) =
      (MeasureTheory.mulRealLpPVM (volume : Measure E)
        (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (by fun_prop)).unitaryConj
        (Lp.fourierTransformₗᵢ E ℂ).symm := by
  have hsa_mul := MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure E)
    (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (by fun_prop)
  have hpvm_eq : ∀ (T : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
      (hT : IsSelfAdjoint T)
      (_ : T = (MeasureTheory.mulRealLp (volume : Measure E)
        (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm),
      T.realSpectralPVM hT =
        ((MeasureTheory.mulRealLp (volume : Measure E)
          (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).unitaryConj
          (Lp.fourierTransformₗᵢ E ℂ).symm).realSpectralPVM
          (LinearPMap.isSelfAdjoint_unitaryConj hsa_mul) := by
    rintro _ hT rfl; rfl
  rw [hpvm_eq (freeSchrodingerOp E) (isSelfAdjoint_freeSchrodingerOp E) freeSchrodingerOp_def,
    LinearPMap.realSpectralPVM_unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm hsa_mul,
    mulRealLp_realSpectralPVM_eq (volume : Measure E) _ (by fun_prop)]

/-- **Stone–Fourier bridge**: integrating `λ ↦ exp(-i t λ)` against the spectral PVM of
`freeSchrodingerOp E` yields `TauCeti.schrodingerPropagator ℂ t`. -/
theorem integral_expISymbol_neg_freeSchrodingerOp (t : ℝ) :
    ((freeSchrodingerOp E).realSpectralPVM (isSelfAdjoint_freeSchrodingerOp E)).integral
        (TauCeti.ProjValMeasure.expISymbol (-t)) =
      TauCeti.schrodingerPropagator (E := E) ℂ t := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  rw [realSpectralPVM_freeSchrodingerOp, TauCeti.ProjValMeasure.integral_unitaryConj]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]
  change ((MeasureTheory.mulRealLpPVM (volume : Measure E)
      (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (by fun_prop)).integral
      (TauCeti.ProjValMeasure.expISymbol (-t))) (𝓕 f) =
    𝓕 (TauCeti.schrodingerPropagator (E := E) ℂ t f)
  rw [TauCeti.schrodingerPropagator_def]
  apply Lp.ext
  filter_upwards [MeasureTheory.coeFn_mulRealLpPVM_integral (volume : Measure E)
      (fun ξ : E ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (by fun_prop)
      (TauCeti.ProjValMeasure.expISymbol (-t)) (𝓕 f),
    TauCeti.coeFn_fourier_phasePropagator TauCeti.laplacianSymbol t f] with ξ h1 h2
  rw [h1, h2, TauCeti.ProjValMeasure.expISymbol_apply, TauCeti.phaseSymbol_apply,
    TauCeti.laplacianSymbol_apply, smul_eq_mul]
  congr 2; push_cast; ring

/-- Pointwise form of the Stone–Fourier bridge: the negated `pvmUnitaryGroup` of
`freeSchrodingerOp E` agrees with `TauCeti.schrodingerPropagator ℂ t`. -/
@[grind =]
theorem pvmUnitaryGroup_freeSchrodingerOp_neg_apply (t : ℝ)
    (u₀ : Lp ℂ 2 (volume : Measure E)) :
    ((freeSchrodingerOp E).realSpectralPVM (isSelfAdjoint_freeSchrodingerOp E)).pvmUnitaryGroup
        (-t) u₀ =
      TauCeti.schrodingerPropagator ℂ t u₀ := by
  rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, integral_expISymbol_neg_freeSchrodingerOp]

/-- Operator-level form of the Stone–Fourier bridge on `L²(E, ℂ)`. -/
theorem pvmUnitaryGroup_freeSchrodingerOp_neg (t : ℝ) :
    ((freeSchrodingerOp E).realSpectralPVM (isSelfAdjoint_freeSchrodingerOp E)).pvmUnitaryGroup
        (-t) =
      (TauCeti.schrodingerPropagator (E := E) ℂ t).restrictScalars ℝ := by
  ext1 u₀; exact pvmUnitaryGroup_freeSchrodingerOp_neg_apply t u₀

end FreeSchrodinger

/-! ### Perturbed Schrödinger Hamiltonian `H_V = -Δ + V` and unitary group `U_V(t)` -/

section PerturbedHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **perturbed Schrödinger Hamiltonian** `H_V = -Δ + V` on `L²(E, ℂ)` with bounded real
potential `V ∈ L^∞(E, ℝ)`. -/
def schrodingerHamiltonian (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  freeSchrodingerOp E + (potentialMulCLM V hV).toPMap ⊤

/-- Definitional unfolding of `SchrodingerPotential.schrodingerHamiltonian`. -/
theorem schrodingerHamiltonian_def (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    schrodingerHamiltonian V hV = freeSchrodingerOp E + (potentialMulCLM V hV).toPMap ⊤ := by
  rfl

@[simp, grind =]
theorem schrodingerHamiltonian_domain (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    (schrodingerHamiltonian V hV).domain = (freeSchrodingerOp E).domain := by
  rw [schrodingerHamiltonian_def, LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq]

/-- Evaluation formula `H_V u = H₀ u + V u` on `(schrodingerHamiltonian V hV).domain`. -/
theorem schrodingerHamiltonian_apply (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (u : (schrodingerHamiltonian V hV).domain) :
    schrodingerHamiltonian V hV u =
      freeSchrodingerOp E ⟨(u : Lp ℂ 2 (volume : Measure E)),
        by simpa only [← schrodingerHamiltonian_domain V hV] using u.2⟩ +
        potentialMulCLM V hV (u : Lp ℂ 2 (volume : Measure E)) := by
  rfl

/-- **Kato–Rellich self-adjointness** of `schrodingerHamiltonian V hV = -Δ + V` on `L²(E, ℂ)`. -/
theorem isSelfAdjoint_schrodingerHamiltonian (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    IsSelfAdjoint (schrodingerHamiltonian V hV) := by
  rw [schrodingerHamiltonian_def, LinearPMap.add_toPMap_top_eq_vadd]
  exact LinearPMap.isSelfAdjoint_perturb_bounded (isSelfAdjoint_freeSchrodingerOp E)
    (isSelfAdjoint_potentialMulCLM V hV)

/-- `schrodingerHamiltonian V hV` is a closed operator on `L²(E, ℂ)`. -/
theorem isClosed_schrodingerHamiltonian (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    (schrodingerHamiltonian V hV).IsClosed :=
  (isSelfAdjoint_schrodingerHamiltonian V hV).isClosed

/-- `(schrodingerHamiltonian V hV).domain` is dense in `L²(E, ℂ)`. -/
theorem dense_schrodingerHamiltonian_domain (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    Dense ((schrodingerHamiltonian V hV).domain : Set (Lp ℂ 2 (volume : Measure E))) :=
  (isSelfAdjoint_schrodingerHamiltonian V hV).dense_domain

/-- The **unitary Schrödinger evolution group** `U_V(t) = exp(-i t H_V)` on `L²(E, ℂ)`, defined
via the spectral projection-valued measure of `schrodingerHamiltonian V hV` evaluated at `-t`. -/
def schrodingerGroup (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  ((schrodingerHamiltonian V hV).realSpectralPVM
    (isSelfAdjoint_schrodingerHamiltonian V hV)).integral
    (TauCeti.ProjValMeasure.expISymbol (-t))

/-- Definitional unfolding of `SchrodingerPotential.schrodingerGroup`. -/
theorem schrodingerGroup_def (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ) :
    schrodingerGroup V hV t =
      ((schrodingerHamiltonian V hV).realSpectralPVM
        (isSelfAdjoint_schrodingerHamiltonian V hV)).integral
        (TauCeti.ProjValMeasure.expISymbol (-t)) := by
  rfl

/-- Pointwise agreement of `schrodingerGroup V hV t` with `pvmUnitaryGroup (-t)`. -/
@[grind =]
theorem pvmUnitaryGroup_schrodingerHamiltonian_neg_apply (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    ((schrodingerHamiltonian V hV).realSpectralPVM
        (isSelfAdjoint_schrodingerHamiltonian V hV)).pvmUnitaryGroup (-t) u₀ =
      schrodingerGroup V hV t u₀ := by
  rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, schrodingerGroup_def]

@[simp, grind =]
theorem schrodingerGroup_zero (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    schrodingerGroup V hV 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) := by
  rw [schrodingerGroup_def, neg_zero, TauCeti.ProjValMeasure.expISymbol_zero, map_one,
    ContinuousLinearMap.one_def]

/-- Two-parameter group law `U_V(s + t) = U_V(s) ∘L U_V(t)`. -/
theorem schrodingerGroup_add (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) (s t : ℝ) :
    schrodingerGroup V hV (s + t) = (schrodingerGroup V hV s).comp (schrodingerGroup V hV t) := by
  rw [schrodingerGroup_def, schrodingerGroup_def, schrodingerGroup_def, neg_add,
    TauCeti.ProjValMeasure.expISymbol_add, map_mul, ContinuousLinearMap.mul_def]

theorem schrodingerGroup_add_apply (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) (s t : ℝ)
    (u₀ : Lp ℂ 2 (volume : Measure E)) :
    schrodingerGroup V hV (s + t) u₀ =
      schrodingerGroup V hV s (schrodingerGroup V hV t u₀) := by
  rw [schrodingerGroup_add, ContinuousLinearMap.comp_apply]

@[simp]
theorem adjoint_schrodingerGroup (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ) :
    ContinuousLinearMap.adjoint (schrodingerGroup V hV t) = schrodingerGroup V hV (-t) := by
  rw [schrodingerGroup_def, schrodingerGroup_def, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, TauCeti.ProjValMeasure.star_expISymbol, neg_neg]

/-- `schrodingerGroup V hV t` preserves the `L²` inner product. -/
@[simp]
theorem inner_schrodingerGroup_apply (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ)
    (u v : Lp ℂ 2 (volume : Measure E)) :
    ⟪schrodingerGroup V hV t u, schrodingerGroup V hV t v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_schrodingerGroup,
    ← schrodingerGroup_add_apply, neg_add_cancel, schrodingerGroup_zero,
    ContinuousLinearMap.id_apply]

/-- **Exact `L²` isometry** of the unitary Schrödinger group `schrodingerGroup V hV t`. -/
@[simp, grind =]
theorem norm_schrodingerGroup_apply (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) (t : ℝ)
    (u₀ : Lp ℂ 2 (volume : Measure E)) :
    ‖schrodingerGroup V hV t u₀‖ = ‖u₀‖ := by
  rw [← pvmUnitaryGroup_schrodingerHamiltonian_neg_apply]
  exact (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _).norm_map (-t) u₀

/-- **Strong continuity** of every orbit `t ↦ schrodingerGroup V hV t u₀` in `L²(E, ℂ)`. -/
theorem continuous_schrodingerGroup_apply (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (u₀ : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun t : ℝ ↦ schrodingerGroup V hV t u₀ := by
  let P := (schrodingerHamiltonian V hV).realSpectralPVM
    (isSelfAdjoint_schrodingerHamiltonian V hV)
  have hfun : (fun t : ℝ ↦ schrodingerGroup V hV t u₀) =
      (fun s : ℝ ↦ P.pvmUnitaryGroup s u₀) ∘ fun t : ℝ ↦ -t :=
    funext fun t ↦ (pvmUnitaryGroup_schrodingerHamiltonian_neg_apply V hV t u₀).symm
  rw [hfun]
  exact (P.pvmUnitaryGroup.continuous_orbit u₀).comp continuous_neg

/-- `schrodingerGroup V hV` is a strongly continuous isometric group on `L²(E, ℂ)`. -/
theorem isStronglyContinuousIsometricGroup_schrodingerGroup (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) :
    IsStronglyContinuousIsometricGroup (schrodingerGroup V hV) :=
  isStronglyContinuousIsometricGroup_def.mpr
    ⟨schrodingerGroup_zero V hV, schrodingerGroup_add V hV, norm_schrodingerGroup_apply V hV,
      continuous_schrodingerGroup_apply V hV⟩

/-- `schrodingerGroup V hV t` leaves `(schrodingerHamiltonian V hV).domain` invariant. -/
theorem schrodingerGroup_mem_domain {V : E → ℝ} {hV : MemLp V ∞ (volume : Measure E)}
    {u₀ : Lp ℂ 2 (volume : Measure E)} (hu₀ : u₀ ∈ (schrodingerHamiltonian V hV).domain)
    (t : ℝ) : schrodingerGroup V hV t u₀ ∈ (schrodingerHamiltonian V hV).domain := by
  rw [schrodingerGroup_def]
  exact (pvmUnitaryGroup_neg_mem_and_hasDerivAt
    (isSelfAdjoint_schrodingerHamiltonian V hV) hu₀ t).choose

/-- For `u₀ ∈ (schrodingerHamiltonian V hV).domain`, `s ↦ schrodingerGroup V hV s u₀` is
two-sidedly differentiable at every `t : ℝ` with derivative `-i H_V (U_V(t) u₀)`. -/
theorem hasDerivAt_schrodingerGroup_of_mem_domain {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    (hu₀ : u₀ ∈ (schrodingerHamiltonian V hV).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerGroup V hV s u₀)
      ((-Complex.I) • schrodingerHamiltonian V hV
        ⟨schrodingerGroup V hV t u₀, schrodingerGroup_mem_domain hu₀ t⟩) t := by
  obtain ⟨hxt, hd, -⟩ := pvmUnitaryGroup_neg_mem_and_hasDerivAt
    (isSelfAdjoint_schrodingerHamiltonian V hV) hu₀ t
  have hfun : (fun s : ℝ ↦
      (((schrodingerHamiltonian V hV).realSpectralPVM
        (isSelfAdjoint_schrodingerHamiltonian V hV)).integral
        (TauCeti.ProjValMeasure.expISymbol (-s))) u₀) =
      fun s : ℝ ↦ schrodingerGroup V hV s u₀ :=
    funext fun s ↦ DFunLike.congr_fun (schrodingerGroup_def V hV s).symm u₀
  have hsub : (⟨(((schrodingerHamiltonian V hV).realSpectralPVM
      (isSelfAdjoint_schrodingerHamiltonian V hV)).integral
      (TauCeti.ProjValMeasure.expISymbol (-t))) u₀, hxt⟩ :
      (schrodingerHamiltonian V hV).domain) =
      ⟨schrodingerGroup V hV t u₀, schrodingerGroup_mem_domain hu₀ t⟩ :=
    Subtype.ext (DFunLike.congr_fun (schrodingerGroup_def V hV t).symm u₀)
  rwa [hfun, hsub] at hd

end PerturbedHamiltonian

/-! ### Duhamel mild solutions, global well-posedness, and exact energy conservation -/

section MildWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A curve `u : ℝ → L²(E, ℂ)` is a **forward Duhamel mild solution** on `[0, ∞)` of
`i ∂_t u + Δ u = V(x) u`, `u(0) = u₀`, if `u` is continuous on `[0, ∞)` and satisfies
`u(t) = S(t) u₀ + ∫_0^t S(t - τ) (-i V u(τ)) dτ` for all `t ≥ 0`. -/
def IsMildSchrodingerPotentialSol (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (u₀ : Lp ℂ 2 (volume : Measure E)) (u : ℝ → Lp ℂ 2 (volume : Measure E)) : Prop :=
  IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
    (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 (Ici 0) u₀ u

/-- Definitional unfolding of `SchrodingerPotential.IsMildSchrodingerPotentialSol`. -/
theorem isMildSchrodingerPotentialSol_def {V : E → ℝ} {hV : MemLp V ∞ (volume : Measure E)}
    {u₀ : Lp ℂ 2 (volume : Measure E)} {u : ℝ → Lp ℂ 2 (volume : Measure E)} :
    IsMildSchrodingerPotentialSol V hV u₀ u ↔
      IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
        (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 (Ici 0) u₀ u := by
  rfl

@[simp, grind =]
theorem isMildSchrodingerPotentialSol_iff {V : E → ℝ} {hV : MemLp V ∞ (volume : Measure E)}
    {u₀ : Lp ℂ 2 (volume : Measure E)} {u : ℝ → Lp ℂ 2 (volume : Measure E)} :
    IsMildSchrodingerPotentialSol V hV u₀ u ↔
      ContinuousOn u (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → u t = TauCeti.schrodingerPropagator ℂ t u₀ +
          ∫ τ in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - τ)
            ((-Complex.I) • potentialMulCLM V hV (u τ)) := by
  rw [isMildSchrodingerPotentialSol_def, isDuhamelMildOn_def]
  simp only [mem_Ici, sub_zero]
  rfl

/-- Initial condition `u 0 = u₀` for any forward Duhamel mild solution. -/
theorem IsMildSchrodingerPotentialSol.apply_zero {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsMildSchrodingerPotentialSol V hV u₀ u) : u 0 = u₀ :=
  IsDuhamelMildOn.apply_init isStronglyContinuousIsometricGroup_schrodingerPropagator
    (isMildSchrodingerPotentialSol_def.mp hu) self_mem_Ici

/-- A curve `u : ℝ → L²(E, ℂ)` is a **global two-sided Duhamel mild solution** on `ℝ` of
`i ∂_t u + Δ u = V(x) u`, `u(0) = u₀`, if `u` is continuous on `ℝ` and satisfies
`u(t) = S(t) u₀ + ∫_0^t S(t - τ) (-i V u(τ)) dτ` for all `t ∈ ℝ`. -/
def IsGlobalMildSchrodingerPotentialSol (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (u₀ : Lp ℂ 2 (volume : Measure E)) (u : ℝ → Lp ℂ 2 (volume : Measure E)) : Prop :=
  IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
    (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 univ u₀ u

/-- Definitional unfolding of `SchrodingerPotential.IsGlobalMildSchrodingerPotentialSol`. -/
theorem isGlobalMildSchrodingerPotentialSol_def {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)} :
    IsGlobalMildSchrodingerPotentialSol V hV u₀ u ↔
      IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
        (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 univ u₀ u := by
  rfl

@[simp, grind =]
theorem isGlobalMildSchrodingerPotentialSol_iff {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)} :
    IsGlobalMildSchrodingerPotentialSol V hV u₀ u ↔
      Continuous u ∧
        ∀ t : ℝ, u t = TauCeti.schrodingerPropagator ℂ t u₀ +
          ∫ τ in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - τ)
            ((-Complex.I) • potentialMulCLM V hV (u τ)) := by
  rw [isGlobalMildSchrodingerPotentialSol_def, isDuhamelMildOn_def]
  simp only [continuousOn_univ, mem_univ, forall_true_left, sub_zero]
  rfl

/-- Initial condition `u 0 = u₀` for any global Duhamel mild solution. -/
theorem IsGlobalMildSchrodingerPotentialSol.apply_zero {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsGlobalMildSchrodingerPotentialSol V hV u₀ u) : u 0 = u₀ :=
  IsDuhamelMildOn.apply_init isStronglyContinuousIsometricGroup_schrodingerPropagator
    (isGlobalMildSchrodingerPotentialSol_def.mp hu) (mem_univ 0)

/-- Every global Duhamel mild solution restricts to a forward Duhamel mild solution on `[0, ∞)`. -/
theorem IsGlobalMildSchrodingerPotentialSol.isMildSchrodingerPotentialSol {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsGlobalMildSchrodingerPotentialSol V hV u₀ u) :
    IsMildSchrodingerPotentialSol V hV u₀ u := by
  rw [isGlobalMildSchrodingerPotentialSol_iff] at hu
  exact isMildSchrodingerPotentialSol_iff.mpr ⟨hu.1.continuousOn, fun t _ ↦ hu.2 t⟩

private theorem duhamel_integrand_continuous (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (t : ℝ) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun τ : ℝ ↦ TauCeti.schrodingerPropagator ℂ (t - τ)
      ((-Complex.I) • potentialMulCLM V hV (schrodingerGroup V hV τ u₀)) := by
  let g : ℝ → ℝ × Lp ℂ 2 (volume : Measure E) := fun τ ↦
    (t - τ, (-Complex.I) • potentialMulCLM V hV (schrodingerGroup V hV τ u₀))
  have hg : Continuous g :=
    (continuous_const.sub continuous_id).prodMk
      ((continuous_const (y := -Complex.I)).smul ((potentialMulCLM V hV).continuous.comp
        (continuous_schrodingerGroup_apply V hV u₀)))
  exact isStronglyContinuousIsometricGroup_schrodingerPropagator.continuous_uncurry.comp hg

private theorem duhamel_schrodingerGroup_of_mem_domain {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    (hu₀ : u₀ ∈ (schrodingerHamiltonian V hV).domain) (t : ℝ) :
    schrodingerGroup V hV t u₀ = TauCeti.schrodingerPropagator ℂ t u₀ +
      ∫ τ in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - τ)
        ((-Complex.I) • potentialMulCLM V hV (schrodingerGroup V hV τ u₀)) := by
  have hS := isStronglyContinuousIsometricGroup_schrodingerPropagator (E := E)
  let w : ℝ → Lp ℂ 2 (volume : Measure E) := fun s ↦ schrodingerGroup V hV s u₀
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ TauCeti.schrodingerPropagator ℂ (t - r) (w r))
        (TauCeti.schrodingerPropagator ℂ (t - s)
          ((-Complex.I) • potentialMulCLM V hV (w s))) s := fun s ↦ by
    have hws_H : w s ∈ (schrodingerHamiltonian V hV).domain := schrodingerGroup_mem_domain hu₀ s
    have hws_0 : w s ∈ (freeSchrodingerOp E).domain := by
      rwa [← schrodingerHamiltonian_domain V hV]
    have hw_d : HasDerivAt w
        ((-Complex.I) • schrodingerHamiltonian V hV ⟨w s, hws_H⟩) s :=
      hasDerivAt_schrodingerGroup_of_mem_domain hu₀ s
    obtain ⟨hfree_mem, hfree_d, hfree_comm⟩ :=
      pvmUnitaryGroup_neg_mem_and_hasDerivAt (isSelfAdjoint_freeSchrodingerOp E) hws_0 (-s)
    have hfree_prop : HasDerivAt (fun τ : ℝ ↦ TauCeti.schrodingerPropagator ℂ τ (w s))
        (TauCeti.schrodingerPropagator ℂ (-s) ((-Complex.I) • freeSchrodingerOp E ⟨w s, hws_0⟩))
        (-s) := by
      rw [← hfree_comm, integral_expISymbol_neg_freeSchrodingerOp] at hfree_d
      have hfun : (fun s₁ : ℝ ↦
          (((freeSchrodingerOp E).realSpectralPVM (isSelfAdjoint_freeSchrodingerOp E)).integral
            (TauCeti.ProjValMeasure.expISymbol (-s₁))) (w s)) =
          fun τ : ℝ ↦ TauCeti.schrodingerPropagator ℂ τ (w s) :=
        funext fun τ ↦ by rw [integral_expISymbol_neg_freeSchrodingerOp]
      rwa [hfun] at hfree_d
    have hS_neg : HasDerivAt (fun r : ℝ ↦ TauCeti.schrodingerPropagator ℂ (-r) (w s))
        (TauCeti.schrodingerPropagator ℂ (-s)
          (Complex.I • freeSchrodingerOp E ⟨w s, hws_0⟩)) s := by
      have hcomp := hfree_prop.scomp s (hasDerivAt_id s).neg
      refine hcomp.congr_deriv ?_
      rw [neg_one_smul, ← map_neg, neg_smul, neg_neg]
    have hprod := hasDerivAt_isometricGroup_neg_apply hS hw_d hS_neg
    have hcancel : TauCeti.schrodingerPropagator ℂ (-s)
          ((-Complex.I) • schrodingerHamiltonian V hV ⟨w s, hws_H⟩) +
        TauCeti.schrodingerPropagator ℂ (-s) (Complex.I • freeSchrodingerOp E ⟨w s, hws_0⟩) =
        TauCeti.schrodingerPropagator ℂ (-s) ((-Complex.I) • potentialMulCLM V hV (w s)) := by
      rw [← map_add, schrodingerHamiltonian_apply, smul_add, neg_smul, neg_smul]
      congr 1; abel
    rw [hcancel] at hprod
    have hpush :=
      (((TauCeti.schrodingerPropagator (E := E) ℂ t).restrictScalars ℝ).hasFDerivAt
        (x := TauCeti.schrodingerPropagator ℂ (-s) (w s))).comp_hasDerivAt s hprod
    have hfun : ((TauCeti.schrodingerPropagator (E := E) ℂ t).restrictScalars ℝ ∘
        fun r : ℝ ↦ TauCeti.schrodingerPropagator ℂ (-r) (w r)) =
        fun r : ℝ ↦ TauCeti.schrodingerPropagator ℂ (t - r) (w r) := by
      ext r; dsimp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
      rw [hS.sub_apply]
    rw [hfun, ContinuousLinearMap.coe_restrictScalars', ← hS.sub_apply] at hpush
    exact hpush
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hg_deriv s) ((duhamel_integrand_continuous V hV t u₀).intervalIntegrable 0 t)
  have h0 : TauCeti.schrodingerPropagator ℂ (t - 0) (w 0) =
      TauCeti.schrodingerPropagator ℂ t u₀ := by
    dsimp [w]; rw [sub_zero, schrodingerGroup_zero, ContinuousLinearMap.id_apply]
  have ht : TauCeti.schrodingerPropagator ℂ (t - t) (w t) = schrodingerGroup V hV t u₀ := by
    dsimp [w]; rw [sub_self, hS.zero_apply]
  rw [ht, h0] at hftc
  dsimp only [w] at hftc
  calc schrodingerGroup V hV t u₀
      = TauCeti.schrodingerPropagator ℂ t u₀ +
          (schrodingerGroup V hV t u₀ - TauCeti.schrodingerPropagator ℂ t u₀) :=
        (add_sub_cancel _ _).symm
    _ = TauCeti.schrodingerPropagator ℂ t u₀ +
          ∫ τ in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - τ)
            ((-Complex.I) • potentialMulCLM V hV (schrodingerGroup V hV τ u₀)) := by
        rw [← hftc]

/-- **Stone–Duhamel theorem (global form)**: for every `V ∈ L^∞(E, ℝ)` and `u₀ ∈ L²(E, ℂ)`, the
unitary Schrödinger orbit `t ↦ schrodingerGroup V hV t u₀` is a global Duhamel mild solution on
all of `ℝ`. -/
theorem isGlobalMildSchrodingerPotentialSol_schrodingerGroup (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    IsGlobalMildSchrodingerPotentialSol V hV u₀ (fun t ↦ schrodingerGroup V hV t u₀) := by
  rw [isGlobalMildSchrodingerPotentialSol_iff]
  refine ⟨continuous_schrodingerGroup_apply V hV u₀, fun t ↦ ?_⟩
  let Φ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) := fun v₀ ↦
    TauCeti.schrodingerPropagator ℂ t v₀ +
      ∫ τ in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - τ)
        ((-Complex.I) • potentialMulCLM V hV (schrodingerGroup V hV τ v₀))
  have hI_lip : LipschitzWith (Real.toNNReal (‖potentialMulCLM V hV‖ * |t|))
      (fun v₀ : Lp ℂ 2 (volume : Measure E) ↦
        ∫ τ in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - τ)
          ((-Complex.I) • potentialMulCLM V hV (schrodingerGroup V hV τ v₀))) := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (mul_nonneg (norm_nonneg _) (abs_nonneg _)),
      ← intervalIntegral.integral_sub
        ((duhamel_integrand_continuous V hV t v₁).intervalIntegrable 0 t)
        ((duhamel_integrand_continuous V hV t v₂).intervalIntegrable 0 t)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖potentialMulCLM V hV‖ * ‖v₁ - v₂‖) fun τ _ ↦ ?_).trans_eq (by rw [sub_zero]; ring)
    rw [← map_sub, ← smul_sub, ← map_sub, ← map_sub,
      isStronglyContinuousIsometricGroup_schrodingerPropagator.norm_apply,
      norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact ((potentialMulCLM V hV).le_opNorm _).trans_eq
      (by rw [norm_schrodingerGroup_apply])
  have hΦ_cont : Continuous Φ :=
    (TauCeti.schrodingerPropagator ℂ t).continuous.add hI_lip.continuous
  have hcl : closure ((schrodingerHamiltonian V hV).domain : Set (Lp ℂ 2 (volume : Measure E))) ⊆
      {v₀ | schrodingerGroup V hV t v₀ = Φ v₀} :=
    closure_minimal (fun _ hv₀ ↦ duhamel_schrodingerGroup_of_mem_domain hv₀ t)
      (isClosed_eq (schrodingerGroup V hV t).continuous hΦ_cont)
  exact hcl ((dense_schrodingerHamiltonian_domain V hV) u₀)

/-- **Stone–Duhamel theorem (forward form)**: `t ↦ schrodingerGroup V hV t u₀` solves
`IsMildSchrodingerPotentialSol V hV u₀` on `[0, ∞)`. -/
theorem isMildSchrodingerPotentialSol_schrodingerGroup (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    IsMildSchrodingerPotentialSol V hV u₀ (fun t ↦ schrodingerGroup V hV t u₀) :=
  (isGlobalMildSchrodingerPotentialSol_schrodingerGroup V hV u₀).isMildSchrodingerPotentialSol

private lemma localLip_potentialNonlin (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    ∀ R ≥ 0, ∃ L ≥ 0,
      (∀ x : Lp ℂ 2 (volume : Measure E), ‖x‖ ≤ R →
        ‖(-Complex.I) • potentialMulCLM V hV x‖ ≤ L) ∧
      (∀ x y : Lp ℂ 2 (volume : Measure E), ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖(-Complex.I) • potentialMulCLM V hV x - (-Complex.I) • potentialMulCLM V hV y‖ ≤
          L * ‖x - y‖) := fun R _ ↦ by
  let M : ℝ := ‖potentialMulCLM V hV‖
  refine ⟨max M (M * R), le_max_of_le_left (norm_nonneg _), fun x hx ↦ ?_, fun x y _ _ ↦ ?_⟩
  · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (((potentialMulCLM V hV).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))).trans (le_max_right M (M * R))
  · rw [← smul_sub, ← map_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact ((potentialMulCLM V hV).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (le_max_left M (M * R)) (norm_nonneg _))

/-- **Uniqueness of forward Duhamel mild solutions on `[0, ∞)`**: every mild solution agrees on
`[0, ∞)` with the unitary Schrödinger evolution `t ↦ schrodingerGroup V hV t u₀`. -/
theorem eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsMildSchrodingerPotentialSol V hV u₀ u) :
    Set.EqOn u (fun t ↦ schrodingerGroup V hV t u₀) (Ici 0) := fun t ht ↦ by
  have hu' := isDuhamelMildOn_def.mp (isMildSchrodingerPotentialSol_def.mp hu)
  have hg' := isDuhamelMildOn_def.mp (isMildSchrodingerPotentialSol_def.mp
    (isMildSchrodingerPotentialSol_schrodingerGroup V hV u₀))
  have hu_Icc : IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
      (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 (Icc 0 t) u₀ u :=
    isDuhamelMildOn_def.mpr ⟨hu'.1.mono Icc_subset_Ici_self, fun s hs ↦ hu'.2 s hs.1⟩
  have hg_Icc : IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
      (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 (Icc 0 t) u₀
      (fun s ↦ schrodingerGroup V hV s u₀) :=
    isDuhamelMildOn_def.mpr ⟨hg'.1.mono Icc_subset_Ici_self, fun s hs ↦ hg'.2 s hs.1⟩
  exact duhamelMild_unique_on_Icc isStronglyContinuousIsometricGroup_schrodingerPropagator
    (localLip_potentialNonlin V hV) ⟨le_rfl, ht⟩ hu_Icc hg_Icc t ⟨ht, le_rfl⟩

/-- **Uniqueness of global Duhamel mild solutions on `ℝ`**: every global mild solution equals
`t ↦ schrodingerGroup V hV t u₀`. -/
theorem eq_schrodingerGroup_of_isGlobalMildSchrodingerPotentialSol {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsGlobalMildSchrodingerPotentialSol V hV u₀ u) :
    u = fun t ↦ schrodingerGroup V hV t u₀ := by
  funext t
  have hu' := isDuhamelMildOn_def.mp (isGlobalMildSchrodingerPotentialSol_def.mp hu)
  have hg' := isDuhamelMildOn_def.mp (isGlobalMildSchrodingerPotentialSol_def.mp
    (isGlobalMildSchrodingerPotentialSol_schrodingerGroup V hV u₀))
  let a : ℝ := min 0 t
  let b : ℝ := max 0 t
  have hu_Icc : IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
      (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 (Icc a b) u₀ u :=
    isDuhamelMildOn_def.mpr ⟨hu'.1.mono (subset_univ _), fun s _ ↦ hu'.2 s trivial⟩
  have hg_Icc : IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ)
      (fun f ↦ (-Complex.I) • potentialMulCLM V hV f) 0 (Icc a b) u₀
      (fun s ↦ schrodingerGroup V hV s u₀) :=
    isDuhamelMildOn_def.mpr ⟨hg'.1.mono (subset_univ _), fun s _ ↦ hg'.2 s trivial⟩
  exact duhamelMild_unique_on_Icc isStronglyContinuousIsometricGroup_schrodingerPropagator
    (localLip_potentialNonlin V hV) ⟨min_le_left 0 t, le_max_left 0 t⟩ hu_Icc hg_Icc t
    ⟨min_le_right 0 t, le_max_right 0 t⟩

/-- **Global forward well-posedness on `[0, ∞)`**: for every `V ∈ L^∞(E, ℝ)` and
`u₀ ∈ L²(E, ℂ)`, there exists a mild solution of `i ∂_t u + Δ u = V u`, `u(0) = u₀` on `[0, ∞)`,
unique up to equality on `[0, ∞)`. -/
theorem existsUnique_isMildSchrodingerPotentialSol (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    ∃ u : ℝ → Lp ℂ 2 (volume : Measure E),
      IsMildSchrodingerPotentialSol V hV u₀ u ∧
        ∀ v : ℝ → Lp ℂ 2 (volume : Measure E),
          IsMildSchrodingerPotentialSol V hV u₀ v → Set.EqOn v u (Ici 0) :=
  ⟨fun t ↦ schrodingerGroup V hV t u₀, isMildSchrodingerPotentialSol_schrodingerGroup V hV u₀,
    fun _ hv ↦ eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol hv⟩

/-- **Global two-sided well-posedness on `ℝ`**: for every `V ∈ L^∞(E, ℝ)` and `u₀ ∈ L²(E, ℂ)`,
there exists a unique global Duhamel mild solution `u : ℝ → L²(E, ℂ)` of `i ∂_t u + Δ u = V u`,
`u(0) = u₀`. -/
theorem existsUnique_isGlobalMildSchrodingerPotentialSol (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    ∃! u : ℝ → Lp ℂ 2 (volume : Measure E),
      IsGlobalMildSchrodingerPotentialSol V hV u₀ u :=
  ⟨fun t ↦ schrodingerGroup V hV t u₀,
    isGlobalMildSchrodingerPotentialSol_schrodingerGroup V hV u₀,
    fun _ hv ↦ eq_schrodingerGroup_of_isGlobalMildSchrodingerPotentialSol hv⟩

/-- **Bundled `C([0, ∞), L²(E, ℂ))` existence and uniqueness**: there is a unique continuous map
`u : C(Ici 0, L²(E, ℂ))` solving the Duhamel mild equation on `[0, ∞)`. -/
theorem existsUnique_continuousMap_Ici_isMildSchrodingerPotentialSol (V : E → ℝ)
    (hV : MemLp V ∞ (volume : Measure E)) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    ∃! u : C(Ici (0 : ℝ), Lp ℂ 2 (volume : Measure E)),
      IsMildSchrodingerPotentialSol V hV u₀ (fun t ↦ u ⟨max t 0, le_max_right t 0⟩) := by
  let u_orb : C(Ici (0 : ℝ), Lp ℂ 2 (volume : Measure E)) :=
    ⟨fun t ↦ schrodingerGroup V hV t.1 u₀,
      (continuous_schrodingerGroup_apply V hV u₀).comp continuous_subtype_val⟩
  have hproj_cont : Continuous (fun t : ℝ ↦ (⟨max t 0, le_max_right t 0⟩ : Ici (0 : ℝ))) :=
    (continuous_id.max continuous_const).subtype_mk _
  have hmild : IsMildSchrodingerPotentialSol V hV u₀
      (fun t ↦ u_orb ⟨max t 0, le_max_right t 0⟩) := by
    rw [isMildSchrodingerPotentialSol_iff]
    refine ⟨(u_orb.continuous.comp hproj_cont).continuousOn, fun t ht ↦ ?_⟩
    have hmax : ∀ τ ∈ uIcc (0 : ℝ) t, max τ 0 = τ := fun τ hτ ↦ by
      rw [uIcc_of_le ht] at hτ; exact max_eq_left hτ.1
    dsimp [u_orb]
    rw [max_eq_left ht, (isMildSchrodingerPotentialSol_iff.mp
      (isMildSchrodingerPotentialSol_schrodingerGroup V hV u₀)).2 t ht]
    refine congrArg _ (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    rw [hmax τ hτ]
  refine ⟨u_orb, hmild, fun v hv ↦ ContinuousMap.ext fun ⟨t, ht⟩ ↦ ?_⟩
  have heq := eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol hv ht
  simpa only [u_orb, ContinuousMap.coe_mk, max_eq_left ht] using heq

/-- **Exact `L²` energy conservation on `[0, ∞)`**: every mild solution `u` of
`i ∂_t u + Δ u = V(x) u`, `u(0) = u₀` with bounded real potential `V` satisfies `‖u t‖ = ‖u₀‖` for
all `t ≥ 0`. -/
theorem norm_eq_of_isMildSchrodingerPotentialSol {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsMildSchrodingerPotentialSol V hV u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ = ‖u₀‖ := by
  rw [eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol hu ht, norm_schrodingerGroup_apply]

/-- **Exact `L²` energy conservation on `ℝ`** for global mild solutions. -/
theorem norm_eq_of_isGlobalMildSchrodingerPotentialSol {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsGlobalMildSchrodingerPotentialSol V hV u₀ u) (t : ℝ) :
    ‖u t‖ = ‖u₀‖ := by
  rw [eq_schrodingerGroup_of_isGlobalMildSchrodingerPotentialSol hu, norm_schrodingerGroup_apply]

/-- **Exact `L²` isometric stability**: any two mild solutions `u, v` on `[0, ∞)` with the same
bounded real potential `V` satisfy `‖u t - v t‖ = ‖u₀ - v₀‖` for all `t ≥ 0`. -/
theorem norm_sub_eq_of_isMildSchrodingerPotentialSol {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ v₀ : Lp ℂ 2 (volume : Measure E)}
    {u v : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsMildSchrodingerPotentialSol V hV u₀ u)
    (hv : IsMildSchrodingerPotentialSol V hV v₀ v) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t - v t‖ = ‖u₀ - v₀‖ := by
  rw [eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol hu ht,
    eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol hv ht, ← map_sub,
    norm_schrodingerGroup_apply]

/-- **Right/half-line strong differentiability** on `[0, ∞)` when
`u₀ ∈ (schrodingerHamiltonian V hV).domain`. -/
theorem hasDerivWithinAt_isMildSchrodingerPotentialSol_of_mem_domain {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsMildSchrodingerPotentialSol V hV u₀ u)
    (hu₀ : u₀ ∈ (schrodingerHamiltonian V hV).domain) {t : ℝ} (ht : 0 ≤ t) :
    ∃ hut : u t ∈ (schrodingerHamiltonian V hV).domain,
      HasDerivWithinAt u ((-Complex.I) • schrodingerHamiltonian V hV ⟨u t, hut⟩) (Ici 0) t := by
  have heq := eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol hu
  have hut : u t ∈ (schrodingerHamiltonian V hV).domain := by
    rw [heq ht]; exact schrodingerGroup_mem_domain hu₀ t
  refine ⟨hut, ?_⟩
  have hd := (hasDerivAt_schrodingerGroup_of_mem_domain hu₀ t).hasDerivWithinAt (s := Ici 0)
  have hval : (⟨schrodingerGroup V hV t u₀, schrodingerGroup_mem_domain hu₀ t⟩ :
      (schrodingerHamiltonian V hV).domain) = ⟨u t, hut⟩ := Subtype.ext (heq ht).symm
  rw [hval] at hd
  exact hd.congr (fun s hs ↦ heq hs) (heq ht)

/-- **Strong differentiability `i ∂_t u = H_V u` at positive times** for any forward mild solution
with `u₀ ∈ (schrodingerHamiltonian V hV).domain`. -/
theorem hasDerivAt_isMildSchrodingerPotentialSol_of_mem_domain {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsMildSchrodingerPotentialSol V hV u₀ u)
    (hu₀ : u₀ ∈ (schrodingerHamiltonian V hV).domain) {t : ℝ} (ht : 0 < t) :
    ∃ hut : u t ∈ (schrodingerHamiltonian V hV).domain,
      HasDerivAt u ((-Complex.I) • schrodingerHamiltonian V hV ⟨u t, hut⟩) t ∧
        Complex.I • deriv u t = schrodingerHamiltonian V hV ⟨u t, hut⟩ := by
  have heq := eqOn_schrodingerGroup_of_isMildSchrodingerPotentialSol hu
  have hut : u t ∈ (schrodingerHamiltonian V hV).domain := by
    rw [heq ht.le]; exact schrodingerGroup_mem_domain hu₀ t
  have hd₀ := hasDerivAt_schrodingerGroup_of_mem_domain hu₀ t
  have hval : (⟨schrodingerGroup V hV t u₀, schrodingerGroup_mem_domain hu₀ t⟩ :
      (schrodingerHamiltonian V hV).domain) = ⟨u t, hut⟩ := Subtype.ext (heq ht.le).symm
  rw [hval] at hd₀
  have hev : (fun s : ℝ ↦ schrodingerGroup V hV s u₀) =ᶠ[𝓝 t] u := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (heq (le_of_lt hs)).symm
  have hd : HasDerivAt u ((-Complex.I) • schrodingerHamiltonian V hV ⟨u t, hut⟩) t :=
    hd₀.congr_of_eventuallyEq hev.symm
  refine ⟨hut, hd, ?_⟩
  rw [hd.deriv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- **Global strong differentiability `i ∂_t u = H_V u` on all of `ℝ`** when
`u₀ ∈ (schrodingerHamiltonian V hV).domain`. -/
theorem hasDerivAt_isGlobalMildSchrodingerPotentialSol_of_mem_domain {V : E → ℝ}
    {hV : MemLp V ∞ (volume : Measure E)} {u₀ : Lp ℂ 2 (volume : Measure E)}
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsGlobalMildSchrodingerPotentialSol V hV u₀ u)
    (hu₀ : u₀ ∈ (schrodingerHamiltonian V hV).domain) (t : ℝ) :
    ∃ hut : u t ∈ (schrodingerHamiltonian V hV).domain,
      HasDerivAt u ((-Complex.I) • schrodingerHamiltonian V hV ⟨u t, hut⟩) t ∧
        Complex.I • deriv u t = schrodingerHamiltonian V hV ⟨u t, hut⟩ := by
  have heq := eq_schrodingerGroup_of_isGlobalMildSchrodingerPotentialSol hu
  have hut : u t ∈ (schrodingerHamiltonian V hV).domain := by
    rw [heq]; exact schrodingerGroup_mem_domain hu₀ t
  have hd₀ := hasDerivAt_schrodingerGroup_of_mem_domain hu₀ t
  have hval : (⟨schrodingerGroup V hV t u₀, schrodingerGroup_mem_domain hu₀ t⟩ :
      (schrodingerHamiltonian V hV).domain) = ⟨u t, hut⟩ :=
    Subtype.ext (congrFun heq t).symm
  rw [hval, ← heq] at hd₀
  refine ⟨hut, hd₀, ?_⟩
  rw [hd₀.deriv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

end MildWellPosedness

/-! ### Positive and negative non-vacuity and sharpness witnesses on `E = ℝ` -/

section RealWitnesses

private lemma memLp_cos_top_real : MemLp Real.cos ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound Real.continuous_cos.aestronglyMeasurable 1
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)

private lemma gaussian_toLp_ne_zero_real :
    let hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
    (SchwartzMap.gaussian hπ : 𝓢(ℝ, ℂ)).toLp 2 (volume : Measure ℝ) ≠ 0 := by
  intro hπ h0
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian hπ
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := g.toLp 2 (volume : Measure ℝ)
  have hsq0 : ∫ x : ℝ, ‖g x‖ ^ 2 = 0 := by
    have h1 : ⟪u₀, u₀⟫_ℂ = 0 := by rw [show u₀ = 0 from h0, inner_zero_left]
    rw [L2.inner_def] at h1
    have h2 : (∫ x : ℝ, ⟪(u₀ : ℝ → ℂ) x, (u₀ : ℝ → ℂ) x⟫_ℂ) =
        ∫ x : ℝ, ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [g.coeFn_toLp 2 (volume : Measure ℝ)] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h2, integral_complex_ofReal] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hpos : 0 < ∫ x : ℝ, ‖g x‖ ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (by fun_prop)
      (g.memLp 2 volume).norm.integrable_sq (fun _ ↦ sq_nonneg _)
      (by simp [g, SchwartzMap.gaussian_apply])
  linarith

/-- **Positive witness on `ℝ` (variable potential and compactly supported wave packet)**: for the
spatially varying potential `V(x) = cos x ∈ L^∞(ℝ)` and unit-norm wave packet `u₀ = 1_{[0, 1]}`,
the linear Schrödinger IVP admits a unique forward mild solution with `‖u t‖ = 1` for all
`t ≥ 0`. -/
theorem exists_mildSchrodingerPotentialSol_cos_wavePacket_real :
    ∃ (V : ℝ → ℝ) (hV : MemLp V ∞ (volume : Measure ℝ)) (u₀ : Lp ℂ 2 (volume : Measure ℝ))
      (u : ℝ → Lp ℂ 2 (volume : Measure ℝ)),
      (∃ x y : ℝ, V x ≠ V y) ∧ ‖u₀‖ = 1 ∧
        IsMildSchrodingerPotentialSol V hV u₀ u ∧ u 0 = u₀ ∧
        (∀ t : ℝ, 0 ≤ t → ‖u t‖ = 1) := by
  have hfin : (volume : Measure ℝ) (Icc (0 : ℝ) 1) ≠ ∞ := by simp
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hfin (1 : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul, measureReal_def,
      Real.volume_Icc]
    norm_num
  refine ⟨Real.cos, memLp_cos_top_real, u₀,
    fun t ↦ schrodingerGroup Real.cos memLp_cos_top_real t u₀, ⟨0, Real.pi, ?_⟩, hu₀_norm,
    isMildSchrodingerPotentialSol_schrodingerGroup Real.cos memLp_cos_top_real u₀,
    (isMildSchrodingerPotentialSol_schrodingerGroup Real.cos memLp_cos_top_real u₀).apply_zero,
    fun t _ ↦ ?_⟩
  · rw [Real.cos_zero, Real.cos_pi]; norm_num
  · rw [norm_schrodingerGroup_apply, hu₀_norm]

/-- **Positive classical witness on `ℝ` (Gaussian state in `D(H_V)` with `V(x) = cos x`)**: the
Schwartz Gaussian belongs to `D(-Δ + cos)` on `L²(ℝ, ℂ)` with strictly positive conserved `L²` norm
and strong derivative `i ∂_t u = H_V u` at every `t ∈ ℝ`. -/
theorem exists_classicalSchrodingerPotentialSol_cos_gaussian_real :
    ∃ (V : ℝ → ℝ) (hV : MemLp V ∞ (volume : Measure ℝ)) (u₀ : Lp ℂ 2 (volume : Measure ℝ))
      (u : ℝ → Lp ℂ 2 (volume : Measure ℝ)),
      u₀ ≠ 0 ∧ u₀ ∈ (schrodingerHamiltonian V hV).domain ∧
        IsGlobalMildSchrodingerPotentialSol V hV u₀ u ∧
        (∀ t : ℝ, ‖u t‖ = ‖u₀‖) ∧
        (∀ t : ℝ, ∃ hut : u t ∈ (schrodingerHamiltonian V hV).domain,
          Complex.I • deriv u t = schrodingerHamiltonian V hV ⟨u t, hut⟩) := by
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian hπ
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := g.toLp 2 (volume : Measure ℝ)
  have hu₀_dom : u₀ ∈ (schrodingerHamiltonian Real.cos memLp_cos_top_real).domain := by
    rw [schrodingerHamiltonian_domain]
    exact schwartz_toLp_mem_freeSchrodingerOp_domain g
  let u : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun t ↦ schrodingerGroup Real.cos memLp_cos_top_real t u₀
  have hu_sol := isGlobalMildSchrodingerPotentialSol_schrodingerGroup Real.cos memLp_cos_top_real u₀
  refine ⟨Real.cos, memLp_cos_top_real, u₀, u, gaussian_toLp_ne_zero_real, hu₀_dom, hu_sol,
    norm_eq_of_isGlobalMildSchrodingerPotentialSol hu_sol, fun t ↦ ?_⟩
  obtain ⟨hut, -, heq⟩ :=
    hasDerivAt_isGlobalMildSchrodingerPotentialSol_of_mem_domain hu_sol hu₀_dom t
  exact ⟨hut, heq⟩

/-- **Negative witness on `ℝ` (non-stationarity under positive Hamiltonian `-Δ + 1`)**: for a
nonzero initial state `u₀ ∈ D(-Δ + 1)`, the constant curve `t ↦ u₀` is *not* a mild solution of
`i ∂_t u + Δ u = u` on `[0, ∞)`. -/
theorem exists_not_isMildSchrodingerPotentialSol_const_real :
    ∃ (V : ℝ → ℝ) (hV : MemLp V ∞ (volume : Measure ℝ)) (u₀ : Lp ℂ 2 (volume : Measure ℝ)),
      u₀ ≠ 0 ∧ (fun _ : ℝ ↦ u₀) 0 = u₀ ∧
        ¬ IsMildSchrodingerPotentialSol V hV u₀ (fun _ : ℝ ↦ u₀) := by
  have hV1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound continuous_const.aestronglyMeasurable 1 (.of_forall fun _ ↦ by norm_num)
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian hπ
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := g.toLp 2 (volume : Measure ℝ)
  have hu₀_ne : u₀ ≠ 0 := gaussian_toLp_ne_zero_real
  have hu₀_dom : u₀ ∈ (schrodingerHamiltonian (fun _ : ℝ ↦ (1 : ℝ)) hV1).domain := by
    rw [schrodingerHamiltonian_domain]
    exact schwartz_toLp_mem_freeSchrodingerOp_domain g
  refine ⟨fun _ ↦ 1, hV1, u₀, hu₀_ne, rfl, fun hsol ↦ ?_⟩
  obtain ⟨hut, -, heq⟩ :=
    hasDerivAt_isMildSchrodingerPotentialSol_of_mem_domain hsol hu₀_dom zero_lt_one
  have hderiv0 : deriv (fun _ : ℝ ↦ u₀) 1 = 0 := deriv_const (1 : ℝ) u₀
  rw [hderiv0, smul_zero] at heq
  have hinner0 : (⟪u₀, schrodingerHamiltonian (fun _ : ℝ ↦ (1 : ℝ)) hV1 ⟨u₀, hut⟩⟫_ℂ).re = 0 := by
    rw [← heq, inner_zero_right, Complex.zero_re]
  have hV_eq : potentialMulCLM (fun _ : ℝ ↦ (1 : ℝ)) hV1 u₀ = u₀ := by
    apply Lp.ext
    filter_upwards [potentialMulCLM_apply_ae (fun _ : ℝ ↦ (1 : ℝ)) hV1 u₀] with x hx
    simp [hx]
  have hre_norm : (⟪u₀, u₀⟫_ℂ).re = ‖u₀‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [schrodingerHamiltonian_apply, hV_eq, inner_add_right, Complex.add_re, hre_norm] at hinner0
  dsimp only at hinner0
  have hu₀_free : u₀ ∈ (freeSchrodingerOp ℝ).domain :=
    schwartz_toLp_mem_freeSchrodingerOp_domain g
  have hnonneg : 0 ≤ (⟪u₀, freeSchrodingerOp ℝ ⟨u₀, hu₀_free⟩⟫_ℂ).re :=
    (isNonnegative_freeSchrodingerOp ℝ).re_inner_nonneg ⟨u₀, hu₀_free⟩
  have hpos_norm : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  linarith

/-- **Negative sharpness witness on `ℝ` (imaginary potential `-i` breaks `L²`-norm conservation)**:
replacing a real potential `V` by the constant imaginary potential `-i` (`N(f) = (-i)(-i f) = -f`)
produces a global Duhamel mild solution `u(t) = e^{-t} S(t) u₀` on `[0, ∞)` whose `L²(ℝ)` norm
strictly decays (`‖u 1‖ < ‖u₀‖`), showing that real-valuedness of `V` is essential for energy
conservation. -/
theorem exists_duhamelMild_dissipative_norm_strict_decay_real :
    ∃ (u₀ : Lp ℂ 2 (volume : Measure ℝ)) (u : ℝ → Lp ℂ 2 (volume : Measure ℝ)),
      u₀ ≠ 0 ∧
        IsDuhamelMildOn (TauCeti.schrodingerPropagator ℂ) (fun f ↦ -f) 0 (Ici 0) u₀ u ∧
        ‖u 1‖ < ‖u₀‖ := by
  have hfin : (volume : Measure ℝ) (Icc (0 : ℝ) 1) ≠ ∞ := by simp
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hfin (1 : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul, measureReal_def,
      Real.volume_Icc]
    norm_num
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  let u : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun t ↦ ((Real.exp (-t) : ℝ) : ℂ) • TauCeti.schrodingerPropagator ℂ t u₀
  have hS := isStronglyContinuousIsometricGroup_schrodingerPropagator (E := ℝ)
  have hu_cont : Continuous u :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).smul
      (hS.continuous_apply u₀)
  refine ⟨u₀, u, hu₀_ne, isDuhamelMildOn_def.mpr ⟨hu_cont.continuousOn, fun t _ ↦ ?_⟩, ?_⟩
  · rw [sub_zero]
    have hfun : (fun τ : ℝ ↦ TauCeti.schrodingerPropagator ℂ (t - τ) (-u τ)) =
        fun τ : ℝ ↦ ((-Real.exp (-τ) : ℝ) : ℂ) • TauCeti.schrodingerPropagator ℂ t u₀ := by
      ext τ; dsimp only [u]
      rw [map_neg, map_smul, ← hS.add_apply, sub_add_cancel, Complex.ofReal_neg, neg_smul]
    rw [hfun, intervalIntegral.integral_smul_const]
    have hint_real : ∫ τ in (0 : ℝ)..t, -Real.exp (-τ) = Real.exp (-t) - 1 := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ :=
        fun τ _ ↦ by simpa using (hasDerivAt_id τ).neg.exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 t), neg_zero,
        Real.exp_zero]
    have hint_cplx : (∫ τ in (0 : ℝ)..t, ((-Real.exp (-τ) : ℝ) : ℂ)) =
        ((Real.exp (-t) : ℝ) : ℂ) - 1 := by
      rw [intervalIntegral.integral_ofReal, hint_real, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hint_cplx, sub_smul, one_smul]
    dsimp only [u]; abel
  · dsimp only [u]
    rw [norm_smul, hS.norm_apply, hu₀_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

end RealWitnesses

end SchrodingerPotential
