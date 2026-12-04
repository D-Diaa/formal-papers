module

public import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
public import PaperLib.Analysis.PDE.Magnetostatics.DemagOperator
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import PaperLib.Analysis.Sobolev.FourierPlancherel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Distributional Maxwell Characterization and Magnetostatic Self-Energy

Building on `PaperLib.Analysis.PDE.Magnetostatics.DemagOperator`, this module proves the
distributional static Maxwell characterization of the whole-space demagnetizing operator $H_d$ on
$L^2(\mathbb{R}^3; \mathbb{R}^3)$, introduces the domain zero-extension operator, the symmetric
magnetostatic interaction bilinear form, and the magnetostatic self-energy on any subset
$\Omega \subseteq \mathbb{R}^3$, proves the Magnetostatic Inequality and its quadratic polarization
identity, and provides Helmholtz-projection identities together with a strictly positive-energy
witness on the open unit ball.

## Main declarations

* Schwartz differential operators and distributional Maxwell characterization:
  `PaperLib.Magnetostatics.gradSchwartz`, `PaperLib.Magnetostatics.gradSchwartz_apply`,
  `PaperLib.Magnetostatics.integral_add_demagField_inner_gradient_eq_zero`,
  `PaperLib.Magnetostatics.integral_demagField_inner_vecCurl_eq_zero`,
  `PaperLib.Magnetostatics.partialSchwartz`, `PaperLib.Magnetostatics.curlSchwartz`,
  `PaperLib.Magnetostatics.curlSchwartz_apply`,
  `PaperLib.Magnetostatics.eq_demagField_of_distributional_maxwell`.
* Domain zero-extension, bilinear form, self-energy, and Magnetostatic Inequality:
  `PaperLib.Magnetostatics.extendByZeroLp`, `PaperLib.Magnetostatics.norm_extendByZeroLp`,
  `PaperLib.Magnetostatics.coeFn_extendByZeroLp_of_nullMeasurableSet`,
  `PaperLib.Magnetostatics.coeFn_extendByZeroLp`, `PaperLib.Magnetostatics.inner_extendByZeroLp`,
  `PaperLib.Magnetostatics.magnetostaticBilinear`,
  `PaperLib.Magnetostatics.magnetostaticBilinear_symm`,
  `PaperLib.Magnetostatics.magnetostaticEnergy`,
  `PaperLib.Magnetostatics.magnetostaticEnergy_eq_norm_sq`,
  `PaperLib.Magnetostatics.magnetostaticEnergy_nonneg`,
  `PaperLib.Magnetostatics.continuous_magnetostaticEnergy`,
  `PaperLib.Magnetostatics.magnetostaticBilinear_add_sub_two_mul`,
  `PaperLib.Magnetostatics.magnetostaticBilinear_add_eq_two_mul_iff`,
  `PaperLib.Magnetostatics.magnetostaticEnergy_sub_two_mul_le`.
* Helmholtz projection identities and non-vacuity witness:
  `PaperLib.Magnetostatics.demagField_gradient_eq_neg`,
  `PaperLib.Magnetostatics.demagField_vecCurl_eq_zero`,
  `PaperLib.Magnetostatics.exists_nontrivial_magnetostaticEnergy`.
-/

public section

noncomputable section

namespace PaperLib.Magnetostatics

open ContinuousLinearMap Filter IncompressibleNavierStokes MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform Gradient InnerProductSpace
  RealInnerProductSpace SchwartzMap Topology

/-! ### Distributional Maxwell characterization of `demagField` -/

section MaxwellCharacterization

/-- Classical gradient $\nabla \varphi$ of a real Schwartz function $\varphi \in
\mathcal{S}(\mathbb{R}^3, \mathbb{R})$ as an element of $\mathcal{S}(\mathbb{R}^3, \mathbb{R}^3)$.
-/
def gradSchwartz (φ : 𝓢(Vec3, ℝ)) : 𝓢(Vec3, Vec3) :=
  (SchwartzMap.postcompCLM
    ((InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearMap)).comp
    (SchwartzMap.fderivCLM ℝ Vec3 ℝ) φ

/-- Pointwise evaluation of `gradSchwartz`. -/
@[simp, grind =]
theorem gradSchwartz_apply (φ : 𝓢(Vec3, ℝ)) (x : Vec3) :
    gradSchwartz φ x = _root_.gradient (φ : Vec3 → ℝ) x := by
  unfold gradSchwartz; rfl

private lemma bochnerPlancherelEquiv_gradSchwartz_ae (φ : 𝓢(Vec3, ℝ)) :
    (⇑(Lp.bochnerPlancherelEquiv Vec3 CVec3
        (toComplexVec3Lp ((gradSchwartz φ).toLp 2 volume))) : Vec3 → CVec3)
      =ᵐ[volume] fun ξ ↦
        (Complex.I * (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))) ξ) • toComplexVec3 ξ := by
  let u := SchwartzMap.realToW1p φ
  let g := toComplexVec3Lp ((gradSchwartz φ).toLp 2 volume)
  have hcoord : ∀ j : Fin 3,
      (fun ξ : Vec3 ↦ (Lp.bochnerPlancherelEquiv Vec3 CVec3 g) ξ j)
      =ᵐ[volume] fun ξ : Vec3 ↦
        (Complex.I * (Lp.bochnerPlancherelEquiv Vec3 ℂ (TauCeti.W1p.toComplexLp u)) ξ) *
          (ξ j : ℂ) := fun j ↦ by
    have hdir : (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3) g =
        TauCeti.W1p.dirDerivComplexLp u (EuclideanSpace.single j 1) := by
      apply Lp.ext
      filter_upwards [(EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).coeFn_compLpL g,
        coeFn_toComplexVec3Lp ((gradSchwartz φ).toLp 2 volume),
        (gradSchwartz φ).coeFn_toLp 2 volume,
        TauCeti.W1p.coeFn_dirDerivComplexLp_ae u (EuclideanSpace.single j 1),
        SchwartzMap.coeFn_gradient_realToW1p_ae φ] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5, gradSchwartz_apply, PiLp.proj_apply, toComplexVec3_apply,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    filter_upwards [bochnerPlancherelEquiv_coord_ae g j,
      TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u (EuclideanSpace.single j 1)]
      with ξ hξ1 hξ2
    rw [hξ1, hdir, hξ2]; simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]; ring
  filter_upwards [eventually_all.mpr hcoord] with ξ hξ
  ext j; simpa using hξ j

/-- Gauss's law / distributional divergence equation $\mathrm{div}(m + H_d m) = 0$ on
$\mathbb{R}^3$: for every $m \in L^2(\mathbb{R}^3; \mathbb{R}^3)$ and every real Schwartz test
function $\varphi \in \mathcal{S}(\mathbb{R}^3, \mathbb{R})$,
$\int_{\mathbb{R}^3} \langle m(x) + (H_d m)(x), \nabla \varphi(x) \rangle\,\mathrm{d}x = 0$. -/
theorem integral_add_demagField_inner_gradient_eq_zero
    (m : Lp Vec3 2 (volume : Measure Vec3)) (φ : 𝓢(Vec3, ℝ)) :
    ∫ x : Vec3, ⟪m x + demagField m x, _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ = 0 := by
  let gLp : Lp Vec3 2 (volume : Measure Vec3) := (gradSchwartz φ).toLp 2 volume
  have hint_eq : ∫ x : Vec3, ⟪m x + demagField m x, _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ =
      ⟪m + demagField m, gLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add m (demagField m), (gradSchwartz φ).coeFn_toLp 2 volume]
      with x h1 h2
    rw [h1, h2, Pi.add_apply, gradSchwartz_apply]
  rw [hint_eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← inner_toComplexVec3Lp, map_add,
    ← (Lp.bochnerPlancherelEquiv Vec3 CVec3).inner_map_map, map_add, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_add (Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp m))
      (Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp (demagField m))),
    bochnerPlancherelEquiv_demagField_ae m,
    bochnerPlancherelEquiv_gradSchwartz_ae φ] with ξ h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, inner_smul_right]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hdot : ⟪(Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp m)) ξ +
        demagSymbol ξ ((Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp m)) ξ),
        toComplexVec3 ξ⟫_ℂ = 0 := by
      rw [inner_add_left, demagSymbol_apply, inner_neg_left, inner_smul_left, map_mul, map_inv₀,
        map_pow, Complex.conj_ofReal, inner_conj_symm, inner_toComplexVec3,
        real_inner_self_eq_norm_sq, Complex.ofReal_pow]
      have hnz : (‖ξ‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
      rw [mul_right_comm, inv_mul_cancel₀ hnz, one_mul, add_neg_cancel]
    rw [hdot, mul_zero]; rfl

private lemma bochnerPlancherelEquiv_vecCurl_ae_of_w1p {ψ : Vec3 → Vec3}
    (u : Fin 3 → TauCeti.W1p (volume : Measure Vec3) ⊤ 2)
    (hu_val : ∀ k : Fin 3, (⇑(TauCeti.W1p.value (u k)) : Vec3 → ℝ) =ᵐ[volume] fun x ↦ ψ x k)
    (hu_grad : ∀ k : Fin 3,
      (⇑(TauCeti.W1p.gradient (u k)) : Vec3 → Vec3) =ᵐ[volume]
        _root_.gradient (fun x ↦ ψ x k))
    (hψ_mem : MemLp ψ 2 (volume : Measure Vec3))
    (hcurl_mem : MemLp (vecCurl ψ) 2 (volume : Measure Vec3)) :
    (⇑(Lp.bochnerPlancherelEquiv Vec3 CVec3
        (toComplexVec3Lp (hcurl_mem.toLp (vecCurl ψ)))) : Vec3 → CVec3)
      =ᵐ[volume] fun ξ ↦
        Complex.I • crossCVec3 (toComplexVec3 ξ)
          ((Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp (hψ_mem.toLp ψ))) ξ) := by
  let ψC := toComplexVec3Lp (hψ_mem.toLp ψ)
  let cC := toComplexVec3Lp (hcurl_mem.toLp (vecCurl ψ))
  have hdir_eq : ∀ k j : Fin 3,
      (fun ξ : Vec3 ↦ (Lp.bochnerPlancherelEquiv Vec3 ℂ
        (TauCeti.W1p.dirDerivComplexLp (u k) (EuclideanSpace.single j 1))) ξ)
      =ᵐ[volume] fun ξ : Vec3 ↦
        (Complex.I * (ξ j : ℂ)) * ((Lp.bochnerPlancherelEquiv Vec3 CVec3 ψC) ξ k) := fun k j ↦ by
    have hu_eq : TauCeti.W1p.toComplexLp (u k) =
        (EuclideanSpace.proj k : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3) ψC := by
      apply Lp.ext
      filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae (u k), hu_val k,
        (EuclideanSpace.proj k : CVec3 →L[ℂ] ℂ).coeFn_compLpL ψC,
        coeFn_toComplexVec3Lp (hψ_mem.toLp ψ), hψ_mem.coeFn_toLp] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5, PiLp.proj_apply, toComplexVec3_apply]
    filter_upwards [TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae (u k)
        (EuclideanSpace.single j 1), bochnerPlancherelEquiv_coord_ae ψC k] with ξ h1 h2
    rw [h1, hu_eq, ← h2]; simp [EuclideanSpace.inner_single_right]
  have hcurl_coord : ∀ m : Fin 3,
      (fun ξ : Vec3 ↦ (Lp.bochnerPlancherelEquiv Vec3 CVec3 cC) ξ m) =ᵐ[volume] fun ξ : Vec3 ↦
        (Complex.I * (ξ (curlIndexPair m).1 : ℂ)) *
            ((Lp.bochnerPlancherelEquiv Vec3 CVec3 ψC) ξ (curlIndexPair m).2) -
          (Complex.I * (ξ (curlIndexPair m).2 : ℂ)) *
            ((Lp.bochnerPlancherelEquiv Vec3 CVec3 ψC) ξ (curlIndexPair m).1) := fun m ↦ by
    let a := (curlIndexPair m).1
    let b := (curlIndexPair m).2
    have hsub : (EuclideanSpace.proj m : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3) cC =
        TauCeti.W1p.dirDerivComplexLp (u b) (EuclideanSpace.single a 1) -
          TauCeti.W1p.dirDerivComplexLp (u a) (EuclideanSpace.single b 1) := by
      apply Lp.ext
      filter_upwards [(EuclideanSpace.proj m : CVec3 →L[ℂ] ℂ).coeFn_compLpL cC,
        coeFn_toComplexVec3Lp (hcurl_mem.toLp (vecCurl ψ)), hcurl_mem.coeFn_toLp,
        Lp.coeFn_sub (TauCeti.W1p.dirDerivComplexLp (u b) (EuclideanSpace.single a 1))
          (TauCeti.W1p.dirDerivComplexLp (u a) (EuclideanSpace.single b 1)),
        TauCeti.W1p.coeFn_dirDerivComplexLp_ae (u b) (EuclideanSpace.single a 1),
        TauCeti.W1p.coeFn_dirDerivComplexLp_ae (u a) (EuclideanSpace.single b 1),
        hu_grad b, hu_grad a] with x h1 h2 h3 h4 h5 h6 h7 h8
      have hgrad : ∀ i k : Fin 3,
          ⟪EuclideanSpace.single i (1 : ℝ), _root_.gradient (fun y ↦ ψ y k) x⟫_ℝ =
            fderiv ℝ (fun y ↦ ψ y k) x (EuclideanSpace.single i 1) := fun i k ↦ by
        rw [real_inner_comm, _root_.gradient, InnerProductSpace.toDual_symm_apply]
      rw [h1, h2, h3, h4, Pi.sub_apply, h5, h6, h7, h8, PiLp.proj_apply,
        toComplexVec3_apply, vecCurl_apply, Complex.ofReal_sub, hgrad a b, hgrad b a]
    have hpl_sub := congrArg (Lp.bochnerPlancherelEquiv Vec3 ℂ) hsub
    rw [map_sub] at hpl_sub
    filter_upwards [bochnerPlancherelEquiv_coord_ae cC m,
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.dirDerivComplexLp (u b) (EuclideanSpace.single a 1)))
        (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.dirDerivComplexLp (u a) (EuclideanSpace.single b 1))),
      hdir_eq b a, hdir_eq a b] with ξ h1 h2 h3 h4
    rw [h1, congrFun (congrArg (fun q : Lp ℂ 2 (volume : Measure Vec3) ↦ (q : Vec3 → ℂ))
      hpl_sub) ξ, h2, Pi.sub_apply, h3, h4]
  filter_upwards [eventually_all.mpr hcurl_coord] with ξ hξ
  ext m
  dsimp only [ψC, cC] at hξ
  fin_cases m <;> simp only [hξ, PiLp.smul_apply, smul_eq_mul, crossCVec3_apply_zero,
    crossCVec3_apply_one, crossCVec3_apply_two, toComplexVec3_apply, curlIndexPair_zero,
    curlIndexPair_one, curlIndexPair_two, Fin.reduceFinMk, Fin.isValue] <;> ring

/-- Magnetostatic Ampere's law / distributional curl-free equation $\mathrm{curl}(H_d m) = 0$ on
$\mathbb{R}^3$: for every $m \in L^2(\mathbb{R}^3; \mathbb{R}^3)$ and every compactly supported
$C^2$ vector field $\psi : \mathbb{R}^3 \to \mathbb{R}^3$,
$\int_{\mathbb{R}^3} \langle (H_d m)(x), (\nabla \times \psi)(x) \rangle\,\mathrm{d}x = 0$. -/
theorem integral_demagField_inner_vecCurl_eq_zero
    (m : Lp Vec3 2 (volume : Measure Vec3)) {ψ : Vec3 → Vec3}
    (hψ : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x : Vec3, ⟪demagField m x, vecCurl ψ x⟫_ℝ = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ_mem : MemLp ψ 2 (volume : Measure Vec3) :=
    hψ1.continuous.memLp_of_hasCompactSupport hψ_cs
  have hcurl_mem : MemLp (vecCurl ψ) 2 (volume : Measure Vec3) :=
    (hψ.vecCurl (m := 0) (by norm_num)).continuous.memLp_of_hasCompactSupport hψ_cs.vecCurl
  have hint_eq : ∫ x : Vec3, ⟪demagField m x, vecCurl ψ x⟫_ℝ =
      ⟪demagField m, hcurl_mem.toLp (vecCurl ψ)⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hcurl_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hint_eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← inner_toComplexVec3Lp,
    ← (Lp.bochnerPlancherelEquiv Vec3 CVec3).inner_map_map, L2.inner_def]
  have hex : ∀ k : Fin 3, ∃ v : TauCeti.W1p (volume : Measure Vec3) ⊤ 2,
      (⇑(TauCeti.W1p.value v) : Vec3 → ℝ) =ᵐ[volume] (fun x ↦ ψ x k) ∧
      (⇑(TauCeti.W1p.gradient v) : Vec3 → Vec3) =ᵐ[volume]
        _root_.gradient (fun x ↦ ψ x k) := fun k ↦ by
    obtain ⟨v, hv, hg, -, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := (volume : Measure Vec3)) (p := 2)
      ((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hψ1)
      (hψ_cs.comp_left (map_zero (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ)))
    exact ⟨v, hv, hg⟩
  choose u hu_val hu_grad using hex
  refine integral_eq_zero_of_ae ?_
  filter_upwards [bochnerPlancherelEquiv_demagField_ae m,
    bochnerPlancherelEquiv_vecCurl_ae_of_w1p u hu_val hu_grad hψ_mem hcurl_mem] with ξ h1 h2
  rw [h1, h2, inner_smul_right]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [demagSymbol_apply, inner_neg_left, inner_smul_left, inner_toComplexVec3_crossCVec3,
      mul_zero, neg_zero, mul_zero]; rfl

/-- Coordinate partial derivative $\partial_j \psi_k$ of a vector Schwartz function $\psi \in
\mathcal{S}(\mathbb{R}^3, \mathbb{R}^3)$. -/
def partialSchwartz (j k : Fin 3) (ψ : 𝓢(Vec3, Vec3)) : 𝓢(Vec3, ℝ) :=
  (SchwartzMap.fderivCLM ℝ Vec3 ℝ (ψ.postcompCLM (EuclideanSpace.proj k))).postcompCLM
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))

private lemma partialSchwartz_apply (j k : Fin 3) (ψ : 𝓢(Vec3, Vec3)) (x : Vec3) :
    partialSchwartz j k ψ x = fderiv ℝ (fun y ↦ ψ y k) x (EuclideanSpace.single j 1) := by
  unfold partialSchwartz; rfl

/-- Three-dimensional curl $\nabla \times \psi$ of a vector Schwartz function $\psi \in
\mathcal{S}(\mathbb{R}^3, \mathbb{R}^3)$ as an element of $\mathcal{S}(\mathbb{R}^3, \mathbb{R}^3)$.
-/
def curlSchwartz (ψ : 𝓢(Vec3, Vec3)) : 𝓢(Vec3, Vec3) :=
  let e : Fin 3 → (ℝ →L[ℝ] Vec3) := fun k ↦
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))
  SchwartzMap.postcompCLM (e 0) (partialSchwartz 1 2 ψ - partialSchwartz 2 1 ψ) +
    SchwartzMap.postcompCLM (e 1) (partialSchwartz 2 0 ψ - partialSchwartz 0 2 ψ) +
    SchwartzMap.postcompCLM (e 2) (partialSchwartz 0 1 ψ - partialSchwartz 1 0 ψ)

/-- Pointwise evaluation of `curlSchwartz`. -/
@[simp, grind =]
theorem curlSchwartz_apply (ψ : 𝓢(Vec3, Vec3)) (x : Vec3) :
    curlSchwartz ψ x = vecCurl (ψ : Vec3 → Vec3) x := by
  unfold curlSchwartz; ext m
  fin_cases m <;>
    simp [partialSchwartz_apply, vecCurl_apply, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two]

private lemma bochnerPlancherelEquiv_curlSchwartz_ae (ψ : 𝓢(Vec3, Vec3)) :
    (⇑(Lp.bochnerPlancherelEquiv Vec3 CVec3
        (toComplexVec3Lp ((curlSchwartz ψ).toLp 2 volume))) : Vec3 → CVec3)
      =ᵐ[volume] fun ξ ↦
        Complex.I • crossCVec3 (toComplexVec3 ξ)
          ((Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp (ψ.toLp 2 volume))) ξ) := by
  let u : Fin 3 → TauCeti.W1p (volume : Measure Vec3) ⊤ 2 :=
    fun k ↦ SchwartzMap.realToW1p (ψ.postcompCLM (EuclideanSpace.proj k))
  have hcurl_eq : (curlSchwartz ψ : Vec3 → Vec3) = vecCurl (ψ : Vec3 → Vec3) :=
    funext (curlSchwartz_apply ψ)
  have hcurl_mem : MemLp (vecCurl (ψ : Vec3 → Vec3)) 2 (volume : Measure Vec3) := by
    rw [← hcurl_eq]; exact (curlSchwartz ψ).memLp 2 volume
  have htoLp_eq : (curlSchwartz ψ).toLp 2 volume =
      hcurl_mem.toLp (vecCurl (ψ : Vec3 → Vec3)) := by
    apply Lp.ext
    filter_upwards [(curlSchwartz ψ).coeFn_toLp 2 volume, hcurl_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2, hcurl_eq]
  rw [htoLp_eq]
  exact bochnerPlancherelEquiv_vecCurl_ae_of_w1p u
    (fun k ↦ SchwartzMap.coeFn_value_realToW1p_ae _)
    (fun k ↦ SchwartzMap.coeFn_gradient_realToW1p_ae _) (ψ.memLp 2 volume) hcurl_mem

private lemma exists_schwartz_bochnerFourier_real_pair (f : Vec3 → ℝ)
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    ∃ φ₁ φ₂ : 𝓢(Vec3, ℝ),
      (fun ξ : Vec3 ↦
        (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ₁))) ξ +
        Complex.I * (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ₂))) ξ)
      =ᵐ[volume] fun ξ : Vec3 ↦ (f ξ : ℂ) := by
  let F₁ := Lp.bochnerPlancherelEquiv Vec3 ℂ
  let ψ : 𝓢(Vec3, ℂ) := (hf_cs.toSchwartzMap hf_cd).postcompCLM Complex.ofRealCLM
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let sc : Vec3 ≃L[ℝ] Vec3 := (LinearEquiv.smulOfNeZero ℝ Vec3 c hc).toContinuousLinearEquiv
  let G : 𝓢(Vec3, ℂ) :=
    ((2 * Real.pi) ^ (-(Module.finrank ℝ Vec3 : ℝ) / 2) : ℝ) •
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ sc (𝓕 ψ))
  have hG : F₁ (G.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    have hG_eq : (G : Vec3 → ℂ) = fun ξ : Vec3 ↦ bochnerFourier (ψ : Vec3 → ℂ) (-ξ) := by
      ext ξ
      rw [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        bochnerFourier_eq_smul_fourier, SchwartzMap.fourier_coe,
        show (2 * Real.pi)⁻¹ • (-ξ) = c • ξ by dsimp [c]; rw [smul_neg, neg_smul]]; rfl
    filter_upwards [G.integrable.coeFn_bochnerPlancherelEquiv_toLp (G.memLp 2 volume),
      ψ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [show G.toLp 2 volume = (G.memLp 2 volume).toLp G from rfl, hx1, hx2, hG_eq]
    exact Lp.bochnerFourier_bochnerFourier_neg_schwartz ψ x
  let φ₁ : 𝓢(Vec3, ℝ) := G.postcompCLM Complex.reCLM
  let φ₂ : 𝓢(Vec3, ℝ) := G.postcompCLM Complex.imCLM
  let u₁ := TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ₁)
  let u₂ := TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ₂)
  refine ⟨φ₁, φ₂, ?_⟩
  have hpre : u₁ + Complex.I • u₂ = G.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u₁ (Complex.I • u₂), Lp.coeFn_smul Complex.I u₂,
      SchwartzMap.toComplexLp_realToW1p_ae φ₁, SchwartzMap.toComplexLp_realToW1p_ae φ₂,
      G.coeFn_toLp 2 volume] with x ha hs hre him hGx
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hre, him, hGx]
    simp only [φ₁, φ₂, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I _]; exact Complex.re_add_im (G x)
  have hcomb : F₁ u₁ + Complex.I • F₁ u₂ = ψ.toLp 2 volume := by
    rw [← map_smul, ← map_add, hpre, hG]
  filter_upwards [Lp.coeFn_add (F₁ u₁) (Complex.I • F₁ u₂), Lp.coeFn_smul Complex.I (F₁ u₂),
    ψ.coeFn_toLp 2 volume] with ξ ha hs hψ
  have hcombξ := congrFun (congrArg (fun q : Lp ℂ 2 (volume : Measure Vec3) ↦ (q : Vec3 → ℂ))
    hcomb) ξ
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul] at hcombξ
  rw [hcombξ, hψ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    HasCompactSupport.toSchwartzMap_toFun]

private lemma locallyIntegrable_of_bound_norm {E : Type*} [NormedAddCommGroup E]
    (f : Lp CVec3 2 (volume : Measure Vec3)) {g : Vec3 → E} (hg : AEStronglyMeasurable g volume)
    (C : ℝ) (hbound : ∀ᵐ ξ : Vec3 ∂volume, ‖g ξ‖ ≤ C * ‖f ξ‖ * ‖ξ‖) :
    LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]
  intro K hK; obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hfK : IntegrableOn (fun ξ : Vec3 ↦ (|C| * R) * ‖f ξ‖) K volume :=
    (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK).norm.const_mul _
  refine hfK.mono' hg.restrict ?_
  filter_upwards [ae_restrict_of_ae hbound, ae_restrict_mem hK.measurableSet] with ξ h1 h2
  have hC : C ≤ |C| := le_abs_self C; have hξR : ‖ξ‖ ≤ R := hR ξ h2
  calc ‖g ξ‖ ≤ C * ‖f ξ‖ * ‖ξ‖ := h1
    _ ≤ |C| * ‖f ξ‖ * R := by gcongr
    _ = |C| * R * ‖f ξ‖ := by ring

private lemma bochnerPlancherelEquiv_schwartz_single_ae (φ : 𝓢(Vec3, ℝ)) (k : Fin 3) :
    let e : ℝ →L[ℝ] Vec3 := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))
    let ψ : 𝓢(Vec3, Vec3) := φ.postcompCLM e
    (⇑(Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp (ψ.toLp 2 volume))) : Vec3 → CVec3)
      =ᵐ[volume] fun ξ ↦
        (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))) ξ •
            EuclideanSpace.single k (1 : ℂ) := by
  intro e ψ; let u := toComplexVec3Lp (ψ.toLp 2 volume)
  have hcoord : ∀ j : Fin 3,
      (fun ξ : Vec3 ↦ (Lp.bochnerPlancherelEquiv Vec3 CVec3 u) ξ j) =ᵐ[volume] fun ξ : Vec3 ↦
        ((Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))) ξ •
            (EuclideanSpace.single k (1 : ℂ) : CVec3)) j := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk
      have hP : (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3) u =
          TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ) := by
        apply Lp.ext
        filter_upwards [(EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).coeFn_compLpL u,
          coeFn_toComplexVec3Lp (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume,
          SchwartzMap.toComplexLp_realToW1p_ae φ] with x h1 h2 h3 h4
        rw [h1, h2, h3, h4]; simp [ψ, e]
      filter_upwards [bochnerPlancherelEquiv_coord_ae u j] with ξ h1; rw [h1, hP]; simp
    · have hP : (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3) u =
          0 := by
        apply Lp.ext
        filter_upwards [(EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).coeFn_compLpL u,
          coeFn_toComplexVec3Lp (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume,
          Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)] with x h1 h2 h3 h4
        rw [h1, h2, h3, h4]; simp [ψ, e, hjk]
      filter_upwards [bochnerPlancherelEquiv_coord_ae u j] with ξ h1; rw [h1, hP]; simp [hjk]
  filter_upwards [eventually_all.mpr hcoord] with ξ hξ; ext j; exact hξ j

private lemma ae_zero_of_schwartz_pair_zero {g : Vec3 → ℂ} (hg_loc : LocallyIntegrable g volume)
    (hpair : ∀ φ : 𝓢(Vec3, ℝ),
      Integrable (fun ξ : Vec3 ↦
        (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))) ξ * g ξ) ∧
      ∫ ξ : Vec3,
        (Lp.bochnerPlancherelEquiv Vec3 ℂ
          (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))) ξ * g ξ = 0) :
    ∀ᵐ ξ : Vec3 ∂volume, g ξ = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc fun f hf_cd hf_cs ↦ ?_
  obtain ⟨φ₁, φ₂, hΦ⟩ := exists_schwartz_bochnerFourier_real_pair f hf_cd hf_cs
  obtain ⟨hi1, hz1⟩ := hpair φ₁; obtain ⟨hi2, hz2⟩ := hpair φ₂
  let Φ (φ : 𝓢(Vec3, ℝ)) :=
    Lp.bochnerPlancherelEquiv Vec3 ℂ (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))
  have hcomb : ∫ ξ : Vec3, f ξ • g ξ =
      ∫ ξ : Vec3, (Φ φ₁ ξ * g ξ + Complex.I * (Φ φ₂ ξ * g ξ)) := by
    refine integral_congr_ae (hΦ.mono fun ξ hξ ↦ ?_)
    have hξ' : Φ φ₁ ξ + Complex.I * Φ φ₂ ξ = (f ξ : ℂ) := hξ
    dsimp only; rw [Complex.real_smul, ← hξ']; ring
  rw [hcomb, integral_add hi1 (hi2.const_mul Complex.I), integral_const_mul, hz1, hz2,
    mul_zero, add_zero]

/-- **Distributional Maxwell characterization of the demagnetizing field**: if
$w \in L^2(\mathbb{R}^3; \mathbb{R}^3)$ satisfies $\mathrm{div}(m + w) = 0$ and
$\mathrm{curl}\,w = 0$ in the sense of Schwartz distributions on $\mathbb{R}^3$, then
$w = H_d m$. -/
theorem eq_demagField_of_distributional_maxwell
    {m w : Lp Vec3 2 (volume : Measure Vec3)}
    (hdiv : ∀ φ : 𝓢(Vec3, ℝ),
      ∫ x : Vec3, ⟪m x + w x, _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ = 0)
    (hcurl : ∀ ψ : 𝓢(Vec3, Vec3),
      ∫ x : Vec3, ⟪w x, vecCurl (ψ : Vec3 → Vec3) x⟫_ℝ = 0) :
    w = demagField m := by
  let F := Lp.bochnerPlancherelEquiv Vec3 CVec3
  let M_hat := F (toComplexVec3Lp m)
  let W_hat := F (toComplexVec3Lp w)
  have hdiv_loc : LocallyIntegrable (fun ξ : Vec3 ↦ ⟪M_hat ξ + W_hat ξ, toComplexVec3 ξ⟫_ℂ)
      volume := by
    refine locallyIntegrable_of_bound_norm (M_hat + W_hat)
      (((Lp.aestronglyMeasurable M_hat).add (Lp.aestronglyMeasurable W_hat)).inner
        toComplexVec3.continuous.aestronglyMeasurable) 1 ?_
    filter_upwards [Lp.coeFn_add M_hat W_hat] with ξ hξ
    rw [one_mul, ← norm_toComplexVec3 ξ]
    exact (norm_inner_le_norm (M_hat ξ + W_hat ξ) (toComplexVec3 ξ)).trans
      (by rw [← Pi.add_apply, ← hξ])
  have hdiv_ae : ∀ᵐ ξ : Vec3 ∂volume, ⟪M_hat ξ + W_hat ξ, toComplexVec3 ξ⟫_ℂ = 0 := by
    refine ae_zero_of_schwartz_pair_zero hdiv_loc fun φ ↦ ?_
    let Φ := Lp.bochnerPlancherelEquiv Vec3 ℂ (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))
    let G := toComplexVec3Lp ((gradSchwartz φ).toLp 2 volume)
    have hint : Integrable (fun ξ : Vec3 ↦ ⟪(F (toComplexVec3Lp (m + w))) ξ, F G ξ⟫_ℂ) :=
      L2.integrable_inner _ _
    have hpt : (fun ξ : Vec3 ↦ ⟪(F (toComplexVec3Lp (m + w))) ξ, F G ξ⟫_ℂ)
        =ᵐ[volume] fun ξ : Vec3 ↦ Complex.I * (Φ ξ * ⟪M_hat ξ + W_hat ξ, toComplexVec3 ξ⟫_ℂ) := by
      filter_upwards [Lp.coeFn_add M_hat W_hat, bochnerPlancherelEquiv_gradSchwartz_ae φ]
        with ξ h1 h2
      have hadd : F (toComplexVec3Lp (m + w)) = M_hat + W_hat := by rw [map_add, map_add]
      rw [hadd, h1, Pi.add_apply, h2, inner_smul_right]; ring
    have hint2 : Integrable (fun ξ : Vec3 ↦ Φ ξ * ⟪M_hat ξ + W_hat ξ, toComplexVec3 ξ⟫_ℂ) := by
      refine ((hint.congr hpt).const_mul (-Complex.I)).congr (ae_of_all volume fun ξ ↦ ?_)
      dsimp only; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    refine ⟨hint2, ?_⟩
    have hzero : ∫ ξ : Vec3, ⟪(F (toComplexVec3Lp (m + w))) ξ, F G ξ⟫_ℂ = 0 := by
      rw [← L2.inner_def, F.inner_map_map, inner_toComplexVec3Lp, L2.inner_def]
      have hcongr : (fun x : Vec3 ↦ ⟪(m + w) x, ((gradSchwartz φ).toLp 2 volume) x⟫_ℝ)
          =ᵐ[volume] fun x : Vec3 ↦ ⟪m x + w x, _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ := by
        filter_upwards [Lp.coeFn_add m w, (gradSchwartz φ).coeFn_toLp 2 volume] with x hx1 hx2
        rw [hx1, hx2, Pi.add_apply, gradSchwartz_apply]
      rw [integral_congr_ae hcongr, hdiv φ, Complex.ofReal_zero]
    rw [integral_congr_ae hpt, integral_const_mul, mul_eq_zero] at hzero
    exact hzero.resolve_left Complex.I_ne_zero
  have hcurl_ae : ∀ᵐ ξ : Vec3 ∂volume, crossCVec3 (toComplexVec3 ξ) (W_hat ξ) = 0 := by
    have hcoord : ∀ k : Fin 3,
        ∀ᵐ ξ : Vec3 ∂volume, star ((crossCVec3 (toComplexVec3 ξ) (W_hat ξ)) k) = 0 := fun k ↦ by
      have hloc : LocallyIntegrable
          (fun ξ : Vec3 ↦ star ((crossCVec3 (toComplexVec3 ξ) (W_hat ξ)) k)) volume := by
        have hae := Complex.conjCLE.continuous.comp_aestronglyMeasurable
          ((EuclideanSpace.proj k : CVec3 →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_crossCVec3_right (Lp.aestronglyMeasurable W_hat)))
        refine locallyIntegrable_of_bound_norm W_hat hae 4 (ae_of_all volume fun ξ ↦ ?_)
        rw [norm_star]
        calc ‖(crossCVec3 (toComplexVec3 ξ) (W_hat ξ)) k‖
            ≤ ‖crossCVec3 (toComplexVec3 ξ) (W_hat ξ)‖ := PiLp.norm_apply_le _ k
          _ ≤ 4 * (‖toComplexVec3 ξ‖ * ‖W_hat ξ‖) := norm_crossCVec3_le _ _
          _ = 4 * ‖W_hat ξ‖ * ‖ξ‖ := by rw [norm_toComplexVec3]; ring
      refine ae_zero_of_schwartz_pair_zero hloc fun φ ↦ ?_
      let e : ℝ →L[ℝ] Vec3 :=
        ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))
      let ψ : 𝓢(Vec3, Vec3) := φ.postcompCLM e
      let Φ := Lp.bochnerPlancherelEquiv Vec3 ℂ
        (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))
      let C := toComplexVec3Lp ((curlSchwartz ψ).toLp 2 volume)
      have hint : Integrable (fun ξ : Vec3 ↦ ⟪W_hat ξ, F C ξ⟫_ℂ) := L2.integrable_inner _ _
      have hpt : (fun ξ : Vec3 ↦ ⟪W_hat ξ, F C ξ⟫_ℂ) =ᵐ[volume] fun ξ : Vec3 ↦
            -Complex.I * (Φ ξ * star ((crossCVec3 (toComplexVec3 ξ) (W_hat ξ)) k)) := by
        filter_upwards [bochnerPlancherelEquiv_curlSchwartz_ae ψ,
          bochnerPlancherelEquiv_schwartz_single_ae φ k] with ξ h1 h2
        rw [h1, h2, crossCVec3_smul_right, smul_smul, mul_comm Complex.I (Φ ξ), ← smul_smul,
          inner_smul_right, inner_I_smul_crossCVec3, EuclideanSpace.inner_single_right]
        simp only [← Complex.star_def]; ring
      have hint2 : Integrable
          (fun ξ : Vec3 ↦ Φ ξ * star ((crossCVec3 (toComplexVec3 ξ) (W_hat ξ)) k)) := by
        refine ((hint.congr hpt).const_mul Complex.I).congr (ae_of_all volume fun ξ ↦ ?_)
        dsimp only; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      refine ⟨hint2, ?_⟩
      have hzero : ∫ ξ : Vec3, ⟪W_hat ξ, F C ξ⟫_ℂ = 0 := by
        rw [← L2.inner_def, F.inner_map_map, inner_toComplexVec3Lp, L2.inner_def]
        have hcongr : (fun x : Vec3 ↦ ⟪w x, ((curlSchwartz ψ).toLp 2 volume) x⟫_ℝ)
            =ᵐ[volume] fun x : Vec3 ↦ ⟪w x, vecCurl (ψ : Vec3 → Vec3) x⟫_ℝ :=
          ((curlSchwartz ψ).coeFn_toLp 2 volume).mono fun x hx ↦ by
            dsimp only; rw [hx, curlSchwartz_apply]
        rw [integral_congr_ae hcongr, hcurl ψ, Complex.ofReal_zero]
      rw [integral_congr_ae hpt, integral_const_mul, mul_eq_zero] at hzero
      exact hzero.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    filter_upwards [eventually_all.mpr hcoord] with ξ hξ; ext k; exact star_eq_zero.mp (hξ k)
  have hne0 : ∀ᵐ ξ : Vec3 ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
  have hW_eq : W_hat = demagSymbolMulOp M_hat := by
    apply Lp.ext
    filter_upwards [coeFn_demagSymbolMulOp_ae M_hat, hdiv_ae, hcurl_ae, hne0]
      with ξ hdemag hdivξ hcurlξ hξ
    rw [hdemag, ← sub_eq_zero]
    refine eq_zero_of_inner_eq_zero_of_crossCVec3_eq_zero hξ ?_ ?_
    · rw [inner_sub_right, demagSymbol_apply, inner_neg_right, inner_smul_right,
        inner_toComplexVec3, real_inner_self_eq_norm_sq, Complex.ofReal_pow]
      have hnz : (‖ξ‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
      have hsc : ((‖ξ‖ : ℂ) ^ 2)⁻¹ * ⟪toComplexVec3 ξ, M_hat ξ⟫_ℂ * (‖ξ‖ : ℂ) ^ 2 =
          ⟪toComplexVec3 ξ, M_hat ξ⟫_ℂ := by rw [mul_right_comm, inv_mul_cancel₀ hnz, one_mul]
      have hdivξ' : ⟪toComplexVec3 ξ, M_hat ξ⟫_ℂ + ⟪toComplexVec3 ξ, W_hat ξ⟫_ℂ = 0 := by
        rw [← inner_add_right, ← inner_conj_symm]; simpa using congrArg (starRingEnd ℂ) hdivξ
      rw [sub_neg_eq_add, hsc, add_comm]; exact hdivξ'
    · have hcross_demag : crossCVec3 (toComplexVec3 ξ) (demagSymbol ξ (M_hat ξ)) = 0 := by
        rw [demagSymbol_apply, ← neg_smul, crossCVec3_smul_right,
          show crossCVec3 (toComplexVec3 ξ) (toComplexVec3 ξ) = 0 by
            ext i; fin_cases i <;> simp <;> ring, smul_zero]
      rw [crossCVec3_sub_right, hcurlξ, hcross_demag, sub_zero]
  apply toComplexVec3Lp_injective; apply F.injective
  rw [toComplexVec3Lp_demagField, bochnerPlancherelEquiv_demagComplexOp]; exact hW_eq

end MaxwellCharacterization

/-! ### Domain magnetostatic energy and Magnetostatic Inequality -/

section DomainMagnetostaticEnergy

/-- Isometric linear zero-extension of a square-integrable vector field on $\Omega \subseteq
\mathbb{R}^3$ to all of $\mathbb{R}^3$. -/
def extendByZeroLp (Ω : Set Vec3) :
    Lp Vec3 2 (volume.restrict Ω) →ₗᵢ[ℝ] Lp Vec3 2 (volume : Measure Vec3) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Vec3) (p := 2)
    (Measure.restrict_univ (μ := (volume : Measure Vec3)))).toLinearIsometry.comp
    ((TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec3)
      (measurableSet_toMeasurable (volume : Measure Vec3) Ω).nullMeasurableSet
      (subset_univ _)).comp
      (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Vec3) (p := 2)
        (Measure.restrict_toMeasurable_of_sfinite
          (μ := (volume : Measure Vec3)) Ω).symm).toLinearIsometry)

/-- Definitional unfolding of `extendByZeroLp`. -/
theorem extendByZeroLp_def (Ω : Set Vec3) :
    extendByZeroLp Ω =
      (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Vec3) (p := 2)
        (Measure.restrict_univ (μ := (volume : Measure Vec3)))).toLinearIsometry.comp
        ((TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec3)
          (measurableSet_toMeasurable (volume : Measure Vec3) Ω).nullMeasurableSet
          (subset_univ _)).comp
          (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Vec3) (p := 2)
            (Measure.restrict_toMeasurable_of_sfinite
              (μ := (volume : Measure Vec3)) Ω).symm).toLinearIsometry) := by
  unfold extendByZeroLp; rfl

/-- Zero-extension preserves the $L^2$ norm. -/
theorem norm_extendByZeroLp (Ω : Set Vec3) (m : Lp Vec3 2 (volume.restrict Ω)) :
    ‖extendByZeroLp Ω m‖ = ‖m‖ := (extendByZeroLp Ω).norm_map m

private lemma coeFn_extendByZeroLp_toMeasurable (Ω : Set Vec3)
    (m : Lp Vec3 2 (volume.restrict Ω)) :
    (extendByZeroLp Ω m : Vec3 → Vec3) =ᵐ[volume]
      (toMeasurable (volume : Measure Vec3) Ω).indicator (m : Vec3 → Vec3) := by
  let μ : Measure Vec3 := volume
  let Ω' := toMeasurable μ Ω
  have hΩ' : NullMeasurableSet Ω' μ := (measurableSet_toMeasurable μ Ω).nullMeasurableSet
  have hμ : μ.restrict Ω = μ.restrict Ω' := (Measure.restrict_toMeasurable_of_sfinite Ω).symm
  let m' := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Vec3) (p := 2) hμ m
  let extM := TauCeti.extendByZeroLpₗᵢ ℝ μ hΩ' (subset_univ Ω') m'
  have h1 : (extendByZeroLp Ω m : Vec3 → Vec3) =ᵐ[μ] (extM : Vec3 → Vec3) :=
    ae_of_all μ fun x ↦ by
      rw [extendByZeroLp_def]
      change ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Vec3) (p := 2)
        (Measure.restrict_univ (μ := μ)) extM : Lp Vec3 2 μ) : Vec3 → Vec3) x = extM x
      rw [TauCeti.coeFn_castLpₗᵢ]
  have h2 : (extM : Vec3 → Vec3) =ᵐ[μ] Ω'.indicator (m' : Vec3 → Vec3) := by
    simpa only [Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hΩ' (subset_univ Ω') m'
  have h3 : Ω'.indicator (m' : Vec3 → Vec3) =ᵐ[μ] Ω'.indicator (m : Vec3 → Vec3) :=
    ae_of_all μ fun x ↦ by
      by_cases hx : x ∈ Ω'
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, TauCeti.coeFn_castLpₗᵢ]
      · simp [hx]
  exact h1.trans (h2.trans h3)

/-- Almost-everywhere indicator representation of `extendByZeroLp Ω m` for any Lebesgue
null-measurable set $\Omega \subseteq \mathbb{R}^3$. -/
theorem coeFn_extendByZeroLp_of_nullMeasurableSet {Ω : Set Vec3}
    (hΩ : NullMeasurableSet Ω volume) (m : Lp Vec3 2 (volume.restrict Ω)) :
    (extendByZeroLp Ω m : Vec3 → Vec3) =ᵐ[volume] Ω.indicator (m : Vec3 → Vec3) :=
  (coeFn_extendByZeroLp_toMeasurable Ω m).trans
    (indicator_ae_eq_of_ae_eq_set (f := (m : Vec3 → Vec3)) hΩ.toMeasurable_ae_eq)

/-- Almost-everywhere indicator representation of `extendByZeroLp Ω m` for any Borel measurable
set $\Omega \subseteq \mathbb{R}^3$. -/
theorem coeFn_extendByZeroLp {Ω : Set Vec3} (hΩ : MeasurableSet Ω)
    (m : Lp Vec3 2 (volume.restrict Ω)) :
    (extendByZeroLp Ω m : Vec3 → Vec3) =ᵐ[volume] Ω.indicator (m : Vec3 → Vec3) :=
  coeFn_extendByZeroLp_of_nullMeasurableSet hΩ.nullMeasurableSet m

/-- Inner product against `extendByZeroLp Ω m` reduces to the restricted set integral over
$\Omega$. -/
theorem inner_extendByZeroLp (Ω : Set Vec3) (h : Lp Vec3 2 (volume : Measure Vec3))
    (m : Lp Vec3 2 (volume.restrict Ω)) :
    ⟪h, extendByZeroLp Ω m⟫_ℝ = ∫ x in Ω, ⟪h x, m x⟫_ℝ := by
  let μ : Measure Vec3 := volume; let Ω' := toMeasurable μ Ω
  have hΩ' : MeasurableSet Ω' := measurableSet_toMeasurable μ Ω
  have hμ : μ.restrict Ω = μ.restrict Ω' := (Measure.restrict_toMeasurable_of_sfinite Ω).symm
  rw [L2.inner_def]
  have hae : (fun x : Vec3 ↦ ⟪h x, (extendByZeroLp Ω m) x⟫_ℝ) =ᵐ[μ]
      Ω'.indicator (fun x : Vec3 ↦ ⟪h x, m x⟫_ℝ) := by
    filter_upwards [coeFn_extendByZeroLp_toMeasurable Ω m] with x hx
    rw [hx]; by_cases hx' : x ∈ Ω'
    · rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx']
    · rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx', inner_zero_right]
  rw [integral_congr_ae hae, integral_indicator hΩ']
  change ∫ x, ⟪h x, m x⟫_ℝ ∂(μ.restrict Ω') = ∫ x, ⟪h x, m x⟫_ℝ ∂(μ.restrict Ω)
  rw [← hμ]

/-- Symmetric magnetostatic interaction bilinear form on $\Omega \subseteq \mathbb{R}^3$:
$$B_\Omega(m, u) = -\int_\Omega \langle (H_d \tilde{u})(x), m(x) \rangle\,\mathrm{d}x,$$
where $\tilde{u} = E_\Omega u$ is the zero-extension of $u$. -/
def magnetostaticBilinear (Ω : Set Vec3) (m u : Lp Vec3 2 (volume.restrict Ω)) : ℝ :=
  -∫ x in Ω, ⟪demagField (extendByZeroLp Ω u) x, m x⟫_ℝ

/-- Definitional unfolding of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_def (Ω : Set Vec3) (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m u = -∫ x in Ω, ⟪demagField (extendByZeroLp Ω u) x, m x⟫_ℝ := by
  unfold magnetostaticBilinear; rfl

/-- Evaluation lemma for `magnetostaticBilinear`. -/
@[grind =]
theorem magnetostaticBilinear_apply (Ω : Set Vec3) (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m u = -∫ x in Ω, ⟪demagField (extendByZeroLp Ω u) x, m x⟫_ℝ := by
  unfold magnetostaticBilinear; rfl

/-- Whole-space $L^2$ inner product representation of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_eq_neg_inner (Ω : Set Vec3) (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m u = -⟪demagField (extendByZeroLp Ω u), extendByZeroLp Ω m⟫_ℝ := by
  rw [magnetostaticBilinear_apply, inner_extendByZeroLp]

/-- Symmetry of the magnetostatic bilinear form:
`magnetostaticBilinear Ω m u = magnetostaticBilinear Ω u m`. -/
theorem magnetostaticBilinear_symm (Ω : Set Vec3) (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m u = magnetostaticBilinear Ω u m := by
  rw [magnetostaticBilinear_eq_neg_inner, magnetostaticBilinear_eq_neg_inner,
    inner_demagField_symm, real_inner_comm]

/-- Left additivity of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_add_left (Ω : Set Vec3) (m₁ m₂ u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω (m₁ + m₂) u =
      magnetostaticBilinear Ω m₁ u + magnetostaticBilinear Ω m₂ u := by
  simp only [magnetostaticBilinear_eq_neg_inner, map_add, inner_add_right, neg_add]

/-- Right additivity of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_add_right (Ω : Set Vec3) (m u₁ u₂ : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m (u₁ + u₂) =
      magnetostaticBilinear Ω m u₁ + magnetostaticBilinear Ω m u₂ := by
  simp only [magnetostaticBilinear_eq_neg_inner, map_add, inner_add_left, neg_add]

/-- Left subtractivity of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_sub_left (Ω : Set Vec3) (m₁ m₂ u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω (m₁ - m₂) u =
      magnetostaticBilinear Ω m₁ u - magnetostaticBilinear Ω m₂ u := by
  simp only [magnetostaticBilinear_eq_neg_inner, map_sub, inner_sub_right]; ring

/-- Right subtractivity of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_sub_right (Ω : Set Vec3) (m u₁ u₂ : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m (u₁ - u₂) =
      magnetostaticBilinear Ω m u₁ - magnetostaticBilinear Ω m u₂ := by
  simp only [magnetostaticBilinear_eq_neg_inner, map_sub, inner_sub_left]; ring

/-- Left scalar linearity of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_smul_left (Ω : Set Vec3) (c : ℝ)
    (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω (c • m) u = c * magnetostaticBilinear Ω m u := by
  simp only [magnetostaticBilinear_eq_neg_inner, map_smul, inner_smul_right]; ring

/-- Right scalar linearity of `magnetostaticBilinear`. -/
theorem magnetostaticBilinear_smul_right (Ω : Set Vec3) (c : ℝ)
    (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m (c • u) = c * magnetostaticBilinear Ω m u := by
  rw [magnetostaticBilinear_symm, magnetostaticBilinear_smul_left, magnetostaticBilinear_symm]

/-- Domain magnetostatic self-energy functional on $\Omega \subseteq \mathbb{R}^3$:
$$E_{\mathrm{mag}}(\Omega, m) = B_\Omega(m, m) =
-\int_\Omega \langle (H_d \tilde{m})(x), m(x) \rangle\,\mathrm{d}x.$$ -/
def magnetostaticEnergy (Ω : Set Vec3) (m : Lp Vec3 2 (volume.restrict Ω)) : ℝ :=
  magnetostaticBilinear Ω m m

/-- Definitional unfolding of `magnetostaticEnergy`. -/
theorem magnetostaticEnergy_def (Ω : Set Vec3) (m : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticEnergy Ω m = magnetostaticBilinear Ω m m := by unfold magnetostaticEnergy; rfl

/-- Evaluation lemma for `magnetostaticEnergy`. -/
@[grind =]
theorem magnetostaticEnergy_apply (Ω : Set Vec3) (m : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticEnergy Ω m = -∫ x in Ω, ⟪demagField (extendByZeroLp Ω m) x, m x⟫_ℝ := by
  rw [magnetostaticEnergy_def, magnetostaticBilinear_apply]

/-- Exact stray-field $L^2$-norm-square representation:
`magnetostaticEnergy Ω m = ‖demagField (extendByZeroLp Ω m)‖ ^ 2`. -/
theorem magnetostaticEnergy_eq_norm_sq (Ω : Set Vec3) (m : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticEnergy Ω m = ‖demagField (extendByZeroLp Ω m)‖ ^ 2 := by
  rw [magnetostaticEnergy_def, magnetostaticBilinear_eq_neg_inner, neg_inner_demagField_self]

/-- Non-negativity of the magnetostatic self-energy: `0 ≤ magnetostaticEnergy Ω m`. -/
theorem magnetostaticEnergy_nonneg (Ω : Set Vec3) (m : Lp Vec3 2 (volume.restrict Ω)) :
    0 ≤ magnetostaticEnergy Ω m := by rw [magnetostaticEnergy_eq_norm_sq]; exact sq_nonneg _

/-- Continuity of the magnetostatic self-energy functional `magnetostaticEnergy Ω` on
$L^2(\Omega; \mathbb{R}^3)$. -/
@[continuity, fun_prop]
theorem continuous_magnetostaticEnergy (Ω : Set Vec3) : Continuous (magnetostaticEnergy Ω) := by
  rw [show magnetostaticEnergy Ω = fun m ↦ ‖demagField (extendByZeroLp Ω m)‖ ^ 2 from
    funext (magnetostaticEnergy_eq_norm_sq Ω)]
  exact ((demagField.continuous.comp (extendByZeroLp Ω).continuous).norm).pow 2

/-- **Magnetostatic Quadratic Polarization Identity**:
$B_\Omega(m, m) + B_\Omega(u, u) - 2 B_\Omega(u, m) = \|H_d(\widetilde{m - u})\|_{L^2}^2$. -/
theorem magnetostaticBilinear_add_sub_two_mul (Ω : Set Vec3)
    (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m m + magnetostaticBilinear Ω u u - 2 * magnetostaticBilinear Ω u m =
      ‖demagField (extendByZeroLp Ω (m - u))‖ ^ 2 := by
  rw [← magnetostaticEnergy_eq_norm_sq Ω (m - u), magnetostaticEnergy_def,
    magnetostaticBilinear_sub_left, magnetostaticBilinear_sub_right,
    magnetostaticBilinear_sub_right, magnetostaticBilinear_symm Ω m u]; ring

/-- **Equality Characterization in the Magnetostatic Inequality**:
$B_\Omega(m, m) + B_\Omega(u, u) = 2 B_\Omega(u, m) \iff H_d(\widetilde{m - u}) = 0$. -/
theorem magnetostaticBilinear_add_eq_two_mul_iff (Ω : Set Vec3)
    (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticBilinear Ω m m + magnetostaticBilinear Ω u u = 2 * magnetostaticBilinear Ω u m ↔
      demagField (extendByZeroLp Ω (m - u)) = 0 := by
  rw [← sub_eq_zero, magnetostaticBilinear_add_sub_two_mul, sq_eq_zero_iff, norm_eq_zero]

/-- **Magnetostatic Inequality** (variational lower bound for the stray-field energy):
for any $m, u \in L^2(\Omega; \mathbb{R}^3)$,
$E_{\mathrm{mag}}(\Omega, m) \ge -2 \int_\Omega \langle (H_d \tilde{u})(x), m(x) \rangle\,
\mathrm{d}x + \int_\Omega \langle (H_d \tilde{u})(x), u(x) \rangle\,\mathrm{d}x$. -/
theorem magnetostaticEnergy_sub_two_mul_le (Ω : Set Vec3)
    (m u : Lp Vec3 2 (volume.restrict Ω)) :
    magnetostaticEnergy Ω m ≥
      -2 * (∫ x in Ω, ⟪demagField (extendByZeroLp Ω u) x, m x⟫_ℝ) +
        (∫ x in Ω, ⟪demagField (extendByZeroLp Ω u) x, u x⟫_ℝ) := by
  have hge : 0 ≤ magnetostaticEnergy Ω m + magnetostaticBilinear Ω u u -
      2 * magnetostaticBilinear Ω m u := by
    rw [magnetostaticEnergy_def, magnetostaticBilinear_symm Ω m u,
      magnetostaticBilinear_add_sub_two_mul]
    exact sq_nonneg _
  have h1 : ∫ x in Ω, ⟪demagField (extendByZeroLp Ω u) x, m x⟫_ℝ =
      -magnetostaticBilinear Ω m u := by rw [magnetostaticBilinear_apply, neg_neg]
  have h2 : ∫ x in Ω, ⟪demagField (extendByZeroLp Ω u) x, u x⟫_ℝ =
      -magnetostaticBilinear Ω u u := by rw [magnetostaticBilinear_apply, neg_neg]
  rw [h1, h2, ge_iff_le]; linarith

end DomainMagnetostaticEnergy

/-! ### Helmholtz projection identities and non-vacuity witnesses -/

section Witnesses

/-- On any Schwartz gradient field $\nabla \varphi$, the demagnetizing operator acts as
$-\mathrm{id}$:
`demagField ((gradSchwartz φ).toLp 2 volume) = -((gradSchwartz φ).toLp 2 volume)`. -/
theorem demagField_gradient_eq_neg (φ : 𝓢(Vec3, ℝ)) :
    demagField ((gradSchwartz φ).toLp 2 volume) = -((gradSchwartz φ).toLp 2 volume) := by
  let g := (gradSchwartz φ).toLp 2 volume
  let F := Lp.bochnerPlancherelEquiv Vec3 CVec3
  refine toComplexVec3Lp_injective (F.injective ?_)
  rw [map_neg, map_neg]
  apply Lp.ext
  filter_upwards [bochnerPlancherelEquiv_demagField_ae g,
    Lp.coeFn_neg (F (toComplexVec3Lp g)), bochnerPlancherelEquiv_gradSchwartz_ae φ] with ξ h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · set c : ℂ := Complex.I * (Lp.bochnerPlancherelEquiv Vec3 ℂ
        (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p φ))) ξ
    rw [demagSymbol_apply, inner_smul_right, inner_toComplexVec3, real_inner_self_eq_norm_sq,
      Complex.ofReal_pow]
    have hnz : (‖ξ‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    rw [show ((‖ξ‖ : ℂ) ^ 2)⁻¹ * (c * (‖ξ‖ : ℂ) ^ 2) = c by
      rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]]

/-- On any Schwartz curl field $\nabla \times \psi$, the demagnetizing operator vanishes:
`demagField ((curlSchwartz ψ).toLp 2 volume) = 0`. -/
theorem demagField_vecCurl_eq_zero (ψ : 𝓢(Vec3, Vec3)) :
    demagField ((curlSchwartz ψ).toLp 2 volume) = 0 := by
  refine toComplexVec3Lp_injective ((Lp.bochnerPlancherelEquiv Vec3 CVec3).injective ?_)
  rw [map_zero, map_zero]; apply Lp.ext
  filter_upwards [bochnerPlancherelEquiv_demagField_ae ((curlSchwartz ψ).toLp 2 volume),
    bochnerPlancherelEquiv_curlSchwartz_ae ψ,
    Lp.coeFn_zero CVec3 2 (volume : Measure Vec3)] with ξ h1 h2 h3
  rw [h1, h2, h3, Pi.zero_apply]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [demagSymbol_apply, inner_smul_right, inner_toComplexVec3_crossCVec3, mul_zero, mul_zero,
      zero_smul, neg_zero]

/-- Non-vacuity witness: on the open unit ball $B(0, 1) \subset \mathbb{R}^3$, a constant unit
magnetization $m = e_0 \mathbf{1}_{B(0, 1)}$ is nonzero and has strictly positive magnetostatic
self-energy `0 < magnetostaticEnergy (Metric.ball (0 : Vec3) 1) m`. -/
theorem exists_nontrivial_magnetostaticEnergy :
    ∃ m : Lp Vec3 2 (volume.restrict (Metric.ball (0 : Vec3) 1)),
      m ≠ 0 ∧ 0 < magnetostaticEnergy (Metric.ball (0 : Vec3) 1) m := by
  let Ω : Set Vec3 := Metric.ball (0 : Vec3) 1
  let e₀ : Vec3 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun v : Vec3 ↦ v 0) h
  have hfin : IsFiniteMeasure ((volume : Measure Vec3).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm_mem : MemLp (fun _ : Vec3 ↦ e₀) 2 ((volume : Measure Vec3).restrict Ω) := memLp_const e₀
  let m : Lp Vec3 2 ((volume : Measure Vec3).restrict Ω) := hm_mem.toLp (fun _ : Vec3 ↦ e₀)
  refine ⟨m, ?_, ?_⟩
  · intro hm0; have hm' : hm_mem.toLp (fun _ : Vec3 ↦ e₀) = 0 := hm0
    have hae0 : (fun _ : Vec3 ↦ e₀) =ᵐ[(volume : Measure Vec3).restrict Ω] (0 : Vec3 → Vec3) :=
      hm_mem.coeFn_toLp.symm.trans (hm' ▸ Lp.coeFn_zero Vec3 2 ((volume : Measure Vec3).restrict Ω))
    have hmem : ∀ᵐ x : Vec3 ∂volume, x ∉ Ω :=
      ((ae_restrict_iff' measurableSet_ball).mp hae0).mono fun x hx hxΩ ↦ absurd (hx hxΩ) he0_ne
    have hnull : volume Ω = 0 := by simpa using ae_iff.mp hmem
    exact (Metric.measure_ball_pos (volume : Measure Vec3) (0 : Vec3) zero_lt_one).ne' hnull
  · rw [magnetostaticEnergy_eq_norm_sq]
    refine sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun hdemag0 ↦ ?_)
    let g : 𝓢(Vec3, ℝ) :=
      (SchwartzMap.gaussian (V := Vec3) (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM
    let p0 : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let φ : 𝓢(Vec3, ℝ) := SchwartzMap.smulLeftCLM ℝ p0 g
    have hφ_apply : ∀ x : Vec3, φ x = x 0 * Real.exp (-‖x‖ ^ 2 / 2) := fun x ↦ by
      rw [SchwartzMap.smulLeftCLM_apply_apply p0.hasTemperateGrowth g x, smul_eq_mul]
      change x 0 * (g x) = _
      simp only [g, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
      rw [show -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]
    have hgrad_inner : ∀ x : Vec3,
        ⟪e₀, _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ =
          (1 - (x 0) ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) := fun x ↦ by
      have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • e₀)) ((fderiv ℝ (φ : Vec3 → ℝ) x) e₀) 0 := by
        have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • e₀) e₀ 0 := by
          simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x
        have hfderiv : HasFDerivAt (φ : Vec3 → ℝ) (fderiv ℝ (φ : Vec3 → ℝ) x) (x + (0 : ℝ) • e₀) :=
          by simpa only [zero_smul, add_zero] using
            ((φ.smooth ⊤).differentiable (by simp) x).hasFDerivAt
        exact hfderiv.comp_hasDerivAt 0 hcurve
      have hfun_eq : (fun t : ℝ ↦ φ (x + t • e₀)) =
          fun t : ℝ ↦ (x 0 + t) * Real.exp (-(‖x‖ ^ 2 + 2 * t * x 0 + t ^ 2) / 2) := by
        ext t; rw [hφ_apply]
        have hnorm : ‖x + t • e₀‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x 0 + t ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            inner_smul_right, EuclideanSpace.inner_single_right]; simp [e₀]; ring
        rw [show (x + t • e₀) 0 = x 0 + t by simp [e₀], hnorm]
      have hd1 : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      have hd2 : HasDerivAt (fun t : ℝ ↦ -(‖x‖ ^ 2 + 2 * t * x 0 + t ^ 2) / 2) (-x 0) 0 := by
        have ha : HasDerivAt (fun t : ℝ ↦ ‖x‖ ^ 2 + 2 * t * x 0) (2 * x 0) 0 := by
          simpa [mul_comm, mul_assoc] using
            ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x 0)).const_add (‖x‖ ^ 2)
        have h1 : HasDerivAt (fun t : ℝ ↦ ‖x‖ ^ 2 + 2 * t * x 0 + t ^ 2) (2 * x 0) 0 := by
          convert ha.add (hasDerivAt_pow 2 (0 : ℝ)) using 1; simp
        convert h1.neg.div_const 2 using 1; ring
      rw [hfun_eq] at hcomp
      rw [_root_.gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply,
        hcomp.unique (hd1.mul hd2.exp)]
      simp only [add_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, one_mul]; ring
    have hint_zero := integral_add_demagField_inner_gradient_eq_zero (extendByZeroLp Ω m) φ
    have hdemag_ae : (demagField (extendByZeroLp Ω m) : Vec3 → Vec3) =ᵐ[volume] 0 :=
      hdemag0 ▸ Lp.coeFn_zero Vec3 2 (volume : Measure Vec3)
    have hint_ext : ∫ x : Vec3,
        ⟪(extendByZeroLp Ω m) x + demagField (extendByZeroLp Ω m) x,
          _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ =
        ∫ x in Ω, (1 - (x 0) ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
      have h1 : (fun x : Vec3 ↦
          ⟪(extendByZeroLp Ω m) x + demagField (extendByZeroLp Ω m) x,
            _root_.gradient (φ : Vec3 → ℝ) x⟫_ℝ) =ᵐ[volume]
          fun x : Vec3 ↦ ⟪((gradSchwartz φ).toLp 2 volume) x, (extendByZeroLp Ω m) x⟫_ℝ := by
        filter_upwards [hdemag_ae, (gradSchwartz φ).coeFn_toLp 2 volume] with x hx hg
        rw [hx, Pi.zero_apply, add_zero, hg, gradSchwartz_apply, real_inner_comm]
      rw [integral_congr_ae h1, ← L2.inner_def, inner_extendByZeroLp]
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hm_mem.coeFn_toLp,
        (gradSchwartz φ).coeFn_toLp 2 volume] with x hx hg hxΩ
      rw [hx hxΩ, hg, gradSchwartz_apply, real_inner_comm, hgrad_inner]
    let f : Vec3 → ℝ := fun x ↦ (1 - (x 0) ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)
    have hf_int : IntegrableOn f Ω volume :=
      ((by fun_prop : Continuous f).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
    have hf_pos : ∀ x ∈ Ω, 0 < f x := fun x hx ↦ by
      have hx0 : |x 0| < 1 := (PiLp.norm_apply_le x 0).trans_lt
        (by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx)
      exact mul_pos (sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)])) (Real.exp_pos _)
    have hpos_int : 0 < ∫ x in Ω, f x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ (hf_pos x hx).le) hf_int,
        inter_eq_right.mpr fun x hx ↦ (hf_pos x hx).ne']
      exact Metric.measure_ball_pos (volume : Measure Vec3) (0 : Vec3) zero_lt_one
    linarith [hint_zero.symm.trans hint_ext]

end Witnesses

end PaperLib.Magnetostatics
