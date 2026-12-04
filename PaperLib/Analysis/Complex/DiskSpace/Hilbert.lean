/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Hilbert-Space Structure, Szegő Kernel, and Weighted Composition Operators on $H^2(\mathbb{D})$

Equips the disc Hardy space `Complex.DiskHardySpace 2` ($H^2(\mathbb{D})$) with its canonical
complex Hilbert-space structure compatible with the radial $H^2$ norm, constructs the Szegő
reproducing kernel, and develops weighted composition operators via the Closed Graph Theorem:

1. **Isometric models, `InnerProductSpace ℂ`, monomial Hilbert basis & separability**:
   `toLpTwo` ($H^2(\mathbb{D}) \simeq_{\mathbb{C}} \ell^2(\mathbb{N})$ via Taylor coefficients),
   `tauCetiEquiv` ($H^2(\mathbb{D}) \simeq_{\mathbb{C}} H^2(\mathbb{T})$), `instInnerTwo`,
   `instInnerProductSpaceTwo` (with `toNormedSpace = instNormedSpaceComplex` definitionally),
   `hasSum_taylorCoeffCLM_inner`, `inner_eq_tsum_taylorCoeffCLM`, `integral_boundaryLp_inner`,
   `hilbertBasisMonomial`, `orthonormal_monomial_two`, `instSeparableSpaceTwo`, and
   `inner_conjInvolution`.
2. **Szegő reproducing kernel**: `reproducingKernel` ($K_u(z) = (1 - \bar u z)^{-1}$ for
   $u, z \in \mathbb{D}$), `taylorCoeffCLM_reproducingKernel`, `inner_reproducingKernel_left`,
   `inner_reproducingKernel_right`, `inner_reproducingKernel_reproducingKernel`,
   `norm_reproducingKernel_sq`, `norm_reproducingKernel`, `reproducingKernel_ne_zero`,
   `reproducingKernel_injective_on_ball`, `dense_span_reproducingKernel`, and
   `conjInvolution_reproducingKernel`.
3. **Weighted composition operators & kernel adjoints**: `InducesWeightedCompOp`, automatic
   continuity `weightedCompOp` via `LinearMap.continuous_of_isClosed_graph`,
   `inducesWeightedCompOp_of_bounded_weight`, `weightedCompOp_one_eq_compOp`, and the kernel
   adjoint identities `adjoint_weightedCompOp_reproducingKernel` and
   `adjoint_compOp_reproducingKernel`.

## Main declarations

* `Complex.DiskHardySpace.toLpTwo`, `Complex.DiskHardySpace.tauCetiEquiv`,
  `Complex.DiskHardySpace.instInnerTwo`, `Complex.DiskHardySpace.instInnerProductSpaceTwo`:
  linear isometric equivalences with $\ell^2(\mathbb{N})$ and `TauCeti.HardySpace`, and the
  diamond-free complex Hilbert-space structure on `DiskHardySpace 2`.
* `Complex.DiskHardySpace.hasSum_taylorCoeffCLM_inner`,
  `Complex.DiskHardySpace.inner_eq_tsum_taylorCoeffCLM`,
  `Complex.DiskHardySpace.integral_boundaryLp_inner`,
  `Complex.DiskHardySpace.hilbertBasisMonomial`,
  `Complex.DiskHardySpace.orthonormal_monomial_two`,
  `Complex.DiskHardySpace.instSeparableSpaceTwo`,
  `Complex.DiskHardySpace.inner_conjInvolution`:
  Taylor-series and boundary-$L^2$ inner-product representations, monomial Hilbert basis,
  separability, and Schwarz conjugation identity.
* `Complex.DiskHardySpace.reproducingKernel`,
  `Complex.DiskHardySpace.taylorCoeffCLM_reproducingKernel`,
  `Complex.DiskHardySpace.inner_reproducingKernel_left`,
  `Complex.DiskHardySpace.inner_reproducingKernel_right`,
  `Complex.DiskHardySpace.inner_reproducingKernel_reproducingKernel`,
  `Complex.DiskHardySpace.norm_reproducingKernel_sq`,
  `Complex.DiskHardySpace.norm_reproducingKernel`,
  `Complex.DiskHardySpace.reproducingKernel_ne_zero`,
  `Complex.DiskHardySpace.reproducingKernel_injective_on_ball`,
  `Complex.DiskHardySpace.dense_span_reproducingKernel`,
  `Complex.DiskHardySpace.conjInvolution_reproducingKernel`:
  Szegő reproducing kernel API on `DiskHardySpace 2`.
* `Complex.DiskHardySpace.InducesWeightedCompOp`, `Complex.DiskHardySpace.weightedCompOp`,
  `Complex.DiskHardySpace.inducesWeightedCompOp_of_bounded_weight`,
  `Complex.DiskHardySpace.weightedCompOp_one_eq_compOp`,
  `Complex.DiskHardySpace.adjoint_weightedCompOp_reproducingKernel`,
  `Complex.DiskHardySpace.adjoint_compOp_reproducingKernel`:
  weighted composition operators on $H^2(\mathbb{D})$ and their adjoint action on Szegő kernels.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex.DiskHardySpace

/-! ### Section 1: Isometric Models and Hilbert-Space Structure on $H^2(\mathbb{D})$ -/

section HilbertStructure

private lemma memℓp_taylorCoeffCLM (f : DiskHardySpace 2) :
    Memℓp (fun n : ℕ ↦ taylorCoeffCLM 2 n f) 2 :=
  memℓp_gen <| by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (parseval_diskHardySpace_two f).summable

private lemma radialMean_two_eq_circleAverage (g : ℂ → ℂ) (r : ℝ) :
    radialMean 2 g r = Real.circleAverage (fun w ↦ ‖g w‖ ^ 2) 0 r := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun w ↦ ‖g w‖ ^ 2) 0 r
  simp only [add_zero] at h1
  rw [← h1, radialMean_def, unitCircleMeasure_def]
  congr 1; funext θ
  rw [circleChar_def, fourier_apply, one_zsmul, Real.rpow_two]

private lemma satisfiesHardyBound_diskFunction (x : TauCeti.HardySpace) :
    SatisfiesHardyBound 2 x.diskFunction := by
  rw [satisfiesHardyBound_iff]
  refine ⟨‖x‖ ^ 2, fun r hr ↦ ?_⟩
  have hlim : Tendsto (fun s : ℝ ↦ radialMean 2 x.diskFunction s)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖x‖ ^ 2)) := by
    simpa only [← radialMean_two_eq_circleAverage] using
      x.tendsto_circleAverage_norm_sq_diskFunction
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
  exact radialMean_mono two_pos x.differentiableOn_diskFunction hr.1 hs.1.le hs.2

private lemma taylorCoeff_mkOf_diskFunction (x : TauCeti.HardySpace)
    (hb : SatisfiesHardyBound 2 x.diskFunction) :
    (⟨fun n : ℕ ↦
        taylorCoeffCLM 2 n (mkOfDifferentiableOn x.diskFunction x.differentiableOn_diskFunction hb),
      memℓp_taylorCoeffCLM _⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = TauCeti.hardyBasis.repr x := by
  set g : DiskHardySpace 2 :=
    mkOfDifferentiableOn x.diskFunction x.differentiableOn_diskFunction hb
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ taylorCoeffCLM 2 n g, memℓp_taylorCoeffCLM g⟩
  let y : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm v
  have hy_coeff : ∀ n : ℕ,
      fourierCoeff (y : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        taylorCoeffCLM 2 n g := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    exact congrFun (congrArg Subtype.val (TauCeti.hardyBasis.repr.apply_symm_apply v)) n
  have heq : Set.EqOn (y - x).diskFunction 0 (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsub : y - x = y + (-1 : ℂ) • x := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub, TauCeti.HardySpace.diskFunction_add y ((-1 : ℂ) • x) hz1,
      x.diskFunction_smul (-1 : ℂ), TauCeti.HardySpace.diskFunction_def, Pi.zero_apply]
    simp_rw [hy_coeff]
    rw [(hasSum_taylorCoeffCLM_mul_pow g hz).tsum_eq, mkOfDifferentiableOn_apply_of_mem _ _ hz]
    ring
  have hyx : y = x :=
    sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff (y - x)).mp heq)
  simpa only [y, LinearIsometryEquiv.apply_symm_apply] using congrArg TauCeti.hardyBasis.repr hyx

/-- Linear isometric equivalence between `DiskHardySpace 2` ($H^2(\mathbb{D})$) and
`lp (fun _ : ℕ ↦ ℂ) 2` ($\ell^2(\mathbb{N})$) sending each `f` to its Taylor coefficient
sequence `n ↦ taylorCoeffCLM 2 n f`. -/
noncomputable def toLpTwo : DiskHardySpace 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ taylorCoeffCLM 2 n f, by exact memℓp_taylorCoeffCLM f⟩
  invFun c :=
    let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm c
    mkOfDifferentiableOn x.diskFunction x.differentiableOn_diskFunction
      (by exact satisfiesHardyBound_diskFunction x)
  left_inv f := ext_of_taylorCoeffCLM_eq fun n ↦ by
    let c : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ taylorCoeffCLM 2 k f, memℓp_taylorCoeffCLM f⟩
    let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm c
    have h := congrFun (congrArg Subtype.val
      (taylorCoeff_mkOf_diskFunction x (satisfiesHardyBound_diskFunction x))) n
    simpa only [x, c, LinearIsometryEquiv.apply_symm_apply] using h
  right_inv c := by
    let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm c
    simpa only [x, LinearIsometryEquiv.apply_symm_apply] using
      taylorCoeff_mkOf_diskFunction x (satisfiesHardyBound_diskFunction x)
  map_add' f g := by ext n; exact (taylorCoeffCLM 2 n).map_add f g
  map_smul' c f := by ext n; exact (taylorCoeffCLM 2 n).map_smul c f
  norm_map' f := by
    let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ taylorCoeffCLM 2 n f, memℓp_taylorCoeffCLM f⟩
    have hv : ‖v‖ ^ 2 = ‖f‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h.trans (parseval_diskHardySpace_two f).tsum_eq
    change ‖v‖ = ‖f‖
    nlinarith [norm_nonneg v, norm_nonneg f]

@[simp, grind =]
theorem toLpTwo_apply (f : DiskHardySpace 2) (n : ℕ) :
    (toLpTwo f : ℕ → ℂ) n = taylorCoeffCLM 2 n f := rfl

@[simp, grind =]
theorem toLpTwo_symm_apply_of_mem (c : lp (fun _ : ℕ ↦ ℂ) 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    toLpTwo.symm c z = ∑' n : ℕ, c n * z ^ n := by
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm c
  change mkOfDifferentiableOn x.diskFunction x.differentiableOn_diskFunction
    (satisfiesHardyBound_diskFunction x) z = _
  rw [mkOfDifferentiableOn_apply_of_mem _ _ hz, TauCeti.HardySpace.diskFunction_def]
  congr 1; funext n
  rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =]
theorem toLpTwo_symm_apply_of_notMem (c : lp (fun _ : ℕ ↦ ℂ) 2) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    toLpTwo.symm c z = 0 :=
  (toLpTwo.symm c).eq_zero_of_notMem hz

/-- Linear isometric equivalence between `DiskHardySpace 2` ($H^2(\mathbb{D})$) and the boundary
Hardy Hilbert space `TauCeti.HardySpace` ($H^2(\mathbb{T}) \subset L^2(\mathbb{T})$). -/
noncomputable def tauCetiEquiv : DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  toLpTwo.trans TauCeti.hardyBasis.repr.symm

/-- Definitional factorization of `tauCetiEquiv` through `toLpTwo` and `TauCeti.hardyBasis`. -/
theorem tauCetiEquiv_def :
    tauCetiEquiv = toLpTwo.trans TauCeti.hardyBasis.repr.symm := rfl

@[simp, grind =]
theorem tauCetiEquiv_symm_apply_of_mem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    tauCetiEquiv.symm x z = x.diskFunction z := by
  change toLpTwo.symm (TauCeti.hardyBasis.repr x) z = x.diskFunction z
  rw [toLpTwo_symm_apply_of_mem _ hz, TauCeti.HardySpace.diskFunction_def]
  congr 1; funext n
  rw [TauCeti.hardyBasis_repr]

@[simp, grind =]
theorem tauCetiEquiv_symm_apply_of_notMem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    tauCetiEquiv.symm x z = 0 :=
  (tauCetiEquiv.symm x).eq_zero_of_notMem hz

@[simp, grind =]
theorem diskFunction_tauCetiEquiv_of_mem (f : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (tauCetiEquiv f).diskFunction z = f z := by
  rw [← tauCetiEquiv_symm_apply_of_mem (tauCetiEquiv f) hz, LinearIsometryEquiv.symm_apply_apply]

/-- Nonnegative Fourier coefficients of `tauCetiEquiv f` agree with the Taylor coefficients of `f`
at the origin. -/
theorem fourierCoeff_tauCetiEquiv (f : DiskHardySpace 2) (n : ℕ) :
    fourierCoeff (tauCetiEquiv f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
      taylorCoeffCLM 2 n f := by
  rw [← TauCeti.hardyBasis_repr, tauCetiEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, toLpTwo_apply]

/-- Complex inner product on `DiskHardySpace 2` pulled back from `lp (fun _ : ℕ ↦ ℂ) 2` via
`toLpTwo` (conjugate-linear in the first entry and complex-linear in the second). -/
noncomputable instance instInnerTwo : Inner ℂ (DiskHardySpace 2) :=
  ⟨fun f g ↦ ⟪toLpTwo f, toLpTwo g⟫_ℂ⟩

/-- Definitional formula for the inner product on `DiskHardySpace 2`. -/
theorem inner_def (f g : DiskHardySpace 2) : ⟪f, g⟫_ℂ = ⟪toLpTwo f, toLpTwo g⟫_ℂ := rfl

/-- Complex Hilbert-space (`InnerProductSpace ℂ`) structure on `DiskHardySpace 2` whose underlying
`NormedSpace ℂ` structure is definitionally `instNormedSpaceComplex`. -/
noncomputable instance instInnerProductSpaceTwo : InnerProductSpace ℂ (DiskHardySpace 2) where
  toNormedSpace := instNormedSpaceComplex
  toInner := instInnerTwo
  norm_sq_eq_re_inner f := by
    rw [inner_def, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ, toLpTwo.norm_map]
  conj_inner_symm f g := by
    rw [inner_def, inner_def, inner_conj_symm]
  add_left f g h := by
    rw [inner_def, map_add, inner_add_left, ← inner_def, ← inner_def]
  smul_left f g c := by
    rw [inner_def, map_smul, inner_smul_left, ← inner_def]

private theorem instInnerProductSpaceTwo_toNormedSpace :
    instInnerProductSpaceTwo.toNormedSpace = instNormedSpaceComplex := rfl

/-- Unconditional convergence of the Taylor-coefficient series to the $H^2(\mathbb{D})$ inner
product `⟪f, g⟫_ℂ`. -/
theorem hasSum_taylorCoeffCLM_inner (f g : DiskHardySpace 2) :
    HasSum (fun n : ℕ ↦ starRingEnd ℂ (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n g) ⟪f, g⟫_ℂ := by
  rw [inner_def]
  refine (lp.hasSum_inner (toLpTwo f) (toLpTwo g)).congr_fun fun n ↦ ?_
  rw [RCLike.inner_apply, toLpTwo_apply, toLpTwo_apply, mul_comm]

/-- Taylor-series formula for the inner product on `DiskHardySpace 2`:
`⟪f, g⟫_ℂ = ∑' n, conj (a_n(f)) * a_n(g)`. -/
theorem inner_eq_tsum_taylorCoeffCLM (f g : DiskHardySpace 2) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ, starRingEnd ℂ (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n g :=
  (hasSum_taylorCoeffCLM_inner f g).tsum_eq.symm

/-- Boundary $L^2(\mathbb{T})$ integral formula for the inner product on `DiskHardySpace 2` via
the isometric boundary embedding `boundaryLp 2`. -/
theorem integral_boundaryLp_inner (f g : DiskHardySpace 2) :
    ∫ θ, starRingEnd ℂ ((boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ) *
        (boundaryLp 2 g : AddCircle (1 : ℝ) → ℂ) θ ∂PolydiscHardyCore.unitCircleMeasure =
      ⟪f, g⟫_ℂ := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hmem : ∀ h : DiskHardySpace 2, MemLp (boundaryLp 2 h) 2 μ := fun h ↦ by
    simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (boundaryLp 2 h)
  let castLI : DiskHardySpace 2 →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun h ↦ (hmem h).toLp (boundaryLp 2 h)
      map_add' := fun h₁ h₂ ↦ by
        rw [← (hmem h₁).toLp_add (hmem h₂)]
        refine MemLp.toLp_congr (hmem (h₁ + h₂)) ((hmem h₁).add (hmem h₂)) ?_
        rw [(boundaryLp 2).map_add]
        exact Lp.coeFn_add (boundaryLp 2 h₁) (boundaryLp 2 h₂)
      map_smul' := fun c h ↦ by
        rw [RingHom.id_apply, ← (hmem h).toLp_const_smul c]
        refine MemLp.toLp_congr (hmem (c • h)) ((hmem h).const_smul c) ?_
        rw [(boundaryLp 2).map_smul]
        exact Lp.coeFn_smul c (boundaryLp 2 h)
      norm_map' := fun h ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, ← (boundaryLp 2).norm_map h,
          Lp.norm_def]
        congr 2
        simp only [ENNReal.ofReal_ofNat] }
  rw [← castLI.inner_map_map f g, L2.inner_def]
  refine integral_congr_ae (((hmem f).coeFn_toLp.and (hmem g).coeFn_toLp).mono ?_)
  rintro θ ⟨hf, hg⟩
  have hf' : (castLI f : AddCircle (1 : ℝ) → ℂ) θ = (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ := hf
  have hg' : (castLI g : AddCircle (1 : ℝ) → ℂ) θ = (boundaryLp 2 g : AddCircle (1 : ℝ) → ℂ) θ := hg
  change _ = ⟪(castLI f : AddCircle (1 : ℝ) → ℂ) θ, (castLI g : AddCircle (1 : ℝ) → ℂ) θ⟫_ℂ
  rw [hf', hg', RCLike.inner_apply, mul_comm]

/-- The orthonormal Hilbert basis `{z ↦ z^n}_{n ∈ ℕ}` of `DiskHardySpace 2` induced by
`toLpTwo`. -/
noncomputable def hilbertBasisMonomial : HilbertBasis ℕ ℂ (DiskHardySpace 2) :=
  HilbertBasis.ofRepr toLpTwo

/-- Definitional characterization of `hilbertBasisMonomial` via `toLpTwo`. -/
theorem hilbertBasisMonomial_def : hilbertBasisMonomial = HilbertBasis.ofRepr toLpTwo := rfl

@[simp]
theorem hilbertBasisMonomial_repr (f : DiskHardySpace 2) (n : ℕ) :
    hilbertBasisMonomial.repr f n = taylorCoeffCLM 2 n f := rfl

@[simp]
theorem hilbertBasisMonomial_apply (n : ℕ) :
    hilbertBasisMonomial n = monomial 2 n := by
  apply hilbertBasisMonomial.repr.injective
  rw [hilbertBasisMonomial.repr_self]
  ext m
  rw [lp.single_apply, Pi.single_apply, hilbertBasisMonomial_repr, taylorCoeffCLM_monomial]

/-- The monomials `n ↦ monomial 2 n` form an orthonormal family in `DiskHardySpace 2`. -/
theorem orthonormal_monomial_two : Orthonormal ℂ (monomial 2) := by
  have heq : (monomial 2 : ℕ → DiskHardySpace 2) = ⇑hilbertBasisMonomial :=
    funext fun n ↦ (hilbertBasisMonomial_apply n).symm
  rw [heq]
  exact hilbertBasisMonomial.orthonormal

/-- `DiskHardySpace 2` is a separable topological space. -/
instance instSeparableSpaceTwo : SeparableSpace (DiskHardySpace 2) := by
  rw [← isSeparable_univ_iff, ← (dense_span_monomial 2).closure_eq]
  exact ((Set.countable_range (monomial 2)).isSeparable.span (R := ℂ)).closure

@[simp]
theorem inner_conjInvolution (f g : DiskHardySpace 2) :
    ⟪conjInvolution 2 f, conjInvolution 2 g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [inner_eq_tsum_taylorCoeffCLM, inner_eq_tsum_taylorCoeffCLM]
  congr 1; funext n
  rw [taylorCoeffCLM_conjInvolution, taylorCoeffCLM_conjInvolution]
  simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

end HilbertStructure

/-! ### Section 2: The Szegő Reproducing Kernel on $H^2(\mathbb{D})$ -/

section SzegoKernel

private lemma memℓp_conj_pow {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    Memℓp (fun n : ℕ ↦ (starRingEnd ℂ u) ^ n) 2 := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  refine memℓp_gen ?_
  have hgeom : Summable (fun n : ℕ ↦ (‖u‖ ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg _) hu2
  refine hgeom.congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, Complex.norm_conj, ← pow_mul, mul_comm,
    pow_mul]

/-- The **Szegő reproducing kernel** $K_u \in H^2(\mathbb{D})$ at `u : ℂ`: when
`u ∈ Metric.ball (0 : ℂ) 1`, `reproducingKernel u` evaluates on `Metric.ball (0 : ℂ) 1` to
`z ↦ (1 - conj u * z)⁻¹`; outside `Metric.ball (0 : ℂ) 1`, `reproducingKernel u = 0`. -/
noncomputable def reproducingKernel (u : ℂ) : DiskHardySpace 2 := by
  classical
  exact if hu : u ∈ Metric.ball (0 : ℂ) 1 then
    toLpTwo.symm ⟨fun n : ℕ ↦ (starRingEnd ℂ u) ^ n, by exact memℓp_conj_pow hu⟩
  else 0

@[simp]
theorem reproducingKernel_of_notMem {u : ℂ} (hu : u ∉ Metric.ball (0 : ℂ) 1) :
    reproducingKernel u = 0 := by
  classical
  change (if h : u ∈ Metric.ball (0 : ℂ) 1 then _ else 0) = 0
  exact dite_eq_right hu

@[simp]
theorem taylorCoeffCLM_reproducingKernel {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    taylorCoeffCLM 2 n (reproducingKernel u) = (starRingEnd ℂ u) ^ n := by
  classical
  rw [← toLpTwo_apply]
  have hdef : reproducingKernel u =
      toLpTwo.symm ⟨fun k : ℕ ↦ (starRingEnd ℂ u) ^ k, memℓp_conj_pow hu⟩ := dite_eq_left hu
  rw [hdef, LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem reproducingKernel_apply_of_mem {u z : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    reproducingKernel u z = (1 - starRingEnd ℂ u * z)⁻¹ := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have huz : ‖starRingEnd ℂ u * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg u, norm_nonneg z]
  rw [← (hasSum_taylorCoeffCLM_mul_pow (reproducingKernel u) hz).tsum_eq]
  simp_rw [taylorCoeffCLM_reproducingKernel hu, ← mul_pow]
  exact tsum_geometric_of_norm_lt_one huz

/-- Outside `Metric.ball (0 : ℂ) 1`, `reproducingKernel u` evaluates to `0`. -/
@[grind =]
theorem reproducingKernel_apply_of_notMem (u : ℂ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    reproducingKernel u z = 0 :=
  (reproducingKernel u).eq_zero_of_notMem hz

@[simp]
theorem reproducingKernel_zero : reproducingKernel 0 = monomial 2 0 := by
  ext z hz
  rw [reproducingKernel_apply_of_mem (mem_ball_self zero_lt_one) hz, monomial_apply_of_mem 0 hz]
  simp

@[simp]
theorem inner_reproducingKernel_left {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace 2) :
    ⟪reproducingKernel u, f⟫_ℂ = f u := by
  rw [inner_eq_tsum_taylorCoeffCLM]
  simp_rw [taylorCoeffCLM_reproducingKernel hu, map_pow, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm (u ^ _) _]
  exact (hasSum_taylorCoeffCLM_mul_pow f hu).tsum_eq

@[simp]
theorem inner_reproducingKernel_right {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace 2) :
    ⟪f, reproducingKernel u⟫_ℂ = starRingEnd ℂ (f u) := by
  rw [← inner_conj_symm, inner_reproducingKernel_left hu f]

/-- Gram-matrix identity for the Szegő kernel:
`⟪reproducingKernel u, reproducingKernel v⟫_ℂ = (1 - u * conj v)⁻¹` for `u, v ∈ ball 0 1`. -/
theorem inner_reproducingKernel_reproducingKernel {u v : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) (hv : v ∈ Metric.ball (0 : ℂ) 1) :
    ⟪reproducingKernel u, reproducingKernel v⟫_ℂ = (1 - u * starRingEnd ℂ v)⁻¹ := by
  rw [inner_reproducingKernel_left hu, reproducingKernel_apply_of_mem hv hu, mul_comm]

/-- Squared $H^2$ norm of the Szegő reproducing kernel at `u ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_reproducingKernel_sq {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    ‖reproducingKernel u‖ ^ 2 = (1 - ‖u‖ ^ 2)⁻¹ := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, inner_reproducingKernel_reproducingKernel hu hu,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, RCLike.re_to_complex, Complex.ofReal_re]

/-- Exact $H^2$ norm of the Szegő reproducing kernel at `u ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_reproducingKernel {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    ‖reproducingKernel u‖ = Real.sqrt ((1 - ‖u‖ ^ 2)⁻¹) := by
  rw [← Real.sqrt_sq (norm_nonneg (reproducingKernel u)), norm_reproducingKernel_sq hu]

/-- Every interior Szegő reproducing kernel `reproducingKernel u` (`u ∈ ball 0 1`) is nonzero. -/
theorem reproducingKernel_ne_zero {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    reproducingKernel u ≠ 0 := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  rw [← norm_pos_iff, norm_reproducingKernel hu]
  exact Real.sqrt_pos.mpr (inv_pos.mpr hpos)

/-- The Szegő kernel map `u ↦ reproducingKernel u` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_injective_on_ball :
    Set.InjOn reproducingKernel (Metric.ball (0 : ℂ) 1) := by
  intro u hu v hv huv
  have h1 := congrArg (taylorCoeffCLM 2 1) huv
  rw [taylorCoeffCLM_reproducingKernel hu 1, taylorCoeffCLM_reproducingKernel hv 1, pow_one,
    pow_one] at h1
  exact (starRingEnd ℂ).injective h1

/-- The complex linear span of `{reproducingKernel u | u ∈ Metric.ball (0 : ℂ) 1}` is norm-dense
in `DiskHardySpace 2`. -/
theorem dense_span_reproducingKernel :
    Dense (Submodule.span ℂ (reproducingKernel '' Metric.ball (0 : ℂ) 1) :
      Set (DiskHardySpace 2)) := by
  let S : Submodule ℂ (DiskHardySpace 2) :=
    Submodule.span ℂ (reproducingKernel '' Metric.ball (0 : ℂ) 1)
  change Dense (S : Set (DiskHardySpace 2))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  ext u hu
  rw [zero_apply, ← inner_reproducingKernel_left hu f]
  exact (Submodule.mem_orthogonal S f).mp hf (reproducingKernel u)
    (Submodule.subset_span ⟨u, hu, rfl⟩)

@[simp]
theorem conjInvolution_reproducingKernel (u : ℂ) :
    conjInvolution 2 (reproducingKernel u) = reproducingKernel (star u) := by
  by_cases hu : u ∈ Metric.ball (0 : ℂ) 1
  · have hsu : star u ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    ext z hz
    have hsz : star z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [conjInvolution_apply, reproducingKernel_apply_of_mem hu hsz,
      reproducingKernel_apply_of_mem hsu hz]
    simp
  · have hsu : star u ∉ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    rw [reproducingKernel_of_notMem hu, reproducingKernel_of_notMem hsu, map_zero]

end SzegoKernel

/-! ### Section 3: Weighted Composition Operators and Kernel Adjoints on $H^2(\mathbb{D})$ -/

section WeightedComposition

/-- Predicate asserting that a holomorphic weight `ψ` on `Metric.ball (0 : ℂ) 1` and a holomorphic
self-map `φ` of `Metric.ball (0 : ℂ) 1` map every `f : DiskHardySpace 2` into a function satisfying
`SatisfiesHardyBound 2`. -/
def InducesWeightedCompOp (ψ φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
    DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
    Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
    ∀ f : DiskHardySpace 2, SatisfiesHardyBound 2 (fun z ↦ ψ z * f (φ z))

/-- Definitional unfolding equivalence for `InducesWeightedCompOp`. -/
theorem inducesWeightedCompOp_iff (ψ φ : ℂ → ℂ) :
    InducesWeightedCompOp ψ φ ↔
      DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
        DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
        Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
        ∀ f : DiskHardySpace 2, SatisfiesHardyBound 2 (fun z ↦ ψ z * f (φ z)) := Iff.rfl

/-- The **weighted composition operator** $(W_{\psi, \varphi} f)(z) = \psi(z) f(\varphi(z))$ on
`DiskHardySpace 2`, automatically continuous by the Closed Graph Theorem whenever
`h : InducesWeightedCompOp ψ φ`. -/
noncomputable def weightedCompOp (ψ φ : ℂ → ℂ) (h : InducesWeightedCompOp ψ φ) :
    DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 :=
  let L : DiskHardySpace 2 →ₗ[ℂ] DiskHardySpace 2 :=
    { toFun := fun f ↦ mkOfDifferentiableOn (fun z ↦ ψ z * f (φ z))
        (by exact h.1.mul (f.differentiableOn.comp h.2.1 h.2.2.1)) (by exact h.2.2.2 f)
      map_add' := fun f g ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ hz, add_apply, mul_add]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ hz, smul_apply, RingHom.id_apply]
        ring }
  { toLinearMap := L
    cont := by
      refine L.continuous_of_isClosed_graph ?_
      have hgraph : (L.graph : Set (DiskHardySpace 2 × DiskHardySpace 2)) =
          ⋂ (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1),
            {p : DiskHardySpace 2 × DiskHardySpace 2 |
              evalCLM 2 z hz p.2 = ψ z * evalCLM 2 (φ z) (h.2.2.1 hz) p.1} := by
        ext ⟨f, g⟩
        simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, DiskHardySpace.ext_iff,
          Set.mem_iInter, Set.mem_ofPred_eq, evalCLM_apply]
        refine forall₂_congr fun z hz ↦ ?_
        rw [show L f z = ψ z * f (φ z) from mkOfDifferentiableOn_apply_of_mem _ _ hz]
      rw [hgraph]
      exact isClosed_biInter fun z hz ↦
        isClosed_eq ((evalCLM 2 z hz).continuous.comp continuous_snd)
          (continuous_const.mul ((evalCLM 2 (φ z) (h.2.2.1 hz)).continuous.comp continuous_fst)) }

/-- Definitional formula for `weightedCompOp` in terms of `mkOfDifferentiableOn`. -/
theorem weightedCompOp_def (ψ φ : ℂ → ℂ) (h : InducesWeightedCompOp ψ φ)
    (f : DiskHardySpace 2) :
    weightedCompOp ψ φ h f =
      mkOfDifferentiableOn (fun z ↦ ψ z * f (φ z))
        (h.1.mul (f.differentiableOn.comp h.2.1 h.2.2.1)) (h.2.2.2 f) := rfl

@[simp, grind =]
theorem weightedCompOp_apply_of_mem (ψ φ : ℂ → ℂ) (h : InducesWeightedCompOp ψ φ)
    (f : DiskHardySpace 2) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedCompOp ψ φ h f z = ψ z * f (φ z) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `weightedCompOp ψ φ h f` vanishes. -/
@[grind =]
theorem weightedCompOp_apply_of_notMem (ψ φ : ℂ → ℂ) (h : InducesWeightedCompOp ψ φ)
    (f : DiskHardySpace 2) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    weightedCompOp ψ φ h f z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Every bounded holomorphic weight `ψ` on `Metric.ball (0 : ℂ) 1` together with any holomorphic
self-map `φ` of `Metric.ball (0 : ℂ) 1` satisfies `InducesWeightedCompOp ψ φ`. -/
theorem inducesWeightedCompOp_of_bounded_weight {ψ φ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hbdd : ∃ C : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ C)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    InducesWeightedCompOp ψ φ := by
  rcases hbdd with ⟨C, hC⟩
  let B : ℝ := max C 0
  have hψB : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ B := fun z hz ↦
    (hC z hz).trans (le_max_left C 0)
  refine ⟨hψ, hφ, hmaps, fun f ↦ ?_⟩
  let g : DiskHardySpace 2 := compOp 2 hφ hmaps f
  rw [satisfiesHardyBound_iff]
  refine ⟨B ^ 2 * ‖g‖ ^ (2 : ℝ), fun r hr ↦ ?_⟩
  have hmem : ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]
    exact hr.2
  have hc_lhs : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖ψ ((r : ℂ) * circleChar θ) * f (φ ((r : ℂ) * circleChar θ))‖ ^ (2 : ℝ)) := by
    have hc_prod : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ψ ((r : ℂ) * circleChar θ) * f (φ ((r : ℂ) * circleChar θ))) :=
      (hψ.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar) hmem).mul
        ((f.continuousOn.comp hφ.continuousOn hmaps).comp_continuous
          (continuous_const.mul continuous_circleChar) hmem)
    exact hc_prod.norm.rpow_const fun _ ↦ Or.inr two_pos.le
  have hc_rhs : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖g ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ)) :=
    (g.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      hmem).norm.rpow_const fun _ ↦ Or.inr two_pos.le
  calc radialMean 2 (fun z ↦ ψ z * f (φ z)) r
      ≤ ∫ θ, B ^ 2 * ‖g ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂unitCircleMeasure := by
        refine integral_mono
          (hc_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hc_rhs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul (B ^ 2)) fun θ ↦ ?_
        dsimp only
        rw [Real.rpow_two, Real.rpow_two, norm_mul, mul_pow,
          compOp_apply_of_mem 2 hφ hmaps f (hmem θ)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hψB _ (hmem θ)) 2) (sq_nonneg _)
    _ = B ^ 2 * radialMean 2 g r := by rw [integral_const_mul, radialMean_def]
    _ ≤ B ^ 2 * ‖g‖ ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (radialMean_le_norm_rpow g hr) (sq_nonneg B)

/-- The constant weight `1` together with any holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`
satisfies `InducesWeightedCompOp (fun _ ↦ 1) φ`. -/
theorem inducesWeightedCompOp_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    InducesWeightedCompOp (fun _ ↦ 1) φ :=
  inducesWeightedCompOp_of_bounded_weight (differentiableOn_const 1)
    ⟨1, fun _ _ ↦ by simp⟩ hφ hmaps

/-- Specializing `weightedCompOp` to the constant weight `1` recovers the unweighted composition
operator `compOp 2 hφ hmaps`. -/
theorem weightedCompOp_one_eq_compOp {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (h : InducesWeightedCompOp (fun _ ↦ 1) φ := inducesWeightedCompOp_one hφ hmaps) :
    weightedCompOp (fun _ ↦ 1) φ h = compOp 2 hφ hmaps := by
  ext f z hz
  rw [weightedCompOp_apply_of_mem _ _ _ _ hz, one_mul, compOp_apply_of_mem _ _ _ _ hz]

@[simp]
theorem adjoint_weightedCompOp_reproducingKernel (ψ φ : ℂ → ℂ)
    (h : InducesWeightedCompOp ψ φ) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (weightedCompOp ψ φ h).adjoint (reproducingKernel u) =
      starRingEnd ℂ (ψ u) • reproducingKernel (φ u) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel_left hu,
    weightedCompOp_apply_of_mem ψ φ h f hu, inner_smul_left,
    inner_reproducingKernel_left (h.2.2.1 hu), RingHomCompTriple.comp_apply, RingHom.id_apply]

@[simp]
theorem adjoint_compOp_reproducingKernel {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (compOp 2 hφ hmaps).adjoint (reproducingKernel u) = reproducingKernel (φ u) := by
  rw [← weightedCompOp_one_eq_compOp hφ hmaps, adjoint_weightedCompOp_reproducingKernel _ _ _ hu,
    map_one, one_smul]

end WeightedComposition

end Complex.DiskHardySpace
