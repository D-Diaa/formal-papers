/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.WeightedDirichletRegularity
public import TauCeti.Analysis.PDE.Spectrum.Sequence

/-!
# Variational Spectral Sequence and Principal Truncation for Weighted Elliptic Operators

- `def:wds:lp-mul-clm` -> `EllipticPDE.lpMulCLM`
- `def:wds:weighted-value` -> `EllipticPDE.weightedValueL`
- `thm:wds:weighted-eigenbasis` -> `EllipticPDE.exists_weighted_dirichlet_eigenbasis`
- `thm:wds:pos-part-principal` -> `EllipticPDE.posPart_isPrincipalEigenfunction`

On a nonempty bounded open domain `Ω ⊆ ℝ^{d+1}` (`d : ℕ`), this module develops the variational
Dirichlet spectral decomposition for a weighted divergence-form eigenvalue problem
`-div(σ ∇u) = λ ρ u` in `W^{1,2}_0(Ω)` with continuous weights `0 < λ_σ ≤ σ(x) ≤ Λ_σ` and
`0 < ρ_min ≤ ρ(x) ≤ ρ_max` on `Ω`:

1. **Bounded positive weight multiplication on `L²(Ω)`** (`EllipticPDE.lpMulCLM`,
   `EllipticPDE.weightedValueL`): pointwise multiplication by `√ρ` defines a topological linear
   automorphism of `L²(Ω)`, so its composition `weightedValueL` with Rellich–Kondrachov's value map
   `W1p0.valueL` is compact, has dense range, and is nonzero on nonempty `Ω`.
2. **Weighted variational spectral sequence** (`EllipticPDE.exists_weighted_dirichlet_eigenbasis`):
   applying the compact symmetric variational spectral theorem (`IsCoercive`) and Northcott
   enumeration yields a `ℕ`-indexed `L²(Ω)`-orthonormal basis `basis`, nondecreasing eigenvalues
   `0 < lam 0 ≤ lam 1 ≤ ⋯ → +∞`, and weak eigenfunctions `u : ℕ → W^{1,2}_0(Ω)` satisfying
   `weightedValueL (u j) = basis j`, the weak weighted eigenvalue equation, and the Rayleigh lower
   bound `lam 0 * ‖weightedValueL w‖ ^ 2 ≤ energyFormH1 (scalarEllipticMatrix σ) 0 0 w w`.
3. **Principal-eigenvalue truncation invariance** (`EllipticPDE.posPart_isPrincipalEigenfunction`):
   for every `w ∈ W^{1,2}_0(Ω)` solving the `lam 0` weak eigenvalue equation, testing against `w⁺`
   via `energyFormH1_posPart_right` and applying Cauchy–Schwarz to the nonnegative quadratic form
   `B(z, z) - lam 0 ‖J z‖²` proves that `w⁺` (and by symmetry `(-w)⁺ = w⁻`) is itself a weak
   `lam 0`-eigenfunction.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace EllipticPDE

/-! ### Section 1: Pointwise Weight Multiplication on `L²(Ω)` and Compact Weighted Inclusion -/

section WeightedInclusion

private lemma memLp_two_mul_of_ae_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} (hm_meas : AEStronglyMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hm_le : ∀ᵐ x ∂μ, |m x| ≤ M) (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ m x * f x) 2 μ := by
  have hnorm (t : ℝ) : M * |t| = ‖M * ‖t‖‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, abs_abs]
  refine MemLp.of_le ((Lp.memLp f).norm.const_mul M) (hm_meas.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hm_le] with x hx
  exact (Real.norm_eq_abs (m x * f x)).trans_le
    ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_eq (hnorm _)))

/-- Bounded pointwise multiplication `f ↦ m · f` as a continuous linear operator on `L²(μ)`. -/
def lpMulCLM {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm_meas : AEStronglyMeasurable m μ) (M : ℝ≥0)
    (hm_le : ∀ᵐ x ∂μ, |m x| ≤ (M : ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le f).toLp (fun x ↦ m x * f x)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le (f + g)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le f).toLp _)
            ((memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le g).toLp _),
          (memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le f).coeFn_toLp,
          (memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le g).coeFn_toLp,
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg_in
        exact hfg.trans ((congrArg (m x * ·) (hfg_in.trans (Pi.add_apply _ _ _))).trans
          ((mul_add _ _ _).trans ((congrArg₂ (· + ·) hf.symm hg.symm).trans
            ((Pi.add_apply _ _ _).symm.trans hadd.symm))))
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le f).toLp _),
          (memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le f).coeFn_toLp,
          Lp.coeFn_smul c f] with x hcf hsmul hf hcf_in
        dsimp only [RingHom.id_apply] at hcf ⊢
        exact hcf.trans ((congrArg (m x * ·) (hcf_in.trans (Pi.smul_apply _ _ _))).trans
          ((by ring : m x * (c • (f : X → ℝ) x) = c • (m x * (f : X → ℝ) x)).trans
            ((congrArg (c • ·) hf.symm).trans ((Pi.smul_apply _ _ _).symm.trans hsmul.symm)))) }
    M fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hbound : eLpNorm (fun x ↦ m x * f x) 2 μ ≤ M • eLpNorm f 2 μ := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          (hm_meas.mul (Lp.aestronglyMeasurable f)) ?_ 2
        filter_upwards [hm_le] with x hx
        rw [Pi.mul_apply, nnNorm_mul, ← NNReal.coe_le_coe]
        push_cast
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      rw [ENNReal.smul_def, smul_eq_mul] at hbound
      have hfin : (M : ℝ≥0∞) * eLpNorm f 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f)
      exact (ENNReal.toReal_mono hfin hbound).trans_eq (by simp [ENNReal.toReal_mul])

/-- Pointwise a.e. evaluation of `EllipticPDE.lpMulCLM`. -/
theorem coeFn_lpMulCLM {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm_meas : AEStronglyMeasurable m μ) (M : ℝ≥0)
    (hm_le : ∀ᵐ x ∂μ, |m x| ≤ (M : ℝ)) (f : Lp ℝ 2 μ) :
    (lpMulCLM m hm_meas M hm_le f : X → ℝ) =ᵐ[μ] fun x ↦ m x * f x :=
  (memLp_two_mul_of_ae_abs_le hm_meas M.coe_nonneg hm_le f).coeFn_toLp

private lemma lpMulCLM_comp_inv_eq_id {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} (hm_meas : AEStronglyMeasurable m μ)
    {m_inv : X → ℝ} (hinv_meas : AEStronglyMeasurable m_inv μ)
    {M M_inv : ℝ≥0} (hm_le : ∀ᵐ x ∂μ, |m x| ≤ (M : ℝ))
    (hinv_le : ∀ᵐ x ∂μ, |m_inv x| ≤ (M_inv : ℝ))
    (hmul_one : ∀ᵐ x ∂μ, m x * m_inv x = 1) (f : Lp ℝ 2 μ) :
    lpMulCLM m hm_meas M hm_le (lpMulCLM m_inv hinv_meas M_inv hinv_le f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_lpMulCLM m hm_meas M hm_le (lpMulCLM m_inv hinv_meas M_inv hinv_le f),
    coeFn_lpMulCLM m_inv hinv_meas M_inv hinv_le f, hmul_one] with x hx1 hx2 hone
  exact hx1.trans ((congrArg (m x * ·) hx2).trans
    ((mul_assoc _ _ _).symm.trans ((congrArg (· * (f : X → ℝ) x) hone).trans (one_mul _))))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma aestronglyMeasurable_sqrt_weight {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ_cont : Continuous ρ) :
    AEStronglyMeasurable (fun x ↦ Real.sqrt (ρ x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (Real.continuous_sqrt.comp hρ_cont).aestronglyMeasurable

private lemma ae_abs_sqrt_weight_le {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {ρ_max : ℝ}
    (hρ_ub : ∀ x ∈ Omega, ρ x ≤ ρ_max) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |Real.sqrt (ρ x)| ≤ (Real.toNNReal (Real.sqrt ρ_max) : ℝ) := by
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hxΩ
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hρ_ub x hxΩ)

/-- The `√ρ`-weighted Sobolev value map `W^{1,2}_0(Ω) →L[ℝ] L²(Ω)` sending `u` to `√ρ · u`. -/
def weightedValueL {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hρ_cont : Continuous ρ)
    (ρ_max : ℝ) (_hρ_max : 0 ≤ ρ_max) (hρ_ub : ∀ x ∈ Omega, ρ x ≤ ρ_max) :
    W1p0 volume Omega 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (lpMulCLM (fun x ↦ Real.sqrt (ρ x)) (aestronglyMeasurable_sqrt_weight hρ_cont)
    (Real.toNNReal (Real.sqrt ρ_max)) (ae_abs_sqrt_weight_le hρ_ub)).comp
    (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))

/-- Pointwise a.e. evaluation of `EllipticPDE.weightedValueL`. -/
theorem coeFn_weightedValueL {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hρ_cont : Continuous ρ)
    (ρ_max : ℝ) (hρ_max : 0 ≤ ρ_max) (hρ_ub : ∀ x ∈ Omega, ρ x ≤ ρ_max)
    (u : W1p0 volume Omega 2) :
    (weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub u :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ Real.sqrt (ρ x) * W1p.value u.1 x := by
  have hv : W1p0.valueL u = W1p.value u.1 := W1p0.valueL_apply u
  refine (coeFn_lpMulCLM (fun x ↦ Real.sqrt (ρ x)) (aestronglyMeasurable_sqrt_weight hρ_cont)
    (Real.toNNReal (Real.sqrt ρ_max)) (ae_abs_sqrt_weight_le hρ_ub) (W1p0.valueL u)).mono
    fun x hx ↦ hx.trans ?_
  exact congrArg (fun g : Lp ℝ 2 _ ↦ Real.sqrt (ρ x) * (g : _ → ℝ) x) hv

private lemma real_inner_eq_mul_of_eq {a b a' b' : ℝ} (ha : a = a') (hb : b = b') :
    ⟪a, b⟫_ℝ = a' * b' := by
  rw [ha, hb, real_inner_comm, RCLike.inner_apply, conj_trivial]

/-- The `L²` inner product of `weightedValueL u` and `weightedValueL v` is the `ρ`-weighted
`L²` inner product `∫_Ω ρ(x) u(x) v(x) dx` whenever `0 ≤ ρ` on `Ω`. -/
theorem inner_weightedValueL_eq_setIntegral {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hρ_cont : Continuous ρ)
    (ρ_max : ℝ) (hρ_max : 0 ≤ ρ_max)
    (hρ_nn : ∀ x ∈ Omega, 0 ≤ ρ x) (hρ_ub : ∀ x ∈ Omega, ρ x ≤ ρ_max)
    (u v : W1p0 volume Omega 2) :
    ⟪weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub u,
      weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub v⟫_ℝ =
      ∫ x in Omega, ρ x * (W1p.value u.1 x * W1p.value v.1 x) := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  have hmul_sq {r s t : ℝ} (hr : 0 ≤ r) : (Real.sqrt r * s) * (Real.sqrt r * t) = r * (s * t) := by
    calc (Real.sqrt r * s) * (Real.sqrt r * t)
        = (Real.sqrt r * Real.sqrt r) * (s * t) := by ring
      _ = r * (s * t) := by rw [Real.mul_self_sqrt hr]
  filter_upwards [coeFn_weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub u,
    coeFn_weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub v,
    ae_restrict_mem Omega.isOpen.measurableSet] with x hu hv hxΩ
  exact (real_inner_eq_mul_of_eq hu hv).trans (hmul_sq (hρ_nn x hxΩ))

private lemma isCompactOperator_weightedValueL {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hρ_cont : Continuous ρ)
    (ρ_max : ℝ) (hρ_max : 0 ≤ ρ_max) (hρ_ub : ∀ x ∈ Omega, ρ x ≤ ρ_max) :
    IsCompactOperator (weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub) :=
  (W1p0.isCompactOperator_valueL (mu := volume) (Omega := Omega) (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top hOmega).clm_comp
    (lpMulCLM (fun x ↦ Real.sqrt (ρ x)) (aestronglyMeasurable_sqrt_weight hρ_cont)
      (Real.toNNReal (Real.sqrt ρ_max)) (ae_abs_sqrt_weight_le hρ_ub))

private lemma denseRange_and_ne_zero_weightedValueL {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hρ_cont : Continuous ρ)
    {ρ_min ρ_max : ℝ} (hρ_min : 0 < ρ_min) (hρ_max : 0 ≤ ρ_max)
    (hρ_lb : ∀ x ∈ Omega, ρ_min ≤ ρ x) (hρ_ub : ∀ x ∈ Omega, ρ x ≤ ρ_max) :
    DenseRange (weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub) ∧
      weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub ≠ 0 := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let μ := volume.restrict Ωs
  let wgt : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ Real.sqrt (ρ x)
  let M : ℝ≥0 := Real.toNNReal (Real.sqrt ρ_max)
  have hwgt_meas : AEStronglyMeasurable wgt μ := aestronglyMeasurable_sqrt_weight hρ_cont
  have hwgt_le : ∀ᵐ x ∂μ, |wgt x| ≤ (M : ℝ) := ae_abs_sqrt_weight_le hρ_ub
  let wgt_inv : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ (Real.sqrt (ρ x))⁻¹
  let M_inv : ℝ≥0 := Real.toNNReal (Real.sqrt ρ_min)⁻¹
  have hsqrt_min_pos : 0 < Real.sqrt ρ_min := Real.sqrt_pos.mpr hρ_min
  have hinv_meas : AEStronglyMeasurable wgt_inv μ :=
    (ContinuousOn.inv₀ (Real.continuous_sqrt.comp hρ_cont).continuousOn fun x hx ↦
      (hsqrt_min_pos.trans_le (Real.sqrt_le_sqrt (hρ_lb x hx))).ne').aestronglyMeasurable
      Omega.isOpen.measurableSet
  have hinv_le : ∀ᵐ x ∂μ, |wgt_inv x| ≤ (M_inv : ℝ) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hxΩ
    dsimp only [wgt_inv, M_inv]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.coe_toNNReal _ (inv_nonneg.mpr hsqrt_min_pos.le)]
    exact inv_anti₀ hsqrt_min_pos (Real.sqrt_le_sqrt (hρ_lb x hxΩ))
  let L := lpMulCLM wgt hwgt_meas M hwgt_le
  let Linv := lpMulCLM wgt_inv hinv_meas M_inv hinv_le
  have hright : ∀ f : Lp ℝ 2 μ, L (Linv f) = f :=
    lpMulCLM_comp_inv_eq_id hwgt_meas hinv_meas hwgt_le hinv_le
      ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hxΩ ↦
        mul_inv_cancel₀ (hsqrt_min_pos.trans_le (Real.sqrt_le_sqrt (hρ_lb x hxΩ))).ne')
  have hleft : ∀ f : Lp ℝ 2 μ, Linv (L f) = f :=
    lpMulCLM_comp_inv_eq_id hinv_meas hwgt_meas hinv_le hwgt_le
      ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hxΩ ↦
        inv_mul_cancel₀ (hsqrt_min_pos.trans_le (Real.sqrt_le_sqrt (hρ_lb x hxΩ))).ne')
  have hsurj : Function.Surjective L := fun f ↦ ⟨Linv f, hright f⟩
  refine ⟨?_, ?_⟩
  · change DenseRange (L ∘ W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))
    exact DenseRange.comp hsurj.denseRange W1p0.denseRange_valueL_two L.continuous
  · intro hzero
    refine W1p0.valueL_ne_zero (mu := volume) (Omega := Omega) (p := 2) hOmega_ne ?_
    ext1 u
    have h0 : L (W1p0.valueL u) = 0 := congrArg (fun T ↦ T u) hzero
    exact (hleft (W1p0.valueL u)).symm.trans ((congrArg Linv h0).trans (map_zero Linv))

end WeightedInclusion

/-! ### Section 2: Weighted Variational Spectral Sequence and Principal Truncation -/

section WeightedSpectrum

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma hasSum_congr_sum {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : α → M} {a b : M} (hf : HasSum f a) (hab : a = b) : HasSum f b :=
  hab ▸ hf

/-- **Weighted variational Dirichlet spectral decomposition on bounded Euclidean domains.**
For a nonempty bounded open domain `Ω ⊆ ℝ^{d+1}` and continuous weights `σ, ρ` bounded above and
away from `0` on `Ω`, there exist an `L²(Ω)`-orthonormal basis `basis`, a nondecreasing sequence
`0 < lam 0 ≤ lam 1 ≤ ⋯ → +∞`, and weak eigenfunctions `u : ℕ → W^{1,2}_0(Ω)` with
`weightedValueL (u j) = basis j`, solving the weak weighted eigenvalue equation and satisfying the
principal Rayleigh lower bound `lam 0 * ‖weightedValueL w‖ ^ 2 ≤ energyFormH1 ... w w`. -/
theorem exists_weighted_dirichlet_eigenbasis {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {σ ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {lam_σ Lam_σ ρ_min ρ_max : ℝ}
    (hσ_cont : Continuous σ) (hρ_cont : Continuous ρ)
    (hlam_σ : 0 < lam_σ) (hle_σ : lam_σ ≤ Lam_σ)
    (hρ_min : 0 < ρ_min) (hle_ρ : ρ_min ≤ ρ_max)
    (hσ_bds : ∀ x ∈ Omega, lam_σ ≤ σ x ∧ σ x ≤ Lam_σ)
    (hρ_bds : ∀ x ∈ Omega, ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))))
      (lam : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2),
      0 < lam 0 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ j,
        weightedValueL ρ hρ_cont ρ_max (hρ_min.le.trans hle_ρ) (fun x hx ↦ (hρ_bds x hx).2)
          (u j) = basis j) ∧
      (∀ (j : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 (scalarEllipticMatrix σ) 0 0 (u j).1 v.1 =
          lam j *
            ⟪weightedValueL ρ hρ_cont ρ_max (hρ_min.le.trans hle_ρ)
                (fun x hx ↦ (hρ_bds x hx).2) (u j),
              weightedValueL ρ hρ_cont ρ_max (hρ_min.le.trans hle_ρ)
                (fun x hx ↦ (hρ_bds x hx).2) v⟫_ℝ) ∧
      (∀ w : W1p0 volume Omega 2,
        lam 0 *
          ‖weightedValueL ρ hρ_cont ρ_max (hρ_min.le.trans hle_ρ)
              (fun x hx ↦ (hρ_bds x hx).2) w‖ ^ 2 ≤
          energyFormH1 (scalarEllipticMatrix σ) 0 0 w.1 w.1) := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let μ := volume.restrict Ωs
  let a := scalarEllipticMatrix σ
  have hρ_max_nn : 0 ≤ ρ_max := hρ_min.le.trans hle_ρ
  let J := weightedValueL ρ hρ_cont ρ_max hρ_max_nn (fun x hx ↦ (hρ_bds x hx).2)
  have ha_ell : UniformlyEllipticOn Ωs a lam_σ Lam_σ :=
    uniformlyEllipticOn_scalarEllipticMatrix hlam_σ hle_σ hσ_bds
  have ha_meas : AEStronglyMeasurable a μ :=
    aestronglyMeasurable_scalarEllipticMatrix hσ_cont.aestronglyMeasurable
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x)) ⊤ μ :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      ha_ell.upper_nonneg ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx eta xi ↦ ha_ell.upper_bound hx eta xi)
      (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
  -- Use `Exists.elim` rather than `obtain` on the large existential goal (cf. `Sequence.lean`).
  refine (hOmega.subset_ball_lt 0 0).elim fun R_b hRb ↦ ?_
  have hcoercive : IsCoercive (energyFormH1L0 hcoeff) :=
    ha_ell.isCoercive_energyFormH1L0_of_subset_ball ha_meas
      aestronglyMeasurable_zero aestronglyMeasurable_zero
      (beta := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
      (gamma := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) (fun _ _ ↦ le_rfl)
      hRb.2 (by rw [zero_mul]; exact hlam_σ) hcoeff
  have hsymm_raw : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 a 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2) :=
    fun u v ↦ energyFormH1_comm_of_isSymm_ae
      (ae_of_all _ fun x ↦ by ext i j; simp [a, eq_comm]) _ _
  have hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1L0 hcoeff u v = energyFormH1L0 hcoeff v u :=
    energyFormH1L0_comm hcoeff hsymm_raw
  have hJ_cpt : IsCompactOperator J :=
    isCompactOperator_weightedValueL hOmega ρ hρ_cont ρ_max hρ_max_nn
      (fun x hx ↦ (hρ_bds x hx).2)
  have hd_ne := denseRange_and_ne_zero_weightedValueL hOmega_ne ρ hρ_cont
    hρ_min hρ_max_nn (fun x hx ↦ (hρ_bds x hx).1) (fun x hx ↦ (hρ_bds x hx).2)
  refine (hcoercive.exists_hilbertBasis_forall_apply_eq_smul_inner hJ_cpt hd_ne.1 hsymm).elim
    fun s hex1 ↦ hex1.elim fun B_s hex2 ↦ hex2.elim fun kappa hex3 ↦ hex3.elim fun u_s hex4 ↦ ?_
  let hBs := hex4.1
  let hpos := hex4.2.1
  let hJu := hex4.2.2.2.1
  let heq := hex4.2.2.2.2.1
  let hsum := hex4.2.2.2.2.2
  have hS (g : s) :
      hcoercive.formSolutionOperator J (B_s g) = (kappa g)⁻¹ • B_s g := by
    classical
    refine (hsum (B_s g)).unique ?_
    have hsingle := hasSum_single (f := fun g' : s ↦ (kappa g')⁻¹ • B_s.repr (B_s g) g' • B_s g') g
      (fun g' hg' ↦ by
        rw [B_s.repr_self, lp.single_apply, Pi.single_eq_of_ne hg', zero_smul, smul_zero])
    have hsame : (kappa g)⁻¹ • B_s.repr (B_s g) g • B_s g = (kappa g)⁻¹ • B_s g := by
      rw [B_s.repr_self, lp.single_apply, Pi.single_eq_same, one_smul]
    exact hasSum_congr_sum hsingle hsame
  have hfin (R : ℝ) : {g : s | kappa g ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact finite_empty.subset fun g hg ↦ absurd ((hpos g).trans_le hg) hR.not_gt
    refine (B_s.orthonormal.finite_setOf_le_norm_apply
      (hcoercive.isCompactOperator_formSolutionOperator hJ_cpt)
      (inv_pos.mpr hR)).subset fun g (hg : kappa g ≤ R) ↦ ?_
    rw [Set.mem_ofPred_eq, hS, norm_smul, B_s.orthonormal.1 g, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos g))]
    exact inv_anti₀ (hpos g) hg
  have hinf : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have := Fintype.ofFinite s
    exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume Omega.isOpen
      hOmega_ne (Module.Finite.of_basis B_s.toOrthonormalBasis.toBasis)
  refine (exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin).elim fun e he ↦ ?_
  let basis : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) :=
    HilbertBasis.mk (B_s.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, B_s.dense_span])
  have hbasis (k : ℕ) : basis k = B_s (e k) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  have hJu' (g : s) : J (u_s g) = B_s g := (hJu g).trans (congrFun hBs.symm g)
  let lam0_opt : ℝ := ‖hcoercive.formSolutionOperator J‖⁻¹
  have hJ_norm0 : ‖J (u_s (e 0))‖ = 1 :=
    (congrArg norm (hJu' (e 0))).trans (B_s.orthonormal.1 (e 0))
  have hJ_inner0 : ⟪J (u_s (e 0)), J (u_s (e 0))⟫_ℝ = 1 :=
    (real_inner_self_eq_norm_sq _).trans (by rw [hJ_norm0, one_pow])
  have hlam0_ge : lam0_opt ≤ kappa (e 0) := by
    have hray := hcoercive.inv_norm_formSolutionOperator_mul_norm_apply_sq_le J hsymm (u_s (e 0))
    have he0 := heq (e 0) (u_s (e 0))
    calc lam0_opt = lam0_opt * ‖J (u_s (e 0))‖ ^ 2 := by rw [hJ_norm0]; ring
      _ ≤ energyFormH1L0 hcoeff (u_s (e 0)) (u_s (e 0)) := hray
      _ = kappa (e 0) * ⟪J (u_s (e 0)), J (u_s (e 0))⟫_ℝ := he0
      _ = kappa (e 0) := by rw [hJ_inner0, mul_one]
  have hlam0_le : kappa (e 0) ≤ lam0_opt := by
    obtain ⟨w, hw_ne, hw_eq⟩ :=
      hcoercive.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ_cpt hsymm hd_ne.2
    have hwJ : J w ≠ 0 := hcoercive.apply_ne_zero_of_forall_apply_eq_smul_inner J hw_ne hw_eq
    have hex : ∃ g : s, kappa g = lam0_opt := by
      by_contra! hne
      refine hwJ (B_s.repr.map_eq_zero_iff.mp (lp.ext (funext fun g ↦ ?_)))
      have h1 : lam0_opt * ⟪B_s g, J w⟫_ℝ = kappa g * ⟪B_s g, J w⟫_ℝ :=
        (congrArg (lam0_opt * ·)
          ((real_inner_comm (J w) (B_s g)).trans
            (congrArg (⟪J w, ·⟫_ℝ) (hJu' g).symm))).trans
          ((hw_eq (u_s g)).symm.trans
            ((hsymm w (u_s g)).trans
              ((heq g w).trans (congrArg (fun z ↦ kappa g * ⟪z, J w⟫_ℝ) (hJu' g)))))
      have hinner0 : ⟪B_s g, J w⟫_ℝ = 0 :=
        (mul_eq_mul_right_iff.mp h1.symm).resolve_left (hne g)
      exact (B_s.repr_apply_apply (J w) g).trans hinner0
    obtain ⟨g, hg⟩ := hex
    exact (he (Nat.zero_le (e.symm g))).trans_eq
      ((congrArg kappa (e.apply_symm_apply g)).trans hg)
  have hlam0_eq : kappa (e 0) = lam0_opt := le_antisymm hlam0_le hlam0_ge
  exact ⟨basis, kappa ∘ e, u_s ∘ e, hpos (e 0), he,
    tendsto_comp_atTop_of_finite_setOf_le hfin e.injective,
    fun j ↦ (hJu' (e j)).trans (hbasis j).symm,
    fun j v ↦ (energyFormH1L0_apply hcoeff (u_s (e j)) v).symm.trans (heq (e j) v),
    fun w ↦ (mul_le_mul_of_nonneg_right hlam0_eq.le (sq_nonneg _)).trans
      ((hcoercive.inv_norm_formSolutionOperator_mul_norm_apply_sq_le J hsymm w).trans_eq
        (energyFormH1L0_apply hcoeff w w))⟩

private lemma clm_bilin_add_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ x y : H, B x y = B y x) (a b : H) (t : ℝ) :
    B (a + t • b) (a + t • b) = B a a + 2 * t * B a b + t ^ 2 * B b b := by
  have hba : B b a = B a b := hsymm b a
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hba]
  ring

private lemma norm_map_add_smul_sq {H K : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (J : H →ₗ[ℝ] K) (a b : H) (t : ℝ) :
    ‖J (a + t • b)‖ ^ 2 = ‖J a‖ ^ 2 + 2 * t * ⟪J a, J b⟫_ℝ + t ^ 2 * ‖J b‖ ^ 2 := by
  rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right]
  ring

private lemma eq_zero_of_forall_quad_nonneg {p q : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * p + t ^ 2 * q) : p = 0 := by
  by_contra hp
  have hden : 0 < |q| + 1 := by positivity
  have hq_le : q ≤ |q| := le_abs_self q
  have ht := h (-p / (|q| + 1))
  have hmul : 0 ≤ (2 * (-p / (|q| + 1)) * p + (-p / (|q| + 1)) ^ 2 * q) * (|q| + 1) ^ 2 :=
    mul_nonneg ht (sq_nonneg _)
  have hsimp : (2 * (-p / (|q| + 1)) * p + (-p / (|q| + 1)) ^ 2 * q) * (|q| + 1) ^ 2 =
      p ^ 2 * (q - 2 * |q| - 2) := by
    field_simp
    ring
  rw [hsimp] at hmul
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  nlinarith [abs_nonneg q]

/-- **Principal-eigenvalue positive-part invariance.**
Whenever `lam₀` satisfies the global Rayleigh lower bound `lam₀ * ‖J z‖² ≤ energyFormH1 ... z z` on
`W^{1,2}_0(Ω)` and `w ∈ W^{1,2}_0(Ω)` solves the `lam₀` weak eigenvalue equation, its positive part
`w⁺ ∈ W^{1,2}_0(Ω)` also solves the `lam₀` weak eigenvalue equation against all
`v ∈ W^{1,2}_0(Ω)`. -/
theorem posPart_isPrincipalEigenfunction {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {σ ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {lam_σ Lam_σ ρ_max lam₀ : ℝ}
    (hσ_cont : Continuous σ) (hρ_cont : Continuous ρ)
    (hlam_σ : 0 < lam_σ) (hle_σ : lam_σ ≤ Lam_σ) (hρ_max : 0 ≤ ρ_max)
    (hσ_bds : ∀ x ∈ Omega, lam_σ ≤ σ x ∧ σ x ≤ Lam_σ)
    (hρ_ub : ∀ x ∈ Omega, ρ x ≤ ρ_max)
    (hray : ∀ z : W1p0 volume Omega 2,
      lam₀ * ‖weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub z‖ ^ 2 ≤
        energyFormH1 (scalarEllipticMatrix σ) 0 0 z.1 z.1)
    {w : W1p0 volume Omega 2}
    (hw_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix σ) 0 0 w.1 v.1 =
        lam₀ * ⟪weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub w,
          weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub v⟫_ℝ)
    (v : W1p0 volume Omega 2) :
    energyFormH1 (scalarEllipticMatrix σ) 0 0 (W1p.posPart ENNReal.ofNat_ne_top w.1) v.1 =
      lam₀ *
        ⟪weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub
            ⟨W1p.posPart ENNReal.ofNat_ne_top w.1,
              W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top w.2⟩,
          weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub v⟫_ℝ := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let μ := volume.restrict Ωs
  let a := scalarEllipticMatrix σ
  let J := weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub
  let w_pos : W1p0 volume Omega 2 :=
    ⟨W1p.posPart ENNReal.ofNat_ne_top w.1,
      W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top w.2⟩
  have ha_ell : UniformlyEllipticOn Ωs a lam_σ Lam_σ :=
    uniformlyEllipticOn_scalarEllipticMatrix hlam_σ hle_σ hσ_bds
  have ha_meas : AEStronglyMeasurable a μ :=
    aestronglyMeasurable_scalarEllipticMatrix hσ_cont.aestronglyMeasurable
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x)) ⊤ μ :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      ha_ell.upper_nonneg ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx eta xi ↦ ha_ell.upper_bound hx eta xi)
      (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
  let B := energyFormH1L0 hcoeff
  have hsymm_B : ∀ x y : W1p0 volume Omega 2, B x y = B y x :=
    energyFormH1L0_comm hcoeff (fun x y ↦ energyFormH1_comm_of_isSymm_ae
      (ae_of_all _ fun z ↦ by ext i j; simp [a, eq_comm]) _ _)
  -- Step 1: `⟪J w, J w_pos⟫ = ⟪J w_pos, J w_pos⟫ = ‖J w_pos‖²`.
  have hinner_pos : ⟪J w, J w_pos⟫_ℝ = ‖J w_pos‖ ^ 2 := by
    have hpt_eq {r t p a b : ℝ} (hp : p = max t 0) (ha : a = r * t) (hb : b = r * p) :
        ⟪a, b⟫_ℝ = ⟪b, b⟫_ℝ := by
      rw [ha, hb, hp, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
      rcases le_or_gt t 0 with hle0 | hgt0
      · rw [max_eq_right hle0]; ring
      · rw [max_eq_left hgt0.le]
    refine (L2.inner_def (J w) (J w_pos)).trans
      ((integral_congr_ae ?_).trans
        ((L2.inner_def (J w_pos) (J w_pos)).symm.trans (real_inner_self_eq_norm_sq (J w_pos))))
    have hvp : (W1p.value w_pos.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[μ]
        fun x ↦ max (W1p.value w.1 x) 0 := by
      dsimp only [w_pos]
      rw [W1p.value_posPart]
      exact Lp.coeFn_posPart (W1p.value w.1)
    filter_upwards [coeFn_weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub w,
      coeFn_weightedValueL ρ hρ_cont ρ_max hρ_max hρ_ub w_pos, hvp] with x hJw hJwp hvpx
    exact hpt_eq hvpx hJw hJwp
  -- Step 2: `B w_pos w_pos = lam₀ * ‖J w_pos‖²`.
  have henergy_pos : B w_pos w_pos = lam₀ * ‖J w_pos‖ ^ 2 := by
    have h1 : B w_pos w_pos = energyFormH1 a 0 0 w.1 w_pos.1 := by
      refine (energyFormH1L0_apply hcoeff w_pos w_pos).trans ?_
      dsimp only [w_pos]
      exact (energyFormH1_posPart_right (mu := volume) (Omega := Omega)
        (a := a) (b := 0) (c := 0) w.1).symm
    exact h1.trans ((hw_eq w_pos).trans (congrArg (lam₀ * ·) hinner_pos))
  -- Step 3: Expand `0 ≤ B(w_pos + t v, w_pos + t v) - lam₀ ‖J(w_pos + t v)‖²` in `t : ℝ`.
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * (B w_pos v - lam₀ * ⟪J w_pos, J v⟫_ℝ) +
        t ^ 2 * (B v v - lam₀ * ‖J v‖ ^ 2) := fun t ↦ by
    let z : W1p0 volume Omega 2 := w_pos + t • v
    have hz_ray : 0 ≤ B z z - lam₀ * ‖J z‖ ^ 2 :=
      sub_nonneg.mpr ((hray z).trans_eq (energyFormH1L0_apply hcoeff z z).symm)
    have hB_exp : B z z = B w_pos w_pos + 2 * t * B w_pos v + t ^ 2 * B v v :=
      clm_bilin_add_smul B hsymm_B w_pos v t
    have hJ_mul : lam₀ * ‖J z‖ ^ 2 =
        lam₀ * ‖J w_pos‖ ^ 2 + 2 * t * (lam₀ * ⟪J w_pos, J v⟫_ℝ) +
          t ^ 2 * (lam₀ * ‖J v‖ ^ 2) := by
      have hJ_exp : ‖J z‖ ^ 2 = ‖J w_pos‖ ^ 2 + 2 * t * ⟪J w_pos, J v⟫_ℝ + t ^ 2 * ‖J v‖ ^ 2 :=
        norm_map_add_smul_sq J.toLinearMap w_pos v t
      have hc := congrArg (lam₀ * ·) hJ_exp
      linarith
    linarith
  have hb_eq : B w_pos v = lam₀ * ⟪J w_pos, J v⟫_ℝ :=
    sub_eq_zero.mp (eq_zero_of_forall_quad_nonneg hquad)
  exact (energyFormH1L0_apply hcoeff w_pos v).symm.trans hb_eq

end WeightedSpectrum

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The open unit disk `B(0, 1)` in `ℝ²` as an open subset `Opens (EuclideanSpace ℝ (Fin 2))`. -/
def unitDiskOpens : Opens (EuclideanSpace ℝ (Fin (1 + 1))) := ⟨ball 0 1, isOpen_ball⟩

/-- Membership characterization for `EllipticPDE.unitDiskOpens`. -/
@[simp]
theorem mem_unitDiskOpens_iff {x : EuclideanSpace ℝ (Fin (1 + 1))} :
    x ∈ unitDiskOpens ↔ ‖x‖ < 1 := by
  simp [unitDiskOpens]

/-- Concrete positive witness instantiating `exists_weighted_dirichlet_eigenbasis` on the open unit
disk in `ℝ²` with constant weights `σ = 1` and `ρ = 1`. -/
theorem exists_weighted_dirichlet_eigenbasis_unitDisk :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin (1 + 1)))))))
      (lam : ℕ → ℝ) (u : ℕ → W1p0 volume unitDiskOpens 2),
      0 < lam 0 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ j,
        weightedValueL (Omega := unitDiskOpens) (fun _ ↦ (1 : ℝ)) continuous_const
          1 zero_le_one (fun _ _ ↦ le_rfl) (u j) = basis j) ∧
      (∀ (j : ℕ) (v : W1p0 volume unitDiskOpens 2),
        energyFormH1 (scalarEllipticMatrix fun _ ↦ 1) 0 0 (u j).1 v.1 =
          lam j *
            ⟪weightedValueL (Omega := unitDiskOpens) (fun _ ↦ (1 : ℝ))
                continuous_const 1 zero_le_one (fun _ _ ↦ le_rfl) (u j),
              weightedValueL (Omega := unitDiskOpens) (fun _ ↦ (1 : ℝ))
                continuous_const 1 zero_le_one (fun _ _ ↦ le_rfl) v⟫_ℝ) ∧
      (∀ w : W1p0 volume unitDiskOpens 2,
        lam 0 *
          ‖weightedValueL (Omega := unitDiskOpens) (fun _ ↦ (1 : ℝ))
              continuous_const 1 zero_le_one (fun _ _ ↦ le_rfl) w‖ ^ 2 ≤
          energyFormH1 (scalarEllipticMatrix fun _ ↦ 1) 0 0 w.1 w.1) := by
  have hne : (unitDiskOpens : Set (EuclideanSpace ℝ (Fin (1 + 1)))).Nonempty :=
    ⟨0, mem_ball_self zero_lt_one⟩
  exact exists_weighted_dirichlet_eigenbasis (Omega := unitDiskOpens)
    isBounded_ball hne continuous_const continuous_const zero_lt_one le_rfl zero_lt_one le_rfl
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)

/-- Sharpness witness for `exists_weighted_dirichlet_eigenbasis`: if the weight `ρ` vanishes
identically (`ρ = 0`, violating `0 < ρ_min ≤ ρ`), then `weightedValueL` is the zero operator and
cannot produce any orthonormal basis vector in `L²(B(0, 1))`. -/
theorem weightedValueL_zero_eq_zero_unitDisk :
    weightedValueL (Omega := unitDiskOpens) (fun _ ↦ (0 : ℝ)) continuous_const 0 le_rfl
      (fun _ _ ↦ le_rfl) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change weightedValueL (Omega := unitDiskOpens) (fun _ ↦ (0 : ℝ)) continuous_const 0 le_rfl
      (fun _ _ ↦ le_rfl) u = 0
  refine Lp.ext ?_
  have hpt {t a b : ℝ} (ha : a = Real.sqrt 0 * t) (hb : b = 0) : a = b := by
    rw [ha, hb, Real.sqrt_zero, zero_mul]
  filter_upwards [coeFn_weightedValueL (Omega := unitDiskOpens) (fun _ ↦ (0 : ℝ))
      continuous_const 0 le_rfl (fun _ _ ↦ le_rfl) u,
    Lp.coeFn_zero ℝ 2
      (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin (1 + 1)))))]
    with x hx hz
  exact hpt hx (hz.trans (Pi.zero_apply x))

end Witnesses

end EllipticPDE
