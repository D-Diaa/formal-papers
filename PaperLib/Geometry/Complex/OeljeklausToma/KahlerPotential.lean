module

public import PaperLib.Geometry.Complex.LocallyConformallyKahler
public import PaperLib.Geometry.Complex.OeljeklausToma.Defs

import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants

/-!
# Oeljeklaus–Toma Kähler Potential and LCK Existence under Equal Complex Moduli

Construction of the Oeljeklaus–Toma Kähler potential
`φ(z, ζ) = (∏_w Im(z_w))^{-1/t} + ∑_v ‖ζ_v‖^2` on `otDomain K = ℍ^s × ℂ^t`, proof that
`i∂∂̄φ` is a Kähler form on `otDomain K`, proof that rescaling by `exp(f)` with
`f(z, ζ) = (1/t) ∑_w log(Im z_w)` descends to a smooth locally conformally Kähler (LCK) two-form
on `otManifold σ hadm` whenever every unit `u ∈ U` has constant modulus across all complex places
of `K`, and automatic LCK existence for every Oeljeklaus–Toma manifold with `nrComplexPlaces K = 1`
(including the Inoue-type cubic surface of discriminant `-23`), all under standard Lean axioms.

## Main declarations

- `OeljeklausToma.fromOtTangent`, `OeljeklausToma.fromOtTangent_ofComplexManifold`: canonical
  identification of tangent spaces of `otDomain K` with `otModelSpace K`.
- `OeljeklausToma.prod_realEmb_eq_inv_norm_pow`: product-formula relation between real embeddings
  and common complex modulus for totally positive units.
- `OeljeklausToma.otLeePotential`, `OeljeklausToma.otKahlerPotential`: the logarithmic Lee
  primitive `f` and Kähler potential `φ = exp(-f) + ∑_v ‖ζ_v‖^2` on `otDomain K`.
- `OeljeklausToma.isKahler_realIDelDelBar_otKahlerPotential`: `TauCeti.realIDelDelBar` of
  `otKahlerPotential K` is a Kähler form on `otDomain K` whenever `0 < nrComplexPlaces K`.
- `OeljeklausToma.admitsLCK_of_equalComplexModuli`: sufficient arithmetic criterion for
  `otManifold σ hadm` to admit a smooth LCK two-form (Oeljeklaus–Toma 2005, Proposition 2.3;
  Battisti's `(⇐)` direction in Dubickas 2014, Appendix Theorem A.1).
- `OeljeklausToma.admitsLCK_of_nrComplexPlaces_eq_one`: every Oeljeklaus–Toma manifold with
  `nrComplexPlaces K = 1` admits a smooth LCK two-form.
- `OeljeklausToma.exists_lck_otManifold_cubic23`: concrete compact complex LCK surface witness on
  the cubic field of discriminant `-23`.
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace OeljeklausToma

/-! ### Complex dimension bound, tangent identification, and holomorphic `i∂∂̄` calculus -/

private theorem contMDiff_real_of_complex
    {E M E' N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
  simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ

private theorem two_le_finrank_complex_otModelSpace {K : Type*} [Field K] [NumberField K]
    (hs : 0 < nrRealPlaces K) (ht : 0 < nrComplexPlaces K) :
    2 ≤ Module.finrank ℂ (otModelSpace K) := by
  rw [finrank_complex_otModelSpace]
  omega

/-- Canonical `ℝ`-linear homeomorphism identifying `TangentSpace 𝓘(ℝ, otModelSpace K) p` on the
open domain `otDomain K` with the ambient model space `otModelSpace K`. -/
def fromOtTangent {K : Type*} [Field K] [NumberField K] (p : otDomain K) :
    TangentSpace 𝓘(ℝ, otModelSpace K) p ≃L[ℝ] otModelSpace K :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, otModelSpace K)) p).trans
    (NormedSpace.fromTangentSpace p.1)

/-- Definitional formula for `OeljeklausToma.fromOtTangent`. -/
theorem fromOtTangent_def {K : Type*} [Field K] [NumberField K] (p : otDomain K) :
    fromOtTangent p =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, otModelSpace K)) p).trans
        (NormedSpace.fromTangentSpace p.1) := by
  rfl

/-- Under `fromOtTangent p`, the complex structure `ofComplexManifold` on `otDomain K` corresponds
to multiplication by `Complex.I` on `otModelSpace K`. -/
theorem fromOtTangent_ofComplexManifold {K : Type*} [Field K] [NumberField K]
    (p : otDomain K) (ξ : TangentSpace 𝓘(ℝ, otModelSpace K) p) :
    fromOtTangent p
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (otModelSpace K) (otDomain K) p ξ) =
      Complex.I • fromOtTangent p ξ := by
  have hcoe (v : TangentSpace 𝓘(ℝ, otModelSpace K) p) :
      fromOtTangent p v = (v : otModelSpace K) := by
    rw [fromOtTangent_def, ContinuousLinearEquiv.trans_apply,
      NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rw [hcoe, hcoe]
  exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
    (E := otModelSpace K) (M := otDomain K) p ξ

private theorem mpullback_realHalfDC_of_isLocalDiffeomorph
    {E M E' N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (u : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    let hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := (hf.restrictScalars ℝ).contMDiff
    TauCeti.SmoothForm.mpullback f hfR (TauCeti.realHalfDC E' u) =
      TauCeti.realHalfDC E (u.comp ⟨f, hfR⟩) := by
  intro hfR
  have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hf.contMDiff.mdifferentiable (by simp))
  ext x v
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  have hcomp : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ((![v 0] : Fin 1 → _) i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := by
    ext i; fin_cases i; rfl
  rw [hcomp, TauCeti.realHalfDC_apply, TauCeti.realHalfDC_apply,
    ← (TauCeti.isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (v 0)]
  congr 1
  exact (mvfderiv_comp_apply x
    (u.contMDiff.mdifferentiable (by simp) (f x)) (hfR.mdifferentiable (by simp) x)
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0))).symm

private theorem mpullback_realIDelDelBar_of_isLocalDiffeomorph
    {E M E' N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (u : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    let hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := (hf.restrictScalars ℝ).contMDiff
    TauCeti.SmoothForm.mpullback f hfR (TauCeti.realIDelDelBar E' u) =
      TauCeti.realIDelDelBar E (u.comp ⟨f, hfR⟩) := by
  intro hfR
  rw [TauCeti.realIDelDelBar_def, TauCeti.realIDelDelBar_def,
    ← TauCeti.SmoothForm.mextDerivₗ_mpullback f hfR 1 (TauCeti.realHalfDC E' u),
    mpullback_realHalfDC_of_isLocalDiffeomorph hf u]

private theorem realIDelDelBar_re_holomorphic_eq_zero
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {F : M → ℂ} (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ F) :
    TauCeti.realIDelDelBar E
      (⟨fun x ↦ (F x).re,
        Complex.reCLM.contDiff.contMDiff.comp (contMDiff_real_of_complex hF)⟩ :
          C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  have hFR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F := contMDiff_real_of_complex hF
  let gR : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ (F x).re, Complex.reCLM.contDiff.contMDiff.comp hFR⟩
  let f₀ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0 := TauCeti.SmoothForm.ofFunction ⟨F, hFR⟩
  let f₀bar : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) f₀
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
  have hJ_F := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hF.mdifferentiable (by simp))
  have hdelBar_f₀ : J.delBar f₀ = 0 := by
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [ZeroMemClass.coe_zero, Pi.zero_apply,
      TauCeti.SmoothAlmostComplexStructure.delBar_apply_eq_zero_iff]
    intro v
    have hfun : (fun y ↦ f₀.1 y 0) = F := TauCeti.SmoothForm.ofFunction_apply_zero ⟨F, hFR⟩
    rw [hfun, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      (TauCeti.isPseudoholomorphic_iff.mp hJ_F x).mfderiv_apply_commute v]
    exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) (F x) _
  have hdel_f₀bar : J.del f₀bar = 0 := by
    have hconj := J.mapCoeff_delBar_of_map_smul_conj (L := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      (fun _ _ ↦ by simp) f₀
    have hmap : TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.delBar f₀) = 0 := by
      rw [hdelBar_f₀, map_zero]
    exact hconj.symm.trans hmap
  have hdel_delBar_bar : J.del (J.delBar f₀bar) = 0 := by
    rw [← neg_eq_zero, ← TauCeti.SmoothAlmostComplexStructure.delBar_del_ofComplexManifold,
      hdel_f₀bar, map_zero]
  have hre_form : TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM (TauCeti.SmoothForm.ofFunction gR) =
      (2⁻¹ : ℂ) • (f₀ + f₀bar) := by
    ext x v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    have hgR_val : (TauCeti.SmoothForm.ofFunction gR).1 x 0 = (F x).re :=
      congrFun (TauCeti.SmoothForm.ofFunction_apply_zero gR) x
    have hf₀_val : f₀.1 x 0 = F x :=
      congrFun (TauCeti.SmoothForm.ofFunction_apply_zero ⟨F, hFR⟩) x
    simp only [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
      Complex.ofRealCLM_apply, TauCeti.SmoothForm.smul_toRoughForm,
      TauCeti.SmoothForm.add_toRoughForm, Pi.smul_apply, Pi.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, f₀bar,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, hgR_val, hf₀_val]
    apply Complex.ext
    · simp; ring
    · simp
  have hmap0 : TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM (TauCeti.realIDelDelBar E gR) = 0 := by
    rw [TauCeti.mapCoeff_ofReal_realIDelDelBar, hre_form]
    change Complex.I • J.del (J.delBar ((2⁻¹ : ℂ) • (f₀ + f₀bar))) = 0
    simp only [map_smul, map_add, hdelBar_f₀, zero_add, hdel_delBar_bar, smul_zero]
  ext x v
  have hpt : ((TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM (TauCeti.realIDelDelBar E gR)).1 x v) =
      0 := by
    rw [hmap0]
    rfl
  rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply] at hpt
  exact Complex.ofReal_eq_zero.mp hpt

/-! ### Product-formula identity for totally positive units with equal complex moduli -/

/-- For a totally positive unit `u ∈ U` of an admissible subgroup whose complex embeddings all have
common modulus `‖σ.emb v₀ (u : K)‖`, the product of its real embeddings times
`(‖σ.emb v₀ (u : K)‖ ^ 2) ^ (nrComplexPlaces K)` equals `1`. -/
theorem prod_realEmb_eq_inv_norm_pow {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    {u : (𝓞 K)ˣ} (hu : u ∈ U) {v₀ : ComplexPlace K}
    (hmod : ∀ v₁ v₂ : ComplexPlace K, ‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖) :
    (∏ w : RealPlace K, realEmb w (u : K)) *
      (‖σ.emb v₀ (u : K)‖ ^ 2) ^ (nrComplexPlaces K) = 1 := by
  classical
  have hnorm_unit : mixedEmbedding.norm (mixedEmbedding K (u : K)) = 1 :=
    mixedEmbedding.norm_unit u
  rw [mixedEmbedding.norm_apply] at hnorm_unit
  have hsplit : (∏ w : InfinitePlace K, mixedEmbedding.normAtPlace w (mixedEmbedding K (u : K)) ^
      mult w) =
      (∏ w ∈ Finset.univ.filter IsReal,
        mixedEmbedding.normAtPlace w (mixedEmbedding K (u : K)) ^ mult w) *
      (∏ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ IsReal w),
        mixedEmbedding.normAtPlace w (mixedEmbedding K (u : K)) ^ mult w) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ IsReal _).symm
  rw [hsplit] at hnorm_unit
  have hreal_prod : (∏ w ∈ Finset.univ.filter IsReal,
      mixedEmbedding.normAtPlace w (mixedEmbedding K (u : K)) ^ mult w) =
      ∏ w : RealPlace K, realEmb w (u : K) := by
    rw [← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ]
    refine (Fintype.prod_equiv (RealPlace.equivSubtype K).symm _ _ fun w ↦ ?_).trans rfl
    rw [mixedEmbedding.normAtPlace_apply, w.2.mult_eq_one, pow_one]
    exact (realEmb_eq_place_of_isTotallyPositive
      (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive hu)) ⟨w.1, w.2⟩).symm
  have hnot_real : Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ IsReal w) =
      Finset.univ.filter IsComplex := by
    ext w; simp [not_isReal_iff_isComplex]
  have hcomplex_prod : (∏ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ IsReal w),
      mixedEmbedding.normAtPlace w (mixedEmbedding K (u : K)) ^ mult w) =
      (‖σ.emb v₀ (u : K)‖ ^ 2) ^ (nrComplexPlaces K) := by
    rw [hnot_real, ← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ]
    have heq := Fintype.prod_equiv (ComplexPlace.equivSubtype K).symm
      (fun v : {w : InfinitePlace K // w.IsComplex} ↦
        mixedEmbedding.normAtPlace v.1 (mixedEmbedding K (u : K)) ^ mult v.1)
      (fun _ : ComplexPlace K ↦ ‖σ.emb v₀ (u : K)‖ ^ 2) fun v ↦ by
        rw [mixedEmbedding.normAtPlace_apply, v.2.mult_eq_two]
        have hv : v.1 (u : K) = ‖σ.emb ⟨v.1, v.2⟩ (u : K)‖ :=
          (σ.norm_emb_apply ⟨v.1, v.2⟩ (u : K)).symm
        rw [hv, hmod ⟨v.1, v.2⟩ v₀]
    rw [heq, Finset.prod_const, Finset.card_univ, card_complexPlace]
  rwa [hreal_prod, hcomplex_prod] at hnorm_unit

private theorem exp_neg_inv_sum_log_realEmb_eq {K : Type*} [Field K] [NumberField K]
    (ht : 0 < nrComplexPlaces K) (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) {u : (𝓞 K)ˣ} (hu : u ∈ U)
    (hmod : ∀ v₁ v₂ : ComplexPlace K, ‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖)
    (v : ComplexPlace K) :
    Real.exp (-(1 / (nrComplexPlaces K : ℝ)) *
      ∑ w : RealPlace K, Real.log (realEmb w (u : K))) = ‖σ.emb v (u : K)‖ ^ 2 := by
  have hprod := prod_realEmb_eq_inv_norm_pow σ hadm hu hmod (v₀ := v)
  have hpos_emb (w : RealPlace K) : 0 < realEmb w (u : K) :=
    realEmb_pos_of_isTotallyPositive
      (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive hu)) w
  have hsum_log : Real.exp (∑ w : RealPlace K, Real.log (realEmb w (u : K))) =
      ∏ w : RealPlace K, realEmb w (u : K) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun w _ ↦ Real.exp_log (hpos_emb w)
  have hnorm_pos : 0 < ‖σ.emb v (u : K)‖ ^ 2 := by
    rw [σ.norm_emb_apply]
    exact sq_pos_of_pos (Units.pos_at_place u v.place)
  have htR : (nrComplexPlaces K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hlog_prod : ∑ w : RealPlace K, Real.log (realEmb w (u : K)) =
      -(nrComplexPlaces K : ℝ) * Real.log (‖σ.emb v (u : K)‖ ^ 2) := by
    have h1 := congrArg Real.log hprod
    rw [Real.log_mul (Finset.prod_pos fun w _ ↦ hpos_emb w).ne' (pow_pos hnorm_pos _).ne',
      ← hsum_log, Real.log_exp, Real.log_pow, Real.log_one] at h1
    linarith
  rw [hlog_prod]
  have hcancel : -(1 / (nrComplexPlaces K : ℝ)) *
      (-(nrComplexPlaces K : ℝ) * Real.log (‖σ.emb v (u : K)‖ ^ 2)) =
      Real.log (‖σ.emb v (u : K)‖ ^ 2) := by
    field_simp [htR]
  rw [hcancel, Real.exp_log hnorm_pos]

/-! ### The Oeljeklaus–Toma Lee primitive and Kähler potential on `otDomain K` -/

/-- Smooth logarithmic Lee primitive `f(z, ζ) = (1 / t) ∑_{w} log(Im z_w)` on `otDomain K`. -/
def otLeePotential (K : Type*) [Field K] [NumberField K] :
    C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ (1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K, Real.log (p.1.1 w).im, by
    have hlog : ContMDiff 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otLogSpace K) ∞
        (otLogDiffeomorph K).symm := (otLogDiffeomorph K).symm.contMDiff
    have hlin : ContDiff ℝ ∞ (fun q : otLogSpace K ↦
        (1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K, q.1 w) := by fun_prop
    exact hlin.contMDiff.comp hlog⟩

/-- Pointwise evaluation of `OeljeklausToma.otLeePotential`. -/
@[simp, grind =]
theorem otLeePotential_apply {K : Type*} [Field K] [NumberField K] (p : otDomain K) :
    otLeePotential K p =
      (1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K, Real.log (p.1.1 w).im := by
  rw [otLeePotential]
  rfl

/-- First term `ψ(z, ζ) = exp(-f(z, ζ)) = ∏_w (Im z_w)^{-1/t}` of the Oeljeklaus–Toma Kähler
potential on `otDomain K`. -/
private def otRealPotential (K : Type*) [Field K] [NumberField K] :
    C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ContMDiffMap.exp (-otLeePotential K)

/-- Second term `∑_{v} ‖ζ_v‖^2` of the Oeljeklaus–Toma Kähler potential on `otDomain K`. -/
private def otComplexPotential (K : Type*) [Field K] [NumberField K] :
    C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ ∑ v : ComplexPlace K, ((p.1.2 v).re ^ 2 + (p.1.2 v).im ^ 2), by
    have hcd : ContDiff ℝ ∞ (fun q : otModelSpace K ↦
        ∑ v : ComplexPlace K, ((Complex.reCLM (q.2 v)) ^ 2 + (Complex.imCLM (q.2 v)) ^ 2)) := by
      fun_prop
    exact hcd.contMDiff.comp contMDiff_subtype_val⟩

/-- Full Oeljeklaus–Toma Kähler potential `φ = exp(-f) + ∑_v ‖ζ_v‖^2` on `otDomain K`. -/
def otKahlerPotential (K : Type*) [Field K] [NumberField K] :
    C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  otRealPotential K + otComplexPotential K

/-- Pointwise evaluation of `OeljeklausToma.otKahlerPotential`. -/
@[simp, grind =]
theorem otKahlerPotential_apply {K : Type*} [Field K] [NumberField K] (p : otDomain K) :
    otKahlerPotential K p =
      Real.exp (-otLeePotential K p) +
        ∑ v : ComplexPlace K, ((p.1.2 v).re ^ 2 + (p.1.2 v).im ^ 2) := by
  rw [otKahlerPotential, otRealPotential, otComplexPotential]
  change ContMDiffMap.exp (-otLeePotential K) p +
      ∑ v : ComplexPlace K, ((p.1.2 v).re ^ 2 + (p.1.2 v).im ^ 2) = _
  rw [ContMDiffMap.exp_apply]
  rfl

/-- Smooth coordinate function `q ↦ log(Im q_w)` on `otDomain K`. -/
private def otLogImCoord {K : Type*} [Field K] [NumberField K] (w : RealPlace K) :
    C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun q ↦ Real.log (q.1.1 w).im, by
    have h1 : ContMDiff 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otLogSpace K) ∞
        (otLogDiffeomorph K).symm := (otLogDiffeomorph K).symm.contMDiff
    have h2 : ContDiff ℝ ∞ (fun r : otLogSpace K ↦ r.1 w) := by fun_prop
    exact h2.contMDiff.comp h1⟩

/-- Smooth coordinate function `q ↦ ‖q_v‖^2 = (Re q_v)^2 + (Im q_v)^2` on `otDomain K`. -/
private def otComplexNormSqCoord {K : Type*} [Field K] [NumberField K] (v : ComplexPlace K) :
    C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun q ↦ (q.1.2 v).re ^ 2 + (q.1.2 v).im ^ 2, by
    have hcd : ContDiff ℝ ∞ (fun r : otModelSpace K ↦
        (Complex.reCLM (r.2 v)) ^ 2 + (Complex.imCLM (r.2 v)) ^ 2) := by fun_prop
    exact hcd.contMDiff.comp contMDiff_subtype_val⟩

private theorem mextDeriv_fun_smul_oneForm_apply
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (α : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    TauCeti.mextDeriv (TauCeti.SmoothForm.funSMulₗ h α).1 x ![u, v] =
      mvfderiv 𝓘(ℝ, E) h x u * α.1 x ![v] - mvfderiv 𝓘(ℝ, E) h x v * α.1 x ![u] +
        h x * TauCeti.mextDeriv α.1 x ![u, v] := by
  have hv_cast : ((![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, E) x) ∘
      Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega)) = ![u, v] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [TauCeti.SmoothForm.mextDeriv_funSMulₗ, hv_cast]
  have hwedge : (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E) h)).wedge α.1 x ![u, v] =
      mvfderiv 𝓘(ℝ, E) h x u * α.1 x ![v] - mvfderiv 𝓘(ℝ, E) h x v * α.1 x ![u] := by
    have h1 : (TauCeti.SmoothForm.wedge
          (TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 (TauCeti.SmoothForm.ofFunction h)) α).1 x ![u, v] =
        mvfderiv 𝓘(ℝ, E) h x u * α.1 x ![v] - mvfderiv 𝓘(ℝ, E) h x v * α.1 x ![u] := by
      rw [← TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.eval₂_wedge_one_one,
        TauCeti.mextDerivₗ_zero_apply, TauCeti.mextDerivₗ_zero_apply,
        TauCeti.SmoothForm.ofFunction_apply_zero]
    rw [TauCeti.SmoothForm.coe_wedge, TauCeti.mextDerivₗ_apply,
      TauCeti.SmoothForm.coe_ofFunction] at h1
    exact h1
  rw [hwedge]

private theorem realIDelDelBar_exp_neg_eval₂_J
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
    (TauCeti.realIDelDelBar E (ContMDiffMap.exp (-f))).eval₂ x v (J x v) =
      Real.exp (-f x) *
        (-(TauCeti.realIDelDelBar E f).eval₂ x v (J x v) +
          (2⁻¹ : ℝ) * ((mvfderiv 𝓘(ℝ, E) f x v) ^ 2 + (mvfderiv 𝓘(ℝ, E) f x (J x v)) ^ 2)) := by
  intro J
  let ψ := ContMDiffMap.exp (-f)
  have hhasDeriv (a : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-a)) a := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-a) * (-1)) a :=
      (Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_neg a)
    rwa [mul_neg_one] at h1
  have h1form : TauCeti.realHalfDC E ψ =
      TauCeti.SmoothForm.funSMulₗ (-ψ) (TauCeti.realHalfDC E f) := by
    ext y u
    have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
    rw [hu, TauCeti.SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      TauCeti.realHalfDC_apply, TauCeti.realHalfDC_apply]
    have hfn : (ψ : M → ℝ) = (fun t : ℝ ↦ Real.exp (-t)) ∘ f := funext fun z ↦
      ContMDiffMap.exp_apply (-f) z
    have hder := hhasDeriv (f y)
    have hmv : mvfderiv 𝓘(ℝ, E) ψ y (J y (u 0)) =
        (-Real.exp (-f y)) * mvfderiv 𝓘(ℝ, E) f y (J y (u 0)) := by
      rw [hfn, TauCeti.mvfderiv_scalar_comp (f.contMDiff.mdifferentiableAt (by simp))
        hder.differentiableAt, hder.deriv, _root_.smul_apply, smul_eq_mul]
    rw [hmv]
    have hneg_val : (-ψ) y = -Real.exp (-f y) := by
      change -(ContMDiffMap.exp (-f) y) = -Real.exp (-f y)
      rw [ContMDiffMap.exp_apply]
      rfl
    rw [hneg_val]
    ring
  rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.coe_realIDelDelBar, h1form,
    mextDeriv_fun_smul_oneForm_apply (-ψ) (TauCeti.realHalfDC E f) x v (J x v)]
  have hder_neg : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-f x)) (f x) := by
    have h1 := (hhasDeriv (f x)).neg
    rwa [neg_neg] at h1
  have hmv_neg (u : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (-ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x u =
        Real.exp (-f x) * mvfderiv 𝓘(ℝ, E) f x u := by
    have hfn : ((-ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : M → ℝ) =
        (fun t : ℝ ↦ -Real.exp (-t)) ∘ f := funext fun z ↦ by
      change -(ContMDiffMap.exp (-f) z) = -Real.exp (-f z)
      rw [ContMDiffMap.exp_apply]
      rfl
    rw [hfn, TauCeti.mvfderiv_scalar_comp (f.contMDiff.mdifferentiableAt (by simp))
      hder_neg.differentiableAt, hder_neg.deriv]
    rfl
  have hneg_x : (-ψ) x = -Real.exp (-f x) := by
    change -(ContMDiffMap.exp (-f) x) = -Real.exp (-f x)
    rw [ContMDiffMap.exp_apply]
    rfl
  rw [hmv_neg v, hmv_neg (J x v), hneg_x, TauCeti.realHalfDC_apply, TauCeti.realHalfDC_apply,
    J.apply_apply, map_neg, TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.coe_realIDelDelBar]
  ring

private theorem upperHalfPlane_log_im_eval₂_J {K : Type*} [Field K] [NumberField K]
    (w : RealPlace K) (p : otDomain K) (ξ : TangentSpace 𝓘(ℝ, otModelSpace K) p) :
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (otModelSpace K) (otDomain K);
    -(TauCeti.realIDelDelBar (otModelSpace K) (otLogImCoord w)).eval₂ p ξ (J p ξ) =
      (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w).re ^ 2 + ((fromOtTangent p ξ).1 w).im ^ 2) /
        ((p.1.1 w).im ^ 2) := by
  intro J
  let g_w := otLogImCoord w
  let im_w : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun q ↦ (q.1.1 w).im, by
      have hcd : ContDiff ℝ ∞ (fun r : otModelSpace K ↦ Complex.imCLM (r.1 w)) := by fun_prop
      exact hcd.contMDiff.comp contMDiff_subtype_val⟩
  have him_holo : TauCeti.realIDelDelBar (otModelSpace K) im_w = 0 := by
    have hholo : ContMDiff 𝓘(ℂ, otModelSpace K) 𝓘(ℂ, ℂ) ∞
        (fun q : otDomain K ↦ -Complex.I * q.1.1 w) := by
      have hcd : ContDiff ℂ ∞ (fun r : otModelSpace K ↦ -Complex.I * r.1 w) := by fun_prop
      exact hcd.contMDiff.comp contMDiff_subtype_val
    have heq : im_w = (⟨fun q : otDomain K ↦ (-Complex.I * q.1.1 w).re,
        Complex.reCLM.contDiff.contMDiff.comp (contMDiff_real_of_complex hholo)⟩ :
          C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯) := by
      ext q
      change (q.1.1 w).im = (-Complex.I * q.1.1 w).re
      simp
    rw [heq]
    exact realIDelDelBar_re_holomorphic_eq_zero hholo
  have hexp_eq : ContMDiffMap.exp (-(-g_w)) = im_w := by
    ext q
    rw [ContMDiffMap.exp_apply]
    change Real.exp (-(-Real.log (q.1.1 w).im)) = (q.1.1 w).im
    rw [neg_neg, Real.exp_log (im_pos_of_otDomain q w)]
  have hchain := realIDelDelBar_exp_neg_eval₂_J (-g_w) p ξ
  dsimp only at hchain
  rw [hexp_eq, him_holo, map_neg, TauCeti.SmoothBundleForm.eval₂_neg, neg_neg] at hchain
  have hzero_eval : (0 : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K)).eval₂
      p ξ (J p ξ) = 0 := by
    simp [TauCeti.SmoothBundleForm.eval₂_apply]
  rw [hzero_eval] at hchain
  have hexp_val : Real.exp (-(-g_w) p) = (p.1.1 w).im := by
    change Real.exp (-(-Real.log (p.1.1 w).im)) = (p.1.1 w).im
    rw [neg_neg, Real.exp_log (im_pos_of_otDomain p w)]
  rw [hexp_val] at hchain
  have hpos_im : (p.1.1 w).im ≠ 0 := (im_pos_of_otDomain p w).ne'
  have hinner : (TauCeti.realIDelDelBar (otModelSpace K) g_w).eval₂ p ξ (J p ξ) +
      (2⁻¹ : ℝ) * ((mvfderiv 𝓘(ℝ, otModelSpace K) (-g_w) p ξ) ^ 2 +
        (mvfderiv 𝓘(ℝ, otModelSpace K) (-g_w) p (J p ξ)) ^ 2) = 0 :=
    (mul_eq_zero.mp hchain.symm).resolve_left hpos_im
  have hmv_im (u : TangentSpace 𝓘(ℝ, otModelSpace K) p) :
      mvfderiv 𝓘(ℝ, otModelSpace K) im_w p u = ((fromOtTangent p u).1 w).im := by
    let L : otModelSpace K →L[ℝ] ℝ :=
      Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) w).comp
        (ContinuousLinearMap.fst ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ)))
    have hcomp : (im_w : otDomain K → ℝ) = L ∘ Subtype.val := rfl
    have hLdiff : MDifferentiableAt 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, ℝ) L p.1 :=
      (L.contDiff.contMDiff (n := (∞ : ℕ∞ω))).mdifferentiable (by simp) p.1
    have hsubdiff : MDifferentiableAt 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K) Subtype.val p :=
      (contMDiff_subtype_val (n := (∞ : ℕ∞ω))).mdifferentiable (by simp) p
    rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp p hLdiff hsubdiff,
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  have hmv_gw (u : TangentSpace 𝓘(ℝ, otModelSpace K) p) :
      mvfderiv 𝓘(ℝ, otModelSpace K) (-g_w) p u =
        -((fromOtTangent p u).1 w).im / (p.1.1 w).im := by
    have hfn : ((-g_w : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯) : otDomain K → ℝ) =
        (fun t : ℝ ↦ -Real.log t) ∘ im_w := rfl
    have hder : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-((p.1.1 w).im)⁻¹) (im_w p) :=
      (Real.hasDerivAt_log (im_pos_of_otDomain p w).ne').neg
    rw [hfn, TauCeti.mvfderiv_scalar_comp (im_w.contMDiff.mdifferentiableAt (by simp))
      hder.differentiableAt, hder.deriv, _root_.smul_apply, hmv_im u, smul_eq_mul,
      neg_div, div_eq_inv_mul, neg_mul]
  rw [hmv_gw ξ, hmv_gw (J p ξ), fromOtTangent_ofComplexManifold p ξ] at hinner
  have hI_im : ((Complex.I • fromOtTangent p ξ).1 w).im = ((fromOtTangent p ξ).1 w).re := by
    simp
  rw [hI_im] at hinner
  dsimp only [g_w] at hinner
  dsimp only
  have hneg : -(TauCeti.realIDelDelBar (otModelSpace K) (otLogImCoord w)).eval₂ p ξ (J p ξ) =
      (2⁻¹ : ℝ) * ((-((fromOtTangent p ξ).1 w).im / (p.1.1 w).im) ^ 2 +
        (-((fromOtTangent p ξ).1 w).re / (p.1.1 w).im) ^ 2) := by
    linarith
  rw [hneg]
  ring

private theorem complexNormSq_eval₂_J {K : Type*} [Field K] [NumberField K]
    (v : ComplexPlace K) (p : otDomain K) (ξ : TangentSpace 𝓘(ℝ, otModelSpace K) p) :
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (otModelSpace K) (otDomain K)
    (TauCeti.realIDelDelBar (otModelSpace K) (otComplexNormSqCoord v)).eval₂ p ξ (J p ξ) =
      2 * (((fromOtTangent p ξ).2 v).re ^ 2 + ((fromOtTangent p ξ).2 v).im ^ 2) := by
  intro J
  let q_v := otComplexNormSqCoord v
  let π_v : otDomain K → ℂ := fun q ↦ q.1.2 v
  have hπ_holo : ContMDiff 𝓘(ℂ, otModelSpace K) 𝓘(ℂ, ℂ) ∞ π_v := by
    have hcd : ContDiff ℂ ∞ (fun r : otModelSpace K ↦ r.2 v) := by fun_prop
    exact hcd.contMDiff.comp contMDiff_subtype_val
  have hπ_real : ContMDiff 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, ℂ) ∞ π_v := contMDiff_real_of_complex hπ_holo
  have hJ_π := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hπ_holo.mdifferentiable (by simp))
  let posNormSq : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ := -TauCeti.complexPlaneNegNormSq
  have hpos_apply (y : ℂ) : posNormSq y = y.re * y.re + y.im * y.im := by
    change -(TauCeti.complexPlaneNegNormSq y) = _
    rw [TauCeti.complexPlaneNegNormSq_apply, neg_neg]
  let πMap : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨π_v, hπ_real⟩
  have hqv_eq : q_v = posNormSq.comp πMap := by
    ext q
    rw [ContMDiffMap.comp_apply]
    change (q.1.2 v).re ^ 2 + (q.1.2 v).im ^ 2 = posNormSq (π_v q)
    rw [hpos_apply]
    ring
  have hpb_half : TauCeti.SmoothForm.mpullback π_v hπ_real (TauCeti.realHalfDC ℂ posNormSq) =
      TauCeti.realHalfDC (otModelSpace K) q_v := by
    rw [hqv_eq]
    ext x u
    have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
    rw [hu, TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
    have hcomp : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, ℂ) π_v x
        ((![u 0] : Fin 1 → _) i)) =
        ![mfderiv 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, ℂ) π_v x (u 0)] := by
      ext i; fin_cases i; rfl
    rw [hcomp, TauCeti.realHalfDC_apply, TauCeti.realHalfDC_apply,
      ← (TauCeti.isPseudoholomorphic_iff.mp hJ_π x).mfderiv_apply_commute (u 0)]
    congr 1
    exact (mvfderiv_comp_apply x
      (posNormSq.contMDiff.mdifferentiable (by simp) (π_v x))
      (hπ_real.mdifferentiable (by simp) x) (J x (u 0))).symm
  have hpb_ddbar : TauCeti.realIDelDelBar (otModelSpace K) q_v =
      TauCeti.SmoothForm.mpullback π_v hπ_real (TauCeti.realIDelDelBar ℂ posNormSq) := by
    rw [TauCeti.realIDelDelBar_def, TauCeti.realIDelDelBar_def,
      ← TauCeti.SmoothForm.mextDerivₗ_mpullback π_v hπ_real 1, hpb_half]
  have hpos_fn : (posNormSq : ℂ → ℝ) = fun y ↦ y.re * y.re + y.im * y.im :=
    funext hpos_apply
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (TauCeti.realHalfDC ℂ posNormSq).1
  have hdΘ : Differentiable ℝ Θ :=
    (TauCeti.isSmoothForm_modelSpace_iff.1 (TauCeti.realHalfDC ℂ posNormSq).isSmoothForm
      |>.differentiable (by simp))
  have hcoord (u y : ℂ) : Θ y (fun _ ↦ u) = -(y.im * u.re - y.re * u.im) := by
    have hv : (fun _ : Fin 1 ↦ (u : TangentSpace 𝓘(ℝ, ℂ) y)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u] := by
      ext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) y u).symm
    change (TauCeti.realHalfDC ℂ posNormSq).1 y (fun _ ↦ u) = _
    rw [hv, TauCeti.realHalfDC_apply, TauCeti.mvfderiv_eq_fderiv_apply, hpos_fn]
    have hvI : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u) : ℂ) = Complex.I * u := by
      have h1 := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
      simpa [NormedSpace.fromTangentSpace_symm_apply, smul_eq_mul] using h1
    have hd1 : HasFDerivAt (fun y : ℂ ↦ y.re * y.re + y.im * y.im)
        ((y.re • Complex.reCLM + y.re • Complex.reCLM) +
          (y.im • Complex.imCLM + y.im • Complex.imCLM)) y :=
      ((Complex.reCLM.hasFDerivAt (x := y)).fun_mul (Complex.reCLM.hasFDerivAt (x := y))).add
        ((Complex.imCLM.hasFDerivAt (x := y)).fun_mul (Complex.imCLM.hasFDerivAt (x := y)))
    rw [hvI, hd1.fderiv]
    simp only [add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    ring
  have hdd_C (z₀ : ℂ) (a b : TangentSpace 𝓘(ℝ, ℂ) z₀) :
      (TauCeti.realIDelDelBar ℂ posNormSq).eval₂ z₀ a b =
        2 * ((NormedSpace.fromTangentSpace z₀ a).re * (NormedSpace.fromTangentSpace z₀ b).im -
          (NormedSpace.fromTangentSpace z₀ a).im * (NormedSpace.fromTangentSpace z₀ b).re) := by
    let a' : ℂ := NormedSpace.fromTangentSpace z₀ a
    let b' : ℂ := NormedSpace.fromTangentSpace z₀ b
    rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.coe_realIDelDelBar]
    have hvec : ![a, b] = (![a', b'] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) z₀) := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    refine ((congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![a', b'])
      (TauCeti.mextDeriv_eq_extDeriv Θ z₀)).trans
      (TauCeti.extDeriv_apply_pair_of_differentiableAt (hdΘ z₀) a' b')).trans ?_
    have h1 : (fun y : ℂ ↦ Θ y fun _ ↦ b') =
        ⇑(b'.im • Complex.reCLM - b'.re • Complex.imCLM) := by
      funext y; simp [hcoord]; ring
    have h2 : (fun y : ℂ ↦ Θ y fun _ ↦ a') =
        ⇑(a'.im • Complex.reCLM - a'.re • Complex.imCLM) := by
      funext y; simp [hcoord]; ring
    rw [h1, h2, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp only [sub_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  have hmf_π (u : TangentSpace 𝓘(ℝ, otModelSpace K) p) :
      NormedSpace.fromTangentSpace (π_v p) (mfderiv 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, ℂ) π_v p u) =
        (fromOtTangent p u).2 v := by
    let L : otModelSpace K →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) v).comp
        (ContinuousLinearMap.snd ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ))
    have hcomp : π_v = L ∘ Subtype.val := rfl
    have hLdiff : MDifferentiableAt 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, ℂ) L p.1 :=
      (L.contDiff.contMDiff (n := (∞ : ℕ∞ω))).mdifferentiable (by simp) p.1
    have hsubdiff : MDifferentiableAt 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K) Subtype.val p :=
      (contMDiff_subtype_val (n := (∞ : ℕ∞ω))).mdifferentiable (by simp) p
    rw [hcomp, mfderiv_comp p hLdiff hsubdiff, ContinuousLinearMap.comp_apply,
      TauCeti.Manifold.mfderiv_subtype_val]
    have hfL : mfderiv 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, ℂ) L p.1 =
        (NormedSpace.fromTangentSpace (L p.1)).symm.toContinuousLinearMap.comp
          (L.comp (NormedSpace.fromTangentSpace p.1).toContinuousLinearMap) := by
      rw [mfderiv_eq_fderiv, L.fderiv]
    rw [hfL]
    rfl
  rw [hpb_ddbar, TauCeti.SmoothForm.eval₂_mpullback, hdd_C, hmf_π ξ, hmf_π (J p ξ),
    fromOtTangent_ofComplexManifold p ξ]
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

/-- **Positivity of the Oeljeklaus–Toma Kähler potential**: whenever `0 < nrComplexPlaces K`,
`TauCeti.realIDelDelBar (otModelSpace K) (otKahlerPotential K)` is a Kähler form on `otDomain K`. -/
theorem isKahler_realIDelDelBar_otKahlerPotential {K : Type*} [Field K] [NumberField K]
    (ht : 0 < nrComplexPlaces K) :
    (TauCeti.realIDelDelBar (otModelSpace K) (otKahlerPotential K)).IsKahler (otModelSpace K) := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (otModelSpace K) (otDomain K)
  refine TauCeti.SmoothTwoForm.isKahler_iff.mpr
    ⟨TauCeti.isClosed_realIDelDelBar _, ⟨TauCeti.invariant_realIDelDelBar _, ?_⟩⟩
  rw [TauCeti.SmoothTwoForm.tames_iff]
  intro p ξ hξ
  rw [otKahlerPotential, map_add, TauCeti.SmoothBundleForm.eval₂_add, otRealPotential,
    realIDelDelBar_exp_neg_eval₂_J (otLeePotential K) p ξ]
  have hsum_fn_apply {ι : Type _} (s : Finset ι)
      (F : ι → C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯) (q : otDomain K) :
      (∑ i ∈ s, F i) q = ∑ i ∈ s, F i q := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (F a q + ·) ih
  have hlee_eq : otLeePotential K =
      (1 / (nrComplexPlaces K : ℝ)) • ∑ w : RealPlace K, otLogImCoord w := by
    ext q
    change (1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K, Real.log (q.1.1 w).im =
      (1 / (nrComplexPlaces K : ℝ)) * (∑ w : RealPlace K, otLogImCoord w) q
    rw [hsum_fn_apply]
    rfl
  have hcomp_eq : otComplexPotential K = ∑ v : ComplexPlace K, otComplexNormSqCoord v := by
    ext q
    change ∑ v : ComplexPlace K, ((q.1.2 v).re ^ 2 + (q.1.2 v).im ^ 2) =
      (∑ v : ComplexPlace K, otComplexNormSqCoord v) q
    rw [hsum_fn_apply]
    rfl
  have hsum_eval₂ {ι : Type _} (s : Finset ι)
      (F : ι → TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K)) :
      (∑ i ∈ s, F i).eval₂ p ξ (J p ξ) = ∑ i ∈ s, (F i).eval₂ p ξ (J p ξ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [TauCeti.SmoothBundleForm.eval₂_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TauCeti.SmoothBundleForm.eval₂_add, ih]
  have hreal_ddbar : -(TauCeti.realIDelDelBar (otModelSpace K) (otLeePotential K)).eval₂ p ξ
        (J p ξ) =
      (1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K,
        (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w).re ^ 2 + ((fromOtTangent p ξ).1 w).im ^ 2) /
          ((p.1.1 w).im ^ 2) := by
    rw [hlee_eq, map_smul, map_sum, TauCeti.SmoothForm.eval₂_smul, smul_eq_mul, hsum_eval₂,
      ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ upperHalfPlane_log_im_eval₂_J w p ξ
  have hcomp_ddbar : (TauCeti.realIDelDelBar (otModelSpace K) (otComplexPotential K)).eval₂ p ξ
        (J p ξ) =
      ∑ v : ComplexPlace K,
        2 * (((fromOtTangent p ξ).2 v).re ^ 2 + ((fromOtTangent p ξ).2 v).im ^ 2) := by
    rw [hcomp_eq, map_sum, hsum_eval₂]
    exact Finset.sum_congr rfl fun v _ ↦ complexNormSq_eval₂_J v p ξ
  rw [hreal_ddbar, hcomp_ddbar]
  have hexp_pos : 0 < Real.exp (-otLeePotential K p) := Real.exp_pos _
  have ht_pos : 0 < (1 / (nrComplexPlaces K : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr ht)
  have hgrad_nonneg : 0 ≤ (2⁻¹ : ℝ) * ((mvfderiv 𝓘(ℝ, otModelSpace K) (otLeePotential K) p ξ) ^ 2 +
      (mvfderiv 𝓘(ℝ, otModelSpace K) (otLeePotential K) p (J p ξ)) ^ 2) := by positivity
  have hreal_term_nonneg (w : RealPlace K) :
      0 ≤ (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w).re ^ 2 + ((fromOtTangent p ξ).1 w).im ^ 2) /
        ((p.1.1 w).im ^ 2) := by positivity
  have hcomp_term_nonneg (v : ComplexPlace K) :
      0 ≤ 2 * (((fromOtTangent p ξ).2 v).re ^ 2 + ((fromOtTangent p ξ).2 v).im ^ 2) := by
    positivity
  have hξ_ne : fromOtTangent p ξ ≠ 0 := fun h0 ↦
    hξ ((fromOtTangent p).injective (h0.trans (map_zero _).symm))
  by_cases hξ1 : (fromOtTangent p ξ).1 = 0
  · have hξ2 : (fromOtTangent p ξ).2 ≠ 0 := fun h2 ↦ hξ_ne (Prod.ext hξ1 h2)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ComplexPlace K, (fromOtTangent p ξ).2 v₀ ≠ 0 := by
      by_contra! hall
      exact hξ2 (funext hall)
    have hv₀_pos : 0 < 2 * (((fromOtTangent p ξ).2 v₀).re ^ 2 +
        ((fromOtTangent p ξ).2 v₀).im ^ 2) := by
      have hnsq : 0 < Complex.normSq ((fromOtTangent p ξ).2 v₀) := Complex.normSq_pos.mpr hv₀
      rw [Complex.normSq_apply] at hnsq
      nlinarith
    have hsum_comp_pos : 0 < ∑ v : ComplexPlace K,
        2 * (((fromOtTangent p ξ).2 v).re ^ 2 + ((fromOtTangent p ξ).2 v).im ^ 2) :=
      Finset.sum_pos' (fun v _ ↦ hcomp_term_nonneg v) ⟨v₀, Finset.mem_univ v₀, hv₀_pos⟩
    have hreal_nonneg : 0 ≤ Real.exp (-otLeePotential K p) *
        ((1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K,
            (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w).re ^ 2 + ((fromOtTangent p ξ).1 w).im ^ 2) /
              ((p.1.1 w).im ^ 2) +
          (2⁻¹ : ℝ) * ((mvfderiv 𝓘(ℝ, otModelSpace K) (otLeePotential K) p ξ) ^ 2 +
            (mvfderiv 𝓘(ℝ, otModelSpace K) (otLeePotential K) p (J p ξ)) ^ 2)) :=
      mul_nonneg hexp_pos.le (add_nonneg (mul_nonneg ht_pos.le
        (Finset.sum_nonneg fun w _ ↦ hreal_term_nonneg w)) hgrad_nonneg)
    linarith
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : RealPlace K, (fromOtTangent p ξ).1 w₀ ≠ 0 := by
      by_contra! hall
      exact hξ1 (funext hall)
    have hw₀_pos : 0 < (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w₀).re ^ 2 +
        ((fromOtTangent p ξ).1 w₀).im ^ 2) / ((p.1.1 w₀).im ^ 2) := by
      have hnsq : 0 < Complex.normSq ((fromOtTangent p ξ).1 w₀) := Complex.normSq_pos.mpr hw₀
      rw [Complex.normSq_apply] at hnsq
      have hnum : 0 < (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w₀).re ^ 2 +
          ((fromOtTangent p ξ).1 w₀).im ^ 2) := by nlinarith
      exact div_pos hnum (sq_pos_of_pos (im_pos_of_otDomain p w₀))
    have hsum_real_pos : 0 < ∑ w : RealPlace K,
        (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w).re ^ 2 + ((fromOtTangent p ξ).1 w).im ^ 2) /
          ((p.1.1 w).im ^ 2) :=
      Finset.sum_pos' (fun w _ ↦ hreal_term_nonneg w) ⟨w₀, Finset.mem_univ w₀, hw₀_pos⟩
    have hreal_pos : 0 < Real.exp (-otLeePotential K p) *
        ((1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K,
            (2⁻¹ : ℝ) * (((fromOtTangent p ξ).1 w).re ^ 2 + ((fromOtTangent p ξ).1 w).im ^ 2) /
              ((p.1.1 w).im ^ 2) +
          (2⁻¹ : ℝ) * ((mvfderiv 𝓘(ℝ, otModelSpace K) (otLeePotential K) p ξ) ^ 2 +
            (mvfderiv 𝓘(ℝ, otModelSpace K) (otLeePotential K) p (J p ξ)) ^ 2)) :=
      mul_pos hexp_pos (add_pos_of_pos_of_nonneg (mul_pos ht_pos hsum_real_pos) hgrad_nonneg)
    have hcomp_nonneg : 0 ≤ ∑ v : ComplexPlace K,
        2 * (((fromOtTangent p ξ).2 v).re ^ 2 + ((fromOtTangent p ξ).2 v).im ^ 2) :=
      Finset.sum_nonneg fun v _ ↦ hcomp_term_nonneg v
    linarith

/-! ### LCK existence under equal complex moduli and `t = 1` corollary -/

/-- **Sufficiency of equal complex moduli for LCK existence on Oeljeklaus–Toma manifolds**
(Oeljeklaus–Toma 2005; Battisti in Dubickas 2014, Appendix Theorem A.1): if `0 < nrComplexPlaces K`
and every unit `u ∈ U` has constant modulus across all complex places of `K`, then
`otManifold σ hadm` admits a smooth locally conformally Kähler two-form. -/
theorem admitsLCK_of_equalComplexModuli {K : Type*} [Field K] [NumberField K]
    (ht : 0 < nrComplexPlaces K) (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (hmod : ∀ u ∈ U, ∀ v₁ v₂ : ComplexPlace K, ‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖) :
    ∃ τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otManifold σ hadm),
      τ.IsLocallyConformallyKahler (otModelSpace K) := by
  rw [TauCeti.SmoothTwoForm.exists_isLocallyConformallyKahler_quotient_iff_of_finrank_ge
    (two_le_finrank_complex_otModelSpace hadm.nrRealPlaces_pos ht)]
  obtain ⟨v₀⟩ := (nonempty_complexPlace_iff K).mpr ht
  let τ₀ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K) :=
    TauCeti.realIDelDelBar (otModelSpace K) (otKahlerPotential K)
  let f := otLeePotential K
  let τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K) :=
    TauCeti.SmoothForm.funSMulₗ f.exp τ₀
  have hLCK : τ.IsLocallyConformallyKahler (otModelSpace K) :=
    (TauCeti.SmoothTwoForm.isLocallyConformallyKahlerWith_exp_smul_of_isKahler
      (isKahler_realIDelDelBar_otKahlerPotential ht) f).isLocallyConformallyKahler
  refine ⟨τ, fun g ↦ ?_, hLCK⟩
  let Φ : otDomain K ≃ₘ⟮𝓘(ℂ, otModelSpace K), 𝓘(ℂ, otModelSpace K)⟯ otDomain K :=
    Diffeomorph.constSmul 𝓘(ℂ, otModelSpace K) ∞ g
  have hΦ_coe : (Φ : otDomain K → otDomain K) = (g • ·) :=
    funext fun p ↦ Diffeomorph.constSmul_apply g p
  have hΦ_diffeo : IsLocalDiffeomorph 𝓘(ℂ, otModelSpace K) 𝓘(ℂ, otModelSpace K) ∞ (g • ·) :=
    hΦ_coe ▸ Φ.isLocalDiffeomorph
  have hgR : ContMDiff 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K) ∞ (g • · : otDomain K → _) :=
    (hΦ_diffeo.restrictScalars ℝ).contMDiff
  let gMap : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, otModelSpace K), otDomain K⟯ :=
    ⟨(g • ·), hgR⟩
  set c_g : ℝ := ‖σ.emb v₀ ((g.unit.1 : (𝓞 K)ˣ) : K)‖ ^ 2
  have hc_g_exp : Real.exp (-(1 / (nrComplexPlaces K : ℝ)) *
      ∑ w : RealPlace K, Real.log (realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K))) = c_g :=
    exp_neg_inv_sum_log_realEmb_eq ht σ hadm g.unit.2 (hmod (g.unit.1 : (𝓞 K)ˣ) g.unit.2) v₀
  have hf_shift (p : otDomain K) :
      f (g • p) = f p + (1 / (nrComplexPlaces K : ℝ)) *
        ∑ w : RealPlace K, Real.log (realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K)) := by
    change (1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K, Real.log ((g • p).1.1 w).im =
      (1 / (nrComplexPlaces K : ℝ)) * ∑ w : RealPlace K, Real.log (p.1.1 w).im + _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((g • p).1.1 w).im =
        realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K) * (p.1.1 w).im := by
      rw [OTGroup.coe_smul_fst]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
    rw [him, Real.log_mul
      (realEmb_pos_of_isTotallyPositive
        (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive g.unit.2)) w).ne'
      (im_pos_of_otDomain p w).ne', add_comm]
  have hexp_comp : f.exp.comp gMap = ContMDiffMap.const c_g⁻¹ * f.exp := by
    ext p
    rw [ContMDiffMap.comp_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.exp_apply, ContMDiffMap.exp_apply]
    change Real.exp (f (g • p)) = c_g⁻¹ * Real.exp (f p)
    rw [hf_shift p, Real.exp_add, mul_comm (Real.exp (f p))]
    congr 1
    rw [← hc_g_exp, ← Real.exp_neg]
    ring_nf
  have hτ₀_pb : TauCeti.SmoothForm.mpullback (g • ·) hgR τ₀ = c_g • τ₀ := by
    change TauCeti.SmoothForm.mpullback (g • ·) hgR
      (TauCeti.realIDelDelBar (otModelSpace K) (otKahlerPotential K)) = _
    rw [mpullback_realIDelDelBar_of_isLocalDiffeomorph hΦ_diffeo (otKahlerPotential K)]
    let H : otDomain K → ℂ := fun p ↦
      ∑ v : ComplexPlace K, (2 : ℂ) * starRingEnd ℂ (σ.emb v (g.trans : K)) *
        σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K) * p.1.2 v +
      ∑ v : ComplexPlace K, ((‖σ.emb v (g.trans : K)‖ ^ 2 : ℝ) : ℂ)
    have hH_holo : ContMDiff 𝓘(ℂ, otModelSpace K) 𝓘(ℂ, ℂ) ∞ H := by
      have hcd : ContDiff ℂ ∞ (fun q : otModelSpace K ↦
          ∑ v : ComplexPlace K, (2 : ℂ) * starRingEnd ℂ (σ.emb v (g.trans : K)) *
            σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K) * q.2 v +
          ∑ v : ComplexPlace K, ((‖σ.emb v (g.trans : K)‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
      exact hcd.contMDiff.comp contMDiff_subtype_val
    let Hre : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun p ↦ (H p).re, Complex.reCLM.contDiff.contMDiff.comp (contMDiff_real_of_complex hH_holo)⟩
    have hpot_eq : (otKahlerPotential K).comp gMap = c_g • otKahlerPotential K + Hre := by
      ext p
      rw [ContMDiffMap.comp_apply, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, otKahlerPotential_apply, otKahlerPotential_apply]
      change Real.exp (-f (g • p)) +
          ∑ v : ComplexPlace K, (((g • p).1.2 v).re ^ 2 + ((g • p).1.2 v).im ^ 2) =
        c_g * (Real.exp (-f p) + ∑ v : ComplexPlace K, ((p.1.2 v).re ^ 2 + (p.1.2 v).im ^ 2)) +
          (H p).re
      have h1 : Real.exp (-f (g • p)) = c_g * Real.exp (-f p) := by
        rw [hf_shift p, neg_add_rev, Real.exp_add]
        have hneg : -(1 / (nrComplexPlaces K : ℝ) *
            ∑ w : RealPlace K, Real.log (realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K))) =
            -(1 / (nrComplexPlaces K : ℝ)) *
              ∑ w : RealPlace K, Real.log (realEmb w ((g.unit.1 : (𝓞 K)ˣ) : K)) := by ring
        rw [hneg, hc_g_exp]
      have h2 : ∑ v : ComplexPlace K, (((g • p).1.2 v).re ^ 2 + ((g • p).1.2 v).im ^ 2) =
          c_g * ∑ v : ComplexPlace K, ((p.1.2 v).re ^ 2 + (p.1.2 v).im ^ 2) + (H p).re := by
        simp only [H, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hmod_v : ‖σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K)‖ ^ 2 = c_g := by
          rw [hmod (g.unit.1 : (𝓞 K)ˣ) g.unit.2 v v₀]
        have hnorm_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [OTGroup.coe_smul_snd, hnorm_sq, hnorm_sq, ← hmod_v]
        set α : ℂ := σ.emb v ((g.unit.1 : (𝓞 K)ˣ) : K)
        set β : ℂ := σ.emb v (g.trans : K)
        set ζ : ℂ := p.1.2 v
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [h1, h2]
      ring
    change TauCeti.realIDelDelBar (otModelSpace K) ((otKahlerPotential K).comp gMap) = c_g • τ₀
    rw [hpot_eq, map_add, map_smul, realIDelDelBar_re_holomorphic_eq_zero hH_holo, add_zero]
  change TauCeti.SmoothForm.mpullback (g • ·) hgR (TauCeti.SmoothForm.funSMulₗ f.exp τ₀) =
    TauCeti.SmoothForm.funSMulₗ f.exp τ₀
  rw [TauCeti.SmoothForm.mpullback_funSMulₗ (g • ·) hgR f.exp τ₀,
    show f.exp.comp ⟨(g • ·), hgR⟩ = f.exp.comp gMap from rfl, hexp_comp, hτ₀_pb, map_smul,
    TauCeti.SmoothForm.funSMulₗ_mul_left]
  have hc_pos : c_g ≠ 0 := by
    change ‖σ.emb v₀ ((g.unit.1 : (𝓞 K)ˣ) : K)‖ ^ 2 ≠ 0
    rw [σ.norm_emb_apply]
    exact (sq_pos_of_pos (Units.pos_at_place g.unit.1 v₀.place)).ne'
  have hconst_smul (c : ℝ) (η : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K)) :
      TauCeti.SmoothForm.funSMulₗ (ContMDiffMap.const c) η = c • η := by
    ext x u
    simp only [TauCeti.SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      TauCeti.SmoothForm.smul_toRoughForm, Pi.smul_apply]
    rfl
  rw [hconst_smul, smul_comm, inv_smul_smul₀ hc_pos]

/-- **Oeljeklaus–Toma (2005), Proposition 2.3**: every Oeljeklaus–Toma manifold attached to a
number field with `nrComplexPlaces K = 1` admits a smooth locally conformally Kähler two-form. -/
theorem admitsLCK_of_nrComplexPlaces_eq_one {K : Type*} [Field K] [NumberField K]
    (ht : nrComplexPlaces K = 1) (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    ∃ τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otManifold σ hadm),
      τ.IsLocallyConformallyKahler (otModelSpace K) := by
  have hsub : Subsingleton (ComplexPlace K) := by
    rw [← Fintype.card_le_one_iff_subsingleton, card_complexPlace, ht]
  exact admitsLCK_of_equalComplexModuli (by omega) σ hadm fun _ _ v₁ v₂ ↦ by
    rw [Subsingleton.elim v₁ v₂]

/-- **Concrete LCK surface witness on the cubic field of discriminant `-23`**: the Oeljeklaus–Toma
compact complex surface associated to `X³ - X² + 1` admits a smooth LCK two-form. -/
theorem exists_lck_otManifold_cubic23 {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ (U : Subgroup (𝓞 K)ˣ) (hadm : IsAdmissibleSubgroup U)
      (τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K)
        (otManifold (defaultComplexEmbeddingChoice K) hadm)),
      τ.IsLocallyConformallyKahler (otModelSpace K) := by
  have hs : nrRealPlaces K = 1 := TauCeti.NumberField.Cubic23.nrRealPlaces_eq_one hmin hgen
  have ht : nrComplexPlaces K = 1 := TauCeti.NumberField.Cubic23.nrComplexPlaces_eq_one hmin hgen
  obtain ⟨U, hadm⟩ := exists_isAdmissibleSubgroup (K := K) (by omega) (by omega)
  obtain ⟨τ, hτ⟩ := admitsLCK_of_nrComplexPlaces_eq_one ht (defaultComplexEmbeddingChoice K) hadm
  exact ⟨U, hadm, τ, hτ⟩

end OeljeklausToma
