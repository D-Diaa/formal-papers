module

public import PaperLib.Analysis.Spectral.SpectralMultiplicity
public import Mathlib.Analysis.CStarAlgebra.Fuglede
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Unconditional `L²` Spectral Multiplicity and Joint Diagonalization of Commuting Normal Families

Extends `PaperLib.Analysis.Spectral.SpectralMultiplicity` in two paper-independent directions,
removing both the separability assumption on the Hilbert space and the single-operator restriction:

1. **Arbitrary-index `Sigma` Hilbert direct-sum `L²` equivalence** (`MeasureTheory.lpSigmaEquiv`):
   for any index type `I` (possibly uncountable) and any family of measures `μ : I → Measure X` on
   a measurable space `X`, `lp (fun i : I ↦ Lp ℂ 2 (μ i)) 2` is canonically unitarily equivalent
   to `Lp ℂ 2 (Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i))` on `Σ _ : I, X`
   equipped with the coproduct measurable space.
2. **Zorn cyclic decomposition for projection-valued measures on arbitrary Hilbert spaces**
   (`TauCeti.ProjValMeasure.exists_unitaryEquiv_sigmaLp`): every projection-valued measure
   `P : TauCeti.ProjValMeasure X H` on an arbitrary complex Hilbert space `H` admits a maximal
   pairwise-orthogonal family of cyclic subspaces spanning `H` densely, inducing a unitary
   equivalence `U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν` on a `Sigma` space intertwining every bounded Borel spectral
   integral `P.integral g` with `MeasureTheory.Lp.multiplicationOperator`.
3. **Joint multiplication-operator spectral theorem for commuting normal and self-adjoint families**
   (`ContinuousLinearMap.exists_unitaryEquiv_commuting_isStarNormal_multiplicationOperator`,
   `ContinuousLinearMap.exists_unitaryEquiv_commuting_isSelfAdjoint_multiplicationOperator`): via
   Fuglede's commutativity theorem (`CStarAlgebra.isMulCommutative_adjoin`), Gelfand duality on the
   generated commutative `C⋆`-subalgebra (`gelfandStarTransform`), and Riesz–Markov–Kakutani PVM
   construction (`TauCeti.ProjValMeasure.ofRepresentation`), any pairwise-commuting family
   `T : ι → (H →L[ℂ] H)` of normal (resp. self-adjoint) bounded operators on an arbitrary complex
   Hilbert space `H` is simultaneously unitarily equivalent to bounded complex (resp. real)
   multiplication operators on a single `L²(Ω, ν)` space.

## Main declarations

* `MeasureTheory.ae_sum_map_sigmaMk_iff`, `MeasureTheory.lpSigmaEquiv`,
  `MeasureTheory.coeFn_lpSigmaEquiv`.
* `TauCeti.ProjValMeasure.exists_maximal_ortho_cyclicSubspaces`,
  `TauCeti.ProjValMeasure.exists_unitaryEquiv_sigmaLp`.
* `ContinuousLinearMap.exists_unitaryEquiv_commuting_isStarNormal_multiplicationOperator`,
  `ContinuousLinearMap.exists_unitaryEquiv_commuting_isSelfAdjoint_multiplicationOperator`,
  `ContinuousLinearMap.exists_unitaryEquiv_isStarNormal_multiplicationOperator`,
  `ContinuousLinearMap.exists_unitaryEquiv_isSelfAdjoint_multiplicationOperator`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology PaperLib.SpectralMultiplicity
open scoped InnerProductSpace ENNReal NNReal CStarAlgebra IsMulCommutative

/-! ### 1. Arbitrary-Index `Sigma` Direct-Sum `L²` Equivalence -/

namespace MeasureTheory

section SigmaLp

variable {I X : Type*} [MeasurableSpace X]

private lemma measurable_sigmaMk_const (i : I) :
    Measurable (@Sigma.mk I (fun _ ↦ X) i) :=
  Measurable.of_le_map (iInf_le (fun j : I ↦ MeasurableSpace.map
    (@Sigma.mk I (fun _ ↦ X) j) ‹MeasurableSpace X›) i)

private lemma measurableSet_sigma_const_iff {s : Set (Σ _ : I, X)} :
    MeasurableSet s ↔ ∀ i : I, MeasurableSet ((@Sigma.mk I (fun _ ↦ X) i) ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

private lemma measurable_from_sigma_const {γ : Type*} [MeasurableSpace γ]
    {f : (Σ _ : I, X) → γ} (hf : ∀ i : I, Measurable (fun x : X ↦ f ⟨i, x⟩)) :
    Measurable f :=
  Measurable.of_comap_le <|
    le_iInf fun i ↦ MeasurableSpace.comap_le_iff_le_map.2 (hf i)

/-- On `Σ _ : I, X` with the coproduct measurable space, a property holds almost everywhere with
respect to `Measure.sum (fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i))` if and only if for
every `i : I` its fiber at `i` holds `μ i`-almost everywhere on `X`. -/
theorem ae_sum_map_sigmaMk_iff (μ : I → Measure X) {p : (Σ _ : I, X) → Prop} :
    (∀ᵐ z ∂Measure.sum (fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)), p z) ↔
      ∀ i : I, ∀ᵐ x ∂μ i, p ⟨i, x⟩ := by
  set ν : Measure (Σ _ : I, X) := Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)
  constructor
  · intro hν i
    rw [ae_iff] at hν ⊢
    obtain ⟨M, hsub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hν
    have hpre_sub : {x : X | ¬ p ⟨i, x⟩} ⊆ (@Sigma.mk I (fun _ ↦ X) i) ⁻¹' M :=
      fun x hx ↦ hsub (show ¬ p (⟨i, x⟩ : Σ _ : I, X) from hx)
    have hmap_zero : ((μ i).map (@Sigma.mk I (fun _ ↦ X) i)) M = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.le_sum
        (fun j : I ↦ (μ j).map (@Sigma.mk I (fun _ ↦ X) j)) i M).trans hM_zero.le)
    rw [Measure.map_apply (measurable_sigmaMk_const i) hM_meas] at hmap_zero
    exact measure_mono_null hpre_sub hmap_zero
  · intro hi
    rw [ae_iff]
    have hex : ∀ i : I, ∃ N : Set X,
        {x : X | ¬ p ⟨i, x⟩} ⊆ N ∧ MeasurableSet N ∧ μ i N = 0 := fun i ↦
      exists_measurable_superset_of_null (ae_iff.mp (hi i))
    choose N hN_sub hN_meas hN_zero using hex
    let S : Set (Σ _ : I, X) := {z | z.2 ∈ N z.1}
    have hS_meas : MeasurableSet S := by
      rw [measurableSet_sigma_const_iff]
      intro i
      exact hN_meas i
    have hsub : {z : Σ _ : I, X | ¬ p z} ⊆ S := fun ⟨i, x⟩ hx ↦ hN_sub i hx
    have hS_zero : ν S = 0 := by
      rw [Measure.sum_apply _ hS_meas]
      have hterm : ∀ i : I, ((μ i).map (@Sigma.mk I (fun _ ↦ X) i)) S = 0 := fun i ↦ by
        rw [Measure.map_apply (measurable_sigmaMk_const i) hS_meas]
        exact hN_zero i
      simp [hterm]
    exact measure_mono_null hsub hS_zero

private lemma lintegral_ofReal_norm_sq_lp_sigma {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (g : Lp ℂ 2 ν) :
    ∫⁻ a, ENNReal.ofReal (‖(g : α → ℂ) a‖ ^ 2) ∂ν = ENNReal.ofReal (‖g‖ ^ 2) := by
  have hnorm_sq : ‖g‖ ^ 2 = ∫ a, ‖(g : α → ℂ) a‖ ^ 2 ∂ν := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    calc ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
      _ = ∫ a, ⟪(g : α → ℂ) a, (g : α → ℂ) a⟫_ℂ ∂ν := L2.inner_def g g
      _ = ∫ a, ((‖(g : α → ℂ) a‖ ^ 2 : ℝ) : ℂ) ∂ν := by
          congr 1; ext a; simp [inner_self_eq_norm_sq_to_K]
  rw [hnorm_sq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).norm.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma memLp_two_of_lintegral_ofReal_sq_lt_top_sigma {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {h : α → ℂ} (hmeas : AEStronglyMeasurable h ν)
    (hlt : ∫⁻ a, ENNReal.ofReal (‖h a‖ ^ 2) ∂ν < ∞) :
    MemLp h 2 ν := by
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨hmeas.norm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt (lintegral_congr fun a ↦ ?_) hlt
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]

private lemma measurable_sigma_eval_lp (μ : I → Measure X)
    (u : ∀ i : I, Lp ℂ 2 (μ i)) :
    Measurable (fun z : Σ _ : I, X ↦ (u z.1 : X → ℂ) z.2) :=
  measurable_from_sigma_const fun i ↦ (Lp.stronglyMeasurable (u i)).measurable

private lemma memLp_sigma_of_lp (μ : I → Measure X)
    (u : lp (fun i : I ↦ Lp ℂ 2 (μ i)) 2) :
    MemLp (fun z : Σ _ : I, X ↦ (u z.1 : X → ℂ) z.2) 2
      (Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)) := by
  have hmeas : Measurable (fun z : Σ _ : I, X ↦ (u z.1 : X → ℂ) z.2) :=
    measurable_sigma_eval_lp μ u
  have hsum : Summable fun i : I ↦ ‖u i‖ ^ 2 := by
    simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine memLp_two_of_lintegral_ofReal_sq_lt_top_sigma hmeas.aestronglyMeasurable ?_
  rw [lintegral_sum_measure]
  have hterm (i : I) :
      (∫⁻ z, ENNReal.ofReal (‖(u z.1 : X → ℂ) z.2‖ ^ 2)
        ∂((μ i).map (@Sigma.mk I (fun _ ↦ X) i))) = ENNReal.ofReal (‖u i‖ ^ 2) := by
    rw [lintegral_map ((hmeas.norm.pow_const 2).ennreal_ofReal) (measurable_sigmaMk_const i)]
    exact lintegral_ofReal_norm_sq_lp_sigma (u i)
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  exact ENNReal.ofReal_lt_top

private def lpSigmaIsometry (μ : I → Measure X) :
    lp (fun i : I ↦ Lp ℂ 2 (μ i)) 2 →ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)) where
  toFun u := (memLp_sigma_of_lp μ u).toLp (fun z ↦ (u z.1 : X → ℂ) z.2)
  map_add' u v := Lp.ext <| by
    refine (memLp_sigma_of_lp μ (u + v)).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_
      (Lp.coeFn_add ((memLp_sigma_of_lp μ u).toLp _) ((memLp_sigma_of_lp μ v).toLp _)).symm
    refine (ae_sum_map_sigmaMk_iff μ).mpr fun i ↦ ?_
    have hu := ((ae_sum_map_sigmaMk_iff μ).mp (memLp_sigma_of_lp μ u).coeFn_toLp) i
    have hv := ((ae_sum_map_sigmaMk_iff μ).mp (memLp_sigma_of_lp μ v).coeFn_toLp) i
    filter_upwards [hu, hv, Lp.coeFn_add (u i) (v i)] with x hux hvx hadd
    change ((u + v) i : X → ℂ) x =
      (⇑((memLp_sigma_of_lp μ u).toLp _) + ⇑((memLp_sigma_of_lp μ v).toLp _)) ⟨i, x⟩
    rw [lp.coeFn_add, Pi.add_apply, hadd, Pi.add_apply, Pi.add_apply, hux, hvx]
  map_smul' c u := Lp.ext <| by
    refine (memLp_sigma_of_lp μ (c • u)).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul c ((memLp_sigma_of_lp μ u).toLp _)).symm
    refine (ae_sum_map_sigmaMk_iff μ).mpr fun i ↦ ?_
    have hu := ((ae_sum_map_sigmaMk_iff μ).mp (memLp_sigma_of_lp μ u).coeFn_toLp) i
    filter_upwards [hu, Lp.coeFn_smul c (u i)] with x hux hsmul
    change ((c • u) i : X → ℂ) x = (c • ⇑((memLp_sigma_of_lp μ u).toLp _)) ⟨i, x⟩
    rw [lp.coeFn_smul, Pi.smul_apply, hsmul, Pi.smul_apply, Pi.smul_apply, hux]
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hmeas : Measurable (fun z : Σ _ : I, X ↦ (u z.1 : X → ℂ) z.2) :=
      measurable_sigma_eval_lp μ u
    have hsum : Summable fun i : I ↦ ‖u i‖ ^ 2 := by
      simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hnorm_u : ‖u‖ ^ 2 = ∑' i : I, ‖u i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
      simpa using h
    have hlint : ∫⁻ z, ENNReal.ofReal (‖((memLp_sigma_of_lp μ u).toLp _ : (Σ _ : I, X) → ℂ) z‖ ^ 2)
        ∂(Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)) =
          ENNReal.ofReal (‖u‖ ^ 2) := by
      have hcongr :
          ∫⁻ z, ENNReal.ofReal (‖((memLp_sigma_of_lp μ u).toLp _ : (Σ _ : I, X) → ℂ) z‖ ^ 2)
            ∂(Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)) =
          ∫⁻ z, ENNReal.ofReal (‖(u z.1 : X → ℂ) z.2‖ ^ 2)
            ∂(Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_sigma_of_lp μ u).coeFn_toLp] with z hz
        rw [hz]
      rw [hcongr, lintegral_sum_measure]
      have hterm (i : I) :
          (∫⁻ z, ENNReal.ofReal (‖(u z.1 : X → ℂ) z.2‖ ^ 2)
            ∂((μ i).map (@Sigma.mk I (fun _ ↦ X) i))) = ENNReal.ofReal (‖u i‖ ^ 2) := by
        rw [lintegral_map ((hmeas.norm.pow_const 2).ennreal_ofReal) (measurable_sigmaMk_const i)]
        exact lintegral_ofReal_norm_sq_lp_sigma (u i)
      rw [tsum_congr hterm, hnorm_u, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
    rw [lintegral_ofReal_norm_sq_lp_sigma] at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hlint

/-- Canonical unitary equivalence between the `ℓ²` Hilbert direct sum
`lp (fun i : I ↦ Lp ℂ 2 (μ i)) 2` and
`Lp ℂ 2 (Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i))`
for an arbitrary (possibly uncountable) index type `I`. -/
def lpSigmaEquiv (μ : I → Measure X) :
    lp (fun i : I ↦ Lp ℂ 2 (μ i)) 2 ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)) :=
  LinearIsometryEquiv.ofSurjective (lpSigmaIsometry μ) fun F ↦ by
    have hF_meas : Measurable (F : (Σ _ : I, X) → ℂ) :=
      (Lp.stronglyMeasurable F).measurable
    have htot :
        (∑' i : I, ∫⁻ x, ENNReal.ofReal (‖(F : (Σ _ : I, X) → ℂ) ⟨i, x⟩‖ ^ 2) ∂μ i) < ∞ := by
      have hterm (i : I) :
          ∫⁻ x, ENNReal.ofReal (‖(F : (Σ _ : I, X) → ℂ) ⟨i, x⟩‖ ^ 2) ∂μ i =
          ∫⁻ z, ENNReal.ofReal (‖(F : (Σ _ : I, X) → ℂ) z‖ ^ 2)
            ∂((μ i).map (@Sigma.mk I (fun _ ↦ X) i)) :=
        (lintegral_map ((hF_meas.norm.pow_const 2).ennreal_ofReal)
          (measurable_sigmaMk_const i)).symm
      simp_rw [hterm, ← lintegral_sum_measure, lintegral_ofReal_norm_sq_lp_sigma F]
      exact ENNReal.ofReal_lt_top
    have hslice (i : I) : MemLp (fun x : X ↦ (F : (Σ _ : I, X) → ℂ) ⟨i, x⟩) 2 (μ i) :=
      memLp_two_of_lintegral_ofReal_sq_lt_top_sigma
        (hF_meas.comp (measurable_sigmaMk_const i)).aestronglyMeasurable
        ((_root_.le_tsum (fun j : I ↦
          ∫⁻ x, ENNReal.ofReal (‖(F : (Σ _ : I, X) → ℂ) ⟨j, x⟩‖ ^ 2) ∂μ j) i).trans_lt htot)
    let u_fn : ∀ i : I, Lp ℂ 2 (μ i) := fun i ↦
      (hslice i).toLp (fun x ↦ (F : (Σ _ : I, X) → ℂ) ⟨i, x⟩)
    have hu_mem : Memℓp u_fn 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hterm (i : I) : ENNReal.ofReal (‖u_fn i‖ ^ 2) =
          ∫⁻ x, ENNReal.ofReal (‖(F : (Σ _ : I, X) → ℂ) ⟨i, x⟩‖ ^ 2) ∂μ i := by
        rw [← lintegral_ofReal_norm_sq_lp_sigma (u_fn i)]
        refine lintegral_congr_ae ?_
        filter_upwards [(hslice i).coeFn_toLp] with x hx
        rw [hx]
      exact (ENNReal.summable_toReal htot.ne).congr fun i ↦ by
        rw [← hterm i, ENNReal.toReal_ofReal (sq_nonneg _)]
    refine ⟨⟨u_fn, hu_mem⟩, Lp.ext ?_⟩
    exact (memLp_sigma_of_lp μ ⟨u_fn, hu_mem⟩).coeFn_toLp.trans
      ((ae_sum_map_sigmaMk_iff μ).mpr fun i ↦ (hslice i).coeFn_toLp)

/-- Almost-everywhere evaluation of `lpSigmaEquiv μ u` on `Σ _ : I, X`. -/
theorem coeFn_lpSigmaEquiv (μ : I → Measure X) (u : lp (fun i : I ↦ Lp ℂ 2 (μ i)) 2) :
    ⇑(lpSigmaEquiv μ u) =ᵐ[Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)]
      fun z ↦ (u z.1 : X → ℂ) z.2 :=
  (memLp_sigma_of_lp μ u).coeFn_toLp

end SigmaLp

end MeasureTheory

/-! ### 2. Zorn Cyclic Decomposition for PVMs on Arbitrary Complex Hilbert Spaces -/

namespace TauCeti.ProjValMeasure

section GeneralMultiplicity

universe u v
variable {X : Type v} {H : Type u} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Zorn decomposition of a projection-valued measure**: on an arbitrary complex Hilbert space
`H`, there exists a subset `S ⊆ H` of nonzero generators whose `P`-cyclic subspaces are pairwise
orthogonal and have dense linear span `(⨆ x : S, cyclicSubspace P x.1).topologicalClosure = ⊤`. -/
theorem exists_maximal_ortho_cyclicSubspaces (P : ProjValMeasure X H) :
    ∃ S : Set H, (∀ x ∈ S, x ≠ 0) ∧
      S.Pairwise (fun x y ↦ cyclicSubspace P x ⟂ cyclicSubspace P y) ∧
      (⨆ x : S, cyclicSubspace P x.1).topologicalClosure = ⊤ := by
  let 𝓢 : Set (Set H) :=
    {S | (∀ x ∈ S, x ≠ 0) ∧ S.Pairwise (fun x y ↦ cyclicSubspace P x ⟂ cyclicSubspace P y)}
  have hchain : ∀ c ⊆ 𝓢, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝓢, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro x ⟨s, hsc, hxs⟩
      exact (hc hsc).1 x hxs
    · rintro x ⟨sx, hsx, hxx⟩ y ⟨sy, hsy, hyy⟩ hxy
      rcases hch.total hsx hsy with hle | hle
      · exact (hc hsy).2 (hle hxx) hyy hxy
      · exact (hc hsx).2 hxx (hle hyy) hxy
  obtain ⟨S, hS_max⟩ := zorn_subset 𝓢 hchain
  have hS_mem : S ∈ 𝓢 := hS_max.prop
  refine ⟨S, hS_mem.1, hS_mem.2, ?_⟩
  let M : Submodule ℂ H := (⨆ x : S, cyclicSubspace P x.1).topologicalClosure
  change M = ⊤
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  by_contra hne_top
  have horth_ne : Mᗮ ≠ ⊥ := by
    intro hbot
    apply hne_top
    rw [← M.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
  obtain ⟨ξ, hξ_mem, hξ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hM_inv : ∀ (B : Set X) (hB : MeasurableSet B) ⦃w : H⦄, w ∈ M → P.proj B hB w ∈ M := by
    intro B hB
    have hsub : ((⨆ x : S, cyclicSubspace P x.1 : Submodule ℂ H) : Set H) ⊆
        (P.proj B hB) ⁻¹' (M : Set H) := by
      intro w hw
      refine Submodule.iSup_induction (fun x : S ↦ cyclicSubspace P x.1)
        (motive := fun w ↦ P.proj B hB w ∈ M) hw ?_ ?_ ?_
      · intro x u hu
        exact Submodule.le_topologicalClosure _
          (le_iSup (fun y : S ↦ cyclicSubspace P y.1) x (proj_mem_cyclicSubspace P x.1 hB hu))
      · simp
      · intro u v hu hv
        rw [map_add]
        exact M.add_mem hu hv
    exact closure_minimal hsub (hM_closed.preimage (P.proj B hB).continuous)
  have hξ_ortho_M : cyclicSubspace P ξ ⟂ M :=
    cyclicSubspace_isOrtho_of_mem_orthogonal P hM_inv hξ_mem
  have hξ_notMem : ξ ∉ S := by
    intro hξS
    have hξM : ξ ∈ M := Submodule.le_topologicalClosure _
      (le_iSup (fun y : S ↦ cyclicSubspace P y.1) ⟨ξ, hξS⟩ (self_mem_cyclicSubspace P ξ))
    exact hξ_ne (inner_self_eq_zero.mp (hξ_mem ξ hξM))
  have hins_mem : insert ξ S ∈ 𝓢 := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hxS
      · exact hξ_ne
      · exact hS_mem.1 x hxS
    · intro x hx y hy hxy
      rcases mem_insert_iff.mp hx with rfl | hxS
      · rcases mem_insert_iff.mp hy with rfl | hyS
        · exact absurd rfl hxy
        · have hyM : cyclicSubspace P y ≤ M :=
            (le_iSup (fun z : S ↦ cyclicSubspace P z.1) ⟨y, hyS⟩).trans
              (Submodule.le_topologicalClosure _)
          exact hξ_ortho_M.mono_right hyM
      · rcases mem_insert_iff.mp hy with rfl | hyS
        · have hxM : cyclicSubspace P x ≤ M :=
            (le_iSup (fun z : S ↦ cyclicSubspace P z.1) ⟨x, hxS⟩).trans
              (Submodule.le_topologicalClosure _)
          exact (hξ_ortho_M.mono_right hxM).symm
        · exact hS_mem.2 hxS hyS hxy
  have hsub_eq : insert ξ S ⊆ S := hS_max.le_of_ge hins_mem (subset_insert ξ S)
  exact hξ_notMem (hsub_eq (mem_insert ξ S))

/-- **Unconditional `L²` spectral representation of a projection-valued measure**: for any
`P : ProjValMeasure X H` on an arbitrary complex Hilbert space `H`, there exist an index type `I`,
finite measures `μ : I → Measure X`, and a unitary equivalence
`U : H ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i))` such that for
every bounded Borel symbol `g : BoundedBorelFunction X` and `ψ : H`,
`U (P.integral g ψ) =ᵐ[...] fun z ↦ g z.2 * U ψ z`. -/
theorem exists_unitaryEquiv_sigmaLp (P : ProjValMeasure X H) :
    ∃ (I : Type u) (μ : I → Measure X) (_ : ∀ i, IsFiniteMeasure (μ i))
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2
        (Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i))),
      ∀ (g : BoundedBorelFunction X) (ψ : H),
        U (P.integral g ψ) =ᵐ[Measure.sum fun i : I ↦ (μ i).map (@Sigma.mk I (fun _ ↦ X) i)]
          fun z ↦ g z.2 * U ψ z := by
  obtain ⟨S, _, hpair, hspan⟩ := P.exists_maximal_ortho_cyclicSubspaces
  have hortho : OrthogonalFamily ℂ (fun x : S ↦ Lp ℂ 2 (P.diag x.1))
      (fun x : S ↦ cyclicIsometry P x.1) := by
    intro x y hxy u v
    have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    exact (hpair x.2 y.2 hxy_val).inner_eq
      (cyclicIsometry_mem_cyclicSubspace P x.1 u)
      (cyclicIsometry_mem_cyclicSubspace P y.1 v)
  have hHilb : IsHilbertSum ℂ (fun x : S ↦ Lp ℂ 2 (P.diag x.1))
      (fun x : S ↦ cyclicIsometry P x.1) := by
    refine IsHilbertSum.mk hortho ?_
    simp_rw [range_cyclicIsometry]
    exact hspan.symm.le
  let E₁ := hHilb.linearIsometryEquiv
  let U := E₁.trans (MeasureTheory.lpSigmaEquiv (fun x : S ↦ P.diag x.1))
  refine ⟨↥S, fun x : S ↦ P.diag x.1, fun x ↦ P.diag_finite x.1, U, fun g ψ ↦ ?_⟩
  set u := E₁ ψ
  have hu_sum : HasSum (fun x : S ↦ cyclicIsometry P x.1 (u x)) ψ := by
    simpa [E₁, u] using hHilb.hasSum_linearIsometryEquiv_symm u
  let v_fn : ∀ x : S, Lp ℂ 2 (P.diag x.1) :=
    fun x ↦ (mulIndicator (P.diag x.1)).integral g (u x)
  have hv_mem : Memℓp v_fn 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hu_summ : Summable fun x : S ↦ ‖u x‖ ^ 2 := by
      have h := (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_) (hu_summ.mul_left (‖g‖ ^ 2))
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖v_fn x‖
        ≤ ‖(mulIndicator (P.diag x.1)).integral g‖ * ‖u x‖ :=
          ((mulIndicator _).integral g).le_opNorm (u x)
      _ ≤ ‖g‖ * ‖u x‖ := mul_le_mul_of_nonneg_right
          ((mulIndicator _).norm_integral_le (norm_nonneg g) g.norm_coe_le_norm) (norm_nonneg _)
  let v : lp (fun x : S ↦ Lp ℂ 2 (P.diag x.1)) 2 := ⟨v_fn, hv_mem⟩
  have hv_sum : HasSum (fun x : S ↦ cyclicIsometry P x.1 (v x)) (P.integral g ψ) := by
    refine (hu_sum.mapL (P.integral g)).congr_fun fun x ↦ ?_
    exact (integral_cyclicIsometry_apply P x.1 g (u x)).symm
  have hE₁_eq : E₁ (P.integral g ψ) = v := by
    apply E₁.symm.injective
    rw [E₁.symm_apply_apply]
    exact hv_sum.unique (hHilb.hasSum_linearIsometryEquiv_symm v)
  change ⇑(MeasureTheory.lpSigmaEquiv _ (E₁ (P.integral g ψ))) =ᵐ[_]
    fun z ↦ g z.2 * ⇑(MeasureTheory.lpSigmaEquiv _ u) z
  rw [hE₁_eq]
  have hv_coe := MeasureTheory.coeFn_lpSigmaEquiv (fun x : S ↦ P.diag x.1) v
  have hu_coe := MeasureTheory.coeFn_lpSigmaEquiv (fun x : S ↦ P.diag x.1) u
  refine hv_coe.trans ?_
  refine Filter.EventuallyEq.trans ?_
    (hu_coe.symm.mono fun z hz ↦ congrArg (fun w ↦ g z.2 * w) hz)
  exact (MeasureTheory.ae_sum_map_sigmaMk_iff (fun x : S ↦ P.diag x.1)).mpr fun x ↦
    coeFn_mulIndicator_integral (P.diag x.1) g (u x)

end GeneralMultiplicity

end TauCeti.ProjValMeasure

/-! ### 3. Joint Multiplication-Operator Diagonalization for Commuting Normal Families -/

namespace ContinuousLinearMap

section CommutingNormalDiagonalization

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_sigma_of_commStarSubalgebra_aux
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) [IsMulCommutative A]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    (G : A ≃⋆ₐ[ℂ] C(K, ℂ)) :
    ∃ (I : Type u) (μ : I → Measure K)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.sum fun k : I ↦ (μ k).map (@Sigma.mk I (fun _ ↦ K) k))),
      (∀ a : A, Measurable (fun z : Σ _ : I, K ↦ G a z.2)) ∧
      ∀ (a : A) (ψ : H),
        U ((a : H →L[ℂ] H) ψ) =ᵐ[Measure.sum fun k : I ↦ (μ k).map (@Sigma.mk I (fun _ ↦ K) k)]
          fun z ↦ G a z.2 * U ψ z := by
  let π : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := A.subtype.comp G.symm.toStarAlgHom
  let P : TauCeti.ProjValMeasure K H := TauCeti.ProjValMeasure.ofRepresentation π
  obtain ⟨I, μ, _, U, hU_int⟩ := P.exists_unitaryEquiv_sigmaLp
  refine ⟨I, μ, U, fun a ↦ ?_, fun a ψ ↦ ?_⟩
  · exact Measurable.of_comap_le <| le_iInf fun _ ↦
      MeasurableSpace.comap_le_iff_le_map.2 (G a).continuous.measurable
  · have hPa : P.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (G a)) =
        (a : H →L[ℂ] H) := by
      rw [TauCeti.ProjValMeasure.integral_ofRepresentation_ofContinuousMap]
      simp [π]
    rw [← hPa]
    filter_upwards [hU_int (TauCeti.BoundedBorelFunction.ofContinuousMap (G a)) ψ] with z hz
    rwa [TauCeti.BoundedBorelFunction.ofContinuousMap_apply] at hz

private lemma exists_sigma_of_commStarSubalgebra
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))] [IsMulCommutative A] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
      (Φ : A →⋆ₐ[ℂ] (Ω → ℂ)),
      (∀ a : A, Measurable (Φ a)) ∧
      (∀ a : A, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Ω, ‖Φ a z‖ ≤ M) ∧
      (∀ (a : A) (ψ : H), U ((a : H →L[ℂ] H) ψ) =ᵐ[ν] fun z ↦ Φ a z * U ψ z) := by
  let K := ↥(WeakDual.characterSpace ℂ A)
  let G : A ≃⋆ₐ[ℂ] C(K, ℂ) := gelfandStarTransform A
  let mK : MeasurableSpace K := borel K
  obtain ⟨I, μ, U, hG_meas, hU_ae⟩ :=
    @exists_sigma_of_commStarSubalgebra_aux H _ _ _ A _ K _ _ _ mK ⟨rfl⟩ G
  let mΩ : MeasurableSpace (Σ _ : I, K) :=
    @Sigma.instMeasurableSpace I (fun _ ↦ K) (fun _ ↦ mK)
  let ν : @Measure (Σ _ : I, K) mΩ :=
    @Measure.sum (Σ _ : I, K) I mΩ fun k : I ↦
      @Measure.map K (Σ _ : I, K) mK mΩ (@Sigma.mk I (fun _ ↦ K) k) (μ k)
  let Φ : A →⋆ₐ[ℂ] ((Σ _ : I, K) → ℂ) :=
    { toFun := fun a z ↦ G a z.2
      map_one' := by ext z; exact congrArg (fun c : C(K, ℂ) ↦ c z.2) (map_one G)
      map_mul' := fun a b ↦ by ext z; exact congrArg (fun c : C(K, ℂ) ↦ c z.2) (map_mul G a b)
      map_zero' := by ext z; exact congrArg (fun c : C(K, ℂ) ↦ c z.2) (map_zero G)
      map_add' := fun a b ↦ by ext z; exact congrArg (fun c : C(K, ℂ) ↦ c z.2) (map_add G a b)
      commutes' := fun r ↦ by
        ext z
        exact congrArg (fun c : C(K, ℂ) ↦ c z.2) (AlgEquivClass.commutes G r)
      map_star' := fun a ↦ by ext z; exact congrArg (fun c : C(K, ℂ) ↦ c z.2) (map_star G a) }
  refine ⟨Σ _ : I, K, mΩ, ν, U, Φ, fun a ↦ hG_meas a, fun a ↦ ?_, fun a ψ ↦ hU_ae a ψ⟩
  exact ⟨‖G a‖, norm_nonneg (G a), fun z ↦ ContinuousMap.norm_coe_le_norm (G a) z.2⟩

/-- **Joint multiplication-operator spectral theorem for commuting normal operators**: for any
family `T : ι → (H →L[ℂ] H)` of pairwise-commuting normal bounded operators on an arbitrary complex
Hilbert space `H`, there exist a measurable space `(Ω, mΩ)`, a measure `ν : Measure Ω`, bounded
measurable symbols `f : ι → Ω → ℂ` (defining `f_∞ i : Lp ℂ ∞ ν`), and a unitary equivalence
`U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν` such that for every `i : ι`:
`T i = U.symm.toLinearIsometry.toContinuousLinearMap ∘L MeasureTheory.Lp.multiplicationOperator
  (f_∞ i) ∘L U.toLinearIsometry.toContinuousLinearMap`
and `∀ ψ : H, U (T i ψ) =ᵐ[ν] fun z ↦ f i z * U ψ z`. -/
theorem exists_unitaryEquiv_commuting_isStarNormal_multiplicationOperator {ι : Type*}
    (T : ι → (H →L[ℂ] H)) (hnorm : ∀ i, IsStarNormal (T i))
    (hcomm : ∀ i j, Commute (T i) (T j)) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (f : ι → Ω → ℂ) (hf_meas : ∀ i, Measurable (f i))
      (hf_bdd : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f i z‖ ≤ M)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν),
      (∀ i : ι,
        T i =
          U.symm.toLinearIsometry.toContinuousLinearMap ∘L
            MeasureTheory.Lp.multiplicationOperator
              ((memLp_top_of_bound (hf_meas i).aestronglyMeasurable
                (Classical.choose (hf_bdd i))
                (Eventually.of_forall (Classical.choose_spec (hf_bdd i)).2)).toLp (f i)) ∘L
            U.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ (i : ι) (ψ : H), U (T i ψ) =ᵐ[ν] fun z ↦ f i z * U ψ z) := by
  let s : Set (H →L[ℂ] H) := Set.range T
  have hs_norm : ∀ x ∈ s, IsStarNormal x := by
    rintro _ ⟨i, rfl⟩
    exact hnorm i
  have hs_comm : s.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hcomm i j
  let A₀ : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ s
  have : IsMulCommutative A₀ := CStarAlgebra.isMulCommutative_adjoin hs_norm hs_comm
  let A : StarSubalgebra ℂ (H →L[ℂ] H) := A₀.topologicalClosure
  have : IsClosed (A : Set (H →L[ℂ] H)) := StarSubalgebra.isClosed_topologicalClosure A₀
  have : IsMulCommutative A := Subalgebra.isMulCommutative_topologicalClosure A₀.toSubalgebra
  obtain ⟨Ω, mΩ, ν, U, Φ, hΦ_meas, hΦ_bdd, hΦ_ae⟩ := exists_sigma_of_commStarSubalgebra A
  have hmemA (i : ι) : T i ∈ A :=
    StarSubalgebra.le_topologicalClosure A₀ (StarAlgebra.subset_adjoin ℂ s ⟨i, rfl⟩)
  let aSub (i : ι) : A := ⟨T i, hmemA i⟩
  let f : ι → Ω → ℂ := fun i ↦ Φ (aSub i)
  have hf_meas (i : ι) : Measurable (f i) := hΦ_meas (aSub i)
  have hf_bdd (i : ι) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Ω, ‖f i z‖ ≤ M := hΦ_bdd (aSub i)
  have hae (i : ι) (ψ : H) : U (T i ψ) =ᵐ[ν] fun z ↦ f i z * U ψ z := hΦ_ae (aSub i) ψ
  refine ⟨Ω, mΩ, ν, f, hf_meas, hf_bdd, U, fun i ↦ ?_, hae⟩
  ext ψ
  apply U.injective
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, U.apply_symm_apply]
  refine Lp.ext ?_
  set mLp := memLp_top_of_bound (hf_meas i).aestronglyMeasurable
    (Classical.choose (hf_bdd i)) (Eventually.of_forall (Classical.choose_spec (hf_bdd i)).2)
  have hmul := MeasureTheory.Lp.multiplicationOperator_ae (mLp.toLp (f i)) (U ψ)
  filter_upwards [hae i ψ, hmul, mLp.coeFn_toLp] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, smul_eq_mul]

/-- **Joint multiplication-operator spectral theorem for commuting self-adjoint operators**: for
any family `T : ι → (H →L[ℂ] H)` of pairwise-commuting self-adjoint bounded operators on an
arbitrary complex Hilbert space `H`, there exist `(Ω, mΩ, ν)`, bounded measurable **real-valued**
symbols `f : ι → Ω → ℝ`, and a unitary equivalence `U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν` simultaneously
conjugating each `T i` to multiplication by `z ↦ (f i z : ℂ)` on `Lp ℂ 2 ν`. -/
theorem exists_unitaryEquiv_commuting_isSelfAdjoint_multiplicationOperator {ι : Type*}
    (T : ι → (H →L[ℂ] H)) (hsa : ∀ i, IsSelfAdjoint (T i))
    (hcomm : ∀ i j, Commute (T i) (T j)) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (f : ι → Ω → ℝ) (hf_meas : ∀ i, Measurable (f i))
      (hf_bdd : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |f i z| ≤ M)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν),
      (∀ i : ι,
        T i =
          U.symm.toLinearIsometry.toContinuousLinearMap ∘L
            MeasureTheory.Lp.multiplicationOperator
              ((memLp_top_of_bound
                (hf_meas i).complex_ofReal.aestronglyMeasurable
                (Classical.choose (hf_bdd i))
                (Eventually.of_forall fun z ↦ by
                  simpa [Complex.norm_real] using (Classical.choose_spec (hf_bdd i)).2 z)).toLp
                (fun z ↦ (f i z : ℂ))) ∘L
            U.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ (i : ι) (ψ : H), U (T i ψ) =ᵐ[ν] fun z ↦ (f i z : ℂ) * U ψ z) := by
  let s : Set (H →L[ℂ] H) := Set.range T
  have hs_norm : ∀ x ∈ s, IsStarNormal x := by
    rintro _ ⟨i, rfl⟩
    exact (hsa i).isStarNormal
  have hs_comm : s.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hcomm i j
  let A₀ : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ s
  have : IsMulCommutative A₀ := CStarAlgebra.isMulCommutative_adjoin hs_norm hs_comm
  let A : StarSubalgebra ℂ (H →L[ℂ] H) := A₀.topologicalClosure
  have : IsClosed (A : Set (H →L[ℂ] H)) := StarSubalgebra.isClosed_topologicalClosure A₀
  have : IsMulCommutative A := Subalgebra.isMulCommutative_topologicalClosure A₀.toSubalgebra
  obtain ⟨Ω, mΩ, ν, U, Φ, hΦ_meas, hΦ_bdd, hΦ_ae⟩ := exists_sigma_of_commStarSubalgebra A
  have hmemA (i : ι) : T i ∈ A :=
    StarSubalgebra.le_topologicalClosure A₀ (StarAlgebra.subset_adjoin ℂ s ⟨i, rfl⟩)
  let aSub (i : ι) : A := ⟨T i, hmemA i⟩
  have haSub_sa (i : ι) : star (aSub i) = aSub i := Subtype.ext (hsa i).star_eq
  have hΦ_real (i : ι) (z : Ω) : ((Φ (aSub i) z).re : ℂ) = Φ (aSub i) z := by
    have hst : star (Φ (aSub i) z) = Φ (aSub i) z := by
      change (star (Φ (aSub i))) z = Φ (aSub i) z
      rw [← map_star, haSub_sa]
    exact Complex.conj_eq_iff_re.mp hst
  let f : ι → Ω → ℝ := fun i z ↦ (Φ (aSub i) z).re
  have hf_meas (i : ι) : Measurable (f i) :=
    Complex.continuous_re.measurable.comp (hΦ_meas (aSub i))
  have hf_bdd (i : ι) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Ω, |f i z| ≤ M := by
    obtain ⟨M, hM0, hM⟩ := hΦ_bdd (aSub i)
    exact ⟨M, hM0, fun z ↦ (Complex.abs_re_le_norm (Φ (aSub i) z)).trans (hM z)⟩
  have hae (i : ι) (ψ : H) : U (T i ψ) =ᵐ[ν] fun z ↦ (f i z : ℂ) * U ψ z := by
    filter_upwards [hΦ_ae (aSub i) ψ] with z hz
    simpa only [f, hΦ_real i z] using hz
  refine ⟨Ω, mΩ, ν, f, hf_meas, hf_bdd, U, fun i ↦ ?_, hae⟩
  ext ψ
  apply U.injective
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, U.apply_symm_apply]
  refine Lp.ext ?_
  set mLp : MemLp (fun z ↦ (f i z : ℂ)) ∞ ν :=
    memLp_top_of_bound (hf_meas i).complex_ofReal.aestronglyMeasurable
      (Classical.choose (hf_bdd i))
      (Eventually.of_forall fun z ↦ by
        simpa [Complex.norm_real] using (Classical.choose_spec (hf_bdd i)).2 z)
  have hmul := MeasureTheory.Lp.multiplicationOperator_ae
    (mLp.toLp (fun z ↦ (f i z : ℂ))) (U ψ)
  filter_upwards [hae i ψ, hmul, mLp.coeFn_toLp] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, smul_eq_mul]

/-- Single-operator specialization: every bounded normal operator `T : H →L[ℂ] H` on an arbitrary
complex Hilbert space `H` is unitarily equivalent to a bounded complex multiplication operator on
an `L²(Ω, ν)` space. -/
theorem exists_unitaryEquiv_isStarNormal_multiplicationOperator (T : H →L[ℂ] H) [IsStarNormal T] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (f : Ω → ℂ) (hf_meas : Measurable f)
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν),
      T =
        U.symm.toLinearIsometry.toContinuousLinearMap ∘L
          MeasureTheory.Lp.multiplicationOperator
            ((memLp_top_of_bound hf_meas.aestronglyMeasurable (Classical.choose hf_bdd)
              (Eventually.of_forall (Classical.choose_spec hf_bdd).2)).toLp f) ∘L
          U.toLinearIsometry.toContinuousLinearMap ∧
      ∀ ψ : H, U (T ψ) =ᵐ[ν] fun z ↦ f z * U ψ z := by
  obtain ⟨Ω, mΩ, ν, f, hf_meas, hf_bdd, U, hT, hae⟩ :=
    exists_unitaryEquiv_commuting_isStarNormal_multiplicationOperator
      (fun _ : Unit ↦ T) (fun _ ↦ inferInstance) (fun _ _ ↦ Commute.refl T)
  exact ⟨Ω, mΩ, ν, f (), hf_meas (), hf_bdd (), U, hT (), hae ()⟩

/-- Single-operator specialization: every bounded self-adjoint operator `T : H →L[ℂ] H` on an
arbitrary complex Hilbert space `H` is unitarily equivalent to a bounded real multiplication
operator on an `L²(Ω, ν)` space. -/
theorem exists_unitaryEquiv_isSelfAdjoint_multiplicationOperator (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (f : Ω → ℝ) (hf_meas : Measurable f)
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |f z| ≤ M)
      (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν),
      T =
        U.symm.toLinearIsometry.toContinuousLinearMap ∘L
          MeasureTheory.Lp.multiplicationOperator
            ((memLp_top_of_bound
              hf_meas.complex_ofReal.aestronglyMeasurable
              (Classical.choose hf_bdd)
              (Eventually.of_forall fun z ↦ by
                simpa [Complex.norm_real] using (Classical.choose_spec hf_bdd).2 z)).toLp
              (fun z ↦ (f z : ℂ))) ∘L
          U.toLinearIsometry.toContinuousLinearMap ∧
      ∀ ψ : H, U (T ψ) =ᵐ[ν] fun z ↦ (f z : ℂ) * U ψ z := by
  obtain ⟨Ω, mΩ, ν, f, hf_meas, hf_bdd, U, hTeq, hae⟩ :=
    exists_unitaryEquiv_commuting_isSelfAdjoint_multiplicationOperator
      (fun _ : Unit ↦ T) (fun _ ↦ hT) (fun _ _ ↦ Commute.refl T)
  exact ⟨Ω, mΩ, ν, f (), hf_meas (), hf_bdd (), U, hTeq (), hae ()⟩

end CommutingNormalDiagonalization

end ContinuousLinearMap
