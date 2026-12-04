/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication

import PaperLib.Analysis.UnboundedOperator.Multiplication
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Spectral Multiplicity and Multiplication-Operator Representations

For a projection-valued measure `P : TauCeti.ProjValMeasure X H` on an arbitrary measurable space
`X` acting on a complex Hilbert space `H`, this module develops:

1. **Cyclic subspaces and isometric `L²` representations**: the closed `P`-reducing cyclic subspace
   `PaperLib.SpectralMultiplicity.cyclicSubspace P ξ`, its equality with the closed span of
   spectral projections `{P(B) ξ}`, its orthogonality criterion on `P`-invariant subspaces, and the
   canonical linear isometry `cyclicIsometry P ξ : Lp ℂ 2 (P.diag ξ) →ₗᵢ[ℂ] H` (and isometric
   equivalence `cyclicEquiv P ξ : Lp ℂ 2 (P.diag ξ) ≃ₗᵢ[ℂ] cyclicSubspace P ξ`) intertwining
   `P.integral g` with pointwise multiplication by `g` on `Lp ℂ 2 (P.diag ξ)`.
2. **Separable countable cyclic decomposition and direct-sum `L²(ℕ × X, μ)` model**: for a
   separable complex Hilbert space `[SeparableSpace H]`, the recursive orthogonal cyclic sequence
   `spectralCyclicVec P : ℕ → H` via `Submodule.starProjection`, the `SigmaFinite` direct-sum
   measure `spectralMultiplicityMeasure P` on `ℕ × X`, the Hilbert-sum identification
   `lpSumProdEquiv`, and the unitary equivalence
   `spectralMultiplicityEquiv P : H ≃ₗᵢ[ℂ] Lp ℂ 2 (spectralMultiplicityMeasure P)` intertwining
   every bounded Borel spectral integral `P.integral g` with multiplication by `z ↦ g z.2`.
3. **Unitary `C₀`-group and unbounded self-adjoint multiplication-operator spectral theorems**:
   for `X = ℝ` and `[SeparableSpace H]`, multiplication-operator diagonalization of
   `P.pvmUnitaryGroup`, Stone's multiplication representation `exists_unitaryEquiv_lp_exp` for
   arbitrary unitary `C₀`-groups, and the unbounded self-adjoint multiplication-operator
   equivalence `unitaryConj_spectralMultiplicityEquiv_eq_mulRealLp` and
   `exists_unitaryEquiv_mulRealLp`, together with sharpness results for degenerate multiplicity
   and separability.

## Main definitions

* `PaperLib.SpectralMultiplicity.BoundedBorel.toLp`, `toLpLinearMap`: `Lp` embedding of bounded
  Borel symbols on finite measure spaces.
* `PaperLib.SpectralMultiplicity.cyclicSubspace`, `integralApplyLinearMap`, `cyclicIsometry`,
  `cyclicEquiv`: cyclic subspaces and their canonical `L²` isometric equivalences.
* `PaperLib.SpectralMultiplicity.lpSumProdEquiv`: unitary equivalence between
  `lp (fun n ↦ Lp ℂ 2 (μ n)) 2` and `Lp ℂ 2 (Measure.sum fun n ↦ (μ n).map (Prod.mk n))`.
* `PaperLib.SpectralMultiplicity.spectralCyclicVec`, `spectralMultiplicityMeasure`,
  `spectralMultiplicityEquiv`: recursive orthogonal cyclic sequence, `σ`-finite multiplicity
  measure on `ℕ × X`, and canonical multiplication-operator unitary equivalence.

## Main results

* `PaperLib.SpectralMultiplicity.BoundedBorel.denseRange_toLpLinearMap`: density of bounded Borel
  symbols in `Lp ℂ p μ` for `1 ≤ p < ∞` on finite measure spaces.
* `PaperLib.SpectralMultiplicity.coeFn_mulIndicator_integral`,
  `cyclicSubspace_eq_closure_span_proj`, `isCyclicVector_iff_cyclicSubspace_eq_top`,
  `commute_integral_starProjection_cyclicSubspace`, `cyclicSubspace_isOrtho_of_mem_orthogonal`,
  `range_cyclicIsometry`, `integral_cyclicIsometry_apply`: reducing invariance, projection-span
  equality, orthogonality, and bounded-Borel intertwining for cyclic `L²` isometries.
* `PaperLib.SpectralMultiplicity.ae_sum_map_prodMk_iff`, `sigmaFinite_sum_map_prodMk`,
  `coeFn_lpSumProdEquiv`: direct-sum `L²(ℕ × X, μ)` identification.
* `PaperLib.SpectralMultiplicity.isOrtho_cyclicSubspace_spectralCyclicVec`,
  `topologicalClosure_iSup_cyclicSubspace_spectralCyclicVec`,
  `isHilbertSum_cyclicIsometry_spectralCyclicVec`, `spectralMultiplicityEquiv_integral`,
  `spectralMultiplicityEquiv_proj`, `spectralMultiplicityEquiv_pvmUnitaryGroup`: separable
  countable cyclic decomposition and bounded-Borel / unitary-group intertwining.
* `PaperLib.SpectralMultiplicity.eq_pvmUnitaryGroup_stoneGenerator`, `exists_unitaryEquiv_lp_exp`,
  `unitaryConj_spectralMultiplicityEquiv_eq_mulRealLp`, `exists_unitaryEquiv_mulRealLp`: Stone's
  multiplication-operator representation and unbounded self-adjoint multiplication spectral theorem.
* `PaperLib.SpectralMultiplicity.exists_not_isCyclicVector_dirac_euclideanSpace`,
  `not_separableSpace_lp_real_and_not_exists_countable_cyclicSubspace_eq_top`: sharpness of
  multiplicity `ℕ` and separability.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Sections VII.2 and VIII.3.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapters 4–5.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill (1991), Chapter 13.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology TopologicalSpace TauCeti
open scoped InnerProductSpace ENNReal NNReal LinearPMap

namespace PaperLib.SpectralMultiplicity

/-! ### 1. Bounded Borel `Lᵖ` Embedding on Finite Measure Spaces -/

namespace BoundedBorel

section ToLp

variable {X : Type*} [MeasurableSpace X]

/-- Every bounded Borel symbol belongs to `ℒᵖ(μ)` for every exponent `p` on a finite measure
space. -/
theorem memLp (f : BoundedBorelFunction X) (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    MemLp f p μ :=
  MemLp.of_bound f.measurable.aestronglyMeasurable ‖f‖ (Eventually.of_forall f.norm_coe_le_norm)

/-- The `Lp` equivalence class of a bounded Borel symbol on a finite measure space. -/
def toLp (f : BoundedBorelFunction X) (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℂ p μ :=
  (memLp f p μ).toLp f

theorem toLp_def (f : BoundedBorelFunction X) (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    toLp f p μ = (memLp f p μ).toLp f := (rfl)

/-- Almost-everywhere evaluation of `BoundedBorel.toLp`. -/
theorem coeFn_toLp (f : BoundedBorelFunction X) (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    ⇑(toLp f p μ) =ᵐ[μ] ⇑f :=
  (memLp f p μ).coeFn_toLp

/-- The `ℂ`-linear map embedding bounded Borel symbols into `Lp ℂ p μ` on a finite measure space. -/
def toLpLinearMap (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    BoundedBorelFunction X →ₗ[ℂ] Lp ℂ p μ where
  toFun f := toLp f p μ
  map_add' f g := Lp.ext <| by
    filter_upwards [coeFn_toLp (f + g) p μ, Lp.coeFn_add (toLp f p μ) (toLp g p μ),
      coeFn_toLp f p μ, coeFn_toLp g p μ] with x hfg hadd hf hg
    rw [hfg, BoundedBorelFunction.add_apply, hadd, Pi.add_apply, hf, hg]
  map_smul' c f := Lp.ext <| by
    filter_upwards [coeFn_toLp (c • f) p μ, Lp.coeFn_smul c (toLp f p μ),
      coeFn_toLp f p μ] with x hcf hsmul hf
    simp only [RingHom.id_apply] at hsmul ⊢
    rw [hcf, BoundedBorelFunction.smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf]

@[simp] theorem toLpLinearMap_apply (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ]
    (f : BoundedBorelFunction X) :
    toLpLinearMap p μ f = toLp f p μ := (rfl)

/-- Bounded Borel symbols are dense in `Lp ℂ p μ` for `1 ≤ p < ∞` on any finite measure space. -/
theorem denseRange_toLpLinearMap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : Measure X)
    [IsFiniteMeasure μ] :
    DenseRange (toLpLinearMap (X := X) p μ) := by
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) hp).mono ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨BoundedBorelFunction.ofSimpleFunc (Lp.simpleFunc.toSimpleFunc u), Lp.ext ?_⟩
  refine (coeFn_toLp (BoundedBorelFunction.ofSimpleFunc (Lp.simpleFunc.toSimpleFunc u)) p μ).trans
    ?_
  rw [BoundedBorelFunction.coe_ofSimpleFunc]
  exact Lp.simpleFunc.toSimpleFunc_eq_toFun u

end ToLp

end BoundedBorel

/-! ### 2. Cyclic Subspaces and Isometric `L²` Representation -/

section MulIndicatorIntegral

variable {X : Type*} [MeasurableSpace X]

private lemma norm_sq_eq_integral_norm_sq_lp {μ : Measure X} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ x, ⟪(u : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ := L2.inner_def u u
    _ = ∫ x, ((‖(u : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]

private lemma memLp_mul_boundedBorel (μ : Measure X) (g : BoundedBorelFunction X)
    (u : Lp ℂ 2 μ) : MemLp (fun x ↦ g x * u x) 2 μ :=
  ((Lp.memLp u).norm.const_mul ‖g‖).mono'
    (g.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _))

private def mulBoundedCLM (μ : Measure X) (g : BoundedBorelFunction X) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_mul_boundedBorel μ g u).toLp (fun x ↦ g x * u x)
      map_add' := fun u₁ u₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_boundedBorel μ g (u₁ + u₂)).coeFn_toLp, Lp.coeFn_add u₁ u₂,
          Lp.coeFn_add ((memLp_mul_boundedBorel μ g u₁).toLp _)
            ((memLp_mul_boundedBorel μ g u₂).toLp _),
          (memLp_mul_boundedBorel μ g u₁).coeFn_toLp,
          (memLp_mul_boundedBorel μ g u₂).coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_boundedBorel μ g (c • u)).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_mul_boundedBorel μ g u).toLp _),
          (memLp_mul_boundedBorel μ g u).coeFn_toLp] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring }
    ‖g‖ fun u ↦ by
      change ‖(memLp_mul_boundedBorel μ g u).toLp (fun x ↦ g x * u x)‖ ≤ ‖g‖ * ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg g), ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) ?_
      calc eLpNorm (fun x ↦ g x * u x) 2 μ
          ≤ eLpNorm (fun x ↦ (‖g‖ : ℂ) * u x) 2 μ := by
            refine eLpNorm_mono_ae
              (g.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
              (Eventually.of_forall fun x ↦ ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg g)]
            exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)
        _ = ENNReal.ofReal ‖g‖ * eLpNorm (u : X → ℂ) 2 μ := by
            have hsm : (fun x ↦ (‖g‖ : ℂ) * u x) = (‖g‖ : ℂ) • (u : X → ℂ) := rfl
            rw [hsm, eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
              Real.nnNorm_of_nonneg (norm_nonneg g), ENNReal.ofReal_eq_coe_nnreal (norm_nonneg g)]

private lemma coeFn_mulBoundedCLM (μ : Measure X) (g : BoundedBorelFunction X)
    (u : Lp ℂ 2 μ) : ⇑(mulBoundedCLM μ g u) =ᵐ[μ] fun x ↦ g x * u x :=
  (memLp_mul_boundedBorel μ g u).coeFn_toLp

private lemma norm_mulBoundedCLM_le (μ : Measure X) (g : BoundedBorelFunction X) :
    ‖mulBoundedCLM μ g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

private lemma mulIndicator_proj_coeFn (μ : Measure X) {B : Set X} (hB : MeasurableSet B)
    (u : Lp ℂ 2 μ) :
    ⇑((ProjValMeasure.mulIndicator μ).proj B hB u) =ᵐ[μ] B.indicator u := by
  set P := ProjValMeasure.mulIndicator μ
  set v := P.proj B hB u
  set w := P.proj Bᶜ hB.compl u
  have hvw : w = u - v := by
    change P.proj Bᶜ hB.compl u = u - P.proj B hB u; rw [P.proj_compl B hB]; simp
  have hvanish (S : Set X) (hS : MeasurableSet S) (q : Lp ℂ 2 μ) (hd : P.diag q S = 0) :
      ∀ᵐ x ∂μ, x ∈ S → (q : X → ℂ) x = 0 := by
    have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (‖(q : X → ℂ) x‖ ^ 2)) μ :=
      ((Lp.aestronglyMeasurable q).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [ProjValMeasure.mulIndicator_diag, withDensity_apply _ hS,
      lintegral_eq_zero_iff' hm.restrict] at hd
    filter_upwards [(ae_restrict_iff' hS).mp hd] with x hx hxS
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((ENNReal.ofReal_eq_zero.mp (hx hxS)).antisymm (sq_nonneg _)))
  have hv0 : ∀ᵐ x ∂μ, x ∈ Bᶜ → (v : X → ℂ) x = 0 := hvanish Bᶜ hB.compl v (by
    rw [P.diag_proj hB u, Measure.restrict_apply hB.compl, compl_inter_self, measure_empty])
  have hw0 : ∀ᵐ x ∂μ, x ∈ B → (w : X → ℂ) x = 0 := hvanish B hB w (by
    rw [P.diag_proj hB.compl u, Measure.restrict_apply hB, inter_compl_self, measure_empty])
  have hsub : (w : X → ℂ) =ᵐ[μ] (u : X → ℂ) - (v : X → ℂ) := hvw ▸ Lp.coeFn_sub u v
  filter_upwards [hv0, hw0, hsub] with x hvx hwx hwu
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]; exact (sub_eq_zero.mp (by rw [← Pi.sub_apply, ← hwu, hwx hx])).symm
  · rw [indicator_of_notMem hx]; exact hvx hx

/-- Integrating a bounded Borel symbol `g` against `ProjValMeasure.mulIndicator μ` acts on
`Lp ℂ 2 μ` by pointwise multiplication with `g` almost everywhere. -/
theorem coeFn_mulIndicator_integral (μ : Measure X) (g : BoundedBorelFunction X)
    (u : Lp ℂ 2 μ) :
    ⇑((ProjValMeasure.mulIndicator μ).integral g u) =ᵐ[μ] fun x ↦ g x * u x := by
  have hadd (g₁ g₂ : BoundedBorelFunction X) :
      mulBoundedCLM μ (g₁ + g₂) = mulBoundedCLM μ g₁ + mulBoundedCLM μ g₂ := by
    ext1 v; refine Lp.ext ?_; rw [add_apply]
    filter_upwards [coeFn_mulBoundedCLM μ (g₁ + g₂) v,
      Lp.coeFn_add (mulBoundedCLM μ g₁ v) (mulBoundedCLM μ g₂ v),
      coeFn_mulBoundedCLM μ g₁ v, coeFn_mulBoundedCLM μ g₂ v] with x h1 h2 h3 h4
    rw [h1, BoundedBorelFunction.add_apply, add_mul, h2, Pi.add_apply, h3, h4]
  have hsmul (c : ℂ) (g₁ : BoundedBorelFunction X) :
      mulBoundedCLM μ (c • g₁) = c • mulBoundedCLM μ g₁ := by
    ext1 v; refine Lp.ext ?_; rw [smul_apply]
    filter_upwards [coeFn_mulBoundedCLM μ (c • g₁) v,
      Lp.coeFn_smul c (mulBoundedCLM μ g₁ v),
      coeFn_mulBoundedCLM μ g₁ v] with x h1 h2 h3
    rw [h1, BoundedBorelFunction.smul_apply, h2, Pi.smul_apply, smul_eq_mul, h3, mul_assoc]
  have hcont : Continuous (mulBoundedCLM μ) := by
    let L : BoundedBorelFunction X →ₗ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
      { toFun := mulBoundedCLM μ, map_add' := hadd, map_smul' := hsmul }
    exact (L.mkContinuous 1 fun g₁ ↦ by
      rw [one_mul]; exact norm_mulBoundedCLM_le μ g₁).continuous
  have heq : (ProjValMeasure.mulIndicator μ).integral g = mulBoundedCLM μ g := by
    refine (congrFun
      ((ProjValMeasure.mulIndicator μ).eq_integral_of_continuous hcont fun s ↦ ?_) g).symm
    induction s using SimpleFunc.induction with
    | @const c B hB =>
      have h0 : SimpleFunc.const X (0 : ℂ) = 0 := rfl
      rw [h0, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
        map_smul, ProjValMeasure.integral_indicator, hsmul]
      congr 1; ext1 v; refine Lp.ext ?_
      filter_upwards [coeFn_mulBoundedCLM μ (BoundedBorelFunction.indicator B hB 1) v,
        mulIndicator_proj_coeFn μ hB v] with x h1 h2
      rw [h1, h2, BoundedBorelFunction.indicator_apply]
      by_cases hx : x ∈ B <;> simp [hx]
    | add _ hs₁ hs₂ => rw [map_add, map_add, hadd, hs₁, hs₂]
  rw [heq]
  exact coeFn_mulBoundedCLM μ g u

end MulIndicatorIntegral

section CyclicSubspaceAndIsometry

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed `P`-cyclic subspace generated by `ξ : H`, defined as the topological closure of the
linear span of `{P.integral f ξ | f : BoundedBorelFunction X}`. -/
def cyclicSubspace (P : ProjValMeasure X H) (ξ : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range fun f : BoundedBorelFunction X ↦ P.integral f ξ)).topologicalClosure

theorem cyclicSubspace_def (P : ProjValMeasure X H) (ξ : H) :
    cyclicSubspace P ξ =
      (Submodule.span ℂ
        (Set.range fun f : BoundedBorelFunction X ↦ P.integral f ξ)).topologicalClosure :=
  (rfl)

/-- The cyclic subspace `cyclicSubspace P ξ` is topologically closed in `H`. -/
theorem isClosed_cyclicSubspace (P : ProjValMeasure X H) (ξ : H) :
    IsClosed (cyclicSubspace P ξ : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- The closed cyclic subspace `cyclicSubspace P ξ` is complete, hence admits orthogonal
projections onto itself and its orthogonal complement. -/
instance instCompleteSpaceCyclicSubspace (P : ProjValMeasure X H) (ξ : H) :
    CompleteSpace (cyclicSubspace P ξ) :=
  (isClosed_cyclicSubspace P ξ).completeSpace_coe

/-- Every vector of the form `P.integral f ξ` belongs to `cyclicSubspace P ξ`. -/
theorem mem_cyclicSubspace_integral (P : ProjValMeasure X H) (ξ : H)
    (f : BoundedBorelFunction X) :
    P.integral f ξ ∈ cyclicSubspace P ξ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)

/-- Every generator `ξ` belongs to its cyclic subspace `cyclicSubspace P ξ`. -/
theorem self_mem_cyclicSubspace (P : ProjValMeasure X H) (ξ : H) :
    ξ ∈ cyclicSubspace P ξ := by
  simpa using mem_cyclicSubspace_integral P ξ 1

@[simp] theorem cyclicSubspace_zero (P : ProjValMeasure X H) :
    cyclicSubspace P 0 = ⊥ := by
  rw [cyclicSubspace_def]
  have hr : (Set.range fun f : BoundedBorelFunction X ↦ P.integral f (0 : H)) = {0} := by
    ext x; simp
  rw [hr, Submodule.span_singleton_eq_bot.mpr rfl]
  exact isClosed_singleton.submodule_topologicalClosure_eq

/-- Every spectral projection `P.proj B hB ξ` belongs to `cyclicSubspace P ξ`. -/
theorem proj_self_mem_cyclicSubspace (P : ProjValMeasure X H) (ξ : H) {B : Set X}
    (hB : MeasurableSet B) :
    P.proj B hB ξ ∈ cyclicSubspace P ξ := by
  rw [← P.integral_indicator hB]
  exact mem_cyclicSubspace_integral P ξ _

/-- The cyclic subspace `cyclicSubspace P ξ` coincides with the closed linear span of the spectral
projections `{P.proj B hB ξ | B measurable}`. -/
theorem cyclicSubspace_eq_closure_span_proj (P : ProjValMeasure X H) (ξ : H) :
    cyclicSubspace P ξ =
      (Submodule.span ℂ
        {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB ξ}).topologicalClosure := by
  let L := Submodule.span ℂ {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB ξ}
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure L)
    rintro _ ⟨f, rfl⟩
    have hmem := P.integral_apply_mem_topologicalClosure_span_proj (Set.mem_singleton ξ) f
    have hset : {w : H | ∃ (B : Set X) (hB : MeasurableSet B) (u : H),
        u ∈ ({ξ} : Set H) ∧ w = P.proj B hB u} =
        {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB ξ} := by
      ext w; simp
    rwa [hset] at hmem
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_cyclicSubspace P ξ)
    rintro _ ⟨B, hB, rfl⟩
    exact proj_self_mem_cyclicSubspace P ξ hB

/-- A vector `ξ : H` is `P`-cyclic (`P.IsCyclicVector ξ`) if and only if
`cyclicSubspace P ξ = ⊤`. -/
theorem isCyclicVector_iff_cyclicSubspace_eq_top (P : ProjValMeasure X H) (ξ : H) :
    P.IsCyclicVector ξ ↔ cyclicSubspace P ξ = ⊤ := by
  rw [P.isCyclicVector_iff, cyclicSubspace_eq_closure_span_proj P]

/-- **Reducing invariance of `cyclicSubspace` (bounded Borel form)**: `cyclicSubspace P ξ` is
invariant under `P.integral g` for every bounded Borel symbol `g`. -/
theorem integral_mem_cyclicSubspace (P : ProjValMeasure X H) (ξ : H)
    (g : BoundedBorelFunction X) {η : H} (hη : η ∈ cyclicSubspace P ξ) :
    P.integral g η ∈ cyclicSubspace P ξ := by
  let S := Submodule.span ℂ (Set.range fun f : BoundedBorelFunction X ↦ P.integral f ξ)
  have hS : (S : Set H) ⊆ (P.integral g) ⁻¹' (cyclicSubspace P ξ : Set H) := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨f, rfl⟩
      change P.integral g (P.integral f ξ) ∈ cyclicSubspace P ξ
      rw [← mul_apply_eq_comp, ← map_mul]
      exact mem_cyclicSubspace_integral P ξ (g * f)
    · simp
    · intro u v _ _ hu hv
      change P.integral g (u + v) ∈ cyclicSubspace P ξ
      rw [map_add]
      exact (cyclicSubspace P ξ).add_mem hu hv
    · intro c u _ hu
      change P.integral g (c • u) ∈ cyclicSubspace P ξ
      rw [map_smul]
      exact (cyclicSubspace P ξ).smul_mem c hu
  exact closure_minimal hS ((isClosed_cyclicSubspace P ξ).preimage (P.integral g).continuous) hη

/-- **Reducing invariance of `cyclicSubspace` (projection form)**: `cyclicSubspace P ξ` is
invariant under every spectral projection `P.proj B hB`. -/
theorem proj_mem_cyclicSubspace (P : ProjValMeasure X H) (ξ : H) {B : Set X}
    (hB : MeasurableSet B) {η : H} (hη : η ∈ cyclicSubspace P ξ) :
    P.proj B hB η ∈ cyclicSubspace P ξ := by
  rw [← P.integral_indicator hB]
  exact integral_mem_cyclicSubspace P ξ _ hη

/-- The orthogonal complement `(cyclicSubspace P ξ)ᗮ` is invariant under `P.integral g` for every
bounded Borel symbol `g`. -/
theorem integral_mem_orthogonal_cyclicSubspace (P : ProjValMeasure X H) (ξ : H)
    (g : BoundedBorelFunction X) {ζ : H} (hζ : ζ ∈ (cyclicSubspace P ξ)ᗮ) :
    P.integral g ζ ∈ (cyclicSubspace P ξ)ᗮ := by
  rw [Submodule.mem_orthogonal] at hζ ⊢
  intro η hη
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact hζ _ (integral_mem_cyclicSubspace P ξ (star g) hη)

/-- The orthogonal complement `(cyclicSubspace P ξ)ᗮ` is invariant under every spectral projection
`P.proj B hB`. -/
theorem proj_mem_orthogonal_cyclicSubspace (P : ProjValMeasure X H) (ξ : H) {B : Set X}
    (hB : MeasurableSet B) {ζ : H} (hζ : ζ ∈ (cyclicSubspace P ξ)ᗮ) :
    P.proj B hB ζ ∈ (cyclicSubspace P ξ)ᗮ := by
  rw [← P.integral_indicator hB]
  exact integral_mem_orthogonal_cyclicSubspace P ξ _ hζ

/-- Every bounded Borel integral `P.integral g` commutes with the orthogonal projection onto
`cyclicSubspace P ξ`. -/
theorem commute_integral_starProjection_cyclicSubspace (P : ProjValMeasure X H) (ξ : H)
    (g : BoundedBorelFunction X) :
    Commute (P.integral g) (cyclicSubspace P ξ).starProjection := by
  ext v
  simp only [mul_apply_eq_comp]
  symm
  refine (cyclicSubspace P ξ).eq_starProjection_of_mem_orthogonal
    (integral_mem_cyclicSubspace P ξ g ((cyclicSubspace P ξ).starProjection_apply_mem v)) ?_
  rw [← map_sub]
  exact integral_mem_orthogonal_cyclicSubspace P ξ g
    ((cyclicSubspace P ξ).sub_starProjection_mem_orthogonal v)

/-- Every spectral projection `P.proj B hB` commutes with the orthogonal projection onto
`cyclicSubspace P ξ`. -/
theorem commute_proj_starProjection_cyclicSubspace (P : ProjValMeasure X H) (ξ : H) {B : Set X}
    (hB : MeasurableSet B) :
    Commute (P.proj B hB) (cyclicSubspace P ξ).starProjection := by
  rw [← P.integral_indicator hB]
  exact commute_integral_starProjection_cyclicSubspace P ξ _

/-- **Orthogonality criterion for cyclic subspaces**: if `M` is a `P`-projection-invariant
submodule of `H` and `ξ ∈ Mᗮ`, then `cyclicSubspace P ξ ⟂ M`. -/
theorem cyclicSubspace_isOrtho_of_mem_orthogonal (P : ProjValMeasure X H) {ξ : H}
    {M : Submodule ℂ H}
    (hM : ∀ (B : Set X) (hB : MeasurableSet B) ⦃w : H⦄, w ∈ M → P.proj B hB w ∈ M)
    (hξ : ξ ∈ Mᗮ) :
    cyclicSubspace P ξ ⟂ M := by
  rw [Submodule.isOrtho_iff_le, cyclicSubspace_eq_closure_span_proj P]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) M.isClosed_orthogonal
  rintro _ ⟨B, hB, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  rw [Submodule.mem_orthogonal] at hξ
  intro w hw
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    (P.isSelfAdjoint_proj B hB).star_eq]
  exact hξ (P.proj B hB w) (hM B hB hw)

/-- If `ξ` is orthogonal to `cyclicSubspace P η`, then `cyclicSubspace P ξ` and
`cyclicSubspace P η` are mutually orthogonal. -/
theorem cyclicSubspace_isOrtho_of_mem_orthogonal_cyclicSubspace (P : ProjValMeasure X H)
    {ξ η : H} (hξ : ξ ∈ (cyclicSubspace P η)ᗮ) :
    cyclicSubspace P ξ ⟂ cyclicSubspace P η :=
  cyclicSubspace_isOrtho_of_mem_orthogonal P
    (fun _ hB _ hw ↦ proj_mem_cyclicSubspace P η hB hw) hξ

/-- The `ℂ`-linear evaluation map `f ↦ P.integral f ξ` from bounded Borel symbols into `H`. -/
def integralApplyLinearMap (P : ProjValMeasure X H) (ξ : H) :
    BoundedBorelFunction X →ₗ[ℂ] H where
  toFun f := P.integral f ξ
  map_add' f g := by rw [map_add, add_apply]
  map_smul' c f := by rw [map_smul, smul_apply]; rfl

@[simp] theorem integralApplyLinearMap_apply (P : ProjValMeasure X H) (ξ : H)
    (f : BoundedBorelFunction X) :
    integralApplyLinearMap P ξ f = P.integral f ξ :=
  (rfl)

/-- Norm identity matching `integralApplyLinearMap P ξ f` in `H` with
`BoundedBorel.toLp f 2 (P.diag ξ)` in `Lp ℂ 2 (P.diag ξ)`. -/
theorem norm_integralApplyLinearMap_eq (P : ProjValMeasure X H) (ξ : H)
    (f : BoundedBorelFunction X) :
    ‖integralApplyLinearMap P ξ f‖ =
      ‖BoundedBorel.toLpLinearMap (2 : ℝ≥0∞) (P.diag ξ) f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [integralApplyLinearMap_apply, BoundedBorel.toLpLinearMap_apply,
    P.norm_sq_integral_apply,
    norm_sq_eq_integral_norm_sq_lp (BoundedBorel.toLp f (2 : ℝ≥0∞) (P.diag ξ))]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [BoundedBorel.coeFn_toLp f (2 : ℝ≥0∞) (P.diag ξ)] with x hx
  rw [hx]

/-- The canonical linear isometry `Lp ℂ 2 (P.diag ξ) →ₗᵢ[ℂ] H` extending
`f ↦ P.integral f ξ` from bounded Borel symbols by `L²`-density and the PVM norm identity. -/
def cyclicIsometry (P : ProjValMeasure X H) (ξ : H) : Lp ℂ 2 (P.diag ξ) →ₗᵢ[ℂ] H :=
  (integralApplyLinearMap P ξ).extendOfIsometry
    (BoundedBorel.denseRange_toLpLinearMap (p := 2) (by norm_num) (P.diag ξ))
    (norm_integralApplyLinearMap_eq P ξ)

theorem cyclicIsometry_def (P : ProjValMeasure X H) (ξ : H) :
    cyclicIsometry P ξ =
      (integralApplyLinearMap P ξ).extendOfIsometry
        (BoundedBorel.denseRange_toLpLinearMap (p := 2) (by norm_num) (P.diag ξ))
        (norm_integralApplyLinearMap_eq P ξ) :=
  (rfl)

@[simp] theorem cyclicIsometry_toLp (P : ProjValMeasure X H) (ξ : H)
    (f : BoundedBorelFunction X) :
    cyclicIsometry P ξ (BoundedBorel.toLp f 2 (P.diag ξ)) = P.integral f ξ :=
  (integralApplyLinearMap P ξ).extendOfIsometry_eq
    (BoundedBorel.denseRange_toLpLinearMap (p := 2) (by norm_num) (P.diag ξ))
    (norm_integralApplyLinearMap_eq P ξ) f

/-- Evaluating `cyclicIsometry P ξ` on any `u : Lp ℂ 2 (P.diag ξ)` that agrees `P.diag ξ`-almost
everywhere with a bounded Borel symbol `f` yields `P.integral f ξ`. -/
theorem cyclicIsometry_apply_of_ae_eq (P : ProjValMeasure X H) (ξ : H)
    {u : Lp ℂ 2 (P.diag ξ)} {f : BoundedBorelFunction X} (h : ⇑u =ᵐ[P.diag ξ] ⇑f) :
    cyclicIsometry P ξ u = P.integral f ξ := by
  have hu : u = BoundedBorel.toLp f 2 (P.diag ξ) :=
    Lp.ext (h.trans (BoundedBorel.coeFn_toLp f 2 (P.diag ξ)).symm)
  rw [hu, cyclicIsometry_toLp]

@[simp] theorem cyclicIsometry_indicatorConstLp (P : ProjValMeasure X H) (ξ : H) {B : Set X}
    (hB : MeasurableSet B) (hfin : P.diag ξ B ≠ ∞) (c : ℂ) :
    cyclicIsometry P ξ (indicatorConstLp 2 hB hfin c) = c • P.proj B hB ξ := by
  rw [cyclicIsometry_apply_of_ae_eq P ξ (f := c • BoundedBorelFunction.indicator B hB 1),
    map_smul, P.integral_indicator hB, smul_apply]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hfin) (c := c)] with x hx
  rw [hx]; by_cases hxB : x ∈ B <;> simp [hxB]

/-- Every value of `cyclicIsometry P ξ` lies in `cyclicSubspace P ξ`. -/
theorem cyclicIsometry_mem_cyclicSubspace (P : ProjValMeasure X H) (ξ : H)
    (u : Lp ℂ 2 (P.diag ξ)) :
    cyclicIsometry P ξ u ∈ cyclicSubspace P ξ := by
  refine (BoundedBorel.denseRange_toLpLinearMap (p := 2) (by norm_num)
    (P.diag ξ)).induction_on u ?_ fun f ↦ ?_
  · exact (isClosed_cyclicSubspace P ξ).preimage (cyclicIsometry P ξ).continuous
  · rw [BoundedBorel.toLpLinearMap_apply, cyclicIsometry_toLp]
    exact mem_cyclicSubspace_integral P ξ f

/-- The range of `cyclicIsometry P ξ` is precisely `cyclicSubspace P ξ`. -/
@[simp] theorem range_cyclicIsometry (P : ProjValMeasure X H) (ξ : H) :
    LinearMap.range (cyclicIsometry P ξ).toLinearMap = cyclicSubspace P ξ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact cyclicIsometry_mem_cyclicSubspace P ξ u
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (cyclicIsometry P ξ).isometry.isUniformInducing.isComplete_range.isClosed
    rintro _ ⟨f, rfl⟩
    exact ⟨BoundedBorel.toLp f 2 (P.diag ξ), cyclicIsometry_toLp P ξ f⟩

private def cyclicIsometryOnto (P : ProjValMeasure X H) (ξ : H) :
    Lp ℂ 2 (P.diag ξ) →ₗᵢ[ℂ] cyclicSubspace P ξ where
  toLinearMap := (cyclicIsometry P ξ).toLinearMap.codRestrict (cyclicSubspace P ξ)
    (cyclicIsometry_mem_cyclicSubspace P ξ)
  norm_map' u := (cyclicIsometry P ξ).norm_map u

/-- The canonical unitary equivalence between `Lp ℂ 2 (P.diag ξ)` and `cyclicSubspace P ξ`. -/
def cyclicEquiv (P : ProjValMeasure X H) (ξ : H) :
    Lp ℂ 2 (P.diag ξ) ≃ₗᵢ[ℂ] cyclicSubspace P ξ :=
  LinearIsometryEquiv.ofSurjective (cyclicIsometryOnto P ξ) fun ⟨w, hw⟩ ↦ by
    rw [← range_cyclicIsometry P ξ] at hw
    obtain ⟨u, rfl⟩ := hw
    exact ⟨u, rfl⟩

theorem cyclicEquiv_def (P : ProjValMeasure X H) (ξ : H) (u : Lp ℂ 2 (P.diag ξ)) :
    (cyclicEquiv P ξ u : H) = cyclicIsometry P ξ u := by
  change (cyclicIsometryOnto P ξ u : H) = cyclicIsometry P ξ u
  rfl

@[simp] theorem coe_cyclicEquiv_apply (P : ProjValMeasure X H) (ξ : H)
    (u : Lp ℂ 2 (P.diag ξ)) :
    (cyclicEquiv P ξ u : H) = cyclicIsometry P ξ u :=
  cyclicEquiv_def P ξ u

@[simp] theorem cyclicIsometry_cyclicEquiv_symm (P : ProjValMeasure X H) (ξ : H)
    (w : cyclicSubspace P ξ) :
    cyclicIsometry P ξ ((cyclicEquiv P ξ).symm w) = (w : H) := by
  rw [← coe_cyclicEquiv_apply P ξ ((cyclicEquiv P ξ).symm w), (cyclicEquiv P ξ).apply_symm_apply]

/-- **Bounded-Borel intertwining for `cyclicIsometry`**: applying `P.integral g` after
`cyclicIsometry P ξ` equals applying `cyclicIsometry P ξ` after pointwise multiplication by `g`
(`(ProjValMeasure.mulIndicator (P.diag ξ)).integral g`) on `Lp ℂ 2 (P.diag ξ)`. -/
theorem integral_cyclicIsometry_apply (P : ProjValMeasure X H) (ξ : H)
    (g : BoundedBorelFunction X) (u : Lp ℂ 2 (P.diag ξ)) :
    P.integral g (cyclicIsometry P ξ u) =
      cyclicIsometry P ξ ((ProjValMeasure.mulIndicator (P.diag ξ)).integral g u) := by
  refine (BoundedBorel.denseRange_toLpLinearMap (p := 2) (by norm_num)
    (P.diag ξ)).induction_on u ?_ fun f ↦ ?_
  · exact isClosed_eq ((P.integral g).continuous.comp (cyclicIsometry P ξ).continuous)
      ((cyclicIsometry P ξ).continuous.comp
        ((ProjValMeasure.mulIndicator (P.diag ξ)).integral g).continuous)
  · rw [BoundedBorel.toLpLinearMap_apply, cyclicIsometry_toLp,
      ← mul_apply_eq_comp, ← map_mul]
    symm
    refine cyclicIsometry_apply_of_ae_eq P ξ (f := g * f) ?_
    filter_upwards [coeFn_mulIndicator_integral (P.diag ξ) g (BoundedBorel.toLp f 2 (P.diag ξ)),
      BoundedBorel.coeFn_toLp f 2 (P.diag ξ)] with x h1 h2
    rw [h1, h2, BoundedBorelFunction.mul_apply]

/-- Almost-everywhere formulation of bounded-Borel intertwining for `cyclicIsometry P ξ`. -/
theorem integral_cyclicIsometry_of_ae_eq (P : ProjValMeasure X H) (ξ : H)
    (g : BoundedBorelFunction X) {u v : Lp ℂ 2 (P.diag ξ)}
    (hv : ⇑v =ᵐ[P.diag ξ] fun x ↦ g x * u x) :
    P.integral g (cyclicIsometry P ξ u) = cyclicIsometry P ξ v := by
  rw [integral_cyclicIsometry_apply P ξ g u]
  congr 1
  exact Lp.ext ((coeFn_mulIndicator_integral (P.diag ξ) g u).trans hv.symm)

end CyclicSubspaceAndIsometry

/-! ### 3. Direct-Sum `L²(ℕ × X, μ)` Identification -/

section SumProdLp

variable {X : Type*} [MeasurableSpace X]

/-- A predicate holds almost everywhere for `Measure.sum (fun n : ℕ ↦ (μ n).map (Prod.mk n))` on
`ℕ × X` if and only if for every `n : ℕ` its slice at `n` holds `μ n`-almost everywhere on `X`. -/
theorem ae_sum_map_prodMk_iff (μ : ℕ → Measure X) {p : ℕ × X → Prop} :
    (∀ᵐ z ∂Measure.sum (fun n : ℕ ↦ (μ n).map (Prod.mk n)), p z) ↔
      ∀ n : ℕ, ∀ᵐ x ∂μ n, p (n, x) := by
  rw [Measure.ae_sum_iff]
  refine forall_congr' fun n ↦ ?_
  rw [ae_iff, ae_iff, (measurableEmbedding_prodMk_left n).map_apply]
  rfl

/-- If every measure `μ n` (`n : ℕ`) is finite on `X`, then the direct-sum measure
`Measure.sum (fun n : ℕ ↦ (μ n).map (Prod.mk n))` on `ℕ × X` is `SigmaFinite`. -/
theorem sigmaFinite_sum_map_prodMk (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] :
    SigmaFinite (Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) := by
  refine ⟨⟨{
    set := fun N : ℕ ↦ Set.Iic N ×ˢ Set.univ
    set_mem := fun _ ↦ trivial
    finite := fun N ↦ by
      have hm : MeasurableSet (Set.Iic N ×ˢ (Set.univ : Set X)) :=
        measurableSet_Iic.prod MeasurableSet.univ
      rw [Measure.sum_apply _ hm]
      have hterm (n : ℕ) :
          ((μ n).map (Prod.mk n)) (Set.Iic N ×ˢ Set.univ) =
            if n ≤ N then μ n Set.univ else 0 := by
        rw [Measure.map_apply measurable_prodMk_left hm]
        by_cases hn : n ≤ N
        · have hpre : Prod.mk n ⁻¹' (Set.Iic N ×ˢ (Set.univ : Set X)) = Set.univ := by
            ext x; simp [hn]
          simp [hn, hpre]
        · have hpre : Prod.mk n ⁻¹' (Set.Iic N ×ˢ (Set.univ : Set X)) = ∅ := by
            ext x; simp [hn]
          simp [hn, hpre]
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Finset.Iic N) fun n hn ↦ by simp [show ¬ n ≤ N by simpa using hn]]
      exact ENNReal.sum_lt_top.mpr fun n _ ↦ by
        split_ifs
        · exact measure_lt_top (μ n) Set.univ
        · exact ENNReal.zero_lt_top
    spanning := by
      ext ⟨n, x⟩; simp only [mem_iUnion, mem_prod, mem_Iic, mem_univ, and_true]
      exact iff_true_intro ⟨n, le_rfl⟩ }⟩⟩

private lemma lintegral_ofReal_norm_sq_lp {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (g : Lp ℂ 2 ν) :
    ∫⁻ a, ENNReal.ofReal (‖(g : α → ℂ) a‖ ^ 2) ∂ν = ENNReal.ofReal (‖g‖ ^ 2) := by
  rw [norm_sq_eq_integral_norm_sq_lp g,
    ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma memLp_two_of_lintegral_ofReal_sq_lt_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {h : α → ℂ} (hmeas : Measurable h)
    (hlt : ∫⁻ a, ENNReal.ofReal (‖h a‖ ^ 2) ∂ν < ∞) :
    MemLp h 2 ν := by
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt (lintegral_congr fun a ↦ ?_) hlt
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]

private lemma memLp_uncurry_of_lp (μ : ℕ → Measure X)
    (u : lp (fun n : ℕ ↦ Lp ℂ 2 (μ n)) 2) :
    MemLp (fun z : ℕ × X ↦ (u z.1 : X → ℂ) z.2) 2
      (Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) := by
  have hmeas : Measurable (fun z : ℕ × X ↦ (u z.1 : X → ℂ) z.2) :=
    measurable_from_prod_countable_right fun n ↦ (Lp.stronglyMeasurable (u n)).measurable
  refine memLp_two_of_lintegral_ofReal_sq_lt_top hmeas ?_
  rw [lintegral_sum_measure]
  have hterm (n : ℕ) :
      ∫⁻ z, ENNReal.ofReal (‖(u z.1 : X → ℂ) z.2‖ ^ 2) ∂((μ n).map (Prod.mk n)) =
        ENNReal.ofReal (‖u n‖ ^ 2) := by
    rw [lintegral_map ((hmeas.norm.pow_const 2).ennreal_ofReal) measurable_prodMk_left]
    exact lintegral_ofReal_norm_sq_lp (u n)
  simp_rw [hterm]
  have hsum : Summable fun n : ℕ ↦ ‖u n‖ ^ 2 := by
    simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  exact ENNReal.ofReal_lt_top

private def lpSumProdIsometry (μ : ℕ → Measure X) :
    lp (fun n : ℕ ↦ Lp ℂ 2 (μ n)) 2 →ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) where
  toFun u := (memLp_uncurry_of_lp μ u).toLp (fun z ↦ (u z.1 : X → ℂ) z.2)
  map_add' u v := Lp.ext <| by
    have h1 := (memLp_uncurry_of_lp μ (u + v)).coeFn_toLp
    have h2 : (fun z : ℕ × X ↦ ((u + v) z.1 : X → ℂ) z.2) =ᵐ[Measure.sum fun n : ℕ ↦
        (μ n).map (Prod.mk n)]
        ⇑((memLp_uncurry_of_lp μ u).toLp _ + (memLp_uncurry_of_lp μ v).toLp _) := by
      refine Filter.EventuallyEq.trans ?_
        (Lp.coeFn_add ((memLp_uncurry_of_lp μ u).toLp _) ((memLp_uncurry_of_lp μ v).toLp _)).symm
      refine (ae_sum_map_prodMk_iff μ).mpr fun n ↦ ?_
      have hu := ((ae_sum_map_prodMk_iff μ).mp (memLp_uncurry_of_lp μ u).coeFn_toLp) n
      have hv := ((ae_sum_map_prodMk_iff μ).mp (memLp_uncurry_of_lp μ v).coeFn_toLp) n
      filter_upwards [hu, hv, Lp.coeFn_add (u n) (v n)] with x hux hvx hadd
      change ((u + v) n : X → ℂ) x =
        (⇑((memLp_uncurry_of_lp μ u).toLp _) + ⇑((memLp_uncurry_of_lp μ v).toLp _)) (n, x)
      rw [lp.coeFn_add, Pi.add_apply, hadd, Pi.add_apply, Pi.add_apply, hux, hvx]
    exact h1.trans h2
  map_smul' c u := Lp.ext <| by
    have h1 := (memLp_uncurry_of_lp μ (c • u)).coeFn_toLp
    have h2 : (fun z : ℕ × X ↦ ((c • u) z.1 : X → ℂ) z.2) =ᵐ[Measure.sum fun n : ℕ ↦
        (μ n).map (Prod.mk n)] ⇑(c • (memLp_uncurry_of_lp μ u).toLp _) := by
      refine Filter.EventuallyEq.trans ?_
        (Lp.coeFn_smul c ((memLp_uncurry_of_lp μ u).toLp _)).symm
      refine (ae_sum_map_prodMk_iff μ).mpr fun n ↦ ?_
      have hu := ((ae_sum_map_prodMk_iff μ).mp (memLp_uncurry_of_lp μ u).coeFn_toLp) n
      filter_upwards [hu, Lp.coeFn_smul c (u n)] with x hux hsmul
      change ((c • u) n : X → ℂ) x = (c • ⇑((memLp_uncurry_of_lp μ u).toLp _)) (n, x)
      rw [lp.coeFn_smul, Pi.smul_apply, hsmul, Pi.smul_apply, Pi.smul_apply, hux]
    exact h1.trans h2
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hmeas : Measurable (fun z : ℕ × X ↦ (u z.1 : X → ℂ) z.2) :=
      measurable_from_prod_countable_right fun n ↦ (Lp.stronglyMeasurable (u n)).measurable
    have hsum : Summable fun n : ℕ ↦ ‖u n‖ ^ 2 := by
      simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hnorm_u : ‖u‖ ^ 2 = ∑' n : ℕ, ‖u n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
      simpa using h
    have hlint : ∫⁻ z, ENNReal.ofReal (‖((memLp_uncurry_of_lp μ u).toLp _ : ℕ × X → ℂ) z‖ ^ 2)
        ∂(Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) = ENNReal.ofReal (‖u‖ ^ 2) := by
      have hcongr : ∫⁻ z, ENNReal.ofReal (‖((memLp_uncurry_of_lp μ u).toLp _ : ℕ × X → ℂ) z‖ ^ 2)
          ∂(Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) =
          ∫⁻ z, ENNReal.ofReal (‖(u z.1 : X → ℂ) z.2‖ ^ 2)
            ∂(Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_uncurry_of_lp μ u).coeFn_toLp] with z hz
        rw [hz]
      rw [hcongr, lintegral_sum_measure]
      have hterm (n : ℕ) :
          ∫⁻ z, ENNReal.ofReal (‖(u z.1 : X → ℂ) z.2‖ ^ 2) ∂((μ n).map (Prod.mk n)) =
            ENNReal.ofReal (‖u n‖ ^ 2) := by
        rw [lintegral_map ((hmeas.norm.pow_const 2).ennreal_ofReal) measurable_prodMk_left]
        exact lintegral_ofReal_norm_sq_lp (u n)
      simp_rw [hterm, hnorm_u]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum).symm
    rw [lintegral_ofReal_norm_sq_lp] at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hlint

/-- Canonical unitary equivalence between the Hilbert direct sum
`lp (fun n : ℕ ↦ Lp ℂ 2 (μ n)) 2` and `Lp ℂ 2 (Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n))`
on `ℕ × X`. -/
def lpSumProdEquiv (μ : ℕ → Measure X) :
    lp (fun n : ℕ ↦ Lp ℂ 2 (μ n)) 2 ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) :=
  LinearIsometryEquiv.ofSurjective (lpSumProdIsometry μ) fun F ↦ by
    have hF_meas : Measurable (F : ℕ × X → ℂ) := (Lp.stronglyMeasurable F).measurable
    have htot : ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (‖(F : ℕ × X → ℂ) (n, x)‖ ^ 2) ∂μ n < ∞ := by
      have h1 : ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (‖(F : ℕ × X → ℂ) (n, x)‖ ^ 2) ∂μ n =
          ∫⁻ z, ENNReal.ofReal (‖(F : ℕ × X → ℂ) z‖ ^ 2)
            ∂(Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)) := by
        rw [lintegral_sum_measure]
        refine tsum_congr fun n ↦ ?_
        rw [lintegral_map ((hF_meas.norm.pow_const 2).ennreal_ofReal) measurable_prodMk_left]
      rw [h1, lintegral_ofReal_norm_sq_lp]
      exact ENNReal.ofReal_lt_top
    have hslice (n : ℕ) : MemLp (fun x : X ↦ (F : ℕ × X → ℂ) (n, x)) 2 (μ n) :=
      memLp_two_of_lintegral_ofReal_sq_lt_top (hF_meas.comp measurable_prodMk_left)
        ((_root_.le_tsum (fun k : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (‖(F : ℕ × X → ℂ) (k, x)‖ ^ 2) ∂μ k) n).trans_lt htot)
    let u_fn : ∀ n : ℕ, Lp ℂ 2 (μ n) := fun n ↦ (hslice n).toLp (fun x ↦ (F : ℕ × X → ℂ) (n, x))
    have hu_mem : Memℓp u_fn 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hterm (n : ℕ) : ENNReal.ofReal (‖u_fn n‖ ^ 2) =
          ∫⁻ x, ENNReal.ofReal (‖(F : ℕ × X → ℂ) (n, x)‖ ^ 2) ∂μ n := by
        rw [← lintegral_ofReal_norm_sq_lp (u_fn n)]
        refine lintegral_congr_ae ?_
        filter_upwards [(hslice n).coeFn_toLp] with x hx
        rw [hx]
      exact (ENNReal.summable_toReal htot.ne).congr fun n ↦ by
        rw [← hterm n, ENNReal.toReal_ofReal (sq_nonneg _)]
    refine ⟨⟨u_fn, hu_mem⟩, Lp.ext ?_⟩
    have hcoe : ⇑(lpSumProdIsometry μ ⟨u_fn, hu_mem⟩) =ᵐ[Measure.sum fun n : ℕ ↦
        (μ n).map (Prod.mk n)] fun z ↦ (u_fn z.1 : X → ℂ) z.2 :=
      (memLp_uncurry_of_lp μ ⟨u_fn, hu_mem⟩).coeFn_toLp
    refine hcoe.trans ?_
    exact (ae_sum_map_prodMk_iff μ).mpr fun n ↦ (hslice n).coeFn_toLp

/-- Almost-everywhere evaluation of `lpSumProdEquiv μ u` on `ℕ × X`. -/
theorem coeFn_lpSumProdEquiv (μ : ℕ → Measure X) (u : lp (fun n : ℕ ↦ Lp ℂ 2 (μ n)) 2) :
    ⇑(lpSumProdEquiv μ u) =ᵐ[Measure.sum fun n : ℕ ↦ (μ n).map (Prod.mk n)]
      fun z ↦ (u z.1 : X → ℂ) z.2 := by
  change ⇑(lpSumProdIsometry μ u) =ᵐ[_] _
  exact (memLp_uncurry_of_lp μ u).coeFn_toLp

end SumProdLp

/-! ### 4. Separable Countable Cyclic Decomposition and `L²(ℕ × X, μ)` Equivalence -/

section SeparableDecomposition

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

/-- Recursive sequence of `P`-cyclic generators on a separable Hilbert space `H`, constructed by
projecting `TopologicalSpace.denseSeq H n` onto the orthogonal complement of the closed span of
earlier cyclic subspaces using `Submodule.starProjection`. -/
def spectralCyclicVec (P : ProjValMeasure X H) : ℕ → H
  | n =>
    ((⨆ k : Fin n,
      cyclicSubspace P (spectralCyclicVec P k.1)).topologicalClosure)ᗮ.starProjection
        (TopologicalSpace.denseSeq H n)

theorem spectralCyclicVec_def (P : ProjValMeasure X H) (n : ℕ) :
    spectralCyclicVec P n =
      ((⨆ k : Fin n,
        cyclicSubspace P (spectralCyclicVec P k.1)).topologicalClosure)ᗮ.starProjection
          (TopologicalSpace.denseSeq H n) := by
  conv_lhs => rw [spectralCyclicVec]

private lemma isOrtho_cyclicSubspace_spectralCyclicVec_of_lt (P : ProjValMeasure X H)
    {m n : ℕ} (hmn : m < n) :
    cyclicSubspace P (spectralCyclicVec P n) ⟂ cyclicSubspace P (spectralCyclicVec P m) := by
  let K : Submodule ℂ H :=
    (⨆ k : Fin n, cyclicSubspace P (spectralCyclicVec P k.1)).topologicalClosure
  have : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := IsClosed.completeSpace_coe
  have hmem : spectralCyclicVec P n ∈ Kᗮ := by
    rw [spectralCyclicVec_def P n]
    exact Kᗮ.starProjection_apply_mem (TopologicalSpace.denseSeq H n)
  have hle : cyclicSubspace P (spectralCyclicVec P m) ≤ K :=
    (le_iSup (fun k : Fin n ↦ cyclicSubspace P (spectralCyclicVec P k.1)) ⟨m, hmn⟩).trans
      (Submodule.le_topologicalClosure _)
  exact cyclicSubspace_isOrtho_of_mem_orthogonal_cyclicSubspace P
    (Submodule.orthogonal_le hle hmem)

/-- The cyclic subspaces `cyclicSubspace P (spectralCyclicVec P n)` are pairwise orthogonal. -/
theorem isOrtho_cyclicSubspace_spectralCyclicVec (P : ProjValMeasure X H) {m n : ℕ}
    (hmn : m ≠ n) :
    cyclicSubspace P (spectralCyclicVec P m) ⟂ cyclicSubspace P (spectralCyclicVec P n) := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (isOrtho_cyclicSubspace_spectralCyclicVec_of_lt P hlt).symm
  · exact absurd rfl hmn
  · exact isOrtho_cyclicSubspace_spectralCyclicVec_of_lt P hgt

/-- The subtype inclusions of `cyclicSubspace P (spectralCyclicVec P n)` form an
`OrthogonalFamily`. -/
theorem orthogonalFamily_cyclicSubspace_spectralCyclicVec (P : ProjValMeasure X H) :
    OrthogonalFamily ℂ (fun n : ℕ ↦ cyclicSubspace P (spectralCyclicVec P n))
      (fun n ↦ (cyclicSubspace P (spectralCyclicVec P n)).subtypeₗᵢ) :=
  fun _ _ hmn u v ↦ (isOrtho_cyclicSubspace_spectralCyclicVec P hmn).inner_eq u.2 v.2

/-- The cyclic `L²` isometries `cyclicIsometry P (spectralCyclicVec P n)` form an
`OrthogonalFamily`. -/
theorem orthogonalFamily_cyclicIsometry_spectralCyclicVec (P : ProjValMeasure X H) :
    OrthogonalFamily ℂ (fun n : ℕ ↦ Lp ℂ 2 (P.diag (spectralCyclicVec P n)))
      (fun n ↦ cyclicIsometry P (spectralCyclicVec P n)) :=
  fun _ _ hmn u v ↦ (isOrtho_cyclicSubspace_spectralCyclicVec P hmn).inner_eq
    (cyclicIsometry_mem_cyclicSubspace P _ u) (cyclicIsometry_mem_cyclicSubspace P _ v)

/-- The closed linear span of the pairwise orthogonal cyclic subspaces
`cyclicSubspace P (spectralCyclicVec P n)` is the entire separable Hilbert space `⊤`. -/
@[simp] theorem topologicalClosure_iSup_cyclicSubspace_spectralCyclicVec
    (P : ProjValMeasure X H) :
    (⨆ n : ℕ, cyclicSubspace P (spectralCyclicVec P n)).topologicalClosure = ⊤ := by
  let S : Submodule ℂ H :=
    (⨆ n : ℕ, cyclicSubspace P (spectralCyclicVec P n)).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have hd_mem (n : ℕ) : TopologicalSpace.denseSeq H n ∈ S := by
    let K : Submodule ℂ H :=
      (⨆ k : Fin n, cyclicSubspace P (spectralCyclicVec P k.1)).topologicalClosure
    have : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace K := IsClosed.completeSpace_coe
    have hK_le : K ≤ S := Submodule.topologicalClosure_minimal _
      (iSup_le fun k ↦
        (le_iSup (fun m : ℕ ↦ cyclicSubspace P (spectralCyclicVec P m)) k.1).trans
          (Submodule.le_topologicalClosure _)) hS_closed
    have h1 : K.starProjection (TopologicalSpace.denseSeq H n) ∈ S :=
      hK_le (K.starProjection_apply_mem _)
    have h2 : spectralCyclicVec P n ∈ S :=
      ((le_iSup (fun m : ℕ ↦ cyclicSubspace P (spectralCyclicVec P m)) n).trans
        (Submodule.le_topologicalClosure _)) (self_mem_cyclicSubspace P _)
    have hdecomp : TopologicalSpace.denseSeq H n =
        K.starProjection (TopologicalSpace.denseSeq H n) + spectralCyclicVec P n := by
      rw [spectralCyclicVec_def P n, K.starProjection_orthogonal_val, add_sub_cancel]
    rw [hdecomp]
    exact S.add_mem h1 h2
  rw [eq_top_iff]
  intro x _
  have hdense : closure (Set.range (TopologicalSpace.denseSeq H)) = Set.univ :=
    (TopologicalSpace.denseRange_denseSeq H).closure_eq
  have hsub : closure (Set.range (TopologicalSpace.denseSeq H)) ⊆ (S : Set H) :=
    closure_minimal (Set.range_subset_iff.mpr hd_mem) hS_closed
  exact hsub (hdense.symm ▸ Set.mem_univ x)

/-- The cyclic `L²` isometries `cyclicIsometry P (spectralCyclicVec P n)` exhibit a separable
Hilbert space `H` as the Hilbert direct sum of `Lp ℂ 2 (P.diag (spectralCyclicVec P n))`. -/
theorem isHilbertSum_cyclicIsometry_spectralCyclicVec (P : ProjValMeasure X H) :
    IsHilbertSum ℂ (fun n : ℕ ↦ Lp ℂ 2 (P.diag (spectralCyclicVec P n)))
      (fun n ↦ cyclicIsometry P (spectralCyclicVec P n)) := by
  refine IsHilbertSum.mk (orthogonalFamily_cyclicIsometry_spectralCyclicVec P) ?_
  simp_rw [range_cyclicIsometry]
  exact (topologicalClosure_iSup_cyclicSubspace_spectralCyclicVec P).symm.le

/-- The `SigmaFinite` direct-sum spectral multiplicity measure on `ℕ × X` associated with `P`. -/
@[expose] def spectralMultiplicityMeasure (P : ProjValMeasure X H) : Measure (ℕ × X) :=
  Measure.sum fun n : ℕ ↦ (P.diag (spectralCyclicVec P n)).map (Prod.mk n)

theorem spectralMultiplicityMeasure_def (P : ProjValMeasure X H) :
    spectralMultiplicityMeasure P =
      Measure.sum fun n : ℕ ↦ (P.diag (spectralCyclicVec P n)).map (Prod.mk n) :=
  (rfl)

/-- The direct-sum spectral multiplicity measure `spectralMultiplicityMeasure P` is `SigmaFinite`.
-/
instance instSigmaFiniteSpectralMultiplicityMeasure (P : ProjValMeasure X H) :
    SigmaFinite (spectralMultiplicityMeasure P) :=
  sigmaFinite_sum_map_prodMk _

/-- **Spectral multiplicity unitary equivalence**: canonical linear isometric equivalence from a
separable Hilbert space `H` onto `Lp ℂ 2 (spectralMultiplicityMeasure P)` on `ℕ × X`. -/
def spectralMultiplicityEquiv (P : ProjValMeasure X H) :
    H ≃ₗᵢ[ℂ] Lp ℂ 2 (spectralMultiplicityMeasure P) :=
  (isHilbertSum_cyclicIsometry_spectralCyclicVec P).linearIsometryEquiv.trans
    (lpSumProdEquiv (fun n : ℕ ↦ P.diag (spectralCyclicVec P n)))

theorem spectralMultiplicityEquiv_def (P : ProjValMeasure X H) :
    spectralMultiplicityEquiv P =
      (isHilbertSum_cyclicIsometry_spectralCyclicVec P).linearIsometryEquiv.trans
        (lpSumProdEquiv (fun n : ℕ ↦ P.diag (spectralCyclicVec P n))) :=
  (rfl)

/-- **Bounded-Borel intertwining theorem for `spectralMultiplicityEquiv`**: under
`spectralMultiplicityEquiv P`, every bounded Borel spectral integral `P.integral g` acts almost
everywhere on `ℕ × X` as multiplication by `z ↦ g z.2`. -/
theorem spectralMultiplicityEquiv_integral (P : ProjValMeasure X H)
    (g : BoundedBorelFunction X) (ψ : H) :
    spectralMultiplicityEquiv P (P.integral g ψ) =ᵐ[spectralMultiplicityMeasure P]
      fun z ↦ g z.2 * spectralMultiplicityEquiv P ψ z := by
  set hSum := isHilbertSum_cyclicIsometry_spectralCyclicVec P
  set E₁ := hSum.linearIsometryEquiv
  set u := E₁ ψ
  have hu_sum : HasSum (fun n : ℕ ↦ cyclicIsometry P (spectralCyclicVec P n) (u n)) ψ := by
    simpa [E₁, u] using hSum.hasSum_linearIsometryEquiv_symm u
  let v_fn : ∀ n : ℕ, Lp ℂ 2 (P.diag (spectralCyclicVec P n)) :=
    fun n ↦ (ProjValMeasure.mulIndicator (P.diag (spectralCyclicVec P n))).integral g (u n)
  have hv_mem : Memℓp v_fn 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hu_summ : Summable fun n : ℕ ↦ ‖u n‖ ^ 2 := by
      simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hu_summ.mul_left (‖g‖ ^ 2))
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖v_fn n‖
        ≤ ‖(ProjValMeasure.mulIndicator (P.diag (spectralCyclicVec P n))).integral g‖ * ‖u n‖ :=
          ((ProjValMeasure.mulIndicator _).integral g).le_opNorm (u n)
      _ ≤ ‖g‖ * ‖u n‖ := mul_le_mul_of_nonneg_right
          ((ProjValMeasure.mulIndicator _).norm_integral_le (norm_nonneg g) g.norm_coe_le_norm)
          (norm_nonneg _)
  let v : lp (fun n : ℕ ↦ Lp ℂ 2 (P.diag (spectralCyclicVec P n))) 2 := ⟨v_fn, hv_mem⟩
  have hv_sum : HasSum (fun n : ℕ ↦ cyclicIsometry P (spectralCyclicVec P n) (v n))
      (P.integral g ψ) := by
    have hmap := hu_sum.mapL (P.integral g)
    refine hmap.congr_fun fun n ↦ ?_
    exact (integral_cyclicIsometry_apply P (spectralCyclicVec P n) g (u n)).symm
  have hE₁_eq : E₁ (P.integral g ψ) = v := by
    apply E₁.symm.injective
    rw [E₁.symm_apply_apply]
    exact hv_sum.unique (hSum.hasSum_linearIsometryEquiv_symm v)
  rw [spectralMultiplicityEquiv_def P]
  change ⇑(lpSumProdEquiv _ (E₁ (P.integral g ψ))) =ᵐ[spectralMultiplicityMeasure P]
    fun z ↦ g z.2 * ⇑(lpSumProdEquiv _ u) z
  rw [hE₁_eq]
  have hv_coe := coeFn_lpSumProdEquiv (fun n ↦ P.diag (spectralCyclicVec P n)) v
  have hu_coe := coeFn_lpSumProdEquiv (fun n ↦ P.diag (spectralCyclicVec P n)) u
  refine hv_coe.trans ?_
  refine Filter.EventuallyEq.trans ?_
    (hu_coe.symm.mono fun z hz ↦ congrArg (fun w ↦ g z.2 * w) hz)
  exact (ae_sum_map_prodMk_iff
    (fun n ↦ P.diag (spectralCyclicVec P n))).mpr fun n ↦
    coeFn_mulIndicator_integral (P.diag (spectralCyclicVec P n)) g (u n)

/-- Spectral projections act under `spectralMultiplicityEquiv P` as multiplication by set
indicators in the second coordinate. -/
theorem spectralMultiplicityEquiv_proj (P : ProjValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) (ψ : H) :
    spectralMultiplicityEquiv P (P.proj B hB ψ) =ᵐ[spectralMultiplicityMeasure P]
      fun z ↦ B.indicator (fun _ ↦ (1 : ℂ)) z.2 * spectralMultiplicityEquiv P ψ z := by
  rw [← P.integral_indicator hB]
  simpa only [BoundedBorelFunction.indicator_apply, BoundedBorelFunction.coe_one, Pi.one_def]
    using spectralMultiplicityEquiv_integral P (BoundedBorelFunction.indicator B hB 1) ψ

end SeparableDecomposition

/-! ### 5. Unitary `C₀`-Group and Unbounded Self-Adjoint Multiplication Spectral Theorems -/

section RealGroupIntertwining

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]

/-- For any Borel projection-valued measure `P` on `ℝ` on a separable Hilbert space `H`, its
unitary `C₀`-group `P.pvmUnitaryGroup` acts under `spectralMultiplicityEquiv P` by multiplication
with `z ↦ exp(i t z.2)`. -/
theorem spectralMultiplicityEquiv_pvmUnitaryGroup (P : ProjValMeasure ℝ H) (t : ℝ) (ψ : H) :
    spectralMultiplicityEquiv P (P.pvmUnitaryGroup t ψ) =ᵐ[spectralMultiplicityMeasure P]
      fun z ↦ Complex.exp (Complex.I * (t : ℂ) * (z.2 : ℂ)) *
        spectralMultiplicityEquiv P ψ z := by
  rw [P.pvmUnitaryGroup_apply]
  simpa only [ProjValMeasure.expISymbol_apply] using
    spectralMultiplicityEquiv_integral P (ProjValMeasure.expISymbol t) ψ

end RealGroupIntertwining

section StoneMultiplication

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every unitary `C₀`-group `U` coincides with the spectral unitary group `pvmUnitaryGroup` of
the Borel spectral measure of its self-adjoint Stone generator `U.stoneGenerator hU`. -/
theorem eq_pvmUnitaryGroup_stoneGenerator {U : Semigroups.StronglyContinuousGroup H}
    (hU : U.IsUnitary) :
    U = ((U.stoneGenerator hU).realSpectralPVM (U.isSelfAdjoint_stoneGenerator hU)).pvmUnitaryGroup
    :=
  LinearPMap.eq_pvmUnitaryGroup_realSpectralPVM_of_complexGenerator_eq
    (U.isSelfAdjoint_stoneGenerator hU) hU (U.complexGenerator_eq_I_smul_stoneGenerator hU)

/-- **Stone's multiplication-operator representation of unitary `C₀`-groups**: for every unitary
`C₀`-group `U` on a separable complex Hilbert space `H`, there exist a `SigmaFinite` Borel measure
`μ` on `ℕ × ℝ`, a measurable function `f : ℕ × ℝ → ℝ`, and a unitary equivalence
`W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ` such that `W (U t ψ) =ᵐ[μ] fun x ↦ exp(i t f(x)) * W ψ x` for all `t : ℝ`
and `ψ : H`. -/
theorem exists_unitaryEquiv_lp_exp [SeparableSpace H] {U : Semigroups.StronglyContinuousGroup H}
    (hU : U.IsUnitary) :
    ∃ (μ : Measure (ℕ × ℝ)) (_ : SigmaFinite μ) (f : ℕ × ℝ → ℝ) (_ : Measurable f)
      (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
      ∀ (t : ℝ) (ψ : H),
        W (U t ψ) =ᵐ[μ] fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) * W ψ x := by
  let P := (U.stoneGenerator hU).realSpectralPVM (U.isSelfAdjoint_stoneGenerator hU)
  refine ⟨spectralMultiplicityMeasure P, inferInstance, Prod.snd, measurable_snd,
    spectralMultiplicityEquiv P, fun t ψ ↦ ?_⟩
  have hUeq : U t ψ = P.pvmUnitaryGroup t ψ :=
    congrArg (fun G : Semigroups.StronglyContinuousGroup H ↦ G t ψ)
      (eq_pvmUnitaryGroup_stoneGenerator hU)
  rw [hUeq]
  exact spectralMultiplicityEquiv_pvmUnitaryGroup P t ψ

end StoneMultiplication

section SelfAdjointMultiplication

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_of_resolvent_neg_I_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {T₁ T₂ : K →ₗ.[ℂ] K}
    (h₁ : -Complex.I ∈ T₁.resolventSet) (h₂ : -Complex.I ∈ T₂.resolventSet)
    (hres : T₁.resolvent (-Complex.I) = T₂.resolvent (-Complex.I)) :
    T₁ = T₂ := by
  have hdom : T₁.domain = T₂.domain := by
    ext u; constructor
    · intro hu
      have heq : u = T₁.resolvent (-Complex.I) ((-Complex.I) • u - T₁ ⟨u, hu⟩) :=
        (LinearPMap.resolvent_smul_sub_apply h₁ ⟨u, hu⟩).symm
      rw [heq, hres]
      exact LinearPMap.resolvent_mem_domain h₂ _
    · intro hu
      have heq : u = T₂.resolvent (-Complex.I) ((-Complex.I) • u - T₂ ⟨u, hu⟩) :=
        (LinearPMap.resolvent_smul_sub_apply h₂ ⟨u, hu⟩).symm
      rw [heq, ← hres]
      exact LinearPMap.resolvent_mem_domain h₁ _
  refine LinearPMap.ext hdom fun u hu₁ hu₂ ↦ ?_
  set y₁ : K := (-Complex.I) • u - T₁ ⟨u, hu₁⟩
  set y₂ : K := (-Complex.I) • u - T₂ ⟨u, hu₂⟩
  have hRy₁ : T₂.resolvent (-Complex.I) y₁ = u := by
    rw [← hres]; exact LinearPMap.resolvent_smul_sub_apply h₁ ⟨u, hu₁⟩
  have hRy₂ : T₂.resolvent (-Complex.I) y₂ = u :=
    LinearPMap.resolvent_smul_sub_apply h₂ ⟨u, hu₂⟩
  let x₁ : T₂.domain := ⟨T₂.resolvent (-Complex.I) y₁, LinearPMap.resolvent_mem_domain h₂ y₁⟩
  let x₂ : T₂.domain := ⟨T₂.resolvent (-Complex.I) y₂, LinearPMap.resolvent_mem_domain h₂ y₂⟩
  have hx : x₁ = x₂ := Subtype.ext (hRy₁.trans hRy₂.symm)
  have hs₁ : (-Complex.I) • (x₁ : K) - T₂ x₁ = y₁ := LinearPMap.smul_sub_apply_resolvent h₂ y₁
  have hs₂ : (-Complex.I) • (x₂ : K) - T₂ x₂ = y₂ := LinearPMap.smul_sub_apply_resolvent h₂ y₂
  rw [hx] at hs₁
  have hy_eq : y₁ = y₂ := hs₁.symm.trans hs₂
  calc T₁ ⟨u, hu₁⟩ = (-Complex.I) • u - y₁ := (sub_sub_self ((-Complex.I) • u) _).symm
    _ = (-Complex.I) • u - y₂ := by rw [hy_eq]
    _ = T₂ ⟨u, hu₂⟩ := sub_sub_self ((-Complex.I) • u) _

/-- **Unbounded self-adjoint multiplication-operator spectral theorem (explicit form)**: for any
self-adjoint partial linear operator `A` on a separable complex Hilbert space `H`, conjugating `A`
by `spectralMultiplicityEquiv (A.realSpectralPVM hA)` yields the maximal real multiplication
operator `MeasureTheory.mulRealLp (spectralMultiplicityMeasure (A.realSpectralPVM hA)) Prod.snd` on
`ℕ × ℝ`. -/
theorem unitaryConj_spectralMultiplicityEquiv_eq_mulRealLp [SeparableSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    LinearPMap.unitaryConj (spectralMultiplicityEquiv (A.realSpectralPVM hA)) A =
      MeasureTheory.mulRealLp (spectralMultiplicityMeasure (A.realSpectralPVM hA)) Prod.snd := by
  let P := A.realSpectralPVM hA
  let W := spectralMultiplicityEquiv P
  let μ := spectralMultiplicityMeasure P
  have hT₁ : IsSelfAdjoint (LinearPMap.unitaryConj W A) := LinearPMap.isSelfAdjoint_unitaryConj hA
  have hT₂ : IsSelfAdjoint (MeasureTheory.mulRealLp μ Prod.snd) :=
    MeasureTheory.isSelfAdjoint_mulRealLp μ Prod.snd measurable_snd.aemeasurable
  have hz : (-Complex.I).im ≠ 0 := by simp
  refine eq_of_resolvent_neg_I_eq hT₁.neg_I_mem_resolventSet hT₂.neg_I_mem_resolventSet ?_
  ext1 g
  rw [LinearPMap.resolvent_eq_integral_realSpectralPVM hT₁ hz,
    LinearPMap.realSpectralPVM_unitaryConj W hA,
    TauCeti.ProjValMeasure.integral_unitaryConj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  refine Lp.ext ?_
  have h1 := spectralMultiplicityEquiv_integral P
    (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hz) (W.symm g)
  have h2 := MeasureTheory.resolvent_mulRealLp_apply_ae_of_im_ne_zero μ Prod.snd
    measurable_snd.aemeasurable hz g
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, W.apply_symm_apply, TauCeti.ProjValMeasure.resolventSymbol_apply, hz2]

/-- **Unbounded self-adjoint multiplication-operator spectral theorem**: every self-adjoint
unbounded operator `A` on a separable complex Hilbert space `H` is unitarily equivalent to a
maximal real multiplication operator `MeasureTheory.mulRealLp μ f` on `Lp ℂ 2 μ` for a
`SigmaFinite` Borel measure `μ` on `ℕ × ℝ` and a measurable function `f : ℕ × ℝ → ℝ`. -/
theorem exists_unitaryEquiv_mulRealLp [SeparableSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ∃ (μ : Measure (ℕ × ℝ)) (_ : SigmaFinite μ) (f : ℕ × ℝ → ℝ) (_ : Measurable f)
      (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
      LinearPMap.unitaryConj W A = MeasureTheory.mulRealLp μ f :=
  ⟨spectralMultiplicityMeasure (A.realSpectralPVM hA), inferInstance, Prod.snd, measurable_snd,
    spectralMultiplicityEquiv (A.realSpectralPVM hA),
    unitaryConj_spectralMultiplicityEquiv_eq_mulRealLp hA⟩

end SelfAdjointMultiplication

/-! ### 6. Infinite-Dimensional Unbounded Witness and Hypothesis Sharpness -/

section WitnessesAndSharpness

/-- **Infinite-dimensional unbounded witness**: on `ℓ²(ℕ, ℂ)` (which is nontrivial, separable, and
infinite-dimensional over `ℂ`), there exists an unbounded (`domain ≠ ⊤`) self-adjoint operator `A`
whose spectral unitary `C₀`-group `U` and operator `A` are simultaneously diagonalized on
`Lp ℂ 2 μ` for a `SigmaFinite` measure `μ : Measure (ℕ × ℝ)`. -/
private theorem exists_unbounded_lp_spectralMultiplicity_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    Nontrivial H ∧
      SeparableSpace H ∧
      ¬ FiniteDimensional ℂ H ∧
      ∃ (A : H →ₗ.[ℂ] H),
        IsSelfAdjoint A ∧
        A.domain ≠ ⊤ ∧
        ∃ (U : TauCeti.Semigroups.StronglyContinuousGroup H) (_ : U.IsUnitary)
          (μ : Measure (ℕ × ℝ)) (_ : SigmaFinite μ) (f : ℕ × ℝ → ℝ) (_ : Measurable f)
          (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
          LinearPMap.unitaryConj W A = MeasureTheory.mulRealLp μ f ∧
            ∀ (t : ℝ) (ψ : H),
              W (U t ψ) =ᵐ[μ]
                fun z ↦ Complex.exp (Complex.I * (t : ℂ) * (f z : ℂ)) * W ψ z := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let A : H →ₗ.[ℂ] H := MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (((2 : ℝ) ^ n : ℝ) : ℂ))
  have hsep : SeparableSpace H := lp.separableSpace (p := 2) ENNReal.ofNat_ne_top
  have hnontriv : Nontrivial H := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h0 ↦ by
    have := congrArg (fun v : H ↦ v 0) h0
    simp at this⟩⟩
  have hinf : ¬ FiniteDimensional ℂ H := fun _ ↦ by
    have : Finite ℕ :=
      (lp.linearIndependent_single_one (p := 2) (ι := ℕ) (𝕜 := ℂ)).finite_of_isNoetherian
    exact not_finite ℕ
  have hA : IsSelfAdjoint A :=
    MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ (2 : ℝ) ^ n)
  have hdom_ne : A.domain ≠ ⊤ := by
    intro htop
    have hu_mem : Memℓp (fun n : ℕ ↦ ((2 : ℂ)⁻¹ ^ n)) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hgeom : (fun n : ℕ ↦ ‖((2 : ℂ)⁻¹ ^ n)‖ ^ 2) = fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
        ext n
        rw [norm_pow, norm_inv, Complex.norm_ofNat, ← pow_mul, mul_comm n 2, pow_mul]
        congr 1
        norm_num
      rw [hgeom]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    let u : H := ⟨fun n : ℕ ↦ ((2 : ℂ)⁻¹ ^ n), hu_mem⟩
    have huA : u ∈ A.domain := htop.symm ▸ Submodule.mem_top
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at huA
    have hone : (fun n : ℕ ↦ ‖(((2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ 2 * ‖(u : ℕ → ℂ) n‖ ^ 2) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      change ‖(((2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ 2 * ‖((2 : ℂ)⁻¹ ^ n)‖ ^ 2 = 1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, norm_inv,
        Complex.norm_ofNat, ← mul_pow, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_pow]
    rw [hone] at huA
    exact zero_ne_one (tendsto_nhds_unique huA.tendsto_atTop_zero tendsto_const_nhds)
  let P := A.realSpectralPVM hA
  refine ⟨hnontriv, hsep, hinf, A, hA, hdom_ne, P.pvmUnitaryGroup, P.isUnitary_pvmUnitaryGroup,
    spectralMultiplicityMeasure P, inferInstance, Prod.snd, measurable_snd,
    spectralMultiplicityEquiv P, unitaryConj_spectralMultiplicityEquiv_eq_mulRealLp hA,
    fun t ψ ↦ spectralMultiplicityEquiv_pvmUnitaryGroup P t ψ⟩

private lemma isClosed_span_singleton_hilbert {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] (v : H₀) :
    IsClosed ((ℂ ∙ v : Submodule ℂ H₀) : Set H₀) := by
  have heq : (ℂ ∙ v : Submodule ℂ H₀) = (ℂ ∙ v)ᗮᗮ := by
    refine le_antisymm (Submodule.le_orthogonal_orthogonal _) fun w hw ↦ ?_
    by_cases hv : v = 0
    · subst hv; simpa using hw
    · have hv_sq : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
      let c : ℂ := (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪v, w⟫_ℂ)
      let u : H₀ := w - c • v
      have hu_orth : u ∈ (ℂ ∙ v)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        simp only [u, c, inner_sub_right, inner_smul_right, mul_assoc]
        rw [show ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) by simp [inner_self_eq_norm_sq_to_K]]
        have hc_cancel :
            ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * (⟪v, w⟫_ℂ * ((‖v‖ ^ 2 : ℝ) : ℂ)) = ⟪v, w⟫_ℂ := by
          rw [mul_comm ⟪v, w⟫_ℂ, ← mul_assoc,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hv_sq), one_mul]
        rw [hc_cancel, sub_self]
      have hu_self : ⟪u, u⟫_ℂ = 0 := by
        have h1 : ⟪u, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hw u hu_orth
        have h2 : ⟪u, c • v⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' _ _).mp hu_orth (c • v) (Submodule.smul_mem _ c
            (Submodule.mem_span_singleton_self v))
        rw [show ⟪u, u⟫_ℂ = ⟪u, w⟫_ℂ - ⟪u, c • v⟫_ℂ from inner_sub_right u w (c • v), h1, h2,
          sub_zero]
      have hw_eq : w = c • v := sub_eq_zero.mp (inner_self_eq_zero.mp hu_self)
      rw [hw_eq]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  rw [heq]
  exact Submodule.isClosed_orthogonal _

private lemma cyclicSubspace_dirac (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (x₀ : ℝ) (v : H₀) :
    cyclicSubspace (ProjValMeasure.dirac x₀ H₀) v = ℂ ∙ v := by
  rw [cyclicSubspace_eq_closure_span_proj]
  have hspan : Submodule.span ℂ
      {w : H₀ | ∃ (B : Set ℝ) (hB : MeasurableSet B),
        w = (ProjValMeasure.dirac x₀ H₀).proj B hB v} = ℂ ∙ v := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨B, hB, rfl⟩
      by_cases hx : x₀ ∈ B
      · rw [ProjValMeasure.dirac_proj_of_mem hB hx, ContinuousLinearMap.id_apply]
        exact Submodule.mem_span_singleton_self v
      · rw [ProjValMeasure.dirac_proj_of_notMem hB hx, zero_apply]
        exact Submodule.zero_mem _
    · rintro _ rfl
      exact Submodule.subset_span ⟨Set.univ, MeasurableSet.univ, by simp⟩
  rw [hspan]
  exact (isClosed_span_singleton_hilbert v).submodule_topologicalClosure_eq

/-- **Sharpness of multiplicity `ℕ` vs. single-vector cyclicity**: on `EuclideanSpace ℂ (Fin 2)`,
the Dirac spectral measure `ProjValMeasure.dirac 0` has degenerate multiplicity `2`, so **no**
single vector is `P`-cyclic (`¬ ∃ v, P.IsCyclicVector v`), yet `spectralMultiplicityEquiv` still
constructs a unitary equivalence onto `Lp ℂ 2 μ` on `ℕ × ℝ` diagonalizing `P.integral`. -/
theorem exists_not_isCyclicVector_dirac_euclideanSpace :
    let E := EuclideanSpace ℂ (Fin 2)
    let P : ProjValMeasure ℝ E := ProjValMeasure.dirac 0 E
    Nontrivial E ∧
      (∀ v : E, cyclicSubspace P v = ℂ ∙ v) ∧
      (¬ ∃ v : E, P.IsCyclicVector v) ∧
      ∃ (μ : Measure (ℕ × ℝ)) (_ : SigmaFinite μ) (W : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
        ∀ (g : BoundedBorelFunction ℝ) (ψ : E),
          W (P.integral g ψ) =ᵐ[μ] fun z ↦ g z.2 * W ψ z := by
  let E := EuclideanSpace ℂ (Fin 2)
  let P : ProjValMeasure ℝ E := ProjValMeasure.dirac 0 E
  refine ⟨inferInstance, cyclicSubspace_dirac E 0, ?_, spectralMultiplicityMeasure P,
    inferInstance, spectralMultiplicityEquiv P, spectralMultiplicityEquiv_integral P⟩
  rintro ⟨v, hv⟩
  rw [isCyclicVector_iff_cyclicSubspace_eq_top P] at hv
  have hv' : (ℂ ∙ v : Submodule ℂ E) = ⊤ := (cyclicSubspace_dirac E 0 v).symm.trans hv
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hv'.symm ▸ (Submodule.mem_top : e₀ ∈ ⊤))
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hv'.symm ▸ (Submodule.mem_top : e₁ ∈ ⊤))
  have hc₀_0 : c₀ * v.ofLp 0 = 1 := congrArg (fun w : E ↦ w.ofLp 0) hc₀
  have hc₀_1 : c₀ * v.ofLp 1 = 0 := congrArg (fun w : E ↦ w.ofLp 1) hc₀
  have hc₁_1 : c₁ * v.ofLp 1 = 1 := congrArg (fun w : E ↦ w.ofLp 1) hc₁
  have hc₀_ne : c₀ ≠ 0 := left_ne_zero_of_mul_eq_one hc₀_0
  have hv1 : v.ofLp 1 = 0 := (mul_eq_zero.mp hc₀_1).resolve_left hc₀_ne
  rw [hv1, mul_zero] at hc₁_1
  exact zero_ne_one hc₁_1

/-- **Sharpness of `[SeparableSpace H]`**: the Hilbert space `ℓ²(ℝ, ℂ)` is nontrivial and not
separable, and for `ProjValMeasure.dirac (0 : ℝ)` no countable sequence `ξ : ℕ → ℓ²(ℝ, ℂ)` has
cyclic subspaces with dense span. -/
theorem not_separableSpace_lp_real_and_not_exists_countable_cyclicSubspace_eq_top :
    let H := lp (fun _ : ℝ ↦ ℂ) 2
    let P : ProjValMeasure ℝ H := ProjValMeasure.dirac 0 H
    Nontrivial H ∧
      ¬ SeparableSpace H ∧
      ¬ ∃ ξ : ℕ → H, (⨆ n : ℕ, cyclicSubspace P (ξ n)).topologicalClosure = ⊤ := by
  let H := lp (fun _ : ℝ ↦ ℂ) 2
  let P : ProjValMeasure ℝ H := ProjValMeasure.dirac 0 H
  have hnontriv : Nontrivial H := ⟨⟨lp.single 2 (0 : ℝ) (1 : ℂ), 0, fun h0 ↦ by
    have := congrArg (fun v : H ↦ v 0) h0
    simp at this⟩⟩
  have hnot_sep : ¬ SeparableSpace H := by
    intro hsep
    obtain ⟨D, hD_cnt, hD_dense⟩ := hsep.exists_countable_dense
    have hball (r : ℝ) : ∃ d : D, dist (lp.single 2 r (1 : ℂ) : H) d.1 < (1 / 2 : ℝ) := by
      obtain ⟨d, hball_mem, hdD⟩ := Metric.dense_iff.mp hD_dense (lp.single 2 r (1 : ℂ)) (1 / 2)
        (by norm_num)
      exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball, dist_comm] using hball_mem⟩
    choose q hq using hball
    have hinj : Function.Injective q := fun r s hrs ↦ by
      by_contra hne
      have hdist_le : dist (lp.single 2 r (1 : ℂ) : H) (lp.single 2 s (1 : ℂ)) < 1 := by
        calc dist (lp.single 2 r (1 : ℂ) : H) (lp.single 2 s (1 : ℂ))
            ≤ dist (lp.single 2 r (1 : ℂ) : H) (q r).1 +
                dist (q r).1 (lp.single 2 s (1 : ℂ) : H) := dist_triangle ..
          _ = dist (lp.single 2 r (1 : ℂ) : H) (q r).1 +
                dist (lp.single 2 s (1 : ℂ) : H) (q s).1 := by rw [hrs, dist_comm (q s).1]
          _ < 1 / 2 + 1 / 2 := add_lt_add (hq r) (hq s)
          _ = 1 := add_halves 1
      have hsq : ‖(lp.single 2 r (1 : ℂ) : H) - lp.single 2 s (1 : ℂ)‖ ^ 2 = 2 := by
        classical
        have horth : ⟪(lp.single 2 r (1 : ℂ) : H), -(lp.single 2 s (1 : ℂ) : H)⟫_ℂ = 0 := by
          rw [inner_neg_right, lp.inner_single_left, lp.single_apply,
            Pi.single_eq_of_ne hne, inner_zero_right, neg_zero]
        rw [sub_eq_add_neg, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
          norm_neg, lp.norm_single zero_lt_two, lp.norm_single zero_lt_two, norm_one]
        norm_num
      rw [dist_eq_norm] at hdist_le
      have hlt : ‖(lp.single 2 r (1 : ℂ) : H) - lp.single 2 s (1 : ℂ)‖ ^ 2 < 1 ^ 2 :=
        sq_lt_sq₀ (norm_nonneg _) (by norm_num) |>.mpr hdist_le
      linarith
    have : Countable ↥D := hD_cnt.to_subtype
    have : Countable ℝ := hinj.countable
    have hvol0 : (volume : Measure ℝ) (Set.Icc 0 1) = 0 :=
      (Set.to_countable (Set.Icc (0 : ℝ) 1)).measure_zero volume
    rw [Real.volume_Icc] at hvol0
    norm_num at hvol0
  refine ⟨hnontriv, hnot_sep, ?_⟩
  rintro ⟨ξ, htop⟩
  apply hnot_sep
  have hle : (⨆ n : ℕ, cyclicSubspace P (ξ n)) ≤ Submodule.span ℂ (Set.range ξ) :=
    iSup_le fun n ↦ by
      change cyclicSubspace (ProjValMeasure.dirac 0 H) (ξ n) ≤ Submodule.span ℂ (Set.range ξ)
      rw [cyclicSubspace_dirac H 0 (ξ n)]
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨n, rfl⟩)
  have htop' : (Submodule.span ℂ (Set.range ξ)).topologicalClosure = ⊤ :=
    top_unique (htop.symm.le.trans (Submodule.topologicalClosure_mono hle))
  have hsep_set : TopologicalSpace.IsSeparable
      (((Submodule.span ℂ (Set.range ξ)).topologicalClosure : Submodule ℂ H) : Set H) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((Set.countable_range ξ).isSeparable.span (R := ℂ)).closure
  rw [htop', Submodule.top_coe, TopologicalSpace.isSeparable_univ_iff] at hsep_set
  exact hsep_set

end WitnessesAndSharpness

end PaperLib.SpectralMultiplicity
