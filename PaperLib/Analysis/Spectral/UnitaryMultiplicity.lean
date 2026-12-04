/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.UnitarySpectralPVM
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Simple and Continuous Unitary Spectrum and Ergodic Koopman Operators

Spectral-multiplicity and continuous-spectrum theory for unitary operators `U : H ≃ₗᵢ[ℂ] H` on a
complex Hilbert space `H` via `MeasureTheory.unitaryEquivSpectralPVM U`:

1. **Simple unitary spectrum (`HasSimpleUnitarySpectrum`)**: unitary conjugacy invariance, the
   Laurent-span characterization of cyclic vectors, the circle multiplication-model
   characterization `mulCircleEquiv σ`, and a monotone cyclic-subspace criterion
   (`exists_isCyclicVector_of_monotone_cyclicSubspace`,
   `hasSimpleUnitarySpectrum_of_monotone_cyclicSubspace`).
2. **Continuous unitary spectrum (`HasContinuousUnitarySpectrum`)**: unitary conjugacy invariance,
   atomless diagonal spectral measures, the eigenspace projection characterization, equivalence
   with having no nonzero eigenvectors, preservation of cyclicity under nonzero Laurent
   polynomial operators (`isCyclicVector_laurentSum_of_continuous`), continuous spectrum of
   infinite-measure ergodic Koopman operators, and witness
   `not_hasContinuousUnitarySpectrum_refl_complex`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Section VII.2.
* M. Queffélec, *Substitution Dynamical Systems — Spectral Analysis*, 2nd ed., LNM 1294,
  Springer (2010), Chapter 2.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti PaperLib.SpectralMultiplicity
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace MeasureTheory

/-! ### Private Circle and Cyclic-Subspace Helpers -/

private local instance instFactTwoPiPosUM : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma sphere_coe_ne_zero (z : Metric.sphere (0 : ℂ) 1) : (z : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero)

private def circleIdCMap : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def circleZPowCMap (k : ℤ) : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩

private lemma homeomorphCircle'_zpow_eq_fourier (k : ℤ) (x : AddCircle (2 * π)) :
    ((AddCircle.homeomorphCircle' x : Circle) : ℂ) ^ k = fourier (T := 2 * π) k x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul,
      fourier_coe_apply]
    congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]

private lemma span_circleZPowCMap_closure_eq_top :
    (Submodule.span ℂ (Set.range circleZPowCMap)).topologicalClosure = ⊤ := by
  let h : AddCircle (2 * π) ≃ₜ Metric.sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  let Φ : C(Metric.sphere (0 : ℂ) 1, ℂ) ≃ₗᵢ[ℂ] C(AddCircle (2 * π), ℂ) :=
    { toFun := fun f ↦ f.comp ⟨h, h.continuous⟩
      invFun := fun g ↦ g.comp ⟨h.symm, h.symm.continuous⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by
        rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
        exact h.surjective.iSup_comp fun z ↦ ‖f z‖ }
  rw [eq_top_iff]; intro f _
  have hmem :
      Φ f ∈ (Submodule.span ℂ (Set.range (fourier (T := 2 * π)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  have himg : Φ '' (Submodule.span ℂ (Set.range circleZPowCMap) : Set _) =
      (Submodule.span ℂ (Set.range (fourier (T := 2 * π))) : Set _) := by
    have hmap : (Submodule.span ℂ (Set.range circleZPowCMap)).map Φ.toLinearMap =
        Submodule.span ℂ (Set.range (fourier (T := 2 * π))) := by
      rw [Submodule.map_span]; congr 1; ext g
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦
          (homeomorphCircle'_zpow_eq_fourier k x).symm⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦ homeomorphCircle'_zpow_eq_fourier k x⟩⟩
    rw [← hmap]; rfl
  have hcl := Φ.toHomeomorph.image_closure (Submodule.span ℂ (Set.range circleZPowCMap) : Set _)
  change Φ '' closure _ = closure (Φ '' _) at hcl
  have hmem' : Φ f ∈ Φ '' closure (Submodule.span ℂ (Set.range circleZPowCMap) : Set _) := by
    rw [hcl, himg]; exact hmem
  rcases hmem' with ⟨f', hf', hff'⟩; rwa [← Φ.injective hff']

private lemma cyclicSubspace_le_of_mem {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjValMeasure X H) {w ξ : H} (hw : w ∈ cyclicSubspace P ξ) :
    cyclicSubspace P w ≤ cyclicSubspace P ξ := by
  rw [cyclicSubspace_def P]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_cyclicSubspace P ξ)
  rintro _ ⟨f, rfl⟩; exact integral_mem_cyclicSubspace P ξ f hw

private lemma norm_inv_le_of_inv_le_norm {x : ℂ} {n : ℕ} (hx : (n + 1 : ℝ)⁻¹ ≤ ‖x‖) :
    ‖x⁻¹‖ ≤ (n + 1 : ℝ) := by
  rw [norm_inv]
  exact (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) hx)).mpr
    (by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < n + 1)).mp hx)

/-! ### 1. Simple Unitary Spectrum -/

section SimpleSpectrum

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A unitary operator `U : H ≃ₗᵢ[ℂ] H` has **simple unitary spectrum** if its projection-valued
spectral measure admits a cyclic vector `ξ : H`. -/
def HasSimpleUnitarySpectrum (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ ξ : H, (unitaryEquivSpectralPVM U).IsCyclicVector ξ

/-- Definitional unfolding of `MeasureTheory.HasSimpleUnitarySpectrum`. -/
lemma hasSimpleUnitarySpectrum_def (U : H ≃ₗᵢ[ℂ] H) :
    HasSimpleUnitarySpectrum U = (∃ ξ : H, (unitaryEquivSpectralPVM U).IsCyclicVector ξ) := by rfl

/-- Characterization of `MeasureTheory.HasSimpleUnitarySpectrum`. -/
theorem hasSimpleUnitarySpectrum_iff (U : H ≃ₗᵢ[ℂ] H) :
    HasSimpleUnitarySpectrum U ↔ ∃ ξ : H, (unitaryEquivSpectralPVM U).IsCyclicVector ξ := by rfl

/-- Unitary conjugacy invariance of simple unitary spectrum. -/
theorem hasSimpleUnitarySpectrum_iff_of_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) :
    HasSimpleUnitarySpectrum U ↔ HasSimpleUnitarySpectrum V := by
  rw [hasSimpleUnitarySpectrum_iff, hasSimpleUnitarySpectrum_iff,
    unitaryEquivSpectralPVM_eq_unitaryConj W hW]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨W ξ, hξ.unitaryConj W⟩,
    fun ⟨η, hη⟩ ↦ ⟨W.symm η, (ProjValMeasure.isCyclicVector_unitaryConj_iff _ W η).mp hη⟩⟩

/-- **Laurent-span characterization of cyclic vectors**: `ξ : H` is cyclic for the spectral PVM
of `U : H ≃ₗᵢ[ℂ] H` if and only if the closed linear span of `{U^k ξ | k ∈ ℤ}` is all of `H`.
-/
theorem isCyclicVector_unitaryEquivSpectralPVM_iff_closure_span_zpow
    (U : H ≃ₗᵢ[ℂ] H) (ξ : H) :
    (unitaryEquivSpectralPVM U).IsCyclicVector ξ ↔
      (Submodule.span ℂ
        (Set.range fun k : ℤ ↦ unitaryEquivZPow U k ξ)).topologicalClosure = ⊤ := by
  set P := unitaryEquivSpectralPVM U
  set L := (Submodule.span ℂ (Set.range fun k : ℤ ↦ unitaryEquivZPow U k ξ)).topologicalClosure
  rw [isCyclicVector_iff_cyclicSubspace_eq_top P]
  constructor
  · intro htop
    have hcont_eval : Continuous fun f : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦
        P.integral (BoundedBorelFunction.ofContinuousMap f) ξ :=
      (ContinuousLinearMap.apply ℂ H ξ).continuous.comp
        (P.continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous)
    have hC_mem : ∀ f : C(Metric.sphere (0 : ℂ) 1, ℂ),
        P.integral (BoundedBorelFunction.ofContinuousMap f) ξ ∈ L := by
      let W : Submodule ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) := L.comap
        { toFun := fun f ↦ P.integral (BoundedBorelFunction.ofContinuousMap f) ξ
          map_add' := fun f g ↦ by rw [map_add, map_add, add_apply]
          map_smul' := fun c f ↦ by rw [map_smul, map_smul, smul_apply, RingHom.id_apply] }
      have hspan : Submodule.span ℂ (Set.range circleZPowCMap) ≤ W :=
        Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ by
          subst hk
          have hzk : P.integral (BoundedBorelFunction.ofContinuousMap (circleZPowCMap k)) ξ =
              unitaryEquivZPow U k ξ :=
            congrArg (fun T : H →L[ℂ] H ↦ T ξ) (unitaryEquivSpectralPVM_integral_zpow U k)
          change P.integral (BoundedBorelFunction.ofContinuousMap (circleZPowCMap k)) ξ ∈ L
          rw [hzk]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
      have hW_top : W = ⊤ := eq_top_iff.mpr <| span_circleZPowCMap_closure_eq_top ▸
        Submodule.topologicalClosure_minimal _ hspan
          ((Submodule.isClosed_topologicalClosure _).preimage hcont_eval)
      intro f; exact show f ∈ W by rw [hW_top]; trivial
    have hLp_mem : ∀ u : Lp ℂ 2 (P.diag ξ), cyclicIsometry P ξ u ∈ L := fun u ↦
      (ContinuousMap.toLp_denseRange (α := Metric.sphere (0 : ℂ) 1) (E := ℂ) (𝕜 := ℂ)
        (μ := P.diag ξ) (p := 2) (by norm_num)).induction_on u
        ((Submodule.isClosed_topologicalClosure _).preimage (cyclicIsometry P ξ).continuous)
        fun f ↦ by
          rw [cyclicIsometry_apply_of_ae_eq P ξ (f := BoundedBorelFunction.ofContinuousMap f) (by
            filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (P.diag ξ) f] with z hz
            rw [BoundedBorelFunction.ofContinuousMap_apply]; exact hz)]
          exact hC_mem f
    rw [eq_top_iff, ← htop, ← range_cyclicIsometry P ξ]; rintro _ ⟨u, rfl⟩; exact hLp_mem u
  · intro hL; rw [eq_top_iff, ← hL]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ ?_)
      (isClosed_cyclicSubspace P ξ)
    subst hk
    change (unitaryEquivZPow U k : H →L[ℂ] H) ξ ∈ cyclicSubspace P ξ
    rw [← congrArg (fun T : H →L[ℂ] H ↦ T ξ) (unitaryEquivSpectralPVM_integral_zpow U k)]
    exact mem_cyclicSubspace_integral P ξ _

/-- **Multiplication-model characterization of simple unitary spectrum**: `U : H ≃ₗᵢ[ℂ] H` has
simple unitary spectrum if and only if it is unitarily equivalent to `mulCircleEquiv σ` on
`Lp ℂ 2 σ` for some finite Borel measure `σ` on `Metric.sphere (0 : ℂ) 1`. -/
theorem hasSimpleUnitarySpectrum_iff_exists_mulCircleEquiv (U : H ≃ₗᵢ[ℂ] H) :
    HasSimpleUnitarySpectrum U ↔
      ∃ (σ : Measure (Metric.sphere (0 : ℂ) 1)), IsFiniteMeasure σ ∧
        ∃ W : H ≃ₗᵢ[ℂ] Lp ℂ 2 σ, ∀ v, W (U v) = mulCircleEquiv σ (W v) := by
  constructor
  · rintro ⟨ξ, hξ⟩; set P := unitaryEquivSpectralPVM U
    refine ⟨P.diag ξ, inferInstance, ?_⟩
    have hsurj : Function.Surjective (cyclicIsometry P ξ) := fun w ↦ by
      have hw : w ∈ LinearMap.range (cyclicIsometry P ξ).toLinearMap := by
        rw [range_cyclicIsometry P ξ, (isCyclicVector_iff_cyclicSubspace_eq_top P ξ).mp hξ]
        trivial
      exact hw
    let Winv : Lp ℂ 2 (P.diag ξ) ≃ₗᵢ[ℂ] H :=
      LinearIsometryEquiv.ofSurjective (cyclicIsometry P ξ) hsurj
    refine ⟨Winv.symm, fun v ↦ Winv.injective ?_⟩
    rw [Winv.apply_symm_apply]
    have hstep : U (Winv (Winv.symm v)) = Winv (mulCircleEquiv (P.diag ξ) (Winv.symm v)) := by
      change (U : H →L[ℂ] H) (cyclicIsometry P ξ (Winv.symm v)) =
        cyclicIsometry P ξ (mulCircleEquiv (P.diag ξ) (Winv.symm v))
      rw [← unitaryEquivSpectralPVM_integral_id U]
      refine integral_cyclicIsometry_of_ae_eq P ξ
        (BoundedBorelFunction.ofContinuousMap ⟨Subtype.val, continuous_subtype_val⟩) ?_
      filter_upwards [coeFn_mulCircleEquiv (P.diag ξ) (Winv.symm v)] with z hz
      rw [BoundedBorelFunction.ofContinuousMap_apply]; exact hz
    simpa [Winv.apply_symm_apply] using hstep
  · rintro ⟨σ, hfin, W, hW⟩
    rw [hasSimpleUnitarySpectrum_iff_of_intertwines W hW, hasSimpleUnitarySpectrum_iff]
    refine ⟨Lp.const 2 σ (1 : ℂ), ?_⟩
    rw [isCyclicVector_iff_cyclicSubspace_eq_top,
      unitaryEquivSpectralPVM_mulCircleEquiv, eq_top_iff]
    intro u _
    refine (BoundedBorel.denseRange_toLpLinearMap (p := 2) (by norm_num) σ).induction_on u
      (isClosed_cyclicSubspace _ _) fun f ↦ ?_
    have hf : BoundedBorel.toLpLinearMap 2 σ f =
        (ProjValMeasure.mulIndicator σ).integral f (Lp.const 2 σ (1 : ℂ)) := by
      rw [BoundedBorel.toLpLinearMap_apply]; refine Lp.ext ?_
      filter_upwards [BoundedBorel.coeFn_toLp f 2 σ,
        coeFn_mulIndicator_integral σ f (Lp.const 2 σ (1 : ℂ)),
        Lp.coeFn_const 2 σ (1 : ℂ)] with z h1 h2 h3
      rw [h1, h2, h3, Function.const_apply, mul_one]
    rw [hf]; exact mem_cyclicSubspace_integral _ _ f

/-- **Monotone cyclic-subspace criterion**: if a sequence `v : ℕ → H` satisfies
`v j ∈ cyclicSubspace P (v (j + 1))` for all `j` and the union of `cyclicSubspace P (v j)` is
dense in `H`, then `P` admits a cyclic vector. -/
theorem exists_isCyclicVector_of_monotone_cyclicSubspace {X : Type*} [MeasurableSpace X]
    (P : ProjValMeasure X H) (v : ℕ → H)
    (hmono : ∀ j, v j ∈ cyclicSubspace P (v (j + 1)))
    (hdense : (⨆ j : ℕ, cyclicSubspace P (v j)).topologicalClosure = ⊤) :
    ∃ ξ : H, P.IsCyclicVector ξ := by
  let Z : ℕ → Submodule ℂ H := fun j ↦ cyclicSubspace P (v j)
  have hZ_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → Z i ≤ Z j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (cyclicSubspace_le_of_mem P (hmono k))
  let u : ℕ → H
    | 0 => v 0
    | j + 1 => v (j + 1) - (Z j).starProjection (v (j + 1))
  have hu_mem : ∀ k : ℕ, u k ∈ Z k := by
    rintro (_ | j)
    · exact self_mem_cyclicSubspace P (v 0)
    · exact (Z (j + 1)).sub_mem (self_mem_cyclicSubspace P (v (j + 1)))
        (hZ_mono (Nat.le_succ j) ((Z j).starProjection_apply_mem (v (j + 1))))
  have hu_orth : ∀ j : ℕ, u (j + 1) ∈ (Z j)ᗮ := fun j ↦
    (Z j).sub_starProjection_mem_orthogonal (v (j + 1))
  let ψ : ∀ j : ℕ, Lp ℂ 2 (P.diag (v (j + 1))) :=
    fun j ↦ (cyclicEquiv P (v (j + 1))).symm ⟨v j, hmono j⟩
  let S : ℕ → Set X := fun j ↦ {x : X | (ψ j : X → ℂ) x ≠ 0}
  have hS : ∀ j : ℕ, MeasurableSet (S j) := fun j ↦
    ((Lp.stronglyMeasurable (ψ j)).measurable (measurableSet_singleton (0 : ℂ))).compl
  have hproj_v : ∀ j : ℕ, P.proj (S j) (hS j) (v j) = v j := fun j ↦ by
    have hvj : v j = cyclicIsometry P (v (j + 1)) (ψ j) :=
      (cyclicIsometry_cyclicEquiv_symm P (v (j + 1)) ⟨v j, hmono j⟩).symm
    have hzero : P.proj (S j)ᶜ (hS j).compl (v j) = 0 := by
      rw [hvj, ← P.integral_indicator (hS j).compl, integral_cyclicIsometry_apply]
      suffices (ProjValMeasure.mulIndicator (P.diag (v (j + 1)))).integral
          (BoundedBorelFunction.indicator (S j)ᶜ (hS j).compl 1) (ψ j) = 0 by rw [this, map_zero]
      refine Lp.ext ?_
      filter_upwards [coeFn_mulIndicator_integral (P.diag (v (j + 1)))
          (BoundedBorelFunction.indicator (S j)ᶜ (hS j).compl 1) (ψ j),
        Lp.coeFn_zero ℂ 2 (P.diag (v (j + 1)))] with x hx h0
      rw [hx, h0, Pi.zero_apply, BoundedBorelFunction.indicator_apply,
        BoundedBorelFunction.coe_one]
      by_cases hxS : x ∈ (S j)ᶜ
      · simp [not_not.mp hxS]
      · simp [indicator_of_notMem hxS]
    have hcomp := congrArg (fun T : H →L[ℂ] H ↦ T (v j)) (P.proj_compl (S j) (hS j))
    rw [hzero, sub_apply, ContinuousLinearMap.id_apply] at hcomp
    exact (sub_eq_zero.mp hcomp.symm).symm
  have hproj_Z : ∀ (j : ℕ) {w : H}, w ∈ Z j → P.proj (S j) (hS j) w = w := fun j w hw ↦ by
    have hle : Z j ≤ LinearMap.eqLocus (P.proj (S j) (hS j)).toLinearMap LinearMap.id := by
      dsimp only [Z]; rw [cyclicSubspace_def P]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (isClosed_eq (P.proj (S j) (hS j)).continuous continuous_id)
      rintro _ ⟨f, rfl⟩
      change P.proj (S j) (hS j) (P.integral f (v j)) = P.integral f (v j)
      rw [← P.integral_indicator (hS j), ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul,
        mul_apply_eq_comp, P.integral_indicator (hS j), hproj_v j]
    exact hle hw
  have hproj_succ : ∀ j : ℕ, P.proj (S j) (hS j) (u (j + 1)) = 0 := fun j ↦ by
    let μ := P.diag (v (j + 1))
    let η : Lp ℂ 2 μ := (cyclicEquiv P (v (j + 1))).symm ⟨u (j + 1), hu_mem (j + 1)⟩
    have hu_eq : u (j + 1) = cyclicIsometry P (v (j + 1)) η :=
      (cyclicIsometry_cyclicEquiv_symm P (v (j + 1)) ⟨u (j + 1), hu_mem (j + 1)⟩).symm
    have hvj : v j = cyclicIsometry P (v (j + 1)) (ψ j) :=
      (cyclicIsometry_cyclicEquiv_symm P (v (j + 1)) ⟨v j, hmono j⟩).symm
    have horth_int : ∀ f : BoundedBorelFunction X,
        ∫ x, ⟪f x * (ψ j : X → ℂ) x, (η : X → ℂ) x⟫_ℂ ∂μ = 0 := fun f ↦ by
      have h0 : ⟪P.integral f (v j), u (j + 1)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (hu_orth j) _ (mem_cyclicSubspace_integral P (v j) f)
      rw [hvj, hu_eq, integral_cyclicIsometry_apply,
        (cyclicIsometry P (v (j + 1))).inner_map_map, L2.inner_def] at h0
      refine (integral_congr_ae ?_).symm.trans h0
      filter_upwards [coeFn_mulIndicator_integral μ f (ψ j)] with x hx; rw [hx]
    have hAn : ∀ n : ℕ, ∀ᵐ x ∂μ, (n + 1 : ℝ)⁻¹ ≤ ‖(ψ j : X → ℂ) x‖ → (η : X → ℂ) x = 0 := by
      intro n
      let A : Set X := {x : X | (n + 1 : ℝ)⁻¹ ≤ ‖(ψ j : X → ℂ) x‖}
      have hA : MeasurableSet A :=
        measurableSet_le measurable_const (Lp.stronglyMeasurable (ψ j)).measurable.norm
      let g : X → ℂ := fun x ↦
        if x ∈ A then ((ψ j : X → ℂ) x)⁻¹ * ((η : X → ℂ) x / ((max 1 ‖(η : X → ℂ) x‖ : ℝ) : ℂ))
        else 0
      have hg_meas : Measurable g := ((Lp.stronglyMeasurable (ψ j)).measurable.inv.mul
        ((Lp.stronglyMeasurable η).measurable.div (Complex.continuous_ofReal.measurable.comp
          (measurable_const.max (Lp.stronglyMeasurable η).measurable.norm)))).ite hA
        measurable_const
      have hg_bound : ∀ x, ‖g x‖ ≤ (n + 1 : ℝ) := fun x ↦ by
        by_cases hx : x ∈ A
        · have hdiv : ‖(η : X → ℂ) x / ((max 1 ‖(η : X → ℂ) x‖ : ℝ) : ℂ)‖ ≤ 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
          simpa [g, hx, norm_mul] using
            mul_le_mul (norm_inv_le_of_inv_le_norm hx) hdiv (norm_nonneg _) (by positivity)
        · simp only [g, hx, ↓reduceIte, norm_zero]; positivity
      let gf := BoundedBorelFunction.ofFunction g hg_meas ⟨n + 1, by positivity, hg_bound⟩
      have hre_on {x : X} (hx : x ∈ A) : (⟪gf x * (ψ j : X → ℂ) x, (η : X → ℂ) x⟫_ℂ).re =
          (max 1 ‖(η : X → ℂ) x‖)⁻¹ * ‖(η : X → ℂ) x‖ ^ 2 := by
        have hψne : (ψ j : X → ℂ) x ≠ 0 :=
          norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hx).ne'
        have hprod : gf x * (ψ j : X → ℂ) x =
            ((max 1 ‖(η : X → ℂ) x‖ : ℝ)⁻¹ : ℂ) • (η : X → ℂ) x := by
          simp only [gf, BoundedBorelFunction.ofFunction_apply, g, hx, ↓reduceIte, smul_eq_mul]
          rw [mul_right_comm, inv_mul_cancel₀ hψne, one_mul, div_eq_mul_inv, mul_comm,
            ← Complex.ofReal_inv]
        rw [hprod, inner_smul_left, starRingEnd_apply, Complex.star_def, ← Complex.ofReal_inv,
          Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hint_int : Integrable (fun x ↦ ⟪gf x * (ψ j : X → ℂ) x, (η : X → ℂ) x⟫_ℂ) μ := by
        refine (L2.integrable_inner
          ((ProjValMeasure.mulIndicator μ).integral gf (ψ j)) η).congr ?_
        filter_upwards [coeFn_mulIndicator_integral μ gf (ψ j)] with x hx; rw [hx]
      have hint_re : ∫ x, (⟪gf x * (ψ j : X → ℂ) x, (η : X → ℂ) x⟫_ℂ).re ∂μ = 0 := by
        have hc := congrArg Complex.re (horth_int gf)
        rwa [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_int] at hc
      have hnonneg : ∀ x, 0 ≤ (⟪gf x * (ψ j : X → ℂ) x, (η : X → ℂ) x⟫_ℂ).re := fun x ↦ by
        by_cases hx : x ∈ A
        · rw [hre_on hx]; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
        · simp [gf, BoundedBorelFunction.ofFunction_apply, g, hx]
      filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg
        (Complex.reCLM.integrable_comp hint_int)).mp hint_re] with x hx hAx
      simp only [Pi.zero_apply] at hx; rw [hre_on hAx, mul_eq_zero] at hx
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        (hx.resolve_left (inv_ne_zero (by positivity))))
    have hS0 : ∀ᵐ x ∂μ, x ∈ S j → (η : X → ℂ) x = 0 := by
      filter_upwards [ae_all_iff.mpr hAn] with x hx hxS
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hxS)
      exact hx n (by simpa only [one_div] using hn.le)
    rw [hu_eq, ← P.integral_indicator (hS j), integral_cyclicIsometry_apply]
    suffices (ProjValMeasure.mulIndicator μ).integral
        (BoundedBorelFunction.indicator (S j) (hS j) 1) η = 0 by rw [this, map_zero]
    refine Lp.ext ?_
    filter_upwards [coeFn_mulIndicator_integral μ
        (BoundedBorelFunction.indicator (S j) (hS j) 1) η,
      Lp.coeFn_zero ℂ 2 μ, hS0] with x hx h0 hηx
    rw [hx, h0, Pi.zero_apply, BoundedBorelFunction.indicator_apply, BoundedBorelFunction.coe_one]
    by_cases hxS : x ∈ S j
    · simp [indicator_of_mem hxS, hηx hxS]
    · simp [indicator_of_notMem hxS]
  let E : ℕ → Set X
    | 0 => ⋂ j : ℕ, S j
    | k + 1 => (S k)ᶜ ∩ ⋂ j : ℕ, S (k + 1 + j)
  have hE : ∀ k : ℕ, MeasurableSet (E k) := by
    rintro (_ | k); exacts [MeasurableSet.iInter hS,
      (hS k).compl.inter (MeasurableSet.iInter fun j ↦ hS (k + 1 + j))]
  have hproj_E : ∀ k m : ℕ, P.proj (E k) (hE k) (u m) = if m = k then u k else 0 := fun k m ↦ by
    by_cases hmk : m = k
    · subst hmk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        P.proj_apply_eq_self_iff_diag_compl_eq_zero (hE m)]
      cases m with
      | zero =>
        change P.diag (u 0) (⋂ j : ℕ, S j)ᶜ = 0; rw [Set.compl_iInter]
        exact measure_iUnion_null fun j ↦ (P.proj_apply_eq_self_iff_diag_compl_eq_zero (hS j)
          (u 0)).mp (hproj_Z j (hZ_mono (Nat.zero_le j) (hu_mem 0)))
      | succ k =>
        change P.diag (u (k + 1)) ((S k)ᶜ ∩ ⋂ j : ℕ, S (k + 1 + j))ᶜ = 0
        rw [Set.compl_inter, compl_compl, Set.compl_iInter]
        refine measure_union_null
          ((P.diag_apply_eq_zero_iff (hS k) (u (k + 1))).mpr (hproj_succ k))
          (measure_iUnion_null fun j ↦ (P.proj_apply_eq_self_iff_diag_compl_eq_zero
            (hS (k + 1 + j)) (u (k + 1))).mp
            (hproj_Z (k + 1 + j) (hZ_mono (Nat.le_add_right (k + 1) j) (hu_mem (k + 1)))))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk, ← P.diag_apply_eq_zero_iff (hE k)]
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · cases k with
        | zero => exact absurd hlt (Nat.not_lt_zero m)
        | succ k' =>
          exact measure_mono_null Set.inter_subset_left
            ((P.proj_apply_eq_self_iff_diag_compl_eq_zero (hS k') (u m)).mp
              (hproj_Z k' (hZ_mono (Nat.lt_succ_iff.mp hlt) (hu_mem m))))
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hgt)
        have hsub : E k ⊆ S m' := by
          cases k with
          | zero => exact Set.iInter_subset S m'
          | succ k' =>
            have heq : k' + 1 + (m' - (k' + 1)) = m' :=
              Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hgt)
            exact Set.inter_subset_right.trans (heq ▸ Set.iInter_subset _ (m' - (k' + 1)))
        exact measure_mono_null hsub
          ((P.diag_apply_eq_zero_iff (hS m') (u (m' + 1))).mpr (hproj_succ m'))
  let c : ℕ → ℂ := fun m ↦ (((2 : ℝ)⁻¹ ^ m / (‖u m‖ + 1) : ℝ) : ℂ)
  have hc_ne : ∀ m : ℕ, c m ≠ 0 := fun m ↦
    Complex.ofReal_ne_zero.mpr (div_pos (by positivity) (by positivity)).ne'
  have hsum : Summable fun m : ℕ ↦ c m • u m := by
    refine Summable.of_norm_bounded
      (summable_geometric_two : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) fun m ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← one_div,
      div_mul_eq_mul_div, mul_div_assoc]
    have hdiv : ‖u m‖ / (‖u m‖ + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [norm_nonneg (u m)]) (by positivity)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)
  let ξ : H := ∑' m : ℕ, c m • u m
  refine ⟨ξ, ?_⟩
  rw [isCyclicVector_iff_cyclicSubspace_eq_top P]
  have hu_in : ∀ k : ℕ, u k ∈ cyclicSubspace P ξ := fun k ↦ by
    have hproj_ξ : P.proj (E k) (hE k) ξ = c k • u k := by
      have hhas := hsum.hasSum.mapL (P.proj (E k) (hE k))
      have hfun : (fun m : ℕ ↦ P.proj (E k) (hE k) (c m • u m)) =
          fun m ↦ if m = k then c k • u k else 0 := by
        ext m; rw [map_smul, hproj_E k m]; split_ifs with h <;> simp [h]
      exact (hfun ▸ hhas).unique (hasSum_ite_eq k (c k • u k))
    have hsm := (cyclicSubspace P ξ).smul_mem (c k)⁻¹
      (hproj_ξ ▸ proj_self_mem_cyclicSubspace P ξ (hE k))
    rwa [smul_smul, inv_mul_cancel₀ (hc_ne k), one_smul] at hsm
  have hv_in : ∀ j : ℕ, v j ∈ cyclicSubspace P ξ := fun j ↦ by
    induction j with
    | zero => exact hu_in 0
    | succ j ih =>
      have hsum_v : v (j + 1) = u (j + 1) + (Z j).starProjection (v (j + 1)) := by simp [u]
      rw [hsum_v]
      exact (cyclicSubspace P ξ).add_mem (hu_in (j + 1))
        (cyclicSubspace_le_of_mem P ih ((Z j).starProjection_apply_mem _))
  exact top_unique (hdense ▸ Submodule.topologicalClosure_minimal _
    (iSup_le fun j ↦ cyclicSubspace_le_of_mem P (hv_in j)) (isClosed_cyclicSubspace P ξ))

/-- **Monotone cyclic-subspace criterion for unitary operators**: if `v : ℕ → H` satisfies
`v j ∈ cyclicSubspace (unitaryEquivSpectralPVM U) (v (j + 1))` and the closed span of
`cyclicSubspace (unitaryEquivSpectralPVM U) (v j)` is `⊤`, then `U` has simple unitary spectrum.
-/
theorem hasSimpleUnitarySpectrum_of_monotone_cyclicSubspace
    (U : H ≃ₗᵢ[ℂ] H) (v : ℕ → H)
    (hmono : ∀ j, v j ∈ cyclicSubspace (unitaryEquivSpectralPVM U) (v (j + 1)))
    (hdense :
      (⨆ j : ℕ, cyclicSubspace (unitaryEquivSpectralPVM U) (v j)).topologicalClosure = ⊤) :
    HasSimpleUnitarySpectrum U :=
  exists_isCyclicVector_of_monotone_cyclicSubspace (unitaryEquivSpectralPVM U) v hmono hdense

end SimpleSpectrum

/-! ### 2. Continuous Unitary Spectrum and Infinite-Measure Ergodic Koopman Operators -/

section ContinuousSpectrum

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A unitary operator `U : H ≃ₗᵢ[ℂ] H` has **continuous unitary spectrum** if every diagonal
spectral measure `(unitaryEquivSpectralPVM U).diag ξ` is atomless. -/
def HasContinuousUnitarySpectrum (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ (ξ : H) (z : Metric.sphere (0 : ℂ) 1), (unitaryEquivSpectralPVM U).diag ξ {z} = 0

/-- Definitional unfolding of `MeasureTheory.HasContinuousUnitarySpectrum`. -/
lemma hasContinuousUnitarySpectrum_def (U : H ≃ₗᵢ[ℂ] H) :
    HasContinuousUnitarySpectrum U =
      (∀ (ξ : H) (z : Metric.sphere (0 : ℂ) 1), (unitaryEquivSpectralPVM U).diag ξ {z} = 0) := by
  rfl

/-- Characterization of `MeasureTheory.HasContinuousUnitarySpectrum`. -/
theorem hasContinuousUnitarySpectrum_iff (U : H ≃ₗᵢ[ℂ] H) :
    HasContinuousUnitarySpectrum U ↔
      ∀ (ξ : H) (z : Metric.sphere (0 : ℂ) 1), (unitaryEquivSpectralPVM U).diag ξ {z} = 0 := by
  rfl

/-- Unitary conjugacy invariance of continuous unitary spectrum. -/
theorem hasContinuousUnitarySpectrum_iff_of_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) :
    HasContinuousUnitarySpectrum U ↔ HasContinuousUnitarySpectrum V := by
  rw [hasContinuousUnitarySpectrum_iff, hasContinuousUnitarySpectrum_iff]
  exact ⟨fun hU η z ↦ by
      rw [← W.apply_symm_apply η, unitaryEquivSpectralPVM_diag_of_intertwines W hW]
      exact hU (W.symm η) z,
    fun hV ξ z ↦ by
      rw [← unitaryEquivSpectralPVM_diag_of_intertwines W hW ξ]; exact hV (W ξ) z⟩

/-- The range of the singleton spectral projection `(unitaryEquivSpectralPVM U).proj {z}` is
precisely the `z`-eigenspace of `U`. -/
theorem unitaryEquivSpectralPVM_proj_singleton_eq_self_iff (U : H ≃ₗᵢ[ℂ] H)
    (z : Metric.sphere (0 : ℂ) 1) (v : H) :
    (unitaryEquivSpectralPVM U).proj {z} (measurableSet_singleton z) v = v ↔
      U v = (z : ℂ) • v := by
  set P := unitaryEquivSpectralPVM U
  have hz : MeasurableSet ({z} : Set (Metric.sphere (0 : ℂ) 1)) := measurableSet_singleton z
  have hid : P.integral (BoundedBorelFunction.ofContinuousMap circleIdCMap) = (U : H →L[ℂ] H) :=
    unitaryEquivSpectralPVM_integral_id U
  constructor
  · intro hv
    have hprod : BoundedBorelFunction.ofContinuousMap circleIdCMap *
        BoundedBorelFunction.indicator {z} hz 1 =
        (z : ℂ) • BoundedBorelFunction.indicator {z} hz 1 := by
      ext w
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.ofContinuousMap_apply,
        circleIdCMap, ContinuousMap.coe_mk, BoundedBorelFunction.indicator_apply,
        BoundedBorelFunction.coe_one, BoundedBorelFunction.smul_apply]
      by_cases hw : w = z <;> simp [hw]
    have heq := congrArg (fun T : H →L[ℂ] H ↦ T v) (congrArg P.integral hprod)
    rwa [map_mul, mul_apply_eq_comp, map_smul, smul_apply, P.integral_indicator hz, hid,
      hv] at heq
  · intro heig
    let g : BoundedBorelFunction (Metric.sphere (0 : ℂ) 1) :=
      BoundedBorelFunction.ofContinuousMap (circleIdCMap - ContinuousMap.const _ (z : ℂ))
    have hgv : P.integral g v = 0 := by
      rw [show g = BoundedBorelFunction.ofContinuousMap circleIdCMap - (z : ℂ) • 1 by
          ext w; simp [g, circleIdCMap],
        map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self, hid]
      change U v - (z : ℂ) • v = 0; rw [heig, sub_self]
    have hint0 : ∫ w : Metric.sphere (0 : ℂ) 1, ‖(w : ℂ) - (z : ℂ)‖ ^ 2 ∂(P.diag v) = 0 := by
      have hnorm := P.norm_sq_integral_apply g v
      rw [hgv, norm_zero, zero_pow two_ne_zero] at hnorm
      simpa only [g, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.sub_apply,
        circleIdCMap, ContinuousMap.coe_mk, ContinuousMap.const_apply] using hnorm.symm
    have hae : (fun w : Metric.sphere (0 : ℂ) 1 ↦ ‖(w : ℂ) - (z : ℂ)‖ ^ 2) =ᵐ[P.diag v] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (((continuous_subtype_val.sub continuous_const).norm.pow
          2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
    have hcompl : P.diag v ({z}ᶜ) = 0 := by
      change P.diag v {w | ¬ w = z} = 0; rw [← ae_iff]
      filter_upwards [hae] with w hw
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hw)))
    have hprojc : P.proj ({z}ᶜ) hz.compl v = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        (by rw [P.norm_sq_proj_apply _ hz.compl v, hcompl, ENNReal.toReal_zero]))
    rw [P.proj_compl {z} hz, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hprojc
    exact hprojc.symm

/-- **Eigenvector characterization of continuous unitary spectrum**: a unitary operator has
continuous spectrum if and only if it has no nonzero eigenvectors. -/
theorem hasContinuousUnitarySpectrum_iff_no_eigenvector (U : H ≃ₗᵢ[ℂ] H) :
    HasContinuousUnitarySpectrum U ↔ ∀ (c : ℂ) (v : H), U v = c • v → v = 0 := by
  set P := unitaryEquivSpectralPVM U
  constructor
  · intro hcont c v hv; by_contra hv0
    have hnormc : ‖c‖ = 1 := by
      have h1 : ‖U v‖ = ‖v‖ := U.norm_map v; rw [hv, norm_smul] at h1
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) (by simpa using h1)
    let z : Metric.sphere (0 : ℂ) 1 := ⟨c, mem_sphere_zero_iff_norm.mpr hnormc⟩
    have hproj := (unitaryEquivSpectralPVM_proj_singleton_eq_self_iff U z v).mpr hv
    exact hv0 (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by
      rw [← hproj, P.norm_sq_proj_apply {z} (measurableSet_singleton z) v, hcont v z,
        ENNReal.toReal_zero])))
  · intro hno ξ z
    have hz : MeasurableSet ({z} : Set (Metric.sphere (0 : ℂ) 1)) := measurableSet_singleton z
    have hv0 : P.proj {z} hz ξ = 0 := hno (z : ℂ) _
      ((unitaryEquivSpectralPVM_proj_singleton_eq_self_iff U z _).mp (P.proj_apply_proj {z} hz ξ))
    have htoReal : (P.diag ξ {z}).toReal = 0 := by
      rw [← P.norm_sq_proj_apply {z} hz ξ, hv0, norm_zero, zero_pow two_ne_zero]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right (measure_ne_top _ _)

/-- **Preservation of cyclic vectors under nonzero Laurent polynomials**: if `U` has continuous
unitary spectrum and `ξ` is a cyclic vector for `unitaryEquivSpectralPVM U`, then any nonzero
finite linear combination `∑ k ∈ S, c k • unitaryEquivZPow U k ξ` is also cyclic. -/
theorem isCyclicVector_laurentSum_of_continuous
    {U : H ≃ₗᵢ[ℂ] H} (hcont : HasContinuousUnitarySpectrum U)
    {ξ : H} (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ)
    {S : Finset ℤ} {c : ℤ → ℂ} (hne : ∃ k ∈ S, c k ≠ 0) :
    (unitaryEquivSpectralPVM U).IsCyclicVector (∑ k ∈ S, c k • unitaryEquivZPow U k ξ) := by
  set P := unitaryEquivSpectralPVM U; set μ := P.diag ξ
  set η := ∑ k ∈ S, c k • unitaryEquivZPow U k ξ
  let fC : C(Metric.sphere (0 : ℂ) 1, ℂ) := ∑ k ∈ S, c k • circleZPowCMap k
  let f := BoundedBorelFunction.ofContinuousMap fC
  have hf_int : P.integral f ξ = η := by
    change P.integral (BoundedBorelFunction.ofContinuousMap (∑ k ∈ S, c k • circleZPowCMap k)) ξ =
      η
    rw [map_sum, map_sum, sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, smul_apply,
      show circleZPowCMap k = ⟨fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ k, _⟩ from rfl,
      unitaryEquivSpectralPVM_integral_zpow]; rfl
  have hf_val : ∀ z : Metric.sphere (0 : ℂ) 1, f z = ∑ k ∈ S, c k * (z : ℂ) ^ k := fun z ↦ by
    dsimp only [f, fC]
    rw [BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    simp [circleZPowCMap]
  let Z₀ : Set (Metric.sphere (0 : ℂ) 1) := {z | f z = 0}
  have hZ₀_fin : Z₀.Finite := by
    obtain ⟨k₀, hk₀S, hk₀c⟩ := hne; let m : ℤ := -S.min' ⟨k₀, hk₀S⟩
    have hm_nonneg : ∀ k ∈ S, 0 ≤ k + m := fun k hk ↦ by linarith [Finset.min'_le S k hk]
    let p : Polynomial ℂ := ∑ k ∈ S, Polynomial.C (c k) * Polynomial.X ^ (k + m).toNat
    have hp0 : p ≠ 0 := fun hp ↦ by
      have hcoeff : p.coeff (k₀ + m).toNat = c k₀ := by
        change Polynomial.lcoeff ℂ (k₀ + m).toNat p = c k₀
        simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k hk hkne
          have h1 := Int.toNat_of_nonneg (hm_nonneg k hk)
          have h2 := Int.toNat_of_nonneg (hm_nonneg k₀ hk₀S)
          exact ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hkne
        · exact fun hk0 ↦ absurd hk₀S hk0
      rw [hp, Polynomial.coeff_zero] at hcoeff; exact hk₀c hcoeff.symm
    have hsub : Z₀ ⊆ Subtype.val ⁻¹' {w : ℂ | p.IsRoot w} := fun z (hfz : f z = 0) ↦ by
      have hev : p.eval (z : ℂ) = (z : ℂ) ^ m * f z := by
        change Polynomial.evalRingHom (z : ℂ) p = (z : ℂ) ^ m * f z
        rw [hf_val z, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← zpow_natCast, Int.toNat_of_nonneg (hm_nonneg k hk),
          zpow_add₀ (sphere_coe_ne_zero z)]; ring
      change p.IsRoot (z : ℂ); rw [Polynomial.IsRoot, hev, hfz, mul_zero]
    exact ((Polynomial.finite_setOfPred_isRoot hp0).preimage Subtype.coe_injective.injOn).subset
      hsub
  have hZ₀_null : μ Z₀ = 0 := by
    rw [show Z₀ = ⋃ z ∈ hZ₀_fin.toFinset, ({z} : Set (Metric.sphere (0 : ℂ) 1)) by ext z; simp]
    exact (measure_biUnion_null_iff hZ₀_fin.toFinset.countable_toSet).mpr fun z _ ↦ hcont ξ z
  let B : ℕ → Set (Metric.sphere (0 : ℂ) 1) := fun n ↦ {z | (n + 1 : ℝ)⁻¹ ≤ ‖f z‖}
  have hB : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    measurableSet_le measurable_const f.measurable.norm
  have hB_anti : Antitone fun n : ℕ ↦ (B n)ᶜ := fun m n hmn z hzB hzm ↦ hzB <| le_trans
    (inv_anti₀ (by positivity : (0 : ℝ) < m + 1) (by exact_mod_cast Nat.succ_le_succ hmn)) hzm
  have hB_inter : (⋂ n : ℕ, (B n)ᶜ) = Z₀ := by
    ext z; simp only [Set.mem_iInter, Set.mem_compl_iff, B, Set.mem_ofPred_eq, not_le, Z₀]
    refine ⟨fun hlt ↦ ?_, fun hfz n ↦ by rw [hfz, norm_zero]; positivity⟩
    by_contra hnz; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hnz)
    exact absurd (hlt n) (not_lt.mpr (by simpa only [one_div] using hn.le))
  have htend_compl : Tendsto (fun n : ℕ ↦ μ (B n)ᶜ) atTop (𝓝 0) := by
    rw [← hZ₀_null, ← hB_inter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hB n).compl.nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top _ _⟩
  have hproj_mem : ∀ n : ℕ, P.proj (B n) (hB n) ξ ∈ cyclicSubspace P η := fun n ↦ by
    let gFn : Metric.sphere (0 : ℂ) 1 → ℂ := fun z ↦ if z ∈ B n then (f z)⁻¹ else 0
    have hg_bound : ∀ z, ‖gFn z‖ ≤ (n + 1 : ℝ) := fun z ↦ by
      by_cases hz : z ∈ B n
      · simpa [gFn, hz] using norm_inv_le_of_inv_le_norm hz
      · simp only [gFn, hz, ↓reduceIte, norm_zero]; positivity
    let g := BoundedBorelFunction.ofFunction gFn (f.measurable.inv.ite (hB n) measurable_const)
      ⟨n + 1, by positivity, hg_bound⟩
    have hgf : g * f = BoundedBorelFunction.indicator (B n) (hB n) 1 := by
      ext z
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.ofFunction_apply,
        BoundedBorelFunction.indicator_apply, BoundedBorelFunction.coe_one, g, gFn]
      by_cases hz : z ∈ B n
      · simp [hz, inv_mul_cancel₀ (norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hz).ne')]
      · simp [hz]
    have hpeq : P.integral g η = P.proj (B n) (hB n) ξ := by
      rw [← hf_int, ← mul_apply_eq_comp, ← map_mul, hgf, P.integral_indicator (hB n)]
    exact hpeq ▸ mem_cyclicSubspace_integral P η g
  have htend_proj : Tendsto (fun n : ℕ ↦ P.proj (B n) (hB n) ξ) atTop (𝓝 ξ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hnorm_sq : (fun n : ℕ ↦ ‖P.proj (B n) (hB n) ξ - ξ‖) =
        fun n : ℕ ↦ Real.sqrt (μ (B n)ᶜ).toReal := by
      ext n
      rw [show P.proj (B n) (hB n) ξ - ξ = -P.proj (B n)ᶜ (hB n).compl ξ by
          rw [P.proj_compl (B n) (hB n), sub_apply, ContinuousLinearMap.id_apply]; abel,
        norm_neg, ← Real.sqrt_sq (norm_nonneg _), P.norm_sq_proj_apply (B n)ᶜ]
    simpa [hnorm_sq] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_compl).sqrt
  have hξ_mem : ξ ∈ cyclicSubspace P η :=
    (isClosed_cyclicSubspace P η).mem_of_tendsto htend_proj (Eventually.of_forall hproj_mem)
  rw [isCyclicVector_iff_cyclicSubspace_eq_top P] at hξ ⊢
  exact top_unique (hξ.symm.le.trans (cyclicSubspace_le_of_mem P hξ_mem))

/-- **Continuous Koopman spectrum for infinite-measure ergodic transformations**: the unitary
`L²` Koopman operator of an a.e.-invertible ergodic measure-preserving map on an infinite measure
space has continuous unitary spectrum. -/
theorem hasContinuousUnitarySpectrum_koopmanL2Equiv_of_ergodic_infinite
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → X}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id)
    (hErg : Ergodic f μ) (hInf : μ Set.univ = ⊤) :
    HasContinuousUnitarySpectrum (koopmanL2Equiv hf hg hfg) := by
  rw [hasContinuousUnitarySpectrum_iff_no_eigenvector]; intro c v hv; by_contra hv0
  have hnormc : ‖c‖ = 1 := by
    have h1 : ‖koopmanL2Equiv hf hg hfg v‖ = ‖v‖ := (koopmanL2Equiv hf hg hfg).norm_map v
    rw [hv, norm_smul] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) (by simpa using h1)
  have hinv : (fun x ↦ ‖(v : X → ℂ) x‖) ∘ f =ᵐ[μ] fun x ↦ ‖(v : X → ℂ) x‖ := by
    have hcomp := koopmanL2Equiv_apply hf hg hfg v ▸ Lp.coeFn_compMeasurePreserving v hf
    filter_upwards [hcomp, hv ▸ Lp.coeFn_smul c v] with x h1 h2
    have h3 : (v : X → ℂ) (f x) = c * (v : X → ℂ) x := h1.symm.trans h2
    change ‖(v : X → ℂ) (f x)‖ = ‖(v : X → ℂ) x‖; rw [h3, norm_mul, hnormc, one_mul]
  obtain ⟨r, hr⟩ := hErg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable v).norm hinv
  by_cases hrpos : 0 < r
  · refine absurd (a := eLpNorm (v : X → ℂ) 2 μ = ⊤) ?_ (Lp.eLpNorm_lt_top v).ne
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable v)]
    have hlint : ∫⁻ x, ‖(v : X → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ = ⊤ := by
      have hcongr : ∫⁻ x, ‖(v : X → ℂ) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ =
          ∫⁻ _ : X, ENNReal.ofReal r ^ (2 : ℝ≥0∞).toReal ∂μ :=
        lintegral_congr_ae (hr.mono fun x hx ↦ by
          dsimp only [Function.const_apply] at hx ⊢; rw [← ofReal_norm, hx])
      rw [hcongr, lintegral_const, hInf, ENNReal.mul_top]
      exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hrpos) ENNReal.ofReal_ne_top).ne'
    rw [hlint, ENNReal.top_rpow_of_pos (by norm_num)]
  · apply hv0; refine Lp.ext ?_
    filter_upwards [hr, Lp.coeFn_zero ℂ 2 μ] with x hx h0
    rw [h0, Pi.zero_apply]
    exact norm_eq_zero.mp (le_antisymm (by rw [hx]; exact not_lt.mp hrpos) (norm_nonneg _))

/-- Specialization of `hasContinuousUnitarySpectrum_koopmanL2Equiv_of_ergodic_infinite` to an
ergodic measure-preserving measurable equivalence `T : X ≃ᵐ X` on an infinite measure space. -/
theorem hasContinuousUnitarySpectrum_koopmanL2Equiv_measurableEquiv_of_ergodic_infinite
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (hErg : Ergodic T μ) (hInf : μ Set.univ = ⊤) :
    HasContinuousUnitarySpectrum
      (koopmanL2Equiv hT (hT.symm T) (EventuallyEq.of_eq (funext T.apply_symm_apply))) :=
  hasContinuousUnitarySpectrum_koopmanL2Equiv_of_ergodic_infinite
    hT (hT.symm T) (EventuallyEq.of_eq (funext T.apply_symm_apply)) hErg hInf

end ContinuousSpectrum

/-! ### 3. Sharpness Witness -/

section Witnesses

/-- Sharpness witness: the identity unitary operator on `ℂ` does not have continuous unitary
spectrum (it has eigenvalue `1` with eigenvector `1`). -/
theorem not_hasContinuousUnitarySpectrum_refl_complex :
    ¬ HasContinuousUnitarySpectrum (LinearIsometryEquiv.refl ℂ ℂ) := by
  rw [hasContinuousUnitarySpectrum_iff_no_eigenvector]
  push Not
  exact ⟨1, 1, by simp, one_ne_zero⟩

end Witnesses

end MeasureTheory

end
