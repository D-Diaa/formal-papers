module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.Expectation
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Normed.Operator.Extend

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.LinearAlgebra.Matrix.Trace.Duality

/-!
# Canonical Tracial State on Quasi-Local Spin Algebras

This module constructs the canonical tracial state `CStarAlgebra.tracialState` on
`CStarAlgebra.QuasiLocalSiteAlgebra d` as the unique continuous extension of
`CStarAlgebra.strictTrace`, establishes invariance under the local conditional expectations
`CStarAlgebra.spinFinsetExpectation`, proves that `tracialState d` is a faithful tracial state and
in fact the unique tracial state on `QuasiLocalSiteAlgebra d`, deduces invariance under unital
$*$-algebra equivalences, and verifies the qubit witness
`CStarAlgebra.nonVacuity_tracialState_qubit`.

## Main declarations

- `CStarAlgebra.tracialState`, `CStarAlgebra.tracialState_def`,
  `CStarAlgebra.tracialState_strictEmbed`, `CStarAlgebra.tracialState_finsetEmbed`: canonical
  normalized tracial positive linear functional on `QuasiLocalSiteAlgebra d`.
- `CStarAlgebra.tracialState_spinFinsetExpectation`: invariance under local conditional
  expectations.
- `CStarAlgebra.tracialState_isTracialState`, `CStarAlgebra.tracialState_isFaithful`,
  `CStarAlgebra.tracialState_unique`: faithfulness and uniqueness of the tracial state.
- `CStarAlgebra.tracialState_starAlgEquiv`: invariance under unital $*$-algebra isomorphisms.
- `CStarAlgebra.nonVacuity_tracialState_qubit`: explicit qubit evaluation witness.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open scoped ComplexOrder Matrix

namespace CStarAlgebra

section TracialState

variable {Γ : Type*} (d : Γ → ℕ+)

private lemma strictTrace_norm_le_embed (z : StrictSpinAlgebra d) :
    ‖strictTrace d z‖ ≤ 1 * ‖(strictEmbed d).toAlgHom.toLinearMap z‖ := by
  simpa [norm_strictEmbed] using strictTrace_norm_le d z

/-- Canonical normalized tracial state on `QuasiLocalSiteAlgebra d`, extending `strictTrace d`
by continuity across the uniform completion. -/
noncomputable def tracialState : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ :=
  let f := (strictTrace d).extendOfNorm (strictEmbed d).toAlgHom.toLinearMap
  PositiveLinearMap.mk₀ f.toLinearMap fun x hx ↦ by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    refine quasiLocalSiteAlgebra_induction_on d (C := fun u ↦ 0 ≤ f (star u * u)) y
      (isClosed_le continuous_const (f.continuous.comp (continuous_star.mul continuous_id)))
      fun z ↦ ?_
    rw [← map_star, ← map_mul]
    change 0 ≤ f ((strictEmbed d).toAlgHom.toLinearMap (star z * z))
    rw [LinearMap.extendOfNorm_eq (denseRange_strictEmbed d) ⟨1, strictTrace_norm_le_embed d⟩]
    exact strictTrace_star_mul_self_nonneg d z

/-- Defining formula for `CStarAlgebra.tracialState`. -/
theorem tracialState_def :
    (tracialState d : QuasiLocalSiteAlgebra d → ℂ) =
      (strictTrace d).extendOfNorm (strictEmbed d).toAlgHom.toLinearMap := (rfl)

/-- Action of `CStarAlgebra.tracialState` on the dense strict local algebra. -/
@[simp]
theorem tracialState_strictEmbed (z : StrictSpinAlgebra d) :
    tracialState d (strictEmbed d z) = strictTrace d z := by
  change ((strictTrace d).extendOfNorm (strictEmbed d).toAlgHom.toLinearMap)
    ((strictEmbed d).toAlgHom.toLinearMap z) = strictTrace d z
  exact LinearMap.extendOfNorm_eq (denseRange_strictEmbed d) ⟨1, strictTrace_norm_le_embed d⟩ z

/-- Action of `CStarAlgebra.tracialState` on finite-subset matrix algebras. -/
@[simp]
theorem tracialState_finsetEmbed [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    tracialState d (finsetEmbed d J M) =
      (Fintype.card (SpinConfig d J) : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace := by
  rw [finsetEmbed_apply, tracialState_strictEmbed, strictTrace_strictOfFinset]

/-- `CStarAlgebra.tracialState` is invariant under every local conditional expectation
`spinFinsetExpectation d J`. -/
@[simp]
theorem tracialState_spinFinsetExpectation [DecidableEq Γ] (J : Finset Γ)
    (x : QuasiLocalSiteAlgebra d) :
    tracialState d (spinFinsetExpectation d J x) = tracialState d x := by
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun y ↦ tracialState d (spinFinsetExpectation d J y) = tracialState d y) x
    (isClosed_eq ((map_continuous (tracialState d)).comp (spinFinsetExpectation d J).continuous)
      (map_continuous (tracialState d))) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ tracialState d (spinFinsetExpectation d J (strictEmbed d w)) =
      tracialState d (strictEmbed d w)) z fun K M ↦ ?_
  rw [← finsetEmbed_apply, spinFinsetExpectation_finsetEmbed, tracialState_finsetEmbed,
    trace_matrixPartialTrace, ← tracialState_finsetEmbed, finsetEmbed_finsetMatrixTransition]

/-- `CStarAlgebra.tracialState d` is a tracial state on `QuasiLocalSiteAlgebra d`. -/
theorem tracialState_isTracialState : (tracialState d).IsTracialState := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [← map_one (strictEmbed d), tracialState_strictEmbed, strictTrace_one]
  · refine quasiLocalSiteAlgebra_induction_on d
      (C := fun u ↦ tracialState d (u * y) = tracialState d (y * u)) x
      (isClosed_eq ((map_continuous (tracialState d)).comp (continuous_mul_const y))
        ((map_continuous (tracialState d)).comp (continuous_const_mul y))) fun a ↦ ?_
    refine quasiLocalSiteAlgebra_induction_on d
      (C := fun v ↦ tracialState d (strictEmbed d a * v) =
        tracialState d (v * strictEmbed d a)) y
      (isClosed_eq ((map_continuous (tracialState d)).comp (continuous_const_mul _))
        ((map_continuous (tracialState d)).comp (continuous_mul_const _))) fun b ↦ ?_
    rw [← map_mul, ← map_mul, tracialState_strictEmbed, tracialState_strictEmbed,
      strictTrace_mul_comm]

/-- `CStarAlgebra.tracialState d` is faithful on `QuasiLocalSiteAlgebra d`. -/
theorem tracialState_isFaithful : (tracialState d).IsFaithful := by
  classical
  intro x hx
  have hE_zero (J : Finset Γ) : spinFinsetExpectation d J (star x * x) = 0 := by
    have hmem : spinFinsetExpectation d J (star x * x) ∈ (finsetEmbed d J).range := by
      rw [← localSubalgebra_finset]
      exact spinFinsetExpectation_mem_localSubalgebra d J (star x * x)
    obtain ⟨M, hM⟩ := hmem
    change finsetEmbed d J M = spinFinsetExpectation d J (star x * x) at hM
    have hM_nonneg : 0 ≤ M := by
      rw [← NonUnitalStarAlgHom.map_le_map_iff (finsetEmbed d J) (finsetEmbed_injective d J),
        map_zero, hM]
      exact spinFinsetExpectation_nonneg d J (star_mul_self_nonneg x)
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM_nonneg
    have htr0 : (CStarMatrix.ofMatrix.symm (star B * B)).trace = 0 := by
      have h1 : tracialState d (finsetEmbed d J (star B * B)) = 0 := by
        rw [hM, tracialState_spinFinsetExpectation, hx]
      rw [tracialState_finsetEmbed, mul_eq_zero] at h1
      have hc : (Fintype.card (SpinConfig d J) : ℂ)⁻¹ ≠ 0 := by
        have : Nonempty (SpinConfig d J) := ⟨fun i ↦ ⟨0, (d i).pos⟩⟩
        exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      exact h1.resolve_left hc
    have hnorm_sum : (∑ σ : SpinConfig d J, ∑ ρ : SpinConfig d J, ‖B ρ σ‖ ^ 2) = 0 := by
      have htr_re := congrArg Complex.re htr0
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star] at htr_re
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using htr_re
    have hB0 : B = 0 := CStarMatrix.ext fun ρ σ ↦ by
      have hσ : (∑ ρ' : SpinConfig d J, ‖B ρ' σ‖ ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _).mp hnorm_sum σ (Finset.mem_univ σ)
      have hρ : ‖B ρ σ‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hσ ρ (Finset.mem_univ ρ)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hρ)
    rw [← hM, hB0, mul_zero, map_zero]
  have hxx : star x * x = 0 := by
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    have hδ : 0 < ε / 2 := by positivity
    obtain ⟨y, hy, hyx⟩ := (dense_iUnion_range_finsetEmbed d).exists_dist_lt (star x * x) hδ
    rw [dist_eq_norm, norm_sub_rev] at hyx
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hy
    obtain ⟨J, M, hy⟩ := hy
    change finsetEmbed d J M = y at hy
    subst hy
    have hM_le : ‖finsetEmbed d J M‖ ≤ ‖finsetEmbed d J M - star x * x‖ := by
      have hdiff : finsetEmbed d J M =
          spinFinsetExpectation d J (finsetEmbed d J M - star x * x) := by
        rw [map_sub, spinFinsetExpectation_finsetEmbed_self, hE_zero J, sub_zero]
      nth_rw 1 [hdiff]
      exact norm_spinFinsetExpectation_apply_le d J _
    calc ‖star x * x‖
      _ = ‖(star x * x - finsetEmbed d J M) + finsetEmbed d J M‖ := by congr 1; abel
      _ ≤ ‖star x * x - finsetEmbed d J M‖ + ‖finsetEmbed d J M‖ := norm_add_le _ _
      _ = ‖finsetEmbed d J M - star x * x‖ + ‖finsetEmbed d J M‖ := by
        rw [norm_sub_rev (star x * x)]
      _ ≤ ‖finsetEmbed d J M - star x * x‖ + ‖finsetEmbed d J M - star x * x‖ :=
        add_le_add le_rfl hM_le
      _ ≤ 0 + ε := by linarith
  have hx2 : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, hxx, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hx2)

/-- `CStarAlgebra.tracialState d` is the unique tracial state on `QuasiLocalSiteAlgebra d`. -/
theorem tracialState_unique {φ : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ} (hφ : φ.IsTracialState) :
    φ = tracialState d := by
  classical
  refine PositiveLinearMap.ext fun x ↦ ?_
  refine quasiLocalSiteAlgebra_induction_on d (C := fun y ↦ φ y = tracialState d y) x
    (isClosed_eq (map_continuous φ) (map_continuous (tracialState d))) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ φ (strictEmbed d w) = tracialState d (strictEmbed d w)) z fun J M ↦ ?_
  rw [← finsetEmbed_apply]
  let f : Matrix (SpinConfig d J) (SpinConfig d J) ℂ →ₗ[ℂ] ℂ :=
    φ.toLinearMap.comp
      ((finsetEmbed d J).toAlgHom.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap)
  obtain ⟨ρ, hρ, -⟩ := LinearMap.existsUnique_trace_mul_eq f
  have hρ_scalar : ρ ∈ Set.range (Matrix.scalar (SpinConfig d J)) := by
    rw [Matrix.mem_range_scalar_iff_trace_mul_mul_comm]
    intro A B
    rw [Matrix.mul_assoc, ← hρ, Matrix.mul_assoc, ← hρ]
    have hAB : f (A * B) = φ (finsetEmbed d J (CStarMatrix.ofMatrix A) *
        finsetEmbed d J (CStarMatrix.ofMatrix B)) := by
      change φ (finsetEmbed d J (CStarMatrix.ofMatrix (A * B))) = _
      rw [CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, map_mul, map_mul]
    have hBA : f (B * A) = φ (finsetEmbed d J (CStarMatrix.ofMatrix B) *
        finsetEmbed d J (CStarMatrix.ofMatrix A)) := by
      change φ (finsetEmbed d J (CStarMatrix.ofMatrix (B * A))) = _
      rw [CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, map_mul, map_mul]
    rw [hAB, hBA, hφ.map_mul_comm]
  obtain ⟨c, hc⟩ := hρ_scalar
  have hc_val : (Fintype.card (SpinConfig d J) : ℂ) * c = 1 := by
    have h1 : f 1 = 1 := by
      change φ (finsetEmbed d J (CStarMatrix.ofMatrix 1)) = 1
      have hone : CStarMatrix.ofMatrix (1 : Matrix (SpinConfig d J) (SpinConfig d J) ℂ) = 1 := rfl
      rw [hone, map_one, hφ.map_one]
    rw [hρ 1, Matrix.mul_one, ← hc, Matrix.scalar_apply, Matrix.trace_diagonal,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hc_inv : c = (Fintype.card (SpinConfig d J) : ℂ)⁻¹ := by
    have hcard : (Fintype.card (SpinConfig d J) : ℂ) ≠ 0 := by
      have : Nonempty (SpinConfig d J) := ⟨fun i ↦ ⟨0, (d i).pos⟩⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact eq_inv_of_mul_eq_one_right hc_val
  have hfM : φ (finsetEmbed d J M) = f (CStarMatrix.ofMatrix.symm M) := by
    change φ (finsetEmbed d J M) =
      φ (finsetEmbed d J (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M)))
    rw [Equiv.apply_symm_apply]
  rw [hfM, hρ, ← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, hc_inv, tracialState_finsetEmbed]

/-- Any unital $*$-algebra isomorphism between quasi-local spin algebras intertwines their
canonical tracial states. -/
theorem tracialState_starAlgEquiv {Γ₁ Γ₂ : Type*} {d₁ : Γ₁ → ℕ+} {d₂ : Γ₂ → ℕ+}
    (e : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (x : QuasiLocalSiteAlgebra d₁) :
    tracialState d₂ (e x) = tracialState d₁ x := by
  let φ : QuasiLocalSiteAlgebra d₁ →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ ((tracialState d₂).toLinearMap.comp e.toStarAlgHom.toAlgHom.toLinearMap)
      fun a ha ↦ by
        obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
        change 0 ≤ tracialState d₂ (e (star y * y))
        rw [map_mul, map_star]
        exact (tracialState d₂).map_nonneg (star_mul_self_nonneg _)
  have hφ : φ.IsTracialState := by
    refine ⟨?_, fun a b ↦ ?_⟩
    · change tracialState d₂ (e 1) = 1
      rw [map_one, (tracialState_isTracialState d₂).map_one]
    · change tracialState d₂ (e (a * b)) = tracialState d₂ (e (b * a))
      rw [map_mul e, map_mul e, (tracialState_isTracialState d₂).map_mul_comm]
  exact congrArg (fun ψ : QuasiLocalSiteAlgebra d₁ →ₚ[ℂ] ℂ ↦ ψ x)
    (tracialState_unique d₁ hφ)

end TracialState

section NonVacuity

/-- Non-vacuity witness: on the qubit chain `d = fun _ ↦ 2`, `tracialState d 1 = 1` and
`tracialState d` evaluates to `2⁻¹` on the single-site rank-one diagonal projection `diag(1, 0)`. -/
theorem nonVacuity_tracialState_qubit :
    tracialState (fun _ : ℕ ↦ (2 : ℕ+)) 1 = 1 ∧
      tracialState (fun _ : ℕ ↦ (2 : ℕ+))
        (siteEmbed (fun _ : ℕ ↦ (2 : ℕ+)) 0
          (CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0]))) =
        (2 : ℂ)⁻¹ := by
  let d : ℕ → ℕ+ := fun _ ↦ (2 : ℕ+)
  refine ⟨(tracialState_isTracialState d).map_one, ?_⟩
  have hi : (0 : ℕ) ∈ ({0} : Finset ℕ) := Finset.mem_singleton_self 0
  let eSingle : Fin (d 0) ≃ SpinConfig d {0} :=
    { toFun := fun k j ↦
        Fin.cast (congrArg (fun m ↦ (d m : ℕ)) (Finset.mem_singleton.mp j.2).symm) k
      invFun := fun σ ↦ σ ⟨0, hi⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ by
        ext j; have hj : j = ⟨0, hi⟩ := Subtype.ext (Finset.mem_singleton.mp j.2); subst hj; rfl }
  let a0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let a : LocalSpinMat d 0 := CStarMatrix.ofMatrix a0
  have hsite : siteEmbed d 0 a = finsetEmbed d {0} (CStarMatrix.reindexₐ ℂ ℂ eSingle a) := by
    have hsingle : finsetMatrixEquiv d {0} (PiTensorProduct.singleAlgHom ⟨0, hi⟩ a) =
        CStarMatrix.reindexₐ ℂ ℂ eSingle a := by
      refine CStarMatrix.ext fun σ τ ↦ ?_
      rw [PiTensorProduct.singleAlgHom_apply, finsetMatrixEquiv_def]
      let _ : Unique ↥({0} : Finset ℕ) :=
        ⟨⟨0, hi⟩, fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.2)⟩
      rw [Fintype.prod_unique]
      have hd : (default : ↥({0} : Finset ℕ)) = ⟨0, hi⟩ := Subsingleton.elim _ _
      rw [hd, CStarMatrix.reindexₐ_apply]
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]; rfl
    rw [← hsingle, siteEmbed_apply, finsetEmbed_apply, strictOfFinset_finsetMatrixEquiv,
      strictSingle_apply, PaperLib.InfiniteTensorAlgebra.ofFinset_singleAlgHom]
  rw [show siteEmbed d 0 (CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0])) =
      siteEmbed d 0 a from rfl, hsite, tracialState_finsetEmbed]
  have hcard : Fintype.card (SpinConfig d {0}) = 2 := by
    rw [← Fintype.card_congr eSingle, Fintype.card_fin]; rfl
  have htr : (CStarMatrix.ofMatrix.symm (CStarMatrix.reindexₐ ℂ ℂ eSingle a)).trace = 1 := by
    change ∑ σ : SpinConfig d {0}, (CStarMatrix.reindexₐ ℂ ℂ eSingle a) σ σ = 1
    rw [Fintype.sum_equiv eSingle.symm _ (fun k ↦ a k k) fun σ ↦ by
      rw [CStarMatrix.reindexₐ_apply]; rfl]
    have hsum (f : Fin (d 0) → ℂ) : (∑ j, f j) = f 0 + f 1 := Fin.sum_univ_two f
    rw [hsum]
    change a0 0 0 + a0 1 1 = 1
    simp [a0]
  rw [hcard, htr, mul_one]; norm_num

end NonVacuity

end CStarAlgebra
