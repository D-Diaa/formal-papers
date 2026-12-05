module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Normed.Module.Alternating.Dual
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import TauCeti.Analysis.Calculus.DifferentialForm.Coordinates
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# Measurable Reduced-Boundary Orientations, Codimension-One Form Duality, and Oriented Gauss–Green

Algebraic, Borel-measurable orientation, and differential-form Gauss–Green foundations for the
De Giorgi–Stokes boundary theorem (`\label{thm:gmt-degiorgi-stokes-and-witnesses}`(1)) on an open
domain `Ω : Opens E` of a finite-dimensional real inner product space `E` with orientation
`o : Orientation ℝ E (Fin (m + 1))`:

1. **Borel measurable oriented boundary `m`-vector field and sign
   (`TauCeti.reducedBoundaryOrientation`, `TauCeti.reducedBoundarySign`)**:
   vanishing when `Module.finrank ℝ E ≠ m + 1` or `x ∉ TauCeti.reducedBoundary volume Ω s` and
   globally Borel measurable (`TauCeti.measurable_reducedBoundaryOrientation`). When
   `Module.finrank ℝ E = m + 1`, at *every* `x ∈ TauCeti.reducedBoundary volume Ω s` there exists an
   orthonormal `m`-tuple `v : Fin m → E` in `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ` with
   `TauCeti.reducedBoundaryOrientation o Ω s x = exteriorPower.ιMulti ℝ m v` and
   `TauCeti.reducedBoundarySign o Ω s x * b.toBasis.det (Fin.cons (ν_s x) v) = 1` for every
   `o`-positively oriented orthonormal basis `b` (with `reducedBoundarySign = 1` when `1 ≤ m`, and
   `reducedBoundarySign ∈ {1, -1} ⊆ ℤ` when `m = 0`).
2. **Codimension-one test-form / vector-field correspondence and Cartan divergence identity**:
   `Module.Basis.topFormDualVectorCLM` and `Module.Basis.topFormVectorTestCLM` satisfy
   `b.continuousDet.curryLeft (φ x) = ζ x`,
   `(TestFunction.extDerivCLM ζ x) b = TestFunction.divergenceCLM φ x`, and
   `exteriorPower.formDualEquiv ℝ E m (exteriorPower.ιMulti ℝ m v) (ζ x) =
   b.toBasis.det (Fin.cons ν v) * ⟪φ x, ν⟫`.
3. **Oriented Gauss–Green differential-form identities**:
   `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` identity
   `integral_extDerivCLM_eq_integral_reducedBoundaryOrientation` and its `1 ≤ m` (`θ = 1`) and
   `(Ω : Set E) ∩ s` variants.

## Main declarations

- `TauCeti.reducedBoundaryOrientation`, `TauCeti.reducedBoundarySign`,
  `TauCeti.measurable_formDualEquiv_reducedBoundaryOrientation`,
  `TauCeti.measurable_reducedBoundaryOrientation`, `TauCeti.measurable_reducedBoundarySign`,
  `TauCeti.exists_orthonormal_reducedBoundaryOrientation`,
  `TauCeti.exists_orthonormal_reducedBoundaryOrientation_of_one_le`,
  `TauCeti.reducedBoundarySign_mem_pair`, `TauCeti.abs_reducedBoundarySign`,
  `TauCeti.exists_int_reducedBoundarySign`
- `Module.Basis.topFormDualVectorCLM`, `Module.Basis.continuousDet_curryLeft_topFormDualVectorCLM`,
  `Module.Basis.topFormVectorTestCLM`, `Module.Basis.extDerivCLM_apply_eq_divergenceCLM`,
  `OrthonormalBasis.formDualEquiv_ιMulti_eq_det_mul_inner`
- `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` theorems:
  `integral_extDerivCLM_eq_integral_reducedBoundaryOrientation`,
  `integral_inter_extDerivCLM_eq_reducedBoundaryOrientation`,
  `integral_extDerivCLM_eq_reducedBoundaryOrientation_of_one_le`,
  `integral_inter_extDerivCLM_eq_reducedBoundaryOrientation_one_le`

-:
  `\label{thm:gmt-degiorgi-stokes-and-witnesses}` (item 1, boundary orientation, interior-product /
  Cartan divergence correspondence, and oriented Gauss–Green identity):
  `TauCeti.reducedBoundaryOrientation`, `TauCeti.reducedBoundarySign`,
  `TauCeti.measurable_reducedBoundaryOrientation`, `TauCeti.measurable_reducedBoundarySign`,
  `TauCeti.exists_orthonormal_reducedBoundaryOrientation`,
  `TauCeti.exists_orthonormal_reducedBoundaryOrientation_of_one_le`,
  `Module.Basis.topFormDualVectorCLM`, `Module.Basis.continuousDet_curryLeft_topFormDualVectorCLM`,
  `Module.Basis.topFormVectorTestCLM`, `Module.Basis.extDerivCLM_apply_eq_divergenceCLM`,
  `OrthonormalBasis.formDualEquiv_ιMulti_eq_det_mul_inner`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`:
  `integral_extDerivCLM_eq_integral_reducedBoundaryOrientation`,
  `integral_extDerivCLM_eq_reducedBoundaryOrientation_of_one_le`.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace InnerProductSpace TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

/-! ### 1. Codimension-One Alternating-Form / Vector-Field Duality and Cartan Divergence -/

namespace Module.Basis
section TopFormDualVector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
private lemma det_cons_basis_removeNth (b : Basis (Fin (m + 1)) ℝ E) (i j : Fin (m + 1)) :
    b.det (Fin.cons (b i) (j.removeNth b)) = if i = j then (-1 : ℝ) ^ (i : ℕ) else 0 := by
  split_ifs with hij
  · subst hij
    rw [Fin.cons_removeNth_eq_comp_cycleRange_symm b i, b.det.map_perm b i.cycleRange.symm,
      b.det_self, Equiv.Perm.sign_symm, Fin.sign_cycleRange]; simp [Units.smul_def]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    exact b.det.map_eq_zero_of_eq (Fin.cons (b (j.succAbove k)) (j.removeNth b))
      (by simp [Fin.removeNth]) (Fin.succ_ne_zero k).symm

private lemma eq_of_apply_removeNth_basis_eq (b : Basis (Fin (m + 1)) ℝ E)
    {ω₁ ω₂ : E [⋀^Fin m]→L[ℝ] ℝ}
    (h : ∀ j : Fin (m + 1), ω₁ (j.removeNth b) = ω₂ (j.removeNth b)) : ω₁ = ω₂ := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  apply (TauCeti.alternatingFormEquiv E m).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (b.exteriorPower m) fun s ↦ ?_
  have hs_compl : ((Finset.univ : Finset (Fin (m + 1))) \ s.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, s.2]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hs_compl
  have hs_eq : s.1 = Finset.univ.erase j := by
    ext x; have hx := Finset.ext_iff.mp hj x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hx
    simp [Finset.mem_erase, not_iff_comm.mp hx]
  have hemb : Set.powersetCard.ofFinEmbEquiv.symm s = j.succAboveOrderEmb :=
    OrderEmbedding.eq_of_range_eq <| by
      ext x; rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
        ← Set.powersetCard.mem_coe_iff, hs_eq, Finset.mem_erase]; simp [Fin.range_succAbove]
  have hbs : b.exteriorPower m s = exteriorPower.ιMulti ℝ m (j.removeNth b) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hemb]; rfl
  rw [hbs, TauCeti.inner_alternatingFormEquiv_symm_ιMulti,
    TauCeti.inner_alternatingFormEquiv_symm_ιMulti, h j]

/-- Continuous linear map sending a codimension-one continuous alternating `m`-form
`ζ : E [⋀^Fin m]→L[ℝ] ℝ` to `∑ i : Fin (m + 1), ((-1)^i * ζ (i.removeNth b)) • b i`, representing
`ζ` via interior multiplication `v ↦ b.continuousDet.curryLeft v`. -/
noncomputable def topFormDualVectorCLM (b : Basis (Fin (m + 1)) ℝ E) :
    (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] E :=
  ∑ i : Fin (m + 1),
    (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp
      ((-1 : ℝ) ^ (i : ℕ) • ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth b))

/-- Unfolding definition of `Module.Basis.topFormDualVectorCLM`. -/
theorem topFormDualVectorCLM_def (b : Basis (Fin (m + 1)) ℝ E) :
    b.topFormDualVectorCLM = ∑ i : Fin (m + 1), (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp
      ((-1 : ℝ) ^ (i : ℕ) • ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth b)) := rfl

/-- Explicit signed basis expansion of `b.topFormDualVectorCLM ζ`. -/
theorem topFormDualVectorCLM_apply_eq_sum (b : Basis (Fin (m + 1)) ℝ E) (ζ : E [⋀^Fin m]→L[ℝ] ℝ) :
    b.topFormDualVectorCLM ζ =
      ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ) * ζ (i.removeNth b)) • b i := by
  simp [topFormDualVectorCLM_def, mul_smul]

/-- Coordinate representation of `b.topFormDualVectorCLM ζ` in the basis `b`. -/
@[simp, grind =] theorem repr_topFormDualVectorCLM_apply (b : Basis (Fin (m + 1)) ℝ E)
    (ζ : E [⋀^Fin m]→L[ℝ] ℝ) (i : Fin (m + 1)) :
    b.repr (b.topFormDualVectorCLM ζ) i = (-1 : ℝ) ^ (i : ℕ) * ζ (i.removeNth b) := by
  rw [topFormDualVectorCLM_apply_eq_sum, ← b.coord_apply, map_sum]
  simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

/-- **Interior-product inversion in codimension one.** Contracting `b.continuousDet` on the left
with `b.topFormDualVectorCLM ζ` recovers `ζ` identically. -/
@[simp, grind =] theorem continuousDet_curryLeft_topFormDualVectorCLM (b : Basis (Fin (m + 1)) ℝ E)
    (ζ : E [⋀^Fin m]→L[ℝ] ℝ) : b.continuousDet.curryLeft (b.topFormDualVectorCLM ζ) = ζ := by
  refine eq_of_apply_removeNth_basis_eq b fun j ↦ ?_
  rw [topFormDualVectorCLM_apply_eq_sum, map_sum, ContinuousAlternatingMap.sum_apply]
  trans ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ) * ζ (i.removeNth b)) *
      b.det (Fin.cons (b i) (j.removeNth b))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, Basis.continuousDet_apply, smul_eq_mul]; rfl
  · simp_rw [det_cons_basis_removeNth]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp only [↓reduceIte]
    calc ((-1 : ℝ) ^ (j : ℕ) * ζ (j.removeNth b)) * (-1 : ℝ) ^ (j : ℕ)
        = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * ζ (j.removeNth b) := by ring
      _ = ζ (j.removeNth b) := by rw [← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]

/-- **Uniqueness of the interior-product vector representative.** A vector `u : E` satisfies
`b.continuousDet.curryLeft u = ζ` if and only if `u = b.topFormDualVectorCLM ζ`. -/
theorem continuousDet_curryLeft_eq_iff (b : Basis (Fin (m + 1)) ℝ E) (u : E)
    (ζ : E [⋀^Fin m]→L[ℝ] ℝ) :
    b.continuousDet.curryLeft u = ζ ↔ u = b.topFormDualVectorCLM ζ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ b.continuousDet_curryLeft_topFormDualVectorCLM ζ⟩
  subst h; refine b.ext_elem fun j ↦ ?_
  rw [repr_topFormDualVectorCLM_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    Basis.continuousDet_apply]
  have hvec : Matrix.vecCons u (j.removeNth b) = Fin.cons u (j.removeNth b) := rfl
  rw [hvec]
  let z0 : Fin (m + 1) → E := Fin.cons (0 : E) (j.removeNth b)
  have hcons : (Fin.cons u (j.removeNth b) : Fin (m + 1) → E) = Function.update z0 0 u := by
    ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp [z0]
  have hterm (i : Fin (m + 1)) : b.det (Function.update z0 0 (b.repr u i • b i)) =
      b.repr u i * (if i = j then (-1 : ℝ) ^ (i : ℕ) else 0) := by
    rw [b.det.map_update_smul, smul_eq_mul]; congr 1
    have hup : Function.update z0 0 (b i) = Fin.cons (b i) (j.removeNth b) := by
      ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp [z0]
    rw [hup, det_cons_basis_removeNth]
  have hsum : b.det (Fin.cons u (j.removeNth b)) = b.repr u j * (-1 : ℝ) ^ (j : ℕ) := by
    rw [hcons, ← b.sum_repr u, b.det.map_update_sum]; simp_rw [hterm]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp
  rw [hsum]
  calc b.repr u j = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * b.repr u j := by
        rw [← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]
    _ = (-1 : ℝ) ^ (j : ℕ) * (b.repr u j * (-1 : ℝ) ^ (j : ℕ)) := by ring

/-- Continuous linear map sending a test `m`-form `ζ ∈ 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)` to its
interior-product test vector field `φ ∈ 𝓓(Ω, E)` with respect to `b : Basis (Fin (m + 1)) ℝ E`. -/
noncomputable def topFormVectorTestCLM {Ω : Opens E} (b : Basis (Fin (m + 1)) ℝ E) :
    𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] 𝓓(Ω, E) := postcompCLM b.topFormDualVectorCLM

/-- Unfolding definition of `Module.Basis.topFormVectorTestCLM`. -/
theorem topFormVectorTestCLM_def {Ω : Opens E} (b : Basis (Fin (m + 1)) ℝ E) :
    b.topFormVectorTestCLM (Ω := Ω) = postcompCLM b.topFormDualVectorCLM := rfl

/-- Pointwise evaluation of `Module.Basis.topFormVectorTestCLM`. -/
@[simp, grind =] theorem topFormVectorTestCLM_apply {Ω : Opens E} (b : Basis (Fin (m + 1)) ℝ E)
    (ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) (x : E) :
    b.topFormVectorTestCLM ζ x = b.topFormDualVectorCLM (ζ x) := rfl

/-- Pointwise interior-product inversion for `b.topFormVectorTestCLM ζ` at `x : E`. -/
theorem continuousDet_curryLeft_topFormVectorTestCLM {Ω : Opens E}
    (b : Basis (Fin (m + 1)) ℝ E) (ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) (x : E) :
    b.continuousDet.curryLeft (b.topFormVectorTestCLM ζ x) = ζ x :=
  b.continuousDet_curryLeft_topFormDualVectorCLM (ζ x)

/-- **Top-degree Cartan exterior-derivative / divergence identity.** For every basis
`b : Basis (Fin (m + 1)) ℝ E` and test `m`-form `ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)`, evaluating
`TestFunction.extDerivCLM ζ x` on `b` equals
`TestFunction.divergenceCLM (b.topFormVectorTestCLM ζ) x`. -/
theorem extDerivCLM_apply_eq_divergenceCLM [FiniteDimensional ℝ E] {Ω : Opens E}
    (b : Basis (Fin (m + 1)) ℝ E) (ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) (x : E) :
    (extDerivCLM ζ x) b = divergenceCLM (b.topFormVectorTestCLM ζ) x := by
  rw [divergenceCLM_apply_eq_sum b (b.topFormVectorTestCLM ζ) x, extDerivCLM_apply,
    ← extDerivWithin_univ, ← DifferentiableWithinAt.sum_fderivWithin_signedRemoveNth
      ((ζ.contDiff.differentiable (by simp) x).differentiableWithinAt) uniqueDiffWithinAt_univ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderivWithin_univ]
  let P_i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hcoord : (fun y ↦ b.repr (b.topFormVectorTestCLM ζ y) i) =
      P_i ∘ (ContinuousAlternatingMap.signedRemoveNth b ∘ (ζ : E → _)) := by ext y; simp [P_i]
  have hd : DifferentiableAt ℝ (ContinuousAlternatingMap.signedRemoveNth b ∘ (ζ : E → _)) x :=
    (ContinuousAlternatingMap.signedRemoveNth b).differentiableAt.comp x
      (ζ.contDiff.differentiable (by simp) x)
  rw [hcoord, (P_i.differentiableAt.comp x hd).lineDeriv_eq_fderiv,
    (P_i.hasFDerivAt.comp x hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

end TopFormDualVector
end Module.Basis

namespace OrthonormalBasis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
/-- **Codimension-one normal-pairing identity.** For any orthonormal basis
`b : OrthonormalBasis (Fin (m + 1)) ℝ E`, `m`-form `ζ : E [⋀^Fin m]→L[ℝ] ℝ`, unit vector `ν : E`,
and `m`-tuple `v : Fin m → E` in `(ℝ ∙ ν)ᗮ`, pairing `v₁ ∧ ⋯ ∧ vₘ` with `ζ` equals
`b.toBasis.det (Fin.cons ν v) * ⟪b.toBasis.topFormDualVectorCLM ζ, ν⟫`. -/
theorem formDualEquiv_ιMulti_eq_det_mul_inner (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (ζ : E [⋀^Fin m]→L[ℝ] ℝ) {ν : E} (hν : ‖ν‖ = 1) {v : Fin m → E}
    (hv_orth : ∀ k, v k ∈ (ℝ ∙ ν)ᗮ) :
    exteriorPower.formDualEquiv ℝ E m (exteriorPower.ιMulti ℝ m v) ζ =
      b.toBasis.det (Fin.cons ν v) * ⟪b.toBasis.topFormDualVectorCLM ζ, ν⟫ := by
  set φ : E := b.toBasis.topFormDualVectorCLM ζ
  rw [exteriorPower.formDualEquiv_ιMulti_apply,
    ← b.toBasis.continuousDet_curryLeft_topFormDualVectorCLM ζ,
    ContinuousAlternatingMap.curryLeft_apply_apply, Module.Basis.continuousDet_apply]
  have hvec : Matrix.vecCons φ v = Fin.cons φ v := rfl
  rw [hvec]
  by_cases hv : LinearIndependent ℝ v
  · have hdim_orth : finrank ℝ (ℝ ∙ ν)ᗮ = m := by
      have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (hν ▸ one_ne_zero)
      have : Fact (finrank ℝ E = m + 1) := ⟨by simpa using finrank_eq_card_basis b.toBasis⟩
      exact Submodule.finrank_orthogonal_span_singleton hν0
    let w : Fin m → (ℝ ∙ ν)ᗮ := fun k ↦ ⟨v k, hv_orth k⟩
    have hw_li : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp hv c <| by
        have hc' := congrArg Subtype.val hc; simpa [Submodule.coe_sum, w] using hc'
    have hφ_orth : φ - ⟪φ, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
    have hmem_span : (⟨φ - ⟪φ, ν⟫ • ν, hφ_orth⟩ : (ℝ ∙ ν)ᗮ) ∈ Submodule.span ℝ (Set.range w) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · have h0 : φ - ⟪φ, ν⟫ • ν = 0 :=
          (Submodule.mem_bot ℝ).mp (Submodule.finrank_eq_zero.mp hdim_orth ▸ hφ_orth)
        rw [show (⟨φ - ⟪φ, ν⟫ • ν, hφ_orth⟩ : (ℝ ∙ ν)ᗮ) = 0 from Subtype.ext h0]
        exact Submodule.zero_mem _
      · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm0)
        rw [hw_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim_orth])]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem_span
    have hφ_decomp : φ = ⟪φ, ν⟫ • ν + ∑ k : Fin m, c k • v k := by
      have hc' := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, w] at hc'
      calc φ = ⟪φ, ν⟫ • ν + (φ - ⟪φ, ν⟫ • ν) := by abel
        _ = ⟪φ, ν⟫ • ν + ∑ k : Fin m, c k • v k := by rw [← hc']
    let zν : Fin (m + 1) → E := Fin.cons ν v
    have hcons_add : (Fin.cons φ v : Fin (m + 1) → E) = Function.update zν 0 φ := by
      ext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [zν]
    have hzν0 : Function.update zν 0 ν = Fin.cons ν v := by
      ext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [zν]
    have hsum0 : ∑ k ∈ Finset.univ, b.toBasis.det (Function.update zν 0 (c k • v k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [b.toBasis.det.map_update_smul]
        have hdup : b.toBasis.det (Function.update zν 0 (v k)) = 0 :=
          b.toBasis.det.map_eq_zero_of_eq _ (by simp [zν]) (Fin.succ_ne_zero k).symm
        simp [hdup]
    calc b.toBasis.det (Fin.cons φ v)
        = b.toBasis.det (Function.update zν 0 (⟪φ, ν⟫ • ν + ∑ k : Fin m, c k • v k)) := by
            rw [hcons_add, ← hφ_decomp]
      _ = ⟪φ, ν⟫ * b.toBasis.det (Fin.cons ν v) +
            ∑ k ∈ Finset.univ, b.toBasis.det (Function.update zν 0 (c k • v k)) := by
            rw [b.toBasis.det.map_update_add, b.toBasis.det.map_update_smul, hzν0,
              b.toBasis.det.map_update_sum, smul_eq_mul]
      _ = b.toBasis.det (Fin.cons ν v) * ⟪φ, ν⟫ := by rw [hsum0, add_zero, mul_comm]
  · have hcons_dep : ¬ LinearIndependent ℝ (Fin.cons ν v) := fun hli ↦
      hv (hli.comp Fin.succ (Fin.succ_injective m))
    have hcons_φ_dep : ¬ LinearIndependent ℝ (Fin.cons φ v) := fun hli ↦
      hv (hli.comp Fin.succ (Fin.succ_injective m))
    rw [b.toBasis.det.map_linearDependent _ hcons_φ_dep,
      b.toBasis.det.map_linearDependent _ hcons_dep, zero_mul]

end OrthonormalBasis

/-! ### 2. Borel Measurable Oriented Reduced-Boundary `m`-Vector Field and Sign -/

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section BoundaryOrientation

private noncomputable def frameForIndex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ {m : ℕ}, OrthonormalBasis (Fin (m + 1)) ℝ E → Fin (m + 1) → E → Fin m → E
  | 0, _, _, _ => 0
  | _ + 1, b, k, ν =>
    let v₀ := gramSchmidtNormed ℝ (fun i ↦ b (k.succAbove i) - ⟪b (k.succAbove i), ν⟫ • ν)
    Function.update v₀ 0 (b.toBasis.det (Fin.cons ν v₀) • v₀ 0)

private lemma measurable_frameForIndex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (k : Fin (m + 1)) :
    Measurable (frameForIndex b k) := by
  cases m with
  | zero => exact measurable_const
  | succ m =>
    let u : Fin (m + 1) → E → E := fun i ν ↦ b (k.succAbove i) - ⟪b (k.succAbove i), ν⟫ • ν
    have hu : ∀ i, Measurable (u i) := fun i ↦
      measurable_const.sub ((measurable_const.inner measurable_id).smul measurable_id)
    have hv₀ : Measurable (fun ν : E ↦ gramSchmidtNormed ℝ (fun i ↦ u i ν)) :=
      measurable_pi_iff.mpr fun i ↦ Measurable.gramSchmidtNormed hu i
    refine measurable_pi_iff.mpr fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [frameForIndex, Function.update_self]
      have hcons : Measurable (fun ν : E ↦
          (Fin.cons ν (gramSchmidtNormed ℝ (fun i ↦ u i ν)) : Fin (m + 2) → E)) :=
        measurable_pi_iff.mpr fun l ↦
          Fin.cases measurable_id (fun i ↦ measurable_pi_iff.mp hv₀ i) l
      have hdet_cont : Continuous (b.toBasis.continuousDet : (Fin (m + 2) → E) → ℝ) :=
        b.toBasis.continuousDet.cont
      have hdet : Measurable fun ν : E ↦
          b.toBasis.det (Fin.cons ν (gramSchmidtNormed ℝ (fun i ↦ u i ν))) := by
        simpa only [Function.comp_def, Module.Basis.continuousDet_apply] using
          hdet_cont.measurable.comp hcons
      exact hdet.smul (measurable_pi_iff.mp hv₀ 0)
    · simpa [frameForIndex, hj] using measurable_pi_iff.mp hv₀ j

private noncomputable def selectOrthogonalFrame {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E) :
    ℕ → E → Fin m → E
  | 0, _ => 0
  | j + 1, ν =>
    let k : Fin (m + 1) := ⟨min j m, by omega⟩
    have := Classical.dec (⟪ν, b k⟫ = 0)
    if ⟪ν, b k⟫ = 0 then selectOrthogonalFrame b j ν else frameForIndex b k ν

private lemma measurable_selectOrthogonalFrame {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) :
    ∀ j : ℕ, Measurable (selectOrthogonalFrame b j)
  | 0 => measurable_const
  | j + 1 => by
    dsimp [selectOrthogonalFrame]
    refine Measurable.ite ?_ (measurable_selectOrthogonalFrame b j) (measurable_frameForIndex b _)
    exact (measurableSet_singleton (0 : ℝ)).preimage (measurable_id.inner measurable_const)

private lemma exists_frameForIndex_of_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {ν : E} (hν : ‖ν‖ = 1) :
    ∃ k : Fin (m + 1), ⟪ν, b k⟫ ≠ 0 ∧ selectOrthogonalFrame b (m + 1) ν = frameForIndex b k ν := by
  have hex : ∀ j ≤ m + 1, (∃ l : Fin (m + 1), (l : ℕ) < j ∧ ⟪ν, b l⟫ ≠ 0) →
      ∃ k : Fin (m + 1), ⟪ν, b k⟫ ≠ 0 ∧ selectOrthogonalFrame b j ν = frameForIndex b k ν := by
    intro j hj
    induction j with
    | zero => rintro ⟨l, hl, _⟩; omega
    | succ j ih =>
      intro hlt; dsimp [selectOrthogonalFrame]
      let k : Fin (m + 1) := ⟨min j m, by omega⟩
      split_ifs with h0
      · refine ih (by omega) ?_
        obtain ⟨l, hl_lt, hl_ne⟩ := hlt; refine ⟨l, ?_, hl_ne⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl_lt with h1 | h2
        · exact h1
        · exfalso
          have hlk : l = k := Fin.ext (by dsimp [k]; omega)
          exact hl_ne (hlk ▸ h0)
      · exact ⟨k, h0, rfl⟩
  refine hex (m + 1) le_rfl ?_
  by_contra! h0; have hsum := b.sum_sq_inner_left ν
  simp [show ∀ l : Fin (m + 1), ⟪ν, b l⟫ = 0 from fun l ↦ h0 l l.2, hν] at hsum

private lemma linearIndependent_proj_succAbove {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    {ν : E} {k : Fin (m + 1)} (hk : ⟪ν, b k⟫ ≠ 0) :
    LinearIndependent ℝ (fun i : Fin m ↦ b (k.succAbove i) - ⟪b (k.succAbove i), ν⟫ • ν) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∑ i : Fin m, c i • b (k.succAbove i) =
      (∑ i : Fin m, c i * ⟪b (k.succAbove i), ν⟫) • ν := by
    have h1 : ∑ i : Fin m, c i • (b (k.succAbove i) - ⟪b (k.succAbove i), ν⟫ • ν) =
        (∑ i : Fin m, c i • b (k.succAbove i)) -
          (∑ i : Fin m, c i * ⟪b (k.succAbove i), ν⟫) • ν := by
      simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul]
    exact sub_eq_zero.mp (h1 ▸ hc)
  have hcoeff_k := congrArg (fun w ↦ ⟪b k, w⟫) hsum
  simp only [inner_sum, real_inner_smul_right] at hcoeff_k
  have hlhs0 : (∑ i : Fin m, c i * ⟪b k, b (k.succAbove i)⟫) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [b.orthonormal.2 (k.succAbove_ne i).symm, mul_zero]
  rw [hlhs0, real_inner_comm] at hcoeff_k
  rw [(mul_eq_zero.mp hcoeff_k.symm).resolve_right hk, zero_smul] at hsum
  exact Fintype.linearIndependent_iff.mp
    (b.toBasis.linearIndependent.comp k.succAbove k.succAbove_right_injective) c hsum

private lemma orthonormal_cons_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {ν : E} (hν : ‖ν‖ = 1) {v : Fin m → E}
    (hv : Orthonormal ℝ v) (hv_orth : ∀ i, v i ∈ (ℝ ∙ ν)ᗮ) : Orthonormal ℝ (Fin.cons ν v) := by
  rw [orthonormal_iff_ite]; intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [hν]
  · simp [(Fin.succ_ne_zero j').symm,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hv_orth j')]
  · simp [Fin.succ_ne_zero i', Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hv_orth i')]
  · simpa [Fin.succ_inj] using orthonormal_iff_ite.mp hv i' j'

private lemma det_cons_unit_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E) {ν : E}
    (hν : ‖ν‖ = 1) {v : Fin m → E} (hv : Orthonormal ℝ v) (hv_orth : ∀ i, v i ∈ (ℝ ∙ ν)ᗮ) :
    b.toBasis.det (Fin.cons ν v) = 1 ∨ b.toBasis.det (Fin.cons ν v) = -1 := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have horth := orthonormal_cons_of_orthogonal hν hv hv_orth
  have hdim : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
  let f : OrthonormalBasis (Fin (m + 1)) ℝ E := Basis.toOrthonormalBasis
    (Basis.mk horth.linearIndependent (horth.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, hdim])).ge) (by simpa using horth)
  simpa [f] using b.det_to_matrix_orthonormalBasis_real f

private lemma frameForIndex_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E) {k : Fin (m + 1)} {ν : E}
    (hν : ‖ν‖ = 1) (hk : ⟪ν, b k⟫ ≠ 0) :
    Orthonormal ℝ (frameForIndex b k ν) ∧ (∀ i, frameForIndex b k ν i ∈ (ℝ ∙ ν)ᗮ) ∧
      (1 ≤ m → b.toBasis.det (Fin.cons ν (frameForIndex b k ν)) = 1) := by
  cases m with
  | zero =>
    exact ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, fun h ↦ by omega⟩
  | succ m =>
    let u : Fin (m + 1) → E := fun i ↦ b (k.succAbove i) - ⟪b (k.succAbove i), ν⟫ • ν
    have hu_orth : ∀ i, u i ∈ (ℝ ∙ ν)ᗮ := fun i ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
    let v₀ := gramSchmidtNormed ℝ u
    have hv₀_on : Orthonormal ℝ v₀ := gramSchmidtNormed_orthonormal
      (linearIndependent_proj_succAbove b hk)
    have hv₀_orth : ∀ i, v₀ i ∈ (ℝ ∙ ν)ᗮ := fun i ↦ Submodule.span_le.mpr
      (Set.range_subset_iff.mpr hu_orth) <| by
        rw [← span_gramSchmidt ℝ u, ← span_gramSchmidtNormed_range]
        exact Submodule.subset_span (Set.mem_range_self i)
    let σ := b.toBasis.det (Fin.cons ν v₀)
    have hσ_pm : σ = 1 ∨ σ = -1 := det_cons_unit_orthonormal b hν hv₀_on hv₀_orth
    have hσ_sq : σ * σ = 1 := by rcases hσ_pm with h | h <;> simp [h]
    change Orthonormal ℝ (Function.update v₀ 0 (σ • v₀ 0)) ∧
      (∀ i, Function.update v₀ 0 (σ • v₀ 0) i ∈ (ℝ ∙ ν)ᗮ) ∧
      (1 ≤ m + 1 → b.toBasis.det (Fin.cons ν (Function.update v₀ 0 (σ • v₀ 0))) = 1)
    refine ⟨hv₀_on.orthonormal_of_forall_eq_or_eq_neg fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · rcases hσ_pm with h | h <;> simp [h]
      · simp [hi]
    · rcases eq_or_ne i 0 with rfl | hi
      · simpa using (ℝ ∙ ν)ᗮ.smul_mem σ (hv₀_orth 0)
      · simpa [hi] using hv₀_orth i
    · have hupd : (Fin.cons ν (Function.update v₀ 0 (σ • v₀ 0)) : Fin (m + 2) → E) =
          Function.update (Fin.cons ν v₀ : Fin (m + 2) → E) 1 (σ • v₀ 0) := by
        ext j; refine Fin.cases (by simp) (fun i ↦ ?_) j
        rcases eq_or_ne i 0 with rfl | hi
        · simp
        · simp [hi, show i.succ ≠ 1 from fun h ↦ hi (Fin.succ_inj.mp h)]
      rw [hupd, show v₀ 0 = (Fin.cons ν v₀ : Fin (m + 2) → E) 1 from rfl,
        b.toBasis.det.map_update_smul, Function.update_eq_self, smul_eq_mul]; exact hσ_sq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- **Borel measurable oriented `m`-vector field on the reduced boundary.** Given an orientation
`o : Orientation ℝ E (Fin (m + 1))`, an open set `Ω : Opens E`, and `s : Set E`,
`reducedBoundaryOrientation o Ω s x` equals `v₁(x) ∧ ⋯ ∧ vₘ(x) ∈ ⋀[ℝ]^m E` for a measurably
selected orthonormal basis `v(x)` of `(ℝ ∙ outerNormal volume Ω s x)ᗮ` when
`Module.finrank ℝ E = m + 1` and `x ∈ reducedBoundary volume Ω s`, and equals `0` otherwise. -/
@[no_expose] noncomputable def reducedBoundaryOrientation {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E) : E → ⋀[ℝ]^m E :=
  if h : finrank ℝ E = m + 1 then
    let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
    (reducedBoundary volume Ω s).indicator fun x ↦
      exteriorPower.ιMulti ℝ m (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x))
  else 0

private lemma reducedBoundaryOrientation_eq {m : ℕ} (o : Orientation ℝ E (Fin (m + 1)))
    (Ω : Opens E) (s : Set E) :
    reducedBoundaryOrientation o Ω s = if h : finrank ℝ E = m + 1 then
      let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
      (reducedBoundary volume Ω s).indicator fun x ↦
        exteriorPower.ιMulti ℝ m (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x))
    else 0 := rfl

/-- **Borel measurable boundary orientation sign.** Equal to `1` whenever `1 ≤ m` (where the
orthonormal tangent frame in `(ℝ ∙ ν_s(x))ᗮ` already absorbs the orientation sign) and equal to
`b₀.toBasis.det ![outerNormal volume Ω s x] ∈ {1, -1}` when `m = 0` (`Module.finrank ℝ E = 1`),
vanishing outside `reducedBoundary volume Ω s` or when `Module.finrank ℝ E ≠ m + 1`. -/
@[no_expose] noncomputable def reducedBoundarySign {m : ℕ} (o : Orientation ℝ E (Fin (m + 1)))
    (Ω : Opens E) (s : Set E) : E → ℝ :=
  if h : finrank ℝ E = m + 1 then
    let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
    (reducedBoundary volume Ω s).indicator fun x ↦
      b₀.toBasis.det (Fin.cons (outerNormalBorel volume Ω s x)
        (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x)))
  else 0

private lemma reducedBoundarySign_eq {m : ℕ} (o : Orientation ℝ E (Fin (m + 1)))
    (Ω : Opens E) (s : Set E) :
    reducedBoundarySign o Ω s = if h : finrank ℝ E = m + 1 then
      let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
      (reducedBoundary volume Ω s).indicator fun x ↦
        b₀.toBasis.det (Fin.cons (outerNormalBorel volume Ω s x)
          (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x)))
    else 0 := rfl

/-- Vanishing of `reducedBoundaryOrientation` when `Module.finrank ℝ E ≠ m + 1`. -/
@[simp, grind =] theorem reducedBoundaryOrientation_of_finrank_ne {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E)
    (h : finrank ℝ E ≠ m + 1) (x : E) : reducedBoundaryOrientation o Ω s x = 0 := by
  simp [reducedBoundaryOrientation_eq, h]

/-- Vanishing of `reducedBoundaryOrientation` outside `reducedBoundary volume Ω s`. -/
@[simp, grind =] theorem reducedBoundaryOrientation_of_notMem {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E) {x : E}
    (hx : x ∉ reducedBoundary volume Ω s) : reducedBoundaryOrientation o Ω s x = 0 := by
  rw [reducedBoundaryOrientation_eq]; split_ifs <;> simp [hx]

/-- Vanishing of `reducedBoundarySign` when `Module.finrank ℝ E ≠ m + 1`. -/
@[simp, grind =] theorem reducedBoundarySign_of_finrank_ne {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E)
    (h : finrank ℝ E ≠ m + 1) (x : E) : reducedBoundarySign o Ω s x = 0 := by
  simp [reducedBoundarySign_eq, h]

/-- Vanishing of `reducedBoundarySign` outside `reducedBoundary volume Ω s`. -/
@[simp, grind =] theorem reducedBoundarySign_of_notMem {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E) {x : E}
    (hx : x ∉ reducedBoundary volume Ω s) : reducedBoundarySign o Ω s x = 0 := by
  rw [reducedBoundarySign_eq]; split_ifs <;> simp [hx]

/-- **Borel measurability of `reducedBoundaryOrientation`** (read through the canonical normed dual
linear equivalence `exteriorPower.formDualEquiv ℝ E m`). -/
@[fun_prop] theorem measurable_formDualEquiv_reducedBoundaryOrientation {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E) :
    Measurable fun x ↦ exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s x) := by
  rw [reducedBoundaryOrientation_eq]; split_ifs with h
  · let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
    have hframe : Measurable fun x : E ↦
        selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x) :=
      (measurable_selectOrthogonalFrame b₀ (m + 1)).comp measurable_outerNormalBorel
    let W : (Fin m → E) →ₘₗ[ℝ] StrongDual ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
      (exteriorPower.formDualEquiv ℝ E m).toLinearMap.compMultilinearMap
        (exteriorPower.ιMulti ℝ m).toMultilinearMap
    have hmap := W.continuous_of_finiteDimensional.measurable.comp hframe
    have heq : (fun x ↦ exteriorPower.formDualEquiv ℝ E m
        ((reducedBoundary volume Ω s).indicator (fun y ↦ exteriorPower.ιMulti ℝ m
          (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s y))) x)) =
        (reducedBoundary volume Ω s).indicator fun y ↦
          exteriorPower.formDualEquiv ℝ E m (exteriorPower.ιMulti ℝ m
            (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s y))) := by
      ext x; by_cases hx : x ∈ reducedBoundary volume Ω s <;> simp [hx]
    rw [heq]; exact hmap.indicator measurableSet_reducedBoundary_measurability
  · simp only [Pi.zero_apply, map_zero]; exact measurable_const

/-- **Borel measurability of `reducedBoundaryOrientation`** with respect to any Borel measurable
space structure on `⋀[ℝ]^m E`. -/
theorem measurable_reducedBoundaryOrientation {m : ℕ} [MeasurableSpace (⋀[ℝ]^m E)]
    [BorelSpace (⋀[ℝ]^m E)] (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E) :
    Measurable (reducedBoundaryOrientation o Ω s) := by
  have heq : reducedBoundaryOrientation o Ω s =
      (exteriorPower.formDualEquiv ℝ E m).toContinuousLinearEquiv.symm ∘
        fun x ↦ exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s x) := by
    ext x; simp
  rw [heq]
  exact (exteriorPower.formDualEquiv ℝ E m).toContinuousLinearEquiv.symm.continuous.measurable.comp
    (measurable_formDualEquiv_reducedBoundaryOrientation o Ω s)

/-- **Borel measurability of `reducedBoundarySign`.** -/
@[fun_prop] theorem measurable_reducedBoundarySign {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (Ω : Opens E) (s : Set E) :
    Measurable (reducedBoundarySign o Ω s) := by
  rw [reducedBoundarySign_eq]; split_ifs with h
  · let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
    have hframe : Measurable fun x : E ↦
        selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x) :=
      (measurable_selectOrthogonalFrame b₀ (m + 1)).comp measurable_outerNormalBorel
    have hcons : Measurable fun x : E ↦
        (Fin.cons (outerNormalBorel volume Ω s x)
          (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x)) : Fin (m + 1) → E) :=
      measurable_pi_iff.mpr fun l ↦
        Fin.cases measurable_outerNormalBorel (fun i ↦ measurable_pi_iff.mp hframe i) l
    have hdet_cont : Continuous (b₀.toBasis.continuousDet : (Fin (m + 1) → E) → ℝ) :=
      b₀.toBasis.continuousDet.cont
    have hdet : Measurable fun x : E ↦
        b₀.toBasis.det (Fin.cons (outerNormalBorel volume Ω s x)
          (selectOrthogonalFrame b₀ (m + 1) (outerNormalBorel volume Ω s x))) := by
      simpa only [Function.comp_def, Module.Basis.continuousDet_apply] using
        hdet_cont.measurable.comp hcons
    exact hdet.indicator measurableSet_reducedBoundary_measurability
  · exact measurable_const

/-- **Pointwise orthonormal-frame characterization of `reducedBoundaryOrientation` and
`reducedBoundarySign` across all dimensions `m ≥ 0`.** When `Module.finrank ℝ E = m + 1`, at *every*
point `x ∈ reducedBoundary volume Ω s`, `reducedBoundarySign o Ω s x ∈ ({1, -1} : Set ℝ)` (equal to
`1` when `1 ≤ m`), and there exists an orthonormal `m`-tuple `v : Fin m → E` in
`(ℝ ∙ outerNormal volume Ω s x)ᗮ` with `reducedBoundaryOrientation o Ω s x =
exteriorPower.ιMulti ℝ m v` and `b.toBasis.det (Fin.cons (outerNormal volume Ω s x) v) =
reducedBoundarySign o Ω s x` for every `o`-positively oriented orthonormal basis `b`. -/
theorem exists_orthonormal_reducedBoundaryOrientation {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (h : finrank ℝ E = m + 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    (reducedBoundarySign o Ω s x = 1 ∨ reducedBoundarySign o Ω s x = -1) ∧
      (1 ≤ m → reducedBoundarySign o Ω s x = 1) ∧
      ∃ v : Fin m → E, Orthonormal ℝ v ∧ (∀ i, v i ∈ (ℝ ∙ outerNormal volume Ω s x)ᗮ) ∧
        reducedBoundaryOrientation o Ω s x = exteriorPower.ιMulti ℝ m v ∧
        ∀ b : OrthonormalBasis (Fin (m + 1)) ℝ E, b.toBasis.orientation = o →
          b.toBasis.det (Fin.cons (outerNormal volume Ω s x) v) = reducedBoundarySign o Ω s x ∧
            reducedBoundarySign o Ω s x *
              b.toBasis.det (Fin.cons (outerNormal volume Ω s x) v) = 1 := by
  let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ E := o.finOrthonormalBasis (Nat.succ_pos m) h
  have hb₀_or : b₀.toBasis.orientation = o := o.finOrthonormalBasis_orientation (Nat.succ_pos m) h
  set ν := outerNormal volume Ω s x
  have hν_borel : outerNormalBorel volume Ω s x = ν := outerNormalBorel_of_mem hx
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx
  obtain ⟨k, hk, hsel⟩ := exists_frameForIndex_of_unit b₀ hν1
  obtain ⟨hv_on, hv_orth, hv_det1⟩ := frameForIndex_spec b₀ hν1 hk
  let v : Fin m → E := selectOrthogonalFrame b₀ (m + 1) ν
  have hv_eq : v = frameForIndex b₀ k ν := hsel
  have hξ_eq : reducedBoundaryOrientation o Ω s x = exteriorPower.ιMulti ℝ m v := by
    have hfun := congrFun (reducedBoundaryOrientation_eq o Ω s) x
    rw [dite_eq_left h] at hfun; simpa only [indicator_of_mem hx, hν_borel] using hfun
  have hθ_eq : reducedBoundarySign o Ω s x = b₀.toBasis.det (Fin.cons ν v) := by
    have hfun := congrFun (reducedBoundarySign_eq o Ω s) x
    rw [dite_eq_left h] at hfun; simpa only [indicator_of_mem hx, hν_borel] using hfun
  have hv_on' : Orthonormal ℝ v := hv_eq ▸ hv_on
  have hv_orth' : ∀ i, v i ∈ (ℝ ∙ ν)ᗮ := hv_eq ▸ hv_orth
  have hpm : reducedBoundarySign o Ω s x = 1 ∨ reducedBoundarySign o Ω s x = -1 :=
    hθ_eq ▸ det_cons_unit_orthonormal b₀ hν1 hv_on' hv_orth'
  refine ⟨hpm, fun hm ↦ by rw [hθ_eq, hv_eq]; exact hv_det1 hm, v, hv_on', hv_orth', hξ_eq,
    fun b hb ↦ ?_⟩
  rw [OrthonormalBasis.same_orientation_iff_det_eq_det.mpr (hb.trans hb₀_or.symm), ← hθ_eq]
  refine ⟨rfl, ?_⟩
  rcases hpm with h1 | hneg1 <;> [simp [h1]; simp [hneg1]]

/-- **Pointwise positively oriented orthonormal-frame characterization for `1 ≤ m` (`2 ≤ dim E`).**
When `Module.finrank ℝ E = m + 1` and `1 ≤ m`, at *every* `x ∈ reducedBoundary volume Ω s`,
`reducedBoundarySign o Ω s x = 1` and there exists an orthonormal `m`-tuple `v : Fin m → E` in
`(ℝ ∙ outerNormal volume Ω s x)ᗮ` with `reducedBoundaryOrientation o Ω s x =
exteriorPower.ιMulti ℝ m v` and `b.toBasis.det (Fin.cons (outerNormal volume Ω s x) v) = 1` for
every `o`-positively oriented orthonormal basis `b`. -/
theorem exists_orthonormal_reducedBoundaryOrientation_of_one_le {m : ℕ} (hm : 1 ≤ m)
    (o : Orientation ℝ E (Fin (m + 1))) (h : finrank ℝ E = m + 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    reducedBoundarySign o Ω s x = 1 ∧
      ∃ v : Fin m → E, Orthonormal ℝ v ∧ (∀ i, v i ∈ (ℝ ∙ outerNormal volume Ω s x)ᗮ) ∧
        reducedBoundaryOrientation o Ω s x = exteriorPower.ιMulti ℝ m v ∧
        ∀ b : OrthonormalBasis (Fin (m + 1)) ℝ E, b.toBasis.orientation = o →
          b.toBasis.det (Fin.cons (outerNormal volume Ω s x) v) = 1 := by
  obtain ⟨_, hm1, v, hv_on, hv_orth, hξ, hb_all⟩ :=
    exists_orthonormal_reducedBoundaryOrientation o h hx
  exact ⟨hm1 hm, v, hv_on, hv_orth, hξ, fun b hb ↦ (hb_all b hb).1.trans (hm1 hm)⟩

/-- When `1 ≤ m`, `reducedBoundarySign` equals `1` on `reducedBoundary volume Ω s`. -/
@[simp] theorem reducedBoundarySign_eq_one_of_one_le {m : ℕ} (hm : 1 ≤ m)
    (o : Orientation ℝ E (Fin (m + 1))) (h : finrank ℝ E = m + 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    reducedBoundarySign o Ω s x = 1 :=
  (exists_orthonormal_reducedBoundaryOrientation_of_one_le hm o h hx).1

/-- On `reducedBoundary volume Ω s`, `reducedBoundarySign` takes values in `({1, -1} : Set ℝ)`. -/
theorem reducedBoundarySign_mem_pair {m : ℕ} (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) {Ω : Opens E} {s : Set E} {x : E}
    (hx : x ∈ reducedBoundary volume Ω s) :
    reducedBoundarySign o Ω s x ∈ ({1, -1} : Set ℝ) :=
  (exists_orthonormal_reducedBoundaryOrientation o h hx).1

/-- On `reducedBoundary volume Ω s`, `|reducedBoundarySign o Ω s x| = 1`. -/
@[simp] theorem abs_reducedBoundarySign {m : ℕ} (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) {Ω : Opens E} {s : Set E} {x : E}
    (hx : x ∈ reducedBoundary volume Ω s) : |reducedBoundarySign o Ω s x| = 1 := by
  rcases (exists_orthonormal_reducedBoundaryOrientation o h hx).1 with h1 | hneg1 <;>
    [simp [h1]; simp [hneg1]]

/-- At every point `x : E`, `reducedBoundarySign o Ω s x` is integer-valued (`∈ {0, 1, -1} ⊆ ℤ`). -/
theorem exists_int_reducedBoundarySign {m : ℕ} (o : Orientation ℝ E (Fin (m + 1)))
    (Ω : Opens E) (s : Set E) (x : E) : ∃ z : ℤ, reducedBoundarySign o Ω s x = z := by
  by_cases h : finrank ℝ E = m + 1
  · by_cases hx : x ∈ reducedBoundary volume Ω s
    · rcases (exists_orthonormal_reducedBoundaryOrientation o h hx).1 with h1 | hneg1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [hneg1]⟩
    · exact ⟨0, by simp [hx]⟩
  · exact ⟨0, by simp [h]⟩

/-- Unit Hilbert norm of `reducedBoundaryOrientation` on `reducedBoundary volume Ω s`. -/
@[simp] theorem norm_reducedBoundaryOrientation {m : ℕ} (o : Orientation ℝ E (Fin (m + 1)))
    (h : finrank ℝ E = m + 1) {Ω : Opens E} {s : Set E} {x : E}
    (hx : x ∈ reducedBoundary volume Ω s) : ‖reducedBoundaryOrientation o Ω s x‖ = 1 := by
  obtain ⟨_, _, v, hv_on, _, hξ, _⟩ := exists_orthonormal_reducedBoundaryOrientation o h hx
  rw [hξ]; have hsq := exteriorPower.norm_ιMulti_sq v
  rw [Matrix.gram_eq_one_iff_orthonormal.mpr hv_on, Matrix.det_one] at hsq
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (exteriorPower.ιMulti ℝ m v)])

/-- Unit dual-comass norm of
`exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s x)` on
`reducedBoundary volume Ω s`. -/
@[simp] theorem norm_formDualEquiv_reducedBoundaryOrientation {m : ℕ}
    (o : Orientation ℝ E (Fin (m + 1))) (h : finrank ℝ E = m + 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    ‖exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s x)‖ = 1 := by
  obtain ⟨_, _, v, _, _, hξ, _⟩ := exists_orthonormal_reducedBoundaryOrientation o h hx
  rw [hξ, exteriorPower.norm_formDualEquiv_ιMulti, ← hξ, norm_reducedBoundaryOrientation o h hx]

/-! ### 3. Oriented Gauss–Green Identity for Test Differential Forms -/

end BoundaryOrientation
end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section BoundaryOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Oriented Gauss–Green differential-form identity (`m ≥ 0`).** Let `s ⊆ E` have locally finite
perimeter in `Ω : Opens E` (`Module.finrank ℝ E = m + 1`), let `o` be an orientation of `E`, and let
`b : OrthonormalBasis (Fin (m + 1)) ℝ E` be `o`-positively oriented (`b.toBasis.orientation = o`).
For every test `m`-form `ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)`,
`∫ x in s, (extDerivCLM ζ x) b = ∫ y in ∂*(s; Ω), reducedBoundarySign o Ω s y *
  formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s y) (ζ y) ∂μHE[m]`. -/
theorem HasLocallyFinitePerimeterOn.integral_extDerivCLM_eq_integral_reducedBoundaryOrientation
    {m : ℕ} {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s)
    (o : Orientation ℝ E (Fin (m + 1))) (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (hb : b.toBasis.orientation = o) (ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    (∫ x in s, (extDerivCLM ζ x) b) =
      ∫ y in reducedBoundary volume Ω s,
        reducedBoundarySign o Ω s y *
          exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s y) (ζ y) ∂μHE[m] := by
  have hdim : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
  let φ : 𝓓(Ω, E) := b.toBasis.topFormVectorTestCLM ζ
  have hlhs : (∫ x in s, (extDerivCLM ζ x) b) =
      ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (φ : E → E) x : E →ₗ[ℝ] E) :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      (b.toBasis.extDerivCLM_apply_eq_divergenceCLM ζ x).trans (divergenceCLM_apply φ x))
  rw [hlhs, hs.integral_trace_fderiv_eq_integral_inner_outerNormal
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset,
    show finrank ℝ E - 1 = m by omega]
  refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
  obtain ⟨_, _, v, _, hv_orth, hξ, hb_det⟩ :=
    exists_orthonormal_reducedBoundaryOrientation o hdim hy
  rw [hξ, b.formDualEquiv_ιMulti_eq_det_mul_inner (ζ y) (norm_outerNormal hy) hv_orth,
    ← mul_assoc, (hb_det b hb).2, one_mul]; rfl

/-- Domain-restricted `(Ω : Set E) ∩ s` variant of
`HasLocallyFinitePerimeterOn.integral_extDerivCLM_eq_integral_reducedBoundaryOrientation`. -/
theorem HasLocallyFinitePerimeterOn.integral_inter_extDerivCLM_eq_reducedBoundaryOrientation
    {m : ℕ} {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s)
    (o : Orientation ℝ E (Fin (m + 1))) (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (hb : b.toBasis.orientation = o) (ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    (∫ x in (Ω : Set E) ∩ s, (extDerivCLM ζ x) b) =
      ∫ y in reducedBoundary volume Ω s,
        reducedBoundarySign o Ω s y *
          exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s y) (ζ y) ∂μHE[m] := by
  have hsupp_eq : (∫ x in (Ω : Set E) ∩ s, (extDerivCLM ζ x) b) =
      ∫ x in s, (extDerivCLM ζ x) b := by
    rw [← Measure.restrict_restrict Ω.isOpen.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : extDerivCLM ζ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx (ζ.tsupport_subset (tsupport_extDerivCLM_subset ζ hmem))
      simp [h0]
  rw [hsupp_eq, hs.integral_extDerivCLM_eq_integral_reducedBoundaryOrientation o b hb ζ]

/-- **Oriented Gauss–Green differential-form identity for `1 ≤ m` (`2 ≤ dim E`, unit multiplicity
`1`).** Whenever `1 ≤ m`, `reducedBoundarySign` equals `1` on `reducedBoundary volume Ω s`, giving
`∫ x in s, (extDerivCLM ζ x) b = ∫ y in ∂*(s; Ω), ⟨ξ(y), ζ(y)⟩ ∂μHE[m]`. -/
theorem HasLocallyFinitePerimeterOn.integral_extDerivCLM_eq_reducedBoundaryOrientation_of_one_le
    {m : ℕ} (hm : 1 ≤ m) {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s)
    (o : Orientation ℝ E (Fin (m + 1))) (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (hb : b.toBasis.orientation = o) (ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    (∫ x in s, (extDerivCLM ζ x) b) =
      ∫ y in reducedBoundary volume Ω s,
        exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s y) (ζ y) ∂μHE[m] := by
  have hdim : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
  rw [hs.integral_extDerivCLM_eq_integral_reducedBoundaryOrientation o b hb ζ]
  refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
  rw [reducedBoundarySign_eq_one_of_one_le hm o hdim hy, one_mul]

/-- Domain-restricted `(Ω : Set E) ∩ s` variant of
`HasLocallyFinitePerimeterOn.integral_extDerivCLM_eq_reducedBoundaryOrientation_of_one_le`. -/
theorem HasLocallyFinitePerimeterOn.integral_inter_extDerivCLM_eq_reducedBoundaryOrientation_one_le
    {m : ℕ} (hm : 1 ≤ m) {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s)
    (o : Orientation ℝ E (Fin (m + 1))) (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (hb : b.toBasis.orientation = o) (ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    (∫ x in (Ω : Set E) ∩ s, (extDerivCLM ζ x) b) =
      ∫ y in reducedBoundary volume Ω s,
        exteriorPower.formDualEquiv ℝ E m (reducedBoundaryOrientation o Ω s y) (ζ y) ∂μHE[m] := by
  have hdim : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
  rw [hs.integral_inter_extDerivCLM_eq_reducedBoundaryOrientation o b hb ζ]
  refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
  rw [reducedBoundarySign_eq_one_of_one_le hm o hdim hy, one_mul]

end BoundaryOrientation
end PaperLib.Geometry.MeasureTheory
