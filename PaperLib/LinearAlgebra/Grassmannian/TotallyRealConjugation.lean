/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Grassmannian.TotallyRealReflection

/-!
# Operator Conjugation, Real-Invariance Criteria, and the Relative Souriau Operator

Building on the intrinsic complex conjugation `PaperLib.IsMaximalTotallyReal.conjugation` from
`PaperLib.LinearAlgebra.Grassmannian.TotallyRealReflection`, this module develops:

1. **Operator conjugation, real-invariance criteria, trace, and determinant**
   (`PaperLib.IsMaximalTotallyReal.conjEnd`, `PaperLib.IsMaximalTotallyReal.conjEndEquiv`,
   `PaperLib.IsMaximalTotallyReal.conjAut`): conjugating a `ℂ`-linear endomorphism `f` by `σ_L`
   to `f^{σ_L} = σ_L ∘ f ∘ σ_L`, the characterization `f(L) ⊆ L ↔ f ∘ σ_L = σ_L ∘ f ↔ f^{σ_L} = f`,
   real restriction of trace `tr_ℂ(f) = tr_ℝ(f|_L)`, complex conjugation of trace and determinant
   under `conjEnd`, and positive/negative `ℂ`-linear invariance witnesses on `ℂ × ℂ`.
2. **Relative Souriau / mutual reflection operator and Maslov determinant formula**
   (`PaperLib.IsMaximalTotallyReal.mutualReflection`): the coordinate-free complex-linear
   automorphism `W(L₀, L₁) = σ_{L₁} ∘ σ_{L₀}`, its groupoid/cocycle calculus, `GL_ℂ(E)`-equivariance
   `W(A L₀, A L₁) = A ∘ W(L₀, L₁) ∘ A⁻¹`, homogeneous formula `W(L₀, A L₀) = A ∘ (A^{σ_{L₀}})⁻¹`,
   characterizations of `W(L₀, L₁) = ±id` and pointwise `±1`-fixed vectors in `L₀`, exact
   `±1`-eigenspace and transversality criteria in arbitrary dimension, the frame-free Maslov phase
   determinant formula `det_ℂ W(L₀, L₁) = ρ(L₀, L₁)`, and concrete real-line witnesses in `ℂ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IsMaximalTotallyReal.conjEnd`, `PaperLib.IsMaximalTotallyReal.conjEndEquiv`,
  `PaperLib.IsMaximalTotallyReal.conjAut`: conjugation `f ↦ σ_L ∘ f ∘ σ_L` on `E →ₗ[ℂ] E` and
  `E ≃ₗ[ℂ] E`.
* `PaperLib.IsMaximalTotallyReal.mutualReflection`: the coordinate-free relative Souriau operator
  `W(L₀, L₁) = σ_{L₁} ∘ σ_{L₀} : E ≃ₗ[ℂ] E`.

## Main results

* `PaperLib.IsMaximalTotallyReal.mapsTo_iff_commute_conjugation`,
  `PaperLib.IsMaximalTotallyReal.mapsTo_iff_conjEnd_eq_self`,
  `PaperLib.IsMaximalTotallyReal.mapsTo_map_I_of_mapsTo`,
  `PaperLib.IsMaximalTotallyReal.trace_eq_trace_restrict`,
  `PaperLib.IsMaximalTotallyReal.trace_conjEnd`, `PaperLib.IsMaximalTotallyReal.det_conjEnd`,
  `PaperLib.exists_complexEnd_mapsTo_and_not_mapsTo_prod`: real-invariance criteria, trace/det
  conjugation, and `ℂ × ℂ` invariance witnesses.
* `PaperLib.IsMaximalTotallyReal.conjugation_map_linearEquiv`,
  `PaperLib.IsMaximalTotallyReal.mutualReflection_map_linearEquiv`,
  `PaperLib.IsMaximalTotallyReal.mutualReflection_map_self`,
  `PaperLib.IsMaximalTotallyReal.mutualReflection_eq_refl_iff`,
  `PaperLib.IsMaximalTotallyReal.toLinearMap_mutualReflection_eq_neg_id_iff`,
  `PaperLib.IsMaximalTotallyReal.mutualReflection_apply_eq_self_iff_of_mem`,
  `PaperLib.IsMaximalTotallyReal.mutualReflection_apply_eq_neg_iff_of_mem`: relative Souriau
  operator and full algebraic calculus.
* `PaperLib.IsMaximalTotallyReal.ker_mutualReflection_sub_id`,
  `PaperLib.IsMaximalTotallyReal.ker_mutualReflection_add_id`,
  `PaperLib.IsMaximalTotallyReal.rank_inf_eq_rank_ker_mutualReflection_sub_id`,
  `PaperLib.IsMaximalTotallyReal.det_mutualReflection`,
  `PaperLib.maslovPhase_span_one_span_I`, `PaperLib.maslovPhase_span_one_span_one_add_I`:
  eigenspace transversality, dimension equality, frame-free Maslov phase determinant identity, and
  concrete real-line witnesses in `ℂ`.

## References

* M. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, 2006,
  `doi:10.1007/3-7643-7575-2`.
* G. Lion and M. Vergne, *The Weil representation, Maslov index and Theta series*, Birkhäuser,
  1980, `doi:10.1007/978-1-4684-9154-8`.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511779.001.0001`.
* V. I. Arnol'd, *Characteristic class entering in quantization conditions*, Funct. Anal. Appl.
  **1** (1967), 1–13, `doi:10.1007/bf01075861`.

## Tags

totally real subspace, operator conjugation, Souriau operator, Maslov phase, transversality
-/

public section

namespace PaperLib

open TauCeti

/-! ### 1. Operator Conjugation, Real-Invariance Criteria, Trace, and Determinant -/

section OperatorConjugation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L : _root_.Submodule ℝ E}
  (hL : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)

namespace IsMaximalTotallyReal

include hL

/-- Conjugation of a `ℂ`-linear endomorphism `f : E →ₗ[ℂ] E` by `conjugation hL`, sending `f` to
the `ℂ`-linear endomorphism `v ↦ conjugation hL (f (conjugation hL v))`. -/
noncomputable def conjEnd (f : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (conjugation hL).comp (f.comp (conjugation hL))

/-- Definitional formula for `PaperLib.IsMaximalTotallyReal.conjEnd`. -/
theorem conjEnd_def (f : E →ₗ[ℂ] E) :
    conjEnd hL f = (conjugation hL).comp (f.comp (conjugation hL)) := by
  rfl

/-- Pointwise evaluation of `conjEnd hL f` is `conjugation hL (f (conjugation hL v))`. -/
@[simp, grind =] theorem conjEnd_apply (f : E →ₗ[ℂ] E) (v : E) :
    conjEnd hL f v = conjugation hL (f (conjugation hL v)) := by
  rfl

/-- Conjugating `LinearMap.id` by `conjugation hL` fixes `LinearMap.id`. -/
@[simp] theorem conjEnd_id :
    conjEnd hL (_root_.LinearMap.id : E →ₗ[ℂ] E) = _root_.LinearMap.id := by
  ext v; simp

/-- Conjugating `1 : Module.End ℂ E` by `conjugation hL` fixes `1`. -/
@[simp] theorem conjEnd_one : conjEnd hL (1 : _root_.Module.End ℂ E) = 1 := conjEnd_id hL

/-- Conjugating the zero endomorphism by `conjugation hL` returns `0`. -/
@[simp] theorem conjEnd_zero : conjEnd hL (0 : E →ₗ[ℂ] E) = 0 := by ext v; simp

/-- Operator conjugation `conjEnd hL` distributes over addition. -/
@[simp] theorem conjEnd_add (f g : E →ₗ[ℂ] E) :
    conjEnd hL (f + g) = conjEnd hL f + conjEnd hL g := by
  ext v; simp

/-- Operator conjugation `conjEnd hL` distributes over subtraction. -/
@[simp] theorem conjEnd_sub (f g : E →ₗ[ℂ] E) :
    conjEnd hL (f - g) = conjEnd hL f - conjEnd hL g := by
  ext v; simp

/-- Operator conjugation `conjEnd hL` commutes with negation. -/
@[simp] theorem conjEnd_neg (f : E →ₗ[ℂ] E) : conjEnd hL (-f) = -conjEnd hL f := by ext v; simp

/-- Operator conjugation `conjEnd hL` preserves linear-map composition. -/
@[simp] theorem conjEnd_comp (f g : E →ₗ[ℂ] E) :
    conjEnd hL (f ∘ₗ g) = conjEnd hL f ∘ₗ conjEnd hL g := by
  ext v; simp

/-- Operator conjugation `conjEnd hL` preserves multiplication in `Module.End ℂ E`. -/
@[simp] theorem conjEnd_mul (f g : _root_.Module.End ℂ E) :
    conjEnd hL (f * g) = conjEnd hL f * conjEnd hL g :=
  conjEnd_comp hL f g

/-- Operator conjugation `conjEnd hL` is conjugate-linear in complex scalars. -/
@[simp] theorem conjEnd_smul (c : ℂ) (f : E →ₗ[ℂ] E) :
    conjEnd hL (c • f) = starRingEnd ℂ c • conjEnd hL f := by
  ext v; simp

/-- Operator conjugation `conjEnd hL` is an involution on `E →ₗ[ℂ] E`. -/
@[simp] theorem conjEnd_conjEnd (f : E →ₗ[ℂ] E) : conjEnd hL (conjEnd hL f) = f := by
  ext v; simp

/-- `conjEnd hL` bundled as an involutive `starRingEnd ℂ`-semilinear equivalence on
`E →ₗ[ℂ] E`. -/
noncomputable def conjEndEquiv : (E →ₗ[ℂ] E) ≃ₛₗ[starRingEnd ℂ] (E →ₗ[ℂ] E) where
  toFun := conjEnd hL
  invFun := conjEnd hL
  left_inv := conjEnd_conjEnd hL
  right_inv := conjEnd_conjEnd hL
  map_add' := conjEnd_add hL
  map_smul' := conjEnd_smul hL

/-- Evaluating `conjEndEquiv hL` on `f` yields `conjEnd hL f`. -/
@[simp, grind =] theorem conjEndEquiv_apply (f : E →ₗ[ℂ] E) :
    conjEndEquiv hL f = conjEnd hL f := by
  rfl

/-- Because `conjEnd hL` is involutive, `conjEndEquiv hL` is its own inverse. -/
@[simp] theorem conjEndEquiv_symm : (conjEndEquiv hL).symm = conjEndEquiv hL :=
  _root_.LinearEquiv.ext fun _ ↦ rfl

/-- Evaluating `(conjEndEquiv hL).symm` on `f` yields `conjEnd hL f`. -/
@[grind =] theorem conjEndEquiv_symm_apply (f : E →ₗ[ℂ] E) :
    (conjEndEquiv hL).symm f = conjEnd hL f := by
  rfl

/-- Conjugation of a `ℂ`-linear automorphism `A : E ≃ₗ[ℂ] E` by `conjugation hL`, yielding the
`ℂ`-linear automorphism `A^{σ_L} = σ_L ∘ A ∘ σ_L : E ≃ₗ[ℂ] E`. -/
noncomputable def conjAut (A : E ≃ₗ[ℂ] E) : E ≃ₗ[ℂ] E where
  toLinearMap := conjEnd hL A.toLinearMap
  invFun := conjEnd hL A.symm.toLinearMap
  left_inv v := by simp
  right_inv v := by simp

/-- Pointwise evaluation of `conjAut hL A` is `conjugation hL (A (conjugation hL v))`. -/
@[simp, grind =] theorem conjAut_apply (A : E ≃ₗ[ℂ] E) (v : E) :
    conjAut hL A v = conjugation hL (A (conjugation hL v)) := by
  rfl

/-- The underlying linear map of `conjAut hL A` is `conjEnd hL A.toLinearMap`. -/
@[simp] theorem toLinearMap_conjAut (A : E ≃ₗ[ℂ] E) :
    (conjAut hL A).toLinearMap = conjEnd hL A.toLinearMap := by
  rfl

/-- Automorphism conjugation `conjAut hL` commutes with inversion `LinearEquiv.symm`. -/
@[simp] theorem conjAut_symm (A : E ≃ₗ[ℂ] E) :
    (conjAut hL A).symm = conjAut hL A.symm :=
  _root_.LinearEquiv.ext fun _ ↦ rfl

/-- Automorphism conjugation `conjAut hL` is an involution on `E ≃ₗ[ℂ] E`. -/
@[simp] theorem conjAut_conjAut (A : E ≃ₗ[ℂ] E) : conjAut hL (conjAut hL A) = A :=
  _root_.LinearEquiv.ext fun v ↦ by simp

/-- A `ℂ`-linear endomorphism `f` preserves `L` if and only if `f` commutes pointwise with
`conjugation hL`. -/
theorem mapsTo_iff_commute_conjugation {f : E →ₗ[ℂ] E} :
    (∀ x ∈ L, f x ∈ L) ↔ ∀ v, f (conjugation hL v) = conjugation hL (f v) := by
  constructor
  · intro hf v
    have hv : v ∈ L ⊔ L.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :=
      hL.sup_eq_top ▸ _root_.Submodule.mem_top
    obtain ⟨a, ha, y, ⟨b, hb, rfl⟩, rfl⟩ := _root_.Submodule.mem_sup.mp hv
    change f (conjugation hL (a + Complex.I • b)) = conjugation hL (f (a + Complex.I • b))
    rw [conjugation_add_I_smul_of_mem hL ha hb, map_sub, map_add, map_smul,
      conjugation_add_I_smul_of_mem hL (hf a ha) (hf b hb)]
  · intro hcomm x hx
    rw [← conjugation_eq_self_iff hL, ← hcomm x, conjugation_apply_of_mem hL hx]

/-- A `ℂ`-linear endomorphism `f` preserves `L` if and only if `conjEnd hL f = f`. -/
theorem mapsTo_iff_conjEnd_eq_self {f : E →ₗ[ℂ] E} :
    (∀ x ∈ L, f x ∈ L) ↔ conjEnd hL f = f := by
  rw [mapsTo_iff_commute_conjugation hL]
  refine ⟨fun h ↦ _root_.LinearMap.ext fun v ↦ ?_, fun h v ↦ ?_⟩
  · rw [conjEnd_apply, h v, conjugation_conjugation]
  · conv_lhs => rw [← h]
    rw [conjEnd_apply, conjugation_conjugation]

omit hL in
/-- Any `ℂ`-linear endomorphism preserving `L` also preserves `i • L`. -/
theorem mapsTo_map_I_of_mapsTo {f : E →ₗ[ℂ] E} (hf : ∀ x ∈ L, f x ∈ L) :
    ∀ y ∈ L.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ),
      f y ∈ L.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨f b, hf b hb, (f.map_smul Complex.I b).symm⟩

/-- For any `ℂ`-linear endomorphism `f` preserving a maximal totally real subspace `L`, its complex
trace equals the real trace of its restriction `f|_L : L →ₗ[ℝ] L` (both in finite dimension and in
infinite dimension, where both traces vanish). -/
theorem trace_eq_trace_restrict (f : E →ₗ[ℂ] E) (hf : ∀ x ∈ L, f x ∈ L) :
    _root_.LinearMap.trace ℂ E f =
      ((_root_.LinearMap.trace ℝ L ((f.restrictScalars ℝ).restrict hf) : ℝ) : ℂ) := by
  classical
  let b := _root_.Module.Free.chooseBasis ℝ L
  by_cases hfin : Finite (_root_.Module.Free.ChooseBasisIndex ℝ L)
  · have := Fintype.ofFinite (_root_.Module.Free.ChooseBasisIndex ℝ L)
    rw [_root_.LinearMap.trace_eq_matrix_trace ℂ (hL.complexBasis b),
      _root_.LinearMap.trace_eq_matrix_trace ℝ b]
    refine ((AddMonoidHom.map_trace Complex.ofRealHom _).trans (congrArg Matrix.trace ?_)).symm
    ext i j
    rw [Matrix.map_apply, _root_.LinearMap.toMatrix_apply, _root_.LinearMap.toMatrix_apply,
      hL.complexBasis_apply]
    exact (hL.complexBasis_repr_coe b ((f.restrictScalars ℝ).restrict hf (b j)) i).symm
  · have h1 : ¬ ∃ s : Finset L, Nonempty (_root_.Module.Basis s ℝ L) := fun ⟨_, ⟨bs⟩⟩ ↦
      hfin (have := _root_.Module.Finite.of_basis bs; _root_.Module.Finite.finite_basis b)
    have h2 : ¬ ∃ s : Finset E, Nonempty (_root_.Module.Basis s ℂ E) := fun ⟨_, ⟨bs⟩⟩ ↦
      hfin (have := _root_.Module.Finite.of_basis bs;
        _root_.Module.Finite.finite_basis (hL.complexBasis b))
    rw [_root_.LinearMap.trace, dite_eq_right h2, _root_.LinearMap.trace, dite_eq_right h1,
      _root_.LinearMap.zero_apply, _root_.LinearMap.zero_apply, Complex.ofReal_zero]

private lemma toMatrix_conjEnd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : _root_.Module.Basis ι ℝ L) (f : E →ₗ[ℂ] E) :
    _root_.LinearMap.toMatrix (hL.complexBasis b) (hL.complexBasis b) (conjEnd hL f) =
      (starRingEnd ℂ).mapMatrix
        (_root_.LinearMap.toMatrix (hL.complexBasis b) (hL.complexBasis b) f) := by
  ext i j
  have hbj : conjugation hL ((hL.complexBasis b) j) = (hL.complexBasis b) j := by
    rw [hL.complexBasis_apply]; exact conjugation_apply_of_mem hL (b j).2
  have hsum := ((hL.complexBasis b).sum_repr (f ((hL.complexBasis b) j))).symm
  have hconj_sum : conjugation hL (f ((hL.complexBasis b) j)) =
      ∑ k, starRingEnd ℂ (((hL.complexBasis b).repr (f ((hL.complexBasis b) j))) k) •
        (hL.complexBasis b) k := by
    calc conjugation hL (f ((hL.complexBasis b) j))
      _ = conjugation hL (∑ k, ((hL.complexBasis b).repr (f ((hL.complexBasis b) j))) k •
            (hL.complexBasis b) k) := congrArg (conjugation hL) hsum
      _ = ∑ k, starRingEnd ℂ (((hL.complexBasis b).repr (f ((hL.complexBasis b) j))) k) •
            (hL.complexBasis b) k := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smulₛₗ]; congr 1
          rw [hL.complexBasis_apply]; exact conjugation_apply_of_mem hL (b k).2
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, _root_.LinearMap.toMatrix_apply,
    _root_.LinearMap.toMatrix_apply, conjEnd_apply, hbj, hconj_sum, map_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  simp only [map_smul, (hL.complexBasis b).repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Complex trace of the conjugated endomorphism `conjEnd hL f` equals the complex conjugate of
the trace of `f` (unconditionally in both finite and infinite dimension). -/
theorem trace_conjEnd (f : E →ₗ[ℂ] E) :
    _root_.LinearMap.trace ℂ E (conjEnd hL f) = starRingEnd ℂ (_root_.LinearMap.trace ℂ E f) := by
  classical
  let b := _root_.Module.Free.chooseBasis ℝ L
  by_cases hfin : Finite (_root_.Module.Free.ChooseBasisIndex ℝ L)
  · have := Fintype.ofFinite (_root_.Module.Free.ChooseBasisIndex ℝ L)
    rw [_root_.LinearMap.trace_eq_matrix_trace ℂ (hL.complexBasis b),
      _root_.LinearMap.trace_eq_matrix_trace ℂ (hL.complexBasis b),
      toMatrix_conjEnd hL b f, RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace (starRingEnd ℂ)]
  · have h2 : ¬ ∃ s : Finset E, Nonempty (_root_.Module.Basis s ℂ E) := fun ⟨_, ⟨bs⟩⟩ ↦
      hfin (have := _root_.Module.Finite.of_basis bs;
        _root_.Module.Finite.finite_basis (hL.complexBasis b))
    rw [_root_.LinearMap.trace, dite_eq_right h2, _root_.LinearMap.zero_apply,
      _root_.LinearMap.zero_apply, map_zero]

/-- Complex determinant of the conjugated endomorphism `conjEnd hL f` equals the complex conjugate
of the determinant of `f` (unconditionally in both finite and infinite dimension). -/
theorem det_conjEnd (f : E →ₗ[ℂ] E) :
    _root_.LinearMap.det (conjEnd hL f) = starRingEnd ℂ (_root_.LinearMap.det f) := by
  classical
  let b := _root_.Module.Free.chooseBasis ℝ L
  by_cases hfin : Finite (_root_.Module.Free.ChooseBasisIndex ℝ L)
  · have := Fintype.ofFinite (_root_.Module.Free.ChooseBasisIndex ℝ L)
    rw [← _root_.LinearMap.det_toMatrix (hL.complexBasis b),
      ← _root_.LinearMap.det_toMatrix (hL.complexBasis b),
      toMatrix_conjEnd hL b f, ← RingHom.map_det (starRingEnd ℂ)]
  · have h2 : ¬ _root_.Module.Finite ℂ E :=
      fun h ↦ hfin (_root_.Module.Finite.finite_basis (hL.complexBasis b))
    rw [_root_.LinearMap.det_eq_one_of_not_module_finite h2,
      _root_.LinearMap.det_eq_one_of_not_module_finite h2, map_one]

/-- Transport of `conjugation hL` along a `ℂ`-linear automorphism `A : E ≃ₗ[ℂ] E`:
`σ_{A(L)} = A ∘ σ_L ∘ A⁻¹`. -/
theorem conjugation_map_linearEquiv (A : E ≃ₗ[ℂ] E) :
    conjugation (hL.map_linearEquiv A) =
      A.toLinearMap ∘ₛₗ (conjugation hL ∘ₛₗ A.symm.toLinearMap) := by
  symm; apply conjugation_unique (hL.map_linearEquiv A)
  rintro _ ⟨v, hv, rfl⟩
  simp only [_root_.LinearMap.coe_comp, Function.comp_apply, _root_.LinearEquiv.coe_toLinearMap,
    _root_.LinearMap.restrictScalars_apply, A.symm_apply_apply, conjugation_apply_of_mem hL hv]

end IsMaximalTotallyReal

/-- Nontrivial positive and negative real-invariance witnesses on `ℂ × ℂ` for the standard maximal
totally real subspace `ℝ × ℝ = (span ℝ {1}).prod (span ℝ {1})`: coordinate swap preserves `ℝ × ℝ`
(and commutes with `conjugation hL`), whereas `Complex.I • LinearMap.id` does not preserve `ℝ × ℝ`
(and is negated by `conjEnd hL`). -/
theorem exists_complexEnd_mapsTo_and_not_mapsTo_prod :
    let L : _root_.Submodule ℝ (ℂ × ℂ) :=
      (_root_.Submodule.span ℝ {(1 : ℂ)}).prod (_root_.Submodule.span ℝ {(1 : ℂ)})
    let hL : IsMaximalTotallyReal
        ((_root_.LinearMap.lsmul ℂ (ℂ × ℂ) Complex.I).restrictScalars ℝ) L :=
      isMaximalTotallyReal_span_one.isMaximalTotallyReal_prod isMaximalTotallyReal_span_one
    (∃ f : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ), f ≠ _root_.LinearMap.id ∧ (∀ x ∈ L, f x ∈ L) ∧
        IsMaximalTotallyReal.conjEnd hL f = f) ∧
      (∃ g : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ), ¬ (∀ x ∈ L, g x ∈ L) ∧
        IsMaximalTotallyReal.conjEnd hL g = -g ∧ IsMaximalTotallyReal.conjEnd hL g ≠ g) := by
  intro L hL
  refine ⟨⟨(_root_.LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap, ?_, ?_, ?_⟩,
    ⟨Complex.I • _root_.LinearMap.id, ?_, ?_, ?_⟩⟩
  · intro hid
    exact zero_ne_one (congrArg Prod.fst (_root_.LinearMap.congr_fun hid (1, 0)))
  · rintro ⟨x, y⟩ ⟨hx, hy⟩; exact ⟨hy, hx⟩
  · exact (IsMaximalTotallyReal.mapsTo_iff_conjEnd_eq_self hL).mp
      fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ ⟨hy, hx⟩
  · intro hmap
    obtain ⟨r, hr⟩ := _root_.Submodule.mem_span_singleton.mp
      (hmap (1, 0) ⟨_root_.Submodule.mem_span_singleton_self 1, zero_mem _⟩).1
    have him := congrArg Complex.im hr
    simp at him
  · rw [IsMaximalTotallyReal.conjEnd_smul hL, IsMaximalTotallyReal.conjEnd_id hL, Complex.conj_I]
    exact neg_smul Complex.I (_root_.LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
  · intro heq
    rw [IsMaximalTotallyReal.conjEnd_smul hL, IsMaximalTotallyReal.conjEnd_id hL,
      Complex.conj_I] at heq
    have him := congrArg Complex.im
      (congrArg Prod.fst (_root_.LinearMap.congr_fun heq ((1 : ℂ), (0 : ℂ))))
    simp at him
    linarith

end OperatorConjugation

/-! ### 2. Relative Souriau / Mutual Reflection Operator, Transversality, and Maslov Determinant -/

section MutualReflection

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L₀ L₁ L₂ : _root_.Submodule ℝ E}
  (hL₀ : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
  (hL₁ : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)

namespace IsMaximalTotallyReal

include hL₀

/-- The **relative Souriau / mutual reflection operator** `W(L₀, L₁) = σ₁ ∘ σ₀ : E ≃ₗ[ℂ] E` of two
maximal totally real subspaces `L₀, L₁ ⊆ E`, defined without choosing bases or metrics by composing
their intrinsic conjugate-linear involutions. -/
noncomputable def mutualReflection : E ≃ₗ[ℂ] E where
  toLinearMap := conjugation hL₁ ∘ₛₗ conjugation hL₀
  invFun v := conjugation hL₀ (conjugation hL₁ v)
  left_inv v := by simp
  right_inv v := by simp

/-- The relative Souriau operator of a maximal totally real subspace with itself is the identity
equivalence `LinearEquiv.refl ℂ E`. -/
@[simp] theorem mutualReflection_self :
    mutualReflection hL₀ hL₀ = _root_.LinearEquiv.refl ℂ E :=
  _root_.LinearEquiv.ext fun v ↦ conjugation_conjugation hL₀ v

include hL₁

/-- Underlying `ℂ`-linear map of `mutualReflection hL₀ hL₁` is
`conjugation hL₁ ∘ₛₗ conjugation hL₀`. -/
theorem mutualReflection_def :
    (mutualReflection hL₀ hL₁).toLinearMap = conjugation hL₁ ∘ₛₗ conjugation hL₀ := by
  rfl

/-- Pointwise evaluation of `mutualReflection hL₀ hL₁` is
`conjugation hL₁ (conjugation hL₀ v)`. -/
@[simp, grind =] theorem mutualReflection_apply (v : E) :
    mutualReflection hL₀ hL₁ v = conjugation hL₁ (conjugation hL₀ v) := by
  rfl

/-- Inverting `mutualReflection hL₀ hL₁` swaps the two subspaces:
`(mutualReflection hL₀ hL₁).symm = mutualReflection hL₁ hL₀`. -/
@[simp, grind =] theorem mutualReflection_symm :
    (mutualReflection hL₀ hL₁).symm = mutualReflection hL₁ hL₀ :=
  _root_.LinearEquiv.ext fun _ ↦ rfl

omit hL₁ in
/-- Homogeneous formula: for `A : E ≃ₗ[ℂ] E`, `W(L₀, A(L₀)) = A ∘ (A^{σ_{L₀}})⁻¹`, written in
`LinearEquiv.trans` diagrammatic order `(conjAut hL₀ A).symm.trans A`. -/
theorem mutualReflection_map_self (A : E ≃ₗ[ℂ] E) :
    mutualReflection hL₀ (hL₀.map_linearEquiv A) = (conjAut hL₀ A).symm.trans A :=
  _root_.LinearEquiv.ext fun v ↦ by
    rw [mutualReflection_apply, conjugation_map_linearEquiv hL₀ A]
    simp

omit hL₁ in
/-- Linear-map form of `mutualReflection_map_self`:
`W(L₀, A(L₀)) = A ∘ (σ_{L₀} ∘ A⁻¹ ∘ σ_{L₀}) = A ∘ conjEnd hL₀ A⁻¹`. -/
theorem toLinearMap_mutualReflection_map_self (A : E ≃ₗ[ℂ] E) :
    (mutualReflection hL₀ (hL₀.map_linearEquiv A)).toLinearMap =
      A.toLinearMap ∘ₗ conjEnd hL₀ A.symm.toLinearMap := by
  ext v
  exact _root_.LinearEquiv.congr_fun (mutualReflection_map_self hL₀ A) v

/-- Multiplicative cocycle law: `W(L₁, L₂) ∘ W(L₀, L₁) = W(L₀, L₂)`, written in `LinearEquiv.trans`
diagrammatic order `(mutualReflection hL₀ hL₁).trans (mutualReflection hL₁ hL₂)`. -/
theorem mutualReflection_trans
    (hL₂ : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₂) :
    (mutualReflection hL₀ hL₁).trans (mutualReflection hL₁ hL₂) = mutualReflection hL₀ hL₂ :=
  _root_.LinearEquiv.ext fun v ↦ by simp

/-- Dihedral conjugation inversion: `σ₀ (W(L₀, L₁) v) = W(L₁, L₀) (σ₀ v)`. -/
theorem conjugation_mutualReflection_apply (v : E) :
    conjugation hL₀ (mutualReflection hL₀ hL₁ v) =
      mutualReflection hL₁ hL₀ (conjugation hL₀ v) := by simp

/-- Operator-conjugation inversion: `σ₀ ∘ W(L₀, L₁) ∘ σ₀ = W(L₀, L₁)⁻¹` as `ℂ`-linear
endomorphisms. -/
theorem conjEnd_mutualReflection :
    conjEnd hL₀ (mutualReflection hL₀ hL₁).toLinearMap =
      (mutualReflection hL₀ hL₁).symm.toLinearMap := by
  ext v; simp

/-- Automorphism-conjugation inversion: `σ₀ ∘ W(L₀, L₁) ∘ σ₀ = W(L₀, L₁)⁻¹` as `ℂ`-linear
equivalences. -/
theorem conjAut_mutualReflection :
    conjAut hL₀ (mutualReflection hL₀ hL₁) = (mutualReflection hL₀ hL₁).symm :=
  _root_.LinearEquiv.ext fun v ↦ by simp

/-- `GL_ℂ(E)`-equivariance: `W(A(L₀), A(L₁)) = A ∘ W(L₀, L₁) ∘ A⁻¹`, written in `LinearEquiv.trans`
diagrammatic order `A.symm.trans ((mutualReflection hL₀ hL₁).trans A)`. -/
theorem mutualReflection_map_linearEquiv (A : E ≃ₗ[ℂ] E) :
    mutualReflection (hL₀.map_linearEquiv A) (hL₁.map_linearEquiv A) =
      A.symm.trans ((mutualReflection hL₀ hL₁).trans A) :=
  _root_.LinearEquiv.ext fun v ↦ by
    rw [mutualReflection_apply, conjugation_map_linearEquiv hL₀ A,
      conjugation_map_linearEquiv hL₁ A]
    simp

/-- Linear-map form of `GL_ℂ(E)`-equivariance: `W(A(L₀), A(L₁)) = A ∘ W(L₀, L₁) ∘ A⁻¹`. -/
theorem toLinearMap_mutualReflection_map_linearEquiv (A : E ≃ₗ[ℂ] E) :
    (mutualReflection (hL₀.map_linearEquiv A) (hL₁.map_linearEquiv A)).toLinearMap =
      A.toLinearMap ∘ₗ ((mutualReflection hL₀ hL₁).toLinearMap ∘ₗ A.symm.toLinearMap) := by
  ext v
  exact _root_.LinearEquiv.congr_fun (mutualReflection_map_linearEquiv hL₀ hL₁ A) v

/-- Replacing `L₁` by `i • L₁` negates the mutual reflection operator `W(L₀, L₁)`. -/
theorem mutualReflection_image_I_right :
    mutualReflection hL₀ (hL₁.image (lsmul_I_comp_lsmul_I E)) =
      (mutualReflection hL₀ hL₁).trans (_root_.LinearEquiv.neg ℂ) :=
  _root_.LinearEquiv.ext fun v ↦ by
    rw [mutualReflection_apply, conjugation_image_I hL₁, _root_.LinearMap.neg_apply,
      _root_.LinearEquiv.trans_apply, _root_.LinearEquiv.neg_apply, mutualReflection_apply]

/-- Equality criterion: `W(L₀, L₁) = LinearEquiv.refl ℂ E ↔ L₀ = L₁`. -/
theorem mutualReflection_eq_refl_iff :
    mutualReflection hL₀ hL₁ = _root_.LinearEquiv.refl ℂ E ↔ L₀ = L₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact mutualReflection_self hL₀⟩
  have hconj : conjugation hL₁ = conjugation hL₀ := by
    ext v
    have hv := _root_.LinearEquiv.congr_fun h (conjugation hL₀ v)
    simpa only [mutualReflection_apply, conjugation_conjugation,
      _root_.LinearEquiv.refl_apply] using hv
  ext v
  rw [← conjugation_eq_self_iff hL₀, ← conjugation_eq_self_iff hL₁, hconj]

/-- Linear-map equality criterion: `(mutualReflection hL₀ hL₁).toLinearMap = LinearMap.id ↔
L₀ = L₁`. -/
theorem toLinearMap_mutualReflection_eq_id_iff :
    (mutualReflection hL₀ hL₁).toLinearMap = _root_.LinearMap.id ↔ L₀ = L₁ := by
  rw [← mutualReflection_eq_refl_iff hL₀ hL₁]
  exact ⟨fun h ↦ _root_.LinearEquiv.ext (_root_.LinearMap.congr_fun h), fun h ↦ by rw [h]; rfl⟩

/-- Negation criterion: `W(L₀, L₁) = LinearEquiv.neg ℂ ↔ L₁ = i • L₀`. -/
theorem mutualReflection_eq_neg_iff :
    mutualReflection hL₀ hL₁ = _root_.LinearEquiv.neg ℂ ↔
      L₁ = L₀.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hconj : conjugation hL₁ = -conjugation hL₀ := by
      ext v
      have hv := _root_.LinearEquiv.congr_fun h (conjugation hL₀ v)
      simpa only [mutualReflection_apply, conjugation_conjugation, _root_.LinearEquiv.neg_apply,
        _root_.LinearMap.neg_apply] using hv
    ext v
    rw [← conjugation_eq_self_iff hL₁, ← conjugation_eq_neg_self_iff hL₀, hconj,
      _root_.LinearMap.neg_apply, neg_eq_iff_eq_neg]
  · subst h
    ext v
    rw [mutualReflection_apply, conjugation_image_I hL₀, _root_.LinearMap.neg_apply,
      conjugation_conjugation, _root_.LinearEquiv.neg_apply]

/-- Linear-map negation criterion: `(mutualReflection hL₀ hL₁).toLinearMap = -LinearMap.id ↔
L₁ = i • L₀`. -/
theorem toLinearMap_mutualReflection_eq_neg_id_iff :
    (mutualReflection hL₀ hL₁).toLinearMap = -_root_.LinearMap.id ↔
      L₁ = L₀.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) := by
  rw [← mutualReflection_eq_neg_iff hL₀ hL₁]
  exact ⟨fun h ↦ _root_.LinearEquiv.ext (_root_.LinearMap.congr_fun h),
    fun h ↦ _root_.LinearMap.ext fun v ↦ by rw [h]; rfl⟩

/-- Pointwise `+1`-fixed criterion on `L₀`: for `x ∈ L₀`, `W(L₀, L₁) x = x ↔ x ∈ L₀ ⊓ L₁`. -/
theorem mutualReflection_apply_eq_self_iff_of_mem {x : E} (hx : x ∈ L₀) :
    mutualReflection hL₀ hL₁ x = x ↔ x ∈ L₀ ⊓ L₁ := by
  rw [mutualReflection_apply, conjugation_apply_of_mem hL₀ hx, conjugation_eq_self_iff hL₁,
    _root_.Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨hx, h⟩, And.right⟩

/-- Pointwise `-1`-eigenvector criterion on `L₀`: for `x ∈ L₀`,
`W(L₀, L₁) x = -x ↔ x ∈ L₀ ⊓ i • L₁`. -/
theorem mutualReflection_apply_eq_neg_iff_of_mem {x : E} (hx : x ∈ L₀) :
    mutualReflection hL₀ hL₁ x = -x ↔
      x ∈ L₀ ⊓ L₁.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) := by
  rw [mutualReflection_apply, conjugation_apply_of_mem hL₀ hx, conjugation_eq_neg_self_iff hL₁,
    _root_.Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨hx, h⟩, And.right⟩

private theorem mem_inf_and_decomp_of_mutualReflection_eq_self
    {v : E} (hv : mutualReflection hL₀ hL₁ v = v) :
    ∃ x ∈ L₀ ⊓ L₁, ∃ y ∈ L₀ ⊓ L₁, v = x + Complex.I • y := by
  have h01 : conjugation hL₀ v = conjugation hL₁ v := by
    simpa only [mutualReflection_apply, conjugation_conjugation] using
      congrArg (conjugation hL₁) hv
  let x : E := (2⁻¹ : ℝ) • (v + conjugation hL₀ v)
  let y : E := (2⁻¹ : ℝ) • (Complex.I • (conjugation hL₀ v - v))
  have hx : x ∈ L₀ ⊓ L₁ := by
    rw [_root_.Submodule.mem_inf, ← conjugation_eq_self_iff hL₀, ← conjugation_eq_self_iff hL₁]
    exact ⟨by simp [x, conjugation_smul_real hL₀, add_comm],
      by simp [x, h01, conjugation_smul_real hL₁, add_comm]⟩
  have hy : y ∈ L₀ ⊓ L₁ := by
    rw [_root_.Submodule.mem_inf, ← conjugation_eq_self_iff hL₀, ← conjugation_eq_self_iff hL₁]
    exact ⟨by simp [y, conjugation_smul_real hL₀, neg_smul, ← smul_neg, neg_sub],
      by simp [y, h01, conjugation_smul_real hL₁, neg_smul, ← smul_neg, neg_sub]⟩
  have hvxy : v = x + Complex.I • y := by
    have hI : Complex.I • (Complex.I • (conjugation hL₀ v - v)) = v - conjugation hL₀ v := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub]
    have hsum : (v + conjugation hL₀ v) + (v - conjugation hL₀ v) = (2 : ℝ) • v := by
      rw [two_smul]; abel
    simp only [x, y]
    rw [smul_comm Complex.I ((2⁻¹ : ℝ)), hI, ← smul_add, hsum, smul_smul]; norm_num
  exact ⟨x, hx, y, hy, hvxy⟩

/-- **Exact `+1`-eigenspace in arbitrary dimension**: without finite-dimensionality or inner
products, `ker(W(L₀, L₁) - id) = span_ℂ(L₀ ∩ L₁)`. -/
@[simp] theorem ker_mutualReflection_sub_id :
    _root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id) =
      _root_.Submodule.span ℂ ((L₀ ⊓ L₁ : _root_.Submodule ℝ E) : Set E) := by
  apply le_antisymm
  · intro v hv
    rw [_root_.LinearMap.mem_ker, _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply,
      sub_eq_zero, _root_.LinearEquiv.coe_coe] at hv
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      mem_inf_and_decomp_of_mutualReflection_eq_self hL₀ hL₁ hv
    exact _root_.Submodule.add_mem _ (_root_.Submodule.subset_span hx)
      (_root_.Submodule.smul_mem _ Complex.I (_root_.Submodule.subset_span hy))
  · rw [_root_.Submodule.span_le]
    rintro v ⟨hv₀, hv₁⟩
    rw [SetLike.mem_coe, _root_.LinearMap.mem_ker, _root_.LinearMap.sub_apply,
      _root_.LinearMap.id_apply, sub_eq_zero, _root_.LinearEquiv.coe_coe, mutualReflection_apply,
      conjugation_apply_of_mem hL₀ hv₀, conjugation_apply_of_mem hL₁ hv₁]

/-- The fixed submodule of `W(L₀, L₁)` as a `ℂ`-linear endomorphism equals `span_ℂ(L₀ ∩ L₁)`. -/
@[simp] theorem fixedSubmodule_mutualReflection :
    (mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E).fixedSubmodule =
      _root_.Submodule.span ℂ ((L₀ ⊓ L₁ : _root_.Submodule ℝ E) : Set E) := by
  rw [_root_.LinearMap.fixedSubmodule_eq_ker, ker_mutualReflection_sub_id hL₀ hL₁]

/-- **Exact `-1`-eigenspace in arbitrary dimension**: without finite-dimensionality or inner
products, `ker(W(L₀, L₁) + id) = span_ℂ(L₀ ∩ i L₁)`. -/
@[simp] theorem ker_mutualReflection_add_id :
    _root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) + _root_.LinearMap.id) =
      _root_.Submodule.span ℂ
        ((L₀ ⊓ L₁.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :
            _root_.Submodule ℝ E) : Set E) := by
  have heq : (mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) + _root_.LinearMap.id =
      -((mutualReflection hL₀ (hL₁.image (lsmul_I_comp_lsmul_I E)) : E →ₗ[ℂ] E) -
        _root_.LinearMap.id) := by
    apply _root_.LinearMap.ext; intro v
    rw [_root_.LinearMap.add_apply, _root_.LinearMap.neg_apply, _root_.LinearMap.sub_apply,
      _root_.LinearEquiv.coe_coe, _root_.LinearEquiv.coe_coe,
      mutualReflection_image_I_right hL₀ hL₁]
    simp [add_comm]
  rw [heq, _root_.LinearMap.ker_neg, ker_mutualReflection_sub_id]

/-- The real intersection `L₀ ⊓ L₁` pulled back to the `+1`-eigenspace
`K = ker(W(L₀, L₁) - id)` is maximal totally real inside `K`. -/
theorem isMaximalTotallyReal_inf_comap_ker_mutualReflection_sub_id :
    IsMaximalTotallyReal
      ((_root_.LinearMap.lsmul ℂ
        ↥(_root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id))
        Complex.I).restrictScalars ℝ)
      ((L₀ ⊓ L₁).comap
        ((_root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) -
          _root_.LinearMap.id)).subtype.restrictScalars ℝ)) := by
  set K : _root_.Submodule ℂ E :=
    _root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id)
  have hdisj : Disjoint (L₀ ⊓ L₁)
      ((L₀ ⊓ L₁).map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) :=
    (hL₀.isTotallyReal.mono inf_le_left).disjoint
  rw [isMaximalTotallyReal_iff]
  constructor
  · rw [_root_.Submodule.disjoint_def]
    rintro ⟨v, hvK⟩ hvM ⟨⟨w, hwK⟩, hwM, hwv⟩
    exact Subtype.ext
      (_root_.Submodule.disjoint_def.mp hdisj v hvM ⟨w, hwM, congrArg Subtype.val hwv⟩)
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨v, hvK⟩ _
    have hv : mutualReflection hL₀ hL₁ v = v := by
      have hv' : v ∈ _root_.LinearMap.ker
          ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id) := hvK
      rwa [_root_.LinearMap.mem_ker, _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply,
        sub_eq_zero, _root_.LinearEquiv.coe_coe] at hv'
    obtain ⟨x, hx, y, hy, hvxy⟩ :=
      mem_inf_and_decomp_of_mutualReflection_eq_self hL₀ hL₁ hv
    have hK : K = _ := ker_mutualReflection_sub_id hL₀ hL₁
    have hxK : x ∈ K := hK ▸ _root_.Submodule.subset_span hx
    have hyK : y ∈ K := hK ▸ _root_.Submodule.subset_span hy
    exact _root_.Submodule.mem_sup.mpr ⟨⟨x, hxK⟩, hx, ⟨Complex.I • y, K.smul_mem Complex.I hyK⟩,
      ⟨⟨y, hyK⟩, hy, rfl⟩, Subtype.ext hvxy.symm⟩

private noncomputable def infComapKerMutualReflectionSubIdEquiv :
    ↥((L₀ ⊓ L₁).comap ((_root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) -
      _root_.LinearMap.id)).subtype.restrictScalars ℝ)) ≃ₗ[ℝ] ↥(L₀ ⊓ L₁) where
  toFun u := ⟨u.1.1, u.2⟩
  invFun x :=
    ⟨⟨x.1, (ker_mutualReflection_sub_id hL₀ hL₁).symm ▸ _root_.Submodule.subset_span x.2⟩, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Without finite-dimensionality or inner products, the real dimension `Module.rank ℝ ↥(L₀ ⊓ L₁)`
equals the complex dimension `Module.rank ℂ ↥(ker (W(L₀, L₁) - id))`. -/
theorem rank_inf_eq_rank_ker_mutualReflection_sub_id :
    _root_.Module.rank ℝ ↥(L₀ ⊓ L₁) =
      _root_.Module.rank ℂ
        ↥(_root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id)) := by
  set K : _root_.Submodule ℂ E :=
    _root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id)
  have : _root_.Module.Free ℝ ↥((L₀ ⊓ L₁).comap (K.subtype.restrictScalars ℝ)) :=
    .of_divisionRing ℝ _
  let b := _root_.Module.Free.chooseBasis ℝ ↥((L₀ ⊓ L₁).comap (K.subtype.restrictScalars ℝ))
  rw [← (infComapKerMutualReflectionSubIdEquiv hL₀ hL₁).rank_eq, ← b.mk_eq_rank'',
    ((isMaximalTotallyReal_inf_comap_ker_mutualReflection_sub_id hL₀ hL₁).complexBasis
      b).mk_eq_rank'']

/-- On a finite-dimensional complex vector space `E`, `Module.finrank ℝ ↥(L₀ ⊓ L₁)` equals
`Module.finrank ℂ ↥(ker (W(L₀, L₁) - id))`. -/
theorem finrank_inf_eq_finrank_ker_mutualReflection_sub_id [FiniteDimensional ℂ E] :
    _root_.Module.finrank ℝ ↥(L₀ ⊓ L₁) =
      _root_.Module.finrank ℂ
        ↥(_root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id)) := by
  set K : _root_.Submodule ℂ E :=
    _root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id)
  have : FiniteDimensional ℝ ↥K := _root_.Module.Finite.trans ℂ ↥K
  let b := _root_.Module.finBasis ℝ ↥((L₀ ⊓ L₁).comap (K.subtype.restrictScalars ℝ))
  rw [← (infComapKerMutualReflectionSubIdEquiv hL₀ hL₁).finrank_eq,
    _root_.Module.finrank_eq_card_basis b, _root_.Module.finrank_eq_card_basis
      ((isMaximalTotallyReal_inf_comap_ker_mutualReflection_sub_id hL₀ hL₁).complexBasis b)]

/-- **Transversality criterion (`+1`-eigenspace)**: `L₀` and `L₁` are transverse (`Disjoint L₀ L₁`)
if and only if `ker(W(L₀, L₁) - id) = ⊥`. -/
theorem disjoint_iff_ker_mutualReflection_sub_id_eq_bot :
    Disjoint L₀ L₁ ↔
      _root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) - _root_.LinearMap.id) = ⊥ := by
  rw [disjoint_iff, ker_mutualReflection_sub_id hL₀ hL₁]
  refine ⟨fun h ↦ by simp [h], fun h ↦ eq_bot_iff.mpr fun v hv ↦ ?_⟩
  have hv' : v ∈ _root_.Submodule.span ℂ ((L₀ ⊓ L₁ : _root_.Submodule ℝ E) : Set E) :=
    _root_.Submodule.subset_span hv
  rwa [h, _root_.Submodule.mem_bot] at hv'

/-- **Transversality criterion (`-1`-eigenspace)**: `L₀` and `i L₁` are transverse
(`Disjoint L₀ (L₁.map J_I)`) if and only if `ker(W(L₀, L₁) + id) = ⊥`. -/
theorem disjoint_map_I_iff_ker_mutualReflection_add_id_eq_bot :
    Disjoint L₀ (L₁.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) ↔
      _root_.LinearMap.ker ((mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) + _root_.LinearMap.id) = ⊥ := by
  rw [disjoint_iff, ker_mutualReflection_add_id hL₀ hL₁]
  refine ⟨fun h ↦ by simp [h], fun h ↦ eq_bot_iff.mpr fun v hv ↦ ?_⟩
  have hv' : v ∈ _root_.Submodule.span ℂ
      ((L₀ ⊓ L₁.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :
        _root_.Submodule ℝ E) : Set E) := _root_.Submodule.subset_span hv
  rwa [h, _root_.Submodule.mem_bot] at hv'

/-- **Frame-free Maslov phase identity**: on a complex vector space `E`, the complex determinant of
the relative Souriau operator `W(L₀, L₁) = σ₁ ∘ σ₀` equals the Maslov phase `ρ_E(L₀, L₁)`
(unconditionally, with both sides equal to `1` in infinite dimension). -/
theorem det_mutualReflection :
    _root_.LinearMap.det (mutualReflection hL₀ hL₁ : E →ₗ[ℂ] E) = hL₀.maslovPhase hL₁ := by
  obtain ⟨A, rfl⟩ := hL₀.exists_linearEquiv_map_eq hL₁
  rw [hL₀.maslovPhase_map A, toLinearMap_mutualReflection_map_self hL₀ A,
    _root_.LinearMap.det_comp, det_conjEnd hL₀, _root_.LinearEquiv.det_coe_symm, map_inv₀,
    div_eq_mul_inv]

end IsMaximalTotallyReal

end MutualReflection

/-! ### 3. Concrete Real-Line Witnesses in `ℂ` -/

section ConcreteLines

/-- The imaginary axis `ℝ · i ⊆ ℂ` is maximal totally real. -/
theorem isMaximalTotallyReal_span_I :
    IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ)
      (_root_.Submodule.span ℝ {Complex.I}) := by
  have hmap : (_root_.Submodule.span ℝ {(1 : ℂ)}).map
      (((_root_.LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero : ℂ ≃ₗ[ℂ] ℂ) :
        ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _root_.Submodule.span ℝ {Complex.I} := by
    rw [_root_.Submodule.map_span, Set.image_singleton]; simp
  exact hmap ▸ isMaximalTotallyReal_span_one.map_linearEquiv
    (_root_.LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero)

/-- The diagonal line `ℝ · (1 + i) ⊆ ℂ` is maximal totally real. -/
theorem isMaximalTotallyReal_span_one_add_I :
    IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ)
      (_root_.Submodule.span ℝ {(1 + Complex.I : ℂ)}) := by
  have hne : (1 + Complex.I : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  have hmap : (_root_.Submodule.span ℝ {(1 : ℂ)}).map
      (((_root_.LinearEquiv.smulOfNeZero ℂ ℂ (1 + Complex.I) hne : ℂ ≃ₗ[ℂ] ℂ) :
        ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _root_.Submodule.span ℝ {(1 + Complex.I : ℂ)} := by
    rw [_root_.Submodule.map_span, Set.image_singleton]; simp
  exact hmap ▸ isMaximalTotallyReal_span_one.map_linearEquiv
    (_root_.LinearEquiv.smulOfNeZero ℂ ℂ (1 + Complex.I) hne)

/-- The intrinsic conjugation of `ℝ · 1 ⊆ ℂ` is standard complex conjugation `z ↦ conj z`. -/
@[simp] theorem conjugation_span_one :
    IsMaximalTotallyReal.conjugation isMaximalTotallyReal_span_one =
      (starLinearEquiv ℂ (A := ℂ)).toLinearMap := by
  symm; apply IsMaximalTotallyReal.conjugation_unique isMaximalTotallyReal_span_one
  intro z hz
  obtain ⟨r, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hz
  simp [Complex.real_smul]

/-- The intrinsic conjugation of `ℝ · i ⊆ ℂ` is `z ↦ -conj z`. -/
@[simp] theorem conjugation_span_I :
    IsMaximalTotallyReal.conjugation isMaximalTotallyReal_span_I =
      -(starLinearEquiv ℂ (A := ℂ)).toLinearMap := by
  symm; apply IsMaximalTotallyReal.conjugation_unique isMaximalTotallyReal_span_I
  intro z hz
  obtain ⟨r, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hz
  simp [Complex.real_smul]

/-- The intrinsic conjugation of `ℝ · (1 + i) ⊆ ℂ` is `z ↦ i * conj z`. -/
@[simp] theorem conjugation_span_one_add_I :
    IsMaximalTotallyReal.conjugation isMaximalTotallyReal_span_one_add_I =
      _root_.LinearMap.lsmul ℂ ℂ Complex.I ∘ₛₗ (starLinearEquiv ℂ (A := ℂ)).toLinearMap := by
  symm; apply IsMaximalTotallyReal.conjugation_unique isMaximalTotallyReal_span_one_add_I
  intro z hz; obtain ⟨r, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hz
  have hz' : (starLinearEquiv ℂ (A := ℂ)).toLinearMap (r • (1 + Complex.I)) =
      (r : ℂ) * (1 - Complex.I) := by
    simp only [_root_.LinearEquiv.coe_toLinearMap, starLinearEquiv_apply, Complex.real_smul]
    change starRingEnd ℂ ((r : ℂ) * (1 + Complex.I)) = (r : ℂ) * (1 - Complex.I)
    rw [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
  rw [_root_.LinearMap.comp_apply, hz', _root_.LinearMap.lsmul_apply, smul_eq_mul,
    Complex.real_smul]
  linear_combination -(r : ℂ) * Complex.I_sq

/-- The mutual reflection of `ℝ · 1` and `ℝ · i` in `ℂ` is `-id_ℂ` (`LinearEquiv.neg ℂ`). -/
@[simp] theorem mutualReflection_span_one_span_I :
    IsMaximalTotallyReal.mutualReflection isMaximalTotallyReal_span_one
        isMaximalTotallyReal_span_I =
      _root_.LinearEquiv.neg ℂ :=
  _root_.LinearEquiv.ext fun z ↦ by simp

/-- The mutual reflection of `L₀ = ℝ · 1` and `L₂ = ℝ · (1 + i)` in `ℂ` is multiplication
by `i`. -/
@[simp] theorem mutualReflection_span_one_span_one_add_I :
    IsMaximalTotallyReal.mutualReflection isMaximalTotallyReal_span_one
        isMaximalTotallyReal_span_one_add_I =
      _root_.LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero :=
  _root_.LinearEquiv.ext fun z ↦ by simp

/-- The Maslov phase `ρ_ℂ(ℝ · 1, ℝ · i)` equals `-1`. -/
@[simp] theorem maslovPhase_span_one_span_I :
    isMaximalTotallyReal_span_one.maslovPhase isMaximalTotallyReal_span_I = -1 := by
  rw [← IsMaximalTotallyReal.det_mutualReflection isMaximalTotallyReal_span_one
      isMaximalTotallyReal_span_I,
    mutualReflection_span_one_span_I]
  have hneg : ((_root_.LinearEquiv.neg ℂ : ℂ ≃ₗ[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) =
      (-1 : ℂ) • _root_.LinearMap.id :=
    _root_.LinearMap.ext fun z ↦ by simp
  rw [hneg, _root_.LinearMap.det_smul, _root_.Module.finrank_self, pow_one,
    _root_.LinearMap.det_id, mul_one]

/-- The Maslov phase `ρ_ℂ(ℝ · 1, ℝ · (1 + i))` equals `i`. -/
@[simp] theorem maslovPhase_span_one_span_one_add_I :
    isMaximalTotallyReal_span_one.maslovPhase isMaximalTotallyReal_span_one_add_I = Complex.I := by
  rw [← IsMaximalTotallyReal.det_mutualReflection isMaximalTotallyReal_span_one
      isMaximalTotallyReal_span_one_add_I,
    mutualReflection_span_one_span_one_add_I]
  have hI : ((_root_.LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero : ℂ ≃ₗ[ℂ] ℂ) :
      ℂ →ₗ[ℂ] ℂ) = Complex.I • _root_.LinearMap.id := _root_.LinearMap.ext fun z ↦ by simp
  rw [hI, _root_.LinearMap.det_smul, _root_.Module.finrank_self, pow_one,
    _root_.LinearMap.det_id, mul_one]

end ConcreteLines

end PaperLib
