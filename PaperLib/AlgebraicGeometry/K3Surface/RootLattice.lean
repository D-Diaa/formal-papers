/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Basic

import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Rationalization

/-!
# The K3 Root System, Realification Hyperplane Polarization, and Virtual Dimension

This module develops (under standard Lean axioms) root-system, realification, Baire
hyperplane-avoidance, discrete lattice-ball finiteness, and virtual-dimension parity infrastructure
on `AlgebraicGeometry.k3Lattice` on top of `PaperLib.AlgebraicGeometry.K3Surface.Lattice`,
`PaperLib.AlgebraicGeometry.K3Surface.Severi`, `Mathlib`, and `TauCeti`:

1. **General real Baire hyperplane avoidance, discrete lattice ball finiteness, and real signature
   preservation**:
   for any finite-dimensional real normed space `V`, proper hyperplanes `LinearMap.ker f`
   (`f ≠ 0`) are closed and nowhere dense (`isNowhereDense_ker_of_ne_zero`), so any countable
   family of nonzero linear functionals admits a simultaneous nonvanishing vector
   (`exists_forall_ne_zero_of_countable`); discrete additive subgroups and integral `Basis`-spans
   intersect every norm ball in a finite set (`finite_addSubgroup_norm_le`,
   `finite_zspan_norm_le`); and real scalar extension preserves `sigPos` and `sigNeg` of any
   rational symmetric bilinear form (`sigPos_baseChange_real`, `sigNeg_baseChange_real`).
2. **The K3 root system `k3Roots`**:
   `k3Roots := {δ : k3Lattice | k3Lattice.integralForm δ δ = -2}` (equivalent to
   `k3Lattice.integralForm.IsNodalRoot`), symmetry (`-δ ∈ k3Roots ↔ δ ∈ k3Roots`),
   `0 ∉ k3Roots`, invariance under `IsometryEquiv` and `IntegralLattice.Isometry`, countability
   (`Countable k3Lattice`, `Countable k3Roots`), and infinitude (`Infinite k3Roots`) via
   `n ↦ r + n • e` for a `(-2)`-root `r` in $E_8(-1)$ and an orthogonal isotropic vector `e`
   in $U$.
3. **Realification `k3RealSpace` and generic root polarization**:
   `k3RealSpace := ℝ ⊗[ℤ] k3Lattice`, symmetric nondegenerate real pairing `k3RealForm` of
   signature `(3, 19)`, canonical embedding `k3ToReal : k3Lattice →+ k3RealSpace`, root-sign cones
   `k3PosRoots v` and `k3NegRoots v`, Baire existence of a generic hyperplane vector `v` avoiding
   all root hyperplanes, and the partition `k3Roots = k3PosRoots v ∪ k3NegRoots v` into disjoint
   countably infinite antipodal halves.
4. **K3 virtual dimension, characteristic vectors, parity, and ball finiteness**:
   characteristicity of `(2 : ℤ) • u` in `k3Lattice`, virtual dimension
   `k3VirtualDim u = B(u, u)` (`-2` on `k3Roots`), Seiberg–Witten parity sign `(-1)^1 = -1`,
   discrete lattice-ball finiteness `{u : k3Lattice | ‖e (k3ToReal u)‖ ≤ R}.Finite`, and
   `[Nontrivial]` witnesses.

## Main definitions

* `AlgebraicGeometry.k3Roots`, `AlgebraicGeometry.k3BaseRoot`, `AlgebraicGeometry.k3BaseIsotropic`,
  `AlgebraicGeometry.k3RootSeq`: the K3 `(-2)`-root system and an infinite family of roots.
* `AlgebraicGeometry.k3RealSpace`, `AlgebraicGeometry.k3RealForm`, `AlgebraicGeometry.k3ToReal`,
  `AlgebraicGeometry.k3LatticeBasis`, `AlgebraicGeometry.k3RealBasis`,
  `AlgebraicGeometry.k3RealToEuclidean`, `AlgebraicGeometry.k3ToEuclidean`: realification,
  basis identification, and Euclidean norm embedding.
* `AlgebraicGeometry.k3PosRoots`, `AlgebraicGeometry.k3NegRoots`: positive and negative root
  half-systems cut out by a vector in `k3RealSpace`.
* `AlgebraicGeometry.k3VirtualDim`, `AlgebraicGeometry.k3SWParityExponent`: K3 Seiberg–Witten
  virtual dimension and orientation parity exponent.

## Main results

* `AlgebraicGeometry.isNowhereDense_ker_of_ne_zero`,
  `AlgebraicGeometry.dense_iInter_compl_ker_of_countable`,
  `AlgebraicGeometry.exists_forall_ne_zero_of_countable`,
  `AlgebraicGeometry.finite_addSubgroup_norm_le`, `AlgebraicGeometry.finite_zspan_norm_le`,
  `AlgebraicGeometry.sigPos_baseChange_real`, `AlgebraicGeometry.sigNeg_baseChange_real`.
* `AlgebraicGeometry.mem_k3Roots_iff`, `AlgebraicGeometry.mem_k3Roots_iff_isNodalRoot`,
  `AlgebraicGeometry.neg_mem_k3Roots_iff`, `AlgebraicGeometry.zero_notMem_k3Roots`,
  `AlgebraicGeometry.isometryEquiv_mem_k3Roots_iff`, `AlgebraicGeometry.countable_k3Roots`,
  `AlgebraicGeometry.infinite_k3Roots`.
* `AlgebraicGeometry.isSymm_k3RealForm`, `AlgebraicGeometry.nondegenerate_k3RealForm`,
  `AlgebraicGeometry.sigPos_k3RealForm`, `AlgebraicGeometry.sigNeg_k3RealForm`,
  `AlgebraicGeometry.signature_k3RealForm`, `AlgebraicGeometry.k3ToReal_injective`,
  `AlgebraicGeometry.exists_generic_k3RealSpace`,
  `AlgebraicGeometry.k3Roots_eq_k3PosRoots_union_k3NegRoots`,
  `AlgebraicGeometry.infinite_k3PosRoots`, `AlgebraicGeometry.infinite_k3NegRoots`.
* `AlgebraicGeometry.isCharacteristicVector_two_smul_k3Lattice`,
  `AlgebraicGeometry.k3VirtualDim_eq`, `AlgebraicGeometry.k3VirtualDim_of_mem_k3Roots`,
  `AlgebraicGeometry.neg_one_pow_k3SWParityExponent`,
  `AlgebraicGeometry.finite_k3Lattice_norm_le_of_equiv`,
  `AlgebraicGeometry.finite_k3Lattice_norm_le`.

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge Studies in Advanced Mathematics 158,
  Cambridge University Press (2016), Ch. 1 and Ch. 8.
* W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces* (2nd ed.),
  Ergebnisse der Mathematik und ihrer Grenzgebiete 4, Springer (2004), Ch. VIII.
* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press (1996).
-/

public section

open Module TensorProduct TauCeti TauCeti.IntegralLattice
open scoped TensorProduct

namespace AlgebraicGeometry

/-! ### 1. General Baire hyperplane avoidance, discrete lattice balls, and real signatures -/

section RealNormedBaire

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The kernel of any nonzero linear functional `f : V →ₗ[ℝ] ℝ` on a finite-dimensional real
normed space is closed and nowhere dense, with open dense complement. -/
theorem isNowhereDense_ker_of_ne_zero {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    IsNowhereDense (LinearMap.ker f : Set V) := by
  have hclosed : IsClosed (LinearMap.ker f : Set V) :=
    isClosed_singleton.preimage f.continuous_of_finiteDimensional
  rw [hclosed.isNowhereDense_iff]
  by_contra hne
  have hnonempty : (interior (LinearMap.ker f : Set V)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne
  have htop : LinearMap.ker f = ⊤ :=
    (LinearMap.ker f).eq_top_of_nonempty_interior' hnonempty
  exact hf (LinearMap.ker_eq_top.mp htop)

/-- The complement of the kernel of a nonzero linear functional on a finite-dimensional real normed
space is open and dense. -/
theorem isOpen_and_dense_compl_ker_of_ne_zero {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    IsOpen (LinearMap.ker f : Set V)ᶜ ∧ Dense (LinearMap.ker f : Set V)ᶜ := by
  have hclosed : IsClosed (LinearMap.ker f : Set V) :=
    isClosed_singleton.preimage f.continuous_of_finiteDimensional
  exact isClosed_isNowhereDense_iff_compl.mp ⟨hclosed, isNowhereDense_ker_of_ne_zero hf⟩

/-- The intersection of the complements of countably many proper hyperplanes `LinearMap.ker (f i)`
in a finite-dimensional real normed space is dense. -/
theorem dense_iInter_compl_ker_of_countable {ι : Type*} [Countable ι]
    (f : ι → (V →ₗ[ℝ] ℝ)) (hf : ∀ i, f i ≠ 0) :
    Dense (⋂ i : ι, (LinearMap.ker (f i) : Set V)ᶜ) :=
  dense_iInter_of_isOpen (fun i ↦ (isOpen_and_dense_compl_ker_of_ne_zero (hf i)).1)
    fun i ↦ (isOpen_and_dense_compl_ker_of_ne_zero (hf i)).2

/-- **Baire hyperplane avoidance.** For any countable family of nonzero real linear
functionals `f : ι → (V →ₗ[ℝ] ℝ)` on a finite-dimensional real normed space `V`,
there exists a vector `v : V` avoiding every kernel hyperplane (`∀ i, f i v ≠ 0`). -/
theorem exists_forall_ne_zero_of_countable {ι : Type*} [Countable ι]
    (f : ι → (V →ₗ[ℝ] ℝ)) (hf : ∀ i, f i ≠ 0) : ∃ v : V, ∀ i, f i v ≠ 0 := by
  obtain ⟨v, hv⟩ := (dense_iInter_compl_ker_of_countable f hf).nonempty
  refine ⟨v, fun i hi ↦ ?_⟩
  have hmem : v ∈ (LinearMap.ker (f i) : Set V)ᶜ := (Set.mem_iInter.mp hv) i
  exact hmem hi

/-- Every norm ball intersects any discrete additive subgroup of a finite-dimensional real normed
space in a finite set. -/
theorem finite_addSubgroup_norm_le (L : AddSubgroup V) [DiscreteTopology L] (R : ℝ) :
    {x : L | ‖(x : V)‖ ≤ R}.Finite := by
  have hclosed : IsClosed (L : Set V) := L.isClosed_of_discreteTopology
  have hfin : (Metric.closedBall (0 : V) R ∩ (L : Set V)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall hclosed
  exact (hfin.preimage Subtype.coe_injective.injOn).subset fun x hx ↦
    ⟨mem_closedBall_zero_iff.mpr hx, x.2⟩

/-- Every norm ball intersects the `ℤ`-span of any finite `ℝ`-basis of a finite-dimensional real
normed space in a finite set. -/
theorem finite_zspan_norm_le {ι : Type*} [Finite ι] (b : Basis ι ℝ V) (R : ℝ) :
    {x : Submodule.span ℤ (Set.range b) | ‖(x : V)‖ ≤ R}.Finite := by
  have hfin : (Metric.closedBall (0 : V) R ∩ Submodule.span ℤ (Set.range b)).Finite :=
    ZSpan.setFinite_inter b Metric.isBounded_closedBall
  exact (hfin.preimage Subtype.coe_injective.injOn).subset fun x hx ↦
    ⟨mem_closedBall_zero_iff.mpr hx, x.2⟩

end RealNormedBaire

section RealSignatureBaseChange

private lemma sigPos_baseChange_real_of_finiteDimensional {V : Type*} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm) :
    _root_.sigPos (B.baseChange ℝ).toQuadraticMap = _root_.sigPos B.toQuadraticMap := by
  classical
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hB)
  let d : Fin (Module.finrank ℚ V) → ℚ := fun i ↦ B (b i) (b i)
  have hQ : (QuadraticMap.associated (R := ℚ) B.toQuadraticMap).IsOrthoᵢ b := by
    rwa [QuadraticMap.associated_left_inverse ℚ fun x y ↦ hB.eq x y]
  have heqQ : B.toQuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℚ d) :=
    ⟨QuadraticForm.isometryEquivWeightedSumSquares _ b hQ⟩
  have hdim : Module.finrank ℝ (ℝ ⊗[ℚ] V) = Module.finrank ℚ V := by
    rw [Module.finrank_eq_card_basis (b.baseChange ℝ), Fintype.card_fin]
  let eIdx : Fin (Module.finrank ℝ (ℝ ⊗[ℚ] V)) ≃ Fin (Module.finrank ℚ V) :=
    finCongr hdim
  let bR : Basis (Fin (Module.finrank ℝ (ℝ ⊗[ℚ] V))) ℝ (ℝ ⊗[ℚ] V) :=
    (b.baseChange ℝ).reindex eIdx.symm
  have hBR : (B.baseChange ℝ).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr
      (LinearMap.BilinForm.IsSymm.baseChange ℝ (LinearMap.BilinForm.isSymm_iff.mp hB))
  have hQR :
      (QuadraticMap.associated (R := ℝ) (B.baseChange ℝ).toQuadraticMap).IsOrthoᵢ bR := by
    rw [QuadraticMap.associated_left_inverse ℝ fun x y ↦ hBR.eq x y]
    intro i j hij
    have hne : eIdx i ≠ eIdx j := fun h ↦ hij (eIdx.injective h)
    have hbij : B (b (eIdx i)) (b (eIdx j)) = 0 := hb hne
    change (B.baseChange ℝ) (bR i) (bR j) = 0
    simp [bR, hbij]
  have hiso := QuadraticForm.isometryEquivWeightedSumSquares _ bR hQR
  have hcongr : QuadraticMap.IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ fun i ↦ (B.baseChange ℝ).toQuadraticMap (bR i))
      (QuadraticMap.weightedSumSquares ℝ fun i ↦ (d (eIdx i) : ℝ)) :=
    QuadraticForm.weightedSumSquaresCongr (by
      ext i
      simp [bR, d, Algebra.smul_def])
  have heqIdx : QuadraticMap.IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ fun i ↦ (d (eIdx i) : ℝ))
      (QuadraticMap.weightedSumSquares ℝ fun i ↦ (d i : ℝ)) :=
    { LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm with
      map_app' := fun x ↦ by
        simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
        change ∑ i, (d i : ℝ) * (x (eIdx.symm i) * x (eIdx.symm i)) =
          ∑ i, (d (eIdx i) : ℝ) * (x i * x i)
        exact (Fintype.sum_equiv eIdx _ _ fun i ↦ by simp).symm }
  have heqR : (B.baseChange ℝ).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℝ fun i ↦ (d i : ℝ)) :=
    ⟨(hiso.trans hcongr).trans heqIdx⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares heqR,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares heqQ]
  congr 1
  ext i
  exact Rat.cast_pos

/-- Real scalar extension preserves the positive inertia index `sigPos` of any symmetric
`ℚ`-bilinear form on a finite-dimensional rational vector space. -/
theorem sigPos_baseChange_real {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm) :
    _root_.sigPos (B.baseChange ℝ).toQuadraticMap = _root_.sigPos B.toQuadraticMap :=
  sigPos_baseChange_real_of_finiteDimensional B hB

/-- Real scalar extension preserves the negative inertia index `sigNeg` of any symmetric
`ℚ`-bilinear form on a finite-dimensional rational vector space. -/
theorem sigNeg_baseChange_real {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm) :
    _root_.sigNeg (B.baseChange ℝ).toQuadraticMap = _root_.sigNeg B.toQuadraticMap := by
  have hneg : (-B).baseChange ℝ = -(B.baseChange ℝ) := by
    ext x y
    simp
  rw [← _root_.sigPos_neg, ← _root_.sigPos_neg,
    ← LinearMap.BilinMap.toQuadraticMap_neg, ← LinearMap.BilinMap.toQuadraticMap_neg, ← hneg]
  exact sigPos_baseChange_real_of_finiteDimensional (-B) hB.neg

end RealSignatureBaseChange

/-! ### 2. The root system `k3Roots` of the K3 lattice -/

/-- The **root system** $\Delta(\Lambda_{\mathrm{K3}}) := \{\delta \in \Lambda_{\mathrm{K3}} \mid
\delta^2 = -2\}$ of `(-2)`-vectors in the K3 lattice. -/
@[expose] def k3Roots : Set k3Lattice := {δ : k3Lattice | k3Lattice.integralForm δ δ = -2}

/-- Definitional unfolding of `k3Roots`. -/
theorem k3Roots_def : k3Roots = {δ : k3Lattice | k3Lattice.integralForm δ δ = -2} := rfl

@[simp, grind =] theorem mem_k3Roots_iff {δ : k3Lattice} :
    δ ∈ k3Roots ↔ k3Lattice.integralForm δ δ = -2 := Iff.rfl

/-- Membership in `k3Roots` coincides with `LinearMap.BilinForm.IsNodalRoot` for
`k3Lattice.integralForm`. -/
theorem mem_k3Roots_iff_isNodalRoot {δ : k3Lattice} :
    δ ∈ k3Roots ↔ k3Lattice.integralForm.IsNodalRoot δ := by
  simp [mem_k3Roots_iff, LinearMap.BilinForm.isNodalRoot_iff]

/-- `k3Roots` equals the set of nodal `(-2)`-roots of `k3Lattice.integralForm`. -/
theorem k3Roots_eq_setOf_isNodalRoot :
    k3Roots = {δ : k3Lattice | k3Lattice.integralForm.IsNodalRoot δ} := by
  ext δ
  exact mem_k3Roots_iff_isNodalRoot

/-- Symmetry of `k3Roots`: `-δ ∈ k3Roots ↔ δ ∈ k3Roots`. -/
theorem neg_mem_k3Roots_iff {δ : k3Lattice} : -δ ∈ k3Roots ↔ δ ∈ k3Roots := by
  simp [mem_k3Roots_iff]

/-- The zero vector is not a K3 root (`0 ∉ k3Roots`). -/
theorem zero_notMem_k3Roots : (0 : k3Lattice) ∉ k3Roots := by
  simp [mem_k3Roots_iff]

/-- Invariance of `k3Roots` under any self-isometry equivalence of `k3Lattice.integralForm`. -/
theorem isometryEquiv_mem_k3Roots_iff
    (f : k3Lattice.integralForm.IsometryEquiv k3Lattice.integralForm) {δ : k3Lattice} :
    f δ ∈ k3Roots ↔ δ ∈ k3Roots := by
  simp [mem_k3Roots_iff, f.map_app]

/-- Every self-isometry equivalence of `k3Lattice.integralForm` maps `k3Roots` onto `k3Roots`. -/
theorem image_isometryEquiv_k3Roots
    (f : k3Lattice.integralForm.IsometryEquiv k3Lattice.integralForm) :
    f '' k3Roots = k3Roots := by
  ext δ
  refine ⟨?_, fun hδ ↦ ⟨f.symm δ, ?_, f.apply_symm_apply δ⟩⟩
  · rintro ⟨α, hα, rfl⟩
    exact (isometryEquiv_mem_k3Roots_iff f).mpr hα
  · exact (isometryEquiv_mem_k3Roots_iff f).mp (by simpa using hδ)

/-- Invariance of `k3Roots` under any `IntegralLattice.Isometry k3Lattice k3Lattice`. -/
theorem isometry_mem_k3Roots_iff (f : Isometry k3Lattice k3Lattice) {δ : k3Lattice} :
    f.carrierEquiv δ ∈ k3Roots ↔ δ ∈ k3Roots := by
  simp [mem_k3Roots_iff, f.carrierEquiv_map_integralForm]

/-- The K3 lattice `k3Lattice` is countable. -/
instance instCountableK3Lattice : Countable k3Lattice := Subtype.countable

/-- The root set `k3Roots` is countable as a set. -/
theorem countable_k3Roots : k3Roots.Countable := Set.to_countable k3Roots

/-- The subtype `k3Roots` is countable. -/
instance instCountableK3Roots : Countable k3Roots := countable_k3Roots.to_subtype

private lemma integralForm_negE₈SimpleRoot_zero_self
    (hmem : typeE₈SimpleRoot 0 ∈ negativeTypeE₈RootLattice.carrier) :
    negativeTypeE₈RootLattice.integralForm ⟨typeE₈SimpleRoot 0, hmem⟩
      ⟨typeE₈SimpleRoot 0, hmem⟩ = -2 := by
  apply Int.cast_injective (α := ℚ)
  rw [negativeTypeE₈RootLattice.integralForm_cast, negativeTypeE₈RootLattice_form,
    LinearMap.neg_apply]
  change -typeE₈RootLattice.form (typeE₈SimpleRoot 0) (typeE₈SimpleRoot 0) = (-2 : ℤ)
  rw [form_typeE₈SimpleRoot_typeE₈SimpleRoot]
  decide

/-- A canonical `(-2)`-root `r` in the first $E_8(-1)$ summand of `k3Lattice`. -/
@[expose] noncomputable def k3BaseRoot : k3Lattice :=
  orthogonalSumInr hyperbolicPlaneThree negativeE₈PairLattice
    (orthogonalSumInl negativeTypeE₈RootLattice negativeTypeE₈RootLattice
      ⟨typeE₈SimpleRoot 0, by
        rw [negativeTypeE₈RootLattice_def, neg_carrier]
        exact (mem_typeE₈RootLattice_carrier_iff _).mpr fun i ↦
          ⟨if i = 0 then 1 else 0, by simp [typeE₈SimpleRoot_apply]⟩⟩)

/-- A canonical isotropic vector `e ≠ 0` in the first $U$ summand of `k3Lattice`, orthogonal to
`k3BaseRoot`. -/
@[expose] noncomputable def k3BaseIsotropic : k3Lattice :=
  orthogonalSumInl hyperbolicPlaneThree negativeE₈PairLattice
    (orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPlaneBasis 0))

/-- `k3BaseRoot` belongs to `k3Roots`. -/
theorem k3BaseRoot_mem_k3Roots : k3BaseRoot ∈ k3Roots := by
  rw [mem_k3Roots_iff]
  refine (integralForm_orthogonalSum hyperbolicPlaneThree negativeE₈PairLattice
    k3BaseRoot k3BaseRoot).trans ?_
  have hfst : orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice k3BaseRoot = 0 :=
    orthogonalSumFst_inr hyperbolicPlaneThree negativeE₈PairLattice _
  let rE₈ : negativeTypeE₈RootLattice := ⟨typeE₈SimpleRoot 0, by
    rw [negativeTypeE₈RootLattice_def, neg_carrier]
    exact (mem_typeE₈RootLattice_carrier_iff _).mpr fun i ↦
      ⟨if i = 0 then 1 else 0, by simp [typeE₈SimpleRoot_apply]⟩⟩
  have hsnd : orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice k3BaseRoot =
      orthogonalSumInl negativeTypeE₈RootLattice negativeTypeE₈RootLattice rE₈ :=
    orthogonalSumSnd_inr hyperbolicPlaneThree negativeE₈PairLattice _
  rw [hfst, hsnd]
  simp only [map_zero, zero_add]
  refine (integralForm_orthogonalSum negativeTypeE₈RootLattice negativeTypeE₈RootLattice
    _ _).trans ?_
  rw [orthogonalSumFst_inl, orthogonalSumSnd_inl]
  simp only [map_zero, add_zero]
  exact integralForm_negE₈SimpleRoot_zero_self rE₈.2

/-- `k3BaseIsotropic` is isotropic (`B(e, e) = 0`). -/
@[simp, grind =] theorem integralForm_k3BaseIsotropic_self :
    k3Lattice.integralForm k3BaseIsotropic k3BaseIsotropic = 0 := by
  refine (integralForm_orthogonalSum hyperbolicPlaneThree negativeE₈PairLattice
    k3BaseIsotropic k3BaseIsotropic).trans ?_
  have hfst : orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice k3BaseIsotropic =
      orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPlaneBasis 0) :=
    orthogonalSumFst_inl hyperbolicPlaneThree negativeE₈PairLattice _
  have hsnd : orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice k3BaseIsotropic = 0 :=
    orthogonalSumSnd_inl hyperbolicPlaneThree negativeE₈PairLattice _
  rw [hfst, hsnd]
  simp only [map_zero, add_zero]
  refine (integralForm_orthogonalSum hyperbolicPlane hyperbolicPlaneTwo _ _).trans ?_
  rw [orthogonalSumFst_inl, orthogonalSumSnd_inl]
  simp only [map_zero, add_zero]
  rw [← hyperbolicPlane.gramMatrix_apply hyperbolicPlaneBasis, gramMatrix_hyperbolicPlaneBasis]
  decide

/-- `k3BaseRoot` and `k3BaseIsotropic` are orthogonal. -/
@[simp, grind =] theorem integralForm_k3BaseRoot_k3BaseIsotropic :
    k3Lattice.integralForm k3BaseRoot k3BaseIsotropic = 0 := by
  refine (integralForm_orthogonalSum hyperbolicPlaneThree negativeE₈PairLattice
    k3BaseRoot k3BaseIsotropic).trans ?_
  have hfst : orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice k3BaseRoot = 0 :=
    orthogonalSumFst_inr hyperbolicPlaneThree negativeE₈PairLattice _
  have hsnd : orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice k3BaseIsotropic = 0 :=
    orthogonalSumSnd_inl hyperbolicPlaneThree negativeE₈PairLattice _
  rw [hfst, hsnd]
  simp only [map_zero, LinearMap.zero_apply, add_zero]

/-- `k3BaseIsotropic` is nonzero. -/
theorem k3BaseIsotropic_ne_zero : k3BaseIsotropic ≠ 0 := by
  intro h
  have h1 : orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice k3BaseIsotropic = 0 :=
    (congrArg (orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice) h).trans (map_zero _)
  have h1' : orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice k3BaseIsotropic =
      orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPlaneBasis 0) :=
    orthogonalSumFst_inl hyperbolicPlaneThree negativeE₈PairLattice _
  have h1z : (orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo
      (hyperbolicPlaneBasis 0) : hyperbolicPlaneThree) = 0 := h1'.symm.trans h1
  have h2 : orthogonalSumFst hyperbolicPlane hyperbolicPlaneTwo
      (orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPlaneBasis 0)) = 0 :=
    (congrArg (orthogonalSumFst hyperbolicPlane hyperbolicPlaneTwo) h1z).trans (map_zero _)
  rw [orthogonalSumFst_inl] at h2
  exact hyperbolicPlaneBasis.ne_zero 0 h2

/-- Infinite family `n ↦ r + n • e` of distinct `(-2)`-roots in `k3Lattice`. -/
@[expose] noncomputable def k3RootSeq (n : ℤ) : k3Lattice := k3BaseRoot + n • k3BaseIsotropic

/-- Definitional unfolding of `k3RootSeq`. -/
theorem k3RootSeq_def (n : ℤ) : k3RootSeq n = k3BaseRoot + n • k3BaseIsotropic := rfl

/-- Every vector `k3RootSeq n` belongs to `k3Roots`. -/
theorem k3RootSeq_mem_k3Roots (n : ℤ) : k3RootSeq n ∈ k3Roots := by
  rw [mem_k3Roots_iff, k3RootSeq_def]
  have hsym : k3Lattice.integralForm k3BaseIsotropic k3BaseRoot = 0 :=
    (k3Lattice.isSymm_integralForm.eq _ _).trans integralForm_k3BaseRoot_k3BaseIsotropic
  have hr : k3Lattice.integralForm k3BaseRoot k3BaseRoot = -2 := k3BaseRoot_mem_k3Roots
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hr, integralForm_k3BaseRoot_k3BaseIsotropic, hsym, integralForm_k3BaseIsotropic_self,
    mul_zero, add_zero]

/-- The map `n ↦ k3RootSeq n` is injective on `ℤ`. -/
theorem k3RootSeq_injective : Function.Injective k3RootSeq := by
  intro m n hmn
  have hdiff : (m - n) • k3BaseIsotropic = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel hmn
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right k3BaseIsotropic_ne_zero)

/-- The root system `k3Roots` is infinite as a set. -/
theorem infinite_k3Roots : k3Roots.Infinite :=
  Set.infinite_of_injective_forall_mem k3RootSeq_injective k3RootSeq_mem_k3Roots

/-- The subtype `k3Roots` is infinite. -/
instance instInfiniteK3Roots : Infinite k3Roots := infinite_k3Roots.to_subtype

/-! ### 3. Realification `k3RealSpace`, signature `(3, 19)`, and root polarization -/

/-- The **realification** $V_{\mathrm{K3}} := \mathbb{R} \otimes_{\mathbb{Z}} \Lambda_{\mathrm{K3}}$
of the K3 lattice. -/
abbrev k3RealSpace : Type := TensorProduct ℤ ℝ k3Lattice

/-- The symmetric `ℝ`-bilinear intersection form on `k3RealSpace` obtained by scalar extension
of `k3Lattice.integralForm`. -/
@[expose] noncomputable def k3RealForm : LinearMap.BilinForm ℝ k3RealSpace :=
  k3Lattice.integralForm.baseChange ℝ

/-- Definitional unfolding of `k3RealForm`. -/
theorem k3RealForm_def : k3RealForm = k3Lattice.integralForm.baseChange ℝ := rfl

@[simp, grind =] theorem k3RealForm_tmul (a b : ℝ) (x y : k3Lattice) :
    k3RealForm (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] y) =
      (a * b) * (k3Lattice.integralForm x y : ℝ) := by
  simp [k3RealForm_def, Algebra.smul_def, mul_comm]

/-- The realified K3 pairing `k3RealForm` is symmetric. -/
theorem isSymm_k3RealForm : k3RealForm.IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℝ
      (LinearMap.BilinForm.isSymm_iff.mp k3Lattice.isSymm_integralForm))

/-- The `ℤ`-rank `22` basis of `k3Lattice` indexed by `Fin 22`. -/
@[expose] noncomputable def k3LatticeBasis : Basis (Fin 22) ℤ k3Lattice :=
  (Module.Free.chooseBasis ℤ k3Lattice).reindex <|
    Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_k3Lattice])

/-- The realified basis `k3RealBasis : Basis (Fin 22) ℝ k3RealSpace` obtained by scalar extension
of `k3LatticeBasis`. -/
@[expose] noncomputable def k3RealBasis : Basis (Fin 22) ℝ k3RealSpace :=
  k3LatticeBasis.baseChange ℝ

/-- The `ℝ`-dimension of `k3RealSpace` is `22`. -/
@[grind =] theorem finrank_k3RealSpace : Module.finrank ℝ k3RealSpace = 22 := by
  rw [Module.finrank_eq_card_basis k3RealBasis, Fintype.card_fin]

/-- The realified K3 pairing `k3RealForm` is nondegenerate. -/
theorem nondegenerate_k3RealForm : k3RealForm.Nondegenerate := by
  rw [k3RealForm_def, LinearMap.BilinForm.nondegenerate_baseChange_iff _ k3LatticeBasis]
  exact (nondegenerate_integralForm_iff k3Lattice).mpr k3Lattice.form_nondegenerate

private noncomputable def k3RatToRealIsometry :
    (k3Lattice.form.baseChange ℝ).IsometryEquiv k3RealForm where
  toLinearEquiv :=
    (k3Lattice.rationalizationIsometry.baseChange ℝ).toLinearEquiv.symm.trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ k3Lattice)
  map_app' x y := by
    let eRat := (k3Lattice.rationalizationIsometry.baseChange ℝ).toLinearEquiv
    let eCancel := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ k3Lattice
    change k3RealForm (eCancel (eRat.symm x)) (eCancel (eRat.symm y)) =
      k3Lattice.form.baseChange ℝ x y
    have h1 : ∀ u v : ℝ ⊗[ℚ] (ℚ ⊗[ℤ] k3Lattice),
        k3RealForm (eCancel u) (eCancel v) =
          (k3Lattice.integralForm.baseChange ℚ).baseChange ℝ u v := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
      | tmul a u =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
        | tmul b v =>
          induction u using TensorProduct.inductionOn with
          | add p₁ p₂ hp₁ hp₂ =>
            simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hp₁, hp₂]
          | tmul q₁ z₁ =>
            induction v using TensorProduct.inductionOn with
            | add r₁ r₂ hr₁ hr₂ =>
              simp only [TensorProduct.tmul_add, map_add, hr₁, hr₂]
            | tmul q₂ z₂ =>
              simp only [eCancel, AlgebraTensorModule.cancelBaseChange_tmul, k3RealForm_tmul,
                LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, map_mul, eq_ratCast,
                eq_intCast, Rat.cast_intCast]
              ring
    rw [h1]
    exact (k3Lattice.rationalizationIsometry.baseChange ℝ).symm.map_app y x

private lemma k3RatToReal_equivalent_quadraticMap :
    (k3Lattice.form.baseChange ℝ).toQuadraticMap.Equivalent k3RealForm.toQuadraticMap :=
  ⟨{ toLinearEquiv := k3RatToRealIsometry.toLinearEquiv
     map_app' := fun x ↦ by simp [k3RatToRealIsometry.map_app x x] }⟩

/-- The positive inertia index of `k3RealForm` is `3`. -/
@[simp, grind =] theorem sigPos_k3RealForm :
    _root_.sigPos k3RealForm.toQuadraticMap = 3 := by
  rw [← k3RatToReal_equivalent_quadraticMap.sigPos_eq, sigPos_baseChange_real _ k3Lattice.isSymm]
  exact sigPos_k3Lattice

/-- The negative inertia index of `k3RealForm` is `19`. -/
@[simp, grind =] theorem sigNeg_k3RealForm :
    _root_.sigNeg k3RealForm.toQuadraticMap = 19 := by
  rw [← k3RatToReal_equivalent_quadraticMap.sigNeg_eq, sigNeg_baseChange_real _ k3Lattice.isSymm]
  exact sigNeg_k3Lattice

/-- The signature `(n₊, n₀, n₋)` of `k3RealForm` is `(3, 0, 19)`. -/
theorem signature_k3RealForm :
    (_root_.sigPos k3RealForm.toQuadraticMap,
      Module.finrank ℝ k3RealForm.toQuadraticMap.radical,
      _root_.sigNeg k3RealForm.toQuadraticMap) = (3, 0, 19) := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := k3RealForm.toQuadraticMap)
  rw [sigPos_k3RealForm, sigNeg_k3RealForm, finrank_k3RealSpace] at hsum
  have hrad : Module.finrank ℝ k3RealForm.toQuadraticMap.radical = 0 := by omega
  rw [sigPos_k3RealForm, sigNeg_k3RealForm, hrad]

/-- The canonical `ℤ`-to-`ℝ` embedding `k3Lattice →+ k3RealSpace` sending
`x ↦ 1 ⊗ₜ x`. -/
@[expose] noncomputable def k3ToReal : k3Lattice →+ k3RealSpace :=
  (TensorProduct.mk ℤ ℝ k3Lattice 1).toAddMonoidHom

/-- Definitional unfolding of `k3ToReal`. -/
theorem k3ToReal_def : k3ToReal = (TensorProduct.mk ℤ ℝ k3Lattice 1).toAddMonoidHom := rfl

@[simp, grind =] theorem k3ToReal_apply (x : k3Lattice) :
    k3ToReal x = (1 : ℝ) ⊗ₜ[ℤ] x := rfl

/-- The canonical embedding `k3ToReal : k3Lattice →+ k3RealSpace` is injective. -/
theorem k3ToReal_injective : Function.Injective k3ToReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply k3LatticeBasis.repr.injective
  ext i
  have hrepr : k3RealBasis.repr (k3ToReal x) i = (k3LatticeBasis.repr x i : ℝ) := by
    rw [k3ToReal_apply, k3RealBasis, Basis.baseChange_repr_tmul]
    simp
  rw [hx, map_zero, Finsupp.zero_apply] at hrepr
  rw [map_zero, Finsupp.zero_apply]
  exact Int.cast_eq_zero.mp hrepr.symm

/-- `k3RealForm` restricts along `k3ToReal` to `k3Lattice.integralForm`. -/
@[grind =] theorem k3RealForm_k3ToReal (x y : k3Lattice) :
    k3RealForm (k3ToReal x) (k3ToReal y) = (k3Lattice.integralForm x y : ℝ) := by
  simp [k3ToReal_apply]

/-- The **positive root half-system** $\Delta^+(v) := \{\delta \in \Delta(\Lambda_{\mathrm{K3}})
\mid \langle v, \delta \rangle > 0\}$ cut out by `v : k3RealSpace`. -/
@[expose] def k3PosRoots (v : k3RealSpace) : Set k3Lattice :=
  {δ ∈ k3Roots | 0 < k3RealForm v (k3ToReal δ)}

/-- The **negative root half-system** $\Delta^-(v) := \{\delta \in \Delta(\Lambda_{\mathrm{K3}})
\mid \langle v, \delta \rangle < 0\}$ cut out by `v : k3RealSpace`. -/
@[expose] def k3NegRoots (v : k3RealSpace) : Set k3Lattice :=
  {δ ∈ k3Roots | k3RealForm v (k3ToReal δ) < 0}

/-- Definitional unfolding of `k3PosRoots`. -/
theorem k3PosRoots_def (v : k3RealSpace) :
    k3PosRoots v = {δ ∈ k3Roots | 0 < k3RealForm v (k3ToReal δ)} := rfl

/-- Definitional unfolding of `k3NegRoots`. -/
theorem k3NegRoots_def (v : k3RealSpace) :
    k3NegRoots v = {δ ∈ k3Roots | k3RealForm v (k3ToReal δ) < 0} := rfl

@[simp, grind =] theorem mem_k3PosRoots_iff {v : k3RealSpace} {δ : k3Lattice} :
    δ ∈ k3PosRoots v ↔ δ ∈ k3Roots ∧ 0 < k3RealForm v (k3ToReal δ) := Iff.rfl

@[simp, grind =] theorem mem_k3NegRoots_iff {v : k3RealSpace} {δ : k3Lattice} :
    δ ∈ k3NegRoots v ↔ δ ∈ k3Roots ∧ k3RealForm v (k3ToReal δ) < 0 := Iff.rfl

/-- Negation swaps `k3PosRoots v` and `k3NegRoots v`. -/
theorem neg_mem_k3PosRoots_iff {v : k3RealSpace} {δ : k3Lattice} :
    -δ ∈ k3PosRoots v ↔ δ ∈ k3NegRoots v := by
  simp [mem_k3PosRoots_iff, mem_k3NegRoots_iff, map_neg]

/-- Negation swaps `k3NegRoots v` and `k3PosRoots v`. -/
theorem neg_mem_k3NegRoots_iff {v : k3RealSpace} {δ : k3Lattice} :
    -δ ∈ k3NegRoots v ↔ δ ∈ k3PosRoots v := by
  simp [mem_k3PosRoots_iff, mem_k3NegRoots_iff, map_neg]

/-- `δ ∈ k3PosRoots v` if and only if `-δ ∈ k3NegRoots v`. -/
theorem mem_k3PosRoots_iff_neg_mem_k3NegRoots {v : k3RealSpace} {δ : k3Lattice} :
    δ ∈ k3PosRoots v ↔ -δ ∈ k3NegRoots v :=
  neg_mem_k3NegRoots_iff.symm

/-- For every `v : k3RealSpace`, `k3PosRoots v` and `k3NegRoots v` are disjoint. -/
theorem disjoint_k3PosRoots_k3NegRoots (v : k3RealSpace) :
    Disjoint (k3PosRoots v) (k3NegRoots v) := by
  rw [Set.disjoint_left]
  intro δ hpos hneg
  exact not_lt_of_gt hpos.2 hneg.2

/-- Every element of `k3PosRoots v ∪ k3NegRoots v` lies in `k3Roots`. -/
theorem k3PosRoots_union_k3NegRoots_subset (v : k3RealSpace) :
    k3PosRoots v ∪ k3NegRoots v ⊆ k3Roots := by
  rintro δ (h | h) <;> exact h.1

/-- Canonical `ℝ`-linear isomorphism `k3RealSpace ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 22)` induced
by `k3RealBasis`, equipping `k3RealSpace` with the standard Euclidean norm. -/
@[expose] noncomputable def k3RealToEuclidean : k3RealSpace ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 22) :=
  k3RealBasis.equivFun.trans (EuclideanSpace.equiv (Fin 22) ℝ).symm.toLinearEquiv

/-- Definitional unfolding of `k3RealToEuclidean`. -/
theorem k3RealToEuclidean_def :
    k3RealToEuclidean =
      k3RealBasis.equivFun.trans (EuclideanSpace.equiv (Fin 22) ℝ).symm.toLinearEquiv := rfl

@[simp, grind =] theorem k3RealToEuclidean_apply (v : k3RealSpace) (i : Fin 22) :
    k3RealToEuclidean v i = k3RealBasis.repr v i := rfl

/-- Canonical `ℤ`-linear embedding `k3Lattice →+ EuclideanSpace ℝ (Fin 22)` via `k3ToReal` and
`k3RealToEuclidean`. -/
@[expose] noncomputable def k3ToEuclidean : k3Lattice →+ EuclideanSpace ℝ (Fin 22) :=
  k3RealToEuclidean.toAddEquiv.toAddMonoidHom.comp k3ToReal

/-- Definitional unfolding of `k3ToEuclidean`. -/
theorem k3ToEuclidean_def :
    k3ToEuclidean = k3RealToEuclidean.toAddEquiv.toAddMonoidHom.comp k3ToReal := rfl

@[simp, grind =] theorem k3ToEuclidean_apply (x : k3Lattice) :
    k3ToEuclidean x = k3RealToEuclidean (k3ToReal x) := rfl

/-- `k3ToEuclidean` is injective. -/
theorem k3ToEuclidean_injective : Function.Injective k3ToEuclidean :=
  k3RealToEuclidean.injective.comp k3ToReal_injective

/-- **Generic hyperplane avoidance in `k3RealSpace`.** There exists a real vector `v : k3RealSpace`
lying off every root hyperplane $\delta^\perp$ ($\forall \delta \in \Delta(\Lambda_{\mathrm{K3}}),\,
\langle v, \delta \rangle \neq 0$). -/
theorem exists_generic_k3RealSpace :
    ∃ v : k3RealSpace, ∀ δ ∈ k3Roots, k3RealForm v (k3ToReal δ) ≠ 0 := by
  let f : k3Roots → (EuclideanSpace ℝ (Fin 22) →ₗ[ℝ] ℝ) :=
    fun δ ↦ (k3RealForm.flip (k3ToReal δ.1)).comp k3RealToEuclidean.symm.toLinearMap
  have hf : ∀ δ : k3Roots, f δ ≠ 0 := by
    intro δ h0
    have hev := DFunLike.congr_fun h0 (k3RealToEuclidean (k3ToReal δ.1))
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.BilinForm.flip_apply,
      k3RealForm_k3ToReal, LinearMap.zero_apply] at hev
    have hneg : (k3Lattice.integralForm δ.1 δ.1 : ℝ) = -2 := by
      have hδ : k3Lattice.integralForm δ.1 δ.1 = -2 := δ.2
      exact_mod_cast hδ
    linarith
  obtain ⟨w, hw⟩ := exists_forall_ne_zero_of_countable f hf
  refine ⟨k3RealToEuclidean.symm w, fun δ hδ ↦ ?_⟩
  simpa [f] using hw ⟨δ, hδ⟩

/-- For any generic vector `v : k3RealSpace`, `k3Roots` partitions as
`k3PosRoots v ∪ k3NegRoots v`. -/
theorem k3Roots_eq_k3PosRoots_union_k3NegRoots {v : k3RealSpace}
    (hv : ∀ δ ∈ k3Roots, k3RealForm v (k3ToReal δ) ≠ 0) :
    k3Roots = k3PosRoots v ∪ k3NegRoots v := by
  refine Set.Subset.antisymm (fun δ hδ ↦ ?_) (k3PosRoots_union_k3NegRoots_subset v)
  rcases lt_or_gt_of_ne (hv δ hδ) with hlt | hgt
  · exact Or.inr ⟨hδ, hlt⟩
  · exact Or.inl ⟨hδ, hgt⟩

/-- For any vector `v : k3RealSpace`, `k3PosRoots v` is countable as a set. -/
theorem countable_k3PosRoots (v : k3RealSpace) : (k3PosRoots v).Countable :=
  countable_k3Roots.mono (fun _ h ↦ h.1)

/-- For any vector `v : k3RealSpace`, `k3NegRoots v` is countable as a set. -/
theorem countable_k3NegRoots (v : k3RealSpace) : (k3NegRoots v).Countable :=
  countable_k3Roots.mono (fun _ h ↦ h.1)

/-- For any generic vector `v : k3RealSpace`, the positive root half-system `k3PosRoots v` is
infinite. -/
theorem infinite_k3PosRoots {v : k3RealSpace}
    (hv : ∀ δ ∈ k3Roots, k3RealForm v (k3ToReal δ) ≠ 0) :
    (k3PosRoots v).Infinite := by
  have hunion : (k3PosRoots v ∪ k3NegRoots v).Infinite := by
    rw [← k3Roots_eq_k3PosRoots_union_k3NegRoots hv]
    exact infinite_k3Roots
  rcases Set.infinite_union.mp hunion with hpos | hneg
  · exact hpos
  · have himg : Neg.neg '' k3NegRoots v ⊆ k3PosRoots v := by
      rintro _ ⟨δ, hδ, rfl⟩
      exact neg_mem_k3PosRoots_iff.mpr hδ
    exact (hneg.image neg_injective.injOn).mono himg

/-- For any generic vector `v : k3RealSpace`, the negative root half-system `k3NegRoots v` is
infinite. -/
theorem infinite_k3NegRoots {v : k3RealSpace}
    (hv : ∀ δ ∈ k3Roots, k3RealForm v (k3ToReal δ) ≠ 0) :
    (k3NegRoots v).Infinite := by
  have himg : Neg.neg '' k3PosRoots v ⊆ k3NegRoots v := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact neg_mem_k3NegRoots_iff.mpr hδ
  exact ((infinite_k3PosRoots hv).image neg_injective.injOn).mono himg

/-! ### 4. K3 virtual dimension, characteristic vectors, parity, and finite balls -/

/-- Because `k3Lattice` is even, `2 • u` (`(2 : ℤ) • u`) is a characteristic vector of
`k3Lattice`. -/
theorem isCharacteristicVector_two_smul_k3Lattice (u : k3Lattice) :
    k3Lattice.IsCharacteristicVector ((2 : ℤ) • u) := by
  have h0 : k3Lattice.IsCharacteristicVector 0 :=
    (k3Lattice.isEven_iff_isCharacteristicVector_zero).mp isEven_k3Lattice
  simpa using h0.add_two_smul u

/-- Explicit congruence form of characteristicity: for all `u y : k3Lattice`,
$\langle 2 u, y \rangle \equiv \langle y, y \rangle \pmod{2}$. -/
theorem integralForm_two_smul_modEq_k3Lattice (u y : k3Lattice) :
    k3Lattice.integralForm ((2 : ℤ) • u) y ≡ k3Lattice.integralForm y y [ZMOD 2] := by
  simpa only [IntegralLattice.integralNorm_apply] using
    (k3Lattice.isCharacteristicVector_iff ((2 : ℤ) • u)).mp
      (isCharacteristicVector_two_smul_k3Lattice u) y

/-- The **K3 Seiberg–Witten virtual dimension**
$\dim_{\mathrm{vir}}(u) := \frac{\langle 2u, 2u \rangle - \sigma(\Lambda_{\mathrm{K3}})}{4}
- 1 - b_2^+ + b_1$ for `u : k3Lattice` (with $\sigma = -16$, $b_2^+ = 3$, $b_1 = 0$). -/
@[expose] noncomputable def k3VirtualDim (u : k3Lattice) : ℤ :=
  ((k3Lattice.integralForm ((2 : ℤ) • u) ((2 : ℤ) • u) -
    ((k3Lattice.sigPos : ℤ) - k3Lattice.sigNeg)) / 4) - 1 - 3 + 0

/-- Definitional unfolding of `k3VirtualDim`. -/
theorem k3VirtualDim_def (u : k3Lattice) :
    k3VirtualDim u =
      ((k3Lattice.integralForm ((2 : ℤ) • u) ((2 : ℤ) • u) -
        ((k3Lattice.sigPos : ℤ) - k3Lattice.sigNeg)) / 4) - 1 - 3 + 0 := rfl

/-- Exact simplification of the K3 virtual dimension: `k3VirtualDim u = B(u, u)`. -/
@[simp, grind =] theorem k3VirtualDim_eq (u : k3Lattice) :
    k3VirtualDim u = k3Lattice.integralForm u u := by
  rw [k3VirtualDim_def, hirzebruchSignature_k3Lattice, two_smul]
  simp only [map_add, LinearMap.add_apply]
  omega

/-- Every K3 `(-2)`-root `δ ∈ k3Roots` has virtual dimension `-2` (corresponding to `n = 1` in
`dim_vir = -2n`). -/
theorem k3VirtualDim_of_mem_k3Roots {δ : k3Lattice} (hδ : δ ∈ k3Roots) :
    k3VirtualDim δ = -2 := by
  rw [k3VirtualDim_eq, mem_k3Roots_iff.mp hδ]

/-- The Seiberg–Witten orientation parity exponent
$(b_2^+(\mathrm{K3}) - b_1(\mathrm{K3}) - 1) / 2 = (3 - 0 - 1) / 2$ of a K3 surface. -/
@[expose] noncomputable def k3SWParityExponent : ℤ := ((k3Lattice.sigPos : ℤ) - 0 - 1) / 2

/-- For a K3 surface ($b_2^+ = 3$, $b_1 = 0$), the parity exponent equals `1`. -/
@[simp, grind =] theorem k3SWParityExponent_eq_one : k3SWParityExponent = 1 := by
  rw [k3SWParityExponent, sigPos_k3Lattice]
  decide

/-- The K3 Seiberg–Witten parity sign $(-1)^{(b_2^+ - b_1 - 1)/2}$ equals `-1`. -/
@[grind =] theorem neg_one_pow_k3SWParityExponent :
    (-1 : ℤ) ^ k3SWParityExponent.toNat = -1 := by
  rw [k3SWParityExponent_eq_one]
  norm_num

/-- **Discrete lattice ball finiteness** for any `ℝ`-linear equivalence
`e : k3RealSpace ≃ₗ[ℝ] V` into a finite-dimensional real normed space `V`:
for every `R : ℝ`, the norm ball `{u : k3Lattice | ‖e (k3ToReal u)‖ ≤ R}` is finite. -/
theorem finite_k3Lattice_norm_le_of_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (e : k3RealSpace ≃ₗ[ℝ] V) (R : ℝ) :
    {u : k3Lattice | ‖e (k3ToReal u)‖ ≤ R}.Finite := by
  let b : Basis (Fin 22) ℝ V := k3RealBasis.map e
  have hmem : ∀ u : k3Lattice, e (k3ToReal u) ∈ Submodule.span ℤ (Set.range b) := by
    intro u
    rw [b.mem_span_iff_repr_mem ℤ]
    intro i
    have hrepr : b.repr (e (k3ToReal u)) i = (k3LatticeBasis.repr u i : ℝ) := by
      simp [b, Basis.map_repr, k3ToReal_apply, k3RealBasis]
    exact ⟨k3LatticeBasis.repr u i, hrepr.symm⟩
  have hinj : Function.Injective (fun u : k3Lattice ↦
      (⟨e (k3ToReal u), hmem u⟩ : Submodule.span ℤ (Set.range b))) := by
    intro u v huv
    exact k3ToReal_injective (e.injective (congrArg Subtype.val huv))
  refine (finite_zspan_norm_le b R).preimage hinj.injOn |>.subset ?_
  intro u hu
  exact hu

/-- **Discrete lattice ball finiteness** in the canonical Euclidean norm on `k3RealSpace`: for
every `R : ℝ`, `{u : k3Lattice | ‖k3RealToEuclidean (k3ToReal u)‖ ≤ R}` is finite. -/
theorem finite_k3Lattice_norm_le (R : ℝ) :
    {u : k3Lattice | ‖k3RealToEuclidean (k3ToReal u)‖ ≤ R}.Finite :=
  finite_k3Lattice_norm_le_of_equiv k3RealToEuclidean R

/-- Only finitely many K3 roots lie inside any Euclidean norm ball of radius `R`. -/
theorem finite_k3Roots_norm_le (R : ℝ) :
    {δ : k3Roots | ‖k3RealToEuclidean (k3ToReal δ.1)‖ ≤ R}.Finite :=
  (finite_k3Lattice_norm_le R).preimage Subtype.coe_injective.injOn

/-! ### 5. `[Nontrivial]` positive and negative witnesses -/

/-- First concrete `(-2)`-root witness in `k3Lattice`. -/
@[expose] noncomputable def k3RootWitness₀ : k3Lattice := k3RootSeq 0

/-- Second concrete `(-2)`-root witness in `k3Lattice`, distinct from `k3RootWitness₀`. -/
@[expose] noncomputable def k3RootWitness₁ : k3Lattice := k3RootSeq 1

/-- `k3RootWitness₀` and `k3RootWitness₁` are distinct elements of `k3Roots`, while `0` and
`(2 : ℤ) • k3RootWitness₀` do not belong to `k3Roots`. -/
theorem k3Roots_nontrivial_witnesses :
    k3RootWitness₀ ∈ k3Roots ∧ k3RootWitness₁ ∈ k3Roots ∧
      k3RootWitness₀ ≠ k3RootWitness₁ ∧
      (0 : k3Lattice) ∉ k3Roots ∧ (2 : ℤ) • k3RootWitness₀ ∉ k3Roots := by
  refine ⟨k3RootSeq_mem_k3Roots 0, k3RootSeq_mem_k3Roots 1,
    fun h ↦ absurd (k3RootSeq_injective h) (by decide), zero_notMem_k3Roots, ?_⟩
  rw [mem_k3Roots_iff, two_smul]
  simp only [map_add, LinearMap.add_apply]
  have h0 : k3Lattice.integralForm k3RootWitness₀ k3RootWitness₀ = -2 :=
    k3RootSeq_mem_k3Roots 0
  omega

/-- Concrete non-vacuity witness for generic root polarization: there exists `v : k3RealSpace`
avoiding every root hyperplane such that both `k3PosRoots v` and `k3NegRoots v` are nonempty. -/
theorem exists_generic_k3PosRoots_nonempty_and_k3NegRoots_nonempty :
    ∃ v : k3RealSpace, (∀ δ ∈ k3Roots, k3RealForm v (k3ToReal δ) ≠ 0) ∧
      (k3PosRoots v).Nonempty ∧ (k3NegRoots v).Nonempty := by
  obtain ⟨v, hv⟩ := exists_generic_k3RealSpace
  refine ⟨v, hv, ?_, ?_⟩
  · obtain ⟨δ, hδ⟩ := (infinite_k3PosRoots hv).nonempty
    exact ⟨δ, hδ⟩
  · obtain ⟨δ, hδ⟩ := (infinite_k3NegRoots hv).nonempty
    exact ⟨δ, hδ⟩

end AlgebraicGeometry
