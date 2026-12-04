module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1.InfiniteUnits
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Units

/-!
# The Regulator Homomorphism, Unit Lattice, and Fundamental Parallelotope

For a number field `K`, the global units `(𝓞 K)ˣ` embed diagonally into the norm-one infinite
idele group `infiniteNormOne K` via `unitToInfiniteNormOne K`. Composing with the archimedean
logarithm homomorphism `logMapNormOne K` yields the regulator homomorphism
`regulatorHom K : Additive (𝓞 K)ˣ →+ logHyperplane K`, sending a unit `u` to the trace-zero
vector `(v.mult * Real.log (v (u : K)))_v`.

Dropping Mathlib's distinguished infinite place `w₀` defines a continuous `ℝ`-linear isomorphism
`logHyperplaneEquivLogSpace K : logHyperplane K ≃L[ℝ] dirichletUnitTheorem.logSpace K` that
intertwines `regulatorHom K` with `NumberField.Units.logEmbedding K` and maps `regSubmodule K`
onto `NumberField.Units.unitLattice K`. From Dirichlet's unit theorem and cocompactness of the
unit lattice, we establish that `regSubmodule K` is a discrete cocompact full `ℤ`-lattice in
`logHyperplane K`, that `ker (regulatorHom K)` is the finite cyclic torsion subgroup
`NumberField.Units.torsion K` of order `NumberField.Units.torsionOrder K`, and that
`Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)` is a free `ℤ`-module of rank `r₁ + r₂ - 1`.

For any `ℤ`-basis `b` of `Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)` — and in particular
for Mathlib's canonical basis `NumberField.Units.basisModTorsion K` lifted by
`NumberField.Units.fundSystem K` — the image `regRealBasisOf b` is an `ℝ`-basis of
`logHyperplane K` whose `ℤ`-span equals `regSubmodule K`. The associated fundamental parallelotope
`logParallelotopeOf b` is relatively compact with nonempty interior, tiles `logHyperplane K`
disjointly under translation by `regSubgroup K`, and is a measurable additive fundamental domain
for `regSubgroup K` in `logHyperplane K`.

## Main definitions

* `NumberField.AdelicAnalysis.unitToInfiniteAdele`,
  `NumberField.AdelicAnalysis.unitToInfiniteNormOne`: diagonal embeddings of `(𝓞 K)ˣ` into
  `(InfiniteAdeleRing K)ˣ` and `infiniteNormOne K`.
* `NumberField.AdelicAnalysis.regulatorHom`: the regulator homomorphism
  `Additive (𝓞 K)ˣ →+ logHyperplane K`.
* `NumberField.AdelicAnalysis.regSubmodule`, `NumberField.AdelicAnalysis.regSubgroup`: the image
  of `regulatorHom K` as a `ℤ`-submodule and additive subgroup of `logHyperplane K`.
* `NumberField.AdelicAnalysis.logHyperplaneEquivLogSpace`: continuous `ℝ`-linear isomorphism
  `logHyperplane K ≃L[ℝ] NumberField.Units.dirichletUnitTheorem.logSpace K`.
* `NumberField.AdelicAnalysis.regulatorQuotEquiv`: `ℤ`-linear equivalence
  `Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) ≃ₗ[ℤ] regSubmodule K`.
* `NumberField.AdelicAnalysis.regRealBasisOf`, `NumberField.AdelicAnalysis.regRealBasis`:
  `ℝ`-bases of `logHyperplane K` induced by a `ℤ`-basis of `(𝓞 K)ˣ ⧸ torsion K` and by
  `NumberField.Units.fundSystem K`.
* `NumberField.AdelicAnalysis.unitHypercube`: the half-open unit cube `[0, 1)^{rank K}`.
* `NumberField.AdelicAnalysis.logParallelotopeOf`,
  `NumberField.AdelicAnalysis.logParallelotope`: fundamental parallelotopes in `logHyperplane K`.

## Main results

* `NumberField.AdelicAnalysis.finrank_logHyperplane`,
  `NumberField.AdelicAnalysis.units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one`: the real
  dimension of `logHyperplane K` equals `r₁ + r₂ - 1`.
* `NumberField.AdelicAnalysis.instDiscreteTopologyRegSubmodule`,
  `NumberField.AdelicAnalysis.instIsZLatticeRegSubmodule`,
  `NumberField.AdelicAnalysis.instCompactSpaceQuotientRegSubgroup`: the regulator image is a
  discrete, closed, cocompact full `ℤ`-lattice in `logHyperplane K`.
* `NumberField.AdelicAnalysis.ker_regulatorHom`,
  `NumberField.AdelicAnalysis.finite_ker_regulatorHom`,
  `NumberField.AdelicAnalysis.isCyclic_ker_regulatorHom`,
  `NumberField.AdelicAnalysis.natCard_ker_regulatorHom`: the kernel of `regulatorHom K` is the
  finite cyclic group of roots of unity in `K`.
* `NumberField.AdelicAnalysis.units_fg`, `NumberField.AdelicAnalysis.unitsModTorsion_free`,
  `NumberField.AdelicAnalysis.unitsModTorsion_finite`,
  `NumberField.AdelicAnalysis.finrank_unitsModTorsion`: structure of `(𝓞 K)ˣ` and
  `(𝓞 K)ˣ ⧸ torsion K`.
* `NumberField.AdelicAnalysis.isCompact_closure_logParallelotope`,
  `NumberField.AdelicAnalysis.nonempty_interior_logParallelotope`,
  `NumberField.AdelicAnalysis.existsUnique_regSubgroup_add_mem_logParallelotope`,
  `NumberField.AdelicAnalysis.regSubgroup_add_logParallelotope`,
  `NumberField.AdelicAnalysis.disjoint_add_logParallelotope`,
  `NumberField.AdelicAnalysis.measurableSet_logParallelotope`,
  `NumberField.AdelicAnalysis.isAddFundamentalDomain_logParallelotope`: topological, tiling, and
  measure-theoretic properties of the fundamental parallelotope.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §7 and Chapter VI, §1.
-/

public section

noncomputable section

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem Set Topology

namespace NumberField.AdelicAnalysis

section UnitEmbedding

variable {K : Type*} [Field K]

variable (K) in
/-- Diagonal embedding of global units `(𝓞 K)ˣ` into the infinite idele group
`(InfiniteAdeleRing K)ˣ`. -/
def unitToInfiniteAdele : (𝓞 K)ˣ →* (InfiniteAdeleRing K)ˣ :=
  Units.map ((algebraMap K (InfiniteAdeleRing K)).comp (algebraMap (𝓞 K) K)).toMonoidHom

@[simp]
theorem coe_unitToInfiniteAdele_apply (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    ((unitToInfiniteAdele K u : InfiniteAdeleRing K) w) =
      algebraMap K w.Completion (u : K) := by
  change (algebraMap K (InfiniteAdeleRing K) (u : K)) w = _
  rw [InfiniteAdeleRing.algebraMap_apply, AbsoluteValue.Completion.algebraMap_def,
    WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]

theorem coe_infinitePlaceUnit_unitToInfiniteAdele (w : InfinitePlace K) (u : (𝓞 K)ˣ) :
    (infinitePlaceUnit w (unitToInfiniteAdele K u) : w.Completion) =
      algebraMap K w.Completion (u : K) := by
  rw [coe_infinitePlaceUnit, coe_unitToInfiniteAdele_apply]

theorem logMapFun_unitToInfiniteAdele (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    logMapFun K (unitToInfiniteAdele K u) v = v.mult * Real.log (v (u : K)) := by
  rw [logMapFun_apply, coe_infinitePlaceUnit_unitToInfiniteAdele,
    completionNormalizedAbsValue_algebraMap, Real.log_pow]

variable [NumberField K]

/-- Every global unit embeds into the norm-one subgroup of infinite ideles. -/
theorem unitToInfiniteAdele_mem_infiniteNormOne (u : (𝓞 K)ˣ) :
    unitToInfiniteAdele K u ∈ infiniteNormOne K :=
  logMapFun_mem_logHyperplane_iff.mp <| mem_logHyperplane_iff.mpr <| by
    simpa only [logMapFun_unitToInfiniteAdele] using NumberField.Units.sum_mult_mul_log u

variable (K) in
/-- Diagonal embedding of global units `(𝓞 K)ˣ` into the norm-one infinite idele group
`infiniteNormOne K`. -/
def unitToInfiniteNormOne : (𝓞 K)ˣ →* infiniteNormOne K :=
  (unitToInfiniteAdele K).codRestrict (infiniteNormOne K) unitToInfiniteAdele_mem_infiniteNormOne

@[simp]
theorem coe_unitToInfiniteNormOne (u : (𝓞 K)ˣ) :
    (unitToInfiniteNormOne K u : (InfiniteAdeleRing K)ˣ) = unitToInfiniteAdele K u :=
  (rfl)

/-- The diagonal embedding of `(𝓞 K)ˣ` into `(InfiniteAdeleRing K)ˣ` is injective. -/
theorem unitToInfiniteAdele_injective : Function.Injective (unitToInfiniteAdele K) := by
  intro u₁ u₂ h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw := congrArg (fun g : (InfiniteAdeleRing K)ˣ ↦ (infinitePlaceUnit w g : w.Completion)) h
  simp only [coe_infinitePlaceUnit_unitToInfiniteAdele] at hw
  exact NumberField.Units.coe_injective K ((algebraMap K w.Completion).injective hw)

/-- The diagonal embedding of `(𝓞 K)ˣ` into `infiniteNormOne K` is injective. -/
theorem unitToInfiniteNormOne_injective : Function.Injective (unitToInfiniteNormOne K) :=
  fun _ _ h ↦ unitToInfiniteAdele_injective (congrArg Subtype.val h)

end UnitEmbedding

section RegulatorHom

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The regulator homomorphism `Additive (𝓞 K)ˣ →+ logHyperplane K`, sending a global unit `u`
to the trace-zero vector `(v.mult * Real.log (v (u : K)))_v`. -/
def regulatorHom : Additive (𝓞 K)ˣ →+ logHyperplane K :=
  (logMapNormOne K).comp (MonoidHom.toAdditive (unitToInfiniteNormOne K))

@[simp]
theorem coe_regulatorHom_apply (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    (regulatorHom K (Additive.ofMul u) : InfinitePlace K → ℝ) v =
      v.mult * Real.log (v (u : K)) := by
  change (logMapNormOne K (MonoidHom.toAdditive (unitToInfiniteNormOne K) (Additive.ofMul u)) :
      InfinitePlace K → ℝ) v = _
  rw [logMapNormOne_apply, coe_logMapNormOneFun]
  change logMapFun K (unitToInfiniteNormOne K u : (InfiniteAdeleRing K)ˣ) v = _
  rw [coe_unitToInfiniteNormOne, logMapFun_unitToInfiniteAdele]

variable (K) in
/-- The regulator image of `(𝓞 K)ˣ` as a `ℤ`-submodule of `logHyperplane K`. -/
def regSubmodule : Submodule ℤ (logHyperplane K) :=
  (regulatorHom K).toIntLinearMap.range

variable (K) in
/-- The regulator image of `(𝓞 K)ˣ` as an additive subgroup of `logHyperplane K`. -/
def regSubgroup : AddSubgroup (logHyperplane K) :=
  (regulatorHom K).range

@[simp]
theorem mem_regSubgroup_iff {x : logHyperplane K} :
    x ∈ regSubgroup K ↔ ∃ u : (𝓞 K)ˣ, regulatorHom K (Additive.ofMul u) = x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.toMul, by simp⟩
  · rintro ⟨u, rfl⟩
    exact ⟨Additive.ofMul u, rfl⟩

@[simp]
theorem mem_regSubmodule_iff {x : logHyperplane K} :
    x ∈ regSubmodule K ↔ ∃ u : (𝓞 K)ˣ, regulatorHom K (Additive.ofMul u) = x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.toMul, by simp⟩
  · rintro ⟨u, rfl⟩
    exact ⟨Additive.ofMul u, rfl⟩

@[simp]
theorem toAddSubgroup_regSubmodule : (regSubmodule K).toAddSubgroup = regSubgroup K := by
  ext x
  simp

/-- Every value of `regulatorHom K` lies in `regSubgroup K`. -/
theorem regulatorHom_mem_regSubgroup (u : Additive (𝓞 K)ˣ) :
    regulatorHom K u ∈ regSubgroup K :=
  ⟨u, rfl⟩

/-- Every value of `regulatorHom K` lies in `regSubmodule K`. -/
theorem regulatorHom_mem_regSubmodule (u : Additive (𝓞 K)ˣ) :
    regulatorHom K u ∈ regSubmodule K :=
  ⟨u, rfl⟩

end RegulatorHom

section HyperplaneEquiv

variable {K : Type*} [Field K] [NumberField K]

private def logHyperplaneInvFun (y : logSpace K) : logHyperplane K :=
  let := Classical.decEq (InfinitePlace K)
  ⟨fun w ↦ if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩, by
    rw [mem_logHyperplane_iff, Fintype.sum_eq_add_sum_subtype_ne _ w₀]
    simp only [↓reduceDIte]
    have hsub :
        (∑ v : {w : InfinitePlace K // w ≠ w₀},
          if h : v.1 = w₀ then -∑ u, y u else y ⟨v.1, h⟩) = ∑ v, y v :=
      Finset.sum_congr rfl fun v _ ↦ by simp [v.2]
    rw [hsub, neg_add_cancel]⟩

private lemma continuous_logHyperplaneInvFun : Continuous (logHyperplaneInvFun (K := K)) := by
  let := Classical.decEq (InfinitePlace K)
  refine Continuous.subtype_mk (continuous_pi fun w ↦ ?_) _
  by_cases hw : w = w₀
  · have heq : (fun y : logSpace K ↦
        if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩) = fun y ↦ -∑ v, y v := by
      funext y
      simp [hw]
    change Continuous (fun y : logSpace K ↦ if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩)
    rw [heq]
    exact (continuous_finsetSum _ fun v _ ↦ continuous_apply v).neg
  · have heq : (fun y : logSpace K ↦
        if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩) = fun y ↦ y ⟨w, hw⟩ := by
      funext y
      simp [hw]
    change Continuous (fun y : logSpace K ↦ if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩)
    rw [heq]
    exact continuous_apply (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀})

variable (K) in
/-- Continuous `ℝ`-linear isomorphism `logHyperplane K ≃L[ℝ] logSpace K` obtained by dropping the
distinguished infinite place `w₀`, with inverse inserting `-∑_{v ≠ w₀} y v` at `w₀`. -/
def logHyperplaneEquivLogSpace : logHyperplane K ≃L[ℝ] logSpace K where
  toFun x w := (x : InfinitePlace K → ℝ) w.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := logHyperplaneInvFun
  left_inv x := by
    let := Classical.decEq (InfinitePlace K)
    ext w
    change (if h : w = w₀ then -∑ v : {v : InfinitePlace K // v ≠ w₀}, (x : InfinitePlace K → ℝ) v.1
      else (x : InfinitePlace K → ℝ) w) = (x : InfinitePlace K → ℝ) w
    split_ifs with hw
    · have hsum : ∑ v : InfinitePlace K, (x : InfinitePlace K → ℝ) v = 0 :=
        mem_logHyperplane_iff.mp x.2
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
      rw [hw]
      linarith
    · rfl
  right_inv y := by
    let := Classical.decEq (InfinitePlace K)
    ext w
    change (if h : w.1 = w₀ then -∑ v, y v else y ⟨w.1, h⟩) = y w
    simp [w.2]
  continuous_toFun := continuous_pi fun w ↦ (continuous_apply w.1).comp continuous_subtype_val
  continuous_invFun := continuous_logHyperplaneInvFun

@[simp]
theorem logHyperplaneEquivLogSpace_apply (x : logHyperplane K)
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    logHyperplaneEquivLogSpace K x w = (x : InfinitePlace K → ℝ) w.1 :=
  (rfl)

/-- At any infinite place `w ≠ w₀`, the inverse `(logHyperplaneEquivLogSpace K).symm y` has
coordinate `y ⟨w, hw⟩`. -/
theorem coe_logHyperplaneEquivLogSpace_symm_ne (y : logSpace K) {w : InfinitePlace K}
    (hw : w ≠ w₀) :
    ((logHyperplaneEquivLogSpace K).symm y : InfinitePlace K → ℝ) w = y ⟨w, hw⟩ := by
  let := Classical.decEq (InfinitePlace K)
  change (if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩) = y ⟨w, hw⟩
  simp [hw]

/-- At the distinguished infinite place `w₀`, the inverse `(logHyperplaneEquivLogSpace K).symm y`
equals the negative sum of the coordinates of `y` over `{w // w ≠ w₀}`. -/
theorem coe_logHyperplaneEquivLogSpace_symm_w₀ [inst : Fintype {w : InfinitePlace K // w ≠ w₀}]
    (y : logSpace K) :
    ((logHyperplaneEquivLogSpace K).symm y : InfinitePlace K → ℝ) w₀ = -∑ v, y v := by
  let := Classical.decEq (InfinitePlace K)
  have hsum : ∑ v : InfinitePlace K,
      ((logHyperplaneEquivLogSpace K).symm y : InfinitePlace K → ℝ) v = 0 :=
    mem_logHyperplane_iff.mp ((logHyperplaneEquivLogSpace K).symm y).2
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
  have hsub :
      @Finset.sum {w : InfinitePlace K // w ≠ w₀} ℝ _
        (@Finset.univ _ (Subtype.fintype (· ≠ w₀)))
        (fun v ↦ ((logHyperplaneEquivLogSpace K).symm y : InfinitePlace K → ℝ) v.1) =
      ∑ v, y v := by
    rw [Subsingleton.elim (Subtype.fintype (· ≠ w₀)) inst]
    exact Fintype.sum_congr _ _ fun v ↦ coe_logHyperplaneEquivLogSpace_symm_ne y v.2
  linarith

@[simp]
theorem logHyperplaneEquivLogSpace_regulatorHom (u : Additive (𝓞 K)ˣ) :
    logHyperplaneEquivLogSpace K (regulatorHom K u) = NumberField.Units.logEmbedding K u := by
  ext w
  rw [logHyperplaneEquivLogSpace_apply, ← ofMul_toMul u, coe_regulatorHom_apply,
    logEmbedding_component]

/-- The isomorphism `logHyperplaneEquivLogSpace K` maps `regSubmodule K` onto
`NumberField.Units.unitLattice K`. -/
theorem map_regSubmodule_logHyperplaneEquivLogSpace :
    Submodule.map ((logHyperplaneEquivLogSpace K).toLinearMap.restrictScalars ℤ) (regSubmodule K) =
      NumberField.Units.unitLattice K := by
  ext y
  simp only [Submodule.mem_map, mem_regSubmodule_iff, LinearMap.coe_restrictScalars,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [logHyperplaneEquivLogSpace_regulatorHom]
    exact ⟨Additive.ofMul u, Submodule.mem_top, rfl⟩
  · rintro ⟨u, -, rfl⟩
    exact ⟨regulatorHom K u, ⟨u.toMul, by rw [ofMul_toMul]⟩,
      logHyperplaneEquivLogSpace_regulatorHom u⟩

private lemma mem_regSubmodule_iff_mem_unitLattice {x : logHyperplane K} :
    x ∈ regSubmodule K ↔ logHyperplaneEquivLogSpace K x ∈ NumberField.Units.unitLattice K := by
  rw [← map_regSubmodule_logHyperplaneEquivLogSpace, Submodule.mem_map]
  constructor
  · exact fun hx ↦ ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    exact (logHyperplaneEquivLogSpace K).injective hzx ▸ hz

/-- The real dimension of the trace-zero logarithmic hyperplane equals the unit rank of `K`. -/
theorem finrank_logHyperplane :
    Module.finrank ℝ (logHyperplane K) = NumberField.Units.rank K := by
  rw [(logHyperplaneEquivLogSpace K).toLinearEquiv.finrank_eq, NumberField.Units.finrank_eq_rank]

/-- The unit rank of a number field `K` equals `r₁ + r₂ - 1`. -/
theorem units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one :
    NumberField.Units.rank K =
      NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K - 1 := by
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

end HyperplaneEquiv

section LatticeAndStructure

variable {K : Type*} [Field K] [NumberField K]

/-- The regulator submodule `regSubmodule K` carries the discrete subspace topology. -/
instance instDiscreteTopologyRegSubmodule : DiscreteTopology (regSubmodule K) := by
  classical
  have hcomap :
      ZLattice.comap ℝ (NumberField.Units.unitLattice K)
        (logHyperplaneEquivLogSpace K).toLinearMap = regSubmodule K := by
    ext x
    exact mem_regSubmodule_iff_mem_unitLattice.symm
  rw [← hcomap]
  infer_instance

/-- The regulator subgroup `regSubgroup K` carries the discrete subspace topology. -/
instance instDiscreteTopologyRegSubgroup : DiscreteTopology (regSubgroup K) := by
  rw [← toAddSubgroup_regSubmodule]
  exact inferInstanceAs (DiscreteTopology (regSubmodule K))

/-- The regulator subgroup `regSubgroup K` is closed in `logHyperplane K`. -/
theorem isClosed_regSubgroup : IsClosed (regSubgroup K : Set (logHyperplane K)) :=
  AddSubgroup.isClosed_of_discreteTopology

/-- The regulator submodule `regSubmodule K` is a full `ℤ`-lattice in `logHyperplane K`. -/
instance instIsZLatticeRegSubmodule : IsZLattice ℝ (regSubmodule K) where
  span_top := by
    classical
    have hcomap :
        ZLattice.comap ℝ (NumberField.Units.unitLattice K)
          (logHyperplaneEquivLogSpace K).toLinearMap = regSubmodule K := by
      ext x
      exact mem_regSubmodule_iff_mem_unitLattice.symm
    rw [← hcomap]
    exact IsZLattice.span_top

/-- The quotient `logHyperplane K ⧸ regSubgroup K` is compact (cocompactness of the regulator
lattice). -/
instance instCompactSpaceQuotientRegSubgroup :
    CompactSpace (logHyperplane K ⧸ regSubgroup K) := by
  have hle : (NumberField.Units.unitLattice K).toAddSubgroup ≤
      (regSubgroup K).comap (logHyperplaneEquivLogSpace K).symm.toAddMonoidHom := by
    intro y hy
    change (logHyperplaneEquivLogSpace K).symm y ∈ regSubgroup K
    rw [← toAddSubgroup_regSubmodule, Submodule.mem_toAddSubgroup,
      mem_regSubmodule_iff_mem_unitLattice]
    simpa using hy
  let φ : logSpace K ⧸ (NumberField.Units.unitLattice K).toAddSubgroup →+
      logHyperplane K ⧸ regSubgroup K :=
    QuotientAddGroup.map (NumberField.Units.unitLattice K).toAddSubgroup (regSubgroup K)
      (logHyperplaneEquivLogSpace K).symm.toAddMonoidHom hle
  have hcont : Continuous φ :=
    continuous_quot_lift _
      (QuotientAddGroup.continuous_mk.comp (logHyperplaneEquivLogSpace K).symm.continuous)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨QuotientAddGroup.mk (logHyperplaneEquivLogSpace K x), ?_⟩
    change QuotientAddGroup.mk ((logHyperplaneEquivLogSpace K).symm
      (logHyperplaneEquivLogSpace K x)) = QuotientAddGroup.mk x
    simp
  exact hsurj.compactSpace hcont

/-- A global unit lies in the kernel of `regulatorHom K` if and only if it is a root of unity. -/
theorem regulatorHom_eq_zero_iff {u : (𝓞 K)ˣ} :
    regulatorHom K (Additive.ofMul u) = 0 ↔ u ∈ NumberField.Units.torsion K := by
  rw [← map_eq_zero_iff (logHyperplaneEquivLogSpace K) (logHyperplaneEquivLogSpace K).injective,
    logHyperplaneEquivLogSpace_regulatorHom, logEmbedding_eq_zero_iff]

/-- The kernel of `regulatorHom K` equals the additive torsion subgroup of `(𝓞 K)ˣ`. -/
theorem ker_regulatorHom :
    (regulatorHom K).ker = (NumberField.Units.torsion K).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, ← ofMul_toMul x, regulatorHom_eq_zero_iff]
  rfl

/-- The kernel of `regulatorHom K` is finite. -/
theorem finite_ker_regulatorHom : Finite (regulatorHom K).ker := by
  rw [ker_regulatorHom]
  exact (inferInstance : Finite (NumberField.Units.torsion K))

/-- The kernel of `regulatorHom K` is a cyclic additive group. -/
theorem isCyclic_ker_regulatorHom : IsAddCyclic (regulatorHom K).ker := by
  rw [ker_regulatorHom]
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (NumberField.Units.torsion K))
  refine ⟨⟨Additive.ofMul g.1, g.2⟩, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := hg ⟨x.1.toMul, x.2⟩
  refine ⟨n, Subtype.ext ?_⟩
  have hval : (g.1 : (𝓞 K)ˣ) ^ n = x.1.toMul := congrArg Subtype.val hn
  simpa only [AddSubgroup.coe_zsmul, ofMul_zpow, ofMul_toMul] using congrArg Additive.ofMul hval

/-- The cardinality of the kernel of `regulatorHom K` equals `NumberField.Units.torsionOrder K`. -/
theorem natCard_ker_regulatorHom :
    Nat.card (regulatorHom K).ker = NumberField.Units.torsionOrder K := by
  rw [ker_regulatorHom]
  rfl

private def unitLatticeEquivRegSubmodule :
    NumberField.Units.unitLattice K ≃ₗ[ℤ] regSubmodule K :=
  LinearEquiv.ofBijective
    (((logHyperplaneEquivLogSpace K).symm.toLinearMap.restrictScalars ℤ).restrict
      fun y hy ↦ by
        rw [mem_regSubmodule_iff_mem_unitLattice]
        simpa using hy)
    ⟨fun y₁ y₂ h ↦ Subtype.ext ((logHyperplaneEquivLogSpace K).symm.injective
        (congrArg Subtype.val h)),
     fun ⟨x, hx⟩ ↦ ⟨⟨logHyperplaneEquivLogSpace K x,
        mem_regSubmodule_iff_mem_unitLattice.mp hx⟩,
      Subtype.ext ((logHyperplaneEquivLogSpace K).symm_apply_apply x)⟩⟩

variable (K) in
/-- The `ℤ`-linear isomorphism induced by `regulatorHom K` between
`Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)` and `regSubmodule K`. -/
def regulatorQuotEquiv :
    Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) ≃ₗ[ℤ] regSubmodule K :=
  (NumberField.Units.logEmbeddingEquiv K).trans unitLatticeEquivRegSubmodule

@[simp]
theorem coe_regulatorQuotEquiv_apply (u : (𝓞 K)ˣ) :
    (regulatorQuotEquiv K (Additive.ofMul (QuotientGroup.mk u)) : logHyperplane K) =
      regulatorHom K (Additive.ofMul u) := by
  apply (logHyperplaneEquivLogSpace K).injective
  change logHyperplaneEquivLogSpace K
      ((logHyperplaneEquivLogSpace K).symm
        (NumberField.Units.logEmbeddingEquiv K (Additive.ofMul (QuotientGroup.mk u)) :
          logSpace K)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, logEmbeddingEquiv_apply,
    logHyperplaneEquivLogSpace_regulatorHom]

/-- The group of global units `(𝓞 K)ˣ` is finitely generated. -/
theorem units_fg : Monoid.FG (𝓞 K)ˣ :=
  inferInstance

/-- The quotient of `(𝓞 K)ˣ` by its torsion subgroup is a free `ℤ`-module. -/
theorem unitsModTorsion_free :
    Module.Free ℤ (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) := by
  have := ZLattice.module_free ℝ (regSubmodule K)
  exact Module.Free.of_equiv (regulatorQuotEquiv K).symm

/-- The quotient of `(𝓞 K)ˣ` by its torsion subgroup is a finitely generated `ℤ`-module. -/
theorem unitsModTorsion_finite :
    Module.Finite ℤ (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) := by
  have := ZLattice.module_finite ℝ (regSubmodule K)
  exact Module.Finite.equiv (regulatorQuotEquiv K).symm

/-- The `ℤ`-rank of `(𝓞 K)ˣ ⧸ NumberField.Units.torsion K` equals `r₁ + r₂ - 1`. -/
theorem finrank_unitsModTorsion :
    Module.finrank ℤ (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) =
      NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K - 1 := by
  rw [(regulatorQuotEquiv K).finrank_eq, ZLattice.rank ℝ (regSubmodule K),
    finrank_logHyperplane, units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one]

end LatticeAndStructure

section FundamentalParallelotope

variable {K : Type*} [Field K] [NumberField K]

/-- The `ℝ`-basis of `logHyperplane K` obtained from any `ℤ`-basis `b` of
`Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)`. -/
def regRealBasisOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    Module.Basis (Fin (NumberField.Units.rank K)) ℝ (logHyperplane K) :=
  (b.map (regulatorQuotEquiv K)).ofZLatticeBasis ℝ (regSubmodule K)

@[simp]
theorem regRealBasisOf_apply
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (i : Fin (NumberField.Units.rank K)) :
    regRealBasisOf b i = (regulatorQuotEquiv K (b i) : logHyperplane K) := by
  simp [regRealBasisOf]

/-- Evaluating `regRealBasisOf b` on a unit `u` lifting `b i` yields `regulatorHom K u`. -/
theorem regRealBasisOf_apply_of_mk
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    {i : Fin (NumberField.Units.rank K)} {u : (𝓞 K)ˣ}
    (hu : Additive.ofMul (QuotientGroup.mk u) = b i) :
    regRealBasisOf b i = regulatorHom K (Additive.ofMul u) := by
  rw [regRealBasisOf_apply, ← hu, coe_regulatorQuotEquiv_apply]

/-- The `ℤ`-span of `regRealBasisOf b` equals `regSubmodule K`. -/
theorem span_int_regRealBasisOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    Submodule.span ℤ (Set.range (regRealBasisOf b)) = regSubmodule K :=
  (b.map (regulatorQuotEquiv K)).ofZLatticeBasis_span ℝ (regSubmodule K)

variable (K) in
/-- The canonical `ℝ`-basis of `logHyperplane K` induced by Mathlib's fundamental system of
units `NumberField.Units.fundSystem K`. -/
def regRealBasis : Module.Basis (Fin (NumberField.Units.rank K)) ℝ (logHyperplane K) :=
  regRealBasisOf (NumberField.Units.basisModTorsion K)

@[simp]
theorem regRealBasis_apply (i : Fin (NumberField.Units.rank K)) :
    regRealBasis K i = regulatorHom K (Additive.ofMul (NumberField.Units.fundSystem K i)) :=
  regRealBasisOf_apply_of_mk (NumberField.Units.basisModTorsion K)
    (NumberField.Units.fundSystem_mk K i)

/-- The `ℤ`-span of `regRealBasis K` equals `regSubmodule K`. -/
theorem span_int_regRealBasis :
    Submodule.span ℤ (Set.range (regRealBasis K)) = regSubmodule K :=
  span_int_regRealBasisOf (NumberField.Units.basisModTorsion K)

/-- Every norm-one infinite idele `g` has unique real coordinates in `regRealBasisOf b` for its
logarithm `logMapNormOneFun K g`. -/
theorem existsUnique_logMapNormOneFun_eq_sumOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (g : infiniteNormOne K) :
    ∃! x : Fin (NumberField.Units.rank K) → ℝ,
      logMapNormOneFun K g = ∑ i, x i • regRealBasisOf b i := by
  refine ⟨(regRealBasisOf b).equivFun (logMapNormOneFun K g), ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [← (regRealBasisOf b).equivFun_symm_apply, LinearEquiv.symm_apply_apply]
  · dsimp only at hx
    rw [← (regRealBasisOf b).equivFun_symm_apply] at hx
    exact ((regRealBasisOf b).equivFun.eq_symm_apply.mp hx).symm

/-- Every norm-one infinite idele `g` has unique real coordinates in `regRealBasis K` for its
logarithm `logMapNormOneFun K g`. -/
theorem existsUnique_logMapNormOneFun_eq_sum (g : infiniteNormOne K) :
    ∃! x : Fin (NumberField.Units.rank K) → ℝ,
      logMapNormOneFun K g = ∑ i, x i • regRealBasis K i :=
  existsUnique_logMapNormOneFun_eq_sumOf (NumberField.Units.basisModTorsion K) g

variable (K) in
/-- The half-open unit hypercube `[0, 1)^{rank K}` in `ℝ^{rank K}`. -/
def unitHypercube : Set (Fin (NumberField.Units.rank K) → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1

@[simp]
theorem mem_unitHypercube_iff {x : Fin (NumberField.Units.rank K) → ℝ} :
    x ∈ unitHypercube K ↔ ∀ i, x i ∈ Set.Ico (0 : ℝ) 1 := by
  simp [unitHypercube]

/-- The fundamental parallelotope in `logHyperplane K` associated to a `ℤ`-basis `b` of
`Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)`. -/
def logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) : Set (logHyperplane K) :=
  ZSpan.fundamentalDomain (regRealBasisOf b)

variable (K) in
/-- The canonical fundamental parallelotope in `logHyperplane K` associated to `regRealBasis K`. -/
def logParallelotope : Set (logHyperplane K) :=
  ZSpan.fundamentalDomain (regRealBasis K)

@[simp]
theorem mem_logParallelotopeOf_iff
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    {x : logHyperplane K} :
    x ∈ logParallelotopeOf b ↔ ∀ i, (regRealBasisOf b).repr x i ∈ Set.Ico (0 : ℝ) 1 :=
  ZSpan.mem_fundamentalDomain (regRealBasisOf b)

@[simp]
theorem mem_logParallelotope_iff {x : logHyperplane K} :
    x ∈ logParallelotope K ↔ ∀ i, (regRealBasis K).repr x i ∈ Set.Ico (0 : ℝ) 1 :=
  ZSpan.mem_fundamentalDomain (regRealBasis K)

/-- `logParallelotopeOf b` is the image of `unitHypercube K` under linear combination with
`regRealBasisOf b`. -/
theorem logParallelotopeOf_eq_image_unitHypercube
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    logParallelotopeOf b =
      (fun t : Fin (NumberField.Units.rank K) → ℝ ↦ ∑ i, t i • regRealBasisOf b i) ''
        unitHypercube K := by
  ext y
  simp only [mem_logParallelotopeOf_iff, Set.mem_image, mem_unitHypercube_iff]
  constructor
  · intro hy
    exact ⟨fun i ↦ (regRealBasisOf b).repr y i, hy, (regRealBasisOf b).sum_repr y⟩
  · rintro ⟨t, ht, rfl⟩ i
    have hrepr : (regRealBasisOf b).repr (∑ j, t j • regRealBasisOf b j) i = t i := by
      rw [← (regRealBasisOf b).equivFun_symm_apply]
      exact congrFun ((regRealBasisOf b).equivFun.apply_symm_apply t) i
    rw [hrepr]
    exact ht i

/-- `logParallelotope K` is the image of `unitHypercube K` under linear combination with
`regRealBasis K`. -/
theorem logParallelotope_eq_image_unitHypercube :
    logParallelotope K =
      (fun t : Fin (NumberField.Units.rank K) → ℝ ↦ ∑ i, t i • regRealBasis K i) ''
        unitHypercube K :=
  logParallelotopeOf_eq_image_unitHypercube (NumberField.Units.basisModTorsion K)

/-- Zero belongs to `logParallelotopeOf b`. -/
theorem zero_mem_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    (0 : logHyperplane K) ∈ logParallelotopeOf b := by
  simp

/-- Zero belongs to `logParallelotope K`. -/
theorem zero_mem_logParallelotope : (0 : logHyperplane K) ∈ logParallelotope K :=
  zero_mem_logParallelotopeOf (NumberField.Units.basisModTorsion K)

/-- `logParallelotopeOf b` is relatively compact in `logHyperplane K`. -/
theorem isCompact_closure_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    IsCompact (closure (logParallelotopeOf b)) :=
  (ZSpan.fundamentalDomain_isBounded (regRealBasisOf b)).isCompact_closure

/-- `logParallelotope K` is relatively compact in `logHyperplane K`. -/
theorem isCompact_closure_logParallelotope : IsCompact (closure (logParallelotope K)) :=
  isCompact_closure_logParallelotopeOf (NumberField.Units.basisModTorsion K)

/-- `logParallelotopeOf b` has nonempty interior in `logHyperplane K`. -/
theorem nonempty_interior_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    (interior (logParallelotopeOf b)).Nonempty := by
  let U : Set (logHyperplane K) :=
    (regRealBasisOf b).equivFun ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (LinearMap.continuous_of_finiteDimensional (regRealBasisOf b).equivFun.toLinearMap)
  have hU_sub : U ⊆ logParallelotopeOf b := by
    intro y hy
    rw [mem_logParallelotopeOf_iff]
    intro i
    exact Set.Ioo_subset_Ico_self (hy i (Set.mem_univ i))
  refine ⟨(regRealBasisOf b).equivFun.symm (fun _ ↦ (1 / 2 : ℝ)),
    interior_maximal hU_sub hU_open ?_⟩
  intro i _
  simp only [LinearEquiv.apply_symm_apply, Set.mem_Ioo]
  norm_num

/-- `logParallelotope K` has nonempty interior in `logHyperplane K`. -/
theorem nonempty_interior_logParallelotope : (interior (logParallelotope K)).Nonempty :=
  nonempty_interior_logParallelotopeOf (NumberField.Units.basisModTorsion K)

/-- Every vector in `logHyperplane K` admits a unique translate by an element of `regSubgroup K`
lying in `logParallelotopeOf b`. -/
theorem existsUnique_regSubgroup_add_mem_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (y : logHyperplane K) :
    ∃! ξ : regSubgroup K, (ξ : logHyperplane K) + y ∈ logParallelotopeOf b := by
  have hmem : ∀ z : logHyperplane K,
      z ∈ Submodule.span ℤ (Set.range (regRealBasisOf b)) ↔ z ∈ regSubgroup K := fun z ↦ by
    rw [span_int_regRealBasisOf b, ← toAddSubgroup_regSubmodule, Submodule.mem_toAddSubgroup]
  obtain ⟨v, hv, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (regRealBasisOf b) y
  refine ⟨⟨v.1, (hmem v.1).mp v.2⟩, hv, fun ξ hξ ↦ Subtype.ext ?_⟩
  exact congrArg
    (Subtype.val : Submodule.span ℤ (Set.range (regRealBasisOf b)) → logHyperplane K)
    (huniq ⟨ξ.1, (hmem ξ.1).mpr ξ.2⟩ hξ)

/-- Every vector in `logHyperplane K` admits a unique translate by an element of `regSubgroup K`
lying in `logParallelotope K`. -/
theorem existsUnique_regSubgroup_add_mem_logParallelotope (y : logHyperplane K) :
    ∃! ξ : regSubgroup K, (ξ : logHyperplane K) + y ∈ logParallelotope K :=
  existsUnique_regSubgroup_add_mem_logParallelotopeOf (NumberField.Units.basisModTorsion K) y

/-- Every vector in `logHyperplane K` decomposes as a sum of an element of `regSubgroup K` and an
element of `logParallelotopeOf b`. -/
theorem regSubgroup_add_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (y : logHyperplane K) :
    ∃ ξ ∈ regSubgroup K, ∃ p ∈ logParallelotopeOf b, ξ + p = y := by
  obtain ⟨ξ, hξ, _⟩ := existsUnique_regSubgroup_add_mem_logParallelotopeOf b y
  exact ⟨-(ξ : logHyperplane K), neg_mem ξ.2, (ξ : logHyperplane K) + y, hξ,
    neg_add_cancel_left _ _⟩

/-- Every vector in `logHyperplane K` decomposes as a sum of an element of `regSubgroup K` and an
element of `logParallelotope K`. -/
theorem regSubgroup_add_logParallelotope (y : logHyperplane K) :
    ∃ ξ ∈ regSubgroup K, ∃ p ∈ logParallelotope K, ξ + p = y :=
  regSubgroup_add_logParallelotopeOf (NumberField.Units.basisModTorsion K) y

/-- The `regSubgroup K`-translates of `logParallelotopeOf b` cover `logHyperplane K`. -/
theorem iUnion_add_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    (⋃ ξ : regSubgroup K, ((ξ : logHyperplane K) + ·) '' logParallelotopeOf b) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨ξ, hξ, p, hp, hsum⟩ := regSubgroup_add_logParallelotopeOf b y
  exact ⟨⟨ξ, hξ⟩, p, hp, hsum⟩

/-- The `regSubgroup K`-translates of `logParallelotope K` cover `logHyperplane K`. -/
theorem iUnion_add_logParallelotope :
    (⋃ ξ : regSubgroup K, ((ξ : logHyperplane K) + ·) '' logParallelotope K) = Set.univ :=
  iUnion_add_logParallelotopeOf (NumberField.Units.basisModTorsion K)

/-- Any nontrivial `regSubgroup K`-translate of `logParallelotopeOf b` is disjoint from
`logParallelotopeOf b`. -/
theorem disjoint_add_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    {ξ : logHyperplane K} (hξ : ξ ∈ regSubgroup K) (hξ0 : ξ ≠ 0) :
    Disjoint ((ξ + ·) '' logParallelotopeOf b) (logParallelotopeOf b) := by
  rw [Set.disjoint_left]
  rintro y ⟨p, hp, rfl⟩ hy
  have h1 : (⟨-ξ, neg_mem hξ⟩ : regSubgroup K).1 + (ξ + p) ∈ logParallelotopeOf b := by
    simpa only [neg_add_cancel_left] using hp
  have h2 : (⟨0, zero_mem _⟩ : regSubgroup K).1 + (ξ + p) ∈ logParallelotopeOf b := by
    simpa only [zero_add] using hy
  have heq := (existsUnique_regSubgroup_add_mem_logParallelotopeOf b (ξ + p)).unique h1 h2
  exact hξ0 (neg_eq_zero.mp (congrArg Subtype.val heq))

/-- Any nontrivial `regSubgroup K`-translate of `logParallelotope K` is disjoint from
`logParallelotope K`. -/
theorem disjoint_add_logParallelotope {ξ : logHyperplane K} (hξ : ξ ∈ regSubgroup K) (hξ0 : ξ ≠ 0) :
    Disjoint ((ξ + ·) '' logParallelotope K) (logParallelotope K) :=
  disjoint_add_logParallelotopeOf (NumberField.Units.basisModTorsion K) hξ hξ0

/-- Distinct `regSubgroup K`-translates of `logParallelotopeOf b` are pairwise disjoint. -/
theorem pairwise_disjoint_add_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    Pairwise fun ξ₁ ξ₂ : regSubgroup K ↦
      Disjoint (((ξ₁ : logHyperplane K) + ·) '' logParallelotopeOf b)
        (((ξ₂ : logHyperplane K) + ·) '' logParallelotopeOf b) := by
  intro ξ₁ ξ₂ hne
  rw [Set.disjoint_left]
  rintro y ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hy⟩
  have h1 : (⟨-(ξ₁ : logHyperplane K), neg_mem ξ₁.2⟩ : regSubgroup K).1 +
      ((ξ₁ : logHyperplane K) + p₁) ∈ logParallelotopeOf b := by
    simpa only [neg_add_cancel_left] using hp₁
  have h2 : (⟨-(ξ₂ : logHyperplane K), neg_mem ξ₂.2⟩ : regSubgroup K).1 +
      ((ξ₁ : logHyperplane K) + p₁) ∈ logParallelotopeOf b := by
    simpa only [← hy, neg_add_cancel_left] using hp₂
  have heq := (existsUnique_regSubgroup_add_mem_logParallelotopeOf b
    ((ξ₁ : logHyperplane K) + p₁)).unique h1 h2
  exact hne (Subtype.ext (neg_injective (congrArg Subtype.val heq)))

/-- Distinct `regSubgroup K`-translates of `logParallelotope K` are pairwise disjoint. -/
theorem pairwise_disjoint_add_logParallelotope :
    Pairwise fun ξ₁ ξ₂ : regSubgroup K ↦
      Disjoint (((ξ₁ : logHyperplane K) + ·) '' logParallelotope K)
        (((ξ₂ : logHyperplane K) + ·) '' logParallelotope K) :=
  pairwise_disjoint_add_logParallelotopeOf (NumberField.Units.basisModTorsion K)

/-- `logParallelotopeOf b` is Borel measurable in `logHyperplane K`. -/
theorem measurableSet_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))) :
    MeasurableSet (logParallelotopeOf b) :=
  ZSpan.fundamentalDomain_measurableSet (regRealBasisOf b)

/-- `logParallelotope K` is Borel measurable in `logHyperplane K`. -/
theorem measurableSet_logParallelotope : MeasurableSet (logParallelotope K) :=
  measurableSet_logParallelotopeOf (NumberField.Units.basisModTorsion K)

/-- `logParallelotopeOf b` is an additive fundamental domain for `regSubgroup K` in
`logHyperplane K` with respect to any measure `μ`. -/
theorem isAddFundamentalDomain_logParallelotopeOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (μ : Measure (logHyperplane K)) :
    IsAddFundamentalDomain (regSubgroup K) (logParallelotopeOf b) μ :=
  IsAddFundamentalDomain.mk' (measurableSet_logParallelotopeOf b).nullMeasurableSet
    (existsUnique_regSubgroup_add_mem_logParallelotopeOf b)

/-- `logParallelotope K` is an additive fundamental domain for `regSubgroup K` in
`logHyperplane K` with respect to any measure `μ`. -/
theorem isAddFundamentalDomain_logParallelotope (μ : Measure (logHyperplane K)) :
    IsAddFundamentalDomain (regSubgroup K) (logParallelotope K) μ :=
  isAddFundamentalDomain_logParallelotopeOf (NumberField.Units.basisModTorsion K) μ

end FundamentalParallelotope

end NumberField.AdelicAnalysis
