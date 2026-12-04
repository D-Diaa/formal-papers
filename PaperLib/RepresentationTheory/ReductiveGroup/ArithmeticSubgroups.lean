module

public import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.RingTheory.Localization.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology

import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Arithmetic and `S`-Arithmetic Subgroups of Linear Algebraic `ℚ`-Groups

For a closed subgroup scheme `G = Spec(H)` of `GL_{n, ℚ}` cut out by a Hopf ideal
`I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)` with coordinate Hopf
algebra `H = O(GL_{n, ℚ}) / I`, this module develops:

1. **Real Lie group points, arithmetic subgroups, and `S`-arithmetic subgroups**:
   the closed real matrix subgroup `HopfAlgebra.realPointsSubgroup I ≤ GL(Fin n, ℝ)` (with
   induced `SecondCountableTopology`, `LocallyCompactSpace`, and `BorelSpace`), the standard
   integral subgroup `HopfAlgebra.integralSubgroup I`, the arithmeticity predicate
   `HopfAlgebra.IsArithmeticSubgroupOf I`, compatibility at `I = ⊥` with
   `Matrix.GeneralLinearGroup.IsArithmeticSubgroup`, and the `S`-integer ring
   `HopfAlgebra.SIntegerRing S` with `S`-arithmetic subgroups `HopfAlgebra.sIntegralSubgroup I S`
   and `HopfAlgebra.IsSArithmeticSubgroupOf I S` recovering the integral theory at `S = ∅`.
2. **Unconditional discreteness and coordinate-Hopf embedding independence**:
   every arithmetic subgroup carries the discrete subspace topology, and any `ℚ`-bialgebra
   isomorphism `φ : H₂ ≃ₐc[ℚ] H₁` between coordinate Hopf algebras induces a topological group
   isomorphism on real points carrying `integralSubgroup I₁` to a subgroup commensurable with
   `integralSubgroup I₂` under standard Lean axioms.
-/

public section

open CategoryTheory Matrix MeasureTheory Topology WithConv

private def matrixOfHomeomorph (m n R : Type*) [TopologicalSpace R] :
    (m → n → R) ≃ₜ Matrix m n R where
  toEquiv := Matrix.of
  continuous_toFun := continuous_id.matrixOf
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j

private theorem borelSpace_generalLinear_real (n : ℕ) :
    BorelSpace (Matrix.GeneralLinearGroup (Fin n) ℝ) := by
  refine ⟨?_⟩; change Units.instMeasurableSpace = borel (Matrix.GeneralLinearGroup (Fin n) ℝ)
  rw [Units.instMeasurableSpace, BorelSpace.measurable_eq (α := Matrix (Fin n) (Fin n) ℝ),
    ← borel_comap, ← (IsOpenUnits.isOpenEmbedding_unitsVal).isEmbedding.eq_induced]

private theorem locallyCompactSpace_generalLinear_real (n : ℕ) :
    LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin n) ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    (matrixOfHomeomorph (Fin n) (Fin n) ℝ).locallyCompactSpace_iff.mp inferInstance
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix (Fin n) (Fin n) ℝ)).locallyCompactSpace

private theorem secondCountableTopology_generalLinear_real (n : ℕ) :
    SecondCountableTopology (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal
    (M := Matrix (Fin n) (Fin n) ℝ)).isEmbedding.secondCountableTopology

/-! ### 1. Closed linear algebraic `ℚ`-groups, real Lie points, and arithmetic subgroups -/

namespace HopfAlgebra

universe u

/-- Bundled finite-type commutative `R`-Hopf algebra `O(GL_{n, R}) / I` cut out by `I`. -/
noncomputable abbrev generalLinearQuotient (R : Type u) [CommRing R] (n : ℕ)
    (I : TauCeti.HopfIdeal R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)) :
    TauCeti.FiniteTypeCommHopfAlgCat.{u, u} R :=
  TauCeti.FiniteTypeCommHopfAlgCat.quotient
    ⟨TauCeti.GeneralLinear.coordinateHopfAlgebra R n,
      (TauCeti.finiteTypeCommHopfAlgProperty_iff _).mpr inferInstance⟩ I

/-- Underlying `CommHopfAlgCat` object of `generalLinearQuotient R n I`. -/
@[simp]
theorem generalLinearQuotient_obj (R : Type u) [CommRing R] (n : ℕ)
    (I : TauCeti.HopfIdeal R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)) :
    (generalLinearQuotient R n I).obj =
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra R n) I := by rfl

section RealPointsExplicit

variable {n : ℕ} (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))

/-- Real Lie subgroup `G(ℝ) ≤ GL(Fin n, ℝ)` of the closed algebraic `ℚ`-group cut out by `I`. -/
noncomputable def realPointsSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  TauCeti.GeneralLinear.hopfIdealPointsSubgroup n I ℝ

/-- Unfolding of `realPointsSubgroup I`. -/
theorem realPointsSubgroup_def :
    realPointsSubgroup I = TauCeti.GeneralLinear.hopfIdealPointsSubgroup n I ℝ := by rfl

/-- `realPointsSubgroup I` as the image of `quotientPointsSubgroup` under `pointsMulEquiv`. -/
theorem realPointsSubgroup_eq_map_quotientPointsSubgroup :
    realPointsSubgroup I =
      (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I (CommAlgCat.of ℚ ℝ)).map
        (TauCeti.GeneralLinear.pointsMulEquiv n).toMonoidHom := by
  ext g; rw [realPointsSubgroup_def, TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
    Subgroup.mem_map_equiv, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]

/-- `g ∈ realPointsSubgroup I` iff the corresponding `ℝ`-point of `O(GL_{n, ℚ})` vanishes on `I`. -/
@[simp, grind =]
theorem mem_realPointsSubgroup_iff (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    g ∈ realPointsSubgroup I ↔
      ∀ x ∈ I, ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) n).symm g).ofConv x = 0 :=
  TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff n I ℝ g

/-- At the zero Hopf ideal `⊥`, `realPointsSubgroup ⊥ = ⊤`. -/
@[simp]
theorem realPointsSubgroup_bot (n : ℕ) :
    realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) = ⊤ := by
  rw [realPointsSubgroup_eq_map_quotientPointsSubgroup,
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup_bot]
  exact Subgroup.map_top_of_surjective _ (TauCeti.GeneralLinear.pointsMulEquiv n).surjective

/-- `realPointsSubgroup I` is a closed subset of `GL(Fin n, ℝ)`. -/
theorem isClosed_realPointsSubgroup :
    IsClosed (realPointsSubgroup I : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)) := by
  have heq : (realPointsSubgroup I : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)) =
      ⋂ x ∈ (I : Set (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)),
        {g : Matrix.GeneralLinearGroup (Fin n) ℝ |
          ((TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ) (R := ℝ) n).symm g).ofConv
            x = 0} := by ext g; simp [Set.mem_iInter, mem_realPointsSubgroup_iff]
  rw [heq]; exact isClosed_biInter fun x _ ↦ isClosed_singleton.preimage
    ((TauCeti.PointTopology.continuous_eval_ofConv (k := ℚ) (R := ℝ) x).comp
      (TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ) (R := ℝ) n).symm.continuous)

/-- `↥(realPointsSubgroup I)` is second-countable in its subspace topology. -/
instance instSecondCountableTopologyRealPointsSubgroup :
    SecondCountableTopology ↥(realPointsSubgroup I) := by
  have := secondCountableTopology_generalLinear_real n
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- `↥(realPointsSubgroup I)` is locally compact as a closed subgroup of `GL(Fin n, ℝ)`. -/
instance instLocallyCompactSpaceRealPointsSubgroup :
    LocallyCompactSpace ↥(realPointsSubgroup I) := by
  have := locallyCompactSpace_generalLinear_real n
  exact (isClosed_realPointsSubgroup I).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The subtype measurable space on `↥(realPointsSubgroup I)` is its Borel σ-algebra. -/
instance instBorelSpaceRealPointsSubgroup : BorelSpace ↥(realPointsSubgroup I) := by
  have := borelSpace_generalLinear_real n; exact Subtype.borelSpace _

/-- Group isomorphism between `ℝ`-points of `O(GL_{n,ℚ})/I` and `↥(realPointsSubgroup I)`. -/
noncomputable def realPointsMulEquiv :
    WithConv (CommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I →ₐ[ℚ] ℝ) ≃*
      ↥(realPointsSubgroup I) :=
  TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of ℚ ℝ)

private theorem realPointsMulEquiv_def :
    realPointsMulEquiv I =
      TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of ℚ ℝ) := by rfl

/-- Underlying ambient matrix of `realPointsMulEquiv I f`. -/
@[simp]
theorem coe_realPointsMulEquiv_apply
    (f : WithConv (CommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I →ₐ[ℚ] ℝ)) :
    ((realPointsMulEquiv I f : ↥(realPointsSubgroup I)) :
        Matrix.GeneralLinearGroup (Fin n) ℝ) =
      TauCeti.GeneralLinear.pointsMulEquiv n
        (TauCeti.CommHopfAlgCat.quotientPointsHom
          (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I (CommAlgCat.of ℚ ℝ) f) :=
  TauCeti.GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply n I (CommAlgCat.of ℚ ℝ) f

/-- Topological group isomorphism from `ℝ`-points of `O(GL_{n,ℚ})/I` to
`↥(realPointsSubgroup I)`. -/
noncomputable def realPointsContinuousMulEquiv :
    WithConv (CommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I →ₐ[ℚ] ℝ) ≃ₜ*
      ↥(realPointsSubgroup I) where
  toMulEquiv := realPointsMulEquiv I
  continuous_toFun := by
    change Continuous (realPointsMulEquiv I)
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
    have hq : Continuous (TauCeti.CommHopfAlgCat.quotientPointsHom
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I (CommAlgCat.of ℚ ℝ)) := by
      rw [TauCeti.PointTopology.continuous_withConv_iff]; intro x
      have hfun : (fun y : WithConv (CommHopfAlgCat.quotient
            (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I →ₐ[ℚ] ℝ) ↦
            (TauCeti.CommHopfAlgCat.quotientPointsHom
              (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I (CommAlgCat.of ℚ ℝ) y).ofConv
              x) =
          fun y ↦ y.ofConv (Ideal.Quotient.mkₐ ℚ I.toIdeal x) :=
        funext fun y ↦ TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
          (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I (CommAlgCat.of ℚ ℝ) y x
      rw [hfun]
      exact TauCeti.PointTopology.continuous_eval_ofConv (k := ℚ) (R := ℝ)
        (Ideal.Quotient.mkₐ ℚ I.toIdeal x)
    refine ((TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ) (R := ℝ) n).continuous.comp
      hq).congr fun f ↦ ?_
    change TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ) (R := ℝ) n _ =
      ((realPointsMulEquiv I f : ↥(realPointsSubgroup I)) : Matrix.GeneralLinearGroup (Fin n) ℝ)
    rw [TauCeti.GeneralLinear.pointsContinuousMulEquiv_apply, coe_realPointsMulEquiv_apply]
  continuous_invFun := by
    change Continuous (realPointsMulEquiv I).symm
    rw [TauCeti.PointTopology.continuous_withConv_iff]; intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ I.toIdeal y
    refine ((TauCeti.PointTopology.continuous_eval_ofConv (k := ℚ) (R := ℝ) x).comp
      ((TauCeti.GeneralLinear.pointsContinuousMulEquiv
        (k := ℚ) (R := ℝ) n).symm.continuous.comp continuous_subtype_val)).congr fun g ↦ ?_
    have happ := congrArg (fun p : WithConv (_ →ₐ[ℚ] ℝ) ↦ p.ofConv x)
      (TauCeti.GeneralLinear.quotientPointsHom_hopfIdealPointsSubgroupMulEquiv_symm
        n I (CommAlgCat.of ℚ ℝ) g)
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply, ← realPointsMulEquiv_def] at happ
    change ((TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ) (R := ℝ) n).symm g.1).ofConv
      x = ((realPointsMulEquiv I).symm g).ofConv (Ideal.Quotient.mkₐ ℚ I.toIdeal x)
    rw [TauCeti.GeneralLinear.pointsContinuousMulEquiv_symm_apply]
    exact happ.symm

/-- Underlying `MulEquiv` of `realPointsContinuousMulEquiv I`. -/
@[simp]
theorem coe_realPointsContinuousMulEquiv :
    (realPointsContinuousMulEquiv I :
      WithConv (CommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I →ₐ[ℚ] ℝ) ≃*
        ↥(realPointsSubgroup I)) = realPointsMulEquiv I := by rfl

/-- Standard `ℤ`-integral subgroup `G(ℝ) ∩ GL_n(ℤ)` inside `↥(realPointsSubgroup I)`. -/
noncomputable def integralSubgroup : Subgroup ↥(realPointsSubgroup I) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range.subgroupOf (realPointsSubgroup I)

/-- Unfolding of `integralSubgroup I`. -/
theorem integralSubgroup_def :
    integralSubgroup I =
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range.subgroupOf
        (realPointsSubgroup I) := by rfl

/-- Ambient image of `integralSubgroup I` in `GL(Fin n, ℝ)`. -/
theorem map_subtype_integralSubgroup :
    (integralSubgroup I).map (realPointsSubgroup I).subtype =
      realPointsSubgroup I ⊓ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := by
  ext g; simp only [Subgroup.mem_map, integralSubgroup_def, Subgroup.mem_subgroupOf,
    Subgroup.coe_subtype, Subgroup.mem_inf]
  exact ⟨fun ⟨x, hx, hgx⟩ ↦ ⟨hgx ▸ x.2, hgx ▸ hx⟩, fun ⟨hgI, hgZ⟩ ↦ ⟨⟨g, hgI⟩, hgZ, rfl⟩⟩

/-- `Γ ≤ ↥(realPointsSubgroup I)` is arithmetic if commensurable with `integralSubgroup I`. -/
def IsArithmeticSubgroupOf (Γ : Subgroup ↥(realPointsSubgroup I)) : Prop :=
  Γ.Commensurable (integralSubgroup I)

/-- Unfolding of `IsArithmeticSubgroupOf`. -/
theorem isArithmeticSubgroupOf_def (Γ : Subgroup ↥(realPointsSubgroup I)) :
    IsArithmeticSubgroupOf I Γ = Γ.Commensurable (integralSubgroup I) := by rfl

/-- `integralSubgroup I` is an arithmetic subgroup of `(n, I)`. -/
theorem isArithmeticSubgroupOf_integralSubgroup :
    IsArithmeticSubgroupOf I (integralSubgroup I) := Subgroup.Commensurable.refl _

end RealPointsExplicit

section RealPointsImplicit

variable {n : ℕ} {I J : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}

/-- Antitonicity of `realPointsSubgroup` in the defining Hopf ideal. -/
theorem realPointsSubgroup_anti (hIJ : I ≤ J) : realPointsSubgroup J ≤ realPointsSubgroup I :=
  TauCeti.GeneralLinear.hopfIdealPointsSubgroup_le_of_le n hIJ ℝ

/-- `g ∈ integralSubgroup I` iff `(g : GL(Fin n, ℝ))` lies in the image of `GL(Fin n, ℤ)`. -/
@[simp, grind =]
theorem mem_integralSubgroup_iff {g : ↥(realPointsSubgroup I)} :
    g ∈ integralSubgroup I ↔
      (g : Matrix.GeneralLinearGroup (Fin n) ℝ) ∈
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := Iff.rfl

/-- Logical characterization of `IsArithmeticSubgroupOf`. -/
@[simp, grind =]
theorem isArithmeticSubgroupOf_iff {Γ : Subgroup ↥(realPointsSubgroup I)} :
    IsArithmeticSubgroupOf I Γ ↔ Γ.Commensurable (integralSubgroup I) := Iff.rfl

/-- Arithmeticity in `↥(realPointsSubgroup I)` is invariant under commensurability. -/
theorem IsArithmeticSubgroupOf.of_commensurable {Γ Δ : Subgroup ↥(realPointsSubgroup I)}
    (h : Γ.Commensurable Δ) (hΔ : IsArithmeticSubgroupOf I Δ) : IsArithmeticSubgroupOf I Γ :=
  h.trans hΔ

/-- Commensurable subgroups of `↥(realPointsSubgroup I)` are simultaneously arithmetic. -/
theorem isArithmeticSubgroupOf_congr {Γ Δ : Subgroup ↥(realPointsSubgroup I)}
    (h : Γ.Commensurable Δ) : IsArithmeticSubgroupOf I Γ ↔ IsArithmeticSubgroupOf I Δ :=
  ⟨fun hΓ ↦ hΓ.of_commensurable h.symm, fun hΔ ↦ hΔ.of_commensurable h⟩

/-- The intersection of two arithmetic subgroups of `(n, I)` is arithmetic. -/
theorem IsArithmeticSubgroupOf.inf {Γ Δ : Subgroup ↥(realPointsSubgroup I)}
    (hΓ : IsArithmeticSubgroupOf I Γ) (hΔ : IsArithmeticSubgroupOf I Δ) :
    IsArithmeticSubgroupOf I (Γ ⊓ Δ) := hΓ.inf_left hΔ

/-- **Compatibility with `GL_n` arithmeticity at `I = ⊥`.** -/
theorem isArithmeticSubgroupOf_bot_iff
    {Γ : Subgroup ↥(realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)))} :
    IsArithmeticSubgroupOf ⊥ Γ ↔
      Matrix.GeneralLinearGroup.IsArithmeticSubgroup (Γ.map (realPointsSubgroup ⊥).subtype) := by
  have hmap_int : (integralSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))).map
      (realPointsSubgroup ⊥).subtype =
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := by
    rw [map_subtype_integralSubgroup, realPointsSubgroup_bot, top_inf_eq]
  rw [isArithmeticSubgroupOf_iff, Matrix.GeneralLinearGroup.isArithmeticSubgroup_iff,
    ← Subgroup.Commensurable.map_injective_iff (Subgroup.subtype_injective _), hmap_int]

/-- Pulling back `Δ ≤ GL(Fin n, ℝ)` to `↥(realPointsSubgroup ⊥)` preserves arithmeticity. -/
theorem isArithmeticSubgroupOf_bot_subgroupOf_iff
    {Δ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)} :
    IsArithmeticSubgroupOf
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
      (Δ.subgroupOf (realPointsSubgroup ⊥)) ↔
      Matrix.GeneralLinearGroup.IsArithmeticSubgroup Δ := by
  have hmap : (Δ.subgroupOf (realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)))).map
      (realPointsSubgroup ⊥).subtype = Δ := by ext g; simp [realPointsSubgroup_bot]
  rw [isArithmeticSubgroupOf_bot_iff, hmap]

end RealPointsImplicit

/-! #### `S`-integral rings and `S`-arithmetic subgroups -/

/-- Multiplicative submonoid of `ℤ` generated by the nonzero elements of `S : Finset ℕ`. -/
def sIntegerSubmonoid (S : Finset ℕ) : Submonoid ℤ :=
  Submonoid.closure (((↑) : ℕ → ℤ) '' (S.erase 0 : Set ℕ))

/-- Unfolding of `sIntegerSubmonoid`. -/
theorem sIntegerSubmonoid_def (S : Finset ℕ) :
    sIntegerSubmonoid S = Submonoid.closure (((↑) : ℕ → ℤ) '' (S.erase 0 : Set ℕ)) := by rfl

/-- When `0 ∉ S`, `sIntegerSubmonoid S = Submonoid.closure ((↑) '' S)`. -/
theorem sIntegerSubmonoid_eq_of_notMem_zero {S : Finset ℕ} (h0 : 0 ∉ S) :
    sIntegerSubmonoid S = Submonoid.closure (((↑) : ℕ → ℤ) '' (S : Set ℕ)) := by
  simp [sIntegerSubmonoid, Finset.erase_eq_of_notMem h0]

/-- For a finite set of primes `S`, `sIntegerSubmonoid S = Submonoid.closure ((↑) '' S)`. -/
theorem sIntegerSubmonoid_eq_of_forall_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    sIntegerSubmonoid S = Submonoid.closure (((↑) : ℕ → ℤ) '' (S : Set ℕ)) :=
  sIntegerSubmonoid_eq_of_notMem_zero fun h0 ↦ (hS 0 h0).ne_zero rfl

/-- At `S = ∅`, `sIntegerSubmonoid ∅ = ⊥`. -/
@[simp]
theorem sIntegerSubmonoid_empty : sIntegerSubmonoid ∅ = ⊥ := by simp [sIntegerSubmonoid]

/-- `sIntegerSubmonoid` is monotone in `S`. -/
theorem sIntegerSubmonoid_mono : Monotone sIntegerSubmonoid := fun _ _ h ↦
  Submonoid.closure_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset_erase 0 h)))

private theorem ne_zero_of_mem_sIntegerSubmonoid {S : Finset ℕ} {m : ℤ}
    (hm : m ∈ sIntegerSubmonoid S) : m ≠ 0 := by
  refine Submonoid.closure_induction ?_ one_ne_zero (fun _ _ _ _ hx hy ↦ mul_ne_zero hx hy) hm
  rintro _ ⟨p, hp, rfl⟩; exact Nat.cast_ne_zero.mpr (Finset.ne_of_mem_erase (Finset.mem_coe.mp hp))

/-- The `S`-integer ring `ℤ[S⁻¹]`, realized as `Localization (sIntegerSubmonoid S)`. -/
abbrev SIntegerRing (S : Finset ℕ) : Type := Localization (sIntegerSubmonoid S)

/-- Canonical injective ring homomorphism `ℤ[S⁻¹] →+* ℝ`. -/
noncomputable def sIntegerToReal (S : Finset ℕ) : SIntegerRing S →+* ℝ :=
  IsLocalization.lift (M := sIntegerSubmonoid S) (g := Int.castRingHom ℝ)
    fun y : sIntegerSubmonoid S ↦ isUnit_iff_ne_zero.mpr
      (show ((y : ℤ) : ℝ) ≠ 0 from Int.cast_ne_zero.mpr (ne_zero_of_mem_sIntegerSubmonoid y.2))

/-- `sIntegerToReal S` agrees with `Int.cast` on `ℤ`. -/
theorem sIntegerToReal_algebraMap (S : Finset ℕ) (z : ℤ) :
    sIntegerToReal S (algebraMap ℤ (SIntegerRing S) z) = (z : ℝ) := by simp [sIntegerToReal]

/-- `sIntegerToReal S : SIntegerRing S →+* ℝ` is injective. -/
theorem sIntegerToReal_injective (S : Finset ℕ) : Function.Injective (sIntegerToReal S) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨⟨z, m⟩, hxm⟩ := IsLocalization.surj (sIntegerSubmonoid S) x
  have hmul : sIntegerToReal S (x * algebraMap ℤ (SIntegerRing S) m) = 0 := by
    rw [map_mul, hx, zero_mul]
  rw [hxm, sIntegerToReal_algebraMap] at hmul
  exact (IsLocalization.map_units (SIntegerRing S) m).mul_left_eq_zero.mp
    (by rw [hxm, Int.cast_eq_zero.mp hmul, map_zero])

section SArithmeticExplicit

variable {n : ℕ} (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))

/-- Standard `S`-integral subgroup `G(ℝ) ∩ GL_n(ℤ[S⁻¹])` inside `↥(realPointsSubgroup I)`. -/
noncomputable def sIntegralSubgroup (S : Finset ℕ) : Subgroup ↥(realPointsSubgroup I) :=
  (Matrix.GeneralLinearGroup.map (sIntegerToReal S)).range.subgroupOf (realPointsSubgroup I)

/-- Unfolding of `sIntegralSubgroup`. -/
theorem sIntegralSubgroup_def (S : Finset ℕ) :
    sIntegralSubgroup I S =
      (Matrix.GeneralLinearGroup.map (sIntegerToReal S)).range.subgroupOf
        (realPointsSubgroup I) := by rfl

/-- `sIntegralSubgroup I` is monotone in `S`. -/
theorem sIntegralSubgroup_mono : Monotone (sIntegralSubgroup I) := by
  intro S₁ S₂ hS g ⟨g₀, hg₀⟩
  let liftHom : SIntegerRing S₁ →+* SIntegerRing S₂ :=
    IsLocalization.lift fun y : sIntegerSubmonoid S₁ ↦
      IsLocalization.map_units (SIntegerRing S₂) ⟨y.1, sIntegerSubmonoid_mono hS y.2⟩
  have hcomp : (sIntegerToReal S₂).comp liftHom = sIntegerToReal S₁ :=
    IsLocalization.ringHom_ext (sIntegerSubmonoid S₁) (by ext z; simp [liftHom])
  refine ⟨Matrix.GeneralLinearGroup.map liftHom g₀, ?_⟩
  rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp, hcomp, hg₀]

/-- At `S = ∅`, `sIntegralSubgroup I ∅` recovers `integralSubgroup I`. -/
@[simp]
theorem sIntegralSubgroup_empty : sIntegralSubgroup I ∅ = integralSubgroup I := by
  have hrange : (Matrix.GeneralLinearGroup.map (sIntegerToReal ∅) :
      Matrix.GeneralLinearGroup (Fin n) (SIntegerRing ∅) →*
        Matrix.GeneralLinearGroup (Fin n) ℝ).range =
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨g₀, rfl⟩
      have hbij : Function.Bijective (algebraMap ℤ (SIntegerRing ∅)) := by
        refine ⟨fun a b hab ↦ Int.cast_injective (α := ℝ) (by
          rw [← sIntegerToReal_algebraMap ∅ a, ← sIntegerToReal_algebraMap ∅ b, hab]), fun x ↦ ?_⟩
        obtain ⟨⟨z, m⟩, hxm⟩ := IsLocalization.surj (sIntegerSubmonoid ∅) x
        have hm1 : (m : ℤ) = 1 := Submonoid.mem_bot.mp (sIntegerSubmonoid_empty ▸ m.2)
        exact ⟨z, by simpa [hm1] using hxm.symm⟩
      let e : ℤ ≃+* SIntegerRing ∅ := RingEquiv.ofBijective (algebraMap ℤ _) hbij
      have he : ∀ x : SIntegerRing ∅, ((e.symm x : ℤ) : ℝ) = sIntegerToReal ∅ x := fun x ↦ by
        rw [← sIntegerToReal_algebraMap ∅ (e.symm x)]; congr 1; exact e.apply_symm_apply x
      exact ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom g₀,
        by ext i j; exact he ((g₀ : Matrix (Fin n) (Fin n) (SIntegerRing ∅)) i j)⟩
    · rintro _ ⟨g₀, rfl⟩
      exact ⟨Matrix.GeneralLinearGroup.map (algebraMap ℤ (SIntegerRing ∅)) g₀, by ext i j; simp⟩
  simp [sIntegralSubgroup_def, integralSubgroup_def, hrange]

/-- Every `S`-integral subgroup contains `integralSubgroup I`. -/
theorem integralSubgroup_le_sIntegralSubgroup (S : Finset ℕ) :
    integralSubgroup I ≤ sIntegralSubgroup I S :=
  sIntegralSubgroup_empty I ▸ sIntegralSubgroup_mono I (Finset.empty_subset S)

/-- `Γ ≤ ↥(realPointsSubgroup I)` is `S`-arithmetic if commensurable with `G(ℤ[S⁻¹])`. -/
def IsSArithmeticSubgroupOf (S : Finset ℕ) (Γ : Subgroup ↥(realPointsSubgroup I)) : Prop :=
  Γ.Commensurable (sIntegralSubgroup I S)

/-- Unfolding of `IsSArithmeticSubgroupOf`. -/
theorem isSArithmeticSubgroupOf_def (S : Finset ℕ) (Γ : Subgroup ↥(realPointsSubgroup I)) :
    IsSArithmeticSubgroupOf I S Γ = Γ.Commensurable (sIntegralSubgroup I S) := by rfl

/-- `sIntegralSubgroup I S` is `S`-arithmetic. -/
theorem isSArithmeticSubgroupOf_sIntegralSubgroup (S : Finset ℕ) :
    IsSArithmeticSubgroupOf I S (sIntegralSubgroup I S) := Subgroup.Commensurable.refl _

end SArithmeticExplicit

section SArithmeticImplicit

variable {n : ℕ} {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}

/-- Membership in `sIntegralSubgroup I S`. -/
@[simp, grind =]
theorem mem_sIntegralSubgroup_iff {S : Finset ℕ} {g : ↥(realPointsSubgroup I)} :
    g ∈ sIntegralSubgroup I S ↔
      (g : Matrix.GeneralLinearGroup (Fin n) ℝ) ∈
        (Matrix.GeneralLinearGroup.map (sIntegerToReal S)).range := Iff.rfl

/-- Logical characterization of `IsSArithmeticSubgroupOf`. -/
@[simp, grind =]
theorem isSArithmeticSubgroupOf_iff {S : Finset ℕ} {Γ : Subgroup ↥(realPointsSubgroup I)} :
    IsSArithmeticSubgroupOf I S Γ ↔ Γ.Commensurable (sIntegralSubgroup I S) := Iff.rfl

/-- At `S = ∅`, `IsSArithmeticSubgroupOf I ∅` coincides with `IsArithmeticSubgroupOf I`. -/
theorem isSArithmeticSubgroupOf_empty_iff {Γ : Subgroup ↥(realPointsSubgroup I)} :
    IsSArithmeticSubgroupOf I ∅ Γ ↔ IsArithmeticSubgroupOf I Γ := by
  simp [IsSArithmeticSubgroupOf, IsArithmeticSubgroupOf]

end SArithmeticImplicit

/-! ### 2. Unconditional discreteness and coordinate-Hopf embedding independence -/

/-- `integralSubgroup I` carries the discrete subspace topology inside `↥(realPointsSubgroup I)`. -/
instance discreteTopology_integralSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    DiscreteTopology ↥(integralSubgroup I) := by
  let Z : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
    (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range
  let f : ↥(integralSubgroup I) → ↥Z := fun x ↦ ⟨x.1.1, mem_integralSubgroup_iff.mp x.2⟩
  have hf_cont : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥Z ↦ z.1) hxy))
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hpre : ({x} : Set ↥(integralSubgroup I)) = f ⁻¹' {f x} := by ext y; simp [hf_inj.eq_iff]
  rw [hpre]; exact (isOpen_discrete ({f x} : Set ↥Z)).preimage hf_cont

/-- Every arithmetic subgroup `Γ` of `(n, I)` has the discrete subspace topology. -/
theorem IsArithmeticSubgroupOf.discreteTopology {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ) :
    DiscreteTopology Γ :=
  hΓ.discreteTopology_iff.mpr (discreteTopology_integralSubgroup I)

section BialgMaps

variable {n₁ n₂ n₃ : ℕ}
  (I₁ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁))
  (I₂ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂))
  (I₃ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₃))

/-- Group homomorphism on real points induced contravariantly by `ψ : H₂ →ₐc[ℚ] H₁`. -/
noncomputable def realPointsHomOfBialgHom
    (ψ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ →ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    ↥(realPointsSubgroup I₁) →* ↥(realPointsSubgroup I₂) :=
  (realPointsMulEquiv I₂).toMonoidHom.comp
    ((BialgHom.mapDomain ψ).comp (realPointsMulEquiv I₁).symm.toMonoidHom)

/-- Identity functoriality of `realPointsHomOfBialgHom`. -/
@[simp]
theorem realPointsHomOfBialgHom_id {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    realPointsHomOfBialgHom I I (BialgHom.id ℚ _) = MonoidHom.id _ := by
  ext g : 1; simp [realPointsHomOfBialgHom]

/-- Contravariant composition functoriality of `realPointsHomOfBialgHom`. -/
theorem realPointsHomOfBialgHom_comp
    (ψ₁₂ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ →ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁)
    (ψ₂₃ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₃) I₃ →ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂) :
    realPointsHomOfBialgHom I₁ I₃ (ψ₁₂.comp ψ₂₃) =
      (realPointsHomOfBialgHom I₂ I₃ ψ₂₃).comp (realPointsHomOfBialgHom I₁ I₂ ψ₁₂) := by
  ext g : 1; simp [realPointsHomOfBialgHom, BialgHom.mapDomain_comp]

/-- Every `ℚ`-bialgebra morphism induces a continuous group homomorphism on real Lie points. -/
theorem continuous_realPointsHomOfBialgHom
    (ψ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ →ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    Continuous (realPointsHomOfBialgHom I₁ I₂ ψ) :=
  (realPointsContinuousMulEquiv I₂).continuous.comp
    ((BialgHom.continuous_mapDomain ψ).comp (realPointsContinuousMulEquiv I₁).symm.continuous)

/-- Group isomorphism on real Lie points induced contravariantly by `φ : H₂ ≃ₐc[ℚ] H₁`. -/
noncomputable def realPointsMulEquivOfBialgEquiv
    (φ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ ≃ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    ↥(realPointsSubgroup I₁) ≃* ↥(realPointsSubgroup I₂) where
  toFun := realPointsHomOfBialgHom I₁ I₂ φ.toBialgHom
  invFun := realPointsHomOfBialgHom I₂ I₁ φ.symm.toBialgHom
  left_inv g := by
    have hc := DFunLike.congr_fun
      (realPointsHomOfBialgHom_comp I₁ I₂ I₁ φ.toBialgHom φ.symm.toBialgHom).symm g
    have hφ : φ.toBialgHom.comp φ.symm.toBialgHom = BialgHom.id ℚ _ := BialgHom.ext fun x ↦ by simp
    rw [hφ] at hc; exact hc.trans (DFunLike.congr_fun (realPointsHomOfBialgHom_id I₁) g)
  right_inv g := by
    have hc := DFunLike.congr_fun
      (realPointsHomOfBialgHom_comp I₂ I₁ I₂ φ.symm.toBialgHom φ.toBialgHom).symm g
    have hφ : φ.symm.toBialgHom.comp φ.toBialgHom = BialgHom.id ℚ _ := BialgHom.ext fun x ↦ by simp
    rw [hφ] at hc; exact hc.trans (DFunLike.congr_fun (realPointsHomOfBialgHom_id I₂) g)
  map_mul' := (realPointsHomOfBialgHom I₁ I₂ φ.toBialgHom).map_mul

/-- Underlying `MonoidHom` of `realPointsMulEquivOfBialgEquiv`. -/
theorem realPointsMulEquivOfBialgEquiv_toMonoidHom
    (φ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ ≃ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    (realPointsMulEquivOfBialgEquiv I₁ I₂ φ).toMonoidHom =
      realPointsHomOfBialgHom I₁ I₂ φ.toBialgHom := by rfl

/-- Symmetry of `realPointsMulEquivOfBialgEquiv`. -/
@[simp]
theorem realPointsMulEquivOfBialgEquiv_symm
    (φ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ ≃ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    (realPointsMulEquivOfBialgEquiv I₁ I₂ φ).symm =
      realPointsMulEquivOfBialgEquiv I₂ I₁ φ.symm := by rfl

/-- Underlying `MonoidHom` coercion of `realPointsMulEquivOfBialgEquiv`. -/
@[simp]
theorem coe_realPointsMulEquivOfBialgEquiv
    (φ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ ≃ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    ((realPointsMulEquivOfBialgEquiv I₁ I₂ φ :
      ↥(realPointsSubgroup I₁) ≃* ↥(realPointsSubgroup I₂)) :
        ↥(realPointsSubgroup I₁) →* ↥(realPointsSubgroup I₂)) =
      realPointsHomOfBialgHom I₁ I₂ φ.toBialgHom := by rfl

/-- Topological group isomorphism on real Lie points induced by `φ : H₂ ≃ₐc[ℚ] H₁`. -/
noncomputable def realPointsContinuousMulEquivOfBialgEquiv
    (φ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ ≃ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    ↥(realPointsSubgroup I₁) ≃ₜ* ↥(realPointsSubgroup I₂) where
  toMulEquiv := realPointsMulEquivOfBialgEquiv I₁ I₂ φ
  continuous_toFun := continuous_realPointsHomOfBialgHom I₁ I₂ φ.toBialgHom
  continuous_invFun := continuous_realPointsHomOfBialgHom I₂ I₁ φ.symm.toBialgHom

end BialgMaps

/-! #### Denominator clearing and congruence functoriality of integral points -/

private noncomputable def glShiftedGen (n : ℕ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n
  | .inl ij =>
    TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
      (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij)) -
      algebraMap ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
        (if ij.1 = ij.2 then 1 else 0)
  | .inr ij =>
    HopfAlgebra.antipode ℚ (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
        (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij))) -
      algebraMap ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
        (if ij.1 = ij.2 then 1 else 0)

private lemma point_apply_glShiftedGen {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin n) A) (k : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := A) n).symm M).ofConv
      (glShiftedGen n k) =
      match k with
      | .inl ij => (M : Matrix (Fin n) (Fin n) A) ij.1 ij.2 -
          (1 : Matrix (Fin n) (Fin n) A) ij.1 ij.2
      | .inr ij => (↑M⁻¹ : Matrix (Fin n) (Fin n) A) ij.1 ij.2 -
          (1 : Matrix (Fin n) (Fin n) A) ij.1 ij.2 := by
  have hone : ∀ ij : Fin n × Fin n,
      algebraMap ℚ A (if ij.1 = ij.2 then 1 else 0) = (1 : Matrix (Fin n) (Fin n) A) ij.1 ij.2 :=
    fun ij ↦ by by_cases h : ij.1 = ij.2 <;> simp [h, Matrix.one_apply]
  cases k with
  | inl ij =>
    rw [glShiftedGen, map_sub, AlgHom.commutes, hone ij]
    simp [TauCeti.GeneralLinear.pointsMulEquiv_symm_apply]
  | inr ij =>
    rw [glShiftedGen, map_sub, AlgHom.commutes, hone ij]; congr 1
    simpa using (TauCeti.GeneralLinear.coe_inv_pointsMulEquiv_apply (R := ℚ) (A := A) n
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := A) n).symm M) ij.1 ij.2).symm

private lemma counit_glShiftedGen (n : ℕ) (k : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    Coalgebra.counit (R := ℚ) (glShiftedGen n k) = 0 := by
  have h1 := point_apply_glShiftedGen (A := ℚ) n 1 k; rw [map_one] at h1
  have hc : (1 : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℚ)).ofConv
      (glShiftedGen n k) = Coalgebra.counit (R := ℚ) (glShiftedGen n k) := by
    simp [AlgHom.convOne_apply]
  rw [← hc, h1]; cases k <;> simp

private lemma aeval_glShiftedGen_surjective (n : ℕ) :
    Function.Surjective (MvPolynomial.aeval (R := ℚ) (glShiftedGen n)) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]; refine top_unique ?_
  rw [← TauCeti.GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℚ n,
    Algebra.adjoin_le_iff]
  rintro x (⟨ij, rfl⟩ | ⟨ij, rfl⟩)
  · have hmem : glShiftedGen n (.inl ij) + algebraMap ℚ
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) (if ij.1 = ij.2 then (1 : ℚ) else 0) ∈
        Algebra.adjoin ℚ (Set.range (glShiftedGen n)) :=
      add_mem (Algebra.subset_adjoin ⟨.inl ij, rfl⟩)
        (Subalgebra.algebraMap_mem _ (if ij.1 = ij.2 then (1 : ℚ) else 0))
    simpa [glShiftedGen, sub_add_cancel] using hmem
  · have hmem : glShiftedGen n (.inr ij) + algebraMap ℚ
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) (if ij.1 = ij.2 then (1 : ℚ) else 0) ∈
        Algebra.adjoin ℚ (Set.range (glShiftedGen n)) :=
      add_mem (Algebra.subset_adjoin ⟨.inr ij, rfl⟩)
        (Subalgebra.algebraMap_mem _ (if ij.1 = ij.2 then (1 : ℚ) else 0))
    simpa [glShiftedGen, sub_add_cancel] using hmem

private lemma counit_aeval_glShiftedGen (n : ℕ)
    (p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℚ) :
    Coalgebra.counit (R := ℚ) (MvPolynomial.aeval (R := ℚ) (glShiftedGen n) p) =
      p.constantCoeff := by
  have hcomp : (Bialgebra.counitAlgHom ℚ
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)).comp
      (MvPolynomial.aeval (R := ℚ) (glShiftedGen n)) =
      MvPolynomial.aeval (R := ℚ) (0 : ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → ℚ) := by
    apply MvPolynomial.algHom_ext; intro k; simp [counit_glShiftedGen]
  simpa using AlgHom.congr_fun hcomp p

private lemma mem_range_intCast_of_aeval_cong {ι : Type*} [Finite ι]
    (p : MvPolynomial ι ℚ) (hp0 : p.constantCoeff = 0) {N : ℕ}
    (hN : ∀ d ∈ p.support, (p.coeff d).den ∣ N)
    {v : ι → ℝ} (hv : ∀ k, ∃ z : ℤ, v k = (N : ℝ) * (z : ℝ)) :
    ∃ w : ℤ, MvPolynomial.aeval v p = (w : ℝ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose z hz using hv
  have hterm : ∀ d : ι →₀ ℕ, d ∈ p.support → ∃ w : ℤ,
      MvPolynomial.aeval v (MvPolynomial.monomial d (p.coeff d)) = (w : ℝ) := by
    intro d hd
    have hd0 : d ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hd (h0 ▸ hp0)
    have hex : ∃ k₀ : ι, 1 ≤ d k₀ := by
      by_contra! hall; exact hd0 (Finsupp.ext fun k ↦ Nat.lt_one_iff.mp (hall k))
    obtain ⟨k₀, hk₀⟩ := hex; obtain ⟨m, hm⟩ := hN d hd
    have hrat : (p.coeff d : ℝ) * (N : ℝ) = (((p.coeff d).num * (m : ℤ) : ℤ) : ℝ) := by
      have hq : p.coeff d * (N : ℚ) = (p.coeff d).num * (m : ℚ) := by
        rw [hm, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
      exact_mod_cast hq
    let prodRest : ℤ := (N : ℤ) ^ (d k₀ - 1) * (z k₀) ^ (d k₀) *
      ∏ k ∈ Finset.univ.erase k₀, ((N : ℤ) * z k) ^ (d k)
    refine ⟨((p.coeff d).num * (m : ℤ)) * prodRest, ?_⟩
    rw [MvPolynomial.aeval_monomial]
    have hfp : (d.prod fun k e ↦ v k ^ e) = ∏ k : ι, v k ^ d k := by
      rw [Finsupp.prod]; exact Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ by
        simp [Finsupp.notMem_support_iff.mp hk]
    have hrest : (∏ k ∈ Finset.univ.erase k₀, v k ^ d k) =
        ((∏ k ∈ Finset.univ.erase k₀, ((N : ℤ) * z k) ^ d k : ℤ) : ℝ) := by
      rw [Int.cast_prod]; refine Finset.prod_congr rfl fun k _ ↦ by rw [hz k]; push_cast; rfl
    have hk₀_pow : v k₀ ^ d k₀ = (N : ℝ) * ((N : ℝ) ^ (d k₀ - 1) * (z k₀ : ℝ) ^ d k₀) := by
      rw [hz k₀, mul_pow, ← mul_assoc]; congr 1
      conv_lhs => rw [← Nat.sub_add_cancel hk₀, pow_succ']
    have halg : (algebraMap ℚ ℝ) (p.coeff d) = (p.coeff d : ℝ) := rfl
    rw [hfp, ← Finset.mul_prod_erase Finset.univ (fun k ↦ v k ^ d k) (Finset.mem_univ k₀),
      halg, hk₀_pow, hrest, ← mul_assoc, ← mul_assoc, hrat]
    push_cast [prodRest]; ring
  refine ⟨∑ d ∈ p.support.attach, (hterm d.1 d.2).choose, ?_⟩
  conv_lhs => rw [p.as_sum, ← Finset.sum_attach p.support]
  rw [map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ (hterm d.1 d.2).choose_spec

private lemma mem_range_map_intCast_of_entries_and_inv_entries {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hg : ∀ i j, ∃ a : ℤ, (g : Matrix (Fin n) (Fin n) ℝ) i j = (a : ℝ))
    (hinv : ∀ i j, ∃ b : ℤ, (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) i j = (b : ℝ)) :
    g ∈ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := by
  choose A hA using hg; choose B hB using hinv
  have hAB : Matrix.of A * Matrix.of B = 1 := by
    ext i j; apply Int.cast_injective (α := ℝ)
    simpa [Matrix.mul_apply, Matrix.one_apply, ← hA, ← hB] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) (Units.mul_inv g)
  have hBA : Matrix.of B * Matrix.of A = 1 := by
    ext i j; apply Int.cast_injective (α := ℝ)
    simpa [Matrix.mul_apply, Matrix.one_apply, ← hA, ← hB] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) (Units.inv_mul g)
  exact ⟨⟨Matrix.of A, Matrix.of B, hAB, hBA⟩, Units.ext (by ext i j; exact (hA i j).symm)⟩

section EmbeddingIndependence

variable {n₁ n₂ : ℕ}
  (I₁ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁))
  (I₂ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂))

/-- **Congruence functoriality of integral points under `ℚ`-bialgebra morphisms.** -/
theorem exists_finiteIndex_le_integralSubgroup_of_bialgHom
    (ψ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ →ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    ∃ Λ : Subgroup ↥(realPointsSubgroup I₁),
      Λ ≤ integralSubgroup I₁ ∧ Λ.IsFiniteRelIndex (integralSubgroup I₁) ∧
        Λ.map (realPointsHomOfBialgHom I₁ I₂ ψ) ≤ integralSubgroup I₂ := by
  classical
  let ι₁ := (Fin n₁ × Fin n₁) ⊕ (Fin n₁ × Fin n₁)
  let κ := (Fin n₂ × Fin n₂) ⊕ (Fin n₂ × Fin n₂)
  let q₁ := Ideal.Quotient.mkₐ ℚ I₁.toIdeal; let q₂ := Ideal.Quotient.mkₐ ℚ I₂.toIdeal
  have hsurj : Function.Surjective (q₁.comp (MvPolynomial.aeval (R := ℚ) (glShiftedGen n₁))) :=
    (Ideal.Quotient.mkₐ_surjective ℚ I₁.toIdeal).comp (aeval_glShiftedGen_surjective n₁)
  choose p hp using fun c : κ ↦ hsurj (ψ (q₂ (glShiftedGen n₂ c)))
  have hp0 : ∀ c : κ, (p c).constantCoeff = 0 := by
    intro c
    have hqc : (CommHopfAlgCat.mkQuotient _ I₁).hom
        (MvPolynomial.aeval (R := ℚ) (glShiftedGen n₁) (p c)) =
        ψ ((CommHopfAlgCat.mkQuotient _ I₂).hom (glShiftedGen n₂ c)) := hp c
    have hc := congrArg (Coalgebra.counit (R := ℚ)) hqc
    rw [CoalgHomClass.counit_comp_apply, counit_aeval_glShiftedGen,
      CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply, counit_glShiftedGen] at hc
    exact hc
  let D : κ → ℕ := fun c ↦ ∏ d ∈ (p c).support, ((p c).coeff d).den
  let N : ℕ := ∏ c : κ, D c
  have : NeZero N :=
    ⟨(Finset.prod_pos fun c _ ↦ Finset.prod_pos fun d _ ↦ ((p c).coeff d).den_pos).ne'⟩
  let P_N : Subgroup (Matrix.GeneralLinearGroup (Fin n₁) ℝ) :=
    (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin n₁) N).map
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ))
  have hPN_comm : P_N.Commensurable (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := by
    have : (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod
        (Fin n₁) N).FiniteIndex := inferInstance
    simpa only [P_N, MonoidHom.range_eq_map] using
      (Subgroup.Commensurable.top_left_iff.mpr this).symm.map
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ))
  refine ⟨P_N.subgroupOf (realPointsSubgroup I₁), fun _ ⟨g₀, _, hg₀⟩ ↦ ⟨g₀, hg₀⟩,
    (hPN_comm.comap (realPointsSubgroup I₁).subtype).1, ?_⟩
  rintro _ ⟨g, ⟨g₀, hg₀, hmap⟩, rfl⟩
  let pt₁ := (realPointsMulEquiv I₁).symm g
  have hpt₁_mk : ∀ x : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁, pt₁.ofConv (q₁ x) =
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) n₁).symm g.1).ofConv x := fun x ↦ by
    have happ := congrArg (fun r : WithConv (_ →ₐ[ℚ] ℝ) ↦ r.ofConv x)
      (TauCeti.GeneralLinear.quotientPointsHom_hopfIdealPointsSubgroupMulEquiv_symm
        n₁ I₁ (CommAlgCat.of ℚ ℝ) g)
    rwa [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply] at happ
  have hv_div : ∀ k : ι₁, ∃ z : ℤ, pt₁.ofConv (q₁ (glShiftedGen n₁ k)) = (N : ℝ) * (z : ℝ) := by
    intro k; rw [hpt₁_mk, point_apply_glShiftedGen (A := ℝ) n₁ g.1 k]
    have h1ij : ∀ ij : Fin n₁ × Fin n₁, (1 : Matrix (Fin n₁) (Fin n₁) ℝ) ij.1 ij.2 =
        ((1 : Matrix (Fin n₁) (Fin n₁) ℤ) ij.1 ij.2 : ℝ) := fun ij ↦ by
      by_cases h : ij.1 = ij.2 <;> simp [h, Matrix.one_apply]
    cases k with
    | inl ij =>
      obtain ⟨z, hz⟩ :=
        (Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg₀) ij.1 ij.2
      have hgij : (g.1 : Matrix (Fin n₁) (Fin n₁) ℝ) ij.1 ij.2 =
          ((g₀ : Matrix (Fin n₁) (Fin n₁) ℤ) ij.1 ij.2 : ℝ) := by
        have hv := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n₁) ℝ ↦
          (u : Matrix (Fin n₁) (Fin n₁) ℝ) ij.1 ij.2) hmap.symm
        rwa [Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom] at hv
      dsimp only
      exact ⟨z, by rw [hgij, h1ij ij]; exact_mod_cast hz⟩
    | inr ij =>
      obtain ⟨z, hz⟩ := (Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd.mp
        (inv_mem hg₀)) ij.1 ij.2
      have hmi : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g₀⁻¹ = g.1⁻¹ := by
        rw [map_inv]; exact congrArg Inv.inv hmap
      have hginv : (↑g.1⁻¹ : Matrix (Fin n₁) (Fin n₁) ℝ) ij.1 ij.2 =
          ((↑g₀⁻¹ : Matrix (Fin n₁) (Fin n₁) ℤ) ij.1 ij.2 : ℝ) := by
        have hv := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n₁) ℝ ↦
          (u : Matrix (Fin n₁) (Fin n₁) ℝ) ij.1 ij.2) hmi.symm
        rwa [Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom] at hv
      dsimp only
      exact ⟨z, by rw [hginv, h1ij ij]; exact_mod_cast hz⟩
  have hN_dvd : ∀ (c : κ), ∀ d ∈ (p c).support, ((p c).coeff d).den ∣ N := fun c _ hd ↦
    dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ ((p c).coeff x).den) hd)
      (Finset.dvd_prod_of_mem D (Finset.mem_univ c))
  have hc_int : ∀ c : κ, ∃ w : ℤ, pt₁.ofConv (ψ (q₂ (glShiftedGen n₂ c))) = (w : ℝ) := by
    intro c; rw [← hp c, AlgHom.comp_apply]
    have haeval : pt₁.ofConv (q₁ (MvPolynomial.aeval (R := ℚ) (glShiftedGen n₁) (p c))) =
        MvPolynomial.aeval (fun k ↦ pt₁.ofConv (q₁ (glShiftedGen n₁ k))) (p c) := by
      change (pt₁.ofConv.comp (q₁.comp (MvPolynomial.aeval (R := ℚ) (glShiftedGen n₁)))) (p c) = _
      congr 1; apply MvPolynomial.algHom_ext; intro k; simp
    rw [haeval]; exact mem_range_intCast_of_aeval_cong (p c) (hp0 c) (hN_dvd c) hv_div
  let g₂ := realPointsHomOfBialgHom I₁ I₂ ψ g
  have hpt₂_mk : ∀ y : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂,
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) n₂).symm g₂.1).ofConv y =
        pt₁.ofConv (ψ (q₂ y)) := fun y ↦ by
    have happ := congrArg (fun r : WithConv (_ →ₐ[ℚ] ℝ) ↦ r.ofConv y)
      (TauCeti.GeneralLinear.quotientPointsHom_hopfIdealPointsSubgroupMulEquiv_symm
        n₂ I₂ (CommAlgCat.of ℚ ℝ) g₂).symm
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply] at happ
    have hq₂ : (TauCeti.GeneralLinear.hopfIdealPointsSubgroupMulEquiv n₂ I₂
        (CommAlgCat.of ℚ ℝ)).symm g₂ = BialgHom.mapDomain ψ pt₁ := by
      change (realPointsMulEquiv I₂).symm ((realPointsMulEquiv I₂) (BialgHom.mapDomain ψ pt₁)) = _
      exact (realPointsMulEquiv I₂).symm_apply_apply _
    rw [hq₂, BialgHom.mapDomain_apply_apply] at happ
    exact happ
  refine mem_integralSubgroup_iff.mpr (mem_range_map_intCast_of_entries_and_inv_entries ?_ ?_)
  · intro i j; obtain ⟨w, hw⟩ := hc_int (.inl (i, j))
    have hev := (hpt₂_mk (glShiftedGen n₂ (.inl (i, j)))).symm.trans
      (point_apply_glShiftedGen (A := ℝ) n₂ g₂.1 (.inl (i, j)))
    refine ⟨w + if i = j then 1 else 0, ?_⟩
    rw [hw] at hev; by_cases hij : i = j <;> simp [hij, Matrix.one_apply] at hev ⊢ <;> linarith
  · intro i j; obtain ⟨w, hw⟩ := hc_int (.inr (i, j))
    have hev := (hpt₂_mk (glShiftedGen n₂ (.inr (i, j)))).symm.trans
      (point_apply_glShiftedGen (A := ℝ) n₂ g₂.1 (.inr (i, j)))
    refine ⟨w + if i = j then 1 else 0, ?_⟩
    rw [hw] at hev; by_cases hij : i = j <;> simp [hij, Matrix.one_apply] at hev ⊢ <;> linarith

/-- **Unconditional Coordinate-Hopf Embedding Independence.** -/
theorem commensurable_map_integralSubgroup_of_bialgEquiv
    (φ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ ≃ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁) :
    ((integralSubgroup I₁).map (realPointsMulEquivOfBialgEquiv I₁ I₂ φ).toMonoidHom).Commensurable
      (integralSubgroup I₂) := by
  let Φ := realPointsMulEquivOfBialgEquiv I₁ I₂ φ
  obtain ⟨Λ₁, _, hΛ₁_fin, hΛ₁_map⟩ :=
    exists_finiteIndex_le_integralSubgroup_of_bialgHom I₁ I₂ φ.toBialgHom
  obtain ⟨Λ₂, _, hΛ₂_fin, hΛ₂_map⟩ :=
    exists_finiteIndex_le_integralSubgroup_of_bialgHom I₂ I₁ φ.symm.toBialgHom
  rw [← realPointsMulEquivOfBialgEquiv_toMonoidHom] at hΛ₁_map
  have h1 : (integralSubgroup I₂).IsFiniteRelIndex ((integralSubgroup I₁).map Φ.toMonoidHom) := by
    have : (Λ₁.map Φ.toMonoidHom).IsFiniteRelIndex ((integralSubgroup I₁).map Φ.toMonoidHom) :=
      hΛ₁_fin.map Φ.toMonoidHom
    exact Subgroup.isFiniteRelIndex_of_le_left _ hΛ₁_map
  have h2 : ((integralSubgroup I₁).map Φ.toMonoidHom).IsFiniteRelIndex (integralSubgroup I₂) := by
    have := hΛ₂_fin
    have hle : Λ₂ ≤ (integralSubgroup I₁).map Φ.toMonoidHom := by
      intro x hx
      refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
      change realPointsHomOfBialgHom I₂ I₁ φ.symm.toBialgHom x ∈ integralSubgroup I₁
      exact hΛ₂_map (Subgroup.mem_map_of_mem _ hx)
    exact Subgroup.isFiniteRelIndex_of_le_left (integralSubgroup I₂) hle
  exact ⟨h2, h1⟩

/-- Arithmeticity is preserved under any `ℚ`-bialgebra isomorphism `φ : H₂ ≃ₐc[ℚ] H₁`. -/
theorem isArithmeticSubgroupOf_map_bialgEquiv_iff
    (φ : CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₂) I₂ ≃ₐc[ℚ]
      CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n₁) I₁)
    (Γ : Subgroup ↥(realPointsSubgroup I₁)) :
    IsArithmeticSubgroupOf I₂ (Γ.map (realPointsMulEquivOfBialgEquiv I₁ I₂ φ).toMonoidHom) ↔
      IsArithmeticSubgroupOf I₁ Γ := by
  let Φ := realPointsMulEquivOfBialgEquiv I₁ I₂ φ
  rw [isArithmeticSubgroupOf_iff, isArithmeticSubgroupOf_iff]
  refine ⟨fun h ↦ (Subgroup.Commensurable.map_injective_iff Φ.injective).mp
    (h.trans (commensurable_map_integralSubgroup_of_bialgEquiv I₁ I₂ φ).symm),
    fun h ↦ (h.map Φ.toMonoidHom).trans (commensurable_map_integralSubgroup_of_bialgEquiv I₁ I₂ φ)⟩

end EmbeddingIndependence

end HopfAlgebra
