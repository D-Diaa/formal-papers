module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Logic.Equiv.Bool
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Dimension Pariversities, Weyl-Vector Coroot Evenness, and Graded Shifts

For a reductive group `G` with maximal torus `T` and coweight lattice `X_*(T)`, the Schubert cell
`Gr_G^μ` has complex dimension `⟨2ρ_G, μ⟩`, where `2ρ_G` is the sum of the positive roots. Reducing
this integer modulo `2` yields the canonical dimension pariversity character on `X_*(T)` and
explains why parity complexes on the affine Grassmannian have constant parity along each connected
component in `π₀(Gr_G) ≅ X_*(T) / Q^∨`.

This module develops:
1. Abstract dimension pariversities `GeometricSatake.dimensionPariversity` attached to additive
   homomorphisms `W →+ ℤ`, relative pariversities `GeometricSatake.relativePariversity` along group
   homomorphisms `W_H →+ W_G` together with their cocycle transitivity law, and canonical descent
   `GeometricSatake.quotientDimensionPariversity` modulo additive subgroups on which `2ρ` takes
   even values.
2. Specialization to integral root pairings via `TauCeti.twoWeylVector`: the Weyl coweight pairing
   `RootPairing.Base.twoWeylVectorCoweightHom`, its pariversity character
   `RootPairing.Base.rootPariversity`, evenness on the coroot sublattice
   `RootPairing.corootSpan` (`⟨2ρ_b, α_i^∨⟩ = 2 * b.flip.height i`), connected-component
   descent `RootPairing.Base.componentRootPariversity`, and the explicit rank-`1` adjoint `PGL₂`
   root pairing witnessing non-vanishing on fundamental coweights alongside vanishing on coroots.
3. Degree shifts `GradedSubmodule.shift`, dual gradings `GradedSubmodule.dualGrading`, and coweight
   shifts `GradedSubmodule.coweightShift` of graded subobject families, preserving graded scalar
   actions, arbitrary suprema, and complete-lattice supremum independence (`iSupIndep`).

## Main declarations

- `GeometricSatake.dimensionPariversity`: the parity character `W →+ ZMod 2` reducing `twoRho`
  modulo `2`.
- `GeometricSatake.relativePariversity`: the relative pariversity `W_H →+ ZMod 2` attached to
  `twoRhoG.comp ι - twoRhoH`, satisfying `GeometricSatake.relativePariversity_comp`.
- `GeometricSatake.quotientDimensionPariversity`: unique descent of `dimensionPariversity` to
  `W ⧸ L →+ ZMod 2` when `twoRho` is even on `L`, with uniqueness
  `GeometricSatake.quotientDimensionPariversity_unique`.
- `RootPairing.Base.twoWeylVectorCoweightHom`, `RootPairing.Base.rootPariversity`: the coweight
  functional `x ↦ ⟨2ρ_b, x⟩` and its modulo-`2` dimension pariversity.
- `RootPairing.Base.even_twoWeylVectorCoweightHom_of_mem_corootSpan`,
  `RootPairing.Base.componentRootPariversity`: coroot-lattice evenness on `P.corootSpan ℤ` and
  canonical descent `N ⧸ (P.corootSpan ℤ).toAddSubgroup →+ ZMod 2`.
- `RootPairing.Base.pglTwoRootPairing`, `RootPairing.Base.pglTwoBase`: the explicit rank-`1`
  `PGL₂` integral root pairing and simple-root base witnessing `rootPariversity 1 = 1 ≠ 0` while
  vanishing on coroots.
- `GradedSubmodule.shift`, `GradedSubmodule.dualGrading`, `GradedSubmodule.coweightShift`: degree
  shifts, dual gradings, and `twoRho`-coweight shifts of graded families, with
  `GradedSubmodule.instGradedSMulShift`, `GradedSubmodule.completeLatticeIndependent_shift_iff`,
  and `GradedSubmodule.intCast_sub_twoRho_eq_add_dimensionPariversity`.
-/

@[expose] public section

/-! ### Dimension pariversities, relative pariversities, and even-subgroup descent -/

namespace GeometricSatake

section AddCommMonoid

variable {W : Type*} [AddCommMonoid W]

/-- The dimension pariversity character `W →+ ZMod 2` attached to an additive homomorphism
`twoRho : W →+ ℤ`, obtained by composing `twoRho` with the canonical quotient cast `ℤ →+ ZMod 2`. -/
def dimensionPariversity (twoRho : W →+ ℤ) : W →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp twoRho

/-- Definitional unfolding of `GeometricSatake.dimensionPariversity`. -/
theorem dimensionPariversity_def (twoRho : W →+ ℤ) :
    dimensionPariversity twoRho = (Int.castAddHom (ZMod 2)).comp twoRho :=
  rfl

/-- Evaluation of `GeometricSatake.dimensionPariversity twoRho` at a coweight `μ`. -/
@[simp, grind =]
theorem dimensionPariversity_apply (twoRho : W →+ ℤ) (μ : W) :
    dimensionPariversity twoRho μ = (twoRho μ : ZMod 2) :=
  rfl

/-- The dimension pariversity sends `0` to `0`. -/
theorem dimensionPariversity_zero (twoRho : W →+ ℤ) :
    dimensionPariversity twoRho 0 = 0 :=
  map_zero (dimensionPariversity twoRho)

/-- The dimension pariversity is additive in the coweight argument. -/
theorem dimensionPariversity_add (twoRho : W →+ ℤ) (μ ν : W) :
    dimensionPariversity twoRho (μ + ν) =
      dimensionPariversity twoRho μ + dimensionPariversity twoRho ν :=
  map_add (dimensionPariversity twoRho) μ ν

/-- The dimension pariversity commutes with `ℕ`-scalar multiples. -/
theorem dimensionPariversity_nsmul (twoRho : W →+ ℤ) (n : ℕ) (μ : W) :
    dimensionPariversity twoRho (n • μ) = n • dimensionPariversity twoRho μ :=
  map_nsmul (dimensionPariversity twoRho) n μ

/-- Over `ZMod 2`, the pariversity of `μ + ν` vanishes if and only if `μ` and `ν` have equal
pariversities. -/
@[grind =]
theorem dimensionPariversity_add_eq_zero_iff (twoRho : W →+ ℤ) (μ ν : W) :
    dimensionPariversity twoRho (μ + ν) = 0 ↔
      dimensionPariversity twoRho μ = dimensionPariversity twoRho ν := by
  rw [dimensionPariversity_add, CharTwo.add_eq_zero]

end AddCommMonoid

/-- On `ℤ` with the identity homomorphism, `dimensionPariversity` evaluates to `1` at `1`. -/
@[grind =]
theorem dimensionPariversity_id_one :
    dimensionPariversity (AddMonoidHom.id ℤ) 1 = 1 :=
  rfl

/-- On `ℤ` with the identity homomorphism, `dimensionPariversity 1 ≠ 0`. -/
theorem dimensionPariversity_id_one_ne_zero :
    dimensionPariversity (AddMonoidHom.id ℤ) 1 ≠ 0 := by
  decide

/-- On `ℤ` with the identity homomorphism, `dimensionPariversity` vanishes at `2`. -/
@[grind =]
theorem dimensionPariversity_id_two :
    dimensionPariversity (AddMonoidHom.id ℤ) 2 = 0 := by
  decide

section AddCommGroup

variable {W : Type*} [AddCommGroup W]

/-- Over an additive abelian group, `dimensionPariversity` is invariant under negation because
`-x = x` in `ZMod 2`. -/
@[grind =]
theorem dimensionPariversity_neg (twoRho : W →+ ℤ) (μ : W) :
    dimensionPariversity twoRho (-μ) = dimensionPariversity twoRho μ := by
  rw [map_neg, CharTwo.neg_eq]

/-- Over an additive abelian group, subtraction maps to addition under `dimensionPariversity`. -/
theorem dimensionPariversity_sub (twoRho : W →+ ℤ) (μ ν : W) :
    dimensionPariversity twoRho (μ - ν) =
      dimensionPariversity twoRho μ + dimensionPariversity twoRho ν := by
  rw [map_sub, CharTwo.sub_eq_add]

/-- Over an additive abelian group, `dimensionPariversity` commutes with `ℤ`-scalar multiples. -/
theorem dimensionPariversity_zsmul (twoRho : W →+ ℤ) (n : ℤ) (μ : W) :
    dimensionPariversity twoRho (n • μ) = n • dimensionPariversity twoRho μ :=
  map_zsmul (dimensionPariversity twoRho) n μ

/-- The pariversity of `μ - ν` vanishes if and only if `μ` and `ν` have equal pariversities. -/
@[grind =]
theorem dimensionPariversity_sub_eq_zero_iff (twoRho : W →+ ℤ) (μ ν : W) :
    dimensionPariversity twoRho (μ - ν) = 0 ↔
      dimensionPariversity twoRho μ = dimensionPariversity twoRho ν := by
  rw [dimensionPariversity_sub, CharTwo.add_eq_zero]

/-- Reducing `-twoRho μ` modulo `2` agrees with `dimensionPariversity twoRho μ`. -/
theorem intCast_neg_twoRho_eq_dimensionPariversity (twoRho : W →+ ℤ) (μ : W) :
    ((-twoRho μ : ℤ) : ZMod 2) = dimensionPariversity twoRho μ := by
  rw [Int.cast_neg, CharTwo.neg_eq, dimensionPariversity_apply]

/-- Shifting `-twoRho μ` by `-1` changes its residue modulo `2`, so it never equals
`dimensionPariversity twoRho μ`. -/
theorem intCast_neg_twoRho_sub_one_ne_dimensionPariversity (twoRho : W →+ ℤ) (μ : W) :
    ((-twoRho μ - 1 : ℤ) : ZMod 2) ≠ dimensionPariversity twoRho μ := by
  rw [Int.cast_sub, Int.cast_one, intCast_neg_twoRho_eq_dimensionPariversity, CharTwo.sub_eq_add]
  intro h
  have h1 : (1 : ZMod 2) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  exact one_ne_zero h1

end AddCommGroup

section RelativePariversity

variable {WG WH WK : Type*} [AddCommGroup WG] [AddCommGroup WH] [AddCommGroup WK]

/-- The relative pariversity character `WH →+ ZMod 2` along an additive group homomorphism
`ι : WH →+ WG`, defined as the dimension pariversity of `twoRhoG.comp ι - twoRhoH`. -/
def relativePariversity (twoRhoG : WG →+ ℤ) (twoRhoH : WH →+ ℤ) (ι : WH →+ WG) :
    WH →+ ZMod 2 :=
  dimensionPariversity (twoRhoG.comp ι - twoRhoH)

/-- Definitional unfolding of `GeometricSatake.relativePariversity`. -/
theorem relativePariversity_def (twoRhoG : WG →+ ℤ) (twoRhoH : WH →+ ℤ) (ι : WH →+ WG) :
    relativePariversity twoRhoG twoRhoH ι = dimensionPariversity (twoRhoG.comp ι - twoRhoH) :=
  rfl

/-- Evaluation of `GeometricSatake.relativePariversity` at `μ : WH`. -/
@[simp, grind =]
theorem relativePariversity_apply (twoRhoG : WG →+ ℤ) (twoRhoH : WH →+ ℤ) (ι : WH →+ WG)
    (μ : WH) :
    relativePariversity twoRhoG twoRhoH ι μ = ((twoRhoG (ι μ) - twoRhoH μ : ℤ) : ZMod 2) :=
  rfl

/-- The relative pariversity equals the difference of the ambient and subgroup pariversities. -/
theorem relativePariversity_eq_sub (twoRhoG : WG →+ ℤ) (twoRhoH : WH →+ ℤ) (ι : WH →+ WG)
    (μ : WH) :
    relativePariversity twoRhoG twoRhoH ι μ =
      dimensionPariversity twoRhoG (ι μ) - dimensionPariversity twoRhoH μ := by
  rw [relativePariversity_apply, Int.cast_sub, dimensionPariversity_apply,
    dimensionPariversity_apply]

/-- Over `ZMod 2`, the relative pariversity equals the sum of the ambient and subgroup
pariversities. -/
theorem relativePariversity_eq_add (twoRhoG : WG →+ ℤ) (twoRhoH : WH →+ ℤ) (ι : WH →+ WG)
    (μ : WH) :
    relativePariversity twoRhoG twoRhoH ι μ =
      dimensionPariversity twoRhoG (ι μ) + dimensionPariversity twoRhoH μ := by
  rw [relativePariversity_eq_sub, CharTwo.sub_eq_add]

/-- The relative pariversity along the identity homomorphism vanishes identically. -/
@[simp, grind =]
theorem relativePariversity_id (twoRhoG : WG →+ ℤ) :
    relativePariversity twoRhoG twoRhoG (AddMonoidHom.id WG) = 0 := by
  ext μ
  simp

/-- Cocycle transitivity of relative pariversities along composable homomorphisms
`ι₁ : WK →+ WH` and `ι₂ : WH →+ WG`. -/
theorem relativePariversity_comp (twoRhoG : WG →+ ℤ) (twoRhoH : WH →+ ℤ) (twoRhoK : WK →+ ℤ)
    (ι₂ : WH →+ WG) (ι₁ : WK →+ WH) (κ : WK) :
    relativePariversity twoRhoG twoRhoK (ι₂.comp ι₁) κ =
      relativePariversity twoRhoG twoRhoH ι₂ (ι₁ κ) +
        relativePariversity twoRhoH twoRhoK ι₁ κ := by
  rw [relativePariversity_apply, relativePariversity_apply, relativePariversity_apply,
    AddMonoidHom.comp_apply, ← Int.cast_add]
  congr 1
  ring

end RelativePariversity

section EvenSubgroupDescent

variable {W : Type*} [AddCommGroup W]

/-- Any additive subgroup `L ≤ W` on which `twoRho` takes even values lies in the kernel of
`dimensionPariversity twoRho`. -/
theorem le_ker_dimensionPariversity_of_even (twoRho : W →+ ℤ) {L : AddSubgroup W}
    (hEven : ∀ x ∈ L, Even (twoRho x)) :
    L ≤ (dimensionPariversity twoRho).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker, dimensionPariversity_apply]
  rcases hEven x hx with ⟨k, hk⟩
  rw [hk, Int.cast_add, CharTwo.add_self_eq_zero]

/-- Translating `μ : W` by an element of an even subgroup `L` leaves `dimensionPariversity`
unchanged. -/
theorem dimensionPariversity_add_mem_of_even (twoRho : W →+ ℤ) {L : AddSubgroup W}
    (hEven : ∀ x ∈ L, Even (twoRho x)) (μ : W) {x : W} (hx : x ∈ L) :
    dimensionPariversity twoRho (μ + x) = dimensionPariversity twoRho μ := by
  rw [dimensionPariversity_add,
    AddMonoidHom.mem_ker.mp (le_ker_dimensionPariversity_of_even twoRho hEven hx), add_zero]

/-- Quotient descent `W ⧸ L →+ ZMod 2` of `dimensionPariversity twoRho` modulo an additive subgroup
`L` on which `twoRho` takes even values. -/
def quotientDimensionPariversity (twoRho : W →+ ℤ) (L : AddSubgroup W)
    (hEven : ∀ x ∈ L, Even (twoRho x)) :
    W ⧸ L →+ ZMod 2 :=
  QuotientAddGroup.lift L (dimensionPariversity twoRho)
    (le_ker_dimensionPariversity_of_even twoRho hEven)

/-- Definitional unfolding of `GeometricSatake.quotientDimensionPariversity`. -/
theorem quotientDimensionPariversity_def (twoRho : W →+ ℤ) (L : AddSubgroup W)
    (hEven : ∀ x ∈ L, Even (twoRho x)) :
    quotientDimensionPariversity twoRho L hEven =
      QuotientAddGroup.lift L (dimensionPariversity twoRho)
        (le_ker_dimensionPariversity_of_even twoRho hEven) :=
  rfl

/-- Evaluation of `GeometricSatake.quotientDimensionPariversity` on a coset `QuotientAddGroup.mk μ`.
-/
@[simp, grind =]
theorem quotientDimensionPariversity_mk (twoRho : W →+ ℤ) (L : AddSubgroup W)
    (hEven : ∀ x ∈ L, Even (twoRho x)) (μ : W) :
    quotientDimensionPariversity twoRho L hEven (QuotientAddGroup.mk μ) =
      dimensionPariversity twoRho μ :=
  rfl

/-- Uniqueness of the quotient pariversity homomorphism: any `φ : W ⧸ L →+ ZMod 2` agreeing with
`dimensionPariversity twoRho` on coset representatives equals `quotientDimensionPariversity`. -/
theorem quotientDimensionPariversity_unique (twoRho : W →+ ℤ) (L : AddSubgroup W)
    (hEven : ∀ x ∈ L, Even (twoRho x)) {φ : W ⧸ L →+ ZMod 2}
    (hφ : ∀ μ : W, φ (QuotientAddGroup.mk μ) = dimensionPariversity twoRho μ) :
    φ = quotientDimensionPariversity twoRho L hEven := by
  ext μ
  exact hφ μ

end EvenSubgroupDescent

end GeometricSatake

/-! ### Weyl-vector coroot evenness and connected-component pariversity descent -/

namespace RootPairing.Base

section GeneralRootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {P : RootPairing ι ℤ M N} [Finite ι]

/-- The additive coweight homomorphism `x ↦ ⟨2ρ_b, x⟩` attached to a base `b` of an integral root
pairing `P`, where `2ρ_b = TauCeti.twoWeylVector P b` is the sum of the positive roots. -/
noncomputable def twoWeylVectorCoweightHom (b : P.Base) : N →+ ℤ :=
  (P.toLinearMap (TauCeti.twoWeylVector P b)).toAddMonoidHom

/-- Definitional unfolding of `RootPairing.Base.twoWeylVectorCoweightHom`. -/
theorem twoWeylVectorCoweightHom_def (b : P.Base) :
    b.twoWeylVectorCoweightHom =
      (P.toLinearMap (TauCeti.twoWeylVector P b)).toAddMonoidHom :=
  rfl

/-- Evaluation of `RootPairing.Base.twoWeylVectorCoweightHom` on a coweight `x : N`. -/
@[simp, grind =]
theorem twoWeylVectorCoweightHom_apply (b : P.Base) (x : N) :
    b.twoWeylVectorCoweightHom x = P.toLinearMap (TauCeti.twoWeylVector P b) x :=
  rfl

/-- The dimension pariversity character `N →+ ZMod 2` attached to a base `b` of an integral root
pairing `P`, sending a coweight `x` to `⟨2ρ_b, x⟩ mod 2`. -/
noncomputable def rootPariversity (b : P.Base) : N →+ ZMod 2 :=
  GeometricSatake.dimensionPariversity b.twoWeylVectorCoweightHom

/-- Definitional unfolding of `RootPairing.Base.rootPariversity`. -/
theorem rootPariversity_def (b : P.Base) :
    b.rootPariversity = GeometricSatake.dimensionPariversity b.twoWeylVectorCoweightHom :=
  rfl

/-- Evaluation of `RootPairing.Base.rootPariversity` on a coweight `x : N`. -/
@[simp, grind =]
theorem rootPariversity_apply (b : P.Base) (x : N) :
    b.rootPariversity x = (P.toLinearMap (TauCeti.twoWeylVector P b) x : ZMod 2) :=
  rfl

variable [P.IsCrystallographic] [P.IsReduced]

/-- Twice the Weyl vector pairs to `2` with every simple coroot `α_i^∨` (`i ∈ b.support`). -/
theorem twoWeylVectorCoweightHom_coroot_of_mem_support (b : P.Base) {i : ι}
    (hi : i ∈ b.support) :
    b.twoWeylVectorCoweightHom (P.coroot i) = 2 :=
  TauCeti.coroot'_twoWeylVector P b hi

/-- Twice the Weyl vector pairs with any coroot `α_i^∨` to twice its coroot height relative to the
dual base `b.flip`. -/
theorem twoWeylVectorCoweightHom_coroot (b : P.Base) (i : ι) :
    b.twoWeylVectorCoweightHom (P.coroot i) = 2 * b.flip.height i :=
  TauCeti.coroot'_twoWeylVector_eq_two_mul_height_flip P b i

/-- Every coroot pairs to an even integer against twice the Weyl vector `2ρ_b`. -/
theorem even_twoWeylVectorCoweightHom_coroot (b : P.Base) (i : ι) :
    Even (b.twoWeylVectorCoweightHom (P.coroot i)) := by
  rw [b.twoWeylVectorCoweightHom_coroot]
  exact even_two_mul (b.flip.height i)

/-- The root pariversity vanishes on every coroot `α_i^∨`. -/
@[grind =]
theorem rootPariversity_coroot (b : P.Base) (i : ι) :
    b.rootPariversity (P.coroot i) = 0 := by
  rcases b.even_twoWeylVectorCoweightHom_coroot i with ⟨k, hk⟩
  rw [b.rootPariversity_def, GeometricSatake.dimensionPariversity_apply, hk, Int.cast_add,
    CharTwo.add_self_eq_zero]

/-- Every element of the coroot sublattice `Q^∨ = P.corootSpan ℤ` pairs to an even integer against
`2ρ_b`. -/
theorem even_twoWeylVectorCoweightHom_of_mem_corootSpan (b : P.Base) {x : N}
    (hx : x ∈ P.corootSpan ℤ) :
    Even (b.twoWeylVectorCoweightHom x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact b.even_twoWeylVectorCoweightHom_coroot i
  · rw [map_zero]
    exact Even.zero
  · intro u v _ _ hu hv
    rw [map_add]
    exact hu.add hv
  · intro c u _ hu
    rw [twoWeylVectorCoweightHom_apply, map_zsmul, smul_eq_mul]
    exact hu.mul_left c

/-- The coroot additive subgroup `(P.corootSpan ℤ).toAddSubgroup` lies in the kernel of
`b.rootPariversity`. -/
theorem le_ker_rootPariversity_corootSpan (b : P.Base) :
    (P.corootSpan ℤ).toAddSubgroup ≤ b.rootPariversity.ker :=
  GeometricSatake.le_ker_dimensionPariversity_of_even b.twoWeylVectorCoweightHom
    fun _ hx ↦ b.even_twoWeylVectorCoweightHom_of_mem_corootSpan hx

/-- The root pariversity vanishes on the entire coroot sublattice `Q^∨ = P.corootSpan ℤ`. -/
theorem rootPariversity_eq_zero_of_mem_corootSpan (b : P.Base) {x : N}
    (hx : x ∈ P.corootSpan ℤ) :
    b.rootPariversity x = 0 :=
  AddMonoidHom.mem_ker.mp (b.le_ker_rootPariversity_corootSpan hx)

/-- The root pariversity is invariant under translation by elements of the coroot sublattice
`Q^∨ = P.corootSpan ℤ`. -/
theorem rootPariversity_add_of_mem_corootSpan (b : P.Base) (μ : N) {x : N}
    (hx : x ∈ P.corootSpan ℤ) :
    b.rootPariversity (μ + x) = b.rootPariversity μ :=
  GeometricSatake.dimensionPariversity_add_mem_of_even b.twoWeylVectorCoweightHom
    (L := (P.corootSpan ℤ).toAddSubgroup)
    (fun _ hy ↦ b.even_twoWeylVectorCoweightHom_of_mem_corootSpan hy) μ hx

/-- Connected-component pariversity homomorphism `(N ⧸ Q^∨) →+ ZMod 2` descended from
`b.rootPariversity`, modeling the constant Schubert-cell dimension parity on each connected
component of the affine Grassmannian `π₀(Gr_G) ≅ X_*(T) / Q^∨`. -/
noncomputable def componentRootPariversity (b : P.Base) :
    (N ⧸ (P.corootSpan ℤ).toAddSubgroup) →+ ZMod 2 :=
  GeometricSatake.quotientDimensionPariversity b.twoWeylVectorCoweightHom
    (P.corootSpan ℤ).toAddSubgroup
    (fun _ hx ↦ b.even_twoWeylVectorCoweightHom_of_mem_corootSpan hx)

/-- Definitional unfolding of `RootPairing.Base.componentRootPariversity`. -/
theorem componentRootPariversity_def (b : P.Base) :
    b.componentRootPariversity =
      GeometricSatake.quotientDimensionPariversity b.twoWeylVectorCoweightHom
        (P.corootSpan ℤ).toAddSubgroup
        (fun _ hx ↦ b.even_twoWeylVectorCoweightHom_of_mem_corootSpan hx) :=
  rfl

/-- Evaluation of `RootPairing.Base.componentRootPariversity` on a coset `QuotientAddGroup.mk μ`.
-/
@[simp, grind =]
theorem componentRootPariversity_mk (b : P.Base) (μ : N) :
    b.componentRootPariversity (QuotientAddGroup.mk μ) = b.rootPariversity μ :=
  rfl

/-- Uniqueness of `b.componentRootPariversity`: any additive homomorphism
`(N ⧸ (P.corootSpan ℤ).toAddSubgroup) →+ ZMod 2` agreeing with `b.rootPariversity` on coset
representatives equals `b.componentRootPariversity`. -/
theorem componentRootPariversity_unique (b : P.Base)
    {φ : (N ⧸ (P.corootSpan ℤ).toAddSubgroup) →+ ZMod 2}
    (hφ : ∀ μ : N, φ (QuotientAddGroup.mk μ) = b.rootPariversity μ) :
    φ = b.componentRootPariversity :=
  GeometricSatake.quotientDimensionPariversity_unique b.twoWeylVectorCoweightHom
    (P.corootSpan ℤ).toAddSubgroup
    (fun _ hx ↦ b.even_twoWeylVectorCoweightHom_of_mem_corootSpan hx) hφ

end GeneralRootPairing

section PGLTwoWitness

/-- Root embedding `Bool ↪ ℤ` of the adjoint `PGL₂` root datum, sending `true ↦ 1` and
`false ↦ -1`. -/
def pglTwoRoot : Bool ↪ ℤ where
  toFun s := if s then 1 else -1
  inj' a b h := by cases a <;> cases b <;> simp at h ⊢

/-- Evaluation of `RootPairing.Base.pglTwoRoot` at `s : Bool`. -/
@[simp, grind =]
theorem pglTwoRoot_apply (s : Bool) : pglTwoRoot s = if s then 1 else -1 :=
  rfl

/-- Coroot embedding `Bool ↪ ℤ` of the adjoint `PGL₂` root datum, sending `true ↦ 2` and
`false ↦ -2`. -/
def pglTwoCoroot : Bool ↪ ℤ where
  toFun s := if s then 2 else -2
  inj' a b h := by cases a <;> cases b <;> simp at h ⊢

/-- Evaluation of `RootPairing.Base.pglTwoCoroot` at `s : Bool`. -/
@[simp, grind =]
theorem pglTwoCoroot_apply (s : Bool) : pglTwoCoroot s = if s then 2 else -2 :=
  rfl

/-- Multiplication `LinearMap.mul ℤ ℤ : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ` is a perfect `ℤ`-bilinear pairing. -/
scoped instance instIsPerfPairMulInt : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := by
    refine ⟨fun x y h ↦ ?_, fun f ↦ ⟨f 1, ?_⟩⟩
    · simpa using congr($h 1)
    · ext
      simp
  bijective_right := by
    refine ⟨fun x y h ↦ ?_, fun f ↦ ⟨f 1, ?_⟩⟩
    · simpa using congr($h 1)
    · ext
      simp

/-- Explicit rank-`1` integral root pairing `RootPairing Bool ℤ ℤ ℤ` of the adjoint group `PGL₂`,
with weight lattice `ℤ`, coweight lattice `ℤ`, roots `±1`, coroots `±2` (`Q^∨ = 2ℤ`), bilinear
pairing `(m, n) ↦ m * n`, and reflection permutation `Equiv.boolNot`. -/
def pglTwoRootPairing : RootPairing Bool ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := pglTwoRoot
  coroot := pglTwoCoroot
  root_coroot_two i := by cases i <;> decide
  reflectionPerm _ := Equiv.boolNot
  reflectionPerm_root i j := by cases i <;> cases j <;> decide
  reflectionPerm_coroot i j := by cases i <;> cases j <;> decide

/-- The underlying bilinear pairing of `pglTwoRootPairing` is integer multiplication. -/
@[simp]
theorem pglTwoRootPairing_toLinearMap : pglTwoRootPairing.toLinearMap = LinearMap.mul ℤ ℤ :=
  rfl

/-- Evaluation of the root map of `pglTwoRootPairing` at `i : Bool`. -/
@[simp, grind =]
theorem pglTwoRootPairing_root (i : Bool) : pglTwoRootPairing.root i = if i then 1 else -1 :=
  rfl

/-- Evaluation of the coroot map of `pglTwoRootPairing` at `i : Bool`. -/
@[simp, grind =]
theorem pglTwoRootPairing_coroot (i : Bool) : pglTwoRootPairing.coroot i = if i then 2 else -2 :=
  rfl

/-- The `PGL₂` integral root pairing is crystallographic. -/
instance instIsCrystallographicPglTwoRootPairing : pglTwoRootPairing.IsCrystallographic :=
  inferInstance

/-- The `PGL₂` integral root pairing is reduced, since its only roots are `1` and `-1`. -/
instance instIsReducedPglTwoRootPairing : pglTwoRootPairing.IsReduced := by
  rw [RootPairing.isReduced_iff']
  intro i j hij _
  cases i <;> cases j <;> simp at hij ⊢

/-- Canonical base `{true}` (corresponding to the simple root `+1`) of `pglTwoRootPairing`. -/
noncomputable def pglTwoBase : pglTwoRootPairing.Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    decide
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    decide
  root_mem_or_neg_mem i := by
    cases i
    · right
      exact AddSubmonoid.subset_closure ⟨true, by simp, by decide⟩
    · left
      exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
  coroot_mem_or_neg_mem i := by
    cases i
    · right
      exact AddSubmonoid.subset_closure ⟨true, by simp, by decide⟩
    · left
      exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩

/-- The simple-root support of `pglTwoBase` is `{true}`. -/
@[simp]
theorem pglTwoBase_support : pglTwoBase.support = {true} :=
  rfl

/-- For the `PGL₂` base `{+1}`, twice the Weyl vector equals the single positive root `1 : ℤ`. -/
@[simp, grind =]
theorem twoWeylVector_pglTwoBase :
    TauCeti.twoWeylVector pglTwoRootPairing pglTwoBase = 1 := by
  have h1 : pglTwoRootPairing.coroot' true
      (TauCeti.twoWeylVector pglTwoRootPairing pglTwoBase) = 2 :=
    TauCeti.coroot'_twoWeylVector pglTwoRootPairing pglTwoBase (by simp)
  change TauCeti.twoWeylVector pglTwoRootPairing pglTwoBase * 2 = 2 at h1
  omega

/-- On `PGL₂`, `pglTwoBase.rootPariversity` vanishes on every coroot `±2`. -/
theorem pglTwoBase_rootPariversity_coroot (i : Bool) :
    pglTwoBase.rootPariversity (pglTwoRootPairing.coroot i) = 0 :=
  pglTwoBase.rootPariversity_coroot i

/-- On `PGL₂`, `pglTwoBase.rootPariversity` vanishes on the coroot sublattice `Q^∨ = 2ℤ`. -/
theorem pglTwoBase_rootPariversity_eq_zero_of_mem_corootSpan {x : ℤ}
    (hx : x ∈ pglTwoRootPairing.corootSpan ℤ) :
    pglTwoBase.rootPariversity x = 0 :=
  pglTwoBase.rootPariversity_eq_zero_of_mem_corootSpan hx

/-- On `PGL₂`, `pglTwoBase.rootPariversity` evaluates to `1` on the fundamental coweight `1 : ℤ`. -/
@[grind =]
theorem pglTwoBase_rootPariversity_one :
    pglTwoBase.rootPariversity (1 : ℤ) = 1 := by
  simp [rootPariversity_apply]

/-- On `PGL₂`, `pglTwoBase.rootPariversity` is non-zero on the fundamental coweight `1 : ℤ`. -/
theorem pglTwoBase_rootPariversity_one_ne_zero :
    pglTwoBase.rootPariversity (1 : ℤ) ≠ 0 := by
  rw [pglTwoBase_rootPariversity_one]
  exact one_ne_zero

end PGLTwoWitness

end RootPairing.Base

/-! ### Degree shifts, dual gradings, and coweight shifts of graded subobject families -/

namespace GradedSubmodule

section ShiftAndDual

variable {ιM N : Type*} [AddCommGroup ιM]

/-- Degree shift `(𝒜⟨k⟩)_i := 𝒜 (i - k)` of an `ιM`-graded family `𝒜 : ιM → N` by `k : ιM`. -/
def shift (𝒜 : ιM → N) (k : ιM) : ιM → N :=
  fun i ↦ 𝒜 (i - k)

/-- Definitional unfolding of `GradedSubmodule.shift`. -/
theorem shift_def (𝒜 : ιM → N) (k : ιM) :
    shift 𝒜 k = fun i ↦ 𝒜 (i - k) :=
  rfl

/-- Evaluation of the degree-shifted graded family `shift 𝒜 k` at degree `i`. -/
@[simp, grind =]
theorem shift_apply (𝒜 : ιM → N) (k i : ιM) :
    shift 𝒜 k i = 𝒜 (i - k) :=
  rfl

/-- Membership characterization for the degree-shifted graded family `shift 𝒜 k` at degree `i`. -/
@[grind =]
theorem mem_shift_iff {M : Type*} [SetLike N M] (𝒜 : ιM → N) (k i : ιM) (x : M) :
    x ∈ shift 𝒜 k i ↔ x ∈ 𝒜 (i - k) :=
  Iff.rfl

/-- Dual grading `(𝒜^∨)_i := 𝒜 (-i)` of an `ιM`-graded family `𝒜 : ιM → N`. -/
def dualGrading (𝒜 : ιM → N) : ιM → N :=
  fun i ↦ 𝒜 (-i)

/-- Definitional unfolding of `GradedSubmodule.dualGrading`. -/
theorem dualGrading_def (𝒜 : ιM → N) :
    dualGrading 𝒜 = fun i ↦ 𝒜 (-i) :=
  rfl

/-- Evaluation of the dual graded family `dualGrading 𝒜` at degree `i`. -/
@[simp, grind =]
theorem dualGrading_apply (𝒜 : ιM → N) (i : ιM) :
    dualGrading 𝒜 i = 𝒜 (-i) :=
  rfl

/-- Membership characterization for the dual graded family `dualGrading 𝒜` at degree `i`. -/
@[grind =]
theorem mem_dualGrading_iff {M : Type*} [SetLike N M] (𝒜 : ιM → N) (i : ιM) (x : M) :
    x ∈ dualGrading 𝒜 i ↔ x ∈ 𝒜 (-i) :=
  Iff.rfl

/-- Shifting a graded family by `0` is the identity. -/
@[simp, grind =]
theorem shift_zero (𝒜 : ιM → N) :
    shift 𝒜 0 = 𝒜 := by
  ext i
  simp

/-- Iterated degree shifts add their shift degrees: `(𝒜⟨k⟩)⟨l⟩ = 𝒜⟨k + l⟩`. -/
@[simp, grind =]
theorem shift_add (𝒜 : ιM → N) (k l : ιM) :
    shift (shift 𝒜 k) l = shift 𝒜 (k + l) := by
  ext i
  simp [sub_sub, add_comm]

/-- Shifting by `k` and then by `-k` recovers the original graded family. -/
@[grind =]
theorem shift_neg_cancel (𝒜 : ιM → N) (k : ιM) :
    shift (shift 𝒜 k) (-k) = 𝒜 := by
  rw [shift_add, add_neg_cancel, shift_zero]

/-- Dualizing the grading twice recovers the original graded family. -/
@[simp, grind =]
theorem dualGrading_dualGrading (𝒜 : ιM → N) :
    dualGrading (dualGrading 𝒜) = 𝒜 := by
  ext i
  simp

/-- Dualizing a shifted graded family shifts the dual grading by `-k`:
`(𝒜⟨k⟩)^∨ = (𝒜^∨)⟨-k⟩`. -/
theorem dualGrading_shift (𝒜 : ιM → N) (k : ιM) :
    dualGrading (shift 𝒜 k) = shift (dualGrading 𝒜) (-k) := by
  ext i
  simp [sub_eq_add_neg, add_comm]

/-- Degree shifts preserve graded scalar multiplication `SetLike.GradedSMul` whenever the degree
action `+ᵥ` associates with addition in `ιM`. -/
instance instGradedSMulShift {ιA S R M : Type*} [SetLike S R] [SetLike N M] [SMul R M]
    [VAdd ιA ιM] [VAddAssocClass ιA ιM ιM] (A : ιA → S) (𝒜 : ιM → N) [SetLike.GradedSMul A 𝒜]
    (k : ιM) :
    SetLike.GradedSMul A (shift 𝒜 k) where
  smul_mem {i j ai bj} hai hbj := by
    rw [shift_apply, sub_eq_add_neg, ← vadd_eq_add, vadd_assoc, vadd_eq_add, ← sub_eq_add_neg]
    exact SetLike.GradedSMul.smul_mem hai hbj

end ShiftAndDual

section CompleteLattice

variable {ιM N : Type*} [AddCommGroup ιM] [CompleteLattice N]

/-- Arbitrary suprema of a shifted graded family coincide with the supremum of the unshifted
family. -/
theorem iSup_shift (𝒜 : ιM → N) (k : ιM) :
    (⨆ i, shift 𝒜 k i) = ⨆ i, 𝒜 i :=
  Function.Surjective.iSup_comp (fun j ↦ ⟨j + k, add_sub_cancel_right j k⟩) 𝒜

/-- Arbitrary suprema of a dualized graded family coincide with the supremum of the original
family. -/
theorem iSup_dualGrading (𝒜 : ιM → N) :
    (⨆ i, dualGrading 𝒜 i) = ⨆ i, 𝒜 i :=
  neg_surjective.iSup_comp 𝒜

/-- A shifted graded family `shift 𝒜 k` is lattice-independent (`iSupIndep`) if and only if `𝒜` is
lattice-independent. -/
@[simp]
theorem completeLatticeIndependent_shift_iff (𝒜 : ιM → N) (k : ιM) :
    iSupIndep (shift 𝒜 k) ↔ iSupIndep 𝒜 :=
  ⟨fun h ↦ h.comp' (fun j ↦ ⟨j + k, add_sub_cancel_right j k⟩),
    fun h ↦ h.comp (sub_left_injective (b := k))⟩

/-- A dualized graded family `dualGrading 𝒜` is lattice-independent (`iSupIndep`) if and only if `𝒜`
is lattice-independent. -/
@[simp]
theorem completeLatticeIndependent_dualGrading_iff (𝒜 : ιM → N) :
    iSupIndep (dualGrading 𝒜) ↔ iSupIndep 𝒜 :=
  ⟨fun h ↦ h.comp' neg_surjective, fun h ↦ h.comp neg_injective⟩

end CompleteLattice

section CoweightShift

variable {W N : Type*} [AddCommMonoid W]

/-- Coweight shift `𝒜⟨twoRho μ⟩ : ℤ → N` of a `ℤ`-graded family `𝒜 : ℤ → N` at `μ : W` along an
additive homomorphism `twoRho : W →+ ℤ`. -/
def coweightShift (twoRho : W →+ ℤ) (𝒜 : ℤ → N) (μ : W) : ℤ → N :=
  shift 𝒜 (twoRho μ)

/-- Definitional unfolding of `GradedSubmodule.coweightShift`. -/
theorem coweightShift_def (twoRho : W →+ ℤ) (𝒜 : ℤ → N) (μ : W) :
    coweightShift twoRho 𝒜 μ = shift 𝒜 (twoRho μ) :=
  rfl

/-- Evaluation of the coweight-shifted graded family `coweightShift twoRho 𝒜 μ` at degree `i`. -/
@[simp, grind =]
theorem coweightShift_apply (twoRho : W →+ ℤ) (𝒜 : ℤ → N) (μ : W) (i : ℤ) :
    coweightShift twoRho 𝒜 μ i = 𝒜 (i - twoRho μ) :=
  rfl

/-- Membership characterization for `coweightShift twoRho 𝒜 μ` at degree `i`. -/
@[grind =]
theorem mem_coweightShift_iff {M : Type*} [SetLike N M] (twoRho : W →+ ℤ) (𝒜 : ℤ → N) (μ : W)
    (i : ℤ) (x : M) :
    x ∈ coweightShift twoRho 𝒜 μ i ↔ x ∈ 𝒜 (i - twoRho μ) :=
  Iff.rfl

/-- Coweight shift at `0 : W` is the identity on `ℤ`-graded families. -/
@[simp, grind =]
theorem coweightShift_zero (twoRho : W →+ ℤ) (𝒜 : ℤ → N) :
    coweightShift twoRho 𝒜 0 = 𝒜 := by
  rw [coweightShift_def, map_zero, shift_zero]

/-- Iterated coweight shifts compose additively in the coweight:
`(𝒜⟨twoRho μ⟩)⟨twoRho ν⟩ = 𝒜⟨twoRho (μ + ν)⟩`. -/
@[simp, grind =]
theorem coweightShift_add (twoRho : W →+ ℤ) (𝒜 : ℤ → N) (μ ν : W) :
    coweightShift twoRho (coweightShift twoRho 𝒜 μ) ν = coweightShift twoRho 𝒜 (μ + ν) := by
  rw [coweightShift_def, coweightShift_def, coweightShift_def, map_add, shift_add]

/-- Modulo `2`, shifting degree `i : ℤ` by `twoRho μ` translates its parity by
`GeometricSatake.dimensionPariversity twoRho μ`. -/
theorem intCast_sub_twoRho_eq_add_dimensionPariversity (twoRho : W →+ ℤ) (μ : W) (i : ℤ) :
    ((i - twoRho μ : ℤ) : ZMod 2) =
      (i : ZMod 2) + GeometricSatake.dimensionPariversity twoRho μ := by
  rw [Int.cast_sub, CharTwo.sub_eq_add, GeometricSatake.dimensionPariversity_apply]

end CoweightShift

end GradedSubmodule
