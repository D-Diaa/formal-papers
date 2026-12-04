module

public import PaperLib.NumberTheory.Selmer.Defs
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison

/-!
# Non-Homogeneous 1-Cocycles, Principal 1-Coboundaries, and Additive Selmer Subgroups

This module develops the algebraic degree-one inhomogeneous cochain formalism for a type `G`
acting on an additive commutative group `M`, bridges it with `Mathlib`'s low-degree group
cohomology predicates (`groupCohomology.IsCocycle₁`, `groupCohomology.IsCoboundary₁`) and
`TauCeti`'s continuous cochain complex (`TauCeti.ContCohomology.d0`, `d1`, `Z1`, `B1`, `H1`),
constructs the explicit algebraic first cohomology group and `R`-module `FirstCohomology G M`
together with its four-term invariant-cocycle-cohomology exact sequence and discrete-topology
comparison with `TauCeti.ContCohomology.H1 G M`, and bridges single-map and indexed additive Selmer
subgroups and `TauCeti.ContCohomology.SelmerStructure` to `LinearSelmerStructure ℤ`.

## Main declarations

* `NumberTheory.IsOneCocycle`, `NumberTheory.IsOneCocycle.map_one`,
  `NumberTheory.IsOneCocycle.smul_map_inv`, `NumberTheory.IsOneCocycle.map_inv`: the inhomogeneous
  1-cocycle predicate `∀ g h : G, c (g * h) = c g + g • c h` and its identity and inversion laws.
* `NumberTheory.oneCocycleAddSubgroup`, `NumberTheory.oneCocycleAddSubgroup_eq_ker_d1`,
  `NumberTheory.oneCocycleSubmodule`: additive subgroup and `R`-submodule of 1-cocycles
  `Z¹(G, M) ≤ (G → M)` bridged to `(TauCeti.ContCohomology.d1 G M).ker`.
* `NumberTheory.principalOneCoboundary`, `NumberTheory.principalOneCoboundaryHom`,
  `NumberTheory.principalOneCoboundaryLinearMap`: the degree-0 coboundary map
  `m ↦ (g ↦ g • m - m)` backed directly by `TauCeti.ContCohomology.d0`.
* `NumberTheory.oneCoboundaryAddSubgroup`, `NumberTheory.oneCoboundarySubmodule`: additive subgroup
  and `R`-submodule `B¹(G, M) ≤ (G → M)` of principal 1-coboundaries, bridged to
  `TauCeti.ContCohomology.B1` and `FixedPoints.addSubgroup`.
* `NumberTheory.fixedPointsSubmodule`: the `R`-submodule `M^G ≤ M` of `G`-invariant elements when
  the `G`-action commutes with `R`-scalars.
* `NumberTheory.coboundaryToOneCocycleHom`, `NumberTheory.coboundaryToOneCocycleLinearMap`: the
  corestricted coboundary maps `M →+ Z¹(G, M)` and `M →ₗ[R] Z¹(G, M)`.
* `NumberTheory.FirstCohomology`, `NumberTheory.instModuleFirstCohomology`,
  `NumberTheory.firstCohomologyMk`, `NumberTheory.firstCohomologyLinearMk`: explicit algebraic
  quotient `Z¹(G, M) ⧸ B¹(G, M)`, its `R`-module structure over a ring `R`, and its additive and
  `R`-linear class projections.
* `NumberTheory.fixedPoints_subtype_injective`,
  `NumberTheory.exact_fixedPoints_coboundaryToOneCocycleHom`,
  `NumberTheory.exact_coboundaryToOneCocycleHom_firstCohomologyMk`,
  `NumberTheory.firstCohomology_fourTerm_exact`,
  `NumberTheory.firstCohomology_linear_fourTerm_exact`: exactness of the four-term sequence
  `0 → M^G → M → Z¹(G, M) → H¹(G, M) → 0` for additive groups and `R`-modules.
* `NumberTheory.oneCocycleAddSubgroup_eq_Z1`,
  `NumberTheory.firstCohomologyAddEquivContCohomologyH1`: discrete-topology identifications
  `Z¹(G, M) = TauCeti.ContCohomology.Z1 G M` and
  `FirstCohomology G M ≃+ TauCeti.ContCohomology.H1 G M`.
* `NumberTheory.selmerAddSubgroup`, `NumberTheory.tateShafarevichAddSubgroup`,
  `NumberTheory.selmerQuotientAddHom`,
  `NumberTheory.iInf_selmerAddSubgroup_eq_iInf_ker_selmerQuotientAddHom`,
  `NumberTheory.iInf_tateShafarevichAddSubgroup_le_iInf_selmerAddSubgroup`,
  `NumberTheory.toAddSubgroup_selmerModule_int_eq_iInf_selmerAddSubgroup`,
  `NumberTheory.toAddSubgroup_tateShafarevichModule_int_eq_iInf`,
  `NumberTheory.contCohomology_selmerGroup_eq_iInf_selmerAddSubgroup`,
  `TauCeti.ContCohomology.SelmerStructure.toLinearSelmerStructure`,
  `NumberTheory.toAddSubgroup_selmerModule_toLinearSelmerStructure`,
  `NumberTheory.toAddSubgroup_tateShafarevichModule_localization`: single-map and indexed additive
  Selmer and Tate–Shafarevich subgroups, local obstruction quotient maps, and bridges connecting
  `TauCeti.ContCohomology.SelmerStructure` and `NumberTheory.LinearSelmerStructure ℤ`.
-/

@[expose] public section

namespace NumberTheory

section IsOneCocycle

section Basic

variable (G M : Type*) [Mul G] [AddCommGroup M] [SMul G M]

/-- A function `c : G → M` is an inhomogeneous 1-cocycle if `c (g * h) = c g + g • c h` for all
`g, h : G`. -/
def IsOneCocycle (c : G → M) : Prop :=
  ∀ g h : G, c (g * h) = c g + g • c h

variable {G M}

/-- Definitional characterization of the inhomogeneous 1-cocycle predicate `IsOneCocycle`. -/
theorem isOneCocycle_def (c : G → M) :
    IsOneCocycle G M c ↔ ∀ g h : G, c (g * h) = c g + g • c h := Iff.rfl

/-- A cochain `c : G → M` satisfies `IsOneCocycle G M c` if and only if
`c (g * h) = c g + g • c h` for all `g, h : G`. -/
@[simp, grind =]
theorem isOneCocycle_iff {c : G → M} :
    IsOneCocycle G M c ↔ ∀ g h : G, c (g * h) = c g + g • c h := Iff.rfl

/-- `IsOneCocycle` agrees with `Mathlib`'s `groupCohomology.IsCocycle₁` up to commutativity of
addition in `M`. -/
theorem isOneCocycle_iff_isCocycle₁ {c : G → M} :
    IsOneCocycle G M c ↔ groupCohomology.IsCocycle₁ c :=
  forall₂_congr fun _ _ ↦ by rw [add_comm]

/-- Under a trivial scalar action, 1-cocycles are precisely functions sending multiplication to
addition. -/
theorem isOneCocycle_iff_map_mul_of_smul_eq_self (htriv : ∀ (g : G) (m : M), g • m = m)
    {c : G → M} : IsOneCocycle G M c ↔ ∀ g h : G, c (g * h) = c g + c h :=
  forall₂_congr fun g h ↦ by rw [htriv g (c h)]

end Basic

section Monoid

variable {G M : Type*} [Monoid G] [AddCommGroup M] [MulAction G M]

/-- An inhomogeneous 1-cocycle on a monoid vanishes at the identity element. -/
theorem IsOneCocycle.map_one {c : G → M} (hc : IsOneCocycle G M c) : c 1 = 0 :=
  groupCohomology.map_one_of_isCocycle₁ (isOneCocycle_iff_isCocycle₁.1 hc)

end Monoid

section Group

variable {G M : Type*} [Group G] [AddCommGroup M] [MulAction G M]

/-- Inversion identity `g • c g⁻¹ = -c g` for an inhomogeneous 1-cocycle on a group. -/
theorem IsOneCocycle.smul_map_inv {c : G → M} (hc : IsOneCocycle G M c) (g : G) :
    g • c g⁻¹ = -c g :=
  groupCohomology.map_inv_of_isCocycle₁ (isOneCocycle_iff_isCocycle₁.1 hc) g

/-- Inversion identity `c g⁻¹ = -(g⁻¹ • c g)` for an inhomogeneous 1-cocycle on a group. -/
theorem IsOneCocycle.map_inv {c : G → M} (hc : IsOneCocycle G M c) (g : G) :
    c g⁻¹ = -(g⁻¹ • c g) :=
  eq_neg_of_add_eq_zero_left <| by simpa [hc.map_one] using (hc g⁻¹ g).symm

end Group

section DistribSMul

variable {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M]

/-- The zero cochain is a 1-cocycle. -/
theorem isOneCocycle_zero : IsOneCocycle G M (0 : G → M) := fun _ _ ↦ by simp

/-- Pointwise sum of two 1-cocycles is a 1-cocycle. -/
theorem IsOneCocycle.add {c₁ c₂ : G → M} (h₁ : IsOneCocycle G M c₁)
    (h₂ : IsOneCocycle G M c₂) : IsOneCocycle G M (c₁ + c₂) := fun g h ↦ by
  simp only [Pi.add_apply, h₁ g h, h₂ g h, smul_add]; abel

/-- Pointwise negation of a 1-cocycle is a 1-cocycle. -/
theorem IsOneCocycle.neg {c : G → M} (hc : IsOneCocycle G M c) : IsOneCocycle G M (-c) :=
  fun g h ↦ by simp only [Pi.neg_apply, hc g h, smul_neg]; abel

/-- Pointwise difference of two 1-cocycles is a 1-cocycle. -/
theorem IsOneCocycle.sub {c₁ c₂ : G → M} (h₁ : IsOneCocycle G M c₁)
    (h₂ : IsOneCocycle G M c₂) : IsOneCocycle G M (c₁ - c₂) := fun g h ↦ by
  simp only [Pi.sub_apply, h₁ g h, h₂ g h, smul_sub]; abel

/-- Scalar multiple of a 1-cocycle by a commuting scalar is a 1-cocycle. -/
theorem IsOneCocycle.smul {R : Type*} [Semiring R] [Module R M] [SMulCommClass G R M]
    (r : R) {c : G → M} (hc : IsOneCocycle G M c) : IsOneCocycle G M (r • c) := fun g h ↦ by
  simp only [Pi.smul_apply, hc g h, smul_add, smul_comm g r (c h)]

variable (G M) in
/-- The additive subgroup `Z¹(G, M) ≤ (G → M)` of inhomogeneous 1-cocycles. -/
def oneCocycleAddSubgroup : AddSubgroup (G → M) where
  carrier := {c | IsOneCocycle G M c}
  zero_mem' := isOneCocycle_zero
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' hc := hc.neg

variable (G M) in
/-- Underlying set characterization of `oneCocycleAddSubgroup G M`. -/
theorem oneCocycleAddSubgroup_def :
    (oneCocycleAddSubgroup G M : Set (G → M)) = {c | IsOneCocycle G M c} := rfl

/-- Membership in `oneCocycleAddSubgroup G M` is equivalent to `IsOneCocycle G M`. -/
@[simp, grind =]
theorem mem_oneCocycleAddSubgroup_iff {c : G → M} :
    c ∈ oneCocycleAddSubgroup G M ↔ IsOneCocycle G M c := Iff.rfl

/-- `oneCocycleAddSubgroup` agrees with the kernel of `TauCeti.ContCohomology.d1`. -/
theorem oneCocycleAddSubgroup_eq_ker_d1 :
    oneCocycleAddSubgroup G M = (TauCeti.ContCohomology.d1 G M).ker := by
  ext c
  rw [mem_oneCocycleAddSubgroup_iff, AddMonoidHom.mem_ker,
    TauCeti.ContCohomology.d1_apply_eq_zero_iff, isOneCocycle_iff_isCocycle₁]

end DistribSMul

section Submodule

variable (R G M : Type*) [Semiring R] [Mul G] [AddCommGroup M] [Module R M]
  [DistribSMul G M] [SMulCommClass G R M]

/-- The `R`-submodule `Z¹(G, M) ≤ (G → M)` of 1-cocycles when the `G`-action commutes with
`R`-scalars. -/
def oneCocycleSubmodule : Submodule R (G → M) where
  carrier := {c | IsOneCocycle G M c}
  zero_mem' := isOneCocycle_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hc := hc.smul r

/-- Underlying set characterization of `oneCocycleSubmodule R G M`. -/
theorem oneCocycleSubmodule_def :
    (oneCocycleSubmodule R G M : Set (G → M)) = {c | IsOneCocycle G M c} := rfl

variable {R G M}

/-- Membership in `oneCocycleSubmodule R G M` is equivalent to `IsOneCocycle G M`. -/
@[simp, grind =]
theorem mem_oneCocycleSubmodule_iff {c : G → M} :
    c ∈ oneCocycleSubmodule R G M ↔ IsOneCocycle G M c := Iff.rfl

end Submodule

/-- The underlying additive subgroup of `oneCocycleSubmodule R G M` is
`oneCocycleAddSubgroup G M`. -/
@[simp]
theorem oneCocycleSubmodule_toAddSubgroup {R G M : Type*} [Ring R] [Mul G] [AddCommGroup M]
    [Module R M] [DistribSMul G M] [SMulCommClass G R M] :
    (oneCocycleSubmodule R G M).toAddSubgroup = oneCocycleAddSubgroup G M := rfl

end IsOneCocycle

section Coboundary

section SMul

variable (G : Type*) {M : Type*} [AddCommGroup M] [SMul G M]

/-- The principal 1-coboundary `g ↦ g • m - m` associated to `m : M`. -/
def principalOneCoboundary (m : M) (g : G) : M :=
  g • m - m

/-- Definitional equation for `principalOneCoboundary G m`. -/
theorem principalOneCoboundary_def (m : M) :
    principalOneCoboundary G m = fun g ↦ g • m - m := rfl

variable {G}

/-- Evaluating `principalOneCoboundary G m` at `g : G` yields `g • m - m`. -/
@[simp, grind =]
theorem principalOneCoboundary_apply (m : M) (g : G) :
    principalOneCoboundary G m g = g • m - m := rfl

/-- `principalOneCoboundary G m` vanishes if and only if `m` is fixed by every `g : G`. -/
@[simp, grind =]
theorem principalOneCoboundary_eq_zero_iff {m : M} :
    principalOneCoboundary G m = 0 ↔ ∀ g : G, g • m = m := by
  simp [funext_iff, sub_eq_zero]

/-- Under a trivial scalar action, every principal 1-coboundary vanishes. -/
theorem principalOneCoboundary_eq_zero_of_smul_eq_self
    (htriv : ∀ (g : G) (m : M), g • m = m) (m : M) :
    principalOneCoboundary G m = 0 :=
  principalOneCoboundary_eq_zero_iff.2 fun g ↦ htriv g m

end SMul

section DistribSMul

variable (G M : Type*) [AddCommGroup M] [DistribSMul G M]

/-- The degree-0 coboundary additive homomorphism `d⁰ : M →+ (G → M)` sending `m` to
`principalOneCoboundary G m`, backed directly by `TauCeti.ContCohomology.d0`. -/
def principalOneCoboundaryHom : M →+ (G → M) :=
  TauCeti.ContCohomology.d0 G M

/-- As a function `M → (G → M)`, `principalOneCoboundaryHom G M` agrees with
`principalOneCoboundary G`. -/
theorem principalOneCoboundaryHom_def :
    (principalOneCoboundaryHom G M : M → (G → M)) = principalOneCoboundary G := by
  funext m g
  exact TauCeti.ContCohomology.d0_apply m g

variable {G M}

/-- Evaluating `principalOneCoboundaryHom G M m` at `g : G` yields `g • m - m`. -/
@[simp, grind =]
theorem principalOneCoboundaryHom_apply (m : M) (g : G) :
    principalOneCoboundaryHom G M m g = g • m - m :=
  TauCeti.ContCohomology.d0_apply m g

/-- `principalOneCoboundaryHom G M m` vanishes if and only if `m` is fixed by every `g : G`. -/
@[simp, grind =]
theorem principalOneCoboundaryHom_eq_zero_iff {m : M} :
    principalOneCoboundaryHom G M m = 0 ↔ ∀ g : G, g • m = m := by
  simp [funext_iff, sub_eq_zero]

/-- `principalOneCoboundaryHom` agrees with `TauCeti.ContCohomology.d0`. -/
theorem principalOneCoboundaryHom_eq_d0 :
    principalOneCoboundaryHom G M = TauCeti.ContCohomology.d0 G M := rfl

/-- Under a trivial scalar action, the coboundary homomorphism vanishes. -/
theorem principalOneCoboundaryHom_eq_zero_of_smul_eq_self
    (htriv : ∀ (g : G) (m : M), g • m = m) :
    principalOneCoboundaryHom G M = 0 :=
  TauCeti.ContCohomology.d0_eq_zero_of_smul_eq_self htriv

variable (G M) in
/-- The additive subgroup `B¹(G, M) ≤ (G → M)` of principal 1-coboundaries. -/
def oneCoboundaryAddSubgroup : AddSubgroup (G → M) :=
  (principalOneCoboundaryHom G M).range

variable (G M) in
/-- Definitional equation for `oneCoboundaryAddSubgroup G M`. -/
theorem oneCoboundaryAddSubgroup_def :
    oneCoboundaryAddSubgroup G M = (principalOneCoboundaryHom G M).range := rfl

/-- A cochain `c : G → M` lies in `oneCoboundaryAddSubgroup G M` if and only if it equals
`principalOneCoboundary G m` for some `m : M`. -/
@[simp, grind =]
theorem mem_oneCoboundaryAddSubgroup_iff {c : G → M} :
    c ∈ oneCoboundaryAddSubgroup G M ↔ ∃ m : M, principalOneCoboundary G m = c := by
  simp [oneCoboundaryAddSubgroup, funext_iff]

/-- `oneCoboundaryAddSubgroup` agrees with `TauCeti.ContCohomology.B1`. -/
theorem oneCoboundaryAddSubgroup_eq_B1 :
    oneCoboundaryAddSubgroup G M = TauCeti.ContCohomology.B1 G M := by
  ext c
  simp [TauCeti.ContCohomology.mem_B1_iff, groupCohomology.IsCoboundary₁, funext_iff]

/-- Membership in `oneCoboundaryAddSubgroup` is equivalent to `groupCohomology.IsCoboundary₁`. -/
theorem mem_oneCoboundaryAddSubgroup_iff_isCoboundary₁ {c : G → M} :
    c ∈ oneCoboundaryAddSubgroup G M ↔ groupCohomology.IsCoboundary₁ c := by
  rw [oneCoboundaryAddSubgroup_eq_B1, TauCeti.ContCohomology.mem_B1_iff]

/-- Under a trivial scalar action, the subgroup of principal 1-coboundaries is trivial. -/
theorem oneCoboundaryAddSubgroup_eq_bot_of_smul_eq_self
    (htriv : ∀ (g : G) (m : M), g • m = m) :
    oneCoboundaryAddSubgroup G M = ⊥ := by
  rw [oneCoboundaryAddSubgroup_eq_B1]
  exact TauCeti.ContCohomology.B1_eq_bot_of_smul_eq_self htriv

/-- The kernel of `principalOneCoboundaryHom` consists precisely of the `G`-fixed elements of
`M`. -/
@[grind =]
theorem mem_ker_principalOneCoboundaryHom_iff {m : M} :
    m ∈ (principalOneCoboundaryHom G M).ker ↔ ∀ g : G, g • m = m := by
  simp

end DistribSMul

section LinearMap

variable (R G M : Type*) [Semiring R] [AddCommGroup M] [Module R M]
  [DistribSMul G M] [SMulCommClass G R M]

/-- The degree-0 coboundary `R`-linear map `M →ₗ[R] (G → M)` when the `G`-action commutes with
`R`-scalars. -/
def principalOneCoboundaryLinearMap : M →ₗ[R] (G → M) where
  toAddHom := (principalOneCoboundaryHom G M).toAddHom
  map_smul' r m := by ext g; simp [smul_sub, smul_comm g r m]

/-- As a function `M → (G → M)`, `principalOneCoboundaryLinearMap R G M` agrees with
`principalOneCoboundary G`. -/
theorem principalOneCoboundaryLinearMap_def :
    (principalOneCoboundaryLinearMap R G M : M → (G → M)) = principalOneCoboundary G :=
  principalOneCoboundaryHom_def G M

/-- The `R`-submodule `B¹(G, M) ≤ (G → M)` of principal 1-coboundaries when `G` commutes with
`R`-scalars. -/
def oneCoboundarySubmodule : Submodule R (G → M) :=
  LinearMap.range (principalOneCoboundaryLinearMap R G M)

/-- Definitional equation for `oneCoboundarySubmodule R G M`. -/
theorem oneCoboundarySubmodule_def :
    oneCoboundarySubmodule R G M = LinearMap.range (principalOneCoboundaryLinearMap R G M) := rfl

variable {R G M}

/-- Evaluating `principalOneCoboundaryLinearMap R G M m` at `g : G` yields `g • m - m`. -/
@[simp, grind =]
theorem principalOneCoboundaryLinearMap_apply (m : M) (g : G) :
    principalOneCoboundaryLinearMap R G M m g = g • m - m :=
  principalOneCoboundaryHom_apply m g

/-- Under a trivial scalar action, the `R`-linear coboundary map vanishes. -/
theorem principalOneCoboundaryLinearMap_eq_zero_of_smul_eq_self
    (htriv : ∀ (g : G) (m : M), g • m = m) :
    principalOneCoboundaryLinearMap R G M = 0 := by
  ext m g; simp [htriv g m]

/-- A cochain `c : G → M` lies in `oneCoboundarySubmodule R G M` if and only if it equals
`principalOneCoboundary G m` for some `m : M`. -/
@[simp, grind =]
theorem mem_oneCoboundarySubmodule_iff {c : G → M} :
    c ∈ oneCoboundarySubmodule R G M ↔ ∃ m : M, principalOneCoboundary G m = c := by
  simp [oneCoboundarySubmodule, funext_iff]

/-- Under a trivial scalar action, the `R`-submodule of principal 1-coboundaries is trivial. -/
theorem oneCoboundarySubmodule_eq_bot_of_smul_eq_self
    (htriv : ∀ (g : G) (m : M), g • m = m) :
    oneCoboundarySubmodule R G M = ⊥ :=
  LinearMap.range_eq_bot.2 (principalOneCoboundaryLinearMap_eq_zero_of_smul_eq_self htriv)

end LinearMap

/-- The underlying additive subgroup of `oneCoboundarySubmodule R G M` is
`oneCoboundaryAddSubgroup G M`. -/
@[simp]
theorem oneCoboundarySubmodule_toAddSubgroup {R G M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [DistribSMul G M] [SMulCommClass G R M] :
    (oneCoboundarySubmodule R G M).toAddSubgroup = oneCoboundaryAddSubgroup G M := rfl

section DistribMulAction

variable {G M : Type*} [Monoid G] [AddCommGroup M] [DistribMulAction G M]

/-- Every principal 1-coboundary is an inhomogeneous 1-cocycle. -/
theorem isOneCocycle_principalOneCoboundary (m : M) :
    IsOneCocycle G M (principalOneCoboundary G m) := by
  have h : principalOneCoboundary G m = TauCeti.ContCohomology.d0 G M m :=
    (congrFun (principalOneCoboundaryHom_def G M) m).symm
  rw [h, isOneCocycle_iff_isCocycle₁, ← TauCeti.ContCohomology.d1_apply_eq_zero_iff]
  exact TauCeti.ContCohomology.d1_comp_d0_apply m

variable (G M) in
/-- Principal 1-coboundaries form a subgroup of 1-cocycles: `B¹(G, M) ≤ Z¹(G, M)`. -/
theorem oneCoboundaryAddSubgroup_le_oneCocycleAddSubgroup :
    oneCoboundaryAddSubgroup G M ≤ oneCocycleAddSubgroup G M := by
  rw [oneCocycleAddSubgroup_eq_ker_d1]
  rintro c ⟨m, rfl⟩
  exact TauCeti.ContCohomology.d1_comp_d0_apply m

variable (G M) in
/-- The kernel of `principalOneCoboundaryHom` equals `FixedPoints.addSubgroup G M`. -/
theorem ker_principalOneCoboundaryHom_eq_fixedPoints :
    (principalOneCoboundaryHom G M).ker = FixedPoints.addSubgroup G M := by
  ext m; simp [FixedPoints.mem_addSubgroup]

end DistribMulAction

section DistribMulActionSubmodule

variable (R G M : Type*) [Semiring R] [Monoid G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- Principal 1-coboundaries form an `R`-submodule of 1-cocycles: `B¹(G, M) ≤ Z¹(G, M)` as
`R`-submodules of `G → M`. -/
theorem oneCoboundarySubmodule_le_oneCocycleSubmodule :
    oneCoboundarySubmodule R G M ≤ oneCocycleSubmodule R G M := by
  rintro c ⟨m, rfl⟩
  exact oneCoboundaryAddSubgroup_le_oneCocycleAddSubgroup G M ⟨m, rfl⟩

/-- The `R`-submodule `M^G ≤ M` of `G`-invariant elements when the `G`-action commutes with
`R`-scalars. -/
def fixedPointsSubmodule : Submodule R M where
  carrier := MulAction.fixedPoints G M
  zero_mem' := by simp
  add_mem' ha hb g := by
    simp [smul_add, MulAction.mem_fixedPoints.1 ha g, MulAction.mem_fixedPoints.1 hb g]
  smul_mem' r _ ha g := by rw [smul_comm, MulAction.mem_fixedPoints.1 ha g]

/-- Underlying set characterization of `fixedPointsSubmodule R G M`. -/
theorem fixedPointsSubmodule_def :
    (fixedPointsSubmodule R G M : Set M) = MulAction.fixedPoints G M := rfl

variable {R G M} in
/-- An element `m : M` lies in `fixedPointsSubmodule R G M` if and only if `g • m = m` for every
`g : G`. -/
@[simp, grind =]
theorem mem_fixedPointsSubmodule_iff {m : M} :
    m ∈ fixedPointsSubmodule R G M ↔ ∀ g : G, g • m = m := Iff.rfl

/-- The kernel of `principalOneCoboundaryLinearMap` equals `fixedPointsSubmodule R G M`. -/
theorem ker_principalOneCoboundaryLinearMap_eq_fixedPointsSubmodule :
    LinearMap.ker (principalOneCoboundaryLinearMap R G M) = fixedPointsSubmodule R G M := by
  ext m; simp [funext_iff, sub_eq_zero]

end DistribMulActionSubmodule

/-- The underlying additive subgroup of `fixedPointsSubmodule R G M` is
`FixedPoints.addSubgroup G M`. -/
@[simp]
theorem fixedPointsSubmodule_toAddSubgroup {R G M : Type*} [Ring R] [Monoid G] [AddCommGroup M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    (fixedPointsSubmodule R G M).toAddSubgroup = FixedPoints.addSubgroup G M := rfl

end Coboundary

section FirstCohomology

section Additive

variable (G M : Type*) [Monoid G] [AddCommGroup M] [DistribMulAction G M]

/-- The corestricted coboundary additive homomorphism `∂₁ : M →+ Z¹(G, M)` sending `m` to
`principalOneCoboundary G m` viewed inside `oneCocycleAddSubgroup G M`. -/
def coboundaryToOneCocycleHom : M →+ oneCocycleAddSubgroup G M :=
  (principalOneCoboundaryHom G M).codRestrict (oneCocycleAddSubgroup G M)
    (fun m ↦ oneCoboundaryAddSubgroup_le_oneCocycleAddSubgroup G M ⟨m, rfl⟩)

/-- Definitional equation for `coboundaryToOneCocycleHom G M`. -/
theorem coboundaryToOneCocycleHom_def :
    coboundaryToOneCocycleHom G M =
      (principalOneCoboundaryHom G M).codRestrict (oneCocycleAddSubgroup G M)
        (fun m ↦ oneCoboundaryAddSubgroup_le_oneCocycleAddSubgroup G M ⟨m, rfl⟩) := rfl

/-- The kernel of `coboundaryToOneCocycleHom` equals `FixedPoints.addSubgroup G M`. -/
theorem ker_coboundaryToOneCocycleHom :
    (coboundaryToOneCocycleHom G M).ker = FixedPoints.addSubgroup G M := by
  ext m
  rw [AddMonoidHom.mem_ker, FixedPoints.mem_addSubgroup, Subtype.ext_iff]
  exact principalOneCoboundaryHom_eq_zero_iff

/-- The range of `coboundaryToOneCocycleHom` is `oneCoboundaryAddSubgroup G M` viewed as an
additive subgroup of `oneCocycleAddSubgroup G M`. -/
theorem range_coboundaryToOneCocycleHom :
    (coboundaryToOneCocycleHom G M).range =
      (oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M) := by
  ext c; exact exists_congr fun _ ↦ Subtype.ext_iff

/-- Explicit algebraic first cohomology group `H¹(G, M) = Z¹(G, M) ⧸ B¹(G, M)`. -/
def FirstCohomology : Type _ :=
  oneCocycleAddSubgroup G M ⧸
    (oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M)

/-- Additive commutative group structure on `FirstCohomology G M`. -/
instance instAddCommGroupFirstCohomology : AddCommGroup (FirstCohomology G M) :=
  inferInstanceAs (AddCommGroup (oneCocycleAddSubgroup G M ⧸
    (oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M)))

/-- The canonical quotient homomorphism `Z¹(G, M) →+ H¹(G, M)`. -/
def firstCohomologyMk : oneCocycleAddSubgroup G M →+ FirstCohomology G M :=
  QuotientAddGroup.mk'
    ((oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M))

/-- Definitional equation for `firstCohomologyMk G M`. -/
theorem firstCohomologyMk_def :
    firstCohomologyMk G M =
      QuotientAddGroup.mk'
        ((oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M)) := rfl

/-- The kernel of `firstCohomologyMk` is `oneCoboundaryAddSubgroup G M` viewed inside
`oneCocycleAddSubgroup G M`. -/
theorem ker_firstCohomologyMk :
    (firstCohomologyMk G M).ker =
      (oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M) :=
  QuotientAddGroup.ker_mk' _

/-- The kernel of `firstCohomologyMk` equals the range of `coboundaryToOneCocycleHom`. -/
theorem ker_firstCohomologyMk_eq_range_coboundaryToOneCocycleHom :
    (firstCohomologyMk G M).ker = (coboundaryToOneCocycleHom G M).range := by
  rw [ker_firstCohomologyMk, range_coboundaryToOneCocycleHom]

variable {G M}

/-- Coercing `coboundaryToOneCocycleHom G M m` to `G → M` yields `principalOneCoboundary G m`. -/
@[simp, grind =]
theorem coe_coboundaryToOneCocycleHom_apply (m : M) :
    (coboundaryToOneCocycleHom G M m : G → M) = principalOneCoboundary G m :=
  congrFun (principalOneCoboundaryHom_def G M) m

/-- Evaluating `coboundaryToOneCocycleHom G M m` at `g : G` yields `g • m - m`. -/
@[grind =]
theorem coboundaryToOneCocycleHom_apply_apply (m : M) (g : G) :
    (coboundaryToOneCocycleHom G M m : G → M) g = g • m - m :=
  principalOneCoboundaryHom_apply m g

/-- A 1-cocycle represents the zero cohomology class in `FirstCohomology G M` if and only if it is
a principal 1-coboundary. -/
@[simp, grind =]
theorem firstCohomologyMk_eq_zero_iff {c : oneCocycleAddSubgroup G M} :
    firstCohomologyMk G M c = 0 ↔ (c : G → M) ∈ oneCoboundaryAddSubgroup G M := by
  change QuotientAddGroup.mk' _ c = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

/-- Explicit existential characterization of trivial classes in `FirstCohomology G M`. -/
theorem firstCohomologyMk_eq_zero_iff_exists {c : oneCocycleAddSubgroup G M} :
    firstCohomologyMk G M c = 0 ↔ ∃ m : M, ∀ g : G, (c : G → M) g = g • m - m := by
  rw [firstCohomologyMk_eq_zero_iff, mem_oneCoboundaryAddSubgroup_iff]
  exact exists_congr fun m ↦ by simp [funext_iff, eq_comm]

/-- Two 1-cocycles represent the same cohomology class in `FirstCohomology G M` if and only if
their difference is a principal 1-coboundary. -/
theorem firstCohomologyMk_eq_iff {c₁ c₂ : oneCocycleAddSubgroup G M} :
    firstCohomologyMk G M c₁ = firstCohomologyMk G M c₂ ↔
      (c₁ - c₂ : G → M) ∈ oneCoboundaryAddSubgroup G M := by
  rw [← sub_eq_zero, ← map_sub, firstCohomologyMk_eq_zero_iff, AddSubgroup.coe_sub]

/-- The cohomology class map `firstCohomologyMk` is surjective. -/
theorem firstCohomologyMk_surjective : Function.Surjective (firstCohomologyMk G M) :=
  QuotientAddGroup.mk'_surjective _

/-- Inclusion of `FixedPoints.addSubgroup G M` into `M` is injective. -/
theorem fixedPoints_subtype_injective :
    Function.Injective (FixedPoints.addSubgroup G M).subtype :=
  AddSubgroup.subtype_injective _

/-- Exactness at `M` of `M^G → M → Z¹(G, M)`. -/
theorem exact_fixedPoints_coboundaryToOneCocycleHom :
    Function.Exact (FixedPoints.addSubgroup G M).subtype (coboundaryToOneCocycleHom G M) := by
  intro m; rw [← AddMonoidHom.mem_ker, ker_coboundaryToOneCocycleHom]
  exact ⟨fun hm ↦ ⟨⟨m, hm⟩, rfl⟩, by rintro ⟨⟨_, hm⟩, rfl⟩; exact hm⟩

/-- Exactness at `Z¹(G, M)` of `M → Z¹(G, M) → H¹(G, M)`. -/
theorem exact_coboundaryToOneCocycleHom_firstCohomologyMk :
    Function.Exact (coboundaryToOneCocycleHom G M) (firstCohomologyMk G M) := by
  intro c
  rw [← AddMonoidHom.mem_ker, ker_firstCohomologyMk_eq_range_coboundaryToOneCocycleHom]; rfl

variable (G M) in
/-- Four-term exactness of `0 → M^G → M → Z¹(G, M) → H¹(G, M) → 0` for additive groups. -/
theorem firstCohomology_fourTerm_exact :
    Function.Injective (FixedPoints.addSubgroup G M).subtype ∧
      Function.Exact (FixedPoints.addSubgroup G M).subtype (coboundaryToOneCocycleHom G M) ∧
      Function.Exact (coboundaryToOneCocycleHom G M) (firstCohomologyMk G M) ∧
      Function.Surjective (firstCohomologyMk G M) :=
  ⟨fixedPoints_subtype_injective, exact_fixedPoints_coboundaryToOneCocycleHom,
    exact_coboundaryToOneCocycleHom_firstCohomologyMk, firstCohomologyMk_surjective⟩

end Additive

section SemiringModule

variable (R G M : Type*) [Semiring R] [Monoid G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- The corestricted `R`-linear coboundary map `∂₁ : M →ₗ[R] Z¹(G, M)` when the `G`-action
commutes with `R`-scalars. -/
def coboundaryToOneCocycleLinearMap : M →ₗ[R] oneCocycleSubmodule R G M :=
  (principalOneCoboundaryLinearMap R G M).codRestrict (oneCocycleSubmodule R G M)
    (fun m ↦ oneCoboundarySubmodule_le_oneCocycleSubmodule R G M ⟨m, rfl⟩)

/-- Definitional equation for `coboundaryToOneCocycleLinearMap R G M`. -/
theorem coboundaryToOneCocycleLinearMap_def :
    coboundaryToOneCocycleLinearMap R G M =
      (principalOneCoboundaryLinearMap R G M).codRestrict (oneCocycleSubmodule R G M)
        (fun m ↦ oneCoboundarySubmodule_le_oneCocycleSubmodule R G M ⟨m, rfl⟩) := rfl

/-- The kernel of `coboundaryToOneCocycleLinearMap` equals `fixedPointsSubmodule R G M`. -/
theorem ker_coboundaryToOneCocycleLinearMap :
    LinearMap.ker (coboundaryToOneCocycleLinearMap R G M) = fixedPointsSubmodule R G M := by
  ext m
  rw [LinearMap.mem_ker, mem_fixedPointsSubmodule_iff, Subtype.ext_iff]
  exact principalOneCoboundaryHom_eq_zero_iff

/-- The range of `coboundaryToOneCocycleLinearMap` is `oneCoboundarySubmodule R G M` pulled back
along the submodule inclusion of `oneCocycleSubmodule R G M`. -/
theorem range_coboundaryToOneCocycleLinearMap :
    LinearMap.range (coboundaryToOneCocycleLinearMap R G M) =
      (oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype := by
  ext c; exact exists_congr fun _ ↦ Subtype.ext_iff

variable {R G M}

/-- Coercing `coboundaryToOneCocycleLinearMap R G M m` to `G → M` yields
`principalOneCoboundary G m`. -/
@[simp, grind =]
theorem coe_coboundaryToOneCocycleLinearMap_apply (m : M) :
    (coboundaryToOneCocycleLinearMap R G M m : G → M) = principalOneCoboundary G m :=
  congrFun (principalOneCoboundaryHom_def G M) m

/-- Evaluating `coboundaryToOneCocycleLinearMap R G M m` at `g : G` yields `g • m - m`. -/
@[grind =]
theorem coboundaryToOneCocycleLinearMap_apply_apply (m : M) (g : G) :
    (coboundaryToOneCocycleLinearMap R G M m : G → M) g = g • m - m :=
  principalOneCoboundaryHom_apply m g

/-- Inclusion of `fixedPointsSubmodule R G M` into `M` is injective. -/
theorem fixedPointsSubmodule_subtype_injective :
    Function.Injective (fixedPointsSubmodule R G M).subtype :=
  Submodule.subtype_injective _

/-- Exactness at `M` of the `R`-linear maps `M^G →ₗ[R] M →ₗ[R] Z¹(G, M)`. -/
theorem exact_fixedPointsSubmodule_coboundaryToOneCocycleLinearMap :
    Function.Exact (fixedPointsSubmodule R G M).subtype
      (coboundaryToOneCocycleLinearMap R G M) := by
  intro m; rw [← LinearMap.mem_ker, ker_coboundaryToOneCocycleLinearMap]
  exact ⟨fun hm ↦ ⟨⟨m, hm⟩, rfl⟩, by rintro ⟨⟨_, hm⟩, rfl⟩; exact hm⟩

end SemiringModule

section RingModule

variable (R G M : Type*) [Ring R] [Monoid G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- `R`-module structure on `FirstCohomology G M` over a ring `R` whose scalar action on `M`
commutes with the `G`-action. -/
instance instModuleFirstCohomology : Module R (FirstCohomology G M) :=
  inferInstanceAs <| Module R
    (oneCocycleSubmodule R G M ⧸
      (oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype)

/-- Compatibility of scalar towers on `FirstCohomology G M`. -/
instance instIsScalarTowerFirstCohomology (S : Type*) [Ring S] [SMul S R] [Module S M]
    [IsScalarTower S R M] [SMulCommClass G S M] :
    IsScalarTower S R (FirstCohomology G M) where
  smul_assoc s r x := by
    obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective (G := G) (M := M) x
    change firstCohomologyMk G M ⟨(s • r) • (c : G → M), c.2.smul (s • r)⟩ =
      firstCohomologyMk G M ⟨s • (r • (c : G → M)), (c.2.smul r).smul s⟩
    exact congrArg (firstCohomologyMk G M) (Subtype.ext <| funext fun g ↦ smul_assoc s r (c.1 g))

/-- Commutativity of commuting ring actions on `FirstCohomology G M`. -/
instance instSMulCommClassFirstCohomology (S : Type*) [Ring S] [Module S M]
    [SMulCommClass S R M] [SMulCommClass G S M] :
    SMulCommClass S R (FirstCohomology G M) where
  smul_comm s r x := by
    obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective (G := G) (M := M) x
    change firstCohomologyMk G M ⟨s • (r • (c : G → M)), (c.2.smul r).smul s⟩ =
      firstCohomologyMk G M ⟨r • (s • (c : G → M)), (c.2.smul s).smul r⟩
    exact congrArg (firstCohomologyMk G M) (Subtype.ext <| funext fun g ↦ smul_comm s r (c.1 g))

/-- The canonical `R`-linear quotient projection `Z¹(G, M) →ₗ[R] H¹(G, M)`. -/
def firstCohomologyLinearMk : oneCocycleSubmodule R G M →ₗ[R] FirstCohomology G M :=
  ((oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype).mkQ

/-- Definitional equation for `firstCohomologyLinearMk R G M`. -/
theorem firstCohomologyLinearMk_def :
    firstCohomologyLinearMk R G M =
      ((oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype).mkQ := rfl

/-- The kernel of `firstCohomologyLinearMk` is `oneCoboundarySubmodule R G M` pulled back to
`oneCocycleSubmodule R G M`. -/
theorem ker_firstCohomologyLinearMk :
    LinearMap.ker (firstCohomologyLinearMk R G M) =
      (oneCoboundarySubmodule R G M).comap (oneCocycleSubmodule R G M).subtype :=
  Submodule.ker_mkQ _

/-- The range of `coboundaryToOneCocycleLinearMap` equals the kernel of
`firstCohomologyLinearMk`. -/
theorem range_coboundaryToOneCocycleLinearMap_eq_ker_firstCohomologyLinearMk :
    LinearMap.range (coboundaryToOneCocycleLinearMap R G M) =
      LinearMap.ker (firstCohomologyLinearMk R G M) := by
  rw [range_coboundaryToOneCocycleLinearMap, ker_firstCohomologyLinearMk]

variable {R G M}

/-- Scalar multiplication on `FirstCohomology G M` acts on cocycle representatives by pointwise
scalar multiplication. -/
@[simp, grind =]
theorem smul_firstCohomologyMk (r : R) (c : oneCocycleAddSubgroup G M) :
    r • firstCohomologyMk G M c =
      firstCohomologyMk G M ⟨r • (c : G → M), c.2.smul r⟩ := rfl

/-- Applying `firstCohomologyLinearMk R G M` agrees with `firstCohomologyMk G M` on underlying
1-cocycles. -/
@[simp, grind =]
theorem firstCohomologyLinearMk_apply (c : oneCocycleSubmodule R G M) :
    firstCohomologyLinearMk R G M c = firstCohomologyMk G M ⟨c.1, c.2⟩ := rfl

/-- The `R`-linear cohomology class projection `firstCohomologyLinearMk` is surjective. -/
theorem firstCohomologyLinearMk_surjective :
    Function.Surjective (firstCohomologyLinearMk R G M) := Submodule.mkQ_surjective _

/-- Exactness at `Z¹(G, M)` of the `R`-linear maps `M →ₗ[R] Z¹(G, M) →ₗ[R] H¹(G, M)`. -/
theorem exact_coboundaryToOneCocycleLinearMap_firstCohomologyLinearMk :
    Function.Exact (coboundaryToOneCocycleLinearMap R G M) (firstCohomologyLinearMk R G M) :=
  LinearMap.exact_iff.2
    (range_coboundaryToOneCocycleLinearMap_eq_ker_firstCohomologyLinearMk R G M).symm

variable (R G M) in
/-- Four-term exactness of `0 → M^G → M → Z¹(G, M) → H¹(G, M) → 0` for `R`-modules. -/
theorem firstCohomology_linear_fourTerm_exact :
    Function.Injective (fixedPointsSubmodule R G M).subtype ∧
      Function.Exact (fixedPointsSubmodule R G M).subtype
        (coboundaryToOneCocycleLinearMap R G M) ∧
      Function.Exact (coboundaryToOneCocycleLinearMap R G M)
        (firstCohomologyLinearMk R G M) ∧
      Function.Surjective (firstCohomologyLinearMk R G M) :=
  ⟨fixedPointsSubmodule_subtype_injective,
    exact_fixedPointsSubmodule_coboundaryToOneCocycleLinearMap,
    exact_coboundaryToOneCocycleLinearMap_firstCohomologyLinearMk,
    firstCohomologyLinearMk_surjective⟩

end RingModule

section DiscreteTopologyBridge

/-- Over a discrete space, `oneCocycleAddSubgroup G M` equals `TauCeti.ContCohomology.Z1 G M`. -/
theorem oneCocycleAddSubgroup_eq_Z1 {G M : Type*} [Mul G] [TopologicalSpace G]
    [DiscreteTopology G] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribSMul G M] :
    oneCocycleAddSubgroup G M = TauCeti.ContCohomology.Z1 G M := by
  ext c
  rw [mem_oneCocycleAddSubgroup_iff, TauCeti.ContCohomology.mem_Z1_iff,
    isOneCocycle_iff_isCocycle₁]
  exact ⟨fun hc ↦ ⟨continuous_of_discreteTopology, hc⟩, And.right⟩

variable (G M : Type*) [Monoid G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Canonical additive equivalence `FirstCohomology G M ≃+ TauCeti.ContCohomology.H1 G M` when `G`
carries the discrete topology. -/
noncomputable def firstCohomologyAddEquivContCohomologyH1 :
    FirstCohomology G M ≃+ TauCeti.ContCohomology.H1 G M :=
  QuotientAddGroup.congr
    ((oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M))
    ((TauCeti.ContCohomology.B1 G M).addSubgroupOf (TauCeti.ContCohomology.Z1 G M))
    (AddEquiv.addSubgroupCongr (oneCocycleAddSubgroup_eq_Z1 (G := G) (M := M))) <| by
      ext z
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, Subtype.ext_iff]
      refine ⟨fun ⟨c, hc, hcz⟩ ↦ hcz ▸ oneCoboundaryAddSubgroup_eq_B1.le hc, fun hz ↦
        ⟨⟨z.1, oneCocycleAddSubgroup_eq_Z1.ge z.2⟩,
          oneCoboundaryAddSubgroup_eq_B1.ge hz, rfl⟩⟩

variable {G M}

/-- On a cocycle class `firstCohomologyMk G M c`, `firstCohomologyAddEquivContCohomologyH1 G M`
evaluates to the continuous cohomology class `TauCeti.ContCohomology.H1pi G M`. -/
@[simp]
theorem firstCohomologyAddEquivContCohomologyH1_apply_mk (c : oneCocycleAddSubgroup G M) :
    firstCohomologyAddEquivContCohomologyH1 G M (firstCohomologyMk G M c) =
      TauCeti.ContCohomology.H1pi G M ⟨c.1, oneCocycleAddSubgroup_eq_Z1.le c.2⟩ := rfl

/-- The inverse of `firstCohomologyAddEquivContCohomologyH1 G M` sends a continuous cohomology class
represented by `c` back to `firstCohomologyMk G M`. -/
@[simp]
theorem firstCohomologyAddEquivContCohomologyH1_symm_apply_H1pi
    (c : TauCeti.ContCohomology.Z1 G M) :
    (firstCohomologyAddEquivContCohomologyH1 G M).symm (c : TauCeti.ContCohomology.H1 G M) =
      firstCohomologyMk G M ⟨c.1, oneCocycleAddSubgroup_eq_Z1.ge c.2⟩ :=
  (firstCohomologyAddEquivContCohomologyH1 G M).symm_apply_eq.2
    (firstCohomologyAddEquivContCohomologyH1_apply_mk
      ⟨c.1, oneCocycleAddSubgroup_eq_Z1.ge c.2⟩).symm

end DiscreteTopologyBridge

end FirstCohomology

section SelmerAddSubgroup

section SingleMap

variable {Hglob Hloc : Type*} [AddCommGroup Hglob] [AddCommGroup Hloc]

/-- The additive Selmer subgroup cut out inside `Hglob` by pulling back a local subgroup
`L ≤ Hloc` along `res : Hglob →+ Hloc`. -/
def selmerAddSubgroup (res : Hglob →+ Hloc) (L : AddSubgroup Hloc) : AddSubgroup Hglob :=
  L.comap res

/-- Definitional equation for `selmerAddSubgroup res L`. -/
theorem selmerAddSubgroup_def (res : Hglob →+ Hloc) (L : AddSubgroup Hloc) :
    selmerAddSubgroup res L = L.comap res := rfl

/-- An element `x : Hglob` lies in `selmerAddSubgroup res L` if and only if `res x ∈ L`. -/
@[simp, grind =]
theorem mem_selmerAddSubgroup_iff {res : Hglob →+ Hloc} {L : AddSubgroup Hloc} {x : Hglob} :
    x ∈ selmerAddSubgroup res L ↔ res x ∈ L := Iff.rfl

/-- Imposing the trivial local condition `⊤` yields the whole group `⊤`. -/
@[simp]
theorem selmerAddSubgroup_top (res : Hglob →+ Hloc) :
    selmerAddSubgroup res ⊤ = ⊤ := AddSubgroup.comap_top res

/-- Imposing the strict local condition `⊥` yields `res.ker`. -/
@[simp]
theorem selmerAddSubgroup_bot (res : Hglob →+ Hloc) :
    selmerAddSubgroup res ⊥ = res.ker := AddMonoidHom.comap_bot res

/-- Monotonicity of `selmerAddSubgroup` in the local condition subgroup. -/
theorem selmerAddSubgroup_mono (res : Hglob →+ Hloc) {L₁ L₂ : AddSubgroup Hloc}
    (h : L₁ ≤ L₂) : selmerAddSubgroup res L₁ ≤ selmerAddSubgroup res L₂ :=
  AddSubgroup.comap_mono h

/-- The additive Tate–Shafarevich subgroup `ker res ≤ Hglob` of classes vanishing locally. -/
def tateShafarevichAddSubgroup (res : Hglob →+ Hloc) : AddSubgroup Hglob :=
  res.ker

/-- Definitional equation for `tateShafarevichAddSubgroup res`. -/
theorem tateShafarevichAddSubgroup_def (res : Hglob →+ Hloc) :
    tateShafarevichAddSubgroup res = res.ker := rfl

/-- An element `x : Hglob` lies in `tateShafarevichAddSubgroup res` if and only if `res x = 0`. -/
@[simp, grind =]
theorem mem_tateShafarevichAddSubgroup_iff {res : Hglob →+ Hloc} {x : Hglob} :
    x ∈ tateShafarevichAddSubgroup res ↔ res x = 0 := AddMonoidHom.mem_ker

/-- `selmerAddSubgroup res ⊥` coincides with `tateShafarevichAddSubgroup res`. -/
theorem selmerAddSubgroup_bot_eq_tateShafarevichAddSubgroup (res : Hglob →+ Hloc) :
    selmerAddSubgroup res ⊥ = tateShafarevichAddSubgroup res := AddMonoidHom.comap_bot res

/-- Every locally trivial class lies in `selmerAddSubgroup res L` for every local condition `L`. -/
theorem tateShafarevichAddSubgroup_le_selmerAddSubgroup (res : Hglob →+ Hloc)
    (L : AddSubgroup Hloc) : tateShafarevichAddSubgroup res ≤ selmerAddSubgroup res L :=
  selmerAddSubgroup_bot_eq_tateShafarevichAddSubgroup res ▸ selmerAddSubgroup_mono res bot_le

/-- Composite map `Hglob →+ Hloc ⧸ L` whose kernel cuts out `selmerAddSubgroup res L`. -/
def selmerQuotientAddHom (res : Hglob →+ Hloc) (L : AddSubgroup Hloc) : Hglob →+ Hloc ⧸ L :=
  (QuotientAddGroup.mk' L).comp res

/-- Definitional equation for `selmerQuotientAddHom res L`. -/
theorem selmerQuotientAddHom_def (res : Hglob →+ Hloc) (L : AddSubgroup Hloc) :
    selmerQuotientAddHom res L = (QuotientAddGroup.mk' L).comp res := rfl

/-- Evaluating `selmerQuotientAddHom res L` at `x : Hglob` yields `QuotientAddGroup.mk' L (res x)`.
-/
@[simp, grind =]
theorem selmerQuotientAddHom_apply (res : Hglob →+ Hloc) (L : AddSubgroup Hloc) (x : Hglob) :
    selmerQuotientAddHom res L x = QuotientAddGroup.mk' L (res x) := rfl

/-- Exactness characterization: `selmerAddSubgroup res L` is the kernel of
`selmerQuotientAddHom res L`. -/
theorem selmerAddSubgroup_eq_ker_selmerQuotientAddHom (res : Hglob →+ Hloc)
    (L : AddSubgroup Hloc) : selmerAddSubgroup res L = (selmerQuotientAddHom res L).ker := by
  ext x; simp [selmerQuotientAddHom, AddMonoidHom.mem_ker, QuotientAddGroup.eq_zero_iff]

end SingleMap

section IndexedFamily

variable {ι : Sort*} {Hglob : Type*} {Hloc : ι → Type*}
  [AddCommGroup Hglob] [∀ i, AddCommGroup (Hloc i)]

/-- Membership in the intersection of `selmerAddSubgroup (loc i) (L i)` holds if and only if
every localization `loc i x` belongs to `L i`. -/
theorem mem_iInf_selmerAddSubgroup_iff {loc : ∀ i, Hglob →+ Hloc i}
    {L : ∀ i, AddSubgroup (Hloc i)} {x : Hglob} :
    x ∈ (⨅ i, selmerAddSubgroup (loc i) (L i)) ↔ ∀ i, loc i x ∈ L i := by simp

/-- The underlying set of the global additive Selmer subgroup cut out by an indexed family of
local conditions `{L i}` along `{loc i}` is `{x | ∀ i, loc i x ∈ L i}`. -/
theorem coe_iInf_selmerAddSubgroup (loc : ∀ i, Hglob →+ Hloc i)
    (L : ∀ i, AddSubgroup (Hloc i)) :
    ((⨅ i, selmerAddSubgroup (loc i) (L i) : AddSubgroup Hglob) : Set Hglob) =
      {x : Hglob | ∀ i, loc i x ∈ L i} := by ext x; simp

/-- Global intersection kernel presentation for an indexed family of additive localization maps:
the global Selmer subgroup equals the intersection of the kernels of `selmerQuotientAddHom`. -/
theorem iInf_selmerAddSubgroup_eq_iInf_ker_selmerQuotientAddHom
    (loc : ∀ i, Hglob →+ Hloc i) (L : ∀ i, AddSubgroup (Hloc i)) :
    (⨅ i, selmerAddSubgroup (loc i) (L i)) =
      ⨅ i, (selmerQuotientAddHom (loc i) (L i)).ker :=
  iInf_congr fun i ↦ selmerAddSubgroup_eq_ker_selmerQuotientAddHom (loc i) (L i)

/-- The global Tate–Shafarevich subgroup of an indexed family of additive localization maps is
the intersection of their kernels. -/
theorem iInf_tateShafarevichAddSubgroup_eq_iInf_ker (loc : ∀ i, Hglob →+ Hloc i) :
    (⨅ i, tateShafarevichAddSubgroup (loc i)) = ⨅ i, (loc i).ker := rfl

/-- The global Tate–Shafarevich subgroup is contained in the global Selmer subgroup for every
indexed family of local condition subgroups. -/
theorem iInf_tateShafarevichAddSubgroup_le_iInf_selmerAddSubgroup
    (loc : ∀ i, Hglob →+ Hloc i) (L : ∀ i, AddSubgroup (Hloc i)) :
    (⨅ i, tateShafarevichAddSubgroup (loc i)) ≤ ⨅ i, selmerAddSubgroup (loc i) (L i) :=
  iInf_mono fun i ↦ tateShafarevichAddSubgroup_le_selmerAddSubgroup (loc i) (L i)

/-- Viewing an indexed family of additive localization maps and local subgroups as a
`LinearSelmerStructure ℤ` recovers the infimum of `selmerAddSubgroup`. -/
theorem toAddSubgroup_selmerModule_int_eq_iInf_selmerAddSubgroup
    {ι : Type*} {Hloc : ι → Type*} [∀ i, AddCommGroup (Hloc i)]
    (loc : ∀ i, Hglob →+ Hloc i) (L : ∀ i, AddSubgroup (Hloc i)) :
    (selmerModule (fun i ↦ (loc i).toIntLinearMap)
      ⟨fun i ↦ (L i).toIntSubmodule⟩).toAddSubgroup =
      ⨅ i, selmerAddSubgroup (loc i) (L i) := by ext x; simp; rfl

/-- Viewing an indexed family of additive localization maps as `ℤ`-linear maps identifies
`tateShafarevichModule` with the infimum of `tateShafarevichAddSubgroup`. -/
theorem toAddSubgroup_tateShafarevichModule_int_eq_iInf
    {ι : Type*} {Hloc : ι → Type*} [∀ i, AddCommGroup (Hloc i)]
    (loc : ∀ i, Hglob →+ Hloc i) :
    (tateShafarevichModule (fun i ↦ (loc i).toIntLinearMap)).toAddSubgroup =
      ⨅ i, tateShafarevichAddSubgroup (loc i) := by ext x; simp

end IndexedFamily

section ContCohomologyBridge

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
  {ι : Type*} {H : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalAddGroup (N i)] [∀ i, DistribMulAction (H i) (N i)]
  [∀ i, ContinuousSMul (H i) (N i)]

/-- View a `TauCeti.ContCohomology.SelmerStructure` as a `LinearSelmerStructure ℤ` on the local
first continuous cohomology groups `H¹(H i, N i)`. -/
def _root_.TauCeti.ContCohomology.SelmerStructure.toLinearSelmerStructure
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H N) :
    NumberTheory.LinearSelmerStructure ℤ (fun i ↦ TauCeti.ContCohomology.H1 (H i) (N i)) where
  localCond i := (𝓕.localCondition i).toIntSubmodule

/-- At each index `i`, the local condition of `𝓕.toLinearSelmerStructure` is
`(𝓕.localCondition i).toIntSubmodule`. -/
@[simp, grind =]
theorem _root_.TauCeti.ContCohomology.SelmerStructure.toLinearSelmerStructure_localCond
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H N) (i : ι) :
    𝓕.toLinearSelmerStructure.localCond i = (𝓕.localCondition i).toIntSubmodule := rfl

variable [IsTopologicalAddGroup M] [ContinuousSMul G M]

/-- Bridge identifying `TauCeti.ContCohomology.SelmerStructure.selmerGroup` with the infimum of
`selmerAddSubgroup` over all localization indices. -/
theorem contCohomology_selmerGroup_eq_iInf_selmerAddSubgroup
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H N) :
    𝓕.selmerGroup = ⨅ i, selmerAddSubgroup (𝓕.localization i) (𝓕.localCondition i) := by
  ext c; simp

/-- Bridge identifying `TauCeti.ContCohomology.SelmerStructure.selmerGroup` with the infimum of
the kernels of the local obstruction homomorphisms `selmerQuotientAddHom`. -/
theorem contCohomology_selmerGroup_eq_iInf_ker_selmerQuotientAddHom
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H N) :
    𝓕.selmerGroup =
      ⨅ i, (selmerQuotientAddHom (𝓕.localization i) (𝓕.localCondition i)).ker := by
  rw [contCohomology_selmerGroup_eq_iInf_selmerAddSubgroup,
    iInf_selmerAddSubgroup_eq_iInf_ker_selmerQuotientAddHom]

/-- Every globally locally-trivial continuous cohomology class in the intersection of
`tateShafarevichAddSubgroup (𝓕.localization i)` belongs to `𝓕.selmerGroup`. -/
theorem iInf_tateShafarevichAddSubgroup_le_contCohomology_selmerGroup
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H N) :
    (⨅ i, tateShafarevichAddSubgroup (𝓕.localization i)) ≤ 𝓕.selmerGroup := by
  rw [contCohomology_selmerGroup_eq_iInf_selmerAddSubgroup]
  exact iInf_tateShafarevichAddSubgroup_le_iInf_selmerAddSubgroup
    𝓕.localization 𝓕.localCondition

/-- The underlying additive subgroup of `selmerModule` for `𝓕.toLinearSelmerStructure` equals
`𝓕.selmerGroup`. -/
theorem toAddSubgroup_selmerModule_toLinearSelmerStructure
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H N) :
    (selmerModule (fun i ↦ (𝓕.localization i).toIntLinearMap)
      𝓕.toLinearSelmerStructure).toAddSubgroup = 𝓕.selmerGroup := by
  rw [contCohomology_selmerGroup_eq_iInf_selmerAddSubgroup]
  exact toAddSubgroup_selmerModule_int_eq_iInf_selmerAddSubgroup
    𝓕.localization 𝓕.localCondition

/-- The underlying additive subgroup of `tateShafarevichModule` for the localization maps of `𝓕`
equals `⨅ i, (𝓕.localization i).ker`. -/
theorem toAddSubgroup_tateShafarevichModule_localization
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H N) :
    (tateShafarevichModule (fun i ↦ (𝓕.localization i).toIntLinearMap)).toAddSubgroup =
      ⨅ i, (𝓕.localization i).ker :=
  toAddSubgroup_tateShafarevichModule_int_eq_iInf 𝓕.localization

end ContCohomologyBridge

end SelmerAddSubgroup

section Witnesses

/-- Non-vacuity witness: there exists a nonzero 1-cocycle `ℤˣ → ℤ` for the unit action on `ℤ`. -/
theorem exists_nontrivial_isOneCocycle_units_int :
    ∃ c : ℤˣ → ℤ, IsOneCocycle ℤˣ ℤ c ∧ c ≠ 0 := by
  refine ⟨principalOneCoboundary ℤˣ (1 : ℤ), isOneCocycle_principalOneCoboundary 1, ?_⟩
  simp only [ne_eq, principalOneCoboundary_eq_zero_iff, not_forall]
  exact ⟨-1, by simp [Units.smul_def]⟩

/-- Non-tautology witness: not every function `ℤˣ → ℤ` satisfies `IsOneCocycle`. -/
theorem exists_not_isOneCocycle_units_int :
    ∃ c : ℤˣ → ℤ, ¬ IsOneCocycle ℤˣ ℤ c :=
  ⟨fun _ ↦ 1, fun hc ↦ by have h1 := hc.map_one; norm_num at h1⟩

end Witnesses

end NumberTheory
