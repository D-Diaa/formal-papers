module

public import PaperLib.GroupTheory.Presentation.FuchsianGroup

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Surface-Kernel Homomorphisms, Simultaneous Conjugacy Classes, and Nilpotent Obstructions

This module extends `PaperLib.GroupTheory.Presentation.FuchsianGroup` with the list-flattening
and boundary API for `PaperLib.FuchsianGeneratingVector`, simultaneous conjugation orbits and
branch conjugacy classes, surface-kernel homomorphisms out of
`PaperLib.FuchsianSignature.CocompactGroup` with their universal bijection onto Fuchsian
generating vectors, the abelianization of `(1; [])`, finite-quotient abelianization divisibility,
Breuer's nilpotent obstructions, and explicit witnesses on `ℤˣ` and `Equiv.Perm (Fin 5)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FuchsianGeneratingVector.toList`: flattened generator list of a Fuchsian generator
  vector.
- `PaperLib.FuchsianGeneratingVector.conjBy`,
  `PaperLib.FuchsianGeneratingVector.SimultaneouslyConjugate`,
  `PaperLib.FuchsianGeneratingVector.simultaneouslyConjugateSetoid`,
  `PaperLib.FuchsianGeneratingVector.generatingVectorSetoid`,
  `PaperLib.FuchsianGeneratingVector.SimultaneousConjClass`,
  `PaperLib.FuchsianGeneratingVector.simultaneousConjClassEquivOfMulEquiv`,
  `PaperLib.FuchsianGeneratingVector.branchConjClasses`,
  `PaperLib.FuchsianGeneratingVector.SimultaneousConjClass.branchConjClasses`,
  `PaperLib.FuchsianGeneratingVector.RealizesBranchClasses`: simultaneous conjugation action,
  generating-vector conjugacy classes, isomorphism transport, and branch conjugacy classes.
- `PaperLib.FuchsianSignature.CocompactGroup.IsSurfaceKernelHom`,
  `PaperLib.FuchsianSignature.CocompactGroup.surfaceKernelQuotientEquiv`,
  `PaperLib.FuchsianSignature.CocompactGroup.surfaceKernelHomEquivGeneratingVector`:
  surface-kernel homomorphisms, quotient isomorphism, and universal generating-vector dictionary.

## Main results

- `PaperLib.FuchsianGeneratingVector.length_toList`,
  `PaperLib.FuchsianGeneratingVector.mem_toList_iff`,
  `PaperLib.FuchsianGeneratingVector.finite_generatorSet`,
  `PaperLib.FuchsianGeneratingVector.hyperbolicProd_eq_one_of_orbitGenus_eq_zero`,
  `PaperLib.FuchsianGeneratingVector.branchProd_eq_one_of_branchPeriods_eq_nil`,
  `PaperLib.FuchsianGeneratingVector.orderOf_c_dvd_of_satisfiesRel`,
  `PaperLib.FuchsianGeneratingVector.SatisfiesRel.of_preservesBranchOrders`,
  `PaperLib.FuchsianGeneratingVector.GeneratesGroup.map_of_surjective`: flattened generator list
  identities, empty-summand boundary identities, and order/generation helpers.
- `PaperLib.FuchsianSignature.CocompactGroup.preservesBranchOrders_of_torsionFree_ker`,
  `PaperLib.FuchsianSignature.CocompactGroup.index_ker_eq_card`: torsion-free kernel criterion
  and subgroup index identity.
- `PaperLib.FuchsianSignature.isMulCommutative_cocompactGroup_unramified_one`,
  `PaperLib.FuchsianSignature.commutator_cocompactGroup_unramified_one_eq_bot`,
  `PaperLib.FuchsianSignature.CocompactGroup.not_exists_isSurfaceKernelHom_of_no_ab_surj`,
  `PaperLib.FuchsianGeneratingVector.not_exists_isGeneratingVector_of_no_ab_surj`,
  `PaperLib.FuchsianGeneratingVector.finite_abelianization_of_generates`,
  `PaperLib.FuchsianGeneratingVector.natCard_abelianization_dvd_of_finite`,
  `PaperLib.Group.subsingleton_of_isNilpotent_of_isPerfect`,
  `PaperLib.FuchsianGeneratingVector.not_isNilpotent_of_orbitGenus_eq_zero_of_coprime`,
  `PaperLib.FuchsianGeneratingVector.not_isNilpotent_permFiveTwoThreeFiveSubgroup`: abelianization
  criteria, finiteness and order divisibility, nilpotent obstructions, and explicit witnesses.

## References

- W. J. Harvey, *Cyclic groups of automorphisms of a compact Riemann surface*,
  The Quarterly Journal of Mathematics, 1966, doi:10.1093/qmath/17.1.86.
- A. M. Macbeath, *The classification of non-Euclidean plane crystallographic groups*,
  Canadian Journal of Mathematics, 1967, doi:10.4153/cjm-1967-108-5.
- H. Zieschang, E. Vogt, and H.-D. Coldewey, *Surfaces and Planar Discontinuous Groups*,
  Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0089692.
- A. F. Beardon, *The Geometry of Discrete Groups*, Springer-Verlag, New York, 1983,
  doi:10.1007/978-1-4612-1146-4.
-/

public section

namespace PaperLib

open scoped commutatorElement

section ListAndBoundaryAPI

namespace FuchsianGeneratingVector

section CarrierList

variable {H : Type*} {σ : FuchsianSignature}

/-- Flattened list $[a_1, \dots, a_{g_0}, b_1, \dots, b_{g_0}, c_1, \dots, c_r]$ of all generators
of a Fuchsian generator vector $v$. -/
@[expose]
def toList (v : FuchsianGeneratingVector H σ) : List H :=
  List.ofFn v.a ++ List.ofFn v.b ++ List.ofFn v.c

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.toList`. -/
lemma toList_def (v : FuchsianGeneratingVector H σ) :
    v.toList = List.ofFn v.a ++ List.ofFn v.b ++ List.ofFn v.c := rfl

/-- Total length $2g_0 + r$ of `v.toList`. -/
@[simp, grind =]
theorem length_toList (v : FuchsianGeneratingVector H σ) :
    v.toList.length = 2 * σ.orbitGenus + σ.branchPeriods.length := by
  simp [toList_def, two_mul, add_assoc]

/-- An element appears in `v.toList` if and only if it belongs to `v.generatorSet`. -/
@[simp, grind =]
theorem mem_toList_iff (v : FuchsianGeneratingVector H σ) (x : H) :
    x ∈ v.toList ↔ x ∈ v.generatorSet := by
  simp [toList_def, mem_generatorSet_iff]

/-- The generator set `v.generatorSet` of any Fuchsian generator vector is finite. -/
theorem finite_generatorSet (v : FuchsianGeneratingVector H σ) : v.generatorSet.Finite := by
  rw [generatorSet_def]
  exact ((Set.finite_range v.a).union (Set.finite_range v.b)).union (Set.finite_range v.c)

/-- Taking the first `σ.orbitGenus` entries of `v.toList` recovers `List.ofFn v.a`. -/
@[simp, grind =]
theorem take_orbitGenus_toList (v : FuchsianGeneratingVector H σ) :
    v.toList.take σ.orbitGenus = List.ofFn v.a := by
  rw [toList_def, List.append_assoc, List.take_left' List.length_ofFn]

/-- When the orbit genus is zero, `v.generatorSet` reduces to `Set.range v.c`. -/
theorem generatorSet_eq_range_c_of_orbitGenus_eq_zero (v : FuchsianGeneratingVector H σ)
    (hg0 : σ.orbitGenus = 0) : v.generatorSet = Set.range v.c := by
  have hempty : IsEmpty (Fin σ.orbitGenus) := ⟨fun i ↦ Nat.not_lt_zero i.val (hg0 ▸ i.isLt)⟩
  rw [generatorSet_def, Set.range_eq_empty, Set.range_eq_empty, Set.empty_union, Set.empty_union]

end CarrierList

section GroupHelpers

variable {G G' : Type*} [Group G] [Group G'] {σ : FuchsianSignature}

/-- Flattening commutes with group-homomorphism pushforward: `(v.map f).toList = v.toList.map f`.
-/
@[simp, grind =]
theorem toList_map (f : G →* G') (v : FuchsianGeneratingVector G σ) :
    (v.map f).toList = v.toList.map f := by
  rw [toList_def, toList_def, List.map_append, List.map_append, List.map_ofFn, List.map_ofFn,
    List.map_ofFn]
  rfl

/-- When the orbit genus is zero, the hyperbolic commutator product `v.hyperbolicProd` equals $1$.
-/
theorem hyperbolicProd_eq_one_of_orbitGenus_eq_zero (v : FuchsianGeneratingVector G σ)
    (hg0 : σ.orbitGenus = 0) : v.hyperbolicProd = 1 := by
  have hnil : List.ofFn (fun i : Fin σ.orbitGenus ↦ ⁅v.a i, v.b i⁆) = [] :=
    List.length_eq_zero_iff.mp (by simp [hg0])
  rw [hyperbolicProd_def, hnil, List.prod_nil]

/-- When the branch-period list is empty, `v.branchProd` equals $1$. -/
theorem branchProd_eq_one_of_branchPeriods_eq_nil (v : FuchsianGeneratingVector G σ)
    (hnil : σ.branchPeriods = []) : v.branchProd = 1 := by
  have hlist : List.ofFn v.c = [] := List.length_eq_zero_iff.mp (by simp [hnil])
  rw [branchProd_def, hlist, List.prod_nil]

/-- When the orbit genus is zero, `v.longProd` simplifies to `v.branchProd`. -/
theorem longProd_eq_branchProd_of_orbitGenus_eq_zero (v : FuchsianGeneratingVector G σ)
    (hg0 : σ.orbitGenus = 0) : v.longProd = v.branchProd := by
  rw [longProd_def, v.hyperbolicProd_eq_one_of_orbitGenus_eq_zero hg0, one_mul]

/-- When the branch-period list is empty, `v.longProd` simplifies to `v.hyperbolicProd`. -/
theorem longProd_eq_hyperbolicProd_of_branchPeriods_eq_nil (v : FuchsianGeneratingVector G σ)
    (hnil : σ.branchPeriods = []) : v.longProd = v.hyperbolicProd := by
  rw [longProd_def, v.branchProd_eq_one_of_branchPeriods_eq_nil hnil, mul_one]

/-- When the orbit genus is $1$, `v.hyperbolicProd` equals the single commutator
`⁅v.a ⟨0, _⟩, v.b ⟨0, _⟩⁆`. -/
theorem hyperbolicProd_eq_commutator_of_orbitGenus_eq_one (v : FuchsianGeneratingVector G σ)
    (hg1 : σ.orbitGenus = 1) :
    v.hyperbolicProd = ⁅v.a ⟨0, hg1 ▸ Nat.zero_lt_one⟩, v.b ⟨0, hg1 ▸ Nat.zero_lt_one⟩⁆ := by
  have hlist : List.ofFn (fun i : Fin σ.orbitGenus ↦ ⁅v.a i, v.b i⁆) =
      [⁅v.a ⟨0, hg1 ▸ Nat.zero_lt_one⟩, v.b ⟨0, hg1 ▸ Nat.zero_lt_one⟩⁆] := by
    refine List.ext_getElem (by simp [hg1]) fun k hk₁ _ ↦ ?_
    simp only [List.length_ofFn] at hk₁
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  rw [hyperbolicProd_def, hlist, List.prod_singleton]

/-- If `v.SatisfiesRel`, the multiplicative order of each branch generator `v.c j` divides the
period `σ.branchPeriods.get j`. -/
theorem orderOf_c_dvd_of_satisfiesRel {v : FuchsianGeneratingVector G σ} (hv : v.SatisfiesRel)
    (j : Fin σ.branchPeriods.length) : orderOf (v.c j) ∣ σ.branchPeriods.get j :=
  orderOf_dvd_iff_pow_eq_one.mpr (hv.1 j)

/-- A vector preserving branch orders and satisfying `v.longProd = 1` satisfies `v.SatisfiesRel`.
-/
theorem SatisfiesRel.of_preservesBranchOrders {v : FuchsianGeneratingVector G σ}
    (hord : v.PreservesBranchOrders) (hlong : v.longProd = 1) : v.SatisfiesRel :=
  ⟨fun j ↦ by rw [← hord j, pow_orderOf_eq_one], hlong⟩

/-- Surjective group homomorphisms preserve
`PaperLib.FuchsianGeneratingVector.GeneratesGroup`. -/
theorem GeneratesGroup.map_of_surjective {v : FuchsianGeneratingVector G σ} (hv : v.GeneratesGroup)
    {f : G →* G'} (hf : Function.Surjective f) : (v.map f).GeneratesGroup := by
  rw [generatesGroup_iff, generatorSet_map, ← MonoidHom.map_closure, hv,
    Subgroup.map_top_of_surjective _ hf]

end GroupHelpers

end FuchsianGeneratingVector

end ListAndBoundaryAPI

section SimultaneousConjugation

namespace FuchsianGeneratingVector

section ConjAction

variable {G G' : Type*} [Group G] [Group G'] {σ : FuchsianSignature}

/-- Simultaneous conjugation $h \cdot v = (h a_i h^{-1}; h b_i h^{-1}; h c_j h^{-1})$ of a
Fuchsian generator vector by $h \in G$. -/
@[expose]
def conjBy (h : G) (v : FuchsianGeneratingVector G σ) : FuchsianGeneratingVector G σ :=
  v.map (MulAut.conj h).toMonoidHom

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.conjBy`. -/
lemma conjBy_def (h : G) (v : FuchsianGeneratingVector G σ) :
    v.conjBy h = v.map (MulAut.conj h).toMonoidHom := rfl

/-- First hyperbolic generator coordinate of `v.conjBy h`. -/
@[simp, grind =]
theorem conjBy_a (h : G) (v : FuchsianGeneratingVector G σ) (i : Fin σ.orbitGenus) :
    (v.conjBy h).a i = h * v.a i * h⁻¹ := rfl

/-- Second hyperbolic generator coordinate of `v.conjBy h`. -/
@[simp, grind =]
theorem conjBy_b (h : G) (v : FuchsianGeneratingVector G σ) (i : Fin σ.orbitGenus) :
    (v.conjBy h).b i = h * v.b i * h⁻¹ := rfl

/-- Elliptic branch generator coordinate of `v.conjBy h`. -/
@[simp, grind =]
theorem conjBy_c (h : G) (v : FuchsianGeneratingVector G σ) (j : Fin σ.branchPeriods.length) :
    (v.conjBy h).c j = h * v.c j * h⁻¹ := rfl

/-- Simultaneous conjugation by $1$ is the identity. -/
@[simp, grind =]
theorem conjBy_one (v : FuchsianGeneratingVector G σ) : v.conjBy 1 = v := by
  ext <;> simp

/-- Composition law for simultaneous conjugation: `(v.conjBy h₂).conjBy h₁ = v.conjBy (h₁ * h₂)`.
-/
@[simp, grind =]
theorem conjBy_conjBy (h₁ h₂ : G) (v : FuchsianGeneratingVector G σ) :
    (v.conjBy h₂).conjBy h₁ = v.conjBy (h₁ * h₂) := by
  ext <;> simp [mul_assoc]

/-- Product-action law for simultaneous conjugation:
`v.conjBy (h₁ * h₂) = (v.conjBy h₂).conjBy h₁`. -/
theorem conjBy_mul (h₁ h₂ : G) (v : FuchsianGeneratingVector G σ) :
    v.conjBy (h₁ * h₂) = (v.conjBy h₂).conjBy h₁ :=
  (conjBy_conjBy h₁ h₂ v).symm

/-- Pushforward commutes with simultaneous conjugation:
`(v.conjBy h).map f = (v.map f).conjBy (f h)`. -/
@[simp, grind =]
theorem map_conjBy (f : G →* G') (h : G) (v : FuchsianGeneratingVector G σ) :
    (v.conjBy h).map f = (v.map f).conjBy (f h) := by
  ext <;> simp

/-- Simultaneous conjugation preserves and reflects `SatisfiesRel`. -/
@[grind =]
theorem satisfiesRel_conjBy_iff (h : G) (v : FuchsianGeneratingVector G σ) :
    (v.conjBy h).SatisfiesRel ↔ v.SatisfiesRel :=
  satisfiesRel_mapEquiv_iff (MulAut.conj h) v

/-- Simultaneous conjugation preserves and reflects `PreservesBranchOrders`. -/
@[grind =]
theorem preservesBranchOrders_conjBy_iff (h : G) (v : FuchsianGeneratingVector G σ) :
    (v.conjBy h).PreservesBranchOrders ↔ v.PreservesBranchOrders :=
  preservesBranchOrders_mapEquiv_iff (MulAut.conj h) v

/-- Simultaneous conjugation preserves and reflects `GeneratesGroup`. -/
@[grind =]
theorem generatesGroup_conjBy_iff (h : G) (v : FuchsianGeneratingVector G σ) :
    (v.conjBy h).GeneratesGroup ↔ v.GeneratesGroup :=
  generatesGroup_mapEquiv_iff (MulAut.conj h) v

/-- Simultaneous conjugation preserves and reflects `IsGeneratingVector`. -/
@[grind =]
theorem isGeneratingVector_conjBy_iff (h : G) (v : FuchsianGeneratingVector G σ) :
    (v.conjBy h).IsGeneratingVector ↔ v.IsGeneratingVector :=
  isGeneratingVector_mapEquiv_iff (MulAut.conj h) v

/-- Two Fuchsian generator vectors $v, w$ in $G$ are simultaneously conjugate if there exists
$h \in G$ such that $v.\mathrm{conjBy}\,h = w$. -/
@[expose]
def SimultaneouslyConjugate (v w : FuchsianGeneratingVector G σ) : Prop :=
  ∃ h : G, v.conjBy h = w

/-- Unfolding characterization of `PaperLib.FuchsianGeneratingVector.SimultaneouslyConjugate`. -/
@[grind =]
theorem simultaneouslyConjugate_iff (v w : FuchsianGeneratingVector G σ) :
    v.SimultaneouslyConjugate w ↔ ∃ h : G, v.conjBy h = w := Iff.rfl

/-- Reflexivity of `PaperLib.FuchsianGeneratingVector.SimultaneouslyConjugate`. -/
@[refl]
theorem SimultaneouslyConjugate.refl (v : FuchsianGeneratingVector G σ) :
    v.SimultaneouslyConjugate v :=
  ⟨1, v.conjBy_one⟩

/-- Symmetry of `PaperLib.FuchsianGeneratingVector.SimultaneouslyConjugate`. -/
@[symm]
theorem SimultaneouslyConjugate.symm {v w : FuchsianGeneratingVector G σ}
    (h : v.SimultaneouslyConjugate w) : w.SimultaneouslyConjugate v := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g⁻¹, by simp⟩

/-- Transitivity of `PaperLib.FuchsianGeneratingVector.SimultaneouslyConjugate`. -/
@[trans]
theorem SimultaneouslyConjugate.trans {u v w : FuchsianGeneratingVector G σ}
    (h₁ : u.SimultaneouslyConjugate v) (h₂ : v.SimultaneouslyConjugate w) :
    u.SimultaneouslyConjugate w := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  exact ⟨g₂ * g₁, conjBy_mul g₂ g₁ u⟩

/-- Group homomorphisms preserve simultaneous conjugacy of Fuchsian generator vectors. -/
theorem simultaneouslyConjugate_map {v w : FuchsianGeneratingVector G σ}
    (h : v.SimultaneouslyConjugate w) (f : G →* G') :
    (v.map f).SimultaneouslyConjugate (w.map f) := by
  rcases h with ⟨g, rfl⟩
  exact ⟨f g, (map_conjBy f g v).symm⟩

end ConjAction

section ConjClassesQuotient

/-- Setoid of simultaneous conjugation on `PaperLib.FuchsianGeneratingVector G σ`. -/
@[expose]
def simultaneouslyConjugateSetoid (G : Type*) [Group G] (σ : FuchsianSignature) :
    Setoid (FuchsianGeneratingVector G σ) where
  r := SimultaneouslyConjugate
  iseqv := ⟨SimultaneouslyConjugate.refl, SimultaneouslyConjugate.symm,
    SimultaneouslyConjugate.trans⟩

/-- Setoid of simultaneous conjugation on the subtype of Fuchsian generating vectors. -/
@[expose]
def generatingVectorSetoid (G : Type*) [Group G] (σ : FuchsianSignature) :
    Setoid { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector } where
  r v w := v.1.SimultaneouslyConjugate w.1
  iseqv := ⟨fun v ↦ SimultaneouslyConjugate.refl v.1, fun h ↦ h.symm,
    fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient of Fuchsian generating vectors for $G$ of signature $\sigma$ modulo simultaneous
conjugation in $G$. -/
@[expose]
def SimultaneousConjClass (G : Type*) [Group G] (σ : FuchsianSignature) : Type _ :=
  Quotient (generatingVectorSetoid G σ)

namespace SimultaneousConjClass

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- Canonical projection from Fuchsian generating vectors to simultaneous conjugacy classes. -/
@[expose]
def mk (v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }) :
    SimultaneousConjClass G σ :=
  Quotient.mk (generatingVectorSetoid G σ) v

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.SimultaneousConjClass.mk`. -/
lemma mk_def (v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }) :
    mk v = Quotient.mk (generatingVectorSetoid G σ) v := rfl

/-- Equality in `SimultaneousConjClass G σ` holds iff the representatives are simultaneously
conjugate. -/
@[simp, grind =]
theorem mk_eq_mk_iff (v w : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }) :
    mk v = mk w ↔ v.1.SimultaneouslyConjugate w.1 :=
  Quotient.eq (r := generatingVectorSetoid G σ)

/-- Simultaneous conjugation of a generating vector defines the same class in
`SimultaneousConjClass G σ`. -/
@[simp, grind =]
theorem mk_conjBy (h : G) (v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }) :
    mk ⟨v.1.conjBy h, (isGeneratingVector_conjBy_iff h v.1).mpr v.2⟩ = mk v :=
  (mk_eq_mk_iff _ _).mpr ⟨h⁻¹, by simp⟩

/-- Every simultaneous conjugacy class has a generating-vector representative. -/
theorem exists_rep (x : SimultaneousConjClass G σ) :
    ∃ v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }, mk v = x :=
  Quot.exists_rep x

/-- Induction principle on `SimultaneousConjClass G σ`. -/
@[elab_as_elim]
theorem ind {p : SimultaneousConjClass G σ → Prop}
    (h : ∀ v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }, p (mk v))
    (x : SimultaneousConjClass G σ) : p x :=
  Quotient.inductionOn x h

end SimultaneousConjClass

/-- Canonical bijection between simultaneous conjugacy classes induced by a group isomorphism
$e : G \simeq^* G'$. -/
@[expose]
def simultaneousConjClassEquivOfMulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (σ : FuchsianSignature) :
    SimultaneousConjClass G σ ≃ SimultaneousConjClass G' σ where
  toFun := Quotient.lift (s := generatingVectorSetoid G σ)
    (fun v ↦ SimultaneousConjClass.mk
      ⟨mapEquiv e v.1, (isGeneratingVector_mapEquiv_iff e v.1).mpr v.2⟩)
    (fun _ _ h ↦ (SimultaneousConjClass.mk_eq_mk_iff _ _).mpr
      (simultaneouslyConjugate_map h e.toMonoidHom))
  invFun := Quotient.lift (s := generatingVectorSetoid G' σ)
    (fun w ↦ SimultaneousConjClass.mk
      ⟨mapEquiv e.symm w.1, (isGeneratingVector_mapEquiv_iff e.symm w.1).mpr w.2⟩)
    (fun _ _ h ↦ (SimultaneousConjClass.mk_eq_mk_iff _ _).mpr
      (simultaneouslyConjugate_map h e.symm.toMonoidHom))
  left_inv x := by
    induction x using SimultaneousConjClass.ind with | _ v =>
    refine congrArg SimultaneousConjClass.mk (Subtype.ext ?_)
    ext <;> simp
  right_inv y := by
    induction y using SimultaneousConjClass.ind with | _ w =>
    refine congrArg SimultaneousConjClass.mk (Subtype.ext ?_)
    ext <;> simp

/-- Action of `simultaneousConjClassEquivOfMulEquiv` on a quotient class `mk v`. -/
@[simp, grind =]
theorem simultaneousConjClassEquivOfMulEquiv_mk {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (σ : FuchsianSignature)
    (v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }) :
    simultaneousConjClassEquivOfMulEquiv e σ (SimultaneousConjClass.mk v) =
      SimultaneousConjClass.mk
        ⟨mapEquiv e v.1, (isGeneratingVector_mapEquiv_iff e v.1).mpr v.2⟩ := rfl

/-- Action of `(simultaneousConjClassEquivOfMulEquiv e σ).symm` on a quotient class `mk w`. -/
@[simp, grind =]
theorem simultaneousConjClassEquivOfMulEquiv_symm_mk {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (σ : FuchsianSignature)
    (w : { w : FuchsianGeneratingVector G' σ // w.IsGeneratingVector }) :
    (simultaneousConjClassEquivOfMulEquiv e σ).symm (SimultaneousConjClass.mk w) =
      SimultaneousConjClass.mk
        ⟨mapEquiv e.symm w.1, (isGeneratingVector_mapEquiv_iff e.symm w.1).mpr w.2⟩ := rfl

/-- `simultaneousConjClassEquivOfMulEquiv` sends the identity isomorphism to `Equiv.refl`. -/
@[simp]
theorem simultaneousConjClassEquivOfMulEquiv_refl (G : Type*) [Group G] (σ : FuchsianSignature) :
    simultaneousConjClassEquivOfMulEquiv (MulEquiv.refl G) σ = Equiv.refl _ := by
  ext x
  induction x using SimultaneousConjClass.ind with | _ v =>
  refine congrArg SimultaneousConjClass.mk (Subtype.ext ?_)
  ext <;> simp

/-- Functorial composition of `simultaneousConjClassEquivOfMulEquiv`. -/
theorem simultaneousConjClassEquivOfMulEquiv_trans {G G' G'' : Type*} [Group G] [Group G']
    [Group G''] (e₁ : G ≃* G') (e₂ : G' ≃* G'') (σ : FuchsianSignature) :
    simultaneousConjClassEquivOfMulEquiv (e₁.trans e₂) σ =
      (simultaneousConjClassEquivOfMulEquiv e₁ σ).trans
        (simultaneousConjClassEquivOfMulEquiv e₂ σ) := by
  ext x
  induction x using SimultaneousConjClass.ind with | _ v =>
  refine congrArg SimultaneousConjClass.mk (Subtype.ext ?_)
  ext <;> simp

end ConjClassesQuotient

section BranchConjClasses

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- Tuple $([c_1]_G, \dots, [c_r]_G)$ of conjugacy classes in $G$ of the branch generators of $v$.
-/
@[expose]
def branchConjClasses (v : FuchsianGeneratingVector G σ) :
    Fin σ.branchPeriods.length → ConjClasses G :=
  fun j ↦ ConjClasses.mk (v.c j)

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.branchConjClasses`. -/
lemma branchConjClasses_def (v : FuchsianGeneratingVector G σ) :
    v.branchConjClasses = fun j ↦ ConjClasses.mk (v.c j) := rfl

/-- Coordinate evaluation of `PaperLib.FuchsianGeneratingVector.branchConjClasses`. -/
@[simp, grind =]
theorem branchConjClasses_apply (v : FuchsianGeneratingVector G σ)
    (j : Fin σ.branchPeriods.length) :
    v.branchConjClasses j = ConjClasses.mk (v.c j) := rfl

/-- Simultaneous conjugation leaves `v.branchConjClasses` invariant. -/
@[simp, grind =]
theorem branchConjClasses_conjBy (h : G) (v : FuchsianGeneratingVector G σ) :
    (v.conjBy h).branchConjClasses = v.branchConjClasses := by
  ext j
  rw [branchConjClasses_apply, branchConjClasses_apply, conjBy_c,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨h⁻¹, by simp [mul_assoc]⟩

/-- Simultaneously conjugate vectors have equal branch conjugacy-class tuples. -/
theorem branchConjClasses_eq_of_simultaneouslyConjugate {v w : FuchsianGeneratingVector G σ}
    (h : v.SimultaneouslyConjugate w) : v.branchConjClasses = w.branchConjClasses := by
  rcases h with ⟨g, rfl⟩
  exact (branchConjClasses_conjBy g v).symm

/-- Well-defined tuple of branch conjugacy classes on a simultaneous conjugacy class in
`SimultaneousConjClass G σ`. -/
@[expose]
def SimultaneousConjClass.branchConjClasses (x : SimultaneousConjClass G σ) :
    Fin σ.branchPeriods.length → ConjClasses G :=
  Quotient.lift (s := generatingVectorSetoid G σ)
    (fun v ↦ v.1.branchConjClasses)
    (fun _ _ h ↦ branchConjClasses_eq_of_simultaneouslyConjugate h) x

/-- Evaluation of `SimultaneousConjClass.branchConjClasses` on `mk v`. -/
@[simp, grind =]
theorem SimultaneousConjClass.branchConjClasses_mk
    (v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }) :
    (SimultaneousConjClass.mk v).branchConjClasses = v.1.branchConjClasses := rfl

/-- A Fuchsian generator vector $v$ realizes a prescribed branch conjugacy-class tuple $C$ if
`v.branchConjClasses = C`. -/
@[expose]
def RealizesBranchClasses (v : FuchsianGeneratingVector G σ)
    (C : Fin σ.branchPeriods.length → ConjClasses G) : Prop :=
  v.branchConjClasses = C

/-- Unfolding characterization of `PaperLib.FuchsianGeneratingVector.RealizesBranchClasses`. -/
@[simp, grind =]
theorem realizesBranchClasses_iff (v : FuchsianGeneratingVector G σ)
    (C : Fin σ.branchPeriods.length → ConjClasses G) :
    v.RealizesBranchClasses C ↔ v.branchConjClasses = C := Iff.rfl

/-- Realization of branch conjugacy classes is invariant under simultaneous conjugation. -/
theorem realizesBranchClasses_conjBy_iff (h : G) (v : FuchsianGeneratingVector G σ)
    (C : Fin σ.branchPeriods.length → ConjClasses G) :
    (v.conjBy h).RealizesBranchClasses C ↔ v.RealizesBranchClasses C := by
  simp [realizesBranchClasses_iff]

/-- Element membership in `(v.branchConjClasses j).carrier` characterizes conjugacy to `v.c j`.
-/
theorem mem_branchConjClasses_iff_isConj (v : FuchsianGeneratingVector G σ)
    (j : Fin σ.branchPeriods.length) (x : G) :
    x ∈ (v.branchConjClasses j).carrier ↔ IsConj (v.c j) x := by
  rw [branchConjClasses_apply, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]

end BranchConjClasses

end FuchsianGeneratingVector

end SimultaneousConjugation

section SurfaceKernelDictionary

namespace FuchsianSignature.CocompactGroup

section HomSurfaceKernel

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- A group homomorphism `f : σ.CocompactGroup →* G` is a surface-kernel homomorphism if it is
surjective and preserves all branch generator orders of `σ.canonicalVector`. -/
@[expose]
def IsSurfaceKernelHom (f : σ.CocompactGroup →* G) : Prop :=
  Function.Surjective f ∧ (σ.canonicalVector.map f).PreservesBranchOrders

/-- Unfolding characterization of
`PaperLib.FuchsianSignature.CocompactGroup.IsSurfaceKernelHom`. -/
@[simp, grind =]
theorem isSurfaceKernelHom_iff (f : σ.CocompactGroup →* G) :
    IsSurfaceKernelHom f ↔
      Function.Surjective f ∧ (σ.canonicalVector.map f).PreservesBranchOrders :=
  Iff.rfl

/-- Surjectivity projection for `PaperLib.FuchsianSignature.CocompactGroup.IsSurfaceKernelHom`. -/
lemma IsSurfaceKernelHom.surjective {f : σ.CocompactGroup →* G} (hf : IsSurfaceKernelHom f) :
    Function.Surjective f := hf.1

/-- Branch-order preservation projection for
`PaperLib.FuchsianSignature.CocompactGroup.IsSurfaceKernelHom`. -/
lemma IsSurfaceKernelHom.preservesBranchOrders {f : σ.CocompactGroup →* G}
    (hf : IsSurfaceKernelHom f) : (σ.canonicalVector.map f).PreservesBranchOrders := hf.2

/-- Exact branch-order identity for each image `f (σ.canonicalVector.c j)` of a surface-kernel
homomorphism. -/
lemma IsSurfaceKernelHom.orderOf_c {f : σ.CocompactGroup →* G} (hf : IsSurfaceKernelHom f)
    (j : Fin σ.branchPeriods.length) :
    orderOf (f (σ.canonicalVector.c j)) = σ.branchPeriods.get j :=
  hf.2 j

/-- If `σ.canonicalVector` preserves positive branch orders and `f.ker` contains no nontrivial
torsion elements, then pushing `σ.canonicalVector` forward along `f` preserves branch orders. -/
theorem preservesBranchOrders_of_torsionFree_ker {f : σ.CocompactGroup →* G}
    (hcan : σ.canonicalVector.PreservesBranchOrders)
    (hpos : ∀ j : Fin σ.branchPeriods.length, 0 < σ.branchPeriods.get j)
    (htf : ∀ x ∈ f.ker, IsOfFinOrder x → x = 1) :
    (σ.canonicalVector.map f).PreservesBranchOrders := by
  intro j
  rw [FuchsianGeneratingVector.map_c]
  let d := orderOf (f (σ.canonicalVector.c j))
  have hd_dvd : d ∣ σ.branchPeriods.get j := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, σ.satisfiesRel_canonicalVector.1 j, map_one]
  have hker : (σ.canonicalVector.c j) ^ d ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  have hfin : IsOfFinOrder ((σ.canonicalVector.c j) ^ d) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨σ.branchPeriods.get j, hpos j, by
      rw [← pow_mul, mul_comm, pow_mul, σ.satisfiesRel_canonicalVector.1 j, one_pow]⟩
  have hm_dvd : σ.branchPeriods.get j ∣ d := by
    rw [← hcan j]
    exact orderOf_dvd_iff_pow_eq_one.mpr (htf _ hker hfin)
  exact Nat.dvd_antisymm hd_dvd hm_dvd

/-- A surjective homomorphism out of `σ.CocompactGroup` with torsion-free kernel is a
surface-kernel homomorphism when `σ.canonicalVector` preserves positive branch orders. -/
theorem isSurfaceKernelHom_of_torsionFree_ker {f : σ.CocompactGroup →* G}
    (hf : Function.Surjective f) (hcan : σ.canonicalVector.PreservesBranchOrders)
    (hpos : ∀ j : Fin σ.branchPeriods.length, 0 < σ.branchPeriods.get j)
    (htf : ∀ x ∈ f.ker, IsOfFinOrder x → x = 1) :
    IsSurfaceKernelHom f :=
  ⟨hf, preservesBranchOrders_of_torsionFree_ker hcan hpos htf⟩

/-- First isomorphism identification `(σ.CocompactGroup ⧸ f.ker) ≃* G` for any surjective
homomorphism `f : σ.CocompactGroup →* G`. -/
@[expose]
noncomputable def surfaceKernelQuotientEquiv (f : σ.CocompactGroup →* G)
    (hf : Function.Surjective f) : (σ.CocompactGroup ⧸ f.ker) ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective f hf

/-- Definitional unfolding of
`PaperLib.FuchsianSignature.CocompactGroup.surfaceKernelQuotientEquiv`. -/
lemma surfaceKernelQuotientEquiv_def (f : σ.CocompactGroup →* G) (hf : Function.Surjective f) :
    surfaceKernelQuotientEquiv f hf = QuotientGroup.quotientKerEquivOfSurjective f hf := rfl

/-- Evaluation of `surfaceKernelQuotientEquiv` on a coset `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem surfaceKernelQuotientEquiv_mk (f : σ.CocompactGroup →* G) (hf : Function.Surjective f)
    (x : σ.CocompactGroup) : surfaceKernelQuotientEquiv f hf (QuotientGroup.mk x) = f x := rfl

/-- Inverse evaluation of `surfaceKernelQuotientEquiv` on `f x`. -/
@[simp, grind =]
theorem surfaceKernelQuotientEquiv_symm_apply (f : σ.CocompactGroup →* G)
    (hf : Function.Surjective f) (x : σ.CocompactGroup) :
    (surfaceKernelQuotientEquiv f hf).symm (f x) = QuotientGroup.mk x :=
  (surfaceKernelQuotientEquiv f hf).symm_apply_apply (QuotientGroup.mk x)

/-- For any surjective homomorphism `f : σ.CocompactGroup →* G`, the subgroup index
`f.ker.index` equals `Nat.card G`. -/
theorem index_ker_eq_card (f : σ.CocompactGroup →* G) (hf : Function.Surjective f) :
    f.ker.index = Nat.card G := by
  rw [Subgroup.index_ker, f.range_eq_top_of_surjective hf, Subgroup.card_top]

/-- A homomorphism `f : σ.CocompactGroup →* G` is surjective if and only if the pushforward
`σ.canonicalVector.map f` generates `G`. -/
theorem surjective_iff_generatesGroup (f : σ.CocompactGroup →* G) :
    Function.Surjective f ↔ (σ.canonicalVector.map f).GeneratesGroup := by
  rw [FuchsianGeneratingVector.generatesGroup_iff, FuchsianGeneratingVector.generatorSet_map,
    ← MonoidHom.map_closure, σ.generatesGroup_canonicalVector, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top]

/-- The pushforward `σ.canonicalVector.map f` is a Fuchsian generating vector for `G` if and only
if `f` is a surface-kernel homomorphism. -/
theorem isGeneratingVector_map_iff (f : σ.CocompactGroup →* G) :
    (σ.canonicalVector.map f).IsGeneratingVector ↔ IsSurfaceKernelHom f := by
  rw [FuchsianGeneratingVector.isGeneratingVector_iff, isSurfaceKernelHom_iff,
    ← surjective_iff_generatesGroup, FuchsianGeneratingVector.map_longProd,
    σ.canonicalVector_longProd, map_one, eq_self_iff_true, true_and, and_comm]

/-- The universal lift `lift v hv : σ.CocompactGroup →* G` is surjective if and only if `v`
generates `G`. -/
@[simp, grind =]
theorem surjective_lift_iff (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) :
    Function.Surjective (lift v hv) ↔ v.GeneratesGroup := by
  rw [surjective_iff_generatesGroup, map_lift_canonicalVector]

/-- The universal lift `lift v hv : σ.CocompactGroup →* G` is a surface-kernel homomorphism if and
only if `v` is a Fuchsian generating vector. -/
theorem isSurfaceKernelHom_lift_iff (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) :
    IsSurfaceKernelHom (lift v hv) ↔ v.IsGeneratingVector := by
  rw [← isGeneratingVector_map_iff, map_lift_canonicalVector]

end HomSurfaceKernel

/-- Universal dictionary: surface-kernel homomorphisms `σ.CocompactGroup →* G` correspond
bijectively to Fuchsian generating vectors for $G$ of signature $\sigma$. -/
@[expose]
def surfaceKernelHomEquivGeneratingVector (G : Type*) [Group G] (σ : FuchsianSignature) :
    { f : σ.CocompactGroup →* G // IsSurfaceKernelHom f } ≃
      { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector } where
  toFun f := ⟨σ.canonicalVector.map f.1, (isGeneratingVector_map_iff f.1).mpr f.2⟩
  invFun v :=
    ⟨lift v.1 v.2.satisfiesRel, (isSurfaceKernelHom_lift_iff v.1 v.2.satisfiesRel).mpr v.2⟩
  left_inv f := Subtype.ext (by ext <;> simp)
  right_inv v := Subtype.ext (map_lift_canonicalVector v.1 v.2.satisfiesRel)

/-- Forward application of `surfaceKernelHomEquivGeneratingVector` returns
`σ.canonicalVector.map f.1`. -/
@[simp, grind =]
lemma surfaceKernelHomEquivGeneratingVector_apply_coe {G : Type*} [Group G] {σ : FuchsianSignature}
    (f : { f : σ.CocompactGroup →* G // IsSurfaceKernelHom f }) :
    ((surfaceKernelHomEquivGeneratingVector G σ f) : FuchsianGeneratingVector G σ) =
      σ.canonicalVector.map f.1 := rfl

/-- Inverse application of `surfaceKernelHomEquivGeneratingVector` agrees with `lift`. -/
@[simp, grind =]
lemma coe_surfaceKernelHomEquivGeneratingVector_symm {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : { v : FuchsianGeneratingVector G σ // v.IsGeneratingVector }) :
    ((surfaceKernelHomEquivGeneratingVector G σ).symm v : σ.CocompactGroup →* G) =
      lift v.1 v.2.satisfiesRel := rfl

end FuchsianSignature.CocompactGroup

end SurfaceKernelDictionary

section AbelianizationAndNilpotentCriteria

namespace FuchsianSignature

/-- The presented unramified cocompact Fuchsian group $\Gamma(1; [])$ of genus $1$ is
commutative. -/
theorem isMulCommutative_cocompactGroup_unramified_one :
    IsMulCommutative (unramified 1).CocompactGroup := by
  let v := (unramified 1).canonicalVector
  have hg1 : (unramified 1).orbitGenus = 1 := orbitGenus_unramified 1
  let i₀ : Fin (unramified 1).orbitGenus := ⟨0, hg1 ▸ Nat.zero_lt_one⟩
  have hlong : v.longProd = 1 := (unramified 1).canonicalVector_longProd
  have hbr : v.branchProd = 1 :=
    v.branchProd_eq_one_of_branchPeriods_eq_nil (branchPeriods_unramified 1)
  have hhyp : v.hyperbolicProd = 1 := by
    rwa [FuchsianGeneratingVector.longProd_def, hbr, mul_one] at hlong
  rw [v.hyperbolicProd_eq_commutator_of_orbitGenus_eq_one hg1] at hhyp
  have hcomm_ab : Commute (v.a i₀) (v.b i₀) := commutatorElement_eq_one_iff_mul_comm.mp hhyp
  have hpair : v.generatorSet.Pairwise Commute := by
    intro x hx y hy _
    rw [FuchsianGeneratingVector.mem_generatorSet_iff] at hx hy
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, _⟩
    · have hi : i = i₀ := Fin.ext (by omega)
      rcases hy with ⟨i', rfl⟩ | ⟨i', rfl⟩ | ⟨j', _⟩
      · exact congrArg₂ Commute (congrArg v.a hi) (congrArg v.a (Fin.ext (by omega))) |>.mpr rfl
      · simpa [hi, show i' = i₀ from Fin.ext (by omega)] using hcomm_ab
      · exact False.elim (Nat.not_lt_zero j'.val (length_branchPeriods_unramified 1 ▸ j'.isLt))
    · have hi : i = i₀ := Fin.ext (by omega)
      rcases hy with ⟨i', rfl⟩ | ⟨i', rfl⟩ | ⟨j', _⟩
      · simpa [hi, show i' = i₀ from Fin.ext (by omega)] using hcomm_ab.symm
      · exact congrArg₂ Commute (congrArg v.b hi) (congrArg v.b (Fin.ext (by omega))) |>.mpr rfl
      · exact False.elim (Nat.not_lt_zero j'.val (length_branchPeriods_unramified 1 ▸ j'.isLt))
    · exact False.elim (Nat.not_lt_zero j.val (length_branchPeriods_unramified 1 ▸ j.isLt))
  have htop : IsMulCommutative (⊤ : Subgroup (unramified 1).CocompactGroup) := by
    rw [← (unramified 1).generatesGroup_canonicalVector]
    exact Subgroup.isMulCommutative_closure hpair
  refine IsMulCommutative.of_comm fun x y ↦ ?_
  have hxy := htop.is_comm.comm ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩
  exact congrArg Subtype.val hxy

/-- The commutator subgroup of $\Gamma(1; [])$ is trivial. -/
theorem commutator_cocompactGroup_unramified_one_eq_bot :
    commutator (unramified 1).CocompactGroup = ⊥ :=
  (commutator_eq_bot_iff (unramified 1).CocompactGroup).mpr
    isMulCommutative_cocompactGroup_unramified_one

end FuchsianSignature

private lemma abelianization_of_surjective {G : Type*} [Group G] :
    Function.Surjective (Group.Abelianization.of (G := G)) :=
  QuotientGroup.mk_surjective

private lemma abelianization_map_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) : Function.Surjective (Group.Abelianization.map f) := fun y ↦ by
  obtain ⟨h, rfl⟩ := abelianization_of_surjective y
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨Group.Abelianization.of g, by simp⟩

namespace FuchsianSignature.CocompactGroup

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- If there is no surjective homomorphism `Abelianization σ.CocompactGroup →* Abelianization G`,
then no surface-kernel homomorphism `σ.CocompactGroup →* G` exists. -/
theorem not_exists_isSurfaceKernelHom_of_no_ab_surj
    (hno : ¬ ∃ φ : Group.Abelianization σ.CocompactGroup →* Group.Abelianization G,
      Function.Surjective φ) :
    ¬ ∃ f : σ.CocompactGroup →* G, IsSurfaceKernelHom f := by
  rintro ⟨f, hf⟩
  exact hno ⟨Group.Abelianization.map f, abelianization_map_surjective hf.surjective⟩

end FuchsianSignature.CocompactGroup

namespace FuchsianGeneratingVector

/-- If there is no surjective homomorphism `Abelianization σ.CocompactGroup →* Abelianization G`,
then $G$ admits no Fuchsian generating vector of signature $\sigma$. -/
theorem not_exists_isGeneratingVector_of_no_ab_surj (G : Type*) [Group G] (σ : FuchsianSignature)
    (hno : ¬ ∃ φ : Group.Abelianization σ.CocompactGroup →* Group.Abelianization G,
      Function.Surjective φ) :
    ¬ ∃ v : FuchsianGeneratingVector G σ, v.IsGeneratingVector := by
  rintro ⟨v, hv⟩
  exact FuchsianSignature.CocompactGroup.not_exists_isSurfaceKernelHom_of_no_ab_surj hno
    ⟨FuchsianSignature.CocompactGroup.lift v hv.satisfiesRel,
      (FuchsianSignature.CocompactGroup.isSurfaceKernelHom_lift_iff v hv.satisfiesRel).mpr hv⟩

section AbelianizationFiniteness

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- When $\sigma$ has orbit genus $0$ and positive branch periods, any group generated by a
relation-satisfying vector $v$ has finite abelianization. -/
theorem finite_abelianization_of_generates (v : FuchsianGeneratingVector G σ)
    (hrel : v.SatisfiesRel) (hgen : v.GeneratesGroup) (hg0 : σ.orbitGenus = 0)
    (hpos : ∀ j : Fin σ.branchPeriods.length, 0 < σ.branchPeriods.get j) :
    Finite (Group.Abelianization G) := by
  let w : FuchsianGeneratingVector (Group.Abelianization G) σ := v.map Group.Abelianization.of
  have hw_gen : w.GeneratesGroup := hgen.map_of_surjective abelianization_of_surjective
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_iff.mpr ⟨w.generatorSet, hw_gen, w.finite_generatorSet⟩
  have htor_set : w.generatorSet ⊆ (CommGroup.torsion (Group.Abelianization G) : Set _) := by
    rw [w.generatorSet_eq_range_c_of_orbitGenus_eq_zero hg0]
    rintro _ ⟨j, rfl⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨σ.branchPeriods.get j, hpos j, (hrel.map Group.Abelianization.of).1 j⟩
  have htor : IsMulTorsion (Group.Abelianization G) :=
    CommGroup.torsion_eq_top_iff.mp (top_unique (hw_gen ▸ (Subgroup.closure_le _).mpr htor_set))
  exact CommGroup.finite_of_fg_isMulTorsion (Group.Abelianization G) htor

end AbelianizationFiniteness

end FuchsianGeneratingVector

namespace FuchsianSignature.CocompactGroup

/-- The abelianization of `σ.CocompactGroup` is finite whenever $\sigma$ has orbit genus $0$ and
strictly positive branch periods. -/
theorem finite_abelianization_of_orbitGenus_eq_zero (σ : FuchsianSignature)
    (hg0 : σ.orbitGenus = 0)
    (hpos : ∀ j : Fin σ.branchPeriods.length, 0 < σ.branchPeriods.get j) :
    Finite (Group.Abelianization σ.CocompactGroup) :=
  σ.canonicalVector.finite_abelianization_of_generates σ.satisfiesRel_canonicalVector
    σ.generatesGroup_canonicalVector hg0 hpos

end FuchsianSignature.CocompactGroup

namespace FuchsianGeneratingVector

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- Any group generated by a relation-satisfying vector of signature $\sigma$ has abelianization
cardinality dividing `Nat.card (Abelianization σ.CocompactGroup)`. -/
theorem natCard_abelianization_dvd_of_finite (v : FuchsianGeneratingVector G σ)
    (hrel : v.SatisfiesRel) (hgen : v.GeneratesGroup) :
    Nat.card (Group.Abelianization G) ∣ Nat.card (Group.Abelianization σ.CocompactGroup) := by
  have hsurj : Function.Surjective (FuchsianSignature.CocompactGroup.lift v hrel) :=
    (FuchsianSignature.CocompactGroup.surjective_lift_iff v hrel).mpr hgen
  exact Subgroup.card_dvd_of_surjective (abelianization_map_surjective hsurj)

end FuchsianGeneratingVector

/-- Every group that is both nilpotent and perfect is a subsingleton. -/
theorem Group.subsingleton_of_isNilpotent_of_isPerfect (G : Type*) [Group G]
    [Group.IsNilpotent G] [Group.IsPerfect G] : Subsingleton G := by
  by_contra! hnt
  exact Group.IsPerfect.not_isNilpotent G inferInstance

namespace FuchsianGeneratingVector

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- If a nontrivial group $G$ is generated by a relation-satisfying vector of orbit genus $0$ and
pairwise coprime branch periods, then $G$ is not nilpotent. -/
theorem not_isNilpotent_of_orbitGenus_eq_zero_of_coprime [Nontrivial G]
    (v : FuchsianGeneratingVector G σ) (hrel : v.SatisfiesRel) (hgen : v.GeneratesGroup)
    (hg0 : σ.orbitGenus = 0) (hcop : σ.branchPeriods.Pairwise Nat.Coprime) :
    ¬ Group.IsNilpotent G := by
  have : Group.IsPerfect G :=
    v.isPerfect_of_orbitGenus_eq_zero_of_pairwise_coprime hrel hgen hg0 hcop
  exact Group.IsPerfect.not_isNilpotent G

end FuchsianGeneratingVector

end AbelianizationAndNilpotentCriteria

section Witnesses

namespace FuchsianGeneratingVector

/-- The $(0; [2, 3, 5])$ subgroup `permFiveTwoThreeFiveSubgroup` of `Equiv.Perm (Fin 5)` is not
nilpotent. -/
theorem not_isNilpotent_permFiveTwoThreeFiveSubgroup :
    ¬ Group.IsNilpotent permFiveTwoThreeFiveSubgroup :=
  permFiveTwoThreeFiveVector.not_isNilpotent_of_orbitGenus_eq_zero_of_coprime
    isGeneratingVector_permFiveTwoThreeFiveVector.satisfiesRel
    isGeneratingVector_permFiveTwoThreeFiveVector.generatesGroup rfl (by decide)

/-- The $(0; [2, 2])$ generating vector `intUnitsElementaryTwoVector` and the trivial vector
`intUnitsTrivialVector` in $\mathbb{Z}^\times$ are not simultaneously conjugate. -/
theorem not_simultaneouslyConjugate_intUnits :
    ¬ intUnitsElementaryTwoVector.SimultaneouslyConjugate intUnitsTrivialVector := by
  rintro ⟨h, hh⟩
  have hc := congrFun (congrArg c hh) ⟨0, by simp⟩
  rw [conjBy_c, intUnitsElementaryTwoVector_c, intUnitsTrivialVector_c, mul_right_comm,
    mul_inv_cancel, one_mul] at hc
  revert hc; decide

/-- `intUnitsTrivialVector` does not realize the branch conjugacy classes of
`intUnitsElementaryTwoVector`. -/
theorem not_realizesBranchClasses_intUnitsTrivial :
    ¬ intUnitsTrivialVector.RealizesBranchClasses
        intUnitsElementaryTwoVector.branchConjClasses := by
  intro h
  have h0 := congrFun h ⟨0, by simp⟩
  simp only [branchConjClasses_apply, intUnitsTrivialVector_c, intUnitsElementaryTwoVector_c,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at h0
  revert h0; decide

end FuchsianGeneratingVector

namespace FuchsianSignature

/-- By commutativity, `(unramified 1).CocompactGroup` is nilpotent (positive witness contrasting
with `not_isNilpotent_permFiveTwoThreeFiveSubgroup`). -/
theorem isNilpotent_cocompactGroup_unramified_one :
    Group.IsNilpotent (unramified 1).CocompactGroup :=
  ⟨1, by
    rw [Subgroup.upperCentralSeries_one, ← commutator_eq_bot_iff_center_eq_top]
    exact commutator_cocompactGroup_unramified_one_eq_bot⟩

end FuchsianSignature

namespace FuchsianSignature.CocompactGroup

/-- Positive surface-kernel witness: lifting `intUnitsElementaryTwoVector` yields a surface-kernel
homomorphism $\Gamma(0; [2, 2]) \twoheadrightarrow \mathbb{Z}^\times$. -/
theorem isSurfaceKernelHom_lift_intUnitsElementaryTwo :
    IsSurfaceKernelHom (lift FuchsianGeneratingVector.intUnitsElementaryTwoVector
      FuchsianGeneratingVector.satisfiesRel_intUnitsElementaryTwoVector) :=
  (isSurfaceKernelHom_lift_iff _ _).mpr
    FuchsianGeneratingVector.isGeneratingVector_intUnitsElementaryTwoVector

/-- Negative surface-kernel witness: lifting `intUnitsTrivialVector` does not yield a
surface-kernel homomorphism $\Gamma(0; [2, 2]) \to^* \mathbb{Z}^\times$. -/
theorem not_isSurfaceKernelHom_lift_intUnitsTrivial :
    ¬ IsSurfaceKernelHom (lift FuchsianGeneratingVector.intUnitsTrivialVector
      FuchsianGeneratingVector.satisfiesRel_intUnitsTrivialVector) := by
  rw [isSurfaceKernelHom_lift_iff]
  exact FuchsianGeneratingVector.not_isGeneratingVector_intUnitsTrivialVector

end FuchsianSignature.CocompactGroup

end Witnesses

end PaperLib
