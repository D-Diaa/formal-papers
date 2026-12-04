module

public import PaperLib.RepresentationTheory.GaloisLattice.OrderTwo
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.RepresentationTheory.Homological.TateCohomology.FiniteGeneration
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.RepresentationTheory.Rep.Ihom
public import TauCeti.RepresentationTheory.Rep.Trivial

import TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees

/-!
# Contragredient Pontryagin Duality for Tate and Group Cohomology

For a finite group `G` and a `ℤ`-projective integral representation `M : Rep ℤ G` (in particular,
any integral `G`-lattice), applying the internal hom functor `Rep.ihom M` to the short exact
sequence `0 → ℤ → ℚ → AddCircle (1 : ℚ) → 0` of trivial `G`-modules produces a short exact
sequence `0 → M.dual → Hom_ℤ(M, ℚ) → Hom_ℤ(M, ℚ/ℤ) → 0` whose middle term has vanishing Tate
cohomology in all integer degrees. Combining the resulting Tate connecting isomorphism with the
low-degree norm-quotient and norm-kernel descriptions identifies `H¹(G, M.dual)` (and
`Ĥ¹(G, M.dual)`) with the Pontryagin character module `CharacterModule (tateCohomology M (-1))`
(and equivalently with `tateCohomology M (-1) →ₗ[ℤ] AddCircle (1 : ℚ)`), together with subgroup
restrictions along `H ≤ G`, finiteness, cardinality equality, vanishing equivalences, and explicit
separation witnesses on `Multiplicative (ZMod 2)`.

## Main declarations

* `CharacterModule.intLinearEquivLinearMap`: `ℤ`-linear equivalence between `CharacterModule A`
  and `A →ₗ[ℤ] AddCircle (1 : ℚ)`.
* `Rep.ihomTrivialSelfIso`, `Rep.resDualIso`: canonical isomorphisms
  `(Rep.ihom M).obj (Rep.trivial R G R) ≅ M.dual` and `Rep.res f M.dual ≅ (Rep.res f M).dual`.
* `TauCeti.TateCohomology.isZero_tateCohomology_ihom_trivial_rat`,
  `TauCeti.TateCohomology.tateCohomologyIhomAddCircleZeroIsoDualOne`: vanishing of
  `Ĥⁿ(G, Hom_ℤ(M, ℚ))` in all degrees and connecting isomorphism
  `Ĥ⁰(G, Hom_ℤ(M, ℚ/ℤ)) ≅ Ĥ¹(G, M.dual)`.
* `TauCeti.TateCohomology.mem_invariants_linHom_trivial_iff`,
  `TauCeti.TateCohomology.norm_linHom_trivial_apply`,
  `TauCeti.TateCohomology.mem_range_norm_linHom_trivial_addCircle_iff`: explicit descriptions of
  invariants and norm image on `Hom_ℤ(M, ℚ/ℤ)` via Baer extension into `AddCircle (1 : ℚ)`.
* `TauCeti.TateCohomology.tateCohomologyIhomAddCircleZeroLinearEquivCharacterModule`,
  `TauCeti.TateCohomology.tateCohomologyOneDualLinearEquivCharacterModule`,
  `TauCeti.TateCohomology.groupCohomologyOneDualLinearEquivCharacterModule`,
  `TauCeti.TateCohomology.groupCohomologyOneDualLinearEquivLinearMap`: contragredient Pontryagin
  duality equivalences over `G`.
* `TauCeti.TateCohomology.groupCohomologyOneResDualLinearEquivCharacterModule`,
  `TauCeti.TateCohomology.groupCohomologyOneResDualLinearEquivLinearMap`,
  `TauCeti.TateCohomology.finite_groupCohomology_one_res_dual`,
  `TauCeti.TateCohomology.natCard_groupCohomology_one_res_dual_eq`,
  `TauCeti.TateCohomology.isZero_groupCohomology_one_res_dual_iff`,
  `TauCeti.TateCohomology.isZero_tateCohomology_negOne_res_dual_iff`: subgroup restriction
  Pontryagin duality, finiteness, order equality, and reflexive contragredient vanishing exchange.
* `TauCeti.TateCohomology.natCard_groupCohomology_one_dual_orderTwoSignLattice`,
  `TauCeti.TateCohomology.exists_nontrivial_and_isZero_pontryaginDuality_zmod2`: `[Nontrivial]`
  separation witnesses comparing `Rep.orderTwoSignLattice` (`Nat.card = 2` on both sides) and the
  trivial representation (both sides zero) of `Multiplicative (ZMod 2)`.
-/

public section

open CategoryTheory Limits

private def addMonoidHomToIntLinearMap {X Y : Type*} [AddCommGroup X] [Module ℤ X]
    [AddCommGroup Y] [Module ℤ Y] (f : X →+ Y) : X →ₗ[ℤ] Y where
  __ := f
  map_smul' n x := map_intCast_smul f ℤ ℤ n x

namespace CharacterModule

section IntLinearMap

variable (A : Type*) [AddCommGroup A] [Module ℤ A]

/-- The Pontryagin character module `CharacterModule A` is `ℤ`-linearly equivalent to the module of
`ℤ`-linear maps `A →ₗ[ℤ] AddCircle (1 : ℚ)`. -/
def intLinearEquivLinearMap : CharacterModule A ≃ₗ[ℤ] (A →ₗ[ℤ] AddCircle (1 : ℚ)) :=
  AddEquiv.toIntLinearEquiv
    { toFun := addMonoidHomToIntLinearMap
      invFun := LinearMap.toAddMonoidHom
      left_inv := fun χ ↦ by ext a; rfl
      right_inv := fun f ↦ by ext a; rfl
      map_add' := fun χ ψ ↦ by ext a; rfl }

/-- Forward evaluation of `CharacterModule.intLinearEquivLinearMap`. -/
@[simp, grind =]
theorem intLinearEquivLinearMap_apply (χ : CharacterModule A) (a : A) :
    intLinearEquivLinearMap A χ a = χ a := by
  rfl

/-- Inverse evaluation of `CharacterModule.intLinearEquivLinearMap`. -/
@[simp, grind =]
theorem intLinearEquivLinearMap_symm_apply (f : A →ₗ[ℤ] AddCircle (1 : ℚ)) (a : A) :
    (intLinearEquivLinearMap A).symm f a = f a := by
  rfl

end IntLinearMap

/-- An abelian group is a subsingleton if and only if its Pontryagin character module is a
subsingleton, because characters into `AddCircle (1 : ℚ)` separate points. -/
@[simp, grind =]
theorem subsingleton_iff (A : Type*) [AddCommGroup A] :
    Subsingleton (CharacterModule A) ↔ Subsingleton A := by
  refine ⟨fun h ↦ ⟨fun a b ↦ sub_eq_zero.mp <|
    CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_⟩, fun h ↦ ⟨fun χ ψ ↦ ?_⟩⟩
  · rw [Subsingleton.elim χ 0]
    rfl
  · ext a
    rw [Subsingleton.elim a 0, map_zero, map_zero]

end CharacterModule

namespace Rep

universe u v v' w

section Dual

variable {R : Type u} [CommRing R] {G : Type v} [Group G]

/-- The internal hom from `M : Rep R G` into the trivial rank-one representation `R` is canonically
isomorphic in `Rep R G` to the contragredient dual `M.dual`. -/
noncomputable def ihomTrivialSelfIso (M : Rep.{u} R G) :
    (Rep.ihom M).obj (Rep.trivial R G R) ≅ M.dual :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl R (Module.Dual R M)) fun g ↦ by
    ext φ m
    rfl)

/-- Forward evaluation of `Rep.ihomTrivialSelfIso`. -/
@[simp↓, grind =]
theorem ihomTrivialSelfIso_hom_apply (M : Rep.{u} R G) (φ : M →ₗ[R] R) (m : M) :
    (ihomTrivialSelfIso M).hom.hom φ m = φ m := by
  rfl

/-- Inverse evaluation of `Rep.ihomTrivialSelfIso`. -/
@[simp↓, grind =]
theorem ihomTrivialSelfIso_inv_apply (M : Rep.{u} R G) (φ : Module.Dual R M) (m : M) :
    DFunLike.coe (F := M →ₗ[R] R) ((ihomTrivialSelfIso M).inv.hom φ) m = φ m := by
  rfl

/-- Restricting a contragredient dual representation along a group homomorphism `f : H →* G` is
canonically isomorphic to taking the contragredient dual of the restricted representation. -/
noncomputable def resDualIso {H : Type v'} [Group H] (f : H →* G) (M : Rep.{w} R G) :
    Rep.res f M.dual ≅ (Rep.res f M).dual :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl R (Module.Dual R M)) fun h ↦ by
    ext φ m
    simp [Representation.dual_apply, Module.Dual.transpose_apply])

/-- Forward evaluation of `Rep.resDualIso`. -/
@[simp, grind =]
theorem resDualIso_hom_apply {H : Type v'} [Group H] (f : H →* G) (M : Rep.{w} R G)
    (φ : Module.Dual R M) (m : M) :
    (resDualIso f M).hom.hom φ m = φ m := by
  rfl

/-- Inverse evaluation of `Rep.resDualIso`. -/
@[simp, grind =]
theorem resDualIso_inv_apply {H : Type v'} [Group H] (f : H →* G) (M : Rep.{w} R G)
    (φ : Module.Dual R (Rep.res f M)) (m : M) :
    (resDualIso f M).inv.hom φ m = φ m := by
  rfl

end Dual

end Rep

namespace TauCeti.TateCohomology

section LinHomTrivial

variable {R G : Type*} [CommRing R] [Group G]

/-- A linear map `ℓ : V →ₗ[R] N` into a trivial `G`-module is `G`-equivariant if and only if it
vanishes on the coinvariant kernel `I_G V`. -/
@[simp, grind =]
theorem isIntertwiningMap_trivial_iff {V N : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ρ : Representation R G V) (ℓ : V →ₗ[R] N) :
    ρ.IsIntertwiningMap (Representation.trivial R G N) ℓ ↔
      Representation.Coinvariants.ker ρ ≤ LinearMap.ker ℓ := by
  rw [Representation.Coinvariants.ker, Submodule.span_le, Set.range_subset_iff]
  refine ⟨fun h ⟨g, m⟩ ↦ ?_, fun h ↦ ⟨fun g m ↦ ?_⟩⟩
  · have hg := h.isIntertwining g m
    rw [Representation.trivial_apply] at hg
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hg, sub_self]
  · have hm : ℓ (ρ g m - m) = 0 := h (g, m)
    rw [Representation.trivial_apply]
    exact sub_eq_zero.mp (by rwa [map_sub] at hm)

/-- A linear map `ℓ : V →ₗ[R] N` into a trivial `G`-module is `G`-invariant under the internal-hom
action `(g • ℓ)(m) = ℓ(g⁻¹ • m)` if and only if it vanishes on the coinvariant kernel `I_G V`. -/
@[grind =]
theorem mem_invariants_linHom_trivial_iff {V N : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ρ : Representation R G V) (ℓ : V →ₗ[R] N) :
    ℓ ∈ (ρ.linHom (Representation.trivial R G N)).invariants ↔
      Representation.Coinvariants.ker ρ ≤ LinearMap.ker ℓ := by
  rw [Representation.mem_invariants, Representation.Coinvariants.ker, Submodule.span_le,
    Set.range_subset_iff]
  refine ⟨fun h ⟨g, m⟩ ↦ ?_, fun h g ↦ LinearMap.ext fun m ↦ ?_⟩
  · have hg := LinearMap.congr_fun (h g⁻¹) m
    simp only [Representation.linHom_apply, LinearMap.comp_apply,
      Representation.trivial_apply, inv_inv] at hg
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hg, sub_self]
  · have hm : ℓ (ρ g⁻¹ m - m) = 0 := h (g⁻¹, m)
    simp only [Representation.linHom_apply, LinearMap.comp_apply,
      Representation.trivial_apply]
    exact sub_eq_zero.mp (by rwa [map_sub] at hm)

/-- On linear maps into a trivial `G`-module, the group norm operator `N_G` acts by precomposition
with the norm `N_G` on the source module. -/
@[simp, grind =]
theorem norm_linHom_trivial_apply [Fintype G] {V N : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ρ : Representation R G V) (μ : V →ₗ[R] N) (m : V) :
    ((ρ.linHom (Representation.trivial R G N)).norm μ) m = μ (ρ.norm m) := by
  simp only [Representation.norm, LinearMap.sum_apply, map_sum,
    Representation.linHom_apply, LinearMap.comp_apply, Representation.trivial_apply]
  exact Fintype.sum_equiv (Equiv.inv G) (fun g ↦ μ (ρ g⁻¹ m)) (fun g ↦ μ (ρ g m))
    fun g ↦ by simp

/-- The coinvariant kernel `I_G V` is contained in the kernel of the group norm `N_G`. -/
theorem coinvariantsKer_le_ker_norm [Fintype G] {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) :
    Representation.Coinvariants.ker ρ ≤ LinearMap.ker ρ.norm := by
  rw [Representation.Coinvariants.ker, Submodule.span_le, Set.range_subset_iff]
  rintro ⟨g, m⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ρ.norm_self_apply, sub_self]

/-- A `ℤ`-linear map `ℓ : V →ₗ[ℤ] AddCircle (1 : ℚ)` lies in the image of the group norm on
`Hom_ℤ(V, ℚ/ℤ)` if and only if it vanishes on both `I_G V` and `ker N_G` (and, since
`I_G V ≤ ker N_G`, equivalently on `ker N_G`), by divisibility/injectivity of `AddCircle (1 : ℚ)`.
-/
theorem mem_range_norm_linHom_trivial_addCircle_iff [Fintype G] {V : Type*}
    [AddCommGroup V] [Module ℤ V] (ρ : Representation ℤ G V)
    (ℓ : V →ₗ[ℤ] AddCircle (1 : ℚ)) :
    ℓ ∈ LinearMap.range (ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).norm ↔
      Representation.Coinvariants.ker ρ ≤ LinearMap.ker ℓ ∧
        LinearMap.ker ρ.norm ≤ LinearMap.ker ℓ := by
  refine ⟨?_, fun ⟨_, hker⟩ ↦ ?_⟩
  · rintro ⟨μ, rfl⟩
    have hker : LinearMap.ker ρ.norm ≤
        LinearMap.ker ((ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).norm μ) := by
      intro m hm
      rw [LinearMap.mem_ker] at hm ⊢
      rw [norm_linHom_trivial_apply, hm, map_zero]
    exact ⟨(coinvariantsKer_le_ker_norm ρ).trans hker, hker⟩
  · let _ : Module ℤ (LinearMap.range ρ.norm) := (LinearMap.range ρ.norm).module
    let _ : Module ℤ (V ⧸ LinearMap.ker ρ.norm) := Submodule.Quotient.module _
    let q : LinearMap.range ρ.norm →ₗ[ℤ] AddCircle (1 : ℚ) :=
      (Submodule.liftQ (LinearMap.ker ρ.norm) ℓ hker).comp
        (LinearMap.quotKerEquivRange ρ.norm).symm.toLinearMap
    obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective
      (LinearMap.range ρ.norm).subtype (Submodule.injective_subtype _) q.toAddMonoidHom
    refine ⟨addMonoidHomToIntLinearMap χ, LinearMap.ext fun m ↦ ?_⟩
    rw [norm_linHom_trivial_apply]
    have hχm := DFunLike.congr_fun hχ ⟨ρ.norm m, ⟨m, rfl⟩⟩
    change χ (ρ.norm m) = q ⟨ρ.norm m, ⟨m, rfl⟩⟩ at hχm
    have hqm : q ⟨ρ.norm m, ⟨m, rfl⟩⟩ = ℓ m := by
      have heq : (LinearMap.quotKerEquivRange ρ.norm).symm ⟨ρ.norm m, ⟨m, rfl⟩⟩ =
          Submodule.Quotient.mk m :=
        (LinearEquiv.symm_apply_eq _).mpr rfl
      simp [q, heq]
    exact hχm.trans hqm

end LinHomTrivial

section FiniteGroup

variable {G : Type} [Group G] [Fintype G]

/-- Tate cohomology of `Hom_ℤ(M, ℚ)` vanishes as a subsingleton in every integer degree because
multiplication by `Nat.card G` is invertible on `M →ₗ[ℤ] ℚ` and annihilates Tate cohomology. -/
instance subsingleton_tateCohomology_ihom_trivial_rat (M : Rep ℤ G) (n : ℤ) :
    Subsingleton (tateCohomology ((Rep.ihom M).obj (Rep.trivial ℤ G ℚ)) n) := by
  let A := (Rep.ihom M).obj (Rep.trivial ℤ G ℚ)
  have hcard : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hbij : Function.Bijective (fun f : A.V ↦ (Nat.card G : ℤ) • f) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun (f : M →ₗ[ℤ] ℚ) ↦ (Nat.card G : ℚ)⁻¹ • f, fun (f : M →ₗ[ℤ] ℚ) ↦ ?_,
        fun (f : M →ₗ[ℤ] ℚ) ↦ ?_⟩
    · apply LinearMap.ext
      intro m
      change (Nat.card G : ℚ)⁻¹ * ((Nat.card G : ℤ) • f m) = f m
      rw [zsmul_eq_mul, Int.cast_natCast, inv_mul_cancel_left₀ hcard]
    · apply LinearMap.ext
      intro m
      change (Nat.card G : ℤ) • ((Nat.card G : ℚ)⁻¹ * f m) = f m
      rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel_left₀ hcard]
  have hsmul := smul_bijective (Nat.card G : ℤ) A hbij n
  refine ⟨fun x y ↦ hsmul.1 ?_⟩
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    natCard_nsmul_eq_zero, natCard_nsmul_eq_zero]

/-- Tate cohomology of `Hom_ℤ(M, ℚ)` is zero in every integer degree. -/
theorem isZero_tateCohomology_ihom_trivial_rat (M : Rep ℤ G) (n : ℤ) :
    IsZero (tateCohomology ((Rep.ihom M).obj (Rep.trivial ℤ G ℚ)) n) :=
  ModuleCat.isZero_of_subsingleton _

/-- For a `ℤ`-projective representation `M : Rep ℤ G`, the Tate connecting homomorphism of
`0 → M.dual → Hom_ℤ(M, ℚ) → Hom_ℤ(M, ℚ/ℤ) → 0` induces an isomorphism
`Ĥ⁰(G, Hom_ℤ(M, ℚ/ℤ)) ≅ Ĥ¹(G, M.dual)`. -/
noncomputable def tateCohomologyIhomAddCircleZeroIsoDualOne (M : Rep ℤ G)
    [Module.Projective ℤ M] :
    tateCohomology ((Rep.ihom M).obj (Rep.trivial ℤ G (AddCircle (1 : ℚ)))) 0 ≅
      tateCohomology M.dual 1 :=
  ((_root_.TateCohomology.map_tateComplexFunctor_shortExact
      (Rep.shortExact_map_ihom M (Rep.ratAddCircleShortComplex_shortExact G))).δIso 0 1 rfl
      (isZero_tateCohomology_ihom_trivial_rat M 0)
      (isZero_tateCohomology_ihom_trivial_rat M 1)) ≪≫
    (tateCohomologyFunctor 1).mapIso (Rep.ihomTrivialSelfIso M)

private noncomputable def ihomLinHomIso (M : Rep ℤ G) :
    (Rep.ihom M).obj (Rep.trivial ℤ G (AddCircle (1 : ℚ))) ≅
      Rep.of (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))) :=
  Rep.mkIso (Representation.Equiv.refl _)

private noncomputable def hNegOneQuotientEquiv (M : Rep ℤ G) :
    ((LinearMap.ker M.ρ.norm) ⧸ ((HNegOneπ M).hom.toAddMonoidHom).ker) ≃+
      tateCohomology M (-1) :=
  QuotientAddGroup.quotientKerEquivOfSurjective (HNegOneπ M).hom.toAddMonoidHom
    ((ModuleCat.epi_iff_surjective (HNegOneπ M)).mp inferInstance)

private theorem ker_HNegOneπ_eq (M : Rep ℤ G) :
    ((HNegOneπ M).hom.toAddMonoidHom).ker =
      ((Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker M.ρ.norm)).toAddSubgroup :=
  AddSubgroup.ext fun x ↦ HNegOneπ_eq_zero_iff (M := M) x

private theorem invariant_le_ker_HNegOneπ (M : Rep ℤ G)
    (μ : (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants) :
    ((HNegOneπ M).hom.toAddMonoidHom).ker ≤
      (μ.1.toAddMonoidHom.comp (LinearMap.ker M.ρ.norm).toAddSubgroup.subtype).ker := by
  rw [ker_HNegOneπ_eq]
  intro x hx
  have hx' : x.1 ∈ Representation.Coinvariants.ker M.ρ := hx
  exact (mem_invariants_linHom_trivial_iff M.ρ μ.1).mp μ.2 hx'

private noncomputable def linHomInvariantCharacter (M : Rep ℤ G)
    (μ : (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants) :
    CharacterModule (tateCohomology M (-1)) :=
  (QuotientAddGroup.lift ((HNegOneπ M).hom.toAddMonoidHom).ker
    (μ.1.toAddMonoidHom.comp (LinearMap.ker M.ρ.norm).toAddSubgroup.subtype)
    (invariant_le_ker_HNegOneπ M μ)).comp
    (hNegOneQuotientEquiv M).symm.toAddMonoidHom

private theorem linHomInvariantCharacter_HNegOneπ (M : Rep ℤ G)
    (μ : (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants)
    (x : LinearMap.ker M.ρ.norm) :
    linHomInvariantCharacter M μ (HNegOneπ M x) = μ.1 x.1 := by
  have he : (hNegOneQuotientEquiv M).symm (HNegOneπ M x) = QuotientAddGroup.mk x :=
    (AddEquiv.symm_apply_eq (hNegOneQuotientEquiv M)).mpr rfl
  exact congrArg
    (QuotientAddGroup.lift ((HNegOneπ M).hom.toAddMonoidHom).ker
      (μ.1.toAddMonoidHom.comp (LinearMap.ker M.ρ.norm).toAddSubgroup.subtype)
      (invariant_le_ker_HNegOneπ M μ)) he

private noncomputable def linHomInvariantsToCharacter (M : Rep ℤ G) :
    (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants →+
      CharacterModule (tateCohomology M (-1)) where
  toFun := linHomInvariantCharacter M
  map_zero' := by
    ext z
    induction z using HNegOne_induction_on with
    | h x =>
      rw [linHomInvariantCharacter_HNegOneπ]
      rfl
  map_add' μ ν := by
    ext z
    induction z using HNegOne_induction_on with
    | h x =>
      change linHomInvariantCharacter M (μ + ν) (HNegOneπ M x) =
        linHomInvariantCharacter M μ (HNegOneπ M x) +
          linHomInvariantCharacter M ν (HNegOneπ M x)
      rw [linHomInvariantCharacter_HNegOneπ, linHomInvariantCharacter_HNegOneπ,
        linHomInvariantCharacter_HNegOneπ]
      rfl

private noncomputable def normQuotientAddEquivCharacterModule (M : Rep ℤ G) :
    ((M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants ⧸
      (LinearMap.range (M.ρ.linHom
        (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).norm).submoduleOf
        (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants) ≃+
      CharacterModule (tateCohomology M (-1)) := by
  let S := ((LinearMap.range (M.ρ.linHom
      (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).norm).submoduleOf
      (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants).toAddSubgroup
  have hker : S = (linHomInvariantsToCharacter M).ker := by
    ext μ
    change (μ.1 ∈ LinearMap.range _) ↔ linHomInvariantsToCharacter M μ = 0
    rw [mem_range_norm_linHom_trivial_addCircle_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨(mem_invariants_linHom_trivial_iff M.ρ μ.1).mp μ.2,
      fun m hm ↦ ?_⟩⟩
    · ext z
      induction z using HNegOne_induction_on with
      | h x =>
        change linHomInvariantCharacter M μ (HNegOneπ M x) = 0
        rw [linHomInvariantCharacter_HNegOneπ]
        exact h x.2
    · have hx := DFunLike.congr_fun h (HNegOneπ M ⟨m, hm⟩)
      change linHomInvariantCharacter M μ (HNegOneπ M ⟨m, hm⟩) = 0 at hx
      rw [linHomInvariantCharacter_HNegOneπ] at hx
      exact hx
  have hsurj : Function.Surjective (linHomInvariantsToCharacter M) := by
    intro χ
    let _ : Module ℤ (LinearMap.ker M.ρ.norm) := (LinearMap.ker M.ρ.norm).module
    let χ₀ : CharacterModule (LinearMap.ker M.ρ.norm) :=
      χ.comp (HNegOneπ M).hom.toAddMonoidHom
    obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective
      (LinearMap.ker M.ρ.norm).subtype (Submodule.injective_subtype _) χ₀
    let ℓ : M →ₗ[ℤ] AddCircle (1 : ℚ) := addMonoidHomToIntLinearMap ψ
    have hℓ : ℓ ∈ (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))).invariants := by
      rw [mem_invariants_linHom_trivial_iff]
      intro m hm
      have hmn : m ∈ LinearMap.ker M.ρ.norm := coinvariantsKer_le_ker_norm M.ρ hm
      have hψm := DFunLike.congr_fun hψ ⟨m, hmn⟩
      change ℓ m = χ (HNegOneπ M ⟨m, hmn⟩) at hψm
      have hzero : HNegOneπ M ⟨m, hmn⟩ = 0 := (HNegOneπ_eq_zero_iff (M := M) ⟨m, hmn⟩).mpr hm
      rw [LinearMap.mem_ker, hψm, hzero, map_zero]
    refine ⟨⟨ℓ, hℓ⟩, ?_⟩
    ext z
    induction z using HNegOne_induction_on with
    | h x =>
      change linHomInvariantCharacter M ⟨ℓ, hℓ⟩ (HNegOneπ M x) = χ (HNegOneπ M x)
      rw [linHomInvariantCharacter_HNegOneπ]
      exact DFunLike.congr_fun hψ x
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (linHomInvariantsToCharacter M) hsurj)

/-- Degree-zero Tate cohomology of `M⋆ = Hom_ℤ(M, ℚ/ℤ)` is canonically `ℤ`-linearly equivalent to
the Pontryagin character module `CharacterModule (tateCohomology M (-1))`. -/
noncomputable def tateCohomologyIhomAddCircleZeroLinearEquivCharacterModule (M : Rep ℤ G) :
    tateCohomology ((Rep.ihom M).obj (Rep.trivial ℤ G (AddCircle (1 : ℚ)))) 0 ≃ₗ[ℤ]
      CharacterModule (tateCohomology M (-1)) :=
  ((tateCohomologyFunctor 0).mapIso (ihomLinHomIso M)).toLinearEquiv ≪≫ₗ
    (H0IsoNormQuotient
      (Rep.of (M.ρ.linHom (Representation.trivial ℤ G (AddCircle (1 : ℚ)))))).toLinearEquiv ≪≫ₗ
    (normQuotientAddEquivCharacterModule M).toIntLinearEquiv

/-- For a `ℤ`-projective representation `M : Rep ℤ G`, `Ĥ¹(G, M.dual)` is canonically `ℤ`-linearly
equivalent to the Pontryagin character module of `Ĥ⁻¹(G, M)`. -/
noncomputable def tateCohomologyOneDualLinearEquivCharacterModule (M : Rep ℤ G)
    [Module.Projective ℤ M] :
    tateCohomology M.dual 1 ≃ₗ[ℤ] CharacterModule (tateCohomology M (-1)) :=
  (tateCohomologyIhomAddCircleZeroIsoDualOne M).symm.toLinearEquiv ≪≫ₗ
    tateCohomologyIhomAddCircleZeroLinearEquivCharacterModule M

/-- For a `ℤ`-projective representation `M : Rep ℤ G`, `H¹(G, M.dual)` is canonically `ℤ`-linearly
equivalent to the Pontryagin character module `CharacterModule (tateCohomology M (-1))`. -/
noncomputable def groupCohomologyOneDualLinearEquivCharacterModule (M : Rep ℤ G)
    [Module.Projective ℤ M] :
    groupCohomology M.dual 1 ≃ₗ[ℤ] CharacterModule (tateCohomology M (-1)) :=
  ((_root_.TateCohomology.isoGroupCohomology 1).app M.dual).symm.toLinearEquiv ≪≫ₗ
    tateCohomologyOneDualLinearEquivCharacterModule M

/-- For a `ℤ`-projective representation `M : Rep ℤ G`, `H¹(G, M.dual)` is canonically `ℤ`-linearly
equivalent to `Hom_ℤ(Ĥ⁻¹(G, M), AddCircle (1 : ℚ))`. -/
noncomputable def groupCohomologyOneDualLinearEquivLinearMap (M : Rep ℤ G)
    [Module.Projective ℤ M] :
    groupCohomology M.dual 1 ≃ₗ[ℤ] (tateCohomology M (-1) →ₗ[ℤ] AddCircle (1 : ℚ)) :=
  groupCohomologyOneDualLinearEquivCharacterModule M ≪≫ₗ
    CharacterModule.intLinearEquivLinearMap (tateCohomology M (-1))

end FiniteGroup

section SubgroupRestriction

variable {G : Type} [Group G] (H : Subgroup G) [Fintype H]

/-- Contragredient Pontryagin duality on subgroup restrictions: for any subgroup `H ≤ G` with
`[Fintype H]` and any `ℤ`-projective `M : Rep ℤ G`, `H¹(H, M.dual)` is `ℤ`-linearly equivalent to
`CharacterModule (Ĥ⁻¹(H, M))`. -/
noncomputable def groupCohomologyOneResDualLinearEquivCharacterModule (M : Rep ℤ G)
    [Module.Projective ℤ M] :
    groupCohomology (Rep.res H.subtype M.dual) 1 ≃ₗ[ℤ]
      CharacterModule (tateCohomology (Rep.res H.subtype M) (-1)) :=
  ((groupCohomology.functor ℤ H 1).mapIso (Rep.resDualIso H.subtype M)).toLinearEquiv ≪≫ₗ
    groupCohomologyOneDualLinearEquivCharacterModule (Rep.res H.subtype M)

/-- Subgroup restriction Pontryagin duality valued in `ℤ`-linear maps into `AddCircle (1 : ℚ)`:
`H¹(H, M.dual) ≃ₗ[ℤ] (Ĥ⁻¹(H, M) →ₗ[ℤ] AddCircle (1 : ℚ))`. -/
noncomputable def groupCohomologyOneResDualLinearEquivLinearMap (M : Rep ℤ G)
    [Module.Projective ℤ M] :
    groupCohomology (Rep.res H.subtype M.dual) 1 ≃ₗ[ℤ]
      (tateCohomology (Rep.res H.subtype M) (-1) →ₗ[ℤ] AddCircle (1 : ℚ)) :=
  groupCohomologyOneResDualLinearEquivCharacterModule H M ≪≫ₗ
    CharacterModule.intLinearEquivLinearMap (tateCohomology (Rep.res H.subtype M) (-1))


/-- For a `ℤ`-projective representation `M : Rep ℤ G` (in particular `[Module.Free ℤ M]`) and
finite subgroup `H ≤ G`, `H¹(H, M.dual)` and `Ĥ⁻¹(H, M)` have equal cardinality. -/
theorem natCard_groupCohomology_one_res_dual_eq (M : Rep ℤ G) [Module.Projective ℤ M] :
    Nat.card (groupCohomology (Rep.res H.subtype M.dual) 1) =
      Nat.card (tateCohomology (Rep.res H.subtype M) (-1)) :=
  (Nat.card_congr (groupCohomologyOneResDualLinearEquivCharacterModule H M).toEquiv).trans
    (TauCeti.natCard_characterModule _)

/-- For a `ℤ`-projective representation `M : Rep ℤ G` and finite subgroup `H ≤ G`,
`H¹(H, M.dual)` vanishes if and only if `Ĥ⁻¹(H, M)` vanishes. -/
@[simp, grind =]
theorem isZero_groupCohomology_one_res_dual_iff (M : Rep ℤ G) [Module.Projective ℤ M] :
    IsZero (groupCohomology (Rep.res H.subtype M.dual) 1) ↔
      IsZero (tateCohomology (Rep.res H.subtype M) (-1)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : Subsingleton (groupCohomology (Rep.res H.subtype M.dual) 1) :=
      ModuleCat.subsingleton_of_isZero h
    have hchar : Subsingleton (CharacterModule (tateCohomology (Rep.res H.subtype M) (-1))) :=
      (groupCohomologyOneResDualLinearEquivCharacterModule H M).symm.toEquiv.subsingleton
    have htate : Subsingleton (tateCohomology (Rep.res H.subtype M) (-1)) :=
      (CharacterModule.subsingleton_iff _).mp hchar
    exact ModuleCat.isZero_of_subsingleton _
  · have htate : Subsingleton (tateCohomology (Rep.res H.subtype M) (-1)) :=
      ModuleCat.subsingleton_of_isZero h
    have hchar : Subsingleton (CharacterModule (tateCohomology (Rep.res H.subtype M) (-1))) :=
      (CharacterModule.subsingleton_iff _).mpr htate
    have hsub : Subsingleton (groupCohomology (Rep.res H.subtype M.dual) 1) :=
      (groupCohomologyOneResDualLinearEquivCharacterModule H M).toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

/-- Dual reflexive contragredient vanishing equivalence: for `M : Rep ℤ G` finite and projective
over `ℤ` (hence reflexive, including every `[Module.Free ℤ M] [Module.Finite ℤ M]`) and finite
subgroup `H ≤ G`, `Ĥ⁻¹(H, M.dual)` vanishes if and only if `H¹(H, M)` vanishes. -/
@[simp, grind =]
theorem isZero_tateCohomology_negOne_res_dual_iff (M : Rep ℤ G)
    [Module.Projective ℤ M] [Module.Finite ℤ M] :
    IsZero (tateCohomology (Rep.res H.subtype M.dual) (-1)) ↔
      IsZero (groupCohomology (Rep.res H.subtype M) 1) := by
  have hiso : groupCohomology (Rep.res H.subtype M) 1 ≅
      groupCohomology (Rep.res H.subtype M.dual.dual) 1 :=
    (groupCohomology.functor ℤ H 1).mapIso
      ((Rep.resFunctor H.subtype).mapIso (Rep.doubleDualIso M))
  rw [← isZero_groupCohomology_one_res_dual_iff H M.dual]
  exact hiso.isZero_iff.symm

/-- For a finitely generated integral representation `M : Rep ℤ G` and finite subgroup `H ≤ G`,
`Ĥ⁻¹(H, M)` is finite. -/
instance finite_tateCohomology_negOne_res (M : Rep ℤ G) [Module.Finite ℤ M] :
    Finite (tateCohomology (Rep.res H.subtype M) (-1)) :=
  finite_tateCohomology_negOne_of_moduleFinite (Rep.res H.subtype M)

end SubgroupRestriction

section FiniteSubgroup

variable {G : Type} [Group G] (H : Subgroup G) [Finite H]

/-- For an integral representation `M : Rep ℤ G` finitely generated and projective over `ℤ` (in
particular, free and finite over `ℤ`) and finite subgroup `H ≤ G`, `H¹(H, M.dual)` is finite. -/
instance finite_groupCohomology_one_res_dual (M : Rep ℤ G)
    [Module.Projective ℤ M] [Module.Finite ℤ M] :
    Finite (groupCohomology (Rep.res H.subtype M.dual) 1) := by
  let _ : Fintype H := Fintype.ofFinite H
  exact Finite.of_equiv (CharacterModule (tateCohomology (Rep.res H.subtype M) (-1)))
    (groupCohomologyOneResDualLinearEquivCharacterModule H M).symm.toEquiv

end FiniteSubgroup

section Witnesses

/-- First group cohomology of the contragredient dual of `Rep.orderTwoSignLattice` has order `2`. -/
theorem natCard_groupCohomology_one_dual_orderTwoSignLattice :
    Nat.card (groupCohomology Rep.orderTwoSignLattice.dual 1) = 2 := by
  have h1 : Nat.card (tateCohomology Rep.orderTwoSignLattice (-1)) = 2 :=
    (Nat.card_congr Rep.tateCohomologyNegOneOrderTwoSignEquiv.toEquiv).trans (Nat.card_zmod 2)
  have heq : Nat.card (groupCohomology Rep.orderTwoSignLattice.dual 1) =
      Nat.card (tateCohomology Rep.orderTwoSignLattice (-1)) :=
    (Nat.card_congr
      (groupCohomologyOneDualLinearEquivCharacterModule Rep.orderTwoSignLattice).toEquiv).trans
      (TauCeti.natCard_characterModule _)
  exact heq.trans h1

/-- `[Nontrivial]` separation witnesses for contragredient Pontryagin duality on
`G = Multiplicative (ZMod 2)`: on the rank-one sign lattice `Rep.orderTwoSignLattice`, both
`Ĥ⁻¹(G, M)` and `H¹(G, M.dual)` are nontrivial of order `2`, whereas on the rank-one trivial
lattice `Rep.trivial ℤ G ℤ` both vanish. -/
theorem exists_nontrivial_and_isZero_pontryaginDuality_zmod2 :
    let G := Multiplicative (ZMod 2)
    Nontrivial Rep.orderTwoSignLattice ∧
      Nat.card (tateCohomology Rep.orderTwoSignLattice (-1)) = 2 ∧
      Nat.card (groupCohomology Rep.orderTwoSignLattice.dual 1) = 2 ∧
      Nontrivial (tateCohomology Rep.orderTwoSignLattice (-1)) ∧
      Nontrivial (groupCohomology Rep.orderTwoSignLattice.dual 1) ∧
      IsZero (tateCohomology (Rep.trivial ℤ G ℤ) (-1)) ∧
      IsZero (groupCohomology (Rep.trivial ℤ G ℤ).dual 1) := by
  intro G
  have h1 : Nat.card (tateCohomology Rep.orderTwoSignLattice (-1)) = 2 :=
    (Nat.card_congr Rep.tateCohomologyNegOneOrderTwoSignEquiv.toEquiv).trans (Nat.card_zmod 2)
  have h2 : Nat.card (groupCohomology Rep.orderTwoSignLattice.dual 1) = 2 :=
    natCard_groupCohomology_one_dual_orderTwoSignLattice
  have hfin1 : Finite (tateCohomology Rep.orderTwoSignLattice (-1)) :=
    finite_tateCohomology_negOne_of_moduleFinite Rep.orderTwoSignLattice
  have hfin2 : Finite (groupCohomology Rep.orderTwoSignLattice.dual 1) :=
    Finite.of_equiv (CharacterModule (tateCohomology Rep.orderTwoSignLattice (-1)))
      (groupCohomologyOneDualLinearEquivCharacterModule Rep.orderTwoSignLattice).symm.toEquiv
  have htriv : IsZero (tateCohomology (Rep.trivial ℤ G ℤ) (-1)) :=
    ModuleCat.isZero_of_subsingleton _
  have hdualTriv : IsZero (groupCohomology (Rep.trivial ℤ G ℤ).dual 1) := by
    have hchar : Subsingleton (CharacterModule (tateCohomology (Rep.trivial ℤ G ℤ) (-1))) :=
      (CharacterModule.subsingleton_iff _).mpr inferInstance
    have hsub : Subsingleton (groupCohomology (Rep.trivial ℤ G ℤ).dual 1) :=
      (groupCohomologyOneDualLinearEquivCharacterModule (Rep.trivial ℤ G ℤ)).toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  exact ⟨inferInstance, h1, h2,
    Finite.one_lt_card_iff_nontrivial.mp (by omega),
    Finite.one_lt_card_iff_nontrivial.mp (by omega),
    htriv, hdualTriv⟩

end Witnesses

end TauCeti.TateCohomology
