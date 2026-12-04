module

public import Mathlib.FieldTheory.Finite.GaloisField


/-!
# Geometric Monodromy Exact Sequences and Equivariant Root-Fiber Galois Actions

This module develops two foundational Galois-theoretic mechanisms for field towers and polynomial
fibers:

1. **Relative algebraic closures and geometric monodromy**: normality of `algebraicClosure F E` over
   `F` whenever `E / F` is normal (`algebraicClosure.normal`), the geometric monodromy normal
   subgroup `IntermediateField.geometricMonodromySubgroup F K L E ≤ (E ≃ₐ[L] E)` defined as the
   kernel of `IntermediateField.restrictRestrictAlgEquivMapHom F K L E`, exactness of
   `1 → G → (E ≃ₐ[L] E) → (K ≃ₐ[F] K)` (`IntermediateField.exact_geometricMonodromy`), canonical
   quotient group isomorphisms (`IntermediateField.arithmeticQuotientGeometricEquiv`,
   `IntermediateField.arithmeticQuotientGeometricEquivOfNormal`,
   `IntermediateField.arithmeticQuotientGeometricAlgebraicClosureEquiv`), and concrete nontrivial
   positive (`= ⊤`) and negative (`= ⊥`) witnesses on `GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2`.
2. **Equivariant root-fiber Galois actions**: the injective homomorphism
   `IntermediateField.rangeRestrictNormalHom` and canonical isomorphism
   `IntermediateField.rangeRestrictNormalEquiv : ↥(ρ.range) ≃* (E ≃ₐ[K₀] E)` for faithful
   equivariant actions on injective root families `β : V → L` generating a normal intermediate field
   `E = adjoin K₀ (Set.range β)`, the cardinality formula
   `Nat.card ↥(ρ.range) = Module.finrank K₀ E`, pretransitivity of `ρ.range` on roots of an
   irreducible polynomial `f ∈ K₀[X]`, orbit invariance of squareness in any normal intermediate
   field `F` of `L / K₀` (and `IsSquare` in `L`), and universal fiber non-squareness from
   non-squareness of the fiber product.

## Main declarations

- `algebraicClosure.normal`
- `IntermediateField.restrictRestrictAlgEquivMapHom_commutes`,
  `IntermediateField.geometricMonodromySubgroup`,
  `IntermediateField.mem_geometricMonodromySubgroup_iff`,
  `IntermediateField.geometricMonodromySubgroup_normal`,
  `IntermediateField.geometricMonodromySubgroup_subtype_injective`,
  `IntermediateField.exact_geometricMonodromy`,
  `IntermediateField.geometricMonodromySubgroup_eq_bot_iff`,
  `IntermediateField.geometricMonodromySubgroup_eq_top_iff`,
  `IntermediateField.geometricMonodromySubgroup_self`
- `IntermediateField.arithmeticQuotientGeometricEquiv`,
  `IntermediateField.restrictRestrictAlgEquivMapHom_surjective_of_normal`,
  `IntermediateField.arithmeticQuotientGeometricEquivOfNormal`,
  `IntermediateField.arithmeticQuotientGeometricAlgebraicClosureEquiv`,
  `IntermediateField.nontrivial_aut_galoisField_two_two`,
  `IntermediateField.geometricMonodromySubgroup_zmod_two_eq_top`,
  `IntermediateField.nontrivial_geometricMonodromySubgroup_zmod_two`,
  `IntermediateField.geometricMonodromySubgroup_galoisField_two_two_eq_bot`,
  `IntermediateField.geometricMonodromySubgroup_algClosure_galoisField_two_two_eq_bot`
- `IntermediateField.restrictNormalHom_eq_iff_of_eq_adjoin_range`,
  `IntermediateField.rangeRestrictNormalHom`,
  `IntermediateField.rangeRestrictNormalHom_injective`,
  `IntermediateField.rangeRestrictNormalEquiv`,
  `IntermediateField.natCard_range_eq_finrank_of_eq_adjoin_range`,
  `IntermediateField.algEquiv_aeval_eq_of_compat`,
  `IntermediateField.isPretransitive_range_of_irreducible`,
  `IntermediateField.exists_sq_aeval_iff_of_irreducible`,
  `IntermediateField.isSquare_aeval_iff_of_irreducible`,
  `IntermediateField.forall_not_exists_sq_aeval_of_not_exists_sq_prod`,
  `IntermediateField.not_isSquare_aeval_of_not_isSquare_prod`
-/

@[expose] public section

/-! ### Normality of relative algebraic closures -/

section AlgebraicClosureNormal

open Polynomial

namespace algebraicClosure

/-- When `E / F` is a normal field extension, the relative algebraic closure `algebraicClosure F E`
of `F` in `E` is a normal extension of `F`. -/
instance normal (F E : Type*) [Field F] [Field E] [Algebra F E] [Normal F E] :
    Normal F (algebraicClosure F E) :=
  IntermediateField.normal_iff_normalClosure_eq.mpr (algebraicClosure.normalClosure_eq_self F E)

end algebraicClosure

end AlgebraicClosureNormal

/-! ### Geometric monodromy subgroup and arithmetic–geometric quotient isomorphisms -/

section GeneralTowerMonodromy

namespace IntermediateField

variable (F K L E : Type*) [Field F] [Field K] [Field L] [Field E]
  [Algebra F K] [Algebra F L] [Algebra F E] [Algebra K E] [Algebra L E]
  [IsScalarTower F K E] [IsScalarTower F L E] [Normal F K]

/-- For `σ : E ≃ₐ[L] E` and `x : K`, `restrictRestrictAlgEquivMapHom F K L E` commutes with
`algebraMap K E`. -/
@[simp, grind =]
theorem restrictRestrictAlgEquivMapHom_commutes (σ : E ≃ₐ[L] E) (x : K) :
    algebraMap K E (restrictRestrictAlgEquivMapHom F K L E σ x) = σ (algebraMap K E x) :=
  (σ.restrictScalars F).restrictNormal_commutes K x

/-- The geometric monodromy subgroup `G ≤ (E ≃ₐ[L] E)` of a four-field diamond `F → K → E` and
`F → L → E` with `K / F` normal, defined as the kernel of
`IntermediateField.restrictRestrictAlgEquivMapHom F K L E`. -/
noncomputable def geometricMonodromySubgroup : Subgroup (E ≃ₐ[L] E) :=
  (restrictRestrictAlgEquivMapHom F K L E).ker

/-- Definitional unfolding of `geometricMonodromySubgroup F K L E`. -/
theorem geometricMonodromySubgroup_def :
    geometricMonodromySubgroup F K L E = (restrictRestrictAlgEquivMapHom F K L E).ker :=
  rfl

/-- `geometricMonodromySubgroup F K L E` is a normal subgroup of `E ≃ₐ[L] E`. -/
instance geometricMonodromySubgroup_normal : (geometricMonodromySubgroup F K L E).Normal :=
  MonoidHom.normal_ker _

/-- The subgroup inclusion `geometricMonodromySubgroup F K L E ↪* (E ≃ₐ[L] E)` is injective. -/
theorem geometricMonodromySubgroup_subtype_injective :
    Function.Injective (geometricMonodromySubgroup F K L E).subtype :=
  Subgroup.subtype_injective _

/-- An automorphism `σ : E ≃ₐ[L] E` lies in `geometricMonodromySubgroup F K L E` if and only if it
fixes the image of `K` in `E` pointwise. -/
@[simp, grind =]
theorem mem_geometricMonodromySubgroup_iff (σ : E ≃ₐ[L] E) :
    σ ∈ geometricMonodromySubgroup F K L E ↔
      ∀ x : K, σ (algebraMap K E x) = algebraMap K E x := by
  rw [geometricMonodromySubgroup_def, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ (algebraMap K E).injective ?_⟩
  · rw [← restrictRestrictAlgEquivMapHom_commutes F K L E σ x, h x, AlgEquiv.one_apply]
  · rw [restrictRestrictAlgEquivMapHom_commutes F K L E σ x, h x, AlgEquiv.one_apply]

/-- Multiplicative exactness of `1 → G → (E ≃ₐ[L] E) → (K ≃ₐ[F] K)` at `E ≃ₐ[L] E`. -/
theorem exact_geometricMonodromy :
    Function.MulExact (geometricMonodromySubgroup F K L E).subtype
      (restrictRestrictAlgEquivMapHom F K L E) := fun _ ↦ by
  rw [geometricMonodromySubgroup_def, Subgroup.coe_subtype, Subtype.range_coe, SetLike.mem_coe,
    MonoidHom.mem_ker]

/-- `geometricMonodromySubgroup F K L E` is trivial if and only if restriction to `K` is
injective. -/
theorem geometricMonodromySubgroup_eq_bot_iff :
    geometricMonodromySubgroup F K L E = ⊥ ↔
      Function.Injective (restrictRestrictAlgEquivMapHom F K L E) := by
  rw [geometricMonodromySubgroup_def, MonoidHom.ker_eq_bot_iff]

/-- `geometricMonodromySubgroup F K L E` is `⊤` if and only if every `L`-automorphism of `E` fixes
the image of `K` in `E` pointwise. -/
theorem geometricMonodromySubgroup_eq_top_iff :
    geometricMonodromySubgroup F K L E = ⊤ ↔
      ∀ (σ : E ≃ₐ[L] E) (x : K), σ (algebraMap K E x) = algebraMap K E x := by
  refine ⟨fun h σ x ↦ (mem_geometricMonodromySubgroup_iff F K L E σ).mp (h ▸ Subgroup.mem_top σ) x,
    fun h ↦ eq_top_iff.mpr fun σ _ ↦ (mem_geometricMonodromySubgroup_iff F K L E σ).mpr (h σ)⟩

/-- When `L = K`, every `K`-automorphism of `E` fixes `K`, so `geometricMonodromySubgroup F K K E`
equals `⊤`. -/
@[simp, grind =]
theorem geometricMonodromySubgroup_self : geometricMonodromySubgroup F K K E = ⊤ := by
  rw [geometricMonodromySubgroup_eq_top_iff]
  intro σ x
  exact σ.commutes x

/-- When `restrictRestrictAlgEquivMapHom F K L E` is surjective, the quotient of `E ≃ₐ[L] E` by
`geometricMonodromySubgroup F K L E` is canonically isomorphic to `K ≃ₐ[F] K`. -/
noncomputable def arithmeticQuotientGeometricEquiv
    (hsurj : Function.Surjective (restrictRestrictAlgEquivMapHom F K L E)) :
    ((E ≃ₐ[L] E) ⧸ geometricMonodromySubgroup F K L E) ≃* (K ≃ₐ[F] K) :=
  QuotientGroup.quotientKerEquivOfSurjective (restrictRestrictAlgEquivMapHom F K L E) hsurj

/-- Definitional unfolding of `arithmeticQuotientGeometricEquiv`. -/
theorem arithmeticQuotientGeometricEquiv_def
    (hsurj : Function.Surjective (restrictRestrictAlgEquivMapHom F K L E)) :
    arithmeticQuotientGeometricEquiv F K L E hsurj =
      QuotientGroup.quotientKerEquivOfSurjective (restrictRestrictAlgEquivMapHom F K L E) hsurj :=
  rfl

/-- Evaluation of `arithmeticQuotientGeometricEquiv` on a coset `QuotientGroup.mk σ`. -/
@[simp, grind =]
theorem arithmeticQuotientGeometricEquiv_mk
    (hsurj : Function.Surjective (restrictRestrictAlgEquivMapHom F K L E)) (σ : E ≃ₐ[L] E) :
    arithmeticQuotientGeometricEquiv F K L E hsurj (QuotientGroup.mk σ) =
      restrictRestrictAlgEquivMapHom F K L E σ :=
  rfl

/-- Evaluation of `(arithmeticQuotientGeometricEquiv F K L E hsurj).symm` on the restriction of
`σ`. -/
@[simp, grind =]
theorem arithmeticQuotientGeometricEquiv_symm_apply
    (hsurj : Function.Surjective (restrictRestrictAlgEquivMapHom F K L E)) (σ : E ≃ₐ[L] E) :
    (arithmeticQuotientGeometricEquiv F K L E hsurj).symm
      (restrictRestrictAlgEquivMapHom F K L E σ) = QuotientGroup.mk σ :=
  (arithmeticQuotientGeometricEquiv F K L E hsurj).symm_apply_eq.mpr
    (arithmeticQuotientGeometricEquiv_mk F K L E hsurj σ).symm

/-- When `E / F` and `K / F` are normal extensions, restriction from `E ≃ₐ[F] E` to `K ≃ₐ[F] K` is
surjective. -/
theorem restrictRestrictAlgEquivMapHom_surjective_of_normal [Normal F E] :
    Function.Surjective (restrictRestrictAlgEquivMapHom F K F E) := by
  have h : restrictRestrictAlgEquivMapHom F K F E = AlgEquiv.restrictNormalHom K := by ext; rfl
  rw [h]
  exact AlgEquiv.restrictNormalHom_surjective E

/-- When `E / F` and `K / F` are normal extensions, the quotient of `E ≃ₐ[F] E` by
`geometricMonodromySubgroup F K F E` is canonically isomorphic to `K ≃ₐ[F] K`. -/
noncomputable def arithmeticQuotientGeometricEquivOfNormal [Normal F E] :
    ((E ≃ₐ[F] E) ⧸ geometricMonodromySubgroup F K F E) ≃* (K ≃ₐ[F] K) :=
  arithmeticQuotientGeometricEquiv F K F E
    (restrictRestrictAlgEquivMapHom_surjective_of_normal F K E)

/-- Definitional unfolding of `arithmeticQuotientGeometricEquivOfNormal`. -/
theorem arithmeticQuotientGeometricEquivOfNormal_def [Normal F E] :
    arithmeticQuotientGeometricEquivOfNormal F K E =
      arithmeticQuotientGeometricEquiv F K F E
        (restrictRestrictAlgEquivMapHom_surjective_of_normal F K E) :=
  rfl

/-- Evaluation of `arithmeticQuotientGeometricEquivOfNormal` on a coset `QuotientGroup.mk σ`. -/
@[simp, grind =]
theorem arithmeticQuotientGeometricEquivOfNormal_mk [Normal F E] (σ : E ≃ₐ[F] E) :
    arithmeticQuotientGeometricEquivOfNormal F K E (QuotientGroup.mk σ) =
      restrictRestrictAlgEquivMapHom F K F E σ :=
  rfl

/-- Evaluation of `(arithmeticQuotientGeometricEquivOfNormal F K E).symm` on the restriction of
`σ`. -/
@[simp, grind =]
theorem arithmeticQuotientGeometricEquivOfNormal_symm_apply [Normal F E] (σ : E ≃ₐ[F] E) :
    (arithmeticQuotientGeometricEquivOfNormal F K E).symm
      (restrictRestrictAlgEquivMapHom F K F E σ) = QuotientGroup.mk σ :=
  (arithmeticQuotientGeometricEquivOfNormal F K E).symm_apply_eq.mpr
    (arithmeticQuotientGeometricEquivOfNormal_mk F K E σ).symm

end IntermediateField

end GeneralTowerMonodromy

section AlgebraicClosureMonodromy

namespace IntermediateField

/-- When `E / F` is normal and `F → L → E` is a scalar tower, the geometric monodromy sequence for
`algebraicClosure F E` is exact at `E ≃ₐ[L] E`. -/
theorem exact_geometricMonodromy_algebraicClosure (F L E : Type*) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E] [Normal F E] :
    Function.MulExact (geometricMonodromySubgroup F (algebraicClosure F E) L E).subtype
      (restrictRestrictAlgEquivMapHom F (algebraicClosure F E) L E) :=
  exact_geometricMonodromy F (algebraicClosure F E) L E

/-- When `E / F` is normal, restriction from `E ≃ₐ[F] E` to
`algebraicClosure F E ≃ₐ[F] algebraicClosure F E` is surjective. -/
theorem restrictRestrictAlgEquivMapHom_algebraicClosure_surjective (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Normal F E] :
    Function.Surjective (restrictRestrictAlgEquivMapHom F (algebraicClosure F E) F E) :=
  restrictRestrictAlgEquivMapHom_surjective_of_normal F (algebraicClosure F E) E

/-- When `E / F` is normal, the quotient of `E ≃ₐ[F] E` by the geometric monodromy subgroup fixing
`algebraicClosure F E` is canonically isomorphic to
`algebraicClosure F E ≃ₐ[F] algebraicClosure F E`.
-/
noncomputable def arithmeticQuotientGeometricAlgebraicClosureEquiv (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Normal F E] :
    ((E ≃ₐ[F] E) ⧸ geometricMonodromySubgroup F (algebraicClosure F E) F E) ≃*
      (algebraicClosure F E ≃ₐ[F] algebraicClosure F E) :=
  arithmeticQuotientGeometricEquivOfNormal F (algebraicClosure F E) E

/-- Definitional unfolding of `arithmeticQuotientGeometricAlgebraicClosureEquiv`. -/
theorem arithmeticQuotientGeometricAlgebraicClosureEquiv_def (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Normal F E] :
    arithmeticQuotientGeometricAlgebraicClosureEquiv F E =
      arithmeticQuotientGeometricEquivOfNormal F (algebraicClosure F E) E :=
  rfl

/-- Evaluation of `arithmeticQuotientGeometricAlgebraicClosureEquiv` on a coset
`QuotientGroup.mk σ`. -/
@[simp, grind =]
theorem arithmeticQuotientGeometricAlgebraicClosureEquiv_mk (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Normal F E] (σ : E ≃ₐ[F] E) :
    arithmeticQuotientGeometricAlgebraicClosureEquiv F E (QuotientGroup.mk σ) =
      restrictRestrictAlgEquivMapHom F (algebraicClosure F E) F E σ :=
  rfl

/-- Evaluation of `(arithmeticQuotientGeometricAlgebraicClosureEquiv F E).symm` on the
restriction of `σ`. -/
@[simp, grind =]
theorem arithmeticQuotientGeometricAlgebraicClosureEquiv_symm_apply (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Normal F E] (σ : E ≃ₐ[F] E) :
    (arithmeticQuotientGeometricAlgebraicClosureEquiv F E).symm
      (restrictRestrictAlgEquivMapHom F (algebraicClosure F E) F E σ) = QuotientGroup.mk σ :=
  arithmeticQuotientGeometricEquivOfNormal_symm_apply F (algebraicClosure F E) E σ

/-- Concrete nontriviality witness: `GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2` is nontrivial. -/
theorem nontrivial_aut_galoisField_two_two :
    Nontrivial (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) := by
  rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank,
    GaloisField.finrank 2 (by decide)]
  decide

/-- Positive (`= ⊤`) geometric monodromy witness on `GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2`:
when `K = ZMod 2`, every `ZMod 2`-automorphism fixes `K`, so the geometric monodromy subgroup is
`⊤`. -/
theorem geometricMonodromySubgroup_zmod_two_eq_top :
    geometricMonodromySubgroup (ZMod 2) (ZMod 2) (ZMod 2) (GaloisField 2 2) = ⊤ :=
  geometricMonodromySubgroup_self (ZMod 2) (ZMod 2) (GaloisField 2 2)

/-- Nontriviality witness for the positive (`= ⊤`) geometric monodromy subgroup on
`GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2`. -/
theorem nontrivial_geometricMonodromySubgroup_zmod_two :
    Nontrivial ↥(geometricMonodromySubgroup (ZMod 2) (ZMod 2) (ZMod 2) (GaloisField 2 2)) := by
  have := nontrivial_aut_galoisField_two_two
  rw [geometricMonodromySubgroup_zmod_two_eq_top]
  exact Subgroup.topEquiv.symm.nontrivial

/-- Negative (`= ⊥`) geometric monodromy witness on `GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2`:
when `K = GaloisField 2 2`, only the identity automorphism fixes `K`, so the geometric monodromy
subgroup is `⊥`. -/
theorem geometricMonodromySubgroup_galoisField_two_two_eq_bot :
    geometricMonodromySubgroup (ZMod 2) (GaloisField 2 2) (ZMod 2) (GaloisField 2 2) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [mem_geometricMonodromySubgroup_iff] at hσ
  exact AlgEquiv.ext fun x ↦ hσ x

/-- Negative (`= ⊥`) geometric monodromy witness for `algebraicClosure (ZMod 2) (GaloisField 2 2)`
on `GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2`. -/
theorem geometricMonodromySubgroup_algClosure_galoisField_two_two_eq_bot :
    geometricMonodromySubgroup (ZMod 2) (algebraicClosure (ZMod 2) (GaloisField 2 2))
      (ZMod 2) (GaloisField 2 2) = ⊥ := by
  have heq : algebraicClosure (ZMod 2) (GaloisField 2 2) = ⊤ :=
    (algebraicClosure.eq_top_iff (ZMod 2) (GaloisField 2 2)).mpr inferInstance
  rw [eq_bot_iff]
  intro σ hσ
  rw [mem_geometricMonodromySubgroup_iff] at hσ
  exact AlgEquiv.ext fun x ↦ hσ ⟨x, heq.symm ▸ trivial⟩

/-- Concrete instantiation of the geometric monodromy exact sequence on `GaloisField 2 2 / ZMod 2`.
-/
theorem exact_geometricMonodromy_galoisField_two_two :
    Function.MulExact
      (geometricMonodromySubgroup (ZMod 2) (algebraicClosure (ZMod 2) (GaloisField 2 2))
        (ZMod 2) (GaloisField 2 2)).subtype
      (restrictRestrictAlgEquivMapHom (ZMod 2) (algebraicClosure (ZMod 2) (GaloisField 2 2))
        (ZMod 2) (GaloisField 2 2)) :=
  exact_geometricMonodromy_algebraicClosure (ZMod 2) (ZMod 2) (GaloisField 2 2)

/-- On `GaloisField 2 2 / ZMod 2`, the arithmetic quotient by the geometric monodromy subgroup of
`algebraicClosure` has cardinality `2`. -/
theorem card_quotient_geometricMonodromy_galoisField_two_two :
    Nat.card ((GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) ⧸
      geometricMonodromySubgroup (ZMod 2) (algebraicClosure (ZMod 2) (GaloisField 2 2))
        (ZMod 2) (GaloisField 2 2)) = 2 := by
  have heq : algebraicClosure (ZMod 2) (GaloisField 2 2) = ⊤ :=
    (algebraicClosure.eq_top_iff (ZMod 2) (GaloisField 2 2)).mpr inferInstance
  have e : (algebraicClosure (ZMod 2) (GaloisField 2 2) ≃ₐ[ZMod 2]
      algebraicClosure (ZMod 2) (GaloisField 2 2)) ≃*
      (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) :=
    AlgEquiv.autCongr ((equivOfEq heq).trans topEquiv)
  rw [Nat.card_congr (arithmeticQuotientGeometricAlgebraicClosureEquiv
    (ZMod 2) (GaloisField 2 2)).toEquiv, Nat.card_congr e.toEquiv,
    IsGalois.card_aut_eq_finrank, GaloisField.finrank 2 (by decide)]

end IntermediateField

end AlgebraicClosureMonodromy

/-! ### Equivariant root-fiber Galois actions and squareness orbit invariance -/

section GaloisFiberAction

open scoped Polynomial

namespace IntermediateField

variable {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]

/-- If `E = adjoin K₀ (Set.range β)` is a normal intermediate field of `L / K₀`, `β : V → L` is
injective, and `ρ : (L ≃ₐ[K₀] L) →* H` into a group `H` acting faithfully on `V` satisfies
`β (ρ σ • v) = σ (β v)`, then two `K₀`-automorphisms of `L` have the same restriction to `E` if and
only if they have the same image under `ρ`. -/
theorem restrictNormalHom_eq_iff_of_eq_adjoin_range {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (σ₁ σ₂ : L ≃ₐ[K₀] L) :
    AlgEquiv.restrictNormalHom E σ₁ = AlgEquiv.restrictNormalHom E σ₂ ↔ ρ σ₁ = ρ σ₂ := by
  refine ⟨fun hres ↦ eq_of_smul_eq_smul fun v ↦ hβ_inj ?_, fun hρ ↦ ?_⟩
  · have hv_mem : β v ∈ E := hE ▸ IntermediateField.subset_adjoin K₀ (Set.range β) ⟨v, rfl⟩
    have hcomm₁ : (AlgEquiv.restrictNormalHom E σ₁ ⟨β v, hv_mem⟩).1 = σ₁ (β v) :=
      AlgEquiv.restrictNormal_commutes σ₁ E ⟨β v, hv_mem⟩
    have hcomm₂ : (AlgEquiv.restrictNormalHom E σ₂ ⟨β v, hv_mem⟩).1 = σ₂ (β v) :=
      AlgEquiv.restrictNormal_commutes σ₂ E ⟨β v, hv_mem⟩
    rw [hcompat, hcompat, ← hcomm₁, ← hcomm₂, hres]
  · refine AlgEquiv.coe_toAlgHom_injective (IntermediateField.algHom_ext_of_eq_adjoin K₀ hE ?_)
    rintro _ ⟨v, rfl⟩
    have hv_mem : β v ∈ E := hE ▸ IntermediateField.subset_adjoin K₀ (Set.range β) ⟨v, rfl⟩
    refine Subtype.ext ?_
    have hcomm₁ : (AlgEquiv.restrictNormalHom E σ₁ ⟨β v, hv_mem⟩).1 = σ₁ (β v) :=
      AlgEquiv.restrictNormal_commutes σ₁ E ⟨β v, hv_mem⟩
    have hcomm₂ : (AlgEquiv.restrictNormalHom E σ₂ ⟨β v, hv_mem⟩).1 = σ₂ (β v) :=
      AlgEquiv.restrictNormal_commutes σ₂ E ⟨β v, hv_mem⟩
    change (AlgEquiv.restrictNormalHom E σ₁ ⟨β v, hv_mem⟩).1 =
      (AlgEquiv.restrictNormalHom E σ₂ ⟨β v, hv_mem⟩).1
    rw [hcomm₁, hcomm₂, ← hcompat, ← hcompat, hρ]

/-- Canonical group homomorphism `↥(ρ.range) →* (E ≃ₐ[K₀] E)` when `E / K₀` is normal and
`E = adjoin K₀ (Set.range β)` for an injective equivariant family `β : V → L` under a faithful
action of `H` on `V`. -/
noncomputable def rangeRestrictNormalHom {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v)) :
    ↥(ρ.range) →* (E ≃ₐ[K₀] E) where
  toFun g := AlgEquiv.restrictNormalHom E g.2.choose
  map_one' := by
    have h1 : ρ 1 = (1 : ↥(ρ.range)).1 := map_one ρ
    rw [(restrictNormalHom_eq_iff_of_eq_adjoin_range hβ_inj hE hcompat
      (1 : ↥(ρ.range)).2.choose 1).mpr ((1 : ↥(ρ.range)).2.choose_spec.trans h1.symm), map_one]
  map_mul' g₁ g₂ := by
    have hmul : ρ (g₁.2.choose * g₂.2.choose) = (g₁ * g₂).1 := by
      rw [map_mul, g₁.2.choose_spec, g₂.2.choose_spec]; rfl
    rw [(restrictNormalHom_eq_iff_of_eq_adjoin_range hβ_inj hE hcompat
      (g₁ * g₂).2.choose (g₁.2.choose * g₂.2.choose)).mpr
      ((g₁ * g₂).2.choose_spec.trans hmul.symm), map_mul]

/-- Definitional unfolding of `rangeRestrictNormalHom`. -/
theorem rangeRestrictNormalHom_def {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (g : ↥(ρ.range)) :
    rangeRestrictNormalHom hβ_inj hE hcompat g = AlgEquiv.restrictNormalHom E g.2.choose :=
  rfl

/-- Evaluating `rangeRestrictNormalHom` on `⟨ρ σ, h⟩` recovers `AlgEquiv.restrictNormalHom E σ`. -/
@[simp, grind =]
theorem rangeRestrictNormalHom_apply {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (σ : L ≃ₐ[K₀] L) (h : ρ σ ∈ ρ.range := ⟨σ, rfl⟩) :
    rangeRestrictNormalHom hβ_inj hE hcompat ⟨ρ σ, h⟩ = AlgEquiv.restrictNormalHom E σ :=
  (restrictNormalHom_eq_iff_of_eq_adjoin_range hβ_inj hE hcompat _ _).mpr
    (⟨ρ σ, h⟩ : ↥(ρ.range)).2.choose_spec

/-- `rangeRestrictNormalHom` is injective without requiring normality of the ambient field `L`. -/
theorem rangeRestrictNormalHom_injective {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v)) :
    Function.Injective (rangeRestrictNormalHom hβ_inj hE hcompat) :=
  fun g₁ g₂ h ↦ Subtype.ext <| by
    rw [← g₁.2.choose_spec, ← g₂.2.choose_spec]
    exact (restrictNormalHom_eq_iff_of_eq_adjoin_range hβ_inj hE hcompat _ _).mp h

/-- Canonical group isomorphism `↥(ρ.range) ≃* (E ≃ₐ[K₀] E)` when `L / K₀` and `E / K₀` are normal
and `E = adjoin K₀ (Set.range β)` for an injective equivariant family `β : V → L` under a faithful
action of `H` on `V`. -/
noncomputable def rangeRestrictNormalEquiv {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] [Normal K₀ L] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v)) :
    ↥(ρ.range) ≃* (E ≃ₐ[K₀] E) :=
  MulEquiv.ofBijective (rangeRestrictNormalHom hβ_inj hE hcompat)
    ⟨rangeRestrictNormalHom_injective hβ_inj hE hcompat, fun τ ↦ by
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective L τ
      refine ⟨⟨ρ σ, σ, rfl⟩, ?_⟩
      rw [rangeRestrictNormalHom_apply, hσ]⟩

/-- Definitional unfolding of `rangeRestrictNormalEquiv`. -/
theorem rangeRestrictNormalEquiv_def {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] [Normal K₀ L] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (g : ↥(ρ.range)) :
    rangeRestrictNormalEquiv hβ_inj hE hcompat g =
      rangeRestrictNormalHom hβ_inj hE hcompat g :=
  rfl

/-- Coercing `rangeRestrictNormalEquiv` to a `MonoidHom` recovers `rangeRestrictNormalHom`. -/
@[simp, grind =]
theorem coe_rangeRestrictNormalEquiv_toMonoidHom {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] [Normal K₀ L] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v)) :
    (rangeRestrictNormalEquiv hβ_inj hE hcompat : ↥(ρ.range) →* (E ≃ₐ[K₀] E)) =
      rangeRestrictNormalHom hβ_inj hE hcompat :=
  rfl

/-- Evaluating `rangeRestrictNormalEquiv` on `⟨ρ σ, h⟩` recovers
`AlgEquiv.restrictNormalHom E σ`. -/
@[simp, grind =]
theorem rangeRestrictNormalEquiv_apply {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] [Normal K₀ L] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (σ : L ≃ₐ[K₀] L) (h : ρ σ ∈ ρ.range := ⟨σ, rfl⟩) :
    rangeRestrictNormalEquiv hβ_inj hE hcompat ⟨ρ σ, h⟩ = AlgEquiv.restrictNormalHom E σ :=
  rangeRestrictNormalHom_apply hβ_inj hE hcompat σ h

/-- Evaluating `(rangeRestrictNormalEquiv hβ_inj hE hcompat).symm` on
`AlgEquiv.restrictNormalHom E σ` recovers `⟨ρ σ, σ, rfl⟩`. -/
@[simp, grind =]
theorem rangeRestrictNormalEquiv_symm_restrictNormalHom {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] [Normal K₀ L] {E : IntermediateField K₀ L} [Normal K₀ E] {β : V → L}
    (hβ_inj : Function.Injective β) (hE : E = IntermediateField.adjoin K₀ (Set.range β))
    {ρ : (L ≃ₐ[K₀] L) →* H} (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (σ : L ≃ₐ[K₀] L) :
    (rangeRestrictNormalEquiv hβ_inj hE hcompat).symm (AlgEquiv.restrictNormalHom E σ) =
      ⟨ρ σ, σ, rfl⟩ :=
  (rangeRestrictNormalEquiv hβ_inj hE hcompat).symm_apply_eq.mpr
    (rangeRestrictNormalEquiv_apply hβ_inj hE hcompat σ).symm

/-- If `L / K₀` is normal and `E = adjoin K₀ (Set.range β)` is finite Galois over `K₀` for an
injective equivariant family `β : V → L` under a faithful action of `H`, then
`Nat.card ↥(ρ.range) = Module.finrank K₀ E`. -/
theorem natCard_range_eq_finrank_of_eq_adjoin_range {V H : Type*} [Group H] [MulAction H V]
    [FaithfulSMul H V] [Normal K₀ L] {E : IntermediateField K₀ L} [FiniteDimensional K₀ E]
    [IsGalois K₀ E] {β : V → L} (hβ_inj : Function.Injective β)
    (hE : E = IntermediateField.adjoin K₀ (Set.range β)) {ρ : (L ≃ₐ[K₀] L) →* H}
    (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v)) :
    Nat.card ↥(ρ.range) = Module.finrank K₀ E := by
  rw [Nat.card_congr (rangeRestrictNormalEquiv hβ_inj hE hcompat).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- Galois equivariance of polynomial evaluation on an equivariant root fiber:
`σ (aeval (β v) Δ₀) = aeval (β (ρ σ • v)) Δ₀` for all `Δ₀ : K₀[X]`, `σ : L ≃ₐ[K₀] L`, and `v : V`.
-/
theorem algEquiv_aeval_eq_of_compat {V H : Type*} [Group H] [MulAction H V]
    {β : V → L} {ρ : (L ≃ₐ[K₀] L) →* H}
    (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (Δ₀ : K₀[X]) (σ : L ≃ₐ[K₀] L) (v : V) :
    σ (Polynomial.aeval (β v) Δ₀) = Polynomial.aeval (β (ρ σ • v)) Δ₀ := by
  rw [hcompat]
  exact (Polynomial.aeval_algHom_apply σ.toAlgHom (β v) Δ₀).symm

/-- Transitivity of the Galois fiber action on roots of an irreducible polynomial: if `L / K₀` is
normal, `f : K₀[X]` is irreducible, and `β : V → L` is an injective equivariant family of roots of
`f`, then `↥(ρ.range)` acts pretransitively on `V`. -/
theorem isPretransitive_range_of_irreducible {V H : Type*} [Group H] [MulAction H V]
    [Normal K₀ L] {f : K₀[X]} (hf : Irreducible f) {β : V → L} (hβ_inj : Function.Injective β)
    (hroot : ∀ v : V, Polynomial.aeval (β v) f = 0) {ρ : (L ≃ₐ[K₀] L) →* H}
    (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v)) :
    MulAction.IsPretransitive ↥(ρ.range) V := by
  refine ⟨fun v₁ v₂ ↦ ?_⟩
  have hmin₁ : minpoly K₀ (β v₁) = f * Polynomial.C f.leadingCoeff⁻¹ :=
    (minpoly.eq_of_irreducible hf (hroot v₁)).symm
  have hroot₂ : Polynomial.aeval (β v₂) (minpoly K₀ (β v₁)) = 0 := by
    rw [hmin₁, map_mul, hroot v₂, zero_mul]
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root ⟨f, hf.ne_zero, hroot v₁⟩ hroot₂
  refine ⟨⟨ρ σ.symm, MonoidHom.mem_range.mpr ⟨σ.symm, rfl⟩⟩, hβ_inj ?_⟩
  rw [Subgroup.mk_smul, hcompat, ← hσ, AlgEquiv.symm_apply_apply]

/-- Orbit invariance of squareness in a normal intermediate field `F` of `L / K₀` (membership form):
along an injective equivariant root family `β : V → L` of an irreducible polynomial `f : K₀[X]`,
`aeval (β v₁) Δ₀` is the square of an element of `F` if and only if `aeval (β v₂) Δ₀` is. -/
theorem exists_sq_aeval_iff_of_irreducible {V H : Type*} [Group H] [MulAction H V]
    [Normal K₀ L] (F : IntermediateField K₀ L) [Normal K₀ F]
    {f : K₀[X]} (hf : Irreducible f) {β : V → L} (hβ_inj : Function.Injective β)
    (hroot : ∀ v : V, Polynomial.aeval (β v) f = 0) {ρ : (L ≃ₐ[K₀] L) →* H}
    (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (Δ₀ : K₀[X]) (v₁ v₂ : V) :
    (∃ w ∈ F, Polynomial.aeval (β v₁) Δ₀ = w * w) ↔
      (∃ w ∈ F, Polynomial.aeval (β v₂) Δ₀ = w * w) := by
  have htrans := isPretransitive_range_of_irreducible hf hβ_inj hroot hcompat
  have hstep : ∀ u₁ u₂ : V, (∃ w ∈ F, Polynomial.aeval (β u₁) Δ₀ = w * w) →
      (∃ w ∈ F, Polynomial.aeval (β u₂) Δ₀ = w * w) := by
    rintro u₁ u₂ ⟨w, hw, hwu₁⟩
    obtain ⟨⟨g, hg⟩, hgu⟩ := htrans.exists_smul_eq u₁ u₂
    rw [Subgroup.mk_smul] at hgu
    obtain ⟨σ, rfl⟩ := hg
    have hσw_mem : σ w ∈ F := by
      have hcomm : (AlgEquiv.restrictNormalHom F σ ⟨w, hw⟩).1 = σ w :=
        AlgEquiv.restrictNormal_commutes σ F ⟨w, hw⟩
      rw [← hcomm]
      exact (AlgEquiv.restrictNormalHom F σ ⟨w, hw⟩).2
    refine ⟨σ w, hσw_mem, ?_⟩
    rw [← hgu, ← algEquiv_aeval_eq_of_compat hcompat Δ₀ σ u₁, hwu₁, map_mul]
  exact ⟨hstep v₁ v₂, hstep v₂ v₁⟩

/-- Orbit invariance of `IsSquare` in `L` along an injective equivariant root family `β : V → L` of
an irreducible polynomial `f : K₀[X]`. -/
theorem isSquare_aeval_iff_of_irreducible {V H : Type*} [Group H] [MulAction H V]
    [Normal K₀ L] {f : K₀[X]} (hf : Irreducible f) {β : V → L} (hβ_inj : Function.Injective β)
    (hroot : ∀ v : V, Polynomial.aeval (β v) f = 0) {ρ : (L ≃ₐ[K₀] L) →* H}
    (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    (Δ₀ : K₀[X]) (v₁ v₂ : V) :
    IsSquare (Polynomial.aeval (β v₁) Δ₀) ↔ IsSquare (Polynomial.aeval (β v₂) Δ₀) := by
  have htop (v : V) : IsSquare (Polynomial.aeval (β v) Δ₀) ↔
      ∃ w ∈ (⊤ : IntermediateField K₀ L), Polynomial.aeval (β v) Δ₀ = w * w :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r, trivial, hr⟩, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
  have : Normal K₀ ↥(⊤ : IntermediateField K₀ L) := Normal.of_algEquiv topEquiv.symm
  rw [htop v₁, htop v₂]
  exact exists_sq_aeval_iff_of_irreducible ⊤ hf hβ_inj hroot hcompat Δ₀ v₁ v₂

/-- Universal fiber non-squareness from non-squareness of the fiber product (membership form): if
`∏ v : V, aeval (β v) Δ₀` is not the square of an element of a normal intermediate field `F`, then
for every `v₀ : V`, `aeval (β v₀) Δ₀` is not the square of an element of `F`. -/
theorem forall_not_exists_sq_aeval_of_not_exists_sq_prod
    {V H : Type*} [Fintype V] [Group H] [MulAction H V]
    [Normal K₀ L] (F : IntermediateField K₀ L) [Normal K₀ F]
    {f : K₀[X]} (hf : Irreducible f) {β : V → L} (hβ_inj : Function.Injective β)
    (hroot : ∀ v : V, Polynomial.aeval (β v) f = 0) {ρ : (L ≃ₐ[K₀] L) →* H}
    (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    {Δ₀ : K₀[X]} (hnsq : ¬ ∃ w ∈ F, (∏ v : V, Polynomial.aeval (β v) Δ₀) = w * w) (v₀ : V) :
    ¬ ∃ w ∈ F, Polynomial.aeval (β v₀) Δ₀ = w * w := by
  intro hsq₀
  have hall : ∀ v : V, ∃ w ∈ F, Polynomial.aeval (β v) Δ₀ = w * w := fun v ↦
    (exists_sq_aeval_iff_of_irreducible F hf hβ_inj hroot hcompat Δ₀ v₀ v).mp hsq₀
  choose w hw hweq using hall
  refine hnsq ⟨∏ v : V, w v, prod_mem fun v _ ↦ hw v, ?_⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦ hweq v

/-- Universal fiber non-squareness in `L` (`IsSquare` form): if `∏ v : V, aeval (β v) Δ₀` is not a
square in `L`, then `aeval (β v₀) Δ₀` is not a square in `L` for any `v₀ : V`. -/
theorem not_isSquare_aeval_of_not_isSquare_prod
    {V H : Type*} [Fintype V] [Group H] [MulAction H V]
    [Normal K₀ L] {f : K₀[X]} (hf : Irreducible f) {β : V → L} (hβ_inj : Function.Injective β)
    (hroot : ∀ v : V, Polynomial.aeval (β v) f = 0) {ρ : (L ≃ₐ[K₀] L) →* H}
    (hcompat : ∀ (σ : L ≃ₐ[K₀] L) (v : V), β (ρ σ • v) = σ (β v))
    {Δ₀ : K₀[X]} (hnsq : ¬ IsSquare (∏ v : V, Polynomial.aeval (β v) Δ₀)) (v₀ : V) :
    ¬ IsSquare (Polynomial.aeval (β v₀) Δ₀) := by
  have : Normal K₀ ↥(⊤ : IntermediateField K₀ L) := Normal.of_algEquiv topEquiv.symm
  rintro ⟨r, hr⟩
  refine forall_not_exists_sq_aeval_of_not_exists_sq_prod (⊤ : IntermediateField K₀ L) hf hβ_inj
    hroot hcompat (fun ⟨w, _, hw⟩ ↦ hnsq ⟨w, hw⟩) v₀ ⟨r, trivial, hr⟩

end IntermediateField

end GaloisFiberAction
