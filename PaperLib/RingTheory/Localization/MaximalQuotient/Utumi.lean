module

public import PaperLib.RingTheory.Localization.MaximalQuotient.Rational
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import PaperLib.Topology.Separation.PSpace
public import TauCeti.Algebra.Module.Injective.Envelope.Existence

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Ext
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Utumi's Maximal Left Ring of Quotients, Johnson's Theorem, and Gabriel's Theorem

This module constructs Utumi's maximal left ring of quotients `Ring.MaximalLeftQuotient R`
(`Q^l_{\max}(R)`) over an arbitrary associative unital ring `R` (without commutativity assumptions)
via Lambek's bicommutator construction on an injective envelope of the regular left `R`-module `R`,
establishes its universal embedding and uniqueness properties among left rational ring extensions,
and proves Johnson's and Gabriel's structure theorems characterizing when
`Ring.MaximalLeftQuotient R` is von Neumann regular.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `LinearMap.utumiSubmodule`, `IsInjectiveEnvelope.exists_end_apply_one_eq`,
  `IsInjectiveEnvelope.bicommutatorEvalLinearEquiv`,
  `IsInjectiveEnvelope.isLambekDenseMono_utumiInclusion`,
  `IsInjectiveEnvelope.isLambekDivisible_utumiSubmodule`: the Utumi rational hull submodule
  `{x : E | ∀ h : Module.End R E, h (i 1) = 0 → h x = 0}` inside an injective envelope
  `i : R →ₗ[R] E`, its evaluation `R`-linear isomorphism with `Module.End (Module.End R E) E`,
  its Lambek-dense inclusion from `R`, and its Lambek divisibility (`\mathcal{T}_L(R)`-injectivity).
* `Ring.MaximalLeftQuotient`, `Ring.toMaximalLeftQuotient`, `Ring.toMaximalLeftQuotientLinearMap`,
  `Ring.toMaximalLeftQuotient_injective`, `Ring.isLambekDenseMono_toMaximalLeftQuotientLinearMap`,
  `Ring.isEssential_range_toMaximalLeftQuotientLinearMap`,
  `ModuleCat.lambekTorsionFreeClass_maximalLeftQuotient`,
  `Ring.isLambekDivisible_maximalLeftQuotient`: Utumi's maximal left ring of quotients,
  its ring and `(R, R)`-bimodule structures, canonical Lambek-dense embedding, Lambek
  torsion-freeness, and Lambek divisibility.
* `RingHom.IsLeftRationalExtension`,
  `RingHom.existsUnique_maximalLeftQuotient_of_isLambekDenseMono`,
  `RingHom.IsLeftRationalExtension.existsUnique_linearMap`,
  `RingHom.IsLeftRationalExtension.existsUnique_ringHom`,
  `RingHom.IsLeftRationalExtension.injective_of_comp_eq`,
  `RingHom.IsLeftRationalExtension.extensionRingHom`,
  `RingHom.IsLeftRationalExtension.isLambekDivisible_iff_exists_ringEquiv`,
  `RingHom.IsLeftRationalExtension.ringEquivMaximalLeftQuotient`,
  `Ring.MaximalLeftQuotient.equivBicommutator`,
  `Ring.equivMaximalLeftQuotientOfInjective`, `Ring.maximalLeftQuotientIntEquivRat`:
  left rational ring extensions, universal embedding and uniqueness properties, envelope
  independence, self-injective collapse, and explicit evaluation `Ring.MaximalLeftQuotient ℤ ≃+* ℚ`.
* `Ring.isLeftNonsingular_iff_forall_isDense_of_isEssential`,
  `Ring.IsLeftNonsingular.isDense_iff_isEssential`,
  `Submodule.IsLambekDense.isEssential_of_isNonsingular`,
  `Ring.IsLeftNonsingular.isLambekDense_of_isEssential`,
  `Ring.IsLeftNonsingular.isLambekDense_iff_isEssential`: equivalence of dense and essential left
  ideals (and Lambek-dense and essential submodules) over left nonsingular rings.
* `Ring.isInjectiveEnvelope_toMaximalLeftQuotient`, `Ring.moduleInjective_maximalLeftQuotient`,
  `Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope`,
  `Ring.MaximalLeftQuotient.equivEndOp`, `Ring.MaximalLeftQuotient.end_apply_eq_mul_one`,
  `Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope`,
  `Ring.MaximalLeftQuotient.ring_eq_of_isInjectiveEnvelope`,
  `Module.IsNonsingular.isVonNeumannRegular_end`, `Ring.isVonNeumannRegular_maximalLeftQuotient`,
  `Ring.isLeftSelfInjective_maximalLeftQuotient`: Johnson's theorem for left nonsingular rings.
* `Ring.isVonNeumannRegular_maximalLeftQuotient_iff_isLeftNonsingular`: Gabriel's theorem
  characterizing von Neumann regularity of `Ring.MaximalLeftQuotient R` via left nonsingularity.

## References

* R. E. Johnson, *The extended centralizer of a ring over a module*, Proc. Amer. Math. Soc. 2
  (1951), 891--895, DOI: `10.1090/s0002-9939-1951-0045695-9`.
* Y. Utumi, *On quotient rings*, Osaka Math. J. 8 (1956), 1--18, DOI: `10.18910/8001`.
* P. Gabriel, *Des catégories abéliennes*, Bull. Soc. Math. France 90 (1962), 323--448,
  DOI: `10.24033/bsmf.1583`.
* B. Stenström, *Rings of Quotients*, Grundlehren math. Wiss. 217, Springer, 1975,
  DOI: `10.1007/978-3-642-66066-5`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  DOI: `10.1007/978-1-4612-0525-8`.
-/

public section

universe u v

namespace PaperLib

/-! ### Bicommutator Evaluation Isomorphism -/

section UtumiSubmodule
variable {R : Type u} [Ring R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The **Utumi rational hull submodule** inside a left `R`-module `E` relative to `i : R →ₗ[R] E`:
`{x : E | ∀ h : Module.End R E, h (i 1) = 0 → h x = 0}`. -/
@[expose]
def LinearMap.utumiSubmodule (i : R →ₗ[R] E) : Submodule R E where
  carrier := {x : E | ∀ h : Module.End R E, h (i 1) = 0 → h x = 0}
  zero_mem' h _ := map_zero h
  add_mem' hx hy h h0 := by rw [map_add, hx h h0, hy h h0, add_zero]
  smul_mem' r _ hx h h0 := by rw [map_smul, hx h h0, smul_zero]
/-- Underlying carrier characterization of `LinearMap.utumiSubmodule`. -/
theorem LinearMap.utumiSubmodule_def (i : R →ₗ[R] E) :
    (LinearMap.utumiSubmodule i : Set E) =
      {x : E | ∀ h : Module.End R E, h (i 1) = 0 → h x = 0} := rfl
@[grind =] theorem LinearMap.mem_utumiSubmodule_iff {i : R →ₗ[R] E} {x : E} :
    x ∈ LinearMap.utumiSubmodule i ↔ ∀ h : Module.End R E, h (i 1) = 0 → h x = 0 := Iff.rfl

/-- For every `i : R →ₗ[R] E`, `LinearMap.range i` is contained in `LinearMap.utumiSubmodule i`. -/
theorem LinearMap.range_le_utumiSubmodule (i : R →ₗ[R] E) :
    LinearMap.range i ≤ LinearMap.utumiSubmodule i := by
  rintro _ ⟨r, rfl⟩ h h0
  calc h (i r) = h (i (r • 1)) := by rw [smul_eq_mul, mul_one]
    _ = r • h (i 1) := by rw [i.map_smul, h.map_smul]
    _ = 0 := by rw [h0, smul_zero]

/-- Canonical `R`-linear inclusion `R →ₗ[R] LinearMap.utumiSubmodule i` corestricting `i`. -/
@[expose]
def LinearMap.toUtumiSubmodule (i : R →ₗ[R] E) : R →ₗ[R] LinearMap.utumiSubmodule i :=
  i.codRestrict (LinearMap.utumiSubmodule i) fun r ↦ LinearMap.range_le_utumiSubmodule i ⟨r, rfl⟩
@[simp, grind =] theorem LinearMap.coe_toUtumiSubmodule_apply (i : R →ₗ[R] E) (r : R) :
    (LinearMap.toUtumiSubmodule i r : E) = i r := rfl

end UtumiSubmodule

namespace IsInjectiveEnvelope
section Bicommutator
variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E] {i : R →ₗ[R] E}

/-- In an injective envelope `i : R →ₗ[R] E` of the regular left `R`-module `R`, every element
`y : E` is of the form `h (i 1)` for some `h : Module.End R E`. -/
theorem exists_end_apply_one_eq (hi : TauCeti.IsInjectiveEnvelope i) (y : E) :
    ∃ h : Module.End R E, h (i 1) = y := by
  have : Module.Injective R E := hi.moduleInjective
  obtain ⟨h, hh⟩ := Module.Injective.out i hi.injective (LinearMap.toSpanSingleton R E y)
  exact ⟨h, (hh 1).trans (one_smul R y)⟩

private noncomputable def bicommutatorInvFun (hi : TauCeti.IsInjectiveEnvelope i)
    (q : LinearMap.utumiSubmodule i) : Module.End (Module.End R E) E where
  toFun y := (exists_end_apply_one_eq hi y).choose q.1
  map_add' y₁ y₂ := by
    have hdiff : ((exists_end_apply_one_eq hi (y₁ + y₂)).choose -
        ((exists_end_apply_one_eq hi y₁).choose + (exists_end_apply_one_eq hi y₂).choose))
        (i 1) = 0 := by
      rw [LinearMap.sub_apply, LinearMap.add_apply,
        (exists_end_apply_one_eq hi (y₁ + y₂)).choose_spec,
        (exists_end_apply_one_eq hi y₁).choose_spec,
        (exists_end_apply_one_eq hi y₂).choose_spec, sub_self]
    exact sub_eq_zero.mp (q.2 _ hdiff)
  map_smul' h' y := by
    have hdiff : ((exists_end_apply_one_eq hi (h' • y)).choose -
        h'.comp (exists_end_apply_one_eq hi y).choose) (i 1) = 0 := by
      rw [LinearMap.sub_apply, LinearMap.comp_apply,
        (exists_end_apply_one_eq hi (h' • y)).choose_spec,
        (exists_end_apply_one_eq hi y).choose_spec, Module.End.smul_def, sub_self]
    exact sub_eq_zero.mp (q.2 _ hdiff)

private lemma bicommutatorInvFun_apply_one (hi : TauCeti.IsInjectiveEnvelope i)
    (q : LinearMap.utumiSubmodule i) (h : Module.End R E) :
    bicommutatorInvFun hi q (h (i 1)) = h q.1 := by
  let h₀ := (exists_end_apply_one_eq hi (h (i 1))).choose
  have hdiff : (h₀ - h) (i 1) = 0 := by
    rw [LinearMap.sub_apply, (exists_end_apply_one_eq hi (h (i 1))).choose_spec, sub_self]
  exact sub_eq_zero.mp (q.2 (h₀ - h) hdiff)

/-- **Bicommutator Evaluation Isomorphism**: for an injective envelope `i : R →ₗ[R] E` of `R`,
evaluation `β ↦ β (i 1)` gives an `R`-linear isomorphism from `Module.End (Module.End R E) E`
onto `LinearMap.utumiSubmodule i`. -/
noncomputable def bicommutatorEvalLinearEquiv (hi : TauCeti.IsInjectiveEnvelope i) :
    Module.End (Module.End R E) E ≃ₗ[R] LinearMap.utumiSubmodule i where
  toFun β := ⟨β (i 1), fun h h0 ↦ by
    calc h (β (i 1)) = β (h (i 1)) := (β.map_smul h (i 1)).symm
      _ = 0 := by rw [h0, map_zero]⟩
  map_add' β₁ β₂ := Subtype.ext (LinearMap.add_apply β₁ β₂ (i 1))
  map_smul' r β := Subtype.ext (LinearMap.smul_apply r β (i 1))
  invFun := bicommutatorInvFun hi
  left_inv β := LinearMap.ext fun y ↦ by
    obtain ⟨h, rfl⟩ := exists_end_apply_one_eq hi y
    exact (bicommutatorInvFun_apply_one hi _ h).trans (β.map_smul h (i 1)).symm
  right_inv q := Subtype.ext (bicommutatorInvFun_apply_one hi q LinearMap.id)

private lemma coe_bicommutatorEval_aux (hi : TauCeti.IsInjectiveEnvelope i)
    (β : Module.End (Module.End R E) E) :
    (bicommutatorEvalLinearEquiv hi β : E) = β (i 1) := rfl
@[simp, grind =] theorem coe_bicommutatorEvalLinearEquiv_apply
    (hi : TauCeti.IsInjectiveEnvelope i) (β : Module.End (Module.End R E) E) :
    (bicommutatorEvalLinearEquiv hi β : E) = β (i 1) := coe_bicommutatorEval_aux hi β
@[simp, grind =] theorem bicommutatorEvalLinearEquiv_symm_apply_apply_one
    (hi : TauCeti.IsInjectiveEnvelope i) (q : LinearMap.utumiSubmodule i) (h : Module.End R E) :
    (bicommutatorEvalLinearEquiv hi).symm q (h (i 1)) = h q.1 :=
  bicommutatorInvFun_apply_one hi q h
/-- `bicommutatorEvalLinearEquiv hi` sends left multiplication by `r : R` to `i r`. -/
@[grind =] theorem coe_bicommutatorEvalLinearEquiv_toModuleEnd
    (hi : TauCeti.IsInjectiveEnvelope i) (r : R) :
    (bicommutatorEvalLinearEquiv hi (Module.toModuleEnd (Module.End R E) E r) : E) = i r := by
  rw [coe_bicommutatorEvalLinearEquiv_apply, Module.toModuleEnd_apply,
    DistribSMul.toLinearMap_apply, ← i.map_smul, smul_eq_mul, mul_one]

/-- In an injective envelope `i : R →ₗ[R] E`, `LinearMap.toUtumiSubmodule i` is a Lambek-dense
monomorphism. -/
theorem isLambekDenseMono_utumiInclusion (hi : TauCeti.IsInjectiveEnvelope i) :
    LinearMap.IsLambekDenseMono (LinearMap.toUtumiSubmodule i) := by
  have hinj : Function.Injective (LinearMap.toUtumiSubmodule i) := fun a b hab ↦
    hi.injective (congrArg Subtype.val hab)
  refine ⟨hinj, Submodule.isLambekDense_iff_isLambekTorsion_quotient.mpr ?_⟩
  rw [Module.isLambekTorsion_iff_of_isInjectiveEnvelope hi]; intro α
  let N := LinearMap.range (LinearMap.toUtumiSubmodule i)
  have : Module.Injective R E := hi.moduleInjective
  obtain ⟨h, hh⟩ := Module.Injective.out (LinearMap.utumiSubmodule i).subtype
    (LinearMap.utumiSubmodule i).injective_subtype (α.comp N.mkQ)
  have hh1 : h (i 1) = 0 := by
    have h1 : LinearMap.toUtumiSubmodule i 1 ∈ N := ⟨1, rfl⟩
    calc h (i 1) = α (N.mkQ (LinearMap.toUtumiSubmodule i 1)) :=
          hh (LinearMap.toUtumiSubmodule i 1)
      _ = 0 := by rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr h1, map_zero]
  ext q; exact (hh q).symm.trans (q.2 h hh1)

/-- In an injective envelope `i : R →ₗ[R] E`, `E ⧸ LinearMap.utumiSubmodule i` belongs to
`ModuleCat.lambekTorsionFreeClass R`. -/
theorem lambekTorsionFreeClass_quotient_utumiSubmodule (hi : TauCeti.IsInjectiveEnvelope i) :
    ModuleCat.lambekTorsionFreeClass R (ModuleCat.of R (E ⧸ LinearMap.utumiSubmodule i)) := by
  rw [ModuleCat.mem_lambekTorsionFreeClass_iff]; intro X φ hTX; ext x
  change φ.hom x = 0
  obtain ⟨y, hy⟩ := (LinearMap.utumiSubmodule i).mkQ_surjective (φ.hom x)
  rw [← hy, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_utumiSubmodule_iff]
  intro h hh1
  let hbar : (E ⧸ LinearMap.utumiSubmodule i) →ₗ[R] E :=
    (LinearMap.utumiSubmodule i).liftQ h fun q hq ↦ hq h hh1
  have h0 := (Module.isLambekTorsion_iff_of_isInjectiveEnvelope hi).mp hTX (hbar.comp φ.hom)
  calc h y = (hbar.comp φ.hom) x := by rw [LinearMap.comp_apply, ← hy]; rfl
    _ = 0 := by rw [h0, LinearMap.zero_apply]

/-- In an injective envelope `i : R →ₗ[R] E`, `LinearMap.utumiSubmodule i` is Lambek-divisible
(`\mathcal{T}_L(R)`-injective). -/
theorem isLambekDivisible_utumiSubmodule (hi : TauCeti.IsInjectiveEnvelope i) :
    Module.IsLambekDivisible R (LinearMap.utumiSubmodule i) := by
  have : Module.Injective R E := hi.moduleInjective
  have hiQ : TauCeti.IsInjectiveEnvelope (LinearMap.utumiSubmodule i).subtype :=
    TauCeti.isInjectiveEnvelope_subtype_iff.mpr
      (hi.isEssential_range.mono (LinearMap.range_le_utumiSubmodule i))
  rw [Module.isLambekDivisible_iff_lambekTorsionFreeClass_quotient hiQ,
    Submodule.range_subtype]
  exact lambekTorsionFreeClass_quotient_utumiSubmodule hi

private lemma bicommutator_properties (hi : TauCeti.IsInjectiveEnvelope i) :
    (LinearMap.IsLambekDenseMono
      ({ toFun := Module.toModuleEnd (Module.End R E) E
         map_add' := map_add _
         map_smul' := fun r x ↦ map_mul _ r x } : R →ₗ[R] Module.End (Module.End R E) E)) ∧
    ModuleCat.lambekTorsionFreeClass R (ModuleCat.of R (Module.End (Module.End R E) E)) ∧
    Module.IsLambekDivisible R (Module.End (Module.End R E) E) := by
  let fₗ : R →ₗ[R] Module.End (Module.End R E) E :=
    { toFun := Module.toModuleEnd (Module.End R E) E, map_add' := map_add _,
      map_smul' := fun r x ↦ map_mul _ r x }
  let eB := bicommutatorEvalLinearEquiv hi
  have hcomp : fₗ = eB.symm.toLinearMap.comp (LinearMap.toUtumiSubmodule i) := by
    refine LinearMap.ext fun r ↦ eB.injective (Subtype.ext ?_)
    change (eB (Module.toModuleEnd (Module.End R E) E r) : E) = _
    rw [coe_bicommutatorEvalLinearEquiv_toModuleEnd hi r, LinearMap.comp_apply,
      LinearEquiv.coe_coe, eB.apply_symm_apply, LinearMap.coe_toUtumiSubmodule_apply]
  have hsymm : LinearMap.IsLambekDenseMono eB.symm.toLinearMap :=
    ⟨eB.symm.injective, by
      rw [LinearMap.range_eq_top_of_surjective _ eB.symm.surjective]
      exact Submodule.isLambekDense_top⟩
  have hFE := ModuleCat.lambekTorsionFreeClass_of_isEssential hi.injective hi.isEssential_range
    ModuleCat.lambekTorsionFreeClass_self
  let emb : ModuleCat.of R (Module.End (Module.End R E) E) ⟶ ModuleCat.of R E :=
    ModuleCat.ofHom ((LinearMap.utumiSubmodule i).subtype.comp eB.toLinearMap)
  have : _root_.CategoryTheory.Mono emb := (ModuleCat.mono_iff_injective emb).mpr
    ((LinearMap.utumiSubmodule i).injective_subtype.comp eB.injective)
  have hrat : LinearMap.IsLambekDenseMono fₗ := by
    rw [hcomp]; exact hsymm.comp (isLambekDenseMono_utumiInclusion hi)
  exact ⟨hrat, (ModuleCat.lambekTorsionFreeClass R).prop_of_mono emb hFE,
    LinearEquiv.isLambekDivisible eB.symm (isLambekDivisible_utumiSubmodule hi)⟩

end Bicommutator
end IsInjectiveEnvelope

/-! ### Utumi's Maximal Left Ring of Quotients -/

section UtumiRing

/-- Chosen injective-envelope carrier for `R` used to realize `Ring.MaximalLeftQuotient R`. -/
@[expose]
noncomputable def Ring.MaximalLeftQuotient.envCarrier (R : Type u) [Ring R] : Type u :=
  (TauCeti.exists_isInjectiveEnvelope R R).choose
/-- Additive group structure on `Ring.MaximalLeftQuotient.envCarrier R`. -/
noncomputable instance Ring.MaximalLeftQuotient.instAddCommGroupEnvCarrier
    (R : Type u) [Ring R] : AddCommGroup (Ring.MaximalLeftQuotient.envCarrier R) :=
  (TauCeti.exists_isInjectiveEnvelope R R).choose_spec.choose
/-- Left `R`-module structure on `Ring.MaximalLeftQuotient.envCarrier R`. -/
noncomputable instance Ring.MaximalLeftQuotient.instModuleEnvCarrier
    (R : Type u) [Ring R] : Module R (Ring.MaximalLeftQuotient.envCarrier R) :=
  (TauCeti.exists_isInjectiveEnvelope R R).choose_spec.choose_spec.choose
private noncomputable def envMap (R : Type u) [Ring R] :
    R →ₗ[R] Ring.MaximalLeftQuotient.envCarrier R :=
  (TauCeti.exists_isInjectiveEnvelope R R).choose_spec.choose_spec.choose_spec.choose
private theorem isInjectiveEnvelope_envMap (R : Type u) [Ring R] :
    TauCeti.IsInjectiveEnvelope (envMap R) :=
  (TauCeti.exists_isInjectiveEnvelope R R).choose_spec.choose_spec.choose_spec.choose_spec

namespace Ring

/-- **Utumi's maximal left ring of quotients** `Q^l_{\max}(R)` of an associative unital ring `R`,
constructed via the bicommutator of an injective envelope of the regular left `R`-module `R`. -/
structure MaximalLeftQuotient (R : Type u) [Ring R] : Type u where
  /-- Construct an element of `Ring.MaximalLeftQuotient R` from a bicommutator endomorphism. -/
  ofBicommutator ::
  /-- Underlying bicommutator endomorphism of `Ring.MaximalLeftQuotient.envCarrier R`. -/
  toBicommutator :
    Module.End (Module.End R (MaximalLeftQuotient.envCarrier R))
      (MaximalLeftQuotient.envCarrier R)

namespace MaximalLeftQuotient
variable (R : Type u) [Ring R]

/-- Canonical ring map from `R` into the bicommutator of `envCarrier R`. -/
@[expose]
protected noncomputable def toBicommHom :
    R →+* Module.End (Module.End R (envCarrier R)) (envCarrier R) :=
  Module.toModuleEnd (Module.End R (envCarrier R)) (envCarrier R)

/-- Injectivity of `Ring.MaximalLeftQuotient.toBicommutator`. -/
protected theorem toBicommutator_injective :
    Function.Injective (toBicommutator (R := R)) := fun a b h ↦ by cases a; cases b; congr

/-- Associative unital ring structure on `Ring.MaximalLeftQuotient R`. -/
noncomputable instance instRing : Ring (MaximalLeftQuotient R) where
  zero := ofBicommutator 0
  one := ofBicommutator 1
  add a b := ofBicommutator (a.toBicommutator + b.toBicommutator)
  neg a := ofBicommutator (-a.toBicommutator)
  sub a b := ofBicommutator (a.toBicommutator - b.toBicommutator)
  mul a b := ofBicommutator (a.toBicommutator * b.toBicommutator)
  npow n a := ofBicommutator (a.toBicommutator ^ n)
  nsmul n a := ofBicommutator (MaximalLeftQuotient.toBicommHom R (n : R) * a.toBicommutator)
  zsmul z a := ofBicommutator (MaximalLeftQuotient.toBicommHom R (z : R) * a.toBicommutator)
  natCast n := ofBicommutator (MaximalLeftQuotient.toBicommHom R (n : R))
  intCast z := ofBicommutator (MaximalLeftQuotient.toBicommHom R (z : R))
  add_assoc a b c := MaximalLeftQuotient.toBicommutator_injective R (add_assoc _ _ _)
  zero_add a := MaximalLeftQuotient.toBicommutator_injective R (zero_add _)
  add_zero a := MaximalLeftQuotient.toBicommutator_injective R (add_zero _)
  add_comm a b := MaximalLeftQuotient.toBicommutator_injective R (add_comm _ _)
  sub_eq_add_neg a b := MaximalLeftQuotient.toBicommutator_injective R (sub_eq_add_neg _ _)
  neg_add_cancel a := MaximalLeftQuotient.toBicommutator_injective R (neg_add_cancel _)
  mul_assoc a b c := MaximalLeftQuotient.toBicommutator_injective R (mul_assoc _ _ _)
  one_mul a := MaximalLeftQuotient.toBicommutator_injective R (one_mul _)
  mul_one a := MaximalLeftQuotient.toBicommutator_injective R (mul_one _)
  zero_mul a := MaximalLeftQuotient.toBicommutator_injective R (zero_mul _)
  mul_zero a := MaximalLeftQuotient.toBicommutator_injective R (mul_zero _)
  left_distrib a b c := MaximalLeftQuotient.toBicommutator_injective R (mul_add _ _ _)
  right_distrib a b c := MaximalLeftQuotient.toBicommutator_injective R (add_mul _ _ _)
  npow_zero a := MaximalLeftQuotient.toBicommutator_injective R (pow_zero _)
  npow_succ n a := MaximalLeftQuotient.toBicommutator_injective R (pow_succ _ _)
  nsmul_zero a := congrArg ofBicommutator (by simp)
  nsmul_succ n a := congrArg ofBicommutator (by
    rw [Nat.cast_succ, map_add, map_one, add_mul, one_mul]; rfl)
  zsmul_zero' a := congrArg ofBicommutator (by simp)
  zsmul_succ' n a := congrArg ofBicommutator (by
    dsimp only [Nat.succ_eq_add_one]
    rw [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, map_add, map_one, add_mul,
      one_mul]; rfl)
  zsmul_neg' n a := congrArg ofBicommutator (by
    rw [Int.cast_negSucc, map_neg, neg_mul, Nat.cast_add, Nat.cast_one, ← Int.cast_natCast,
      ← Int.cast_one, ← Int.cast_add]; rfl)
  natCast_zero := congrArg ofBicommutator (by simp)
  natCast_succ n := congrArg ofBicommutator (by rw [Nat.cast_succ, map_add, map_one]; rfl)
  intCast_ofNat n := congrArg ofBicommutator (by simp)
  intCast_negSucc n := congrArg ofBicommutator (by rw [Int.cast_negSucc, map_neg]; rfl)

/-- `Ring.MaximalLeftQuotient R` is inhabited by `0`. -/
noncomputable instance instInhabited : Inhabited (MaximalLeftQuotient R) := ⟨0⟩

private noncomputable def chosenBicommRingEquiv :
    MaximalLeftQuotient R ≃+*
      Module.End (Module.End R (envCarrier R)) (envCarrier R) where
  toFun := toBicommutator
  invFun := ofBicommutator
  left_inv q := by cases q; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end MaximalLeftQuotient

/-- Canonical unital ring homomorphism `R →+* Ring.MaximalLeftQuotient R`. -/
@[expose]
noncomputable def toMaximalLeftQuotient (R : Type u) [Ring R] :
    R →+* Ring.MaximalLeftQuotient R where
  toFun r := MaximalLeftQuotient.ofBicommutator (MaximalLeftQuotient.toBicommHom R r)
  map_one' := MaximalLeftQuotient.toBicommutator_injective R (map_one _)
  map_mul' a b := MaximalLeftQuotient.toBicommutator_injective R (map_mul _ a b)
  map_zero' := MaximalLeftQuotient.toBicommutator_injective R (map_zero _)
  map_add' a b := MaximalLeftQuotient.toBicommutator_injective R (map_add _ a b)

/-- Left `R`-module structure on `Ring.MaximalLeftQuotient R` via `Ring.toMaximalLeftQuotient R`. -/
noncomputable instance instModuleMaximalLeftQuotient (R : Type u) [Ring R] :
    Module R (Ring.MaximalLeftQuotient R) :=
  Module.compHom (Ring.MaximalLeftQuotient R) (Ring.toMaximalLeftQuotient R)

/-- Right `R`-module structure (`Module Rᵐᵒᵖ`) on `Ring.MaximalLeftQuotient R` via right
multiplication along `Ring.toMaximalLeftQuotient R`. -/
noncomputable instance instModuleOpMaximalLeftQuotient (R : Type u) [Ring R] :
    Module Rᵐᵒᵖ (Ring.MaximalLeftQuotient R) :=
  Module.compHom (R := (Ring.MaximalLeftQuotient R)ᵐᵒᵖ) (Ring.MaximalLeftQuotient R)
    (Ring.toMaximalLeftQuotient R).op

namespace MaximalLeftQuotient
@[grind =] theorem smul_def {R : Type u} [Ring R] (r : R) (q : Ring.MaximalLeftQuotient R) :
    r • q = Ring.toMaximalLeftQuotient R r * q := rfl
@[grind =] theorem op_smul_def {R : Type u} [Ring R] (r : R)
    (q : Ring.MaximalLeftQuotient R) :
    MulOpposite.op r • q = q * Ring.toMaximalLeftQuotient R r := rfl
/-- Left `R`-action and left `Ring.MaximalLeftQuotient R`-multiplication form a scalar tower. -/
instance instIsScalarTowerSelf (R : Type u) [Ring R] :
    IsScalarTower R (Ring.MaximalLeftQuotient R) (Ring.MaximalLeftQuotient R) :=
  ⟨fun r q₁ q₂ ↦ mul_assoc (Ring.toMaximalLeftQuotient R r) q₁ q₂⟩
/-- Left and right `R`-actions on `Ring.MaximalLeftQuotient R` commute. -/
instance instSMulCommClassOp (R : Type u) [Ring R] :
    SMulCommClass R Rᵐᵒᵖ (Ring.MaximalLeftQuotient R) :=
  ⟨fun r₁ r₂ q ↦ by
    rcases MulOpposite.op_surjective r₂ with ⟨r₂, rfl⟩
    exact (mul_assoc (Ring.toMaximalLeftQuotient R r₁) q (Ring.toMaximalLeftQuotient R r₂)).symm⟩
/-- Symmetric right-left `R`-action commutation on `Ring.MaximalLeftQuotient R`. -/
instance instSMulCommClassOpSymm (R : Type u) [Ring R] :
    SMulCommClass Rᵐᵒᵖ R (Ring.MaximalLeftQuotient R) :=
  SMulCommClass.symm R Rᵐᵒᵖ (Ring.MaximalLeftQuotient R)
/-- Left `Ring.MaximalLeftQuotient R`-action commutes with right `R`-action. -/
instance instSMulCommClassSelfOp (R : Type u) [Ring R] :
    SMulCommClass (Ring.MaximalLeftQuotient R) Rᵐᵒᵖ (Ring.MaximalLeftQuotient R) :=
  ⟨fun q₁ r q₂ ↦ by
    rcases MulOpposite.op_surjective r with ⟨r, rfl⟩
    exact (mul_assoc q₁ q₂ (Ring.toMaximalLeftQuotient R r)).symm⟩
/-- Left `R`-action commutes with right `Ring.MaximalLeftQuotient R`-action. -/
instance instSMulCommClassSelfOpRight (R : Type u) [Ring R] :
    SMulCommClass R (Ring.MaximalLeftQuotient R)ᵐᵒᵖ (Ring.MaximalLeftQuotient R) :=
  ⟨fun r q₁ q₂ ↦ by
    rcases MulOpposite.op_surjective q₁ with ⟨q₁, rfl⟩
    exact (mul_assoc (Ring.toMaximalLeftQuotient R r) q₂ q₁).symm⟩
/-- Restricting scalars of any left `Ring.MaximalLeftQuotient R`-module `M` along
`Ring.toMaximalLeftQuotient R` forms a scalar tower. -/
theorem isScalarTower_compHom {R : Type u} [Ring R] (M : Type v) [AddCommMonoid M]
    [Module (Ring.MaximalLeftQuotient R) M] :
    @IsScalarTower R (Ring.MaximalLeftQuotient R) M _ _
      (Module.compHom M (Ring.toMaximalLeftQuotient R)).toSMul :=
  let _ : Module R M := Module.compHom M (Ring.toMaximalLeftQuotient R)
  ⟨fun r q m ↦ mul_smul (Ring.toMaximalLeftQuotient R r) q m⟩
private noncomputable def chosenBicommLinearEquiv (R : Type u) [Ring R] :
    Ring.MaximalLeftQuotient R ≃ₗ[R]
      Module.End (Module.End R (envCarrier R)) (envCarrier R) where
  toFun := (chosenBicommRingEquiv R).toFun
  invFun := (chosenBicommRingEquiv R).invFun
  left_inv := (chosenBicommRingEquiv R).left_inv
  right_inv := (chosenBicommRingEquiv R).right_inv
  map_add' := (chosenBicommRingEquiv R).map_add'
  map_smul' _ _ := rfl
end MaximalLeftQuotient

variable (R : Type u) [Ring R]

/-- Canonical left `R`-linear embedding `R →ₗ[R] Ring.MaximalLeftQuotient R`. -/
@[expose]
noncomputable def toMaximalLeftQuotientLinearMap : R →ₗ[R] Ring.MaximalLeftQuotient R where
  toFun := Ring.toMaximalLeftQuotient R
  map_add' := map_add (Ring.toMaximalLeftQuotient R)
  map_smul' r x := map_mul (Ring.toMaximalLeftQuotient R) r x
@[simp, grind =] theorem toMaximalLeftQuotientLinearMap_apply (r : R) :
    Ring.toMaximalLeftQuotientLinearMap R r = Ring.toMaximalLeftQuotient R r := rfl

/-- `Ring.toMaximalLeftQuotientLinearMap R` is a Lambek-dense monomorphism of left `R`-modules.
-/
theorem isLambekDenseMono_toMaximalLeftQuotientLinearMap :
    LinearMap.IsLambekDenseMono (Ring.toMaximalLeftQuotientLinearMap R) := by
  let e := (MaximalLeftQuotient.chosenBicommLinearEquiv R).symm
  have he : LinearMap.IsLambekDenseMono e.toLinearMap := ⟨e.injective, by
    rw [LinearMap.range_eq_top_of_surjective _ e.surjective]; exact Submodule.isLambekDense_top⟩
  have hcomp : Ring.toMaximalLeftQuotientLinearMap R =
      e.toLinearMap.comp
        ({ toFun := Module.toModuleEnd (Module.End R (MaximalLeftQuotient.envCarrier R))
             (MaximalLeftQuotient.envCarrier R)
           map_add' := map_add _
           map_smul' := fun r x ↦ map_mul _ r x } :
          R →ₗ[R] Module.End (Module.End R (MaximalLeftQuotient.envCarrier R))
            (MaximalLeftQuotient.envCarrier R)) := rfl
  rw [hcomp]
  exact he.comp (IsInjectiveEnvelope.bicommutator_properties (isInjectiveEnvelope_envMap R)).1

/-- The canonical ring homomorphism `Ring.toMaximalLeftQuotient R` is injective. -/
theorem toMaximalLeftQuotient_injective : Function.Injective (Ring.toMaximalLeftQuotient R) :=
  (Ring.isLambekDenseMono_toMaximalLeftQuotientLinearMap R).injective

/-- `LinearMap.range (Ring.toMaximalLeftQuotientLinearMap R)` is essential in
`Ring.MaximalLeftQuotient R`. -/
theorem isEssential_range_toMaximalLeftQuotientLinearMap :
    TauCeti.IsEssential (LinearMap.range (Ring.toMaximalLeftQuotientLinearMap R)) :=
  Submodule.IsLambekDense.isEssential_of_lambekTorsionFree
    (Ring.isLambekDenseMono_toMaximalLeftQuotientLinearMap R).isLambekDense_range
    (by
      let f : ModuleCat.of R (Ring.MaximalLeftQuotient R) ⟶
          ModuleCat.of R
            (Module.End (Module.End R (Ring.MaximalLeftQuotient.envCarrier R))
              (Ring.MaximalLeftQuotient.envCarrier R)) :=
        ModuleCat.ofHom (MaximalLeftQuotient.chosenBicommLinearEquiv R).toLinearMap
      have : _root_.CategoryTheory.Mono f :=
        (ModuleCat.mono_iff_injective f).mpr
          (MaximalLeftQuotient.chosenBicommLinearEquiv R).injective
      exact (ModuleCat.lambekTorsionFreeClass R).prop_of_mono f
        (IsInjectiveEnvelope.bicommutator_properties (isInjectiveEnvelope_envMap R)).2.1)

/-- `Ring.MaximalLeftQuotient R` is Lambek-divisible (`\mathcal{T}_L(R)`-injective) as a left
`R`-module. -/
theorem isLambekDivisible_maximalLeftQuotient :
    Module.IsLambekDivisible R (Ring.MaximalLeftQuotient R) :=
  LinearEquiv.isLambekDivisible (MaximalLeftQuotient.chosenBicommLinearEquiv R).symm
    (IsInjectiveEnvelope.bicommutator_properties (isInjectiveEnvelope_envMap R)).2.2

end Ring

namespace ModuleCat

/-- `Ring.MaximalLeftQuotient R` is Lambek torsion-free as a left `R`-module. -/
theorem lambekTorsionFreeClass_maximalLeftQuotient (R : Type u) [Ring R] :
    ModuleCat.lambekTorsionFreeClass R (ModuleCat.of R (Ring.MaximalLeftQuotient R)) := by
  let f : ModuleCat.of R (Ring.MaximalLeftQuotient R) ⟶
      ModuleCat.of R
        (Module.End (Module.End R (Ring.MaximalLeftQuotient.envCarrier R))
          (Ring.MaximalLeftQuotient.envCarrier R)) :=
    ModuleCat.ofHom (Ring.MaximalLeftQuotient.chosenBicommLinearEquiv R).toLinearMap
  have : _root_.CategoryTheory.Mono f :=
    (ModuleCat.mono_iff_injective f).mpr
      (Ring.MaximalLeftQuotient.chosenBicommLinearEquiv R).injective
  exact (ModuleCat.lambekTorsionFreeClass R).prop_of_mono f
    (IsInjectiveEnvelope.bicommutator_properties (isInjectiveEnvelope_envMap R)).2.1
end ModuleCat
end UtumiRing

/-! ### Left Rational Ring Extensions and Utumi's Universal Property -/
section RationalRingExtension
variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- A ring homomorphism `f : R →+* S` is a **left rational ring extension** if `f` is injective and
for every `x : S` and nonzero `y : S`, there exists `r : R` with `f r * x ∈ Set.range f` and
`f r * y ≠ 0`. -/
structure RingHom.IsLeftRationalExtension (f : R →+* S) : Prop where
  /-- The ring homomorphism `f` is injective. -/
  injective : Function.Injective f
  /-- Findlay and Lambek's two-element density condition on `S`. -/
  exists_mul_mem_range_and_mul_ne_zero :
    ∀ (x y : S), y ≠ 0 → ∃ r : R, f r * x ∈ Set.range f ∧ f r * y ≠ 0
/-- Definitional formula for `RingHom.IsLeftRationalExtension`. -/
theorem RingHom.isLeftRationalExtension_def (f : R →+* S) :
    RingHom.IsLeftRationalExtension f =
      (Function.Injective f ∧
        ∀ (x y : S), y ≠ 0 → ∃ r : R, f r * x ∈ Set.range f ∧ f r * y ≠ 0) :=
  propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
@[grind =] theorem RingHom.isLeftRationalExtension_iff {f : R →+* S} :
    RingHom.IsLeftRationalExtension f ↔
      Function.Injective f ∧
        ∀ (x y : S), y ≠ 0 → ∃ r : R, f r * x ∈ Set.range f ∧ f r * y ≠ 0 :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Canonical `R`-linear map `R →ₗ[R] S` built from `f : R →+* S` when `r • s = f r * s`. -/
@[expose]
def RingHom.toModuleLinearMap [Module R S] (f : R →+* S)
    (hsmul : ∀ (r : R) (s : S), r • s = f r * s) : R →ₗ[R] S where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := (f.map_mul r x).trans (hsmul r (f x)).symm
@[simp, grind =] theorem RingHom.toModuleLinearMap_apply [Module R S] (f : R →+* S)
    (hsmul : ∀ (r : R) (s : S), r • s = f r * s) (r : R) :
    RingHom.toModuleLinearMap f hsmul r = f r := rfl

end RationalRingExtension

section UniversalModuleForm
variable {R S : Type u} [Ring R] [Ring S] [Module R S] {f : R →+* S}

/-- Characterization of `RingHom.IsLeftRationalExtension` via `LinearMap.IsLambekDenseMono` and
`TauCeti.IsEssential`. -/
theorem RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential
    (hsmul : ∀ (r : R) (s : S), r • s = f r * s) :
    RingHom.IsLeftRationalExtension f ↔
      LinearMap.IsLambekDenseMono (RingHom.toModuleLinearMap f hsmul) ∧
        TauCeti.IsEssential (LinearMap.range (RingHom.toModuleLinearMap f hsmul)) := by
  refine ⟨fun ⟨hinj, htwo⟩ ↦ ⟨⟨hinj, ?_⟩, ?_⟩, fun ⟨hrat, hess⟩ ↦ ⟨hrat.injective, ?_⟩⟩
  · refine Submodule.isLambekDense_iff.mpr fun x c hc ↦ ?_
    have hfc : f c ≠ 0 := fun h0 ↦ hc (hinj (h0.trans f.map_zero.symm))
    obtain ⟨r, ⟨a, ha⟩, hrc⟩ := htwo x (f c) hfc
    exact ⟨r, ⟨a, ha.trans (hsmul r x).symm⟩, fun hrc0 ↦ hrc (by rw [← f.map_mul, hrc0, map_zero])⟩
  · refine TauCeti.isEssential_iff_forall_exists_smul.mpr fun y hy ↦ ?_
    obtain ⟨r, ⟨a, ha⟩, hry⟩ := htwo y y hy
    exact ⟨r, ⟨a, ha.trans (hsmul r y).symm⟩, by rwa [hsmul]⟩
  · have hFS := ModuleCat.lambekTorsionFreeClass_of_isEssential hrat.injective hess
      ModuleCat.lambekTorsionFreeClass_self
    intro x y hy
    obtain ⟨r, ⟨a, ha⟩, hry⟩ :=
      hrat.isLambekDense_range.exists_smul_mem_and_smul_ne_zero hFS x y hy
    exact ⟨r, ⟨a, ha.trans (hsmul r x)⟩, by rwa [← hsmul]⟩

/-- Torsion-theoretic characterization of `RingHom.IsLeftRationalExtension`. -/
theorem RingHom.isLeftRationalExtension_iff_lambekTorsionFree_and_isLambekTorsion_quotient
    (hsmul : ∀ (r : R) (s : S), r • s = f r * s) :
    RingHom.IsLeftRationalExtension f ↔
      Function.Injective f ∧
        ModuleCat.lambekTorsionFreeClass R (ModuleCat.of R S) ∧
        Module.IsLambekTorsion R (S ⧸ LinearMap.range (RingHom.toModuleLinearMap f hsmul)) := by
  rw [RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential hsmul]
  refine ⟨fun ⟨hrat, hess⟩ ↦ ⟨hrat.injective,
    ModuleCat.lambekTorsionFreeClass_of_isEssential hrat.injective hess
      ModuleCat.lambekTorsionFreeClass_self,
    Submodule.isLambekDense_iff_isLambekTorsion_quotient.mp hrat.isLambekDense_range⟩,
    fun ⟨hinj, hFS, hquot⟩ ↦ ?_⟩
  have hrat := Submodule.isLambekDense_iff_isLambekTorsion_quotient.mpr hquot
  exact ⟨⟨hinj, hrat⟩, hrat.isEssential_of_lambekTorsionFree hFS⟩

/-- **Universal ring homomorphism along a Lambek-dense monomorphism**: if `f : R →+* S` makes `S`
a left `R`-module (`r • s = f r * s`) such that `f` is a Lambek-dense monomorphism, there exists
a **unique** ring homomorphism `ψ : S →+* Ring.MaximalLeftQuotient R` with
`ψ.comp f = Ring.toMaximalLeftQuotient R`, coinciding with the unique left `R`-linear extension.
-/
theorem RingHom.existsUnique_maximalLeftQuotient_of_isLambekDenseMono
    (hsmul : ∀ (r : R) (s : S), r • s = f r * s)
    (hrat : LinearMap.IsLambekDenseMono (RingHom.toModuleLinearMap f hsmul)) :
    (∃! φ : S →ₗ[R] Ring.MaximalLeftQuotient R,
        φ.comp (RingHom.toModuleLinearMap f hsmul) = Ring.toMaximalLeftQuotientLinearMap R) ∧
      (∃! ψ : S →+* Ring.MaximalLeftQuotient R,
        ψ.comp f = Ring.toMaximalLeftQuotient R) := by
  let fₗ := RingHom.toModuleLinearMap f hsmul
  have hFQ := ModuleCat.lambekTorsionFreeClass_maximalLeftQuotient R
  have hLDQ := Ring.isLambekDivisible_maximalLeftQuotient R
  have hexLin := hLDQ.existsUnique_of_lambekTorsionFree hFQ hrat
    (Ring.toMaximalLeftQuotientLinearMap R)
  refine ⟨hexLin, ?_⟩
  obtain ⟨φ, hφ_comp, hφ_uniq⟩ := hexLin
  have hφ1 : φ 1 = 1 := by
    calc φ 1 = φ (fₗ 1) := by rw [RingHom.toModuleLinearMap_apply, f.map_one]
      _ = Ring.toMaximalLeftQuotient R 1 := LinearMap.congr_fun hφ_comp 1
      _ = 1 := map_one _
  have hφ_mul (s₁ s₂ : S) : φ (s₁ * s₂) = φ s₁ * φ s₂ := by
    let u : S →ₗ[R] Ring.MaximalLeftQuotient R :=
      { toFun := fun x ↦ φ (x * s₂)
        map_add' := fun x y ↦ by rw [add_mul, map_add]
        map_smul' := fun r x ↦ by
          dsimp only [RingHom.id_apply]; rw [hsmul, mul_assoc, ← hsmul, φ.map_smul] }
    let v : S →ₗ[R] Ring.MaximalLeftQuotient R :=
      { toFun := fun x ↦ φ x * φ s₂
        map_add' := fun x y ↦ by rw [map_add, add_mul]
        map_smul' := fun r x ↦ by
          dsimp only [RingHom.id_apply]
          rw [φ.map_smul, Ring.MaximalLeftQuotient.smul_def, mul_assoc,
            ← Ring.MaximalLeftQuotient.smul_def] }
    have huv_comp : u.comp fₗ = v.comp fₗ := LinearMap.ext fun r ↦ by
      change φ (f r * s₂) = φ (f r) * φ s₂
      have hfr : φ (f r) = Ring.toMaximalLeftQuotient R r := LinearMap.congr_fun hφ_comp r
      rw [← hsmul, φ.map_smul, hfr, Ring.MaximalLeftQuotient.smul_def]
    exact LinearMap.congr_fun
      ((hLDQ.existsUnique_of_lambekTorsionFree hFQ hrat (v.comp fₗ)).unique huv_comp rfl) s₁
  let ψ : S →+* Ring.MaximalLeftQuotient R :=
    { toFun := φ, map_one' := hφ1, map_mul' := hφ_mul,
      map_zero' := φ.map_zero, map_add' := φ.map_add }
  refine ⟨ψ, RingHom.ext fun r ↦ LinearMap.congr_fun hφ_comp r, fun ψ' hψ' ↦ ?_⟩
  let ψ'ₗ : S →ₗ[R] Ring.MaximalLeftQuotient R :=
    { toFun := ψ'
      map_add' := ψ'.map_add
      map_smul' := fun r x ↦ by
        have hψ'r : ψ' (f r) = Ring.toMaximalLeftQuotient R r := RingHom.congr_fun hψ' r
        dsimp only [RingHom.id_apply]
        rw [hsmul, ψ'.map_mul, Ring.MaximalLeftQuotient.smul_def, hψ'r] }
  have hψ'ₗ : ψ'ₗ = φ := hφ_uniq ψ'ₗ (LinearMap.ext fun r ↦ RingHom.congr_fun hψ' r)
  exact RingHom.ext fun s ↦ LinearMap.congr_fun hψ'ₗ s

/-- **Utumi's Universal Embedding Property (linear form)**. -/
theorem RingHom.IsLeftRationalExtension.existsUnique_linearMap
    (hf : RingHom.IsLeftRationalExtension f) (hsmul : ∀ (r : R) (s : S), r • s = f r * s) :
    ∃! φ : S →ₗ[R] Ring.MaximalLeftQuotient R,
      φ.comp (RingHom.toModuleLinearMap f hsmul) = Ring.toMaximalLeftQuotientLinearMap R :=
  (RingHom.existsUnique_maximalLeftQuotient_of_isLambekDenseMono hsmul
    ((RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential
      hsmul).mp hf).1).1

end UniversalModuleForm

/-- `Ring.toMaximalLeftQuotient R` is a left rational ring extension of `R`. -/
theorem Ring.isLeftRationalExtension_toMaximalLeftQuotient (R : Type u) [Ring R] :
    RingHom.IsLeftRationalExtension (Ring.toMaximalLeftQuotient R) :=
  (RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential
    Ring.MaximalLeftQuotient.smul_def).mpr
    ⟨Ring.isLambekDenseMono_toMaximalLeftQuotientLinearMap R,
      Ring.isEssential_range_toMaximalLeftQuotientLinearMap R⟩

section UniversalRingForm
variable {R S : Type u} [Ring R] [Ring S] {f : R →+* S}

/-- **Utumi's Universal Embedding Property (ring form)**: for every left rational ring extension
`f : R →+* S` (`S : Type u`), there exists a **unique** unital ring homomorphism
`φ : S →+* Ring.MaximalLeftQuotient R` satisfying `φ.comp f = Ring.toMaximalLeftQuotient R`. -/
theorem RingHom.IsLeftRationalExtension.existsUnique_ringHom
    (hf : RingHom.IsLeftRationalExtension f) :
    ∃! φ : S →+* Ring.MaximalLeftQuotient R, φ.comp f = Ring.toMaximalLeftQuotient R := by
  let _ : Module R S := Module.compHom S f
  have hsmul : ∀ (r : R) (s : S), r • s = f r * s := fun _ _ ↦ rfl
  exact (RingHom.existsUnique_maximalLeftQuotient_of_isLambekDenseMono hsmul
    ((RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential
      hsmul).mp hf).1).2

/-- Every ring homomorphism `φ : S →+* Ring.MaximalLeftQuotient R` factoring
`Ring.toMaximalLeftQuotient R` through a left rational ring extension `f : R →+* S` is
**injective**. -/
theorem RingHom.IsLeftRationalExtension.injective_of_comp_eq
    (hf : RingHom.IsLeftRationalExtension f) {φ : S →+* Ring.MaximalLeftQuotient R}
    (hφ : φ.comp f = Ring.toMaximalLeftQuotient R) :
    Function.Injective φ := by
  let _ : Module R S := Module.compHom S f
  have hsmul : ∀ (r : R) (s : S), r • s = f r * s := fun _ _ ↦ rfl
  have hess :=
    ((RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential
      hsmul).mp hf).2
  let φₗ : S →ₗ[R] Ring.MaximalLeftQuotient R :=
    { toFun := φ, map_add' := φ.map_add,
      map_smul' := fun r x ↦ by
        have hφr : φ (f r) = Ring.toMaximalLeftQuotient R r := RingHom.congr_fun hφ r
        change φ (f r * x) = Ring.toMaximalLeftQuotient R r * φ x; rw [φ.map_mul, hφr] }
  have heq : ⇑(φₗ ∘ₗ RingHom.toModuleLinearMap f hsmul) = ⇑(Ring.toMaximalLeftQuotient R) :=
    funext fun r ↦ RingHom.congr_fun hφ r
  exact hess.injective_of_injective_comp (heq ▸ Ring.toMaximalLeftQuotient_injective R)

/-- Canonical injective ring embedding `S →+* Ring.MaximalLeftQuotient R` attached to a left
rational ring extension `f : R →+* S`. -/
noncomputable def RingHom.IsLeftRationalExtension.extensionRingHom
    (hf : RingHom.IsLeftRationalExtension f) : S →+* Ring.MaximalLeftQuotient R :=
  hf.existsUnique_ringHom.choose
@[simp, grind =] theorem RingHom.IsLeftRationalExtension.extensionRingHom_comp
    (hf : RingHom.IsLeftRationalExtension f) :
    hf.extensionRingHom.comp f = Ring.toMaximalLeftQuotient R :=
  hf.existsUnique_ringHom.choose_spec.1
@[simp, grind =] theorem RingHom.IsLeftRationalExtension.extensionRingHom_apply_apply
    (hf : RingHom.IsLeftRationalExtension f) (r : R) :
    hf.extensionRingHom (f r) = Ring.toMaximalLeftQuotient R r :=
  RingHom.congr_fun hf.extensionRingHom_comp r
/-- `hf.extensionRingHom` is injective. -/
theorem RingHom.IsLeftRationalExtension.extensionRingHom_injective
    (hf : RingHom.IsLeftRationalExtension f) : Function.Injective hf.extensionRingHom :=
  hf.injective_of_comp_eq hf.extensionRingHom_comp

end UniversalRingForm

section UniversalEquiv
variable {R S : Type u} [Ring R] [Ring S] [Module R S] {f : R →+* S}

/-- **Intrinsic characterization of `Ring.MaximalLeftQuotient R` up to unique isomorphism**: for a
left rational ring extension `f : R →+* S` (`r • s = f r * s`), `S` is Lambek-divisible
(`\mathcal{T}_L(R)`-injective) over `R` if and only if there exists a ring isomorphism
`e : S ≃+* Ring.MaximalLeftQuotient R` satisfying
`e.toRingHom.comp f = Ring.toMaximalLeftQuotient R`. -/
theorem RingHom.IsLeftRationalExtension.isLambekDivisible_iff_exists_ringEquiv
    (hf : RingHom.IsLeftRationalExtension f) (hsmul : ∀ (r : R) (s : S), r • s = f r * s) :
    Module.IsLambekDivisible R S ↔
      ∃ e : S ≃+* Ring.MaximalLeftQuotient R,
        e.toRingHom.comp f = Ring.toMaximalLeftQuotient R := by
  refine ⟨fun hLDS ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · obtain ⟨hrat_f, hess_f⟩ :=
      (RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential hsmul).mp hf
    have hFS := ModuleCat.lambekTorsionFreeClass_of_isEssential hrat_f.injective hess_f
      ModuleCat.lambekTorsionFreeClass_self
    let φ := hf.extensionRingHom
    let φₗ : S →ₗ[R] Ring.MaximalLeftQuotient R :=
      { toFun := φ, map_add' := φ.map_add,
        map_smul' := fun r s ↦ by
          dsimp only [RingHom.id_apply]
          rw [hsmul, φ.map_mul, Ring.MaximalLeftQuotient.smul_def,
            hf.extensionRingHom_apply_apply] }
    have hφ_comp :
        φₗ.comp (RingHom.toModuleLinearMap f hsmul) = Ring.toMaximalLeftQuotientLinearMap R :=
      LinearMap.ext hf.extensionRingHom_apply_apply
    obtain ⟨ψ, hψ_comp, -⟩ := hLDS.existsUnique_of_lambekTorsionFree hFS
      (Ring.isLambekDenseMono_toMaximalLeftQuotientLinearMap R) (RingHom.toModuleLinearMap f hsmul)
    have hφψ : φₗ.comp ψ = LinearMap.id := by
      refine ((Ring.isLambekDivisible_maximalLeftQuotient
        R).existsUnique_of_lambekTorsionFree
        (ModuleCat.lambekTorsionFreeClass_maximalLeftQuotient R)
        (Ring.isLambekDenseMono_toMaximalLeftQuotientLinearMap R)
        (Ring.toMaximalLeftQuotientLinearMap R)).unique ?_ (LinearMap.id_comp _)
      rw [LinearMap.comp_assoc, hψ_comp, hφ_comp]
    refine ⟨RingEquiv.ofBijective φ ⟨hf.extensionRingHom_injective, fun q ↦
      ⟨ψ q, LinearMap.congr_fun hφψ q⟩⟩, hf.extensionRingHom_comp⟩
  · let eₗ : S ≃ₗ[R] Ring.MaximalLeftQuotient R :=
      { e with
        map_smul' := fun r s ↦ by
          have her : e (f r) = Ring.toMaximalLeftQuotient R r := RingHom.congr_fun he r
          change e (r • s) = r • e s
          rw [hsmul, e.map_mul, Ring.MaximalLeftQuotient.smul_def, her] }
    exact LinearEquiv.isLambekDivisible eₗ.symm
      (Ring.isLambekDivisible_maximalLeftQuotient R)

/-- Uniqueness of the `R`-fixing ring isomorphism `S ≃+* Ring.MaximalLeftQuotient R` for a
Lambek-divisible (`\mathcal{T}_L(R)`-injective) left rational ring extension `f : R →+* S`. -/
theorem RingHom.IsLeftRationalExtension.existsUnique_ringEquiv
    (hf : RingHom.IsLeftRationalExtension f) (hsmul : ∀ (r : R) (s : S), r • s = f r * s)
    (hLDS : Module.IsLambekDivisible R S) :
    ∃! e : S ≃+* Ring.MaximalLeftQuotient R,
      e.toRingHom.comp f = Ring.toMaximalLeftQuotient R := by
  obtain ⟨e, he⟩ := (hf.isLambekDivisible_iff_exists_ringEquiv hsmul).mp hLDS
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  have hhom : e'.toRingHom = e.toRingHom := hf.existsUnique_ringHom.unique he' he
  ext s; exact RingHom.congr_fun hhom s

/-- Canonical `R`-fixing ring isomorphism `S ≃+* Ring.MaximalLeftQuotient R` for a
Lambek-divisible (`\mathcal{T}_L(R)`-injective) left rational ring extension `f : R →+* S`. -/
noncomputable def RingHom.IsLeftRationalExtension.ringEquivMaximalLeftQuotient
    (hf : RingHom.IsLeftRationalExtension f) (hsmul : ∀ (r : R) (s : S), r • s = f r * s)
    (hLDS : Module.IsLambekDivisible R S) :
    S ≃+* Ring.MaximalLeftQuotient R :=
  (hf.existsUnique_ringEquiv hsmul hLDS).choose

@[simp, grind =]
theorem RingHom.IsLeftRationalExtension.ringEquivMaximalLeftQuotient_apply_apply
    (hf : RingHom.IsLeftRationalExtension f) (hsmul : ∀ (r : R) (s : S), r • s = f r * s)
    (hLDS : Module.IsLambekDivisible R S) (r : R) :
    hf.ringEquivMaximalLeftQuotient hsmul hLDS (f r) = Ring.toMaximalLeftQuotient R r :=
  RingHom.congr_fun (hf.existsUnique_ringEquiv hsmul hLDS).choose_spec.1 r

end UniversalEquiv

namespace Ring.MaximalLeftQuotient
section EnvelopeIndependence
variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E] {i : R →ₗ[R] E}

private lemma isLeftRationalExtension_toModuleEnd (hi : TauCeti.IsInjectiveEnvelope i) :
    RingHom.IsLeftRationalExtension
      (Module.toModuleEnd (Module.End R E) E : R →+* Module.End (Module.End R E) E) := by
  obtain ⟨hrat, hFB, -⟩ := IsInjectiveEnvelope.bicommutator_properties hi
  exact (RingHom.isLeftRationalExtension_iff_isLambekDenseMono_and_isEssential
    (fun _ _ ↦ rfl)).mpr ⟨hrat, hrat.isLambekDense_range.isEssential_of_lambekTorsionFree hFB⟩

/-- **Envelope independence of `Ring.MaximalLeftQuotient R`**: for **any** injective envelope
`i : R →ₗ[R] E` (`E : Type u`), `Ring.MaximalLeftQuotient R` is canonically ring-isomorphic to the
bicommutator `Module.End (Module.End R E) E`. -/
noncomputable def equivBicommutator (hi : TauCeti.IsInjectiveEnvelope i) :
    Ring.MaximalLeftQuotient R ≃+* Module.End (Module.End R E) E :=
  ((isLeftRationalExtension_toModuleEnd hi).ringEquivMaximalLeftQuotient (fun _ _ ↦ rfl)
    (IsInjectiveEnvelope.bicommutator_properties hi).2.2).symm

@[simp, grind =]
theorem equivBicommutator_toMaximalLeftQuotient (hi : TauCeti.IsInjectiveEnvelope i) (r : R) :
    equivBicommutator hi (Ring.toMaximalLeftQuotient R r) =
      Module.toModuleEnd (Module.End R E) E r := by
  let e₀ := (isLeftRationalExtension_toModuleEnd hi).ringEquivMaximalLeftQuotient (fun _ _ ↦ rfl)
    (IsInjectiveEnvelope.bicommutator_properties hi).2.2
  have hr : Ring.toMaximalLeftQuotient R r = e₀ (Module.toModuleEnd (Module.End R E) E r) :=
    ((isLeftRationalExtension_toModuleEnd hi).ringEquivMaximalLeftQuotient_apply_apply
      (fun _ _ ↦ rfl) (IsInjectiveEnvelope.bicommutator_properties hi).2.2 r).symm
  change e₀.symm (Ring.toMaximalLeftQuotient R r) = _
  rw [hr, e₀.symm_apply_apply]

/-- Canonical `R`-linear isomorphism `Ring.MaximalLeftQuotient R ≃ₗ[R] LinearMap.utumiSubmodule i`
for any injective envelope `i : R →ₗ[R] E` (`E : Type u`). -/
noncomputable def linearEquivUtumiSubmodule (hi : TauCeti.IsInjectiveEnvelope i) :
    Ring.MaximalLeftQuotient R ≃ₗ[R] LinearMap.utumiSubmodule i where
  toFun q := IsInjectiveEnvelope.bicommutatorEvalLinearEquiv hi (equivBicommutator hi q)
  map_add' q₁ q₂ := by simp
  map_smul' r q := by
    dsimp only [RingHom.id_apply]
    rw [Ring.MaximalLeftQuotient.smul_def, map_mul, equivBicommutator_toMaximalLeftQuotient hi]
    exact (IsInjectiveEnvelope.bicommutatorEvalLinearEquiv hi).map_smul r (equivBicommutator hi q)
  invFun x :=
    (equivBicommutator hi).symm ((IsInjectiveEnvelope.bicommutatorEvalLinearEquiv hi).symm x)
  left_inv q := by
    dsimp only
    rw [(IsInjectiveEnvelope.bicommutatorEvalLinearEquiv hi).symm_apply_apply,
      (equivBicommutator hi).symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [(equivBicommutator hi).apply_symm_apply,
      (IsInjectiveEnvelope.bicommutatorEvalLinearEquiv hi).apply_symm_apply]

private lemma coe_linearEquivUtumiSubmodule_aux
    (hi : TauCeti.IsInjectiveEnvelope i) (q : Ring.MaximalLeftQuotient R) :
    (linearEquivUtumiSubmodule hi q : E) = equivBicommutator hi q (i 1) := rfl
@[simp, grind =] theorem coe_linearEquivUtumiSubmodule_apply
    (hi : TauCeti.IsInjectiveEnvelope i) (q : Ring.MaximalLeftQuotient R) :
    (linearEquivUtumiSubmodule hi q : E) = equivBicommutator hi q (i 1) :=
  coe_linearEquivUtumiSubmodule_aux hi q
/-- `linearEquivUtumiSubmodule hi` sends `Ring.toMaximalLeftQuotient R r` to `i r`. -/
@[grind =] theorem coe_linearEquivUtumiSubmodule_toMaximalLeftQuotient
    (hi : TauCeti.IsInjectiveEnvelope i) (r : R) :
    (linearEquivUtumiSubmodule hi (Ring.toMaximalLeftQuotient R r) : E) = i r := by
  rw [coe_linearEquivUtumiSubmodule_apply, equivBicommutator_toMaximalLeftQuotient,
    Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply, ← i.map_smul, smul_eq_mul, mul_one]
/-- `linearEquivUtumiSubmodule hi` sends `1` to `i 1`. -/
@[grind =] theorem coe_linearEquivUtumiSubmodule_one (hi : TauCeti.IsInjectiveEnvelope i) :
    (linearEquivUtumiSubmodule hi 1 : E) = i 1 := by
  simpa only [map_one] using coe_linearEquivUtumiSubmodule_toMaximalLeftQuotient hi 1

end EnvelopeIndependence
end Ring.MaximalLeftQuotient

section Specializations

/-- **Self-injective collapse**: if `Module.Injective R R`, then `Ring.toMaximalLeftQuotient R` is
bijective. -/
theorem Ring.bijective_toMaximalLeftQuotient_of_injective (R : Type u) [Ring R]
    [Module.Injective R R] :
    Function.Bijective (Ring.toMaximalLeftQuotient R) := by
  have hf : RingHom.IsLeftRationalExtension (RingHom.id R) :=
    RingHom.isLeftRationalExtension_iff.mpr
      ⟨Function.injective_id, fun x y hy ↦ ⟨1, ⟨x, by simp⟩, by simpa using hy⟩⟩
  let e := hf.ringEquivMaximalLeftQuotient (fun _ _ ↦ rfl)
    Module.Injective.isLambekDivisible
  have he : ⇑(Ring.toMaximalLeftQuotient R) = ⇑e := funext fun r ↦
    (hf.ringEquivMaximalLeftQuotient_apply_apply (fun _ _ ↦ rfl)
      Module.Injective.isLambekDivisible r).symm
  exact he ▸ e.bijective

/-- **Self-injective collapse (`RingEquiv`)**: when `Module.Injective R R` (in particular for any
left self-injective ring `[Ring.IsLeftSelfInjective R]`), `R ≃+* Ring.MaximalLeftQuotient R`. -/
@[expose]
noncomputable def Ring.equivMaximalLeftQuotientOfInjective (R : Type u) [Ring R]
    [Module.Injective R R] : R ≃+* Ring.MaximalLeftQuotient R :=
  RingEquiv.ofBijective (Ring.toMaximalLeftQuotient R)
    (Ring.bijective_toMaximalLeftQuotient_of_injective R)
@[simp, grind =] theorem Ring.equivMaximalLeftQuotientOfInjective_apply (R : Type u) [Ring R]
    [Module.Injective R R] (r : R) :
    Ring.equivMaximalLeftQuotientOfInjective R r = Ring.toMaximalLeftQuotient R r := rfl

private lemma isLeftRationalExtension_intCastRingHom_rat :
    RingHom.IsLeftRationalExtension (Int.castRingHom ℚ) := by
  refine RingHom.isLeftRationalExtension_iff.mpr
    ⟨Int.cast_injective, fun x y hy ↦ ⟨(x.den : ℤ), ⟨x.num, ?_⟩, ?_⟩⟩
  · change (x.num : ℚ) = ((x.den : ℤ) : ℚ) * x
    rw [Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  · change ((x.den : ℤ) : ℚ) * y ≠ 0
    rw [Int.cast_natCast]; exact mul_ne_zero (Nat.cast_ne_zero.mpr x.den_nz) hy

/-- **Evaluation on `ℤ`**: `Ring.MaximalLeftQuotient ℤ` is canonically ring-isomorphic to `ℚ`. -/
noncomputable def Ring.maximalLeftQuotientIntEquivRat : Ring.MaximalLeftQuotient ℤ ≃+* ℚ :=
  (isLeftRationalExtension_intCastRingHom_rat.ringEquivMaximalLeftQuotient
    (fun n q ↦ zsmul_eq_mul q n) Module.isLambekDivisible_int_rat).symm

/-- `Ring.maximalLeftQuotientIntEquivRat` carries `Ring.toMaximalLeftQuotient ℤ n` to `(n : ℚ)`. -/
@[grind =] theorem Ring.maximalLeftQuotientIntEquivRat_toMaximalLeftQuotient (n : ℤ) :
    Ring.maximalLeftQuotientIntEquivRat (Ring.toMaximalLeftQuotient ℤ n) = (n : ℚ) := by simp

/-- Uniqueness of the ring isomorphism `Ring.MaximalLeftQuotient ℤ ≃+* ℚ`. -/
theorem Ring.maximalLeftQuotientIntEquivRat_unique (e : Ring.MaximalLeftQuotient ℤ ≃+* ℚ) :
    e = Ring.maximalLeftQuotientIntEquivRat := by
  have hcomp : e.symm.toRingHom.comp (Int.castRingHom ℚ) = Ring.toMaximalLeftQuotient ℤ :=
    RingHom.ext_int _ _
  have hsymm := (isLeftRationalExtension_intCastRingHom_rat.existsUnique_ringEquiv
    (fun m q ↦ zsmul_eq_mul q m) Module.isLambekDivisible_int_rat).unique hcomp
    (isLeftRationalExtension_intCastRingHom_rat.existsUnique_ringEquiv
      (fun m q ↦ zsmul_eq_mul q m) Module.isLambekDivisible_int_rat).choose_spec.1
  exact RingEquiv.symm_bijective.injective hsymm
end Specializations

/-! ### Nonsingularity and Dense vs. Essential Ideals and Submodules -/
section NonsingularDense
/-- A ring `R` is left nonsingular (`Z({}_R R) = ⊥`) if and only if every essential left ideal of
`R` is dense. -/
theorem Ring.isLeftNonsingular_iff_forall_isDense_of_isEssential (R : Type u) [Ring R] :
    Ring.IsLeftNonsingular R ↔ ∀ D : Ideal R, TauCeti.IsEssential D → D.IsDense := by
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff_forall_ne_zero]
  refine ⟨fun hns D hD ↦ Ideal.isDense_iff_swap.mpr fun a b hb ↦ ?_, fun h b hb_ess ↦ ?_⟩
  · have hDa := hD.comap (LinearMap.mulRight R a)
    by_contra! hall
    have hle : Submodule.comap (LinearMap.mulRight R a) D ≤ Ideal.torsionOf R R b := fun r hr ↦ by
      rw [Ideal.mem_torsionOf_iff, smul_eq_mul]; exact hall r (Submodule.mem_comap.mp hr)
    exact hb (hns b (hDa.mono hle))
  · by_contra hb
    obtain ⟨r, hr_ann, hrb⟩ := Ideal.isDense_iff_swap.mp (h _ hb_ess) 1 b hb
    rw [mul_one, Ideal.mem_torsionOf_iff, smul_eq_mul] at hr_ann; exact hrb hr_ann

/-- Over a left nonsingular ring `R`, a left ideal `D` is dense if and only if it is essential. -/
theorem Ring.IsLeftNonsingular.isDense_iff_isEssential {R : Type u} [Ring R]
    (hns : Ring.IsLeftNonsingular R) {D : Ideal R} : D.IsDense ↔ TauCeti.IsEssential D :=
  ⟨Ideal.IsDense.isEssential,
    (Ring.isLeftNonsingular_iff_forall_isDense_of_isEssential R).mp hns D⟩

/-- In any nonsingular left `R`-module `M`, every Lambek-dense submodule `N ≤ M` is essential in
`M`. -/
theorem Submodule.IsLambekDense.isEssential_of_isNonsingular {R : Type u} [Ring R]
    {M : Type v} [AddCommGroup M] [Module R M] {N : Submodule R M}
    (hN : Submodule.IsLambekDense N) (hM : Module.IsNonsingular R M) :
    TauCeti.IsEssential N := by
  refine TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx ↦ ?_
  by_contra! hall
  have hcolon_ess :=
    Ideal.IsDense.isEssential (Submodule.isLambekDense_iff_forall_colon_isDense.mp hN x)
  have hle : N.colon {x} ≤ Ideal.torsionOf R M x := fun r hr ↦ by
    rw [Ideal.mem_torsionOf_iff]; exact hall r (Submodule.mem_colon_singleton.mp hr)
  exact hx ((Module.isNonsingular_iff_forall_ne_zero.mp hM) x (hcolon_ess.mono hle))

/-- Over a left nonsingular ring `R`, every essential submodule `N ≤ M` is Lambek-dense in
`M`. -/
theorem Ring.IsLeftNonsingular.isLambekDense_of_isEssential {R : Type u} [Ring R]
    {M : Type v} [AddCommGroup M] [Module R M] (hns : Ring.IsLeftNonsingular R)
    {N : Submodule R M} (hN : TauCeti.IsEssential N) : Submodule.IsLambekDense N := by
  rw [Submodule.isLambekDense_iff_forall_colon_isDense]; intro x
  have heq : N.colon {x} = N.comap (LinearMap.toSpanSingleton R M x) := by
    ext r; simp [Submodule.mem_colon_singleton]
  rw [heq, Ring.IsLeftNonsingular.isDense_iff_isEssential hns]
  exact hN.comap (LinearMap.toSpanSingleton R M x)

/-- Over a left nonsingular ring `R`, for any nonsingular left `R`-module `M`, `N ≤ M` is
Lambek-dense in `M` if and only if `N` is essential in `M`. -/
theorem Ring.IsLeftNonsingular.isLambekDense_iff_isEssential {R : Type u} [Ring R]
    {M : Type v} [AddCommGroup M] [Module R M] (hns : Ring.IsLeftNonsingular R)
    (hM : Module.IsNonsingular R M) {N : Submodule R M} :
    Submodule.IsLambekDense N ↔ TauCeti.IsEssential N :=
  ⟨fun hN ↦ hN.isEssential_of_isNonsingular hM,
    Ring.IsLeftNonsingular.isLambekDense_of_isEssential hns⟩

end NonsingularDense

/-! ### Johnson's Theorem on Left Nonsingular Maximal Quotient Rings -/

section JohnsonsTheoremPoly

/-- Any `R`-linear map `f : M →ₗ[R] N` into a nonsingular left `R`-module `N` with essential kernel
vanishes identically. -/
theorem Module.IsNonsingular.eq_zero_of_isEssential_ker {R : Type u} [Ring R]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hN : Module.IsNonsingular R N) {f : M →ₗ[R] N}
    (hker : TauCeti.IsEssential (LinearMap.ker f)) : f = 0 := by
  ext x; apply (Module.isNonsingular_iff_forall_ne_zero.mp hN) (f x)
  refine (hker.comap (LinearMap.toSpanSingleton R M x)).mono fun r hr ↦ ?_
  rw [Ideal.mem_torsionOf_iff, ← map_smul]; exact Submodule.mem_comap.mp hr

/-- **Johnson's Theorem, Part (1a)**: over a left nonsingular ring `R`, for any injective envelope
`i : R →ₗ[R] E`, every `h : Module.End R E` satisfying `h (i 1) = 0` vanishes on `E`. -/
theorem IsInjectiveEnvelope.end_eq_zero_of_apply_one_eq_zero {R : Type u} [Ring R]
    {E : Type v} [AddCommGroup E] [Module R E]
    {i : R →ₗ[R] E} (hi : TauCeti.IsInjectiveEnvelope i) (hns : Ring.IsLeftNonsingular R)
    {h : Module.End R E} (hh1 : h (i 1) = 0) : h = 0 := by
  refine Module.IsNonsingular.eq_zero_of_isEssential_ker (hi.isNonsingular_iff.mp hns)
    (hi.isEssential_range.mono ?_)
  rintro _ ⟨r, rfl⟩
  rw [LinearMap.mem_ker, show i r = r • i 1 by rw [← i.map_smul, smul_eq_mul, mul_one],
    h.map_smul, hh1, smul_zero]

/-- **Johnson's Theorem, Part (1b)**: over a left nonsingular ring `R`, for any injective envelope
`i : R →ₗ[R] E`, `LinearMap.utumiSubmodule i = ⊤`. -/
theorem IsInjectiveEnvelope.utumiSubmodule_eq_top {R : Type u} [Ring R]
    {E : Type v} [AddCommGroup E] [Module R E]
    {i : R →ₗ[R] E} (hi : TauCeti.IsInjectiveEnvelope i) (hns : Ring.IsLeftNonsingular R) :
    LinearMap.utumiSubmodule i = ⊤ := by
  rw [eq_top_iff]; intro x _ h hh1
  rw [IsInjectiveEnvelope.end_eq_zero_of_apply_one_eq_zero hi hns hh1, LinearMap.zero_apply]

/-- Over a left nonsingular ring `R`, `Ring.MaximalLeftQuotient R` is an injective left
`R`-module. -/
theorem Ring.moduleInjective_maximalLeftQuotient {R : Type u} [Ring R]
    (hns : Ring.IsLeftNonsingular R) : Module.Injective R (Ring.MaximalLeftQuotient R) := by
  let hi := isInjectiveEnvelope_envMap R
  let e := (Ring.MaximalLeftQuotient.linearEquivUtumiSubmodule hi).trans
    (LinearEquiv.ofTop _ (IsInjectiveEnvelope.utumiSubmodule_eq_top hi hns))
  exact Module.Injective.of_leftInverse hi.moduleInjective
    e.toLinearMap e.symm.toLinearMap e.symm_apply_apply

/-- **Johnson's Theorem, Part (1c)**: over a left nonsingular ring `R`,
`Ring.toMaximalLeftQuotientLinearMap R` is an injective envelope of `R`. -/
theorem Ring.isInjectiveEnvelope_toMaximalLeftQuotient {R : Type u} [Ring R]
    (hns : Ring.IsLeftNonsingular R) :
    TauCeti.IsInjectiveEnvelope (Ring.toMaximalLeftQuotientLinearMap R) where
  moduleInjective := Ring.moduleInjective_maximalLeftQuotient hns
  injective := Ring.toMaximalLeftQuotient_injective R
  isEssential_range := Ring.isEssential_range_toMaximalLeftQuotientLinearMap R

/-- If `E` carries a ring structure and a left `R`-module structure sharing `AddCommGroup E` such
that `i r * y = r • y` for all `r : R` and `y : E`, then `i 1 = 1` automatically. -/
theorem LinearMap.map_one_eq_one_of_mul_eq_smul {R : Type u} {E : Type v}
    [Ring R] [Ring E] [Module R E] (i : R →ₗ[R] E)
    (hsmul : ∀ (r : R) (y : E), i r * y = r • y) : i 1 = 1 :=
  (mul_one (i 1)).symm.trans ((hsmul 1 1).trans (one_smul R 1))

/-- Any `R`-linear map `i : R →ₗ[R] E` into a ring `E` satisfying `i r * y = r • y` for all
`r : R` and `y : E` is automatically a unital ring homomorphism `R →+* E`. -/
@[expose]
def LinearMap.toRingHomOfSMul {R : Type u} {E : Type v} [Ring R] [Ring E] [Module R E]
    (i : R →ₗ[R] E) (hsmul : ∀ (r : R) (y : E), i r * y = r • y) : R →+* E where
  toFun := i
  map_one' := LinearMap.map_one_eq_one_of_mul_eq_smul i hsmul
  map_mul' r₁ r₂ := (i.map_smul r₁ r₂).trans (hsmul r₁ (i r₂)).symm
  map_zero' := i.map_zero
  map_add' := i.map_add
@[simp, grind =] theorem LinearMap.toRingHomOfSMul_apply {R : Type u} {E : Type v}
    [Ring R] [Ring E] [Module R E] (i : R →ₗ[R] E)
    (hsmul : ∀ (r : R) (y : E), i r * y = r • y) (r : R) :
    LinearMap.toRingHomOfSMul i hsmul r = i r := rfl

end JohnsonsTheoremPoly

section JohnsonsTheoremEnvelope
variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E] {i : R →ₗ[R] E}

/-- Canonical `R`-linear equivalence `Ring.MaximalLeftQuotient R ≃ₗ[R] E` sending
`Ring.toMaximalLeftQuotient R r ↦ i r` for any injective envelope `i : R →ₗ[R] E` (`E : Type u`)
over a left nonsingular ring `R`. -/
@[expose]
noncomputable def Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i) :
    Ring.MaximalLeftQuotient R ≃ₗ[R] E :=
  (Ring.MaximalLeftQuotient.linearEquivUtumiSubmodule hi).trans
    (LinearEquiv.ofTop (LinearMap.utumiSubmodule i)
      (IsInjectiveEnvelope.utumiSubmodule_eq_top hi hns))
@[simp, grind =]
theorem Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope_toMaximalLeftQuotient
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i) (r : R) :
    Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi
      (Ring.toMaximalLeftQuotient R r) = i r :=
  Ring.MaximalLeftQuotient.coe_linearEquivUtumiSubmodule_toMaximalLeftQuotient hi r
@[simp, grind =] theorem Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope_one
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i) :
    Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi 1 = i 1 :=
  Ring.MaximalLeftQuotient.coe_linearEquivUtumiSubmodule_one hi

/-- Uniqueness of the `R`-linear comparison map `Ring.MaximalLeftQuotient R →ₗ[R] E` commuting with
`i` over a left nonsingular ring `R`. -/
theorem Ring.MaximalLeftQuotient.eq_linearEquivOfIsInjectiveEnvelope_of_comp_eq
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i)
    {g : Ring.MaximalLeftQuotient R →ₗ[R] E}
    (hg : g.comp (Ring.toMaximalLeftQuotientLinearMap R) = i) :
    g = (Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi).toLinearMap := by
  have hFE := ModuleCat.lambekTorsionFreeClass_of_isEssential hi.injective hi.isEssential_range
    ModuleCat.lambekTorsionFreeClass_self
  have : Module.Injective R E := hi.moduleInjective
  exact (Module.Injective.isLambekDivisible.existsUnique_of_lambekTorsionFree hFE
    (Ring.isLambekDenseMono_toMaximalLeftQuotientLinearMap R) i).unique hg
    (LinearMap.ext fun r ↦
      Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope_toMaximalLeftQuotient hns hi r)

/-- **Johnson's Theorem, Part (2a)**: over a left nonsingular ring `R`, for any injective envelope
`i : R →ₗ[R] E` (`E : Type u`), `Ring.MaximalLeftQuotient R` is canonically ring-isomorphic to
`(Module.End R E)ᵐᵒᵖ`. -/
@[expose]
noncomputable def Ring.MaximalLeftQuotient.equivEndOp
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i) :
    Ring.MaximalLeftQuotient R ≃+* (Module.End R E)ᵐᵒᵖ := by
  let e := Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi
  let invMap : (Module.End R E)ᵐᵒᵖ → Ring.MaximalLeftQuotient R := fun h ↦ e.symm (h.unop (i 1))
  have hinv_inj : Function.Injective invMap := fun h₁ h₂ hh ↦
    MulOpposite.unop_injective <| sub_eq_zero.mp <|
      IsInjectiveEnvelope.end_eq_zero_of_apply_one_eq_zero hi hns (by
        rw [LinearMap.sub_apply, sub_eq_zero]; exact e.symm.injective hh)
  have hinv_surj : Function.Surjective invMap := fun q ↦ by
    obtain ⟨h, hh⟩ := IsInjectiveEnvelope.exists_end_apply_one_eq hi (e q)
    exact ⟨MulOpposite.op h, by dsimp [invMap]; rw [hh, e.symm_apply_apply]⟩
  have hinv_mul (h₁ h₂ : (Module.End R E)ᵐᵒᵖ) : invMap (h₁ * h₂) = invMap h₁ * invMap h₂ := by
    apply e.injective
    have he_def (q : Ring.MaximalLeftQuotient R) :
        e q = Ring.MaximalLeftQuotient.equivBicommutator hi q (i 1) :=
      Ring.MaximalLeftQuotient.coe_linearEquivUtumiSubmodule_apply hi q
    have he_inv (h : (Module.End R E)ᵐᵒᵖ) : e (invMap h) = h.unop (i 1) :=
      e.apply_symm_apply (h.unop (i 1))
    rw [he_inv (h₁ * h₂), MulOpposite.unop_mul, mul_apply_eq_comp, he_def,
      map_mul, mul_apply_eq_comp, ← he_def (invMap h₂), he_inv h₂]
    have hcomm := (Ring.MaximalLeftQuotient.equivBicommutator hi (invMap h₁)).map_smul h₂.unop (i 1)
    rw [Module.End.smul_def, Module.End.smul_def] at hcomm
    rw [hcomm, ← he_def (invMap h₁), he_inv h₁]
  exact (RingEquiv.ofBijective
    ({ toFun := invMap
       map_one' := by
         dsimp [invMap]
         rw [one_apply_eq_self,
           ← Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope_one hns hi,
           e.symm_apply_apply]
       map_mul' := hinv_mul
       map_zero' := by dsimp [invMap]; exact map_zero e.symm
       map_add' := fun h₁ h₂ ↦ by dsimp [invMap]; exact map_add e.symm _ _ } :
      (Module.End R E)ᵐᵒᵖ →+* Ring.MaximalLeftQuotient R)
    ⟨hinv_inj, hinv_surj⟩).symm

@[simp, grind =] theorem Ring.MaximalLeftQuotient.equivEndOp_symm_apply
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i) (h : Module.End R E) :
    (Ring.MaximalLeftQuotient.equivEndOp hns hi).symm (MulOpposite.op h) =
      (Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi).symm (h (i 1)) := rfl

@[simp, grind =] theorem Ring.MaximalLeftQuotient.unop_equivEndOp_apply_eval
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i)
    (q₁ q₂ : Ring.MaximalLeftQuotient R) :
    ((Ring.MaximalLeftQuotient.equivEndOp hns hi q₂).unop)
      (Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi q₁) =
      Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi (q₁ * q₂) := by
  let ψ := Ring.MaximalLeftQuotient.equivEndOp hns hi
  let e := Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : Module.End R E, ψ.symm (MulOpposite.op h₁) = q₁ :=
    ⟨(ψ q₁).unop, ψ.symm_apply_apply q₁⟩
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : Module.End R E, ψ.symm (MulOpposite.op h₂) = q₂ :=
    ⟨(ψ q₂).unop, ψ.symm_apply_apply q₂⟩
  have hq₂ : (ψ q₂).unop = h₂ := by rw [← hh₂, ψ.apply_symm_apply]; rfl
  have he₁ : e q₁ = h₁ (i 1) := by
    rw [← hh₁, Ring.MaximalLeftQuotient.equivEndOp_symm_apply, e.apply_symm_apply]
  have he₁₂ : e (q₁ * q₂) = h₂ (h₁ (i 1)) := by
    have hm : q₁ * q₂ = ψ.symm (MulOpposite.op (h₂ * h₁)) := by rw [← hh₁, ← hh₂, ← map_mul]; rfl
    rw [hm, Ring.MaximalLeftQuotient.equivEndOp_symm_apply, e.apply_symm_apply]; rfl
  rw [hq₂, he₁, he₁₂]

end JohnsonsTheoremEnvelope

/-- **Johnson's Theorem, Part (2b)**: over a left nonsingular ring `R`, every left `R`-linear
endomorphism `h : Module.End R (Ring.MaximalLeftQuotient R)` is right multiplication by `h 1`. -/
theorem Ring.MaximalLeftQuotient.end_apply_eq_mul_one {R : Type u} [Ring R]
    (hns : Ring.IsLeftNonsingular R) (h : Module.End R (Ring.MaximalLeftQuotient R))
    (x : Ring.MaximalLeftQuotient R) :
    h x = x * h 1 := by
  let hi := Ring.isInjectiveEnvelope_toMaximalLeftQuotient hns
  let e := Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi
  have he_id : e.toLinearMap = LinearMap.id :=
    (Ring.MaximalLeftQuotient.eq_linearEquivOfIsInjectiveEnvelope_of_comp_eq hns hi
      (LinearMap.id_comp _)).symm
  have he (q : Ring.MaximalLeftQuotient R) : e q = q := LinearMap.congr_fun he_id q
  let ψ := Ring.MaximalLeftQuotient.equivEndOp hns hi
  have hψ : ψ.symm (MulOpposite.op h) = h 1 := by
    rw [Ring.MaximalLeftQuotient.equivEndOp_symm_apply]
    change e.symm (h (Ring.toMaximalLeftQuotient R 1)) = h 1
    rw [map_one]; exact e.injective (by rw [e.apply_symm_apply, he])
  have hunop : (ψ (h 1)).unop = h := by rw [← hψ, ψ.apply_symm_apply]; rfl
  have hmul := Ring.MaximalLeftQuotient.unop_equivEndOp_apply_eval hns hi x (h 1)
  rwa [hunop, he x, he (x * h 1)] at hmul

section JohnsonsTheoremRingUniqueness
variable {R E : Type u} [Ring R] [Ring E] [Module R E] {i : R →ₗ[R] E}

/-- **Johnson's Theorem, Part (4a) (Ring isomorphism on `I({}_R R)`)**: over a left nonsingular
ring `R`, if an injective envelope `i : R →ₗ[R] E` (`E : Type u`) carries any associative unital
ring structure (sharing `AddCommGroup E`) such that `i r * y = r • y` for all `r : R` and `y : E`,
then `Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi` upgrades to a **ring
isomorphism** `Ring.MaximalLeftQuotient R ≃+* E`. -/
@[expose]
noncomputable def Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i)
    (hsmul : ∀ (r : R) (y : E), i r * y = r • y) :
    Ring.MaximalLeftQuotient R ≃+* E := by
  let e := Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi
  let ψ := Ring.MaximalLeftQuotient.equivEndOp hns hi
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_mul' := fun q₁ q₂ ↦ ?_ }
  let ρ : Module.End R E :=
    { toFun := fun x ↦ x * e q₂
      map_add' := fun x y ↦ add_mul x y (e q₂)
      map_smul' := fun r x ↦ by dsimp only [RingHom.id_apply]; rw [← hsmul, mul_assoc, hsmul] }
  have hρ_eq : ρ = (ψ q₂).unop := by
    apply sub_eq_zero.mp
    refine IsInjectiveEnvelope.end_eq_zero_of_apply_one_eq_zero hi hns ?_
    rw [LinearMap.sub_apply, sub_eq_zero]
    have hρ1 : ρ (i 1) = e q₂ := by change i 1 * e q₂ = e q₂; rw [hsmul, one_smul]
    have h := Ring.MaximalLeftQuotient.unop_equivEndOp_apply_eval hns hi 1 q₂
    rw [one_mul, Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope_one] at h
    exact hρ1.trans h.symm
  calc e (q₁ * q₂) = (ψ q₂).unop (e q₁) :=
        (Ring.MaximalLeftQuotient.unop_equivEndOp_apply_eval hns hi q₁ q₂).symm
    _ = e q₁ * e q₂ := by rw [← hρ_eq]; rfl

@[simp, grind =] theorem Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope_apply
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i)
    (hsmul : ∀ (r : R) (y : E), i r * y = r • y) (q : Ring.MaximalLeftQuotient R) :
    Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope hns hi hsmul q =
      Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi q := rfl
/-- `ringEquivOfIsInjectiveEnvelope` sends `Ring.toMaximalLeftQuotient R r` to `i r`. -/
@[grind =] theorem Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope_toMaximalLeftQuotient
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i)
    (hsmul : ∀ (r : R) (y : E), i r * y = r • y) (r : R) :
    Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope hns hi hsmul
      (Ring.toMaximalLeftQuotient R r) = i r :=
  Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope_toMaximalLeftQuotient hns hi r

/-- Uniqueness formula for any ring multiplication on `I({}_R R)` extending the left `R`-action. -/
theorem Ring.MaximalLeftQuotient.mul_eq_of_isInjectiveEnvelope
    (hns : Ring.IsLeftNonsingular R) (hi : TauCeti.IsInjectiveEnvelope i)
    (hsmul : ∀ (r : R) (y : E), i r * y = r • y) (x y : E) :
    x * y = Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi
      ((Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi).symm x *
        (Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi).symm y) := by
  let φ := Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope hns hi hsmul
  have hφ_symm (z : E) :
      φ.symm z = (Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi).symm z :=
    φ.injective (by
      rw [φ.apply_symm_apply, Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope_apply,
        LinearEquiv.apply_symm_apply])
  rw [← hφ_symm x, ← hφ_symm y,
    ← Ring.MaximalLeftQuotient.ringEquivOfIsInjectiveEnvelope_apply hns hi hsmul]
  calc x * y = φ (φ.symm x) * φ (φ.symm y) := by rw [φ.apply_symm_apply, φ.apply_symm_apply]
    _ = φ (φ.symm x * φ.symm y) := (φ.map_mul _ _).symm

end JohnsonsTheoremRingUniqueness

section JohnsonsTheoremStructure

private lemma mul_eq_of_ring_aux {R E : Type u} [Ring R] [instAdd : AddCommGroup E]
    [Module R E] (hns : Ring.IsLeftNonsingular R) {i : R →ₗ[R] E}
    (hi : TauCeti.IsInjectiveEnvelope i) :
    let e := Ring.MaximalLeftQuotient.linearEquivOfIsInjectiveEnvelope hns hi
    let eSymm : E → Ring.MaximalLeftQuotient R := e.symm
    ∀ (inst : Ring E), inst.toAddCommGroup = instAdd →
      (∀ (r : R) (y : E), @HMul.hMul E E E (@instHMul E inst.toMul) (i r) y = r • y) →
      ∀ (x y : E), @HMul.hMul E E E (@instHMul E inst.toMul) x y = e (eSymm x * eSymm y) := by
  intro e eSymm inst hadd hsmul x y; dsimp only [e, eSymm]; clear e eSymm; subst hadd
  exact @Ring.MaximalLeftQuotient.mul_eq_of_isInjectiveEnvelope R E _ inst _ i hns hi hsmul x y

/-- **Johnson's Theorem, Part (4b) (Uniqueness of multiplication on `I({}_R R)`)**: over a left
nonsingular ring `R`, any two associative unital ring structures `inst₁, inst₂ : Ring E` on an
injective envelope `(E, i)` of `R` sharing `AddCommGroup E` and satisfying `i r * y = r • y` are
identical (`inst₁ = inst₂`). -/
theorem Ring.MaximalLeftQuotient.ring_eq_of_isInjectiveEnvelope
    {R E : Type u} [Ring R] [instAdd : AddCommGroup E] [Module R E]
    (hns : Ring.IsLeftNonsingular R) {i : R →ₗ[R] E} (hi : TauCeti.IsInjectiveEnvelope i)
    (inst₁ inst₂ : Ring E)
    (hadd₁ : inst₁.toAddCommGroup = instAdd) (hadd₂ : inst₂.toAddCommGroup = instAdd)
    (hsmul₁ : ∀ (r : R) (y : E), @HMul.hMul E E E (@instHMul E inst₁.toMul) (i r) y = r • y)
    (hsmul₂ : ∀ (r : R) (y : E), @HMul.hMul E E E (@instHMul E inst₂.toMul) (i r) y = r • y) :
    inst₁ = inst₂ := by
  refine Ring.ext (funext fun a ↦ funext fun b ↦ ?_) (funext fun a ↦ funext fun b ↦ ?_)
  · have hadd_fn : @Add.add E inst₁.toAdd = @Add.add E inst₂.toAdd := by
      rw [show inst₁.toAdd = inst₁.toAddCommGroup.toAdd from rfl,
        show inst₂.toAdd = inst₂.toAddCommGroup.toAdd from rfl, hadd₁, hadd₂]
    exact congr_fun (congr_fun hadd_fn a) b
  · exact (mul_eq_of_ring_aux hns hi inst₁ hadd₁ hsmul₁ a b).trans
      (mul_eq_of_ring_aux hns hi inst₂ hadd₂ hsmul₂ a b).symm

/-- The endomorphism ring `Module.End R E` of any nonsingular injective left `R`-module `E : Type u`
is von Neumann regular. -/
theorem Module.IsNonsingular.isVonNeumannRegular_end {R E : Type u} [Ring R]
    [AddCommGroup E] [Module R E] [Module.Injective R E] (hE : Module.IsNonsingular R E) :
    Ring.IsVonNeumannRegular (Module.End R E) := by
  rw [Ring.isVonNeumannRegular_iff]; intro f
  obtain ⟨C, hkerC, hEnvC⟩ :=
    (LinearMap.ker f).subtype.exists_isInjectiveEnvelope_submodule
      (LinearMap.ker f).injective_subtype
  have hInjC : Module.Injective R C := hEnvC.moduleInjective
  have hEssKerC : TauCeti.IsEssential ((LinearMap.ker f).comap C.subtype) := by
    have hr := hEnvC.isEssential_range
    rwa [LinearMap.range_codRestrict, Submodule.range_subtype] at hr
  obtain ⟨πC, hπC⟩ := Module.Injective.out C.subtype C.injective_subtype LinearMap.id
  let K : Submodule R E := LinearMap.ker πC
  have hCK : C ⊓ K = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxC, hxK⟩ ↦
    congrArg Subtype.val ((hπC ⟨x, hxC⟩).symm.trans hxK)
  let πK : E →ₗ[R] K := (LinearMap.id - C.subtype.comp πC).codRestrict K fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_sub, hπC (πC x), LinearMap.id_apply, sub_self]
  have hπK_left (k : K) : πK (K.subtype k) = k := by
    ext; change k.1 - (πC k.1).1 = k.1
    rw [LinearMap.mem_ker.mp k.2, Submodule.coe_zero, sub_zero]
  have hInjK : Module.Injective R K := Module.Injective.of_leftInverse ‹_› K.subtype πK hπK_left
  let fK : K →ₗ[R] E := f.comp K.subtype
  have hfK_inj : Function.Injective fK := by
    rw [← LinearMap.ker_eq_bot]
    exact (Submodule.eq_bot_iff _).mpr fun k hk ↦
      Subtype.ext ((Submodule.eq_bot_iff _).mp hCK k.1 ⟨hkerC ⟨⟨k.1, hk⟩, rfl⟩, k.2⟩)
  obtain ⟨g₀, hg₀⟩ := hInjK.out fK hfK_inj LinearMap.id
  let g : Module.End R E := K.subtype.comp g₀
  refine ⟨g, (sub_eq_zero.mp (Module.IsNonsingular.eq_zero_of_isEssential_ker hE ?_)).symm⟩
  have hsup_le : LinearMap.ker f ⊔ K ≤ LinearMap.ker (f - f * g * f) := by
    refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [LinearMap.mem_ker] at hx ⊢
      rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_zero, map_zero,
        sub_zero]
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; symm
      change f (K.subtype (g₀ (fK ⟨x, hx⟩))) = f x
      rw [hg₀ ⟨x, hx⟩, LinearMap.id_apply]; rfl
  refine (TauCeti.isEssential_iff_forall_exists_smul.mpr fun w hw ↦ ?_).mono hsup_le
  let c : C := πC w; let k : K := πK w
  have hw_eq : w = c.1 + k.1 := by change w = (πC w).1 + (w - (πC w).1); abel
  by_cases hc0 : c = 0
  · refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul, hw_eq, hc0, Submodule.coe_zero, zero_add]; exact Submodule.mem_sup_right k.2
  · obtain ⟨r, hr_ker, hrc0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hEssKerC c hc0
    refine ⟨r, ?_, fun hrw0 ↦ hrc0 ?_⟩
    · rw [hw_eq, smul_add]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_comap.mp hr_ker))
        (Submodule.mem_sup_right (K.smul_mem r k.2))
    · rw [hw_eq, smul_add] at hrw0
      have hrc_bot : r • c.1 ∈ C ⊓ K :=
        ⟨C.smul_mem r c.2, eq_neg_of_add_eq_zero_left hrw0 ▸ K.neg_mem (K.smul_mem r k.2)⟩
      exact Subtype.ext ((Submodule.eq_bot_iff _).mp hCK _ hrc_bot)

/-- **Johnson's Theorem, Part (3a)**: over a left nonsingular ring `R`,
`Ring.MaximalLeftQuotient R` is von Neumann regular. -/
theorem Ring.isVonNeumannRegular_maximalLeftQuotient {R : Type u} [Ring R]
    (hns : Ring.IsLeftNonsingular R) :
    Ring.IsVonNeumannRegular (Ring.MaximalLeftQuotient R) := by
  let hi := isInjectiveEnvelope_envMap R
  have : Module.Injective R (Ring.MaximalLeftQuotient.envCarrier R) := hi.moduleInjective
  have : Ring.IsVonNeumannRegular (Module.End R (Ring.MaximalLeftQuotient.envCarrier R)) :=
    Module.IsNonsingular.isVonNeumannRegular_end (hi.isNonsingular_iff.mp hns)
  have hOp : Ring.IsVonNeumannRegular
      (Module.End R (Ring.MaximalLeftQuotient.envCarrier R))ᵐᵒᵖ := by
    rw [Ring.isVonNeumannRegular_iff]; intro a
    obtain ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self a.unop
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa [mul_assoc] using hx)⟩
  exact (Ring.MaximalLeftQuotient.equivEndOp hns hi).symm.isVonNeumannRegular_iff.mp hOp

/-- **Johnson's Theorem, Part (3b)**: over a left nonsingular ring `R`,
`Ring.MaximalLeftQuotient R` is left self-injective. -/
theorem Ring.isLeftSelfInjective_maximalLeftQuotient {R : Type u} [Ring R]
    (hns : Ring.IsLeftNonsingular R) :
    Ring.IsLeftSelfInjective (Ring.MaximalLeftQuotient R) := by
  apply Ring.IsLeftSelfInjective.of_baer; intro L φ
  have : Module.Injective R (Ring.MaximalLeftQuotient R) :=
    Ring.moduleInjective_maximalLeftQuotient hns
  let L_R : Submodule R (Ring.MaximalLeftQuotient R) := L.restrictScalars R
  let φ_R : L_R →ₗ[R] Ring.MaximalLeftQuotient R :=
    { toFun := fun x ↦ φ ⟨x.1, x.2⟩
      map_add' := fun x y ↦ φ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun r x ↦ φ.map_smul (Ring.toMaximalLeftQuotient R r) ⟨x.1, x.2⟩ }
  obtain ⟨h, hh⟩ := Module.Injective.out L_R.subtype L_R.injective_subtype φ_R
  refine ⟨LinearMap.mulRight (Ring.MaximalLeftQuotient R) (h 1), fun x hx ↦ ?_⟩
  exact (Ring.MaximalLeftQuotient.end_apply_eq_mul_one hns h x).symm.trans (hh ⟨x, hx⟩)
end JohnsonsTheoremStructure

/-! ### Gabriel's Theorem -/

section GabrielsTheorem

private lemma isLeftNonsingular_of_isVonNeumannRegular (R : Type*) [Ring R]
    [Ring.IsVonNeumannRegular R] :
    Ring.IsLeftNonsingular R := by
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff_forall_ne_zero]; intro x hx
  obtain ⟨y, hy⟩ := Ring.IsVonNeumannRegular.exists_mul_self x
  let f : R := x * y
  have hf_idem : f * f = f := by
    calc (x * y) * (x * y) = (x * y * x) * y := by simp only [mul_assoc]
      _ = x * y := by rw [hy]
  have hle : Ideal.torsionOf R R x ≤ Ideal.span ({1 - f} : Set R) := fun q hq ↦ by
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at hq
    have hqf : q * f = 0 := by
      rw [show q * f = (q * x) * y from (mul_assoc q x y).symm, hq, zero_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨q, by rw [mul_sub, mul_one, hqf, sub_zero]⟩
  have hinf : Ideal.span ({1 - f} : Set R) ⊓ Ideal.span ({f} : Set R) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun z ⟨hz1, hzf⟩ ↦ by
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hzf
      have hmul : u * (1 - f) * f = v * f * f := congrArg (· * f) hv.symm
      rw [mul_assoc u (1 - f) f, sub_mul, one_mul, hf_idem, sub_self, mul_zero,
        mul_assoc v f f, hf_idem, hv] at hmul
      exact hmul.symm
  have hf_bot := TauCeti.isEssential_iff.mp (hx.mono hle) _ hinf
  have hf0 : f = 0 := (Submodule.eq_bot_iff _).mp hf_bot f (Ideal.mem_span_singleton_self f)
  calc x = f * x := hy.symm
    _ = 0 := by rw [hf0, zero_mul]

/-- **Gabriel's Theorem**: Utumi's maximal left ring of quotients `Ring.MaximalLeftQuotient R` is
von Neumann regular if and only if `R` is left nonsingular. -/
theorem Ring.isVonNeumannRegular_maximalLeftQuotient_iff_isLeftNonsingular (R : Type u)
    [Ring R] :
    Ring.IsVonNeumannRegular (Ring.MaximalLeftQuotient R) ↔ Ring.IsLeftNonsingular R := by
  refine ⟨fun hVNR ↦ ?_, Ring.isVonNeumannRegular_maximalLeftQuotient⟩
  have hnsQ := isLeftNonsingular_of_isVonNeumannRegular (Ring.MaximalLeftQuotient R)
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff_forall_ne_zero]; intro a ha
  let j := Ring.toMaximalLeftQuotient R
  have hja_ess : TauCeti.IsEssential
      (Ideal.torsionOf (Ring.MaximalLeftQuotient R) (Ring.MaximalLeftQuotient R) (j a)) := by
    refine TauCeti.isEssential_iff_forall_exists_smul.mpr fun q hq ↦ ?_
    obtain ⟨r₁, ⟨b, hb⟩, hr₁q⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp
        (Ring.isEssential_range_toMaximalLeftQuotientLinearMap R) q hq
    rw [Ring.toMaximalLeftQuotientLinearMap_apply, Ring.MaximalLeftQuotient.smul_def] at hb
    have hb0 : b ≠ 0 := fun h0 ↦ hr₁q (by
      rw [Ring.MaximalLeftQuotient.smul_def, ← hb, h0, map_zero])
    obtain ⟨s, hsa, hsb0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp ha b hb0
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul, smul_eq_mul] at hsa
    rw [smul_eq_mul] at hsb0
    have huq : j (s * r₁) * q = j (s * b) := by
      rw [j.map_mul, mul_assoc, ← hb, ← j.map_mul]
    refine ⟨j (s * r₁), ?_, ?_⟩
    · rw [Ideal.mem_torsionOf_iff, smul_eq_mul, smul_eq_mul, huq, ← j.map_mul, hsa, map_zero]
    · rw [smul_eq_mul, huq]
      exact fun h0 ↦ hsb0 (Ring.toMaximalLeftQuotient_injective R (h0.trans j.map_zero.symm))
  have hja0 := (Module.isNonsingular_iff_forall_ne_zero.mp hnsQ) (j a) hja_ess
  exact Ring.toMaximalLeftQuotient_injective R (hja0.trans j.map_zero.symm)

end GabrielsTheorem

end PaperLib
