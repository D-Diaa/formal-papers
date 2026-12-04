module

public import PaperLib.Meta.Megatheorem
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv

import PaperLib.NumberTheory.ModularityLifting.IwasawaAlgebraBridges
import PaperLib.NumberTheory.ModularityLifting.RubinClassBound
import PaperLib.NumberTheory.ModularityLifting.StickelbergerHerbrand
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.NumberField.WorkedExamples.FifthCyclotomic.Invariants

/-!
# The Herbrand–Ribet Theorem and Cyclotomic Class-Group Eigenspaces

This module builds the canonical Galois action and $\omega_p^m$-eigenspace decomposition of the
$p$-torsion ideal class group $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ directly on Mathlib's
`CyclotomicField`, `ClassGroup`, `modularCyclotomicCharacter`, and `bernoulli`, together with
`TauCeti`'s `RingEquiv.classGroupEquiv` and `Iwasawa.isotypicProjector`, and proves the
Herbrand–Ribet theorem under standard Lean axioms:

1. **Under standard Lean axioms, cyclotomic class-group Galois action and eigenspace
   decomposition**:
   `Iwasawa.cyclotomicClassGroupAction`, `Iwasawa.cyclotomicClassGroupPTorsion`,
   `Iwasawa.cyclotomicClassGroupPTorsionRep`, `Iwasawa.cyclotomicFieldModPChar`,
   `Iwasawa.cyclotomicFieldModPCharPow`, `Iwasawa.cyclotomicClassGroupEigenspace`,
   `Iwasawa.cyclotomicIsotypicProjector`,
   `Iwasawa.cyclotomicClassGroupEigenspace_eq_range_isotypicProjector`, and
   `Iwasawa.dvd_classNumber_of_nontrivial_cyclotomicClassGroupEigenspace`.
2. **Base cases (under standard Lean axioms) and explicit Bernoulli arithmetic**:
   `Iwasawa.subsingleton_cyclotomicClassGroupEigenspace_five`,
   `Iwasawa.herbrand_ribet_base_five_two`, `Iwasawa.bernoulli_four_eq`,
   `Iwasawa.bernoulli_ten_eq`, `Iwasawa.bernoulli_twelve_eq`, and
   `Iwasawa.dvd_bernoulli_twelve_num_691`.
3. **Under standard Lean axioms, hypothesis-sharpness counterexamples**:
   `Iwasawa.not_herbrand_ribet_five_ten` (dropping $k \le p - 3$),
   `Iwasawa.not_herbrand_ribet_five_three` (dropping $\mathrm{Even}\ k$),
   `Iwasawa.five_dvd_bernoulli_four_den`, and
   `Iwasawa.one_lt_padicNorm_bernoulli_four_five` (von Staudt–Clausen pole at $k = p - 1$).
4. **The Herbrand–Ribet theorem and standard corollaries**:
   `Iwasawa.herbrand_ribet_iff` (Herbrand 1932; Ribet 1976, *Invent. Math.* 34, 151–162;
   Mazur–Wiles 1984, *Invent. Math.* 76, 179–330; Rubin 1990), together with its corollaries
   `Iwasawa.herbrand_theorem`, `Iwasawa.ribet_converse`,
   `Iwasawa.kummer_irregular_prime_dvd_classNumber`, `Iwasawa.herbrand_ribet_padicNorm_iff`,
   `Iwasawa.herbrand_ribet_isotypicProjector_iff`, and `Iwasawa.irregular_prime_691_classNumber`.

## Main declarations

- `Iwasawa.cyclotomicClassGroupAction`, `Iwasawa.cyclotomicClassGroupPTorsion`,
  `Iwasawa.cyclotomicClassGroupPTorsionRep`, `Iwasawa.cyclotomicFieldModPChar`,
  `Iwasawa.cyclotomicFieldModPCharPow`, `Iwasawa.cyclotomicClassGroupEigenspace`,
  `Iwasawa.cyclotomicIsotypicProjector`
- `Iwasawa.mem_cyclotomicClassGroupEigenspace_iff`,
  `Iwasawa.cyclotomicClassGroupEigenspace_eq_range_isotypicProjector`,
  `Iwasawa.dvd_classNumber_of_nontrivial_cyclotomicClassGroupEigenspace`
- `Iwasawa.subsingleton_cyclotomicClassGroupEigenspace_five`,
  `Iwasawa.herbrand_ribet_base_five_two`, `Iwasawa.bernoulli_twelve_eq`,
  `Iwasawa.dvd_bernoulli_twelve_num_691`
- `Iwasawa.not_herbrand_ribet_five_ten`, `Iwasawa.not_herbrand_ribet_five_three`,
  `Iwasawa.five_dvd_bernoulli_four_den`, `Iwasawa.one_lt_padicNorm_bernoulli_four_five`
- `Iwasawa.herbrand_ribet_iff`
- `Iwasawa.herbrand_theorem`, `Iwasawa.ribet_converse`,
  `Iwasawa.kummer_irregular_prime_dvd_classNumber`, `Iwasawa.herbrand_ribet_padicNorm_iff`,
  `Iwasawa.herbrand_ribet_isotypicProjector_iff`, `Iwasawa.irregular_prime_691_classNumber`

## References

- J. Herbrand, *Sur les classes des corps circulaires*, J. Math. Pures Appl. (9) 11 (1932),
  417–441.
- K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. 34 (1976), 151–162.
- B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*,
  Invent. Math. 76 (1984), 179–330.
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer GTM 83, Ch. 6.
-/

public section

namespace Iwasawa

/-! ### 1. standard Lean axioms Cyclotomic Class-Group Galois Action and Eigenspace
Decomposition -/

section CyclotomicEigenspace

/-- The canonical Galois action of $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ on the additive
ideal class group of $\mathbb{Q}(\zeta_p)$, induced via `RingEquiv.classGroupEquiv`. -/
noncomputable def cyclotomicClassGroupAction (p : ℕ) :
    (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) →*
      AddMonoid.End
        (Additive (ClassGroup (NumberField.RingOfIntegers (CyclotomicField p ℚ)))) where
  toFun σ := (RingEquiv.classGroupEquiv σ.toRingEquiv).toAdditive.toAddMonoidHom
  map_one' := by
    ext x
    change Additive.ofMul ((RingEquiv.refl _).classGroupEquiv (Additive.toMul x)) = x
    simp
  map_mul' σ τ := by
    ext x
    change Additive.ofMul
        (((τ.toRingEquiv.trans σ.toRingEquiv).classGroupEquiv) (Additive.toMul x)) =
      Additive.ofMul
        (σ.toRingEquiv.classGroupEquiv (τ.toRingEquiv.classGroupEquiv (Additive.toMul x)))
    simp

/-- Evaluation formula for `Iwasawa.cyclotomicClassGroupAction`. -/
@[simp] theorem cyclotomicClassGroupAction_apply (p : ℕ)
    (σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ)
    (x : Additive (ClassGroup (NumberField.RingOfIntegers (CyclotomicField p ℚ)))) :
    cyclotomicClassGroupAction p σ x =
      Additive.ofMul (RingEquiv.classGroupEquiv σ.toRingEquiv (Additive.toMul x)) := by
  rw [cyclotomicClassGroupAction]
  rfl

/-- The $p$-torsion subgroup $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ of the additive ideal class
group of $\mathbb{Q}(\zeta_p)$. -/
noncomputable abbrev cyclotomicClassGroupPTorsion (p : ℕ) :
    AddSubgroup (Additive (ClassGroup (NumberField.RingOfIntegers (CyclotomicField p ℚ)))) :=
  AddSubgroup.torsionBy
    (Additive (ClassGroup (NumberField.RingOfIntegers (CyclotomicField p ℚ)))) (p : ℤ)

/-- The canonical $\mathbb{F}_p$-vector space structure on $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$. -/
noncomputable instance instModuleZModCyclotomicClassGroupPTorsion (p : ℕ) [Fact p.Prime] :
    Module (ZMod p) (cyclotomicClassGroupPTorsion p) :=
  AddSubgroup.torsionBy.zmodModule

/-- The canonical mod-$p$ Galois representation of $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$
on the $\mathbb{F}_p$-vector space $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$. -/
noncomputable def cyclotomicClassGroupPTorsionRep (p : ℕ) [Fact p.Prime] :
    Representation (ZMod p) (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ)
      (cyclotomicClassGroupPTorsion p) where
  toFun σ :=
    { toFun := fun x ↦ ⟨cyclotomicClassGroupAction p σ x.1,
        AddSubgroup.torsionBy.nsmul_iff.mpr <| by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (cyclotomicClassGroupAction p σ) x.1 y.1)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul]
        exact Subtype.ext (map_nsmul (cyclotomicClassGroupAction p σ) c.val x.1) }
  map_one' := by
    ext x
    simp
  map_mul' σ τ := by
    ext x
    simp

/-- Underlying class-group action of `Iwasawa.cyclotomicClassGroupPTorsionRep`. -/
@[simp] theorem cyclotomicClassGroupPTorsionRep_apply_val (p : ℕ) [Fact p.Prime]
    (σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ)
    (x : cyclotomicClassGroupPTorsion p) :
    (cyclotomicClassGroupPTorsionRep p σ x :
        Additive (ClassGroup (NumberField.RingOfIntegers (CyclotomicField p ℚ)))) =
      cyclotomicClassGroupAction p σ x.1 := by
  rw [cyclotomicClassGroupPTorsionRep]
  rfl

/-- The $p$-th cyclotomic field $\mathbb{Q}(\zeta_p)$ contains exactly $p$ roots of unity of order
dividing $p$. -/
theorem natCard_rootsOfUnity_cyclotomicField (p : ℕ) [Fact p.Prime] :
    Nat.card (rootsOfUnity p (CyclotomicField p ℚ)) = p := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).card_rootsOfUnity

/-- The canonical mod-$p$ cyclotomic character
$\omega_p : \mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q}) \to (\mathbb{Z}/p\mathbb{Z})^\times$,
defined via `modularCyclotomicCharacter`. -/
noncomputable def cyclotomicFieldModPChar (p : ℕ) [Fact p.Prime] :
    (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) →* (ZMod p)ˣ :=
  (modularCyclotomicCharacter (CyclotomicField p ℚ) (natCard_rootsOfUnity_cyclotomicField p)).comp
    (MulSemiringAction.toRingAut (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ)
      (CyclotomicField p ℚ))

/-- Evaluation of `Iwasawa.cyclotomicFieldModPChar` via `modularCyclotomicCharacter`. -/
theorem cyclotomicFieldModPChar_def (p : ℕ) [Fact p.Prime]
    (σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) :
    cyclotomicFieldModPChar p σ =
      modularCyclotomicCharacter (CyclotomicField p ℚ)
        (natCard_rootsOfUnity_cyclotomicField p) σ.toRingEquiv := by
  rw [cyclotomicFieldModPChar]
  rfl

/-- The mod-$p$ cyclotomic character $\omega_p : \mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})
\xrightarrow{\sim} (\mathbb{Z}/p\mathbb{Z})^\times$ is bijective. -/
theorem cyclotomicFieldModPChar_bijective (p : ℕ) [hp : Fact p.Prime] :
    Function.Bijective (cyclotomicFieldModPChar p) := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.out.pos
  have heq : (cyclotomicFieldModPChar p : _ → (ZMod p)ˣ) =
      IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr := by
    funext σ
    rw [cyclotomicFieldModPChar_def, IsCyclotomicExtension.autEquivPow_apply,
      (IsCyclotomicExtension.zeta_spec p ℚ
        (CyclotomicField p ℚ)).autToPow_eq_modularCyclotomicCharacter p ℚ σ]
  rw [heq]
  exact (IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr).bijective

/-- The Galois group $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ has cardinality $p - 1$. -/
theorem natCard_gal_cyclotomicField (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) = p - 1 := by
  rw [Nat.card_congr (Equiv.ofBijective _ (cyclotomicFieldModPChar_bijective p)),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

/-- The order $\#\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q}) = p - 1$ is a unit in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem isUnit_natCard_gal_cyclotomicField (p : ℕ) [hp : Fact p.Prime] :
    IsUnit (Nat.card (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) : ZMod p) := by
  rw [natCard_gal_cyclotomicField, Nat.cast_sub hp.out.one_le, ZMod.natCast_self, Nat.cast_one,
    zero_sub]
  exact (isUnit_one (M := ZMod p)).neg

/-- The $m$-th power $\omega_p^m : \mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q}) \to
(\mathbb{Z}/p\mathbb{Z})^\times$ of the mod-$p$ cyclotomic character. -/
noncomputable def cyclotomicFieldModPCharPow (p : ℕ) [Fact p.Prime] (m : ℤ) :
    (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) →* (ZMod p)ˣ where
  toFun σ := cyclotomicFieldModPChar p σ ^ m
  map_one' := by simp
  map_mul' σ τ := by rw [map_mul, mul_zpow]

/-- Evaluation formula for `Iwasawa.cyclotomicFieldModPCharPow`. -/
@[simp] theorem cyclotomicFieldModPCharPow_apply (p : ℕ) [Fact p.Prime] (m : ℤ)
    (σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) :
    cyclotomicFieldModPCharPow p m σ = cyclotomicFieldModPChar p σ ^ m := by
  rw [cyclotomicFieldModPCharPow]
  rfl

/-- The $\omega_p^m$-eigenspace $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p](\omega_p^m)$ of the
$p$-torsion ideal class group of $\mathbb{Q}(\zeta_p)$. -/
noncomputable def cyclotomicClassGroupEigenspace (p : ℕ) [Fact p.Prime] (m : ℤ) :
    Submodule (ZMod p) (cyclotomicClassGroupPTorsion p) where
  carrier := {x | ∀ σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ,
    cyclotomicClassGroupPTorsionRep p σ x =
      ((cyclotomicFieldModPChar p σ ^ m : (ZMod p)ˣ) : ZMod p) • x}
  zero_mem' σ := by simp
  add_mem' {x y} hx hy σ := by rw [map_add, hx σ, hy σ, smul_add]
  smul_mem' c {x} hx σ := by rw [map_smul, hx σ, smul_comm]

/-- Membership characterization for `Iwasawa.cyclotomicClassGroupEigenspace`. -/
@[simp] theorem mem_cyclotomicClassGroupEigenspace_iff (p : ℕ) [Fact p.Prime] (m : ℤ)
    (x : cyclotomicClassGroupPTorsion p) :
    x ∈ cyclotomicClassGroupEigenspace p m ↔
      ∀ σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ,
        cyclotomicClassGroupPTorsionRep p σ x =
          ((cyclotomicFieldModPChar p σ ^ m : (ZMod p)ˣ) : ZMod p) • x := by
  rw [cyclotomicClassGroupEigenspace]
  rfl

section CyclotomicProjector

noncomputable section

/-- Local Galois distributive action on $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ for projector
construction. -/
local instance instDistribMulActionGalCyclotomicPTorsion (p : ℕ) [Fact p.Prime] :
    DistribMulAction (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ)
      (cyclotomicClassGroupPTorsion p) where
  smul σ x := cyclotomicClassGroupPTorsionRep p σ x
  one_smul x := by
    change cyclotomicClassGroupPTorsionRep p 1 x = x
    rw [map_one]
    rfl
  mul_smul σ τ x := by
    change cyclotomicClassGroupPTorsionRep p (σ * τ) x =
      cyclotomicClassGroupPTorsionRep p σ (cyclotomicClassGroupPTorsionRep p τ x)
    rw [map_mul]
    rfl
  smul_zero σ := map_zero _
  smul_add σ x y := map_add _ x y

/-- Commutativity of the Galois and $\mathbb{Z}/p\mathbb{Z}$-actions on
$\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$. -/
local instance instSMulCommClassGalCyclotomicPTorsion (p : ℕ) [Fact p.Prime] :
    SMulCommClass (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) (ZMod p)
      (cyclotomicClassGroupPTorsion p) :=
  ⟨fun σ c x ↦ map_smul (cyclotomicClassGroupPTorsionRep p σ) c x⟩

/-- Finiteness of $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ via the cyclotomic character. -/
local instance instFiniteGalCyclotomicField (p : ℕ) [Fact p.Prime] :
    Finite (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) :=
  Finite.of_equiv _ (Equiv.ofBijective _ (cyclotomicFieldModPChar_bijective p)).symm

/-- `Fintype` structure on $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ for projector sums. -/
local instance instFintypeGalCyclotomicField (p : ℕ) [Fact p.Prime] :
    Fintype (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) :=
  Fintype.ofFinite _

/-- The $\omega_p^m$-isotypic projector on $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$, defined via
`Iwasawa.isotypicProjector`. -/
def cyclotomicIsotypicProjector (p : ℕ) [Fact p.Prime] (m : ℤ) :
    cyclotomicClassGroupPTorsion p →ₗ[ZMod p] cyclotomicClassGroupPTorsion p :=
  isotypicProjector (isUnit_natCard_gal_cyclotomicField p) (cyclotomicFieldModPCharPow p m)

/-- **Idempotence of `Iwasawa.cyclotomicIsotypicProjector`**:
$e_{\omega_p^m}^2 = e_{\omega_p^m}$. -/
@[simp] theorem cyclotomicIsotypicProjector_comp_self (p : ℕ) [Fact p.Prime] (m : ℤ) :
    (cyclotomicIsotypicProjector p m).comp (cyclotomicIsotypicProjector p m) =
      cyclotomicIsotypicProjector p m :=
  isotypicProjector_comp_self (M := cyclotomicClassGroupPTorsion p)
    (isUnit_natCard_gal_cyclotomicField p) (cyclotomicFieldModPCharPow p m)

/-- **Isotypic range identification**: the $\omega_p^m$-eigenspace of
$\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ coincides with the image of `Iwasawa.isotypicProjector`
for $\omega_p^m$. -/
theorem cyclotomicClassGroupEigenspace_eq_range_isotypicProjector (p : ℕ) [Fact p.Prime] (m : ℤ) :
    cyclotomicClassGroupEigenspace p m = LinearMap.range (cyclotomicIsotypicProjector p m) := by
  ext x
  rw [mem_cyclotomicClassGroupEigenspace_iff, cyclotomicIsotypicProjector,
    mem_range_isotypicProjector_iff]
  rfl

end

end CyclotomicProjector

/-- Nontriviality of the $\omega_p^m$-eigenspace is equivalent to nonvanishing of the range of the
corresponding isotypic projector. -/
theorem nontrivial_cyclotomicClassGroupEigenspace_iff_range_ne_bot (p : ℕ) [Fact p.Prime] (m : ℤ) :
    Nontrivial (cyclotomicClassGroupEigenspace p m) ↔
      LinearMap.range (cyclotomicIsotypicProjector p m) ≠ ⊥ := by
  rw [← cyclotomicClassGroupEigenspace_eq_range_isotypicProjector,
    Submodule.nontrivial_iff_ne_bot]

/-- **Lagrange divisibility from an eigenspace.** If any $\omega_p^m$-eigenspace of
$\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ is nontrivial, then $p$ divides the class number of
$\mathbb{Q}(\zeta_p)$. -/
theorem dvd_classNumber_of_nontrivial_cyclotomicClassGroupEigenspace {p : ℕ} [hp : Fact p.Prime]
    {m : ℤ} (hnt : Nontrivial (cyclotomicClassGroupEigenspace p m)) :
    p ∣ NumberField.classNumber (CyclotomicField p ℚ) := by
  obtain ⟨⟨⟨x, hx_tors⟩, _⟩, hne⟩ := exists_ne (0 : cyclotomicClassGroupEigenspace p m)
  have hx0 : x ≠ 0 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
  let a : ClassGroup (NumberField.RingOfIntegers (CyclotomicField p ℚ)) := Additive.toMul x
  have ha1 : a ≠ 1 := fun h ↦ hx0 (Additive.toMul.injective h)
  have hap : a ^ p = 1 := by
    have hp0 : p • x = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hx_tors
    simpa [a] using congrArg Additive.toMul hp0
  have hord : orderOf a = p := orderOf_eq_prime hap ha1
  have hdvd : orderOf a ∣ NumberField.classNumber (CyclotomicField p ℚ) := orderOf_dvd_card (x := a)
  rwa [hord] at hdvd

end CyclotomicEigenspace

/-! ### 2. standard Lean axioms Explicit Bernoulli Values and Base Cases -/

section BaseCases

/-- Local primality witness for $5$, enabling the canonical `Field (ZMod 5)` instance in the
$p = 5$ Herbrand–Ribet base cases. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Explicit value $B_4 = -1/30$. -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3, bernoulli_four_eq, h5] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3, bernoulli_four_eq, h5, bernoulli_six_eq, h7] at h
  norm_num [Nat.choose] at h
  linarith

/-- Explicit value $B_{10} = 5/66$. -/
theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3, bernoulli_four_eq, h5, bernoulli_six_eq, h7, bernoulli_eight_eq, h9] at h
  norm_num [Nat.choose] at h
  linarith

/-- Explicit value $B_{12} = -691/2730$. -/
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3, bernoulli_four_eq, h5, bernoulli_six_eq, h7, bernoulli_eight_eq, h9,
    bernoulli_ten_eq, h11] at h
  norm_num [Nat.choose] at h
  linarith

/-- Under standard Lean axioms, irregular-numerator witness: $691 \mid \mathrm{num}(B_{12})$. -/
theorem dvd_bernoulli_twelve_num_691 : (691 : ℤ) ∣ (bernoulli 12).num := by
  rw [bernoulli_twelve_eq]
  norm_num

/-- **Base case (under standard Lean axioms) for $p = 5$**: every $\omega_5^m$-eigenspace of
$\mathrm{Cl}(\mathbb{Q}(\zeta_5))[5]$ is trivial, since $h(\mathbb{Q}(\zeta_5)) = 1$. -/
theorem subsingleton_cyclotomicClassGroupEigenspace_five (m : ℤ) :
    Subsingleton (cyclotomicClassGroupEigenspace 5 m) := by
  have _ : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  by_contra hnot
  have hdvd : 5 ∣ NumberField.classNumber (CyclotomicField 5 ℚ) :=
    dvd_classNumber_of_nontrivial_cyclotomicClassGroupEigenspace
      (not_subsingleton_iff_nontrivial.mp hnot)
  rw [TauCeti.NumberField.FifthCyclotomic.classNumber_eq_one (CyclotomicField 5 ℚ)] at hdvd
  omega

/-- **standard Lean axioms Herbrand–Ribet base case at $(p, k) = (5, 2)$**: $5 \nmid
\mathrm{num}(B_2)$ and
$\mathrm{Cl}(\mathbb{Q}(\zeta_5))[5](\omega_5^{1-2})$ is trivial, establishing both sides of the
Herbrand–Ribet equivalence unconditionally at $(5, 2)$. -/
theorem herbrand_ribet_base_five_two :
    ¬ ((5 : ℤ) ∣ (bernoulli 2).num) ∧
      Subsingleton (cyclotomicClassGroupEigenspace 5 (1 - (2 : ℤ))) := by
  refine ⟨?_, subsingleton_cyclotomicClassGroupEigenspace_five _⟩
  rw [bernoulli_two]
  norm_num

end BaseCases

/-! ### 3. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Local primality witness for $5$, enabling the canonical `Field (ZMod 5)` instance in the
$p = 5$ Herbrand–Ribet sharpness counterexamples. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Necessity of $k \le p - 3$**: at $(p, k) = (5, 10)$ ($k$ even, $k \ge 2$),
$5 \mid \mathrm{num}(B_{10}) = 5$, yet $\mathrm{Cl}(\mathbb{Q}(\zeta_5))[5](\omega_5^{1 - 10})$ is
trivial. -/
theorem not_herbrand_ribet_five_ten :
    Even (10 : ℕ) ∧ 2 ≤ (10 : ℕ) ∧ (5 : ℤ) ∣ (bernoulli 10).num ∧
      ¬ Nontrivial (cyclotomicClassGroupEigenspace 5 (1 - (10 : ℤ))) := by
  refine ⟨⟨5, rfl⟩, by omega, ?_,
    not_nontrivial_iff_subsingleton.mpr (subsingleton_cyclotomicClassGroupEigenspace_five _)⟩
  rw [bernoulli_ten_eq]
  norm_num

/-- **Necessity of $\mathrm{Even}\ k$**: at $(p, k) = (5, 3)$, $B_3 = 0$ so
$5 \mid \mathrm{num}(B_3)$, yet $\mathrm{Cl}(\mathbb{Q}(\zeta_5))[5](\omega_5^{1 - 3})$ is
trivial. -/
theorem not_herbrand_ribet_five_three :
    ¬ Even (3 : ℕ) ∧ (5 : ℤ) ∣ (bernoulli 3).num ∧
      ¬ Nontrivial (cyclotomicClassGroupEigenspace 5 (1 - (3 : ℤ))) := by
  refine ⟨by decide, ?_,
    not_nontrivial_iff_subsingleton.mpr (subsingleton_cyclotomicClassGroupEigenspace_five _)⟩
  rw [bernoulli_eq_zero_of_odd (by decide) (by omega)]
  norm_num

/-- **von Staudt–Clausen denominator pole at $k = p - 1$**: for $(p, k) = (5, 4)$,
$5 \mid \mathrm{den}(B_4) = 30$, showing that $B_{p-1}$ fails $p$-integrality. -/
theorem five_dvd_bernoulli_four_den : 5 ∣ (bernoulli 4).den := by
  rw [bernoulli_four_eq]
  norm_num

/-- **$5$-adic norm pole at $k = p - 1$**: $\|B_4\|_5 = 5 > 1$ in $\mathbb{Q}_5$. -/
theorem one_lt_padicNorm_bernoulli_four_five :
    1 < ‖(bernoulli 4 : ℚ_[5])‖ := by
  rw [bernoulli_four_eq]
  have hcast : ((-1 / 30 : ℚ) : ℚ_[5]) =
      -(1 : ℚ_[5]) / (((5 : ℕ) : ℚ_[5]) * ((6 : ℕ) : ℚ_[5])) := by
    push_cast
    ring
  have h6 : ‖((6 : ℕ) : ℚ_[5])‖ = 1 := by
    change ‖((6 : ℤ_[5]) : ℚ_[5])‖ = 1
    rw [show ‖((6 : ℤ_[5]) : ℚ_[5])‖ = ‖(6 : ℤ_[5])‖ from rfl]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, map_ofNat]
    decide
  rw [hcast, norm_div, norm_neg, norm_one, norm_mul, Padic.norm_p, h6, mul_one, one_div, inv_inv]
  norm_num

end SharpnessCounterexamples

/-! ### 4. Canonical Megatheorem Pillar: The Herbrand–Ribet Theorem -/

section HerbrandRibetPillar

private lemma cyclotomicFieldModPChar_eq_galEquivZMod {p : ℕ} [hp : Fact p.Prime]
    (σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    cyclotomicFieldModPChar p σ =
      IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ) σ := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [cyclotomicFieldModPChar_def,
    ← (IsCyclotomicExtension.zeta_spec p ℚ
      (CyclotomicField p ℚ)).autToPow_eq_modularCyclotomicCharacter p ℚ σ,
    (IsCyclotomicExtension.zeta_spec p ℚ
      (CyclotomicField p ℚ)).autToPow_eq_unitsMap_galEquivZMod dvd_rfl σ]
  exact Units.ext (by simp [ZMod.unitsMap, ZMod.castHom_self])

private lemma nontrivial_cyclotomicClassGroupEigenspace_iff_exists_mul {p : ℕ}
    [hp : Fact p.Prime] (m : ℤ) :
    Nontrivial (cyclotomicClassGroupEigenspace p m) ↔
      have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
        CyclotomicField.isCyclotomicExtension p ℚ
      ∃ x : ClassGroup (NumberField.RingOfIntegers (CyclotomicField p ℚ)),
        x ≠ 1 ∧ x ^ p = 1 ∧
        ∀ σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ,
          RingEquiv.classGroupEquiv σ.toRingEquiv x =
            x ^ ((IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ) σ ^ m :
              (ZMod p)ˣ) : ZMod p).val := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [nontrivial_iff_exists_ne 0]
  constructor
  · rintro ⟨⟨⟨a, ha_tors⟩, ha_eig⟩, ha_ne⟩
    refine ⟨Additive.toMul a, ?_, ?_, ?_⟩
    · intro h1
      apply ha_ne
      apply Subtype.ext
      apply Subtype.ext
      exact h1
    · have hp0 := AddSubgroup.torsionBy.nsmul_iff.mp ha_tors
      change Additive.ofMul (Additive.toMul a ^ p) = Additive.ofMul 1 at hp0
      exact Additive.ofMul.injective hp0
    · intro σ
      have hσ := (mem_cyclotomicClassGroupEigenspace_iff p m ⟨a, ha_tors⟩).mp ha_eig σ
      have hval := congrArg (fun z : cyclotomicClassGroupPTorsion p ↦ z.1) hσ
      rw [cyclotomicClassGroupPTorsionRep_apply_val, cyclotomicClassGroupAction_apply] at hval
      let c : ZMod p := ((cyclotomicFieldModPChar p σ ^ m : (ZMod p)ˣ) : ZMod p)
      have hsmul : (c • (⟨a, ha_tors⟩ : cyclotomicClassGroupPTorsion p)).1 = c.val • a := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        rw [Nat.cast_smul_eq_nsmul]
        rfl
      rw [hsmul] at hval
      have hval' :
          Additive.ofMul (RingEquiv.classGroupEquiv σ.toRingEquiv (Additive.toMul a)) =
            Additive.ofMul (Additive.toMul a ^ c.val) := hval
      have hmul := Additive.ofMul.injective hval'
      simpa [c, cyclotomicFieldModPChar_eq_galEquivZMod σ] using hmul
  · rintro ⟨x, hx1, hxp, heig⟩
    have hx_tors : Additive.ofMul x ∈ cyclotomicClassGroupPTorsion p := by
      rw [AddSubgroup.torsionBy.nsmul_iff]
      change Additive.ofMul (x ^ p) = Additive.ofMul 1
      rw [hxp]
    have hx_eig : (⟨Additive.ofMul x, hx_tors⟩ : cyclotomicClassGroupPTorsion p) ∈
        cyclotomicClassGroupEigenspace p m := by
      rw [mem_cyclotomicClassGroupEigenspace_iff]
      intro σ
      apply Subtype.ext
      rw [cyclotomicClassGroupPTorsionRep_apply_val, cyclotomicClassGroupAction_apply]
      let c : ZMod p := ((cyclotomicFieldModPChar p σ ^ m : (ZMod p)ˣ) : ZMod p)
      have hsmul : (c • (⟨Additive.ofMul x, hx_tors⟩ : cyclotomicClassGroupPTorsion p)).1 =
          c.val • Additive.ofMul x := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        rw [Nat.cast_smul_eq_nsmul]
        rfl
      rw [hsmul]
      change Additive.ofMul (RingEquiv.classGroupEquiv σ.toRingEquiv x) =
        Additive.ofMul (x ^ c.val)
      exact congrArg Additive.ofMul (by
        simpa [c, cyclotomicFieldModPChar_eq_galEquivZMod σ] using heig σ)
    refine ⟨⟨⟨Additive.ofMul x, hx_tors⟩, hx_eig⟩, ?_⟩
    intro h0
    apply hx1
    exact Additive.ofMul.injective (congrArg (fun z ↦ z.1.1) h0)

/-- **The Herbrand–Ribet Theorem** (Herbrand 1932; Ribet 1976, *Invent. Math.* 34, 151–162;
Mazur–Wiles 1984, *Invent. Math.* 76, 179–330).

For every prime $p \ge 5$ and every even integer $k$ with $2 \le k \le p - 3$, $p$ divides the
numerator of the $k$-th Bernoulli number $B_k$ if and only if the $\omega_p^{1 - k}$-eigenspace
of the $p$-torsion ideal class group $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ is nontrivial. -/
theorem herbrand_ribet_iff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3) :
    (p : ℤ) ∣ (bernoulli k).num ↔
      Nontrivial (cyclotomicClassGroupEigenspace p (1 - (k : ℤ))) := by
  rw [nontrivial_cyclotomicClassGroupEigenspace_iff_exists_mul]
  exact ⟨ribet_direction_classGroup hp hk_even hk_ge hk_le,
    herbrand_direction_classGroup hp hk_even hk_ge hk_le⟩

/-- **Herbrand's Theorem** (1932): if the $\omega_p^{1 - k}$-eigenspace of
$\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ is nontrivial (for prime $p \ge 5$ and even $k$ with
$2 \le k \le p - 3$), then $p$ divides the numerator of $B_k$. -/
theorem herbrand_theorem {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hnt : Nontrivial (cyclotomicClassGroupEigenspace p (1 - (k : ℤ)))) :
    (p : ℤ) ∣ (bernoulli k).num :=
  (herbrand_ribet_iff hp hk_even hk_ge hk_le).mpr hnt

/-- **Ribet's Converse** (1976): if $p$ divides the numerator of $B_k$ (for prime $p \ge 5$ and
even $k$ with $2 \le k \le p - 3$), then the $\omega_p^{1 - k}$-eigenspace of
$\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ is nontrivial. -/
theorem ribet_converse {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hdvd : (p : ℤ) ∣ (bernoulli k).num) :
    Nontrivial (cyclotomicClassGroupEigenspace p (1 - (k : ℤ))) :=
  (herbrand_ribet_iff hp hk_even hk_ge hk_le).mp hdvd

/-- **Kummer's Irregularity Criterion** (via Ribet's converse and Lagrange's theorem): if a prime
$p \ge 5$ divides the numerator of $B_k$ for some even $k$ with $2 \le k \le p - 3$, then $p$
divides the class number of $\mathbb{Q}(\zeta_p)$. -/
theorem kummer_irregular_prime_dvd_classNumber {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hdvd : (p : ℤ) ∣ (bernoulli k).num) :
    p ∣ NumberField.classNumber (CyclotomicField p ℚ) :=
  dvd_classNumber_of_nontrivial_cyclotomicClassGroupEigenspace
    (ribet_converse hp hk_even hk_ge hk_le hdvd)

/-- **$p$-adic norm form of the Herbrand–Ribet Theorem**: for prime $p \ge 5$ and even $k$ with
$2 \le k \le p - 3$, $\|B_k\|_p < 1$ in $\mathbb{Q}_p$ if and only if the
$\omega_p^{1 - k}$-eigenspace of $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ is nontrivial. -/
theorem herbrand_ribet_padicNorm_iff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3) :
    ‖(bernoulli k : ℚ_[p])‖ < 1 ↔
      Nontrivial (cyclotomicClassGroupEigenspace p (1 - (k : ℤ))) := by
  have hndvd : ¬ (p - 1) ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact (dvd_bernoulli_num_iff_padicNorm_lt_one hk_even hndvd).symm.trans
    (herbrand_ribet_iff hp hk_even hk_ge hk_le)

/-- **Isotypic-projector form of the Herbrand–Ribet Theorem**: for prime $p \ge 5$ and even $k$
with $2 \le k \le p - 3$, $p \mid \mathrm{num}(B_k)$ if and only if the range of the
$\omega_p^{1 - k}$-isotypic projector on $\mathrm{Cl}(\mathbb{Q}(\zeta_p))[p]$ is nonzero. -/
theorem herbrand_ribet_isotypicProjector_iff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3) :
    (p : ℤ) ∣ (bernoulli k).num ↔
      LinearMap.range (cyclotomicIsotypicProjector p (1 - (k : ℤ))) ≠ ⊥ :=
  (herbrand_ribet_iff hp hk_even hk_ge hk_le).trans
    (nontrivial_cyclotomicClassGroupEigenspace_iff_range_ne_bot p (1 - (k : ℤ)))

/-- **Irregularity of $p = 691$**: since $691 \mid \mathrm{num}(B_{12}) = -691$, $691$ divides the
class number of $\mathbb{Q}(\zeta_{691})$. -/
theorem irregular_prime_691_classNumber :
    691 ∣ NumberField.classNumber (CyclotomicField 691 ℚ) := by
  let _ : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  exact kummer_irregular_prime_dvd_classNumber (p := 691) (k := 12) (by omega) ⟨6, rfl⟩
    (by omega) (by omega) dvd_bernoulli_twelve_num_691

end HerbrandRibetPillar

end Iwasawa
