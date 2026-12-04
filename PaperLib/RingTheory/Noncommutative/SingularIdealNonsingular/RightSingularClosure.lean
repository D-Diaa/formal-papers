module

public import PaperLib.RingTheory.Noetherian.GoldieUniformDimension.GoldieUniformRank
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular

import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Singular Submodules, Right Singular Ideals, Johnson Nilpotency, and Essential Closure

This module develops Johnson and Sandomierski--Goldie's theory of singular submodules, nonsingular
modules, the two-sided right singular ideal `Z(R_R)`, Johnson's nilpotency theorem under right
annihilator ACC, and the Sandomierski--Goldie essential closure of submodules in nonsingular
modules. It extends `Module.singularSubmodule`, `Module.IsNonsingular`, and
`Ring.IsRightNonsingular`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `RingTheory.GoldieUniformSingular.singularSubmodule`,
  `RingTheory.GoldieUniformSingular.IsNonsingularModule`: singular submodule and nonsingular module
  predicates, functoriality (`map_singularSubmodule_le`), essential-quotient singularity
  (`singularSubmodule_quotient_of_isEssential`), and closure of nonsingular modules under
  submodules, arbitrary products, direct sums, and essential extensions.
- `RingTheory.GoldieUniformSingular.rightSingularIdeal`,
  `RingTheory.GoldieUniformSingular.IsRightNonsingularRing`: the two-sided right singular ideal
  `Z(R_R)` and right nonsingular rings.
- `RingTheory.GoldieUniformSingular.rightSingularIdeal_isNilpotent_of_hasRightAnnihilatorACC`:
  **Johnson's nilpotency theorem** -- if `R` satisfies ACC on right annihilators, then
  `rightSingularIdeal R` is nilpotent (`∃ n, (rightSingularIdeal R) ^ n = ⊥`).
- `rightSingularIdeal_eq_bot_of_isSemiprime_of_hasRightAnnihilatorACC`:
  every semiprime ring with ACC on right annihilators has `rightSingularIdeal R = ⊥` (hence is
  right nonsingular).
- `RingTheory.GoldieUniformSingular.essentialClosure`: **Sandomierski--Goldie essential closure**
  of a submodule `N ≤ M`, proving essentiality (`isEssentialSubmodule_le_essentialClosure`),
  idempotence (`essentialClosure_idem`), closedness (`isClosedSubmodule_essentialClosure`),
  quotient nonsingularity (`isClosedSubmodule_iff_isNonsingular_quotient`), intersection
  compatibility (`essentialClosure_inf`), and uniqueness of maximal essential extensions in
  nonsingular modules (`eq_essentialClosure_of_isEssential_of_isClosed`).

## References

- K. R. Goodearl, *Ring Theory: Nonsingular Rings and Modules*, Pure and Applied Mathematics 33,
  Marcel Dekker, 1976, Chapter 1.
- K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., Cambridge Univ. Press, 2004, Chapter 7.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Section 7.
-/

public section

namespace RingTheory.GoldieUniformSingular

/-! ### 1. Singular Submodules and Functoriality -/

section SingularSubmodule

variable {R : Type*} {M : Type*} {N : Type*}
variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The *singular submodule* `Z(M)` of an `R`-module `M`, consisting of all `m : M` whose
annihilator `Ideal.torsionOf R M m` is essential in `R`. For a right `R`-module `M`, instantiate
with `Rᵐᵒᵖ`. Transparent alias of `Module.singularSubmodule`. -/
public abbrev singularSubmodule := @Module.singularSubmodule

/-- An `R`-module `M` is *nonsingular* if `singularSubmodule R M = ⊥`. Transparent alias of
`Module.IsNonsingular`. -/
public abbrev IsNonsingularModule := @Module.IsNonsingular

/-- Definitional equality for `singularSubmodule`. -/
theorem singularSubmodule_def :
    (singularSubmodule R M : Set M) = {m : M | IsEssentialSubmodule (Ideal.torsionOf R M m)} :=
  Module.singularSubmodule_def R M

/-- Membership characterization for `singularSubmodule`. -/
theorem mem_singularSubmodule_iff {m : M} :
    m ∈ singularSubmodule R M ↔ IsEssentialSubmodule (Ideal.torsionOf R M m) :=
  Module.mem_singularSubmodule_iff

/-- Definitional equality for `IsNonsingularModule`. -/
theorem isNonsingularModule_def :
    IsNonsingularModule R M = (singularSubmodule R M = ⊥) :=
  Module.isNonsingular_def R M

/-- Equivalence characterization of `IsNonsingularModule`. -/
theorem isNonsingularModule_iff :
    IsNonsingularModule R M ↔ singularSubmodule R M = ⊥ :=
  Module.isNonsingular_iff R M

/-- Elementwise characterization of `IsNonsingularModule`. -/
theorem isNonsingularModule_iff_forall_eq_zero :
    IsNonsingularModule R M ↔ ∀ m : M, IsEssentialSubmodule (Ideal.torsionOf R M m) → m = 0 :=
  Module.isNonsingular_iff_forall_ne_zero

/-- Functoriality of singular submodules: every linear map `f : M →ₗ[R] N` satisfies
`f(Z(M)) ≤ Z(N)`. -/
theorem map_singularSubmodule_le (f : M →ₗ[R] N) :
    (singularSubmodule R M).map f ≤ singularSubmodule R N :=
  LinearMap.map_singularSubmodule_le f

/-- Elementwise functoriality: if `m ∈ Z(M)`, then `f m ∈ Z(N)`. -/
theorem map_mem_singularSubmodule (f : M →ₗ[R] N) {m : M} (hm : m ∈ singularSubmodule R M) :
    f m ∈ singularSubmodule R N :=
  map_singularSubmodule_le f ⟨m, hm, rfl⟩

/-- Preimage of the singular submodule under an injective linear map. -/
theorem comap_singularSubmodule_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    (singularSubmodule R N).comap f = singularSubmodule R M :=
  LinearMap.comap_singularSubmodule_of_injective hf

/-- Nonsingularity transfers backwards along injective linear maps. -/
theorem IsNonsingularModule.of_injective {f : M →ₗ[R] N} (hf : Function.Injective f)
    (hN : IsNonsingularModule R N) : IsNonsingularModule R M :=
  Module.IsNonsingular.of_injective hf hN

/-- Submodules of a nonsingular module are nonsingular. -/
theorem IsNonsingularModule.submodule (hM : IsNonsingularModule R M) (K : Submodule R M) :
    IsNonsingularModule R K :=
  Submodule.isNonsingular hM K

/-- Arbitrary products of nonsingular modules are nonsingular. -/
theorem isNonsingularModule_pi {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    (hP : ∀ i, IsNonsingularModule R (P i)) :
    IsNonsingularModule R (∀ i, P i) :=
  Module.isNonsingular_pi hP

/-- Arbitrary direct sums of nonsingular modules are nonsingular. -/
theorem isNonsingularModule_dfinsupp {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    (hP : ∀ i, IsNonsingularModule R (P i)) :
    IsNonsingularModule R (Π₀ i, P i) :=
  Module.isNonsingular_dfinsupp hP

/-- Nonsingularity is invariant under essential monomorphisms. -/
theorem isNonsingularModule_iff_of_injective_essential {f : M →ₗ[R] N}
    (hf : Function.Injective f) (hrange : IsEssentialSubmodule (LinearMap.range f)) :
    IsNonsingularModule R M ↔ IsNonsingularModule R N :=
  TauCeti.IsEssential.isNonsingular_iff_of_injective hf hrange

/-- A module is nonsingular if and only if any given essential submodule is nonsingular. -/
theorem isNonsingularModule_iff_of_isEssential {K : Submodule R M}
    (hK : IsEssentialSubmodule K) :
    IsNonsingularModule R K ↔ IsNonsingularModule R M := by
  have hrange : IsEssentialSubmodule (LinearMap.range K.subtype) := by
    simpa [Submodule.range_subtype] using hK
  exact isNonsingularModule_iff_of_injective_essential K.injective_subtype hrange

end SingularSubmodule

section EssentialQuotient

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma torsionOf_mkQ_eq_comap_toSpanSingleton (N : Submodule R M) (m : M) :
    Ideal.torsionOf R (M ⧸ N) (N.mkQ m) = N.comap (LinearMap.toSpanSingleton R M m) := by
  ext r
  simp only [Ideal.mem_torsionOf_iff, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- If `N ≤_e M`, then the quotient `M ⧸ N` is singular: `Z(M ⧸ N) = ⊤`. -/
theorem singularSubmodule_quotient_of_isEssential {N : Submodule R M}
    (hN : IsEssentialSubmodule N) :
    singularSubmodule R (M ⧸ N) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
  rw [mem_singularSubmodule_iff, torsionOf_mkQ_eq_comap_toSpanSingleton]
  exact hN.comap (LinearMap.toSpanSingleton R M m)

/-- In a nonsingular module `M`, a submodule `N` is essential if and only if `M ⧸ N` is
singular (`Z(M ⧸ N) = ⊤`). -/
theorem isEssentialSubmodule_iff_singularSubmodule_quotient_eq_top
    (hM : IsNonsingularModule R M) {N : Submodule R M} :
    IsEssentialSubmodule N ↔ singularSubmodule R (M ⧸ N) = ⊤ := by
  refine ⟨singularSubmodule_quotient_of_isEssential, fun htop ↦ ?_⟩
  rw [isEssentialSubmodule_iff]
  intro K hNK
  rw [Submodule.eq_bot_iff]
  intro x hxK
  have hx_sing : N.mkQ x ∈ singularSubmodule R (M ⧸ N) := htop ▸ trivial
  rw [mem_singularSubmodule_iff, torsionOf_mkQ_eq_comap_toSpanSingleton] at hx_sing
  have hle : N.comap (LinearMap.toSpanSingleton R M x) ≤ Ideal.torsionOf R M x := by
    intro r hr
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply] at hr
    rw [Ideal.mem_torsionOf_iff]
    have hmem : r • x ∈ N ⊓ K := ⟨hr, K.smul_mem r hxK⟩
    rw [hNK] at hmem
    exact hmem
  exact (isNonsingularModule_iff_forall_eq_zero.mp hM) x (hx_sing.mono hle)

end EssentialQuotient

/-! ### 2. Right Singular Ideal and Johnson's Nilpotency Theorem -/

section RightSingularIdeal

variable (R : Type*) [Ring R]

private def opMulLeft (a : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun y := a * y
  map_add' := mul_add a
  map_smul' c y := by
    change a * (c • y) = c • (a * y)
    simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

/-- The *right singular ideal* `Z(R_R)` of a ring `R`, consisting of all `x : R` whose right
annihilator `Ring.rightAnnihilator {x}` is an essential right ideal of `R`. -/
def rightSingularIdeal : Ideal R where
  carrier := {x : R | IsEssentialSubmodule (Ring.rightAnnihilator ({x} : Set R))}
  zero_mem' := by
    change IsEssentialSubmodule (Ring.rightAnnihilator ({(0 : R)} : Set R))
    rw [Ring.rightAnnihilator_singleton_zero]
    exact isEssentialSubmodule_top
  add_mem' {x y} hx hy := (hx.inf hy).mono fun z hz ↦ Ring.mem_rightAnnihilator.mpr fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs, add_mul,
      Ring.mem_rightAnnihilator.mp hz.1 x rfl, Ring.mem_rightAnnihilator.mp hz.2 y rfl, add_zero]
  smul_mem' r {x} hx := hx.mono fun z hz ↦ Ring.mem_rightAnnihilator.mpr fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs, smul_eq_mul, mul_assoc,
      Ring.mem_rightAnnihilator.mp hz x rfl, mul_zero]

/-- A ring `R` is *right nonsingular* if its right singular ideal vanishes, i.e., `R` is
nonsingular as a right `R`-module. Transparent alias of `Ring.IsRightNonsingular`. -/
public abbrev IsRightNonsingularRing := @Ring.IsRightNonsingular

/-- Definitional equality for `IsRightNonsingularRing`. -/
theorem isRightNonsingularRing_def :
    IsRightNonsingularRing R = IsNonsingularModule Rᵐᵒᵖ R :=
  Ring.isRightNonsingular_def R

/-- Equivalence characterization of `IsRightNonsingularRing`. -/
theorem isRightNonsingularRing_iff :
    IsRightNonsingularRing R ↔ IsNonsingularModule Rᵐᵒᵖ R :=
  Ring.isRightNonsingular_iff R

/-- Carrier equality for `rightSingularIdeal`. -/
theorem rightSingularIdeal_def :
    (rightSingularIdeal R : Set R) =
      {x : R | IsEssentialSubmodule (Ring.rightAnnihilator ({x} : Set R))} := by rfl

/-- Membership in `rightSingularIdeal R` holds iff `Ring.rightAnnihilator {x}` is an essential
right ideal of `R`. -/
@[simp]
theorem mem_rightSingularIdeal_iff {x : R} :
    x ∈ rightSingularIdeal R ↔ IsEssentialSubmodule (Ring.rightAnnihilator ({x} : Set R)) := by
  rfl

/-- `rightSingularIdeal R` is a two-sided ideal of `R`. -/
theorem rightSingularIdeal_isTwoSided : (rightSingularIdeal R).IsTwoSided where
  mul_mem_of_left {x} r hx := by
    rw [mem_rightSingularIdeal_iff] at hx ⊢
    have hcomap : (Ring.rightAnnihilator ({x} : Set R)).comap (opMulLeft R r) =
        Ring.rightAnnihilator ({x * r} : Set R) := by
      ext y
      rw [Submodule.mem_comap, Ring.mem_rightAnnihilator, Ring.mem_rightAnnihilator]
      simp [opMulLeft, mul_assoc]
    rw [← hcomap]
    exact hx.comap (opMulLeft R r)

/-- As a subset of `R`, `rightSingularIdeal R` coincides with `singularSubmodule Rᵐᵒᵖ R`. -/
theorem rightSingularIdeal_carrier_eq_singularSubmodule_op :
    (rightSingularIdeal R : Set R) = (singularSubmodule Rᵐᵒᵖ R : Set R) := by
  ext x
  simp only [SetLike.mem_coe, mem_rightSingularIdeal_iff]
  exact Module.mem_singularSubmodule_mulOpposite_self_iff.symm

/-- `R` is right nonsingular if and only if `rightSingularIdeal R = ⊥`. -/
theorem isRightNonsingularRing_iff_rightSingularIdeal_eq_bot :
    IsRightNonsingularRing R ↔ rightSingularIdeal R = ⊥ := by
  rw [isRightNonsingularRing_iff, isNonsingularModule_iff]
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : x ∈ singularSubmodule Rᵐᵒᵖ R := by
      have hset := rightSingularIdeal_carrier_eq_singularSubmodule_op R
      exact Set.ext_iff.mp hset x |>.mp hx
    rw [h] at hx'
    exact hx'
  · intro h
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : x ∈ rightSingularIdeal R := by
      have hset := rightSingularIdeal_carrier_eq_singularSubmodule_op R
      exact Set.ext_iff.mp hset x |>.mpr hx
    rw [h] at hx'
    exact hx'

/-- **Johnson's nilpotency theorem**: if `R` satisfies the ascending chain condition on right
annihilators (`HasRightAnnihilatorACC R`), then the right singular ideal `rightSingularIdeal R` is
nilpotent (`∃ n : ℕ, (rightSingularIdeal R) ^ n = ⊥`). -/
theorem rightSingularIdeal_isNilpotent_of_hasRightAnnihilatorACC
    (hacc : HasRightAnnihilatorACC R) :
    IsNilpotent (rightSingularIdeal R) := by
  have : (rightSingularIdeal R).IsTwoSided := rightSingularIdeal_isTwoSided R
  let Z : TwoSidedIdeal R := (rightSingularIdeal R).toTwoSided
  have hZ_mem : ∀ {x : R}, x ∈ Z ↔ x ∈ rightSingularIdeal R := fun {_} ↦ by simp [Z]
  let A : ℕ → {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} := fun k ↦
    ⟨Ring.rightAnnihilator ((Z ^ k : TwoSidedIdeal R) : Set R),
      ⟨((Z ^ k : TwoSidedIdeal R) : Set R), rfl⟩⟩
  have hA_mono : Monotone A := fun i j hij ↦
    Ring.rightAnnihilator_anti (TwoSidedIdeal.pow_anti hij)
  have hwf : WellFoundedGT {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} :=
    (hasRightAnnihilatorACC_iff R).mp hacc
  obtain ⟨m, hm⟩ := hwf.monotone_chain_condition ⟨A, hA_mono⟩
  have hAm_eq : (A m).1 = (A (m + 1)).1 := congrArg Subtype.val (hm (m + 1) (Nat.le_succ m))
  have hZpow : Z ^ (m + 1) = ⊥ := by
    by_contra hne
    have hex : ∃ x₀ ∈ Z, x₀ ∉ (A m).1 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [pow_succ, eq_bot_iff]
      intro w hw
      refine TwoSidedIdeal.mul_induction_on (p := fun z ↦ z ∈ (⊥ : TwoSidedIdeal R)) hw
        (fun y hy x hx ↦ Ring.mem_rightAnnihilator.mp (hall x hx) y hy)
        rfl
        (fun a b ha hb ↦ by change a + b = 0; rw [ha, hb, add_zero])
        (fun a ha ↦ by change -a = 0; rw [ha, neg_zero])
    let S : Set {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} :=
      {J | ∃ x ∈ Z, x ∉ (A m).1 ∧ J.1 = Ring.rightAnnihilator ({x} : Set R)}
    have hSne : S.Nonempty := by
      obtain ⟨x₀, hx₀Z, hx₀A⟩ := hex
      exact ⟨⟨Ring.rightAnnihilator ({x₀} : Set R), ⟨{x₀}, rfl⟩⟩, x₀, hx₀Z, hx₀A, rfl⟩
    obtain ⟨J, hJS, hJmax⟩ := hwf.has_min S hSne
    obtain ⟨x, hxZ, hxAm, hJeq⟩ := hJS
    have hx0 : x ≠ 0 := fun h0 ↦ hxAm (h0 ▸ (A m).1.zero_mem)
    have hbx_mem : ∀ b ∈ Z, b * x ∈ (A m).1 := by
      intro b hbZ
      by_contra hbxAm
      have hbxZ : b * x ∈ Z := Z.mul_mem_left b x hxZ
      have hle : Ring.rightAnnihilator ({x} : Set R) ≤ Ring.rightAnnihilator ({b * x} : Set R) := by
        intro r hr
        rw [Ring.mem_rightAnnihilator] at hr ⊢
        intro s hs
        rw [Set.mem_singleton_iff.mp hs, mul_assoc, hr x rfl, mul_zero]
      have hb_ess : IsEssentialSubmodule (Ring.rightAnnihilator ({b} : Set R)) :=
        (mem_rightSingularIdeal_iff R).mp (hZ_mem.mp hbZ)
      obtain ⟨c, hcx_mem, hcx_ne⟩ :=
        isEssentialSubmodule_iff_forall_exists_smul.mp hb_ess x hx0
      set r : R := MulOpposite.unop c
      have hxr_eq : c • x = x * r := MulOpposite.smul_eq_mul_unop c x
      have hxr_ne : x * r ≠ 0 := hxr_eq ▸ hcx_ne
      have hbxr : (b * x) * r = 0 := by
        rw [mul_assoc, ← hxr_eq]
        exact Ring.mem_rightAnnihilator.mp hcx_mem b rfl
      have hlt : J < ⟨Ring.rightAnnihilator ({b * x} : Set R), ⟨{b * x}, rfl⟩⟩ := by
        refine lt_of_le_of_ne (Subtype.mk_le_mk.mpr (hJeq ▸ hle)) ?_
        intro heq
        have hr_in : r ∈ J.1 := by
          rw [congrArg Subtype.val heq, Ring.mem_rightAnnihilator]
          intro s hs
          rw [Set.mem_singleton_iff.mp hs]
          exact hbxr
        rw [hJeq, Ring.mem_rightAnnihilator] at hr_in
        exact hxr_ne (hr_in x rfl)
      exact hJmax ⟨Ring.rightAnnihilator ({b * x} : Set R), ⟨{b * x}, rfl⟩⟩
        ⟨b * x, hbxZ, hbxAm, rfl⟩ hlt
    have hxAm1 : x ∈ (A (m + 1)).1 := by
      rw [Ring.mem_rightAnnihilator]
      intro w hw
      change w ∈ Z ^ (m + 1) at hw
      rw [pow_succ] at hw
      refine TwoSidedIdeal.mul_induction_on (p := fun z ↦ z * x = 0) hw
        (fun y hy b hb ↦ by rw [mul_assoc]; exact Ring.mem_rightAnnihilator.mp (hbx_mem b hb) y hy)
        (zero_mul x)
        (fun u v hu hv ↦ by rw [add_mul, hu, hv, add_zero])
        (fun u hu ↦ by rw [neg_mul, hu, neg_zero])
    exact hxAm (hAm_eq ▸ hxAm1)
  have hZ_asIdeal : Z.asIdeal = rightSingularIdeal R := by
    ext y; exact hZ_mem
  refine ⟨m + 1, ?_⟩
  rw [← hZ_asIdeal, ← TwoSidedIdeal.asIdeal_pow, hZpow]
  rfl

/-- In every right Noetherian ring `R`, the right singular ideal is nilpotent. -/
theorem rightSingularIdeal_isNilpotent_of_isNoetherian_op [IsNoetherian Rᵐᵒᵖ R] :
    IsNilpotent (rightSingularIdeal R) :=
  rightSingularIdeal_isNilpotent_of_hasRightAnnihilatorACC R
    hasRightAnnihilatorACC_of_isNoetherian_mulOpposite

/-- Every semiprime ring with ACC on right annihilators has vanishing right singular ideal. -/
theorem rightSingularIdeal_eq_bot_of_isSemiprime_of_hasRightAnnihilatorACC
    (hsp : IsSemiprimeRing R) (hacc : HasRightAnnihilatorACC R) :
    rightSingularIdeal R = ⊥ :=
  (isRightNonsingularRing_iff_rightSingularIdeal_eq_bot R).mp
    (hsp.isRightNonsingular_of_hasRightAnnihilatorACC hacc)

/-- Every semiprime ring with ACC on right annihilators is right nonsingular. -/
theorem isRightNonsingularRing_of_isSemiprime_of_hasRightAnnihilatorACC
    (hsp : IsSemiprimeRing R) (hacc : HasRightAnnihilatorACC R) :
    IsRightNonsingularRing R :=
  hsp.isRightNonsingular_of_hasRightAnnihilatorACC hacc

end RightSingularIdeal

/-! ### 3. Sandomierski--Goldie Essential Closure in Nonsingular Modules -/

section EssentialClosure

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The *Sandomierski--Goldie essential closure* of a submodule `N` of `M`, defined as the
preimage in `M` of the singular submodule of `M ⧸ N`. Equivalently, `m ∈ essentialClosure N` iff
`{r : R | r • m ∈ N}` is an essential left ideal of `R`. -/
def essentialClosure (N : Submodule R M) : Submodule R M :=
  (singularSubmodule R (M ⧸ N)).comap N.mkQ

/-- Definitional equality for `essentialClosure`. -/
theorem essentialClosure_def (N : Submodule R M) :
    essentialClosure N = (singularSubmodule R (M ⧸ N)).comap N.mkQ := by rfl

/-- Elementwise characterization of `essentialClosure`: `m ∈ essentialClosure N` iff the residual
ideal `{r : R | r • m ∈ N}` is essential in `R`. -/
theorem mem_essentialClosure_iff {N : Submodule R M} {m : M} :
    m ∈ essentialClosure N ↔ IsEssentialSubmodule (N.comap (LinearMap.toSpanSingleton R M m)) := by
  rw [essentialClosure_def, Submodule.mem_comap, mem_singularSubmodule_iff,
    torsionOf_mkQ_eq_comap_toSpanSingleton]

/-- Every submodule is contained in its essential closure. -/
theorem le_essentialClosure (N : Submodule R M) : N ≤ essentialClosure N := by
  intro x hx
  rw [mem_essentialClosure_iff]
  have htop : N.comap (LinearMap.toSpanSingleton R M x) = ⊤ := by
    ext r
    simp [N.smul_mem r hx]
  rw [htop]
  exact isEssentialSubmodule_top

/-- `essentialClosure` is monotone in the submodule lattice. -/
theorem essentialClosure_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    essentialClosure N₁ ≤ essentialClosure N₂ := by
  intro x hx
  rw [mem_essentialClosure_iff] at hx ⊢
  exact hx.mono fun r hr ↦ h hr

/-- The essential closure of `⊤` is `⊤`. -/
@[simp]
theorem essentialClosure_top : essentialClosure (⊤ : Submodule R M) = ⊤ :=
  top_unique (le_essentialClosure ⊤)

/-- The essential closure of an essential submodule is `⊤`. -/
theorem essentialClosure_eq_top_of_isEssential {N : Submodule R M}
    (hN : IsEssentialSubmodule N) : essentialClosure N = ⊤ := by
  rw [essentialClosure_def, singularSubmodule_quotient_of_isEssential hN]
  exact Submodule.comap_top N.mkQ

/-- `essentialClosure` commutes with binary intersections. -/
theorem essentialClosure_inf (N₁ N₂ : Submodule R M) :
    essentialClosure (N₁ ⊓ N₂) = essentialClosure N₁ ⊓ essentialClosure N₂ := by
  ext x
  simp only [Submodule.mem_inf, mem_essentialClosure_iff, Submodule.comap_inf,
    isEssentialSubmodule_inf_iff]

/-- Every submodule `E` in which `N` is essential is contained in `essentialClosure N`. -/
theorem le_essentialClosure_of_isEssential {N E : Submodule R M}
    (hess : IsEssentialSubmodule (N.comap E.subtype)) :
    E ≤ essentialClosure N := by
  intro x hxE
  rw [mem_essentialClosure_iff, isEssentialSubmodule_iff_forall_exists_smul]
  intro r hr0
  by_cases hrx : r • x = 0
  · refine ⟨1, ?_, by simpa using hr0⟩
    simp [hrx]
  · obtain ⟨s, hsrxN, hsrx0⟩ :=
      TauCeti.isEssential_comap_subtype_iff.mp hess (r • x) (E.smul_mem r hxE) hrx
    have hsr0 : s * r ≠ 0 := fun h ↦ hsrx0 (by rw [← mul_smul, h, zero_smul])
    refine ⟨s, ?_, by simpa [smul_eq_mul] using hsr0⟩
    simpa [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_smul] using hsrxN

/-- In a nonsingular module `M`, every submodule `N` is essential in its essential closure
`essentialClosure N`. -/
theorem isEssentialSubmodule_le_essentialClosure (hM : IsNonsingularModule R M)
    (N : Submodule R M) :
    IsEssentialSubmodule (N.comap (essentialClosure N).subtype) := by
  rw [isEssentialSubmodule_def, TauCeti.isEssential_comap_subtype_iff]
  intro x hxCl hx0
  have hcl := mem_essentialClosure_iff.mp hxCl
  by_contra hno
  push Not at hno
  have hle : N.comap (LinearMap.toSpanSingleton R M x) ≤ Ideal.torsionOf R M x := by
    intro r hr
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply] at hr
    rw [Ideal.mem_torsionOf_iff]
    exact hno r hr
  exact hx0 ((isNonsingularModule_iff_forall_eq_zero.mp hM) x (hcl.mono hle))

/-- In a nonsingular module `M`, `essentialClosure` is idempotent. -/
theorem essentialClosure_idem (hM : IsNonsingularModule R M) (N : Submodule R M) :
    essentialClosure (essentialClosure N) = essentialClosure N := by
  apply le_antisymm _ (le_essentialClosure _)
  have h1 := isEssentialSubmodule_le_essentialClosure hM N
  have h2 := isEssentialSubmodule_le_essentialClosure hM (essentialClosure N)
  exact le_essentialClosure_of_isEssential (isEssentialSubmodule_comap_trans h1 h2)

/-- In a nonsingular module `M`, `essentialClosure N` is essentially closed. -/
theorem isClosedSubmodule_essentialClosure (hM : IsNonsingularModule R M) (N : Submodule R M) :
    IsClosedSubmodule (essentialClosure N) := by
  rw [isClosedSubmodule_iff]
  intro L hLE hess
  apply le_antisymm hLE
  have hL := le_essentialClosure_of_isEssential hess
  rw [essentialClosure_idem hM N] at hL
  exact hL

/-- In a nonsingular module `M`, a submodule `N` is essentially closed if and only if
`essentialClosure N = N`. -/
theorem isClosedSubmodule_iff_essentialClosure_eq (hM : IsNonsingularModule R M)
    {N : Submodule R M} :
    IsClosedSubmodule N ↔ essentialClosure N = N := by
  constructor
  · intro hclosed
    exact (isClosedSubmodule_iff.mp hclosed (essentialClosure N) (le_essentialClosure N)
      (isEssentialSubmodule_le_essentialClosure hM N)).symm
  · intro heq
    rw [← heq]
    exact isClosedSubmodule_essentialClosure hM N

/-- In a nonsingular module `M`, a submodule `N` is essentially closed if and only if the quotient
`M ⧸ N` is nonsingular. -/
theorem isClosedSubmodule_iff_isNonsingular_quotient (hM : IsNonsingularModule R M)
    {N : Submodule R M} :
    IsClosedSubmodule N ↔ IsNonsingularModule R (M ⧸ N) := by
  rw [isClosedSubmodule_iff_essentialClosure_eq hM, isNonsingularModule_iff]
  constructor
  · intro heq
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N q
    have hm : m ∈ essentialClosure N := hq
    rw [heq] at hm
    exact (Submodule.Quotient.mk_eq_zero N).mpr hm
  · intro hbot
    rw [essentialClosure_def, hbot, Submodule.comap_bot, Submodule.ker_mkQ]

/-- **Uniqueness of maximal essential extensions in nonsingular modules**: if `M` is nonsingular
and `E` is an essentially closed submodule in which `N` is essential, then
`E = essentialClosure N`. -/
theorem eq_essentialClosure_of_isEssential_of_isClosed (hM : IsNonsingularModule R M)
    {N E : Submodule R M} (hNE : N ≤ E) (hess : IsEssentialSubmodule (N.comap E.subtype))
    (hclosed : IsClosedSubmodule E) :
    E = essentialClosure N := by
  have hE_le : E ≤ essentialClosure N := le_essentialClosure_of_isEssential hess
  have hE_ess : IsEssentialSubmodule (E.comap (essentialClosure N).subtype) :=
    (isEssentialSubmodule_le_essentialClosure hM N).mono fun _ hx ↦ hNE hx
  exact isClosedSubmodule_iff.mp hclosed (essentialClosure N) hE_le hE_ess

/-- In a nonsingular module `M`, `essentialClosure ⊥ = ⊥`. -/
theorem essentialClosure_bot (hM : IsNonsingularModule R M) :
    essentialClosure (⊥ : Submodule R M) = ⊥ :=
  (isClosedSubmodule_iff_essentialClosure_eq hM).mp isClosedSubmodule_bot

/-- In a nonsingular module `M`, `essentialClosure N = ⊤` if and only if `N` is essential. -/
theorem essentialClosure_eq_top_iff (hM : IsNonsingularModule R M) {N : Submodule R M} :
    essentialClosure N = ⊤ ↔ IsEssentialSubmodule N := by
  refine ⟨fun htop ↦ ?_, essentialClosure_eq_top_of_isEssential⟩
  have h1 := isEssentialSubmodule_le_essentialClosure hM N
  rw [htop] at h1
  rw [isEssentialSubmodule_iff_forall_exists_smul]
  intro x hx0
  exact TauCeti.isEssential_comap_subtype_iff.mp h1 x trivial hx0

end EssentialClosure

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- `ℤ` is right nonsingular with vanishing right singular ideal, and
`essentialClosure (2ℤ) = ⊤`. -/
theorem rightSingularIdeal_int_witness :
    IsRightNonsingularRing ℤ ∧
      rightSingularIdeal ℤ = ⊥ ∧
      essentialClosure (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) = ⊤ := by
  have hns : IsRightNonsingularRing ℤ := Ring.isRightNonsingular_int
  have hbot : rightSingularIdeal ℤ = ⊥ :=
    (isRightNonsingularRing_iff_rightSingularIdeal_eq_bot ℤ).mp hns
  have hcl : essentialClosure (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) = ⊤ :=
    essentialClosure_eq_top_of_isEssential isEssential_and_isUniform_twoZ.2.2.1
  exact ⟨hns, hbot, hcl⟩

/-- `ZMod 4` is not right nonsingular: its right singular ideal is `(2) ≠ ⊥` and is nilpotent of
index `2` (`(2)^2 = ⊥`). -/
theorem rightSingularIdeal_zmod_four_witness :
    ¬ IsRightNonsingularRing (ZMod 4) ∧
      rightSingularIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} ∧
      rightSingularIdeal (ZMod 4) ≠ ⊥ ∧
      (rightSingularIdeal (ZMod 4)) ^ 2 = ⊥ := by
  have hnot : ¬ IsRightNonsingularRing (ZMod 4) := Ring.not_isRightNonsingular_zmod_four
  have h2mem : (2 : ZMod 4) ∈ rightSingularIdeal (ZMod 4) := by
    rw [mem_rightSingularIdeal_iff, isEssentialSubmodule_iff_forall_exists_smul]
    intro x hx
    fin_cases x
    · exact (hx rfl).elim
    · refine ⟨MulOpposite.op (2 : ZMod 4), ?_, by decide⟩
      rw [Ring.mem_rightAnnihilator]; intro s hs
      rw [Set.mem_singleton_iff.mp hs]; decide
    · refine ⟨MulOpposite.op (1 : ZMod 4), ?_, by decide⟩
      rw [Ring.mem_rightAnnihilator]; intro s hs
      rw [Set.mem_singleton_iff.mp hs]; decide
    · refine ⟨MulOpposite.op (2 : ZMod 4), ?_, by decide⟩
      rw [Ring.mem_rightAnnihilator]; intro s hs
      rw [Set.mem_singleton_iff.mp hs]; decide
  have heq : rightSingularIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
    apply le_antisymm
    · intro x hx
      rw [mem_rightSingularIdeal_iff] at hx
      fin_cases x
      · exact Submodule.zero_mem _
      · exfalso
        have hx1 : IsEssentialSubmodule (Ring.rightAnnihilator ({(1 : ZMod 4)} : Set (ZMod 4))) :=
          hx
        rw [Ring.rightAnnihilator_singleton_one, isEssentialSubmodule_bot_iff] at hx1
        exact (by decide : (0 : ZMod 4) ≠ 1) (Subsingleton.elim 0 1)
      · exact Ideal.subset_span rfl
      · exfalso
        have hx3 : IsEssentialSubmodule (Ring.rightAnnihilator ({(3 : ZMod 4)} : Set (ZMod 4))) :=
          hx
        have hbot : Ring.rightAnnihilator ({(3 : ZMod 4)} : Set (ZMod 4)) = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro y hy
          have h3y : (3 : ZMod 4) * y = 0 := Ring.mem_rightAnnihilator.mp hy 3 rfl
          fin_cases y <;> first | rfl | exact absurd h3y (by decide)
        rw [hbot, isEssentialSubmodule_bot_iff] at hx3
        exact (by decide : (0 : ZMod 4) ≠ 1) (Subsingleton.elim 0 1)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact h2mem
  have hne : rightSingularIdeal (ZMod 4) ≠ ⊥ := fun h ↦
    hnot ((isRightNonsingularRing_iff_rightSingularIdeal_eq_bot (ZMod 4)).mpr h)
  have hsq : (rightSingularIdeal (ZMod 4)) ^ 2 = ⊥ := by
    rw [heq, pow_two, Ideal.span_singleton_mul_span_singleton]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, Ideal.span_singleton_zero]
  exact ⟨hnot, heq, hne, hsq⟩

/-- In the nonsingular `ℤ`-module `ℤ × ℤ`, `ℤ × {0}` is a proper nonzero essentially closed
submodule equal to its own essential closure. -/
theorem essentialClosure_int_prod_witness :
    let A : Submodule ℤ (ℤ × ℤ) := LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
    IsNonsingularModule ℤ (ℤ × ℤ) ∧ A ≠ ⊥ ∧ A ≠ ⊤ ∧ essentialClosure A = A := by
  intro A
  have hZ : IsNonsingularModule ℤ ℤ := Ring.isLeftNonsingular_int
  have hns : IsNonsingularModule ℤ (ℤ × ℤ) := by
    let e : (ℤ × ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun f ↦ by
          funext i; fin_cases i <;> simp
        map_add' := fun _ _ ↦ by funext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> rfl }
    exact (LinearEquiv.isNonsingular_iff e).mpr (isNonsingularModule_pi fun _ ↦ hZ)
  have hW := isComplement_and_isClosed_int_prod_witness
  exact ⟨hns, hW.1, hW.2.1, (isClosedSubmodule_iff_essentialClosure_eq hns).mp hW.2.2.2.1⟩

end Witnesses

end RingTheory.GoldieUniformSingular
