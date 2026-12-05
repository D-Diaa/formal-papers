/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal
public import PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.UnramifiedTateShafarevich
public import PaperLib.NumberTheory.NumberField.CMField

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Reducible $U(3)$ Eisenstein Congruences and Plus Shafarevich–Tate Modules

This module develops the $\mathbb{Z}_\ell$-module structure of conjugate-self-dual plus
Shafarevich–Tate groups $\Sha^1_+(\mathcal{O}_{E, S}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(-e))$
over CM number fields, Ramanujan-tempered $U(3)$ Hecke eigenvalue traces and congruence elements,
Chebotarev split-prime norm bounds, Bellaïche–Chenevier two-block GMA reducibility bounds into
`plusTateShafarevich`, and weight-zero sharpness counterexamples under standard Lean axioms.

## Main definitions

* `galDivisiblePadicH1`, `tateShafarevichPadicMod`, `cmConjGalH1`, `plusTateShafarevich`:
  $\mathbb{Z}_\ell$-module structure and complex-conjugation plus-eigenspace on $S$-ramified
  divisible Shafarevich–Tate cohomology.
* `IsTemperedU3HeckeEigenvalues`, `eisensteinCongruenceElt`, `trivialU3HeckeTrace`,
  `cyclotomicU3HeckeTrace`, `heckeTraceOfSplitCoeff`.

## Main results

* `eisensteinCongruenceElt_ne_zero`, `natAbs_norm_eisensteinCongruenceElt_le`,
  `exists_two_split_primes_gt_four`: archimedean nonvanishing, norm upper bound, and split test
  prime existence.
* `bellaiche_chenevier_u3_gma_reducibility_le_plusSha`: two-block GMA congruence-length bound by
  `2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)`.
* `padicInt_pow_length_le_natCard`, `length_plusTateShafarevich_ne_top`,
  `log_mul_length_plusTateShafarevich_le_log_card`: DVR length-to-cardinality bounds.
* `not_exists_bound_of_eisenstein_congruence_weight_zero`: weight-zero sharpness counterexample.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009), Theorem 1.5.7 & Chapter 9.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*,
  Annals of Mathematics Studies **123**, Princeton University Press (1990).
-/

public noncomputable section
open IsDedekindDomain NumberField Polynomial TauCeti
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open scoped BigOperators NumberField nonZeroDivisors Topology
namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal
/-! ### 1. Padic Tate–Shafarevich Modules and Conjugate-Self-Dual Plus-Eigenspace -/
section PlusTateShafarevich
private def galAut {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    Gal(AlgebraicClosure K/K) := g

private theorem padicTwistZSMulHom_equiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (z : ℤ_[ℓ]) (g : G)
    (m : DivisiblePadicTateTwist χ j) :
    ({ toFun := fun m ↦ ⟨z • m.val⟩, map_zero' := DivisiblePadicTateTwist.ext (smul_zero z),
       map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) } :
      DivisiblePadicTateTwist χ j →+ DivisiblePadicTateTwist χ j)
      ((ContinuousMonoidHom.id G g) • m) =
    g • ({ toFun := fun m ↦ ⟨z • m.val⟩,
           map_zero' := DivisiblePadicTateTwist.ext (smul_zero z),
           map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) } :
          DivisiblePadicTateTwist χ j →+ DivisiblePadicTateTwist χ j) m := by
  ext1
  change z • (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val) = ((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (z • m.val)
  rw [smul_smul, smul_smul, mul_comm]

private def h1ZSMulAct {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (z : ℤ_[ℓ]) :
    ContCohomology.H1 G (DivisiblePadicTateTwist χ j) →+
      ContCohomology.H1 G (DivisiblePadicTateTwist χ j) :=
  ContCohomology.explicitMap1 _ _ _ _ (ContinuousMonoidHom.id G)
    { toFun := fun m ↦ ⟨z • m.val⟩, map_zero' := DivisiblePadicTateTwist.ext (smul_zero z),
      map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
    continuous_of_discreteTopology (padicTwistZSMulHom_equiv χ j z)

private theorem h1ZSMul_laws {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) :
    (∀ x, h1ZSMulAct χ j 1 x = x) ∧
    (∀ z₁ z₂ x, h1ZSMulAct χ j (z₁ * z₂) x = h1ZSMulAct χ j z₁ (h1ZSMulAct χ j z₂ x)) ∧
    (∀ z₁ z₂ x, h1ZSMulAct χ j (z₁ + z₂) x = h1ZSMulAct χ j z₁ x + h1ZSMulAct χ j z₂ x) ∧
    (∀ x, h1ZSMulAct χ j 0 x = 0) := by
  let M := DivisiblePadicTateTwist χ j
  refine ⟨fun x ↦ ?_, fun z₁ z₂ x ↦ ?_, fun z₁ z₂ x ↦ ?_, fun x ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with | _ c =>
    unfold h1ZSMulAct
    rw [ContCohomology.explicitMap1_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    rw [ContCohomology.cocyclesMap1_apply]
    exact DivisiblePadicTateTwist.ext (one_smul ℤ_[ℓ] ((c : G → M) g).val)
  · induction x using QuotientAddGroup.induction_on with | _ c =>
    unfold h1ZSMulAct
    rw [ContCohomology.explicitMap1_mk, ContCohomology.explicitMap1_mk,
      ContCohomology.explicitMap1_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    rw [ContCohomology.cocyclesMap1_apply, ContCohomology.cocyclesMap1_apply,
      ContCohomology.cocyclesMap1_apply]
    exact DivisiblePadicTateTwist.ext (mul_smul z₁ z₂ ((c : G → M) g).val)
  · induction x using QuotientAddGroup.induction_on with | _ c =>
    unfold h1ZSMulAct
    rw [ContCohomology.explicitMap1_mk, ContCohomology.explicitMap1_mk,
      ContCohomology.explicitMap1_mk, ← QuotientAddGroup.mk_add]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    rw [ContCohomology.cocyclesMap1_apply]
    change (⟨(z₁ + z₂) • ((c : G → M) g).val⟩ : M) =
      ((ContCohomology.cocyclesMap1 G M G M (ContinuousMonoidHom.id G) _
        continuous_of_discreteTopology (padicTwistZSMulHom_equiv χ j z₁) c :
          ContCohomology.Z1 G M) : G → M) g +
      ((ContCohomology.cocyclesMap1 G M G M (ContinuousMonoidHom.id G) _
        continuous_of_discreteTopology (padicTwistZSMulHom_equiv χ j z₂) c :
          ContCohomology.Z1 G M) : G → M) g
    rw [ContCohomology.cocyclesMap1_apply, ContCohomology.cocyclesMap1_apply]
    exact DivisiblePadicTateTwist.ext (add_smul z₁ z₂ ((c : G → M) g).val)
  · induction x using QuotientAddGroup.induction_on with | _ c =>
    unfold h1ZSMulAct
    rw [ContCohomology.explicitMap1_mk, ContCohomology.H1pi_eq_zero_iff]
    have hzero : ((ContCohomology.cocyclesMap1 G M G M (ContinuousMonoidHom.id G) _
        continuous_of_discreteTopology (padicTwistZSMulHom_equiv χ j 0) c :
          ContCohomology.Z1 G M) : G → M) = 0 := funext fun g ↦ by
      rw [ContCohomology.cocyclesMap1_apply]
      exact DivisiblePadicTateTwist.ext (zero_smul ℤ_[ℓ] ((c : G → M) g).val)
    rw [hzero]
    exact (ContCohomology.B1 G M).zero_mem

private theorem exists_pow_nsmul_padicQuotientZ {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (y : PadicQuotientZ ℓ) : ∃ k : ℕ, (ℓ ^ k) • y = 0 := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖q‖ (by exact_mod_cast hℓ.out.one_lt : (1 : ℝ) < ℓ)
  have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos (by exact_mod_cast hℓ.out.pos) k
  have hnorm : ‖((ℓ ^ k : ℕ) : ℚ_[ℓ]) * q‖ ≤ 1 := by
    rw [norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
    exact (inv_mul_le_iff₀ hpow_pos).mpr (by linarith)
  let z₀ : ℤ_[ℓ] := Padic.lift (((ℓ ^ k : ℕ) : ℚ_[ℓ]) * q) hnorm
  refine ⟨k, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  refine ⟨z₀, ?_⟩
  change (z₀ : ℚ_[ℓ]) * 1 = (((ℓ ^ k : ℕ) : ℤ_[ℓ]) : ℚ_[ℓ]) * q
  simp [z₀]

private theorem exists_nsmul_eq_of_compact {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (z : ℤ_[ℓ])
    (x : ContCohomology.H1 G (DivisiblePadicTateTwist χ j)) :
    ∃ a : ℕ, h1ZSMulAct χ j z x = a • x := by
  let M := DivisiblePadicTateTwist χ j
  induction x using QuotientAddGroup.induction_on with | _ c =>
  obtain ⟨t, hsub⟩ := (isCompact_range (ContCohomology.mem_Z1_iff.mp c.2).1).elim_finite_subcover
    (fun y : M ↦ ({y} : Set M)) (fun _ ↦ isOpen_discrete _)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Set.mem_singleton y⟩)
  choose kOf hkOf using fun m : M ↦ exists_pow_nsmul_padicQuotientZ m.val
  let n : ℕ := t.sup kOf
  let a : ℕ := (z.toZModPow n).val
  have hmem_ker : z - (a : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast]
    change z.toZModPow n - ((z.toZModPow n).val : ZMod (ℓ ^ n)) = 0
    rw [ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem_ker
  obtain ⟨w, hw⟩ := hmem_ker
  have hz_eq : z = (a : ℤ_[ℓ]) + w * ((ℓ ^ n : ℕ) : ℤ_[ℓ]) := by
    rw [Nat.cast_pow]
    linear_combination hw
  refine ⟨a, ?_⟩
  unfold h1ZSMulAct
  rw [ContCohomology.explicitMap1_mk, ← QuotientAddGroup.mk_nsmul]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
  rw [ContCohomology.cocyclesMap1_apply]
  have hg_in := hsub (Set.mem_range_self g)
  rw [Set.mem_iUnion₂] at hg_in
  obtain ⟨y, hyt, hy_eq⟩ := hg_in
  have hg_mem : (c : G → M) g ∈ t := (Set.mem_singleton_iff.mp hy_eq) ▸ hyt
  have hk_le : kOf ((c : G → M) g) ≤ n := Finset.le_sup (f := kOf) hg_mem
  have hkill : ((ℓ ^ n : ℕ) : ℤ_[ℓ]) • ((c : G → M) g).val = 0 := by
    rw [Nat.cast_smul_eq_nsmul, show n = (n - kOf ((c : G → M) g)) + kOf ((c : G → M) g) by omega,
      pow_add, mul_smul, hkOf ((c : G → M) g), smul_zero]
  have hnsmul_val : (((a • c : ContCohomology.Z1 G M) : G → M) g).val =
      a • ((c : G → M) g).val :=
    map_nsmul (⟨⟨DivisiblePadicTateTwist.val, rfl⟩, fun _ _ ↦ rfl⟩ :
      M →+ PadicQuotientZ ℓ) a ((c : G → M) g)
  apply DivisiblePadicTateTwist.ext
  change z • ((c : G → M) g).val = (((a • c : ContCohomology.Z1 G M) : G → M) g).val
  rw [hnsmul_val, hz_eq, add_smul, mul_smul, hkill, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]

/-- Global degree-$1$ continuous Galois cohomology of the divisible Tate twist. -/
@[expose]
def galDivisiblePadicH1 (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] (j : ℤ) : Type _ :=
  ContCohomology.H1 (Field.absoluteGaloisGroup E)
    (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) j)

/-- Additive commutative group instance on `galDivisiblePadicH1`. -/
instance instAddCommGroupGalDivisiblePadicH1 (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    (j : ℤ) : AddCommGroup (galDivisiblePadicH1 ℓ E j) :=
  inferInstanceAs (AddCommGroup (ContCohomology.H1 (Field.absoluteGaloisGroup E)
    (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) j)))

/-- Canonical $\mathbb{Z}_\ell$-module instance on `galDivisiblePadicH1`. -/
instance instModuleGalDivisiblePadicH1 (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    (j : ℤ) : Module ℤ_[ℓ] (galDivisiblePadicH1 ℓ E j) where
  smul z x := ContCohomology.explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _)
    { toFun := fun m ↦ ⟨z • m.val⟩, map_zero' := DivisiblePadicTateTwist.ext (smul_zero z),
      map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
    continuous_of_discreteTopology (by exact padicTwistZSMulHom_equiv _ j z) x
  one_smul x := by exact (h1ZSMul_laws (continuousLocalCyclotomicCharacter ℓ E) j).1 x
  mul_smul z₁ z₂ x := by exact (h1ZSMul_laws (continuousLocalCyclotomicCharacter ℓ E) j).2.1 z₁ z₂ x
  smul_zero z := by exact (h1ZSMulAct (continuousLocalCyclotomicCharacter ℓ E) j z).map_zero
  smul_add z x y := by exact (h1ZSMulAct (continuousLocalCyclotomicCharacter ℓ E) j z).map_add x y
  add_smul z₁ z₂ x := by
    exact (h1ZSMul_laws (continuousLocalCyclotomicCharacter ℓ E) j).2.2.1 z₁ z₂ x
  zero_smul x := by exact (h1ZSMul_laws (continuousLocalCyclotomicCharacter ℓ E) j).2.2.2 x

/-- Locally trivial Shafarevich–Tate $\mathbb{Z}_\ell$-module carrier. -/
@[expose]
def tateShafarevichPadicMod (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) : Type _ :=
  ↥(unramifiedOutsideTateShafarevich ℓ E S hSℓ j)

/-- Additive commutative group instance on `tateShafarevichPadicMod`. -/
instance instAddCommGroupTateShafarevichPadicMod (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    AddCommGroup (tateShafarevichPadicMod ℓ E S hSℓ j) :=
  inferInstanceAs (AddCommGroup ↥(unramifiedOutsideTateShafarevich ℓ E S hSℓ j))

/-- Canonical $\mathbb{Z}_\ell$-module instance on `tateShafarevichPadicMod`. -/
instance instModuleTateShafarevichPadicMod (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    Module ℤ_[ℓ] (tateShafarevichPadicMod ℓ E S hSℓ j) where
  smul z x := ⟨ContCohomology.explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _)
    { toFun := fun m ↦ ⟨z • m.val⟩, map_zero' := DivisiblePadicTateTwist.ext (smul_zero z),
      map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
    continuous_of_discreteTopology (by exact padicTwistZSMulHom_equiv _ j z) x.1, by
      obtain ⟨a, ha⟩ := exists_nsmul_eq_of_compact
        (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j z x.1
      unfold h1ZSMulAct at ha
      rw [ha]
      exact (unramifiedOutsideTateShafarevich ℓ E S hSℓ j).nsmul_mem x.2 a⟩
  one_smul x := by exact Subtype.ext ((h1ZSMul_laws _ j).1 x.1)
  mul_smul z₁ z₂ x := by exact Subtype.ext ((h1ZSMul_laws _ j).2.1 z₁ z₂ x.1)
  smul_zero z := by exact Subtype.ext (h1ZSMulAct _ j z).map_zero
  smul_add z x y := by exact Subtype.ext ((h1ZSMulAct _ j z).map_add x.1 y.1)
  add_smul z₁ z₂ x := by exact Subtype.ext ((h1ZSMul_laws _ j).2.2.1 z₁ z₂ x.1)
  zero_smul x := by exact Subtype.ext ((h1ZSMul_laws _ j).2.2.2 x.1)

/-- Additive equivalence identifying `tateShafarevichPadicMod` with its subgroup carrier. -/
def tateShafarevichPadicModAddEquiv (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    tateShafarevichPadicMod ℓ E S hSℓ j ≃+
      ↥(unramifiedOutsideTateShafarevich ℓ E S hSℓ j) := AddEquiv.refl _

private def inflationCoeffHom {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j →+
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) j where
  toFun x := ⟨x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem inflationCoeffHom_smul {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ)
    (g : Field.absoluteGaloisGroup E)
    (x : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j) :
    inflationCoeffHom hSℓ j (unramifiedOutsideMk E S g • x) =
      g • inflationCoeffHom hSℓ j x := by
  ext1
  change ((unramifiedOutsideCyclotomicChar ℓ E S hSℓ
      (unramifiedOutsideMk E S g) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
    ((continuousLocalCyclotomicCharacter ℓ E g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
  rw [unramifiedOutsideCyclotomicChar_mk, continuousLocalCyclotomicCharacter_apply]

/-- The $\mathbb{Z}_\ell$-linear Galois cohomology inflation homomorphism. -/
def galInflationLinearMap (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    tateShafarevichPadicMod ℓ E S hSℓ j →ₗ[ℤ_[ℓ]] galDivisiblePadicH1 ℓ E j where
  toFun x := ContCohomology.explicitMap1 _ _ _ _ (unramifiedOutsideMk E S)
    (inflationCoeffHom hSℓ j) continuous_of_discreteTopology (inflationCoeffHom_smul hSℓ j) x.1
  map_add' x y := by
    exact (ContCohomology.explicitMap1 _ _ _ _ (unramifiedOutsideMk E S)
      (inflationCoeffHom hSℓ j) continuous_of_discreteTopology
      (inflationCoeffHom_smul hSℓ j)).map_add x.1 y.1
  map_smul' z x := by
    let GS := unramifiedOutsideGaloisGroup E S
    let MS := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j
    let ME := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) j
    exact ContCohomology.explicitMap1_explicitMap1_of_comp_eq GS MS GS MS (ContinuousMonoidHom.id _)
      { toFun := fun m ↦ ⟨z • m.val⟩,
        map_zero' := DivisiblePadicTateTwist.ext (smul_zero z),
        map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
      continuous_of_discreteTopology
      (padicTwistZSMulHom_equiv (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j z)
      (Field.absoluteGaloisGroup E) ME (unramifiedOutsideMk E S) (inflationCoeffHom hSℓ j)
      continuous_of_discreteTopology (inflationCoeffHom_smul hSℓ j)
      (unramifiedOutsideMk E S) (inflationCoeffHom hSℓ j)
      continuous_of_discreteTopology (inflationCoeffHom_smul hSℓ j) (ContinuousMonoidHom.id _)
      { toFun := fun m ↦ ⟨z • m.val⟩,
        map_zero' := DivisiblePadicTateTwist.ext (smul_zero z),
        map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
      continuous_of_discreteTopology
      (padicTwistZSMulHom_equiv (continuousLocalCyclotomicCharacter ℓ E) j z) rfl rfl x.1

/-- Injectivity of `galInflationLinearMap`. -/
theorem galInflationLinearMap_injective (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    Function.Injective (galInflationLinearMap ℓ E S hSℓ j) := by
  let GS := unramifiedOutsideGaloisGroup E S
  let MS := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hker
  apply Subtype.ext
  change x = 0
  induction x using QuotientAddGroup.induction_on with | _ c =>
  have hzero : ContCohomology.explicitMap1 _ _ _ _ (unramifiedOutsideMk E S)
      (inflationCoeffHom hSℓ j) continuous_of_discreteTopology
      (inflationCoeffHom_smul hSℓ j) (c : ContCohomology.H1 GS MS) = 0 := hker
  rw [ContCohomology.explicitMap1_mk, ContCohomology.H1pi_eq_zero_iff,
    ContCohomology.mem_B1_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff]
  refine ⟨⟨m.val⟩, fun gBar ↦ ?_⟩
  obtain ⟨g, rfl⟩ := surjective_unramifiedOutsideMk E S gBar
  apply DivisiblePadicTateTwist.ext
  change ((unramifiedOutsideCyclotomicChar ℓ E S hSℓ
      (unramifiedOutsideMk E S g) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val =
    ((c : GS → MS) (unramifiedOutsideMk E S g)).val
  rw [unramifiedOutsideCyclotomicChar_mk, ← continuousLocalCyclotomicCharacter_apply]
  have hmg := congrArg DivisiblePadicTateTwist.val (hm g)
  rw [ContCohomology.cocyclesMap1_apply] at hmg
  exact hmg

private theorem normal_rat_algebraicClosure (E : Type*) [Field E] [NumberField E] :
    Normal ℚ (AlgebraicClosure E) := by
  have _ : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure E) := Algebra.IsAlgebraic.trans ℚ E _
  exact { splits' := fun _ ↦ IsAlgClosed.splits _ }

private def cmArchimedeanHom (E : Type*) [Field E] [NumberField E] :
    AlgebraicClosure E →ₐ[ℚ] ℂ :=
  (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := E) (E := AlgebraicClosure E) (M := ℂ)
    (Classical.arbitrary (E →+* ℂ)).toRatAlgHom).choose

private theorem cmArchimedeanHom_algebraMap (E : Type*) [Field E] [NumberField E] (a : E) :
    cmArchimedeanHom E (algebraMap E (AlgebraicClosure E) a) =
      (Classical.arbitrary (E →+* ℂ)) a := by
  have h := (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := E) (E := AlgebraicClosure E) (M := ℂ)
    (Classical.arbitrary (E →+* ℂ)).toRatAlgHom).choose_spec
  exact DFunLike.congr_fun h a

private theorem exists_cmArchimedeanHom_eq_star (E : Type*) [Field E] [NumberField E]
    (x : AlgebraicClosure E) :
    ∃ y : AlgebraicClosure E, cmArchimedeanHom E y = star (cmArchimedeanHom E x) := by
  have _ : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure E) := Algebra.IsAlgebraic.trans ℚ E _
  let ψ := cmArchimedeanHom E
  let F : IntermediateField ℚ ℂ := ψ.fieldRange
  let eF : AlgebraicClosure E ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField ψ
  have _ : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p _ hp ↦ by
    have hdeg : (p.map eF.symm.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective eF.symm.injective]
      exact (Polynomial.degree_pos_of_irreducible hp).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map eF.symm.toRingHom) hdeg
    have hev : eF.toRingEquiv.toRingHom (Polynomial.eval z (p.map eF.symm.toRingHom)) = 0 := by
      rw [Polynomial.IsRoot.def.mp hz, map_zero]
    have hcomp : eF.toRingEquiv.toRingHom.comp eF.symm.toRingEquiv.toRingHom = RingHom.id F :=
      RingHom.ext eF.apply_symm_apply
    exact ⟨eF z, by rwa [Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, Polynomial.eval₂_id]
      at hev⟩
  let conjQ : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hintF : IsIntegral F (star (ψ x)) := IsIntegral.tower_top <|
    (show star (ψ x) = (conjQ.comp ψ) x from rfl) ▸
      IsIntegral.map (conjQ.comp ψ) (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  let L : IntermediateField F ℂ := IntermediateField.adjoin F {star (ψ x)}
  have _ : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hintF
  have _ : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  have hL_bot : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
  have hmem_bot : star (ψ x) ∈ (⊥ : IntermediateField F ℂ) := by
    rw [← hL_bot]
    exact IntermediateField.mem_adjoin_simple_self F (star (ψ x))
  rcases IntermediateField.mem_bot.mp hmem_bot with ⟨u, hu⟩
  exact ⟨eF.symm u, (congrArg Subtype.val (eF.apply_symm_apply u)).trans hu⟩

private def cmGalLift (E : Type*) [Field E] [NumberField E] :
    Gal(AlgebraicClosure E/ℚ) :=
  let f := fun x ↦ (exists_cmArchimedeanHom_eq_star E x).choose
  have hf : ∀ x, cmArchimedeanHom E (f x) = star (cmArchimedeanHom E x) :=
    fun x ↦ (exists_cmArchimedeanHom_eq_star E x).choose_spec
  have hinj : Function.Injective (cmArchimedeanHom E) := (cmArchimedeanHom E).injective
  have hinv : Function.Involutive f := fun x ↦ hinj (by rw [hf, hf, star_star])
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
    map_mul' := fun x y ↦ hinj (by rw [hf, map_mul, star_mul, mul_comm, map_mul, hf, hf])
    map_add' := fun x y ↦ hinj (by rw [hf, map_add, star_add, map_add, hf, hf])
    commutes' := fun q ↦ hinj (by
      rw [hf, AlgHom.commutes]
      change (starRingEnd ℂ) (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q
      rw [eq_ratCast, map_ratCast]) }

private theorem cmArchimedeanHom_cmGalLift (E : Type*) [Field E] [NumberField E]
    (x : AlgebraicClosure E) :
    cmArchimedeanHom E (cmGalLift E x) = star (cmArchimedeanHom E x) :=
  (exists_cmArchimedeanHom_eq_star E x).choose_spec

private theorem cmGalLift_algebraMap (E : Type*) [Field E] [NumberField E] [IsCMField E] (a : E) :
    cmGalLift E (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (IsCMField.complexConj E a) := by
  apply (cmArchimedeanHom E).injective
  change cmArchimedeanHom E (cmGalLift E (algebraMap E (AlgebraicClosure E) a)) =
    cmArchimedeanHom E (algebraMap E (AlgebraicClosure E) (IsCMField.complexConj E a))
  rw [cmArchimedeanHom_cmGalLift, cmArchimedeanHom_algebraMap, cmArchimedeanHom_algebraMap,
    RCLike.star_def, IsCMField.complexEmbedding_complexConj]

private theorem cmGalLift_symm_algebraMap (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (a : E) :
    (cmGalLift E).symm (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (IsCMField.complexConj E a) :=
  cmGalLift_algebraMap E a

private theorem cyclotomicCharacter_cmGalLift (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    [NumberField E] :
    cyclotomicCharacter (AlgebraicClosure E) ℓ (cmGalLift E).toRingEquiv = -1 := by
  refine TauCeti.cyclotomicCharacter_eq_neg_one ℓ fun n t ht ↦ ?_
  have hln : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  have hnorm_pow : ‖cmArchimedeanHom E t‖ ^ ℓ ^ n = 1 := by
    rw [← norm_pow, ← map_pow, ht, map_one, norm_one]
  have hnorm1 : ‖cmArchimedeanHom E t‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hln.ne').mp hnorm_pow
  apply (cmArchimedeanHom E).injective
  change cmArchimedeanHom E (cmGalLift E t * t) = cmArchimedeanHom E 1
  rw [map_mul, map_one, cmArchimedeanHom_cmGalLift, RCLike.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, hnorm1, one_pow]

private def cmConjGalMonoidHom (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E where
  toFun g :=
    { (cmGalLift E).toRingEquiv.trans
        ((galAut g).toRingEquiv.trans (cmGalLift E).symm.toRingEquiv) with
      commutes' := fun a ↦ by
        change (cmGalLift E).symm ((galAut g) (cmGalLift E (algebraMap E (AlgebraicClosure E) a))) =
          algebraMap E (AlgebraicClosure E) a
        rw [cmGalLift_algebraMap, (galAut g).commutes, cmGalLift_symm_algebraMap,
          IsCMField.complexConj_apply_apply] }
  map_one' := AlgEquiv.ext fun x ↦ (cmGalLift E).symm_apply_apply x
  map_mul' g₁ g₂ := AlgEquiv.ext fun x ↦ by
    change (cmGalLift E).symm ((galAut g₁) ((galAut g₂) (cmGalLift E x))) =
      (cmGalLift E).symm
        ((galAut g₁) (cmGalLift E ((cmGalLift E).symm ((galAut g₂) (cmGalLift E x)))))
    rw [AlgEquiv.apply_symm_apply]

private theorem continuous_cmConjGalMonoidHom (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    Continuous (cmConjGalMonoidHom E) := by
  apply continuous_of_continuousAt_one (cmConjGalMonoidHom E)
  rw [ContinuousAt, map_one]
  refine ((galGroupBasis E (AlgebraicClosure E)).nhds_one_hasBasis.tendsto_iff
    (galGroupBasis E (AlgebraicClosure E)).nhds_one_hasBasis).mpr ?_
  rintro _ ⟨_, ⟨F, hF : FiniteDimensional E F, rfl⟩, rfl⟩
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element E F
  let F' : IntermediateField E (AlgebraicClosure E) :=
    IntermediateField.adjoin E {cmGalLift E (β : AlgebraicClosure E)}
  have hF' : FiniteDimensional E F' :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (cmGalLift E (β : AlgebraicClosure E)))
  let M : IntermediateField E F :=
    { carrier := {y : F | cmGalLift E (y : AlgebraicClosure E) ∈ F'}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, map_zero]
        using F'.zero_mem
      one_mem' := by simpa only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one] using F'.one_mem
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        simpa only [Set.mem_ofPred_eq, AddMemClass.coe_add, map_add] using F'.add_mem hy₁ hy₂
      mul_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        simpa only [Set.mem_ofPred_eq, MulMemClass.coe_mul, map_mul] using F'.mul_mem hy₁ hy₂
      inv_mem' := fun {y} hy ↦ by
        change cmGalLift E (y : AlgebraicClosure E)⁻¹ ∈ F'
        simpa only [map_inv₀] using F'.inv_mem hy
      algebraMap_mem' := fun a ↦ by
        change cmGalLift E (algebraMap E (AlgebraicClosure E) a) ∈ F'
        simpa only [cmGalLift_algebraMap] using F'.algebraMap_mem (IsCMField.complexConj E a) }
  have hM_top : M = ⊤ := by
    rw [eq_top_iff, ← hβ, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self E (cmGalLift E (β : AlgebraicClosure E))
  refine ⟨_, ⟨_, ⟨F', hF', rfl⟩, rfl⟩, fun g hg ⟨y, hy⟩ ↦ ?_⟩
  have hyF' : cmGalLift E y ∈ F' := (hM_top ▸ IntermediateField.mem_top : (⟨y, hy⟩ : F) ∈ M)
  have hg_fix : (galAut g) (cmGalLift E y) = cmGalLift E y := hg ⟨cmGalLift E y, hyF'⟩
  change (cmGalLift E).symm ((galAut g) (cmGalLift E y)) = y
  rw [hg_fix, AlgEquiv.symm_apply_apply]

/-- Continuous Galois group involution `g ↦ c⁻¹ g c` on `Field.absoluteGaloisGroup E` induced by an
archimedean complex conjugation lift of `IsCMField.complexConj E`. -/
def cmConjGalContHom (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    Field.absoluteGaloisGroup E →ₜ* Field.absoluteGaloisGroup E :=
  ⟨cmConjGalMonoidHom E, continuous_cmConjGalMonoidHom E⟩

/-- The continuous automorphism `cmConjGalContHom E` is an involution on
`Field.absoluteGaloisGroup E`. -/
theorem cmConjGalContHom_involutive (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    Function.Involutive (cmConjGalContHom E) := fun g ↦
  AlgEquiv.ext fun x ↦ by
    change (cmGalLift E).symm ((cmGalLift E).symm ((galAut g) (cmGalLift E (cmGalLift E x)))) =
      (galAut g) x
    have h1 : cmGalLift E (cmGalLift E x) = x := (cmGalLift E).left_inv x
    have h2 : (cmGalLift E).symm ((cmGalLift E).symm ((galAut g) x)) = (galAut g) x :=
      (cmGalLift E).left_inv ((galAut g) x)
    rw [h1, h2]

/-- `cmConjGalContHom E` is induced by conjugation by an involutive `ℚ`-algebra automorphism `c` of
`AlgebraicClosure E` realizing complex conjugation under an embedding
`ψ : AlgebraicClosure E →ₐ[ℚ] ℂ` and restricting to `IsCMField.complexConj E` on `E`. -/
theorem exists_archimedeanLift_cmConjGalContHom (E : Type*) [Field E] [NumberField E]
    [IsCMField E] :
    ∃ (ψ : AlgebraicClosure E →ₐ[ℚ] ℂ) (c : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E),
      Function.Involutive c ∧
      (∀ x, ψ (c x) = star (ψ x)) ∧
      (∀ a : E, c (algebraMap E (AlgebraicClosure E) a) =
        algebraMap E (AlgebraicClosure E) (IsCMField.complexConj E a)) ∧
      ∀ (g : Field.absoluteGaloisGroup E) (x : AlgebraicClosure E),
        DFunLike.coe (F := Gal(AlgebraicClosure E/E)) (cmConjGalContHom E g) x =
          c.symm (DFunLike.coe (F := Gal(AlgebraicClosure E/E)) g (c x)) :=
  ⟨cmArchimedeanHom E, cmGalLift E, (cmGalLift E).left_inv,
    cmArchimedeanHom_cmGalLift E, cmGalLift_algebraMap E, fun _ _ ↦ rfl⟩

/-- Invariance of `TauCeti.localCyclotomicCharacter` under `cmConjGalContHom`. -/
theorem localCyclotomicCharacter_cmConjGalContHom (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E] (g : Field.absoluteGaloisGroup E) :
    localCyclotomicCharacter ℓ E (cmConjGalContHom E g) = localCyclotomicCharacter ℓ E g := by
  rw [localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
  have hre : (galAut (cmConjGalContHom E g)).toRingEquiv =
      (cmGalLift E).toRingEquiv⁻¹ * (galAut g).toRingEquiv * (cmGalLift E).toRingEquiv :=
    RingEquiv.ext fun _ ↦ rfl
  change cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut (cmConjGalContHom E g)).toRingEquiv =
    cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut g).toRingEquiv
  rw [hre, map_mul, map_mul, map_inv]
  set u := cyclotomicCharacter (AlgebraicClosure E) ℓ (cmGalLift E).toRingEquiv
  set v := cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut g).toRingEquiv
  rw [mul_comm u⁻¹ v, mul_assoc, inv_mul_cancel, mul_one]

private def cmConjScalar (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (e : ℕ) : ℤ_[ℓ] :=
  (-1 : ℤ_[ℓ]) ^ e *
    (((cyclotomicCharacter (AlgebraicClosure E) ℓ (cmGalLift E).toRingEquiv) ^ (-(e : ℤ)) :
      ℤ_[ℓ]ˣ) : ℤ_[ℓ])

private theorem cmConjScalar_eq_one (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (e : ℕ) : cmConjScalar ℓ E e = 1 := by
  unfold cmConjScalar
  rw [cyclotomicCharacter_cmGalLift]
  have hinv : ((-1 : ℤ_[ℓ]ˣ) ^ (-(e : ℤ))) = (-1 : ℤ_[ℓ]ˣ) ^ e := by
    rw [zpow_neg, zpow_natCast, inv_eq_iff_mul_eq_one, ← mul_pow]
    have hm1 : (-1 : ℤ_[ℓ]ˣ) * (-1 : ℤ_[ℓ]ˣ) = 1 := Units.ext (by norm_num)
    rw [hm1, one_pow]
  rw [hinv, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow]
  norm_num

private def cmConjCoeffHom (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (e : ℕ) :
    DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)) →+
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)) where
  toFun m := ⟨cmConjScalar ℓ E e • m.val⟩
  map_zero' := DivisiblePadicTateTwist.ext (smul_zero _)
  map_add' a b := DivisiblePadicTateTwist.ext (smul_add _ a.val b.val)

private theorem cmConjCoeffHom_apply (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (e : ℕ)
    (m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))) :
    cmConjCoeffHom ℓ E e m = m := by
  apply DivisiblePadicTateTwist.ext
  change cmConjScalar ℓ E e • m.val = m.val
  rw [cmConjScalar_eq_one, one_smul]

private theorem cmConjGal_hequiv (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (e : ℕ) (g : Field.absoluteGaloisGroup E)
    (m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))) :
    cmConjCoeffHom ℓ E e (cmConjGalContHom E g • m) = g • cmConjCoeffHom ℓ E e m := by
  rw [cmConjCoeffHom_apply, cmConjCoeffHom_apply]
  apply DivisiblePadicTateTwist.ext
  rw [DivisiblePadicTateTwist.val_smul, DivisiblePadicTateTwist.val_smul,
    continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
    localCyclotomicCharacter_cmConjGalContHom]

/-- Conjugate-self-dual $\mathbb{Z}_\ell$-linear involution on $H^1_{\mathrm{cont}}$. -/
def cmConjGalH1 (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (e : ℕ) : galDivisiblePadicH1 ℓ E (-(e : ℤ)) →ₗ[ℤ_[ℓ]] galDivisiblePadicH1 ℓ E (-(e : ℤ)) where
  toFun := ContCohomology.explicitMap1 _ _ _ _ (cmConjGalContHom E) (cmConjCoeffHom ℓ E e)
    continuous_of_discreteTopology (cmConjGal_hequiv ℓ E e)
  map_add' := map_add _
  map_smul' z x := by
    let zHom : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E)
        (-(e : ℤ)) →+ DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)) :=
      { toFun := fun m ↦ ⟨z • m.val⟩
        map_zero' := DivisiblePadicTateTwist.ext (smul_zero z)
        map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
    have hcomm : (cmConjCoeffHom ℓ E e).comp zHom = zHom.comp (cmConjCoeffHom ℓ E e) := by
      ext m
      change cmConjScalar ℓ E e • (z • m.val) = z • (cmConjScalar ℓ E e • m.val)
      rw [smul_smul, smul_smul, mul_comm]
    exact ContCohomology.explicitMap1_explicitMap1_of_comp_eq _ _ _ _ (ContinuousMonoidHom.id _)
      zHom continuous_of_discreteTopology
      (padicTwistZSMulHom_equiv (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)) z)
      (Field.absoluteGaloisGroup E) _ (cmConjGalContHom E) (cmConjCoeffHom ℓ E e)
      continuous_of_discreteTopology (cmConjGal_hequiv ℓ E e) (cmConjGalContHom E)
      (cmConjCoeffHom ℓ E e) continuous_of_discreteTopology (cmConjGal_hequiv ℓ E e)
      (ContinuousMonoidHom.id _) zHom continuous_of_discreteTopology
      (padicTwistZSMulHom_equiv (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)) z) rfl hcomm x

/-- Cocycle fixed-point criterion for `cmConjGalH1`: a continuous $1$-cocycle `c`
represents a `+1`-eigenclass of `cmConjGalH1 ℓ E e` if and only if `g ↦ c (cmConjGalContHom E g) -
c g` is a $1$-coboundary. -/
theorem cmConjGalH1_mk_eq_self_iff {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {e : ℕ}
    (c : ContCohomology.Z1 (Field.absoluteGaloisGroup E)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)))) :
    cmConjGalH1 ℓ E e (QuotientAddGroup.mk c) = QuotientAddGroup.mk c ↔
      ∃ m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)),
        ∀ g : Field.absoluteGaloisGroup E,
          g • m - m =
            (c : Field.absoluteGaloisGroup E →
              DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)))
                (cmConjGalContHom E g) -
            (c : Field.absoluteGaloisGroup E →
              DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)))
                g := by
  let GE := Field.absoluteGaloisGroup E
  let ME := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))
  change ContCohomology.explicitMap1 GE ME GE ME (cmConjGalContHom E) (cmConjCoeffHom ℓ E e)
      continuous_of_discreteTopology (cmConjGal_hequiv ℓ E e) (c : ContCohomology.H1 GE ME) =
    (c : ContCohomology.H1 GE ME) ↔ _
  rw [ContCohomology.explicitMap1_mk, ContCohomology.H1pi_eq_iff, ContCohomology.mem_B1_iff]
  refine exists_congr fun m ↦ forall_congr' fun g ↦ ?_
  rw [Pi.sub_apply, ContCohomology.cocyclesMap1_apply, cmConjCoeffHom_apply]

/-- Any continuous $1$-cocycle invariant on the nose under `cmConjGalContHom E` defines
a `+1`-eigenclass of `cmConjGalH1 ℓ E e`. -/
theorem cmConjGalH1_eq_self_of_comp_eq {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {e : ℕ}
    (c : ContCohomology.Z1 (Field.absoluteGaloisGroup E)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))))
    (hinv : ∀ g : Field.absoluteGaloisGroup E,
      (c : Field.absoluteGaloisGroup E →
        DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)))
          (cmConjGalContHom E g) =
      (c : Field.absoluteGaloisGroup E →
        DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))) g) :
    cmConjGalH1 ℓ E e (QuotientAddGroup.mk c) = QuotientAddGroup.mk c :=
  (cmConjGalH1_mk_eq_self_iff c).mpr ⟨0, fun g ↦ by rw [smul_zero, sub_self, hinv g, sub_self]⟩

/-- The operator `cmConjGalH1` is an involution. -/
theorem cmConjGalH1_involutive (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (e : ℕ) : Function.Involutive (cmConjGalH1 ℓ E e) := by
  let GE := Field.absoluteGaloisGroup E
  let ME := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))
  intro x
  induction x using QuotientAddGroup.induction_on with | _ c =>
  change ContCohomology.explicitMap1 GE ME GE ME (cmConjGalContHom E) (cmConjCoeffHom ℓ E e)
      continuous_of_discreteTopology (cmConjGal_hequiv ℓ E e)
      (ContCohomology.explicitMap1 GE ME GE ME (cmConjGalContHom E) (cmConjCoeffHom ℓ E e)
        continuous_of_discreteTopology (cmConjGal_hequiv ℓ E e) (c : ContCohomology.H1 GE ME)) =
    (c : ContCohomology.H1 GE ME)
  rw [ContCohomology.explicitMap1_mk, ContCohomology.explicitMap1_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
  rw [ContCohomology.cocyclesMap1_apply, ContCohomology.cocyclesMap1_apply, cmConjCoeffHom_apply,
    cmConjCoeffHom_apply, cmConjGalContHom_involutive E g]

/-- Conjugate-self-dual plus Shafarevich–Tate $\mathbb{Z}_\ell$-submodule. -/
@[expose]
def plusTateShafarevich (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S)
    (e : ℕ) : Submodule ℤ_[ℓ] (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
  LinearMap.ker
    ((cmConjGalH1 ℓ E e - LinearMap.id).comp (galInflationLinearMap ℓ E S hSℓ (-(e : ℤ))))

/-- Definitional unfolding of `plusTateShafarevich`. -/
theorem plusTateShafarevich_def (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S)
    (e : ℕ) : plusTateShafarevich ℓ E S hSℓ e =
      LinearMap.ker ((cmConjGalH1 ℓ E e - LinearMap.id).comp
        (galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)))) := rfl

/-- Membership characterization for `plusTateShafarevich`. -/
@[simp, grind =]
theorem mem_plusTateShafarevich_iff {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S}
    {e : ℕ} {x : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))} :
    x ∈ plusTateShafarevich ℓ E S hSℓ e ↔
      cmConjGalH1 ℓ E e (galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)) x) =
        galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)) x := by
  rw [plusTateShafarevich_def, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Cocycle-level membership characterization for `plusTateShafarevich`: a locally
trivial $S$-unramified class `x` represented by `c` lies in `plusTateShafarevich ℓ E S hSℓ e` if
and only if its global pullback difference under `cmConjGalContHom E` is a coboundary
in `PadicQuotientZ ℓ`. -/
theorem mem_plusTateShafarevich_mk_iff {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S}
    {e : ℕ} {x : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))}
    (c : ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ)
        (-(e : ℤ))))
    (hx : x.1 = (c : ContCohomology.H1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ)
        (-(e : ℤ))))) :
    x ∈ plusTateShafarevich ℓ E S hSℓ e ↔
      ∃ m : PadicQuotientZ ℓ,
        ∀ g : Field.absoluteGaloisGroup E,
          ((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m - m =
            ((c : unramifiedOutsideGaloisGroup E S →
              DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ)
                (-(e : ℤ))) (unramifiedOutsideMk E S (cmConjGalContHom E g))).val -
            ((c : unramifiedOutsideGaloisGroup E S →
              DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ)
                (-(e : ℤ))) (unramifiedOutsideMk E S g)).val := by
  let GS := unramifiedOutsideGaloisGroup E S
  let MS := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ)
    (-(e : ℤ))
  let GE := Field.absoluteGaloisGroup E
  let ME := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))
  let cInf : ContCohomology.Z1 GE ME :=
    ContCohomology.cocyclesMap1 GS MS GE ME (unramifiedOutsideMk E S)
      (inflationCoeffHom hSℓ (-(e : ℤ))) continuous_of_discreteTopology
      (inflationCoeffHom_smul hSℓ (-(e : ℤ))) c
  have hinf : galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)) x = QuotientAddGroup.mk cInf := by
    change ContCohomology.explicitMap1 GS MS GE ME (unramifiedOutsideMk E S)
        (inflationCoeffHom hSℓ (-(e : ℤ))) continuous_of_discreteTopology
        (inflationCoeffHom_smul hSℓ (-(e : ℤ))) x.1 = (cInf : ContCohomology.H1 GE ME)
    rw [hx, ContCohomology.explicitMap1_mk]
  let valHom : ME →+ PadicQuotientZ ℓ :=
    { toFun := DivisiblePadicTateTwist.val
      map_zero' := DivisiblePadicTateTwist.val_zero _ _
      map_add' := DivisiblePadicTateTwist.val_add _ _ }
  have hcInf_val : ∀ h : GE, ((cInf : GE → ME) h).val =
      ((c : GS → MS) (unramifiedOutsideMk E S h)).val := fun h ↦ by
    rw [ContCohomology.cocyclesMap1_apply]
    rfl
  rw [mem_plusTateShafarevich_iff, hinf, cmConjGalH1_mk_eq_self_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m.val, fun g ↦ ?_⟩
    have hmg := congrArg valHom (hm g)
    rw [map_sub, map_sub] at hmg
    change (g • m).val - m.val =
      ((cInf : GE → ME) (cmConjGalContHom E g)).val - ((cInf : GE → ME) g).val at hmg
    rwa [DivisiblePadicTateTwist.val_smul, continuousLocalCyclotomicCharacter_apply,
      hcInf_val, hcInf_val] at hmg
  · rintro ⟨m, hm⟩
    refine ⟨⟨m⟩, fun g ↦ DivisiblePadicTateTwist.ext ?_⟩
    change valHom (g • (⟨m⟩ : ME) - ⟨m⟩) =
      valHom ((cInf : GE → ME) (cmConjGalContHom E g) - (cInf : GE → ME) g)
    rw [map_sub, map_sub]
    change (g • (⟨m⟩ : ME)).val - m =
      ((cInf : GE → ME) (cmConjGalContHom E g)).val - ((cInf : GE → ME) g).val
    rw [DivisiblePadicTateTwist.val_smul, continuousLocalCyclotomicCharacter_apply,
      hcInf_val, hcInf_val]
    exact hm g

/-- Monotonicity of $\mathbb{Z}_\ell$-module length on `plusTateShafarevich`. -/
theorem length_plusTateShafarevich_le (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S)
    (e : ℕ) : Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≤
      Module.length ℤ_[ℓ] (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
  Module.length_le_of_injective (plusTateShafarevich ℓ E S hSℓ e).subtype
    (Submodule.subtype_injective _)
end PlusTateShafarevich
/-! ### 2. Ramanujan-Tempered $U(3)$ Hecke Eigenvalues and Unconditional Algebra -/
section TemperedU3Hecke
/-- Ramanujan-tempered split-prime $U(3)$ Hecke eigenvalue sequence predicate. -/
@[expose]
def IsTemperedU3HeckeEigenvalues {K : Type*} [Field K] (N e : ℕ) (A : ℕ → 𝓞 K) : Prop :=
  ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
    ∃ α : Fin 3 → ℂ, (∏ i : Fin 3, α i = 1) ∧ (∀ i : Fin 3, ‖α i‖ = 1) ∧
      φ (algebraMap (𝓞 K) K (A q)) = (q : ℂ) ^ e * ∑ i : Fin 3, α i

/-- Definitional unfolding of `IsTemperedU3HeckeEigenvalues`. -/
theorem isTemperedU3HeckeEigenvalues_def {K : Type*} [Field K] (N e : ℕ) (A : ℕ → 𝓞 K) :
    IsTemperedU3HeckeEigenvalues N e A ↔
      ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
        ∃ α : Fin 3 → ℂ, (∏ i : Fin 3, α i = 1) ∧ (∀ i : Fin 3, ‖α i‖ = 1) ∧
          φ (algebraMap (𝓞 K) K (A q)) = (q : ℂ) ^ e * ∑ i : Fin 3, α i := Iff.rfl

/-- Archimedean Ramanujan bound $|\varphi(A_q)| \le 3 q^e$ at primes $q \nmid 2N$. -/
theorem norm_map_le_of_isTemperedU3HeckeEigenvalues {K : Type*} [Field K]
    {N e : ℕ} {A : ℕ → 𝓞 K} (hA : IsTemperedU3HeckeEigenvalues N e A)
    (φ : K →+* ℂ) {q : ℕ} (hq : q.Prime) (hqN : ¬ (q ∣ 2 * N)) :
    ‖φ (algebraMap (𝓞 K) K (A q))‖ ≤ 3 * (q : ℝ) ^ e := by
  obtain ⟨α, _, hnorm, hmap⟩ := hA φ hq hqN
  rw [hmap, norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ‖∑ i : Fin 3, α i‖ ≤ ∑ i : Fin 3, ‖α i‖ := norm_sum_le _ _
    _ = ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hnorm i
    _ = 3 := by norm_num

/-- Cleared-denominator reducible Eisenstein congruence element $\Delta_{\mathrm{Eis}}$. -/
@[expose]
def eisensteinCongruenceElt {K : Type*} [Field K] (e : ℕ) (A : ℕ → 𝓞 K) (ζ : (𝓞 K)ˣ) (q : ℕ) :
    𝓞 K :=
  A q - ((q : 𝓞 K) ^ (2 * e) * (ζ : 𝓞 K) + (q : 𝓞 K) ^ e + ((ζ⁻¹ : (𝓞 K)ˣ) : 𝓞 K))

/-- Definitional unfolding of `eisensteinCongruenceElt`. -/
theorem eisensteinCongruenceElt_def {K : Type*} [Field K] (e : ℕ) (A : ℕ → 𝓞 K) (ζ : (𝓞 K)ˣ)
    (q : ℕ) :
    eisensteinCongruenceElt e A ζ q =
      A q - ((q : 𝓞 K) ^ (2 * e) * (ζ : 𝓞 K) + (q : 𝓞 K) ^ e + ((ζ⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) := rfl

/-- Rational diagonal cleared-denominator trace $A_q = 3 q^e \in \mathcal{O}_{\mathbb{Q}}$. -/
@[expose]
def trivialU3HeckeTrace (e : ℕ) (q : ℕ) : 𝓞 ℚ := 3 * (q : 𝓞 ℚ) ^ e

/-- Definitional unfolding of `trivialU3HeckeTrace`. -/
theorem trivialU3HeckeTrace_def (e q : ℕ) : trivialU3HeckeTrace e q = 3 * (q : 𝓞 ℚ) ^ e := rfl

/-- Unconditional rational producer for `IsTemperedU3HeckeEigenvalues`. -/
theorem isTemperedU3HeckeEigenvalues_trivial (N e : ℕ) :
    IsTemperedU3HeckeEigenvalues N e (trivialU3HeckeTrace e) := by
  intro φ q _ _
  refine ⟨fun _ ↦ 1, by simp, fun _ ↦ norm_one, ?_⟩
  rw [trivialU3HeckeTrace_def, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast,
    map_ofNat, map_ofNat, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Cyclotomic diagonal cleared-denominator trace over `CyclotomicField n ℚ`. -/
@[expose]
def cyclotomicU3HeckeTrace (e n : ℕ) (hn : 1 ≤ n) (q : ℕ) : 𝓞 (CyclotomicField n ℚ) :=
  let _ : NeZero n := ⟨by omega⟩
  let _ : IsCyclotomicExtension ({n} : Set ℕ) ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let ζ : CyclotomicField n ℚ := IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  (q : 𝓞 (CyclotomicField n ℚ)) ^ e *
    (⟨ζ, hζ.isIntegral (by omega)⟩ + ⟨ζ⁻¹, hζ.inv.isIntegral (by omega)⟩ + 1)

/-- Algebraic evaluation of `cyclotomicU3HeckeTrace` in `CyclotomicField n ℚ`. -/
theorem cyclotomicU3HeckeTrace_def (e n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    let _ : NeZero n := ⟨by omega⟩
    let _ : IsCyclotomicExtension ({n} : Set ℕ) ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    algebraMap (𝓞 (CyclotomicField n ℚ)) (CyclotomicField n ℚ)
        (cyclotomicU3HeckeTrace e n hn q) =
      (q : CyclotomicField n ℚ) ^ e *
        (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ) +
          (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ))⁻¹ + 1) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : IsCyclotomicExtension ({n} : Set ℕ) ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  unfold cyclotomicU3HeckeTrace
  simp only [map_mul, map_pow, map_natCast, map_add, map_one]
  rfl

/-- Unconditional cyclotomic producer for `IsTemperedU3HeckeEigenvalues`. -/
theorem isTemperedU3HeckeEigenvalues_cyclotomic (N e n : ℕ) (hn : 1 ≤ n) :
    IsTemperedU3HeckeEigenvalues N e (cyclotomicU3HeckeTrace e n hn) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : IsCyclotomicExtension ({n} : Set ℕ) ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let ζ : CyclotomicField n ℚ := IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  intro φ q _ _
  refine ⟨![φ ζ, (φ ζ)⁻¹, 1], ?_, ?_, ?_⟩
  · rw [Fin.prod_univ_three]
    simp [(map_ne_zero φ).mpr (hζ.ne_zero (Nat.one_le_iff_ne_zero.mp hn))]
  · intro i
    have hnorm1 : ‖φ ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.one_le_iff_ne_zero.mp hn)).mp
        (by rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one])
    fin_cases i
    · exact hnorm1
    · simp [hnorm1]
    · exact norm_one
  · rw [cyclotomicU3HeckeTrace_def e n hn q, Fin.sum_univ_three]
    simp [ζ]

/-- **Algebraic Norm Divisibility** for prime powers above $\ell$. -/
theorem pow_dvd_natAbs_norm_of_mem_pow_ideal {K : Type*} [Field K] [NumberField K]
    {ℓ k : ℕ} (hℓ : ℓ.Prime) {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal)
    {α : 𝓞 K} (hα : α ∈ 𝔭.asIdeal ^ k) : ℓ ^ k ∣ (Algebra.norm ℤ α).natAbs := by
  have hdvd_span : Ideal.absNorm 𝔭.asIdeal ∣ Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h𝔭ℓ)
  rw [Ideal.absNorm_span_natCast] at hdvd_span
  obtain ⟨m, _, hm_eq⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd_span
  have hne1 : Ideal.absNorm 𝔭.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp 𝔭.isPrime.ne_top
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    rw [show m = 0 by omega, pow_zero] at hm_eq
    exact hne1 hm_eq
  have hpow_dvd : ℓ ^ k ∣ Ideal.absNorm (𝔭.asIdeal ^ k) := by
    rw [map_pow]
    exact pow_dvd_pow_of_dvd (hm_eq ▸ dvd_pow_self ℓ (by omega)) k
  have hnorm_dvd : Ideal.absNorm (𝔭.asIdeal ^ k) ∣ (Algebra.norm ℤ α).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact Ideal.absNorm_dvd_norm_of_mem hα
  exact dvd_trans hpow_dvd hnorm_dvd

private theorem norm_map_torsion_unit_eq_one {K : Type*} [Field K]
    {ζ : (𝓞 K)ˣ} (hζ : IsOfFinOrder ζ) (φ : K →+* ℂ) :
    ‖φ (algebraMap (𝓞 K) K (ζ : 𝓞 K))‖ = 1 ∧
      ‖φ (algebraMap (𝓞 K) K ((ζ⁻¹ : (𝓞 K)ˣ) : 𝓞 K))‖ = 1 := by
  have hmem := NumberField.mem_unitCircleSubgroup_of_isOfFinOrder
    (MonoidHom.isOfFinOrder (Units.map (algebraMap (𝓞 K) K).toMonoidHom) hζ)
  exact ⟨hmem φ, (NumberField.unitCircleSubgroup K).inv_mem hmem φ⟩

/-- **Archimedean Nonvanishing** of $\Delta_{\mathrm{Eis}}$ for $e \ge 1$ and prime $q \ge 5$. -/
theorem eisensteinCongruenceElt_ne_zero {K : Type*} [Field K] [NumberField K]
    {N e : ℕ} (he : 1 ≤ e) {A : ℕ → 𝓞 K} (hA : IsTemperedU3HeckeEigenvalues N e A)
    {ζ : (𝓞 K)ˣ} (hζ : IsOfFinOrder ζ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqN : ¬ (q ∣ 2 * N)) : eisensteinCongruenceElt e A ζ q ≠ 0 := by
  let φ : K →+* ℂ := Classical.arbitrary (K →+* ℂ)
  obtain ⟨hnζ, hnζinv⟩ := norm_map_torsion_unit_eq_one hζ φ
  have htr_le := norm_map_le_of_isTemperedU3HeckeEigenvalues hA φ hq hqN
  have hqe_ge : (5 : ℝ) ≤ (q : ℝ) ^ e := by
    calc (5 : ℝ) = (5 : ℝ) ^ 1 := (pow_one 5).symm
      _ ≤ (5 : ℝ) ^ e := pow_le_pow_right₀ (by norm_num) he
      _ ≤ (q : ℝ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq5) e
  intro hzero
  have hmap0 : φ (algebraMap (𝓞 K) K (eisensteinCongruenceElt e A ζ q)) = 0 := by
    rw [hzero, map_zero, map_zero]
  rw [eisensteinCongruenceElt_def, map_sub, map_sub, sub_eq_zero] at hmap0
  set zζ : ℂ := φ (algebraMap (𝓞 K) K (ζ : 𝓞 K))
  set zζinv : ℂ := φ (algebraMap (𝓞 K) K ((ζ⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
  set zA : ℂ := φ (algebraMap (𝓞 K) K (A q))
  have heq_main : (q : ℂ) ^ (2 * e) * zζ = zA - ((q : ℂ) ^ e + zζinv) := by
    simp only [map_add, map_mul, map_pow, map_natCast] at hmap0
    linear_combination -hmap0
  have hnorm_lhs : ‖(q : ℂ) ^ (2 * e) * zζ‖ = ((q : ℝ) ^ e) ^ 2 := by
    rw [norm_mul, hnζ, mul_one, norm_pow, Complex.norm_natCast, mul_comm 2 e, pow_mul]
  have hnorm_rhs : ‖zA - ((q : ℂ) ^ e + zζinv)‖ ≤ 4 * (q : ℝ) ^ e + 1 := by
    calc ‖zA - ((q : ℂ) ^ e + zζinv)‖ ≤ ‖zA‖ + ‖(q : ℂ) ^ e + zζinv‖ := norm_sub_le _ _
      _ ≤ 3 * (q : ℝ) ^ e + (‖(q : ℂ) ^ e‖ + ‖zζinv‖) := add_le_add htr_le (norm_add_le _ _)
      _ = 4 * (q : ℝ) ^ e + 1 := by
        rw [norm_pow, Complex.norm_natCast, hnζinv]
        ring
  rw [heq_main] at hnorm_lhs
  nlinarith

/-- **Archimedean Norm Upper Bound** on $\Delta_{\mathrm{Eis}}(A, \zeta, q)$. -/
theorem natAbs_norm_eisensteinCongruenceElt_le {K : Type*} [Field K] [NumberField K]
    {N e : ℕ} {A : ℕ → 𝓞 K} (hA : IsTemperedU3HeckeEigenvalues N e A)
    {ζ : (𝓞 K)ˣ} (hζ : IsOfFinOrder ζ) {q : ℕ} (hq : q.Prime) (hqN : ¬ (q ∣ 2 * N)) :
    (Algebra.norm ℤ (eisensteinCongruenceElt e A ζ q)).natAbs ≤
      (q ^ (2 * e) + 4 * q ^ e + 1) ^ Module.finrank ℚ K := by
  have hφ_le : ∀ φ : K →+* ℂ,
      ‖φ (algebraMap (𝓞 K) K (eisensteinCongruenceElt e A ζ q))‖ ≤
        ((q ^ (2 * e) + 4 * q ^ e + 1 : ℕ) : ℝ) := fun φ ↦ by
    obtain ⟨hnζ, hnζinv⟩ := norm_map_torsion_unit_eq_one hζ φ
    have htr_le := norm_map_le_of_isTemperedU3HeckeEigenvalues hA φ hq hqN
    set zζ : ℂ := φ (algebraMap (𝓞 K) K (ζ : 𝓞 K))
    set zζinv : ℂ := φ (algebraMap (𝓞 K) K ((ζ⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
    set zA : ℂ := φ (algebraMap (𝓞 K) K (A q))
    rw [eisensteinCongruenceElt_def, map_sub, map_sub]
    calc ‖zA - φ (algebraMap (𝓞 K) K
            ((q : 𝓞 K) ^ (2 * e) * ζ + (q : 𝓞 K) ^ e + ((ζ⁻¹ : (𝓞 K)ˣ) : 𝓞 K)))‖
        ≤ ‖zA‖ + ‖(q : ℂ) ^ (2 * e) * zζ + (q : ℂ) ^ e + zζinv‖ := by
          simp only [map_add, map_mul, map_pow, map_natCast]
          exact norm_sub_le _ _
      _ ≤ 3 * (q : ℝ) ^ e + (‖(q : ℂ) ^ (2 * e) * zζ + (q : ℂ) ^ e‖ + ‖zζinv‖) :=
          add_le_add htr_le (norm_add_le _ _)
      _ ≤ 3 * (q : ℝ) ^ e + ((‖(q : ℂ) ^ (2 * e) * zζ‖ + ‖(q : ℂ) ^ e‖) + 1) := by
          rw [hnζinv]
          gcongr
          exact norm_add_le _ _
      _ = ((q ^ (2 * e) + 4 * q ^ e + 1 : ℕ) : ℝ) := by
          rw [norm_mul, hnζ, mul_one, norm_pow, norm_pow, Complex.norm_natCast]
          push_cast
          ring
  have hcard : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := Embeddings.card K ℂ
  have hreal : (((Algebra.norm ℤ (eisensteinCongruenceElt e A ζ q)).natAbs : ℕ) : ℝ) ≤
      (((q ^ (2 * e) + 4 * q ^ e + 1) ^ Module.finrank ℚ K : ℕ) : ℝ) := by
    set Δ := eisensteinCongruenceElt e A ζ q
    have hlhs : (((Algebra.norm ℤ Δ).natAbs : ℕ) : ℝ) =
        ∏ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K Δ)‖ := by
      have h1 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (algebraMap (𝓞 K) K Δ))
      rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
        (fun φ : K →+* ℂ ↦ ‖φ (algebraMap (𝓞 K) K Δ)‖) _ fun _ ↦ rfl] at h1
      have h2 : ‖(Algebra.norm ℚ (algebraMap (𝓞 K) K Δ) : ℂ)‖ =
          (((Algebra.norm ℤ Δ).natAbs : ℕ) : ℝ) := by
        rw [Complex.norm_ratCast, ← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs,
          ← Int.natCast_natAbs]
        rfl
      exact h2.symm.trans h1
    rw [hlhs, Nat.cast_pow]
    calc (∏ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K Δ)‖)
        ≤ ∏ _φ : K →+* ℂ, ((q ^ (2 * e) + 4 * q ^ e + 1 : ℕ) : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun φ _ ↦ hφ_le φ)
      _ = ((q ^ (2 * e) + 4 * q ^ e + 1 : ℕ) : ℝ) ^ Fintype.card (K →+* ℂ) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = ((q ^ (2 * e) + 4 * q ^ e + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K := by rw [hcard]
  exact_mod_cast hreal

private theorem exists_split_prime_coprime (E : Type*) [Field E] [NumberField E] {B : ℕ}
    (hB : 1 ≤ B) :
    ∃ (q : ℕ) (w : HeightOneSpectrum (𝓞 E)),
      q.Prime ∧ Nat.Coprime q B ∧ Ideal.absNorm w.asIdeal = q := by
  let _ : Normal ℚ (AlgebraicClosure E) := normal_rat_algebraicClosure E
  let M := IntermediateField.normalClosure ℚ E (AlgebraicClosure E)
  let _ : NumberField M := NumberField.of_module_finite ℚ M
  have _ : IsGalois ℚ M := {}
  have hdens := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_one ℚ M
  have hne : (1 : ℝ) / (Module.finrank ℚ M : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  have hinf : (NumberField.Chebotarev.frobeniusPrimeSet ℚ M 1).Infinite := hdens.infinite hne
  have hB_ne : B ≠ 0 := Nat.one_le_iff_ne_zero.mp hB
  obtain ⟨𝔭, h𝔭_frob, h𝔭_nbad⟩ :=
    (hinf.sdiff (finite_primesAboveSet ℚ hB_ne)).nonempty
  let q : ℕ := Rat.HeightOneSpectrum.natGenerator 𝔭
  have hq : q.Prime := Rat.HeightOneSpectrum.prime_natGenerator 𝔭
  have hnorm_𝔭 : Ideal.absNorm 𝔭.asIdeal = q := Rat.HeightOneSpectrum.absNorm_asIdeal 𝔭
  have hq_ndvd : ¬ (q ∣ B) := fun hdvd ↦ h𝔭_nbad (by
    rw [mem_primesAboveSet_iff, Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
      hnorm_𝔭]
    exact hdvd)
  have hcop : Nat.Coprime q B := hq.coprime_iff_not_dvd.mpr hq_ndvd
  have hsplit_O : (𝔭.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank ℚ M :=
    NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp h𝔭_frob
  obtain ⟨Q, hQprime, hQover⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 M)))
  have _ : Q.IsPrime := hQprime
  have _ : Q.LiesOver 𝔭.asIdeal := hQover
  have _ : Q.LiesOver (Ideal.span {(q : ℤ)}) :=
    hnorm_𝔭 ▸ Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q
  have heq_over : 𝔭.asIdeal.primesOver (𝓞 M) =
      (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 M) := by
    rw [← (Q.over_def 𝔭.asIdeal).symm]
    exact Ideal.primesOver_under_ringOfIntegers_rat_eq (S := 𝓞 M) (p := Ideal.span {(q : ℤ)}) Q
  have hnorm_Q : Ideal.absNorm Q = q :=
    Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank Q (heq_over ▸ hsplit_O)
  let wM : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, hQprime, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q⟩
  let w : HeightOneSpectrum (𝓞 E) := wM.under (𝓞 E)
  have _ : w.asIdeal.IsMaximal := w.isMaximal
  have hcard_M : Nat.card (𝓞 M ⧸ wM.asIdeal) = q := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot wM.ne_bot]
    exact hnorm_Q
  have _ : Finite (𝓞 M ⧸ wM.asIdeal) := Nat.finite_of_card_ne_zero (hcard_M ▸ hq.ne_zero)
  have hle_q : Ideal.absNorm w.asIdeal ≤ q := by
    rw [Ideal.absNorm_of_ne_bot w.ne_bot, Submodule.cardQuot_apply, ← hcard_M]
    exact Nat.card_le_card_of_injective
      (Ideal.quotientMap wM.asIdeal (algebraMap (𝓞 E) (𝓞 M)) le_rfl) Ideal.quotientMap_injective
  obtain ⟨r', k', hk'_pos, hr'_w, hr'_prime, hnorm_w⟩ :=
    Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have hq_mem_w : (q : 𝓞 E) ∈ w.asIdeal := by
    change algebraMap (𝓞 E) (𝓞 M) (q : 𝓞 E) ∈ wM.asIdeal
    rw [map_natCast]
    exact hnorm_Q ▸ Ideal.absNorm_mem Q
  have hr'_eq_q : r' = q := by
    by_contra hne_r
    have hcop_rq : Nat.Coprime r' q := (Nat.coprime_primes hr'_prime hq).mpr hne_r
    have hbez := Nat.gcd_eq_gcd_ab r' q
    rw [hcop_rq.gcd_eq_one] at hbez
    have h1 : (1 : 𝓞 E) = (r' : 𝓞 E) * (Nat.gcdA r' q : 𝓞 E) +
        (q : 𝓞 E) * (Nat.gcdB r' q : 𝓞 E) := by exact_mod_cast hbez
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (h1 ▸ w.asIdeal.add_mem (Ideal.mul_mem_right _ _ hr'_w)
        (Ideal.mul_mem_right _ _ hq_mem_w)) isUnit_one)
  rw [hr'_eq_q] at hnorm_w
  exact ⟨q, w, hq, hcop, le_antisymm hle_q (hnorm_w ▸ Nat.le_self_pow hk'_pos.ne' q)⟩

/-- **Existence of Two Distinct Split Primes $\ge 5$ Coprime to $M$**. -/
theorem exists_two_split_primes_gt_four (E : Type*) [Field E] [NumberField E] {M : ℕ}
    (hM : 1 ≤ M) :
    ∃ (q₁ q₂ : ℕ) (w₁ w₂ : HeightOneSpectrum (𝓞 E)),
      (q₁.Prime ∧ q₂.Prime) ∧ (5 ≤ q₁ ∧ q₁ < q₂) ∧ (¬ (q₁ ∣ M) ∧ ¬ (q₂ ∣ M)) ∧
      Ideal.absNorm w₁.asIdeal = q₁ ∧ Ideal.absNorm w₂.asIdeal = q₂ := by
  obtain ⟨p₁, w₁, hp₁, hcop₁, hw₁⟩ := exists_split_prime_coprime E (B := 30 * M) (by omega)
  have hB₂ : 1 ≤ 30 * M * p₁ := Nat.mul_pos (by omega) hp₁.pos
  obtain ⟨p₂, w₂, hp₂, hcop₂, hw₂⟩ := exists_split_prime_coprime E (B := 30 * M * p₁) hB₂
  have hge5_of_cop : ∀ {p : ℕ}, p.Prime → Nat.Coprime p 30 → 5 ≤ p := fun {p} hp hcop ↦ by
    have hnd30 : ¬ (p ∣ 30) := hp.coprime_iff_not_dvd.mp hcop
    by_contra hlt5
    have hp_ge2 := hp.two_le
    interval_cases p
    · exact hnd30 (by norm_num)
    · exact hnd30 (by norm_num)
    · exact (by norm_num : ¬ Nat.Prime 4) hp
  have hp₁_ge5 : 5 ≤ p₁ := hge5_of_cop hp₁ hcop₁.coprime_mul_right_right
  have hp₂_ge5 : 5 ≤ p₂ :=
    hge5_of_cop hp₂ hcop₂.coprime_mul_right_right.coprime_mul_right_right
  have hp₁_ndvd : ¬ (p₁ ∣ M) := hp₁.coprime_iff_not_dvd.mp hcop₁.coprime_mul_left_right
  have hp₂_ndvd : ¬ (p₂ ∣ M) :=
    hp₂.coprime_iff_not_dvd.mp hcop₂.coprime_mul_right_right.coprime_mul_left_right
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
    subst heq
    have heq1 : p₁ = 1 := Nat.Coprime.eq_one_of_dvd hcop₂.coprime_mul_left_right (dvd_refl p₁)
    omega
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · exact ⟨p₁, p₂, w₁, w₂, ⟨hp₁, hp₂⟩, ⟨hp₁_ge5, hlt⟩, ⟨hp₁_ndvd, hp₂_ndvd⟩, hw₁, hw₂⟩
  · exact ⟨p₂, p₁, w₂, w₁, ⟨hp₂, hp₁⟩, ⟨hp₂_ge5, hgt⟩, ⟨hp₂_ndvd, hp₁_ndvd⟩, hw₂, hw₁⟩
end TemperedU3Hecke
/-! ### 3. Bellaïche–Chenevier & Rogawski Reducible $U(3)$ Eisenstein Cuspidal Congruence -/
section EisensteinCuspidalCongruence
universe u

/-- Canonical cleared-denominator split-prime Hecke trace sequence `A : ℕ → 𝓞 K` extracted from a
definite $U(3)$ Frobenius trace family `c₁ : HeightOneSpectrum (𝓞 E) → 𝓞 K` at weight `e`. -/
def heckeTraceOfSplitCoeff {E : Type*} [Field E] [NumberField E]
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (e : ℕ)
    (c₁ : HeightOneSpectrum (𝓞 E) → 𝓞 K) (q : ℕ) : 𝓞 K :=
  @dite (𝓞 K) (∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q)
    (Classical.propDecidable _)
    (fun hw ↦ (q : 𝓞 K) ^ (e - 1) * c₁ (Classical.choose hw))
    (fun _ ↦ 3 * (q : 𝓞 K) ^ e)

/-- Definitional expansion of `heckeTraceOfSplitCoeff`. -/
theorem heckeTraceOfSplitCoeff_def {E : Type*} [Field E] [NumberField E]
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (e : ℕ)
    (c₁ : HeightOneSpectrum (𝓞 E) → 𝓞 K) (q : ℕ) :
    heckeTraceOfSplitCoeff e c₁ q =
      @dite (𝓞 K) (∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q)
        (Classical.propDecidable _)
        (fun hw ↦ (q : 𝓞 K) ^ (e - 1) * c₁ (Classical.choose hw))
        (fun _ ↦ 3 * (q : 𝓞 K) ^ e) := by rfl

/-- **Ramanujan Temperedness of Extracted Split Hecke Traces**: if `c₁` satisfies unit-circle
degree-$3$ Satake purity at all primes $q \nmid 2 N$ admitting a split prime $w$ of norm $q$ in
$\mathcal{O}_E$, then `heckeTraceOfSplitCoeff e c₁` satisfies `IsTemperedU3HeckeEigenvalues N e`. -/
theorem isTemperedU3HeckeEigenvalues_heckeTraceOfSplitCoeff
    {E : Type*} [Field E] [NumberField E]
    {N e : ℕ}
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (c₁ : HeightOneSpectrum (𝓞 E) → 𝓞 K)
    (hram : ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
      ∀ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q →
        ∃ α : Fin 3 → ℂ, ∏ i, α i = 1 ∧ (∀ i, ‖α i‖ = 1) ∧
          φ (algebraMap (𝓞 K) K ((q : 𝓞 K) ^ (e - 1) * c₁ w)) =
            (q : ℂ) ^ e * ∑ i : Fin 3, α i) :
    IsTemperedU3HeckeEigenvalues N e (heckeTraceOfSplitCoeff e c₁) := by
  classical
  intro φ q hq hqN
  by_cases hw : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q
  · obtain ⟨α, hα_det, hα_norm, htr⟩ :=
      hram φ hq hqN (Classical.choose hw) (Classical.choose_spec hw)
    refine ⟨α, hα_det, hα_norm, ?_⟩
    rw [heckeTraceOfSplitCoeff_def]
    simpa only [hw, ↓reduceDIte] using htr
  · refine ⟨fun _ ↦ 1, by simp, fun _ ↦ norm_one, ?_⟩
    rw [heckeTraceOfSplitCoeff_def]
    simp only [hw, ↓reduceDIte, map_mul, map_pow, map_natCast, map_ofNat, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    ring

/-- **Split-Packet Congruence Factorization (`trivialU3HeckeTrace`)**: for the split diagonal
rational Hecke trace `trivialU3HeckeTrace e` ($1 \oplus 1 \oplus 1$, zero off-diagonal extension
class), `eisensteinCongruenceElt e (trivialU3HeckeTrace e) 1 q = -(((q : 𝓞 ℚ) ^ e - 1) ^ 2)`. -/
theorem eisensteinCongruenceElt_trivial_eq_neg_sq (e q : ℕ) :
    eisensteinCongruenceElt e (trivialU3HeckeTrace e) 1 q = -(((q : 𝓞 ℚ) ^ e - 1) ^ 2) := by
  rw [eisensteinCongruenceElt_def, trivialU3HeckeTrace_def]
  simp only [Units.val_one, inv_one, mul_one]
  ring

/-- **Bellaïche–Chenevier Two-Block GMA Reducibility Bound into `plusTateShafarevich`**
(J. Bellaïche and G. Chenevier, *Astérisque* **324** (2009), Theorem 1.5.7 & Ch. 9): for any
two-block generalized matrix algebra over $\mathbb{Z}_\ell$ whose off-diagonal extension kernels
inject $\mathbb{Z}_\ell$-linearly into `plusTateShafarevich ℓ E S hSℓ e`, the reducibility
quotient length `Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ I)` is bounded above by twice the
$\mathbb{Z}_\ell$-length of `plusTateShafarevich ℓ E S hSℓ e`. -/
theorem bellaiche_chenevier_u3_gma_reducibility_le_plusSha
    (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (A : Type*) [Ring A] [Algebra ℤ_[ℓ] A]
    (ψ : Fin 2 → (A →ₐ[ℤ_[ℓ]] Matrix (Fin 1) (Fin 1) ℤ_[ℓ]))
    (hψ : ∀ j : Fin 2, Function.Surjective (ψ j))
    (g : ℕ) (Rel : Submodule A (Fin g → A)) (I : Ideal ℤ_[ℓ])
    (hI : ∀ (n : ℕ) (θ : Fin n → Fin g → Fin g → A), (∀ k p, θ k p ∈ Rel) →
      ∀ m : Fin n →₀ ℕ,
        (∏ j : Fin 2, Matrix.det (Matrix.of fun (pa qb : Fin g × Fin 1) ↦
          ∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ_[ℓ]) *
            MvPolynomial.C (ψ j (θ k pa.1 qb.1) pa.2 qb.2))).coeff m ∈ I)
    (ι : ∀ j : Fin 2,
      ↥(⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matDvrDivMod (ψ j (θ q))).comp
        (LinearMap.proj q : (Fin g → DvrDivMod ℤ_[ℓ] 1) →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1))) →ₗ[ℤ_[ℓ]]
        plusTateShafarevich ℓ E S hSℓ e)
    (hι : ∀ j : Fin 2, Function.Injective (ι j)) :
    Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ I) ≤
      2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) := by
  have hgma := dvr_gma_congruence_length_le ℤ_[ℓ] A (Fin 2) (fun _ ↦ 1) ψ hψ g Rel I hI
  refine hgma.trans ?_
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (Module.length_le_of_injective (ι 0) (hι 0))
    (Module.length_le_of_injective (ι 1) (hι 1))
end EisensteinCuspidalCongruence
/-! ### 4. DVR Length-vs-Cardinality, Finiteness, and Uniform Multi-Prime Plus Sha Bounds -/
section PlusShaLogSumCorollaries
/-- **DVR length-to-cardinality inequality over `ℤ_[ℓ]` under standard Lean axioms**: for every
prime `ℓ` and finite `ℤ_[ℓ]`-module `M`, `ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] M) ≤ Nat.card M`. -/
theorem padicInt_pow_length_le_natCard (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite M] :
    ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] M) ≤ Nat.card M := by
  have _ : IsArtinian ℤ_[ℓ] M := inferInstance
  have _ : IsNoetherian ℤ_[ℓ] M := isNoetherian_iff.mpr inferInstance
  have hfin_len : IsFiniteLength ℤ_[ℓ] M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨s, hs₁, hs₂⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin_len
  have hlen_eq : ENat.toNat (Module.length ℤ_[ℓ] M) = s.length := by
    rw [← Module.length_compositionSeries s hs₁ hs₂, ENat.toNat_natCast]
  rw [hlen_eq]
  have hchain : ∀ k : ℕ, (hk : k ≤ s.length) → ℓ ^ k ≤ Nat.card (s ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_zero]
      exact Nat.one_le_of_lt Nat.card_pos
    | succ k ih =>
      intro hk
      let N₁ : Submodule ℤ_[ℓ] M := s ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      let N₂ : Submodule ℤ_[ℓ] M := s ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hstep : N₁ < N₂ := (s.step ⟨k, hk⟩).lt
      obtain ⟨x, hx₂, hx₁⟩ := IsConcreteLE.exists_of_lt hstep
      let K : Submodule ℤ_[ℓ] N₂ := N₁.comap N₂.subtype
      let _ : Finite N₂ := Subtype.finite
      let _ : Finite (N₂ ⧸ K) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective K)
      have hcard_K : Nat.card K = Nat.card N₁ :=
        Nat.card_congr
          { toFun := fun y ↦ ⟨y.1.1, y.2⟩
            invFun := fun z ↦ ⟨⟨z.1, hstep.le z.2⟩, z.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hprod_N₂ : Nat.card (N₂ ⧸ K) * Nat.card K = Nat.card N₂ :=
        K.toAddSubgroup.index_mul_card
      let y : N₂ ⧸ K := Submodule.Quotient.mk ⟨x, hx₂⟩
      have hy0 : y ≠ 0 := by
        rw [Ne, Submodule.Quotient.mk_eq_zero]
        exact hx₁
      have hy_fin : IsOfFinAddOrder y := isOfFinAddOrder_of_finite y
      let d : ℕ := addOrderOf y
      have hd_pos : 0 < d := addOrderOf_pos_iff.mpr hy_fin
      have hd_ne1 : d ≠ 1 := fun hd1 ↦ by
        have hdy : d • y = 0 := addOrderOf_nsmul_eq_zero y
        rw [hd1, one_nsmul] at hdy
        exact hy0 hdy
      let q : ℕ := d.minFac
      have hq : q.Prime := Nat.minFac_prime hd_ne1
      have hq_dvd : q ∣ d := d.minFac_dvd
      let z : N₂ ⧸ K := (d / q) • y
      have hdiv_pos : 0 < d / q := Nat.div_pos (Nat.le_of_dvd hd_pos hq_dvd) hq.pos
      have hdiv_lt : d / q < d := Nat.div_lt_self hd_pos hq.one_lt
      have hz0 : z ≠ 0 := fun hz ↦
        not_lt_of_ge (addOrderOf_le_of_nsmul_eq_zero hdiv_pos hz) hdiv_lt
      have hqz0 : (q : ℤ_[ℓ]) • z = 0 := by
        rw [Nat.cast_smul_eq_nsmul, ← mul_nsmul', Nat.mul_div_cancel' hq_dvd]
        exact addOrderOf_nsmul_eq_zero y
      have hq_eq_ℓ : q = ℓ := by
        by_contra hne
        have hnot_dvd : ¬ (ℓ ∣ q) :=
          fun hdvd ↦ hne ((Nat.prime_dvd_prime_iff_eq hℓ.out hq).mp hdvd).symm
        have hunit : IsUnit (q : ℤ_[ℓ]) :=
          PadicInt.isUnit_iff.mpr
            (PadicInt.norm_natCast_eq_one_iff.mpr (hℓ.out.coprime_iff_not_dvd.mpr hnot_dvd))
        obtain ⟨u, hu⟩ := hunit
        have huz : u • z = 0 := by
          change (u : ℤ_[ℓ]) • z = 0
          rwa [hu]
        exact hz0 (by simpa using congrArg (u⁻¹ • ·) huz)
      have hℓ_dvd_d : ℓ ∣ d := by rwa [← hq_eq_ℓ]
      have hℓ_dvd_card : ℓ ∣ Nat.card (N₂ ⧸ K) :=
        dvd_trans hℓ_dvd_d (addOrderOf_dvd_natCard y)
      have hℓ_le : ℓ ≤ Nat.card (N₂ ⧸ K) := Nat.le_of_dvd Nat.card_pos hℓ_dvd_card
      calc ℓ ^ (k + 1) = ℓ * ℓ ^ k := pow_succ' ℓ k
        _ ≤ Nat.card (N₂ ⧸ K) * Nat.card N₁ :=
            Nat.mul_le_mul hℓ_le (ih (Nat.le_of_succ_le hk))
        _ = Nat.card N₂ := by rw [← hcard_K, hprod_N₂]
  exact (hchain s.length le_rfl).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- **Finiteness of Plus Shafarevich–Tate $\mathbb{Z}_\ell$-Length** whenever the ambient
$S$-ramified Shafarevich–Tate group is finite. -/
theorem length_plusTateShafarevich_ne_top (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    [Finite (unramifiedOutsideTateShafarevich
      ℓ E S hSℓ (-(e : ℤ)))] :
    Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤ := by
  have _ : Finite (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
    Finite.of_equiv _ (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).symm.toEquiv
  have _ : Finite (plusTateShafarevich ℓ E S hSℓ e) := Subtype.finite
  have _ : IsArtinian ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) := inferInstance
  have _ : IsNoetherian ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) :=
    isNoetherian_iff.mpr inferInstance
  exact Module.length_ne_top

/-- **Logarithmic `plusTateShafarevich` Length versus Ambient Shafarevich–Tate Cardinality**:
whenever the ambient `unramifiedOutsideTateShafarevich` group is finite,
`log ℓ * len(plusTateShafarevich) ≤ log |unramifiedOutsideTateShafarevich|`. -/
theorem log_mul_length_plusTateShafarevich_le_log_card
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    [Finite (unramifiedOutsideTateShafarevich
      ℓ E S hSℓ (-(e : ℤ)))] :
    Real.log (ℓ : ℝ) *
        (ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) : ℝ) ≤
      Real.log (Nat.card
        (unramifiedOutsideTateShafarevich
          ℓ E S hSℓ (-(e : ℤ))) : ℝ) := by
  have _ : Finite (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
    Finite.of_equiv _
      (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).symm.toEquiv
  have _ : Finite (plusTateShafarevich ℓ E S hSℓ e) := Subtype.finite
  set len := ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e))
  have hpow_le : ℓ ^ len ≤
      Nat.card (unramifiedOutsideTateShafarevich
        ℓ E S hSℓ (-(e : ℤ))) := by
    calc ℓ ^ len
        ≤ Nat.card (plusTateShafarevich ℓ E S hSℓ e) :=
          padicInt_pow_length_le_natCard ℓ _
      _ ≤ Nat.card (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (unramifiedOutsideTateShafarevich
            ℓ E S hSℓ (-(e : ℤ))) :=
          Nat.card_congr
            (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).toEquiv
  have hpow_pos : (0 : ℝ) < ((ℓ ^ len : ℕ) : ℝ) := by exact_mod_cast pow_pos hℓ.out.pos len
  have hpow_le_r : ((ℓ ^ len : ℕ) : ℝ) ≤
      (Nat.card (unramifiedOutsideTateShafarevich
        ℓ E S hSℓ (-(e : ℤ))) : ℝ) := by
    exact_mod_cast hpow_le
  have hlog := Real.log_le_log hpow_pos hpow_le_r
  rwa [Nat.cast_pow, Real.log_pow, mul_comm] at hlog
end PlusShaLogSumCorollaries
/-! ### 5. Weight-Zero Sharpness Counterexample and $\mathbb{Q}(\zeta_4)$ Joint Non-Vacuity -/
section SharpnessAndNonVacuity
/-- **Weight-Zero Vanishing of the Trivial Eisenstein Congruence Element**. -/
theorem eisensteinCongruenceElt_trivial_zero_eq_zero (q : ℕ) :
    eisensteinCongruenceElt 0 (trivialU3HeckeTrace 0) 1 q = 0 := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 ℚ) ℚ (eisensteinCongruenceElt 0 (trivialU3HeckeTrace 0) 1 q) = 0
  rw [eisensteinCongruenceElt_def, trivialU3HeckeTrace_def]
  simp only [pow_zero, mul_one, Units.val_one, inv_one, map_sub, map_add, map_one, map_ofNat]
  norm_num

/-- **Weight-Zero Sharpness Counterexample** refuting boundedness of $m$ at $e = 0$. -/
theorem not_exists_bound_of_eisenstein_congruence_weight_zero (N : ℕ) :
    ∃ A : ℕ → 𝓞 ℚ, IsTemperedU3HeckeEigenvalues N 0 A ∧
      ¬ ∃ B : ℕ, ∀ (m : ℕ), 1 ≤ m →
        (∀ (ℓ : ℕ) (𝔭 : HeightOneSpectrum (𝓞 ℚ)), (ℓ : 𝓞 ℚ) ∈ 𝔭.asIdeal →
          ∀ q : ℕ, eisensteinCongruenceElt 0 A 1 q ∈ 𝔭.asIdeal ^ ((m + 1) / 2)) →
        m ≤ B := by
  refine ⟨trivialU3HeckeTrace 0, isTemperedU3HeckeEigenvalues_trivial N 0, fun ⟨B, hB⟩ ↦ ?_⟩
  have hle : B + 1 ≤ B := hB (B + 1) (by omega) fun _ 𝔭 _ _ ↦ by
    rw [eisensteinCongruenceElt_trivial_zero_eq_zero]
    exact (𝔭.asIdeal ^ ((B + 1 + 1) / 2)).zero_mem
  omega

/-- **Joint Hypothesis Non-Vacuity Witness on `CyclotomicField 4 ℚ`**. -/
theorem cyclotomicField_four_cm_discr_and_prime_thirteen :
    let E := CyclotomicField 4 ℚ
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let S := primesAboveSet E 40
    (IsCMField E ∧ IsAbelianGalois ℚ E ∧ (NumberField.discr E).natAbs ∣ 4) ∧
      (2 * 1 + 1 < 5 ∧ ¬ (5 ∣ 2 * 4)) ∧
      (S.Finite ∧ primesAboveSet E 5 ⊆ S ∧ primesAboveSet E (2 * 4) ⊆ S) ∧
      (∃ w : HeightOneSpectrum (𝓞 E),
        Nat.Prime 13 ∧ ¬ (13 ∣ 2 * 4 * 5) ∧ Ideal.absNorm w.asIdeal = 13) ∧
      eisensteinCongruenceElt 1 (trivialU3HeckeTrace 1) 1 13 ≠ 0 := by
  let E := CyclotomicField 4 ℚ
  have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ E := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hirr4 : Irreducible (Polynomial.cyclotomic 4 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hcm : IsCMField E := NumberField.IsCMField.of_cyclotomicField 4 (by omega)
  have _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {4} ℚ E
  have _ : IsMulCommutative (E ≃ₐ[ℚ] E) :=
    ⟨⟨fun f g ↦ (IsCyclotomicExtension.autEquivPow E hirr4).injective
      (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hab : IsAbelianGalois ℚ E := {}
  have hdiscr_abs : (NumberField.discr E).natAbs = 4 := by
    have hpf : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_pow _ (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two]
    have htot4 : Nat.totient 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.totient_prime_pow Nat.prime_two (by omega)]
      norm_num
    rw [IsCyclotomicExtension.Rat.natAbs_discr 4 E, hpf, Finset.prod_singleton, htot4]
    norm_num
  let ζ : E := IsCyclotomicExtension.zeta 4 ℚ E
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ E
  have hζ_sq : ζ ^ 2 = -1 := by
    have h4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
      calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
        _ = 1 - 1 := by rw [hζ.pow_eq_one]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp h4 with hsub | hadd
    · exact absurd (sub_eq_zero.mp hsub) (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    · exact eq_neg_of_add_eq_zero_left hadd
  let α : 𝓞 E := 2 + 3 * ⟨ζ, hζ.isIntegral (by norm_num)⟩
  have hnorm_α : Algebra.norm ℚ (α : E) = 13 := by
    apply (algebraMap ℚ E).injective
    rw [Algebra.norm_eq_prod_automorphisms ℚ (α : E),
      ← (IsCyclotomicExtension.autEquivPow E hirr4).symm.toEquiv.prod_comp]
    have hne1m1 : (1 : (ZMod 4)ˣ) ≠ -1 := fun h ↦ by
      have hv : ((1 : (ZMod 4)ˣ) : ZMod 4).val = ((-1 : (ZMod 4)ˣ) : ZMod 4).val :=
        congrArg (fun u : (ZMod 4)ˣ ↦ (u : ZMod 4).val) h
      have hv1 : ((1 : (ZMod 4)ˣ) : ZMod 4).val = 1 := rfl
      have hvm1 : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := rfl
      omega
    have huniv : (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hlt : (u : ZMod 4).val < 4 := ZMod.val_lt (u : ZMod 4)
      have hu_unit : IsUnit (((u : ZMod 4).val : ZMod 4)) := by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit
      have hcop : Nat.Coprime (u : ZMod 4).val 4 := (ZMod.isUnit_iff_coprime _ 4).mp hu_unit
      have hnd2 : ¬ (2 ∣ (u : ZMod 4).val) := fun h2 ↦ by
        have hg : 2 ∣ Nat.gcd (u : ZMod 4).val 4 := Nat.dvd_gcd h2 (by norm_num)
        rw [hcop.gcd_eq_one] at hg
        omega
      rcases (by omega : (u : ZMod 4).val = 1 ∨ (u : ZMod 4).val = 3) with hv1 | hv3
      · left
        exact Units.ext (ZMod.val_injective 4 hv1)
      · right
        exact Units.ext (ZMod.val_injective 4 hv3)
    rw [huniv, Finset.prod_pair hne1m1]
    change ((IsCyclotomicExtension.autEquivPow E hirr4).symm 1 (2 + 3 * ζ)) *
        ((IsCyclotomicExtension.autEquivPow E hirr4).symm (-1) (2 + 3 * ζ)) =
      (algebraMap ℚ E) 13
    simp only [map_add, map_ofNat, map_mul]
    have h1z : (IsCyclotomicExtension.autEquivPow E hirr4).symm 1 ζ = ζ ^ 1 := by
      rw [show ζ = IsCyclotomicExtension.zeta 4 ℚ E from rfl,
        IsCyclotomicExtension.autEquivPow_symm_apply_zeta E hirr4]
      rfl
    have hm1z : (IsCyclotomicExtension.autEquivPow E hirr4).symm (-1) ζ = ζ ^ 3 := by
      rw [show ζ = IsCyclotomicExtension.zeta 4 ℚ E from rfl,
        IsCyclotomicExtension.autEquivPow_symm_apply_zeta E hirr4]
      rfl
    rw [h1z, hm1z, pow_one, show ζ ^ 3 = -ζ by linear_combination ζ * hζ_sq]
    calc (2 + 3 * ζ) * (2 + 3 * -ζ) = 4 - 9 * ζ ^ 2 := by ring
      _ = 4 - 9 * (-1) := by rw [hζ_sq]
      _ = (algebraMap ℚ E) 13 := by norm_num
  have habs_span : Ideal.absNorm (Ideal.span ({α} : Set (𝓞 E))) = 13 := by
    have hnorm_int : Algebra.norm ℤ α = 13 := by
      exact_mod_cast (show (Algebra.norm ℤ α : ℚ) = 13 by rw [Algebra.coe_norm_int, hnorm_α])
    rw [Ideal.absNorm_span_singleton, hnorm_int]
    rfl
  have hspan_ne_top : Ideal.span ({α} : Set (𝓞 E)) ≠ ⊤ := fun htop ↦ by
    rw [htop, Ideal.absNorm_top] at habs_span
    omega
  obtain ⟨w, hw_le⟩ :=
    (HeightOneSpectrum.ideal_ne_top_iff_exists (RingOfIntegers.not_isField E) _).mp hspan_ne_top
  have hw_eq13 : Ideal.absNorm w.asIdeal = 13 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp
      (habs_span ▸ Ideal.absNorm_dvd_absNorm_of_le hw_le)).resolve_left
      (mt Ideal.absNorm_eq_one_iff.mp w.isPrime.ne_top)
  refine ⟨⟨hcm, hab, dvd_of_eq hdiscr_abs⟩, ⟨by omega, by omega⟩,
    ⟨finite_primesAboveSet E (by omega), fun v hv ↦ ?_, fun v hv ↦ ?_⟩,
    ⟨w, by norm_num, by omega, hw_eq13⟩,
    eisensteinCongruenceElt_ne_zero (by omega) (isTemperedU3HeckeEigenvalues_trivial 4 1)
      IsOfFinOrder.one (by norm_num) (by omega) (by omega)⟩
  · rw [mem_primesAboveSet_iff, show ((40 : ℕ) : 𝓞 E) = 8 * ((5 : ℕ) : 𝓞 E) by norm_num]
    exact Ideal.mul_mem_left v.asIdeal 8 (mem_primesAboveSet_iff.mp hv)
  · rw [mem_primesAboveSet_iff,
      show ((40 : ℕ) : 𝓞 E) = ((2 * 4 : ℕ) : 𝓞 E) * 5 by norm_num]
    exact Ideal.mul_mem_right 5 v.asIdeal (mem_primesAboveSet_iff.mp hv)
end SharpnessAndNonVacuity
end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
