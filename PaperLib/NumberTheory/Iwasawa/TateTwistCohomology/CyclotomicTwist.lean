/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Padics.InverseLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist

import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Cyclotomic Character Powers, Twisted $p$-Adic Coefficient Modules, and Short Exact Sequences

This module constructs integer-power continuous $p$-adic characters, their quotient factorizations,
the discrete mod-$p^n$, discrete $p$-divisible, and topological $p$-adic Tate-twist modules in the
universe of a topological group $G$, and their equivariant Bockstein, Kummer–torsion, and
inverse-limit presentations, proved strictly under standard Lean axioms.

Following Serre (*Abelian $l$-adic Representations and Elliptic Curves*, Ch. I), Coates and
Lichtenbaum (*Ann. of Math.* **98** (1973), §1), and Tate (*Invent. Math.* **36** (1976), §2), we
establish:

1. **Integer-power continuous characters and quotient descent**: `charPow`, `quotientChar`
   (modeling descent to unramified-outside-$S$ Galois quotients $G_{F, S} = G_F / H_S$),
   `cyclotomicCharPow`, and `quotientCyclotomicCharPow`.
2. **Twisted coefficient carriers and `TopRep` realizations**: `ModPowTateTwist`,
   `DivisibleTateTwist`, and `PadicTateLine` in the universe of $G$, together with their
   continuous $\mathbb{Z}_p$-module and $G$-action structures, $p$-divisibility, and bundled
   objects `modPowTopRep`, `divisibleTopRep`, and `padicTopRep` in `TopRep ℤ_[p] G`.
3. **Equivariant Bockstein, Kummer–torsion, and inverse-limit presentations**: `modPowReduce`,
   `modPowIncl`, `bocksteinShortExact`, `torsionIncl`, colimit exhaustion `exists_torsionIncl_eq`,
   `kummerTorsionShortExact`, `padicProjModPow`, `padicToInverseLimitEquiv`, and
   `padicToInverseLimitHomeomorph`.

## Main declarations

* `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.charPow`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.quotientChar`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.cyclotomicCharPow`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.quotientCyclotomicCharPow`: integer-power
  continuous characters, quotient factorizations, and cyclotomic specializations.
* `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.DivisibleTateTwist`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.PadicTateLine`: discrete mod-$p^n$, discrete
  $p$-divisible, and topological $p$-adic Tate-twist modules in the universe of $G$.
* `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.modPowTopRep`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.divisibleTopRep`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.padicTopRep`: bundled continuous representations in
  `TopRep ℤ_[p] G`.
* `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.bocksteinShortExact`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.kummerTorsionShortExact`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.exists_torsionIncl_eq`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.padicToInverseLimitEquiv`,
  `PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.padicToInverseLimitHomeomorph`: equivariant short
  exact sequences, colimit exhaustion, and topological inverse-limit presentation.
-/

public section

open TauCeti TauCeti.ContCohomology

namespace PaperLib.NumberTheory.Iwasawa.CyclotomicTwist

universe u

/-! ### 1. Integer-Power Continuous Characters, Quotient Descent, and Cyclotomic Specialization -/

section Characters

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-- The $r$-th integer power $\chi^{(r)} : G \to_{\mathrm{t}*} \mathbb{Z}_p^\times$
($r \in \mathbb{Z}$) of a continuous $p$-adic character
$\chi : G \to_{\mathrm{t}*} \mathbb{Z}_p^\times$. -/
@[expose]
noncomputable def charPow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : G →ₜ* ℤ_[p]ˣ :=
  χ ^ r

/-- Definitional expansion of `charPow`. -/
theorem charPow_def (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : charPow χ r = χ ^ r :=
  (rfl)

/-- Pointwise evaluation of `charPow χ r` at `g : G`. -/
@[simp]
theorem charPow_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (g : G) : charPow χ r g = χ g ^ r :=
  ContinuousMonoidHom.zpow_apply χ r g

/-- At exponent `0`, `charPow χ 0` is the trivial continuous character `1`. -/
@[simp]
theorem charPow_zero (χ : G →ₜ* ℤ_[p]ˣ) : charPow χ 0 = 1 :=
  zpow_zero χ

/-- At exponent `1`, `charPow χ 1` recovers `χ`. -/
@[simp]
theorem charPow_one (χ : G →ₜ* ℤ_[p]ˣ) : charPow χ 1 = χ :=
  zpow_one χ

/-- Exponent addition law $\chi^{(r + s)} = \chi^{(r)} \cdot \chi^{(s)}$. -/
theorem charPow_add (χ : G →ₜ* ℤ_[p]ˣ) (r s : ℤ) :
    charPow χ (r + s) = charPow χ r * charPow χ s :=
  zpow_add χ r s

/-- Exponent negation law $\chi^{(-r)} = (\chi^{(r)})^{-1}$. -/
theorem charPow_neg (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : charPow χ (-r) = (charPow χ r)⁻¹ :=
  zpow_neg χ r

/-- Iterated exponent multiplication law $(\chi^{(r)})^{(s)} = \chi^{(r s)}$. -/
theorem charPow_charPow (χ : G →ₜ* ℤ_[p]ˣ) (r s : ℤ) :
    charPow (charPow χ r) s = charPow χ (r * s) :=
  (zpow_mul χ r s).symm

/-- Precomposition naturality of `charPow` along a continuous group homomorphism. -/
theorem charPow_comp {H : Type*} [Group H] [TopologicalSpace H] (χ : G →ₜ* ℤ_[p]ˣ)
    (φ : H →ₜ* G) (r : ℤ) : (charPow χ r).comp φ = charPow (χ.comp φ) r := by
  ext h
  simp

/-- Descent of a continuous character $\chi : G \to_{\mathrm{t}*} \mathbb{Z}_p^\times$ to a
topological quotient $G / N$ whenever $N \le \ker(\chi)$ (modeling $G_{F, S} = G_F / H_S$). -/
@[expose]
noncomputable def quotientChar (χ : G →ₜ* ℤ_[p]ˣ) (N : Subgroup G) [N.Normal]
    (hN : N ≤ (χ : G →* ℤ_[p]ˣ).ker) : (G ⧸ N) →ₜ* ℤ_[p]ˣ :=
  χ.quotientLift N hN

/-- Evaluation of `quotientChar` on the coset of `g : G`. -/
@[simp]
theorem quotientChar_mk (χ : G →ₜ* ℤ_[p]ˣ) (N : Subgroup G) [N.Normal]
    (hN : N ≤ (χ : G →* ℤ_[p]ˣ).ker) (g : G) :
    quotientChar χ N hN (g : G ⧸ N) = χ g :=
  ContinuousMonoidHom.quotientLift_mk χ N hN g

/-- Composing `quotientChar` with the canonical quotient projection recovers `χ`. -/
@[simp]
theorem quotientChar_comp_quotientMk (χ : G →ₜ* ℤ_[p]ˣ) (N : Subgroup G) [N.Normal]
    (hN : N ≤ (χ : G →* ℤ_[p]ˣ).ker) :
    (quotientChar χ N hN).comp (Subgroup.quotientMkContinuousMonoidHom N) = χ :=
  ContinuousMonoidHom.quotientLift_comp_quotientMk χ N hN

/-- Compatibility of `charPow` with quotient descent along $G \twoheadrightarrow G / N$. -/
theorem charPow_quotientChar_mk (χ : G →ₜ* ℤ_[p]ˣ) (N : Subgroup G) [N.Normal]
    (hN : N ≤ (χ : G →* ℤ_[p]ˣ).ker) (r : ℤ) (g : G) :
    charPow (quotientChar χ N hN) r (g : G ⧸ N) = charPow χ r g := by
  simp

end Characters

section CyclotomicCharacters

/-- The $r$-th integer power $\chi_{p, F}^{(r)} : G_F \to_{\mathrm{t}*} \mathbb{Z}_p^\times$ of the
continuous $p$-adic cyclotomic character of a field $F$. -/
@[expose]
noncomputable def cyclotomicCharPow (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] (r : ℤ) :
    Field.absoluteGaloisGroup F →ₜ* ℤ_[p]ˣ :=
  charPow (continuousLocalCyclotomicCharacter p F) r

/-- Pointwise evaluation of `cyclotomicCharPow p F r` at `σ : G_F`. -/
@[simp]
theorem cyclotomicCharPow_apply (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] (r : ℤ)
    (σ : Field.absoluteGaloisGroup F) :
    cyclotomicCharPow p F r σ = localCyclotomicCharacter p F σ ^ r := by
  simp [cyclotomicCharPow]

/-- Quotient $r$-th cyclotomic character on $G_F / N$ (modeling $G_{F, S}$ when $\chi_{p, F}$
factors through $G_F / N$). -/
@[expose]
noncomputable def quotientCyclotomicCharPow (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    (N : Subgroup (Field.absoluteGaloisGroup F)) [N.Normal]
    (hN : N ≤ (continuousLocalCyclotomicCharacter p F : Field.absoluteGaloisGroup F →* ℤ_[p]ˣ).ker)
    (r : ℤ) : (Field.absoluteGaloisGroup F ⧸ N) →ₜ* ℤ_[p]ˣ :=
  charPow (quotientChar (continuousLocalCyclotomicCharacter p F) N hN) r

/-- Evaluation of `quotientCyclotomicCharPow` on a Galois coset representative `σ : G_F`. -/
@[simp]
theorem quotientCyclotomicCharPow_mk (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    (N : Subgroup (Field.absoluteGaloisGroup F)) [N.Normal]
    (hN : N ≤ (continuousLocalCyclotomicCharacter p F : Field.absoluteGaloisGroup F →* ℤ_[p]ˣ).ker)
    (r : ℤ) (σ : Field.absoluteGaloisGroup F) :
    quotientCyclotomicCharPow p F N hN r (σ : Field.absoluteGaloisGroup F ⧸ N) =
      localCyclotomicCharacter p F σ ^ r := by
  simp [quotientCyclotomicCharPow]

end CyclotomicCharacters

/-! ### 2. Finite-Level, $p$-Divisible, and $p$-Adic Tate-Twist Modules -/

section CarriersAndShortExact

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-- The finite discrete mod-$p^n$ Tate twist $(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ in the universe
of $G$, on which $\mathbb{Z}_p$ acts via `PadicInt.toZModPow n` and $g \in G$ acts by
$\chi(g)^r \bmod p^n$. -/
@[ext]
structure ModPowTateTwist (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) : Type u where
  /-- The underlying residue class in `ZMod (p ^ n)`. -/
  val : ZMod (p ^ n)

namespace ModPowTateTwist

variable (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)

/-- Additive group structure on `ModPowTateTwist χ r n` induced from `ZMod (p ^ n)`. -/
@[expose, instance_reducible]
def instAddCommGroup : AddCommGroup (ModPowTateTwist χ r n) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

attribute [local instance] instAddCommGroup

/-- Additive equivalence forgetting the twisted $G$-action on `ModPowTateTwist χ r n`. -/
@[expose]
def toZModAddEquiv : ModPowTateTwist χ r n ≃+ ZMod (p ^ n) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem toZModAddEquiv_apply (x : ModPowTateTwist χ r n) :
    toZModAddEquiv χ r n x = x.val :=
  (rfl)

@[simp]
theorem toZModAddEquiv_symm_apply (a : ZMod (p ^ n)) :
    (toZModAddEquiv χ r n).symm a = ⟨a⟩ :=
  (rfl)

@[simp] theorem val_zero : (0 : ModPowTateTwist χ r n).val = 0 := (rfl)

@[simp] theorem val_add (x y : ModPowTateTwist χ r n) : (x + y).val = x.val + y.val := (rfl)

@[simp] theorem val_neg (x : ModPowTateTwist χ r n) : (-x).val = -x.val := (rfl)

@[simp] theorem val_sub (x y : ModPowTateTwist χ r n) : (x - y).val = x.val - y.val := (rfl)

@[simp]
theorem val_nsmul (k : ℕ) (x : ModPowTateTwist χ r n) : (k • x).val = k • x.val :=
  map_nsmul (toZModAddEquiv χ r n) k x

@[simp]
theorem val_zsmul (k : ℤ) (x : ModPowTateTwist χ r n) : (k • x).val = k • x.val :=
  map_zsmul (toZModAddEquiv χ r n) k x

/-- Discrete topology on `ModPowTateTwist χ r n`. -/
@[expose, instance_reducible]
def instTopologicalSpace : TopologicalSpace (ModPowTateTwist χ r n) := ⊥

attribute [local instance] instTopologicalSpace

/-- Discreteness witness for `ModPowTateTwist χ r n`. -/
theorem instDiscreteTopology : DiscreteTopology (ModPowTateTwist χ r n) := ⟨rfl⟩

attribute [local instance] instDiscreteTopology

/-- Topological additive group structure on discrete `ModPowTateTwist χ r n`. -/
theorem instIsTopologicalAddGroup : IsTopologicalAddGroup (ModPowTateTwist χ r n) :=
  isTopologicalAddGroup_of_discreteTopology

attribute [local instance] instIsTopologicalAddGroup

/-- Finiteness of `ModPowTateTwist χ r n`. -/
theorem instFinite : Finite (ModPowTateTwist χ r n) :=
  Finite.of_equiv _ (toZModAddEquiv χ r n).symm.toEquiv

attribute [local instance] instFinite

/-- Triviality of `ModPowTateTwist χ r 0`. -/
theorem instSubsingletonZero : Subsingleton (ModPowTateTwist χ r 0) :=
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  (toZModAddEquiv χ r 0).toEquiv.subsingleton

attribute [local instance] instSubsingletonZero

/-- Scalar action of `ℤ_[p]` on `ModPowTateTwist χ r n` via truncation modulo `p ^ n`. -/
@[expose, instance_reducible]
noncomputable def instSMulPadicInt : SMul ℤ_[p] (ModPowTateTwist χ r n) where
  smul c x := ⟨PadicInt.toZModPow n c * x.val⟩

attribute [local instance] instSMulPadicInt

@[simp]
theorem val_padicSMul (c : ℤ_[p]) (x : ModPowTateTwist χ r n) :
    (c • x).val = PadicInt.toZModPow n c * x.val :=
  (rfl)

/-- Module structure over `ℤ_[p]` on `ModPowTateTwist χ r n`. -/
@[expose, instance_reducible]
noncomputable def instModulePadicInt : Module ℤ_[p] (ModPowTateTwist χ r n) where
  one_smul x := ModPowTateTwist.ext (by simp)
  mul_smul a b x := ModPowTateTwist.ext (by simp [mul_assoc])
  smul_zero c := ModPowTateTwist.ext (by simp)
  smul_add c x y := ModPowTateTwist.ext (by simp [mul_add])
  add_smul a b x := ModPowTateTwist.ext (by simp [add_mul])
  zero_smul x := ModPowTateTwist.ext (by simp)

attribute [local instance] instModulePadicInt

/-- Joint continuity of the `ℤ_[p]`-action on discrete `ModPowTateTwist χ r n`. -/
theorem instContinuousSMulPadicInt : ContinuousSMul ℤ_[p] (ModPowTateTwist χ r n) where
  continuous_smul :=
    continuous_prod_of_discrete_right.mpr fun x ↦
      (continuous_of_discreteTopology (f := fun a : ZMod (p ^ n) ↦
        (⟨a * x.val⟩ : ModPowTateTwist χ r n))).comp (PadicInt.continuous_toZModPow n)

attribute [local instance] instContinuousSMulPadicInt

/-- Twisted `G`-action on `ModPowTateTwist χ r n` via `charPow χ r`. -/
@[expose, instance_reducible]
noncomputable def instSMulG : SMul G (ModPowTateTwist χ r n) where
  smul g x := ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) • x

attribute [local instance] instSMulG

/-- Unfolding of the `G`-action on `ModPowTateTwist χ r n` in terms of `ℤ_[p]`-scalars. -/
theorem smul_def (g : G) (x : ModPowTateTwist χ r n) :
    g • x = ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) • x :=
  (rfl)

@[simp]
theorem val_smul (g : G) (x : ModPowTateTwist χ r n) :
    (g • x).val = charScalar (charPow χ r) n g * x.val := by
  simp [smul_def]

/-- Distributive `G`-action on `ModPowTateTwist χ r n`. -/
@[expose, instance_reducible]
noncomputable def instDistribMulActionG : DistribMulAction G (ModPowTateTwist χ r n) where
  one_smul x := by rw [smul_def, map_one, Units.val_one, one_smul]
  mul_smul g h x := by rw [smul_def, smul_def, smul_def, map_mul, Units.val_mul, mul_smul]
  smul_zero g := by rw [smul_def, smul_zero]
  smul_add g x y := by rw [smul_def, smul_def, smul_def, smul_add]

attribute [local instance] instDistribMulActionG

/-- Commutativity of the `G`-action and `ℤ_[p]`-scalar multiplication on `ModPowTateTwist`. -/
theorem instSMulCommClassGPadicInt : SMulCommClass G ℤ_[p] (ModPowTateTwist χ r n) where
  smul_comm g c x := ModPowTateTwist.ext (by simp [mul_left_comm])

attribute [local instance] instSMulCommClassGPadicInt

/-- Continuity of the `G`-action on `ModPowTateTwist χ r n`. -/
theorem instContinuousSMulG : ContinuousSMul G (ModPowTateTwist χ r n) where
  continuous_smul :=
    show Continuous fun q : G × ModPowTateTwist χ r n ↦
        ((charPow χ r q.1 : ℤ_[p]ˣ) : ℤ_[p]) • q.2 from
      ((Units.continuous_val.comp (charPow χ r).continuous).comp continuous_fst).smul
        continuous_snd

attribute [local instance] instContinuousSMulG

/-- Equivariant additive equivalence with `TauCeti.ZModTwist (charPow χ r) n`. -/
@[expose]
def equivZModTwist : ModPowTateTwist χ r n ≃+ ZModTwist (charPow χ r) n where
  toFun x := ⟨x.val⟩
  invFun x := ⟨x.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem equivZModTwist_smul (g : G) (x : ModPowTateTwist χ r n) :
    equivZModTwist χ r n (g • x) = g • equivZModTwist χ r n x :=
  ZModTwist.ext (val_smul χ r n g x)

/-- Every element of `ModPowTateTwist χ r n` is annihilated by $p^n$. -/
@[simp]
theorem pow_nsmul_eq_zero (x : ModPowTateTwist χ r n) : p ^ n • x = 0 :=
  (toZModAddEquiv χ r n).injective <| by
    rw [map_nsmul, map_zero, toZModAddEquiv_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end ModPowTateTwist

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG

/-- The discrete $p$-divisible Tate twist $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$ in the universe of
$G$, with underlying $\mathbb{Z}_p$-module `ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])` and $G$ acting via
$\chi(g)^r$. -/
@[ext]
structure DivisibleTateTwist (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Type u where
  /-- The underlying coset in $\mathbb{Q}_p / \mathbb{Z}_p$. -/
  val : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

namespace DivisibleTateTwist

variable (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)

/-- Additive group structure on `DivisibleTateTwist χ r`. -/
@[expose, instance_reducible]
noncomputable def instAddCommGroup : AddCommGroup (DivisibleTateTwist χ r) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

attribute [local instance] instAddCommGroup

/-- Additive equivalence between `DivisibleTateTwist χ r` and $\mathbb{Q}_p / \mathbb{Z}_p$. -/
@[expose]
noncomputable def toQuotientAddEquiv :
    DivisibleTateTwist χ r ≃+ (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem val_zero : (0 : DivisibleTateTwist χ r).val = 0 := (rfl)

@[simp] theorem val_add (x y : DivisibleTateTwist χ r) : (x + y).val = x.val + y.val := (rfl)

@[simp] theorem val_neg (x : DivisibleTateTwist χ r) : (-x).val = -x.val := (rfl)

@[simp] theorem val_sub (x y : DivisibleTateTwist χ r) : (x - y).val = x.val - y.val := (rfl)

@[simp]
theorem val_nsmul (k : ℕ) (x : DivisibleTateTwist χ r) : (k • x).val = k • x.val :=
  map_nsmul (toQuotientAddEquiv χ r) k x

/-- Scalar multiplication by `ℤ_[p]` on `DivisibleTateTwist χ r`. -/
@[expose, instance_reducible]
noncomputable def instSMulPadicInt : SMul ℤ_[p] (DivisibleTateTwist χ r) where
  smul c x := ⟨c • x.val⟩

attribute [local instance] instSMulPadicInt

@[simp]
theorem val_padicSMul (c : ℤ_[p]) (x : DivisibleTateTwist χ r) :
    (c • x).val = c • x.val :=
  (rfl)

/-- Module structure over `ℤ_[p]` on `DivisibleTateTwist χ r`. -/
@[expose, instance_reducible]
noncomputable def instModulePadicInt : Module ℤ_[p] (DivisibleTateTwist χ r) where
  one_smul x := DivisibleTateTwist.ext (one_smul ℤ_[p] x.val)
  mul_smul a b x := DivisibleTateTwist.ext (mul_smul a b x.val)
  smul_zero c := DivisibleTateTwist.ext (smul_zero c)
  smul_add c x y := DivisibleTateTwist.ext (smul_add c x.val y.val)
  add_smul a b x := DivisibleTateTwist.ext (add_smul a b x.val)
  zero_smul x := DivisibleTateTwist.ext (zero_smul ℤ_[p] x.val)

attribute [local instance] instModulePadicInt

/-- Discrete topology on `DivisibleTateTwist χ r`. -/
@[expose, instance_reducible]
def instTopologicalSpace : TopologicalSpace (DivisibleTateTwist χ r) := ⊥

attribute [local instance] instTopologicalSpace

/-- Discreteness witness for `DivisibleTateTwist χ r`. -/
theorem instDiscreteTopology : DiscreteTopology (DivisibleTateTwist χ r) := ⟨rfl⟩

attribute [local instance] instDiscreteTopology

/-- Topological additive group structure on discrete `DivisibleTateTwist χ r`. -/
theorem instIsTopologicalAddGroup :
    IsTopologicalAddGroup (DivisibleTateTwist χ r) :=
  isTopologicalAddGroup_of_discreteTopology

attribute [local instance] instIsTopologicalAddGroup

/-- Every element of $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$ is annihilated by $p^n$ for some
$n \in \mathbb{N}$. -/
theorem exists_pow_nsmul_eq_zero (z : DivisibleTateTwist χ r) : ∃ n : ℕ, p ^ n • z = 0 := by
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.val
  by_cases hq0 : q = 0
  · refine ⟨0, DivisibleTateTwist.ext ?_⟩
    rw [val_nsmul, pow_zero, one_smul, ← hq, hq0, Submodule.Quotient.mk_zero, val_zero]
  · obtain ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul hq0
    let n : ℕ := q.valuation.natAbs
    refine ⟨n, DivisibleTateTwist.ext ?_⟩
    change p ^ n • z.val = 0
    rw [← hq, ← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hvn : 0 ≤ (n : ℤ) + q.valuation := by
      have habs : -q.valuation ≤ |q.valuation| := neg_le_abs q.valuation
      have hcast : (n : ℤ) = |q.valuation| := Int.natCast_natAbs q.valuation
      omega
    lift (n : ℤ) + q.valuation to ℕ using hvn with k hk
    refine Submodule.mem_one.mpr ⟨(p : ℤ_[p]) ^ k * (u : ℤ_[p]), ?_⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    change (((p : ℤ_[p]) ^ k * (u : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = p ^ n • q
    calc (((p : ℤ_[p]) ^ k * (u : ℤ_[p]) : ℤ_[p]) : ℚ_[p])
        = (p : ℚ_[p]) ^ (k : ℤ) * (u : ℚ_[p]) := by push_cast; rw [zpow_natCast]
      _ = (p : ℚ_[p]) ^ ((n : ℤ) + q.valuation) * (u : ℚ_[p]) := by rw [← hk]
      _ = (p : ℚ_[p]) ^ n * ((p : ℚ_[p]) ^ q.valuation * (u : ℚ_[p])) := by
          rw [zpow_add₀ hp0, zpow_natCast, mul_assoc]
      _ = p ^ n • q := by rw [← hu, nsmul_eq_mul, Nat.cast_pow]

/-- Continuity of the `ℤ_[p]`-action on discrete `DivisibleTateTwist χ r`. -/
theorem instContinuousSMulPadicInt : ContinuousSMul ℤ_[p] (DivisibleTateTwist χ r) where
  continuous_smul := by
    refine continuous_prod_of_discrete_right.mpr fun z ↦ ?_
    obtain ⟨n, hn⟩ := exists_pow_nsmul_eq_zero χ r z
    have hker : ∀ a b : ℤ_[p], PadicInt.toZModPow n a = PadicInt.toZModPow n b →
        a • z = b • z := by
      intro a b hab
      obtain ⟨d, hd⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub n).mp hab.symm
      rw [← sub_eq_zero, ← sub_smul, hd, mul_comm, mul_smul, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul, hn, smul_zero]
    let f : ZMod (p ^ n) → DivisibleTateTwist χ r := fun m ↦ (m.val : ℤ_[p]) • z
    have hf : (fun c : ℤ_[p] ↦ c • z) = f ∘ PadicInt.toZModPow n := by
      funext c
      refine hker c (PadicInt.toZModPow n c).val ?_
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      rw [map_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
    rw [hf]
    exact continuous_of_discreteTopology.comp (PadicInt.continuous_toZModPow n)

attribute [local instance] instContinuousSMulPadicInt

/-- Twisted `G`-action on `DivisibleTateTwist χ r` via `charPow χ r`. -/
@[expose, instance_reducible]
noncomputable def instSMulG : SMul G (DivisibleTateTwist χ r) where
  smul g z := ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) • z

attribute [local instance] instSMulG

/-- Unfolding of the `G`-action on `DivisibleTateTwist χ r`. -/
theorem smul_def (g : G) (z : DivisibleTateTwist χ r) :
    g • z = ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) • z :=
  (rfl)

/-- Distributive `G`-action on `DivisibleTateTwist χ r`. -/
@[expose, instance_reducible]
noncomputable def instDistribMulActionG : DistribMulAction G (DivisibleTateTwist χ r) where
  one_smul z := by rw [smul_def, map_one, Units.val_one, one_smul]
  mul_smul g h z := by rw [smul_def, smul_def, smul_def, map_mul, Units.val_mul, mul_smul]
  smul_zero g := by rw [smul_def, smul_zero]
  smul_add g x y := by rw [smul_def, smul_def, smul_def, smul_add]

attribute [local instance] instDistribMulActionG

/-- Commutativity of the `G`-action and `ℤ_[p]`-scalars on `DivisibleTateTwist χ r`. -/
theorem instSMulCommClassGPadicInt : SMulCommClass G ℤ_[p] (DivisibleTateTwist χ r) where
  smul_comm g c z := by rw [smul_def, smul_def, smul_smul, mul_comm, smul_smul]

attribute [local instance] instSMulCommClassGPadicInt

/-- Continuity of the `G`-action on `DivisibleTateTwist χ r`. -/
theorem instContinuousSMulG : ContinuousSMul G (DivisibleTateTwist χ r) where
  continuous_smul :=
    show Continuous fun q : G × DivisibleTateTwist χ r ↦
        ((charPow χ r q.1 : ℤ_[p]ˣ) : ℤ_[p]) • q.2 from
      ((Units.continuous_val.comp (charPow χ r).continuous).comp continuous_fst).smul
        continuous_snd

attribute [local instance] instContinuousSMulG

/-- Divisibility of `DivisibleTateTwist χ r` as an additive group. -/
@[expose, instance_reducible]
noncomputable def instDivisibleByNat : DivisibleBy (DivisibleTateTwist χ r) ℕ where
  div z k := if k = 0 then 0 else
    ⟨Submodule.Quotient.mk ((Quotient.out z.val : ℚ_[p]) / (k : ℚ_[p]))⟩
  div_zero z := by simp
  div_cancel {k} z hk := by
    simp only [hk, ↓reduceIte]
    apply DivisibleTateTwist.ext
    rw [val_nsmul]
    change k • Submodule.mkQ (1 : Submodule ℤ_[p] ℚ_[p])
        ((Quotient.out z.val : ℚ_[p]) / (k : ℚ_[p])) = z.val
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]
    exact Quotient.out_eq z.val

attribute [local instance] instDivisibleByNat

end DivisibleTateTwist

attribute [local instance]
  DivisibleTateTwist.instAddCommGroup
  DivisibleTateTwist.instSMulPadicInt
  DivisibleTateTwist.instModulePadicInt
  DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology
  DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instContinuousSMulPadicInt
  DivisibleTateTwist.instSMulG
  DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instSMulCommClassGPadicInt
  DivisibleTateTwist.instContinuousSMulG
  DivisibleTateTwist.instDivisibleByNat

/-- The $p$-adic integral Tate line $\mathbb{Z}_p(\chi^r)$ in the universe of $G$, carrying the
$p$-adic topology and jointly continuous $\mathbb{Z}_p$-linear $G$-action
$g \cdot a = \chi(g)^r a$. -/
@[ext]
structure PadicTateLine (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Type u where
  /-- The underlying $p$-adic integer in `ℤ_[p]`. -/
  val : ℤ_[p]

namespace PadicTateLine

variable (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)

/-- Additive group structure on `PadicTateLine χ r`. -/
@[expose, instance_reducible]
noncomputable def instAddCommGroup : AddCommGroup (PadicTateLine χ r) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

attribute [local instance] instAddCommGroup

/-- Scalar multiplication by `ℤ_[p]` on `PadicTateLine χ r`. -/
@[expose, instance_reducible]
noncomputable def instSMulPadicInt : SMul ℤ_[p] (PadicTateLine χ r) where
  smul c x := ⟨c * x.val⟩

attribute [local instance] instSMulPadicInt

@[simp] theorem val_zero : (0 : PadicTateLine χ r).val = 0 := (rfl)

@[simp] theorem val_add (x y : PadicTateLine χ r) : (x + y).val = x.val + y.val := (rfl)

@[simp] theorem val_neg (x : PadicTateLine χ r) : (-x).val = -x.val := (rfl)

@[simp] theorem val_sub (x y : PadicTateLine χ r) : (x - y).val = x.val - y.val := (rfl)

@[simp]
theorem val_smul_padic (c : ℤ_[p]) (x : PadicTateLine χ r) :
    (c • x).val = c * x.val :=
  (rfl)

/-- Module structure over `ℤ_[p]` on `PadicTateLine χ r`. -/
@[expose, instance_reducible]
noncomputable def instModulePadicInt : Module ℤ_[p] (PadicTateLine χ r) where
  one_smul x := PadicTateLine.ext (one_mul x.val)
  mul_smul a b x := PadicTateLine.ext (mul_assoc a b x.val)
  smul_zero c := PadicTateLine.ext (mul_zero c)
  smul_add c x y := PadicTateLine.ext (mul_add c x.val y.val)
  add_smul a b x := PadicTateLine.ext (add_mul a b x.val)
  zero_smul x := PadicTateLine.ext (zero_mul x.val)

attribute [local instance] instModulePadicInt

/-- Underlying $\mathbb{Z}_p$-linear equivalence `PadicTateLine χ r ≃ₗ[ℤ_[p]] ℤ_[p]`. -/
@[expose]
noncomputable def toPadicIntLinearEquiv : PadicTateLine χ r ≃ₗ[ℤ_[p]] ℤ_[p] where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The $p$-adic topology on `PadicTateLine χ r` induced from `ℤ_[p]`. -/
@[expose, instance_reducible]
noncomputable def instTopologicalSpace : TopologicalSpace (PadicTateLine χ r) :=
  TopologicalSpace.induced val inferInstance

attribute [local instance] instTopologicalSpace

/-- Homeomorphism between `PadicTateLine χ r` and `ℤ_[p]`. -/
@[expose]
noncomputable def toPadicIntHomeomorph : PadicTateLine χ r ≃ₜ ℤ_[p] where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Inducing property of `PadicTateLine.val`. -/
theorem isInducing_val : Topology.IsInducing (val : PadicTateLine χ r → ℤ_[p]) :=
  (toPadicIntHomeomorph χ r).isInducing

/-- Hausdorff property of `PadicTateLine χ r`. -/
theorem instT2Space : T2Space (PadicTateLine χ r) :=
  (toPadicIntHomeomorph χ r).symm.t2Space

attribute [local instance] instT2Space

/-- Compactness of `PadicTateLine χ r`. -/
theorem instCompactSpace : CompactSpace (PadicTateLine χ r) :=
  (toPadicIntHomeomorph χ r).symm.compactSpace

attribute [local instance] instCompactSpace

/-- Topological additive group structure on `PadicTateLine χ r`. -/
theorem instIsTopologicalAddGroup : IsTopologicalAddGroup (PadicTateLine χ r) where
  continuous_add := (isInducing_val χ r).continuous_iff.mpr
    (((isInducing_val χ r).continuous.comp continuous_fst).add
      ((isInducing_val χ r).continuous.comp continuous_snd))
  continuous_neg := (isInducing_val χ r).continuous_iff.mpr
    (isInducing_val χ r).continuous.neg

attribute [local instance] instIsTopologicalAddGroup

/-- Joint continuity of `ℤ_[p]`-scalar multiplication on `PadicTateLine χ r`. -/
theorem instContinuousSMulPadicInt : ContinuousSMul ℤ_[p] (PadicTateLine χ r) where
  continuous_smul := (isInducing_val χ r).continuous_iff.mpr
    (continuous_fst.mul ((isInducing_val χ r).continuous.comp continuous_snd))

attribute [local instance] instContinuousSMulPadicInt

/-- Twisted `G`-action on `PadicTateLine χ r` via `charPow χ r`. -/
@[expose, instance_reducible]
noncomputable def instSMulG : SMul G (PadicTateLine χ r) where
  smul g x := ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) • x

attribute [local instance] instSMulG

/-- Unfolding of the `G`-action on `PadicTateLine χ r`. -/
theorem smul_def (g : G) (x : PadicTateLine χ r) :
    g • x = ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) • x :=
  (rfl)

@[simp]
theorem val_smul (g : G) (x : PadicTateLine χ r) :
    (g • x).val = ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) * x.val :=
  (rfl)

/-- Distributive `G`-action on `PadicTateLine χ r`. -/
@[expose, instance_reducible]
noncomputable def instDistribMulActionG : DistribMulAction G (PadicTateLine χ r) where
  one_smul x := by rw [smul_def, map_one, Units.val_one, one_smul]
  mul_smul g h x := by rw [smul_def, smul_def, smul_def, map_mul, Units.val_mul, mul_smul]
  smul_zero g := by rw [smul_def, smul_zero]
  smul_add g x y := by rw [smul_def, smul_def, smul_def, smul_add]

attribute [local instance] instDistribMulActionG

/-- Commutativity of the `G`-action and `ℤ_[p]`-scalars on `PadicTateLine χ r`. -/
theorem instSMulCommClassGPadicInt : SMulCommClass G ℤ_[p] (PadicTateLine χ r) where
  smul_comm _g c x := PadicTateLine.ext (mul_left_comm _ c x.val)

attribute [local instance] instSMulCommClassGPadicInt

/-- Joint continuity of the `G`-action on `PadicTateLine χ r`. -/
theorem instContinuousSMulG : ContinuousSMul G (PadicTateLine χ r) where
  continuous_smul :=
    show Continuous fun q : G × PadicTateLine χ r ↦
        ((charPow χ r q.1 : ℤ_[p]ˣ) : ℤ_[p]) • q.2 from
      ((Units.continuous_val.comp (charPow χ r).continuous).comp continuous_fst).smul
        continuous_snd

attribute [local instance] instContinuousSMulG

end PadicTateLine

attribute [local instance]
  PadicTateLine.instAddCommGroup
  PadicTateLine.instSMulPadicInt
  PadicTateLine.instModulePadicInt
  PadicTateLine.instTopologicalSpace
  PadicTateLine.instT2Space
  PadicTateLine.instCompactSpace
  PadicTateLine.instIsTopologicalAddGroup
  PadicTateLine.instContinuousSMulPadicInt
  PadicTateLine.instSMulG
  PadicTateLine.instDistribMulActionG
  PadicTateLine.instSMulCommClassGPadicInt
  PadicTateLine.instContinuousSMulG

/-- Finite-level mod-$p^n$ Tate twist $(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ bundled as an object of
`TopRep ℤ_[p] G`. -/
@[expose]
noncomputable def modPowTopRep (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) : TopRep.{u} ℤ_[p] G :=
  ofDiscreteModule ℤ_[p] G (ModPowTateTwist χ r n)

/-- Discrete $p$-divisible Tate twist $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$ bundled as an object of
`TopRep ℤ_[p] G`. -/
@[expose]
noncomputable def divisibleTopRep (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : TopRep.{u} ℤ_[p] G :=
  ofDiscreteModule ℤ_[p] G (DivisibleTateTwist χ r)

/-- Continuous $\mathbb{Z}_p$-linear representation of $G$ on `PadicTateLine χ r`. -/
@[expose]
noncomputable def padicContRep (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    ContRepresentation ℤ_[p] G (PadicTateLine χ r) :=
  ContRepresentation.ofMonoidHom
    { toFun g :=
        { toLinearMap :=
            { toFun := (g • ·)
              map_add' := smul_add g
              map_smul' c x := smul_comm g c x }
          cont := continuous_const_smul g }
      map_one' := ContinuousLinearMap.ext fun x ↦ one_smul G x
      map_mul' g h := ContinuousLinearMap.ext fun x ↦ mul_smul g h x }

/-- Topological $p$-adic Tate line $\mathbb{Z}_p(\chi^r)$ bundled in `TopRep ℤ_[p] G`. -/
@[expose]
noncomputable def padicTopRep (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : TopRep.{u} ℤ_[p] G :=
  TopRep.of (padicContRep χ r)

@[simp]
theorem padicTopRep_V (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    (padicTopRep χ r).V = PadicTateLine χ r :=
  (rfl)

@[simp]
theorem padicTopRep_ρ_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (g : G) (x : PadicTateLine χ r) :
    (padicTopRep χ r).ρ g x = g • x :=
  (rfl)

/-! ### 3. Equivariant Tower Maps, Bockstein and Kummer–Torsion Sequences, and Inverse Limit -/

/-- Canonical $G$-equivariant $\mathbb{Z}_p$-linear reduction
$\pi_{n, m} : (\mathbb{Z}/p^n\mathbb{Z})(\chi^r) \twoheadrightarrow
(\mathbb{Z}/p^m\mathbb{Z})(\chi^r)$ for $m \le n$. -/
@[expose]
noncomputable def modPowReduce (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) {m n : ℕ} (h : m ≤ n) :
    ModPowTateTwist χ r n →ₗ[ℤ_[p]] ModPowTateTwist χ r m where
  toFun x := ⟨ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x.val⟩
  map_add' x y := ModPowTateTwist.ext (map_add _ x.val y.val)
  map_smul' c x := ModPowTateTwist.ext <| by
    simp only [ModPowTateTwist.val_padicSMul, RingHom.id_apply, map_mul]
    rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m n h]

@[simp]
theorem val_modPowReduce (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) {m n : ℕ} (h : m ≤ n)
    (x : ModPowTateTwist χ r n) :
    (modPowReduce χ r h x).val = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x.val :=
  (rfl)

/-- $G$-equivariance of the reduction $\pi_{n, m}$. -/
@[simp]
theorem modPowReduce_equivariant (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) {m n : ℕ} (h : m ≤ n)
    (g : G) (x : ModPowTateTwist χ r n) :
    modPowReduce χ r h (g • x) = g • modPowReduce χ r h x :=
  map_smul (modPowReduce χ r h) ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) x

/-- Surjectivity of the reduction $\pi_{n, m}$ for $m \le n$. -/
theorem modPowReduce_surjective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (modPowReduce χ r h) := fun y ↦ by
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (pow_dvd_pow p h) y.val
  exact ⟨⟨a⟩, ModPowTateTwist.ext ha⟩

/-- Reflexivity $\pi_{n, n} = \mathrm{id}$. -/
@[simp]
theorem modPowReduce_self (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    modPowReduce χ r (le_refl n) = LinearMap.id := by
  ext x
  simp

/-- Transitivity $\pi_{k, \ell} \circ \pi_{n, k} = \pi_{n, \ell}$ for $\ell \le k \le n$. -/
@[simp]
theorem modPowReduce_comp_modPowReduce (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) {l k n : ℕ}
    (hlk : l ≤ k) (hkn : k ≤ n) :
    (modPowReduce χ r hlk).comp (modPowReduce χ r hkn) = modPowReduce χ r (hlk.trans hkn) :=
  LinearMap.ext fun x ↦ ModPowTateTwist.ext
    (RingHom.congr_fun (ZMod.castHom_comp (pow_dvd_pow p hlk) (pow_dvd_pow p hkn)) x.val)

/-- Canonical $G$-equivariant $\mathbb{Z}_p$-linear multiplication-by-$p^n$ inclusion
$\iota_{m, n+m} : (\mathbb{Z}/p^m\mathbb{Z})(\chi^r) \hookrightarrow
(\mathbb{Z}/p^{n+m}\mathbb{Z})(\chi^r)$. -/
@[expose]
noncomputable def modPowIncl (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ) :
    ModPowTateTwist χ r m →ₗ[ℤ_[p]] ModPowTateTwist χ r (n + m) where
  toFun x := ⟨ZMod.mulCastHom (p ^ n) ((pow_add p m n).symm.trans (by rw [add_comm])) x.val⟩
  map_add' x y := ModPowTateTwist.ext (map_add _ x.val y.val)
  map_smul' c x := ModPowTateTwist.ext <| by
    simp only [ModPowTateTwist.val_padicSMul, RingHom.id_apply]
    have hc : ZMod.castHom (pow_dvd_pow p (Nat.le_add_left m n)) (ZMod (p ^ m))
        (PadicInt.toZModPow (n + m) c) = PadicInt.toZModPow m c :=
      RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (n + m) (Nat.le_add_left m n)) c
    rw [← hc, ZMod.mulCastHom_castHom_mul]

@[simp]
theorem val_modPowIncl (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ) (x : ModPowTateTwist χ r m) :
    (modPowIncl χ r m n x).val =
      ZMod.mulCastHom (p ^ n) ((pow_add p m n).symm.trans (by rw [add_comm])) x.val :=
  (rfl)

/-- $G$-equivariance of $\iota_{m, n+m}$. -/
@[simp]
theorem modPowIncl_equivariant (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ)
    (g : G) (x : ModPowTateTwist χ r m) :
    modPowIncl χ r m n (g • x) = g • modPowIncl χ r m n x :=
  map_smul (modPowIncl χ r m n) ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) x

/-- Injectivity of $\iota_{m, n+m}$. -/
theorem modPowIncl_injective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ) :
    Function.Injective (modPowIncl χ r m n) := fun x y hxy ↦
  ModPowTateTwist.ext <|
    ZMod.mulCastHom_injective (p ^ n) ((pow_add p m n).symm.trans (by rw [add_comm]))
      (pow_ne_zero n hp.out.ne_zero) (congrArg ModPowTateTwist.val hxy)

/-- Exactness of the finite-level Bockstein sequence
$0 \to (\mathbb{Z}/p^m\mathbb{Z})(\chi^r) \to (\mathbb{Z}/p^{n+m}\mathbb{Z})(\chi^r) \to
(\mathbb{Z}/p^n\mathbb{Z})(\chi^r) \to 0$, bundled as a `DiscreteShortExact`. -/
@[expose]
noncomputable def bocksteinShortExact (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ) :
    DiscreteShortExact G (ModPowTateTwist χ r m) (ModPowTateTwist χ r (n + m))
      (ModPowTateTwist χ r n) where
  incl := (modPowIncl χ r m n).toAddMonoidHom
  proj := (modPowReduce χ r (Nat.le_add_right n m)).toAddMonoidHom
  incl_equivariant := modPowIncl_equivariant χ r m n
  proj_equivariant := modPowReduce_equivariant χ r (Nat.le_add_right n m)
  incl_injective := modPowIncl_injective χ r m n
  proj_surjective := modPowReduce_surjective χ r (Nat.le_add_right n m)
  exact y := by
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := (ZMod.exact_mulCastHom_castHom (p ^ n)
        ((pow_add p m n).symm.trans (by rw [add_comm]))
        y.val).1 (congrArg ModPowTateTwist.val hy)
      exact ⟨⟨a⟩, ModPowTateTwist.ext ha⟩
    · rintro ⟨x, rfl⟩
      exact ModPowTateTwist.ext (ZMod.castHom_mulCastHom _ _ x.val)

@[simp]
theorem bocksteinShortExact_incl_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ)
    (x : ModPowTateTwist χ r m) :
    (bocksteinShortExact χ r m n).incl x = modPowIncl χ r m n x := by
  simp [bocksteinShortExact]

@[simp]
theorem bocksteinShortExact_proj_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ)
    (y : ModPowTateTwist χ r (n + m)) :
    (bocksteinShortExact χ r m n).proj y = modPowReduce χ r (Nat.le_add_right n m) y := by
  simp [bocksteinShortExact]

/-- Auxiliary $\mathbb{Z}_p$-linear map $\mathbb{Z}_p \to (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$
sending $a$ to $\overline{p^{-n} a}$. -/
@[expose]
noncomputable def padicToDivisibleAux (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    ℤ_[p] →ₗ[ℤ_[p]] DivisibleTateTwist χ r where
  toFun a := ⟨Submodule.Quotient.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n)⟩
  map_add' a b := DivisibleTateTwist.ext <| by
    simp only [DivisibleTateTwist.val_add, PadicInt.coe_add, add_div, Submodule.Quotient.mk_add]
  map_smul' c a := DivisibleTateTwist.ext <| by
    simp only [RingHom.id_apply, DivisibleTateTwist.val_padicSMul, smul_eq_mul, PadicInt.coe_mul]
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    rw [Algebra.smul_def, mul_div_assoc]
    rfl

/-- The kernel of `padicToDivisibleAux χ r n` is $p^n \mathbb{Z}_p$. -/
theorem ker_padicToDivisibleAux (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    LinearMap.ker (padicToDivisibleAux χ r n) = Ideal.span {(p : ℤ_[p]) ^ n} := by
  ext a
  rw [LinearMap.mem_ker, DivisibleTateTwist.ext_iff, padicToDivisibleAux, LinearMap.coe_mk,
    AddHom.coe_mk, DivisibleTateTwist.val_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_one,
    Ideal.mem_span_singleton]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hq : (b : ℚ_[p]) * (p : ℚ_[p]) ^ n = (a : ℚ_[p]) :=
      (eq_div_iff (pow_ne_zero n hp0)).mp hb
    exact PadicInt.coe_inj.mp (by push_cast; linear_combination hq.symm)
  · rintro ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    change (b : ℚ_[p]) = (((p : ℤ_[p]) ^ n * b : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n
    push_cast
    rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero n hp0)]

/-- Canonical $G$-equivariant $\mathbb{Z}_p$-linear torsion embedding
$\kappa_n : (\mathbb{Z}/p^n\mathbb{Z})(\chi^r) \hookrightarrow (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$
sending $\mathrm{red}_n(a)$ ($a \in \mathbb{Z}_p$) to $\overline{p^{-n} a}$. -/
@[expose]
noncomputable def torsionIncl (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    ModPowTateTwist χ r n →ₗ[ℤ_[p]] DivisibleTateTwist χ r where
  toFun x := padicToDivisibleAux χ r n (x.val.val : ℤ_[p])
  map_add' x y := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have hmod : PadicInt.toZModPow n ((x.val.val : ℤ_[p]) + (y.val.val : ℤ_[p])) =
        PadicInt.toZModPow n ((x + y).val.val : ℤ_[p]) := by
      simp [ModPowTateTwist.val_add]
    have hdvd := (PadicInt.toZModPow_eq_iff_dvd_sub n).mp hmod.symm
    have hker : ((x.val.val : ℤ_[p]) + (y.val.val : ℤ_[p])) - ((x + y).val.val : ℤ_[p]) ∈
        LinearMap.ker (padicToDivisibleAux χ r n) := by
      rwa [ker_padicToDivisibleAux, Ideal.mem_span_singleton]
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, map_add] at hker
    exact hker.symm
  map_smul' c x := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have hmod : PadicInt.toZModPow n (c * (x.val.val : ℤ_[p])) =
        PadicInt.toZModPow n ((c • x).val.val : ℤ_[p]) := by
      simp [ModPowTateTwist.val_padicSMul]
    have hdvd := (PadicInt.toZModPow_eq_iff_dvd_sub n).mp hmod.symm
    have hker : c * (x.val.val : ℤ_[p]) - ((c • x).val.val : ℤ_[p]) ∈
        LinearMap.ker (padicToDivisibleAux χ r n) := by
      rwa [ker_padicToDivisibleAux, Ideal.mem_span_singleton]
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    simpa only [RingHom.id_apply, ← smul_eq_mul, map_smul] using hker.symm

/-- Evaluation of `torsionIncl` on the residue of $a \in \mathbb{Z}_p$ modulo $p^n$. -/
@[simp]
theorem torsionIncl_toZModPow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) (a : ℤ_[p]) :
    torsionIncl χ r n ⟨PadicInt.toZModPow n a⟩ =
      (⟨Submodule.Quotient.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n)⟩ : DivisibleTateTwist χ r) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hmod : PadicInt.toZModPow n ((PadicInt.toZModPow n a).val : ℤ_[p]) =
      PadicInt.toZModPow n a := by
    rw [map_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
  have hdvd := (PadicInt.toZModPow_eq_iff_dvd_sub n).mp hmod.symm
  have hker : ((PadicInt.toZModPow n a).val : ℤ_[p]) - a ∈
      LinearMap.ker (padicToDivisibleAux χ r n) := by
    rwa [ker_padicToDivisibleAux, Ideal.mem_span_singleton]
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
  exact hker

/-- $G$-equivariance of the torsion embedding $\kappa_n$. -/
@[simp]
theorem torsionIncl_equivariant (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)
    (g : G) (x : ModPowTateTwist χ r n) :
    torsionIncl χ r n (g • x) = g • torsionIncl χ r n x :=
  map_smul (torsionIncl χ r n) ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) x

/-- Injectivity of the torsion embedding $\kappa_n$. -/
theorem torsionIncl_injective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    Function.Injective (torsionIncl χ r n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) x.val
  have hx' : x = ⟨PadicInt.toZModPow n a⟩ := ModPowTateTwist.ext ha.symm
  rw [hx'] at hx ⊢
  have hmem : a ∈ LinearMap.ker (padicToDivisibleAux χ r n) := by
    rw [LinearMap.mem_ker]
    exact (torsionIncl_toZModPow χ r n a).symm.trans hx
  rw [ker_padicToDivisibleAux, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at hmem
  exact ModPowTateTwist.ext hmem

/-- Colimit compatibility $\kappa_{n+m} \circ \iota_{m, n+m} = \kappa_m$. -/
@[simp]
theorem torsionIncl_comp_modPowIncl (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n : ℕ) :
    (torsionIncl χ r (n + m)).comp (modPowIncl χ r m n) = torsionIncl χ r m := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow m) x.val
  have hx : x = ⟨PadicInt.toZModPow m a⟩ := ModPowTateTwist.ext ha.symm
  have hmul : modPowIncl χ r m n ⟨PadicInt.toZModPow m a⟩ =
      ⟨PadicInt.toZModPow (n + m) ((p : ℤ_[p]) ^ n * a)⟩ := by
    apply ModPowTateTwist.ext
    rw [val_modPowIncl, map_mul, map_pow, map_natCast]
    dsimp only
    have hc : ZMod.castHom (pow_dvd_pow p (Nat.le_add_left m n)) (ZMod (p ^ m))
        (PadicInt.toZModPow (n + m) a) = PadicInt.toZModPow m a :=
      RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (n + m) (Nat.le_add_left m n)) a
    rw [← mul_one (PadicInt.toZModPow m a), ← hc, ZMod.mulCastHom_castHom_mul,
      show (1 : ZMod (p ^ m)) = ((1 : ℤ) : ZMod (p ^ m)) by simp,
      ZMod.mulCastHom_intCast, Int.cast_one, one_mul, Nat.cast_pow, mul_comm]
  rw [LinearMap.comp_apply, hx, hmul, torsionIncl_toZModPow, torsionIncl_toZModPow]
  apply DivisibleTateTwist.ext
  apply congrArg Submodule.Quotient.mk
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  push_cast
  rw [pow_add, mul_div_mul_left _ _ (pow_ne_zero n hp0)]

/-- Exact characterization of the image of $\kappa_n$ as the $p^n$-torsion of
$(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$. -/
theorem mem_range_torsionIncl_iff (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)
    (z : DivisibleTateTwist χ r) :
    z ∈ Set.range (torsionIncl χ r n) ↔ p ^ n • z = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← map_nsmul, ModPowTateTwist.pow_nsmul_eq_zero, map_zero]
  · intro hz
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.val
    have hqmem : p ^ n • q ∈ (1 : Submodule ℤ_[p] ℚ_[p]) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul,
        Submodule.mkQ_apply, hq]
      exact congrArg DivisibleTateTwist.val hz
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hqmem
    refine ⟨⟨PadicInt.toZModPow n a⟩, ?_⟩
    rw [torsionIncl_toZModPow]
    apply DivisibleTateTwist.ext
    dsimp only
    rw [← hq]
    apply congrArg Submodule.Quotient.mk
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have ha' : (a : ℚ_[p]) = p ^ n • q := ha
    rw [div_eq_iff (pow_ne_zero n hp0), ha', nsmul_eq_mul, Nat.cast_pow, mul_comm]

/-- Exhaustion $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r) =
\bigcup_{n \in \mathbb{N}} \mathrm{im}(\kappa_n)$ exhibiting $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$
as the filtered colimit of $(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$. -/
theorem exists_torsionIncl_eq (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (z : DivisibleTateTwist χ r) :
    ∃ (n : ℕ) (x : ModPowTateTwist χ r n), torsionIncl χ r n x = z := by
  obtain ⟨n, hn⟩ := DivisibleTateTwist.exists_pow_nsmul_eq_zero χ r z
  obtain ⟨x, hx⟩ := (mem_range_torsionIncl_iff χ r n z).mpr hn
  exact ⟨n, x, hx⟩

/-- The Kummer–torsion short exact sequence of discrete $G$-modules
$0 \to (\mathbb{Z}/p^n\mathbb{Z})(\chi^r) \xrightarrow{\kappa_n} (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)
\xrightarrow{\cdot p^n} (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r) \to 0$. -/
@[expose]
noncomputable def kummerTorsionShortExact (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    DiscreteShortExact G (ModPowTateTwist χ r n) (DivisibleTateTwist χ r)
      (DivisibleTateTwist χ r) where
  incl := (torsionIncl χ r n).toAddMonoidHom
  proj := nsmulAddMonoidHom (p ^ n)
  incl_equivariant := torsionIncl_equivariant χ r n
  proj_equivariant g z := smul_comm (p ^ n) g z
  incl_injective := torsionIncl_injective χ r n
  proj_surjective := DivisibleBy.surjective_smul (DivisibleTateTwist χ r) ℕ
    (pow_ne_zero n hp.out.ne_zero)
  exact z := (mem_range_torsionIncl_iff χ r n z).symm

@[simp]
theorem kummerTorsionShortExact_incl_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)
    (x : ModPowTateTwist χ r n) :
    (kummerTorsionShortExact χ r n).incl x = torsionIncl χ r n x := by
  simp [kummerTorsionShortExact]

@[simp]
theorem kummerTorsionShortExact_proj_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)
    (z : DivisibleTateTwist χ r) :
    (kummerTorsionShortExact χ r n).proj z = p ^ n • z := by
  simp [kummerTorsionShortExact]

/-- Canonical $G$-equivariant continuous $\mathbb{Z}_p$-linear reduction
$q_n : \mathbb{Z}_p(\chi^r) \twoheadrightarrow (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$. -/
@[expose]
noncomputable def padicProjModPow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    PadicTateLine χ r →ₗ[ℤ_[p]] ModPowTateTwist χ r n where
  toFun a := ⟨PadicInt.toZModPow n a.val⟩
  map_add' a b := ModPowTateTwist.ext (map_add (PadicInt.toZModPow n) a.val b.val)
  map_smul' c a := ModPowTateTwist.ext (map_mul (PadicInt.toZModPow n) c a.val)

@[simp]
theorem val_padicProjModPow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) (a : PadicTateLine χ r) :
    (padicProjModPow χ r n a).val = PadicInt.toZModPow n a.val :=
  (rfl)

/-- Continuity of $q_n : \mathbb{Z}_p(\chi^r) \to (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$. -/
theorem continuous_padicProjModPow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    Continuous (padicProjModPow χ r n) :=
  (continuous_of_discreteTopology (f := ModPowTateTwist.mk)).comp
    ((PadicInt.continuous_toZModPow n).comp (PadicTateLine.isInducing_val χ r).continuous)

/-- $G$-equivariance of $q_n$. -/
@[simp]
theorem padicProjModPow_equivariant (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)
    (g : G) (a : PadicTateLine χ r) :
    padicProjModPow χ r n (g • a) = g • padicProjModPow χ r n a :=
  map_smul (padicProjModPow χ r n) ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) a

/-- Compatibility $\pi_{n, m} \circ q_n = q_m$ for $m \le n$. -/
@[simp]
theorem modPowReduce_comp_padicProjModPow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) {m n : ℕ} (h : m ≤ n) :
    (modPowReduce χ r h).comp (padicProjModPow χ r n) = padicProjModPow χ r m :=
  LinearMap.ext fun a ↦ ModPowTateTwist.ext
    (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) a.val)

/-- The projective-limit $\mathbb{Z}_p$-submodule
$\varprojlim_n (\mathbb{Z}/p^n\mathbb{Z})(\chi^r) \le
\prod_{n \in \mathbb{N}} (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$. -/
@[expose]
noncomputable def modPowInverseLimitSubmodule (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    Submodule ℤ_[p] (∀ n : ℕ, ModPowTateTwist χ r n) where
  carrier := {f | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), modPowReduce χ r h (f n) = f m}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy m n h := by rw [Pi.add_apply, Pi.add_apply, map_add, hx h, hy h]
  smul_mem' c x hx m n h := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx h]

/-- Canonical $\mathbb{Z}_p$-linear isomorphism
$\mathbb{Z}_p(\chi^r) \xrightarrow{\sim} \varprojlim_n (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$. -/
@[expose]
noncomputable def padicToInverseLimitEquiv (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    PadicTateLine χ r ≃ₗ[ℤ_[p]] modPowInverseLimitSubmodule χ r where
  toFun a := ⟨fun n ↦ padicProjModPow χ r n a, fun m n h ↦
    LinearMap.congr_fun (modPowReduce_comp_padicProjModPow χ r h) a⟩
  invFun f := ⟨PadicInt.fromInverseLimit p ⟨fun n ↦ (f.1 n).val,
    PadicInt.mem_inverseLimit_iff.mpr fun m n h ↦ by
      simpa [ZMod.castHom_apply] using congrArg ModPowTateTwist.val (f.2 h)⟩⟩
  left_inv a := PadicTateLine.ext <| PadicInt.ext_of_toZModPow.mp fun n ↦ by
    rw [← RingHom.comp_apply, PadicInt.toZModPow_fromInverseLimit, PadicInt.inverseLimit.proj_apply]
    rfl
  right_inv f := Subtype.ext <| funext fun n ↦ ModPowTateTwist.ext <| by
    dsimp only
    rw [val_padicProjModPow, ← RingHom.comp_apply, PadicInt.toZModPow_fromInverseLimit,
      PadicInt.inverseLimit.proj_apply]
  map_add' a b := Subtype.ext <| funext fun n ↦ map_add (padicProjModPow χ r n) a b
  map_smul' c a := Subtype.ext <| funext fun n ↦ map_smul (padicProjModPow χ r n) c a

@[simp]
theorem coe_padicToInverseLimitEquiv_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (a : PadicTateLine χ r) (n : ℕ) :
    ((padicToInverseLimitEquiv χ r a : ∀ k, ModPowTateTwist χ r k) n) =
      padicProjModPow χ r n a :=
  (rfl)

/-- Pointwise $G$-equivariance of `padicToInverseLimitEquiv`. -/
theorem padicToInverseLimitEquiv_smul (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (g : G)
    (a : PadicTateLine χ r) (n : ℕ) :
    (padicToInverseLimitEquiv χ r (g • a)).1 n = g • (padicToInverseLimitEquiv χ r a).1 n :=
  padicProjModPow_equivariant χ r n g a

/-- Topological homeomorphism $\mathbb{Z}_p(\chi^r) \simeq_{\mathrm{top}}
\varprojlim_n (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ for the subspace topology of the product. -/
@[expose]
noncomputable def padicToInverseLimitHomeomorph (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    PadicTateLine χ r ≃ₜ modPowInverseLimitSubmodule χ r :=
  have hcont : Continuous (padicToInverseLimitEquiv χ r).toEquiv :=
    ((continuous_pi fun n ↦ continuous_padicProjModPow χ r n).subtype_mk _).congr fun _ ↦ rfl
  { toEquiv := (padicToInverseLimitEquiv χ r).toEquiv
    continuous_toFun := hcont
    continuous_invFun := hcont.continuous_symm_of_equiv_compact_to_t2 }

/-- The product of all finite-level reductions $\mathbb{Z}_p(\chi^r) \to
\prod_n (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ is a topological inducing map. -/
theorem isInducing_pi_padicProjModPow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    Topology.IsInducing (fun (a : PadicTateLine χ r) (n : ℕ) ↦ padicProjModPow χ r n a) :=
  Topology.IsInducing.subtypeVal.comp (padicToInverseLimitHomeomorph χ r).isInducing

end CarriersAndShortExact

end PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
