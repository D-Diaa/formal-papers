/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisTwistTower
public import PaperLib.NumberTheory.Iwasawa.SouleChern.SimplicialChern
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Comm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Even-Degree Tate-Twisted Continuous Cohomology Ring & Semidirect-Product Weyl Invariance

Following C. Soulé (*Invent. Math.* **55** (1979), 251–295, §II) and J. Neukirch, A. Schmidt, and
K. Wingberg (*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Ch. I), this module builds the
graded commutative even-degree Tate-twisted continuous Galois cohomology ring
`TateEvenCohomRing χ m`, its level-reduction and pullback ring homomorphisms, its degree-$2$
comparison with `GaloisTwistTower`, the Kronecker tensor-product homomorphism `kroneckerGLHom` on
$\mathrm{GL}_N(R)$, and all-degree continuous cohomology Weyl $S_N$-invariance on locally compact
Galois semidirect products $T_N(R) \rtimes G \hookrightarrow \mathrm{GL}_N(R) \rtimes G$.
-/

public noncomputable section

open CategoryTheory Matrix
open TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisTwistTower
open scoped BigOperators Kronecker Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlChernBase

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

universe u

/-! ### 1. Graded Commutative Even-Degree Tate-Twisted Continuous Galois Cohomology Ring -/

section TateEvenCohomology

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G]

private theorem charScalar_add (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) (a b : ℤ) (g : G) :
    charScalar (charPow χ (a + b)) m g =
      charScalar (charPow χ a) m g * charScalar (charPow χ b) m g := by
  rw [charScalar_apply, charScalar_apply, charScalar_apply, charPow_apply, charPow_apply,
    charPow_apply, _root_.zpow_add, Units.val_mul, map_mul]

/-- Continuous $G$-equivariant $\mathbb{Z}_r$-bilinear multiplication pairing
$(\mathbb{Z}/r^m\mathbb{Z})(a) \times (\mathbb{Z}/r^m\mathbb{Z})(b) \to
(\mathbb{Z}/r^m\mathbb{Z})(c)$ for $a + b = c$ (`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def tateTwistPairingOfEq (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {a b c : ℕ} (hc : a + b = c) :
    TopPairing (modPowTopRep χ (a : ℤ) m) (modPowTopRep χ (b : ℤ) m)
      (modPowTopRep χ (c : ℤ) m) :=
  let bil₀ : ModPowTateTwist χ (a : ℤ) m →ₗ[ℤ_[r]]
      ModPowTateTwist χ (b : ℤ) m →ₗ[ℤ_[r]] ModPowTateTwist χ (c : ℤ) m :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨x.val * y.val⟩
          map_add' := fun y₁ y₂ ↦ ModPowTateTwist.ext (mul_add x.val y₁.val y₂.val)
          map_smul' := fun s y ↦ ModPowTateTwist.ext (by
            change x.val * (PadicInt.toZModPow m s * y.val) =
              PadicInt.toZModPow m s * (x.val * y.val)
            ring) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        ModPowTateTwist.ext (add_mul x₁.val x₂.val y.val)
      map_smul' := fun s x ↦ LinearMap.ext fun y ↦ ModPowTateTwist.ext (by
        change (PadicInt.toZModPow m s * x.val) * y.val =
          PadicInt.toZModPow m s * (x.val * y.val)
        ring) }
  have hcont : Continuous
      (fun p : ModPowTateTwist χ (a : ℤ) m × ModPowTateTwist χ (b : ℤ) m ↦ bil₀ p.1 p.2) :=
    continuous_of_discreteTopology
  have heq : ∀ (g : G) (x : ModPowTateTwist χ (a : ℤ) m) (y : ModPowTateTwist χ (b : ℤ) m),
      bil₀ (g • x) (g • y) = g • bil₀ x y := fun g x y ↦ ModPowTateTwist.ext (by
    change (g • x).val * (g • y).val = (g • (⟨x.val * y.val⟩ : ModPowTateTwist χ (c : ℤ) m)).val
    rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, ModPowTateTwist.val_smul,
      ← hc, Nat.cast_add, charScalar_add]
    ring)
  { bil := bil₀
    cont := hcont
    equivariant := heq }

/-- Natural Tate-twist pairing for $c = a + b$ (`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def tateTwistNatPairing (χ : G →ₜ* ℤ_[r]ˣ) (m a b : ℕ) :
    TopPairing (modPowTopRep χ (a : ℤ) m) (modPowTopRep χ (b : ℤ) m)
      (modPowTopRep χ ((a + b : ℕ) : ℤ) m) :=
  tateTwistPairingOfEq χ m rfl

/-- $G$-invariant unit element `1 ∈ ModPowTateTwist χ 0 m` (`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def modPowUnit (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) : ModPowTateTwist χ 0 m :=
  ⟨1⟩

/-- $G$-invariance of `modPowUnit χ m` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem modPowUnit_inv (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) (g : G) :
    (modPowTopRep χ 0 m).ρ g (modPowUnit χ m) = modPowUnit χ m :=
  ModPowTateTwist.ext (by
    change (g • modPowUnit χ m).val = (1 : ZMod (r ^ m))
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_zero]
    simp [modPowUnit])

variable [IsTopologicalGroup G]

/-- Weight-`i` homogeneous component $H^{2i}_{\mathrm{cont}}(G, (\mathbb{Z}/r^m\mathbb{Z})(i))$ of
the even Tate-twisted continuous cohomology ring (`\label{def:sct-gcb-cohom-ring}`). -/
abbrev TateEvenCohom (χ : G →ₜ* ℤ_[r]ˣ) (m i : ℕ) : Type u :=
  (continuousCohomology.{0, u, u} (2 * i) (modPowTopRep χ (i : ℤ) m)).toModuleCat

/-- Degree-`0` multiplicative unit $[1] \in H^0_{\mathrm{cont}}(G, (\mathbb{Z}/r^m\mathbb{Z})(0))$
(`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def tateEvenOne (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) : TateEvenCohom χ m 0 :=
  degreeZeroClass.{0, u, u} (modPowTopRep χ 0 m) (modPowUnit χ m) (modPowUnit_inv χ m)

private theorem coe_zeroIso_tateEvenOne (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom
      (tateEvenOne χ m)).1 : ModPowTateTwist χ 0 m) = modPowUnit χ m :=
  coe_zeroIso_hom_degreeZeroClass.{0, u, u} (X := modPowTopRep χ 0 m)
    (modPowUnit χ m) (modPowUnit_inv χ m)

/-- Graded Alexander–Whitney cup product on even Tate-twisted continuous cohomology:
$H^{2a}(G, (\mathbb{Z}/r^m)(a)) \times H^{2b}(G, (\mathbb{Z}/r^m)(b)) \to
H^{2(a+b)}(G, (\mathbb{Z}/r^m)(a+b))$ (`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def tateEvenCup (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {a b : ℕ} :
    TateEvenCohom χ m a →ₗ[ℤ_[r]] TateEvenCohom χ m b →ₗ[ℤ_[r]] TateEvenCohom χ m (a + b) :=
  ((tateTwistNatPairing χ m a b).cup (2 * a) (2 * b)).compr₂
    (degreeCast (modPowTopRep χ ((a + b : ℕ) : ℤ) m)
      (by omega : 2 * a + 2 * b = 2 * (a + b))).hom.hom.toLinearMap

private theorem tateEvenCup_apply (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) {a b : ℕ}
    (x : TateEvenCohom χ m a) (y : TateEvenCohom χ m b) :
    tateEvenCup χ m x y =
      (degreeCast (modPowTopRep χ ((a + b : ℕ) : ℤ) m)
        (by omega : 2 * a + 2 * b = 2 * (a + b))).hom
        ((tateTwistNatPairing χ m a b).cup (2 * a) (2 * b) x y) :=
  rfl

private theorem cup_tateTwist_heq (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ)
    {a b c₁ c₂ : ℕ} (hc : c₁ = c₂)
    (P₁ : TopPairing (modPowTopRep χ (a : ℤ) m) (modPowTopRep χ (b : ℤ) m)
      (modPowTopRep χ (c₁ : ℤ) m))
    (P₂ : TopPairing (modPowTopRep χ (a : ℤ) m) (modPowTopRep χ (b : ℤ) m)
      (modPowTopRep χ (c₂ : ℤ) m))
    (hP : ∀ (u : (modPowTopRep χ (a : ℤ) m).V) (v : (modPowTopRep χ (b : ℤ) m).V),
      ((P₁.bil u v : ModPowTateTwist χ (c₁ : ℤ) m).val) =
        ((P₂.bil u v : ModPowTateTwist χ (c₂ : ℤ) m).val))
    (d₁ d₂ : ℕ)
    (x : (continuousCohomology.{0, u, u} d₁ (modPowTopRep χ (a : ℤ) m)).toModuleCat)
    (y : (continuousCohomology.{0, u, u} d₂ (modPowTopRep χ (b : ℤ) m)).toModuleCat) :
    HEq (P₁.cup d₁ d₂ x y) (P₂.cup d₁ d₂ x y) := by
  subst hc
  have hPe : P₁ = P₂ :=
    TopPairing.ext (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ModPowTateTwist.ext (hP u v))
  subst hPe
  exact HEq.rfl

private theorem cup_degreeCast_left_heq {X Y Z : TopRep.{u} ℤ_[r] G} (P : TopPairing X Y Z)
    {d₁ d₁' : ℕ} (hd : d₁ = d₁') (d₂ : ℕ)
    (x : (continuousCohomology.{0, u, u} d₁ X).toModuleCat)
    (y : (continuousCohomology.{0, u, u} d₂ Y).toModuleCat) :
    HEq (P.cup d₁' d₂ ((degreeCast X hd).hom x) y) (P.cup d₁ d₂ x y) := by
  subst hd; simp

private theorem cup_degreeCast_right_heq {X Y Z : TopRep.{u} ℤ_[r] G} (P : TopPairing X Y Z)
    (d₁ : ℕ) {d₂ d₂' : ℕ} (hd : d₂ = d₂')
    (x : (continuousCohomology.{0, u, u} d₁ X).toModuleCat)
    (y : (continuousCohomology.{0, u, u} d₂ Y).toModuleCat) :
    HEq (P.cup d₁ d₂' x ((degreeCast Y hd).hom y)) (P.cup d₁ d₂ x y) := by
  subst hd; simp

/-- Left unit law for `tateEvenCup` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem tateEvenCup_one_left_heq (χ : G →ₜ* ℤ_[r]ˣ) (m a : ℕ) (x : TateEvenCohom χ m a) :
    HEq (tateEvenCup χ m (tateEvenOne χ m) x) x := by
  rw [tateEvenCup_apply]
  refine (degreeCast_hom_apply_heq (X := modPowTopRep χ ((0 + a : ℕ) : ℤ) m)
    (by omega : 2 * 0 + 2 * a = 2 * (0 + a)) _).trans ?_
  have hP := cup_tateTwist_heq χ m (Nat.zero_add a)
    (tateTwistNatPairing χ m 0 a) (tateTwistPairingOfEq χ m (Nat.zero_add a))
    (fun _ _ ↦ rfl) (2 * 0) (2 * a) (tateEvenOne χ m) x
  have h1 := (tateTwistPairingOfEq χ m (Nat.zero_add a)).cup_one_left (modPowUnit χ m)
    (fun y : ModPowTateTwist χ (a : ℤ) m ↦ ModPowTateTwist.ext (one_mul y.val))
    (modPowUnit_inv χ m) (2 * a) x
  exact hP.trans (h1.heq.trans (degreeCast_hom_apply_heq _ x))

/-- Right unit law for `tateEvenCup` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem tateEvenCup_one_right_heq (χ : G →ₜ* ℤ_[r]ˣ) (m a : ℕ) (x : TateEvenCohom χ m a) :
    HEq (tateEvenCup χ m x (tateEvenOne χ m)) x := by
  rw [tateEvenCup_apply]
  refine (degreeCast_hom_apply_heq (X := modPowTopRep χ ((a + 0 : ℕ) : ℤ) m)
    (by omega : 2 * a + 2 * 0 = 2 * (a + 0)) _).trans ?_
  exact ((tateTwistNatPairing χ m a 0).cup_one_right (modPowUnit χ m)
    (fun y : ModPowTateTwist χ (a : ℤ) m ↦ ModPowTateTwist.ext (mul_one y.val))
    (modPowUnit_inv χ m) (2 * a) x).heq

/-- Associativity of `tateEvenCup` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem tateEvenCup_assoc_heq (χ : G →ₜ* ℤ_[r]ˣ) (m a b c : ℕ)
    (x : TateEvenCohom χ m a) (y : TateEvenCohom χ m b) (z : TateEvenCohom χ m c) :
    HEq (tateEvenCup χ m (tateEvenCup χ m x y) z)
      (tateEvenCup χ m x (tateEvenCup χ m y z)) := by
  rw [tateEvenCup_apply, tateEvenCup_apply, tateEvenCup_apply, tateEvenCup_apply]
  let P₁ := tateTwistNatPairing χ m a b
  let P₂ := tateTwistNatPairing χ m (a + b) c
  let Q₁ := tateTwistNatPairing χ m b c
  let Q₂ := tateTwistPairingOfEq χ m (Nat.add_assoc a b c).symm
  have hcoeff : ∀ (u : (modPowTopRep χ (a : ℤ) m).V)
      (v : (modPowTopRep χ (b : ℤ) m).V) (w : (modPowTopRep χ (c : ℤ) m).V),
      P₂.bil (P₁.bil u v) w = Q₂.bil u (Q₁.bil v w) := fun u v w ↦
    ModPowTateTwist.ext (mul_assoc u.val v.val w.val)
  have hcupL := cup_degreeCast_left_heq P₂ (by omega : 2 * a + 2 * b = 2 * (a + b)) (2 * c)
    (P₁.cup (2 * a) (2 * b) x y) z
  have hcupR := cup_degreeCast_right_heq (tateTwistNatPairing χ m a (b + c)) (2 * a)
    (by omega : 2 * b + 2 * c = 2 * (b + c)) x (Q₁.cup (2 * b) (2 * c) y z)
  have hQ₂ := cup_tateTwist_heq χ m (Nat.add_assoc a b c)
    Q₂ (tateTwistNatPairing χ m a (b + c)) (fun _ _ ↦ rfl)
    (2 * a) (2 * b + 2 * c) x (Q₁.cup (2 * b) (2 * c) y z)
  have hassoc := TopPairing.cup_assoc P₁ P₂ Q₁ Q₂ hcoeff (2 * a) (2 * b) (2 * c) x y z
  exact (degreeCast_hom_apply_heq _ _).trans (hcupL.trans (hassoc.heq.trans
    ((degreeCast_hom_apply_heq _ _).trans (hQ₂.trans (hcupR.symm.trans
      (degreeCast_hom_apply_heq _ _).symm)))))

/-- Strict commutativity of even-degree `tateEvenCup` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem tateEvenCup_comm_heq (χ : G →ₜ* ℤ_[r]ˣ) (m a b : ℕ)
    (x : TateEvenCohom χ m a) (y : TateEvenCohom χ m b) :
    HEq (tateEvenCup χ m x y) (tateEvenCup χ m y x) := by
  rw [tateEvenCup_apply, tateEvenCup_apply]
  have hgc := (tateTwistNatPairing χ m a b).cup_gradedComm (2 * a) (2 * b) x y
  rw [Even.neg_one_pow ⟨2 * a * b, by ring⟩, one_smul] at hgc
  have hflip := cup_tateTwist_heq χ m (Nat.add_comm a b)
    (tateTwistNatPairing χ m a b).flip (tateTwistNatPairing χ m b a)
    (fun u v ↦ by
      rw [TopPairing.flip_bil]
      exact mul_comm v.val u.val)
    (2 * b) (2 * a) y x
  exact (degreeCast_hom_apply_heq _ _).trans (hgc.heq.trans ((degreeCast_hom_apply_heq _ _).trans
    (hflip.trans (degreeCast_hom_apply_heq _ _).symm)))

end TateEvenCohomology

/-- The **even-degree Tate-twisted continuous Galois cohomology ring**
$\bigoplus_{i \ge 0} H^{2i}_{\mathrm{cont}}(G, (\mathbb{Z}/r^m\mathbb{Z})(i))$ with
Alexander–Whitney cup multiplication (`\label{def:sct-gcb-cohom-ring}`). -/
@[ext]
structure TateEvenCohomRing {r : ℕ} [Fact r.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) : Type u where
  /-- Underlying graded direct sum element. -/
  toDirectSum : DirectSum ℕ (TateEvenCohom χ m)

section TateEvenCohomologyRing

variable {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- Local graded commutative ring structure on `TateEvenCohom χ m`
(`\label{def:sct-gcb-cohom-ring}`). -/
local instance instGCommRingTateEvenCohom (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    DirectSum.GCommRing (TateEvenCohom χ m) :=
  let _ : GradedMonoid.GMul (TateEvenCohom χ m) := ⟨fun x y ↦ tateEvenCup χ m x y⟩
  let _ : GradedMonoid.GOne (TateEvenCohom χ m) := ⟨tateEvenOne χ m⟩
  { one_mul := fun ⟨a, x⟩ ↦ Sigma.ext (Nat.zero_add a) (tateEvenCup_one_left_heq χ m a x)
    mul_one := fun ⟨a, x⟩ ↦ Sigma.ext (Nat.add_zero a) (tateEvenCup_one_right_heq χ m a x)
    mul_assoc := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦
      Sigma.ext (Nat.add_assoc a b c) (tateEvenCup_assoc_heq χ m a b c x y z)
    mul_comm := fun ⟨a, x⟩ ⟨b, y⟩ ↦
      Sigma.ext (Nat.add_comm a b) (tateEvenCup_comm_heq χ m a b x y)
    mul_zero := fun x ↦ (tateEvenCup χ m x).map_zero
    zero_mul := fun y ↦ LinearMap.congr_fun (map_zero (tateEvenCup χ m)) y
    mul_add := fun x y z ↦ (tateEvenCup χ m x).map_add y z
    add_mul := fun x y z ↦ LinearMap.congr_fun ((tateEvenCup χ m).map_add x y) z
    natCast := fun n ↦ n • tateEvenOne χ m
    natCast_zero := zero_nsmul _
    natCast_succ := fun n ↦ succ_nsmul _ n
    intCast := fun n ↦ n • tateEvenOne χ m
    intCast_ofNat := fun n ↦ natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n ↦ negSucc_zsmul _ n }

namespace TateEvenCohomRing

variable (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ)

/-- Commutative ring structure on `TateEvenCohomRing χ m` induced from the graded cup product
(`\label{def:sct-gcb-cohom-ring}`). -/
instance instCommRing : CommRing (TateEvenCohomRing χ m) :=
  Equiv.commRing ⟨TateEvenCohomRing.toDirectSum, TateEvenCohomRing.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Homogeneous degree-$2i$ inclusion into `TateEvenCohomRing χ m`
(`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def ofHomog (i : ℕ) : TateEvenCohom χ m i →+ TateEvenCohomRing χ m where
  toFun x := ⟨DirectSum.of (TateEvenCohom χ m) i x⟩
  map_zero' := TateEvenCohomRing.ext (map_zero _)
  map_add' x y := TateEvenCohomRing.ext (map_add _ x y)

/-- Degree-$2i$ projection on `TateEvenCohomRing χ m` (`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def degProj (i : ℕ) : TateEvenCohomRing χ m →+ TateEvenCohom χ m i where
  toFun a := a.toDirectSum i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem degProj_ofHomog_same (i : ℕ) (x : TateEvenCohom χ m i) :
    degProj χ m i (ofHomog χ m i x) = x :=
  DFinsupp.single_eq_same

theorem degProj_ofHomog_ne {i j : ℕ} (hij : i ≠ j) (x : TateEvenCohom χ m i) :
    degProj χ m j (ofHomog χ m i x) = 0 :=
  DFinsupp.single_eq_of_ne hij.symm

@[simp] theorem one_eq_ofHomog :
    (1 : TateEvenCohomRing χ m) = ofHomog χ m 0 (tateEvenOne χ m) :=
  rfl

@[simp] theorem ofHomog_mul_ofHomog {a b : ℕ} (x : TateEvenCohom χ m a)
    (y : TateEvenCohom χ m b) :
    ofHomog χ m a x * ofHomog χ m b y = ofHomog χ m (a + b) (tateEvenCup χ m x y) :=
  TateEvenCohomRing.ext (DirectSum.of_mul_of x y)

theorem ext_degProj {a b : TateEvenCohomRing χ m}
    (h : ∀ i : ℕ, degProj χ m i a = degProj χ m i b) : a = b :=
  TateEvenCohomRing.ext (DFinsupp.ext h)

/-- Non-triviality of `TateEvenCohomRing χ m` at every positive level `1 ≤ m`:
`(1 : TateEvenCohomRing χ m) ≠ 0` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem one_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 : TateEvenCohomRing χ m) ≠ 0 := by
  intro h0
  have hdeg := congrArg (degProj χ m 0) h0
  rw [one_eq_ofHomog, degProj_ofHomog_same, map_zero] at hdeg
  have hval := congrArg (fun z ↦
    (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom z).1 :
      ModPowTateTwist χ 0 m).val) hdeg
  have h1 : (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom
      (tateEvenOne χ m)).1 : ModPowTateTwist χ 0 m).val = (1 : ZMod (r ^ m)) :=
    congrArg ModPowTateTwist.val (coe_zeroIso_tateEvenOne χ m)
  have h0' : (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom
      (0 : TateEvenCohom χ m 0)).1 : ModPowTateTwist χ 0 m).val = (0 : ZMod (r ^ m)) := by
    rw [map_zero]; rfl
  rw [h1, h0'] at hval
  have _ : Fact (1 < r ^ m) := ⟨Nat.one_lt_pow (by omega) (Fact.out : r.Prime).one_lt⟩
  exact _root_.one_ne_zero hval

/-- `Nontrivial (TateEvenCohomRing χ m)` at every positive level `1 ≤ m`
(`\label{thm:sct-gcb-cohom-ring}`). -/
theorem nontrivial_of_pos {m : ℕ} (hm : 1 ≤ m) : Nontrivial (TateEvenCohomRing χ m) :=
  ⟨⟨1, 0, one_ne_zero χ hm⟩⟩

end TateEvenCohomRing

private def mkTateEvenRingHom {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    {χ₁ : G₁ →ₜ* ℤ_[r]ˣ} {χ₂ : G₂ →ₜ* ℤ_[r]ˣ} {m₁ m₂ : ℕ}
    (f : ∀ i, TateEvenCohom χ₁ m₁ i →+ TateEvenCohom χ₂ m₂ i)
    (hone : f 0 (tateEvenOne χ₁ m₁) = tateEvenOne χ₂ m₂)
    (hcup : ∀ {a b} (x : TateEvenCohom χ₁ m₁ a) (y : TateEvenCohom χ₁ m₁ b),
      f (a + b) (tateEvenCup χ₁ m₁ x y) = tateEvenCup χ₂ m₂ (f a x) (f b y)) :
    TateEvenCohomRing χ₁ m₁ →+* TateEvenCohomRing χ₂ m₂ where
  toFun a := ⟨DirectSum.map f a.toDirectSum⟩
  map_zero' := TateEvenCohomRing.ext (map_zero _)
  map_add' a b := TateEvenCohomRing.ext (map_add _ a.toDirectSum b.toDirectSum)
  map_one' := TateEvenCohomRing.ext (by
    change DirectSum.map f (DirectSum.of _ 0 (tateEvenOne χ₁ m₁)) =
      DirectSum.of _ 0 (tateEvenOne χ₂ m₂)
    rw [DirectSum.map_of, hone])
  map_mul' a b := by
    suffices ∀ u v : DirectSum ℕ (TateEvenCohom χ₁ m₁),
        DirectSum.map f (u * v) = DirectSum.map f u * DirectSum.map f v from
      TateEvenCohomRing.ext (this a.toDirectSum b.toDirectSum)
    intro u
    induction u using DirectSum.induction_on with
    | zero => intro v; simp
    | of i xi =>
      intro v
      induction v using DirectSum.induction_on with
      | zero => simp
      | of j yj =>
        simp only [DirectSum.of_mul_of, DirectSum.map_of]
        exact congrArg (DirectSum.of _ (i + j)) (hcup xi yj)
      | add v₁ v₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ => intro v; simp [add_mul, ih₁, ih₂]

/-- Equivariant `TopRep` morphism induced by `modPowReduce χ w h` (`m ≤ n`)
(`\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def modPowReduceTopRepHom (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) {m n : ℕ} (h : m ≤ n) :
    modPowTopRep χ w n ⟶ modPowTopRep χ w m :=
  ofDiscreteModuleMap (modPowReduce χ w h) (modPowReduce_equivariant χ w h)

/-- Homogeneous level-transition map (`m ≤ n`, `\label{def:sct-gcb-cohom-ring}`). -/
@[expose] def tateEvenReduceDeg (χ : G →ₜ* ℤ_[r]ˣ) {m n : ℕ} (h : m ≤ n) (i : ℕ) :
    TateEvenCohom χ n i →+ TateEvenCohom χ m i :=
  (ContinuousCohomology.coeffMap
    (modPowReduceTopRepHom χ (i : ℤ) h) (2 * i)).hom.toLinearMap.toAddMonoidHom

/-- Graded level-reduction ring homomorphism (`m ≤ n`, `\label{def:sct-gcb-cohom-ring}`). -/
def tateEvenReduceRingHom (χ : G →ₜ* ℤ_[r]ˣ) {m n : ℕ} (h : m ≤ n) :
    TateEvenCohomRing χ n →+* TateEvenCohomRing χ m :=
  mkTateEvenRingHom (tateEvenReduceDeg χ h)
    (by
      apply (ConcreteCategory.bijective_of_isIso
        (_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom).1
      have hc := ConcreteCategory.congr_hom
        (coeffMap_comp_zeroIso_hom.{0, u, u} (modPowReduceTopRepHom χ 0 h)) (tateEvenOne χ n)
      simp only [ConcreteCategory.comp_apply] at hc
      change (_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom
          (ContinuousCohomology.coeffMap.{0, u, u} (modPowReduceTopRepHom χ 0 h) 0
            (tateEvenOne χ n)) = _
      rw [hc]
      apply Subtype.ext
      have hL : (((TopRep.invariantsFunctor ℤ_[r] G).map (modPowReduceTopRepHom χ 0 h))
            ((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 n)).hom
              (tateEvenOne χ n))).1 =
          (modPowReduceTopRepHom χ 0 h).hom (modPowUnit χ n) := by
        change (modPowReduceTopRepHom χ 0 h).hom
            (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 n)).hom
              (tateEvenOne χ n)).1) = _
        congr 1
        exact coe_zeroIso_tateEvenOne χ n
      have hR : (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom
          (tateEvenOne χ m)).1 : ModPowTateTwist χ 0 m) = modPowUnit χ m :=
        coe_zeroIso_tateEvenOne χ m
      rw [hL, hR]; exact ModPowTateTwist.ext (map_one _))
    (fun {a b} x y ↦ by
      rw [tateEvenCup_apply, tateEvenCup_apply]
      have hnat := ConcreteCategory.congr_hom
        (degreeCast_naturality
          (fun d ↦ ContinuousCohomology.coeffMap (modPowReduceTopRepHom χ ((a + b : ℕ) : ℤ) h) d)
          (by omega : 2 * a + 2 * b = 2 * (a + b)))
        ((tateTwistNatPairing χ n a b).cup (2 * a) (2 * b) x y)
      simp only [ConcreteCategory.comp_apply] at hnat
      change ContinuousCohomology.coeffMap (modPowReduceTopRepHom χ ((a + b : ℕ) : ℤ) h)
          (2 * (a + b)) ((degreeCast _ _).hom _) = _
      rw [← hnat]
      congr 1
      have hbil : ∀ (u : ModPowTateTwist χ (a : ℤ) n) (v : ModPowTateTwist χ (b : ℤ) n),
          (modPowReduceTopRepHom χ ((a + b : ℕ) : ℤ) h) ((tateTwistNatPairing χ n a b).bil u v) =
            (tateTwistNatPairing χ m a b).bil
              ((modPowReduceTopRepHom χ (a : ℤ) h) u) ((modPowReduceTopRepHom χ (b : ℤ) h) v) :=
        fun u v ↦ ModPowTateTwist.ext (map_mul _ u.val v.val)
      exact (tateTwistNatPairing χ n a b).cup_coeffMap (tateTwistNatPairing χ m a b)
        (modPowReduceTopRepHom χ (a : ℤ) h) (modPowReduceTopRepHom χ (b : ℤ) h)
        (modPowReduceTopRepHom χ ((a + b : ℕ) : ℤ) h) hbil (2 * a) (2 * b) x y)

@[simp] theorem tateEvenReduceRingHom_ofHomog (χ : G →ₜ* ℤ_[r]ˣ) {m n : ℕ} (h : m ≤ n)
    (i : ℕ) (x : TateEvenCohom χ n i) :
    tateEvenReduceRingHom χ h (TateEvenCohomRing.ofHomog χ n i x) =
      TateEvenCohomRing.ofHomog χ m i (tateEvenReduceDeg χ h i x) :=
  TateEvenCohomRing.ext (DirectSum.map_of _ _ _)

private theorem directSum_map_apply {α β : ℕ → Type u}
    [∀ i, AddCommMonoid (α i)] [∀ i, AddCommMonoid (β i)]
    (f : ∀ i, α i →+ β i) (x : DirectSum ℕ α) (i : ℕ) :
    (DirectSum.map f x) i = f i (x i) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [DirectSum.map_of]
    by_cases h : j = i
    · subst h; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]
  | add x₁ x₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Reflexivity `tateEvenReduceRingHom χ (le_refl m) = RingHom.id _`
(`\label{thm:sct-gcb-cohom-ring}`). -/
@[simp] theorem tateEvenReduceRingHom_refl (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    tateEvenReduceRingHom χ (le_refl m) = RingHom.id (TateEvenCohomRing χ m) := by
  apply RingHom.ext; intro a
  refine TateEvenCohomRing.ext_degProj χ m fun i ↦ ?_
  have hid : modPowReduceTopRepHom χ (i : ℤ) (le_refl m) = 𝟙 _ :=
    TopRep.hom_ext (DFunLike.ext _ _ fun (x : ModPowTateTwist χ (i : ℤ) m) ↦
      LinearMap.congr_fun (modPowReduce_self χ (i : ℤ) m) x)
  change (DirectSum.map (tateEvenReduceDeg χ (le_refl m)) a.toDirectSum) i = a.toDirectSum i
  rw [directSum_map_apply]
  change ContinuousCohomology.coeffMap (modPowReduceTopRepHom χ (i : ℤ) (le_refl m)) (2 * i) _ = _
  rw [hid, ContinuousCohomology.coeffMap_id]; rfl

/-- Transitivity `(tateEvenReduceRingHom χ h₁).comp (tateEvenReduceRingHom χ h₂) =
tateEvenReduceRingHom χ (h₁.trans h₂)` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem tateEvenReduceRingHom_comp (χ : G →ₜ* ℤ_[r]ˣ) {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (tateEvenReduceRingHom χ h₁).comp (tateEvenReduceRingHom χ h₂) =
      tateEvenReduceRingHom χ (h₁.trans h₂) := by
  apply RingHom.ext; intro a
  refine TateEvenCohomRing.ext_degProj χ k fun i ↦ ?_
  have hhom : modPowReduceTopRepHom χ (i : ℤ) h₂ ≫ modPowReduceTopRepHom χ (i : ℤ) h₁ =
      modPowReduceTopRepHom χ (i : ℤ) (h₁.trans h₂) :=
    TopRep.hom_ext (DFunLike.ext _ _ fun (x : ModPowTateTwist χ (i : ℤ) n) ↦
      LinearMap.congr_fun (modPowReduce_comp_modPowReduce χ (i : ℤ) h₁ h₂) x)
  change (DirectSum.map (tateEvenReduceDeg χ h₁)
      (DirectSum.map (tateEvenReduceDeg χ h₂) a.toDirectSum)) i =
    (DirectSum.map (tateEvenReduceDeg χ (h₁.trans h₂)) a.toDirectSum) i
  rw [directSum_map_apply, directSum_map_apply, directSum_map_apply]
  change ContinuousCohomology.coeffMap _ (2 * i) (ContinuousCohomology.coeffMap _ (2 * i) _) = _
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, hhom]
  rfl

private def pullbackTopRepHom {H : Type u} [Group H] [TopologicalSpace H]
    (φ : H →ₜ* G) (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    TopRep.res (φ : H →* G) (modPowTopRep χ w m) ⟶ modPowTopRep (χ.comp φ) w m :=
  ofDiscreteModulePair (φ : H →* G)
    { toFun := fun x ↦ ⟨x.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun h x ↦ ModPowTateTwist.ext (by
      change (φ h • x).val = (h • (⟨x.val⟩ : ModPowTateTwist (χ.comp φ) w m)).val
      rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
        charPow_apply, charPow_apply]
      rfl))

omit [IsTopologicalGroup G] in
private theorem pullbackTopRepHom_apply {H : Type u} [Group H] [TopologicalSpace H]
    (φ : H →ₜ* G) (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ)
    (x : ModPowTateTwist χ w m) :
    ((pullbackTopRepHom φ χ w m).hom x : ModPowTateTwist (χ.comp φ) w m) = ⟨x.val⟩ :=
  ofDiscreteModulePair_hom_apply (φ : H →* G)
    { toFun := fun y : ModPowTateTwist χ w m ↦ (⟨y.val⟩ : ModPowTateTwist (χ.comp φ) w m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } _ x

/-- Degree-$2i$ pullback along `φ : H →ₜ* G` (`\label{def:sct-gcb-cohom-ring}`). -/
def tateEvenPullbackDeg {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) (χ : G →ₜ* ℤ_[r]ˣ) (m i : ℕ) :
    TateEvenCohom χ m i →+ TateEvenCohom (χ.comp φ) m i :=
  (_root_.ContinuousCohomology.map φ
    (pullbackTopRepHom φ χ (i : ℤ) m) (2 * i)).hom.toLinearMap.toAddMonoidHom

/-- Graded pullback ring homomorphism along `φ : H →ₜ* G`
(`\label{def:sct-gcb-cohom-ring}`). -/
def tateEvenPullbackRingHom {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    TateEvenCohomRing χ m →+* TateEvenCohomRing (χ.comp φ) m :=
  mkTateEvenRingHom (tateEvenPullbackDeg φ χ m)
    (by
      apply (ConcreteCategory.bijective_of_isIso
        (_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep (χ.comp φ) 0 m)).hom).1
      have hc := ConcreteCategory.congr_hom
        (map_comp_zeroIso_hom.{0, u, u} φ (pullbackTopRepHom φ χ 0 m)) (tateEvenOne χ m)
      simp only [ConcreteCategory.comp_apply] at hc
      change (_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep (χ.comp φ) 0 m)).hom
          (_root_.ContinuousCohomology.map.{0, u, u} φ (pullbackTopRepHom φ χ 0 m) 0
            (tateEvenOne χ m)) = _
      rw [hc]
      apply Subtype.ext
      have hL : ((TopRep.invariantsResMap (φ : H →* G) (pullbackTopRepHom φ χ 0 m))
            ((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom
              (tateEvenOne χ m))).1 =
          (pullbackTopRepHom φ χ 0 m).hom (modPowUnit χ m) := by
        change (pullbackTopRepHom φ χ 0 m).hom
            (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep χ 0 m)).hom
              (tateEvenOne χ m)).1) = _
        congr 1
        exact coe_zeroIso_tateEvenOne χ m
      have hR : (((_root_.ContinuousCohomology.zeroIso.{0, u, u} (modPowTopRep (χ.comp φ) 0 m)).hom
          (tateEvenOne (χ.comp φ) m)).1 : ModPowTateTwist (χ.comp φ) 0 m) =
          modPowUnit (χ.comp φ) m :=
        coe_zeroIso_tateEvenOne (χ.comp φ) m
      rw [hL, hR]; exact pullbackTopRepHom_apply φ χ 0 m (modPowUnit χ m))
    (fun {a b} x y ↦ by
      rw [tateEvenCup_apply, tateEvenCup_apply]
      have hnat := ConcreteCategory.congr_hom
        (degreeCast_naturality
          (fun d ↦ _root_.ContinuousCohomology.map φ (pullbackTopRepHom φ χ ((a + b : ℕ) : ℤ) m) d)
          (by omega : 2 * a + 2 * b = 2 * (a + b)))
        ((tateTwistNatPairing χ m a b).cup (2 * a) (2 * b) x y)
      simp only [ConcreteCategory.comp_apply] at hnat
      change _root_.ContinuousCohomology.map φ (pullbackTopRepHom φ χ ((a + b : ℕ) : ℤ) m)
          (2 * (a + b)) ((degreeCast _ _).hom _) = _
      rw [← hnat]
      congr 1
      have hbil : ∀ (u : ModPowTateTwist χ (a : ℤ) m) (v : ModPowTateTwist χ (b : ℤ) m),
          (pullbackTopRepHom φ χ ((a + b : ℕ) : ℤ) m).hom ((tateTwistNatPairing χ m a b).bil u v) =
            (tateTwistNatPairing (χ.comp φ) m a b).bil
              ((pullbackTopRepHom φ χ (a : ℤ) m).hom u)
              ((pullbackTopRepHom φ χ (b : ℤ) m).hom v) := fun u v ↦ by
        have hu := pullbackTopRepHom_apply φ χ (a : ℤ) m u
        have hv := pullbackTopRepHom_apply φ χ (b : ℤ) m v
        have huv := pullbackTopRepHom_apply φ χ ((a + b : ℕ) : ℤ) m ⟨u.val * v.val⟩
        change (pullbackTopRepHom φ χ ((a + b : ℕ) : ℤ) m).hom ⟨u.val * v.val⟩ =
          (tateTwistNatPairing (χ.comp φ) m a b).bil
            ((pullbackTopRepHom φ χ (a : ℤ) m).hom u)
            ((pullbackTopRepHom φ χ (b : ℤ) m).hom v)
        rw [huv, hu, hv]
        rfl
      exact (tateTwistNatPairing χ m a b).cup_map (tateTwistNatPairing (χ.comp φ) m a b) φ
        (pullbackTopRepHom φ χ (a : ℤ) m) (pullbackTopRepHom φ χ (b : ℤ) m)
        (pullbackTopRepHom φ χ ((a + b : ℕ) : ℤ) m) hbil (2 * a) (2 * b) x y)

private def modPowIntIso (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    ofDiscreteModule ℤ G (ModPowTateTwist χ 1 m) ≅
      TopRep.restrictScalarsInt.obj (modPowTopRep χ 1 m) where
  hom := TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨⟨⟨id, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, continuous_of_discreteTopology⟩
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
        have h1 := ofDiscreteModule_ρ_apply_apply (R := ℤ) (G := G)
          (M := ModPowTateTwist χ 1 m) g x
        have h2 := TopRep.restrictScalarsInt_obj_ρ_apply (modPowTopRep χ 1 m) g x
        have h3 := ofDiscreteModule_ρ_apply_apply (R := ℤ_[r]) (G := G)
          (M := ModPowTateTwist χ 1 m) g x
        exact h1.trans (h3.symm.trans h2.symm) }
  inv := TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨⟨⟨id, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
          let _ : DiscreteTopology (modPowTopRep χ 1 m).V :=
            inferInstanceAs (DiscreteTopology (ModPowTateTwist χ 1 m))
          continuous_of_discreteTopology⟩
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
        have h1 := ofDiscreteModule_ρ_apply_apply (R := ℤ) (G := G)
          (M := ModPowTateTwist χ 1 m) g x
        have h2 := TopRep.restrictScalarsInt_obj_ρ_apply (modPowTopRep χ 1 m) g x
        have h3 := ofDiscreteModule_ρ_apply_apply (R := ℤ_[r]) (G := G)
          (M := ModPowTateTwist χ 1 m) g x
        exact (h2.trans h3).trans h1.symm }
  hom_inv_id := TopRep.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
  inv_hom_id := TopRep.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)

private def modPowCohomIntIso (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    continuousCohomology.{0, u, u} 2 (ofDiscreteModule ℤ G (ModPowTateTwist χ 1 m)) ≅
      TopModuleCat.restrictScalarsInt.obj
        (continuousCohomology.{0, u, u} 2 (modPowTopRep χ 1 m)) :=
  { hom := ContinuousCohomology.coeffMap.{0, u, u} (modPowIntIso χ m).hom 2
    inv := ContinuousCohomology.coeffMap.{0, u, u} (modPowIntIso χ m).inv 2
    hom_inv_id := by
      rw [← ContinuousCohomology.coeffMap_comp, (modPowIntIso χ m).hom_inv_id,
        ContinuousCohomology.coeffMap_id]
    inv_hom_id := by
      rw [← ContinuousCohomology.coeffMap_comp, (modPowIntIso χ m).inv_hom_id,
        ContinuousCohomology.coeffMap_id] } ≪≫
    restrictScalarsIntIso.{0, u, u} (modPowTopRep χ 1 m) 2

/-- Canonical degree-$2$ identification
`H2 G (ModPowTateTwist χ 1 m) ≃+ TateEvenCohom χ m 1` for locally compact `G`
(`\label{def:sct-gcb-cohom-ring}`). -/
def explicitH2EquivTateEvenOne [LocallyCompactSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    H2 G (ModPowTateTwist χ 1 m) ≃+ TateEvenCohom χ m 1 :=
  (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 1 m)).trans
    (modPowCohomIntIso χ m).toContinuousLinearEquiv.toAddEquiv

/-- Exact compatibility of `tateEvenReduceDeg χ h 1` with `GaloisTwistTower.modPowSecondStep`
under `explicitH2EquivTateEvenOne` (`\label{thm:sct-gcb-cohom-ring}`). -/
theorem tateEvenReduceDeg_one_compat [LocallyCompactSpace G] (χ : G →ₜ* ℤ_[r]ˣ)
    {m n : ℕ} (h : m ≤ n) (x : H2 G (ModPowTateTwist χ 1 n)) :
    tateEvenReduceDeg χ h 1 (explicitH2EquivTateEvenOne χ n x) =
      explicitH2EquivTateEvenOne χ m (modPowSecondStep χ 1 h x) := by
  let fG : ModPowTateTwist χ 1 n →+[G] ModPowTateTwist χ 1 m :=
    { toFun := modPowReduce χ 1 h
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ 1 h }
  have hfG : ∀ (g : G) (v : ModPowTateTwist χ 1 n),
      fG.toAddMonoidHom.toIntLinearMap (g • v) = g • fG.toAddMonoidHom.toIntLinearMap v :=
    fun g v ↦ map_smul fG g v
  have h1 := explicitH2AddEquivContinuousCohomology_coeffMap G (ModPowTateTwist χ 1 n)
    (ModPowTateTwist χ 1 m) fG x
  have hsq : ofDiscreteModuleMap fG.toAddMonoidHom.toIntLinearMap hfG ≫
      (modPowIntIso χ m).hom =
      (modPowIntIso χ n).hom ≫
        TopRep.restrictScalarsInt.map (modPowReduceTopRepHom χ 1 h) :=
    TopRep.hom_ext (DFunLike.ext _ _ fun v ↦ by
      have hL : ((ofDiscreteModuleMap fG.toAddMonoidHom.toIntLinearMap hfG ≫
          (modPowIntIso χ m).hom).hom v : ModPowTateTwist χ 1 m) = modPowReduce χ 1 h v :=
        ofDiscreteModuleMap_hom_apply fG.toAddMonoidHom.toIntLinearMap hfG v
      have hR : (((modPowIntIso χ n).hom ≫
          TopRep.restrictScalarsInt.map (modPowReduceTopRepHom χ 1 h)).hom v :
          ModPowTateTwist χ 1 m) = modPowReduce χ 1 h v :=
        (TopRep.restrictScalarsInt_map_hom_apply (modPowReduceTopRepHom χ 1 h)
          (show (modPowTopRep χ 1 n).V from v)).trans
          (ofDiscreteModuleMap_hom_apply (modPowReduce χ 1 h) (modPowReduce_equivariant χ 1 h) v)
      exact hL.trans hR.symm)
  have h2L := ConcreteCategory.congr_hom
    (ContinuousCohomology.coeffMap_comp.{0, u, u}
      (ofDiscreteModuleMap fG.toAddMonoidHom.toIntLinearMap hfG)
      (modPowIntIso χ m).hom 2)
    (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 1 n) x)
  have h2R := ConcreteCategory.congr_hom
    (ContinuousCohomology.coeffMap_comp.{0, u, u} (modPowIntIso χ n).hom
      (TopRep.restrictScalarsInt.map (modPowReduceTopRepHom χ 1 h)) 2)
    (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 1 n) x)
  have h2M := ConcreteCategory.congr_hom
    (congrArg (fun u ↦ ContinuousCohomology.coeffMap.{0, u, u} u 2) hsq)
    (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 1 n) x)
  have h2 := h2L.symm.trans (h2M.trans h2R)
  simp only [ConcreteCategory.comp_apply] at h2
  have h3 := ConcreteCategory.congr_hom
    (coeffMap_comp_restrictScalarsIntIso_hom.{0, u, u} 2 (modPowReduceTopRepHom χ 1 h))
    (ContinuousCohomology.coeffMap.{0, u, u} (modPowIntIso χ n).hom 2
      (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 1 n) x))
  simp only [ConcreteCategory.comp_apply] at h3
  change (TopModuleCat.restrictScalarsInt.map
      (ContinuousCohomology.coeffMap.{0, u, u} (modPowReduceTopRepHom χ 1 h) 2))
      ((restrictScalarsIntIso.{0, u, u} (modPowTopRep χ 1 n) 2).hom
        (ContinuousCohomology.coeffMap.{0, u, u} (modPowIntIso χ n).hom 2
          (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 1 n) x))) =
    (restrictScalarsIntIso.{0, u, u} (modPowTopRep χ 1 m) 2).hom
      (ContinuousCohomology.coeffMap.{0, u, u} (modPowIntIso χ m).hom 2
        (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 1 m)
          (explicitCoeff2 G (ModPowTateTwist χ 1 n) fG continuous_of_discreteTopology x)))
  rw [← h3, ← h2, h1]

end TateEvenCohomologyRing

/-! ### 2. Kronecker Tensor Product on $\mathrm{GL}_N(R)$ & Semidirect-Product Weyl Invariance -/

section KroneckerAndSemidirect

/-- Kronecker tensor product homomorphism
$\otimes_{N,M} : \mathrm{GL}_N(R) \times \mathrm{GL}_M(R) \to \mathrm{GL}_{NM}(R)$
(`\label{def:sct-gcb-kronecker}`). -/
@[expose] def kroneckerGLHom (R : Type*) [CommRing R] (N M : ℕ) :
    GL (Fin N) R × GL (Fin M) R →* GL (Fin (N * M)) R where
  toFun p := finProdFinEquiv.reindexGL R (GeneralLinearGroup.kronecker p.1 p.2)
  map_one' := Units.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective j
    simp [Equiv.coe_reindexGL, GeneralLinearGroup.kronecker, Matrix.one_apply]
  map_mul' p q := by
    rw [← map_mul (finProdFinEquiv.reindexGL R)]
    congr 1
    apply Units.ext
    exact Matrix.mul_kronecker_mul p.1.val q.1.val p.2.val q.2.val

/-- Compatibility of `kroneckerGLHom` with `diagonalTorusHom`:
$\mathrm{diag}(u) \otimes \mathrm{diag}(v) = \mathrm{diag}((u_a v_b)_{(a,b)})$
(`\label{thm:sct-gcb-kronecker}`). -/
@[simp] theorem kroneckerGLHom_diagonalTorusHom (R : Type*) [CommRing R] (N M : ℕ)
    (u : Fin N → Rˣ) (v : Fin M → Rˣ) :
    kroneckerGLHom R N M (diagonalTorusHom R N u, diagonalTorusHom R M v) =
      diagonalTorusHom R (N * M)
        (fun k ↦ u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2) := by
  apply Units.ext; ext i j
  obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective j
  change (((finProdFinEquiv.reindexGL R
      (GeneralLinearGroup.kronecker (diagonalTorusHom R N u) (diagonalTorusHom R M v))) :
        Matrix _ _ R) (finProdFinEquiv i) (finProdFinEquiv j)) = _
  simp only [Equiv.coe_reindexGL, submatrix_apply, finProdFinEquiv.symm_apply_apply,
    coe_diagonalTorusHom, Matrix.diagonal_apply, finProdFinEquiv.apply_eq_iff_eq,
    GeneralLinearGroup.kronecker, Matrix.diagonal_kronecker_diagonal]
  split_ifs <;> simp

/-- Determinant formula $\det(A \otimes B) = \det(A)^M \det(B)^N$ for `kroneckerGLHom`
(`\label{thm:sct-gcb-kronecker}`). -/
@[simp] theorem det_kroneckerGLHom (R : Type*) [CommRing R] (N M : ℕ)
    (A : GL (Fin N) R) (B : GL (Fin M) R) :
    GeneralLinearGroup.det (kroneckerGLHom R N M (A, B)) =
      GeneralLinearGroup.det A ^ M * GeneralLinearGroup.det B ^ N := by
  apply Units.ext
  change (GeneralLinearGroup.det (finProdFinEquiv.reindexGL R
      (GeneralLinearGroup.kronecker A B)) : R) = _
  simp only [GeneralLinearGroup.val_det_apply, Equiv.coe_reindexGL, Matrix.det_submatrix_equiv_self]
  change Matrix.det (A.val ⊗ₖ B.val) = _
  rw [Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- Ring-homomorphism naturality of `kroneckerGLHom` (`\label{thm:sct-gcb-kronecker}`). -/
theorem map_kroneckerGLHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N M : ℕ)
    (A : GL (Fin N) R) (B : GL (Fin M) R) :
    GeneralLinearGroup.map f (kroneckerGLHom R N M (A, B)) =
      kroneckerGLHom S N M (GeneralLinearGroup.map f A, GeneralLinearGroup.map f B) := by
  apply Units.ext; ext i j
  obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective j
  change f (((finProdFinEquiv.reindexGL R (GeneralLinearGroup.kronecker A B)) :
      Matrix _ _ R) (finProdFinEquiv i) (finProdFinEquiv j)) =
    (((finProdFinEquiv.reindexGL S
      (GeneralLinearGroup.kronecker (GeneralLinearGroup.map f A) (GeneralLinearGroup.map f B))) :
        Matrix _ _ S) (finProdFinEquiv i) (finProdFinEquiv j))
  simp [Equiv.coe_reindexGL, GeneralLinearGroup.kronecker, map_mul]

/-- Tensor product of split torus character tuples $(u \otimes v)_k = u_{k_1} \cdot v_{k_2}$
(`\label{def:sct-gcb-kronecker}`). -/
@[expose] def tensorTorusChars {Γ R : Type*} [Monoid Γ] [CommRing R] {N M : ℕ}
    (u : Fin N → (Γ →* Rˣ)) (v : Fin M → (Γ →* Rˣ)) : Fin (N * M) → (Γ →* Rˣ) :=
  fun k ↦ u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2

/-- Compatibility of `kroneckerGLHom` with split torus representations
(`\label{thm:sct-gcb-kronecker}`). -/
theorem kroneckerGLHom_comp_split {Γ R : Type*} [Monoid Γ] [CommRing R] {N M : ℕ}
    (u : Fin N → (Γ →* Rˣ)) (v : Fin M → (Γ →* Rˣ)) :
    (kroneckerGLHom R N M).comp
        (((diagonalTorusHom R N).comp (MonoidHom.pi u)).prod
          ((diagonalTorusHom R M).comp (MonoidHom.pi v))) =
      (diagonalTorusHom R (N * M)).comp (MonoidHom.pi (tensorTorusChars u v)) := by
  ext x : 1
  simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, kroneckerGLHom_diagonalTorusHom]
  congr 1

/-- Locally compact topological semidirect product $H \rtimes_\alpha G$ where $H$ carries the
discrete topology and $G$ acts on $H$ with open point stabilizers
(`\label{def:sct-gcb-kronecker}`). -/
@[ext]
structure DiscreteSemidirect (H G : Type u) [Group H] [Group G] (α : G →* MulAut H) : Type u where
  /-- Underlying element of `H ⋊[α] G`. -/
  toSemidirect : H ⋊[α] G

namespace DiscreteSemidirect

variable {H G : Type u} [Group H] [Group G] {α : G →* MulAut H}

instance instGroup : Group (DiscreteSemidirect H G α) :=
  Equiv.group ⟨toSemidirect, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem toSemidirect_one : (1 : DiscreteSemidirect H G α).toSemidirect = 1 := by rfl

@[simp] theorem toSemidirect_mul (x y : DiscreteSemidirect H G α) :
    (x * y).toSemidirect = x.toSemidirect * y.toSemidirect := by rfl

@[simp] theorem toSemidirect_inv (x : DiscreteSemidirect H G α) :
    x⁻¹.toSemidirect = x.toSemidirect⁻¹ := by rfl

/-- Product topology on `DiscreteSemidirect H G α` with discrete `H` and ambient topology on `G`. -/
@[expose, instance_reducible]
def instTopologicalSpace [TopologicalSpace G] :
    TopologicalSpace (DiscreteSemidirect H G α) :=
  let _ : TopologicalSpace H := ⊥
  TopologicalSpace.induced (fun x : DiscreteSemidirect H G α ↦
    (x.toSemidirect.left, x.toSemidirect.right)) inferInstance

attribute [local instance] instTopologicalSpace

private def toProdHomeomorph [TopologicalSpace G] :
    let _ : TopologicalSpace H := ⊥
    DiscreteSemidirect H G α ≃ₜ H × G :=
  let _ : TopologicalSpace H := ⊥
  { toFun := fun x ↦ (x.toSemidirect.left, x.toSemidirect.right)
    invFun := fun p ↦ ⟨⟨p.1, p.2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

/-- `LocallyCompactSpace` on `DiscreteSemidirect H G α` whenever `G` is locally compact
(`\label{thm:sct-gcb-kronecker}`). -/
theorem instLocallyCompactSpace [TopologicalSpace G] [LocallyCompactSpace G] :
    LocallyCompactSpace (DiscreteSemidirect H G α) := by
  let _ : TopologicalSpace H := ⊥
  have _ : DiscreteTopology H := ⟨rfl⟩
  exact (toProdHomeomorph (α := α)).isOpenEmbedding.locallyCompactSpace

/-- `IsTopologicalGroup` on `DiscreteSemidirect H G α` whenever `G` is a topological group and
every orbit map `g ↦ α g h` is locally constant (`\label{thm:sct-gcb-kronecker}`). -/
theorem instIsTopologicalGroup [TopologicalSpace G] [IsTopologicalGroup G]
    (hα : ∀ h : H, @Continuous G H _ ⊥ (fun g ↦ α g h)) :
    IsTopologicalGroup (DiscreteSemidirect H G α) := by
  let _ : TopologicalSpace H := ⊥
  have _ : DiscreteTopology H := ⟨rfl⟩
  have hact : Continuous (fun p : G × H ↦ α p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr hα
  have hL : Continuous (fun x : DiscreteSemidirect H G α ↦ x.toSemidirect.left) :=
    continuous_fst.comp (toProdHomeomorph (α := α)).continuous
  have hR : Continuous (fun x : DiscreteSemidirect H G α ↦ x.toSemidirect.right) :=
    continuous_snd.comp (toProdHomeomorph (α := α)).continuous
  have hmul : ContinuousMul (DiscreteSemidirect H G α) :=
    ⟨(toProdHomeomorph (α := α)).isInducing.continuous_iff.mpr (Continuous.prodMk
      ((continuous_of_discreteTopology (f := fun q : H × H ↦ q.1 * q.2)).comp
        ((hL.comp continuous_fst).prodMk
          (hact.comp ((hR.comp continuous_fst).prodMk (hL.comp continuous_snd)))))
      ((hR.comp continuous_fst).mul (hR.comp continuous_snd)))⟩
  have hinv : ContinuousInv (DiscreteSemidirect H G α) :=
    ⟨(toProdHomeomorph (α := α)).isInducing.continuous_iff.mpr (Continuous.prodMk
      (hact.comp (hR.inv.prodMk ((continuous_of_discreteTopology (f := fun h : H ↦ h⁻¹)).comp hL)))
      hR.inv)⟩
  exact {}

/-- Continuous projection `DiscreteSemidirect H G α →ₜ* G` (`\label{def:sct-gcb-kronecker}`). -/
@[expose]
def rightHom [TopologicalSpace G] : DiscreteSemidirect H G α →ₜ* G where
  toFun x := x.toSemidirect.right
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    let _ : TopologicalSpace H := ⊥
    exact continuous_snd.comp (toProdHomeomorph (α := α)).continuous

@[simp] theorem rightHom_apply [TopologicalSpace G] (x : DiscreteSemidirect H G α) :
    rightHom x = x.toSemidirect.right := by
  rfl

/-- Equivariant continuous semidirect-product homomorphism induced by a $G$-equivariant group
homomorphism `φ : H₁ →* H₂` (`\label{def:sct-gcb-kronecker}`). -/
@[expose]
def mapLeft [TopologicalSpace G] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    {α₁ : G →* MulAut H₁} {α₂ : G →* MulAut H₂} (φ : H₁ →* H₂)
    (hφ : ∀ (g : G) (h : H₁), φ (α₁ g h) = α₂ g (φ h)) :
    DiscreteSemidirect H₁ G α₁ →ₜ* DiscreteSemidirect H₂ G α₂ where
  toFun x := ⟨⟨φ x.toSemidirect.left, x.toSemidirect.right⟩⟩
  map_one' := DiscreteSemidirect.ext (SemidirectProduct.ext (map_one φ) rfl)
  map_mul' x y := DiscreteSemidirect.ext (SemidirectProduct.ext (by
    change φ (x.toSemidirect.left * α₁ x.toSemidirect.right y.toSemidirect.left) =
      φ x.toSemidirect.left * α₂ x.toSemidirect.right (φ y.toSemidirect.left)
    rw [map_mul, hφ]) rfl)
  continuous_toFun := by
    let _ : TopologicalSpace H₁ := ⊥
    let _ : TopologicalSpace H₂ := ⊥
    have _ : DiscreteTopology H₁ := ⟨rfl⟩
    exact (toProdHomeomorph (α := α₂)).isInducing.continuous_iff.mpr
      (((continuous_of_discreteTopology (f := φ)).comp
          (continuous_fst.comp (toProdHomeomorph (α := α₁)).continuous)).prodMk
        (continuous_snd.comp (toProdHomeomorph (α := α₁)).continuous))

theorem rightHom_mapLeft [TopologicalSpace G] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    {α₁ : G →* MulAut H₁} {α₂ : G →* MulAut H₂} (φ : H₁ →* H₂)
    (hφ : ∀ (g : G) (h : H₁), φ (α₁ g h) = α₂ g (φ h)) (x : DiscreteSemidirect H₁ G α₁) :
    rightHom (mapLeft φ hφ x) = rightHom x := by
  rfl

@[simp] theorem mapLeft_toSemidirect_left [TopologicalSpace G] {H₁ H₂ : Type u} [Group H₁]
    [Group H₂] {α₁ : G →* MulAut H₁} {α₂ : G →* MulAut H₂} (φ : H₁ →* H₂)
    (hφ : ∀ (g : G) (h : H₁), φ (α₁ g h) = α₂ g (φ h)) (x : DiscreteSemidirect H₁ G α₁) :
    (mapLeft φ hφ x).toSemidirect.left = φ x.toSemidirect.left := by
  rfl

@[simp] theorem mapLeft_toSemidirect_right [TopologicalSpace G] {H₁ H₂ : Type u} [Group H₁]
    [Group H₂] {α₁ : G →* MulAut H₁} {α₂ : G →* MulAut H₂} (φ : H₁ →* H₂)
    (hφ : ∀ (g : G) (h : H₁), φ (α₁ g h) = α₂ g (φ h)) (x : DiscreteSemidirect H₁ G α₁) :
    (mapLeft φ hφ x).toSemidirect.right = x.toSemidirect.right := by
  rfl

end DiscreteSemidirect

attribute [local instance] DiscreteSemidirect.instTopologicalSpace

/-- Entrywise action of a group of ring automorphisms `β : G →* (R ≃+* R)` on `GL (Fin N) R`
(`\label{def:sct-gcb-kronecker}`). -/
@[expose] def ringAutGLAction {G R : Type u} [Group G] [CommRing R] (N : ℕ)
    (β : G →* (R ≃+* R)) : G →* MulAut (GL (Fin N) R) where
  toFun g := GeneralLinearGroup.mapEquiv (Fin N) (β g)
  map_one' := MulEquiv.ext fun A ↦ Units.ext <| Matrix.ext fun i j ↦ by
    change (β 1) ((A : Matrix _ _ R) i j) = _; rw [map_one]; rfl
  map_mul' g₁ g₂ := MulEquiv.ext fun A ↦ Units.ext <| Matrix.ext fun i j ↦ by
    change (β (g₁ * g₂)) ((A : Matrix _ _ R) i j) = (β g₁) ((β g₂) ((A : Matrix _ _ R) i j))
    rw [map_mul]; rfl

/-- Coordinatewise action of a group of ring automorphisms `β : G →* (R ≃+* R)` on `Fin N → Rˣ`
(`\label{def:sct-gcb-kronecker}`). -/
@[expose] def ringAutTorusAction {G R : Type u} [Group G] [CommRing R] (N : ℕ)
    (β : G →* (R ≃+* R)) : G →* MulAut (Fin N → Rˣ) where
  toFun g :=
    { toFun := mapTorusUnits (β g).toRingHom N
      invFun := mapTorusUnits (β g⁻¹).toRingHom N
      left_inv := fun u ↦ funext fun i ↦ Units.ext <| by
        change (β g⁻¹) ((β g) (u i : R)) = (u i : R)
        have h1 : β g⁻¹ * β g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        exact RingEquiv.congr_fun h1 (u i : R)
      right_inv := fun u ↦ funext fun i ↦ Units.ext <| by
        change (β g) ((β g⁻¹) (u i : R)) = (u i : R)
        have h1 : β g * β g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact RingEquiv.congr_fun h1 (u i : R)
      map_mul' := fun u v ↦ map_mul _ u v }
  map_one' := MulEquiv.ext fun u ↦ funext fun i ↦ Units.ext <| by
    change (β 1) (u i : R) = _; rw [map_one]; rfl
  map_mul' g₁ g₂ := MulEquiv.ext fun u ↦ funext fun i ↦ Units.ext <| by
    change (β (g₁ * g₂)) (u i : R) = (β g₁) ((β g₂) (u i : R))
    rw [map_mul]; rfl

/-- Equivariant `TopRep` morphism between right-projected mod-$r^m$ Tate twists along any
projection-preserving semidirect-product homomorphism (`\label{def:sct-gcb-kronecker}`). -/
def semidirectModPowMap {r : ℕ} [Fact r.Prime] {G H₁ H₂ : Type u}
    [Group G] [TopologicalSpace G] [Group H₁] [Group H₂]
    {α₁ : G →* MulAut H₁} {α₂ : G →* MulAut H₂}
    (χ : G →ₜ* ℤ_[r]ˣ) (k : ℤ) (m : ℕ)
    (ψ : DiscreteSemidirect H₁ G α₁ →ₜ* DiscreteSemidirect H₂ G α₂)
    (hψ : ∀ x, DiscreteSemidirect.rightHom (ψ x) = DiscreteSemidirect.rightHom x) :
    TopRep.res ψ.toMonoidHom
        (modPowTopRep (χ.comp (DiscreteSemidirect.rightHom (H := H₂) (α := α₂))) k m) ⟶
      modPowTopRep (χ.comp (DiscreteSemidirect.rightHom (H := H₁) (α := α₁))) k m :=
  ofDiscreteModulePair ψ.toMonoidHom
    ({ toFun := fun x ↦ ⟨x.val⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      ModPowTateTwist (χ.comp (DiscreteSemidirect.rightHom (H := H₂) (α := α₂))) k m →ₗ[ℤ_[r]]
        ModPowTateTwist (χ.comp (DiscreteSemidirect.rightHom (H := H₁) (α := α₁))) k m)
    (fun x v ↦ ModPowTateTwist.ext (by
      change (ψ x • v).val = _
      rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
        charPow_apply, charPow_apply]
      change PadicInt.toZModPow m ((χ (DiscreteSemidirect.rightHom (ψ x)) ^ k : ℤ_[r]ˣ) : ℤ_[r]) *
          v.val = _
      rw [hψ x]; rfl))

private theorem semidirectModPowMap_hom_apply {r : ℕ} [Fact r.Prime] {G H₁ H₂ : Type u}
    [Group G] [TopologicalSpace G] [Group H₁] [Group H₂]
    {α₁ : G →* MulAut H₁} {α₂ : G →* MulAut H₂}
    (χ : G →ₜ* ℤ_[r]ˣ) (k : ℤ) (m : ℕ)
    (ψ : DiscreteSemidirect H₁ G α₁ →ₜ* DiscreteSemidirect H₂ G α₂)
    (hψ : ∀ x, DiscreteSemidirect.rightHom (ψ x) = DiscreteSemidirect.rightHom x)
    (v : ModPowTateTwist (χ.comp (DiscreteSemidirect.rightHom (H := H₂) (α := α₂))) k m) :
    ((semidirectModPowMap χ k m ψ hψ).hom v :
      ModPowTateTwist (χ.comp (DiscreteSemidirect.rightHom (H := H₁) (α := α₁))) k m) = ⟨v.val⟩ :=
  ofDiscreteModulePair_hom_apply ψ.toMonoidHom
    ({ toFun := fun x ↦ ⟨x.val⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      ModPowTateTwist (χ.comp (DiscreteSemidirect.rightHom (H := H₂) (α := α₂))) k m →ₗ[ℤ_[r]]
        ModPowTateTwist (χ.comp (DiscreteSemidirect.rightHom (H := H₁) (α := α₁))) k m) _ v

private theorem semidirect_map_eq_of_fixed_conj {r : ℕ} [Fact r.Prime] {G H₁ H₂ : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group H₁] [Group H₂] {α₁ : G →* MulAut H₁} {α₂ : G →* MulAut H₂}
    (χ : G →ₜ* ℤ_[r]ˣ) (m d : ℕ) (k : ℤ)
    (hα₁ : ∀ h : H₁, @Continuous G H₁ _ ⊥ (fun g ↦ α₁ g h))
    (hα₂ : ∀ h : H₂, @Continuous G H₂ _ ⊥ (fun g ↦ α₂ g h))
    (φ : H₁ →* H₂) (hφ : ∀ g h, φ (α₁ g h) = α₂ g (φ h))
    (τ : H₁ →* H₁) (hτ : ∀ g h, τ (α₁ g h) = α₁ g (τ h))
    (g₀ : H₂) (hg₀ : ∀ g, α₂ g g₀ = g₀) (hconj : ∀ h, φ (τ h) = g₀⁻¹ * φ h * g₀) :
    have _ : IsTopologicalGroup (DiscreteSemidirect H₂ G α₂) :=
      DiscreteSemidirect.instIsTopologicalGroup hα₂
    have _ : LocallyCompactSpace (DiscreteSemidirect H₂ G α₂) :=
      DiscreteSemidirect.instLocallyCompactSpace
    have _ : IsTopologicalGroup (DiscreteSemidirect H₁ G α₁) :=
      DiscreteSemidirect.instIsTopologicalGroup hα₁
    let ι := DiscreteSemidirect.mapLeft φ hφ
    let τm := DiscreteSemidirect.mapLeft τ hτ
    let fι := semidirectModPowMap χ k m ι (DiscreteSemidirect.rightHom_mapLeft φ hφ)
    let fτ := semidirectModPowMap χ k m τm (DiscreteSemidirect.rightHom_mapLeft τ hτ)
    _root_.ContinuousCohomology.map ι fι d ≫ _root_.ContinuousCohomology.map τm fτ d =
      _root_.ContinuousCohomology.map ι fι d := by
  intro _ _ _ ι τm fι fτ
  let gW : DiscreteSemidirect H₂ G α₂ := ⟨⟨g₀, 1⟩⟩
  let cW : DiscreteSemidirect H₂ G α₂ →ₜ* DiscreteSemidirect H₂ G α₂ :=
    { toFun := fun x ↦ gW⁻¹ * x * gW
      map_one' := by simp
      map_mul' := fun x y ↦ by group
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hcW_right : ∀ x, DiscreteSemidirect.rightHom (cW x) = DiscreteSemidirect.rightHom x :=
    fun x ↦ by simp [cW, gW]
  have hcomp_hom : ι.comp τm = cW.comp ι := by
    ext x : 1
    refine DiscreteSemidirect.ext (SemidirectProduct.ext ?_ ?_)
    · change (DiscreteSemidirect.mapLeft φ hφ
          (DiscreteSemidirect.mapLeft τ hτ x)).toSemidirect.left =
        (gW⁻¹ * DiscreteSemidirect.mapLeft φ hφ x * gW).toSemidirect.left
      simp only [gW, DiscreteSemidirect.mapLeft_toSemidirect_left,
        DiscreteSemidirect.mapLeft_toSemidirect_right, DiscreteSemidirect.toSemidirect_mul,
        DiscreteSemidirect.toSemidirect_inv, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        SemidirectProduct.inv_right, SemidirectProduct.mul_right, inv_one, map_one,
        MulAut.one_apply, one_mul, hg₀, hconj]
    · change (DiscreteSemidirect.mapLeft φ hφ
          (DiscreteSemidirect.mapLeft τ hτ x)).toSemidirect.right =
        (cW (DiscreteSemidirect.mapLeft φ hφ x)).toSemidirect.right
      rw [show (cW (DiscreteSemidirect.mapLeft φ hφ x)).toSemidirect.right =
          (DiscreteSemidirect.mapLeft φ hφ x).toSemidirect.right from hcW_right _,
        DiscreteSemidirect.mapLeft_toSemidirect_right,
        DiscreteSemidirect.mapLeft_toSemidirect_right,
        DiscreteSemidirect.mapLeft_toSemidirect_right]
  let fW := semidirectModPowMap χ k m cW hcW_right
  have hgW_act : ∀ v : ModPowTateTwist (χ.comp DiscreteSemidirect.rightHom) k m,
      fW.hom v = (modPowTopRep (χ.comp DiscreteSemidirect.rightHom) k m).ρ gW v := fun v ↦
    ModPowTateTwist.ext (by
      rw [semidirectModPowMap_hom_apply]
      change v.val = (gW • v).val
      rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply,
        show (χ.comp DiscreteSemidirect.rightHom) gW = 1 from map_one χ,
        _root_.one_zpow, Units.val_one, map_one, one_mul])
  have hinner : _root_.ContinuousCohomology.map cW fW d = 𝟙 _ :=
    TauCeti.ContinuousCohomology.map_eq_id_of_inner gW cW (fun _ ↦ rfl) fW hgW_act d
  have hfg : ∀ v : ModPowTateTwist (χ.comp DiscreteSemidirect.rightHom) k m,
      ((TopRep.resFunctor τm.toMonoidHom).map fι ≫ fτ).hom v =
        ((TopRep.resFunctor ι.toMonoidHom).map fW ≫ fι).hom v := fun v ↦ by
    change fτ.hom (fι.hom v) = fι.hom (fW.hom v)
    dsimp only [fτ, fι, fW]
    rw [semidirectModPowMap_hom_apply, semidirectModPowMap_hom_apply,
      semidirectModPowMap_hom_apply, semidirectModPowMap_hom_apply]
  have h1 : _root_.ContinuousCohomology.map (ι.comp τm)
      ((TopRep.resFunctor τm.toMonoidHom).map fι ≫ fτ) d =
      _root_.ContinuousCohomology.map ι fι d ≫ _root_.ContinuousCohomology.map τm fτ d :=
    _root_.ContinuousCohomology.map_comp ι τm fι fτ d
  have h2 : _root_.ContinuousCohomology.map (ι.comp τm)
      ((TopRep.resFunctor τm.toMonoidHom).map fι ≫ fτ) d =
      _root_.ContinuousCohomology.map (cW.comp ι)
      ((TopRep.resFunctor ι.toMonoidHom).map fW ≫ fι) d :=
    TauCeti.ContinuousCohomology.map_congr_of_hom_apply hcomp_hom
      ((TopRep.resFunctor τm.toMonoidHom).map fι ≫ fτ)
      ((TopRep.resFunctor ι.toMonoidHom).map fW ≫ fι) hfg d
  have h3 : _root_.ContinuousCohomology.map (cW.comp ι)
      ((TopRep.resFunctor ι.toMonoidHom).map fW ≫ fι) d =
      _root_.ContinuousCohomology.map cW fW d ≫ _root_.ContinuousCohomology.map ι fι d :=
    _root_.ContinuousCohomology.map_comp cW ι fW fι d
  exact h1.symm.trans (h2.trans (h3.trans (by rw [hinner, Category.id_comp])))

/-- Equivariance of `diagonalTorusHom` under coordinatewise and entrywise ring automorphisms
(`\label{thm:sct-gcb-kronecker}`). -/
theorem ringAutGLAction_diagonalTorusHom {G R : Type u} [Group G] [CommRing R] (N : ℕ)
    (β : G →* (R ≃+* R)) (g : G) (u : Fin N → Rˣ) :
    diagonalTorusHom R N (ringAutTorusAction N β g u) =
      ringAutGLAction N β g (diagonalTorusHom R N u) :=
  (map_diagonalTorusHom (β g).toRingHom N u).symm

/-- **All-Degree Continuous Cohomology Weyl $S_N$-Invariance on Galois Semidirect Products**:
for any locally compact topological group `G` acting continuously by ring automorphisms on a
commutative ring `R`, restriction along `T_N(R) ⋊ G ↪ GL_N(R) ⋊ G` is invariant under the
Weyl permutation action `torusWeylHom R N w` in every degree `d : ℕ`
(`\label{thm:sct-gcb-kronecker}`). -/
theorem semidirect_diagonalTorus_weyl_invariant {r : ℕ} [Fact r.Prime] {G R : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [CommRing R] (χ : G →ₜ* ℤ_[r]ˣ) (m N d : ℕ) (k : ℤ) (β : G →* (R ≃+* R))
    (hβGL : ∀ A : GL (Fin N) R, @Continuous G (GL (Fin N) R) _ ⊥
      (fun g ↦ ringAutGLAction N β g A))
    (hβT : ∀ u : Fin N → Rˣ, @Continuous G (Fin N → Rˣ) _ ⊥
      (fun g ↦ ringAutTorusAction N β g u))
    (w : Equiv.Perm (Fin N)) :
    have _ : IsTopologicalGroup (DiscreteSemidirect (GL (Fin N) R) G (ringAutGLAction N β)) :=
      DiscreteSemidirect.instIsTopologicalGroup hβGL
    have _ : LocallyCompactSpace (DiscreteSemidirect (GL (Fin N) R) G (ringAutGLAction N β)) :=
      DiscreteSemidirect.instLocallyCompactSpace
    have _ : IsTopologicalGroup (DiscreteSemidirect (Fin N → Rˣ) G (ringAutTorusAction N β)) :=
      DiscreteSemidirect.instIsTopologicalGroup hβT
    let ι : DiscreteSemidirect (Fin N → Rˣ) G (ringAutTorusAction N β) →ₜ*
        DiscreteSemidirect (GL (Fin N) R) G (ringAutGLAction N β) :=
      DiscreteSemidirect.mapLeft (diagonalTorusHom R N) (ringAutGLAction_diagonalTorusHom N β)
    let τw : DiscreteSemidirect (Fin N → Rˣ) G (ringAutTorusAction N β) →ₜ*
        DiscreteSemidirect (Fin N → Rˣ) G (ringAutTorusAction N β) :=
      DiscreteSemidirect.mapLeft (torusWeylHom R N w) (fun _ _ ↦ rfl)
    let fι := semidirectModPowMap χ k m ι (DiscreteSemidirect.rightHom_mapLeft _ _)
    let fτ := semidirectModPowMap χ k m τw (DiscreteSemidirect.rightHom_mapLeft _ _)
    _root_.ContinuousCohomology.map ι fι d ≫ _root_.ContinuousCohomology.map τw fτ d =
      _root_.ContinuousCohomology.map ι fι d :=
  semidirect_map_eq_of_fixed_conj χ m d k hβT hβGL
    (diagonalTorusHom R N) (ringAutGLAction_diagonalTorusHom N β)
    (torusWeylHom R N w) (fun _ _ ↦ rfl)
    (weylPermHom R N w)⁻¹
    (fun g ↦ by
      rw [map_inv, show ringAutGLAction N β g (weylPermHom R N w) = weylPermHom R N w from
        map_weylPermHom (β g).toRingHom N w])
    (fun u ↦ by rw [inv_inv]; exact (weylPermHom_conj_diagonalTorusHom R N w u).symm)

end KroneckerAndSemidirect

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlChernBase
