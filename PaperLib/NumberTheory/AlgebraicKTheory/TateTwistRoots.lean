module

public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Cyclotomic.Surjectivity

/-!
# Modular Cyclotomic Twists, Root-of-Unity Untwisting, and Galois Invariants

This module develops the modular Tate-twist formalism over finite cyclic and prime-power rings
$\mathbb{Z}/N\mathbb{Z}$ and $\mathbb{Z}/p^m\mathbb{Z}$ underlying Soulé's étale Chern-character
descent and Quillen--Borel torsion bounds on algebraic $K$-groups of rings of integers (C. Soulé,
*K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent. Math. 55
(1979), 251--295, and D. Quillen, *Finite generation of the groups $K_i$ of rings of integers of
number fields*, Lecture Notes in Math. 341 (1973), 179--198).

Given a group $G$, a character $\chi : G \to (\mathbb{Z}/N\mathbb{Z})^\times$, and an integer
weight $i \in \mathbb{Z}$, we construct `AlgebraicKTheory.ModTateTwist` equipping any
$(\mathbb{Z}/N\mathbb{Z})$-module $M$ with $g \cdot x = \chi(g)^i \cdot x$, prove monoidal weight
additivity, zero-twist triviality, contragredient duality, restriction, and prime-power reduction,
connect to `modularCyclotomicCharacter`, prove untwisting over $\ker(\chi) =
\mathrm{Gal}(L / F(\mu_{p^m}))$ and $(i - 1)$-st $G$-semi-equivariance of Soulé's root-twist map,
prove mod-$p$ vanishing and cyclic $\gcd$ order formulas for $G$-invariants, and supply concrete
ground producers and sharpness counterexamples under standard Lean axioms.

## Main declarations

* `AlgebraicKTheory.modCyclotomicPow`, `AlgebraicKTheory.modCyclotomicReduce`,
  `AlgebraicKTheory.modCyclotomicAutChar`, `AlgebraicKTheory.modCyclotomicGalChar`: integer-power
  modular characters, prime-power reduction, and Galois modular cyclotomic characters.
* `AlgebraicKTheory.ModTateTwist`, `AlgebraicKTheory.tateTwistModSMul`,
  `AlgebraicKTheory.modTateTwistRep`, `AlgebraicKTheory.tateTwistModCharRep`,
  `AlgebraicKTheory.tateTwistModLine`: modular Tate-twist carrier $M(i)$ and representations.
* `AlgebraicKTheory.tateTwistModZeroEquiv`, `AlgebraicKTheory.tateTwistModIterEquiv`,
  `AlgebraicKTheory.tateTwistModTensorEquiv`, `AlgebraicKTheory.tateTwistModDualEquiv`,
  `AlgebraicKTheory.tateTwistModRestrictEquiv`, `AlgebraicKTheory.tateTwistModReduceLine`:
  functoriality, monoidal additivity, contragredient duality, restriction, and tower reduction.
* `AlgebraicKTheory.tateTwistModUntwistSubgroupEquiv`, `AlgebraicKTheory.rootTwistBasis`,
  `AlgebraicKTheory.rootTwistMap`, `AlgebraicKTheory.rootTwistEquiv`,
  `AlgebraicKTheory.rootTwistTensorEquiv`, `AlgebraicKTheory.smul_rootTwistMap`: untwisting over
  $\ker(\chi) = \mathrm{Gal}(L / F(\mu_{p^m}))$ and Soulé's $(i - 1)$-fold root-twist map.
* `AlgebraicKTheory.modTateTwistInvariants`, `AlgebraicKTheory.tateTwistModInvariantIdeal`,
  `AlgebraicKTheory.modTateTwistInvariants_eq_bot_of_unitsMap_ne_one`,
  `AlgebraicKTheory.tateTwistModInvariantIdeal_eq_span_of_range_eq_zpowers`,
  `AlgebraicKTheory.tateTwistModInvariantIdeal_card_of_range_eq_zpowers`: Galois-invariant
  annihilators, mod-$p$ vanishing, and cyclic $\gcd(p^m, \dots)$ order formulas.
* `AlgebraicKTheory.modCyclotomicFieldChar`, `AlgebraicKTheory.tateTwistModTrivZeroGen`,
  `AlgebraicKTheory.tateTwistModFullUnitGen`, `AlgebraicKTheory.tateTwistModThreeOddGen`,
  `AlgebraicKTheory.tateTwistModThreeEvenGen`, `AlgebraicKTheory.tateTwistModFiveNonDivGen`,
  `AlgebraicKTheory.tateTwistModFiveDivGen`, `AlgebraicKTheory.tateTwistModCyclotomicFieldGen`:
  ground producers and odd-prime versus $2$-primary sharpness theorems.
-/

@[expose] public section

open scoped TensorProduct

namespace AlgebraicKTheory

/-! ### 1. Modular Cyclotomic Characters, Twisted Galois Modules, and Functoriality -/

section ModCyclotomicCharacter

variable {G H : Type*} [Group G] [Group H] {N : ℕ}

/-- The $i$-th integer power $\chi^{(i)} : G \to* (\mathbb{Z}/N\mathbb{Z})^\times$ of a modular
character $\chi : G \to* (\mathbb{Z}/N\mathbb{Z})^\times$
(`\label{def:ak_mod_cyclotomic_character}`). -/
def modCyclotomicPow (χ : G →* (ZMod N)ˣ) (i : ℤ) : G →* (ZMod N)ˣ where
  toFun g := χ g ^ i
  map_one' := by rw [map_one, one_zpow]
  map_mul' g₁ g₂ := by rw [map_mul, mul_zpow]

/-- Evaluation of `modCyclotomicPow χ i` at `g : G` equals `χ g ^ i`. -/
theorem modCyclotomicPow_apply (χ : G →* (ZMod N)ˣ) (i : ℤ) (g : G) :
    modCyclotomicPow χ i g = χ g ^ i := rfl

/-- The $0$-th power of any modular character is `1`
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
@[scoped simp]
theorem modCyclotomicPow_zero (χ : G →* (ZMod N)ˣ) : modCyclotomicPow χ 0 = 1 :=
  MonoidHom.ext fun _ ↦ zpow_zero _

/-- The $1$-st power of any modular character `χ` equals `χ`. -/
@[scoped simp]
theorem modCyclotomicPow_one (χ : G →* (ZMod N)ˣ) : modCyclotomicPow χ 1 = χ :=
  MonoidHom.ext fun _ ↦ zpow_one _

/-- Exponent addition law $\chi^{(i + j)} = \chi^{(i)} \cdot \chi^{(j)}$
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
theorem modCyclotomicPow_add (χ : G →* (ZMod N)ˣ) (i j : ℤ) :
    modCyclotomicPow χ (i + j) = modCyclotomicPow χ i * modCyclotomicPow χ j :=
  MonoidHom.ext fun g ↦ zpow_add (χ g) i j

/-- Exponent negation law $\chi^{(-i)} = (\chi^{(i)})^{-1}$
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
theorem modCyclotomicPow_neg (χ : G →* (ZMod N)ˣ) (i : ℤ) :
    modCyclotomicPow χ (-i) = (modCyclotomicPow χ i)⁻¹ :=
  MonoidHom.ext fun g ↦ zpow_neg (χ g) i

/-- Prime-power level reduction of $\chi : G \to* (\mathbb{Z}/p^{m'}\mathbb{Z})^\times$ to level
$m \le m'$ along `ZMod.unitsMap (pow_dvd_pow p hm)`
(`\label{def:ak_mod_cyclotomic_character}`). -/
def modCyclotomicReduce {p m m' : ℕ} (hm : m ≤ m') (χ : G →* (ZMod (p ^ m'))ˣ) :
    G →* (ZMod (p ^ m))ˣ :=
  (ZMod.unitsMap (pow_dvd_pow p hm)).comp χ

/-- Pointwise evaluation of `modCyclotomicReduce hm χ` at `g : G`. -/
theorem modCyclotomicReduce_apply {p m m' : ℕ} (hm : m ≤ m') (χ : G →* (ZMod (p ^ m'))ˣ) (g : G) :
    modCyclotomicReduce hm χ g = ZMod.unitsMap (pow_dvd_pow p hm) (χ g) := rfl

/-- Underlying `ZMod (p ^ m)` value of `modCyclotomicReduce hm χ g` via `ZMod.castHom`. -/
theorem modCyclotomicReduce_coe_apply {p m m' : ℕ} (hm : m ≤ m') (χ : G →* (ZMod (p ^ m'))ˣ)
    (g : G) :
    ((modCyclotomicReduce hm χ g : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
      ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (χ g : ZMod (p ^ m')) := rfl

/-- Prime-power character reduction commutes strictly with integer weight powers `i : ℤ`. -/
theorem modCyclotomicReduce_pow {p m m' : ℕ} (hm : m ≤ m') (χ : G →* (ZMod (p ^ m'))ˣ) (i : ℤ) :
    modCyclotomicReduce hm (modCyclotomicPow χ i) =
      modCyclotomicPow (modCyclotomicReduce hm χ) i :=
  MonoidHom.ext fun g ↦ map_zpow (ZMod.unitsMap (pow_dvd_pow p hm)) (χ g) i

end ModCyclotomicCharacter

section FieldModularCyclotomic

/-- The mod-$p^m$ cyclotomic character `(L ≃+* L) →* (ZMod (p ^ m))ˣ` on ring automorphisms of an
integral domain `L` containing `p ^ m` distinct $p^m$-th roots of unity
(`\label{def:ak_mod_cyclotomic_character}`). -/
noncomputable def modCyclotomicAutChar (L : Type*) [CommRing L] [IsDomain L] (p m : ℕ)
    [NeZero (p ^ m)] (hcard : Nat.card {x // x ∈ rootsOfUnity (p ^ m) L} = p ^ m) :
    (L ≃+* L) →* (ZMod (p ^ m))ˣ :=
  modularCyclotomicCharacter L hcard

/-- Defining action of `modCyclotomicAutChar` on any $p^m$-th root of unity in `Lˣ`. -/
theorem modCyclotomicAutChar_spec {L : Type*} [CommRing L] [IsDomain L] {p m : ℕ} [NeZero (p ^ m)]
    (hcard : Nat.card {x // x ∈ rootsOfUnity (p ^ m) L} = p ^ m)
    (σ : L ≃+* L) {t : Lˣ} (ht : t ∈ rootsOfUnity (p ^ m) L) :
    σ t = t ^ (modCyclotomicAutChar L p m hcard σ : ZMod (p ^ m)).val :=
  modularCyclotomicCharacter.spec L hcard σ ht

/-- The mod-$p^m$ Galois cyclotomic character `Gal(L/K) →* (ZMod (p ^ m))ˣ` of a field extension
`L / K` containing $p^m$ distinct $p^m$-th roots of unity
(`\label{def:ak_mod_cyclotomic_character}`). -/
noncomputable def modCyclotomicGalChar (K L : Type*) [Field K] [Field L] [Algebra K L] (p m : ℕ)
    [NeZero (p ^ m)] (hcard : Nat.card {x // x ∈ rootsOfUnity (p ^ m) L} = p ^ m) :
    Gal(L/K) →* (ZMod (p ^ m))ˣ :=
  (modCyclotomicAutChar L p m hcard).comp (MulSemiringAction.toRingAut Gal(L/K) L)

/-- Action of `σ : Gal(L/K)` on any `ζ : L` satisfying `ζ ^ (p ^ m) = 1`. -/
theorem modCyclotomicGalChar_spec_pow {K L : Type*} [Field K] [Field L] [Algebra K L] {p m : ℕ}
    [NeZero (p ^ m)] (hcard : Nat.card {x // x ∈ rootsOfUnity (p ^ m) L} = p ^ m)
    (σ : Gal(L/K)) {ζ : L} (hζ : ζ ^ (p ^ m) = 1) :
    σ ζ = ζ ^ (modCyclotomicGalChar K L p m hcard σ : ZMod (p ^ m)).val :=
  modCyclotomicAutChar_spec hcard σ.toRingEquiv (rootsOfUnity.mkOfPowEq ζ hζ).2

/-- Tower reduction compatibility for `modCyclotomicGalChar` across $m \le m'$
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
theorem modCyclotomicGalChar_reduce {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p m m' : ℕ} [NeZero (p ^ m)] [NeZero (p ^ m')] (hm : m ≤ m')
    (hcard : Nat.card {x // x ∈ rootsOfUnity (p ^ m) L} = p ^ m)
    (hcard' : Nat.card {x // x ∈ rootsOfUnity (p ^ m') L} = p ^ m') :
    modCyclotomicReduce hm (modCyclotomicGalChar K L p m' hcard') =
      modCyclotomicGalChar K L p m hcard := by
  ext σ
  symm
  refine (modularCyclotomicCharacter.unique L hcard σ.toRingEquiv ?_).symm
  intro t ht
  have ht_pow : (t : L) ^ (p ^ m) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val ((mem_rootsOfUnity (p ^ m) t).mp ht)
  obtain ⟨d, hd⟩ := pow_dvd_pow p hm
  have ht_pow' : (t : L) ^ (p ^ m') = 1 := by rw [hd, pow_mul, ht_pow, one_pow]
  change σ (t : L) = (t : L) ^
    ((modCyclotomicReduce hm (modCyclotomicGalChar K L p m' hcard') σ : (ZMod (p ^ m))ˣ) :
      ZMod (p ^ m)).val
  rw [modCyclotomicGalChar_spec_pow hcard' σ ht_pow']
  set c' : ZMod (p ^ m') := (modCyclotomicGalChar K L p m' hcard' σ : ZMod (p ^ m'))
  set c : ZMod (p ^ m) := ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) c'
  change (t : L) ^ c'.val = (t : L) ^ c.val
  have hrem : c'.val % (p ^ m) = c.val % (p ^ m) := by
    change c'.val ≡ c.val [MOD p ^ m]
    rw [← ZMod.natCast_eq_natCast_iff,
      show (c'.val : ZMod (p ^ m)) =
        ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (c'.val : ZMod (p ^ m')) by rw [map_natCast],
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hpow (k : ℕ) : (t : L) ^ k = (t : L) ^ (k % (p ^ m)) := by
    conv_lhs => rw [← Nat.mod_add_div k (p ^ m)]
    rw [pow_add, pow_mul, ht_pow, one_pow, mul_one]
  rw [hpow c'.val, hpow c.val, hrem]

end FieldModularCyclotomic

section ModTateTwistModule

variable {G : Type*} [Group G] {N : ℕ}

/-- Twisted scalar action `g •[χ, i] x = (χ g ^ i : ZMod N) • x` on any `(ZMod N)`-module `M`
(`\label{def:ak_mod_tate_twist}`). -/
def tateTwistModSMul (χ : G →* (ZMod N)ˣ) (i : ℤ) {M : Type*} [AddCommMonoid M]
    [Module (ZMod N) M] (g : G) (x : M) : M :=
  ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) • x

/-- At weight `0`, `tateTwistModSMul` acts trivially on every element of `M`. -/
@[scoped simp]
theorem tateTwistModSMul_zero_weight (χ : G →* (ZMod N)ˣ) {M : Type*} [AddCommMonoid M]
    [Module (ZMod N) M] (g : G) (x : M) : tateTwistModSMul χ 0 g x = x := by
  change ((modCyclotomicPow χ 0 g : (ZMod N)ˣ) : ZMod N) • x = x
  rw [modCyclotomicPow_apply, zpow_zero, Units.val_one, one_smul]

/-- The group identity `1 : G` acts trivially under `tateTwistModSMul`. -/
@[scoped simp]
theorem tateTwistModSMul_one_elem (χ : G →* (ZMod N)ˣ) (i : ℤ) {M : Type*} [AddCommMonoid M]
    [Module (ZMod N) M] (x : M) : tateTwistModSMul χ i 1 x = x := by
  change ((modCyclotomicPow χ i 1 : (ZMod N)ˣ) : ZMod N) • x = x
  rw [map_one, Units.val_one, one_smul]

/-- `tateTwistModSMul` preserves `0 : M`. -/
@[scoped simp]
theorem tateTwistModSMul_zero_right (χ : G →* (ZMod N)ˣ) (i : ℤ) {M : Type*} [AddCommMonoid M]
    [Module (ZMod N) M] (g : G) : tateTwistModSMul χ i g (0 : M) = 0 := smul_zero _

/-- Associativity of `tateTwistModSMul` with group multiplication in `G`. -/
theorem tateTwistModSMul_mul (χ : G →* (ZMod N)ˣ) (i : ℤ) {M : Type*} [AddCommMonoid M]
    [Module (ZMod N) M] (g₁ g₂ : G) (x : M) :
    tateTwistModSMul χ i (g₁ * g₂) x = tateTwistModSMul χ i g₁ (tateTwistModSMul χ i g₂ x) := by
  change ((modCyclotomicPow χ i (g₁ * g₂) : (ZMod N)ˣ) : ZMod N) • x = _
  rw [map_mul, Units.val_mul, mul_smul]
  rfl

/-- The $i$-th modular Tate twist carrier $M(i)$ of a $(\mathbb{Z}/N\mathbb{Z})$-module $M$ along
$\chi : G \to* (\mathbb{Z}/N\mathbb{Z})^\times$ and $i \in \mathbb{Z}$, equipping $M$ with the
action $g \cdot x = (\chi(g)^i : \mathbb{Z}/N\mathbb{Z}) \cdot x$
(`\label{def:ak_mod_tate_twist}`). -/
@[ext]
structure ModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) where
  /-- The underlying element of $M$ inside the $i$-th modular Tate twist $M(i)$. -/
  ofTwist : M

/-- Equivalence between `ModTateTwist χ i M` and the underlying type `M`. -/
def modTateTwistEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) : ModTateTwist χ i M ≃ M where
  toFun := ModTateTwist.ofTwist
  invFun := ModTateTwist.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive commutative monoid structure on `ModTateTwist χ i M`. -/
scoped instance instAddCommMonoidModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommMonoid M] : AddCommMonoid (ModTateTwist χ i M) where
  zero := ⟨0⟩
  add x y := ⟨x.ofTwist + y.ofTwist⟩
  add_assoc x y z := ModTateTwist.ext (add_assoc x.ofTwist y.ofTwist z.ofTwist)
  zero_add x := ModTateTwist.ext (zero_add x.ofTwist)
  add_zero x := ModTateTwist.ext (add_zero x.ofTwist)
  add_comm x y := ModTateTwist.ext (add_comm x.ofTwist y.ofTwist)
  nsmul n x := ⟨n • x.ofTwist⟩
  nsmul_zero x := ModTateTwist.ext (zero_nsmul x.ofTwist)
  nsmul_succ n x := ModTateTwist.ext (succ_nsmul x.ofTwist n)

/-- Additive commutative group structure on `ModTateTwist χ i M`. -/
scoped instance instAddCommGroupModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommGroup M] : AddCommGroup (ModTateTwist χ i M) where
  neg x := ⟨-x.ofTwist⟩
  sub x y := ⟨x.ofTwist - y.ofTwist⟩
  sub_eq_add_neg x y := ModTateTwist.ext (sub_eq_add_neg x.ofTwist y.ofTwist)
  zsmul n x := ⟨n • x.ofTwist⟩
  zsmul_zero' x := ModTateTwist.ext (zero_zsmul x.ofTwist)
  zsmul_succ' n x := ModTateTwist.ext (SubNegMonoid.zsmul_succ' n x.ofTwist)
  zsmul_neg' n x := ModTateTwist.ext (SubNegMonoid.zsmul_neg' n x.ofTwist)
  neg_add_cancel x := ModTateTwist.ext (neg_add_cancel x.ofTwist)

/-- Untwisted `(ZMod N)`-module structure on `ModTateTwist χ i M` inherited from `M`. -/
scoped instance instModuleModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] : Module (ZMod N) (ModTateTwist χ i M) where
  smul r x := ⟨r • x.ofTwist⟩
  one_smul x := ModTateTwist.ext (one_smul (ZMod N) x.ofTwist)
  mul_smul r s x := ModTateTwist.ext (mul_smul r s x.ofTwist)
  smul_zero r := ModTateTwist.ext (smul_zero r)
  smul_add r x y := ModTateTwist.ext (smul_add r x.ofTwist y.ofTwist)
  add_smul r s x := ModTateTwist.ext (add_smul r s x.ofTwist)
  zero_smul x := ModTateTwist.ext (zero_smul (ZMod N) x.ofTwist)

/-- Multiplicative group action `MulAction G (ModTateTwist χ i M)` scaling by `χ g ^ i`. -/
scoped instance instMulActionModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] : MulAction G (ModTateTwist χ i M) where
  smul g x := ⟨tateTwistModSMul χ i g x.ofTwist⟩
  one_smul x := ModTateTwist.ext (tateTwistModSMul_one_elem χ i x.ofTwist)
  mul_smul g₁ g₂ x := ModTateTwist.ext (tateTwistModSMul_mul χ i g₁ g₂ x.ofTwist)

/-- Distributive group action `DistribMulAction G (ModTateTwist χ i M)`. -/
scoped instance instDistribMulActionModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] : DistribMulAction G (ModTateTwist χ i M) where
  smul_zero g := ModTateTwist.ext (tateTwistModSMul_zero_right χ i g)
  smul_add _ x y := ModTateTwist.ext (smul_add _ x.ofTwist y.ofTwist)

/-- Commutativity of the twisted `G`-action with `(ZMod N)`-scalar multiplication. -/
scoped instance instSMulCommClassModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] : SMulCommClass G (ZMod N) (ModTateTwist χ i M) where
  smul_comm g r x := ModTateTwist.ext
    (smul_comm ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) r x.ofTwist)

/-- Symmetric scalar-commutation instance `SMulCommClass (ZMod N) G (ModTateTwist χ i M)`. -/
scoped instance instSMulCommClassSymmModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] : SMulCommClass (ZMod N) G (ModTateTwist χ i M) :=
  SMulCommClass.symm G (ZMod N) (ModTateTwist χ i M)

/-- Nontriviality of `ModTateTwist χ i M` whenever `M` is nontrivial. -/
scoped instance instNontrivialModTateTwist (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [Nontrivial M] : Nontrivial (ModTateTwist χ i M) :=
  (modTateTwistEquiv χ i M).nontrivial

/-- Underlying `(ZMod N)`-linear equivalence `ModTateTwist χ i M ≃ₗ[ZMod N] M`. -/
def modTateTwistLinearEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] : ModTateTwist χ i M ≃ₗ[ZMod N] M where
  toFun := ModTateTwist.ofTwist
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ModTateTwist.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ofTwist` of `g • x` on `ModTateTwist χ i M` equals `(χ g ^ i : ZMod N) • x.ofTwist`. -/
theorem ModTateTwist.ofTwist_group_smul {χ : G →* (ZMod N)ˣ} {i : ℤ} {M : Type*} [AddCommMonoid M]
    [Module (ZMod N) M] (g : G) (x : ModTateTwist χ i M) :
    (g • x).ofTwist = ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) • x.ofTwist := rfl

/-- Bundled `(ZMod N)`-linear representation of `G` on `ModTateTwist χ i M`
(`\label{def:ak_mod_tate_twist}`). -/
def modTateTwistRep (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] : Representation (ZMod N) G (ModTateTwist χ i M) :=
  DistribMulAction.toModuleEnd (ZMod N) (ModTateTwist χ i M)

/-- Modular character twist `ρ(i)` of an arbitrary `(ZMod N)`-linear `G`-representation `ρ` on `M`
(`\label{def:ak_mod_tate_twist}`). -/
def tateTwistModCharRep {M : Type*} [AddCommMonoid M] [Module (ZMod N) M] (χ : G →* (ZMod N)ˣ)
    (i : ℤ) (ρ : Representation (ZMod N) G M) : Representation (ZMod N) G M :=
  Representation.charTwist (modCyclotomicPow χ i) ρ

/-- Pointwise evaluation of `tateTwistModCharRep` at `g : G` and `m : M`. -/
theorem tateTwistModCharRep_apply {M : Type*} [AddCommMonoid M] [Module (ZMod N) M]
    (χ : G →* (ZMod N)ˣ) (i : ℤ) (ρ : Representation (ZMod N) G M) (g : G) (m : M) :
    tateTwistModCharRep χ i ρ g m = ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) • ρ g m :=
  Representation.charTwist_apply_apply (modCyclotomicPow χ i) ρ g m

/-- The rank-one $i$-th modular Tate line $(\mathbb{Z}/N\mathbb{Z})(i)$
(`\label{def:ak_mod_tate_twist}`). -/
def tateTwistModLine (χ : G →* (ZMod N)ˣ) (i : ℤ) : Representation (ZMod N) G (ZMod N) :=
  tateTwistModCharRep χ i (Representation.trivial (ZMod N) G (ZMod N))

end ModTateTwistModule

section FunctorialityAndDuality

variable {G H : Type*} [Group G] [Group H] {N : ℕ}

/-- At weight `0`, every `g : G` fixes every element of `ModTateTwist χ 0 M`. -/
theorem modTateTwist_zero_smul {M : Type*} [AddCommMonoid M] [Module (ZMod N) M]
    (χ : G →* (ZMod N)ˣ) (g : G) (x : ModTateTwist χ 0 M) : g • x = x :=
  ModTateTwist.ext (tateTwistModSMul_zero_weight χ g x.ofTwist)

/-- Canonical `(ZMod N)`-linear isomorphism `ModTateTwist χ 0 M ≃ₗ[ZMod N] M`
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
def tateTwistModZeroEquiv (χ : G →* (ZMod N)ˣ) (M : Type*) [AddCommMonoid M] [Module (ZMod N) M] :
    ModTateTwist χ 0 M ≃ₗ[ZMod N] M :=
  modTateTwistLinearEquiv χ 0 M

/-- `tateTwistModZeroEquiv` intertwines `modTateTwistRep χ 0 M` with the trivial `G`-action. -/
theorem tateTwistModZeroEquiv_smul (χ : G →* (ZMod N)ˣ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] (g : G) (x : ModTateTwist χ 0 M) :
    tateTwistModZeroEquiv χ M (g • x) = tateTwistModZeroEquiv χ M x := by
  rw [modTateTwist_zero_smul]

/-- Iterated modular Tate-twist isomorphism `(M(i))(j) ≃ₗ[ZMod N] M(i + j)`
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
def tateTwistModIterEquiv (χ : G →* (ZMod N)ˣ) (i j : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] :
    ModTateTwist χ j (ModTateTwist χ i M) ≃ₗ[ZMod N] ModTateTwist χ (i + j) M where
  toFun x := ⟨x.ofTwist.ofTwist⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.ofTwist⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Combined `i`-twist and `j`-twist actions match the `(i + j)`-twist action under
`tateTwistModIterEquiv`. -/
theorem tateTwistModIterEquiv_smul (χ : G →* (ZMod N)ˣ) (i j : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] (g : G) (x : ModTateTwist χ j (ModTateTwist χ i M)) :
    tateTwistModIterEquiv χ i j M ⟨g • (g • x).ofTwist⟩ =
      g • tateTwistModIterEquiv χ i j M x := by
  ext
  change ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) •
      (((modCyclotomicPow χ j g : (ZMod N)ˣ) : ZMod N) • x.ofTwist.ofTwist) =
    ((modCyclotomicPow χ (i + j) g : (ZMod N)ˣ) : ZMod N) • x.ofTwist.ofTwist
  rw [smul_smul, ← Units.val_mul, ← MonoidHom.mul_apply, ← modCyclotomicPow_add]

/-- Monoidal tensor-product additivity `M(i) ⊗_{ZMod N} P(j) ≃ₗ[ZMod N] (M ⊗_{ZMod N} P)(i + j)`
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
noncomputable def tateTwistModTensorEquiv (χ : G →* (ZMod N)ˣ) (i j : ℤ) (M P : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] [AddCommMonoid P] [Module (ZMod N) P] :
    (ModTateTwist χ i M ⊗[ZMod N] ModTateTwist χ j P) ≃ₗ[ZMod N]
      ModTateTwist χ (i + j) (M ⊗[ZMod N] P) :=
  (TensorProduct.congr (modTateTwistLinearEquiv χ i M) (modTateTwistLinearEquiv χ j P)).trans
    (modTateTwistLinearEquiv χ (i + j) (M ⊗[ZMod N] P)).symm

/-- Diagonal `G`-equivariance of `tateTwistModTensorEquiv`. -/
theorem tateTwistModTensorEquiv_smul_tmul (χ : G →* (ZMod N)ˣ) (i j : ℤ) (M P : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] [AddCommMonoid P] [Module (ZMod N) P]
    (g : G) (x : ModTateTwist χ i M) (y : ModTateTwist χ j P) :
    tateTwistModTensorEquiv χ i j M P ((g • x) ⊗ₜ[ZMod N] (g • y)) =
      g • tateTwistModTensorEquiv χ i j M P (x ⊗ₜ[ZMod N] y) := by
  apply ModTateTwist.ext
  change (g • x).ofTwist ⊗ₜ[ZMod N] (g • y).ofTwist =
    ((modCyclotomicPow χ (i + j) g : (ZMod N)ˣ) : ZMod N) • (x.ofTwist ⊗ₜ[ZMod N] y.ofTwist)
  rw [ModTateTwist.ofTwist_group_smul, ModTateTwist.ofTwist_group_smul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
    ← Units.val_mul, ← MonoidHom.mul_apply, ← modCyclotomicPow_add, add_comm]

/-- Contragredient inverse-twist duality `Hom_{ZMod N}(M(i), ZMod N) ≃ₗ[ZMod N] (M∨)(-i)`
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
def tateTwistModDualEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] :
    Module.Dual (ZMod N) (ModTateTwist χ i M) ≃ₗ[ZMod N]
      ModTateTwist χ (-i) (Module.Dual (ZMod N) M) where
  toFun f := ⟨f.comp (modTateTwistLinearEquiv χ i M).symm.toLinearMap⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := φ.ofTwist.comp (modTateTwistLinearEquiv χ i M).toLinearMap
  left_inv _ := LinearMap.ext fun _ ↦ rfl
  right_inv _ := ModTateTwist.ext (LinearMap.ext fun _ ↦ rfl)

/-- `tateTwistModDualEquiv` intertwines `(modTateTwistRep χ i M).dual` with `(M∨)(-i)`. -/
def tateTwistModDualRepEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] :
    (modTateTwistRep χ i M).dual.Equiv (modTateTwistRep χ (-i) (Module.Dual (ZMod N) M)) :=
  Representation.Equiv.mk (tateTwistModDualEquiv χ i M) fun g ↦
    LinearMap.ext fun f ↦ ModTateTwist.ext <| LinearMap.ext fun m ↦ by
      change f (g⁻¹ • ⟨m⟩) = (((modCyclotomicPow χ (-i) g : (ZMod N)ˣ) : ZMod N) •
        (tateTwistModDualEquiv χ i M f).ofTwist) m
      have hinv : modCyclotomicPow χ i g⁻¹ = modCyclotomicPow χ (-i) g := by
        rw [map_inv, modCyclotomicPow_neg, MonoidHom.inv_apply]
      have hsmul : (g⁻¹ • (⟨m⟩ : ModTateTwist χ i M)) =
          ((modCyclotomicPow χ i g⁻¹ : (ZMod N)ˣ) : ZMod N) • (⟨m⟩ : ModTateTwist χ i M) := rfl
      rw [hsmul, f.map_smul, hinv]
      rfl

/-- Restriction isomorphism `ModTateTwist (χ.comp φ) i M ≃ₗ[ZMod N] ModTateTwist χ i M`
(`\label{prop:ak_mod_tate_twist_functoriality}`). -/
def tateTwistModRestrictEquiv (χ : G →* (ZMod N)ˣ) (φ : H →* G) (i : ℤ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] :
    ModTateTwist (χ.comp φ) i M ≃ₗ[ZMod N] ModTateTwist χ i M :=
  (modTateTwistLinearEquiv (χ.comp φ) i M).trans (modTateTwistLinearEquiv χ i M).symm

/-- `tateTwistModRestrictEquiv` intertwines the `H`-action with `h ↦ φ h` on `ModTateTwist χ i M`.
-/
theorem tateTwistModRestrictEquiv_smul (χ : G →* (ZMod N)ˣ) (φ : H →* G) (i : ℤ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] (h : H) (x : ModTateTwist (χ.comp φ) i M) :
    tateTwistModRestrictEquiv χ φ i M (h • x) =
      (φ h) • tateTwistModRestrictEquiv χ φ i M x := rfl

/-- Prime-power reduction additive homomorphism `(ZMod (p ^ m'))(i) →+ (ZMod (p ^ m))(i)` for
`m ≤ m'` (`\label{prop:ak_mod_tate_twist_functoriality}`). -/
def tateTwistModReduceLine {p m m' : ℕ} (hm : m ≤ m') (χ : G →* (ZMod (p ^ m'))ˣ) (i : ℤ) :
    ModTateTwist χ i (ZMod (p ^ m')) →+
      ModTateTwist (modCyclotomicReduce hm χ) i (ZMod (p ^ m)) where
  toFun x := ⟨ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) x.ofTwist⟩
  map_zero' := ModTateTwist.ext (map_zero _)
  map_add' x y := ModTateTwist.ext (map_add _ x.ofTwist y.ofTwist)

/-- Exact `G`-equivariance of `tateTwistModReduceLine`. -/
theorem tateTwistModReduceLine_smul {p m m' : ℕ} (hm : m ≤ m') (χ : G →* (ZMod (p ^ m'))ˣ)
    (i : ℤ) (g : G) (x : ModTateTwist χ i (ZMod (p ^ m'))) :
    tateTwistModReduceLine hm χ i (g • x) = g • tateTwistModReduceLine hm χ i x := by
  ext
  change ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))
      (((modCyclotomicPow χ i g : (ZMod (p ^ m'))ˣ) : ZMod (p ^ m')) * x.ofTwist) =
    ((modCyclotomicPow (modCyclotomicReduce hm χ) i g : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
      ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) x.ofTwist
  rw [map_mul, ← modCyclotomicReduce_pow hm χ i, modCyclotomicReduce_coe_apply]

/-- Surjectivity of `tateTwistModReduceLine` for every `m ≤ m'`. -/
theorem tateTwistModReduceLine_surjective {p m m' : ℕ} (hm : m ≤ m') (χ : G →* (ZMod (p ^ m'))ˣ)
    (i : ℤ) : Function.Surjective (tateTwistModReduceLine hm χ i) := by
  intro y
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (pow_dvd_pow p hm) y.ofTwist
  exact ⟨⟨a⟩, ModTateTwist.ext ha⟩

end FunctorialityAndDuality

/-! ### 2. Untwisting Over $F(\mu_{p^m})$ and $(i - 1)$-th Root-of-Unity Semi-Equivariance -/

section UntwistingAndRootTwist

variable {G : Type*} [Group G] {N : ℕ}

/-- Every `g ∈ χ.ker` acts trivially on `ModTateTwist χ i M` for every `i : ℤ`
(`\label{prop:ak_untwist_over_cyclotomic_ker}`). -/
theorem modTateTwist_smul_eq_self_of_mem_ker {M : Type*} [AddCommMonoid M] [Module (ZMod N) M]
    (χ : G →* (ZMod N)ˣ) (i : ℤ) {g : G} (hg : g ∈ χ.ker) (x : ModTateTwist χ i M) :
    g • x = x := by
  apply ModTateTwist.ext
  change ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) • x.ofTwist = x.ofTwist
  rw [modCyclotomicPow_apply, MonoidHom.mem_ker.mp hg, one_zpow, Units.val_one, one_smul]

/-- Canonical `(ZMod N)`-linear untwisting equivalence `ModTateTwist (χ.comp H.subtype) i M ≃ₗ M`
(`\label{prop:ak_untwist_over_cyclotomic_ker}`). -/
def tateTwistModUntwistSubgroupEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] (H : Subgroup G) :
    ModTateTwist (χ.comp H.subtype) i M ≃ₗ[ZMod N] M :=
  modTateTwistLinearEquiv (χ.comp H.subtype) i M

/-- When `H ≤ χ.ker`, `tateTwistModUntwistSubgroupEquiv` intertwines the `H`-action with the
trivial `H`-action on `M`. -/
theorem tateTwistModUntwistSubgroupEquiv_smul (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] {H : Subgroup G} (hH : H ≤ χ.ker) (h : H)
    (x : ModTateTwist (χ.comp H.subtype) i M) :
    tateTwistModUntwistSubgroupEquiv χ i M H (h • x) =
      tateTwistModUntwistSubgroupEquiv χ i M H x := by
  change (h • x).ofTwist = x.ofTwist
  rw [ModTateTwist.ofTwist_group_smul, modCyclotomicPow_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype, MonoidHom.mem_ker.mp (hH h.property), one_zpow, Units.val_one, one_smul]

/-- Bundled `H`-representation equivalence untwisting `(modTateTwistRep χ i M).comp H.subtype`
onto `Representation.trivial (ZMod N) H M` whenever `H ≤ χ.ker`
(`\label{prop:ak_untwist_over_cyclotomic_ker}`). -/
def tateTwistModUntwistRepEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] {H : Subgroup G} (hH : H ≤ χ.ker) :
    Representation.Equiv ((modTateTwistRep χ i M).comp H.subtype)
      (Representation.trivial (ZMod N) H M) :=
  Representation.Equiv.mk (modTateTwistLinearEquiv χ i M) fun (h : H) ↦
    LinearMap.ext fun x ↦
      congrArg ModTateTwist.ofTwist (modTateTwist_smul_eq_self_of_mem_ker χ i (hH h.property) x)

/-- Galois correspondence identification $\ker(\chi_{L/F, p^m}) = \mathrm{Gal}(L / F(\zeta))$ for a
primitive $p^m$-th root of unity $\zeta \in L$ (`\label{prop:ak_untwist_over_cyclotomic_ker}`). -/
theorem modCyclotomicGalChar_ker_eq_fixingSubgroup {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p m : ℕ} [NeZero (p ^ m)] {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    (modCyclotomicGalChar F L p m hζ.card_rootsOfUnity).ker =
      (IntermediateField.adjoin F ({ζ} : Set L)).fixingSubgroup := by
  apply le_antisymm
  · rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hpow := modCyclotomicGalChar_spec_pow hζ.card_rootsOfUnity σ hζ.pow_eq_one
    rw [MonoidHom.mem_ker.mp hσ, Units.val_one] at hpow
    rcases eq_or_lt_of_le (NeZero.one_le : 1 ≤ p ^ m) with h1 | hlt
    · have hζ1 : ζ = 1 := by simpa [← h1] using hζ.pow_eq_one
      rw [hζ1, map_one]
    · have _ : Fact (1 < p ^ m) := ⟨hlt⟩
      rwa [ZMod.val_one, pow_one] at hpow
  · intro σ hσ
    rw [MonoidHom.mem_ker]
    have hfix : σ ζ = ζ :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ ζ
        (IntermediateField.subset_adjoin F ({ζ} : Set L) (Set.mem_singleton ζ))
    apply Units.ext
    symm
    refine modularCyclotomicCharacter.unique L hζ.card_rootsOfUnity σ.toRingEquiv fun t ht ↦ ?_
    have ht_pow : (t : L) ^ (p ^ m) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg Units.val ((mem_rootsOfUnity (p ^ m) t).mp ht)
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ht_pow
    change σ (t : L) = (t : L) ^ (1 : ZMod (p ^ m)).val
    rw [← hk, map_pow, hfix]
    rcases eq_or_lt_of_le (NeZero.one_le : 1 ≤ p ^ m) with h1 | hlt
    · have hζ1 : ζ = 1 := by simpa [← h1] using hζ.pow_eq_one
      simp [hζ1]
    · have _ : Fact (1 < p ^ m) := ⟨hlt⟩
      rw [ZMod.val_one, pow_one]

/-- Soulé's $(i - 1)$-fold root-of-unity basis element $u^{i - 1} \in (\mathbb{Z}/N\mathbb{Z})(i-1)$
(`\label{def:ak_soule_root_twist_map}`). -/
def rootTwistBasis (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) :
    ModTateTwist χ (i - 1) (ZMod N) := ⟨((u ^ (i - 1) : (ZMod N)ˣ) : ZMod N)⟩

/-- Acting by `g : G` on `rootTwistBasis χ i u` scales by `χ g ^ (i - 1)`
(`\label{thm:ak_root_twist_semi_equivariance}`). -/
theorem smul_rootTwistBasis (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) (g : G) :
    g • rootTwistBasis χ i u =
      ((modCyclotomicPow χ (i - 1) g : (ZMod N)ˣ) : ZMod N) • rootTwistBasis χ i u := rfl

/-- Soulé's $(i - 1)$-fold root-of-unity twist map `M(1) →ₗ[ZMod N] M(i)` scaling by `u ^ (i - 1)`
(`\label{def:ak_soule_root_twist_map}`). -/
def rootTwistMap (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] : ModTateTwist χ 1 M →ₗ[ZMod N] ModTateTwist χ i M where
  toFun x := ⟨((u ^ (i - 1) : (ZMod N)ˣ) : ZMod N) • x.ofTwist⟩
  map_add' x y := ModTateTwist.ext (smul_add _ x.ofTwist y.ofTwist)
  map_smul' r x := ModTateTwist.ext (smul_comm _ r x.ofTwist)

/-- Bundled `(ZMod N)`-linear isomorphism `M(1) ≃ₗ[ZMod N] M(i)` refining `rootTwistMap`
(`\label{def:ak_soule_root_twist_map}`). -/
def rootTwistEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] : ModTateTwist χ 1 M ≃ₗ[ZMod N] ModTateTwist χ i M where
  toLinearMap := rootTwistMap χ i u M
  invFun y := ⟨((u ^ (1 - i) : (ZMod N)ˣ) : ZMod N) • y.ofTwist⟩
  left_inv x := by
    apply ModTateTwist.ext
    change ((u ^ (1 - i) : (ZMod N)ˣ) : ZMod N) •
      (((u ^ (i - 1) : (ZMod N)ˣ) : ZMod N) • x.ofTwist) = x.ofTwist
    rw [smul_smul, ← Units.val_mul, ← zpow_add, show (1 - i) + (i - 1) = 0 by omega,
      zpow_zero, Units.val_one, one_smul]
  right_inv y := by
    apply ModTateTwist.ext
    change ((u ^ (i - 1) : (ZMod N)ˣ) : ZMod N) •
      (((u ^ (1 - i) : (ZMod N)ˣ) : ZMod N) • y.ofTwist) = y.ofTwist
    rw [smul_smul, ← Units.val_mul, ← zpow_add, show (i - 1) + (1 - i) = 0 by omega,
      zpow_zero, Units.val_one, one_smul]

/-- Canonical `(ZMod N)`-linear tensor-twist isomorphism
`M(1) ⊗_{ZMod N} (ZMod N)(i - 1) ≃ₗ[ZMod N] M(i)` (`\label{def:ak_soule_root_twist_map}`). -/
noncomputable def rootTwistTensorEquiv (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] :
    (ModTateTwist χ 1 M ⊗[ZMod N] ModTateTwist χ (i - 1) (ZMod N)) ≃ₗ[ZMod N]
      ModTateTwist χ i M :=
  ((TensorProduct.congr (modTateTwistLinearEquiv χ 1 M)
      (modTateTwistLinearEquiv χ (i - 1) (ZMod N))).trans
    (TensorProduct.rid (ZMod N) M)).trans (modTateTwistLinearEquiv χ i M).symm

/-- Evaluating `rootTwistTensorEquiv` against `rootTwistBasis χ i u` recovers `rootTwistMap`. -/
theorem rootTwistTensorEquiv_tmul_basis (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] (x : ModTateTwist χ 1 M) :
    rootTwistTensorEquiv χ i M (x ⊗ₜ[ZMod N] rootTwistBasis χ i u) = rootTwistMap χ i u M x := rfl

/-- Strict diagonal `G`-equivariance of `rootTwistTensorEquiv`
(`\label{thm:ak_root_twist_semi_equivariance}`). -/
theorem rootTwistTensorEquiv_smul_tmul (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] (g : G) (x : ModTateTwist χ 1 M) (z : ModTateTwist χ (i - 1) (ZMod N)) :
    rootTwistTensorEquiv χ i M ((g • x) ⊗ₜ[ZMod N] (g • z)) =
      g • rootTwistTensorEquiv χ i M (x ⊗ₜ[ZMod N] z) := by
  apply ModTateTwist.ext
  change (((modCyclotomicPow χ (i - 1) g : (ZMod N)ˣ) : ZMod N) * z.ofTwist) •
      (((modCyclotomicPow χ 1 g : (ZMod N)ˣ) : ZMod N) • x.ofTwist) =
    ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) • (z.ofTwist • x.ofTwist)
  rw [smul_smul, smul_smul]
  refine congrArg (· • x.ofTwist) ?_
  have hpow : ((modCyclotomicPow χ (i - 1) g : (ZMod N)ˣ) : ZMod N) *
      ((modCyclotomicPow χ 1 g : (ZMod N)ˣ) : ZMod N) =
      ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) := by
    rw [← Units.val_mul, ← MonoidHom.mul_apply, ← modCyclotomicPow_add, show i - 1 + 1 = i by omega]
  calc
    ((modCyclotomicPow χ (i - 1) g : (ZMod N)ˣ) : ZMod N) * z.ofTwist *
        ((modCyclotomicPow χ 1 g : (ZMod N)ˣ) : ZMod N)
      = z.ofTwist * (((modCyclotomicPow χ (i - 1) g : (ZMod N)ˣ) : ZMod N) *
          ((modCyclotomicPow χ 1 g : (ZMod N)ˣ) : ZMod N)) := by ring
    _ = ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) * z.ofTwist := by rw [hpow, mul_comm]

/-- **Exact $G$-semi-equivariance of Soulé's $(i - 1)$-fold root-of-unity twist map**:
`g • rootTwistMap χ i u M x = (χ g ^ (i - 1)) • rootTwistMap χ i u M (g • x)`
(`\label{thm:ak_root_twist_semi_equivariance}`). -/
theorem smul_rootTwistMap (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] (g : G) (x : ModTateTwist χ 1 M) :
    g • rootTwistMap χ i u M x =
      ((modCyclotomicPow χ (i - 1) g : (ZMod N)ˣ) : ZMod N) • rootTwistMap χ i u M (g • x) := by
  rw [← rootTwistTensorEquiv_tmul_basis, ← rootTwistTensorEquiv_tmul_basis,
    ← rootTwistTensorEquiv_smul_tmul, smul_rootTwistBasis, TensorProduct.tmul_smul, map_smul]

/-- Over any `h ∈ χ.ker`, `rootTwistMap` is strictly equivariant
(`\label{thm:ak_root_twist_semi_equivariance}`). -/
theorem smul_rootTwistMap_of_mem_ker (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] {h : G} (hh : h ∈ χ.ker) (x : ModTateTwist χ 1 M) :
    h • rootTwistMap χ i u M x = rootTwistMap χ i u M (h • x) := by
  rw [smul_rootTwistMap, modCyclotomicPow_apply, MonoidHom.mem_ker.mp hh, one_zpow, Units.val_one,
    one_smul]

/-- Descent criterion for `G`-invariants along `rootTwistMap`
(`\label{thm:ak_root_twist_semi_equivariance}`). -/
theorem rootTwistMap_mem_invariants_iff (χ : G →* (ZMod N)ˣ) (i : ℤ) (u : (ZMod N)ˣ) (M : Type*)
    [AddCommMonoid M] [Module (ZMod N) M] (x : ModTateTwist χ 1 M) :
    (∀ g : G, g • rootTwistMap χ i u M x = rootTwistMap χ i u M x) ↔
      ∀ g : G, g • x = ((modCyclotomicPow χ (1 - i) g : (ZMod N)ˣ) : ZMod N) • x := by
  have hinj : Function.Injective (rootTwistMap χ i u M) := (rootTwistEquiv χ i u M).injective
  refine forall_congr' fun g ↦ ?_
  rw [smul_rootTwistMap]
  constructor
  · intro hg
    apply hinj
    rw [(rootTwistMap χ i u M).map_smul ((modCyclotomicPow χ (1 - i) g : (ZMod N)ˣ) : ZMod N) x]
    have hmul : ((modCyclotomicPow χ (1 - i) g : (ZMod N)ˣ) : ZMod N) •
        (((modCyclotomicPow χ (i - 1) g : (ZMod N)ˣ) : ZMod N) • rootTwistMap χ i u M (g • x)) =
      ((modCyclotomicPow χ (1 - i) g : (ZMod N)ˣ) : ZMod N) • rootTwistMap χ i u M x :=
      congrArg (((modCyclotomicPow χ (1 - i) g : (ZMod N)ˣ) : ZMod N) • ·) hg
    rw [smul_smul, ← Units.val_mul, ← MonoidHom.mul_apply, ← modCyclotomicPow_add,
      show 1 - i + (i - 1) = 0 by omega, modCyclotomicPow_apply, zpow_zero, Units.val_one,
      one_smul] at hmul
    exact hmul
  · intro hg
    rw [hg, (rootTwistMap χ i u M).map_smul ((modCyclotomicPow χ (1 - i) g : (ZMod N)ˣ) : ZMod N) x,
      smul_smul, ← Units.val_mul, ← MonoidHom.mul_apply, ← modCyclotomicPow_add,
      show i - 1 + (1 - i) = 0 by omega, modCyclotomicPow_apply, zpow_zero, Units.val_one,
      one_smul]

end UntwistingAndRootTwist

/-! ### 3. Galois-Invariant Subgroup Annihilators and Exact Vanishing and Order Formulas -/

section InvariantsAndVanishing

variable {G : Type*} [Group G]

/-- The `(ZMod N)`-submodule of `G`-invariant elements inside `ModTateTwist χ i M`
(`\label{def:ak_tate_twist_invariants}`). -/
def modTateTwistInvariants {N : ℕ} (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*) [AddCommMonoid M]
    [Module (ZMod N) M] : Submodule (ZMod N) (ModTateTwist χ i M) where
  carrier := {x : ModTateTwist χ i M | ∀ g : G, g • x = x}
  zero_mem' g := smul_zero g
  add_mem' {x y} hx hy g := by rw [smul_add, hx g, hy g]
  smul_mem' r {x} hx g := by rw [smul_comm g r x, hx g]

/-- Identification of `modTateTwistInvariants` with `Representation.invariants`. -/
theorem modTateTwistInvariants_eq_rep_invariants {N : ℕ} (χ : G →* (ZMod N)ˣ) (i : ℤ) (M : Type*)
    [AddCommGroup M] [Module (ZMod N) M] :
    modTateTwistInvariants χ i M = (modTateTwistRep χ i M).invariants := rfl

/-- The `G`-invariant annihilator ideal
$\{x \in \mathbb{Z}/N\mathbb{Z} \mid \forall g \in G,\, \chi(g)^i x = x\}$
(`\label{def:ak_tate_twist_invariants}`). -/
def tateTwistModInvariantIdeal {N : ℕ} (χ : G →* (ZMod N)ˣ) (i : ℤ) : Ideal (ZMod N) where
  carrier := {x : ZMod N | ∀ g : G, ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) * x = x}
  zero_mem' _ := mul_zero _
  add_mem' {x y} hx hy g := by rw [mul_add, hx g, hy g]
  smul_mem' r {x} hx g := by
    change ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) * (r * x) = r * x
    rw [mul_left_comm, hx g]

/-- Membership criterion for `tateTwistModInvariantIdeal`. -/
theorem mem_tateTwistModInvariantIdeal_iff {N : ℕ} (χ : G →* (ZMod N)ˣ) (i : ℤ) {x : ZMod N} :
    x ∈ tateTwistModInvariantIdeal χ i ↔
      ∀ g : G, ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) * x = x := Iff.rfl

/-- Canonical `(ZMod N)`-linear isomorphism between `modTateTwistInvariants χ i (ZMod N)` and
`tateTwistModInvariantIdeal χ i` (`\label{def:ak_tate_twist_invariants}`). -/
def modTateTwistInvariantsLineEquiv {N : ℕ} (χ : G →* (ZMod N)ˣ) (i : ℤ) :
    modTateTwistInvariants χ i (ZMod N) ≃ₗ[ZMod N] tateTwistModInvariantIdeal χ i where
  toFun x := ⟨x.1.ofTwist, fun g ↦ congrArg ModTateTwist.ofTwist (x.2 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.1⟩, fun g ↦ ModTateTwist.ext (y.2 g)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Prime-power difference-unit criterion: for prime `p` and `m ≠ 0`, `x - 1` is a unit in
`ZMod (p ^ m)` iff its mod-`p` reduction is distinct from `1`
(`\label{lem:ak_unit_sub_one_mod_prime_pow}`). -/
theorem modCyclotomic_isUnit_sub_one_iff_cast_ne_one {p m : ℕ} [hp : Fact p.Prime] (hm : m ≠ 0)
    (x : ZMod (p ^ m)) :
    IsUnit (x - 1) ↔ ZMod.castHom (dvd_pow_self p hm) (ZMod p) x ≠ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set y : ZMod (p ^ (k + 1)) := x - 1
  have hunit : IsUnit y ↔ ¬ p ∣ y.val := by
    rw [show IsUnit y ↔ IsUnit (y.val : ZMod (p ^ (k + 1))) by rw [ZMod.natCast_zmod_val],
      ZMod.isUnit_iff_coprime y.val (p ^ (k + 1)),
      Nat.coprime_pow_right_iff (Nat.succ_pos k) y.val p, Nat.coprime_comm,
      hp.out.coprime_iff_not_dvd]
  have hdvd : p ∣ y.val ↔ ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) x = 1 := by
    rw [← ZMod.natCast_eq_zero_iff,
      show (y.val : ZMod p) = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
        (y.val : ZMod (p ^ (k + 1))) by rw [map_natCast],
      ZMod.natCast_zmod_val, map_sub, map_one, sub_eq_zero]
  exact hunit.trans (not_congr hdvd)

/-- Unit-group reduction form: `(u : ZMod (p ^ m)) - 1` is a unit iff
`ZMod.unitsMap (dvd_pow_self p hm) u ≠ 1` (`\label{lem:ak_unit_sub_one_mod_prime_pow}`). -/
theorem modCyclotomic_isUnit_pow_sub_one_iff_unitsMap_ne_one {p m : ℕ} [Fact p.Prime] (hm : m ≠ 0)
    (u : (ZMod (p ^ m))ˣ) :
    IsUnit ((u : ZMod (p ^ m)) - 1) ↔ ZMod.unitsMap (dvd_pow_self p hm) u ≠ 1 := by
  rw [modCyclotomic_isUnit_sub_one_iff_cast_ne_one hm]
  refine not_congr ?_
  rw [Units.ext_iff]
  rfl

/-- **Unit-difference vanishing theorem**: if `(χ g ^ i : ZMod N) - 1` is a unit for some `g : G`,
then `modTateTwistInvariants χ i M = ⊥` (`\label{thm:ak_tate_twist_vanishing_of_mod_p}`). -/
theorem modTateTwistInvariants_eq_bot_of_isUnit_sub_one {N : ℕ} (χ : G →* (ZMod N)ˣ) (i : ℤ)
    (M : Type*) [AddCommGroup M] [Module (ZMod N) M]
    (h : ∃ g : G, IsUnit (((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) - 1)) :
    modTateTwistInvariants χ i M = ⊥ := by
  obtain ⟨g, hu⟩ := h
  let v : (ZMod N)ˣ := hu.unit
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hgx : ((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) • x.ofTwist = x.ofTwist :=
    congrArg ModTateTwist.ofTwist (hx g)
  have hvx : (v : ZMod N) • x.ofTwist = 0 := by
    rw [hu.unit_spec, sub_smul, hgx, one_smul, sub_self]
  refine ModTateTwist.ext ?_
  calc
    x.ofTwist = (((v⁻¹ * v : (ZMod N)ˣ) : ZMod N)) • x.ofTwist := by
          rw [inv_mul_cancel, Units.val_one, one_smul]
    _ = ((v⁻¹ : (ZMod N)ˣ) : ZMod N) • ((v : ZMod N) • x.ofTwist) := by rw [Units.val_mul, mul_smul]
    _ = 0 := by rw [hvx, smul_zero]

/-- Ideal specialization of unit-difference vanishing: `tateTwistModInvariantIdeal χ i = ⊥`. -/
theorem tateTwistModInvariantIdeal_eq_bot_of_isUnit_sub_one {N : ℕ} (χ : G →* (ZMod N)ˣ) (i : ℤ)
    (h : ∃ g : G, IsUnit (((modCyclotomicPow χ i g : (ZMod N)ˣ) : ZMod N) - 1)) :
    tateTwistModInvariantIdeal χ i = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have hbot := modTateTwistInvariants_eq_bot_of_isUnit_sub_one χ i (ZMod N) h
  have hmem : (⟨a⟩ : ModTateTwist χ i (ZMod N)) ∈ modTateTwistInvariants χ i (ZMod N) :=
    fun g ↦ ModTateTwist.ext (ha g)
  rw [hbot, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot _).mpr (congrArg ModTateTwist.ofTwist hmem)

/-- **Soulé's mod-$p$ vanishing criterion on modules**: if `m ≠ 0` and some `g : G` has
`χ g ^ i` nontrivial modulo `p`, then `modTateTwistInvariants χ i M = ⊥`
(`\label{thm:ak_tate_twist_vanishing_of_mod_p}`). -/
theorem modTateTwistInvariants_eq_bot_of_unitsMap_ne_one {p m : ℕ} [Fact p.Prime] (hm : m ≠ 0)
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℤ) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ m)) M]
    (h : ∃ g : G, ZMod.unitsMap (dvd_pow_self p hm) (modCyclotomicPow χ i g) ≠ 1) :
    modTateTwistInvariants χ i M = ⊥ := by
  obtain ⟨g, hg⟩ := h
  exact modTateTwistInvariants_eq_bot_of_isUnit_sub_one χ i M
    ⟨g, (modCyclotomic_isUnit_pow_sub_one_iff_unitsMap_ne_one hm _).mpr hg⟩

/-- **Soulé's mod-$p$ vanishing criterion on $(\mathbb{Z}/p^m\mathbb{Z})(i)$**
(`\label{thm:ak_tate_twist_vanishing_of_mod_p}`). -/
theorem tateTwistModInvariantIdeal_eq_bot_of_unitsMap_ne_one {p m : ℕ} [Fact p.Prime] (hm : m ≠ 0)
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℤ)
    (h : ∃ g : G, ZMod.unitsMap (dvd_pow_self p hm) (modCyclotomicPow χ i g) ≠ 1) :
    tateTwistModInvariantIdeal χ i = ⊥ := by
  obtain ⟨g, hg⟩ := h
  exact tateTwistModInvariantIdeal_eq_bot_of_isUnit_sub_one χ i
    ⟨g, (modCyclotomic_isUnit_pow_sub_one_iff_unitsMap_ne_one hm _).mpr hg⟩

end InvariantsAndVanishing

section CyclicAnnihilatorAndOrder

private def unitMulStabilizer {N : ℕ} (x : ZMod N) : Subgroup (ZMod N)ˣ where
  carrier := {u : (ZMod N)ˣ | (u : ZMod N) * x = x}
  one_mem' := one_mul x
  mul_mem' {u v} hu hv := by
    change ((u * v : (ZMod N)ˣ) : ZMod N) * x = x
    rw [Units.val_mul, mul_assoc, hv, hu]
  inv_mem' {u} hu := by
    change ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x = x
    calc
      ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * x) := by
            rw [hu]
      _ = (((u⁻¹ * u : (ZMod N)ˣ) : ZMod N)) * x := by rw [Units.val_mul, mul_assoc]
      _ = x := by rw [inv_mul_cancel, Units.val_one, one_mul]

/-- When `χ.range = Subgroup.zpowers c`, `x ∈ tateTwistModInvariantIdeal χ i` iff
`((c ^ i : ZMod N) - 1) * x = 0`. -/
theorem mem_tateTwistModInvariantIdeal_iff_of_range_eq_zpowers {G : Type*} [Group G] {N : ℕ}
    (χ : G →* (ZMod N)ˣ) (i : ℤ) {c : (ZMod N)ˣ} (hrange : χ.range = Subgroup.zpowers c)
    {x : ZMod N} :
    x ∈ tateTwistModInvariantIdeal χ i ↔ (((c ^ i : (ZMod N)ˣ) : ZMod N) - 1) * x = 0 := by
  rw [mem_tateTwistModInvariantIdeal_iff]
  constructor
  · intro hx
    obtain ⟨g₀, hg₀⟩ : c ∈ χ.range := hrange ▸ Subgroup.mem_zpowers c
    have hg := hx g₀
    rw [modCyclotomicPow_apply, hg₀] at hg
    rw [sub_mul, one_mul, hg, sub_self]
  · intro hcx g
    have hfix : ((c ^ i : (ZMod N)ˣ) : ZMod N) * x = x := by
      rwa [sub_mul, one_mul, sub_eq_zero] at hcx
    have hle : Subgroup.zpowers (c ^ i) ≤ unitMulStabilizer x := Subgroup.zpowers_le.mpr hfix
    have hg_mem : χ g ∈ Subgroup.zpowers c := hrange ▸ ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
    have hpow : modCyclotomicPow χ i g = (c ^ i) ^ k := by
      rw [modCyclotomicPow_apply, ← hk, ← zpow_mul, mul_comm k i, zpow_mul]
    exact hle (hpow ▸ Subgroup.zpow_mem_zpowers (c ^ i) k)

/-- Annihilator divisibility in `ZMod N`: `a * x = 0 ↔ (N / Nat.gcd N a.val) ∣ x.val`. -/
theorem tateTwistMod_mul_eq_zero_iff_div_gcd_dvd_val {N : ℕ} [NeZero N] (a x : ZMod N) :
    a * x = 0 ↔ (N / Nat.gcd N a.val) ∣ x.val := by
  set d := Nat.gcd N a.val
  set q := N / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a.val (NeZero.pos N)
  have hdq : d * q = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N a.val)
  have ha_eq : d * (a.val / d) = a.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right N a.val)
  have hcop : Nat.Coprime q (a.val / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  rw [show a * x = ((a.val * x.val : ℕ) : ZMod N) by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val], ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hmul : d * ((a.val / d) * x.val) = d * (q * m) := by
      calc
        d * ((a.val / d) * x.val) = (d * (a.val / d)) * x.val := (mul_assoc _ _ _).symm
        _ = N * m := by rw [ha_eq, hm]
        _ = d * (q * m) := by rw [← hdq, mul_assoc]
    exact hcop.dvd_of_dvd_mul_left ⟨m, Nat.eq_of_mul_eq_mul_left hd_pos hmul⟩
  · rintro ⟨m, hm⟩
    refine ⟨(a.val / d) * m, ?_⟩
    calc
      a.val * x.val = (d * (a.val / d)) * (q * m) := by rw [ha_eq, hm]
      _ = (d * q) * ((a.val / d) * m) := by ring
      _ = N * ((a.val / d) * m) := by rw [hdq]

/-- **Principal-ideal generator formula for cyclic character images**
(`\label{thm:ak_cyclic_annihilator_and_card}`). -/
theorem tateTwistModInvariantIdeal_eq_span_of_range_eq_zpowers {G : Type*} [Group G] {N : ℕ}
    [NeZero N] (χ : G →* (ZMod N)ˣ) (i : ℤ) {c : (ZMod N)ˣ}
    (hrange : χ.range = Subgroup.zpowers c) :
    tateTwistModInvariantIdeal χ i =
      Ideal.span
        {(((N / Nat.gcd N (((c ^ i : (ZMod N)ˣ) : ZMod N) - 1).val : ℕ) : ZMod N))} := by
  set a : ZMod N := ((c ^ i : (ZMod N)ˣ) : ZMod N) - 1
  set d := Nat.gcd N a.val
  set q := N / d
  have hqd : q * d = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N a.val)
  ext x
  rw [mem_tateTwistModInvariantIdeal_iff_of_range_eq_zpowers χ i hrange,
    tateTwistMod_mul_eq_zero_iff_div_gcd_dvd_val, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k : ZMod N), by rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩
  · rintro ⟨y, rfl⟩
    rw [show (q : ZMod N) * y = ((q * y.val : ℕ) : ZMod N) by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.val_natCast]
    exact (Nat.dvd_mod_iff ⟨d, hqd.symm⟩).mpr (dvd_mul_right q y.val)

/-- Canonical additive isomorphism between `ZMod (Nat.gcd N ((c ^ i : ZMod N) - 1).val)` and
`tateTwistModInvariantIdeal χ i` (`\label{thm:ak_cyclic_annihilator_and_card}`). -/
def tateTwistModInvariantIdealZModAddEquiv {G : Type*} [Group G] {N : ℕ} [NeZero N]
    (χ : G →* (ZMod N)ˣ) (i : ℤ) {c : (ZMod N)ˣ} (hrange : χ.range = Subgroup.zpowers c) :
    ZMod (Nat.gcd N (((c ^ i : (ZMod N)ˣ) : ZMod N) - 1).val) ≃+
      tateTwistModInvariantIdeal χ i := by
  let a : ZMod N := ((c ^ i : (ZMod N)ˣ) : ZMod N) - 1
  let d : ℕ := Nat.gcd N a.val
  let q : ℕ := N / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a.val (NeZero.pos N)
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_left N a.val
  have hqd : q * d = N := Nat.div_mul_cancel hd_dvd_N
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd_dvd_N) hd_pos
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  refine
    { toFun := fun z ↦ ⟨((q * z.val : ℕ) : ZMod N), ?_⟩
      invFun := fun x ↦ ((x.1.val / q : ℕ) : ZMod d)
      left_inv := fun z ↦ ?_
      right_inv := fun x ↦ ?_
      map_add' := fun z₁ z₂ ↦ ?_ }
  · rw [mem_tateTwistModInvariantIdeal_iff_of_range_eq_zpowers χ i hrange,
      tateTwistMod_mul_eq_zero_iff_div_gcd_dvd_val,
      ZMod.val_natCast_of_lt (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hq_pos)
        hqd)]
    exact dvd_mul_right q z.val
  · dsimp only
    rw [ZMod.val_natCast_of_lt
        (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hq_pos) hqd),
      Nat.mul_div_right z.val hq_pos, ZMod.natCast_zmod_val]
  · apply Subtype.ext
    dsimp only
    have hq_dvd : q ∣ x.1.val := (tateTwistMod_mul_eq_zero_iff_div_gcd_dvd_val a x.1).mp
      ((mem_tateTwistModInvariantIdeal_iff_of_range_eq_zpowers χ i hrange).mp x.2)
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.1) hqd.symm)),
      Nat.mul_div_cancel' hq_dvd, ZMod.natCast_zmod_val]
  · apply Subtype.ext
    change ((q * (z₁ + z₂).val : ℕ) : ZMod N) =
      ((q * z₁.val : ℕ) : ZMod N) + ((q * z₂.val : ℕ) : ZMod N)
    have hdiv := (Nat.mod_add_div (z₁.val + z₂.val) d).symm
    have hmul : q * z₁.val + q * z₂.val =
        q * (z₁ + z₂).val + N * ((z₁.val + z₂.val) / d) := by
      calc
        q * z₁.val + q * z₂.val = q * (z₁.val + z₂.val) := (mul_add q z₁.val z₂.val).symm
        _ = q * ((z₁.val + z₂.val) % d + d * ((z₁.val + z₂.val) / d)) := by conv_lhs => rw [hdiv]
        _ = q * ((z₁.val + z₂.val) % d) + (q * d) * ((z₁.val + z₂.val) / d) := by ring
        _ = q * (z₁ + z₂).val + N * ((z₁.val + z₂.val) / d) := by rw [ZMod.val_add, hqd]
    have hcast := congrArg (Nat.cast : ℕ → ZMod N) hmul
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
    push_cast
    exact hcast.symm

/-- **Exact prime-power cardinality formula for cyclic character images**
(`\label{thm:ak_cyclic_annihilator_and_card}`). -/
theorem tateTwistModInvariantIdeal_card_of_range_eq_zpowers {G : Type*} [Group G] {p m : ℕ}
    [Fact p.Prime] (χ : G →* (ZMod (p ^ m))ˣ) (i : ℤ) {c : (ZMod (p ^ m))ˣ}
    (hrange : χ.range = Subgroup.zpowers c) :
    Nat.card (tateTwistModInvariantIdeal χ i) =
      Nat.gcd (p ^ m) (((c ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1).val := by
  let e := tateTwistModInvariantIdealZModAddEquiv χ i hrange
  have hd_pos : 0 < Nat.gcd (p ^ m) (((c ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1).val :=
    Nat.gcd_pos_of_pos_left _ (NeZero.pos (p ^ m))
  have _ : NeZero (Nat.gcd (p ^ m) (((c ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1).val) :=
    ⟨hd_pos.ne'⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- **Natural-weight $\gcd(p^m, c^k - 1)$ cardinality formula** (`m ≠ 0`, `k : ℕ`)
(`\label{thm:ak_cyclic_annihilator_and_card}`). -/
theorem tateTwistModInvariantIdeal_card_natWeight_of_range_eq_zpowers {G : Type*} [Group G]
    {p m : ℕ} [hp : Fact p.Prime] (hm : m ≠ 0) (χ : G →* (ZMod (p ^ m))ˣ) (k : ℕ)
    {c : (ZMod (p ^ m))ˣ} (hrange : χ.range = Subgroup.zpowers c) :
    Nat.card (tateTwistModInvariantIdeal χ (k : ℤ)) =
      Nat.gcd (p ^ m) ((c : ZMod (p ^ m)).val ^ k - 1) := by
  rw [tateTwistModInvariantIdeal_card_of_range_eq_zpowers χ (k : ℤ) hrange]
  have _ : Nontrivial (ZMod (p ^ m)) := ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.out.one_lt hm).ne'
  have hc_pos : 0 < (c : ZMod (p ^ m)).val := Nat.pos_of_ne_zero fun h0 ↦ c.ne_zero <| by
    rw [← ZMod.natCast_zmod_val (c : ZMod (p ^ m)), h0, Nat.cast_zero]
  set M : ℕ := (c : ZMod (p ^ m)).val ^ k - 1
  have hcast : ((M : ℕ) : ZMod (p ^ m)) =
      ((c ^ (k : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow k _ hc_pos), Nat.cast_pow, ZMod.natCast_zmod_val,
      zpow_natCast, Units.val_pow_eq_pow_val, Nat.cast_one]
  rw [← hcast, ZMod.val_natCast, Nat.gcd_comm, ← Nat.gcd_rec (p ^ m) M]

end CyclicAnnihilatorAndOrder

/-! ### 4. Concrete Ground Producers, Cyclotomic Fields, and Sharpness Counterexamples -/

section GroundProducersAndSharpness

/-- Rational prime-power `IsCyclotomicExtension` witness for `CyclotomicField (p ^ m) ℚ`. -/
theorem modCyclotomic_isCyclotomicExtension_rat (p m : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p ^ m} ℚ (CyclotomicField (p ^ m) ℚ) := by
  have _ : NeZero ((p ^ m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (p ^ m))⟩
  exact CyclotomicField.isCyclotomicExtension (p ^ m) ℚ

/-- The mod-$p^m$ Galois cyclotomic character on `CyclotomicField (p ^ m) ℚ / ℚ`
(`\label{def:ak_ground_tate_producers}`). -/
noncomputable def modCyclotomicFieldChar (p m : ℕ) [Fact p.Prime] :
    Gal(CyclotomicField (p ^ m) ℚ / ℚ) →* (ZMod (p ^ m))ˣ :=
  let _ : IsCyclotomicExtension {p ^ m} ℚ (CyclotomicField (p ^ m) ℚ) :=
    modCyclotomic_isCyclotomicExtension_rat p m
  modCyclotomicGalChar ℚ (CyclotomicField (p ^ m) ℚ) p m
    (IsCyclotomicExtension.zeta_spec (p ^ m) ℚ (CyclotomicField (p ^ m) ℚ)).card_rootsOfUnity

/-- Ground producer 1: generator `1` of the weight-`0` trivial modular Tate twist on `ZMod 3`
(`\label{def:ak_ground_tate_producers}`). -/
def tateTwistModTrivZeroGen : ModTateTwist (1 : (ZMod 3)ˣ →* (ZMod 3)ˣ) 0 (ZMod 3) := ⟨1⟩

/-- Ground producer 2: generator `1` of `(ZMod (p ^ m))(1)` under `MonoidHom.id`
(`\label{def:ak_ground_tate_producers}`). -/
def tateTwistModFullUnitGen (p m : ℕ) :
    ModTateTwist (MonoidHom.id (ZMod (p ^ m))ˣ) 1 (ZMod (p ^ m)) := ⟨1⟩

/-- Ground producer 3: generator `1` of `(ZMod (3 ^ 1))(1)` at odd prime `p = 3` and weight `1`
(`\label{def:ak_ground_tate_producers}`). -/
def tateTwistModThreeOddGen :
    ModTateTwist (MonoidHom.id (ZMod (3 ^ 1))ˣ) 1 (ZMod (3 ^ 1)) := ⟨1⟩

/-- Ground producer 4: generator `1` of `(ZMod (3 ^ 1))(2)` at odd prime `p = 3` and weight `2`
(`\label{def:ak_ground_tate_producers}`). -/
def tateTwistModThreeEvenGen :
    ModTateTwist (MonoidHom.id (ZMod (3 ^ 1))ˣ) 2 (ZMod (3 ^ 1)) := ⟨1⟩

/-- Ground producer 5: generator `1` of `(ZMod (5 ^ 1))(2)` at odd prime `p = 5` and weight `2`
(`\label{def:ak_ground_tate_producers}`). -/
def tateTwistModFiveNonDivGen :
    ModTateTwist (MonoidHom.id (ZMod (5 ^ 1))ˣ) 2 (ZMod (5 ^ 1)) := ⟨1⟩

/-- Ground producer 6: generator `1` of `(ZMod (5 ^ 1))(4)` at odd prime `p = 5` and weight `4`
(`\label{def:ak_ground_tate_producers}`). -/
def tateTwistModFiveDivGen :
    ModTateTwist (MonoidHom.id (ZMod (5 ^ 1))ˣ) 4 (ZMod (5 ^ 1)) := ⟨1⟩

/-- Ground producer 7: generator `1` of `(ZMod (p ^ m))(i)` under `modCyclotomicFieldChar p m` on
`Gal(CyclotomicField (p ^ m) ℚ / ℚ)` (`\label{def:ak_ground_tate_producers}`). -/
noncomputable def tateTwistModCyclotomicFieldGen (p m : ℕ) [Fact p.Prime] (i : ℤ) :
    ModTateTwist (modCyclotomicFieldChar p m) i (ZMod (p ^ m)) := ⟨1⟩

/-- Non-degeneracy check: all concrete ground generators in `ZMod 3` and `ZMod 5` are non-zero. -/
theorem tateTwistModGroundGenerators_ne_zero :
    tateTwistModTrivZeroGen ≠ 0 ∧ tateTwistModThreeOddGen ≠ 0 ∧ tateTwistModThreeEvenGen ≠ 0 ∧
      tateTwistModFiveNonDivGen ≠ 0 ∧ tateTwistModFiveDivGen ≠ 0 := by
  have h3 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have h5 : (1 : ZMod (5 ^ 1)) ≠ 0 := by decide
  exact ⟨fun h ↦ one_ne_zero (congrArg ModTateTwist.ofTwist h),
    fun h ↦ h3 (congrArg ModTateTwist.ofTwist h), fun h ↦ h3 (congrArg ModTateTwist.ofTwist h),
    fun h ↦ h5 (congrArg ModTateTwist.ofTwist h), fun h ↦ h5 (congrArg ModTateTwist.ofTwist h)⟩

/-- Surjectivity of `modCyclotomicFieldChar p m` on `Gal(CyclotomicField (p ^ m) ℚ / ℚ)`
(`\label{cor:ak_cyclotomic_field_vanishing}`). -/
theorem modCyclotomicFieldChar_surjective (p m : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (modCyclotomicFieldChar p m) := by
  let _ : IsCyclotomicExtension {p ^ m} ℚ (CyclotomicField (p ^ m) ℚ) :=
    modCyclotomic_isCyclotomicExtension_rat p m
  let _ : Normal ℚ (CyclotomicField (p ^ m) ℚ) :=
    (IsCyclotomicExtension.isGalois {p ^ m} ℚ (CyclotomicField (p ^ m) ℚ)).to_normal
  exact TauCeti.modularCyclotomicCharacter_surjective_of_irreducible
    (IsCyclotomicExtension.zeta_spec (p ^ m) ℚ (CyclotomicField (p ^ m) ℚ)).card_rootsOfUnity
    (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.out.pos m))

/-- Over `CyclotomicField (p ^ m) ℚ / ℚ` (`m ≠ 0`), whenever `¬ ((p - 1 : ℤ) ∣ i)`, the
Galois-invariant ideal of `(ZMod (p ^ m))(i)` vanishes (`= ⊥`)
(`\label{cor:ak_cyclotomic_field_vanishing}`). -/
theorem tateTwistModInvariantIdeal_cyclotomicField_eq_bot_of_not_dvd {p m : ℕ} [hp : Fact p.Prime]
    (hm : m ≠ 0) {i : ℤ} (hi : ¬ (((p - 1 : ℕ) : ℤ) ∣ i)) :
    tateTwistModInvariantIdeal (modCyclotomicFieldChar p m) i = ⊥ := by
  refine tateTwistModInvariantIdeal_eq_bot_of_unitsMap_ne_one hm (modCyclotomicFieldChar p m) i ?_
  obtain ⟨u₀, hu₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp.out)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu₀
  obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective (dvd_pow_self p hm) u₀
  obtain ⟨σ, hσ⟩ := modCyclotomicFieldChar_surjective p m u
  refine ⟨σ, ?_⟩
  rw [modCyclotomicPow_apply, hσ, map_zpow]
  exact fun hpow1 ↦ hi (hu₀ ▸ orderOf_dvd_iff_zpow_eq_one.mpr hpow1)

/-- At level `m = 1`, whenever `((p - 1 : ℕ) : ℤ) ∣ i`, the invariant ideal is `⊤ ≠ ⊥`
(`\label{cor:ak_cyclotomic_field_vanishing}`). -/
theorem tateTwistModInvariantIdeal_level_one_eq_top_of_dvd {G : Type*} [Group G] {p : ℕ}
    [hp : Fact p.Prime] (χ : G →* (ZMod (p ^ 1))ˣ) {i : ℤ} (hi : ((p - 1 : ℕ) : ℤ) ∣ i) :
    tateTwistModInvariantIdeal χ i = ⊤ ∧ tateTwistModInvariantIdeal χ i ≠ ⊥ := by
  have htop : tateTwistModInvariantIdeal χ i = ⊤ := by
    rw [eq_top_iff]
    intro x _ g
    obtain ⟨k, rfl⟩ := hi
    let e : (ZMod (p ^ 1))ˣ ≃* (ZMod p)ˣ :=
      Units.mapEquiv (ZMod.ringEquivCongr (pow_one p)).toMulEquiv
    have hcard : Fintype.card (ZMod (p ^ 1))ˣ = p - 1 := by
      rw [Fintype.card_congr e.toEquiv, ZMod.card_units]
    have hpow : χ g ^ (p - 1) = 1 := hcard ▸ pow_card_eq_one
    rw [modCyclotomicPow_apply, zpow_mul, zpow_natCast, hpow, one_zpow, Units.val_one, one_mul]
  have _ : Nontrivial (ZMod (p ^ 1)) := ZMod.nontrivial_iff.mpr ((pow_one p).symm ▸ hp.out.ne_one)
  exact ⟨htop, fun hbot ↦ top_ne_bot (htop.symm.trans hbot)⟩

/-- Sharpness at `p = 3, m = 1, i = 1`: `(ZMod (3 ^ 1))ˣ`-invariants vanish (`= ⊥`)
(`\label{prop:ak_sharpness_odd_and_two_primary}`). -/
theorem tateTwistModThree_weight_one_eq_bot :
    tateTwistModInvariantIdeal (MonoidHom.id (ZMod (3 ^ 1))ˣ) 1 = ⊥ := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine tateTwistModInvariantIdeal_eq_bot_of_unitsMap_ne_one one_ne_zero
    (MonoidHom.id (ZMod (3 ^ 1))ˣ) 1 ⟨-1, ?_⟩
  decide

/-- **Sharpness counterexample (a)** (`p = 3, m = 1, i = 2`): `i ≠ 0` yet `(3 - 1) ∣ 2` forces
full mod-`3` invariants `= ⊤ ≠ ⊥` (`\label{prop:ak_sharpness_odd_and_two_primary}`). -/
theorem tateTwistModThree_weight_two_eq_top_ne_bot :
    (2 : ℤ) ≠ 0 ∧
      tateTwistModInvariantIdeal (MonoidHom.id (ZMod (3 ^ 1))ˣ) 2 = ⊤ ∧
      tateTwistModInvariantIdeal (MonoidHom.id (ZMod (3 ^ 1))ˣ) 2 ≠ ⊥ := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨by decide, tateTwistModInvariantIdeal_level_one_eq_top_of_dvd _ ⟨1, by norm_num⟩⟩

/-- Sharpness at `p = 5, m = 1`: weight `i = 2` (`4 ∤ 2`) vanishes (`= ⊥`), whereas weight
`i = 4` (`4 ∣ 4`) survives (`= ⊤ ≠ ⊥`). -/
theorem tateTwistModFive_weight_two_vs_four :
    tateTwistModInvariantIdeal (MonoidHom.id (ZMod (5 ^ 1))ˣ) 2 = ⊥ ∧
      tateTwistModInvariantIdeal (MonoidHom.id (ZMod (5 ^ 1))ˣ) 4 = ⊤ ∧
      tateTwistModInvariantIdeal (MonoidHom.id (ZMod (5 ^ 1))ˣ) 4 ≠ ⊥ := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hbot : tateTwistModInvariantIdeal (MonoidHom.id (ZMod (5 ^ 1))ˣ) 2 = ⊥ := by
    refine tateTwistModInvariantIdeal_eq_bot_of_unitsMap_ne_one one_ne_zero
      (MonoidHom.id (ZMod (5 ^ 1))ˣ) 2 ⟨ZMod.unitOfCoprime 2 (by decide), ?_⟩
    decide
  exact ⟨hbot, tateTwistModInvariantIdeal_level_one_eq_top_of_dvd _ ⟨1, by norm_num⟩⟩

/-- **Sharpness counterexample (b, level 1)** (`p = 2, m = 1`): `-1 = 1` in `ZMod 2` gives full
nontrivial invariants `= ⊤ ≠ ⊥` at every odd weight `2 * k + 1`
(`\label{prop:ak_sharpness_odd_and_two_primary}`). -/
theorem tateTwistModTwo_level_one_odd_eq_top_ne_bot {G : Type*} [Group G]
    (χ : G →* (ZMod (2 ^ 1))ˣ) (k : ℤ) :
    tateTwistModInvariantIdeal χ (2 * k + 1) = ⊤ ∧
      tateTwistModInvariantIdeal χ (2 * k + 1) ≠ ⊥ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact tateTwistModInvariantIdeal_level_one_eq_top_of_dvd χ ⟨2 * k + 1, by ring⟩

/-- **Sharpness counterexample (b, higher levels $m \ge 2$)** (`p = 2, m ≥ 2`): in `ZMod (2 ^ m)`
one has `(-1) ^ (2 * k + 1) - 1 = -2 ≠ 0` (`\label{prop:ak_sharpness_odd_and_two_primary}`). -/
theorem modCyclotomic_two_pow_neg_one_odd_sub_one_ne_zero {m : ℕ} (hm : 2 ≤ m) (k : ℤ) :
    (((-1 : (ZMod (2 ^ m))ˣ) ^ (2 * k + 1) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) - 1 = -2 ∧
      (-2 : ZMod (2 ^ m)) ≠ 0 := by
  have hpow : (-1 : (ZMod (2 ^ m))ˣ) ^ (2 * k + 1) = -1 := by
    rw [zpow_add, zpow_mul, show (-1 : (ZMod (2 ^ m))ˣ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      zpow_one, one_mul]
  have heq : (((-1 : (ZMod (2 ^ m))ˣ) ^ (2 * k + 1) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) - 1 =
      -2 := by
    rw [hpow, Units.val_neg, Units.val_one]
    ring
  refine ⟨heq, ?_⟩
  rw [neg_ne_zero]
  intro h2
  have hle : 2 ^ m ≤ 2 :=
    Nat.le_of_dvd zero_lt_two ((ZMod.natCast_eq_zero_iff 2 (2 ^ m)).mp (by exact_mod_cast h2))
  have hge : 4 ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm
  omega

/-- Sign character `Multiplicative (ZMod 2) →* (ZMod (2 ^ m))ˣ` sending the generator to `-1`. -/
def modCyclotomicTwoSignChar (m : ℕ) : Multiplicative (ZMod 2) →* (ZMod (2 ^ m))ˣ where
  toFun g := (-1 : (ZMod (2 ^ m))ˣ) ^ (Multiplicative.toAdd g).val
  map_one' := by
    change (-1 : (ZMod (2 ^ m))ˣ) ^ (0 : ZMod 2).val = 1
    simp
  map_mul' x y := by
    let a : ZMod 2 := Multiplicative.toAdd x
    let b : ZMod 2 := Multiplicative.toAdd y
    change (-1 : (ZMod (2 ^ m))ˣ) ^ (a + b).val =
      (-1 : (ZMod (2 ^ m))ˣ) ^ a.val * (-1 : (ZMod (2 ^ m))ˣ) ^ b.val
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 2]
    rw [pow_add, pow_mul, show (-1 : (ZMod (2 ^ m))ˣ) ^ 2 = 1 by norm_num, one_pow, mul_one,
      ZMod.val_add]

/-- The image of `modCyclotomicTwoSignChar m` is `Subgroup.zpowers (-1 : (ZMod (2 ^ m))ˣ)`. -/
theorem modCyclotomicTwoSignChar_range (m : ℕ) :
    (modCyclotomicTwoSignChar m).range = Subgroup.zpowers (-1 : (ZMod (2 ^ m))ˣ) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact ⟨((Multiplicative.toAdd g).val : ℤ),
      zpow_natCast (-1 : (ZMod (2 ^ m))ˣ) (Multiplicative.toAdd g).val⟩
  · rw [Subgroup.zpowers_le]
    refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
    change (-1 : (ZMod (2 ^ m))ˣ) ^ (1 : ZMod 2).val = -1
    have hv1 : (1 : ZMod 2).val = 1 := by decide
    rw [hv1, pow_one]

/-- **Exact $2$-primary higher-level invariant ideal and order** (`p = 2, m ≥ 2`): under
`modCyclotomicTwoSignChar m` at odd weight `2 * k + 1`, the invariant ideal is generated by
`2 ^ (m - 1)` of exact cardinality `2` (`≠ ⊤` and `≠ ⊥`)
(`\label{prop:ak_sharpness_odd_and_two_primary}`). -/
theorem tateTwistModTwo_higher_neg_one_ideal_eq_span_and_card {m : ℕ} (hm : 2 ≤ m) (k : ℤ) :
    tateTwistModInvariantIdeal (modCyclotomicTwoSignChar m) (2 * k + 1) =
      Ideal.span {(((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)))} ∧
    Nat.card (tateTwistModInvariantIdeal (modCyclotomicTwoSignChar m) (2 * k + 1)) = 2 ∧
    tateTwistModInvariantIdeal (modCyclotomicTwoSignChar m) (2 * k + 1) ≠ ⊤ ∧
    tateTwistModInvariantIdeal (modCyclotomicTwoSignChar m) (2 * k + 1) ≠ ⊥ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrange := modCyclotomicTwoSignChar_range m
  obtain ⟨hsub, hne0⟩ := modCyclotomic_two_pow_neg_one_odd_sub_one_ne_zero hm k
  have h4le : 4 ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm
  have hval : (-2 : ZMod (2 ^ m)).val = 2 ^ m - 2 := by
    have hcast : ((2 ^ m - 2 : ℕ) : ZMod (2 ^ m)) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ m), ZMod.natCast_self, zero_sub]
      norm_num
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  have hgcd : Nat.gcd (2 ^ m) (2 ^ m - 2) = 2 := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
    have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 zero_lt_two
    rw [show 2 ^ (r + 2) - 2 = 2 * (2 ^ (r + 1) - 1) by omega, hpow, Nat.gcd_mul_left]
    have hcop : Nat.Coprime (2 ^ (r + 1)) (2 ^ (r + 1) - 1) := by
      simpa [Nat.sub_add_cancel hpos] using
        (Nat.coprime_self_add_right (m := 2 ^ (r + 1) - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    rw [hcop.gcd_eq_one, mul_one]
  have hdiv : 2 ^ m / 2 = 2 ^ (m - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel_right, pow_succ, Nat.mul_div_cancel _ zero_lt_two]
  have hspan := tateTwistModInvariantIdeal_eq_span_of_range_eq_zpowers
    (modCyclotomicTwoSignChar m) (2 * k + 1) hrange
  rw [hsub, hval, hgcd, hdiv] at hspan
  have hcard := tateTwistModInvariantIdeal_card_of_range_eq_zpowers
    (modCyclotomicTwoSignChar m) (2 * k + 1) hrange
  rw [hsub, hval, hgcd] at hcard
  have hne_top : tateTwistModInvariantIdeal (modCyclotomicTwoSignChar m) (2 * k + 1) ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod (2 ^ m)) ∈
        tateTwistModInvariantIdeal (modCyclotomicTwoSignChar m) (2 * k + 1) :=
      htop ▸ Submodule.mem_top
    rw [mem_tateTwistModInvariantIdeal_iff_of_range_eq_zpowers _ _ hrange, mul_one, hsub] at h1
    exact hne0 h1
  have hne_bot : tateTwistModInvariantIdeal (modCyclotomicTwoSignChar m) (2 * k + 1) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcard
    have hbot_card : Nat.card (⊥ : Ideal (ZMod (2 ^ m))) = 1 := Nat.card_unique
    omega
  exact ⟨hspan, hcard, hne_top, hne_bot⟩

end GroundProducersAndSharpness

end AlgebraicKTheory
