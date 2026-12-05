module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.Data.ZMod.MulCastHom

/-!
# Mod-$p^m$ Tate-Twisted Group Cohomology and Soulé's Regular-Twist Vanishing

This module develops the classical algebraic theory of mod-$p^m$ Tate-twisted group cohomology
$H^0(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ and $H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ for compatible
projective towers of cyclotomic characters $\chi_m : G \to (\mathbb{Z}/p^m\mathbb{Z})^\times$,
following C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
Invent. Math. **55** (1979), 251–295 (§II.1–§II.2), and W. G. Dwyer and E. M. Friedlander,
*Algebraic and étale $K$-theory*, Trans. Amer. Math. Soc. **292** (1985), 247–280 (§2–§4),
under standard Lean axioms:

1. **Compatible Cyclotomic Character Towers (`CyclotomicTowerCharacter`)**:
   Projective families `charMod m : G →* (ZMod (p ^ m))ˣ` commuting with unit reduction, mod-$p$
   character `charModOne`, trivial towers, group pullbacks `comap`, and tensor powers `pow`.
2. **Tate-Twisted Actions, $H^0$ Invariants, Crossed $1$-Cocycles, and $H^1$ (`ModPrimeTateH1`)**:
   Tate twist action `tateAct`, linear automorphisms `tateLinearEquiv`, invariant submodule
   `TateH0Submodule`, crossed $1$-cocycles `TwistedOneCocycle` and `TwistedCocycleSubmodule`,
   coboundaries `TwistedCoboundarySubmodule`, quotient `ModPrimeTateH1`, and restriction maps.
3. **Reduction Functoriality, Soulé's Regular-Twist Vanishing, Sah's Lemma, and Bockstein Tower**:
   Semilinear reductions `reduceH0`, `reduceCocycle`, and `reduceH1`, nilpotent unit lifting across
   $\mathbb{Z}/p^m\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$, Soulé's $H^0 = 0$ theorem, Sah's center
   vanishing `sahVanishingLinearEquiv`, and the six-term Bockstein exact sequence.
4. **Concrete Ground Producers and Sharpness Counterexamples**:
   Trivial, parity/sign, $3$-adic generator ($n \mapsto 2^n \bmod 3^m$), and dihedral reflection
   characters, paired with additive and translation $1$-cocycles and sharpness theorems at critical
   Fermat weights $(p - 1) \mid i$ and for non-central reflections in $D_0$ and $S_3 \cong D_3$.
-/

@[expose] public section

namespace NumberTheory.AlgebraicKTheory.ModPrimeTate

/-! ### Section 1: Compatible Cyclotomic Character Towers -/

/-- Compatible projective system of mod-$p^m$ cyclotomic characters `G →* (ZMod (p ^ m))ˣ`. -/
structure CyclotomicTowerCharacter (G : Type*) [Group G] (p : ℕ) where
  /-- Level-`m` character `G →* (ZMod (p ^ m))ˣ`. -/
  charMod : ∀ m : ℕ, G →* (ZMod (p ^ m))ˣ
  /-- Compatibility with canonical ring-unit projection along `p ^ m ∣ p ^ m'` for `m ≤ m'`. -/
  compat : ∀ {m m' : ℕ} (hle : m ≤ m'),
    (Units.map (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))).toMonoidHom).comp
      (charMod m') = charMod m

namespace CyclotomicTowerCharacter

variable {G H K : Type*} [Group G] [Group H] [Group K] {p : ℕ}

/-- Two cyclotomic tower characters are equal iff they agree at every level and group element. -/
@[scoped ext] theorem ext {χ₁ χ₂ : CyclotomicTowerCharacter G p}
    (h : ∀ (m : ℕ) (g : G), χ₁.charMod m g = χ₂.charMod m g) : χ₁ = χ₂ := by
  cases χ₁ with
  | mk c₁ _ =>
    cases χ₂ with
    | mk c₂ _ =>
      simp only [mk.injEq]
      exact funext fun m => MonoidHom.ext (h m)

/-- Elementwise unit-reduction compatibility for `m ≤ m'`. -/
theorem compat_apply (χ : CyclotomicTowerCharacter G p) {m m' : ℕ} (hle : m ≤ m') (g : G) :
    Units.map (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))).toMonoidHom
      (χ.charMod m' g) = χ.charMod m g :=
  congrArg (fun φ => φ g) (χ.compat hle)

private lemma castHom_coe_charMod (χ : CyclotomicTowerCharacter G p) {m m' : ℕ}
    (hle : m ≤ m') (g : G) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (χ.charMod m' g : ZMod (p ^ m')) =
      (χ.charMod m g : ZMod (p ^ m)) :=
  congrArg Units.val (χ.compat_apply hle g)

/-- Underlying `ZMod` projection compatibility for `i`-th powers of character values. -/
theorem castHom_coe_charMod_pow (χ : CyclotomicTowerCharacter G p) {m m' : ℕ}
    (hle : m ≤ m') (i : ℕ) (g : G) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (((χ.charMod m' g : ZMod (p ^ m')) ^ i)) =
      ((χ.charMod m g : ZMod (p ^ m)) ^ i) := by
  rw [map_pow, χ.castHom_coe_charMod hle g]

/-- At level `m = 0`, `ZMod (p ^ 0) = ZMod 1` is subsingleton, so every character value is `1`. -/
theorem charMod_zero_eq_one (χ : CyclotomicTowerCharacter G p) (g : G) :
    χ.charMod 0 g = 1 := by
  have : Subsingleton (ZMod (p ^ 0)) := pow_zero p ▸ inferInstance
  exact Units.ext (Subsingleton.elim _ _)

/-- Mod-`p` specialization `G →* (ZMod p)ˣ` transported from `charMod 1` across `p ∣ p ^ 1`. -/
def charModOne (χ : CyclotomicTowerCharacter G p) : G →* (ZMod p)ˣ :=
  (ZMod.unitsMap (dvd_pow_self p (by omega : (1 : ℕ) ≠ 0))).comp (χ.charMod 1)

/-- Coercing `(χ.charModOne g) ^ i` to `ZMod p` matches reducing `(χ.charMod m g) ^ i` (`m ≥ 1`). -/
theorem castHom_prime_coe_charMod_pow (χ : CyclotomicTowerCharacter G p) {m : ℕ} (hm : 1 ≤ m)
    (i : ℕ) (g : G) :
    ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
      (((χ.charMod m g : ZMod (p ^ m)) ^ i)) = ((χ.charModOne g : ZMod p) ^ i) := by
  have hdvd1 : p ∣ p ^ 1 := dvd_pow_self p (by omega : (1 : ℕ) ≠ 0)
  have hval : (ZMod.castHom hdvd1 (ZMod p)).comp (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 1)))
      (χ.charMod m g : ZMod (p ^ m)) =
      ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) (χ.charMod m g : ZMod (p ^ m)) := by
    rw [ZMod.castHom_comp hdvd1 (pow_dvd_pow p hm)]
  rw [map_pow, ← hval, RingHom.comp_apply, χ.castHom_coe_charMod hm g]
  rfl

/-- The trivial cyclotomic tower character `g ↦ 1` on any group `M` and modulus base `p`. -/
def trivial (M : Type*) [Group M] (p : ℕ) : CyclotomicTowerCharacter M p where
  charMod _ := 1
  compat _ := MonoidHom.ext fun _ => by simp

/-- Evaluating the trivial cyclotomic tower character always returns `1`. -/
@[scoped simp] theorem trivial_charMod_apply (m : ℕ) (g : G) : (trivial G p).charMod m g = 1 := rfl

/-- Contravariant pullback of a cyclotomic tower character along `φ : H →* G`. -/
def comap (χ : CyclotomicTowerCharacter G p) (φ : H →* G) : CyclotomicTowerCharacter H p where
  charMod m := (χ.charMod m).comp φ
  compat hle := by rw [← MonoidHom.comp_assoc, χ.compat hle]

/-- Levelwise evaluation of `χ.comap φ`. -/
@[scoped simp] theorem comap_charMod_apply (χ : CyclotomicTowerCharacter G p) (φ : H →* G) (m : ℕ)
    (h : H) : (χ.comap φ).charMod m h = χ.charMod m (φ h) := rfl

/-- Pullback along the identity homomorphism is the identity. -/
@[scoped simp]
theorem comap_id (χ : CyclotomicTowerCharacter G p) : χ.comap (MonoidHom.id G) = χ := by
  ext m g
  rfl

/-- Contravariant composition law for `CyclotomicTowerCharacter.comap`. -/
theorem comap_comp (χ : CyclotomicTowerCharacter G p) (φ : H →* G) (ψ : K →* H) :
    χ.comap (φ.comp ψ) = (χ.comap φ).comap ψ := by
  ext m k
  rfl

/-- The `k`-th tensor power `g ↦ (χ_m g) ^ k` of a cyclotomic tower character. -/
def pow (χ : CyclotomicTowerCharacter G p) (k : ℕ) : CyclotomicTowerCharacter G p where
  charMod m := (powMonoidHom k).comp (χ.charMod m)
  compat hle := MonoidHom.ext fun g => by
    simp only [MonoidHom.comp_apply, powMonoidHom_apply, map_pow, χ.compat_apply hle g]

/-- Levelwise evaluation of `χ.pow k`. -/
@[scoped simp] theorem pow_charMod_apply (χ : CyclotomicTowerCharacter G p) (k m : ℕ) (g : G) :
    (χ.pow k).charMod m g = (χ.charMod m g) ^ k := rfl

end CyclotomicTowerCharacter
open scoped CyclotomicTowerCharacter

/-! ### Section 2: Tate-Twisted Actions, $H^0$ Invariants, Crossed $1$-Cocycles, and $H^1$ -/

section TateActionAndCohomology

variable {G H : Type*} [Group G] [Group H] {p : ℕ}

/-- The `i`-th Tate-twisted action `tateAct χ m i g x = (χ.charMod m g : ZMod (p ^ m)) ^ i * x`. -/
def tateAct (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) (x : ZMod (p ^ m)) :
    ZMod (p ^ m) :=
  ((χ.charMod m g : ZMod (p ^ m)) ^ i) * x

/-- Identity element of `G` acts trivially in every Tate twist. -/
@[scoped simp] theorem tateAct_one (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (x : ZMod (p ^ m)) :
    tateAct χ m i 1 x = x := by simp [tateAct]

/-- Associative group-action law for `tateAct`. -/
theorem tateAct_mul (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g h : G) (x : ZMod (p ^ m)) :
    tateAct χ m i (g * h) x = tateAct χ m i g (tateAct χ m i h x) := by
  simp only [tateAct, map_mul, Units.val_mul, mul_pow, mul_assoc]

/-- `tateAct` preserves zero. -/
@[scoped simp] theorem tateAct_zero (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) :
    tateAct χ m i g 0 = 0 := by simp [tateAct]

/-- `tateAct` distributes over addition. -/
theorem tateAct_add (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) (x y : ZMod (p ^ m)) :
    tateAct χ m i g (x + y) = tateAct χ m i g x + tateAct χ m i g y := by simp [tateAct, mul_add]

/-- `tateAct` commutes with negation. -/
theorem tateAct_neg (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) (x : ZMod (p ^ m)) :
    tateAct χ m i g (-x) = -tateAct χ m i g x := by simp [tateAct]

/-- `tateAct` distributes over subtraction. -/
theorem tateAct_sub (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) (x y : ZMod (p ^ m)) :
    tateAct χ m i g (x - y) = tateAct χ m i g x - tateAct χ m i g y := by simp [tateAct, mul_sub]

/-- `tateAct` is `ZMod (p ^ m)`-linear. -/
theorem tateAct_smul (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) (r x : ZMod (p ^ m)) :
    tateAct χ m i g (r • x) = r • tateAct χ m i g x := by
  simp only [tateAct, smul_eq_mul]
  ring

/-- Trivial character acts trivially in every weight. -/
@[scoped simp] theorem tateAct_trivial_char (m i : ℕ) (g : G) (x : ZMod (p ^ m)) :
    tateAct (CyclotomicTowerCharacter.trivial G p) m i g x = x := by simp [tateAct]

/-- Pullback compatibility of `tateAct` along `φ : H →* G`. -/
@[scoped simp]
theorem tateAct_comap (χ : CyclotomicTowerCharacter G p) (φ : H →* G) (m i : ℕ) (h : H)
    (x : ZMod (p ^ m)) : tateAct (χ.comap φ) m i h x = tateAct χ m i (φ h) x := rfl

/-- Each `g : G` acts on `(ZMod (p ^ m))(i)` as a `ZMod (p ^ m)`-linear automorphism. -/
def tateLinearEquiv (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) :
    ZMod (p ^ m) ≃ₗ[ZMod (p ^ m)] ZMod (p ^ m) where
  toFun := tateAct χ m i g
  map_add' := tateAct_add χ m i g
  map_smul' := tateAct_smul χ m i g
  invFun := tateAct χ m i g⁻¹
  left_inv x := by rw [← tateAct_mul, inv_mul_cancel, tateAct_one]
  right_inv x := by rw [← tateAct_mul, mul_inv_cancel, tateAct_one]

/-- Zeroth Tate-twisted group cohomology $H^0(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ as the
`ZMod (p ^ m)`-submodule of `G`-invariants in `ZMod (p ^ m)`. -/
def TateH0Submodule (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    Submodule (ZMod (p ^ m)) (ZMod (p ^ m)) :=
  ⟨⟨⟨{x | ∀ g : G, tateAct χ m i g x = x}, fun {x y} hx hy g ↦ by
    rw [tateAct_add, hx g, hy g]⟩, fun g ↦ tateAct_zero χ m i g⟩,
    fun r {x} hx g ↦ by rw [tateAct_smul, hx g]⟩

/-- Membership in `TateH0Submodule χ m i` is pointwise `G`-invariance under `tateAct`. -/
@[scoped simp] theorem mem_tateH0Submodule {χ : CyclotomicTowerCharacter G p} {m i : ℕ}
    {x : ZMod (p ^ m)} :
    x ∈ TateH0Submodule χ m i ↔ ∀ g : G, tateAct χ m i g x = x := Iff.rfl

/-- At weight `i = 0`, every element of `ZMod (p ^ m)` is `G`-invariant. -/
@[scoped simp] theorem tateH0Submodule_zero_twist (χ : CyclotomicTowerCharacter G p) (m : ℕ) :
    TateH0Submodule χ m 0 = ⊤ := by
  ext x
  simp [tateAct]

/-- The `ZMod (p ^ m)`-submodule $Z^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ of crossed-homomorphism
$1$-cocycles inside `G → ZMod (p ^ m)`. -/
def TwistedCocycleSubmodule (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    Submodule (ZMod (p ^ m)) (G → ZMod (p ^ m)) :=
  ⟨⟨⟨{f | ∀ g h : G, f (g * h) = f g + tateAct χ m i g (f h)}, fun {f₁ f₂} hf₁ hf₂ g h ↦ by
    simp only [Pi.add_apply, hf₁ g h, hf₂ g h, tateAct_add]
    abel⟩, fun _ _ ↦ by simp⟩,
    fun r {f} hf g h ↦ by simp only [Pi.smul_apply, hf g h, smul_add, tateAct_smul]⟩

/-- Membership in `TwistedCocycleSubmodule χ m i` is the crossed-homomorphism identity. -/
@[scoped simp] theorem mem_twistedCocycleSubmodule {χ : CyclotomicTowerCharacter G p} {m i : ℕ}
    {f : G → ZMod (p ^ m)} :
    f ∈ TwistedCocycleSubmodule χ m i ↔
      ∀ g h : G, f (g * h) = f g + tateAct χ m i g (f h) := Iff.rfl

/-- Bundled crossed-homomorphism $1$-cocycle $c : G \to (\mathbb{Z}/p^m\mathbb{Z})(i)$. -/
structure TwistedOneCocycle (χ : CyclotomicTowerCharacter G p) (m i : ℕ) where
  /-- Underlying map `G → ZMod (p ^ m)`. -/
  toFun : G → ZMod (p ^ m)
  /-- Crossed-homomorphism cocycle law `c (g * h) = c g + g • c h`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + tateAct χ m i g (toFun h)

namespace TwistedOneCocycle

variable {χ : CyclotomicTowerCharacter G p} {m i : ℕ}

/-- Extensionality for bundled twisted `1`-cocycles. -/
@[scoped ext] theorem ext {c₁ c₂ : TwistedOneCocycle χ m i}
    (h : ∀ g : G, c₁.toFun g = c₂.toFun g) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [mk.injEq]
  exact funext h

/-- Convert a bundled `TwistedOneCocycle` to an element of `TwistedCocycleSubmodule`. -/
def toCocycleSubmodule (c : TwistedOneCocycle χ m i) : TwistedCocycleSubmodule χ m i :=
  ⟨c.toFun, c.map_mul'⟩

/-- Scoped zero instance on `TwistedOneCocycle χ m i`. -/
scoped instance instZeroTwistedOneCocycle : Zero (TwistedOneCocycle χ m i) :=
  ⟨⟨0, (TwistedCocycleSubmodule χ m i).zero_mem⟩⟩

/-- Scoped addition instance on `TwistedOneCocycle χ m i`. -/
scoped instance instAddTwistedOneCocycle : Add (TwistedOneCocycle χ m i) :=
  ⟨fun c₁ c₂ => ⟨c₁.toFun + c₂.toFun, (TwistedCocycleSubmodule χ m i).add_mem c₁.2 c₂.2⟩⟩

/-- Scoped negation instance on `TwistedOneCocycle χ m i`. -/
scoped instance instNegTwistedOneCocycle : Neg (TwistedOneCocycle χ m i) :=
  ⟨fun c => ⟨-c.toFun, (TwistedCocycleSubmodule χ m i).neg_mem c.2⟩⟩

/-- Scoped subtraction instance on `TwistedOneCocycle χ m i`. -/
scoped instance instSubTwistedOneCocycle : Sub (TwistedOneCocycle χ m i) :=
  ⟨fun c₁ c₂ => ⟨c₁.toFun - c₂.toFun, (TwistedCocycleSubmodule χ m i).sub_mem c₁.2 c₂.2⟩⟩

/-- Scoped `ℕ`-action on `TwistedOneCocycle χ m i`. -/
scoped instance instNSMulTwistedOneCocycle : SMul ℕ (TwistedOneCocycle χ m i) :=
  ⟨fun n c => ⟨n • c.toFun, fun g h => by
    simp only [Pi.smul_apply, c.2 g h, nsmul_eq_mul, tateAct]
    ring⟩⟩

/-- Scoped `ℤ`-action on `TwistedOneCocycle χ m i`. -/
scoped instance instZSMulTwistedOneCocycle : SMul ℤ (TwistedOneCocycle χ m i) :=
  ⟨fun n c => ⟨n • c.toFun, fun g h => by
    simp only [Pi.smul_apply, c.2 g h, zsmul_eq_mul, tateAct]
    ring⟩⟩

/-- Scoped `ZMod (p ^ m)`-scalar multiplication on `TwistedOneCocycle χ m i`. -/
scoped instance instSMulTwistedOneCocycle : SMul (ZMod (p ^ m)) (TwistedOneCocycle χ m i) :=
  ⟨fun r c => ⟨r • c.toFun, (TwistedCocycleSubmodule χ m i).smul_mem r c.2⟩⟩

/-- Scoped additive commutative group structure on `TwistedOneCocycle χ m i`. -/
scoped instance instAddCommGroupTwistedOneCocycle : AddCommGroup (TwistedOneCocycle χ m i) :=
  (show Function.Injective (toFun (χ := χ) (m := m) (i := i)) from
    fun _ _ h => ext (congrFun h)).addCommGroup
    toFun rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Scoped `ZMod (p ^ m)`-module structure on `TwistedOneCocycle χ m i`. -/
scoped instance instModuleTwistedOneCocycle : Module (ZMod (p ^ m)) (TwistedOneCocycle χ m i) :=
  (show Function.Injective (toFun (χ := χ) (m := m) (i := i)) from
    fun _ _ h => ext (congrFun h)).module (ZMod (p ^ m))
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ => rfl } (fun _ _ => rfl)

/-- Every twisted `1`-cocycle vanishes at `1 : G`. -/
@[scoped simp] theorem map_one (c : TwistedOneCocycle χ m i) : c.toFun 1 = 0 := by
  have h := c.map_mul' 1 1
  rw [mul_one, tateAct_one] at h
  exact left_eq_add.mp h

/-- Value of a twisted `1`-cocycle at `g⁻¹`. -/
theorem map_inv (c : TwistedOneCocycle χ m i) (g : G) :
    c.toFun g⁻¹ = -tateAct χ m i g⁻¹ (c.toFun g) := by
  have h := c.map_mul' g⁻¹ g
  rw [inv_mul_cancel, c.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Principal `1`-coboundary `g ↦ tateAct χ m i g a - a` as a bundled `TwistedOneCocycle`. -/
def coboundary (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (a : ZMod (p ^ m)) :
    TwistedOneCocycle χ m i where
  toFun g := tateAct χ m i g a - a
  map_mul' g h := by
    rw [tateAct_sub, tateAct_mul]
    abel

/-- Evaluating `TwistedOneCocycle.coboundary` at `g`. -/
@[scoped simp] theorem coboundary_toFun (χ : CyclotomicTowerCharacter G p) (m i : ℕ)
    (a : ZMod (p ^ m)) (g : G) :
    (coboundary χ m i a).toFun g = tateAct χ m i g a - a := rfl

/-- Pullback of a bundled `1`-cocycle along a group homomorphism `φ : H →* G`. -/
def comap (φ : H →* G) (c : TwistedOneCocycle χ m i) :
    TwistedOneCocycle (χ.comap φ) m i where
  toFun h := c.toFun (φ h)
  map_mul' h₁ h₂ := by rw [map_mul, c.map_mul', tateAct_comap]

end TwistedOneCocycle

open scoped TwistedOneCocycle

/-- Canonical `ZMod (p ^ m)`-linear equivalence between `TwistedOneCocycle` and `Z^1`. -/
def twistedOneCocycleLinearEquiv (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    TwistedOneCocycle χ m i ≃ₗ[ZMod (p ^ m)] TwistedCocycleSubmodule χ m i where
  toFun := TwistedOneCocycle.toCocycleSubmodule
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := TwistedOneCocycle.ext fun _ => rfl
  right_inv _ := Subtype.ext rfl

/-- The `ZMod (p ^ m)`-linear principal coboundary map `a ↦ (g ↦ tateAct χ m i g a - a)`. -/
def principalCoboundaryMap (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    ZMod (p ^ m) →ₗ[ZMod (p ^ m)] (G → ZMod (p ^ m)) where
  toFun a g := tateAct χ m i g a - a
  map_add' a b := by
    funext g
    simp only [Pi.add_apply, tateAct_add]
    ring
  map_smul' r a := by
    funext g
    simp only [RingHom.id_apply, Pi.smul_apply, tateAct_smul, smul_sub]

/-- Pointwise evaluation of `principalCoboundaryMap`. -/
@[scoped simp] theorem principalCoboundaryMap_apply (χ : CyclotomicTowerCharacter G p) (m i : ℕ)
    (a : ZMod (p ^ m)) (g : G) :
    principalCoboundaryMap χ m i a g = tateAct χ m i g a - a := rfl

/-- The kernel of `principalCoboundaryMap` equals `TateH0Submodule χ m i`. -/
theorem ker_principalCoboundaryMap (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    LinearMap.ker (principalCoboundaryMap χ m i) = TateH0Submodule χ m i := by
  ext a
  simp only [LinearMap.mem_ker, funext_iff, principalCoboundaryMap_apply, Pi.zero_apply,
    sub_eq_zero, mem_tateH0Submodule]

/-- Submodule $B^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ of principal $1$-coboundaries. -/
def TwistedCoboundarySubmodule (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    Submodule (ZMod (p ^ m)) (G → ZMod (p ^ m)) :=
  LinearMap.range (principalCoboundaryMap χ m i)

/-- Membership in `TwistedCoboundarySubmodule χ m i`. -/
theorem mem_twistedCoboundarySubmodule {χ : CyclotomicTowerCharacter G p} {m i : ℕ}
    {f : G → ZMod (p ^ m)} :
    f ∈ TwistedCoboundarySubmodule χ m i ↔
      ∃ a : ZMod (p ^ m), ∀ g : G, tateAct χ m i g a - a = f g := by
  simp only [TwistedCoboundarySubmodule, LinearMap.mem_range, funext_iff,
    principalCoboundaryMap_apply]

/-- Every principal `1`-coboundary satisfies the crossed-homomorphism `1`-cocycle identity. -/
theorem coboundary_le_cocycle (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    TwistedCoboundarySubmodule χ m i ≤ TwistedCocycleSubmodule χ m i := by
  intro f hf g h
  rcases mem_twistedCoboundarySubmodule.mp hf with ⟨a, ha⟩
  rw [← ha (g * h), ← ha g, ← ha h, tateAct_sub, tateAct_mul]
  abel

/-- Principal `1`-coboundaries as a submodule of `TwistedCocycleSubmodule χ m i`. -/
def TwistedCoboundaryInCocycle (χ : CyclotomicTowerCharacter G p) (m i : ℕ) :
    Submodule (ZMod (p ^ m)) (TwistedCocycleSubmodule χ m i) :=
  (TwistedCoboundarySubmodule χ m i).comap (TwistedCocycleSubmodule χ m i).subtype

/-- Membership in `TwistedCoboundaryInCocycle χ m i`. -/
theorem mem_twistedCoboundaryInCocycle {χ : CyclotomicTowerCharacter G p} {m i : ℕ}
    {f : TwistedCocycleSubmodule χ m i} :
    f ∈ TwistedCoboundaryInCocycle χ m i ↔
      ∃ a : ZMod (p ^ m), ∀ g : G, f.1 g = tateAct χ m i g a - a := by
  rw [TwistedCoboundaryInCocycle, Submodule.mem_comap, Submodule.coe_subtype,
    mem_twistedCoboundarySubmodule]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, fun g => (ha g).symm⟩, fun ⟨a, ha⟩ => ⟨a, fun g => (ha g).symm⟩⟩

/-- First mod-$p^m$ Tate-twisted group cohomology module $H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$. -/
abbrev ModPrimeTateH1 (χ : CyclotomicTowerCharacter G p) (m i : ℕ) : Type _ :=
  (TwistedCocycleSubmodule χ m i) ⧸ (TwistedCoboundaryInCocycle χ m i)

/-- Cohomology class `[c] ∈ ModPrimeTateH1 χ m i` of a bundled `TwistedOneCocycle`. -/
def TwistedOneCocycle.cohomologyClass {χ : CyclotomicTowerCharacter G p} {m i : ℕ}
    (c : TwistedOneCocycle χ m i) : ModPrimeTateH1 χ m i :=
  Submodule.Quotient.mk c.toCocycleSubmodule

/-- The cohomology class of a bundled `1`-cocycle vanishes iff it is a principal coboundary. -/
theorem TwistedOneCocycle.cohomologyClass_eq_zero_iff {χ : CyclotomicTowerCharacter G p}
    {m i : ℕ} (c : TwistedOneCocycle χ m i) :
    c.cohomologyClass = 0 ↔
      ∃ a : ZMod (p ^ m), ∀ g : G, c.toFun g = tateAct χ m i g a - a := by
  rw [TwistedOneCocycle.cohomologyClass, Submodule.Quotient.mk_eq_zero,
    mem_twistedCoboundaryInCocycle]
  rfl

/-- Contravariant restriction map on `H^0` along `φ : H →* G`. -/
def restrictH0 (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (φ : H →* G) :
    TateH0Submodule χ m i →ₗ[ZMod (p ^ m)] TateH0Submodule (χ.comap φ) m i where
  toFun x := ⟨x.1, fun h => x.2 (φ h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Contravariant restriction map on `TwistedCocycleSubmodule` along `φ : H →* G`. -/
def restrictCocycle (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (φ : H →* G) :
    TwistedCocycleSubmodule χ m i →ₗ[ZMod (p ^ m)]
      TwistedCocycleSubmodule (χ.comap φ) m i where
  toFun f := ⟨fun h => f.1 (φ h), fun h₁ h₂ => by
    change f.1 (φ (h₁ * h₂)) = f.1 (φ h₁) + tateAct (χ.comap φ) m i h₁ (f.1 (φ h₂))
    rw [map_mul, f.2 (φ h₁) (φ h₂), tateAct_comap]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Contravariant restriction map on `ModPrimeTateH1` along `φ : H →* G`. -/
def restrictH1 (χ : CyclotomicTowerCharacter G p) (m i : ℕ) (φ : H →* G) :
    ModPrimeTateH1 χ m i →ₗ[ZMod (p ^ m)] ModPrimeTateH1 (χ.comap φ) m i :=
  Submodule.mapQ (TwistedCoboundaryInCocycle χ m i)
    (TwistedCoboundaryInCocycle (χ.comap φ) m i) (restrictCocycle χ m i φ)
    (fun _ hf => by
      rw [Submodule.mem_comap, mem_twistedCoboundaryInCocycle]
      rcases mem_twistedCoboundaryInCocycle.mp hf with ⟨a, ha⟩
      exact ⟨a, fun h => ha (φ h)⟩)

end TateActionAndCohomology
open scoped TwistedOneCocycle

/-! ### Section 3: Level Reductions, Regular-Twist Vanishing, and Sah's Lemma -/

section ReductionAndRegularTwist

variable {G : Type*} [Group G] {p : ℕ}

/-- Canonical coefficient ring projection `ZMod (p ^ m') →+* ZMod (p ^ m)` for `m ≤ m'`. -/
def reduceCoeff (p : ℕ) {m m' : ℕ} (hle : m ≤ m') : ZMod (p ^ m') →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))

/-- Reflexivity of `reduceCoeff`. -/
@[scoped simp] theorem reduceCoeff_refl (p m : ℕ) (x : ZMod (p ^ m)) :
    reduceCoeff p (le_refl m) x = x := by simp [reduceCoeff, ZMod.castHom_self]

/-- Transitivity of `reduceCoeff` for `m₁ ≤ m₂ ≤ m₃`. -/
theorem reduceCoeff_trans (p : ℕ) {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (x : ZMod (p ^ m₃)) :
    reduceCoeff p h₁₂ (reduceCoeff p h₂₃ x) = reduceCoeff p (le_trans h₁₂ h₂₃) x :=
  congrArg (fun φ => φ x) (ZMod.castHom_comp (pow_dvd_pow p h₁₂) (pow_dvd_pow p h₂₃))

/-- `G`-equivariance of `reduceCoeff` with respect to `tateAct`. -/
theorem reduceCoeff_tateAct (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m m' : ℕ}
    (hle : m ≤ m') (g : G) (x : ZMod (p ^ m')) :
    reduceCoeff p hle (tateAct χ m' i g x) = tateAct χ m i g (reduceCoeff p hle x) := by
  simp only [tateAct, reduceCoeff, map_mul, χ.castHom_coe_charMod_pow hle i g]

/-- Semilinear reduction homomorphism on `H^0` for `m ≤ m'`. -/
def reduceH0 (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m m' : ℕ} (hle : m ≤ m') :
    TateH0Submodule χ m' i →ₛₗ[reduceCoeff p hle] TateH0Submodule χ m i where
  toFun x := ⟨reduceCoeff p hle x.1, fun g => by
    rw [← reduceCoeff_tateAct χ i hle g x.1, x.2 g]⟩
  map_add' x y := Subtype.ext (map_add (reduceCoeff p hle) x.1 y.1)
  map_smul' r x := Subtype.ext (map_mul (reduceCoeff p hle) r x.1)

/-- Reflexivity of `reduceH0`. -/
@[scoped simp] theorem reduceH0_refl (χ : CyclotomicTowerCharacter G p) (i m : ℕ)
    (x : TateH0Submodule χ m i) : reduceH0 χ i (le_refl m) x = x :=
  Subtype.ext (reduceCoeff_refl p m x.1)

/-- Transitivity of `reduceH0` across `m₁ ≤ m₂ ≤ m₃`. -/
theorem reduceH0_trans (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (x : TateH0Submodule χ m₃ i) :
    reduceH0 χ i h₁₂ (reduceH0 χ i h₂₃ x) = reduceH0 χ i (le_trans h₁₂ h₂₃) x :=
  Subtype.ext (reduceCoeff_trans p h₁₂ h₂₃ x.1)

/-- Level reduction of a bundled `TwistedOneCocycle` for `m ≤ m'`. -/
def TwistedOneCocycle.reduce {χ : CyclotomicTowerCharacter G p} {m m' i : ℕ}
    (hle : m ≤ m') (c : TwistedOneCocycle χ m' i) : TwistedOneCocycle χ m i where
  toFun g := reduceCoeff p hle (c.toFun g)
  map_mul' g h := by rw [c.map_mul' g h, map_add, reduceCoeff_tateAct]

/-- Semilinear reduction homomorphism on `TwistedCocycleSubmodule` for `m ≤ m'`. -/
def reduceCocycle (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m m' : ℕ} (hle : m ≤ m') :
    TwistedCocycleSubmodule χ m' i →ₛₗ[reduceCoeff p hle] TwistedCocycleSubmodule χ m i where
  toFun f := ⟨fun g => reduceCoeff p hle (f.1 g), fun g h => by
    change reduceCoeff p hle (f.1 (g * h)) =
      reduceCoeff p hle (f.1 g) + tateAct χ m i g (reduceCoeff p hle (f.1 h))
    rw [f.2 g h, map_add, reduceCoeff_tateAct]⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun g => map_add (reduceCoeff p hle) (f₁.1 g) (f₂.1 g))
  map_smul' r f := Subtype.ext (funext fun g => map_mul (reduceCoeff p hle) r (f.1 g))

/-- Pointwise evaluation of `reduceCocycle`. -/
theorem reduceCocycle_apply (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m m' : ℕ}
    (hle : m ≤ m') (f : TwistedCocycleSubmodule χ m' i) (g : G) :
    (reduceCocycle χ i hle f).1 g = reduceCoeff p hle (f.1 g) := rfl

/-- Reflexivity of `reduceCocycle`. -/
@[scoped simp] theorem reduceCocycle_refl (χ : CyclotomicTowerCharacter G p) (i m : ℕ)
    (f : TwistedCocycleSubmodule χ m i) : reduceCocycle χ i (le_refl m) f = f :=
  Subtype.ext (funext fun g => reduceCoeff_refl p m (f.1 g))

/-- Transitivity of `reduceCocycle` across `m₁ ≤ m₂ ≤ m₃`. -/
theorem reduceCocycle_trans (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (f : TwistedCocycleSubmodule χ m₃ i) :
    reduceCocycle χ i h₁₂ (reduceCocycle χ i h₂₃ f) =
      reduceCocycle χ i (le_trans h₁₂ h₂₃) f :=
  Subtype.ext (funext fun g => reduceCoeff_trans p h₁₂ h₂₃ (f.1 g))

/-- Semilinear level-reduction homomorphism on `ModPrimeTateH1` for `m ≤ m'`. -/
def reduceH1 (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m m' : ℕ} (hle : m ≤ m') :
    ModPrimeTateH1 χ m' i →ₛₗ[reduceCoeff p hle] ModPrimeTateH1 χ m i :=
  Submodule.mapQ (TwistedCoboundaryInCocycle χ m' i) (TwistedCoboundaryInCocycle χ m i)
    (reduceCocycle χ i hle) (fun _ hf => by
      rw [Submodule.mem_comap, mem_twistedCoboundaryInCocycle]
      rcases mem_twistedCoboundaryInCocycle.mp hf with ⟨a, ha⟩
      exact ⟨reduceCoeff p hle a, fun g => by
        rw [reduceCocycle_apply, ha g, map_sub, reduceCoeff_tateAct]⟩)

/-- Reflexivity of `reduceH1`. -/
@[scoped simp] theorem reduceH1_refl (χ : CyclotomicTowerCharacter G p) (i m : ℕ)
    (z : ModPrimeTateH1 χ m i) : reduceH1 χ i (le_refl m) z = z := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (reduceCocycle χ i (le_refl m) f) = Submodule.Quotient.mk f
  rw [reduceCocycle_refl]

/-- Transitivity of `reduceH1` across `m₁ ≤ m₂ ≤ m₃`. -/
theorem reduceH1_trans (χ : CyclotomicTowerCharacter G p) (i : ℕ) {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (z : ModPrimeTateH1 χ m₃ i) :
    reduceH1 χ i h₁₂ (reduceH1 χ i h₂₃ z) = reduceH1 χ i (le_trans h₁₂ h₂₃) z := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (reduceCocycle χ i h₁₂ (reduceCocycle χ i h₂₃ f)) =
    Submodule.Quotient.mk (reduceCocycle χ i (le_trans h₁₂ h₂₃) f)
  rw [reduceCocycle_trans]

/-- Every element in the kernel of `ZMod (p ^ m) →+* ZMod p` has `m`-th power zero. -/
theorem pow_eq_zero_of_castHom_prime_eq_zero {p m : ℕ} (hm : 1 ≤ m) {r : ZMod (p ^ m)}
    (hr : ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) r = 0) :
    r ^ m = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective r
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ z ^ m :=
    (Nat.cast_pow (α := ℤ) p m) ▸ pow_dvd_pow_of_dvd hr m
  rw [← Int.cast_pow]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ m) (p ^ m)).mpr hdvd

/-- Every element in the kernel of `ZMod (p ^ m) →+* ZMod p` (`m ≥ 1`) is nilpotent. -/
theorem isNilpotent_of_castHom_prime_eq_zero {p m : ℕ} (hm : 1 ≤ m) {r : ZMod (p ^ m)}
    (hr : ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) r = 0) :
    IsNilpotent r :=
  ⟨m, pow_eq_zero_of_castHom_prime_eq_zero hm hr⟩

/-- `x : ZMod (p ^ m)` (`m ≥ 1`) is a unit iff its mod-`p` reduction is a unit in `ZMod p`. -/
theorem isUnit_iff_isUnit_castHom_prime {p m : ℕ} (hm : 1 ≤ m) (x : ZMod (p ^ m)) :
    IsUnit (ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) x) ↔ IsUnit x := by
  let π := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
  constructor
  · intro hu
    obtain ⟨y, hy⟩ := ZMod.castHom_surjective (dvd_pow_self p (by omega : m ≠ 0))
      (↑(hu.unit⁻¹) : ZMod p)
    have hker : π (x * y - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hy]
      change (hu.unit : ZMod p) * (↑(hu.unit⁻¹) : ZMod p) - 1 = 0
      rw [Units.mul_inv, sub_self]
    have hnil := isNilpotent_of_castHom_prime_eq_zero hm hker
    have h1 : (1 : ZMod (p ^ m)) + (x * y - 1) = x * y := by ring
    exact isUnit_of_mul_isUnit_left (h1 ▸ hnil.isUnit_one_add)
  · exact RingHom.isUnit_map π

/-- Lifting Soulé's regular-twist unit condition from `ZMod p` to `ZMod (p ^ m)` for `m ≥ 1`. -/
theorem isUnit_charMod_pow_sub_one_of_charModOne (χ : CyclotomicTowerCharacter G p)
    {m i : ℕ} (hm : 1 ≤ m) {γ : G}
    (hγ : IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) :
    IsUnit (((χ.charMod m γ : ZMod (p ^ m)) ^ i) - 1) := by
  rw [← isUnit_iff_isUnit_castHom_prime hm, map_sub, map_one,
    χ.castHom_prime_coe_charMod_pow hm i γ]
  exact hγ

/-- Primitive Teichmüller generator criterion for `(χ.charModOne γ : ZMod p) ^ i - 1` to be unit. -/
theorem isUnit_charModOne_pow_sub_one_of_orderOf [Fact p.Prime]
    (χ : CyclotomicTowerCharacter G p) {i : ℕ} {γ : G}
    (hord : orderOf (χ.charModOne γ) = p - 1) (hi : ¬ (p - 1) ∣ i) :
    IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1) := by
  have hpow_ne : (χ.charModOne γ) ^ i ≠ 1 := fun hpow =>
    hi (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow)
  have hval_ne : ((χ.charModOne γ : ZMod p) ^ i) ≠ 1 := fun hv =>
    hpow_ne (Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hv))
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hval_ne)

/-- **Soulé's Regular-Twist $H^0$ Vanishing Theorem**: if `(χ.charModOne γ : ZMod p) ^ i - 1`
is a unit in `ZMod p` for some `γ : G`, then `TateH0Submodule χ m i = ⊥` for every `m ≥ 1`. -/
theorem tateH0Submodule_eq_bot_of_regularTwist (χ : CyclotomicTowerCharacter G p)
    {m i : ℕ} (hm : 1 ≤ m)
    (hreg : ∃ γ : G, IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) :
    TateH0Submodule χ m i = ⊥ := by
  rcases hreg with ⟨γ, hγ⟩
  have hu := isUnit_charMod_pow_sub_one_of_charModOne χ hm hγ
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot (R := ZMod (p ^ m))]
  have hfix : (((χ.charMod m γ : ZMod (p ^ m)) ^ i) - 1) * x = 0 := by
    rw [sub_mul, one_mul, ← tateAct, hx γ, sub_self]
  exact hu.mul_right_eq_zero.mp hfix

/-- Under Soulé's regular-twist hypothesis, `principalCoboundaryMap` is injective (`m ≥ 1`). -/
theorem principalCoboundaryMap_injective_of_regularTwist (χ : CyclotomicTowerCharacter G p)
    {m i : ℕ} (hm : 1 ≤ m)
    (hreg : ∃ γ : G, IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) :
    Function.Injective (principalCoboundaryMap χ m i) := by
  rw [← LinearMap.ker_eq_bot, ker_principalCoboundaryMap]
  exact tateH0Submodule_eq_bot_of_regularTwist χ hm hreg

/-- Under a regular element `γ`, evaluating coboundaries at `γ` uniquely recovers `a`. -/
theorem coboundary_unique_eval_of_regularTwist (χ : CyclotomicTowerCharacter G p)
    {m i : ℕ} (hm : 1 ≤ m) {γ : G}
    (hγ : IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) {a b : ZMod (p ^ m)}
    (heval : tateAct χ m i γ a - a = tateAct χ m i γ b - b) :
    a = b := by
  have hu := isUnit_charMod_pow_sub_one_of_charModOne χ hm hγ
  have hzero : (((χ.charMod m γ : ZMod (p ^ m)) ^ i) - 1) * (a - b) = 0 := by
    calc (((χ.charMod m γ : ZMod (p ^ m)) ^ i) - 1) * (a - b)
        = (tateAct χ m i γ a - a) - (tateAct χ m i γ b - b) := by
          simp only [tateAct]
          ring
      _ = 0 := sub_eq_zero.mpr heval
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hzero)

/-- **Sah's Cocycle Identity** for any central `γ ∈ Subgroup.center G` and `1`-cocycle `c`. -/
theorem sah_cocycle_identity (χ : CyclotomicTowerCharacter G p) (m i : ℕ)
    {γ : G} (hγc : γ ∈ Subgroup.center G) (c : TwistedOneCocycle χ m i) (g : G) :
    (((χ.charMod m γ : ZMod (p ^ m)) ^ i) - 1) * c.toFun g =
      (((χ.charMod m g : ZMod (p ^ m)) ^ i) - 1) * c.toFun γ := by
  have hexp : c.toFun (g * γ) = c.toFun (γ * g) :=
    congrArg c.toFun (Subgroup.mem_center_iff.mp hγc g)
  rw [c.map_mul' g γ, c.map_mul' γ g] at hexp
  simp only [tateAct] at hexp
  linear_combination -hexp

/-- **Sah's Unique Coboundary Trivialization** for central regular `γ ∈ Subgroup.center G`. -/
theorem existsUnique_coboundary_of_mem_center (χ : CyclotomicTowerCharacter G p)
    {m i : ℕ} (hm : 1 ≤ m) {γ : G} (hγc : γ ∈ Subgroup.center G)
    (hγ : IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) (c : TwistedOneCocycle χ m i) :
    ∃! a : ZMod (p ^ m), ∀ g : G, c.toFun g = tateAct χ m i g a - a := by
  let u : ZMod (p ^ m) := ((χ.charMod m γ : ZMod (p ^ m)) ^ i) - 1
  have hu : IsUnit u := isUnit_charMod_pow_sub_one_of_charModOne χ hm hγ
  let v : ZMod (p ^ m) := ↑(hu.unit⁻¹)
  have hu_inv : u * v = 1 := hu.mul_val_inv
  refine ⟨v * c.toFun γ, ?_, ?_⟩
  · intro g
    have hsah : u * c.toFun g = (((χ.charMod m g : ZMod (p ^ m)) ^ i) - 1) * c.toFun γ :=
      sah_cocycle_identity χ m i hγc c g
    have hmul : u * (tateAct χ m i g (v * c.toFun γ) - v * c.toFun γ) = u * c.toFun g := by
      calc u * (tateAct χ m i g (v * c.toFun γ) - v * c.toFun γ)
          = (u * v) * ((((χ.charMod m g : ZMod (p ^ m)) ^ i) - 1) * c.toFun γ) := by
            simp only [u, tateAct]
            ring
        _ = u * c.toFun g := by rw [hu_inv, one_mul, ← hsah]
    exact (hu.mul_right_inj.mp hmul).symm
  · intro b hb
    apply coboundary_unique_eval_of_regularTwist χ hm hγ
    rw [← hb γ]
    calc c.toFun γ = (u * v) * c.toFun γ := by rw [hu_inv, one_mul]
      _ = tateAct χ m i γ (v * c.toFun γ) - v * c.toFun γ := by
        simp only [u, tateAct]
        ring

/-- Under Sah's central regular-element hypothesis, `B^1 = Z^1`. -/
theorem coboundary_eq_cocycle_of_mem_center (χ : CyclotomicTowerCharacter G p)
    {m i : ℕ} (hm : 1 ≤ m) {γ : G} (hγc : γ ∈ Subgroup.center G)
    (hγ : IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) :
    TwistedCoboundarySubmodule χ m i = TwistedCocycleSubmodule χ m i := by
  apply le_antisymm (coboundary_le_cocycle χ m i)
  intro f hf
  obtain ⟨a, ha, -⟩ := existsUnique_coboundary_of_mem_center χ hm hγc hγ ⟨f, hf⟩
  exact mem_twistedCoboundarySubmodule.mpr ⟨a, fun g => (ha g).symm⟩

/-- **Sah's Vanishing Linear Equivalence (Soulé 1979, §II.1)** for central regular `γ`. -/
def sahVanishingLinearEquiv (χ : CyclotomicTowerCharacter G p)
    {m i : ℕ} (hm : 1 ≤ m) {γ : G} (hγc : γ ∈ Subgroup.center G)
    (hγ : IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) :
    ModPrimeTateH1 χ m i ≃ₗ[ZMod (p ^ m)] PUnit := by
  have : Subsingleton (ModPrimeTateH1 χ m i) := Subsingleton.intro fun x y => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq]
    obtain ⟨a, ha, -⟩ := existsUnique_coboundary_of_mem_center χ hm hγc hγ ⟨(f - g).1, (f - g).2⟩
    exact mem_twistedCoboundaryInCocycle.mpr ⟨a, ha⟩
  exact LinearEquiv.ofSubsingleton (ModPrimeTateH1 χ m i) PUnit

/-- **Sah's Abelian Vanishing Equivalence**: over an abelian group `A`, any regular element `γ`
trivializes `ModPrimeTateH1 χ m i ≃ₗ[ZMod (p ^ m)] PUnit` for every `m ≥ 1`. -/
def sahVanishingAbelianLinearEquiv {A : Type*} [CommGroup A]
    (χ : CyclotomicTowerCharacter A p) {m i : ℕ} (hm : 1 ≤ m) {γ : A}
    (hγ : IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) :
    ModPrimeTateH1 χ m i ≃ₗ[ZMod (p ^ m)] PUnit :=
  sahVanishingLinearEquiv χ hm (by simp [Subgroup.mem_center_iff, mul_comm]) hγ

end ReductionAndRegularTwist

/-! ### Section 4: Short Exact Coefficient Towers and the Six-Term Bockstein Sequence -/

section BocksteinSequence

variable {G : Type*} [Group G] {p : ℕ}

/-- Multiplication by `p ^ b` as `ZMod (p ^ a) →+ ZMod (p ^ (a + b))`. -/
def iotaCoeff (p a b : ℕ) : ZMod (p ^ a) →+ ZMod (p ^ (a + b)) :=
  ZMod.mulCastHom (p ^ b) (by rw [← pow_add])

/-- Canonical reduction `ZMod (p ^ (a + b)) →+* ZMod (p ^ b)` along `p ^ b ∣ p ^ (a + b)`. -/
def piCoeff (p a b : ℕ) : ZMod (p ^ (a + b)) →+* ZMod (p ^ b) :=
  reduceCoeff p (Nat.le_add_left b a)

/-- Injectivity of `iotaCoeff p a b` whenever `p ≠ 0`. -/
theorem iotaCoeff_injective {p : ℕ} (hp : p ≠ 0) (a b : ℕ) :
    Function.Injective (iotaCoeff p a b) :=
  ZMod.mulCastHom_injective (p ^ b) (by rw [← pow_add]) (pow_ne_zero b hp)

/-- Surjectivity of `piCoeff p a b`. -/
theorem piCoeff_surjective (p a b : ℕ) : Function.Surjective (piCoeff p a b) :=
  ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_add_left b a))

/-- Exactness of `ZMod (p ^ a) →[· p ^ b] ZMod (p ^ (a + b)) →[red] ZMod (p ^ b)`. -/
theorem exact_iotaCoeff_piCoeff (p a b : ℕ) :
    Function.Exact (iotaCoeff p a b) (piCoeff p a b) := by
  have hdvd : Dvd.intro_left (p ^ a) (by rw [← pow_add] : p ^ a * p ^ b = p ^ (a + b)) =
      pow_dvd_pow p (Nat.le_add_left b a) := Subsingleton.elim _ _
  simpa only [iotaCoeff, piCoeff, reduceCoeff, hdvd] using
    ZMod.exact_mulCastHom_castHom (p ^ b) (by rw [← pow_add] : p ^ a * p ^ b = p ^ (a + b))

/-- Composition `piCoeff p a b ∘ iotaCoeff p a b` is identically zero. -/
@[scoped simp] theorem piCoeff_iotaCoeff (p a b : ℕ) (x : ZMod (p ^ a)) :
    piCoeff p a b (iotaCoeff p a b x) = 0 :=
  (exact_iotaCoeff_piCoeff p a b (iotaCoeff p a b x)).mpr ⟨x, rfl⟩

/-- `G`-equivariance of multiplication by `p ^ b` (`iotaCoeff`) for Tate twists. -/
theorem iotaCoeff_tateAct (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) (g : G)
    (x : ZMod (p ^ a)) :
    iotaCoeff p a b (tateAct χ a i g x) = tateAct χ (a + b) i g (iotaCoeff p a b x) := by
  have hmul := ZMod.mulCastHom_castHom_mul (p ^ b)
    (by rw [← pow_add] : p ^ a * p ^ b = p ^ (a + b))
    ((χ.charMod (a + b) g : ZMod (p ^ (a + b))) ^ i) x
  have hdvd : Dvd.intro (p ^ b) (by rw [← pow_add] : p ^ a * p ^ b = p ^ (a + b)) =
      pow_dvd_pow p (Nat.le_add_right a b) := Subsingleton.elim _ _
  rw [hdvd, χ.castHom_coe_charMod_pow (Nat.le_add_right a b) i g] at hmul
  exact hmul

/-- Additive pushforward `H^0(G, (ZMod (p ^ a))(i)) →+ H^0(G, (ZMod (p ^ (a + b)))(i))`. -/
def pushforwardH0 (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) :
    TateH0Submodule χ a i →+ TateH0Submodule χ (a + b) i where
  toFun x := ⟨iotaCoeff p a b x.1, fun g => by
    rw [← iotaCoeff_tateAct χ i a b g x.1, x.2 g]⟩
  map_zero' := Subtype.ext (map_zero (iotaCoeff p a b))
  map_add' x y := Subtype.ext (map_add (iotaCoeff p a b) x.1 y.1)

/-- Additive pushforward on `TwistedCocycleSubmodule` induced by `iotaCoeff`. -/
def pushforwardCocycle (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) :
    TwistedCocycleSubmodule χ a i →+ TwistedCocycleSubmodule χ (a + b) i where
  toFun f := ⟨fun g => iotaCoeff p a b (f.1 g), fun g h => by
    change iotaCoeff p a b (f.1 (g * h)) =
      iotaCoeff p a b (f.1 g) + tateAct χ (a + b) i g (iotaCoeff p a b (f.1 h))
    rw [f.2 g h, map_add, iotaCoeff_tateAct]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (iotaCoeff p a b))
  map_add' f₁ f₂ := Subtype.ext (funext fun g => map_add (iotaCoeff p a b) (f₁.1 g) (f₂.1 g))

/-- Pointwise evaluation of `pushforwardCocycle`. -/
theorem pushforwardCocycle_apply (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (f : TwistedCocycleSubmodule χ a i) (g : G) :
    (pushforwardCocycle χ i a b f).1 g = iotaCoeff p a b (f.1 g) := rfl

/-- Additive pushforward `ModPrimeTateH1 χ a i →+ ModPrimeTateH1 χ (a + b) i`. -/
def pushforwardH1 (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) :
    ModPrimeTateH1 χ a i →+ ModPrimeTateH1 χ (a + b) i :=
  QuotientAddGroup.map (TwistedCoboundaryInCocycle χ a i).toAddSubgroup
    (TwistedCoboundaryInCocycle χ (a + b) i).toAddSubgroup (pushforwardCocycle χ i a b)
    (fun f hf => by
      change pushforwardCocycle χ i a b f ∈ TwistedCoboundaryInCocycle χ (a + b) i
      rw [mem_twistedCoboundaryInCocycle]
      rcases mem_twistedCoboundaryInCocycle.mp hf with ⟨z, hz⟩
      exact ⟨iotaCoeff p a b z, fun g => by
        rw [pushforwardCocycle_apply, hz g, map_sub, iotaCoeff_tateAct]⟩)

/-- Action of `pushforwardH1` on quotient classes. -/
@[scoped simp] theorem pushforwardH1_mk (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (f : TwistedCocycleSubmodule χ a i) :
    pushforwardH1 χ i a b (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (pushforwardCocycle χ i a b f) := rfl

/-- Existence of a fiber preimage along `iotaCoeff` for Bockstein lifts. -/
theorem bockstein_pullback_exists (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    {y : ZMod (p ^ (a + b))}
    (hy : ∀ g : G, tateAct χ b i g (piCoeff p a b y) = piCoeff p a b y) (g : G) :
    ∃ c : ZMod (p ^ a), iotaCoeff p a b c = tateAct χ (a + b) i g y - y := by
  apply (exact_iotaCoeff_piCoeff p a b (tateAct χ (a + b) i g y - y)).mp
  rw [map_sub, piCoeff, reduceCoeff_tateAct, ← piCoeff, hy g, sub_self]

/-- Auxiliary Bockstein `1`-cocycle produced from any lift `y : ZMod (p ^ (a + b))`. -/
noncomputable def bocksteinCocycleOfLift (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) {y : ZMod (p ^ (a + b))}
    (hy : ∀ g : G, tateAct χ b i g (piCoeff p a b y) = piCoeff p a b y) :
    TwistedCocycleSubmodule χ a i :=
  ⟨fun g => Classical.choose (bockstein_pullback_exists χ i a b hy g), fun g h => by
    apply iotaCoeff_injective hp a b
    rw [map_add, iotaCoeff_tateAct,
      Classical.choose_spec (bockstein_pullback_exists χ i a b hy (g * h)),
      Classical.choose_spec (bockstein_pullback_exists χ i a b hy g),
      Classical.choose_spec (bockstein_pullback_exists χ i a b hy h),
      tateAct_sub, tateAct_mul]
    abel⟩

/-- Defining relation `iotaCoeff p a b (c_y g) = tateAct g y - y` of `bocksteinCocycleOfLift`. -/
theorem iotaCoeff_bocksteinCocycleOfLift (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) {y : ZMod (p ^ (a + b))}
    (hy : ∀ g : G, tateAct χ b i g (piCoeff p a b y) = piCoeff p a b y) (g : G) :
    iotaCoeff p a b ((bocksteinCocycleOfLift χ i a b hp hy).1 g) =
      tateAct χ (a + b) i g y - y :=
  Classical.choose_spec (bockstein_pullback_exists χ i a b hy g)

/-- Two lifts `y₁, y₂` with the same `piCoeff` projection determine the same class in `H^1`. -/
theorem bocksteinCocycleOfLift_class_eq (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) {y₁ y₂ : ZMod (p ^ (a + b))}
    (hy₁ : ∀ g : G, tateAct χ b i g (piCoeff p a b y₁) = piCoeff p a b y₁)
    (hy₂ : ∀ g : G, tateAct χ b i g (piCoeff p a b y₂) = piCoeff p a b y₂)
    (hpi : piCoeff p a b y₁ = piCoeff p a b y₂) :
    (Submodule.Quotient.mk (bocksteinCocycleOfLift χ i a b hp hy₁) : ModPrimeTateH1 χ a i) =
      Submodule.Quotient.mk (bocksteinCocycleOfLift χ i a b hp hy₂) := by
  rw [Submodule.Quotient.eq, mem_twistedCoboundaryInCocycle]
  obtain ⟨z, hz⟩ := (exact_iotaCoeff_piCoeff p a b (y₁ - y₂)).mp
    (by rw [map_sub, hpi, sub_self])
  refine ⟨z, fun g => iotaCoeff_injective hp a b ?_⟩
  change iotaCoeff p a b ((bocksteinCocycleOfLift χ i a b hp hy₁).1 g -
    (bocksteinCocycleOfLift χ i a b hp hy₂).1 g) = iotaCoeff p a b (tateAct χ a i g z - z)
  rw [map_sub, map_sub, iotaCoeff_bocksteinCocycleOfLift, iotaCoeff_bocksteinCocycleOfLift,
    iotaCoeff_tateAct, hz, tateAct_sub]
  abel

/-- Underlying Bockstein function sending `x ∈ H^0(p^b)` to `[c_y] ∈ H^1(p^a)`. -/
noncomputable def bocksteinRawFun (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) (hp : p ≠ 0)
    (x : TateH0Submodule χ b i) : ModPrimeTateH1 χ a i :=
  let y := Classical.choose (piCoeff_surjective p a b x.1)
  Submodule.Quotient.mk (bocksteinCocycleOfLift χ i a b hp (y := y) fun g => by
    rw [Classical.choose_spec (piCoeff_surjective p a b x.1)]
    exact x.2 g)

private lemma bocksteinRawFun_eq_of_lift (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) (x : TateH0Submodule χ b i) {y : ZMod (p ^ (a + b))}
    (hpi : piCoeff p a b y = x.1) :
    bocksteinRawFun χ i a b hp x =
      Submodule.Quotient.mk (bocksteinCocycleOfLift χ i a b hp (y := y) fun g => by
        rw [hpi]
        exact x.2 g) := by
  apply bocksteinCocycleOfLift_class_eq
  rw [Classical.choose_spec (piCoeff_surjective p a b x.1), hpi]

/-- **Bockstein Connecting Homomorphism** $\beta_{a,b} : H^0(p^b) \to H^1(p^a)$ for `p ≠ 0`. -/
noncomputable def bocksteinH0ToH1 (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) (hp : p ≠ 0) :
    TateH0Submodule χ b i →+ ModPrimeTateH1 χ a i where
  toFun := bocksteinRawFun χ i a b hp
  map_zero' := by
    rw [bocksteinRawFun_eq_of_lift χ i a b hp 0 (y := 0) (map_zero _),
      Submodule.Quotient.mk_eq_zero, mem_twistedCoboundaryInCocycle]
    refine ⟨0, fun g => iotaCoeff_injective hp a b ?_⟩
    rw [iotaCoeff_bocksteinCocycleOfLift, tateAct_zero, sub_self, tateAct_zero, sub_self, map_zero]
  map_add' x₁ x₂ := by
    obtain ⟨y₁, hy₁⟩ := piCoeff_surjective p a b x₁.1
    obtain ⟨y₂, hy₂⟩ := piCoeff_surjective p a b x₂.1
    have hy₁₂ : piCoeff p a b (y₁ + y₂) = (x₁ + x₂).1 := by
      rw [map_add, hy₁, hy₂]
      rfl
    have hinv₁ : ∀ g : G, tateAct χ b i g (piCoeff p a b y₁) = piCoeff p a b y₁ := fun g => by
      rw [hy₁]
      exact x₁.2 g
    have hinv₂ : ∀ g : G, tateAct χ b i g (piCoeff p a b y₂) = piCoeff p a b y₂ := fun g => by
      rw [hy₂]
      exact x₂.2 g
    have hinv₁₂ : ∀ g : G, tateAct χ b i g (piCoeff p a b (y₁ + y₂)) =
        piCoeff p a b (y₁ + y₂) := fun g => by
      rw [hy₁₂]
      exact (x₁ + x₂).2 g
    rw [bocksteinRawFun_eq_of_lift χ i a b hp x₁ hy₁,
      bocksteinRawFun_eq_of_lift χ i a b hp x₂ hy₂,
      bocksteinRawFun_eq_of_lift χ i a b hp (x₁ + x₂) hy₁₂, ← Submodule.Quotient.mk_add]
    congr 1
    ext g
    apply iotaCoeff_injective hp a b
    change iotaCoeff p a b ((bocksteinCocycleOfLift χ i a b hp hinv₁₂).1 g) =
      iotaCoeff p a b ((bocksteinCocycleOfLift χ i a b hp hinv₁).1 g +
        (bocksteinCocycleOfLift χ i a b hp hinv₂).1 g)
    rw [(iotaCoeff p a b).map_add, iotaCoeff_bocksteinCocycleOfLift,
      iotaCoeff_bocksteinCocycleOfLift, iotaCoeff_bocksteinCocycleOfLift, tateAct_add]
    abel

/-- Characterization of `bocksteinH0ToH1` on any explicit lift `y` of `x`. -/
theorem bocksteinH0ToH1_eq_of_lift (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) (hp : p ≠ 0)
    (x : TateH0Submodule χ b i) {y : ZMod (p ^ (a + b))} (hpi : piCoeff p a b y = x.1) :
    bocksteinH0ToH1 χ i a b hp x =
      Submodule.Quotient.mk (bocksteinCocycleOfLift χ i a b hp (y := y) fun g => by
        rw [hpi]
        exact x.2 g) :=
  bocksteinRawFun_eq_of_lift χ i a b hp x hpi

/-- Six-term Bockstein exactness (Node 1): `pushforwardH0` is injective for `p ≠ 0`. -/
theorem pushforwardH0_injective (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) (hp : p ≠ 0) :
    Function.Injective (pushforwardH0 χ i a b) := fun _ _ h =>
  Subtype.ext (iotaCoeff_injective hp a b (congrArg Subtype.val h))

/-- Six-term Bockstein exactness (Node 2): exactness between `pushforwardH0` and `reduceH0`. -/
theorem exact_pushforwardH0_reduceH0 (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) :
    Function.Exact (pushforwardH0 χ i a b)
      (reduceH0 χ i (Nat.le_add_left b a)).toAddMonoidHom := by
  intro y
  constructor
  · intro hy
    obtain ⟨x₀, hx₀⟩ := (exact_iotaCoeff_piCoeff p a b y.1).mp (congrArg Subtype.val hy)
    refine ⟨⟨x₀, fun g => ?_⟩, Subtype.ext hx₀⟩
    apply iotaCoeff_injective hp a b
    rw [iotaCoeff_tateAct, hx₀, y.2 g]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (piCoeff_iotaCoeff p a b x.1)

/-- Six-term Bockstein exactness (Node 3): exactness between `reduceH0` and `bocksteinH0ToH1`. -/
theorem exact_reduceH0_bockstein (χ : CyclotomicTowerCharacter G p) (i a b : ℕ) (hp : p ≠ 0) :
    Function.Exact (reduceH0 χ i (Nat.le_add_left b a)).toAddMonoidHom
      (bocksteinH0ToH1 χ i a b hp) := by
  intro x
  constructor
  · intro hbx
    obtain ⟨y, hy⟩ := piCoeff_surjective p a b x.1
    have hy_inv : ∀ g : G, tateAct χ b i g (piCoeff p a b y) = piCoeff p a b y := fun g => by
      rw [hy]
      exact x.2 g
    rw [bocksteinH0ToH1_eq_of_lift χ i a b hp x hy, Submodule.Quotient.mk_eq_zero,
      mem_twistedCoboundaryInCocycle] at hbx
    rcases hbx with ⟨z, hz⟩
    have hw_mem : y - iotaCoeff p a b z ∈ TateH0Submodule χ (a + b) i := by
      intro g
      have hc := iotaCoeff_bocksteinCocycleOfLift χ i a b hp hy_inv g
      rw [hz g, map_sub, iotaCoeff_tateAct] at hc
      rw [tateAct_sub]
      linear_combination -hc
    refine ⟨⟨y - iotaCoeff p a b z, hw_mem⟩, Subtype.ext ?_⟩
    change piCoeff p a b (y - iotaCoeff p a b z) = x.1
    rw [map_sub, hy, piCoeff_iotaCoeff, sub_zero]
  · rintro ⟨w, rfl⟩
    let w' : TateH0Submodule χ b i := reduceH0 χ i (Nat.le_add_left b a) w
    change bocksteinH0ToH1 χ i a b hp w' = 0
    rw [bocksteinH0ToH1_eq_of_lift χ i a b hp w' (y := w.1) rfl,
      Submodule.Quotient.mk_eq_zero, mem_twistedCoboundaryInCocycle]
    refine ⟨0, fun g => iotaCoeff_injective hp a b ?_⟩
    rw [iotaCoeff_bocksteinCocycleOfLift, w.2 g, sub_self, tateAct_zero, sub_self, map_zero]

/-- Six-term Bockstein exactness (Node 4): exactness between `bocksteinH0ToH1` and
`pushforwardH1`. -/
theorem exact_bockstein_pushforwardH1 (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) :
    Function.Exact (bocksteinH0ToH1 χ i a b hp) (pushforwardH1 χ i a b) := by
  intro z
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · intro hz
    rw [pushforwardH1_mk, Submodule.Quotient.mk_eq_zero, mem_twistedCoboundaryInCocycle] at hz
    rcases hz with ⟨y, hy⟩
    have hy_inv : ∀ g : G, tateAct χ b i g (piCoeff p a b y) = piCoeff p a b y := fun g => by
      have happ := congrArg (piCoeff p a b) (hy g)
      rw [pushforwardCocycle_apply, piCoeff_iotaCoeff, map_sub, piCoeff,
        reduceCoeff_tateAct] at happ
      exact sub_eq_zero.mp happ.symm
    refine ⟨⟨piCoeff p a b y, hy_inv⟩, ?_⟩
    rw [bocksteinH0ToH1_eq_of_lift χ i a b hp ⟨piCoeff p a b y, hy_inv⟩ rfl]
    congr 1
    ext g
    apply iotaCoeff_injective hp a b
    rw [iotaCoeff_bocksteinCocycleOfLift, ← hy g, pushforwardCocycle_apply]
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := piCoeff_surjective p a b x.1
    rw [bocksteinH0ToH1_eq_of_lift χ i a b hp x hy] at hx
    rw [← hx, pushforwardH1_mk, Submodule.Quotient.mk_eq_zero, mem_twistedCoboundaryInCocycle]
    exact ⟨y, fun g => by rw [pushforwardCocycle_apply, iotaCoeff_bocksteinCocycleOfLift]⟩

/-- Six-term Bockstein exactness (Node 5): exactness between `pushforwardH1` and `reduceH1`. -/
theorem exact_pushforwardH1_reduceH1 (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) :
    Function.Exact (pushforwardH1 χ i a b)
      (reduceH1 χ i (Nat.le_add_left b a)).toAddMonoidHom := by
  intro w
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  constructor
  · intro hw
    change Submodule.Quotient.mk (reduceCocycle χ i (Nat.le_add_left b a) d) = 0 at hw
    rw [Submodule.Quotient.mk_eq_zero, mem_twistedCoboundaryInCocycle] at hw
    rcases hw with ⟨zbar, hzbar⟩
    obtain ⟨z, hz⟩ := piCoeff_surjective p a b zbar
    let d' : TwistedCocycleSubmodule χ (a + b) i :=
      d - (TwistedOneCocycle.coboundary χ (a + b) i z).toCocycleSubmodule
    have hd'_ker : ∀ g : G, ∃ c : ZMod (p ^ a), iotaCoeff p a b c = d'.1 g := fun g => by
      apply (exact_iotaCoeff_piCoeff p a b (d'.1 g)).mp
      change piCoeff p a b (d.1 g - (tateAct χ (a + b) i g z - z)) = 0
      rw [map_sub, map_sub, piCoeff, reduceCoeff_tateAct, ← piCoeff, hz]
      exact sub_eq_zero.mpr (hzbar g)
    let f : TwistedCocycleSubmodule χ a i :=
      ⟨fun g => Classical.choose (hd'_ker g), fun g h => by
        apply iotaCoeff_injective hp a b
        rw [map_add, iotaCoeff_tateAct, Classical.choose_spec (hd'_ker (g * h)),
          Classical.choose_spec (hd'_ker g), Classical.choose_spec (hd'_ker h)]
        exact d'.2 g h⟩
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    rw [pushforwardH1_mk, Submodule.Quotient.eq, mem_twistedCoboundaryInCocycle]
    refine ⟨-z, fun g => ?_⟩
    have hf_spec : iotaCoeff p a b (f.1 g) = d.1 g - (tateAct χ (a + b) i g z - z) :=
      Classical.choose_spec (hd'_ker g)
    change iotaCoeff p a b (f.1 g) - d.1 g = tateAct χ (a + b) i g (-z) - (-z)
    rw [hf_spec, tateAct_neg]
    abel
  · rintro ⟨u, hu⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [← hu, pushforwardH1_mk]
    change Submodule.Quotient.mk
      (reduceCocycle χ i (Nat.le_add_left b a) (pushforwardCocycle χ i a b f)) = 0
    rw [Submodule.Quotient.mk_eq_zero, mem_twistedCoboundaryInCocycle]
    refine ⟨0, fun g => ?_⟩
    rw [reduceCocycle_apply, pushforwardCocycle_apply, tateAct_zero, sub_self]
    exact piCoeff_iotaCoeff p a b (f.1 g)

/-- **Soulé's Regular-Twist $H^1$ Torsion-Submodule Injection** for `1 ≤ b` and `p ≠ 0`. -/
theorem pushforwardH1_injective_of_regularTwist (χ : CyclotomicTowerCharacter G p) (i a b : ℕ)
    (hp : p ≠ 0) (hb : 1 ≤ b)
    (hreg : ∃ γ : G, IsUnit (((χ.charModOne γ : ZMod p) ^ i) - 1)) :
    Function.Injective (pushforwardH1 χ i a b) := by
  have hbot : TateH0Submodule χ b i = ⊥ := tateH0Submodule_eq_bot_of_regularTwist χ hb hreg
  intro z₁ z₂ hz
  have hsub : pushforwardH1 χ i a b (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
  obtain ⟨x, hx⟩ := (exact_bockstein_pushforwardH1 χ i a b hp (z₁ - z₂)).mp hsub
  have hx0 : x = 0 := by
    ext
    have hmem : x.1 ∈ (⊥ : Submodule (ZMod (p ^ b)) (ZMod (p ^ b))) := hbot ▸ x.2
    rw [Submodule.mem_bot (R := ZMod (p ^ b))] at hmem
    exact hmem
  rw [hx0, map_zero] at hx
  exact sub_eq_zero.mp hx.symm

end BocksteinSequence

/-! ### Section 5: Concrete Ground Producers and Sharpness Counterexamples -/

section ProducersAndSharpness

variable {G : Type*} [Group G] {p : ℕ}

/-- Explicit order-`2` inversion unit `-1 ∈ (ZMod n)ˣ`. -/
def negOneUnit (n : ℕ) : (ZMod n)ˣ where
  val := -1
  inv := -1
  val_inv := by ring
  inv_val := by ring

private lemma negOneUnit_sq (n : ℕ) : (negOneUnit n) ^ 2 = 1 := by
  ext
  simp [negOneUnit, sq]

private lemma units_map_negOneUnit {n m : ℕ} (f : ZMod m →+* ZMod n) :
    Units.map f.toMonoidHom (negOneUnit m) = negOneUnit n := by
  ext
  simp [negOneUnit]

private lemma two_mul_inv_three_pow (m : ℕ) :
    (2 : ZMod (3 ^ m)) * (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m)) = 1 := by
  have heven : (3 ^ m + 1) % 2 = 0 := by
    induction m with
    | zero => rfl
    | succ _ _ => omega
  have hmul : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  calc (2 : ZMod (3 ^ m)) * (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m))
      = (((2 * ((3 ^ m + 1) / 2)) : ℕ) : ZMod (3 ^ m)) := by norm_cast
    _ = ((3 ^ m : ℕ) : ZMod (3 ^ m)) + 1 := by rw [hmul, Nat.cast_add, Nat.cast_one]
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

/-- Explicit `3`-adic generator unit `2 ∈ (ZMod (3 ^ m))ˣ` with inverse `(3 ^ m + 1) / 2`. -/
def twoUnitModThreePow (m : ℕ) : (ZMod (3 ^ m))ˣ where
  val := 2
  inv := (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m))
  val_inv := by exact two_mul_inv_three_pow m
  inv_val := by rw [mul_comm, two_mul_inv_three_pow]

private lemma units_map_twoUnitModThreePow {m m' : ℕ} (hle : m ≤ m') :
    Units.map (ZMod.castHom (pow_dvd_pow 3 hle) (ZMod (3 ^ m))).toMonoidHom
      (twoUnitModThreePow m') = twoUnitModThreePow m := by
  apply Units.ext
  change ZMod.castHom (pow_dvd_pow 3 hle) (ZMod (3 ^ m)) (2 : ZMod (3 ^ m')) = 2
  exact map_ofNat (ZMod.castHom (pow_dvd_pow 3 hle) (ZMod (3 ^ m))) 2

/-- Additive reduction `1`-cocycle `n ↦ (n : ZMod (p ^ m))` on `Multiplicative ℤ` in weight `0`. -/
def intAdditiveCocycle (p m : ℕ) :
    TwistedOneCocycle (CyclotomicTowerCharacter.trivial (Multiplicative ℤ) p) m 0 where
  toFun g := ((Multiplicative.toAdd (α := ℤ) g : ℤ) : ZMod (p ^ m))
  map_mul' _ _ := by simp

private lemma intAdditiveCocycle_class_ne_zero {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    (intAdditiveCocycle p m).cohomologyClass ≠ 0 := by
  intro hzero
  rcases (TwistedOneCocycle.cohomologyClass_eq_zero_iff _).mp hzero with ⟨a, ha⟩
  have h1 := ha (Multiplicative.ofAdd (1 : ℤ))
  simp only [intAdditiveCocycle, toAdd_ofAdd, Int.cast_one, tateAct_trivial_char, sub_self] at h1
  have : Nontrivial (ZMod (p ^ m)) :=
    ZMod.nontrivial_iff.mpr (by
      have hgt : 1 < p ^ m := Nat.one_lt_pow (by omega) hp
      omega)
  exact one_ne_zero h1

/-- Concrete Producer 1a: Trivial cyclotomic tower character on `Multiplicative ℤ` at `p = 3`. -/
def trivialCharModThree : CyclotomicTowerCharacter (Multiplicative ℤ) 3 :=
  CyclotomicTowerCharacter.trivial (Multiplicative ℤ) 3

/-- Concrete Producer 1b: Trivial cyclotomic tower character on `Multiplicative ℤ` at `p = 5`. -/
def trivialCharModFive : CyclotomicTowerCharacter (Multiplicative ℤ) 5 :=
  CyclotomicTowerCharacter.trivial (Multiplicative ℤ) 5

/-- Concrete `1`-Cocycle Producer 1a: Additive reduction on `Multiplicative ℤ` (`p = 3`). -/
def intAdditiveCocycleThree (m : ℕ) : TwistedOneCocycle trivialCharModThree m 0 :=
  intAdditiveCocycle 3 m

/-- Concrete `1`-Cocycle Producer 1b: Additive reduction on `Multiplicative ℤ` (`p = 5`). -/
def intAdditiveCocycleFive (m : ℕ) : TwistedOneCocycle trivialCharModFive m 0 :=
  intAdditiveCocycle 5 m

/-- For every `m ≥ 1`, `intAdditiveCocycleThree m` has non-zero cohomology class in `H^1`. -/
theorem intAdditiveCocycleThree_class_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (intAdditiveCocycleThree m).cohomologyClass ≠ 0 :=
  intAdditiveCocycle_class_ne_zero (by omega) hm

/-- For every `m ≥ 1`, `intAdditiveCocycleFive m` has non-zero cohomology class in `H^1`. -/
theorem intAdditiveCocycleFive_class_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (intAdditiveCocycleFive m).cohomologyClass ≠ 0 :=
  intAdditiveCocycle_class_ne_zero (by omega) hm

/-- Concrete Producer 2a: Sign tower character `g ↦ (-1) ^ g.val` on `Multiplicative (ZMod 2)`. -/
def signTowerCharacterZModTwo (p : ℕ) :
    CyclotomicTowerCharacter (Multiplicative (ZMod 2)) p where
  charMod m :=
    { toFun := fun g => (negOneUnit (p ^ m)) ^ (Multiplicative.toAdd (α := ZMod 2) g).val
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [toAdd_mul, ZMod.val_add]
        have hdiv := Nat.div_add_mod
          ((Multiplicative.toAdd (α := ZMod 2) g).val +
            (Multiplicative.toAdd (α := ZMod 2) h).val) 2
        conv_rhs => rw [← pow_add, ← hdiv, pow_add, pow_mul, negOneUnit_sq, one_pow, one_mul] }
  compat _ := MonoidHom.ext fun g => by
    simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_pow,
      units_map_negOneUnit]

/-- Concrete Producer 2b: Parity/sign tower character `n ↦ (-1) ^ n` on `Multiplicative ℤ`. -/
def signTowerCharacterInt (p : ℕ) : CyclotomicTowerCharacter (Multiplicative ℤ) p where
  charMod m :=
    { toFun := fun g => (negOneUnit (p ^ m)) ^ (Multiplicative.toAdd (α := ℤ) g)
      map_one' := by simp
      map_mul' := fun g h => by rw [toAdd_mul, zpow_add] }
  compat _ := MonoidHom.ext fun g => by
    simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_zpow,
      units_map_negOneUnit]

/-- Concrete Producer 2c: `3`-adic generator tower character `n ↦ 2 ^ n (mod 3 ^ m)`. -/
def twoPowerTowerCharacterThree : CyclotomicTowerCharacter (Multiplicative ℤ) 3 where
  charMod m :=
    { toFun := fun g => (twoUnitModThreePow m) ^ (Multiplicative.toAdd (α := ℤ) g)
      map_one' := by simp
      map_mul' := fun g h => by rw [toAdd_mul, zpow_add] }
  compat hle := MonoidHom.ext fun g => by
    simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_zpow,
      units_map_twoUnitModThreePow hle]

/-- Level-`k` dihedral reflection sign homomorphism (`r a ↦ 1`, `sr a ↦ -1`). -/
def dihedralSignHom (n k : ℕ) : DihedralGroup n →* (ZMod k)ˣ where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => negOneUnit k
  map_one' := rfl
  map_mul' x y := by
    cases x with
    | r a =>
      cases y with
      | r b => simp
      | sr b => simp
    | sr a =>
      cases y with
      | r b => simp
      | sr b =>
        apply Units.ext
        simp [negOneUnit]

@[scoped simp] private lemma dihedralSignHom_r (n k : ℕ) (a : ZMod n) :
    dihedralSignHom n k (DihedralGroup.r a) = 1 := rfl

@[scoped simp] private lemma dihedralSignHom_sr (n k : ℕ) (a : ZMod n) :
    dihedralSignHom n k (DihedralGroup.sr a) = negOneUnit k := rfl

/-- Concrete Producer 3a: Dihedral reflection sign tower character on `DihedralGroup n`. -/
def dihedralSignCharacter (n p : ℕ) : CyclotomicTowerCharacter (DihedralGroup n) p where
  charMod m := dihedralSignHom n (p ^ m)
  compat hle := MonoidHom.ext fun x => by
    cases x with
    | r a => simp
    | sr a =>
      simp only [MonoidHom.comp_apply, dihedralSignHom_sr]
      exact units_map_negOneUnit (ZMod.castHom (pow_dvd_pow p hle) _)

/-- Unified dihedral translation `1`-cocycle for any `p ^ m ∣ n` in regular weight `1`. -/
def dihedralTranslationCocycleAux {n p m : ℕ} (hdvd : p ^ m ∣ n) :
    TwistedOneCocycle (dihedralSignCharacter n p) m 1 where
  toFun
    | DihedralGroup.r a => ZMod.castHom hdvd (ZMod (p ^ m)) a
    | DihedralGroup.sr a => -(ZMod.castHom hdvd (ZMod (p ^ m)) a)
  map_mul' x y := by
    cases x with
    | r a =>
      cases y with
      | r b => simp [dihedralSignCharacter, tateAct, map_add]
      | sr b =>
        simp only [DihedralGroup.r_mul_sr, map_sub, dihedralSignCharacter, tateAct,
          dihedralSignHom_r, Units.val_one, one_pow, one_mul]
        ring
    | sr a =>
      cases y with
      | r b =>
        simp only [DihedralGroup.sr_mul_r, map_add, dihedralSignCharacter, tateAct,
          dihedralSignHom_sr, negOneUnit, pow_one]
        ring
      | sr b =>
        simp only [DihedralGroup.sr_mul_sr, map_sub, dihedralSignCharacter, tateAct,
          dihedralSignHom_sr, negOneUnit, pow_one]
        ring

/-- Concrete `1`-Cocycle Producer 3a: Translation `1`-cocycle on `DihedralGroup 0 = ℤ ⋊ C₂`. -/
def dihedralTranslationCocycle (p m : ℕ) :
    TwistedOneCocycle (dihedralSignCharacter 0 p) m 1 :=
  dihedralTranslationCocycleAux (dvd_zero (p ^ m))

/-- Concrete `1`-Cocycle Producer 3b: Translation `1`-cocycle on `DihedralGroup 3 ≅ S₃`. -/
def s3TranslationCocycleModThree :
    TwistedOneCocycle (dihedralSignCharacter 3 3) 1 1 :=
  dihedralTranslationCocycleAux (by decide : 3 ^ 1 ∣ 3)

/-- **Sharpness I (Universal Fermat Critical-Weight Theorem)**: whenever `(p - 1) ∣ i` for a
prime `p`, `TateH0Submodule χ 1 i = ⊤`. -/
theorem tateH0Submodule_mod_prime_eq_top_of_dvd_pred [Fact p.Prime]
    (χ : CyclotomicTowerCharacter G p) {i : ℕ} (hi : (p - 1) ∣ i) :
    TateH0Submodule χ 1 i = ⊤ := by
  rcases hi with ⟨k, rfl⟩
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hunit_pow : ∀ g : G, (χ.charMod 1 g) ^ (p - 1) = 1 := by
    intro g
    let u : (ZMod p)ˣ := Units.map e.toRingHom.toMonoidHom (χ.charMod 1 g)
    have hu_val : (u ^ (p - 1) : ZMod p) = (1 : ZMod p) :=
      congrArg Units.val (ZMod.units_pow_card_sub_one_eq_one p u)
    apply Units.ext
    apply e.injective
    simpa only [u, Units.val_pow_eq_pow_val, Units.coe_map, RingEquiv.toRingHom_eq_coe,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_coe, map_pow, map_one,
      Units.val_one] using hu_val
  ext x
  simp only [mem_tateH0Submodule, Submodule.mem_top, iff_true]
  intro g
  rw [tateAct, ← Units.val_pow_eq_pow_val, pow_mul, hunit_pow g, one_pow, Units.val_one, one_mul]

/-- At the Fermat critical weight `i = p - 1`, `TateH0Submodule χ 1 (p - 1) ≠ ⊥`. -/
theorem tateH0Submodule_mod_prime_ne_bot [Fact p.Prime]
    (χ : CyclotomicTowerCharacter G p) :
    TateH0Submodule χ 1 (p - 1) ≠ ⊥ := by
  rw [tateH0Submodule_mod_prime_eq_top_of_dvd_pred χ dvd_rfl]
  have hp1 : 1 < p ^ 1 := (pow_one p).symm ▸ (Fact.out : p.Prime).one_lt
  have : Nontrivial (ZMod (p ^ 1)) := ZMod.nontrivial_iff.mpr (by omega)
  exact top_ne_bot

/-- Concrete Prime-`3` Tower Sharpness on `signTowerCharacterZModTwo 3` (`i = 2` vs `i = 1`). -/
theorem sharpness_signZModTwo_weight_two_mod_three {m : ℕ} (hm : 1 ≤ m) :
    TateH0Submodule (signTowerCharacterZModTwo 3) m 2 ≠ ⊥ ∧
      TateH0Submodule (signTowerCharacterZModTwo 3) m 1 = ⊥ := by
  constructor
  · have htop : TateH0Submodule (signTowerCharacterZModTwo 3) m 2 = ⊤ := by
      ext x
      simp only [mem_tateH0Submodule, Submodule.mem_top, iff_true]
      intro g
      simp only [tateAct, signTowerCharacterZModTwo, MonoidHom.coe_mk, OneHom.coe_mk,
        ← Units.val_pow_eq_pow_val]
      rw [pow_right_comm, negOneUnit_sq, one_pow, Units.val_one, one_mul]
    rw [htop]
    have : Nontrivial (ZMod (3 ^ m)) :=
      ZMod.nontrivial_iff.mpr (by
        have hgt : 1 < 3 ^ m := Nat.one_lt_pow (by omega) (by omega)
        omega)
    exact top_ne_bot
  · apply tateH0Submodule_eq_bot_of_regularTwist _ hm
    refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
    have hval : ((signTowerCharacterZModTwo 3).charModOne
        (Multiplicative.ofAdd (1 : ZMod 2)) : ZMod 3) ^ 1 - 1 = (1 : ZMod 3) := by decide
    rw [hval]
    exact isUnit_one

private lemma one_mod_three_pow_one_ne_zero : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide

/-- Generator `1 ∈ H^0(ℤ, (ZMod 3)(2))` for `twoPowerTowerCharacterThree` at Fermat weight `2`. -/
def oneInvariantThreeWeightTwo : TateH0Submodule twoPowerTowerCharacterThree 1 2 :=
  ⟨1, by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have htop := tateH0Submodule_mod_prime_eq_top_of_dvd_pred twoPowerTowerCharacterThree
      (i := 2) (by decide)
    have hmem : (1 : ZMod (3 ^ 1)) ∈ TateH0Submodule twoPowerTowerCharacterThree 1 2 := by
      rw [htop]
      trivial
    exact hmem⟩

/-- **Sharpness I (Bockstein Non-Vanishing & Non-Injective `pushforwardH1` at `i = p - 1`)**:
for `twoPowerTowerCharacterThree` at `i = 2 = 3 - 1`, `H^0` mod `3` is non-zero, `β_{1,1}(1) ≠ 0`,
and `pushforwardH1 : H^1(ℤ, (ZMod 3)(2)) →+ H^1(ℤ, (ZMod 9)(2))` is not injective. -/
theorem sharpness_twoPowerThree_bockstein_and_h1_noninjective :
    TateH0Submodule twoPowerTowerCharacterThree 1 2 ≠ ⊥ ∧
      bocksteinH0ToH1 twoPowerTowerCharacterThree 2 1 1 (by decide)
        oneInvariantThreeWeightTwo ≠ 0 ∧
      ¬ Function.Injective (pushforwardH1 twoPowerTowerCharacterThree 2 1 1) := by
  let χ := twoPowerTowerCharacterThree
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne_bot : TateH0Submodule χ 1 2 ≠ ⊥ := tateH0Submodule_mod_prime_ne_bot χ
  have hred_zero : ∀ y : TateH0Submodule χ 2 2,
      reduceH0 χ 2 (Nat.le_add_left 1 1) y = 0 := by
    intro y
    ext
    have hfix := y.2 (Multiplicative.ofAdd (1 : ℤ))
    have htwo : ((χ.charMod 2 (Multiplicative.ofAdd (1 : ℤ)) : ZMod (3 ^ 2)) ^ 2) = 4 := by
      change (((twoUnitModThreePow 2) ^ (1 : ℤ) : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2)) ^ 2 = 4
      rw [zpow_one]
      decide
    have hmul3 : ((3 ^ 1 : ℕ) : ZMod (3 ^ 2)) * y.1 = 0 := by
      calc ((3 ^ 1 : ℕ) : ZMod (3 ^ 2)) * y.1
          = (4 : ZMod (3 ^ 2)) * y.1 - y.1 := by ring
        _ = tateAct χ 2 2 (Multiplicative.ofAdd (1 : ℤ)) y.1 - y.1 := by rw [tateAct, htwo]
        _ = 0 := sub_eq_zero.mpr hfix
    have hk := (ZMod.natCast_mul_eq_zero_iff (3 ^ 1) (by decide : 3 ^ 1 * 3 ^ 1 = 3 ^ 2)
      (by decide : 3 ^ 1 ≠ 0) y.1).mp hmul3
    have hdvd : Dvd.intro_left (3 ^ 1) (by decide : 3 ^ 1 * 3 ^ 1 = 3 ^ 2) =
        pow_dvd_pow 3 (Nat.le_add_left 1 1) := Subsingleton.elim _ _
    rw [hdvd] at hk
    exact hk
  have hbock_ne : bocksteinH0ToH1 χ 2 1 1 (by decide) oneInvariantThreeWeightTwo ≠ 0 := by
    intro hb0
    obtain ⟨y, hy⟩ := (exact_reduceH0_bockstein χ 2 1 1 (by decide)
      oneInvariantThreeWeightTwo).mp hb0
    change reduceH0 χ 2 (Nat.le_add_left 1 1) y = oneInvariantThreeWeightTwo at hy
    rw [hred_zero y] at hy
    exact one_mod_three_pow_one_ne_zero (congrArg Subtype.val hy).symm
  have hnot_inj : ¬ Function.Injective (pushforwardH1 χ 2 1 1) := by
    intro hinj
    have hpush0 : pushforwardH1 χ 2 1 1
        (bocksteinH0ToH1 χ 2 1 1 (by decide) oneInvariantThreeWeightTwo) =
        pushforwardH1 χ 2 1 1 0 := by
      rw [map_zero]
      exact (exact_bockstein_pushforwardH1 χ 2 1 1 (by decide) _).mpr
        ⟨oneInvariantThreeWeightTwo, rfl⟩
    exact hbock_ne (hinj hpush0)
  exact ⟨hne_bot, hbock_ne, hnot_inj⟩

private lemma sharpness_nonabelian_dihedral_step {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m)
    (hunit : IsUnit ((((dihedralSignCharacter 0 p).charModOne (DihedralGroup.sr 0) : ZMod p) ^ 1) -
      1)) :
    IsUnit ((((dihedralSignCharacter 0 p).charModOne (DihedralGroup.sr 0) : ZMod p) ^ 1) - 1) ∧
      TateH0Submodule (dihedralSignCharacter 0 p) m 1 = ⊥ ∧
      DihedralGroup.sr (0 : ZMod 0) ∉ Subgroup.center (DihedralGroup 0) ∧
      (dihedralTranslationCocycle p m).cohomologyClass ≠ 0 := by
  refine ⟨hunit, tateH0Submodule_eq_bot_of_regularTwist _ hm ⟨DihedralGroup.sr 0, hunit⟩, ?_, ?_⟩
  · intro hmem
    have hcomm := Subgroup.mem_center_iff.mp hmem (DihedralGroup.r 1)
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add,
      DihedralGroup.sr.injEq] at hcomm
    exact (by decide : (-1 : ZMod 0) ≠ 1) hcomm
  · intro hzero
    rcases (TwistedOneCocycle.cohomologyClass_eq_zero_iff _).mp hzero with ⟨a, ha⟩
    have hr1 := ha (DihedralGroup.r 1)
    simp only [dihedralTranslationCocycle, dihedralTranslationCocycleAux, map_one,
      dihedralSignCharacter, tateAct, dihedralSignHom_r, Units.val_one, one_pow, one_mul,
      sub_self] at hr1
    have : Nontrivial (ZMod (p ^ m)) :=
      ZMod.nontrivial_iff.mpr (by
        have hgt : 1 < p ^ m := Nat.one_lt_pow (by omega) hp
        omega)
    exact one_ne_zero hr1

/-- **Sharpness II (Non-Abelian Dihedral Tower at `p = 3`)**: on `DihedralGroup 0 = ℤ ⋊ C₂` in
weight `1`, `H^0 = 0` for all `m ≥ 1`, `sr 0 ∉ center`, and `H^1 ≠ 0`. -/
theorem sharpness_nonabelian_dihedral_three {m : ℕ} (hm : 1 ≤ m) :
    IsUnit ((((dihedralSignCharacter 0 3).charModOne (DihedralGroup.sr 0) : ZMod 3) ^ 1) - 1) ∧
      TateH0Submodule (dihedralSignCharacter 0 3) m 1 = ⊥ ∧
      DihedralGroup.sr (0 : ZMod 0) ∉ Subgroup.center (DihedralGroup 0) ∧
      (dihedralTranslationCocycle 3 m).cohomologyClass ≠ 0 :=
  sharpness_nonabelian_dihedral_step (by omega) hm (by
    have hv : ((((dihedralSignCharacter 0 3).charModOne (DihedralGroup.sr 0) : ZMod 3) ^ 1) - 1) =
        (1 : ZMod 3) := by decide
    exact hv ▸ isUnit_one)

/-- **Sharpness II (Non-Abelian Dihedral Tower at `p = 5`)**: on `DihedralGroup 0 = ℤ ⋊ C₂` at
`p = 5` in weight `1`, `H^0 = 0` for all `m ≥ 1`, `sr 0 ∉ center`, and `H^1 ≠ 0`. -/
theorem sharpness_nonabelian_dihedral_five {m : ℕ} (hm : 1 ≤ m) :
    IsUnit ((((dihedralSignCharacter 0 5).charModOne (DihedralGroup.sr 0) : ZMod 5) ^ 1) - 1) ∧
      TateH0Submodule (dihedralSignCharacter 0 5) m 1 = ⊥ ∧
      DihedralGroup.sr (0 : ZMod 0) ∉ Subgroup.center (DihedralGroup 0) ∧
      (dihedralTranslationCocycle 5 m).cohomologyClass ≠ 0 :=
  sharpness_nonabelian_dihedral_step (by omega) hm (IsUnit.of_mul_eq_one (2 : ZMod 5) (by decide))

/-- **Sharpness II (Finite Symmetric Group `S₃ ≅ DihedralGroup 3` Counterexample)**: on
`DihedralGroup 3` at `p = 3, m = 1, i = 1`, `H^0 = 0`, `sr 0 ∉ center`, and `H^1 ≠ 0`. -/
theorem sharpness_nonabelian_s3_mod_three :
    IsUnit ((((dihedralSignCharacter 3 3).charModOne (DihedralGroup.sr 0) : ZMod 3) ^ 1) - 1) ∧
      TateH0Submodule (dihedralSignCharacter 3 3) 1 1 = ⊥ ∧
      DihedralGroup.sr (0 : ZMod 3) ∉ Subgroup.center (DihedralGroup 3) ∧
      s3TranslationCocycleModThree.cohomologyClass ≠ 0 := by
  have hunit : IsUnit ((((dihedralSignCharacter 3 3).charModOne (DihedralGroup.sr 0) : ZMod 3) ^
      1) - 1) := by
    have hv : ((((dihedralSignCharacter 3 3).charModOne (DihedralGroup.sr 0) : ZMod 3) ^ 1) - 1) =
        (1 : ZMod 3) := by decide
    exact hv ▸ isUnit_one
  refine ⟨hunit,
    tateH0Submodule_eq_bot_of_regularTwist _ (le_refl 1) ⟨DihedralGroup.sr 0, hunit⟩, ?_, ?_⟩
  · intro hmem
    have hcomm := Subgroup.mem_center_iff.mp hmem (DihedralGroup.r 1)
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add,
      DihedralGroup.sr.injEq] at hcomm
    exact (by decide : (-1 : ZMod 3) ≠ 1) hcomm
  · intro hzero
    rcases (TwistedOneCocycle.cohomologyClass_eq_zero_iff _).mp hzero with ⟨a, ha⟩
    have hr1 := ha (DihedralGroup.r 1)
    simp only [s3TranslationCocycleModThree, dihedralTranslationCocycleAux, map_one,
      dihedralSignCharacter, tateAct, dihedralSignHom_r, Units.val_one, one_pow, one_mul,
      sub_self] at hr1
    exact one_mod_three_pow_one_ne_zero hr1

end ProducersAndSharpness

end NumberTheory.AlgebraicKTheory.ModPrimeTate
