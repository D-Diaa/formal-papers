module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
# Kummer Connecting Homomorphisms, $p$-Adic Unit Towers, and the Determinant Chern Class
Kummer connecting homomorphisms on $S$-units, $p$-adic Kummer towers, the weight-$1$ determinant
Chern class $c_{1,1}$, restriction and Galois norm--corestriction transfer, mod-$3$/$5$ ground
towers, and sharpness counterexamples (C. Soulé, *Invent. Math.* **55** (1979), 251--295, and
W. G. Dwyer & E. M. Friedlander, *Trans. Amer. Math. Soc.* **292** (1985), 247--280).
-/
@[expose] public section
open scoped BigOperators Matrix
namespace NumberTheory.AlgebraicKTheory.KummerUnitClass
/-! ### Cyclotomic-twisted $1$-cocycles and mod-$p^m$ Kummer cohomology -/
/-- A $\chi$-twisted $1$-cocycle on a group $G$ with values in `ZMod (p ^ m)`. -/
@[scoped ext] structure TwistedCocycle (G : Type*) [Group G] (p m : ℕ)
    (χ : G →* (ZMod (p ^ m))ˣ) where
  /-- Underlying function `G → ZMod (p ^ m)`. -/
  toFun : G → ZMod (p ^ m)
  /-- Twisted $1$-cocycle law for multiplication in `G`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + (χ g : ZMod (p ^ m)) * toFun h
namespace TwistedCocycle
section CocycleAlgebra
variable {G : Type*} [Group G] {p m : ℕ} {χ : G →* (ZMod (p ^ m))ˣ}
/-- Evaluation coercion from `TwistedCocycle G p m χ` to `G → ZMod (p ^ m)`. -/
instance instCoeFun : CoeFun (TwistedCocycle G p m χ) (fun _ ↦ G → ZMod (p ^ m)) := ⟨toFun⟩
@[scoped simp] theorem map_mul (z : TwistedCocycle G p m χ) (g h : G) :
    z (g * h) = z g + (χ g : ZMod (p ^ m)) * z h := z.map_mul' g h
@[scoped simp] theorem map_one (z : TwistedCocycle G p m χ) : z 1 = 0 := by
  have h1 : z (1 * 1) = z 1 + (χ 1 : ZMod (p ^ m)) * z 1 := z.map_mul 1 1
  rw [mul_one, χ.map_one, Units.val_one, one_mul] at h1
  exact left_eq_add.mp h1
/-- Zero cocycle. -/
instance instZero : Zero (TwistedCocycle G p m χ) := ⟨⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩⟩
/-- Pointwise sum of cocycles. -/
instance instAdd : Add (TwistedCocycle G p m χ) :=
  ⟨fun z₁ z₂ ↦ ⟨fun g ↦ z₁ g + z₂ g, fun g h ↦ by
    linear_combination z₁.map_mul g h + z₂.map_mul g h⟩⟩
/-- Pointwise negation. -/
instance instNeg : Neg (TwistedCocycle G p m χ) :=
  ⟨fun z ↦ ⟨fun g ↦ -z g, fun g h ↦ by linear_combination -z.map_mul g h⟩⟩
/-- Pointwise difference. -/
instance instSub : Sub (TwistedCocycle G p m χ) :=
  ⟨fun z₁ z₂ ↦ ⟨fun g ↦ z₁ g - z₂ g, fun g h ↦ by
    linear_combination z₁.map_mul g h - z₂.map_mul g h⟩⟩
@[scoped simp] lemma zero_apply (g : G) : (0 : TwistedCocycle G p m χ) g = 0 := rfl
@[scoped simp]
lemma add_apply (z₁ z₂ : TwistedCocycle G p m χ) (g : G) : (z₁ + z₂) g = z₁ g + z₂ g := rfl
@[scoped simp]
lemma sub_apply (z₁ z₂ : TwistedCocycle G p m χ) (g : G) : (z₁ - z₂) g = z₁ g - z₂ g := rfl
/-- Pointwise additive commutative group structure on `TwistedCocycle G p m χ`. -/
instance instAddCommGroup : AddCommGroup (TwistedCocycle G p m χ) where
  add_assoc a b c := TwistedCocycle.ext (funext fun g ↦ add_assoc (a g) (b g) (c g))
  zero_add a := TwistedCocycle.ext (funext fun g ↦ zero_add (a g))
  add_zero a := TwistedCocycle.ext (funext fun g ↦ add_zero (a g))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := TwistedCocycle.ext (funext fun g ↦ neg_add_cancel (a g))
  sub_eq_add_neg a b := TwistedCocycle.ext (funext fun g ↦ sub_eq_add_neg (a g) (b g))
  add_comm a b := TwistedCocycle.ext (funext fun g ↦ add_comm (a g) (b g))
@[scoped simp]
lemma nsmul_apply (n : ℕ) (z : TwistedCocycle G p m χ) (g : G) : (n • z) g = n • z g := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, zero_apply]
  | succ k ih => rw [succ_nsmul, succ_nsmul, add_apply, ih]
end CocycleAlgebra
end TwistedCocycle
open scoped TwistedCocycle
section CoboundaryDefs
variable {G : Type*} [Group G] {p m : ℕ}
/-- Principal $\chi$-twisted $1$-coboundary `g ↦ ((χ g : ZMod (p ^ m)) - 1) * c`. -/
def coboundaryCocycle (χ : G →* (ZMod (p ^ m))ˣ) (c : ZMod (p ^ m)) : TwistedCocycle G p m χ :=
  ⟨fun g ↦ ((χ g : ZMod (p ^ m)) - 1) * c, fun g h ↦ by
    rw [map_mul, Units.val_mul]
    ring⟩
@[scoped simp] lemma coboundaryCocycle_apply (χ : G →* (ZMod (p ^ m))ˣ) (c : ZMod (p ^ m)) (g : G) :
    coboundaryCocycle χ c g = ((χ g : ZMod (p ^ m)) - 1) * c := rfl
/-- Additive homomorphism sending `c : ZMod (p ^ m)` to its principal $1$-coboundary. -/
def coboundaryHom (χ : G →* (ZMod (p ^ m))ˣ) : ZMod (p ^ m) →+ TwistedCocycle G p m χ :=
  ⟨⟨coboundaryCocycle χ, TwistedCocycle.ext (funext fun _ ↦ mul_zero _)⟩,
    fun a b ↦ TwistedCocycle.ext (funext fun g ↦ mul_add ((χ g : ZMod (p ^ m)) - 1) a b)⟩
@[scoped simp] lemma coboundaryHom_apply (χ : G →* (ZMod (p ^ m))ˣ) (c : ZMod (p ^ m)) :
    coboundaryHom χ c = coboundaryCocycle χ c := rfl
/-- Subgroup of principal $\chi$-twisted $1$-coboundaries inside `TwistedCocycle G p m χ`. -/
def coboundaryAddSubgroup (χ : G →* (ZMod (p ^ m))ˣ) : AddSubgroup (TwistedCocycle G p m χ) :=
  (coboundaryHom χ).range
end CoboundaryDefs
/-- First mod-$p^m$ Kummer cohomology group `H¹(G, (ℤ/p^mℤ)(χ))`. -/
abbrev KummerH1 (G : Type*) [Group G] (p m : ℕ) (χ : G →* (ZMod (p ^ m))ˣ) : Type _ :=
  TwistedCocycle G p m χ ⧸ coboundaryAddSubgroup χ
section KummerCohomology
variable {G : Type*} [Group G] {p m : ℕ}
/-- Canonical quotient homomorphism from twisted $1$-cocycles to `KummerH1 G p m χ`. -/
def toKummerH1 (χ : G →* (ZMod (p ^ m))ˣ) : TwistedCocycle G p m χ →+ KummerH1 G p m χ :=
  QuotientAddGroup.mk' (coboundaryAddSubgroup χ)
@[scoped simp] theorem toKummerH1_coboundaryCocycle (χ : G →* (ZMod (p ^ m))ˣ) (c : ZMod (p ^ m)) :
    toKummerH1 χ (coboundaryCocycle χ c) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨c, rfl⟩
theorem toKummerH1_eq_zero_iff (χ : G →* (ZMod (p ^ m))ˣ) (z : TwistedCocycle G p m χ) : toKummerH1
    χ z = 0 ↔ ∃ c : ZMod (p ^ m), coboundaryCocycle χ c = z := QuotientAddGroup.eq_zero_iff z
theorem toKummerH1_eq_iff (χ : G →* (ZMod (p ^ m))ˣ) (z₁ z₂ : TwistedCocycle G p m χ) :
    toKummerH1 χ z₁ = toKummerH1 χ z₂ ↔ ∃ c : ZMod (p ^ m), z₁ - z₂ = coboundaryCocycle χ c := by
  rw [← sub_eq_zero, ← map_sub, toKummerH1_eq_zero_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
@[scoped simp] theorem pow_nsmul_twistedCocycle_eq_zero {χ : G →* (ZMod (p ^ m))ˣ} (z :
    TwistedCocycle G p m χ) : (p ^ m) • z = 0 :=
  TwistedCocycle.ext (funext fun g ↦ by
    rw [TwistedCocycle.nsmul_apply, TwistedCocycle.zero_apply, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul])
@[scoped simp] theorem pow_nsmul_kummerH1_eq_zero {χ : G →* (ZMod (p ^ m))ˣ}
    (x : KummerH1 G p m χ) : (p ^ m) • x = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (p ^ m) • toKummerH1 χ z = 0
  rw [← map_nsmul, pow_nsmul_twistedCocycle_eq_zero, map_zero]
end KummerCohomology
/-- Concrete untwisted mod-$p^m$ identity $1$-cocycle on `Multiplicative (ZMod (p ^ m))`. -/
def homCocycle (p m : ℕ) : TwistedCocycle (Multiplicative (ZMod (p ^ m))) p m 1 :=
  ⟨fun g ↦ Multiplicative.toAdd g, fun _ _ ↦ by simp⟩
theorem homCocycle_ne_zero {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) : homCocycle p m ≠ 0 := fun h0 ↦ by
  have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow (Nat.ne_of_gt hm) hp⟩
  exact one_ne_zero (congrArg (fun z : TwistedCocycle _ _ _ _ ↦ z (Multiplicative.ofAdd 1)) h0)
/-- Concrete untwisted mod-$3^m$ identity $1$-cocycle on `Multiplicative (ZMod (3 ^ m))`. -/
def homCocycleModThree (m : ℕ) : TwistedCocycle (Multiplicative (ZMod (3 ^ m))) 3 m 1 :=
  homCocycle 3 m
/-- Concrete untwisted mod-$5^m$ identity $1$-cocycle on `Multiplicative (ZMod (5 ^ m))`. -/
def homCocycleModFive (m : ℕ) : TwistedCocycle (Multiplicative (ZMod (5 ^ m))) 5 m 1 :=
  homCocycle 5 m
theorem homCocycleModThree_ne_zero {m : ℕ} (hm : 1 ≤ m) : homCocycleModThree m ≠ 0 :=
  homCocycle_ne_zero (by decide) hm
theorem homCocycleModFive_ne_zero {m : ℕ} (hm : 1 ≤ m) : homCocycleModFive m ≠ 0 :=
  homCocycle_ne_zero (by decide) hm
/-! ### Galois Kummer root extensions and the exact connecting homomorphism -/
/-- Ambient Kummer root extension of level `p ^ m`. -/
structure AmbientKummerExtension (G U Ω : Type*) [Group G] [CommGroup U] [CommGroup Ω]
    [MulDistribMulAction G Ω] (p m : ℕ) where
  /-- Embedding of base units into the ambient $G$-module `Ω`. -/
  incl : U →* Ω
  /-- Injectivity of `incl`. -/
  incl_injective : Function.Injective incl
  /-- Every embedded base unit is fixed by `G` (`im incl ⊆ Ω^G`). -/
  smul_incl : ∀ (g : G) (u : U), g • incl u = incl u
  /-- Mod-$p^m$ cyclotomic character governing the $G$-action on $p^m$-th roots of unity. -/
  χ : G →* (ZMod (p ^ m))ˣ
  /-- Embedding of `Multiplicative (ZMod (p ^ m))` as $p^m$-th roots of unity in `Ω`. -/
  zetaHom : Multiplicative (ZMod (p ^ m)) →* Ω
  /-- Injectivity of `zetaHom`. -/
  zetaHom_injective : Function.Injective zetaHom
  /-- Cyclotomic $G$-equivariance `g • ζ^a = ζ^(χ(g) * a)`. -/
  smul_zetaHom : ∀ (g : G) (a : ZMod (p ^ m)),
    g • zetaHom (Multiplicative.ofAdd a) = zetaHom (Multiplicative.ofAdd ((χ g : ZMod (p ^ m)) * a))
  /-- Exactness at $\mu_{p^m}(\Omega)$: $p^m$-torsion of `Ω` equals the image of `zetaHom`. -/
  pow_eq_one_iff : ∀ w : Ω,
    w ^ (p ^ m) = 1 ↔ ∃ a : ZMod (p ^ m), zetaHom (Multiplicative.ofAdd a) = w
  /-- Chosen $p^m$-th root section `U → Ω`. -/
  rootChoice : U → Ω
  /-- Defining property `(rootChoice u) ^ (p ^ m) = incl u`. -/
  rootChoice_pow : ∀ u : U, (rootChoice u) ^ (p ^ m) = incl u
/-- Galois Kummer root extension augmenting `AmbientKummerExtension` with `Ω^G = Set.range incl`. -/
structure KummerRootExtension (G U Ω : Type*) [Group G] [CommGroup U] [CommGroup Ω]
    [MulDistribMulAction G Ω] (p m : ℕ) extends AmbientKummerExtension G U Ω p m where
  /-- Galois invariance (`Ω^G = im incl`): every $G$-fixed element lies in `Set.range incl`. -/
  mem_range_of_fixed : ∀ w : Ω, (∀ g : G, g • w = w) → w ∈ Set.range incl
private lemma mul_inv_mul_inv_comm {Ω : Type*} [CommGroup Ω] (a b c : Ω) :
    (b * a⁻¹) * (c * b⁻¹) = c * a⁻¹ := by rw [mul_comm (b * a⁻¹), mul_assoc, inv_mul_cancel_left]
private lemma eq_mul_of_eq_mul_inv {Ω : Type*} [CommGroup Ω] {x y z : Ω} (h : z = x * y⁻¹) :
    x = y * z := by rw [h, mul_comm y, inv_mul_cancel_right]
private lemma mul_mul_inv_mul_comm {Ω : Type*} [CommGroup Ω] (a b c d : Ω) :
    (a * b⁻¹) * (c * d⁻¹) = (a * c) * (b * d)⁻¹ := by rw [mul_inv, mul_mul_mul_comm]
private lemma mul_zeta_cancel_comm {Ω : Type*} [CommGroup Ω] (a b α : Ω) :
    (a * b⁻¹ * α) * a⁻¹ = α * b⁻¹ := by
  rw [mul_right_comm, mul_right_comm a, mul_inv_cancel, one_mul, mul_comm]
namespace AmbientKummerExtension
section KummerMap
variable {G U Ω : Type*} [Group G] [CommGroup U] [CommGroup Ω] [MulDistribMulAction G Ω]
variable {p m : ℕ} (K : AmbientKummerExtension G U Ω p m)
/-- Additive-exponent $p^m$-th root of unity `ζ^a` in `Ω` for `a : ZMod (p ^ m)`. -/
def zetaPow (a : ZMod (p ^ m)) : Ω := K.zetaHom (Multiplicative.ofAdd a)
@[scoped simp] lemma zetaPow_zero : K.zetaPow 0 = 1 := by rw [zetaPow, ofAdd_zero, map_one]
@[scoped simp]
lemma zetaPow_add (a b : ZMod (p ^ m)) : K.zetaPow (a + b) = K.zetaPow a * K.zetaPow b :=
  K.zetaHom.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
@[scoped simp] lemma zetaPow_neg (a : ZMod (p ^ m)) : K.zetaPow (-a) = (K.zetaPow a)⁻¹ :=
  K.zetaHom.map_inv (Multiplicative.ofAdd a)
lemma zetaPow_sub (a b : ZMod (p ^ m)) : K.zetaPow (a - b) = K.zetaPow a * (K.zetaPow b)⁻¹ := by
  rw [sub_eq_add_neg, zetaPow_add, zetaPow_neg]
lemma zetaPow_injective : Function.Injective K.zetaPow :=
  fun _ _ hab ↦ Multiplicative.ofAdd.injective (K.zetaHom_injective hab)
@[scoped simp] lemma smul_zetaPow (g : G) (a : ZMod (p ^ m)) :
    g • K.zetaPow a = K.zetaPow ((K.χ g : ZMod (p ^ m)) * a) := K.smul_zetaHom g a
@[scoped simp] lemma zetaPow_pow_card (a : ZMod (p ^ m)) : (K.zetaPow a) ^ (p ^ m) = 1 :=
  (K.pow_eq_one_iff (K.zetaPow a)).mpr ⟨a, rfl⟩
/-- Re-sectioned ambient Kummer root extension replacing `rootChoice` by `root'`. -/
abbrev withRootChoice (root' : U → Ω) (hroot' : ∀ u : U, (root' u) ^ (p ^ m) = K.incl u) :
    AmbientKummerExtension G U Ω p m :=
  ⟨K.incl, K.incl_injective, K.smul_incl, K.χ, K.zetaHom, K.zetaHom_injective, K.smul_zetaHom,
    K.pow_eq_one_iff, root', hroot'⟩
/-- Re-sectioned ambient Kummer root extension shifting `rootChoice u` by `K.zetaPow (c u)`. -/
abbrev shiftRoot (c : U → ZMod (p ^ m)) : AmbientKummerExtension G U Ω p m :=
  K.withRootChoice (fun u ↦ K.rootChoice u * K.zetaPow (c u)) (fun u ↦ by
    rw [mul_pow, K.rootChoice_pow, K.zetaPow_pow_card, mul_one])
theorem ratio_pow_eq_one (u : U) (g : G) :
    (g • K.rootChoice u * (K.rootChoice u)⁻¹) ^ (p ^ m) = 1 := by
  rw [mul_pow, inv_pow, ← smul_pow', K.rootChoice_pow, K.smul_incl, mul_inv_cancel]
theorem existsUnique_kummerCoeff (u : U) (g : G) :
    ∃! a : ZMod (p ^ m), K.zetaPow a = g • K.rootChoice u * (K.rootChoice u)⁻¹ := by
  obtain ⟨a, ha⟩ := (K.pow_eq_one_iff _).mp (K.ratio_pow_eq_one u g)
  exact ⟨a, ha, fun _ hb ↦ K.zetaPow_injective (hb.trans ha.symm)⟩
/-- Extracted Kummer coefficient `κ_α(u, g) : ZMod (p ^ m)`. -/
noncomputable def kummerCoeff (u : U) (g : G) : ZMod (p ^ m) :=
  Classical.choose (K.existsUnique_kummerCoeff u g).exists
@[scoped simp] theorem zetaPow_kummerCoeff (u : U) (g : G) : K.zetaPow (K.kummerCoeff u g) = g •
    K.rootChoice u * (K.rootChoice u)⁻¹ :=
  Classical.choose_spec (K.existsUnique_kummerCoeff u g).exists
lemma kummerCoeff_eq_iff (u : U) (g : G) (a : ZMod (p ^ m)) : K.kummerCoeff u g = a ↔ K.zetaPow a =
    g • K.rootChoice u * (K.rootChoice u)⁻¹ :=
  ⟨fun h ↦ h ▸ K.zetaPow_kummerCoeff u g,
    fun ha ↦ K.zetaPow_injective ((K.zetaPow_kummerCoeff u g).trans ha.symm)⟩
lemma smul_rootChoice_eq (u : U) (g : G) :
    g • K.rootChoice u = K.zetaPow (K.kummerCoeff u g) * K.rootChoice u := by
  rw [K.zetaPow_kummerCoeff, inv_mul_cancel_right]
theorem kummerCoeff_mul (u : U) (g h : G) :
    K.kummerCoeff u (g * h) = K.kummerCoeff u g + (K.χ g : ZMod (p ^ m)) * K.kummerCoeff u h := by
  apply K.zetaPow_injective
  rw [K.zetaPow_add, ← K.smul_zetaPow, K.zetaPow_kummerCoeff, K.zetaPow_kummerCoeff,
    K.zetaPow_kummerCoeff, smul_mul', smul_inv', ← mul_smul, mul_inv_mul_inv_comm]
/-- Mod-$p^m$ Kummer $1$-cocycle associated to `u : U` and `K.rootChoice`. -/
noncomputable def kummerCocycle (u : U) : TwistedCocycle G p m K.χ :=
  ⟨K.kummerCoeff u, K.kummerCoeff_mul u⟩
@[scoped simp]
lemma kummerCocycle_apply (u : U) (g : G) : K.kummerCocycle u g = K.kummerCoeff u g := rfl
lemma exists_zetaPow_of_pow_eq_incl {u : U} {β : Ω} (hβ : β ^ (p ^ m) = K.incl u) :
    ∃ c : ZMod (p ^ m), β = K.rootChoice u * K.zetaPow c := by
  have hrat : (β * (K.rootChoice u)⁻¹) ^ (p ^ m) = 1 := by
    rw [mul_pow, inv_pow, hβ, K.rootChoice_pow, mul_inv_cancel]
  obtain ⟨c, hc⟩ := (K.pow_eq_one_iff (β * (K.rootChoice u)⁻¹)).mp hrat
  exact ⟨c, eq_mul_of_eq_mul_inv hc⟩
theorem kummerCocycle_shiftRoot (c : U → ZMod (p ^ m)) (u : U) :
    (K.shiftRoot c).kummerCocycle u = K.kummerCocycle u + coboundaryCocycle K.χ (c u) := by
  ext g
  rw [kummerCocycle_apply, TwistedCocycle.add_apply, kummerCocycle_apply, coboundaryCocycle_apply,
    kummerCoeff_eq_iff]
  change K.zetaPow (K.kummerCoeff u g + ((K.χ g : ZMod (p ^ m)) - 1) * c u) =
    g • (K.rootChoice u * K.zetaPow (c u)) * (K.rootChoice u * K.zetaPow (c u))⁻¹
  have hexp : K.kummerCoeff u g + ((K.χ g : ZMod (p ^ m)) - 1) * c u =
      K.kummerCoeff u g + ((K.χ g : ZMod (p ^ m)) * c u - c u) := by ring
  rw [hexp, K.zetaPow_add, K.zetaPow_sub, K.zetaPow_kummerCoeff, ← K.smul_zetaPow, smul_mul',
    mul_mul_inv_mul_comm]
theorem kummerCocycle_withRootChoice_sub_mem_coboundary (root' : U → Ω)
    (hroot' : ∀ u : U, (root' u) ^ (p ^ m) = K.incl u) (u : U) :
    ∃ c : ZMod (p ^ m), (K.withRootChoice root' hroot').kummerCocycle u - K.kummerCocycle u =
        coboundaryCocycle K.χ c := by
  obtain ⟨c, hc⟩ := K.exists_zetaPow_of_pow_eq_incl (hroot' u)
  refine ⟨c, TwistedCocycle.ext (funext fun g ↦ ?_)⟩
  have heq : (K.withRootChoice root' hroot').kummerCoeff u g =
      (K.shiftRoot (fun _ ↦ c)).kummerCoeff u g := by
    apply K.zetaPow_injective
    change (K.withRootChoice root' hroot').zetaPow _ = (K.shiftRoot (fun _ ↦ c)).zetaPow _
    rw [zetaPow_kummerCoeff, zetaPow_kummerCoeff]
    dsimp only [withRootChoice, shiftRoot]
    rw [hc]
  have hshift :=
    congrArg (fun z : TwistedCocycle _ _ _ _ ↦ z g) (K.kummerCocycle_shiftRoot (fun _ ↦ c) u)
  simp only [kummerCocycle_apply, TwistedCocycle.add_apply, coboundaryCocycle_apply] at hshift
  rw [TwistedCocycle.sub_apply, kummerCocycle_apply, kummerCocycle_apply, heq, hshift,
    coboundaryCocycle_apply]
  ring
/-- Raw Kummer cohomology class of `u : U` in `KummerH1 G p m K.χ`. -/
noncomputable def kummerClassRaw (u : U) : KummerH1 G p m K.χ := toKummerH1 K.χ (K.kummerCocycle u)
theorem kummerClass_withRootChoice (root' : U → Ω) (hroot' : ∀ u : U, (root' u) ^ (p ^ m) = K.incl
    u) (u : U) : (K.withRootChoice root' hroot').kummerClassRaw u = K.kummerClassRaw u :=
  (toKummerH1_eq_iff K.χ _ _).mpr (K.kummerCocycle_withRootChoice_sub_mem_coboundary root' hroot' u)
lemma kummerClassRaw_eq_of_root {u : U} {β : Ω} (hβ : β ^ (p ^ m) = K.incl u)
    (z : TwistedCocycle G p m K.χ) (hz : ∀ g : G, g • β * β⁻¹ = K.zetaPow (z g)) :
    K.kummerClassRaw u = toKummerH1 K.χ z := by classical
  let root' : U → Ω := fun x ↦ if x = u then β else K.rootChoice x
  have hroot' : ∀ x : U, (root' x) ^ (p ^ m) = K.incl x := fun x ↦ by
    dsimp only [root']
    split_ifs with hxu
    · exact hxu ▸ hβ
    · exact K.rootChoice_pow x
  rw [← K.kummerClass_withRootChoice root' hroot' u, kummerClassRaw]
  refine congrArg _ (TwistedCocycle.ext (funext fun g ↦ ?_))
  rw [kummerCocycle_apply, kummerCoeff_eq_iff]
  change K.zetaPow (z g) = g • (if u = u then β else K.rootChoice u) *
    (if u = u then β else K.rootChoice u)⁻¹
  simp only [↓reduceIte, hz g]
lemma kummerClassRaw_one : K.kummerClassRaw 1 = 0 :=
  (K.kummerClassRaw_eq_of_root (by rw [one_pow, map_one]) 0 fun _ ↦ by simp).trans (map_zero _)
lemma kummerClassRaw_mul (u v : U) :
    K.kummerClassRaw (u * v) = K.kummerClassRaw u + K.kummerClassRaw v := by
  have huv : (K.rootChoice u * K.rootChoice v) ^ (p ^ m) = K.incl (u * v) := by
    rw [mul_pow, K.rootChoice_pow, K.rootChoice_pow, map_mul]
  refine (K.kummerClassRaw_eq_of_root huv (K.kummerCocycle u + K.kummerCocycle v) fun g ↦ ?_).trans
    (map_add (toKummerH1 K.χ) (K.kummerCocycle u) (K.kummerCocycle v))
  rw [TwistedCocycle.add_apply, K.zetaPow_add, kummerCocycle_apply, kummerCocycle_apply,
    K.zetaPow_kummerCoeff, K.zetaPow_kummerCoeff, smul_mul', mul_mul_inv_mul_comm]
/-- Additive Kummer connecting homomorphism `Additive U →+ KummerH1 G p m K.χ`. -/
noncomputable def kummerClass : Additive U →+ KummerH1 G p m K.χ :=
  ⟨⟨fun x ↦ K.kummerClassRaw (Additive.toMul x), K.kummerClassRaw_one⟩,
    fun u v ↦ K.kummerClassRaw_mul (Additive.toMul u) (Additive.toMul v)⟩
/-- Multiplicative Kummer connecting homomorphism `U →* Multiplicative (KummerH1 G p m K.χ)`. -/
noncomputable def mulKummerClass : U →* Multiplicative (KummerH1 G p m K.χ) where
  toFun u := Multiplicative.ofAdd (K.kummerClass (Additive.ofMul u))
  map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
  map_mul' u v := by rw [ofMul_mul, map_add, ofAdd_add]
@[scoped simp] lemma kummerClass_ofMul (u : U) :
    K.kummerClass (Additive.ofMul u) = toKummerH1 K.χ (K.kummerCocycle u) := rfl
lemma kummerClass_mul_ofMul (u v : U) : K.kummerClass (Additive.ofMul (u * v)) =
    K.kummerClass (Additive.ofMul u) + K.kummerClass (Additive.ofMul v) :=
  K.kummerClass.map_add (Additive.ofMul u) (Additive.ofMul v)
lemma kummerClass_pow_ofMul (u : U) (n : ℕ) : K.kummerClass (Additive.ofMul (u ^ n)) =
    n • K.kummerClass (Additive.ofMul u) := by rw [ofMul_pow, map_nsmul]
lemma kummerClass_pow_card_eq_zero (u : U) : K.kummerClass (Additive.ofMul (u ^ (p ^ m))) =
    0 := by rw [kummerClass_pow_ofMul, pow_nsmul_kummerH1_eq_zero]
theorem kummerClass_eq_zero_iff (u : U) : K.kummerClass (Additive.ofMul u) = 0 ↔
      ∃ w : Ω, (∀ g : G, g • w = w) ∧ w ^ (p ^ m) = K.incl u := by
  rw [kummerClass_ofMul, toKummerH1_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨K.rootChoice u * (K.zetaPow c)⁻¹, fun g ↦ ?_, ?_⟩
    · have hcg : K.kummerCoeff u g = ((K.χ g : ZMod (p ^ m)) - 1) * c := by
        simpa [coboundaryCocycle_apply, kummerCocycle_apply] using
          (congrArg (fun z : TwistedCocycle _ _ _ _ ↦ z g) hc).symm
      have hexp : ((K.χ g : ZMod (p ^ m)) - 1) * c = (K.χ g : ZMod (p ^ m)) * c - c := by ring
      rw [smul_mul', smul_inv', K.smul_rootChoice_eq, K.smul_zetaPow, hcg, hexp, K.zetaPow_sub,
        mul_zeta_cancel_comm]
    · rw [mul_pow, inv_pow, K.rootChoice_pow, K.zetaPow_pow_card, inv_one, mul_one]
  · rintro ⟨w, hw_fix, hw_pow⟩
    obtain ⟨c, hc⟩ := K.exists_zetaPow_of_pow_eq_incl hw_pow
    refine ⟨-c, TwistedCocycle.ext (funext fun g ↦ Eq.symm ?_)⟩
    rw [coboundaryCocycle_apply, kummerCocycle_apply, K.kummerCoeff_eq_iff]
    have hroot : K.rootChoice u = w * K.zetaPow (-c) := by
      rw [hc, K.zetaPow_neg, mul_inv_cancel_right]
    have hexp : ((K.χ g : ZMod (p ^ m)) - 1) * (-c) =
        (K.χ g : ZMod (p ^ m)) * (-c) - (-c) := by ring
    rw [hroot, smul_mul', hw_fix g, K.smul_zetaPow, hexp, K.zetaPow_sub, ← mul_mul_inv_mul_comm,
      mul_inv_cancel, one_mul]
end KummerMap
end AmbientKummerExtension
open scoped AmbientKummerExtension
/-- Subgroup `U^n = {v ^ n | v ∈ U}` of $n$-th powers in a commutative group `U`. -/
def powSubgroup (U : Type*) [CommGroup U] (n : ℕ) : Subgroup U := (powMonoidHom n : U →* U).range
@[scoped simp] lemma mem_powSubgroup_iff {U : Type*} [CommGroup U] {n : ℕ} {u : U} :
    u ∈ powSubgroup U n ↔ ∃ v : U, v ^ n = u := Iff.rfl
namespace KummerRootExtension
section ExactKummerSequence
variable {G U Ω : Type*} [Group G] [CommGroup U] [CommGroup Ω] [MulDistribMulAction G Ω]
variable {p m : ℕ} (K : KummerRootExtension G U Ω p m)
theorem fixed_iff_mem_range (w : Ω) : (∀ g : G, g • w = w) ↔ w ∈ Set.range K.incl :=
  ⟨K.mem_range_of_fixed w, fun ⟨u, hu⟩ g ↦ hu ▸ K.smul_incl g u⟩
theorem kummerClass_eq_zero_iff (u : U) :
    K.kummerClass (Additive.ofMul u) = 0 ↔ ∃ v : U, v ^ (p ^ m) = u := by
  rw [K.toAmbientKummerExtension.kummerClass_eq_zero_iff]
  exact ⟨fun ⟨w, hwf, hwp⟩ ↦ by
      obtain ⟨v, rfl⟩ := K.mem_range_of_fixed w hwf
      exact ⟨v, K.incl_injective ((map_pow K.incl v (p ^ m)).trans hwp)⟩,
    fun ⟨v, hv⟩ ↦ hv ▸ ⟨K.incl v, fun g ↦ K.smul_incl g v, (map_pow K.incl v (p ^ m)).symm⟩⟩
/-- Induced Kummer homomorphism on `Additive (U ⧸ U^(p^m))`. -/
noncomputable def kummerQuotientHom :
    Additive (U ⧸ powSubgroup U (p ^ m)) →+ KummerH1 G p m K.χ where
  toFun x := Multiplicative.toAdd (QuotientGroup.lift (powSubgroup U (p ^ m)) K.mulKummerClass (by
    rintro u ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (K.kummerClass (Additive.ofMul (v ^ (p ^ m)))) = 1
    rw [K.kummerClass_pow_card_eq_zero, ofAdd_zero]) (Additive.toMul x))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]
@[scoped simp] lemma kummerQuotientHom_mk (u : U) :
    K.kummerQuotientHom (Additive.ofMul (QuotientGroup.mk u)) =
      K.kummerClass (Additive.ofMul u) := rfl
theorem kummerQuotientHom_injective : Function.Injective K.kummerQuotientHom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, hmk⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  have hx_eq : x = Additive.ofMul (QuotientGroup.mk u) := by rw [hmk, ofMul_toMul]
  rw [hx_eq, kummerQuotientHom_mk, K.kummerClass_eq_zero_iff] at hx
  rwa [hx_eq, ofMul_eq_zero, QuotientGroup.eq_one_iff]
end ExactKummerSequence
end KummerRootExtension
open scoped KummerRootExtension
/-! ### Modular scaling helpers and projective $p$-adic Kummer towers -/
lemma zmod_val_mul_add {q N s : ℕ} (hq : 0 < q) (hqs : N ∣ q * s) (a b : ZMod q) :
    ((a + b).val : ZMod N) * (s : ZMod N) =
      (a.val : ZMod N) * (s : ZMod N) + (b.val : ZMod N) * (s : ZMod N) := by
  have hnz : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hmod : (a + b).val + q * ((a.val + b.val) / q) = a.val + b.val := by
    rw [ZMod.val_add, add_comm, Nat.div_add_mod]
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod N) * (s : ZMod N)) hmod
  simp only [Nat.cast_add, Nat.cast_mul] at hcast
  have hqs_zero : ((q * s : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff (q * s) N).mpr hqs
  have hvan : (q : ZMod N) * (((a.val + b.val) / q : ℕ) : ZMod N) * (s : ZMod N) = 0 := by
    rw [mul_right_comm, ← Nat.cast_mul, hqs_zero, zero_mul]
  linear_combination hcast - hvan
/-- Additive scaling homomorphism `ZMod d →+ ZMod N` sending `a ↦ a.val * k` when `N = d * k`. -/
def scaleZModHom (d k N : ℕ) (hd : 0 < d) (hN : N = d * k) : ZMod d →+ ZMod N :=
  ⟨⟨fun a ↦ (a.val : ZMod N) * (k : ZMod N), by simp⟩,
    fun a b ↦ zmod_val_mul_add hd (dvd_of_eq hN) a b⟩
@[scoped simp] lemma scaleZModHom_apply (d k N : ℕ) (hd : 0 < d) (hN : N = d * k) (a : ZMod d) :
    scaleZModHom d k N hd hN a = (a.val : ZMod N) * (k : ZMod N) := rfl
lemma scaleZModHom_injective {d k N : ℕ} (hd : 0 < d) (hk : 0 < k) (hN : N = d * k) :
    Function.Injective (scaleZModHom d k N hd hN) := by
  have hnz_d : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hnz_N : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_eq (Nat.mul_pos hd hk) hN.symm)⟩
  intro a b hab
  have ha_lt : a.val * k < N :=
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt a) hk) hN.symm
  have hb_lt : b.val * k < N :=
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt b) hk) hN.symm
  have hval := congrArg ZMod.val hab
  simp only [scaleZModHom_apply, ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt,
    Nat.mod_eq_of_lt hb_lt] at hval
  exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_right hk hval)
lemma nsmul_eq_zero_iff_exists_scaleZModHom {d k N : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hN : N = d * k) (w : ZMod N) :
    d • w = 0 ↔ ∃ a : ZMod d, scaleZModHom d k N hd hN a = w := by
  have hnz_d : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hnz_N : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_eq (Nat.mul_pos hd hk) hN.symm)⟩
  constructor
  · intro hdw
    have hw_cast : ((w.val : ℕ) : ZMod N) = w := ZMod.natCast_zmod_val w
    have hnat_zero : ((d * w.val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, hw_cast, ← nsmul_eq_mul]
      exact hdw
    obtain ⟨q0, hq0⟩ := Nat.dvd_of_mul_dvd_mul_left hd
      (Nat.dvd_trans (dvd_of_eq hN.symm) ((ZMod.natCast_eq_zero_iff (d * w.val) N).mp hnat_zero))
    have hq0_lt : q0 < d := by
      have hw_lt : w.val < d * k := lt_of_lt_of_eq (ZMod.val_lt w) hN
      rw [hq0, mul_comm k q0] at hw_lt
      exact Nat.lt_of_mul_lt_mul_right hw_lt
    exact ⟨(q0 : ZMod d), by
      rw [scaleZModHom_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hq0_lt, ← Nat.cast_mul, mul_comm
        q0 k, ← hq0, hw_cast]⟩
  · rintro ⟨a, rfl⟩
    have hdk_zero : ((d * k : ℕ) : ZMod N) = 0 :=
      (ZMod.natCast_eq_zero_iff (d * k) N).mpr (dvd_of_eq hN)
    rw [scaleZModHom_apply, nsmul_eq_mul, mul_left_comm, ← Nat.cast_mul, hdk_zero, mul_zero]
lemma scaleZModHom_intCast {d k N : ℕ} (hd : 0 < d) (hN : N = d * k) (x : ℤ) :
    scaleZModHom d k N hd hN (x : ZMod d) = (x : ZMod N) * (k : ZMod N) := by
  have hx1 : (x : ZMod d) = x • (1 : ZMod d) := by simp
  rw [hx1, map_zsmul]
  by_cases hd1 : d = 1
  · subst hd1
    have hN_eq : N = k := by simpa using hN
    subst hN_eq
    rw [Subsingleton.elim (1 : ZMod 1) 0, map_zero, smul_zero, ZMod.natCast_self, mul_zero]
  · have hfact : Fact (1 < d) := ⟨lt_of_le_of_ne hd (Ne.symm hd1)⟩
    rw [scaleZModHom_apply, ZMod.val_one, Nat.cast_one, one_mul, zsmul_eq_mul]
/-- Modular reduction ring homomorphism `ZMod (p ^ m') →+* ZMod (p ^ m)` for `m ≤ m'`. -/
abbrev zmodReduce (p : ℕ) {m m' : ℕ} (hm : m ≤ m') : ZMod (p ^ m') →+* ZMod (p ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ m))
section TowerReduction
variable {G : Type*} [Group G] {p : ℕ}
/-- Level reduction of $\chi$-twisted $1$-cocycles from `p ^ m'` to `p ^ m` (`m ≤ m'`). -/
def reduceTwistedCocycle {m m' : ℕ} (hm : m ≤ m') {χ' : G →* (ZMod (p ^ m'))ˣ} {χ : G →* (ZMod (p ^
    m))ˣ} (hχ : ∀ g : G, zmodReduce p hm (χ' g : ZMod (p ^ m')) = (χ g : ZMod (p ^ m))) :
    TwistedCocycle G p m' χ' →+ TwistedCocycle G p m χ :=
  ⟨⟨fun z ↦ ⟨fun g ↦ zmodReduce p hm (z g), fun g h ↦ by rw [z.map_mul, map_add, map_mul, hχ g]⟩,
    TwistedCocycle.ext (funext fun _ ↦ map_zero _)⟩,
    fun z₁ z₂ ↦ TwistedCocycle.ext (funext fun g ↦ map_add _ (z₁ g) (z₂ g))⟩
@[scoped simp] lemma reduceTwistedCocycle_apply {m m' : ℕ} (hm : m ≤ m')
    {χ' : G →* (ZMod (p ^ m'))ˣ} {χ : G →* (ZMod (p ^ m))ˣ}
    (hχ : ∀ g : G, zmodReduce p hm (χ' g : ZMod (p ^ m')) = (χ g : ZMod (p ^ m)))
    (z : TwistedCocycle G p m' χ') (g : G) :
    reduceTwistedCocycle hm hχ z g = zmodReduce p hm (z g) := rfl
lemma reduceTwistedCocycle_coboundaryCocycle {m m' : ℕ} (hm : m ≤ m') {χ' : G →* (ZMod (p ^ m'))ˣ}
    {χ : G →* (ZMod (p ^ m))ˣ} (hχ : ∀ g : G, zmodReduce p hm (χ' g : ZMod (p ^ m')) = (χ g : ZMod
    (p ^ m))) (c' : ZMod (p ^ m')) : reduceTwistedCocycle hm hχ (coboundaryCocycle χ' c') =
    coboundaryCocycle χ (zmodReduce p hm c') :=
  TwistedCocycle.ext (funext fun g ↦ by
    rw [reduceTwistedCocycle_apply, coboundaryCocycle_apply, coboundaryCocycle_apply, map_mul,
      map_sub, map_one, hχ g])
/-- Induced cohomology transition map `KummerH1 G p m' χ' →+ KummerH1 G p m χ` (`m ≤ m'`). -/
def reduceKummerH1 {m m' : ℕ} (hm : m ≤ m') {χ' : G →* (ZMod (p ^ m'))ˣ} {χ : G →* (ZMod (p ^ m))ˣ}
    (hχ : ∀ g : G, zmodReduce p hm (χ' g : ZMod (p ^ m')) = (χ g : ZMod (p ^ m))) : KummerH1 G p m'
    χ' →+ KummerH1 G p m χ :=
  QuotientAddGroup.lift (coboundaryAddSubgroup χ')
    ((toKummerH1 χ).comp (reduceTwistedCocycle hm hχ)) (by
      rintro z ⟨c', rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, coboundaryHom_apply,
        reduceTwistedCocycle_coboundaryCocycle, toKummerH1_coboundaryCocycle])
@[scoped simp] lemma reduceKummerH1_toKummerH1 {m m' : ℕ} (hm : m ≤ m')
    {χ' : G →* (ZMod (p ^ m'))ˣ} {χ : G →* (ZMod (p ^ m))ˣ}
    (hχ : ∀ g : G, zmodReduce p hm (χ' g : ZMod (p ^ m')) = (χ g : ZMod (p ^ m)))
    (z : TwistedCocycle G p m' χ') :
    reduceKummerH1 hm hχ (toKummerH1 χ' z) = toKummerH1 χ (reduceTwistedCocycle hm hχ z) := rfl
@[scoped simp] theorem reduceKummerH1_refl {m : ℕ} {χ : G →* (ZMod (p ^ m))ˣ}
    (hχ : ∀ g : G, zmodReduce p (le_refl m) (χ g : ZMod (p ^ m)) = (χ g : ZMod (p ^ m)))
    (x : KummerH1 G p m χ) : reduceKummerH1 (le_refl m) hχ x = x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change reduceKummerH1 (le_refl m) hχ (toKummerH1 χ z) = toKummerH1 χ z
  rw [reduceKummerH1_toKummerH1]
  exact congrArg _ (TwistedCocycle.ext (funext fun _ ↦ by simp))
theorem reduceKummerH1_trans {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    {χ₁ : G →* (ZMod (p ^ m₁))ˣ} {χ₂ : G →* (ZMod (p ^ m₂))ˣ} {χ₃ : G →* (ZMod (p ^ m₃))ˣ}
    (hχ₁₂ : ∀ g : G, zmodReduce p h₁₂ (χ₂ g : ZMod (p ^ m₂)) = (χ₁ g : ZMod (p ^ m₁)))
    (hχ₂₃ : ∀ g : G, zmodReduce p h₂₃ (χ₃ g : ZMod (p ^ m₃)) = (χ₂ g : ZMod (p ^ m₂)))
    (hχ₁₃ : ∀ g : G, zmodReduce p (le_trans h₁₂ h₂₃) (χ₃ g : ZMod (p ^ m₃)) =
      (χ₁ g : ZMod (p ^ m₁))) (x : KummerH1 G p m₃ χ₃) :
    reduceKummerH1 h₁₂ hχ₁₂ (reduceKummerH1 h₂₃ hχ₂₃ x) =
      reduceKummerH1 (le_trans h₁₂ h₂₃) hχ₁₃ x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change reduceKummerH1 h₁₂ hχ₁₂ (reduceKummerH1 h₂₃ hχ₂₃ (toKummerH1 χ₃ z)) =
    reduceKummerH1 (le_trans h₁₂ h₂₃) hχ₁₃ (toKummerH1 χ₃ z)
  rw [reduceKummerH1_toKummerH1, reduceKummerH1_toKummerH1, reduceKummerH1_toKummerH1]
  exact congrArg _ (TwistedCocycle.ext (funext fun g ↦
    RingHom.congr_fun (ZMod.castHom_comp (Nat.pow_dvd_pow p h₁₂) (Nat.pow_dvd_pow p h₂₃)) (z g)))
end TowerReduction
theorem reduceTwistedCocycle_kummerCocycle_of_root_pow
    {G U Ω Ω' : Type*} [Group G] [CommGroup U] [CommGroup Ω] [CommGroup Ω']
    [MulDistribMulAction G Ω] [MulDistribMulAction G Ω'] {p m m' : ℕ} (hm : m ≤ m')
    (K : AmbientKummerExtension G U Ω p m) (K' : AmbientKummerExtension G U Ω' p m')
    (embed : Ω →* Ω') (hembed_inj : Function.Injective embed)
    (hembed_smul : ∀ (g : G) (w : Ω), embed (g • w) = g • embed w)
    (hχ : ∀ g : G, zmodReduce p hm (K'.χ g : ZMod (p ^ m')) = (K.χ g : ZMod (p ^ m)))
    (hζ : ∀ a' : ZMod (p ^ m'),
      (K'.zetaPow a') ^ (p ^ (m' - m)) = embed (K.zetaPow (zmodReduce p hm a')))
    {u : U} (hroot : embed (K.rootChoice u) = (K'.rootChoice u) ^ (p ^ (m' - m))) :
    reduceTwistedCocycle hm hχ (K'.kummerCocycle u) = K.kummerCocycle u := by
  ext g
  rw [reduceTwistedCocycle_apply, AmbientKummerExtension.kummerCocycle_apply,
    AmbientKummerExtension.kummerCocycle_apply]
  refine ((K.kummerCoeff_eq_iff u g _).mpr (hembed_inj ?_)).symm
  rw [← hζ, K'.zetaPow_kummerCoeff, map_mul, map_inv, hembed_smul, hroot, mul_pow, inv_pow, ←
    smul_pow']
theorem reduceKummerH1_kummerClass_eq
    {G U Ω Ω' : Type*} [Group G] [CommGroup U] [CommGroup Ω] [CommGroup Ω']
    [MulDistribMulAction G Ω] [MulDistribMulAction G Ω'] {p m m' : ℕ} (hp : 0 < p) (hm : m ≤ m')
    (K : AmbientKummerExtension G U Ω p m) (K' : AmbientKummerExtension G U Ω' p m')
    (embed : Ω →* Ω') (hembed_inj : Function.Injective embed)
    (hembed_smul : ∀ (g : G) (w : Ω), embed (g • w) = g • embed w)
    (hembed_incl : ∀ u : U, embed (K.incl u) = K'.incl u)
    (hχ : ∀ g : G, zmodReduce p hm (K'.χ g : ZMod (p ^ m')) = (K.χ g : ZMod (p ^ m)))
    (hζ : ∀ a' : ZMod (p ^ m'),
      (K'.zetaPow a') ^ (p ^ (m' - m)) = embed (K.zetaPow (zmodReduce p hm a')))
    (x : Additive U) : reduceKummerH1 hm hχ (K'.kummerClass x) = K.kummerClass x := by
  let u : U := Additive.toMul x
  change reduceKummerH1 hm hχ (K'.kummerClass (Additive.ofMul u)) = K.kummerClass (Additive.ofMul u)
  rw [K'.kummerClass_ofMul, reduceKummerH1_toKummerH1]
  have hsplit : p ^ m' = p ^ m * p ^ (m' - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  have hpow_eq :
      ((K'.rootChoice u) ^ (p ^ (m' - m)) * (embed (K.rootChoice u))⁻¹) ^ (p ^ m) = 1 := by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hm, K'.rootChoice_pow, ←
      map_pow, K.rootChoice_pow, hembed_incl, mul_inv_cancel]
  obtain ⟨d', hd'⟩ := (K'.pow_eq_one_iff _).mp (by rw [hsplit, pow_mul, hpow_eq, one_pow])
  have hd'_tor : (p ^ m) • d' = 0 := K'.zetaPow_injective (by
    rw [K'.zetaPow_zero, AmbientKummerExtension.zetaPow, ofAdd_nsmul, map_pow]
    exact (congrArg (· ^ (p ^ m)) hd').trans hpow_eq)
  obtain ⟨c, hc⟩ :=
    (nsmul_eq_zero_iff_exists_scaleZModHom (Nat.pow_pos hp) (Nat.pow_pos hp) hsplit d').mp hd'_tor
  have hzeta_d' : K'.zetaPow d' = embed (K.zetaPow c) := by
    have hd'_eq : d' = (p ^ (m' - m)) • ((c.val : ℕ) : ZMod (p ^ m')) := by
      rw [← hc, scaleZModHom_apply, nsmul_eq_mul, mul_comm]
    have hzp : K'.zetaPow d' = (K'.zetaPow ((c.val : ℕ) : ZMod (p ^ m'))) ^ (p ^ (m' - m)) := by
      rw [hd'_eq, AmbientKummerExtension.zetaPow, ofAdd_nsmul, map_pow]
      rfl
    have hnz : NeZero (p ^ m) := ⟨Nat.ne_of_gt (Nat.pow_pos hp)⟩
    rw [hzp, hζ, map_natCast, ZMod.natCast_zmod_val]
  have halign : embed ((K.shiftRoot (fun _ ↦ c)).rootChoice u) =
      (K'.rootChoice u) ^ (p ^ (m' - m)) := by
    change embed (K.rootChoice u * K.zetaPow c) = (K'.rootChoice u) ^ (p ^ (m' - m))
    rw [map_mul]
    exact (eq_mul_of_eq_mul_inv (hzeta_d'.symm.trans hd')).symm
  rw [reduceTwistedCocycle_kummerCocycle_of_root_pow hm (K.shiftRoot (fun _ ↦ c)) K' embed
    hembed_inj hembed_smul hχ hζ halign]
  exact K.kummerClass_withRootChoice _ _ u
/-- Projective $p$-adic Kummer cohomology group `lim_{← m} H¹(G, (ℤ/p^mℤ)(χ_m))`. -/
@[scoped ext] structure PadicKummerH1 (G : Type*) [Group G] (p : ℕ)
    (χ : ∀ m : ℕ, G →* (ZMod (p ^ m))ˣ) (hχ : ∀ {m m' : ℕ} (hm : m ≤ m') (g : G),
      zmodReduce p hm (χ m' g : ZMod (p ^ m')) = (χ m g : ZMod (p ^ m))) where
  /-- Level-$m$ cohomology component. -/
  level : ∀ m : ℕ, KummerH1 G p m (χ m)
  /-- Projective compatibility across `m ≤ m'`. -/
  compat : ∀ {m m' : ℕ} (hm : m ≤ m'), reduceKummerH1 hm (fun g ↦ hχ hm g) (level m') = level m
namespace PadicKummerH1
variable {G : Type*} [Group G] {p : ℕ} {χ : ∀ m : ℕ, G →* (ZMod (p ^ m))ˣ}
variable {hχ : ∀ {m m' : ℕ} (hm : m ≤ m') (g : G),
  zmodReduce p hm (χ m' g : ZMod (p ^ m')) = (χ m g : ZMod (p ^ m))}
/-- Zero element. -/
scoped instance instZero : Zero (PadicKummerH1 G p χ hχ) := ⟨⟨fun _ ↦ 0, fun _ ↦ map_zero _⟩⟩
/-- Levelwise addition. -/ scoped instance instAdd : Add (PadicKummerH1 G p χ hχ) :=
  ⟨fun x y ↦ ⟨fun m ↦ x.level m + y.level m, fun hm ↦ by rw [map_add, x.compat hm, y.compat hm]⟩⟩
/-- Levelwise negation. -/ scoped instance instNeg : Neg (PadicKummerH1 G p χ hχ) :=
  ⟨fun x ↦ ⟨fun m ↦ -x.level m, fun hm ↦ by rw [map_neg, x.compat hm]⟩⟩
/-- Levelwise subtraction. -/ scoped instance instSub : Sub (PadicKummerH1 G p χ hχ) :=
  ⟨fun x y ↦ ⟨fun m ↦ x.level m - y.level m, fun hm ↦ by rw [map_sub, x.compat hm, y.compat hm]⟩⟩
@[scoped simp] lemma zero_level (m : ℕ) : (0 : PadicKummerH1 G p χ hχ).level m = 0 := rfl
@[scoped simp] lemma add_level (x y : PadicKummerH1 G p χ hχ) (m : ℕ) :
    (x + y).level m = x.level m + y.level m := rfl
/-- Levelwise additive commutative group structure on `PadicKummerH1 G p χ hχ`. -/
scoped instance instAddCommGroup : AddCommGroup (PadicKummerH1 G p χ hχ) where
  add_assoc a b c :=
    PadicKummerH1.ext (funext fun m ↦ add_assoc (a.level m) (b.level m) (c.level m))
  zero_add a := PadicKummerH1.ext (funext fun m ↦ zero_add (a.level m))
  add_zero a := PadicKummerH1.ext (funext fun m ↦ add_zero (a.level m))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := PadicKummerH1.ext (funext fun m ↦ neg_add_cancel (a.level m))
  sub_eq_add_neg a b := PadicKummerH1.ext (funext fun m ↦ sub_eq_add_neg (a.level m) (b.level m))
  add_comm a b := PadicKummerH1.ext (funext fun m ↦ add_comm (a.level m) (b.level m))
end PadicKummerH1
open scoped PadicKummerH1
/-- Projective $p$-adic Kummer tower for `(G, U)` across levels `m : ℕ` (`p > 0`). -/
structure KummerTower (G U : Type*) (Ω : ℕ → Type*) [Group G] [CommGroup U]
    [∀ m, CommGroup (Ω m)] [∀ m, MulDistribMulAction G (Ω m)] (p : ℕ) where
  /-- Positivity of `p`. -/
  p_pos : 0 < p
  /-- Galois Kummer root extension at level `m`. -/
  extAt : ∀ m : ℕ, KummerRootExtension G U (Ω m) p m
  /-- Upward $G$-equivariant ambient embedding `Ω m →* Ω m'` for `m ≤ m'`. -/
  embed : ∀ {m m' : ℕ}, m ≤ m' → (Ω m →* Ω m')
  /-- Injectivity of `embed hm`. -/
  embed_injective : ∀ {m m' : ℕ} (hm : m ≤ m'), Function.Injective (embed hm)
  /-- $G$-equivariance of `embed hm`. -/
  embed_smul : ∀ {m m' : ℕ} (hm : m ≤ m') (g : G) (w : Ω m), embed hm (g • w) = g • embed hm w
  /-- Compatibility of `embed hm` with unit embeddings `incl`. -/
  embed_incl : ∀ {m m' : ℕ} (hm : m ≤ m') (u : U), embed hm ((extAt m).incl u) = (extAt m').incl u
  /-- Cyclotomic character compatibility across levels. -/
  compat_χ : ∀ {m m' : ℕ} (hm : m ≤ m') (g : G),
    zmodReduce p hm ((extAt m').χ g : ZMod (p ^ m')) = ((extAt m).χ g : ZMod (p ^ m))
  /-- Root-of-unity power compatibility across levels. -/
  compat_zeta : ∀ {m m' : ℕ} (hm : m ≤ m') (a' : ZMod (p ^ m')),
    ((extAt m').zetaPow a') ^ (p ^ (m' - m)) = embed hm ((extAt m).zetaPow (zmodReduce p hm a'))
section PadicKummerProps
variable {G U : Type*} {Ω : ℕ → Type*} [Group G] [CommGroup U]
variable [∀ m, CommGroup (Ω m)] [∀ m, MulDistribMulAction G (Ω m)] {p : ℕ} (T : KummerTower G U Ω p)
/-- Projective $p$-adic Kummer homomorphism `Additive U →+ PadicKummerH1`. -/
noncomputable def padicKummerMap : Additive U →+ PadicKummerH1 G p (fun m ↦ (T.extAt m).χ)
    T.compat_χ where
  toFun x := ⟨fun m ↦ (T.extAt m).kummerClass x, fun hm ↦
    reduceKummerH1_kummerClass_eq T.p_pos hm (T.extAt _).toAmbientKummerExtension
      (T.extAt _).toAmbientKummerExtension (T.embed hm) (T.embed_injective hm)
      (T.embed_smul hm) (T.embed_incl hm) (fun g ↦ T.compat_χ hm g) (T.compat_zeta hm) x⟩
  map_zero' := PadicKummerH1.ext (funext fun _ ↦ map_zero _)
  map_add' x y := PadicKummerH1.ext (funext fun _ ↦ map_add _ x y)
@[scoped simp] theorem padicKummerMap_proj (x : Additive U) (m : ℕ) :
    (padicKummerMap T x).level m = (T.extAt m).kummerClass x := rfl
theorem padicKummerMap_eq_zero_iff (u : U) :
    padicKummerMap T (Additive.ofMul u) = 0 ↔ ∀ m : ℕ, ∃ v : U, v ^ (p ^ m) = u := by
  rw [PadicKummerH1.ext_iff, funext_iff]
  simp only [padicKummerMap_proj, PadicKummerH1.zero_level, (T.extAt _).kummerClass_eq_zero_iff]
end PadicKummerProps
/-! ### Weight-$1$ determinant étale Chern class $c_{1,1}$ on $GL_N(R)$ -/
section DeterminantChernClass
variable {R : Type*} [CommRing R]
/-- Block-diagonal invertible matrix on `Fin M ⊕ Fin N` from `A` and `B`. -/
def fromBlocksUnits {M N : ℕ} (A : GL (Fin M) R) (B : GL (Fin N) R) : GL (Fin M ⊕ Fin N) R where
  val := Matrix.fromBlocks (A : Matrix (Fin M) (Fin M) R) 0 0 (B : Matrix (Fin N) (Fin N) R)
  inv := Matrix.fromBlocks (↑A⁻¹ : Matrix (Fin M) (Fin M) R) 0 0 (↑B⁻¹ : Matrix (Fin N) (Fin N) R)
  val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
/-- Block-diagonal direct sum `GL (Fin M) R → GL (Fin N) R → GL (Fin (M + N)) R`. -/
def blockSumGL (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) : GL (Fin (M + N)) R :=
  Units.map (Matrix.reindexAlgEquiv R R finSumFinEquiv).toMonoidHom (fromBlocksUnits A B)
/-- Stabilization embedding `GL (Fin N) R → GL (Fin (N + 1)) R` (`A ↦ A ⊕ I_1`). -/
def stabilizeGL (N : ℕ) (A : GL (Fin N) R) : GL (Fin (N + 1)) R := blockSumGL N 1 A 1
@[scoped simp] theorem det_blockSumGL (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) :
    Matrix.GeneralLinearGroup.det (blockSumGL M N A B) =
      Matrix.GeneralLinearGroup.det A * Matrix.GeneralLinearGroup.det B := by
  ext
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A : Matrix (Fin M) (Fin M) R) 0 0 (B : Matrix (Fin N) (Fin N) R))).det =
    (A : Matrix (Fin M) (Fin M) R).det * (B : Matrix (Fin N) (Fin N) R).det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
@[scoped simp] theorem det_stabilizeGL (N : ℕ) (A : GL (Fin N) R) : Matrix.GeneralLinearGroup.det
    (stabilizeGL N A) = Matrix.GeneralLinearGroup.det A := by simp [stabilizeGL]
section ChernWithExtension
variable {G Ω : Type*} [Group G] [CommGroup Ω] [MulDistribMulAction G Ω] {p m : ℕ}
variable (K : AmbientKummerExtension G Rˣ Ω p m)
/-- Weight-$1$ mod-$p^m$ determinant étale Chern class `c_{1,1}` on `GL (Fin N) R`. -/
noncomputable def detChernMap (N : ℕ) (A : GL (Fin N) R) : KummerH1 G p m K.χ :=
  K.kummerClass (Additive.ofMul (Matrix.GeneralLinearGroup.det A))
/-- Multiplicative group homomorphism form of `c_{1,1}` on `GL (Fin N) R`. -/
noncomputable def detChernHom (N : ℕ) : GL (Fin N) R →* Multiplicative (KummerH1 G p m K.χ) :=
  K.mulKummerClass.comp Matrix.GeneralLinearGroup.det
@[scoped simp] lemma toAdd_detChernHom (N : ℕ) (A : GL (Fin N) R) :
    Multiplicative.toAdd (detChernHom K N A) = detChernMap K N A := rfl
@[scoped simp]
theorem detChernMap_blockSumGL (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) : detChernMap
    K (M + N) (blockSumGL M N A B) = detChernMap K M A + detChernMap K N B := by simp [detChernMap]
@[scoped simp] theorem detChernMap_stabilizeGL (N : ℕ) (A : GL (Fin N) R) :
    detChernMap K (N + 1) (stabilizeGL N A) = detChernMap K N A := by simp [detChernMap]
theorem detChernMap_conj (N : ℕ) (P A : GL (Fin N) R) :
    detChernMap K N (P * A * P⁻¹) = detChernMap K N A := by
  have hdet : Matrix.GeneralLinearGroup.det (P * A * P⁻¹) = Matrix.GeneralLinearGroup.det A := by
    rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det P) _,
      mul_inv_cancel_right]
  rw [detChernMap, detChernMap, hdet]
theorem detChernMap_eq_zero_of_det_eq_one {N : ℕ} {A : GL (Fin N) R}
    (hA : Matrix.GeneralLinearGroup.det A = 1) : detChernMap K N A = 0 := by simp [detChernMap, hA]
@[scoped simp] theorem detChernMap_scalar (N : ℕ) (u : Rˣ) : detChernMap K N
    (Matrix.GeneralLinearGroup.scalar (Fin N) u) = N • K.kummerClass (Additive.ofMul u) := by
  simp [detChernMap, Matrix.GeneralLinearGroup.det_scalar]
theorem detChernMap_scalar_fin_one (u : Rˣ) :
    detChernMap K 1 (Matrix.GeneralLinearGroup.scalar (Fin 1) u) =
      K.kummerClass (Additive.ofMul u) := by simp
end ChernWithExtension
section PadicChern
variable {G : Type*} {Ω : ℕ → Type*} [Group G] [∀ m, CommGroup (Ω m)]
variable [∀ m, MulDistribMulAction G (Ω m)] {p : ℕ} (T : KummerTower G Rˣ Ω p)
/-- Projective $p$-adic weight-$1$ determinant étale Chern class on `GL (Fin N) R`. -/
noncomputable def padicDetChernClass (N : ℕ) (A : GL (Fin N) R) : PadicKummerH1 G p (fun m ↦
    (T.extAt m).χ) T.compat_χ := padicKummerMap T (Additive.ofMul (Matrix.GeneralLinearGroup.det A))
@[scoped simp]
theorem padicDetChernClass_blockSumGL (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) :
    padicDetChernClass T (M + N) (blockSumGL M N A B) = padicDetChernClass T M A +
    padicDetChernClass T N B :=
  PadicKummerH1.ext (funext fun m ↦
    detChernMap_blockSumGL (T.extAt m).toAmbientKummerExtension M N A B)
@[scoped simp] theorem padicDetChernClass_stabilizeGL (N : ℕ) (A : GL (Fin N) R) :
    padicDetChernClass T (N + 1) (stabilizeGL N A) = padicDetChernClass T N A :=
  PadicKummerH1.ext (funext fun m ↦
    detChernMap_stabilizeGL (T.extAt m).toAmbientKummerExtension N A)
theorem padicDetChernClass_conj (N : ℕ) (P A : GL (Fin N) R) : padicDetChernClass T N (P * A * P⁻¹)
    = padicDetChernClass T N A :=
  PadicKummerH1.ext (funext fun m ↦ detChernMap_conj (T.extAt m).toAmbientKummerExtension N P A)
end PadicChern
end DeterminantChernClass
/-! ### Subgroup restriction and finite-index Galois norm--corestriction transfer -/
section Restriction
variable {G : Type*} [Group G] (H : Subgroup G) {p m : ℕ}
variable {χ : G →* (ZMod (p ^ m))ˣ} {χ_H : H →* (ZMod (p ^ m))ˣ}
/-- Restriction of $\chi$-twisted $1$-cocycles from `G` to `H : Subgroup G`. -/
def resTwistedCocycle (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) :
    TwistedCocycle G p m χ →+ TwistedCocycle H p m χ_H :=
  ⟨⟨fun z ↦ ⟨fun h ↦ z h.1, fun h₁ h₂ ↦ by rw [Subgroup.coe_mul, z.map_mul, hχ h₁]⟩,
    TwistedCocycle.ext (funext fun _ ↦ rfl)⟩, fun _ _ ↦ TwistedCocycle.ext (funext fun _ ↦ rfl)⟩
@[scoped simp] lemma resTwistedCocycle_apply
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m)))
    (z : TwistedCocycle G p m χ) (h : H) : resTwistedCocycle H hχ z h = z h.1 := rfl
lemma resTwistedCocycle_coboundaryCocycle (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p
    ^ m))) (c : ZMod (p ^ m)) : resTwistedCocycle H hχ (coboundaryCocycle χ c) = coboundaryCocycle
    χ_H c :=
  TwistedCocycle.ext (funext fun h ↦ by
    rw [resTwistedCocycle_apply, coboundaryCocycle_apply, coboundaryCocycle_apply, hχ h])
/-- Cohomological restriction `KummerH1 G p m χ →+ KummerH1 H p m χ_H`. -/
def resKummerH1 (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) : KummerH1 G p m χ
    →+ KummerH1 H p m χ_H :=
  QuotientAddGroup.lift (coboundaryAddSubgroup χ) ((toKummerH1 χ_H).comp (resTwistedCocycle H hχ))
    (by
      rintro z ⟨c, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, coboundaryHom_apply,
        resTwistedCocycle_coboundaryCocycle, toKummerH1_coboundaryCocycle])
@[scoped simp] lemma resKummerH1_toKummerH1
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) (z : TwistedCocycle G p m χ) :
    resKummerH1 H hχ (toKummerH1 χ z) = toKummerH1 χ_H (resTwistedCocycle H hχ z) := rfl
theorem resKummerH1_kummerClass_eq {U_F U_E Ω : Type*} [CommGroup U_F] [CommGroup U_E]
    [CommGroup Ω] [MulDistribMulAction G Ω]
    (KF : AmbientKummerExtension G U_F Ω p m) (KE : AmbientKummerExtension H U_E Ω p m)
    (hχ : ∀ h : H, (KE.χ h : ZMod (p ^ m)) = (KF.χ h.1 : ZMod (p ^ m)))
    (hζ : KE.zetaHom = KF.zetaHom)
    (extIncl : U_F →* U_E) (hincl : ∀ u : U_F, KE.incl (extIncl u) = KF.incl u) (u : U_F) :
    resKummerH1 H hχ (KF.kummerClass (Additive.ofMul u)) =
      KE.kummerClass (Additive.ofMul (extIncl u)) := by
  have hβ : (KF.rootChoice u) ^ (p ^ m) = KE.incl (extIncl u) := by rw [hincl, KF.rootChoice_pow]
  symm
  change KE.kummerClassRaw (extIncl u) = _
  rw [KE.kummerClassRaw_eq_of_root hβ (resTwistedCocycle H hχ (KF.kummerCocycle u))]
  · rfl
  · intro h
    change (h : G) • KF.rootChoice u * (KF.rootChoice u)⁻¹ =
      KE.zetaHom (Multiplicative.ofAdd (KF.kummerCoeff u h.1))
    rw [hζ]
    exact (KF.zetaPow_kummerCoeff u h.1).symm
end Restriction
/-- Finite left coset transversal of `H : Subgroup G` in `G` indexed by `I`. -/
structure CosetTransversal (G : Type*) [Group G] (H : Subgroup G) (I : Type*) [Fintype I] where
  /-- Chosen coset representative `r(i) ∈ G` for each `i : I`. -/
  rep : I → G
  /-- Left coset permutation action `g ⋆ i : I`. -/
  idx : G → I → I
  /-- Identity action law `1 ⋆ i = i`. -/
  idx_one : ∀ i : I, idx 1 i = i
  /-- Associativity `(g₁ * g₂) ⋆ i = g₁ ⋆ (g₂ ⋆ i)`. -/
  idx_mul : ∀ (g₁ g₂ : G) (i : I), idx (g₁ * g₂) i = idx g₁ (idx g₂ i)
  /-- Transversal membership `(rep (idx g i))⁻¹ * g * rep i ∈ H`. -/
  mem_sub : ∀ (g : G) (i : I), (rep (idx g i))⁻¹ * g * rep i ∈ H
namespace CosetTransversal
variable {G : Type*} [Group G] {H : Subgroup G} {I : Type*} [Fintype I] (T : CosetTransversal G H I)
/-- Induced bijection `Equiv.Perm I` from `g : G` on coset indices. -/
def perm (g : G) : Equiv.Perm I where
  toFun := T.idx g
  invFun := T.idx g⁻¹
  left_inv i := by rw [← T.idx_mul, inv_mul_cancel, T.idx_one]
  right_inv i := by rw [← T.idx_mul, mul_inv_cancel, T.idx_one]
/-- Subgroup factor `t(g, i) = (rep (idx g i))⁻¹ * g * rep i ∈ H`. -/
def transFactor (g : G) (i : I) : H := ⟨(T.rep (T.idx g i))⁻¹ * g * T.rep i, T.mem_sub g i⟩
@[scoped simp] lemma coe_transFactor (g : G) (i : I) :
    (T.transFactor g i : G) = (T.rep (T.idx g i))⁻¹ * g * T.rep i := rfl
lemma mul_rep_eq (g : G) (i : I) : g * T.rep i = T.rep (T.idx g i) * (T.transFactor g i : G) := by
  rw [coe_transFactor]
  group
lemma transFactor_mul (g₁ g₂ : G) (i : I) :
    T.transFactor (g₁ * g₂) i = T.transFactor g₁ (T.idx g₂ i) * T.transFactor g₂ i := by
  ext
  simp only [Subgroup.coe_mul, coe_transFactor, T.idx_mul]
  group
end CosetTransversal
open scoped CosetTransversal
section CorestrictionAndNorm
variable {G : Type*} [Group G] {H : Subgroup G} {I : Type*} [Fintype I]
variable (T : CosetTransversal G H I) {p m : ℕ}
variable {χ : G →* (ZMod (p ^ m))ˣ} {χ_H : H →* (ZMod (p ^ m))ˣ}
private lemma char_rep_mul_transFactor (g : G) (i : I) :
    (χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * (χ (T.transFactor g i : G) : ZMod (p ^ m)) =
      (χ g : ZMod (p ^ m)) * (χ (T.rep i) : ZMod (p ^ m)) := by
  rw [← Units.val_mul, ← map_mul, ← T.mul_rep_eq, map_mul, Units.val_mul]
/-- Shapiro/transfer corestriction of twisted $1$-cocycles along `T : CosetTransversal G H I`. -/
def corTwistedCocycle (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) :
    TwistedCocycle H p m χ_H →+ TwistedCocycle G p m χ where
  toFun z :=
    { toFun := fun g ↦ ∑ i : I, (χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * z (T.transFactor g i)
      map_mul' := fun g₁ g₂ ↦ by
        have hstep : ∀ i : I,
            (χ (T.rep (T.idx (g₁ * g₂) i)) : ZMod (p ^ m)) * z (T.transFactor (g₁ * g₂) i) =
              (χ (T.rep (T.idx g₁ (T.idx g₂ i))) : ZMod (p ^ m)) *
                  z (T.transFactor g₁ (T.idx g₂ i)) +
                (χ g₁ : ZMod (p ^ m)) *
                  ((χ (T.rep (T.idx g₂ i)) : ZMod (p ^ m)) * z (T.transFactor g₂ i)) := fun i ↦ by
          rw [T.transFactor_mul, z.map_mul, T.idx_mul, hχ]
          linear_combination
            z (T.transFactor g₂ i) * char_rep_mul_transFactor (χ := χ) T g₁ (T.idx g₂ i)
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact congrArg (· + _) (Equiv.sum_comp (T.perm g₂)
          (fun j ↦ (χ (T.rep (T.idx g₁ j)) : ZMod (p ^ m)) * z (T.transFactor g₁ j))) }
  map_zero' := TwistedCocycle.ext (funext fun _ ↦ by simp)
  map_add' _ _ := TwistedCocycle.ext (funext fun _ ↦ by
    simp only [TwistedCocycle.add_apply, mul_add, Finset.sum_add_distrib])
@[scoped simp] lemma corTwistedCocycle_apply
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m)))
    (z : TwistedCocycle H p m χ_H) (g : G) :
    corTwistedCocycle T hχ z g =
      ∑ i : I, (χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * z (T.transFactor g i) := rfl
lemma corTwistedCocycle_coboundaryCocycle
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) (c : ZMod (p ^ m)) :
    corTwistedCocycle T hχ (coboundaryCocycle χ_H c) =
      coboundaryCocycle χ (∑ i : I, (χ (T.rep i) : ZMod (p ^ m)) * c) := by
  ext g
  rw [corTwistedCocycle_apply, coboundaryCocycle_apply]
  have hterm : ∀ i : I,
      (χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * coboundaryCocycle χ_H c (T.transFactor g i) =
        (χ g : ZMod (p ^ m)) * ((χ (T.rep i) : ZMod (p ^ m)) * c) -
          (χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * c := fun i ↦ by
    rw [coboundaryCocycle_apply, hχ]
    linear_combination c * char_rep_mul_transFactor (χ := χ) T g i
  simp_rw [hterm]
  have hsum : (∑ i : I, (χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * c) =
      ∑ j : I, (χ (T.rep j) : ZMod (p ^ m)) * c :=
    Equiv.sum_comp (T.perm g) (fun j ↦ (χ (T.rep j) : ZMod (p ^ m)) * c)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  ring
/-- Cohomological corestriction `KummerH1 H p m χ_H →+ KummerH1 G p m χ`. -/
def corKummerH1 (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) : KummerH1 H p m
    χ_H →+ KummerH1 G p m χ :=
  QuotientAddGroup.lift (coboundaryAddSubgroup χ_H) ((toKummerH1 χ).comp (corTwistedCocycle T hχ))
    (by
      rintro z ⟨c, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, coboundaryHom_apply,
        corTwistedCocycle_coboundaryCocycle, toKummerH1_coboundaryCocycle])
@[scoped simp] lemma corKummerH1_toKummerH1
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) (z : TwistedCocycle H p m χ_H) :
    corKummerH1 T hχ (toKummerH1 χ_H z) = toKummerH1 χ (corTwistedCocycle T hχ z) := rfl
theorem corKummerH1_comp_resKummerH1
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m))) (x : KummerH1 G p m χ) :
    corKummerH1 T hχ (resKummerH1 H hχ x) = Fintype.card I • x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change corKummerH1 T hχ (resKummerH1 H hχ (toKummerH1 χ z)) = Fintype.card I • toKummerH1 χ z
  rw [resKummerH1_toKummerH1, corKummerH1_toKummerH1, ← map_nsmul, toKummerH1_eq_iff]
  refine ⟨∑ i : I, z (T.rep i), TwistedCocycle.ext (funext fun g ↦ ?_)⟩
  rw [TwistedCocycle.sub_apply, corTwistedCocycle_apply, TwistedCocycle.nsmul_apply,
    coboundaryCocycle_apply]
  have hterm : ∀ i : I,
      (χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * resTwistedCocycle H hχ z (T.transFactor g i) =
        z g + (χ g : ZMod (p ^ m)) * z (T.rep i) - z (T.rep (T.idx g i)) := fun i ↦ by
    rw [resTwistedCocycle_apply]
    have hmul : z (g * T.rep i) = z (T.rep (T.idx g i) * (T.transFactor g i : G)) :=
      congrArg z (T.mul_rep_eq g i)
    rw [z.map_mul, z.map_mul] at hmul
    linear_combination -hmul
  simp_rw [hterm]
  have hsum : (∑ i : I, z (T.rep (T.idx g i))) = ∑ j : I, z (T.rep j) :=
    Equiv.sum_comp (T.perm g) (fun j ↦ z (T.rep j))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ←
    Finset.mul_sum, hsum]
  ring
private lemma smul_finset_prod {Ω α : Type*} [CommGroup Ω] [MulDistribMulAction G Ω]
    (g : G) (s : Finset α) (f : α → Ω) : g • (∏ i ∈ s, f i) = ∏ i ∈ s, g • f i := by classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, smul_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, smul_mul', ih]
lemma prod_rep_smul_fixed {U_E Ω : Type*} [CommGroup U_E] [CommGroup Ω] [MulDistribMulAction G Ω]
    (KE : AmbientKummerExtension H U_E Ω p m) (v : U_E) (g : G) :
    g • (∏ i : I, T.rep i • KE.incl v) = ∏ i : I, T.rep i • KE.incl v := by
  rw [smul_finset_prod]
  have hstep : ∀ i : I, g • (T.rep i • KE.incl v) = T.rep (T.idx g i) • KE.incl v := fun i ↦ by
    rw [← mul_smul, T.mul_rep_eq, mul_smul]
    exact congrArg (T.rep (T.idx g i) • ·) (KE.smul_incl (T.transFactor g i) v)
  simp_rw [hstep]
  exact Equiv.prod_comp (T.perm g) (fun j ↦ T.rep j • KE.incl v)
/-- Underlying function of `galoisNorm`. -/
noncomputable def galoisNormFun {U_F U_E Ω : Type*} [CommGroup U_F] [CommGroup U_E] [CommGroup Ω]
    [MulDistribMulAction G Ω] (KF : KummerRootExtension G U_F Ω p m)
    (KE : AmbientKummerExtension H U_E Ω p m) (v : U_E) : U_F :=
  Classical.choose (Set.mem_range.mp (KF.mem_range_of_fixed _ (prod_rep_smul_fixed T KE v)))
lemma incl_galoisNormFun {U_F U_E Ω : Type*} [CommGroup U_F] [CommGroup U_E] [CommGroup Ω]
    [MulDistribMulAction G Ω] (KF : KummerRootExtension G U_F Ω p m)
    (KE : AmbientKummerExtension H U_E Ω p m) (v : U_E) :
    KF.incl (galoisNormFun T KF KE v) = ∏ i : I, T.rep i • KE.incl v :=
  Classical.choose_spec (Set.mem_range.mp (KF.mem_range_of_fixed _ (prod_rep_smul_fixed T KE v)))
/-- Algebraic Galois norm `U_E →* U_F` attached to `T : CosetTransversal G H I`. -/
noncomputable def galoisNorm {U_F U_E Ω : Type*} [CommGroup U_F] [CommGroup U_E] [CommGroup Ω]
    [MulDistribMulAction G Ω] (KF : KummerRootExtension G U_F Ω p m)
    (KE : AmbientKummerExtension H U_E Ω p m) : U_E →* U_F :=
  ⟨⟨galoisNormFun T KF KE, KF.incl_injective (by simp [incl_galoisNormFun])⟩,
    fun _ _ ↦ KF.incl_injective (by simp [incl_galoisNormFun, smul_mul', Finset.prod_mul_distrib])⟩
@[scoped simp] lemma incl_galoisNorm {U_F U_E Ω : Type*} [CommGroup U_F] [CommGroup U_E] [CommGroup
    Ω] [MulDistribMulAction G Ω] (KF : KummerRootExtension G U_F Ω p m)
    (KE : AmbientKummerExtension H U_E Ω p m) (v : U_E) :
    KF.incl (galoisNorm T KF KE v) = ∏ i : I, T.rep i • KE.incl v := incl_galoisNormFun T KF KE v
private lemma zetaPow_finset_sum {U Ω : Type*} [CommGroup U] [CommGroup Ω] [MulDistribMulAction G Ω]
    (K : AmbientKummerExtension G U Ω p m) {α : Type*} (s : Finset α) (f : α → ZMod (p ^ m)) :
    K.zetaPow (∑ i ∈ s, f i) = ∏ i ∈ s, K.zetaPow (f i) := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, K.zetaPow_add, ih]
theorem kummerClass_galoisNorm_eq_cor {U_F U_E Ω : Type*} [CommGroup U_F] [CommGroup U_E]
    [CommGroup Ω] [MulDistribMulAction G Ω]
    (KF : KummerRootExtension G U_F Ω p m) (KE : AmbientKummerExtension H U_E Ω p m)
    (hχ : ∀ h : H, (KE.χ h : ZMod (p ^ m)) = (KF.χ h.1 : ZMod (p ^ m)))
    (hζ : KE.zetaHom = KF.zetaHom) (v : U_E) :
    KF.kummerClass (Additive.ofMul (galoisNorm T KF KE v)) =
      corKummerH1 T hχ (KE.kummerClass (Additive.ofMul v)) := by
  let β : Ω := ∏ i : I, T.rep i • KE.rootChoice v
  have hβ_pow : β ^ (p ^ m) = KF.incl (galoisNorm T KF KE v) := by
    dsimp only [β]
    rw [incl_galoisNorm, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← smul_pow', KE.rootChoice_pow]
  change KF.toAmbientKummerExtension.kummerClassRaw (galoisNorm T KF KE v) =
    corKummerH1 T hχ (toKummerH1 KE.χ (KE.kummerCocycle v))
  rw [corKummerH1_toKummerH1, KF.toAmbientKummerExtension.kummerClassRaw_eq_of_root hβ_pow
    (corTwistedCocycle T hχ (KE.kummerCocycle v))]
  intro g
  have hgβ : g • β = (∏ i : I, KF.toAmbientKummerExtension.zetaPow
      ((KF.χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * KE.kummerCoeff v (T.transFactor g i))) * β := by
    dsimp only [β]
    rw [smul_finset_prod]
    have hfactor : ∀ i : I, g • (T.rep i • KE.rootChoice v) = KF.toAmbientKummerExtension.zetaPow
          ((KF.χ (T.rep (T.idx g i)) : ZMod (p ^ m)) * KE.kummerCoeff v (T.transFactor g i)) *
          (T.rep (T.idx g i) • KE.rootChoice v) := fun i ↦ by
      have hsmul : (T.transFactor g i : G) • KE.rootChoice v =
          KE.zetaPow (KE.kummerCoeff v (T.transFactor g i)) * KE.rootChoice v :=
        KE.smul_rootChoice_eq v (T.transFactor g i)
      rw [← mul_smul, T.mul_rep_eq, mul_smul, hsmul]
      have hζ_eq : KE.zetaPow (KE.kummerCoeff v (T.transFactor g i)) =
          KF.toAmbientKummerExtension.zetaPow (KE.kummerCoeff v (T.transFactor g i)) := by
        simp [AmbientKummerExtension.zetaPow, hζ]
      rw [hζ_eq, smul_mul', KF.toAmbientKummerExtension.smul_zetaPow]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (Equiv.prod_comp (T.perm g) (fun j ↦ T.rep j • KE.rootChoice v))
  rw [hgβ, mul_inv_cancel_right, corTwistedCocycle_apply, zetaPow_finset_sum
    KF.toAmbientKummerExtension]
  rfl
end CorestrictionAndNorm
/-! ### Concrete mod-$3$ and mod-$5$ ground towers and sharpness counterexamples -/
/-- Multiplicative cyclic group of order `n` (`Multiplicative (ZMod n)`). -/
abbrev MulZMod (n : ℕ) : Type := Multiplicative (ZMod n)
/-- Multiplicative root-extraction group `Multiplicative (ℤ × ZMod n)`. -/
abbrev MulIntZMod (n : ℕ) : Type := Multiplicative (ℤ × ZMod n)
/-- Multiplicative shearing module over `ZMod N` with `MulZMod q` acting via `s`. -/
@[scoped ext] structure ShearModule (q N s : ℕ) where
  /-- Underlying additive residue in `ZMod N`. -/
  res : ZMod N
namespace ShearModule
variable {q N s : ℕ}
/-- Identity element. -/ scoped instance instOne : One (ShearModule q N s) := ⟨⟨0⟩⟩
/-- Product. -/ scoped instance instMul : Mul (ShearModule q N s) := ⟨fun x y ↦ ⟨x.res + y.res⟩⟩
/-- Inverse. -/ scoped instance instInv : Inv (ShearModule q N s) := ⟨fun x ↦ ⟨-x.res⟩⟩
/-- Division. -/ scoped instance instDiv : Div (ShearModule q N s) := ⟨fun x y ↦ ⟨x.res - y.res⟩⟩
@[scoped simp] lemma one_res : (1 : ShearModule q N s).res = 0 := rfl
@[scoped simp] lemma mul_res (x y : ShearModule q N s) : (x * y).res = x.res + y.res := rfl
/-- Commutative group law. -/ scoped instance instCommGroup : CommGroup (ShearModule q N s) where
  mul_assoc a b c := ShearModule.ext (add_assoc a.res b.res c.res)
  one_mul a := ShearModule.ext (zero_add a.res)
  mul_one a := ShearModule.ext (add_zero a.res)
  npow := npowRec
  zpow := zpowRec
  inv_mul_cancel a := ShearModule.ext (neg_add_cancel a.res)
  div_eq_mul_inv a b := ShearModule.ext (sub_eq_add_neg a.res b.res)
  mul_comm a b := ShearModule.ext (add_comm a.res b.res)
@[scoped simp] lemma npow_res (x : ShearModule q N s) (n : ℕ) : (x ^ n).res = n • x.res := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, one_res]
  | succ k ih => rw [pow_succ, mul_res, ih, succ_nsmul]
/-- Shearing scalar `(a.val : ZMod N) * (s : ZMod N)` when `0 < q ∧ N ∣ q * s ∧ N ∣ s * s`. -/
def shearCoeff (q N s : ℕ) (a : ZMod q) : ZMod N :=
  if 0 < q ∧ N ∣ q * s ∧ N ∣ s * s then (a.val : ZMod N) * (s : ZMod N) else 0
/-- Shearing action. -/ scoped instance instSMul : SMul (MulZMod q) (ShearModule q N s) :=
  ⟨fun g w ↦ ⟨w.res + shearCoeff q N s (Multiplicative.toAdd g) * w.res⟩⟩
@[scoped simp] lemma smul_res (g : MulZMod q) (w : ShearModule q N s) :
    (g • w).res = w.res + shearCoeff q N s (Multiplicative.toAdd g) * w.res := rfl
private lemma shearCoeff_zero (q N s : ℕ) : shearCoeff q N s 0 = 0 := by simp [shearCoeff]
private lemma shearCoeff_add (q N s : ℕ) (a b : ZMod q) :
    shearCoeff q N s (a + b) = shearCoeff q N s a + shearCoeff q N s b := by
  unfold shearCoeff
  split_ifs with hcond
  · exact zmod_val_mul_add hcond.1 hcond.2.1 a b
  · simp
private lemma shearCoeff_mul_shearCoeff (q N s : ℕ) (a b : ZMod q) :
    shearCoeff q N s a * shearCoeff q N s b = 0 := by
  unfold shearCoeff
  split_ifs with hcond
  · have hss : ((s * s : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff (s * s) N).mpr hcond.2.2
    rw [Nat.cast_mul] at hss
    linear_combination (a.val : ZMod N) * (b.val : ZMod N) * hss
  · simp
/-- Multiplicative distributive shearing action of `MulZMod q` on `ShearModule q N s`. -/
scoped instance instMulDistribMulAction : MulDistribMulAction (MulZMod q) (ShearModule q N s) where
  one_smul w := ShearModule.ext (by rw [smul_res, toAdd_one, shearCoeff_zero, zero_mul, add_zero])
  mul_smul g h w := ShearModule.ext (by
    rw [smul_res, smul_res, smul_res, toAdd_mul, shearCoeff_add]
    linear_combination
      -w.res * shearCoeff_mul_shearCoeff q N s (Multiplicative.toAdd g) (Multiplicative.toAdd h))
  smul_mul g w₁ w₂ := ShearModule.ext (by
    simp only [smul_res, mul_res]
    ring)
  smul_one g := ShearModule.ext (by simp)
end ShearModule
open scoped ShearModule
/-- Multiplicative scaling homomorphism `MulZMod d →* ShearModule q N s`. -/
def shearScaleMonoidHom (q d k N s : ℕ) (hd : 0 < d) (hN : N = d * k) :
    MulZMod d →* ShearModule q N s :=
  ⟨⟨fun u ↦ ⟨scaleZModHom d k N hd hN (Multiplicative.toAdd u)⟩, ShearModule.ext (map_zero _)⟩,
    fun u v ↦ ShearModule.ext (map_add _ (Multiplicative.toAdd u) (Multiplicative.toAdd v))⟩
@[scoped simp] lemma shearScaleMonoidHom_res (q d k N s : ℕ) (hd : 0 < d) (hN : N = d * k)
    (u : MulZMod d) :
    (shearScaleMonoidHom q d k N s hd hN u).res =
      ((Multiplicative.toAdd u).val : ZMod N) * (k : ZMod N) := rfl
lemma shearScale_smul_eq (q d k N s : ℕ) (hd : 0 < d) (hN : N = d * k) (hsk : N ∣ s * k)
    (g : MulZMod q) (u : MulZMod d) :
    g • shearScaleMonoidHom q d k N s hd hN u = shearScaleMonoidHom q d k N s hd hN u := by
  ext
  rw [ShearModule.smul_res, shearScaleMonoidHom_res]
  unfold ShearModule.shearCoeff
  split_ifs
  · have hsk_zero : ((s * k : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff (s * k) N).mpr hsk
    rw [Nat.cast_mul] at hsk_zero
    linear_combination ((Multiplicative.toAdd g).val : ZMod N) *
      ((Multiplicative.toAdd u).val : ZMod N) * hsk_zero
  · simp
/-- Common ambient shearing extension on `U = MulZMod d`. -/
def ambientShearExtension (p m d s : ℕ) (hq : 1 < p ^ m) (hd : 0 < d) (hs1 : d * p ^ m ∣ s * p ^ m)
    (hs2 : d * p ^ m ∣ s * d) : AmbientKummerExtension (MulZMod (p ^ m)) (MulZMod d)
      (ShearModule (p ^ m) (d * p ^ m) s) p m where
  incl := shearScaleMonoidHom (p ^ m) d (p ^ m) (d * p ^ m) s hd rfl
  incl_injective _ _ huv := Multiplicative.toAdd.injective
    (scaleZModHom_injective hd (Nat.zero_lt_of_lt hq) rfl (congrArg ShearModule.res huv))
  smul_incl := shearScale_smul_eq (p ^ m) d (p ^ m) (d * p ^ m) s hd rfl hs1
  χ := 1
  zetaHom := shearScaleMonoidHom (p ^ m) (p ^ m) d (d * p ^ m) s (Nat.zero_lt_of_lt hq)
    (mul_comm d (p ^ m))
  zetaHom_injective _ _ hab := Multiplicative.toAdd.injective
    (scaleZModHom_injective (Nat.zero_lt_of_lt hq) hd (mul_comm d (p ^ m))
      (congrArg ShearModule.res hab))
  smul_zetaHom g a := by
    rw [MonoidHom.one_apply, Units.val_one, one_mul]
    exact shearScale_smul_eq (p ^ m) (p ^ m) d (d * p ^ m) s
      (Nat.zero_lt_of_lt hq) (mul_comm d (p ^ m)) hs2 g (Multiplicative.ofAdd a)
  pow_eq_one_iff w := by
    rw [ShearModule.ext_iff, ShearModule.npow_res, ShearModule.one_res,
      nsmul_eq_zero_iff_exists_scaleZModHom (Nat.zero_lt_of_lt hq) hd (mul_comm d (p ^ m))]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ShearModule.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, congrArg ShearModule.res ha⟩⟩
  rootChoice u := ⟨((Multiplicative.toAdd u).val : ZMod (d * p ^ m))⟩
  rootChoice_pow u := ShearModule.ext (by
    rw [ShearModule.npow_res, shearScaleMonoidHom_res, nsmul_eq_mul]
    dsimp only
    ring)
/-- General Hilbert-90 shearing Kummer root extension when `s = d` and `p ^ m ∣ d`. -/
def generalShearExtension (p m d : ℕ) (hq : 1 < p ^ m) (hd : 0 < d) (hdvd : p ^ m ∣ d) :
    KummerRootExtension (MulZMod (p ^ m)) (MulZMod d) (ShearModule (p ^ m) (d * p ^ m) d) p m where
  toAmbientKummerExtension :=
    ambientShearExtension p m d d hq hd (dvd_refl _) (mul_dvd_mul_left d hdvd)
  mem_range_of_fixed w hw := by
    have hw1 := congrArg ShearModule.res (hw (Multiplicative.ofAdd 1))
    have hcond : 0 < p ^ m ∧ d * p ^ m ∣ p ^ m * d ∧ d * p ^ m ∣ d * d :=
      ⟨Nat.zero_lt_of_lt hq, dvd_of_eq (mul_comm d (p ^ m)), mul_dvd_mul_left d hdvd⟩
    have hfact : Fact (1 < p ^ m) := ⟨hq⟩
    simp only [ShearModule.smul_res, toAdd_ofAdd, ShearModule.shearCoeff, hcond, and_self,
      ↓reduceIte, ZMod.val_one, Nat.cast_one, one_mul] at hw1
    obtain ⟨u, hu⟩ := (nsmul_eq_zero_iff_exists_scaleZModHom hd (Nat.zero_lt_of_lt hq) rfl
      w.res).mp (by
        rw [nsmul_eq_mul]
        exact add_eq_left.mp hw1)
    exact ⟨Multiplicative.ofAdd u, ShearModule.ext hu⟩
/-- Concrete cyclic shearing Kummer root extension on `U = MulZMod (p ^ m)`. -/
def cyclicShearExtension (p m : ℕ) (hq : 1 < p ^ m) : KummerRootExtension (MulZMod (p ^ m))
    (MulZMod (p ^ m)) (ShearModule (p ^ m) (p ^ m * p ^ m) (p ^ m)) p m :=
  generalShearExtension p m (p ^ m) hq (Nat.zero_lt_of_lt hq) (dvd_refl _)
/-- Concrete mod-$3$ cyclic shearing Kummer root extension at level `m + 1`. -/
def cyclicModThreeExtension (m : ℕ) : KummerRootExtension (MulZMod (3 ^ (m + 1)))
    (MulZMod (3 ^ (m + 1))) (ShearModule (3 ^ (m + 1)) (3 ^ (m + 1) * 3 ^ (m + 1)) (3 ^ (m + 1))) 3
    (m + 1) := cyclicShearExtension 3 (m + 1) (Nat.one_lt_pow (Nat.succ_ne_zero m) (by decide))
/-- Concrete mod-$5$ cyclic shearing Kummer root extension at level `m + 1`. -/
def cyclicModFiveExtension (m : ℕ) : KummerRootExtension (MulZMod (5 ^ (m + 1)))
    (MulZMod (5 ^ (m + 1))) (ShearModule (5 ^ (m + 1)) (5 ^ (m + 1) * 5 ^ (m + 1)) (5 ^ (m + 1))) 5
    (m + 1) := cyclicShearExtension 5 (m + 1) (Nat.one_lt_pow (Nat.succ_ne_zero m) (by decide))
/-- Deep shearing Kummer root extension on `U = MulZMod (p ^ m * p ^ m)`. -/
def deepShearExtension (p m : ℕ) (hq : 1 < p ^ m) : KummerRootExtension (MulZMod (p ^ m))
    (MulZMod (p ^ m * p ^ m)) (ShearModule (p ^ m) ((p ^ m * p ^ m) * p ^ m) (p ^ m * p ^ m)) p m :=
  generalShearExtension p m (p ^ m * p ^ m) hq
    (Nat.mul_pos (Nat.zero_lt_of_lt hq) (Nat.zero_lt_of_lt hq)) (dvd_mul_right (p ^ m) (p ^ m))
/-- Concrete mod-$3$ deep shearing Kummer root extension at level `m + 1`. -/
def deepModThreeExtension (m : ℕ) : KummerRootExtension (MulZMod (3 ^ (m + 1)))
    (MulZMod (3 ^ (m + 1) * 3 ^ (m + 1)))
    (ShearModule (3 ^ (m + 1)) ((3 ^ (m + 1) * 3 ^ (m + 1)) * 3 ^ (m + 1))
      (3 ^ (m + 1) * 3 ^ (m + 1))) 3 (m + 1) :=
  deepShearExtension 3 (m + 1) (Nat.one_lt_pow (Nat.succ_ne_zero m) (by decide))
private lemma cyclicShearExtension_kummerCoeff (p m : ℕ) (hq : 1 < p ^ m) (u g : MulZMod (p ^ m)) :
    (cyclicShearExtension p m hq).kummerCoeff u g =
      Multiplicative.toAdd u * Multiplicative.toAdd g := by
  rw [(cyclicShearExtension p m hq).kummerCoeff_eq_iff]
  ext
  have hcond : 0 < p ^ m ∧ p ^ m * p ^ m ∣ p ^ m * p ^ m ∧ p ^ m * p ^ m ∣ p ^ m * p ^ m :=
    ⟨Nat.zero_lt_of_lt hq, dvd_refl _, dvd_refl _⟩
  change scaleZModHom (p ^ m) (p ^ m) (p ^ m * p ^ m) (Nat.zero_lt_of_lt hq)
      (mul_comm (p ^ m) (p ^ m)) (Multiplicative.toAdd u * Multiplicative.toAdd g) =
    (((Multiplicative.toAdd u).val : ZMod (p ^ m * p ^ m)) +
      ShearModule.shearCoeff (p ^ m) (p ^ m * p ^ m) (p ^ m) (Multiplicative.toAdd g) *
        ((Multiplicative.toAdd u).val : ZMod (p ^ m * p ^ m))) +
      -((Multiplicative.toAdd u).val : ZMod (p ^ m * p ^ m))
  simp only [ShearModule.shearCoeff, hcond, and_self, ↓reduceIte]
  have hnz : NeZero (p ^ m) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hq)⟩
  have hcast_prod : (Multiplicative.toAdd u * Multiplicative.toAdd g : ZMod (p ^ m)) =
      (((Multiplicative.toAdd u).val * (Multiplicative.toAdd g).val : ℤ) : ZMod (p ^ m)) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [hcast_prod, scaleZModHom_intCast]
  simp only [Int.cast_mul, Int.cast_natCast]
  ring
theorem cyclicShear_kummerClass_surjective (p m : ℕ) (hq : 1 < p ^ m) :
    Function.Surjective (cyclicShearExtension p m hq).kummerClass := by
  intro x
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨Additive.ofMul (Multiplicative.ofAdd (z (Multiplicative.ofAdd 1))), ?_⟩
  rw [AmbientKummerExtension.kummerClass_ofMul]
  refine congrArg (toKummerH1 _) (TwistedCocycle.ext (funext fun g ↦ ?_))
  rw [AmbientKummerExtension.kummerCocycle_apply, cyclicShearExtension_kummerCoeff, toAdd_ofAdd]
  have hz_hom : ∀ n : ℕ, z (Multiplicative.ofAdd (n : ZMod (p ^ m))) =
      n • z (Multiplicative.ofAdd 1) := fun n ↦ by
    induction n with
    | zero => rw [Nat.cast_zero, ofAdd_zero, z.map_one, zero_nsmul]
    | succ k ih =>
      rw [Nat.cast_succ, ofAdd_add, z.map_mul, ih]
      change k • z (Multiplicative.ofAdd 1) +
        ((1 : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * z (Multiplicative.ofAdd 1) = _
      rw [Units.val_one, one_mul, succ_nsmul]
  have hnz : NeZero (p ^ m) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hq)⟩
  conv_rhs => rw [← ofAdd_toAdd g, ← ZMod.natCast_zmod_val (Multiplicative.toAdd g)]
  rw [hz_hom, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
/-- Explicit additive group isomorphism `Additive (U ⧸ U^(p^m)) ≃+ KummerH1`. -/
noncomputable def cyclicShearQuotientEquiv (p m : ℕ) (hq : 1 < p ^ m) :
    Additive (MulZMod (p ^ m) ⧸ powSubgroup (MulZMod (p ^ m)) (p ^ m)) ≃+
      KummerH1 (MulZMod (p ^ m)) p m (cyclicShearExtension p m hq).χ :=
  AddEquiv.ofBijective (cyclicShearExtension p m hq).kummerQuotientHom
    ⟨(cyclicShearExtension p m hq).kummerQuotientHom_injective, fun y ↦ by
      obtain ⟨x, rfl⟩ := cyclicShear_kummerClass_surjective p m hq y
      exact ⟨Additive.ofMul (QuotientGroup.mk (Additive.toMul x)), by
        rw [KummerRootExtension.kummerQuotientHom_mk, ofMul_toMul]⟩⟩
/-- Non-abelian dihedral Kummer Galois group `ℤ ⋊ ℤˣ`. -/
@[scoped ext] structure DihedralKummerGroup where
  /-- Cyclotomic sign component `ε ∈ ℤˣ`. -/
  sign : ℤˣ
  /-- Kummer translation component `t ∈ ℤ`. -/
  shift : ℤ
namespace DihedralKummerGroup
/-- Identity element. -/ scoped instance instOne : One DihedralKummerGroup := ⟨⟨1, 0⟩⟩
/-- Semidirect multiplication. -/ scoped instance instMul : Mul DihedralKummerGroup :=
  ⟨fun g h ↦ ⟨g.sign * h.sign, g.shift + (g.sign : ℤ) * h.shift⟩⟩
/-- Semidirect inverse. -/ scoped instance instInv : Inv DihedralKummerGroup :=
  ⟨fun g ↦ ⟨g.sign⁻¹, -(↑g.sign⁻¹ : ℤ) * g.shift⟩⟩
@[scoped simp] lemma one_sign : (1 : DihedralKummerGroup).sign = 1 := rfl
@[scoped simp] lemma one_shift : (1 : DihedralKummerGroup).shift = 0 := rfl
@[scoped simp] lemma mul_sign (g h : DihedralKummerGroup) : (g * h).sign = g.sign * h.sign := rfl
@[scoped simp] lemma mul_shift (g h : DihedralKummerGroup) :
    (g * h).shift = g.shift + (g.sign : ℤ) * h.shift := rfl
/-- Semidirect group law. -/ scoped instance instGroup : Group DihedralKummerGroup where
  mul_assoc a b c := DihedralKummerGroup.ext (mul_assoc a.sign b.sign c.sign) (by
    simp only [mul_shift, mul_sign, Units.val_mul]
    ring)
  one_mul a := DihedralKummerGroup.ext (one_mul a.sign) (by simp [one_sign, one_shift])
  mul_one a := DihedralKummerGroup.ext (mul_one a.sign) (by simp [one_shift])
  inv_mul_cancel a := DihedralKummerGroup.ext (inv_mul_cancel a.sign) (by
    change -(↑a.sign⁻¹ : ℤ) * a.shift + (↑a.sign⁻¹ : ℤ) * a.shift = 0
    ring)
/-- Dihedral action of `DihedralKummerGroup` on `MulIntZMod n`. -/
scoped instance instSMulRoot (n : ℕ) : SMul DihedralKummerGroup (MulIntZMod n) :=
  ⟨fun g w ↦ Multiplicative.ofAdd ((Multiplicative.toAdd w).1,
    ((g.sign : ℤ) : ZMod n) * (Multiplicative.toAdd w).2 +
      ((g.shift * (Multiplicative.toAdd w).1 : ℤ) : ZMod n))⟩
@[scoped simp] lemma toAdd_smul_fst {n : ℕ} (g : DihedralKummerGroup) (w : MulIntZMod n) :
    (Multiplicative.toAdd (g • w)).1 = (Multiplicative.toAdd w).1 := rfl
@[scoped simp] lemma toAdd_smul_snd {n : ℕ} (g : DihedralKummerGroup) (w : MulIntZMod n) :
    (Multiplicative.toAdd (g • w)).2 = ((g.sign : ℤ) : ZMod n) * (Multiplicative.toAdd w).2 +
      ((g.shift * (Multiplicative.toAdd w).1 : ℤ) : ZMod n) := rfl
/-- Multiplicative distributive action of `DihedralKummerGroup` on `MulIntZMod n`. -/
scoped instance instMulDistribMulActionRoot (n : ℕ) :
    MulDistribMulAction DihedralKummerGroup (MulIntZMod n) where
  one_smul w := Multiplicative.toAdd.injective (Prod.ext rfl (by simp))
  mul_smul g h w := Multiplicative.toAdd.injective (Prod.ext rfl (by
    simp only [toAdd_smul_snd, toAdd_smul_fst, mul_sign, mul_shift, Units.val_mul]
    push_cast
    ring))
  smul_mul g w₁ w₂ := Multiplicative.toAdd.injective (Prod.ext rfl (by
    simp only [toAdd_smul_snd, toAdd_mul, Prod.fst_add, Prod.snd_add]
    push_cast
    ring))
  smul_one g := Multiplicative.toAdd.injective (Prod.ext rfl (by simp))
end DihedralKummerGroup
open scoped DihedralKummerGroup
/-- Sign projection homomorphism `DihedralKummerGroup →* ℤˣ`. -/
def dihedralSignHom : DihedralKummerGroup →* ℤˣ := ⟨⟨DihedralKummerGroup.sign, rfl⟩, fun _ _ ↦ rfl⟩
/-- Mod-$p^m$ cyclotomic sign character on `DihedralKummerGroup` (`(ε, t) ↦ ε mod p^m`). -/
def dihedralCyclotomicChar (p m : ℕ) : DihedralKummerGroup →* (ZMod (p ^ m))ˣ :=
  (Units.map (Int.castRingHom (ZMod (p ^ m))).toMonoidHom).comp dihedralSignHom
/-- Galois Kummer root extension on `MulIntZMod (p ^ m)` for odd `p ≥ 3`. -/
def dihedralKummerExtension (p : ℕ) (hp_gt : 1 < p) (hp_odd : Odd p) (m : ℕ) :
    KummerRootExtension DihedralKummerGroup (Multiplicative ℤ) (MulIntZMod (p ^ m)) p m where
  incl := ⟨⟨fun u ↦ Multiplicative.ofAdd ((p ^ m : ℤ) * Multiplicative.toAdd u, 0), by simp⟩,
    fun u v ↦ Multiplicative.toAdd.injective (Prod.ext (by
      simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add]
      ring) (by simp))⟩
  incl_injective u v huv := by
    have hpz : (p ^ m : ℤ) ≠ 0 :=
      pow_ne_zero m (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hp_gt)))
    exact Multiplicative.toAdd.injective
      (mul_left_cancel₀ hpz (congrArg Prod.fst (congrArg Multiplicative.toAdd huv)))
  smul_incl g u := Multiplicative.toAdd.injective (Prod.ext rfl (by
    change ((g.sign : ℤ) : ZMod (p ^ m)) * 0 +
      ((g.shift * ((p ^ m : ℤ) * Multiplicative.toAdd u) : ℤ) : ZMod (p ^ m)) = 0
    push_cast
    have hpm : ((p : ZMod (p ^ m)) ^ m) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hpm]
    ring))
  χ := dihedralCyclotomicChar p m
  zetaHom := ⟨⟨fun a ↦ Multiplicative.ofAdd (0, Multiplicative.toAdd a), rfl⟩,
    fun _ _ ↦ Multiplicative.toAdd.injective (Prod.ext (by simp) rfl)⟩
  zetaHom_injective _ _ hab :=
    Multiplicative.toAdd.injective (congrArg Prod.snd (congrArg Multiplicative.toAdd hab))
  smul_zetaHom g a := Multiplicative.toAdd.injective
    (Prod.ext rfl (by simp [dihedralCyclotomicChar, dihedralSignHom]))
  pow_eq_one_iff w := by
    have hpz : ((p ^ m : ℕ) : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_of_lt hp_gt)))
    constructor
    · intro hw
      have hfst : (p ^ m) • (Multiplicative.toAdd w).1 = 0 :=
        congrArg Prod.fst (by simpa [toAdd_pow] using congrArg Multiplicative.toAdd hw)
      rw [nsmul_eq_mul] at hfst
      exact ⟨(Multiplicative.toAdd w).2, Multiplicative.toAdd.injective
        (Prod.ext ((mul_eq_zero.mp hfst).resolve_left hpz).symm rfl)⟩
    · rintro ⟨a, rfl⟩
      change Multiplicative.ofAdd (0, a) ^ (p ^ m) = 1
      rw [← ofAdd_nsmul, ofAdd_eq_one, Prod.smul_mk, smul_zero, nsmul_eq_mul, ZMod.natCast_self,
        zero_mul]
      rfl
  rootChoice u := Multiplicative.ofAdd (Multiplicative.toAdd u, 0)
  rootChoice_pow _ := Multiplicative.toAdd.injective (Prod.ext (by simp) (by simp))
  mem_range_of_fixed w hw := by
    have hconj := congrArg (fun x ↦ (Multiplicative.toAdd x).2) (hw ⟨-1, 0⟩)
    simp only [DihedralKummerGroup.toAdd_smul_snd, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_mul, zero_mul, Int.cast_zero, add_zero] at hconj
    have htwo : (2 : ZMod (p ^ m)) * (Multiplicative.toAdd w).2 = 0 := by linear_combination -hconj
    have hunit2 : IsUnit (2 : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime 2 (p ^ m)).mpr
        (Nat.Coprime.pow_right m (Nat.coprime_two_left.mpr hp_odd))
    have htors : (Multiplicative.toAdd w).2 = 0 := hunit2.mul_right_eq_zero.mp htwo
    have htrans := congrArg (fun x ↦ (Multiplicative.toAdd x).2) (hw ⟨1, 1⟩)
    simp only [DihedralKummerGroup.toAdd_smul_snd, htors, mul_zero, zero_add, one_mul] at htrans
    obtain ⟨u0, hu0⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (Multiplicative.toAdd w).1 (p ^ m)).mp htrans
    exact ⟨Multiplicative.ofAdd u0,
      Multiplicative.toAdd.injective (Prod.ext (by simp [hu0]) htors.symm)⟩
/-- Concrete mod-$3$ dihedral Kummer root extension at level `m`. -/
def dihedralModThreeExtension (m : ℕ) : KummerRootExtension DihedralKummerGroup (Multiplicative ℤ)
    (MulIntZMod (3 ^ m)) 3 m := dihedralKummerExtension 3 (by decide) ⟨1, rfl⟩ m
/-- Concrete mod-$5$ dihedral Kummer root extension at level `m`. -/
def dihedralModFiveExtension (m : ℕ) : KummerRootExtension DihedralKummerGroup (Multiplicative ℤ)
    (MulIntZMod (5 ^ m)) 5 m := dihedralKummerExtension 5 (by decide) ⟨2, rfl⟩ m
/-- Projective $p$-adic dihedral Kummer tower for any odd integer `p ≥ 3`. -/
def dihedralKummerTower (p : ℕ) (hp_gt : 1 < p) (hp_odd : Odd p) :
    KummerTower DihedralKummerGroup (Multiplicative ℤ) (fun m ↦ MulIntZMod (p ^ m)) p where
  p_pos := Nat.zero_lt_of_lt hp_gt
  extAt m := dihedralKummerExtension p hp_gt hp_odd m
  embed {m m'} hm :=
    { toFun := fun w ↦ Multiplicative.ofAdd ((p ^ (m' - m) : ℤ) * (Multiplicative.toAdd w).1,
        scaleZModHom (p ^ m) (p ^ (m' - m)) (p ^ m') (Nat.pow_pos (Nat.zero_lt_of_lt hp_gt))
          (by rw [← pow_add, Nat.add_sub_of_le hm]) (Multiplicative.toAdd w).2)
      map_one' := Multiplicative.toAdd.injective (Prod.ext (by simp) (map_zero _))
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (Prod.ext (by
        simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add]
        ring) (map_add _ _ _)) }
  embed_injective {m m'} hm _ _ hxy := by
    have hp_pos : 0 < p := Nat.zero_lt_of_lt hp_gt
    have hpz : (p ^ (m' - m) : ℤ) ≠ 0 :=
      pow_ne_zero (m' - m) (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hp_pos))
    exact Multiplicative.toAdd.injective (Prod.ext
      (mul_left_cancel₀ hpz (congrArg (fun z ↦ (Multiplicative.toAdd z).1) hxy))
      (scaleZModHom_injective (Nat.pow_pos hp_pos) (Nat.pow_pos hp_pos)
        (by rw [← pow_add, Nat.add_sub_of_le hm])
        (congrArg (fun z ↦ (Multiplicative.toAdd z).2) hxy)))
  embed_smul {m m'} hm g w := Multiplicative.toAdd.injective (Prod.ext rfl (by
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, DihedralKummerGroup.toAdd_smul_snd,
      DihedralKummerGroup.toAdd_smul_fst]
    have heps : ((g.sign : ℤ) : ZMod (p ^ m)) * (Multiplicative.toAdd w).2 =
        (g.sign : ℤ) • (Multiplicative.toAdd w).2 := (zsmul_eq_mul _ _).symm
    rw [map_add, heps, map_zsmul, zsmul_eq_mul, scaleZModHom_intCast]
    simp only [Int.cast_mul, Int.cast_natCast, ← Nat.cast_pow]
    ring))
  embed_incl {m m'} hm u := Multiplicative.toAdd.injective (Prod.ext (by
    dsimp only [dihedralKummerExtension, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]) (map_zero _))
  compat_χ {m m'} _ g := map_intCast (zmodReduce p _) (g.sign : ℤ)
  compat_zeta {m m'} hm a' := Multiplicative.toAdd.injective (Prod.ext (by
    rw [toAdd_pow]
    exact (nsmul_zero _).trans (mul_zero _).symm) (by
    rw [toAdd_pow]
    change (p ^ (m' - m)) • a' =
      scaleZModHom (p ^ m) (p ^ (m' - m)) (p ^ m') _ _ (zmodReduce p hm a')
    have hnz : NeZero (p ^ m') := ⟨Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_of_lt hp_gt))⟩
    have ha'_eq : a' = ((a'.val : ℤ) : ZMod (p ^ m')) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    conv_rhs => rw [ha'_eq, map_intCast]
    rw [scaleZModHom_intCast, nsmul_eq_mul, ← ha'_eq, mul_comm]))
/-- Concrete mod-$3$ projective $p$-adic dihedral Kummer tower. -/
def modThreeKummerTower : KummerTower DihedralKummerGroup (Multiplicative ℤ) (fun m ↦ MulIntZMod (3
    ^ m)) 3 := dihedralKummerTower 3 (by decide) ⟨1, rfl⟩
/-- Concrete mod-$5$ projective $p$-adic dihedral Kummer tower. -/
def modFiveKummerTower : KummerTower DihedralKummerGroup (Multiplicative ℤ) (fun m ↦ MulIntZMod (5 ^
    m)) 5 := dihedralKummerTower 5 (by decide) ⟨2, rfl⟩
private lemma dihedralPadic_gen_ne_zero (p : ℕ) (hp_gt : 1 < p) (hp_odd : Odd p) :
    padicKummerMap (dihedralKummerTower p hp_gt hp_odd)
      (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))) ≠ 0 := by
  rw [ne_eq, padicKummerMap_eq_zero_iff]
  intro hall
  obtain ⟨v, hv⟩ := hall 1
  have h1 : (p : ℤ) * Multiplicative.toAdd v = 1 := by
    simpa [toAdd_pow] using congrArg Multiplicative.toAdd hv
  have hp1 := Int.eq_one_or_neg_one_of_mul_eq_one h1
  omega
theorem padicKummerMap_modThree_gen_ne_zero : padicKummerMap modThreeKummerTower (Additive.ofMul
    (Multiplicative.ofAdd (1 : ℤ))) ≠ 0 := dihedralPadic_gen_ne_zero 3 (by decide) ⟨1, rfl⟩
theorem padicKummerMap_modFive_gen_ne_zero : padicKummerMap modFiveKummerTower (Additive.ofMul
    (Multiplicative.ofAdd (1 : ℤ))) ≠ 0 := dihedralPadic_gen_ne_zero 5 (by decide) ⟨2, rfl⟩
/-- Concrete index-$3$ coset transversal of `⊥` inside `MulZMod 3`. -/
def modThreeTrivialTransversal : CosetTransversal (MulZMod 3) ⊥ (MulZMod 3) :=
  ⟨fun x ↦ x, (· * ·), one_mul, mul_assoc, fun _ _ ↦ by
    rw [Subgroup.mem_bot, mul_inv_rev, inv_mul_cancel_right, inv_mul_cancel]⟩
/-- Concrete index-$5$ coset transversal of `⊥` inside `MulZMod 5`. -/
def modFiveTrivialTransversal : CosetTransversal (MulZMod 5) ⊥ (MulZMod 5) :=
  ⟨fun x ↦ x, (· * ·), one_mul, mul_assoc, fun _ _ ↦ by
    rw [Subgroup.mem_bot, mul_inv_rev, inv_mul_cancel_right, inv_mul_cancel]⟩
theorem torsion_divisible_vs_nondivisible_quotient_sharpness (q : ℕ) (hq : 1 < q) :
    ∃ u_div u_ndiv : Multiplicative (ZMod q × ZMod (q * q)),
      u_div ≠ 1 ∧ u_ndiv ≠ 1 ∧ u_div ^ q = 1 ∧ u_ndiv ^ q = 1 ∧
        QuotientGroup.mk' (powSubgroup _ q) u_div = 1 ∧
        QuotientGroup.mk' (powSubgroup _ q) u_ndiv ≠ 1 := by
  have hfact_q : Fact (1 < q) := ⟨hq⟩
  refine ⟨Multiplicative.ofAdd (0, (q : ZMod (q * q))), Multiplicative.ofAdd (1, 0), ?_,
    fun h1 ↦ one_ne_zero (congrArg Prod.fst (Multiplicative.ofAdd.injective h1)), ?_, ?_, ?_, ?_⟩
  · intro h1
    have hle := Nat.le_of_dvd (Nat.zero_lt_of_lt hq) ((ZMod.natCast_eq_zero_iff q (q * q)).mp
      (congrArg Prod.snd (Multiplicative.ofAdd.injective h1)))
    nlinarith
  · rw [← ofAdd_nsmul, ofAdd_eq_one, Prod.smul_mk, smul_zero, nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_self]
    rfl
  · rw [← ofAdd_nsmul, ofAdd_eq_one, Prod.smul_mk, smul_zero, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]
    rfl
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_powSubgroup_iff]
    refine ⟨Multiplicative.ofAdd (0, 1), ?_⟩
    rw [← ofAdd_nsmul, Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one]
  · rw [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_powSubgroup_iff]
    rintro ⟨v, hv⟩
    have hfst := congrArg Prod.fst (congrArg Multiplicative.toAdd hv)
    rw [toAdd_pow] at hfst
    change q • (Multiplicative.toAdd v).1 = (1 : ZMod q) at hfst
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hfst
    exact one_ne_zero hfst.symm
theorem torsion_divisible_vs_nondivisible_kummer_sharpness : (∃ u₁ : MulZMod (3 ^ 1 * 3 ^ 1),
        u₁ ≠ 1 ∧ u₁ ^ (3 ^ 1) = 1 ∧ (deepModThreeExtension 0).kummerClass (Additive.ofMul u₁) = 0) ∧
      (∃ u₂ : MulZMod (3 ^ 1), u₂ ≠ 1 ∧ u₂ ^ (3 ^ 1) = 1 ∧
          (cyclicModThreeExtension 0).kummerClass (Additive.ofMul u₂) ≠ 0) := by
  refine ⟨⟨Multiplicative.ofAdd 3, by decide, by decide, ?_⟩,
    ⟨Multiplicative.ofAdd 1, by decide, by decide, ?_⟩⟩
  · rw [(deepModThreeExtension 0).kummerClass_eq_zero_iff]
    exact ⟨Multiplicative.ofAdd 1, by decide⟩
  · rw [ne_eq, (cyclicModThreeExtension 0).kummerClass_eq_zero_iff]
    rintro ⟨v, hv⟩
    revert v hv
    decide
/-- Ambient Kummer root extension with trivial Galois action (`s = 0`), violating Hilbert 90. -/
def nonHilbertExtension (p m : ℕ) (hq : 1 < p ^ m) :
    AmbientKummerExtension (MulZMod (p ^ m)) (MulZMod (p ^ m))
      (ShearModule (p ^ m) (p ^ m * p ^ m) 0) p m :=
  ambientShearExtension p m (p ^ m) 0 hq (Nat.zero_lt_of_lt hq) (by simp) (by simp)
/-- Concrete mod-$3$ ambient Kummer extension failing Hilbert 90 invariance (`p = 3, m = 1`). -/
def nonHilbertModThreeExtension : AmbientKummerExtension (MulZMod (3 ^ 1)) (MulZMod (3 ^ 1))
      (ShearModule (3 ^ 1) (3 ^ 1 * 3 ^ 1) 0) 3 1 := nonHilbertExtension 3 1 (by decide)
/-- Concrete mod-$5$ ambient Kummer extension failing Hilbert 90 invariance (`p = 5, m = 1`). -/
def nonHilbertModFiveExtension : AmbientKummerExtension (MulZMod (5 ^ 1)) (MulZMod (5 ^ 1))
      (ShearModule (5 ^ 1) (5 ^ 1 * 5 ^ 1) 0) 5 1 := nonHilbertExtension 5 1 (by decide)
private lemma shearCoeff_zero_smul (q N : ℕ) (g : MulZMod q) (w : ShearModule q N 0) :
    g • w = w := ShearModule.ext (by simp [ShearModule.shearCoeff])
theorem hilbert90_failure_strict_kernel_modThree :
    (∃ w, (∀ g : MulZMod (3 ^ 1), g • w = w) ∧ w ∉ Set.range nonHilbertModThreeExtension.incl) ∧
      ∃ u, (¬ ∃ v : MulZMod (3 ^ 1), v ^ (3 ^ 1) = u) ∧
        nonHilbertModThreeExtension.kummerClass (Additive.ofMul u) = 0 := by
  refine ⟨⟨⟨1⟩, fun g ↦ shearCoeff_zero_smul _ _ g ⟨1⟩, fun ⟨u, hu⟩ ↦ ?_⟩,
    ⟨Multiplicative.ofAdd 1, fun ⟨v, hv⟩ ↦ ?_,
      nonHilbertModThreeExtension.kummerClass_eq_zero_iff _ |>.mpr
        ⟨_, fun g ↦ shearCoeff_zero_smul _ _ g _, nonHilbertModThreeExtension.rootChoice_pow _⟩⟩⟩
  · replace hu := congrArg ShearModule.res hu
    revert u hu
    decide
  · revert v hv
    decide
theorem hilbert90_failure_strict_kernel_modFive :
    (∃ w, (∀ g : MulZMod (5 ^ 1), g • w = w) ∧ w ∉ Set.range nonHilbertModFiveExtension.incl) ∧
      ∃ u, (¬ ∃ v : MulZMod (5 ^ 1), v ^ (5 ^ 1) = u) ∧
        nonHilbertModFiveExtension.kummerClass (Additive.ofMul u) = 0 := by
  refine ⟨⟨⟨1⟩, fun g ↦ shearCoeff_zero_smul _ _ g ⟨1⟩, fun ⟨u, hu⟩ ↦ ?_⟩,
    ⟨Multiplicative.ofAdd 1, fun ⟨v, hv⟩ ↦ ?_,
      nonHilbertModFiveExtension.kummerClass_eq_zero_iff _ |>.mpr
        ⟨_, fun g ↦ shearCoeff_zero_smul _ _ g _, nonHilbertModFiveExtension.rootChoice_pow _⟩⟩⟩
  · replace hu := congrArg ShearModule.res hu
    revert u hu
    decide
  · revert v hv
    decide
end NumberTheory.AlgebraicKTheory.KummerUnitClass
