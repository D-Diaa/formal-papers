module

public import PaperLib.Algebra.SkewBrace.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Finite Bicyclic Skew Left Braces and Rump's Classification

This module formalizes **bicyclic skew left braces**—skew left braces $(A, +, \cdot)$ whose
additive and multiplicative groups are both cyclic—and Rump's classification of finite bicyclic
skew left braces on $\mathbb{Z}/n\mathbb{Z}$ via admissible quadratic-linear parameters
$\delta \in \mathbb{Z}/n\mathbb{Z}$.

## Main declarations

- `SkewLeftBrace.IsBicyclic`, `SkewLeftBrace.isBicyclic_iff`,
  `SkewLeftBraceEquiv.isBicyclic_iff`: bicyclic predicate on skew left braces and invariance under
  skew left brace isomorphism.
- `ZMod.IsBicyclicParam`, `ZMod.isBicyclicParam_iff`, `ZMod.isBicyclicParam_zero`,
  `ZMod.IsBicyclicParam.isUnit_one_add_mul`, `ZMod.IsBicyclicParam.mul_right`,
  `ZMod.BicyclicParam`, `ZMod.BicyclicParam.zero`: admissible bicyclic parameters modulo $n$ and
  invertibility of $1 + \delta x$ in `ZMod n`.
- `ZMod.BicyclicBrace`, `ZMod.BicyclicBrace.addEquiv`, `ZMod.BicyclicBrace.instLeftBrace`,
  `ZMod.BicyclicBrace.toZMod_ofZMod_one_pow`, `ZMod.BicyclicBrace.ofZMod_one_pow_eq_one_iff`,
  `ZMod.BicyclicBrace.orderOf_ofZMod_one`, `ZMod.BicyclicBrace.instIsCyclic`,
  `ZMod.BicyclicBrace.isBicyclic`, `ZMod.BicyclicBrace.isTrivial_iff`,
  `ZMod.BicyclicBrace.nonempty_skewLeftBraceEquiv_iff`: construction of the bicyclic brace
  $B(n, \delta)$ with $x \cdot_\delta y = x + y + \delta x y$, geometric-sum power formula,
  Lifting-the-Exponent order and cyclicity theorems, triviality criterion, and isomorphism
  classification modulo $(\mathbb{Z}/n\mathbb{Z})^\times$.
- `SkewLeftBrace.existsUnique_isBicyclicParam_of_addEquiv`,
  `SkewLeftBrace.bicyclicParamOfAddEquiv`, `SkewLeftBrace.equivBicyclicBraceOfMulLaw`,
  `SkewLeftBrace.equivBicyclicBraceOfAddEquiv`,
  `SkewLeftBrace.isBicyclic_iff_exists_bicyclicBrace_equiv`: Rump's necessity and completeness
  theorem identifying every finite bicyclic skew left brace with $B(n, \delta)$ for a unique
  admissible parameter $\delta \in \mathbb{Z}/n\mathbb{Z}$ relative to
  $e : A \simeq_+ \mathbb{Z}/n\mathbb{Z}$.
- `ZMod.one_add_sq_eq_one_iff`, `ZMod.isBicyclicParam_and_one_add_sq_eq_one_iff`,
  `ZMod.isBicyclicParam_and_mul_two_add_eq_zero_iff`: dihedral-compatibility involution criterion
  characterizing admissible $\delta$ with $(1 + \delta)^2 = 1$ as $\delta = 0$ or
  ($8 \mid n$ and $\delta = \overline{n / 2}$).
- `ZMod.isBicyclicParam_eight_four`, `ZMod.bicyclicParamEightFour`,
  `ZMod.BicyclicBrace.not_isTrivial_eight_four`,
  `ZMod.BicyclicBrace.exists_nontrivial_bicyclic_involution`,
  `ZMod.not_isBicyclicParam_four_two`, `ZMod4LeftBrace.not_isCyclic`: concrete examples at
  $(n, \delta) = (8, 4)$ and counterexample at $(n, \delta) = (4, 2)$.
-/

@[expose] public section

open PaperLib

section BicyclicPredicateAndParams

namespace SkewLeftBrace

/-- A skew left brace $A$ is **bicyclic** if both its additive group $(A, +)$ and its
multiplicative group $(A, \cdot)$ are cyclic groups. -/
def IsBicyclic (A : Type*) [SkewLeftBrace A] : Prop :=
  IsAddCyclic A ∧ IsCyclic A

/-- Definitional equality for `SkewLeftBrace.IsBicyclic`. -/
theorem isBicyclic_def (A : Type*) [SkewLeftBrace A] :
    IsBicyclic A = (IsAddCyclic A ∧ IsCyclic A) := rfl

@[simp, grind =]
theorem isBicyclic_iff {A : Type*} [SkewLeftBrace A] :
    IsBicyclic A ↔ IsAddCyclic A ∧ IsCyclic A := Iff.rfl

end SkewLeftBrace

namespace SkewLeftBraceEquiv

/-- Being bicyclic is invariant under skew left brace isomorphism. -/
theorem isBicyclic_iff {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) :
    SkewLeftBrace.IsBicyclic A ↔ SkewLeftBrace.IsBicyclic B := by
  have hadd : IsAddCyclic A ↔ IsAddCyclic B :=
    ⟨fun _ ↦ isAddCyclic_of_surjective e.toAddEquiv.toAddMonoidHom e.surjective,
      fun _ ↦ isAddCyclic_of_surjective e.symm.toAddEquiv.toAddMonoidHom e.symm.surjective⟩
  have hmul : IsCyclic A ↔ IsCyclic B :=
    ⟨fun _ ↦ isCyclic_of_surjective e.toMulEquiv.toMonoidHom e.surjective,
      fun _ ↦ isCyclic_of_surjective e.symm.toMulEquiv.toMonoidHom e.symm.surjective⟩
  rw [SkewLeftBrace.isBicyclic_iff, SkewLeftBrace.isBicyclic_iff, hadd, hmul]

end SkewLeftBraceEquiv

namespace ZMod

/-- A residue `δ : ZMod n` is an **admissible bicyclic parameter modulo $n$** if every prime
divisor $p$ of $n$ divides `δ.val` and, whenever $4 \mid n$, $4$ divides `δ.val`. -/
def IsBicyclicParam (n : ℕ) (δ : ZMod n) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ n → p ∣ δ.val) ∧ (4 ∣ n → 4 ∣ δ.val)

/-- Definitional equality for `ZMod.IsBicyclicParam`. -/
theorem isBicyclicParam_def (n : ℕ) (δ : ZMod n) :
    IsBicyclicParam n δ =
      ((∀ p : ℕ, p.Prime → p ∣ n → p ∣ δ.val) ∧ (4 ∣ n → 4 ∣ δ.val)) := rfl

/-- Characterization of `ZMod.IsBicyclicParam n δ` via divisibility of `δ.val`. -/
theorem isBicyclicParam_iff {n : ℕ} {δ : ZMod n} :
    IsBicyclicParam n δ ↔
      (∀ p : ℕ, p.Prime → p ∣ n → p ∣ δ.val) ∧ (4 ∣ n → 4 ∣ δ.val) := Iff.rfl

/-- Zero is an admissible bicyclic parameter modulo $n$ for every $n \in \mathbb{N}$. -/
theorem isBicyclicParam_zero (n : ℕ) : IsBicyclicParam n 0 := by
  rw [isBicyclicParam_iff, ZMod.val_zero]
  exact ⟨fun _ _ _ ↦ dvd_zero _, fun _ ↦ dvd_zero 4⟩

/-- At $n = 0$ (`ZMod 0 = ℤ`), the only admissible bicyclic parameter is $0$. -/
theorem isBicyclicParam_zero_left_iff {δ : ZMod 0} : IsBicyclicParam 0 δ ↔ δ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isBicyclicParam_zero 0⟩
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (δ.val + 1)
  have hdvd : p ∣ δ.val := h.1 p hp (dvd_zero p)
  have hval : δ.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  exact Int.natAbs_eq_zero.mp hval

/-- For every admissible bicyclic parameter `δ : ZMod n` and every `x : ZMod n`, the element
`1 + δ * x` is a unit in `ZMod n`. -/
theorem IsBicyclicParam.isUnit_one_add_mul {n : ℕ} {δ : ZMod n} (hδ : IsBicyclicParam n δ)
    (x : ZMod n) : IsUnit (1 + δ * x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [isBicyclicParam_zero_left_iff.mp hδ, zero_mul, add_zero]
    exact isUnit_one
  · have : NeZero n := ⟨hn⟩
    have hcast : (((1 + δ.val * x.val : ℕ) : ZMod n)) = 1 + δ * x := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.isUnit_iff_coprime]
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ 1 + δ.val * x.val := dvd_trans hpgcd (Nat.gcd_dvd_left _ _)
    have hpn : p ∣ n := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
    have hpδ : p ∣ δ.val * x.val := dvd_mul_of_dvd_left (hδ.1 p hp hpn) x.val
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hpδ).mpr hp1)

/-- Admissible bicyclic parameters modulo $n$ are closed under right multiplication by arbitrary
elements of `ZMod n`. -/
theorem IsBicyclicParam.mul_right {n : ℕ} {δ : ZMod n} (hδ : IsBicyclicParam n δ)
    (k : ZMod n) : IsBicyclicParam n (δ * k) := by
  have hval : (δ * k).val = (δ.val * k.val) % n := ZMod.val_mul δ k
  refine ⟨fun p hp hpn ↦ ?_, fun h4n ↦ ?_⟩
  · rw [hval]
    exact (Nat.dvd_mod_iff hpn).mpr (dvd_mul_of_dvd_left (hδ.1 p hp hpn) k.val)
  · rw [hval]
    exact (Nat.dvd_mod_iff h4n).mpr (dvd_mul_of_dvd_left (hδ.2 h4n) k.val)

/-- Admissible bicyclic parameters modulo $n$ are closed under left multiplication by arbitrary
elements of `ZMod n`. -/
theorem IsBicyclicParam.mul_left {n : ℕ} {δ : ZMod n} (hδ : IsBicyclicParam n δ)
    (k : ZMod n) : IsBicyclicParam n (k * δ) := by
  rw [mul_comm]
  exact hδ.mul_right k

/-- Subtype of admissible bicyclic parameters in `ZMod n` satisfying `ZMod.IsBicyclicParam`. -/
abbrev BicyclicParam (n : ℕ) : Type := { δ : ZMod n // IsBicyclicParam n δ }

/-- The trivial admissible bicyclic parameter $0 \in \mathbb{Z}/n\mathbb{Z}$. -/
def BicyclicParam.zero (n : ℕ) : BicyclicParam n := ⟨0, isBicyclicParam_zero n⟩

/-- Definitional equality for `ZMod.BicyclicParam.zero`. -/
theorem BicyclicParam.zero_def (n : ℕ) : BicyclicParam.zero n = ⟨0, isBicyclicParam_zero n⟩ :=
  rfl

@[simp, grind =]
theorem BicyclicParam.val_zero (n : ℕ) : (BicyclicParam.zero n).val = 0 := rfl

/-- `ZMod.BicyclicParam n` is inhabited by `ZMod.BicyclicParam.zero n`. -/
instance BicyclicParam.instInhabited (n : ℕ) : Inhabited (BicyclicParam n) :=
  ⟨BicyclicParam.zero n⟩

end ZMod

end BicyclicPredicateAndParams

section BicyclicBraceConstruction

namespace ZMod

/-- The **bicyclic brace** $B(n, \delta) = (\mathbb{Z}/n\mathbb{Z}, +, \cdot_\delta)$ attached to
an admissible parameter `δ : ZMod.BicyclicParam n`, carrying addition from `ZMod n` and circle
multiplication $x \cdot_\delta y = x + y + \delta x y$. -/
structure BicyclicBrace (n : ℕ) (δ : BicyclicParam n) where
  /-- Wrap a residue in `ZMod n` into `ZMod.BicyclicBrace n δ`. -/
  ofZMod ::
  /-- Extract the underlying residue in `ZMod n` from `ZMod.BicyclicBrace n δ`. -/
  toZMod : ZMod n
  deriving DecidableEq

namespace BicyclicBrace

section BasicInstances

@[ext]
theorem ext {n : ℕ} {δ : BicyclicParam n} {x y : BicyclicBrace n δ}
    (h : x.toZMod = y.toZMod) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Equivalence of underlying types between `ZMod.BicyclicBrace n δ` and `ZMod n`. -/
def equiv (n : ℕ) (δ : BicyclicParam n) : BicyclicBrace n δ ≃ ZMod n :=
  ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality for `ZMod.BicyclicBrace.equiv`. -/
theorem equiv_def (n : ℕ) (δ : BicyclicParam n) :
    equiv n δ = ⟨toZMod, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply {n : ℕ} {δ : BicyclicParam n} (x : BicyclicBrace n δ) :
    equiv n δ x = x.toZMod := rfl

@[simp, grind =]
theorem equiv_symm_apply {n : ℕ} {δ : BicyclicParam n} (z : ZMod n) :
    (equiv n δ).symm z = ofZMod z := rfl

/-- `Fintype` structure on `ZMod.BicyclicBrace n δ` when `n ≠ 0`. -/
instance instFintype {n : ℕ} [NeZero n] {δ : BicyclicParam n} : Fintype (BicyclicBrace n δ) :=
  Fintype.ofEquiv (ZMod n) (equiv n δ).symm

/-- `Finite` instance on `ZMod.BicyclicBrace n δ` when `n ≠ 0`. -/
instance instFinite {n : ℕ} [NeZero n] {δ : BicyclicParam n} : Finite (BicyclicBrace n δ) :=
  Finite.of_equiv (ZMod n) (equiv n δ).symm

/-- Cardinality of `ZMod.BicyclicBrace n δ` as a `Fintype` when `n ≠ 0`. -/
theorem card {n : ℕ} [NeZero n] {δ : BicyclicParam n} :
    Fintype.card (BicyclicBrace n δ) = n := by
  rw [Fintype.ofEquiv_card, ZMod.card]

/-- `Nat.card` of `ZMod.BicyclicBrace n δ` equals $n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem natCard {n : ℕ} {δ : BicyclicParam n} : Nat.card (BicyclicBrace n δ) = n := by
  rw [Nat.card_congr (equiv n δ), Nat.card_zmod]

/-- `ZMod.BicyclicBrace n δ` is nontrivial whenever `ZMod n` is nontrivial. -/
instance instNontrivial {n : ℕ} [Nontrivial (ZMod n)] {δ : BicyclicParam n} :
    Nontrivial (BicyclicBrace n δ) :=
  (equiv n δ).symm.injective.nontrivial

/-- Concrete `Nontrivial` instance on `ZMod.BicyclicBrace (m + 2) δ` ($n \ge 2$). -/
instance instNontrivialSuccSucc {m : ℕ} {δ : BicyclicParam (m + 2)} :
    Nontrivial (BicyclicBrace (m + 2) δ) := by
  have : Fact (1 < m + 2) := ⟨by omega⟩
  infer_instance

/-- Additive commutative group structure on `ZMod.BicyclicBrace n δ` inherited from `ZMod n`. -/
instance instAddCommGroup {n : ℕ} {δ : BicyclicParam n} :
    AddCommGroup (BicyclicBrace n δ) where
  zero := ofZMod 0
  add x y := ofZMod (x.toZMod + y.toZMod)
  neg x := ofZMod (-x.toZMod)
  sub x y := ofZMod (x.toZMod - y.toZMod)
  nsmul k x := ofZMod (k • x.toZMod)
  zsmul k x := ofZMod (k • x.toZMod)
  add_assoc x y z := ext (add_assoc x.toZMod y.toZMod z.toZMod)
  zero_add x := ext (zero_add x.toZMod)
  add_zero x := ext (add_zero x.toZMod)
  neg_add_cancel x := ext (neg_add_cancel x.toZMod)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toZMod y.toZMod)
  nsmul_zero x := ext (zero_nsmul x.toZMod)
  nsmul_succ k x := ext (succ_nsmul x.toZMod k)
  zsmul_zero' x := ext (zero_zsmul x.toZMod)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.toZMod)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.toZMod)
  add_comm x y := ext (add_comm x.toZMod y.toZMod)

/-- Canonical additive group isomorphism `ZMod.BicyclicBrace n δ ≃+ ZMod n`. -/
def addEquiv (n : ℕ) (δ : BicyclicParam n) : BicyclicBrace n δ ≃+ ZMod n where
  toEquiv := equiv n δ
  map_add' _ _ := rfl

/-- Definitional equality for `ZMod.BicyclicBrace.addEquiv`. -/
theorem addEquiv_def (n : ℕ) (δ : BicyclicParam n) :
    addEquiv n δ = { toEquiv := equiv n δ, map_add' := fun _ _ ↦ rfl } := rfl

section OperationsAPI

variable {n : ℕ} {δ : BicyclicParam n}

@[simp, grind =]
theorem toZMod_zero : (0 : BicyclicBrace n δ).toZMod = 0 := rfl

@[simp, grind =]
theorem toZMod_add (x y : BicyclicBrace n δ) : (x + y).toZMod = x.toZMod + y.toZMod := rfl

@[simp, grind =]
theorem toZMod_neg (x : BicyclicBrace n δ) : (-x).toZMod = -x.toZMod := rfl

@[simp, grind =]
theorem toZMod_sub (x y : BicyclicBrace n δ) : (x - y).toZMod = x.toZMod - y.toZMod := rfl

@[simp, grind =]
theorem toZMod_nsmul (k : ℕ) (x : BicyclicBrace n δ) : (k • x).toZMod = k • x.toZMod := rfl

@[simp, grind =]
theorem toZMod_zsmul (k : ℤ) (x : BicyclicBrace n δ) : (k • x).toZMod = k • x.toZMod := rfl

@[simp, grind =]
theorem addEquiv_apply (x : BicyclicBrace n δ) : addEquiv n δ x = x.toZMod := rfl

@[simp, grind =]
theorem addEquiv_symm_apply (z : ZMod n) : (addEquiv n δ).symm z = ofZMod z := rfl

/-- The additive group of `ZMod.BicyclicBrace n δ` is cyclic. -/
instance instIsAddCyclic : IsAddCyclic (BicyclicBrace n δ) :=
  isAddCyclic_of_surjective (addEquiv n δ).symm.toAddMonoidHom (addEquiv n δ).symm.surjective

/-- Multiplicative group structure on `ZMod.BicyclicBrace n δ` with product
$x \cdot_\delta y = x + y + \delta x y$ and inverse $x^{-1} = -x (1 + \delta x)^{-1}$. -/
instance instGroup : Group (BicyclicBrace n δ) where
  one := ofZMod 0
  mul x y := ofZMod (x.toZMod + y.toZMod + δ.val * x.toZMod * y.toZMod)
  inv x := ofZMod (-x.toZMod * (1 + δ.val * x.toZMod)⁻¹)
  mul_assoc x y z := ext (by
    change (x.toZMod + y.toZMod + δ.val * x.toZMod * y.toZMod) + z.toZMod +
        δ.val * (x.toZMod + y.toZMod + δ.val * x.toZMod * y.toZMod) * z.toZMod =
      x.toZMod + (y.toZMod + z.toZMod + δ.val * y.toZMod * z.toZMod) +
        δ.val * x.toZMod * (y.toZMod + z.toZMod + δ.val * y.toZMod * z.toZMod)
    ring)
  one_mul x := ext (by
    change 0 + x.toZMod + δ.val * 0 * x.toZMod = x.toZMod
    ring)
  mul_one x := ext (by
    change x.toZMod + 0 + δ.val * x.toZMod * 0 = x.toZMod
    ring)
  inv_mul_cancel x := ext (by
    have hu : (1 + δ.val * x.toZMod) * (1 + δ.val * x.toZMod)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (δ.property.isUnit_one_add_mul x.toZMod)
    change -x.toZMod * (1 + δ.val * x.toZMod)⁻¹ + x.toZMod +
        δ.val * (-x.toZMod * (1 + δ.val * x.toZMod)⁻¹) * x.toZMod = 0
    calc
      -x.toZMod * (1 + δ.val * x.toZMod)⁻¹ + x.toZMod +
          δ.val * (-x.toZMod * (1 + δ.val * x.toZMod)⁻¹) * x.toZMod
        = x.toZMod * (1 - (1 + δ.val * x.toZMod) * (1 + δ.val * x.toZMod)⁻¹) := by ring
      _ = 0 := by rw [hu, sub_self, mul_zero])

@[grind =]
theorem toZMod_one : (1 : BicyclicBrace n δ).toZMod = 0 := rfl

@[simp, grind =]
theorem toZMod_mul (x y : BicyclicBrace n δ) :
    (x * y).toZMod = x.toZMod + y.toZMod + δ.val * x.toZMod * y.toZMod := rfl

@[simp, grind =]
theorem toZMod_inv (x : BicyclicBrace n δ) :
    x⁻¹.toZMod = -x.toZMod * (1 + δ.val * x.toZMod)⁻¹ := rfl

/-- `ZMod.BicyclicBrace n δ` is a left brace (and hence canonically a `SkewLeftBrace` via
`LeftBrace.toSkewLeftBrace`). -/
instance instLeftBrace : LeftBrace (BicyclicBrace n δ) where
  mul_add_add_self x y z := ext (by
    simp only [toZMod_add, toZMod_mul]
    ring)

/-- Formula for `SkewLeftBrace.lambdaFun` on `ZMod.BicyclicBrace n δ` in `ZMod n` coordinates. -/
@[grind =]
theorem toZMod_lambdaFun (x y : BicyclicBrace n δ) :
    (SkewLeftBrace.lambdaFun x y).toZMod = (1 + δ.val * x.toZMod) * y.toZMod := by
  rw [SkewLeftBrace.lambdaFun_apply, toZMod_add, toZMod_neg, toZMod_mul]
  ring

/-- Formula for `SkewLeftBrace.star` on `ZMod.BicyclicBrace n δ` in `ZMod n` coordinates. -/
@[grind =]
theorem toZMod_star (x y : BicyclicBrace n δ) :
    (SkewLeftBrace.star x y).toZMod = δ.val * x.toZMod * y.toZMod := by
  rw [SkewLeftBrace.star_apply, toZMod_sub, toZMod_add, toZMod_neg, toZMod_mul]
  ring

/-- `ZMod.BicyclicBrace n δ` is a trivial skew left brace if and only if `δ.val = 0`. -/
theorem isTrivial_iff : SkewLeftBrace.IsTrivial (BicyclicBrace n δ) ↔ δ.val = 0 := by
  rw [SkewLeftBrace.isTrivial_iff]
  refine ⟨fun h ↦ ?_, fun h x y ↦ ext (by simp only [toZMod_mul, toZMod_add, h]; ring)⟩
  have h1 := congrArg toZMod (h (ofZMod 1) (ofZMod 1))
  simp only [toZMod_mul, toZMod_add, mul_one] at h1
  exact add_left_cancel (a := (1 : ZMod n) + 1) (by simpa only [add_zero] using h1)

/-- Geometric-sum power formula in `ZMod.BicyclicBrace n δ`: for every $m \in \mathbb{N}$,
$((1)^{\cdot_\delta m}).\mathrm{toZMod} = \sum_{j = 0}^{m - 1} (1 + \delta)^j$. -/
theorem toZMod_ofZMod_one_pow (m : ℕ) :
    ((ofZMod 1 : BicyclicBrace n δ) ^ m).toZMod = ∑ j ∈ Finset.range m, (1 + δ.val) ^ j := by
  induction m with
  | zero =>
    rw [pow_zero, toZMod_one, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    have hsum : (∑ k ∈ Finset.range m, (1 + δ.val) ^ (k + 1)) =
        (1 + δ.val) * ∑ k ∈ Finset.range m, (1 + δ.val) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ pow_succ' _ k
    rw [pow_succ', toZMod_mul, ih, Finset.sum_range_succ', pow_zero, hsum]
    change 1 + ∑ j ∈ Finset.range m, (1 + δ.val) ^ j +
        δ.val * 1 * ∑ j ∈ Finset.range m, (1 + δ.val) ^ j =
      (1 + δ.val) * ∑ k ∈ Finset.range m, (1 + δ.val) ^ k + 1
    ring

end OperationsAPI

end BasicInstances

/-! ### Lifting-the-Exponent arithmetic on geometric sums -/

section LiftingTheExponent

private def geomSum (c m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, c ^ j

private lemma geomSum_zero (c : ℕ) : geomSum c 0 = 0 := by
  simp [geomSum]

private lemma geomSum_two (c : ℕ) : geomSum c 2 = 1 + c := by
  simp [geomSum, Finset.sum_range_succ]

private lemma geomSum_mul (c a b : ℕ) :
    geomSum c (a * b) = geomSum c a * geomSum (c ^ a) b := by
  induction b with
  | zero =>
    simp [geomSum_zero]
  | succ b ih =>
    rw [Nat.mul_succ, geomSum, Finset.sum_range_add]
    change geomSum c (a * b) + ∑ x ∈ Finset.range a, c ^ (a * b + x) =
      geomSum c a * geomSum (c ^ a) (b + 1)
    have htail : (∑ x ∈ Finset.range a, c ^ (a * b + x)) = (c ^ a) ^ b * geomSum c a := by
      rw [geomSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_add, pow_mul]
    have hsucc : geomSum (c ^ a) (b + 1) = geomSum (c ^ a) b + (c ^ a) ^ b :=
      Finset.sum_range_succ _ b
    rw [ih, htail, hsucc]
    ring

private def binomRem (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => j + binomRem u j + binomRem u j * u

private lemma one_add_pow_eq_binomRem (u j : ℕ) :
    (1 + u) ^ j = 1 + j * u + u ^ 2 * binomRem u j := by
  induction j with
  | zero =>
    simp [binomRem]
  | succ j ih =>
    rw [pow_succ, ih, binomRem]
    ring

private lemma sum_range_mul_two (m : ℕ) :
    (∑ j ∈ Finset.range m, j) * 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma odd_prime_dvd_sum_range {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ ∑ j ∈ Finset.range p, j := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have heven : 2 ∣ p - 1 := by omega
  rcases heven with ⟨k, hk⟩
  have hsum2 : (∑ j ∈ Finset.range p, j) * 2 = p * k * 2 := by
    rw [sum_range_mul_two, hk]
    ring
  have hsum : (∑ j ∈ Finset.range p, j) = p * k :=
    Nat.eq_of_mul_eq_mul_right (by omega) hsum2
  exact ⟨k, hsum⟩

private lemma dvd_geomSum_prime_iff {p u : ℕ} (hpu : p ∣ u) (m : ℕ) :
    p ∣ geomSum (1 + u) m ↔ p ∣ m := by
  have hmod : ∀ j : ℕ, (1 + u) ^ j ≡ 1 [MOD p] := by
    intro j
    have h1 : 1 + u ≡ 1 + 0 [MOD p] :=
      Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr hpu)
    simpa using h1.pow j
  have hsum : geomSum (1 + u) m ≡ m [MOD p] := by
    induction m with
    | zero => simp [geomSum_zero, Nat.ModEq]
    | succ m ih =>
      rw [geomSum, Finset.sum_range_succ]
      change geomSum (1 + u) m + (1 + u) ^ m ≡ m + 1 [MOD p]
      exact ih.add (hmod m)
  exact ⟨fun h ↦ (Nat.ModEq.dvd_iff hsum dvd_rfl).mp h,
    fun h ↦ (Nat.ModEq.dvd_iff hsum dvd_rfl).mpr h⟩

private lemma geomSum_prime_step {p u : ℕ} (hp : p.Prime) (hpu : p ∣ u)
    (h2u : p = 2 → 4 ∣ u) :
    (∃ q : ℕ, geomSum (1 + u) p = p * q ∧ p.Coprime q) ∧
      ∃ u' : ℕ, (1 + u) ^ p = 1 + u' ∧ p ∣ u' ∧ (p = 2 → 4 ∣ u') := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases h2u rfl with ⟨r, rfl⟩
    refine ⟨⟨1 + 2 * r, by rw [geomSum_two]; ring, ?_⟩,
      ⟨4 * (2 * r + 4 * r ^ 2), by ring, ⟨2 * (2 * r + 4 * r ^ 2), by ring⟩,
        fun _ ↦ ⟨2 * r + 4 * r ^ 2, rfl⟩⟩⟩
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  · rcases hpu with ⟨r, rfl⟩
    obtain ⟨s, hs⟩ := odd_prime_dvd_sum_range hp hp2
    have hgeom : geomSum (1 + p * r) p =
        p * (1 + p * (r * s + r ^ 2 * ∑ j ∈ Finset.range p, binomRem (p * r) j)) := by
      have hexp : geomSum (1 + p * r) p =
          ∑ j ∈ Finset.range p, (1 + j * (p * r) + (p * r) ^ 2 * binomRem (p * r) j) := by
        refine Finset.sum_congr rfl fun j _ ↦ one_add_pow_eq_binomRem (p * r) j
      rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← Finset.sum_mul, ← Finset.mul_sum, hs]
      ring
    refine ⟨⟨1 + p * (r * s + r ^ 2 * ∑ j ∈ Finset.range p, binomRem (p * r) j), hgeom, ?_⟩,
      ⟨p * (p * r + p * r ^ 2 * binomRem (p * r) p), ?_, ⟨_, rfl⟩, fun h ↦ absurd h hp2⟩⟩
    · rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have h1 : p ∣ 1 :=
        (Nat.dvd_add_iff_left (dvd_mul_right p _)).mpr hdvd
      exact hp.not_dvd_one h1
    · rw [one_add_pow_eq_binomRem (p * r) p]
      ring

private lemma prime_pow_dvd_geomSum_iff {p : ℕ} (hp : p.Prime) :
    ∀ (e u m : ℕ), (1 ≤ e → p ∣ u) → (2 ≤ e → p = 2 → 4 ∣ u) →
      (p ^ e ∣ geomSum (1 + u) m ↔ p ^ e ∣ m)
  | 0, _, _ => fun _ _ ↦ by simp
  | 1, u, m => fun h1 _ ↦ by simpa using dvd_geomSum_prime_iff (h1 le_rfl) m
  | e + 2, u, m => fun h1 h2 ↦ by
    have hpu : p ∣ u := h1 (by omega)
    have h2u : p = 2 → 4 ∣ u := h2 (by omega)
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨k, rfl⟩
      obtain ⟨⟨q, hq, hcop⟩, ⟨u', hu', hpu', h2u'⟩⟩ := geomSum_prime_step hp hpu h2u
      rw [geomSum_mul, hq, hu']
      have hmul_lhs :
          p ^ (e + 2) ∣ p * q * geomSum (1 + u') k ↔ p ^ (e + 1) ∣ q * geomSum (1 + u') k := by
        rw [pow_succ' p (e + 1), mul_assoc]
        exact mul_dvd_mul_iff_left hp.ne_zero
      have hmul_rhs : p ^ (e + 2) ∣ p * k ↔ p ^ (e + 1) ∣ k := by
        rw [pow_succ' p (e + 1)]
        exact mul_dvd_mul_iff_left hp.ne_zero
      rw [hmul_lhs, hmul_rhs]
      have hcop_pow : (p ^ (e + 1)).Coprime q := hcop.pow_left (e + 1)
      have hcancel : p ^ (e + 1) ∣ q * geomSum (1 + u') k ↔ p ^ (e + 1) ∣ geomSum (1 + u') k :=
        ⟨fun hd ↦ hcop_pow.dvd_of_dvd_mul_left hd, fun hd ↦ dvd_mul_of_dvd_right hd q⟩
      rw [hcancel]
      exact prime_pow_dvd_geomSum_iff hp (e + 1) u' k (fun _ ↦ hpu') (fun _ ↦ h2u')
    · have hp_not_geom : ¬ p ∣ geomSum (1 + u) m :=
        mt (dvd_geomSum_prime_iff hpu m).mp hpm
      have hp_dvd_pow : p ∣ p ^ (e + 2) := dvd_pow_self p (by omega)
      exact ⟨fun h ↦ absurd (dvd_trans hp_dvd_pow h) hp_not_geom,
        fun h ↦ absurd (dvd_trans hp_dvd_pow h) hpm⟩

private lemma dvd_geomSum_iff_of_isBicyclicParam {n : ℕ} (δ : BicyclicParam n)
    (m : ℕ) : n ∣ geomSum (1 + δ.val.val) m ↔ n ∣ m := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd (geomSum (1 + δ.val.val) m) n,
    Nat.dvd_iff_prime_pow_dvd_dvd m n]
  refine forall_congr' fun p ↦ forall_congr' fun e ↦ imp_congr_right fun hp ↦
    imp_congr_right fun hpen ↦ prime_pow_dvd_geomSum_iff hp e δ.val.val m ?_ ?_
  · exact fun he ↦ δ.property.1 p hp (dvd_trans (dvd_pow_self p (by omega)) hpen)
  · rintro he rfl
    exact δ.property.2 (dvd_trans (show 2 ^ 2 ∣ 2 ^ e from Nat.pow_dvd_pow 2 he) hpen)

/-- In `ZMod.BicyclicBrace n δ` ($n \ne 0$), `(ofZMod 1) ^ m = 1` if and only if $n \mid m$. -/
theorem ofZMod_one_pow_eq_one_iff {n : ℕ} [NeZero n] {δ : BicyclicParam n} (m : ℕ) :
    (ofZMod 1 : BicyclicBrace n δ) ^ m = 1 ↔ n ∣ m := by
  have hext : (ofZMod 1 : BicyclicBrace n δ) ^ m = 1 ↔
      ((ofZMod 1 : BicyclicBrace n δ) ^ m).toZMod = 0 :=
    ⟨fun h ↦ by rw [h, toZMod_one], fun h ↦ ext (by rw [h, toZMod_one])⟩
  rw [hext, toZMod_ofZMod_one_pow]
  have hcast : ((geomSum (1 + δ.val.val) m : ℕ) : ZMod n) =
      ∑ j ∈ Finset.range m, (1 + δ.val) ^ j := by
    rw [geomSum]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.natCast_eq_zero_iff]
  exact dvd_geomSum_iff_of_isBicyclicParam δ m

/-- Lifting-the-Exponent order theorem: for $n \ne 0$ and any admissible parameter
`δ : ZMod.BicyclicParam n`, the element `ofZMod 1` has multiplicative order $n$ in
`ZMod.BicyclicBrace n δ`. -/
theorem orderOf_ofZMod_one {n : ℕ} [NeZero n] (δ : BicyclicParam n) :
    orderOf (ofZMod 1 : BicyclicBrace n δ) = n := by
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero (NeZero.ne n))]
  refine ⟨(ofZMod_one_pow_eq_one_iff n).mpr dvd_rfl, fun m hlt hpos hpow ↦ ?_⟩
  exact Nat.not_dvd_of_pos_of_lt hpos hlt ((ofZMod_one_pow_eq_one_iff m).mp hpow)

/-- The multiplicative subgroup generated by `ofZMod 1` is the entire group
`ZMod.BicyclicBrace n δ`. -/
theorem zpowers_ofZMod_one {n : ℕ} (δ : BicyclicParam n) :
    Subgroup.zpowers (ofZMod 1 : BicyclicBrace n δ) = ⊤ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hδ0 : δ.val = 0 := isBicyclicParam_zero_left_iff.mp δ.property
    have hpow_nat : ∀ m : ℕ, ((ofZMod 1 : BicyclicBrace 0 δ) ^ m).toZMod = (m : ZMod 0) := by
      intro m
      rw [toZMod_ofZMod_one_pow, hδ0, add_zero]
      simp
    have hpow_int : ∀ z : ℤ, ((ofZMod 1 : BicyclicBrace 0 δ) ^ z).toZMod = z := by
      intro z
      rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
      · rw [zpow_natCast, hpow_nat]
        rfl
      · rw [zpow_neg, zpow_natCast]
        have hinv_eq : ((ofZMod 1 : BicyclicBrace 0 δ) ^ m)⁻¹ = ofZMod (-(m : ZMod 0)) := by
          refine inv_eq_of_mul_eq_one_right (ext ?_)
          rw [toZMod_mul, toZMod_one, hpow_nat, hδ0]
          change (m : ZMod 0) + -(m : ZMod 0) + 0 * (m : ZMod 0) * -(m : ZMod 0) = 0
          ring
        rw [hinv_eq]
        rfl
    rw [Subgroup.eq_top_iff']
    intro x
    exact ⟨x.toZMod, ext (hpow_int x.toZMod)⟩
  · have : NeZero n := ⟨hn⟩
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zpowers, orderOf_ofZMod_one, natCard]

/-- Every `ZMod.BicyclicBrace n δ` has cyclic multiplicative group. -/
instance instIsCyclic {n : ℕ} (δ : BicyclicParam n) : IsCyclic (BicyclicBrace n δ) :=
  ⟨⟨ofZMod 1, fun x ↦ by
    rw [← Subgroup.mem_zpowers_iff, zpowers_ofZMod_one]
    exact Subgroup.mem_top x⟩⟩

/-- Every `ZMod.BicyclicBrace n δ` is a bicyclic skew left brace. -/
theorem isBicyclic {n : ℕ} (δ : BicyclicParam n) :
    SkewLeftBrace.IsBicyclic (BicyclicBrace n δ) :=
  ⟨instIsAddCyclic, instIsCyclic δ⟩

/-- Two bicyclic braces `ZMod.BicyclicBrace n δ₁` and `ZMod.BicyclicBrace n δ₂` ($n \ne 0$) are
isomorphic as skew left braces if and only if `δ₁.val` and `δ₂.val` are unit multiples in
`ZMod n`. -/
theorem nonempty_skewLeftBraceEquiv_iff {n : ℕ} [NeZero n] (δ₁ δ₂ : BicyclicParam n) :
    Nonempty (SkewLeftBraceEquiv (BicyclicBrace n δ₁) (BicyclicBrace n δ₂)) ↔
      ∃ u : (ZMod n)ˣ, δ₁.val = (u : ZMod n) * δ₂.val := by
  constructor
  · rintro ⟨e⟩
    let α : AddAut (ZMod n) :=
      (addEquiv n δ₁).symm.trans (e.toAddEquiv.trans (addEquiv n δ₂))
    let u : (ZMod n)ˣ := ZMod.AddAutEquivUnits n α
    have hα : ∀ z : ZMod n, (e (ofZMod z)).toZMod = (u : ZMod n) * z := by
      intro z
      have h1 : α z = z * α 1 := by
        have hz : (z.val : ZMod n) = z := ZMod.natCast_zmod_val z
        calc
          α z = α (z.val • (1 : ZMod n)) := by rw [nsmul_eq_mul, hz, mul_one]
          _ = z.val • α 1 := map_nsmul α z.val 1
          _ = z * α 1 := by rw [nsmul_eq_mul, hz]
      have hu : (u : ZMod n) = α 1 := rfl
      rw [mul_comm, ← hu] at h1
      exact h1
    have hmul := congrArg toZMod (e.map_mul (ofZMod 1) (ofZMod 1))
    simp only [toZMod_mul, hα, mul_one] at hmul
    have hcancel : (u : ZMod n) * δ₁.val = (u : ZMod n) * ((u : ZMod n) * δ₂.val) := by
      apply add_left_cancel (a := (u : ZMod n) * (1 + 1))
      calc
        (u : ZMod n) * (1 + 1) + (u : ZMod n) * δ₁.val
          = (u : ZMod n) * (1 + 1 + δ₁.val) := by ring
        _ = (u : ZMod n) + (u : ZMod n) + δ₂.val * (u : ZMod n) * (u : ZMod n) := hmul
        _ = (u : ZMod n) * (1 + 1) + (u : ZMod n) * ((u : ZMod n) * δ₂.val) := by ring
    exact ⟨u, u.isUnit.mul_left_cancel hcancel⟩
  · rintro ⟨u, hu⟩
    let f : BicyclicBrace n δ₁ ≃+ BicyclicBrace n δ₂ :=
      { toFun := fun x ↦ ofZMod ((u : ZMod n) * x.toZMod)
        invFun := fun y ↦ ofZMod ((↑u⁻¹ : ZMod n) * y.toZMod)
        left_inv := fun x ↦ ext (by simp [← mul_assoc])
        right_inv := fun y ↦ ext (by simp [← mul_assoc])
        map_add' := fun x y ↦ ext (by simp [mul_add]) }
    refine ⟨{ toAddEquiv := f, map_mul' := fun x y ↦ ext ?_ }⟩
    change (u : ZMod n) * (x.toZMod + y.toZMod + δ₁.val * x.toZMod * y.toZMod) =
      (u : ZMod n) * x.toZMod + (u : ZMod n) * y.toZMod +
        δ₂.val * ((u : ZMod n) * x.toZMod) * ((u : ZMod n) * y.toZMod)
    rw [hu]
    ring

end LiftingTheExponent

end BicyclicBrace

end ZMod

end BicyclicBraceConstruction

section RumpNecessityAndInvolution

namespace SkewLeftBrace

private lemma addMonoidHom_zmod_apply {n : ℕ} [NeZero n] (f : ZMod n →+ ZMod n) (z : ZMod n) :
    f z = f 1 * z := by
  have hz : (z.val : ZMod n) = z := ZMod.natCast_zmod_val z
  calc
    f z = f (z.val • (1 : ZMod n)) := by rw [nsmul_eq_mul, hz, mul_one]
    _ = z.val • f 1 := map_nsmul f z.val 1
    _ = f 1 * z := by rw [nsmul_eq_mul, hz, mul_comm]

private lemma zmod4_double_add_two_sq (y : ZMod 4) : y + y + 2 * y * y = 0 := by
  revert y
  decide

private lemma exists_mul_law_of_addEquiv {n : ℕ} [NeZero n] {A : Type*}
    [SkewLeftBrace A] [IsCyclic A] (e : A ≃+ ZMod n) :
    ∃ (δ : ZMod n) (g : A),
      (∀ a : A, ∃ m : ℕ, g ^ m = a) ∧
        (∀ z : ZMod n, IsUnit (1 + δ * z)) ∧
        (∀ x y : A, e (x * y) = e x + e y + δ * e x * e y) := by
  have hfin : Finite A := Finite.of_equiv (ZMod n) e.symm.toEquiv
  let u : ZMod n → ZMod n := fun z ↦ e (lambdaFun (e.symm z) (e.symm 1))
  have hlambda : ∀ a b : A, e (lambdaFun a b) = u (e a) * e b := by
    intro a b
    let ψ : ZMod n →+ ZMod n :=
      e.toAddMonoidHom.comp ((lambdaAddAut a).toAddMonoidHom.comp e.symm.toAddMonoidHom)
    have hψ := addMonoidHom_zmod_apply ψ (e b)
    have hψ1 : ψ 1 = u (e a) := by
      simp only [ψ, u, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply]
      rfl
    have hψb : ψ (e b) = e (lambdaFun a b) := by
      simp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply]
      rfl
    rw [← hψb, hψ, hψ1]
  have hmul_u : ∀ a b : A, e (a * b) = e a + u (e a) * e b := fun a b ↦ by
    rw [mul_eq_add_lambdaFun, map_add, hlambda]
  have hu_zero : u 0 = 1 := by
    simp only [u, map_zero, lambdaFun_zero, AddEquiv.apply_symm_apply]
  have hu_mul : ∀ a b : A, u (e (a * b)) = u (e a) * u (e b) := fun a b ↦ by
    calc
      u (e (a * b)) = e (lambdaFun (a * b) (e.symm 1)) := by simp [u]
      _ = e (lambdaFun a (lambdaFun b (e.symm 1))) := by rw [lambdaFun_mul]
      _ = u (e a) * e (lambdaFun b (e.symm 1)) := hlambda a _
      _ = u (e a) * u (e b) := by simp [u]
  have hu_unit : ∀ z : ZMod n, IsUnit (u z) := fun z ↦ by
    have hprod : u z * u (e (e.symm z)⁻¹) = 1 := by
      calc
        u z * u (e (e.symm z)⁻¹) = u (e (e.symm z)) * u (e (e.symm z)⁻¹) := by simp
        _ = u (e (e.symm z * (e.symm z)⁻¹)) := (hu_mul _ _).symm
        _ = u 0 := by rw [mul_inv_cancel, one_eq_zero, map_zero]
        _ = 1 := hu_zero
    exact ⟨⟨u z, u (e (e.symm z)⁻¹), hprod, mul_comm (u z) _ ▸ hprod⟩, rfl⟩
  obtain ⟨g, hg_zpow⟩ := IsCyclic.exists_generator (α := A)
  have hg_nat : ∀ a : A, ∃ m : ℕ, g ^ m = a := fun a ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg_zpow a)
    have hd_int : (0 : ℤ) < orderOf g := Nat.cast_pos.mpr (orderOf_pos g)
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hd_int)),
      zpow_mod_orderOf]
  let g₀ : ZMod n := e g
  let c : ZMod n := u g₀
  have hpow_u : ∀ m : ℕ, u (e (g ^ m)) = c ^ m := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_eq_zero, map_zero, hu_zero]
    | succ m ih => rw [pow_succ', hu_mul, ih, pow_succ']
  have hpow_e : ∀ m : ℕ, e (g ^ m) = g₀ * ∑ j ∈ Finset.range m, c ^ j := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, one_eq_zero, map_zero, Finset.range_zero, Finset.sum_empty,
        MulZeroClass.mul_zero]
    | succ m ih =>
      have hsum : (∑ k ∈ Finset.range m, c ^ (k + 1)) = c * ∑ k ∈ Finset.range m, c ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' c k
      rw [pow_succ', hmul_u, ih, Finset.sum_range_succ', pow_zero, hsum]
      change g₀ + c * (g₀ * ∑ j ∈ Finset.range m, c ^ j) =
        g₀ * (c * ∑ j ∈ Finset.range m, c ^ j + 1)
      ring
  have hgeom_ring : ∀ m : ℕ, (c - 1) * (∑ j ∈ Finset.range m, c ^ j) = c ^ m - 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, _root_.mul_add, ih, pow_succ]; ring
  obtain ⟨m₁, hm₁⟩ := hg_nat (e.symm 1)
  have hprod_g₀ : g₀ * ∑ j ∈ Finset.range m₁, c ^ j = 1 := by
    rw [← hpow_e m₁, hm₁, AddEquiv.apply_symm_apply]
  let ug₀ : (ZMod n)ˣ := ⟨g₀, ∑ j ∈ Finset.range m₁, c ^ j, hprod_g₀, mul_comm g₀ _ ▸ hprod_g₀⟩
  let δ : ZMod n := (↑ug₀⁻¹ : ZMod n) * (c - 1)
  have hu_eq : ∀ z : ZMod n, u z = 1 + δ * z := fun z ↦ by
    obtain ⟨m, hm⟩ := hg_nat (e.symm z)
    have hmz : e (g ^ m) = z := by rw [hm, AddEquiv.apply_symm_apply]
    have hrel : (c - 1) * z = g₀ * (u z - 1) := by
      rw [← hmz, hpow_u, hpow_e, ← hgeom_ring]; ring
    have hinv_g₀ : (↑ug₀⁻¹ : ZMod n) * g₀ = 1 := ug₀.inv_mul
    have hδz : δ * z = u z - 1 := by
      calc
        δ * z = (↑ug₀⁻¹ : ZMod n) * ((c - 1) * z) := by ring
        _ = (↑ug₀⁻¹ : ZMod n) * g₀ * (u z - 1) := by rw [hrel]; ring
        _ = u z - 1 := by rw [hinv_g₀, one_mul]
    calc
      u z = 1 + (u z - 1) := by ring
      _ = 1 + δ * z := by rw [hδz]
  exact ⟨δ, g, hg_nat, fun z ↦ hu_eq z ▸ hu_unit z, fun x y ↦ by rw [hmul_u, hu_eq]; ring⟩

private lemma isBicyclicParam_of_mul_law {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A]
    (e : A ≃+ ZMod n) {δ : ZMod n} {g : A}
    (hg_nat : ∀ a : A, ∃ m : ℕ, g ^ m = a)
    (hunit : ∀ z : ZMod n, IsUnit (1 + δ * z))
    (hmul_δ : ∀ x y : A, e (x * y) = e x + e y + δ * e x * e y) :
    ZMod.IsBicyclicParam n δ := by
  have hp_dvd : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ δ.val := by
    intro p hp hpn
    by_contra hp_ndvd
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let π : ZMod n →+* ZMod p := ZMod.castHom hpn (ZMod p)
    have hπδ_eq : π δ = (δ.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val δ]
      exact map_natCast π δ.val
    have hπδ_unit : IsUnit (π δ) := by
      rw [hπδ_eq, ZMod.isUnit_iff_coprime]
      exact (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
    let z₀ : ZMod p := -(π δ)⁻¹
    let z : ZMod n := (z₀.val : ZMod n)
    have hπz : π z = z₀ := by dsimp only [z]; rw [map_natCast, ZMod.natCast_zmod_val]
    have hunit_p : IsUnit (π (1 + δ * z)) := (hunit z).map π
    have hzero_p : π (1 + δ * z) = 0 := by
      rw [map_add, map_one, map_mul, hπz]
      dsimp only [z₀]
      have hsub : 1 + π δ * -(π δ)⁻¹ = 1 - π δ * (π δ)⁻¹ := by ring
      rw [hsub, ZMod.mul_inv_of_unit (π δ) hπδ_unit, sub_self]
    rw [hzero_p] at hunit_p
    exact not_isUnit_zero hunit_p
  refine ⟨hp_dvd, fun h4n ↦ ?_⟩
  have h2δ : 2 ∣ δ.val := hp_dvd 2 Nat.prime_two (dvd_trans ⟨2, rfl⟩ h4n)
  by_contra h4_ndvd
  have hmod4 : δ.val % 4 = 2 := by omega
  let π₄ : ZMod n →+* ZMod 4 := ZMod.castHom h4n (ZMod 4)
  have hπ₄δ : π₄ δ = 2 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val δ]
    rw [map_natCast, ← ZMod.natCast_mod δ.val 4, hmod4]; rfl
  have hπ₄_mul : ∀ x y : A, π₄ (e (x * y)) = π₄ (e x) + π₄ (e y) + 2 * π₄ (e x) * π₄ (e y) :=
    fun x y ↦ by simpa only [map_add, map_mul, hπ₄δ] using congrArg π₄ (hmul_δ x y)
  have hsq0 : π₄ (e (g * g)) = 0 := by rw [hπ₄_mul]; exact zmod4_double_add_two_sq (π₄ (e g))
  have heven : ∀ k : ℕ, π₄ (e ((g * g) ^ k)) = 0 := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_eq_zero, map_zero, map_zero]
    | succ k ih => rw [pow_succ', hπ₄_mul, hsq0, ih]; rfl
  have htwo_vals : ∀ m : ℕ, π₄ (e (g ^ m)) = 0 ∨ π₄ (e (g ^ m)) = π₄ (e g) := fun m ↦ by
    have hm_div : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · left
      rw [show m = 2 * (m / 2) by omega, pow_mul, sq]
      exact heven (m / 2)
    · right
      rw [show m = 2 * (m / 2) + 1 by omega, pow_succ', pow_mul, sq, hπ₄_mul, heven (m / 2)]
      ring
  obtain ⟨m₁, hm₁⟩ := hg_nat (e.symm 1)
  have hπ₄1 : π₄ (e (g ^ m₁)) = 1 := by rw [hm₁, AddEquiv.apply_symm_apply, map_one]
  have hπ₄g : π₄ (e g) = 1 := by
    rcases htwo_vals m₁ with h0 | hg1
    · rw [hπ₄1] at h0; exact absurd h0 (by decide)
    · rw [← hg1, hπ₄1]
  obtain ⟨m₂, hm₂⟩ := hg_nat (e.symm 2)
  have hπ₄2 : π₄ (e (g ^ m₂)) = 2 := by rw [hm₂, AddEquiv.apply_symm_apply, map_ofNat]
  rcases htwo_vals m₂ with h0 | hg2
  · rw [hπ₄2] at h0; exact absurd h0 (by decide)
  · rw [hπ₄2, hπ₄g] at hg2; exact absurd hg2 (by decide)

/-- **Rump's necessity theorem**: if $A$ is a skew left brace with cyclic multiplicative group and
`e : A ≃+ ZMod n` ($n \ne 0$) is an additive group isomorphism, then there exists a unique
`δ : ZMod n` such that `ZMod.IsBicyclicParam n δ` and
`e (x * y) = e x + e y + δ * e x * e y` for all `x, y : A`. -/
theorem existsUnique_isBicyclicParam_of_addEquiv {n : ℕ} [NeZero n] {A : Type*}
    [SkewLeftBrace A] [IsCyclic A] (e : A ≃+ ZMod n) :
    ∃! δ : ZMod n, ZMod.IsBicyclicParam n δ ∧
      ∀ x y : A, e (x * y) = e x + e y + δ * e x * e y := by
  obtain ⟨δ, g, hg_nat, hunit, hmul_δ⟩ := exists_mul_law_of_addEquiv e
  refine ⟨δ, ⟨isBicyclicParam_of_mul_law e hg_nat hunit hmul_δ, hmul_δ⟩, fun δ' ⟨_, hmul_δ'⟩ ↦ ?_⟩
  have h1 := hmul_δ (e.symm 1) (e.symm 1)
  have h2 := hmul_δ' (e.symm 1) (e.symm 1)
  simp only [AddEquiv.apply_symm_apply, mul_one] at h1 h2
  exact add_left_cancel (a := (1 : ZMod n) + 1) (h2.symm.trans h1)

/-- The canonical admissible parameter in `ZMod.BicyclicParam n` extracted from a bicyclic skew
left brace $A$ equipped with an additive isomorphism `e : A ≃+ ZMod n` ($n \ne 0$). -/
noncomputable def bicyclicParamOfAddEquiv {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A]
    [IsCyclic A] (e : A ≃+ ZMod n) : ZMod.BicyclicParam n :=
  ⟨(existsUnique_isBicyclicParam_of_addEquiv e).choose,
    (existsUnique_isBicyclicParam_of_addEquiv e).choose_spec.1.1⟩

/-- Definitional equality for `SkewLeftBrace.bicyclicParamOfAddEquiv`. -/
theorem bicyclicParamOfAddEquiv_def {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A] [IsCyclic A]
    (e : A ≃+ ZMod n) :
    bicyclicParamOfAddEquiv e =
      ⟨(existsUnique_isBicyclicParam_of_addEquiv e).choose,
        (existsUnique_isBicyclicParam_of_addEquiv e).choose_spec.1.1⟩ := rfl

/-- Multiplication law in $A$ under `e : A ≃+ ZMod n` in terms of
`SkewLeftBrace.bicyclicParamOfAddEquiv e`. -/
theorem bicyclicParamOfAddEquiv_map_mul {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A]
    [IsCyclic A] (e : A ≃+ ZMod n) (x y : A) :
    e (x * y) = e x + e y + (bicyclicParamOfAddEquiv e).val * e x * e y :=
  (existsUnique_isBicyclicParam_of_addEquiv e).choose_spec.1.2 x y

/-- Uniqueness characterization of `SkewLeftBrace.bicyclicParamOfAddEquiv e`: any `δ : ZMod n`
satisfying `e (x * y) = e x + e y + δ * e x * e y` for all `x, y : A` equals
`(bicyclicParamOfAddEquiv e).val`. -/
theorem eq_bicyclicParamOfAddEquiv {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A] [IsCyclic A]
    (e : A ≃+ ZMod n) {δ : ZMod n}
    (hmul : ∀ x y : A, e (x * y) = e x + e y + δ * e x * e y) :
    δ = (bicyclicParamOfAddEquiv e).val := by
  have h1 := hmul (e.symm 1) (e.symm 1)
  have h2 := bicyclicParamOfAddEquiv_map_mul e (e.symm 1) (e.symm 1)
  simp only [AddEquiv.apply_symm_apply, mul_one] at h1 h2
  exact add_left_cancel (a := (1 : ZMod n) + 1) (h1.symm.trans h2)

/-- Construct a bundled `SkewLeftBraceEquiv` from a skew left brace $A$ to
`ZMod.BicyclicBrace n δ` given an additive isomorphism `e : A ≃+ ZMod n` intertwining
multiplication with $x + y + \delta x y$. -/
def equivBicyclicBraceOfMulLaw {n : ℕ} {A : Type*} [SkewLeftBrace A] (δ : ZMod.BicyclicParam n)
    (e : A ≃+ ZMod n) (hmul : ∀ x y : A, e (x * y) = e x + e y + δ.val * e x * e y) :
    SkewLeftBraceEquiv A (ZMod.BicyclicBrace n δ) where
  toAddEquiv := e.trans (ZMod.BicyclicBrace.addEquiv n δ).symm
  map_mul' x y := ZMod.BicyclicBrace.ext (hmul x y)

/-- Definitional equality for `SkewLeftBrace.equivBicyclicBraceOfMulLaw`. -/
theorem equivBicyclicBraceOfMulLaw_def {n : ℕ} {A : Type*} [SkewLeftBrace A]
    (δ : ZMod.BicyclicParam n) (e : A ≃+ ZMod n)
    (hmul : ∀ x y : A, e (x * y) = e x + e y + δ.val * e x * e y) :
    equivBicyclicBraceOfMulLaw δ e hmul =
      { toAddEquiv := e.trans (ZMod.BicyclicBrace.addEquiv n δ).symm
        map_mul' := fun x y ↦ ZMod.BicyclicBrace.ext (hmul x y) } := rfl

@[simp, grind =]
theorem equivBicyclicBraceOfMulLaw_apply {n : ℕ} {A : Type*} [SkewLeftBrace A]
    (δ : ZMod.BicyclicParam n) (e : A ≃+ ZMod n)
    (hmul : ∀ x y : A, e (x * y) = e x + e y + δ.val * e x * e y) (x : A) :
    equivBicyclicBraceOfMulLaw δ e hmul x = ZMod.BicyclicBrace.ofZMod (e x) := rfl

@[simp, grind =]
theorem equivBicyclicBraceOfMulLaw_symm_apply {n : ℕ} {A : Type*} [SkewLeftBrace A]
    (δ : ZMod.BicyclicParam n) (e : A ≃+ ZMod n)
    (hmul : ∀ x y : A, e (x * y) = e x + e y + δ.val * e x * e y)
    (y : ZMod.BicyclicBrace n δ) :
    (equivBicyclicBraceOfMulLaw δ e hmul).symm y = e.symm y.toZMod := rfl

/-- Canonical skew left brace isomorphism from a bicyclic skew left brace $A$ equipped with
`e : A ≃+ ZMod n` ($n \ne 0$) onto `ZMod.BicyclicBrace n (bicyclicParamOfAddEquiv e)`. -/
noncomputable def equivBicyclicBraceOfAddEquiv {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A]
    [IsCyclic A] (e : A ≃+ ZMod n) :
    SkewLeftBraceEquiv A (ZMod.BicyclicBrace n (bicyclicParamOfAddEquiv e)) :=
  equivBicyclicBraceOfMulLaw (bicyclicParamOfAddEquiv e) e (bicyclicParamOfAddEquiv_map_mul e)

/-- Definitional equality for `SkewLeftBrace.equivBicyclicBraceOfAddEquiv`. -/
theorem equivBicyclicBraceOfAddEquiv_def {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A]
    [IsCyclic A] (e : A ≃+ ZMod n) :
    equivBicyclicBraceOfAddEquiv e =
      equivBicyclicBraceOfMulLaw (bicyclicParamOfAddEquiv e) e
        (bicyclicParamOfAddEquiv_map_mul e) := rfl

@[simp, grind =]
theorem equivBicyclicBraceOfAddEquiv_apply {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A]
    [IsCyclic A] (e : A ≃+ ZMod n) (x : A) :
    equivBicyclicBraceOfAddEquiv e x = ZMod.BicyclicBrace.ofZMod (e x) := rfl

@[simp, grind =]
theorem equivBicyclicBraceOfAddEquiv_symm_apply {n : ℕ} [NeZero n] {A : Type*} [SkewLeftBrace A]
    [IsCyclic A] (e : A ≃+ ZMod n)
    (y : ZMod.BicyclicBrace n (bicyclicParamOfAddEquiv e)) :
    (equivBicyclicBraceOfAddEquiv e).symm y = e.symm y.toZMod := rfl

/-- **Rump's classification of finite bicyclic skew left braces**: a finite skew left brace $A$
is bicyclic if and only if it is isomorphic as a skew left brace to `ZMod.BicyclicBrace n δ` for
some $n \ne 0$ and some admissible parameter `δ : ZMod.BicyclicParam n`. -/
theorem isBicyclic_iff_exists_bicyclicBrace_equiv {A : Type*} [SkewLeftBrace A] [Finite A] :
    IsBicyclic A ↔
      ∃ (n : ℕ) (_ : NeZero n) (δ : ZMod.BicyclicParam n),
        Nonempty (SkewLeftBraceEquiv A (ZMod.BicyclicBrace n δ)) := by
  constructor
  · rintro ⟨hadd, hmul⟩
    have hn : NeZero (Nat.card A) := ⟨Nat.ne_of_gt Nat.card_pos⟩
    let e : A ≃+ ZMod (Nat.card A) := (zmodAddCyclicAddEquiv hadd).symm
    exact ⟨Nat.card A, hn, bicyclicParamOfAddEquiv e, ⟨equivBicyclicBraceOfAddEquiv e⟩⟩
  · rintro ⟨n, _, δ, ⟨e⟩⟩
    exact (_root_.SkewLeftBraceEquiv.isBicyclic_iff e).mpr (ZMod.BicyclicBrace.isBicyclic δ)

end SkewLeftBrace

namespace ZMod

/-- In `ZMod n`, `(1 + δ) ^ 2 = 1` holds if and only if `δ * (2 + δ) = 0`. -/
theorem one_add_sq_eq_one_iff {n : ℕ} {δ : ZMod n} :
    (1 + δ) ^ 2 = 1 ↔ δ * (2 + δ) = 0 := by
  have hsub : (1 + δ) ^ 2 - 1 = δ * (2 + δ) := by ring
  rw [← sub_eq_zero, hsub]

/-- **Dihedral-compatibility involution criterion**: for $n \ne 0$ and `δ : ZMod n`, `δ` is an
admissible bicyclic parameter modulo $n$ satisfying `(1 + δ) ^ 2 = 1` in `ZMod n` if and only if
either `δ = 0`, or `8 ∣ n` and `δ = ((n / 2 : ℕ) : ZMod n)`. -/
theorem isBicyclicParam_and_one_add_sq_eq_one_iff {n : ℕ} [NeZero n] {δ : ZMod n} :
    (IsBicyclicParam n δ ∧ (1 + δ) ^ 2 = 1) ↔
      δ = 0 ∨ (8 ∣ n ∧ δ = ((n / 2 : ℕ) : ZMod n)) := by
  rw [one_add_sq_eq_one_iff]
  constructor
  · rintro ⟨hδ, hprod⟩
    let d : ℕ := δ.val
    have hd_lt : d < n := ZMod.val_lt δ
    have hd_cast : (d : ZMod n) = δ := ZMod.natCast_zmod_val δ
    have hdvd_prod : n ∣ d * (2 + d) := by
      have hcast : ((d * (2 + d) : ℕ) : ZMod n) = 0 := by
        push_cast
        rwa [hd_cast]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hprime_pow : ∀ p e : ℕ, p.Prime → p ^ e ∣ n →
        p ^ e ∣ 2 * d ∧ (¬ 8 ∣ n → p ^ e ∣ d) := by
      intro p e hp hpen
      rcases eq_or_ne e 0 with rfl | he0
      · simp
      have hpn : p ∣ n := dvd_trans (dvd_pow_self p he0) hpen
      have hpd : p ∣ d := hδ.1 p hp hpn
      have hpe_prod : p ^ e ∣ d * (2 + d) := dvd_trans hpen hdvd_prod
      by_cases hp2 : p = 2
      · subst hp2
        by_cases he3 : 3 ≤ e
        · have h8n : 8 ∣ n :=
            dvd_trans (show 2 ^ 3 ∣ 2 ^ e from Nat.pow_dvd_pow 2 he3) hpen
          have h4n : 4 ∣ n := dvd_trans ⟨2, rfl⟩ h8n
          rcases hδ.2 h4n with ⟨m, hm⟩
          change d = 4 * m at hm
          have hrew : d * (2 + d) = (2 * d) * (1 + 2 * m) := by
            rw [hm]
            ring
          rw [hrew] at hpe_prod
          have hcop : (2 ^ e).Coprime (1 + 2 * m) := by
            refine Nat.Coprime.pow_left e ?_
            rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
            omega
          exact ⟨hcop.dvd_of_dvd_mul_right hpe_prod, fun hnot8 ↦ absurd h8n hnot8⟩
        · have he12 : e = 1 ∨ e = 2 := by omega
          have hpe_d : 2 ^ e ∣ d := by
            rcases he12 with rfl | rfl
            · simpa using hpd
            · exact hδ.2 hpen
          exact ⟨dvd_mul_of_dvd_right hpe_d 2, fun _ ↦ hpe_d⟩
      · have hcop : (p ^ e).Coprime (2 + d) := by
          refine Nat.Coprime.pow_left e ?_
          rw [hp.coprime_iff_not_dvd]
          intro hp2d
          have hp_two : p ∣ 2 := (Nat.dvd_add_iff_left hpd).mpr hp2d
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_two)
        have hpe_d : p ^ e ∣ d := hcop.dvd_of_dvd_mul_right hpe_prod
        exact ⟨dvd_mul_of_dvd_right hpe_d 2, fun _ ↦ hpe_d⟩
    have hn_2d : n ∣ 2 * d :=
      (Nat.dvd_iff_prime_pow_dvd_dvd (2 * d) n).mpr fun p e hp hpen ↦
        (hprime_pow p e hp hpen).1
    by_cases hd0 : d = 0
    · left
      rw [← hd_cast, hd0, Nat.cast_zero]
    · right
      have h8n : 8 ∣ n := by
        by_contra hnot8
        have hn_d : n ∣ d :=
          (Nat.dvd_iff_prime_pow_dvd_dvd d n).mpr fun p e hp hpen ↦
            (hprime_pow p e hp hpen).2 hnot8
        exact hd0 (Nat.eq_zero_of_dvd_of_lt hn_d hd_lt)
      rcases hn_2d with ⟨q, hq⟩
      have hq_ne0 : q ≠ 0 := by
        rintro rfl
        omega
      have hq_lt2 : q < 2 := by
        by_contra hge2
        have hle : n * 2 ≤ n * q := Nat.mul_le_mul_left n (by omega)
        omega
      have hq1 : q = 1 := by omega
      have h2d_eq : 2 * d = n := by
        rw [hq1, mul_one] at hq
        exact hq
      have hd_half : d = n / 2 := by omega
      refine ⟨h8n, ?_⟩
      rw [← hd_cast, hd_half]
  · rintro (rfl | ⟨h8n, rfl⟩)
    · exact ⟨isBicyclicParam_zero n, by ring⟩
    · rcases h8n with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        have hn0 : 8 * k ≠ 0 := NeZero.ne (8 * k)
        omega
      have hdiv : 8 * k / 2 = 4 * k := by omega
      rw [hdiv]
      have hval : ((4 * k : ℕ) : ZMod (8 * k)).val = 4 * k :=
        ZMod.val_natCast_of_lt (by omega)
      refine ⟨⟨fun p hp hp8k ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
      · rw [hval]
        have hp_mul : p ∣ 2 * (4 * k) := by simpa [← mul_assoc] using hp8k
        rcases hp.dvd_mul.mp hp_mul with hp2 | hp4k
        · exact dvd_mul_of_dvd_left (dvd_trans hp2 ⟨2, rfl⟩) k
        · exact hp4k
      · rw [hval]
        exact ⟨k, rfl⟩
      · have hcast : (((4 * k) * (2 + 4 * k) : ℕ) : ZMod (8 * k)) =
            ((4 * k : ℕ) : ZMod (8 * k)) * (2 + ((4 * k : ℕ) : ZMod (8 * k))) := by push_cast; ring
        rw [← hcast, ZMod.natCast_eq_zero_iff]
        exact ⟨1 + 2 * k, by ring⟩

/-- Equivalent product form of `ZMod.isBicyclicParam_and_one_add_sq_eq_one_iff`: for $n \ne 0$
and `δ : ZMod n`, `IsBicyclicParam n δ ∧ δ * (2 + δ) = 0` holds if and only if either `δ = 0`,
or `8 ∣ n` and `δ = ((n / 2 : ℕ) : ZMod n)`. -/
theorem isBicyclicParam_and_mul_two_add_eq_zero_iff {n : ℕ} [NeZero n] {δ : ZMod n} :
    (IsBicyclicParam n δ ∧ δ * (2 + δ) = 0) ↔
      δ = 0 ∨ (8 ∣ n ∧ δ = ((n / 2 : ℕ) : ZMod n)) := by
  rw [← one_add_sq_eq_one_iff, isBicyclicParam_and_one_add_sq_eq_one_iff]

end ZMod

end RumpNecessityAndInvolution

section BicyclicWitnesses

namespace ZMod

/-- At $n = 8$, $\delta = 4 \in \mathbb{Z}/8\mathbb{Z}$ is an admissible bicyclic parameter. -/
theorem isBicyclicParam_eight_four : IsBicyclicParam 8 4 :=
  (isBicyclicParam_and_one_add_sq_eq_one_iff.mpr (Or.inr ⟨dvd_rfl, rfl⟩)).1

/-- Bundled admissible parameter $\delta = 4 \in \mathbb{Z}/8\mathbb{Z}$ (`ZMod.BicyclicParam 8`).
-/
def bicyclicParamEightFour : BicyclicParam 8 :=
  ⟨4, isBicyclicParam_eight_four⟩

/-- Definitional equality for `ZMod.bicyclicParamEightFour`. -/
theorem bicyclicParamEightFour_def :
    bicyclicParamEightFour = ⟨4, isBicyclicParam_eight_four⟩ := rfl

@[simp, grind =]
theorem val_bicyclicParamEightFour : bicyclicParamEightFour.val = 4 := rfl

/-- At $n = 4$, $\delta = 2 \in \mathbb{Z}/4\mathbb{Z}$ is not an admissible bicyclic parameter
modulo $4$ because $4 \mid 4$ while $4 \nmid 2$. -/
theorem not_isBicyclicParam_four_two : ¬ IsBicyclicParam 4 2 := by
  rw [isBicyclicParam_iff]
  rintro ⟨_, h4⟩
  have hdvd : 4 ∣ (2 : ZMod 4).val := h4 dvd_rfl
  have hval : (2 : ZMod 4).val = 2 := rfl
  rw [hval] at hdvd
  omega

namespace BicyclicBrace

/-- The bicyclic brace $B(8, 4)$ of order $8$ is not a trivial skew left brace. -/
theorem not_isTrivial_eight_four :
    ¬ SkewLeftBrace.IsTrivial (BicyclicBrace 8 bicyclicParamEightFour) := by
  rw [isTrivial_iff, val_bicyclicParamEightFour]
  decide

/-- The bicyclic skew left brace $B(8, 4)$ of order $8$ is nontrivial, not a trivial skew left
brace, and has parameter $\delta = 4 \ne 0$ satisfying $(1 + 4)^2 = 1$ in `ZMod 8`. -/
theorem exists_nontrivial_bicyclic_involution :
    ∃ δ : BicyclicParam 8,
      Nontrivial (BicyclicBrace 8 δ) ∧
        SkewLeftBrace.IsBicyclic (BicyclicBrace 8 δ) ∧
        ¬ SkewLeftBrace.IsTrivial (BicyclicBrace 8 δ) ∧
        δ.val ≠ 0 ∧ (1 + δ.val) ^ 2 = 1 :=
  ⟨bicyclicParamEightFour, inferInstance, isBicyclic bicyclicParamEightFour,
    not_isTrivial_eight_four, by decide, by decide⟩

end BicyclicBrace

end ZMod

namespace ZMod4LeftBrace

/-- Sharpness of the $4 \mid n \implies 4 \mid \delta$ condition: `ZMod4LeftBrace` realizes
$a \cdot b = a + (1 + 2 a) b$ on `ZMod 4` ($\delta = 2$), which is a genuine left brace of order
$4$ whose multiplicative group has exponent $2$ and is therefore not cyclic. -/
theorem not_isCyclic : ¬ IsCyclic ZMod4LeftBrace := by
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ZMod4LeftBrace)
  have hsq : ∀ x : ZMod4LeftBrace, x * x = 1 := by decide
  have hmem : ∀ x : ZMod4LeftBrace, x = 1 ∨ x = g := by
    intro x
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hpow2 : g ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq, hsq g]
    have hmod : g ^ k = g ^ (k % 2) := by
      have hk : k = 2 * (k / 2) + k % 2 := by omega
      conv_lhs => rw [hk]
      rw [zpow_add, zpow_mul, hpow2, one_zpow, one_mul]
    rw [hmod]
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · left; rw [hk0, zpow_zero]
    · right; rw [hk1, zpow_one]
  rcases hmem (mk 1) with h1 | h1
  · exact absurd h1 (by decide)
  · rcases hmem (mk 2) with h2 | h2
    · exact absurd h2 (by decide)
    · have h12 : mk 1 = mk 2 := h1.trans h2.symm
      exact absurd h12 (by decide)

end ZMod4LeftBrace

end BicyclicWitnesses
