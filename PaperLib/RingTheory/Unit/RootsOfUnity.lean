module

public import TauCeti.RingTheory.RootsOfUnity.Action
public import TauCeti.RingTheory.RootsOfUnity.Henselian

import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Subgroup Decompositions, Exact Power Sequences, and Enough Roots of Unity

This module develops the monoid-theoretic and ring-theoretic structure of groups of roots of unity
`rootsOfUnity n M`, divisibility power transition homomorphisms `rootsOfUnityPowOfDvd`, and
commutative monoids satisfying `HasEnoughRootsOfUnity M n`, proved under standard Lean axioms:

1. **Coprime subgroup join and Chinese remainder decompositions**: Over any commutative monoid `M`
   and coprime orders `m.Coprime n`, the subgroups `rootsOfUnity m M` and `rootsOfUnity n M` have
   trivial intersection (`PaperLib.rootsOfUnity.inf_eq_bot_of_coprime`) and generate
   `rootsOfUnity (m * n) M` (`PaperLib.rootsOfUnity.sup_eq_of_coprime`). Multiplication defines
   the group isomorphism `PaperLib.rootsOfUnity.prodMulEquivOfCoprime` with explicit Bézout
   inverse formulas (`PaperLib.rootsOfUnity.coe_prodMulEquivOfCoprime_symm_fst`,
   `PaperLib.rootsOfUnity.coe_prodMulEquivOfCoprime_symm_snd`), while for nonzero `m` and `n` the
   pair of divisibility transitions defines the inverse-direction isomorphism
   `PaperLib.rootsOfUnity.powProdMulEquivOfCoprime`. For any finite pairwise-coprime family
   `f : ι → ℕ`, coordinatewise multiplication yields `PaperLib.rootsOfUnity.piMulEquiv`,
   specializing for nonzero `n` to `PaperLib.rootsOfUnity.primaryMulEquiv` across `n.primeFactors`.
2. **Equivariance and exactness of divisibility transitions**: For `n ∣ m`, the transition map
   `rootsOfUnityPowOfDvd` is equivariant for any monoid action on `Mˣ` by multiplicative
   endomorphisms (`PaperLib.rootsOfUnity.powOfDvd_smul`), and subgroup inclusion identifies
   `rootsOfUnity (m / n) M` with `(rootsOfUnityPowOfDvd h).ker`
   (`PaperLib.rootsOfUnity.divMulEquivKerPowOfDvd`). When `m ≠ 0` and `HasEnoughRootsOfUnity M m`,
   `rootsOfUnityPowOfDvd` is surjective (`PaperLib.rootsOfUnity.powOfDvd_surjective`) and induces
   the quotient isomorphism `PaperLib.rootsOfUnity.quotientKerPowOfDvdMulEquiv`.
3. **Permanence, descent, and direct-product cyclicity obstruction**: `HasEnoughRootsOfUnity` is
   invariant under `MulEquiv` (`PaperLib.MulEquiv.hasEnoughRootsOfUnity_congr`,
   `PaperLib.HasEnoughRootsOfUnity.of_mulEquiv`), closed under coprime products of orders
   (`PaperLib.HasEnoughRootsOfUnity.mul_of_coprime`,
   `PaperLib.HasEnoughRootsOfUnity.mul_iff_of_coprime`) and least common multiples in integral
   domains (`PaperLib.HasEnoughRootsOfUnity.lcm`, `PaperLib.HasEnoughRootsOfUnity.lcm_iff`),
   descends and lifts across integrally closed extensions
   (`PaperLib.HasEnoughRootsOfUnity.iff_of_isIntegrallyClosedIn`) and Henselian local reductions at
   invertible orders (`PaperLib.HasEnoughRootsOfUnity.iff_residueField_of_henselian`), and fails on
   direct products `M × N` at orders `n ≥ 2` whenever both factors admit primitive `n`-th roots of
   unity (`PaperLib.IsPrimitiveRoot.prod_mk`, `PaperLib.rootsOfUnity.prodEquiv`,
   `PaperLib.rootsOfUnity.not_isCyclic_prod`, `PaperLib.HasEnoughRootsOfUnity.not_prod`),
   witnessed concretely on `ℤ`, `ℤ × ℤ`, and `ZMod 7`.

## Main definitions

* `PaperLib.rootsOfUnity.prodMulEquivOfCoprime`, `PaperLib.rootsOfUnity.powProdMulEquivOfCoprime`:
  coprime Chinese remainder product and power-transition group isomorphisms.
* `PaperLib.rootsOfUnity.piMulEquiv`, `PaperLib.rootsOfUnity.primaryMulEquiv`: finite-family
  Chinese remainder isomorphism and primary decomposition over `n.primeFactors`.
* `PaperLib.rootsOfUnity.divMulEquivKerPowOfDvd`,
  `PaperLib.rootsOfUnity.quotientKerPowOfDvdMulEquiv`: kernel and quotient group isomorphisms for
  `rootsOfUnityPowOfDvd`.
* `PaperLib.rootsOfUnity.prodEquiv`: coordinatewise projection isomorphism for
  `rootsOfUnity n (M × N)`.

## Main results

* `PaperLib.rootsOfUnity.inf_eq_bot_of_coprime`, `PaperLib.rootsOfUnity.sup_eq_of_coprime`,
  `PaperLib.rootsOfUnity.exists_mul_eq_of_mem_mul_of_coprime`: trivial intersection and internal
  join of `rootsOfUnity m M` and `rootsOfUnity n M` for `m.Coprime n`.
* `PaperLib.rootsOfUnity.powOfDvd_smul`, `PaperLib.rootsOfUnity.powOfDvd_surjective`:
  equivariance and surjectivity of `rootsOfUnityPowOfDvd`.
* `PaperLib.HasEnoughRootsOfUnity.of_mulEquiv`,
  `PaperLib.MulEquiv.hasEnoughRootsOfUnity_congr`, `PaperLib.IsPrimitiveRoot.mul_of_coprime`,
  `PaperLib.HasEnoughRootsOfUnity.mul_of_coprime`,
  `PaperLib.HasEnoughRootsOfUnity.mul_iff_of_coprime`, `PaperLib.HasEnoughRootsOfUnity.lcm`,
  `PaperLib.HasEnoughRootsOfUnity.lcm_iff`,
  `PaperLib.HasEnoughRootsOfUnity.iff_of_isIntegrallyClosedIn`,
  `PaperLib.HasEnoughRootsOfUnity.iff_residueField_of_henselian`: permanence, descent, and
  Henselian lifting laws for `HasEnoughRootsOfUnity`.
* `PaperLib.IsPrimitiveRoot.prod_mk`, `PaperLib.rootsOfUnity.not_isCyclic_prod`,
  `PaperLib.HasEnoughRootsOfUnity.not_prod`, `PaperLib.HasEnoughRootsOfUnity.int_two`,
  `PaperLib.HasEnoughRootsOfUnity.not_int_prod_two`,
  `PaperLib.HasEnoughRootsOfUnity.zmod_seven_six`: direct-product cyclicity obstruction and
  concrete nontrivial witnesses on `ℤ`, `ℤ × ℤ`, and `ZMod 7`.

## References

* Serge Lang, *Algebra*, 3rd ed., Springer, New York, 2002,
  DOI `10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
* Jürgen Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer-Verlag, Berlin, 1999, DOI `10.1007/978-3-662-03983-0`, ISBN `3-540-65399-6`.
* Nicolas Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  ISBN `3-540-64243-9`.
-/

public section

open TauCeti

namespace PaperLib

/-! ### 1. Coprime subgroup join and Chinese remainder decompositions -/

namespace rootsOfUnity

section CoprimeCRT

variable {M : Type*} [CommMonoid M] {m n : ℕ}

private lemma bezout_gcdA_gcdB (hmn : m.Coprime n) :
    m.gcdA n * (m : ℤ) + m.gcdB n * (n : ℤ) = 1 := by
  have h := m.gcd_eq_gcd_ab n
  rw [hmn.gcd_eq_one, Nat.cast_one] at h
  linarith

private lemma zpow_mul_mem_rootsOfUnity_left {ζ : Mˣ} (hζ : ζ ∈ rootsOfUnity (m * n) M) (b : ℤ) :
    ζ ^ (b * (n : ℤ)) ∈ rootsOfUnity m M := by
  rw [mem_rootsOfUnity, ← zpow_natCast, ← zpow_mul,
    show b * (n : ℤ) * (m : ℤ) = ((m * n : ℕ) : ℤ) * b by push_cast; ring,
    zpow_mul, zpow_natCast, (mem_rootsOfUnity (m * n) _).mp hζ, one_zpow]

private lemma zpow_mul_mem_rootsOfUnity_right {ζ : Mˣ} (hζ : ζ ∈ rootsOfUnity (m * n) M) (a : ℤ) :
    ζ ^ (a * (m : ℤ)) ∈ rootsOfUnity n M := by
  rw [mem_rootsOfUnity, ← zpow_natCast, ← zpow_mul,
    show a * (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) * a by push_cast; ring,
    zpow_mul, zpow_natCast, (mem_rootsOfUnity (m * n) _).mp hζ, one_zpow]

private lemma zpow_eq_self_of_bezout {u : Mˣ} {k : ℕ} (hu : u ∈ rootsOfUnity k M) {x y : ℤ}
    (hxy : x * (k : ℤ) + y = 1) : u ^ y = u := by
  rw [show y = 1 - (k : ℤ) * x by linarith, zpow_sub, zpow_one, zpow_mul, zpow_natCast,
    (mem_rootsOfUnity k _).mp hu, one_zpow, inv_one, mul_one]

private lemma zpow_mul_natCast_eq_one {u : Mˣ} {k : ℕ} (hu : u ∈ rootsOfUnity k M) (x : ℤ) :
    u ^ (x * (k : ℤ)) = 1 := by
  rw [mul_comm, zpow_mul, zpow_natCast, (mem_rootsOfUnity k _).mp hu, one_zpow]

private lemma mul_zpow_bezout_fst {ξ η : Mˣ} (hξ : ξ ∈ rootsOfUnity m M)
    (hη : η ∈ rootsOfUnity n M) {a b : ℤ} (hab : a * (m : ℤ) + b * (n : ℤ) = 1) :
    (ξ * η) ^ (b * (n : ℤ)) = ξ := by
  rw [mul_zpow, zpow_eq_self_of_bezout hξ hab, zpow_mul_natCast_eq_one hη b, mul_one]

private lemma mul_zpow_bezout_snd {ξ η : Mˣ} (hξ : ξ ∈ rootsOfUnity m M)
    (hη : η ∈ rootsOfUnity n M) {a b : ℤ} (hab : a * (m : ℤ) + b * (n : ℤ) = 1) :
    (ξ * η) ^ (a * (m : ℤ)) = η := by
  rw [mul_zpow, zpow_mul_natCast_eq_one hξ a, one_mul,
    zpow_eq_self_of_bezout hη (by linarith : b * (n : ℤ) + a * (m : ℤ) = 1)]

/-- For coprime nonnegative integers `m` and `n`, the subgroups `rootsOfUnity m M` and
`rootsOfUnity n M` of `Mˣ` intersect trivially. -/
theorem inf_eq_bot_of_coprime (hmn : m.Coprime n) :
    rootsOfUnity m M ⊓ rootsOfUnity n M = ⊥ := by
  rw [rootsOfUnity_inf_rootsOfUnity, hmn.gcd_eq_one, rootsOfUnity_one]

/-- For coprime nonnegative integers `m` and `n`, every `(m * n)`-th root of unity in `M` factors
as a product of an `m`-th root of unity and an `n`-th root of unity. -/
theorem exists_mul_eq_of_mem_mul_of_coprime (hmn : m.Coprime n) {ζ : Mˣ}
    (hζ : ζ ∈ rootsOfUnity (m * n) M) :
    ∃ ξ ∈ rootsOfUnity m M, ∃ η ∈ rootsOfUnity n M, ξ * η = ζ := by
  refine ⟨ζ ^ (m.gcdB n * (n : ℤ)), zpow_mul_mem_rootsOfUnity_left hζ (m.gcdB n),
    ζ ^ (m.gcdA n * (m : ℤ)), zpow_mul_mem_rootsOfUnity_right hζ (m.gcdA n), ?_⟩
  rw [← zpow_add, add_comm, bezout_gcdA_gcdB hmn, zpow_one]

/-- For coprime nonnegative integers `m` and `n`, the subgroups `rootsOfUnity m M` and
`rootsOfUnity n M` generate `rootsOfUnity (m * n) M` inside `Mˣ`. -/
theorem sup_eq_of_coprime (hmn : m.Coprime n) :
    rootsOfUnity m M ⊔ rootsOfUnity n M = rootsOfUnity (m * n) M := by
  refine le_antisymm (sup_le (rootsOfUnity_le_of_dvd (dvd_mul_right m n))
    (rootsOfUnity_le_of_dvd (dvd_mul_left n m))) fun ζ hζ ↦ ?_
  obtain ⟨ξ, hξ, η, hη, rfl⟩ := exists_mul_eq_of_mem_mul_of_coprime hmn hζ
  exact Subgroup.mul_mem_sup hξ hη

/-- **Chinese remainder isomorphism for roots of unity at coprime orders**: for coprime `m, n : ℕ`
and any commutative monoid `M`, multiplication `(ξ, η) ↦ ξ * η` defines a canonical group
isomorphism `rootsOfUnity m M × rootsOfUnity n M ≃* rootsOfUnity (m * n) M`. -/
def prodMulEquivOfCoprime (hmn : m.Coprime n) :
    rootsOfUnity m M × rootsOfUnity n M ≃* rootsOfUnity (m * n) M where
  toFun p := ⟨(p.1 : Mˣ) * (p.2 : Mˣ), by
    rw [mem_rootsOfUnity, mul_pow, pow_mul, (mem_rootsOfUnity m _).mp p.1.2, one_pow,
      mul_comm m n, pow_mul, (mem_rootsOfUnity n _).mp p.2.2, one_pow, one_mul]⟩
  invFun ζ :=
    (⟨(ζ : Mˣ) ^ (m.gcdB n * (n : ℤ)), by exact zpow_mul_mem_rootsOfUnity_left ζ.2 (m.gcdB n)⟩,
     ⟨(ζ : Mˣ) ^ (m.gcdA n * (m : ℤ)), by exact zpow_mul_mem_rootsOfUnity_right ζ.2 (m.gcdA n)⟩)
  left_inv p := by
    exact Prod.ext
      (Subtype.ext (mul_zpow_bezout_fst p.1.2 p.2.2 (bezout_gcdA_gcdB hmn)))
      (Subtype.ext (mul_zpow_bezout_snd p.1.2 p.2.2 (bezout_gcdA_gcdB hmn)))
  right_inv ζ := Subtype.ext <| by
    dsimp only
    rw [← zpow_add, add_comm, bezout_gcdA_gcdB hmn, zpow_one]
  map_mul' _ _ := Subtype.ext (mul_mul_mul_comm _ _ _ _)

@[simp, grind =]
theorem coe_prodMulEquivOfCoprime_apply (hmn : m.Coprime n)
    (p : rootsOfUnity m M × rootsOfUnity n M) :
    (prodMulEquivOfCoprime hmn p : Mˣ) = (p.1 : Mˣ) * (p.2 : Mˣ) := by
  rfl

/-- Explicit subtype formula for `PaperLib.rootsOfUnity.prodMulEquivOfCoprime`. -/
theorem prodMulEquivOfCoprime_def (hmn : m.Coprime n)
    (p : rootsOfUnity m M × rootsOfUnity n M) :
    prodMulEquivOfCoprime hmn p =
      ⟨(p.1 : Mˣ) * (p.2 : Mˣ),
        coe_prodMulEquivOfCoprime_apply hmn p ▸ (prodMulEquivOfCoprime hmn p).2⟩ := by
  rfl

@[simp, grind =]
theorem coe_prodMulEquivOfCoprime_symm_apply_fst (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) :
    (((prodMulEquivOfCoprime hmn).symm ζ).1 : Mˣ) =
      (ζ : Mˣ) ^ (m.gcdB n * (n : ℤ)) := by
  rfl

@[simp, grind =]
theorem coe_prodMulEquivOfCoprime_symm_apply_snd (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) :
    (((prodMulEquivOfCoprime hmn).symm ζ).2 : Mˣ) =
      (ζ : Mˣ) ^ (m.gcdA n * (m : ℤ)) := by
  rfl

/-- Explicit Bézout formula for the first component of
`(PaperLib.rootsOfUnity.prodMulEquivOfCoprime hmn).symm`: for any integers `a, b : ℤ` satisfying
`a * m + b * n = 1`, the `m`-th root component of `ζ` is `ζ ^ (b * n)`. -/
theorem coe_prodMulEquivOfCoprime_symm_fst (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) {a b : ℤ} (hab : a * m + b * n = 1) :
    (((prodMulEquivOfCoprime hmn).symm ζ).1 : Mˣ) = (ζ : Mˣ) ^ (b * n) := by
  obtain ⟨⟨ξ, η⟩, rfl⟩ := (prodMulEquivOfCoprime hmn).surjective ζ
  rw [MulEquiv.symm_apply_apply, coe_prodMulEquivOfCoprime_apply]
  exact (mul_zpow_bezout_fst ξ.2 η.2 hab).symm

/-- Explicit Bézout formula for the second component of
`(PaperLib.rootsOfUnity.prodMulEquivOfCoprime hmn).symm`: for any integers `a, b : ℤ` satisfying
`a * m + b * n = 1`, the `n`-th root component of `ζ` is `ζ ^ (a * m)`. -/
theorem coe_prodMulEquivOfCoprime_symm_snd (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) {a b : ℤ} (hab : a * m + b * n = 1) :
    (((prodMulEquivOfCoprime hmn).symm ζ).2 : Mˣ) = (ζ : Mˣ) ^ (a * m) := by
  obtain ⟨⟨ξ, η⟩, rfl⟩ := (prodMulEquivOfCoprime hmn).surjective ζ
  rw [MulEquiv.symm_apply_apply, coe_prodMulEquivOfCoprime_apply]
  exact (mul_zpow_bezout_snd ξ.2 η.2 hab).symm

/-- For nonzero coprime `m, n : ℕ`, the pair of divisibility power transitions
`ζ ↦ (ζ ^ n, ζ ^ m)` defines a group isomorphism
`rootsOfUnity (m * n) M ≃* rootsOfUnity m M × rootsOfUnity n M`. -/
def powProdMulEquivOfCoprime [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    rootsOfUnity (m * n) M ≃* rootsOfUnity m M × rootsOfUnity n M where
  toFun ζ := (rootsOfUnityPowOfDvd (dvd_mul_right m n) ζ,
    rootsOfUnityPowOfDvd (dvd_mul_left n m) ζ)
  invFun p := ⟨(p.1 : Mˣ) ^ (m.gcdB n) * (p.2 : Mˣ) ^ (m.gcdA n), by
    rw [mem_rootsOfUnity, mul_pow, ← zpow_natCast (_ ^ m.gcdB n), ← zpow_mul,
      show m.gcdB n * ((m * n : ℕ) : ℤ) = (m : ℤ) * (m.gcdB n * (n : ℤ)) by push_cast; ring,
      zpow_mul, zpow_natCast, (mem_rootsOfUnity m _).mp p.1.2, one_zpow,
      ← zpow_natCast (_ ^ m.gcdA n), ← zpow_mul,
      show m.gcdA n * ((m * n : ℕ) : ℤ) = (n : ℤ) * (m.gcdA n * (m : ℤ)) by push_cast; ring,
      zpow_mul, zpow_natCast, (mem_rootsOfUnity n _).mp p.2.2, one_zpow, one_mul]⟩
  left_inv ζ := by
    have hbez := bezout_gcdA_gcdB hmn
    apply Subtype.ext
    simp only [coe_rootsOfUnityPowOfDvd_apply, Nat.mul_div_right _ (NeZero.pos m),
      Nat.mul_div_left _ (NeZero.pos n)]
    rw [← zpow_natCast (ζ : Mˣ) n, ← zpow_mul, ← zpow_natCast (ζ : Mˣ) m, ← zpow_mul,
      ← zpow_add, show (n : ℤ) * m.gcdB n + (m : ℤ) * m.gcdA n = 1 by linarith, zpow_one]
  right_inv p := by
    have hbez := bezout_gcdA_gcdB hmn
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [coe_rootsOfUnityPowOfDvd_apply, Nat.mul_div_right _ (NeZero.pos m)]
      rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_eq_self_of_bezout p.1.2 hbez,
        zpow_mul_natCast_eq_one p.2.2, mul_one]
    · simp only [coe_rootsOfUnityPowOfDvd_apply, Nat.mul_div_left _ (NeZero.pos n)]
      rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_mul_natCast_eq_one p.1.2,
        one_mul, zpow_eq_self_of_bezout p.2.2 (by linarith : m.gcdB n * (n : ℤ) + _ = 1)]
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-- Explicit component formula for `PaperLib.rootsOfUnity.powProdMulEquivOfCoprime`. -/
theorem powProdMulEquivOfCoprime_def [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) :
    powProdMulEquivOfCoprime hmn ζ =
      (rootsOfUnityPowOfDvd (dvd_mul_right m n) ζ,
        rootsOfUnityPowOfDvd (dvd_mul_left n m) ζ) := by
  rfl

@[simp, grind =]
theorem powProdMulEquivOfCoprime_fst [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) :
    (powProdMulEquivOfCoprime hmn ζ).1 =
      rootsOfUnityPowOfDvd (dvd_mul_right m n) ζ := by
  rfl

@[simp, grind =]
theorem powProdMulEquivOfCoprime_snd [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) :
    (powProdMulEquivOfCoprime hmn ζ).2 =
      rootsOfUnityPowOfDvd (dvd_mul_left n m) ζ := by
  rfl

/-- Underlying unit formula for the first component of
`PaperLib.rootsOfUnity.powProdMulEquivOfCoprime`. -/
theorem coe_powProdMulEquivOfCoprime_fst [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) :
    ((powProdMulEquivOfCoprime hmn ζ).1 : Mˣ) = (ζ : Mˣ) ^ n := by
  rw [powProdMulEquivOfCoprime_fst, coe_rootsOfUnityPowOfDvd_apply,
    Nat.mul_div_right _ (NeZero.pos m)]

/-- Underlying unit formula for the second component of
`PaperLib.rootsOfUnity.powProdMulEquivOfCoprime`. -/
theorem coe_powProdMulEquivOfCoprime_snd [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (ζ : rootsOfUnity (m * n) M) :
    ((powProdMulEquivOfCoprime hmn ζ).2 : Mˣ) = (ζ : Mˣ) ^ m := by
  rw [powProdMulEquivOfCoprime_snd, coe_rootsOfUnityPowOfDvd_apply,
    Nat.mul_div_left _ (NeZero.pos n)]

@[simp, grind =]
theorem coe_powProdMulEquivOfCoprime_symm_apply [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (p : rootsOfUnity m M × rootsOfUnity n M) :
    ((powProdMulEquivOfCoprime hmn).symm p : Mˣ) =
      (p.1 : Mˣ) ^ m.gcdB n * (p.2 : Mˣ) ^ m.gcdA n := by
  rfl

end CoprimeCRT

section FiniteCRT

variable {M : Type*} [CommMonoid M]

/-- **Finite-family Chinese remainder decomposition for roots of unity**: for any finite index
type `ι` and pairwise coprime family `f : ι → ℕ`, coordinatewise multiplication defines a
canonical group isomorphism `(∀ i, rootsOfUnity (f i) M) ≃* rootsOfUnity (∏ i, f i) M`. -/
noncomputable def piMulEquiv {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hcop : Pairwise fun i j ↦ (f i).Coprime (f j)) :
    (∀ i, rootsOfUnity (f i) M) ≃* rootsOfUnity (∏ i, f i) M :=
  MulEquiv.ofBijective
    ({ toFun := fun ζ ↦ ⟨∏ i, (ζ i : Mˣ), by
         rw [mem_rootsOfUnity, ← Finset.prod_pow]
         refine Finset.prod_eq_one fun i _ ↦ ?_
         obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
         rw [hc, pow_mul, (mem_rootsOfUnity (f i) _).mp (ζ i).2, one_pow]⟩
       map_one' := Subtype.ext Finset.prod_const_one
       map_mul' := fun _ _ ↦ Subtype.ext Finset.prod_mul_distrib } :
      (∀ i, rootsOfUnity (f i) M) →* rootsOfUnity (∏ i, f i) M)
    (by
      constructor
      · refine (injective_iff_map_eq_one _).mpr fun ζ hζ ↦ funext fun i ↦ ?_
        classical
        let P := ∏ j ∈ Finset.univ.erase i, f j
        have hcopP : (f i).Coprime P :=
          Nat.coprime_prod_right_iff.mpr fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm
        have hbez := bezout_gcdA_gcdB hcopP
        have hprod : ∏ j, (ζ j : Mˣ) = 1 := congrArg Subtype.val hζ
        have hsplit : (ζ i : Mˣ) * ∏ j ∈ Finset.univ.erase i, (ζ j : Mˣ) = 1 := by
          rwa [← Finset.mul_prod_erase Finset.univ (fun j ↦ (ζ j : Mˣ)) (Finset.mem_univ i)]
            at hprod
        have hpowP : (∏ j ∈ Finset.univ.erase i, (ζ j : Mˣ)) ^ P = 1 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun j hj ↦ ?_
          obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f hj
          dsimp only [P]
          rw [hc, pow_mul, (mem_rootsOfUnity (f j) _).mp (ζ j).2, one_pow]
        have hζiP : (ζ i : Mˣ) ^ P = 1 := by
          have h1 : ((ζ i : Mˣ) * ∏ j ∈ Finset.univ.erase i, (ζ j : Mˣ)) ^ P = 1 := by
            rw [hsplit, one_pow]
          rwa [mul_pow, hpowP, mul_one] at h1
        apply Subtype.ext
        change (ζ i : Mˣ) = 1
        calc
          (ζ i : Mˣ) = (ζ i : Mˣ) ^ ((f i).gcdA P * (f i : ℤ) + (f i).gcdB P * (P : ℤ)) := by
            rw [hbez, zpow_one]
          _ = ((ζ i : Mˣ) ^ f i) ^ (f i).gcdA P * ((ζ i : Mˣ) ^ P) ^ (f i).gcdB P := by
            rw [zpow_add, mul_comm ((f i).gcdA P), zpow_mul, zpow_natCast,
              mul_comm ((f i).gcdB P), zpow_mul, zpow_natCast]
          _ = 1 := by
            rw [(mem_rootsOfUnity (f i) _).mp (ζ i).2, hζiP, one_zpow, one_zpow, one_mul]
      · intro η
        classical
        let P : ι → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, f j
        have hcopP : ∀ i, (f i).Coprime (P i) := fun i ↦
          Nat.coprime_prod_right_iff.mpr fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm
        let u : Mˣ := (η : Mˣ)
        have hu : u ^ ∏ j, f j = 1 := (mem_rootsOfUnity (∏ j, f j) _).mp η.2
        refine ⟨fun i ↦ ⟨u ^ ((f i).gcdB (P i) * (P i : ℤ)), ?_⟩, ?_⟩
        · have hmul : f i * P i = ∏ j, f j :=
            Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)
          have hu' : u ∈ rootsOfUnity (f i * P i) M := by
            rw [mem_rootsOfUnity, hmul]
            exact hu
          exact zpow_mul_mem_rootsOfUnity_left hu' ((f i).gcdB (P i))
        · apply Subtype.ext
          change ∏ i, u ^ ((f i).gcdB (P i) * (P i : ℤ)) = u
          rw [Finset.prod_zpow_eq_zpow_sum]
          suffices ((∏ j, f j : ℕ) : ℤ) ∣ (∑ i, (f i).gcdB (P i) * (P i : ℤ)) - 1 by
            obtain ⟨k, hk⟩ := this
            have hsum : ∑ i, (f i).gcdB (P i) * (P i : ℤ) = 1 + ((∏ j, f j : ℕ) : ℤ) * k := by
              linarith
            rw [hsum, zpow_add, zpow_one, zpow_mul, zpow_natCast, hu, one_zpow, mul_one]
          have hdvd : ∀ i ∈ (Finset.univ : Finset ι),
              (f i : ℤ) ∣ (∑ j, (f j).gcdB (P j) * (P j : ℤ)) - 1 := by
            intro i _
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hbez := bezout_gcdA_gcdB (hcopP i)
            have h1 : (f i).gcdB (P i) * (P i : ℤ) +
                (∑ j ∈ Finset.univ.erase i, (f j).gcdB (P j) * (P j : ℤ)) - 1 =
                -(f i : ℤ) * (f i).gcdA (P i) +
                ∑ j ∈ Finset.univ.erase i, (f j).gcdB (P j) * (P j : ℤ) := by linarith
            rw [h1]
            refine dvd_add ⟨-(f i).gcdA (P i), by ring⟩ (Finset.dvd_sum fun j hj ↦ ?_)
            have hij : i ∈ Finset.univ.erase j :=
              Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ i⟩
            exact dvd_mul_of_dvd_right
              (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem f hij)) _
          simpa only [Nat.cast_prod] using
            Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ (hcop hij).cast) hdvd)

@[simp, grind =]
theorem coe_piMulEquiv_apply {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hcop : Pairwise fun i j ↦ (f i).Coprime (f j)) (ζ : ∀ i, rootsOfUnity (f i) M) :
    (piMulEquiv hcop ζ : Mˣ) = ∏ i, (ζ i : Mˣ) := by
  rfl

/-- Explicit subtype formula for `PaperLib.rootsOfUnity.piMulEquiv`. -/
theorem piMulEquiv_def {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hcop : Pairwise fun i j ↦ (f i).Coprime (f j)) (ζ : ∀ i, rootsOfUnity (f i) M) :
    piMulEquiv hcop ζ =
      ⟨∏ i, (ζ i : Mˣ), coe_piMulEquiv_apply hcop ζ ▸ (piMulEquiv hcop ζ).2⟩ := by
  rfl

/-- **Primary decomposition of roots of unity**: for every nonzero `n : ℕ` and commutative monoid
`M`, multiplying primary components across `p : n.primeFactors` defines a canonical group
isomorphism `(∀ p : n.primeFactors, rootsOfUnity (ordProj[p] n) M) ≃* rootsOfUnity n M`. -/
noncomputable def primaryMulEquiv (n : ℕ) [NeZero n] :
    (∀ p : n.primeFactors, rootsOfUnity (ordProj[p] n) M) ≃* rootsOfUnity n M :=
  (piMulEquiv Nat.pairwise_coprime_pow_primeFactors_factorization).trans
    (MulEquiv.subgroupCongr (congrArg (rootsOfUnity · M)
      (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne n)).symm))

/-- Explicit definition of `PaperLib.rootsOfUnity.primaryMulEquiv`. -/
theorem primaryMulEquiv_def (n : ℕ) [NeZero n] :
    primaryMulEquiv (M := M) n =
      (piMulEquiv Nat.pairwise_coprime_pow_primeFactors_factorization).trans
        (MulEquiv.subgroupCongr (congrArg (rootsOfUnity · M)
          (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne n)).symm)) := by
  rfl

@[simp, grind =]
theorem coe_primaryMulEquiv_apply (n : ℕ) [NeZero n]
    (ζ : ∀ p : n.primeFactors, rootsOfUnity (ordProj[p] n) M) :
    (primaryMulEquiv n ζ : Mˣ) = ∏ p : n.primeFactors, (ζ p : Mˣ) := by
  rfl

end FiniteCRT

/-! ### 2. Equivariance and exactness of divisibility power transitions -/

section PowExact

variable {M : Type*} [CommMonoid M]

/-- For `n ∣ m`, the divisibility transition `rootsOfUnityPowOfDvd h` is equivariant with
respect to any monoid `G` acting on `Mˣ` by multiplicative endomorphisms. -/
theorem powOfDvd_smul {G : Type*} [Monoid G] [MulDistribMulAction G Mˣ]
    {n m : ℕ} (h : n ∣ m) (g : G) (η : rootsOfUnity m M) :
    rootsOfUnityPowOfDvd h (g • η) = g • rootsOfUnityPowOfDvd h η := by
  apply Subtype.ext
  rw [coe_rootsOfUnityPowOfDvd_apply, TauCeti.rootsOfUnity.coe_smul,
    TauCeti.rootsOfUnity.coe_smul, coe_rootsOfUnityPowOfDvd_apply, smul_pow']

/-- For `n ∣ m` in `ℕ`, subgroup inclusion `rootsOfUnity (m / n) M ≤ rootsOfUnity m M` identifies
`rootsOfUnity (m / n) M` with the kernel of `rootsOfUnityPowOfDvd h` (both for `n ≥ 1` and
at the boundary `n = m = 0`, where `0 / 0 = 0`). -/
def divMulEquivKerPowOfDvd {n m : ℕ} (h : n ∣ m) :
    rootsOfUnity (m / n) M ≃* (rootsOfUnityPowOfDvd (M := M) h).ker where
  toFun η := ⟨⟨(η : Mˣ), rootsOfUnity_le_of_dvd (Nat.div_dvd_of_dvd h) η.2⟩,
    (mem_ker_rootsOfUnityPowOfDvd_iff h).mpr ((mem_rootsOfUnity (m / n) _).mp η.2)⟩
  invFun η := ⟨(η.1 : Mˣ), (mem_rootsOfUnity (m / n) _).mpr
    ((mem_ker_rootsOfUnityPowOfDvd_iff h).mp η.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Explicit subtype formula for `PaperLib.rootsOfUnity.divMulEquivKerPowOfDvd`. -/
theorem divMulEquivKerPowOfDvd_def {n m : ℕ} (h : n ∣ m)
    (η : rootsOfUnity (m / n) M) :
    divMulEquivKerPowOfDvd h η =
      ⟨⟨(η : Mˣ), rootsOfUnity_le_of_dvd (Nat.div_dvd_of_dvd h) η.2⟩,
        (mem_ker_rootsOfUnityPowOfDvd_iff h).mpr ((mem_rootsOfUnity (m / n) _).mp η.2)⟩ := by
  rfl

@[simp, grind =]
theorem divMulEquivKerPowOfDvd_apply {n m : ℕ} (h : n ∣ m)
    (η : rootsOfUnity (m / n) M) :
    ((divMulEquivKerPowOfDvd h η : rootsOfUnity m M) : Mˣ) = (η : Mˣ) := by
  rfl

@[simp, grind =]
theorem divMulEquivKerPowOfDvd_symm_apply {n m : ℕ} (h : n ∣ m)
    (η : (rootsOfUnityPowOfDvd (M := M) h).ker) :
    ((divMulEquivKerPowOfDvd h).symm η : Mˣ) = ((η : rootsOfUnity m M) : Mˣ) := by
  rfl

/-- If `m ≠ 0`, `M` has enough `m`-th roots of unity, and `n ∣ m`, then the transition homomorphism
`rootsOfUnityPowOfDvd h : rootsOfUnity m M →* rootsOfUnity n M` is surjective. -/
theorem powOfDvd_surjective {n m : ℕ} [NeZero m] [HasEnoughRootsOfUnity M m]
    (h : n ∣ m) : Function.Surjective (rootsOfUnityPowOfDvd (M := M) h) := by
  have : NeZero n := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne m) h⟩
  have : HasEnoughRootsOfUnity M n := _root_.HasEnoughRootsOfUnity.of_dvd M h
  obtain ⟨ζ, hζ⟩ := _root_.HasEnoughRootsOfUnity.exists_isPrimitiveRoot M m
  have hdiv_ne : m / n ≠ 0 :=
    (Nat.div_ne_zero_iff_of_dvd h).mpr ⟨NeZero.ne m, NeZero.ne n⟩
  have hpow_prim : IsPrimitiveRoot (ζ ^ (m / n)) n := by
    have ht := hζ.pow_of_dvd hdiv_ne (Nat.div_dvd_of_dvd h)
    rwa [Nat.div_div_self h (NeZero.ne m)] at ht
  have hunit_prim : IsPrimitiveRoot (rootsOfUnityPowOfDvd h hζ.toRootsOfUnity : Mˣ) n := by
    rw [← IsPrimitiveRoot.coe_units_iff, coe_rootsOfUnityPowOfDvd_apply,
      Units.val_pow_eq_pow_val, IsPrimitiveRoot.val_toRootsOfUnity_coe]
    exact hpow_prim
  intro ω
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hunit_prim.zpowers_eq_of_isCyclic.ge ω.2)
  refine ⟨hζ.toRootsOfUnity ^ k, Subtype.ext ?_⟩
  rw [map_zpow, Subgroup.coe_zpow, hk]

/-- Under `[NeZero m]` and `[HasEnoughRootsOfUnity M m]`, the surjective transition homomorphism
`rootsOfUnityPowOfDvd h` induces a canonical quotient isomorphism
`rootsOfUnity m M ⧸ (rootsOfUnityPowOfDvd h).ker ≃* rootsOfUnity n M`. -/
noncomputable def quotientKerPowOfDvdMulEquiv {n m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity M m] (h : n ∣ m) :
    rootsOfUnity m M ⧸ (rootsOfUnityPowOfDvd (M := M) h).ker ≃* rootsOfUnity n M :=
  QuotientGroup.quotientKerEquivOfSurjective (rootsOfUnityPowOfDvd (M := M) h)
    (powOfDvd_surjective h)

/-- Explicit definition of `PaperLib.rootsOfUnity.quotientKerPowOfDvdMulEquiv`. -/
theorem quotientKerPowOfDvdMulEquiv_def {n m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity M m] (h : n ∣ m) :
    quotientKerPowOfDvdMulEquiv (M := M) h =
      QuotientGroup.quotientKerEquivOfSurjective (rootsOfUnityPowOfDvd (M := M) h)
        (powOfDvd_surjective h) := by
  rfl

@[simp, grind =]
theorem quotientKerPowOfDvdMulEquiv_mk {n m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity M m] (h : n ∣ m) (η : rootsOfUnity m M) :
    quotientKerPowOfDvdMulEquiv h (QuotientGroup.mk η) = rootsOfUnityPowOfDvd h η := by
  rfl

end PowExact

end rootsOfUnity

/-! ### 3. Permanence, descent, and direct-product obstruction for enough roots of unity -/

namespace HasEnoughRootsOfUnity

/-- A multiplicative equivalence of commutative monoids transports `HasEnoughRootsOfUnity` at any
order `n : ℕ` (including `n = 0`). -/
theorem of_mulEquiv {M N : Type*} [CommMonoid M] [CommMonoid N] {n : ℕ}
    [hm : HasEnoughRootsOfUnity M n] (f : M ≃* N) : HasEnoughRootsOfUnity N n where
  prim := by
    obtain ⟨ζ, hζ⟩ := hm.prim
    exact ⟨f ζ, hζ.map_of_injective f.injective⟩
  cyc := by
    have := hm.cyc
    exact isCyclic_of_surjective (f.restrictRootsOfUnity n) (f.restrictRootsOfUnity n).surjective

end HasEnoughRootsOfUnity

namespace MulEquiv

/-- A multiplicative isomorphism `f : M ≃* N` preserves and reflects `HasEnoughRootsOfUnity` at
every nonnegative integer `n : ℕ`. -/
theorem hasEnoughRootsOfUnity_congr {M N : Type*} [CommMonoid M] [CommMonoid N] (f : M ≃* N)
    (n : ℕ) : HasEnoughRootsOfUnity M n ↔ HasEnoughRootsOfUnity N n :=
  ⟨fun _ ↦ HasEnoughRootsOfUnity.of_mulEquiv f,
   fun _ ↦ HasEnoughRootsOfUnity.of_mulEquiv f.symm⟩

end MulEquiv

namespace IsPrimitiveRoot

/-- In a commutative monoid, the product of a primitive `m`-th root of unity and a primitive `n`-th
root of unity for coprime `m, n : ℕ` is a primitive `(m * n)`-th root of unity. -/
theorem mul_of_coprime {M : Type*} [CommMonoid M] {ξ η : M} {m n : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hη : IsPrimitiveRoot η n) (hmn : m.Coprime n) :
    IsPrimitiveRoot (ξ * η) (m * n) := by
  rw [_root_.IsPrimitiveRoot.iff_orderOf,
    (Commute.all ξ η).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rwa [← hξ.eq_orderOf, ← hη.eq_orderOf]),
    ← hξ.eq_orderOf, ← hη.eq_orderOf]

/-- If `ξ : M` and `η : N` are primitive `n`-th roots of unity in commutative monoids `M` and `N`,
then `(ξ, η)` is a primitive `n`-th root of unity in `M × N`. -/
theorem prod_mk {M N : Type*} [CommMonoid M] [CommMonoid N] {ξ : M} {η : N} {n : ℕ}
    (hξ : IsPrimitiveRoot ξ n) (hη : IsPrimitiveRoot η n) :
    IsPrimitiveRoot (ξ, η) n where
  pow_eq_one := Prod.ext hξ.pow_eq_one hη.pow_eq_one
  dvd_of_pow_eq_one l hl := hξ.dvd_of_pow_eq_one l (congrArg Prod.fst hl)

end IsPrimitiveRoot

namespace HasEnoughRootsOfUnity

section Permanence

/-- If a commutative monoid `M` has enough `m`-th roots of unity and enough `n`-th roots of unity
for coprime `m, n : ℕ`, then `M` has enough `(m * n)`-th roots of unity. -/
theorem mul_of_coprime {M : Type*} [CommMonoid M] {m n : ℕ} (hmn : m.Coprime n)
    [hm : HasEnoughRootsOfUnity M m] [hn : HasEnoughRootsOfUnity M n] :
    HasEnoughRootsOfUnity M (m * n) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.coprime_zero_left] at hmn
    subst hmn
    simpa using hm
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.coprime_zero_right] at hmn
    subst hmn
    simpa using hn
  have : NeZero m := ⟨hm0⟩
  have : NeZero n := ⟨hn0⟩
  obtain ⟨ξ, hξ⟩ := hm.prim
  obtain ⟨η, hη⟩ := hn.prim
  have hcyc_prod : IsCyclic (rootsOfUnity m M × rootsOfUnity n M) := by
    rw [Group.isCyclic_prod_iff]
    refine ⟨hm.cyc, hn.cyc, ?_⟩
    rwa [_root_.HasEnoughRootsOfUnity.natCard_rootsOfUnity M m,
      _root_.HasEnoughRootsOfUnity.natCard_rootsOfUnity M n]
  exact
    { prim := ⟨ξ * η, PaperLib.IsPrimitiveRoot.mul_of_coprime hξ hη hmn⟩
      cyc := isCyclic_of_surjective (rootsOfUnity.prodMulEquivOfCoprime hmn)
        (rootsOfUnity.prodMulEquivOfCoprime hmn).surjective }

/-- Over an integral domain `R`, if `m` and `n` are nonzero and `R` has enough `m`-th and enough
`n`-th roots of unity, then `R` has enough `(m.lcm n)`-th roots of unity. -/
theorem lcm {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ} [NeZero m] [NeZero n]
    [hm : HasEnoughRootsOfUnity R m] [hn : HasEnoughRootsOfUnity R n] :
    HasEnoughRootsOfUnity R (m.lcm n) where
  prim := by
    obtain ⟨ξ, hξ⟩ := hm.prim
    obtain ⟨η, hη⟩ := hn.prim
    exact ⟨_, hξ.pow_mul_pow_lcm hη (NeZero.ne m) (NeZero.ne n)⟩
  cyc :=
    have : NeZero (m.lcm n) := ⟨Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    _root_.rootsOfUnity.isCyclic R (m.lcm n)

/-- For nonzero coprime `m, n : ℕ`, a commutative monoid `M` has enough `(m * n)`-th roots of unity
if and only if `M` has enough `m`-th roots of unity and enough `n`-th roots of unity. -/
theorem mul_iff_of_coprime {M : Type*} [CommMonoid M] {m n : ℕ}
    [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    HasEnoughRootsOfUnity M (m * n) ↔
      HasEnoughRootsOfUnity M m ∧ HasEnoughRootsOfUnity M n :=
  ⟨fun _ ↦ ⟨_root_.HasEnoughRootsOfUnity.of_dvd M (dvd_mul_right m n),
      _root_.HasEnoughRootsOfUnity.of_dvd M (dvd_mul_left n m)⟩,
    fun ⟨_, _⟩ ↦ HasEnoughRootsOfUnity.mul_of_coprime hmn⟩

/-- For nonzero `m, n : ℕ`, an integral domain `R` has enough `(m.lcm n)`-th roots of unity if and
only if `R` has enough `m`-th roots of unity and enough `n`-th roots of unity. -/
theorem lcm_iff {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    [NeZero m] [NeZero n] :
    HasEnoughRootsOfUnity R (m.lcm n) ↔
      HasEnoughRootsOfUnity R m ∧ HasEnoughRootsOfUnity R n := by
  have : NeZero (m.lcm n) := ⟨Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  exact ⟨fun _ ↦ ⟨_root_.HasEnoughRootsOfUnity.of_dvd R (Nat.dvd_lcm_left m n),
      _root_.HasEnoughRootsOfUnity.of_dvd R (Nat.dvd_lcm_right m n)⟩,
    fun ⟨_, _⟩ ↦ HasEnoughRootsOfUnity.lcm⟩

/-- **Integrally closed descent for enough roots of unity**: if `R` is integrally closed in a
commutative `R`-algebra `A` and `n ≠ 0`, then `R` has enough `n`-th roots of unity if and only if
`A` has enough `n`-th roots of unity. -/
theorem iff_of_isIntegrallyClosedIn {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsIntegrallyClosedIn R A] {n : ℕ} [NeZero n] :
    HasEnoughRootsOfUnity R n ↔ HasEnoughRootsOfUnity A n :=
  ⟨fun _ ↦ (rootsOfUnityMulEquiv R A n).hasEnoughRootsOfUnity,
   fun _ ↦ (rootsOfUnityMulEquiv R A n).symm.hasEnoughRootsOfUnity⟩

/-- **Henselian lifting for enough roots of unity**: if `R` is a Henselian local commutative ring
in which `(n : R)` is a unit, then `R` has enough `n`-th roots of unity if and only if its residue
field `IsLocalRing.ResidueField R` has enough `n`-th roots of unity. -/
theorem iff_residueField_of_henselian {R : Type*} [CommRing R]
    [HenselianLocalRing R] {n : ℕ} (hn : IsUnit (n : R)) :
    HasEnoughRootsOfUnity R n ↔ HasEnoughRootsOfUnity (IsLocalRing.ResidueField R) n := by
  have : NeZero n := ⟨by
    rintro rfl
    exact not_isUnit_zero (M₀ := R) (by rwa [Nat.cast_zero] at hn)⟩
  exact ⟨fun _ ↦ (rootsOfUnityEquivResidueField hn).hasEnoughRootsOfUnity,
    fun _ ↦ (rootsOfUnityEquivResidueField hn).symm.hasEnoughRootsOfUnity⟩

end Permanence

end HasEnoughRootsOfUnity

namespace rootsOfUnity

section ProdEquiv

/-- For commutative monoids `M` and `N` and any `n : ℕ`, coordinatewise projection of units defines
a canonical group isomorphism `rootsOfUnity n (M × N) ≃* rootsOfUnity n M × rootsOfUnity n N`. -/
def prodEquiv (n : ℕ) (M N : Type*) [CommMonoid M] [CommMonoid N] :
    rootsOfUnity n (M × N) ≃* rootsOfUnity n M × rootsOfUnity n N where
  toFun ζ := (restrictRootsOfUnity (MonoidHom.fst M N) n ζ,
    restrictRootsOfUnity (MonoidHom.snd M N) n ζ)
  invFun p := ⟨_root_.MulEquiv.prodUnits.symm (p.1, p.2), by
    rw [mem_rootsOfUnity, ← map_pow, Prod.pow_mk, (mem_rootsOfUnity n _).mp p.1.2,
      (mem_rootsOfUnity n _).mp p.2.2]
    exact map_one _root_.MulEquiv.prodUnits.symm⟩
  left_inv _ := Subtype.ext (Units.ext (Prod.ext rfl rfl))
  right_inv _ := Prod.ext (Subtype.ext (Units.ext rfl)) (Subtype.ext (Units.ext rfl))
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-- Explicit component formula for `PaperLib.rootsOfUnity.prodEquiv`. -/
theorem prodEquiv_def (n : ℕ) (M N : Type*) [CommMonoid M] [CommMonoid N]
    (ζ : rootsOfUnity n (M × N)) :
    prodEquiv n M N ζ =
      (restrictRootsOfUnity (MonoidHom.fst M N) n ζ,
        restrictRootsOfUnity (MonoidHom.snd M N) n ζ) := by
  rfl

@[simp, grind =]
theorem prodEquiv_fst (n : ℕ) (M N : Type*) [CommMonoid M] [CommMonoid N]
    (ζ : rootsOfUnity n (M × N)) :
    (prodEquiv n M N ζ).1 = restrictRootsOfUnity (MonoidHom.fst M N) n ζ := by
  rfl

@[simp, grind =]
theorem prodEquiv_snd (n : ℕ) (M N : Type*) [CommMonoid M] [CommMonoid N]
    (ζ : rootsOfUnity n (M × N)) :
    (prodEquiv n M N ζ).2 = restrictRootsOfUnity (MonoidHom.snd M N) n ζ := by
  rfl

@[simp, grind =]
theorem coe_prodEquiv_symm_apply (n : ℕ) (M N : Type*) [CommMonoid M] [CommMonoid N]
    (p : rootsOfUnity n M × rootsOfUnity n N) :
    ((prodEquiv n M N).symm p : (M × N)ˣ) =
      _root_.MulEquiv.prodUnits.symm (p.1, p.2) := by
  rfl

/-- **Direct-product cyclicity obstruction**: if `2 ≤ n` and commutative monoids `M` and `N` both
contain primitive `n`-th roots of unity, then `rootsOfUnity n (M × N)` is not cyclic. -/
theorem not_isCyclic_prod {M N : Type*} [CommMonoid M] [CommMonoid N] {n : ℕ}
    (hn : 2 ≤ n) (hM : ∃ ξ : M, IsPrimitiveRoot ξ n) (hN : ∃ η : N, IsPrimitiveRoot η n) :
    ¬ IsCyclic (rootsOfUnity n (M × N)) := by
  intro hcyc
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ξ, hξ⟩ := hM
  obtain ⟨η, hη⟩ := hN
  have hprod_cyc : IsCyclic (rootsOfUnity n M × rootsOfUnity n N) :=
    isCyclic_of_surjective (prodEquiv n M N) (prodEquiv n M N).surjective
  obtain ⟨hcycM, hcycN, hcop⟩ := Group.isCyclic_prod_iff.mp hprod_cyc
  have hξu : IsPrimitiveRoot (hξ.toRootsOfUnity : Mˣ) n :=
    _root_.IsPrimitiveRoot.coe_units_iff.mp (by simpa using hξ)
  have hηu : IsPrimitiveRoot (hη.toRootsOfUnity : Nˣ) n :=
    _root_.IsPrimitiveRoot.coe_units_iff.mp (by simpa using hη)
  rw [hξu.natCard_rootsOfUnity_of_isCyclic, hηu.natCard_rootsOfUnity_of_isCyclic,
    Nat.coprime_self] at hcop
  omega

end ProdEquiv

end rootsOfUnity

namespace HasEnoughRootsOfUnity

section ProdObstruction

/-- If `2 ≤ n` and commutative monoids `M` and `N` both contain primitive `n`-th roots of unity,
then `M × N` does not have enough `n`-th roots of unity (despite containing a primitive `n`-th root
of unity via `PaperLib.IsPrimitiveRoot.prod_mk`). -/
theorem not_prod {M N : Type*} [CommMonoid M] [CommMonoid N] {n : ℕ}
    (hn : 2 ≤ n) (hM : ∃ ξ : M, IsPrimitiveRoot ξ n) (hN : ∃ η : N, IsPrimitiveRoot η n) :
    ¬ HasEnoughRootsOfUnity (M × N) n := fun h ↦
  rootsOfUnity.not_isCyclic_prod hn hM hN h.cyc

/-- The ring of integers `ℤ` has enough `2`-nd roots of unity (`μ₂(ℤ) = {±1}`). -/
theorem int_two : HasEnoughRootsOfUnity ℤ 2 where
  prim := ⟨-1, _root_.IsPrimitiveRoot.neg_one_of_two_ne_zero (by decide)⟩
  cyc := _root_.rootsOfUnity.isCyclic ℤ 2

/-- The direct product `ℤ × ℤ` does not have enough `2`-nd roots of unity because
`rootsOfUnity 2 (ℤ × ℤ) ≃* {±1} × {±1}` fails cyclicity. -/
theorem not_int_prod_two : ¬ HasEnoughRootsOfUnity (ℤ × ℤ) 2 :=
  not_prod (le_refl 2)
    ⟨-1, _root_.IsPrimitiveRoot.neg_one_of_two_ne_zero (by decide)⟩
    ⟨-1, _root_.IsPrimitiveRoot.neg_one_of_two_ne_zero (by decide)⟩

/-- Nontrivial Chinese remainder witness on `ZMod 7` at coprime orders `m = 2` and `n = 3`:
`ZMod 7` is nontrivial, possesses enough `2`-nd, `3`-rd, and `6`-th roots of unity, and satisfies
`Nat.card (rootsOfUnity 2 (ZMod 7) × rootsOfUnity 3 (ZMod 7)) = 6`. -/
theorem zmod_seven_six :
    Nontrivial (ZMod 7) ∧
      HasEnoughRootsOfUnity (ZMod 7) 2 ∧
      HasEnoughRootsOfUnity (ZMod 7) 3 ∧
      HasEnoughRootsOfUnity (ZMod 7) (2 * 3) ∧
      Nat.card (rootsOfUnity 2 (ZMod 7) × rootsOfUnity 3 (ZMod 7)) = 6 := by
  have hprim2 : IsPrimitiveRoot (-1 : ZMod 7) 2 :=
    _root_.IsPrimitiveRoot.neg_one_of_two_ne_zero (by decide)
  have hprim3 : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    _root_.IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by omega) (by decide) fun l hl0 hl3 ↦ by
      interval_cases l <;> decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h2 : HasEnoughRootsOfUnity (ZMod 7) 2 :=
    ⟨⟨-1, hprim2⟩, _root_.rootsOfUnity.isCyclic (ZMod 7) 2⟩
  have h3 : HasEnoughRootsOfUnity (ZMod 7) 3 :=
    ⟨⟨2, hprim3⟩, _root_.rootsOfUnity.isCyclic (ZMod 7) 3⟩
  have hcop : (2 : ℕ).Coprime 3 := by decide
  have h6 : HasEnoughRootsOfUnity (ZMod 7) (2 * 3) := HasEnoughRootsOfUnity.mul_of_coprime hcop
  refine ⟨inferInstance, h2, h3, h6, ?_⟩
  rw [Nat.card_congr (rootsOfUnity.prodMulEquivOfCoprime (M := ZMod 7) hcop).toEquiv]
  exact _root_.HasEnoughRootsOfUnity.natCard_rootsOfUnity (ZMod 7) 6

end ProdObstruction

end HasEnoughRootsOfUnity

end PaperLib
