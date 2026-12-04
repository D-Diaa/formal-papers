/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat

/-!
# Algebraic Modulo-8 Bott Coefficient Model, Spinor-Index Scaling, and Girard–Newton Bridge

This module formalizes a purely algebraic modulo-$8$ coefficient model of real Bott periodicity
groups, an arithmetic spinor-index scaling model, and a Girard–Newton formal-root bridge to
`PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial`, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Algebraic Modulo-$8$ Bott Coefficient Model**: least modulo-$8$ residue `bottMod8`, indexed
   abelian group model `BottCoeffGroup q` ($\mathbb{Z}$ in degrees $q \equiv 0, 4 \pmod{8}$,
   $\mathbb{Z}/2\mathbb{Z}$ in degrees $q \equiv 1, 2 \pmod{8}$, and `ZMod 1` otherwise),
   residue-shift additive equivalences `bottCoeffShiftEightEquiv` and
   `bottCoeffShiftMulEightEquiv`, degree typeclasses `IsBottFreeDegree` and `IsBottTorsionDegree`,
   numerical invariants `BottCoeffGroup.freeRank` and `BottCoeffGroup.twoTorsionOrder`, and
   group-theoretic characterizations of `Infinite`, `Nontrivial`, `Subsingleton`, and $2$-torsion
   cardinality.
2. **Arithmetic Spinor-Index Scaling Model and Girard–Newton Bridge**: the arithmetic spinor
   $2$-adic index `bottSpinorIndex`, canonical generator `bottCoeffGen`, arithmetic complexification
   scaling `bottModelComplexifyHom`, factorial-scaled homomorphism `bottModelPontryaginHom` for
   `k : ℕ+` with image $a_k (2k - 1)!\,\mathbb{Z}$, parity $2 \mid P_{4k}(\eta)$, Girard–Newton
   formal-root bridge `pontryaginClass_eq_signed_bottModelPontryaginHom`, and concrete formal-root
   realizations `quatHopfRoots` ($k = 1$) and `octHopfRoots` ($k = 2$).

## Main definitions

- `PaperLib.AlgebraicTopology.bottMod8`, `PaperLib.AlgebraicTopology.BottCoeffMod8`,
  `PaperLib.AlgebraicTopology.BottCoeffGroup`, `PaperLib.AlgebraicTopology.bottCoeffMod8Congr`,
  `PaperLib.AlgebraicTopology.bottCoeffShiftEightEquiv`,
  `PaperLib.AlgebraicTopology.bottCoeffShiftMulEightEquiv`,
  `PaperLib.AlgebraicTopology.IsBottFreeDegree`, `PaperLib.AlgebraicTopology.IsBottTorsionDegree`:
  purely algebraic modulo-$8$ coefficient group model, shift equivalences, and free/$2$-torsion
  degree classes.
- `PaperLib.AlgebraicTopology.BottCoeffGroup.freeAddEquiv`,
  `PaperLib.AlgebraicTopology.BottCoeffGroup.torsionAddEquiv`,
  `PaperLib.AlgebraicTopology.BottCoeffGroup.freeRank`,
  `PaperLib.AlgebraicTopology.BottCoeffGroup.twoTorsionOrder`:
  canonical degree identifications and numerical invariants.
- `PaperLib.AlgebraicTopology.bottSpinorIndex`, `PaperLib.AlgebraicTopology.bottCoeffGen`,
  `PaperLib.AlgebraicTopology.bottModelComplexifyHom`,
  `PaperLib.AlgebraicTopology.bottModelPontryaginHom`, `PaperLib.AlgebraicTopology.quatHopfRoots`,
  `PaperLib.AlgebraicTopology.octHopfRoots`:
  arithmetic spinor-index scaling homomorphisms ($k \in \mathbb{N}_+$ for
  `bottModelPontryaginHom`) and formal-root realizations.

## Main results

- `PaperLib.AlgebraicTopology.BottCoeffGroup.infinite_iff`,
  `PaperLib.AlgebraicTopology.BottCoeffGroup.nontrivial_iff`,
  `PaperLib.AlgebraicTopology.BottCoeffGroup.subsingleton_iff`,
  `PaperLib.AlgebraicTopology.BottCoeffGroup.natCard_twoTorsion_eq_twoTorsionOrder`:
  complete group-theoretic classification of `BottCoeffGroup q`.
- `PaperLib.AlgebraicTopology.range_bottModelPontryaginHom`,
  `PaperLib.AlgebraicTopology.addMonoidHom_range_bottModelPontryaginHom`,
  `PaperLib.AlgebraicTopology.even_bottModelPontryaginHom`,
  `PaperLib.AlgebraicTopology.one_notMem_range_bottModelPontryaginHom`,
  `PaperLib.AlgebraicTopology.pontryaginClass_eq_signed_bottModelPontryaginHom`,
  `PaperLib.AlgebraicTopology.chernChar_quatHopfRoots_model`,
  `PaperLib.AlgebraicTopology.pontryaginClass_quatHopfRoots_one`,
  `PaperLib.AlgebraicTopology.chernChar_octHopfRoots_model`,
  `PaperLib.AlgebraicTopology.pontryaginClass_octHopfRoots_two`:
  exact image, parity obstruction, Girard–Newton formal-root bridge for `k : ℕ+`, and concrete
  formal-root evaluations.

## Implementation notes

`BottCoeffGroup` is modeled directly as a modulo-$8$ indexed family of abelian groups rather than
topological $KO$-theory of spaces, and `bottModelPontryaginHom` is defined algebraically as scalar
multiplication by $a_k (2k - 1)!$ on `BottCoeffGroup (4 * (k : ℤ))` for $k \in \mathbb{N}_+$.
The theorem `pontryaginClass_eq_signed_bottModelPontryaginHom` connects formal splitting-root
Pontryagin classes from `ChernPolynomial` to this arithmetic model via the Girard–Newton factorial
identity.

## References

- R. Bott, *The Stable Homotopy of the Classical Groups*, Ann. of Math. (2) **70** (1959),
  313–337, DOI: `10.2307/1970106`.
- M. A. Kervaire, *A Note on Obstructions and Characteristic Classes*, Amer. J. Math. **81**
  (1959), 773–784, DOI: `10.2307/2372928`.
- J. F. Adams, *On Chern Characters and the Structure of the unitary group*, Math. Proc. Cambridge
  Philos. Soc. **57** (1961), 189–199, DOI: `10.1017/s0305004100035052`.
- M. F. Atiyah and F. Hirzebruch, *Vector bundles and homogeneous spaces*, Proc. Sympos. Pure
  Math. **3** (1961), 7–38, DOI: `10.1090/pspum/003/0139181`.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, DOI: `10.1515/9781400881826`, ISBN `0-691-08122-0`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology

/-! ### Algebraic modulo-8 Bott coefficient model -/

section BottCoeffModel

/-- Least non-negative residue $r(q) \in \mathrm{Fin}\,8$ of $q \in \mathbb{Z}$ modulo $8$. -/
@[expose] def bottMod8 (q : ℤ) : Fin 8 :=
  ⟨(q % 8).toNat, by
    have := Int.emod_nonneg q (by decide : (8 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos q (by decide : (0 : ℤ) < 8)
    omega⟩

/-- Underlying natural number value of `bottMod8 q`. -/
@[simp, grind =] theorem bottMod8_val (q : ℤ) : (bottMod8 q).val = (q % 8).toNat := rfl

/-- Shift invariance $r(q + 8) = r(q)$ of `bottMod8`. -/
@[simp, grind =] theorem bottMod8_add_eight (q : ℤ) : bottMod8 (q + 8) = bottMod8 q := by
  ext; rw [bottMod8_val, bottMod8_val]; omega

/-- Negative shift invariance $r(q - 8) = r(q)$ of `bottMod8`. -/
@[simp, grind =] theorem bottMod8_sub_eight (q : ℤ) : bottMod8 (q - 8) = bottMod8 q := by
  ext; rw [bottMod8_val, bottMod8_val]; omega

/-- General $8$-fold periodicity $r(q + 8m) = r(q)$ for all $q, m \in \mathbb{Z}$. -/
theorem bottMod8_periodic (q m : ℤ) : bottMod8 (q + 8 * m) = bottMod8 q := by
  ext; rw [bottMod8_val, bottMod8_val]; omega

/-- Algebraic modulo-$8$ coefficient group model indexed by $r \in \mathrm{Fin}\,8$: $\mathbb{Z}$
at residues $0, 4$, $\mathbb{Z}/2\mathbb{Z}$ at residues $1, 2$, and `ZMod 1` at residues
$3, 5, 6, 7$. -/
@[expose] def BottCoeffMod8 (r : Fin 8) : Type :=
  match r.val with
  | 0 | 4 => ℤ
  | 1 | 2 => ZMod 2
  | _ => ZMod 1

/-- Additive abelian group structure on `BottCoeffMod8 r`. -/
@[expose, instance_reducible]
def instAddCommGroupBottCoeffMod8 : ∀ r : Fin 8, AddCommGroup (BottCoeffMod8 r)
  | ⟨0, _⟩ | ⟨4, _⟩ => inferInstanceAs (AddCommGroup ℤ)
  | ⟨1, _⟩ | ⟨2, _⟩ => inferInstanceAs (AddCommGroup (ZMod 2))
  | ⟨3, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => inferInstanceAs (AddCommGroup (ZMod 1))

attribute [instance] instAddCommGroupBottCoeffMod8

/-- Algebraic modulo-$8$ Bott coefficient group model indexed by $q \in \mathbb{Z}$, defined as
`BottCoeffMod8 (bottMod8 q)`. -/
@[expose] def BottCoeffGroup (q : ℤ) : Type := BottCoeffMod8 (bottMod8 q)

/-- Additive abelian group structure on `BottCoeffGroup q` for every $q \in \mathbb{Z}$. -/
@[expose, instance_reducible]
def instAddCommGroupBottCoeffGroup (q : ℤ) : AddCommGroup (BottCoeffGroup q) :=
  instAddCommGroupBottCoeffMod8 (bottMod8 q)

attribute [instance] instAddCommGroupBottCoeffGroup

/-- Residue-equality transport equivalence on `BottCoeffMod8`. -/
@[expose] def bottCoeffMod8Congr {r₁ r₂ : Fin 8} (h : r₁ = r₂) :
    BottCoeffMod8 r₁ ≃+ BottCoeffMod8 r₂ where
  toFun x := cast (congrArg BottCoeffMod8 h) x
  invFun y := cast (congrArg BottCoeffMod8 h.symm) y
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl
  map_add' _ _ := by subst h; rfl

/-- Transport along `rfl` on `BottCoeffMod8` is the identity equivalence. -/
@[simp, grind =] theorem bottCoeffMod8Congr_refl (r : Fin 8) :
    bottCoeffMod8Congr (rfl : r = r) = AddEquiv.refl (BottCoeffMod8 r) := rfl

/-- The inverse of `bottCoeffMod8Congr h` is `bottCoeffMod8Congr h.symm`. -/
@[simp, grind =] theorem bottCoeffMod8Congr_symm {r₁ r₂ : Fin 8} (h : r₁ = r₂) :
    (bottCoeffMod8Congr h).symm = bottCoeffMod8Congr h.symm := by subst h; rfl

/-- Eight-step shift equivalence `BottCoeffGroup (q + 8) ≃+ BottCoeffGroup q` induced by
modulo-$8$ residue invariance. -/
@[expose] def bottCoeffShiftEightEquiv (q : ℤ) : BottCoeffGroup (q + 8) ≃+ BottCoeffGroup q :=
  bottCoeffMod8Congr (bottMod8_add_eight q)

/-- Iterated $8m$-step shift equivalence `BottCoeffGroup (q + 8 * m) ≃+ BottCoeffGroup q`. -/
@[expose] def bottCoeffShiftMulEightEquiv (q m : ℤ) :
    BottCoeffGroup (q + 8 * m) ≃+ BottCoeffGroup q :=
  bottCoeffMod8Congr (bottMod8_periodic q m)

/-- Degrees $q \equiv 0, 4 \pmod{8}$ where the algebraic model `BottCoeffGroup q` is isomorphic
to $\mathbb{Z}$. -/
class IsBottFreeDegree (q : ℤ) : Prop where
  /-- Residue condition $r(q) \in \{0, 4\}$. -/
  bottMod8_eq : bottMod8 q = 0 ∨ bottMod8 q = 4

/-- Characterization of `IsBottFreeDegree q` by residue modulo $8$. -/
@[grind =] theorem isBottFreeDegree_iff (q : ℤ) :
    IsBottFreeDegree q ↔ bottMod8 q = 0 ∨ bottMod8 q = 4 :=
  ⟨fun h ↦ h.bottMod8_eq, fun h ↦ ⟨h⟩⟩

/-- Decidability of `IsBottFreeDegree q`. -/
instance instDecidableIsBottFreeDegree (q : ℤ) : Decidable (IsBottFreeDegree q) :=
  decidable_of_iff (bottMod8 q = 0 ∨ bottMod8 q = 4) (isBottFreeDegree_iff q).symm

/-- Degrees $q \equiv 1, 2 \pmod{8}$ where the algebraic model `BottCoeffGroup q` is isomorphic
to $\mathbb{Z}/2\mathbb{Z}$. -/
class IsBottTorsionDegree (q : ℤ) : Prop where
  /-- Residue condition $r(q) \in \{1, 2\}$. -/
  bottMod8_eq : bottMod8 q = 1 ∨ bottMod8 q = 2

/-- Characterization of `IsBottTorsionDegree q` by residue modulo $8$. -/
@[grind =] theorem isBottTorsionDegree_iff (q : ℤ) :
    IsBottTorsionDegree q ↔ bottMod8 q = 1 ∨ bottMod8 q = 2 :=
  ⟨fun h ↦ h.bottMod8_eq, fun h ↦ ⟨h⟩⟩

/-- Decidability of `IsBottTorsionDegree q`. -/
instance instDecidableIsBottTorsionDegree (q : ℤ) : Decidable (IsBottTorsionDegree q) :=
  decidable_of_iff (bottMod8 q = 1 ∨ bottMod8 q = 2) (isBottTorsionDegree_iff q).symm

/-- Bott free degrees and Bott $2$-torsion degrees are disjoint. -/
theorem not_isBottFreeDegree_and_isBottTorsionDegree (q : ℤ) :
    ¬ (IsBottFreeDegree q ∧ IsBottTorsionDegree q) := by
  rw [isBottFreeDegree_iff, isBottTorsionDegree_iff]
  generalize bottMod8 q = r; fin_cases r <;> decide

/-- Canonical additive isomorphism $\varphi_q : \mathrm{BottCoeffGroup}(q) \simeq_+ \mathbb{Z}$ in
any free degree $q \equiv 0, 4 \pmod{8}$. -/
@[expose] def BottCoeffGroup.freeAddEquiv (q : ℤ) [hq : IsBottFreeDegree q] :
    BottCoeffGroup q ≃+ ℤ :=
  if h0 : bottMod8 q = 0 then bottCoeffMod8Congr h0
  else bottCoeffMod8Congr (hq.bottMod8_eq.resolve_left h0)

/-- Canonical additive isomorphism
$\mathrm{BottCoeffGroup}(q) \simeq_+ \mathbb{Z}/2\mathbb{Z}$ in any $2$-torsion degree
$q \equiv 1, 2 \pmod{8}$. -/
@[expose] def BottCoeffGroup.torsionAddEquiv (q : ℤ) [hq : IsBottTorsionDegree q] :
    BottCoeffGroup q ≃+ ZMod 2 :=
  if h1 : bottMod8 q = 1 then bottCoeffMod8Congr h1
  else bottCoeffMod8Congr (hq.bottMod8_eq.resolve_left h1)

/-- Free abelian rank of the algebraic model `BottCoeffGroup q`: $1$ on free degrees and $0$
otherwise. -/
@[expose] def BottCoeffGroup.freeRank (q : ℤ) : ℕ :=
  if bottMod8 q = 0 ∨ bottMod8 q = 4 then 1 else 0

/-- Eight-fold periodicity of `BottCoeffGroup.freeRank`. -/
@[simp, grind =] theorem BottCoeffGroup.freeRank_add_eight (q : ℤ) :
    BottCoeffGroup.freeRank (q + 8) = BottCoeffGroup.freeRank q := by
  simp [BottCoeffGroup.freeRank]

/-- `BottCoeffGroup.freeRank q = 1` if and only if $q$ is a Bott free degree. -/
theorem BottCoeffGroup.freeRank_eq_one_iff (q : ℤ) :
    BottCoeffGroup.freeRank q = 1 ↔ IsBottFreeDegree q := by
  rw [isBottFreeDegree_iff]; dsimp only [BottCoeffGroup.freeRank]; split_ifs with h <;> simp [h]

/-- `BottCoeffGroup.freeRank q = 0` if and only if $q$ is not a Bott free degree. -/
theorem BottCoeffGroup.freeRank_eq_zero_iff (q : ℤ) :
    BottCoeffGroup.freeRank q = 0 ↔ ¬ IsBottFreeDegree q := by
  rw [isBottFreeDegree_iff]; dsimp only [BottCoeffGroup.freeRank]; split_ifs with h <;> simp [h]

/-- Order of the $2$-torsion subgroup of `BottCoeffGroup q`: $2$ on $2$-torsion degrees and $1$
otherwise. -/
@[expose] def BottCoeffGroup.twoTorsionOrder (q : ℤ) : ℕ :=
  if bottMod8 q = 1 ∨ bottMod8 q = 2 then 2 else 1

/-- Eight-fold periodicity of `BottCoeffGroup.twoTorsionOrder`. -/
@[simp, grind =] theorem BottCoeffGroup.twoTorsionOrder_add_eight (q : ℤ) :
    BottCoeffGroup.twoTorsionOrder (q + 8) = BottCoeffGroup.twoTorsionOrder q := by
  simp [BottCoeffGroup.twoTorsionOrder]

/-- `BottCoeffGroup.twoTorsionOrder q = 2` if and only if $q$ is a Bott $2$-torsion degree. -/
theorem BottCoeffGroup.twoTorsionOrder_eq_two_iff (q : ℤ) :
    BottCoeffGroup.twoTorsionOrder q = 2 ↔ IsBottTorsionDegree q := by
  rw [isBottTorsionDegree_iff]
  dsimp only [BottCoeffGroup.twoTorsionOrder]
  split_ifs with h <;> simp [h]

/-- `BottCoeffGroup.twoTorsionOrder q = 1` if and only if $q$ is not a Bott $2$-torsion
degree. -/
theorem BottCoeffGroup.twoTorsionOrder_eq_one_iff (q : ℤ) :
    BottCoeffGroup.twoTorsionOrder q = 1 ↔ ¬ IsBottTorsionDegree q := by
  rw [isBottTorsionDegree_iff]
  dsimp only [BottCoeffGroup.twoTorsionOrder]
  split_ifs with h <;> simp [h]

/-- In degrees $q \equiv 3, 5, 6, 7 \pmod{8}$, `BottCoeffGroup q` is a subsingleton. -/
theorem BottCoeffGroup.subsingleton_of_not_free_of_not_torsion {q : ℤ}
    (hf : ¬ IsBottFreeDegree q) (ht : ¬ IsBottTorsionDegree q) :
    Subsingleton (BottCoeffGroup q) := by
  change Subsingleton (BottCoeffMod8 (bottMod8 q))
  rcases h : bottMod8 q with ⟨r, hr⟩
  have hf' : r ≠ 0 ∧ r ≠ 4 := by
    rw [isBottFreeDegree_iff, h] at hf
    exact ⟨fun h0 ↦ hf (Or.inl (Fin.ext h0)), fun h4 ↦ hf (Or.inr (Fin.ext h4))⟩
  have ht' : r ≠ 1 ∧ r ≠ 2 := by
    rw [isBottTorsionDegree_iff, h] at ht
    exact ⟨fun h1 ↦ ht (Or.inl (Fin.ext h1)), fun h2 ↦ ht (Or.inr (Fin.ext h2))⟩
  rcases r with _ | _ | _ | _ | _ | r
  · exact absurd rfl hf'.1
  · exact absurd rfl ht'.1
  · exact absurd rfl ht'.2
  · exact inferInstanceAs (Subsingleton (ZMod 1))
  · exact absurd rfl hf'.2
  · exact inferInstanceAs (Subsingleton (ZMod 1))

/-- `BottCoeffGroup q` is infinite if and only if $q$ is a Bott free degree. -/
theorem BottCoeffGroup.infinite_iff (q : ℤ) :
    Infinite (BottCoeffGroup q) ↔ IsBottFreeDegree q where
  mp _ := by
    by_contra hnf
    by_cases hnt : IsBottTorsionDegree q
    · have : Finite (BottCoeffGroup q) :=
        Finite.of_equiv (ZMod 2) (BottCoeffGroup.torsionAddEquiv q).symm.toEquiv
      exact not_finite (BottCoeffGroup q)
    · have : Subsingleton (BottCoeffGroup q) :=
        BottCoeffGroup.subsingleton_of_not_free_of_not_torsion hnf hnt
      exact not_finite (BottCoeffGroup q)
  mpr hf := Infinite.of_injective (@BottCoeffGroup.freeAddEquiv q hf).symm
    (@BottCoeffGroup.freeAddEquiv q hf).symm.injective

/-- `BottCoeffGroup q` is nontrivial if and only if $q$ is either a Bott free degree or a Bott
$2$-torsion degree. -/
theorem BottCoeffGroup.nontrivial_iff (q : ℤ) :
    Nontrivial (BottCoeffGroup q) ↔ IsBottFreeDegree q ∨ IsBottTorsionDegree q where
  mp _ := by
    by_contra h; push Not at h
    have : Subsingleton (BottCoeffGroup q) :=
      BottCoeffGroup.subsingleton_of_not_free_of_not_torsion h.1 h.2
    exact false_of_nontrivial_of_subsingleton (BottCoeffGroup q)
  mpr
    | Or.inl hf => (@BottCoeffGroup.freeAddEquiv q hf).toEquiv.nontrivial
    | Or.inr ht => (@BottCoeffGroup.torsionAddEquiv q ht).toEquiv.nontrivial

/-- `BottCoeffGroup q` is a subsingleton if and only if $q$ is neither Bott free nor Bott
$2$-torsion. -/
theorem BottCoeffGroup.subsingleton_iff (q : ℤ) :
    Subsingleton (BottCoeffGroup q) ↔ ¬ IsBottFreeDegree q ∧ ¬ IsBottTorsionDegree q := by
  rw [← not_nontrivial_iff_subsingleton, BottCoeffGroup.nontrivial_iff, not_or]

private lemma natCard_twoTorsion_of_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : Nat.card {x : A // 2 • x = 0} = Nat.card {y : B // 2 • y = 0} :=
  Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by rw [← map_nsmul, hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rw [← map_nsmul, hy, map_zero]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }

private lemma natCard_twoTorsion_int : Nat.card {x : ℤ // 2 • x = 0} = 1 := by
  have : Unique {x : ℤ // 2 • x = 0} :=
    { default := ⟨0, by simp⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        dsimp; have : x + x = 0 := by simpa [two_nsmul] using hx
        omega) }
  exact Nat.card_unique

private lemma natCard_twoTorsion_zmod_two : Nat.card {x : ZMod 2 // 2 • x = 0} = 2 := by
  have hall : ∀ x : ZMod 2, 2 • x = 0 := by decide
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).trans (Nat.card_zmod 2)

/-- The cardinality of the $2$-torsion subtype $\{x \in \mathrm{BottCoeffGroup}(q) \mid 2x = 0\}$
equals `BottCoeffGroup.twoTorsionOrder q` in every degree $q \in \mathbb{Z}$. -/
theorem BottCoeffGroup.natCard_twoTorsion_eq_twoTorsionOrder (q : ℤ) :
    Nat.card {x : BottCoeffGroup q // 2 • x = 0} = BottCoeffGroup.twoTorsionOrder q := by
  by_cases ht : IsBottTorsionDegree q
  · rw [BottCoeffGroup.twoTorsionOrder_eq_two_iff q |>.mpr ht]
    exact (natCard_twoTorsion_of_equiv (BottCoeffGroup.torsionAddEquiv q)).trans
      natCard_twoTorsion_zmod_two
  · rw [BottCoeffGroup.twoTorsionOrder_eq_one_iff q |>.mpr ht]
    by_cases hf : IsBottFreeDegree q
    · exact (natCard_twoTorsion_of_equiv (BottCoeffGroup.freeAddEquiv q)).trans
        natCard_twoTorsion_int
    · have : Subsingleton (BottCoeffGroup q) :=
        BottCoeffGroup.subsingleton_of_not_free_of_not_torsion hf ht
      have : Unique {x : BottCoeffGroup q // 2 • x = 0} :=
        { default := ⟨0, by simp⟩, uniq := fun _ ↦ Subsingleton.elim _ _ }
      exact Nat.card_unique

/-- Degree $0$ is a Bott free degree ($\mathrm{BottCoeffGroup}(0) = \mathbb{Z}$). -/
instance instIsBottFreeDegreeZero : IsBottFreeDegree 0 := ⟨Or.inl rfl⟩

/-- Degree $4$ is a Bott free degree ($\mathrm{BottCoeffGroup}(4) = \mathbb{Z}$). -/
instance instIsBottFreeDegreeFour : IsBottFreeDegree 4 := ⟨Or.inr rfl⟩

/-- Degree $0$ is not a Bott $2$-torsion degree. -/
theorem not_isBottTorsionDegree_zero : ¬ IsBottTorsionDegree 0 := by decide

/-- `BottCoeffGroup 0` is infinite. -/
instance instInfiniteBottCoeffGroupZero : Infinite (BottCoeffGroup 0) :=
  (BottCoeffGroup.infinite_iff 0).mpr inferInstance

/-- Degree $1$ is a Bott $2$-torsion degree ($\mathrm{BottCoeffGroup}(1) = \mathbb{Z}/2\mathbb{Z}$).
-/
instance instIsBottTorsionDegreeOne : IsBottTorsionDegree 1 := ⟨Or.inl rfl⟩

/-- Degree $2$ is a Bott $2$-torsion degree ($\mathrm{BottCoeffGroup}(2) = \mathbb{Z}/2\mathbb{Z}$).
-/
instance instIsBottTorsionDegreeTwo : IsBottTorsionDegree 2 := ⟨Or.inr rfl⟩

/-- Degree $1$ is not a Bott free degree. -/
theorem not_isBottFreeDegree_one : ¬ IsBottFreeDegree 1 := by decide

/-- `BottCoeffGroup 1` is nontrivial. -/
instance instNontrivialBottCoeffGroupOne : Nontrivial (BottCoeffGroup 1) :=
  (BottCoeffGroup.nontrivial_iff 1).mpr (Or.inr inferInstance)

/-- Degree $3$ is not a Bott free degree. -/
theorem not_isBottFreeDegree_three : ¬ IsBottFreeDegree 3 := by decide

/-- Degree $3$ is not a Bott $2$-torsion degree. -/
theorem not_isBottTorsionDegree_three : ¬ IsBottTorsionDegree 3 := by decide

/-- `BottCoeffGroup 3` is trivial (`Subsingleton`). -/
instance instSubsingletonBottCoeffGroupThree : Subsingleton (BottCoeffGroup 3) :=
  (BottCoeffGroup.subsingleton_iff 3).mpr
    ⟨not_isBottFreeDegree_three, not_isBottTorsionDegree_three⟩

end BottCoeffModel

/-! ### Arithmetic spinor-index scaling model and Girard–Newton formal-root bridge -/

section ArithmeticSpinorAndGirardNewton

/-- Arithmetic spinor $2$-adic index $a_k \in \{1, 2\}$: $a_k = 2$ when $k$ is odd
($4k \equiv 4 \pmod{8}$) and $a_k = 1$ when $k$ is even ($4k \equiv 0 \pmod{8}$). -/
@[expose] def bottSpinorIndex (k : ℕ) : ℕ := if k % 2 = 1 then 2 else 1

/-- Spinor index at $k = 0$: $a_0 = 1$. -/
@[simp, grind =] theorem bottSpinorIndex_zero : bottSpinorIndex 0 = 1 := rfl

/-- Spinor index at $k = 1$: $a_1 = 2$. -/
@[simp, grind =] theorem bottSpinorIndex_one : bottSpinorIndex 1 = 2 := rfl

/-- Spinor index at even degrees: $a_{2m} = 1$. -/
@[simp, grind =] theorem bottSpinorIndex_two_mul (m : ℕ) : bottSpinorIndex (2 * m) = 1 := by
  simp [bottSpinorIndex]

/-- Spinor index at odd degrees: $a_{2m + 1} = 2$. -/
@[simp, grind =] theorem bottSpinorIndex_two_mul_add_one (m : ℕ) :
    bottSpinorIndex (2 * m + 1) = 2 := by
  dsimp only [bottSpinorIndex]; simp [show (2 * m + 1) % 2 = 1 by omega]

/-- Positivity $a_k > 0$ of `bottSpinorIndex k` for every $k \in \mathbb{N}$. -/
theorem bottSpinorIndex_pos (k : ℕ) : 0 < bottSpinorIndex k := by
  dsimp only [bottSpinorIndex]; split_ifs <;> omega

/-- Every $4k$ ($k \in \mathbb{N}$) is a Bott free degree ($4k \equiv 0, 4 \pmod{8}$). -/
theorem isBottFreeDegree_four_mul (k : ℕ) : IsBottFreeDegree (4 * (k : ℤ)) := by
  rw [isBottFreeDegree_iff]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left; ext; rw [bottMod8_val]; push_cast
    change ((4 * (2 * (m : ℤ))) % 8).toNat = 0; omega
  · right; ext; rw [bottMod8_val]; push_cast
    change ((4 * (2 * (m : ℤ) + 1)) % 8).toNat = 4; omega

/-- Instance registering `IsBottFreeDegree (4 * (k : ℤ))` for all $k \in \mathbb{N}$. -/
instance instIsBottFreeDegreeFourMul (k : ℕ) : IsBottFreeDegree (4 * (k : ℤ)) :=
  isBottFreeDegree_four_mul k

/-- Canonical generator $\eta_k = \varphi_{4k}^{-1}(1) \in \mathrm{BottCoeffGroup}(4k)$. -/
@[expose] def bottCoeffGen (k : ℕ) : BottCoeffGroup (4 * (k : ℤ)) :=
  (BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).symm 1

/-- Applying `BottCoeffGroup.freeAddEquiv (4 * k)` to the canonical generator $\eta_k$ yields $1$.
-/
@[simp, grind =] theorem freeAddEquiv_bottCoeffGen (k : ℕ) :
    BottCoeffGroup.freeAddEquiv (4 * (k : ℤ)) (bottCoeffGen k) = 1 :=
  (BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).apply_symm_apply 1

/-- Non-triviality $\eta_k \neq 0$ of the canonical generator in `BottCoeffGroup (4 * k)`. -/
theorem bottCoeffGen_ne_zero (k : ℕ) : bottCoeffGen k ≠ 0 := fun h ↦ by
  have h1 : BottCoeffGroup.freeAddEquiv (4 * (k : ℤ)) (bottCoeffGen k) = 0 := by rw [h, map_zero]
  exact one_ne_zero ((freeAddEquiv_bottCoeffGen k).symm.trans h1)

/-- Arithmetic complexification scaling homomorphism
$c_{4k} : \mathrm{BottCoeffGroup}(4k) \to_+ \mathbb{Z}$ sending
$\eta \mapsto a_k \varphi_{4k}(\eta)$. -/
@[expose] def bottModelComplexifyHom (k : ℕ) : BottCoeffGroup (4 * (k : ℤ)) →+ ℤ :=
  (AddMonoidHom.mulLeft (bottSpinorIndex k : ℤ)).comp
    (BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).toAddMonoidHom

/-- Evaluation of `bottModelComplexifyHom k` at $\eta \in \mathrm{BottCoeffGroup}(4k)$. -/
@[simp, grind =] theorem bottModelComplexifyHom_apply (k : ℕ) (η : BottCoeffGroup (4 * (k : ℤ))) :
    bottModelComplexifyHom k η =
      (bottSpinorIndex k : ℤ) * BottCoeffGroup.freeAddEquiv (4 * (k : ℤ)) η := rfl

/-- `bottModelComplexifyHom k` maps the canonical generator $\eta_k$ to the spinor index $a_k$. -/
@[grind =] theorem bottModelComplexifyHom_bottCoeffGen (k : ℕ) :
    bottModelComplexifyHom k (bottCoeffGen k) = (bottSpinorIndex k : ℤ) := by simp

/-- Injectivity of `bottModelComplexifyHom k` for every $k \in \mathbb{N}$. -/
theorem bottModelComplexifyHom_injective (k : ℕ) :
    Function.Injective (bottModelComplexifyHom k) := fun η₁ η₂ h ↦ by
  simp only [bottModelComplexifyHom_apply] at h
  have ha : (bottSpinorIndex k : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (bottSpinorIndex_pos k))
  exact (BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).injective (mul_left_cancel₀ ha h)

/-- Arithmetic factorial-scaled Pontryagin model homomorphism
$P_{4k} : \mathrm{BottCoeffGroup}(4k) \to_+ \mathbb{Z}$ for $k \in \mathbb{N}_+$, sending
$\eta \mapsto a_k (2k - 1)!\, \varphi_{4k}(\eta)$. -/
@[expose] def bottModelPontryaginHom (k : ℕ+) : BottCoeffGroup (4 * (k : ℤ)) →+ ℤ :=
  (AddMonoidHom.mulLeft ((bottSpinorIndex k : ℤ) * ((2 * (k : ℕ) - 1).factorial : ℤ))).comp
    (BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).toAddMonoidHom

/-- Evaluation of `bottModelPontryaginHom k` at $\eta \in \mathrm{BottCoeffGroup}(4k)$ for
$k \in \mathbb{N}_+$. -/
@[simp, grind =] theorem bottModelPontryaginHom_apply (k : ℕ+)
    (η : BottCoeffGroup (4 * (k : ℤ))) :
    bottModelPontryaginHom k η =
      (bottSpinorIndex k : ℤ) * ((2 * (k : ℕ) - 1).factorial : ℤ) *
        BottCoeffGroup.freeAddEquiv (4 * (k : ℤ)) η := rfl

/-- Factorization $P_{4k}(\eta) = (2k - 1)!\, c_{4k}(\eta)$ through `bottModelComplexifyHom` for
$k \in \mathbb{N}_+$. -/
theorem bottModelPontryaginHom_eq_factorial_mul_bottModelComplexifyHom
    (k : ℕ+) (η : BottCoeffGroup (4 * (k : ℤ))) :
    bottModelPontryaginHom k η =
      ((2 * (k : ℕ) - 1).factorial : ℤ) * bottModelComplexifyHom k η := by
  rw [bottModelPontryaginHom_apply, bottModelComplexifyHom_apply]; ring

/-- `bottModelPontryaginHom k` maps the canonical generator $\eta_k$ to $a_k (2k - 1)!$. -/
@[grind =] theorem bottModelPontryaginHom_bottCoeffGen (k : ℕ+) :
    bottModelPontryaginHom k (bottCoeffGen k) =
      (bottSpinorIndex k : ℤ) * ((2 * (k : ℕ) - 1).factorial : ℤ) := by simp

/-- Injectivity of `bottModelPontryaginHom k` for every $k \in \mathbb{N}_+$. -/
theorem bottModelPontryaginHom_injective (k : ℕ+) :
    Function.Injective (bottModelPontryaginHom k) := fun η₁ η₂ h ↦ by
  simp only [bottModelPontryaginHom_apply] at h
  have ha : (bottSpinorIndex k : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (bottSpinorIndex_pos k))
  have hf : ((2 * (k : ℕ) - 1).factorial : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (k : ℕ) - 1))
  exact (BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).injective
    (mul_left_cancel₀ (mul_ne_zero ha hf) h)

/-- Exact image characterization $\mathrm{im}(P_{4k}) = a_k (2k - 1)!\,\mathbb{Z}$ for
$k \in \mathbb{N}_+$. -/
theorem range_bottModelPontryaginHom (k : ℕ+) :
    Set.range (bottModelPontryaginHom k) =
      {m : ℤ | ((bottSpinorIndex k * (2 * (k : ℕ) - 1).factorial : ℕ) : ℤ) ∣ m} := by
  ext m; simp only [Set.mem_range, Set.mem_ofPred_eq, Nat.cast_mul]
  refine ⟨fun ⟨η, hη⟩ ↦ ⟨BottCoeffGroup.freeAddEquiv (4 * (k : ℤ)) η, hη.symm⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  exact ⟨(BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).symm d, by
    rw [bottModelPontryaginHom_apply,
      (BottCoeffGroup.freeAddEquiv (4 * (k : ℤ))).apply_symm_apply, hd]⟩

/-- Subgroup range characterization of `bottModelPontryaginHom k` as `AddSubgroup.zmultiples`. -/
theorem addMonoidHom_range_bottModelPontryaginHom (k : ℕ+) :
    (bottModelPontryaginHom k).range =
      AddSubgroup.zmultiples ((bottSpinorIndex k * (2 * (k : ℕ) - 1).factorial : ℕ) : ℤ) := by
  ext m; change m ∈ Set.range (bottModelPontryaginHom k) ↔ _
  rw [range_bottModelPontryaginHom, AddSubgroup.mem_zmultiples_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, by rw [smul_eq_mul, mul_comm, ← hd]⟩,
    fun ⟨d, hd⟩ ↦ ⟨d, by rw [← hd, smul_eq_mul, mul_comm]⟩⟩

/-- Divisibility $a_k (2k - 1)! \mid P_{4k}(\eta)$ in the arithmetic model for all
$k \in \mathbb{N}_+$ and $\eta$. -/
theorem bottSpinorIndex_mul_factorial_dvd_bottModelPontryaginHom
    (k : ℕ+) (η : BottCoeffGroup (4 * (k : ℤ))) :
    ((bottSpinorIndex k * (2 * (k : ℕ) - 1).factorial : ℕ) : ℤ) ∣
      bottModelPontryaginHom k η := by
  rw [Nat.cast_mul]
  exact ⟨BottCoeffGroup.freeAddEquiv (4 * (k : ℤ)) η, bottModelPontryaginHom_apply k η⟩

/-- Factorial divisibility $(2k - 1)! \mid P_{4k}(\eta)$ in the arithmetic model for all
$k \in \mathbb{N}_+$ and $\eta$. -/
theorem factorial_dvd_bottModelPontryaginHom (k : ℕ+) (η : BottCoeffGroup (4 * (k : ℤ))) :
    ((2 * (k : ℕ) - 1).factorial : ℤ) ∣ bottModelPontryaginHom k η :=
  ⟨bottModelComplexifyHom k η,
    bottModelPontryaginHom_eq_factorial_mul_bottModelComplexifyHom k η⟩

/-- Quantitative lower bound $|P_{4k}(\eta)| \ge a_k (2k - 1)!$ for every nonzero
$\eta \in \mathrm{BottCoeffGroup}(4k)$ with $k \in \mathbb{N}_+$. -/
theorem bottSpinorIndex_mul_factorial_le_natAbs_bottModelPontryaginHom
    {k : ℕ+} {η : BottCoeffGroup (4 * (k : ℤ))} (hη : η ≠ 0) :
    bottSpinorIndex k * (2 * (k : ℕ) - 1).factorial ≤ (bottModelPontryaginHom k η).natAbs := by
  have hp : bottModelPontryaginHom k η ≠ 0 := fun h0 ↦
    hη (bottModelPontryaginHom_injective k (h0.trans (map_zero _).symm))
  have hdvd : bottSpinorIndex k * (2 * (k : ℕ) - 1).factorial ∣
      (bottModelPontryaginHom k η).natAbs := by
    simpa only [Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr (bottSpinorIndex_mul_factorial_dvd_bottModelPontryaginHom k η)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hp) hdvd

/-- Factorial lower bound $|P_{4k}(\eta)| \ge (2k - 1)!$ for every nonzero
$\eta \in \mathrm{BottCoeffGroup}(4k)$ with $k \in \mathbb{N}_+$. -/
theorem factorial_le_natAbs_bottModelPontryaginHom
    {k : ℕ+} {η : BottCoeffGroup (4 * (k : ℤ))} (hη : η ≠ 0) :
    (2 * (k : ℕ) - 1).factorial ≤ (bottModelPontryaginHom k η).natAbs :=
  le_trans (Nat.le_mul_of_pos_left _ (bottSpinorIndex_pos k))
    (bottSpinorIndex_mul_factorial_le_natAbs_bottModelPontryaginHom hη)

/-- For every $k \in \mathbb{N}_+$, the arithmetic scaling factor $a_k (2k - 1)!$ is even. -/
theorem two_dvd_bottSpinorIndex_mul_factorial (k : ℕ+) :
    2 ∣ bottSpinorIndex k * (2 * (k : ℕ) - 1).factorial := by
  rcases k with ⟨k, hk⟩
  change 2 ∣ bottSpinorIndex k * (2 * k - 1).factorial
  by_cases hk1 : k = 1
  · subst hk1; clear hk; decide
  · exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega)) (bottSpinorIndex k)

/-- Parity theorem: for every $k \in \mathbb{N}_+$ and $\eta \in \mathrm{BottCoeffGroup}(4k)$,
$P_{4k}(\eta)$ is an even integer. -/
theorem even_bottModelPontryaginHom (k : ℕ+) (η : BottCoeffGroup (4 * (k : ℤ))) :
    Even (bottModelPontryaginHom k η) := by
  rw [even_iff_two_dvd]
  have hdvd : (2 : ℤ) ∣ ((bottSpinorIndex k * (2 * (k : ℕ) - 1).factorial : ℕ) : ℤ) := by
    exact_mod_cast two_dvd_bottSpinorIndex_mul_factorial k
  exact dvd_trans hdvd (bottSpinorIndex_mul_factorial_dvd_bottModelPontryaginHom k η)

/-- Parity obstruction: for every $k \in \mathbb{N}_+$, $1 \notin \mathrm{im}(P_{4k})$. -/
theorem one_notMem_range_bottModelPontryaginHom (k : ℕ+) :
    (1 : ℤ) ∉ Set.range (bottModelPontryaginHom k) := by
  rintro ⟨η, hη⟩; obtain ⟨m, hm⟩ := even_bottModelPontryaginHom k η; omega

/-- At $k = 1$, the canonical generator has $P_4(\eta_1) = 2$. -/
theorem bottModelPontryaginHom_one_bottCoeffGen :
    bottModelPontryaginHom 1 (bottCoeffGen 1) = 2 :=
  (bottModelPontryaginHom_bottCoeffGen 1).trans (by decide)

/-- At $k = 2$, the canonical generator has $P_8(\eta_2) = 6$. -/
theorem bottModelPontryaginHom_two_bottCoeffGen :
    bottModelPontryaginHom 2 (bottCoeffGen 2) = 6 :=
  (bottModelPontryaginHom_bottCoeffGen 2).trans (by decide)

/-- Girard–Newton formal-root bridge from `ChernPolynomial` to `bottModelPontryaginHom`: if formal
splitting roots $x : \iota \to R$ over a commutative $\mathbb{Q}$-algebra satisfy $p_j(x) = 0$ for
$1 \le j < k$ ($k \in \mathbb{N}_+$) and $\mathrm{ch}_{2k}(x \oplus (-x)) = c_{4k}(\eta)$, then
$p_k(x) = (-1)^{k-1} P_{4k}(\eta)$. -/
theorem pontryaginClass_eq_signed_bottModelPontryaginHom {ι R : Type*} [Fintype ι] [CommRing R]
    [Algebra ℚ R] (k : ℕ+) (x : ι → R) (η : BottCoeffGroup (4 * (k : ℤ)))
    (hvan : ∀ j : ℕ, 1 ≤ j → j < k → pontryaginClass x j = 0)
    (hch : chernChar (Sum.elim x (-x)) (2 * (k : ℕ)) = (bottModelComplexifyHom k η : R)) :
    pontryaginClass x k = (-1 : R) ^ ((k : ℕ) - 1) * (bottModelPontryaginHom k η : R) := by
  rw [pontryaginClass_eq_factorial_mul_chernChar_of_vanishing k.pos x hvan, hch,
    bottModelPontryaginHom_eq_factorial_mul_bottModelComplexifyHom, Int.cast_mul, Int.cast_natCast]
  ring

/-- Formal splitting roots $(1, 1) : \mathrm{Fin}\,2 \to \mathbb{C}$ matching the $k = 1$
arithmetic model value $c_4(\eta_1) = 2$. -/
@[expose] def quatHopfRoots : Fin 2 → ℂ := ![1, 1]

/-- Degree-$2$ complexified formal Chern character of `quatHopfRoots` matches $c_4(\eta_1) = 2$. -/
theorem chernChar_quatHopfRoots_model :
    chernChar (Sum.elim quatHopfRoots (-quatHopfRoots)) 2 =
      (bottModelComplexifyHom 1 (bottCoeffGen 1) : ℂ) := by
  rw [chernChar_sumElim, chernChar_neg, chernChar_def, chernCharPow_def]
  dsimp only [quatHopfRoots]
  simp only [bottModelComplexifyHom_bottCoeffGen, bottSpinorIndex_one, Algebra.smul_def,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- First formal Pontryagin class $p_1(\mathrm{quatHopfRoots}) = 2$ via the Girard–Newton
formal-root bridge. -/
theorem pontryaginClass_quatHopfRoots_one : pontryaginClass quatHopfRoots 1 = 2 := by
  have h := pontryaginClass_eq_signed_bottModelPontryaginHom 1 quatHopfRoots
    (bottCoeffGen 1) (fun _ _ hlt ↦ absurd hlt (by simp at hlt; omega))
    chernChar_quatHopfRoots_model
  rw [bottModelPontryaginHom_one_bottCoeffGen] at h; simpa using h

/-- Formal splitting roots $\mathrm{Fin}\,6 \times \mathrm{Fin}\,2 \to \mathbb{C}$ assigning $1$ and
$i$ across six pairs, matching $p_1 = 0$ and the $k = 2$ arithmetic model value $c_8(\eta_2) = 1$.
-/
@[expose] def octHopfRoots : Fin 6 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then 1 else Complex.I

/-- Intermediate formal Pontryagin vanishing $p_1(\mathrm{octHopfRoots}) = 0$. -/
theorem pontryaginClass_octHopfRoots_one : pontryaginClass octHopfRoots 1 = 0 := by
  rw [pontryaginClass_one]; dsimp only [octHopfRoots]
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two]

/-- Degree-$4$ complexified formal Chern character of `octHopfRoots` matches $c_8(\eta_2) = 1$. -/
theorem chernChar_octHopfRoots_model :
    chernChar (Sum.elim octHopfRoots (-octHopfRoots)) 4 =
      (bottModelComplexifyHom 2 (bottCoeffGen 2) : ℂ) := by
  rw [chernChar_sumElim, chernChar_neg, chernChar_def, chernCharPow_def]
  dsimp only [octHopfRoots]
  rw [Fintype.sum_prod_type]
  simp only [bottModelComplexifyHom_bottCoeffGen, Algebra.smul_def, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, one_ne_zero, one_pow, Complex.I_pow_four, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show bottSpinorIndex 2 = 1 from rfl]; norm_num [Nat.factorial]

/-- Second formal Pontryagin class $p_2(\mathrm{octHopfRoots}) = -6$ via the Girard–Newton
formal-root bridge ($p_2 = (-1)^{2-1} P_8(\eta_2) = -6$). -/
theorem pontryaginClass_octHopfRoots_two : pontryaginClass octHopfRoots 2 = -6 := by
  have hvan : ∀ j : ℕ, 1 ≤ j → j < 2 → pontryaginClass octHopfRoots j = 0 := by
    intro j hj1 hj2; obtain rfl : j = 1 := by simp at hj2; omega
    exact pontryaginClass_octHopfRoots_one
  have h := pontryaginClass_eq_signed_bottModelPontryaginHom 2 octHopfRoots
    (bottCoeffGen 2) hvan chernChar_octHopfRoots_model
  rw [bottModelPontryaginHom_two_bottCoeffGen] at h; norm_num at h; exact h

end ArithmeticSpinorAndGirardNewton

end PaperLib.AlgebraicTopology
